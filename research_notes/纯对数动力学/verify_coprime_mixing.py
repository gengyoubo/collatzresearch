"""Part XXXII: exact arithmetic checks of modular pair mixing and arc tests."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, gcd, log2
from verify_phase_bands import affine, bands, residue, EXAMPLES


def frequency_bound(m, t, p=F(5, 8)):
    """1 + sum of expected absolute Fourier bounds with a rational majorant."""
    assert m > 1 and gcd(m, 6) == 1
    # cos(pi*r) <= 1 - 2*r^2 on 0 <= r <= 1/2
    # Divide only once, since the weights below share a denominator.
    inv = pow(4, -1, m)
    n, d = p.numerator, p.denominator
    rows = []
    for u in range(m):
        j = u*inv % m
        gap = min(j, m-j)
        rows.append((j, 3*j % m, 9*j % m,
                     (d-n)**2*m*m, 2*n*(d-n)*(m*m-2*gap*gap), n*n*m*m))
    v = [1]*m
    for _ in range(t):
        v = [a*v[i]+b*v[j]+c*v[k] for i, j, k, a, b, c in rows]
    assert v[0] == (m*d)**(2*t)
    return F(sum(v), v[0])


def direct(m, t, p=F(5,8)):
    ans = F(0)
    for weights in product(range(3), repeat=t):
        counts = Counter({0: 1})
        for a in weights:
            new = Counter()
            for x, c in counts.items():
                for k in ((0,), (1,2), (5,))[a]:
                    new[(3**a*x+k)*pow(4,-1,m) % m] += c
            counts = new
        a = sum(weights)
        ans += m*max(counts.values())*p**a*(1-p)**(2*t-a)
    return ans


def first_large():
    count = 0
    for m in range(5, 90, 2):
        if m % 3 == 0:
            continue
        inv = pow(4, -1, m)
        b, p4 = 1, 1
        while p4 < m:
            p4 *= 4
            b += 1
        # Track all possible nonzero frequencies that have survived a run.
        current = set(range(1,m))
        for _ in range(b):
            previous = set()
            for u in current:
                v = u*inv % m
                if 13*min(v, m-v) < m:
                    previous.update(v*3**a % m for a in range(3))
                count += 1
            current = previous
        assert not current
    print("small frequency states", count)


def marked(w, n, s, t, K):
    """Use the minimum over two-step boundaries in the second half.
    Keep a cut if it is also minimal over the entire prefix."""
    table = list(bands(w, n, True))
    out = []
    for z in range(K):
        i = s+4*t*z
        assert i+4*t <= len(w)
        vals = [F(3**w[i:i+2*j].count('1'),4**j) for j in range(2*t+1)]
        k = min(range(t, 2*t+1), key=vals.__getitem__)
        if vals[k] != min(vals):
            continue
        j, A, U = i+2*k, vals[k], F(0)
        for v in range(i,j,2):
            p,c = affine(w[v:v+2])
            U = (p*U+(2 if p == 3 else c))/4
        assert U <= F(5*k,4)
        lo, hi = table[i][:2]
        out.append((i, j, A, lo, hi, U))
    return out


def arcs(w, s, rows, m):
    tests = []
    for i,j,A,lo,hi,U in rows:
        p,c = affine(w[s:j])
        f,g = (p*pow(2,s-j,m)) % m, (c*pow(2,s-j,m)) % m
        left, right = ceil(A*lo), int(A*hi+U)
        allowed = {z for z in range(m) if (f*z+g-left) % m <= right-left}
        tests.append((left,right,f,g,allowed))
    return tests


def examples():
    for k, t, s, m in ((0,3,2,29),(1,3,2,25),(2,4,3,107),(3,3,3,31)):
        w, n = EXAMPLES[k]
        rows = marked(w,n,s,t,(len(w)-s)//(4*t))
        tests = arcs(w,s,rows,m)
        sets = [test[-1] for test in tests]
        assert len(sets) >= 3 and not set.intersection(*sets)
        assert all(u & v for u,v in combinations(sets,2))
        if k == 0:
            assert [z[:4] for z in tests] == [(101,103,21,2),(215,231,28,20),(78,83,13,21)]
            assert [u&v for u,v in combinations(sets,2)] == [{2},{20},{0,7,27}]
            assert [v[1] for v in rows] == [10,20,50]
        print("ABCD"[k], m, [z[1] for z in rows], [len(s) for s in sets])


def shared_budget():
    w, n = EXAMPLES[1]
    s, t, m = 4, 2, 5
    rows = [row for row in marked(w,n,s,t,6) if row[0] in (12,36,44)]
    tests = arcs(w,s,rows,m)
    costs = [F(0)]*m
    sets = []
    for (i,j,A,l,u,U),(L,H,f,g,dom) in zip(rows, tests):
        h = w[i+2*t:j].count('1')
        assert j == i+4*t and h == 2 and len(dom) == m
        M = 3**h
        r = residue(w,j,0,h)
        y = L+(r-L)%M
        assert y <= H
        lifted = [y+M*((f*z+g-y)*pow(M,-1,m)%m) for z in range(m)]
        sets.append({z for z,d in enumerate(lifted) if d <= H})
        rho = F(3**w[:j].count('1'),2**j)
        for z,d in enumerate(lifted):
            assert d >= L and d-M*m < L and d%M == r and d%m == (f*z+g)%m
            costs[z] += max(0,d-A*u)/rho
        print('joint',i,j,l,u,L,H,r,f,g,lifted)
    assert sets == [{0,4},{0,3},{3,4}]
    a,c = affine(w[:12])
    assert (a,c) == (3**9,29267)
    V = F(n*(2**54-3**34),3**34)
    assert min(costs)*3**34 == 40778687250956288
    assert min(costs)+F(c,a)-V == F(2727092922200064,3**34)
    print('global',float(min(costs)+F(c,a)),float(V))


def ternary():
    seen = 0
    for r in range(1,8):
        classes = set()
        for w in product(('00','01','10','11'),repeat=r):
            weights = tuple(v.count('1') for v in w)
            q,c = affine(''.join(w))
            key = weights,c%q
            assert key not in classes
            classes.add(key)
            seen += 1
    print('ternary histories',seen)
    for t in range(1,129):
        q = 3**(1+t//2)
        s = 2*t
        while True:
            v = pow(4,-s,q)
            if 5*min(v,q-v) >= q:
                break
            assert 4**(s-2*t) < q
            s += 1
        if t in (4,8,16,32,64):
            print('spacing',t,t//2,2*s,v,q)
    count = 0
    for s in range(2,6):
        for tail in product('01', repeat=2*s-2):
            w = ''.join(tail)
            p, c = affine(w)
            r0 = -c*pow(p,-1,4**(s-1)) % 4**(s-1)
            for h in range(4):
                q = 3**(h+1)
                for b in range(3**h):
                    points = []
                    for pair,C in (('10',1),('01',2)):
                        z = (3*b+C-4*r0)*pow(4,-s,q)%q
                        x1 = r0+4**(s-1)*z
                        x = (4*x1-C)//3
                        assert x%3**h == b and 3*x+C == 4*x1
                        a,c0 = affine(pair+w)
                        y,rem = divmod(a*x+c0,4**s)
                        assert rem == 0
                        points.append(F(y*4**s,a))
                    P = 4**s*3**h
                    gap = (points[1]-points[0])%P
                    v = pow(4,-s,q)
                    assert 3*min(gap,P-gap) == 4**s*min(v,q-v)
                    count += 1
    print('spacings checked',count)


def rank():
    # An arbitrary row order chosen from the weights can be used.
    checked = 0
    for m in (5,7,11,13,25,29):
        for offset in (1,12):
            info = defaultdict(set)
            for x in product(range(m),repeat=3):
                order = (2,0,1)
                carry = 0
                ranks = []
                for j in order:
                    pred = (offset*(j+1)+3*carry) % m
                    ranks.append((x[j]-pred) % m)
                    carry = x[j]
                key = tuple(ranks)
                assert key not in info
                info[key].add(x)
                checked += 1
    print("rank codes", checked)


if __name__ == '__main__':
    first_large()
    for m in (5,7,11,13,25,29):
        for t in range(1,7):
            assert 1 <= direct(m,t) <= frequency_bound(m,t)
        for t in (32,64,128):
            u = frequency_bound(m,t)
            print("m,t,log2 upper",m,t,round(log2(float(u)),8))
    rank()
    examples()
    shared_budget()
    ternary()
