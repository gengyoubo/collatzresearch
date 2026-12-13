"""Exact checks for G7-coprime.md. Run python -B g7_coprime.py."""
from collections import Counter
from itertools import combinations
from math import comb, gcd
from g7_resultant import affine, triangle


def paths(s, r):
    """Choose the rotation starting at the unique minimum."""
    for odd in combinations(range(1, s), r):
        if all(r*(i+1) >= s*j for j, i in enumerate(odd, 1)):
            yield odd


def geom(f, k):
    """[k] f, low degree first."""
    a = [0]*(len(f)+k-1)
    for i, c in enumerate(f):
        a[i] += c
        if i+k < len(a):
            a[i+k] -= c
    for i in range(1, len(a)):
        a[i] += a[i-1]
    return a


def support01(a):
    assert set(a) <= {0, 1}
    return [i for i, x in enumerate(a) if x]


def period(f, limit):
    """First m with X^m = 1 mod the monic f, or 0 if none up to limit."""
    if f == [1]:
        return 1
    one = [1] + [0]*(len(f)-2)
    a = one
    for m in range(1, limit+1):
        lead = a[-1]
        a = [0] + a[:-1]
        if lead:
            for i in range(len(a)):
                a[i] -= lead*f[i]
        if a == one:
            return m
    return 0


def check(s, odd):
    r = len(odd)
    b = s-r
    D = 2**s - 3**r
    u = pow(r, -1, s)
    theta = pow(2, u, D)*pow(3, (1-u*r)//s, D) % D
    assert pow(theta, r, D) == 2 and pow(theta, s, D) == 3
    h = [0]
    down, up = [], []
    c = 0
    for i in range(s):
        if i in odd:
            c = 3*c + (1 << i)
            down.append(h[-1]-b)
            h.append(h[-1]-b)
        else:
            up.append(h[-1])
            h.append(h[-1]+r)
    assert min(h) == h[-1] == 0 and max(h) <= r*b
    assert len(set(x % s for x in h[:-1])) == s
    first = {x % r: x for x in down}
    assert len(first) == r
    def member(n):
        return first[n % r] <= n
    assert all(member(x+b) for x in down)
    f = [int(member(i))-int(member(i-1)) for i in range(max(down)+1)]
    while not f[-1]:
        f.pop()
    assert f[0] == f[-1] == sum(f) == 1 and len(f)-1 <= (r-1)*(b-1)
    assert sum(i*x for i,x in enumerate(f)) == sum(not member(i) for i in range(max(down)))
    assert support01(geom(f, r)) == sorted(down)
    assert support01(geom(f, b)) == sorted(up)
    assert support01(geom(f, s)) == sorted(h[:-1])
    y = 0
    for x in reversed(f):
        y = (y*theta+x) % D
    G = gcd(c, D)
    assert G == gcd(y, D)
    assert (c*(theta-1) - pow(theta, s*r-r, D)*y) % D == 0
    k = next(j for j in range(r-1) if odd[j+1]-odd[j] == 1)
    gaps = tuple(j-i for i,j in zip(odd, odd[1:]+(odd[0]+s,)))
    H = triangle(gaps[k:]+gaps[:k])
    assert gcd(H, D) == G and H in (G,5*G) and H < D
    t = next(i for i in range(1,b+1) if all(member(x+i) for x in down))
    aux = support01(geom(f, t))
    assert len(aux) == len({a % t for a in aux}) == t
    assert sum(pow(theta,a,G) for a in aux) % G == 0
    xs = sorted(u*a % s for a in aux)
    gap = max(j-i for i,j in zip(xs,xs[1:]+[xs[0]+s]))
    assert (s-gap)*t <= s*(t-1)
    m = period(f,r*b)
    if m:
        assert pow(theta,m,G) == 1 % G
    if t <= 2:
        assert m
    order = next((i for i in range(1,r*b+1) if pow(theta,i,G) == 1 % G), 0)
    return ''.join('1' if i in odd else '0' for i in range(s)), f, t, m, G, H, order


def run(limit=18):
    counts = Counter()
    examples = {}
    for s in range(5,limit+1):
        for r in range(s//2+1,s):
            D = 2**s-3**r
            if D <= 0 or gcd(s,r) != 1:
                continue
            n = 0
            for odd in paths(s,r):
                w,f,t,m,G,H,order = check(s,odd)
                n += 1
                counts['all'] += 1
                for label, ok in [('period',m), ('t<=2',t<=2), ('G>1',G>1),
                                  ('miss with G>1',not m and G>1), ('H=5G',H==5*G),
                                  ('long order',not order), ('period with G>1',m and G>1)]:
                    if ok:
                        counts[label] += 1
                        examples.setdefault(label, (s,r,D,w,f,t,m,G,H))
            assert s*n == comb(s,r)
            if s in (5,8):
                print('small case',s,r,D,n)
    print(counts)
    for label, ex in examples.items():
        print(label, ex)


def obstruction_gaps(k, j):
    """Return the gaps, tail cutoff, modulus, and order of 2."""
    M = 2**j-3
    p = next(i for i in range(1, M) if pow(2,i,M) == 1)
    gaps = {1}
    L = 2
    for i in range(k):
        gaps.update(range(L+i%2, 64*L, 2))
        L *= 64
    count = (-1-sum(pow(2,n,M) for n in gaps)) % M
    base = ((L+p-1)//p)*p
    gaps.update(base+p*i for i in range(count))
    return gaps, base, M, p


def obstruction(k, j):
    """k alternating blocks and M=2^j-3 dividing both c and D."""
    gaps, base, M, p = obstruction_gaps(k, j)
    # R=1 mod p, S=j mod p. Use exact bit lengths for the ceiling.
    r = 1 + p*((base+p*M)//p)
    while True:
        s = (3**r).bit_length()
        if s-r > max(gaps) and (s-j) % p == 0 and gcd(s,r) == 1:
            break
        r += p
    b = s-r
    # Minimum of Gamma in each residue mod R.
    first = [i+r if i in gaps else i for i in range(r)]
    e = steps = c = 0
    for _ in range(r):
        nxt = first[(e-b) % r]
        rise, rem = divmod(nxt+b-e, r)
        assert not rem and rise >= 0
        steps += rise
        c = 3*c + (1 << steps)
        steps += 1
        e = nxt
    assert e == 0 and steps == s
    D = 2**s - 3**r
    G = gcd(D,c)
    assert G % M == 0 and G < D
    print('blocks, modulus, S, R, G:', k,M,s,r,G)


if __name__ == '__main__':
    run()
    w = (1,)*20 + (2,12,3)
    assert gcd(2**sum(w)-3**len(w),affine(w)) == 5 and triangle(w) == 25
    obstruction(2, 5)
    obstruction(2, 6)
