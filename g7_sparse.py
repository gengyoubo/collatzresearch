"""Integer certificates for G7-sparse.md. Run with python -B g7_sparse.py."""
from collections import Counter
from math import gcd
from g7_coprime import paths, geom, check, obstruction_gaps


def line(s, r, f, D, G):
    """Evaluate the two nearest Bezout lines without division."""
    u = pow(r, -1, s)
    v = (u*r - 1)//s
    a, b = min(((2**u, 3**v), (3**(r-v), 2**(s-u))), key=max)
    d = len(f)-1
    z = sum(c*a**i*b**(d-i) for i,c in enumerate(f) if c)
    assert 0 < min(a,b)**d <= z <= max(a,b)**d and gcd(z,D) == G
    return max(a,b)**d < D, z < D


def fold(s, r, terms, cut):
    """Choose the first residue by exponent cut (not necessarily in terms)."""
    inv = pow(r,-1,s)
    uv = {}
    for e in terms:
        u = ((e-cut)*inv) % s
        v, rem = divmod(e-u*r,s)
        assert rem == cut % s
        uv[e] = (u,v)
    floor = min(v for u,v in uv.values())
    offset = -s*floor - cut%s
    lifted = [(terms[e],u,v-floor) for e,(u,v) in uv.items()]
    assert all(r*u+s*v == e+offset for e,(_,u,v) in zip(terms,lifted))
    assert offset >= 0 or min(terms) > 0
    return lifted


def largest_gap(s, r, terms):
    inv = pow(r,-1,s)
    pos = sorted(((e*inv)%s,e) for e in terms)
    gap, cut = max((u-prev, e) for (prev,_),(u,e) in
                   zip([(pos[-1][0]-s,0)]+pos[:-1],pos))
    return gap, cut


def gap_test(s, r, terms, D, G):
    """Use the support alone for the size test. Check the actual value separately."""
    gap, cut = largest_gap(s,r,terms)
    d = max(terms)
    k = sum(map(abs,terms.values()))
    lifted = fold(s,r,terms,cut)
    z = sum(c*(1<<u)*3**v for c,u,v in lifted)
    assert z % G == 0
    assert max(u for c,u,v in lifted) == s-gap
    assert abs(z)**s <= (k << (s-gap))**s * 3**d
    unit = (d < s and all(c%2 for c in terms.values())) or (
        d < r and all(c%3 for c in terms.values()))
    if unit:
        assert z != 0
    ok = unit and (k << (s-gap))**s * 3**d < D**s
    if ok:
        assert 0 < abs(z) < D
    return ok, 0 < abs(z) < D, gap, z


def enumerate_words(limit=18):
    counts = Counter()
    misses = []
    for s in range(5,limit+1):
        for r in range(s//2+1,s):
            D = 2**s-3**r
            if D <= 0 or gcd(s,r) != 1:
                continue
            for odd in paths(s,r):
                w,f,_,_,G,_,order = check(s,odd)
                counts['all'] += 1
                bound,actual = line(s,r,f,D,G)
                tests = []
                for t in range(1,s-r+1):
                    terms = {i:c for i,c in enumerate(geom(f,t)) if c}
                    tests.append(gap_test(s,r,terms,D,G))
                gap_bound = any(a for a,_,_,_ in tests)
                gap_actual = any(a for _,a,_,_ in tests)
                ok = actual or gap_actual
                if not ok and len(misses) < 2:
                    misses.append((s,r,w,D,G,f,tests))
                for key,x in [('line bound',bound), ('line actual',actual),
                              ('gap bound',gap_bound), ('gap actual',gap_actual),
                              ('union bound',bound or gap_bound), ('union actual',ok),
                              ('long order covered',not order and ok)]:
                    counts[key] += int(x)
    print(counts)
    print('first misses',misses)


def many_roots(k, j):
    """The obstruction family in G7-coprime. Use polynomial endpoints only."""
    gaps, base, M, p = obstruction_gaps(k,j)
    r = 1 + p*((base+p*M)//p)
    while True:
        s = (3**r).bit_length()
        if s-r > max(gaps) and (s-j) % p == 0 and gcd(s,r) == 1:
            break
        r += p
    D = 2**s - 3**r
    # [2]F = 1 + X + (X^2-1) sum X^g
    terms = Counter({0:1,1:1})
    for n in gaps:
        terms[n+2] += 1
        terms[n] -= 1
    if sum(n>=base for n in gaps) >= 4:
        for n,c in list(terms.items()):
            terms[n+p] -= c
    terms = {n:c for n,c in terms.items() if c}
    assert max(terms)<r and len(terms)<=4*k+12
    theta = pow(2,pow(r,-1,s),D)*pow(3,(1-r*pow(r,-1,s))//s,D) % D
    # Evaluate sum over gaps using a geometric series by repeated doubling.
    def geom_pair(x,n):
        if not n:
            return 1,0
        a,b = geom_pair(x,n//2)
        y,z = a*a % D, (1+a)*b % D
        return (x*y % D, (z+y) % D) if n%2 else (y,z)
    y = theta
    L = 2
    for i in range(k):
        y += pow(theta,L+i%2,D)*geom_pair(theta**2,63*L//2)[1]
        L *= 64
    y += pow(theta,base,D)*geom_pair(pow(theta,p,D),sum(n>=base for n in gaps))[1]
    G = gcd(D,1+(theta-1)*y)
    assert G % M == 0
    # Avoid raising large integers to power S. Here 3^(d/S) < 3.
    gap, cut = largest_gap(s,r,terms)
    lifted = fold(s,r,terms,cut)
    z = sum(c*(1<<u)*3**v for c,u,v in lifted)
    upper = (3*sum(map(abs,terms.values()))) << (s-gap)
    assert 0 < abs(z) <= upper < D and z % G == 0
    print('blocks j S R G terms gap guaranteed_bits',k,j,s,r,G,len(terms),gap,
          (D//upper).bit_length()-1)


def line_example():
    gaps,_,M,p = obstruction_gaps(1,3)
    u,v,s,r = 2593,1636,532619,336045
    d = max(gaps)+1
    assert u*r-v*s==1 and (s-3)%p==(r-1)%p==0 and d<=s-r
    assert (3**r).bit_length()==s
    a,b = 2**u,3**v
    z = 1
    power = 1
    for i in range(d):
        z = b*z + ((a-b)*power if i in gaps else 0)
        power *= a
    D = 2**s-3**r
    assert 0 < z <= a**d < D and z%M==D%M==0
    print('line S R d bits(Z) bits(D) G',s,r,d,z.bit_length(),D.bit_length(),gcd(z,D))


if __name__ == '__main__':
    enumerate_words()
    many_roots(2,5)
    many_roots(2,6)
    line_example()
