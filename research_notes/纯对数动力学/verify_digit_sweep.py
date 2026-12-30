"""Part XXXIII. Integer/rational verification, with no floating-point tests."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd
from verify_phase_bands import affine, bands, EXAMPLES


def words(n):
    return map(''.join, product('01', repeat=n))


def phases():
    count = 0
    for f in range(2, 11):
        d = 2**f
        for w in words(f):
            p, c = affine(w)
            x = -c*pow(p,-1,d) % d
            y = c*pow(d,-1,p) % p
            assert (Q(y,p)-Q(x,d)-Q(c,d*p)) % 1 == 0
            for r in range(1, f+1):
                q, a = affine(w[:r])
                if q == 1:
                    continue
                m, b = affine(w[r:])
                v = 2**(f-r)
                t = -b*pow(m,-1,v) % v
                base = Q((2**r*t*pow(q,-1,d)) % d,d)
                delta = Q(pow(d,-1,q)*a % q,q)
                assert (base+delta-Q(a,d*q)-Q(x,d)) % 1 == 0
                assert (base+delta+(Q(c,p)-Q(a,q))/d-Q(y,p)) % 1 == 0
                # (11) at B=f. The actual forward iterate is integral.
                assert (q*x+a) % 2**r == 0
                assert ((q*x+a)//2**r) % v == t
                count += 1
    print("phase decompositions",count)


def orthogonality():
    # Exact sum over roots of unity by grouping exponent differences.
    # u_f are Gaussian integers. Squared norm after summing is integral.
    count = 0
    for a in range(1,7):
        q, period = 3**a, 2*3**(a-1)
        assert len({pow(2,-f,q) for f in range(period)}) == period
        for k in (1,2,3,9,27,5,2*q):
            for size in (1,5,period-1,period,period+1,3*period+2):
                groups = {}
                energy = 0
                for f in range(7,7+size):
                    j = k*pow(2,-f,q)%q
                    u,v = (f*f+1)%7-3, (f**3+3)%11-5
                    if f%4 == 0:
                        u,v = 0,0
                    energy += u*u+v*v
                    x,y = groups.get(j,(0,0))
                    groups[j] = x+u,y+v
                lhs = q*sum(x*x+y*y for x,y in groups.values())
                rhs = q*gcd(k,q)*((size+period-1)//period)*energy
                assert lhs <= rhs
                count += 1
    print("Fourier grouped bounds",count)


def uniqueness():
    checked = 0
    for a in range(1,10):
        q = 3**a
        n = 0
        while 3*2**n < q:
            n += 1
        inv = [pow(2,-i,q) for i in range(n+1)]
        for c in range(1,q):
            assert any(3*min(c*u%q,(-c*u)%q) >= q for u in inv)
            checked += 1
        # At width 1/3 the two repeatedly separated classes 0 and q/3 fit.
        assert all(3*min((q//3)*u%q,-(q//3)*u%q) == q for u in inv)
    print("nonzero class differences",checked)


def five_ends():
    w,n = EXAMPLES[1]
    i,r = 12,12
    q,c = affine(w[i:i+r])
    assert (q,c//q,w[i+r:i+21]) == (6561,1,'011010011')
    lo,hi,den,num,_ = list(bands(w,n,True))[i]
    V = n*Q(2**len(w)-3**w.count('1'),3**w.count('1'))
    assert (lo,hi,num,den) == (226,241,19683,4096)
    assert hi-lo+V*num/den < 34
    prefixes = {}
    for pos in combinations(range(r),8):
        v = ''.join('1' if j in pos else '0' for j in range(r))
        p,b = affine(v)
        assert p == q
        if b//q == 1:
            assert b%q not in prefixes
            prefixes[b%q] = v
    assert len(prefixes) == 121
    choices = []
    for f in (14,15,17,18,21):
        good = set()
        tail = w[i+r:i+f]
        m,t = affine(tail)
        for residue,v in prefixes.items():
            p,b = affine(v+tail)
            assert (p,b) == (q*m,(q+residue)*m+2**r*t)
            y = b*pow(2,-f,p)%p
            jump = (Q(2**f*y,p)-lo) % 2**f
            if jump < 2**(f-2):
                good.add(residue)
            else:
                assert jump-(hi-lo) >= 4081
        choices.append(good)
        print("f,m,t,allowed,intersection",f,m,t,len(good),len(set.intersection(*choices)))
    assert not set.intersection(*choices)
    for j,u in enumerate((1216,2000,5348,3536,6052)):
        assert set.intersection(*(choices[:j]+choices[j+1:])) == {u}
        print("omit",j+1,u,prefixes[u])
    assert 4081*den > 849*num and V < 4
    print("initial words excluded",len(prefixes))


if __name__ == "__main__":
    phases()
    orthogonality()
    uniqueness()
    five_ends()
