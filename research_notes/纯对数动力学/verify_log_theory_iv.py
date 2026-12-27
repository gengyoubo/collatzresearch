"""Checks for log_theory_iv.md. Run with python -B verify_log_theory_iv.py."""
from math import log, exp, expm1, fsum, sqrt, gcd
from collections import Counter
from fractions import Fraction as F
from random import Random
from verify_diophantine import linear, L0
from verify_log_theory import (
    L, words, profile, height_trace, band_count, partial_products, span
)


def compare(x, y):
    """Certify product signs using leading bits, falling back to full products."""
    a,b = x
    c,d = y
    u = max(0, max(a.bit_length(), b.bit_length())-160)
    v = max(0, max(c.bit_length(), d.bit_length())-160)
    m,n,p,q = a>>u, b>>u, c>>v, d>>v
    if m*q > (n+1)*(p+1):
        return 1
    if (m+1)*(q+1) < n*p:
        return -1
    diff = a*d-b*c
    return (diff>0)-(diff<0)


def certificate(s, r):
    """Upper bound on the theorem's sufficient criterion, with rational rounding."""
    assert r > 1 and gcd(s, r) == 1
    b = pow(s, -1, r)
    lo, hi = linear(s, r)
    assert lo > 0 and b*hi < L0
    x = F(1 << s, 3**r)
    return x*(x**3*(1+(r-b)*hi/L0)/(1-b*hi/L0)-1)


def majorization_tests():
    rng = Random(20261227)
    for s,r in [(8,5), (27,17), (65,41), (485,306), (24727,15601), (301994,190537)]:
        # At large indices avoid expanding 2**s and 3**r for the sufficient test.
        b = pow(s, -1, r)
        lo, hi = linear(s,r)
        assert 0 < lo < hi < 1 and b*hi < L0
        x = 1/(1-hi)
        bound = x*(x**3*(1+(r-b)*hi/L0)/(1-b*hi/L0)-1)
        if r < 1000:
            bound = certificate(s,r)
        assert (bound < 1) == (s != 27)
        print("criterion",s,r,f"{float(bound):.9g}")
        if r > 306:
            continue
        den = (1 << s)-3**r
        ref = tuple((j+1)*s//r-j*s//r for j in range(r))
        baseline = list(partial_products(profile(s,ref)[0],den))
        packed = list(partial_products(profile(s,(1,)*(r-1)+(s-r+1,))[0],den))
        trials = set()
        if r <= 5:
            trials.update(words(s,r))
        else:
            for _ in range(24):
                pos = [0] + sorted(rng.sample(range(1,s),r-1)) + [s]
                trials.add(tuple(y-x for x,y in zip(pos,pos[1:])))
            for j in range(r):
                if ref[j] > 1:
                    shifted = list(ref)
                    shifted[j] -= 1
                    shifted[j-1] += 1
                    trials.add(tuple(shifted))
        for a in trials:
            terms = list(partial_products(profile(s,a)[0],den))
            strict = int(a not in (ref[j:]+ref[:j] for j in range(r)))
            for top,x,bot in zip(packed[:-1],terms[:-1],baseline[:-1]):
                assert compare(top,x)>=0 and compare(x,bot)>=strict
        print(" exact partial products:",len(trials))


def trace_two(s, r, h):
    d = gcd(s,r)
    u, q = s//d, r//d
    assert 3*q < 2*u < 4*q and h < 2*q
    if h < q-1:
        return 0
    a = d*(h-q+1)
    edges = d*max(0,h-u+1)
    assert a >= 2*edges
    return q * (1 << (a-2*edges)) * 3**edges


def entropy_tests():
    checks = 0
    for r in range(2,17):
        for s in range(3*r//2+1,2*r):
            q = r//gcd(s,r)
            for h in range(q-2,2*q):
                assert trace_two(s,r,h)==height_trace(s//gcd(s,r),q,r,h)
                checks += 1
    print("exact trace checks:",checks)
    for s,r in [(27,17),(65,41),(485,306),(24727,15601),(301994,190537)]:
        assert gcd(s,r)==1 and 0 < linear(s,r)[0] < linear(s,r)[1] < L0/r
        h=2*r-1
        c=trace_two(s,r,h)-trace_two(s,r,h-1)
        assert c==r*2**(2*s-3*r)*3**(2*r-s-1)
        if r <= 41:
            assert c == band_count(s,r,h)
        print("log N(2L)/R",s,r, f"{log(c)/r:.9f}",c if r<=41 else "")
    print("limit",L+(2-log(3)/L)*log(.75))


def entropy(data):
    counts=Counter(data)
    return fsum(c/len(data)*log(len(data)/c) for c in counts.values())


def block_test():
    a = [2-int((i%4==0) or (i%14 in (1,9))) for i in range(28)]
    r,s=len(a),sum(a)
    assert (s,r)==(45,28)
    num,eps,_=profile(s,a)
    y=[log(x/((1<<s)-3**r)) for x in num]
    V=[fsum((y[(i-k)%r]-y[i])**2 for i in range(r))/r for k in range(r)]
    B=[2*V[1]+2*V[k]-V[(k-1)%r]-V[(k+1)%r] for k in range(r)]
    eta=-expm1(-max(eps))
    def energies(w):
        u={0:1,**{k:-x for k,x in w.items()}}
        assert sum(u.values())==0
        T=-0.5*fsum(x*z*B[(k-h)%r] for k,x in u.items() for h,z in u.items())
        err=eta*sum(abs(x)*sqrt(V[k]) for k,x in w.items())
        lo=max(0,sqrt(max(0,T))-err)/L
        hi=(sqrt(max(0,T))+err)/L
        rms=sqrt(fsum(sum(x*a[i-k] for k,x in u.items())**2 for i in range(r))/r)
        assert lo-1e-10 <= rms <= hi+1e-10
        return rms, hi
    for k in range(1,r):
        energies({k:1})
    rms,hi=energies({4:1,14:1,18:-1})
    assert rms==0
    def H(k):
        return entropy([tuple((a+a)[i:i+k]) for i in range(r)])
    single=min(entropy([(a[i],a[i-k]) for i in range(r)])-H(1) for k in range(1,19))
    print("nonbalanced example: W, H18, H19-H18, best one-lag conditional entropy")
    print(span(y),H(18),H(19)-H(18),single)
    upper=7*hi**2+log(1+2*exp(-7)/(1-exp(-21)))
    print("height-only RMS bound, entropy bound at t=7:",hi,upper)
    assert upper < 0.016 and single>0.39
    samples = [[1 if i in sites else 2 for i in range(12)]
               for sites in ({0,1,4,6}, {0,1,3,7})]
    energy = [[sum((x[i]-x[i-k])**2 for i in range(12)) for k in range(12)]
              for x in samples]
    assert energy[0] == energy[1]
    h4 = [entropy([tuple((x+x)[i:i+4]) for i in range(12)]) for x in samples]
    print("identical gap energies, different H4:",h4)
    assert abs(h4[0]-h4[1])>0.23


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    majorization_tests()
    entropy_tests()
    block_test()
