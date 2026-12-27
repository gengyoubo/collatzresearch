"""Tests for note VI. Only Python's standard library and earlier notes are needed."""
from math import gcd, log, isqrt
from collections import Counter
from random import Random
from verify_diophantine import L0, linear
from verify_log_tensor import order, residues
from verify_log_theory import words, orbit_numerators


def desc(seq):
    return sum(x >= y for x, y in zip(seq, seq[1:]))


def entropy(a, size):
    c = Counter(tuple(a[i:i+size]) for i in range(len(a)-size+1))
    n=c.total()
    return sum(t/n*log(n/t) for t in c.values())/size


def rank_codes(a, s, r):
    prefix, v = 0, []
    for i,x in enumerate(a):
        v.append(i*s-r*prefix)
        prefix += x
    return v


def composition(n, total, rng):
    cuts = [0]+sorted(rng.sample(range(1,total),n-1))+[total]
    return [y-x for x,y in zip(cuts,cuts[1:])]


def rotate(a, i):
    return a[i:]+a[:i]


def proxy(a, F, H):
    """Find n with prescribed future, then choose H admissible past gaps."""
    k=len(a)
    P=sum(a)+F
    modulus=1<<P
    C=0
    pos=0
    for g in a+[1]*F:
        C=3*C+(1<<pos)
        pos+=g
    n=((modulus-C)*pow(3,-k-F,2*modulus)-modulus)%(2*modulus)+modulus
    if n%3==0:
        n+=2*modulus
    assert modulus<=n<5*modulus and n%3
    low=[]
    x=n
    for g in a+[1]*F:
        low.append(x)
        x,rem=divmod(3*x+1,1<<g)
        assert rem==0 and x%2
    back=[]
    x=n
    for _ in range(H):
        g=next(t for t in range(3,9) if ((x<<t)%9) in (4,7))
        back.append(g)
        x=((x<<g)-1)//3
        assert x%2 and x%3
    return low[:k],back[::-1]


def witness(s,r,k,seed,full=True):
    assert 0 < linear(s,r)[0] < linear(s,r)[1] < L0/r
    assert gcd(s,r)==1 and 8<=k and 20*k<r
    rng=Random(seed)
    F,H,J=4*k,5*k,14*k
    total=(3**k).bit_length()-1
    body=composition(k-1,total-isqrt(k),rng)
    z=rank_codes(body,s,r)
    core=[isqrt(k)]+rotate(body,z.index(max(z)))
    z=rank_codes(core,s,r)
    assert max(z)<k*s-total*r
    low,back=proxy(core,F,H)
    ix=sorted(range(k),key=z.__getitem__)
    assert ix==sorted(range(k),key=low.__getitem__)
    assert max(low)<8*48**k
    size=r-k-J-H
    weight=s-total-J-sum(back)
    assert weight>=size
    if full:
        middle=composition(size,weight,rng)
        b=rank_codes(middle,weight,size)
        middle=rotate(middle,b.index(min(b)))
        a=core+[1]*J+middle+back
        assert len(a)==r and sum(a)==s and order(a)[:k]==ix
        if r<=500:
            nums=orbit_numerators(s,a)
            assert ix==sorted(range(r),key=nums.__getitem__)[:k]
    else:
        # Only the two endpoints of the middle block are needed.
        assert min((k+J)*s-(total+J)*r, sum(back)*r-H*s)>max(z)
    # A single CRT computation at (F,H) projects to every smaller grid modulus.
    local=core+[1]*F+back
    rr=residues(local,F,H)
    assert [rr[i] for i in range(k)]==low
    grid=0
    for f in range(3*k,4*k+1):
        for h in range(2*k,5*k+1):
            M=(1<<f)*3**h
            assert max(low)<M
            assert desc([rr[i]%M for i in ix])==0
            grid+=1
    if r>=3**(4*k):
        assert all(3*x+1 < r for x in low)
    if full:
        zz=rank_codes(a,s,r)
        zmin=min(zz)
        depths=[divmod(t-zmin,r) for t in zz]
        scale=1+max(a for a,_ in depths)
        # Enclose 2^(-depth) in dyadic intervals and exp(lambda) by R/(R-1).
        outside=sum(1<<(scale-a) for a,_ in depths[k:])
        total=sum(1<<(scale-a-int(b!=0)) for a,b in depths)
        from fractions import Fraction
        tail=Fraction(outside*r,total*(r-1))
        print("  tail upper bound (rounded up to 1e-8)", -(-tail*10**8//1)/10**8)
    print(f"({s},{r}) k={k}: {grid} zero-descent moduli, "
          f"max proxy bits={max(low).bit_length()}, H2(core)/2={entropy(core,2):.5f}",
          f"H3(full)/3={entropy(a,3):.5f}" if full else "middle certified by endpoints")
    if k==8:
        print("  core",core,"height order",ix,"ordered proxies",[low[i] for i in ix])


def ladder_check(seq, m, factors):
    """seq consists of terminal residues, in arbitrary prescribed order."""
    k=len(seq)
    base=[x%m for x in seq]
    s0=len(set(base))
    expense=0
    for p in factors:
        digit=[(x//m)%p for x in seq]
        m*=p
        r=[x%m for x in seq]
        d=desc(r)
        changes=sum(x!=y for x,y in zip(digit,digit[1:]))
        assert changes<=p*d+p-1
        expense+=p*d+p-1
    assert len(set(seq))<=s0*(1+expense)
    assert k<=s0*(1+expense+desc(seq))


def ladder_tests():
    rng=Random(22)
    checks=0
    for s in range(5,15):
        for r in range(2,s):
            if 3**r >= 1<<s:
                continue
            for a in words(s,r):
                nums=orbit_numerators(s,a)
                if len(set(nums))<r:
                    continue
                ix=sorted(range(r),key=nums.__getitem__)
                v=residues(a,5,4)
                factors=[2]*4+[3]*3
                rng.shuffle(factors)
                for k in {r, max(2,r//2)}:
                    seq=[v[i] for i in ix[:k]]
                    ladder_check(seq,6,factors)
                    checks+=1
    print("ladder checks:",checks)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    ladder_tests()
    witness(485,306,8,71)
    witness(24727,15601,48,72)
    witness(301994,190537,72,73)
    witness(9115015689657667,5750934602875680,8,74,full=False)
