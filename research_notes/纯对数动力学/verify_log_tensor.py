"""Integer-only tests of the ordered exterior-square and CRT bounds."""
from math import gcd
from fractions import Fraction as F
from random import Random
from collections import Counter
from verify_log_theory import words, partial_products, orbit_numerators
from verify_diophantine import linear, L0


def residues(gaps, f, g):
    """Future f binary steps and past g odd-to-odd steps."""
    r = len(gaps)
    p, q = 2**f, 3**g
    crt = pow(p, -1, q)
    ans = []
    for i in range(r):
        a = k = u = 0
        while a < f:
            u -= (1 << a)*pow(3, -k-1, p)
            a += gaps[(i+k)%r]
            k += 1
        a = v = 0
        for k in range(g):
            a += gaps[(i-k-1)%r]
            v += 3**k*pow(2, -a, q)
        ans.append(u%p+p*((v-u%p)*crt%q))
    return ans


def order(a):
    s, r = sum(a), len(a)
    assert gcd(s,r)==1
    b = pow(s,-1,r)
    assert linear(s,r)[0]>0 and linear((s*b-1)//r,b)[1]<0
    t = 0
    ranks = []
    for i,v in enumerate(a):
        ranks.append(i*s-r*t)
        t += v
    return sorted(range(r),key=ranks.__getitem__)


def data(s,r):
    ref = tuple((j+1)*s//r - j*s//r for j in range(r))
    den = (1<<s)-3**r
    return list(partial_products(orbit_numerators(s,ref),den)),den


def lifts(res, mod):
    u = res[0]+((3-res[0]+mod-1)//mod)*mod
    result = [u]
    for i in range(1,len(res)):
        result.append(result[-1]+1+(res[i]-res[i-1]-1)%mod)
    return result


def check(a,f,g,ref,den):
    s,r=sum(a),len(a)
    mod=2**f*3**g
    ix=order(a)
    allr=residues(a,f,g)
    res=[allr[i] for i in ix]
    floor=lifts(res,mod)
    # No orbit numerator of the test word enters these three filters.
    independent=[3+(x-3)%mod for x in res]
    weak=independent.copy()
    for i in range(1,r):
        weak[i]=max(weak[i],weak[i-1]+2)
    def budget(bounds):
        t=b=1
        for x in bounds:
            t*=3*x+1
            b*=3*x
        return t*3**r < b*(1<<s)
    basic=budget(independent)
    sorted_only=budget(weak)
    ordered=budget(floor)
    first=None
    for j,((t,b),(v,w)) in enumerate(zip(partial_products(floor,1),ref),1):
        if t*w < b*v:
            first=j
            break
    # Independent exact checks on the rational orbit.
    nums=orbit_numerators(s,a)
    assert ix == sorted(range(r), key=nums.__getitem__)
    Q=den//gcd(nums[0],den)
    assert all(den//gcd(n,den)==Q for n in nums)
    assert all((n-den*x)%mod==0 for n,x in zip(nums,allr))
    assert all((nums[j]-nums[i])*Q >= den*(1+(Q*(allr[j]-allr[i])-1)%mod)
               for i,j in zip(ix,ix[1:]))
    assert Q > 1  # check of these particular test sets, not used by the filters
    assert not basic or sorted_only
    assert not sorted_only or ordered
    assert not basic or ordered
    assert not ordered or first is not None
    return (basic,sorted_only,ordered,first is not None), first, res, floor, Q


def samples(s,r,count):
    rng=Random(2765)
    for _ in range(count):
        cuts=[0]+sorted(rng.sample(range(1,s),r-1))+[s]
        yield tuple(y-x for x,y in zip(cuts,cuts[1:]))


def experiment(s,r,cases,pairs):
    ref,den=data(s,r)
    b=pow(s,-1,r)
    lam=linear(s,r)[1]
    # Test condition of IV with exact rational upper bounds.
    z=F(1<<s,3**r)
    assert b*lam<L0 and z*(z**3*(1+(r-b)*lam/L0)/(1-b*lam/L0)-1)<1
    for f,g in pairs:
        stats=Counter()
        example=None
        for a in cases:
            outcomes,j,res,floor,Q=check(a,f,g,ref,den)
            stats.update(i for i,flag in enumerate(outcomes) if flag)
            if not outcomes[2] and outcomes[3] and example is None:
                example=(a,j,res,floor,Q)
        print((s,r),f,g,len(cases),[stats[i] for i in range(4)])
        if example and r<=41:
            print("witness",example)


def valley_family():
    # Five-peak blocks b=(1,1,1,1,4), a=(positive composition,1).
    # Pair each block with a complementary block so the total drift is positive.
    from itertools import combinations
    count = 0
    for total in (12,13):
        for cuts in combinations(range(1,total),3):
            aa=[y-x for x,y in zip((0,)+cuts,cuts+(total,))]+[1]
            aa += [1,1,1,22-total,1]
            bb=[1,1,1,1,4]*2
            gaps=tuple(t for a,b in zip(aa,bb) for t in ([1]*(a-1)+[1+b]))
            s,r=sum(gaps),len(gaps)
            assert (1<<s)>3**r
            D=(1<<s)-3**r
            N=orbit_numerators(s,gaps)
            assert all((N[sum(aa[:i])]+D)%9==0 for i in (0,5))
            assert all((N[sum(aa[:i])]+D)%3 for i in range(10) if i%5)
            count+=1
    print("five-peak blocks:",count)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    experiment(8,5,list(words(8,5)),[(1,1),(2,1),(2,2),(3,2)])
    experiment(65,41,list(samples(65,41,300)),[(3,2),(4,2),(4,3),(5,3),(6,3),(5,4),(7,4)])
    valley_family()
