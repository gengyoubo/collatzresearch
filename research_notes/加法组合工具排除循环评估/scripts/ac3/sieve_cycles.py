import math, random, sys
from collections import Counter

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR = primes_upto(5000)

def step(a,c,x):
    y=a*x+c
    while y%2==0: y//=2
    return y

def odd_cycle_from(a,c,x0,lim=10**30,maxit=200000):
    # return canonical odd cycle reached from x0 (odd), or None
    x=x0 if x0%2 else x0
    seen={}
    for i in range(maxit):
        if abs(x)>lim: return None
        if x in seen:
            cyc=[];y=x
            while True:
                cyc.append(y); y=step(a,c,y)
                if y==x: break
            return cyc
        seen[x]=i; x=step(a,c,x)
    return None

def find_cycles(a,c,xmax):
    out={}
    for x0 in range(1, xmax, 2):
        if math.gcd(x0,c)!=1 and c not in (1,-1): pass
        cy=odd_cycle_from(a,c,x0)
        if cy is None: continue
        key=min(cy,key=abs)
        if key not in out:
            # rotate to start at key
            i=cy.index(key); out[key]=cy[i:]+cy[:i]
    return list(out.values())

def occ_stats(X,p):
    cnt=Counter(x%p for x in X)
    K=len(X)
    occ=len(cnt)
    exp_occ=p*(1-(1-1/p)**K)
    var=sum((cnt.get(r,0)-K/p)**2 for r in range(p))
    return occ,exp_occ,var

def analyse(name,a,c,X,Q=None):
    K=len(X); xs=[abs(x) for x in X]
    xmin,xmax=min(xs),max(xs)
    if Q is None: Q=int(min(4000,max(10,math.isqrt(xmax))))
    ps=[p for p in PR if p<=Q]
    # large sieve LHS restricted to primes: sum_p p*sum_a (Z(p,a)-Z/p)^2 <= (N+Q^2) Z
    lhs=0; small_def=[]; defic_vs_rand=[]
    for p in ps:
        occ,eo,var=occ_stats(X,p)
        lhs+=p*var
        if p<=min(K,200):
            if occ<p: small_def.append((p,occ))
        defic_vs_rand.append((p,occ,eo))
    rhs=(xmax+Q*Q)*K
    # random comparison: random sets of K odd integers in [xmin,xmax] not div by 3 (if 3∤c)
    rl=[]
    for t in range(5):
        R=set()
        while len(R)<K:
            r=random.randrange(xmin,xmax+1)|1
            if a==3 and r%3==0: continue
            R.add(r)
        R=list(R); l=0
        for p in ps:
            l+=p*occ_stats(R,p)[2]
        rl.append(l)
    # occupancy deficiency summary for primes in (5, K]
    mid=[(p,o,e) for (p,o,e) in defic_vs_rand if 5<p<=K]
    z=0
    if mid:
        # mean (occ-exp)/sqrt(p)
        z=sum((o-e) for p,o,e in mid)/len(mid)
    print(f"{name}: K={K} xmin={xmin} xmax={xmax} log2(xmax/xmin)={math.log2(xmax/xmin):.2f} "
          f"log2ratio/sqrtK={math.log2(xmax/xmin)/math.sqrt(K):.3f} K^2/xmax={K*K/xmax:.3g}")
    print(f"   Q={Q} LS ratio LHS/RHS={lhs/rhs:.4f}  random-set ratios={[round(r/rhs,4) for r in rl]}")
    print(f"   primes p<=min(K,200) with occupancy<p: {small_def[:12]}{' ...' if len(small_def)>12 else ''}")
    print(f"   mean(occ - random_expected) over 5<p<=K: {z:.3f}  (#primes {len(mid)})")
    return dict(K=K,xmin=xmin,xmax=xmax)

random.seed(1)
cases=[]
# multiplier filter
cases.append(("5x+1 {1,3}",5,1,[1,3]))
cases.append(("5x+1 {13,33,83}",5,1,[13,33,83]))
cases.append(("5x+1 {17,43,27}",5,1,[17,43,27]))
cases.append(("181x+1 {27,611}",181,1,[27,611]))
cases.append(("181x+1 {35,99}",181,1,[35,99]))
cases.append(("3x-1 {5,7}",3,-1,[5,7]))
cases.append(("3x-1 17-cycle",3,-1,[17,25,37,55,41,61,91]))
for nm,a,c,X in cases: analyse(nm,a,c,X)

for d,lim in [(13,2000),(5,2000),(1699,30000),(-467,30000),(-17,3000),(-1,3000)]:
    cys=find_cycles(3,d,lim)
    cys.sort(key=len,reverse=True)
    print(f"\n3x+{d}: {len(cys)} cycles, odd lengths {[len(c) for c in cys]}")
    for cy in cys[:3]:
        if len(cy)>=2: analyse(f"3x+{d} min={min(cy,key=abs)}",3,d,cy)
