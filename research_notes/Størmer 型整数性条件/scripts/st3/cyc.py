import math, sys
from math import gcd
PR=[p for p in range(2,98) if all(p%q for q in range(2,int(p**.5)+1))]
def smooth(n,P=97):
    n=abs(n)
    if n==0: return False
    for p in PR:
        if p>P: break
        while n%p==0: n//=p
    return n==1
def Pplus(n):
    n=abs(n);best=1;p=2
    while p*p<=n:
        while n%p==0: best=p;n//=p
        p+=1
    return max(best,n) if n>1 else best
def T(x,a,d):
    y=a*x+d
    while y%2==0: y//=2
    return y
def cycles(a,d,N,maxit=2000):
    seen=set();res=[]
    for x0 in range(-N if d<0 else 1, N+1,2) if False else range(1,N+1,2):
        if x0%3==0 and a==3: pass
        x=x0;path=[]
        for _ in range(maxit):
            if abs(x)>10**30: break
            path.append(x)
            x=T(x,a,d)
            if x in path:
                c=path[path.index(x):]
                key=min(c)
                if key not in seen:
                    seen.add(key);res.append(c)
                break
            if x in seen: break
    return res
def report(a,d,N,P=97,show=True):
    out=[]
    for c in cycles(a,d,N):
        if gcd(min(c),d)!=1 and d not in (1,-1): continue  # primitive only
        K=len(c)
        sm=[smooth(x,P) for x in c]
        bothpairs=sum(1 for i in range(K) if sm[i] and sm[(i+1)%K])
        out.append((a,d,K,min(c),max(c),sum(sm),bothpairs))
    return out
if __name__=="__main__":
    rows=[]
    rows+=report(3,1,10**4)
    rows+=report(3,-1,10**4)  # 3x-1 positive version = negative 3x+1
    rows+=report(5,1,10**3)
    rows+=report(181,1,200)
    for d in [5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,49,53,55,59,61,65,67,71,73,77,79,83,85,89,91,95,97,101,103,107,109,113,115,119,121,125,127,131,133,137,139,143,145,149,151,155,157,161,163,167,169,173,175,179,181,185,187,191,193,197,199,203,205,209,211,215,217,221,223,227,229,233,235,239,241,245,247,251,253,257,259,263,265,269,271,275,277,281,283,287,289,293,295,299,301,305,307,311,313,317,319,323,325,329,331,335,337,341,343,347,349,353,355,359,361,365,367,371,373,377,379,383,385,389,391,395,397,401,403,407,409,413,415,419,421,425,427,431,433,437,439,443,445,449,451,455,457,461,463,467,469,473,475,479,481,485,487,491,493,497,499]:
        rows+=report(3,d,3000)
    import collections
    tot=collections.Counter()
    for r in rows:
        a,d,K,mn,mx,ns,bp=r
        tot['cyc']+=1; tot['K']+=K; tot['smooth']+=ns; tot['bothpairs']+=bp
        if bp<K: tot['cyc_with_nonsmoothpair']+=1
        if bp>0: tot['cyc_with_smoothpair']+=1
        if ns==0: tot['cyc_no_smooth']+=1
        if (a,d) in [(3,1),(3,-1),(5,1),(181,1)] or (d in (5,7,13,17,29,31,41,47,131,187,347) ) :
            print(r)
    print(dict(tot))
