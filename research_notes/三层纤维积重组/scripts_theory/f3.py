import sys
from math import gcd
from fractions import Fraction
def lyndon(n):
    w=[-1]
    while w:
        w[-1]+=1
        m=len(w)
        if m==n: yield tuple(w)
        while len(w)<n: w.append(w[len(w)-m])
        while w and w[-1]==1: w.pop()
def phi(n):
    r=n;p=2;x=n
    while p*p<=x:
        if x%p==0:
            while x%p==0:x//=p
            r-=r//p
        p+=1
    if x>1:r-=r//x
    return r
SMAX=int(sys.argv[1])
Q=[1,-1,5,7,11,13,-11,-17,-23,23,47,37,-31]
obs={q:0 for q in Q}; e0={q:0.0 for q in Q}; e1={q:0.0 for q in Q}
perS=[]
for S in range(1,SMAX+1):
    a=0.0;b=0.0
    for w in lyndon(S):
        K=sum(w)
        if K==0: continue
        D=2**S-3**K
        # rotation numerators: c_t, via 2c_{t+1}=3^{w}c_t + w D
        ones=[s for s,bb in enumerate(w) if bb]
        c=sum(3**(K-1-j)*2**s for j,s in enumerate(ones))
        ct=c; cmin=abs(c)
        for t in range(S):
            ct=(3**w[t]*ct+w[t]*D)//2
            cmin=min(cmin,abs(ct))
        xmin=Fraction(cmin,abs(D))
        G=gcd(c,abs(D)); qs=D//G
        if qs in obs: obs[qs]+=1
        for q in Q:
            if (q>0)==(D>0) and abs(D)%abs(q)==0:
                e0[q]+=phi(abs(q))/abs(D)
                if xmin*abs(q)>=1: e1[q]+=phi(abs(q))/abs(D)
        if D>0:
            a+=1/D
            if xmin>=1: b+=1/D
    perS.append((S,a,b))
print("q obs naive filtered(x_min>=1/|q|)")
for q in Q: print(q,obs[q],"%.2f"%e0[q],"%.2f"%e1[q])
for S,a,b in perS:
    if S>=8: print(S,"naive %.3f  filtered %.4f"%(a,b))
