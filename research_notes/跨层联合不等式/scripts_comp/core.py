from fractions import Fraction as F
from math import gcd, log
def T(x,m,d): return (m*x+d)//2 if x&1 else x//2
def find_cycles(m,d,B,maxsteps=5000,cap=10**15):
    """all cycles (positive integers) whose minimum is <= B, primitive: gcd(x,d)=1"""
    out=[]
    for x0 in range(1,B+1):
        if gcd(x0,abs(d))!=1: continue
        x=x0; ok=False
        for _ in range(maxsteps):
            x=T(x,m,d)
            if x<x0 or x>cap or x<=0: break
            if x==x0: ok=True; break
        if ok:
            cyc=[x0]; y=T(x0,m,d)
            while y!=x0: cyc.append(y); y=T(y,m,d)
            out.append(cyc)
    return out
def word_of(cyc): return [x&1 for x in cyc]
def numerators(w,m):
    S=len(w);K=sum(w);D=2**S-m**K
    be=0;N=0
    for t,b in enumerate(w):
        if b: be=m*be+2**t
    c=[be]
    for t in range(S-1):
        v=m**w[t]*c[-1]+w[t]*D; assert v%2==0; c.append(v//2)
    return c,D,K
def classes(w,m,d):
    S=len(w); j=next(i for i in range(1,S+1) if w[-i]); rs=[]
    for v in w:
        r=next(r for r in range(2*m) if r%2==v and (r*pow(2,j,m)-d)%m==0)
        rs.append(r); j=1 if v else j+1
    return rs
def nearest_lift(x,r,M):
    # nearest point of r+M Z to rational x (ties -> smaller)
    k=(x-r)/M; import math
    lo=math.floor(k); cands=[r+M*lo, r+M*(lo+1)]
    return min(cands,key=lambda n:(abs(n-x),n))
def quantities(w,m,d):
    S=len(w); c,D,K=numerators(w,m)
    xs=[F(d*ct,D) for ct in c]
    G=gcd(abs(D),d*c[0]); Q=abs(D)//G
    G1=gcd(abs(D),c[0]); Q1=abs(D)//G1
    rs=classes(w,m,d); M=2*m
    ns=[nearest_lift(x,r,M) for x,r in zip(xs,rs)]
    e=[]
    for t in range(S):
        u=m**w[t]*ns[t]+d*w[t]-2*ns[(t+1)%S]; assert u%M==0; e.append(u//M)
    H=sum(v*v for v in e)
    # I1 energy E_0
    E=0;N=0
    pre=[0]
    for v in w: pre.append(pre[-1]+v)
    E=sum(e[j]*m**(K-pre[j+1])*2**j for j in range(S))
    assert 2*m*E==d*c[0]-D*ns[0]
    Lam=S*log(2)-K*log(m)
    xmin=min(xs,key=abs); Cmin=min(abs(v) for v in c)
    # 2-adic and 3-adic least residues of x0 (d*c0/D)
    R2=(d*c[0]*pow(D,-1,2**S))%2**S
    R3=(d*c[0]*pow(D,-1,m**K))%m**K if K>0 else 0
    return dict(S=S,K=K,D=D,G=G,Q=Q,G1=G1,Q1=Q1,H=H,E=E,Lam=Lam,xmin=xmin,Cmin=Cmin,
                xs=xs,e=e,R2=R2,R3=R3,c=c)
def lyndon(n):
    w=[-1]
    while w:
        w[-1]+=1;k=len(w)
        if k==n: yield w[:]
        while len(w)<n: w.append(w[len(w)-k])
        while w and w[-1]==1: w.pop()
