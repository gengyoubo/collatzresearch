# Generalized weighted second difference for maps n -> (m n + c)/2 (odd), n/2 (even)
from fractions import Fraction as F
from math import gcd
def partners(a,b):
    out=[]
    for p in range(1,a+1):
        for s in (1,-1):
            if (s+b*p)%a==0:
                qp=(s+b*p)//a
                if qp>=0 and (p,qp) not in out: out.append((p,qp))
    return out
def find_cycles(m,c,LIM,cap=10**60,maxsteps=20000):
    T=lambda n:(m*n+c)//2 if n&1 else n//2
    cyc=[]
    for n0 in range(1,LIM,2):
        n=n0;path=[n0];ok=False
        for _ in range(maxsteps):
            n=T(n)
            if n==n0: ok=True;break
            if n<n0 or n>cap: break
            path.append(n)
        if ok: cyc.append(path)
    return cyc
def zvec(xs,w,m,p,qp):
    """xs: cycle points (Fractions or ints) in x-units, w word. returns list of (z,I,E,twolayer_ok,a_t)"""
    S=len(w);pre=[0]
    for c in w*((2*p)//S+3): pre.append(pre[-1]+c)
    X=lambda t: xs[t%S]
    out=[]
    for t in range(S):
        n1=pre[t+p]-pre[t]; n2=pre[t+2*p]-pre[t]
        z=F(X(t))-2*F(m)**(qp-n1)*X(t+p)+F(m)**(2*qp-n2)*X(t+2*p)
        e=[0,n1-qp,n2-2*qp];E=max(e)
        out.append(dict(z=z,I=z*F(m)**E,E=E,tl=(max(e)-min(e)<=1),a=F(m)**(qp-n1)*F(X(t+p))/F(X(t))))
    return out
def runs_neg(signs):
    """cyclic run lengths of negative entries"""
    S=len(signs)
    if all(s<0 for s in signs): return [S]
    # rotate to start after a non-negative
    k=next(i for i in range(S) if signs[i]>=0)
    r=signs[k+1:]+signs[:k+1]; out=[];cur=0
    for s in r:
        if s<0: cur+=1
        else:
            if cur: out.append(cur)
            cur=0
    if cur: out.append(cur)
    return out
def v3(x,m=3):
    x=F(x)
    if x==0: return None
    v=0;n,d=x.numerator,x.denominator
    while n%m==0: n//=m;v+=1
    while d%m==0: d//=m;v-=1
    return v
