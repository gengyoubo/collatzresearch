# Counterexample search for: either-or theorem (Z: exists z_t=0) or (S: exists 0<|I_t|<1, x-units)
import sys
from fractions import Fraction as F
from math import gcd
from collections import Counter
def lyndon(n):
    w=[-1]; 
    while w:
        w[-1]+=1; m=len(w)
        if m==n: yield w[:]
        while len(w)<n: w.append(w[len(w)-m])
        while w and w[-1]==1: w.pop()
def partners(a,b):
    out=[]
    for p in range(1,a+1):
        for s in (1,-1):
            if (s+b*p)%a==0:
                qp=(s+b*p)//a
                if qp>=0 and (p,qp) not in out: out.append((p,qp))
    return out
def cycle_pts(w):
    S=len(w);A=0;k=0
    for i,c in enumerate(w):
        if c: A=3*A+2**i;k+=1
    D=2**S-3**k; x0=F(A,D); xs=[x0]
    for i in range(S-1):
        x=xs[-1]; xs.append((3*x+1)/2 if w[i] else x/2)
    return xs,D,k
def test(w,p,qp,xs):
    S=len(w)
    pre=[0]
    for c in w*((2*p)//S+3): pre.append(pre[-1]+c)
    X=lambda t: xs[t%S]
    zs=[];Is=[];alt1=True;tl=True;Es=[]
    for t in range(S):
        n1=pre[t+p]-pre[t]; n2=pre[t+2*p]-pre[t]
        z=X(t)-2*F(3)**(qp-n1)*X(t+p)+F(3)**(2*qp-n2)*X(t+2*p)
        E=max(0,n1-qp,n2-2*qp); e=[0,n1-qp,n2-2*qp]
        if max(e)-min(e)>1: tl=False
        a=F(3)**(qp-n1)*X(t+p)/X(t)
        if a>=1: alt1=False
        zs.append(z);Is.append(z*F(3)**E)
    Z=any(z==0 for z in zs)
    Sm=any(0<abs(I)<1 for I in Is)
    return Z,Sm,tl,alt1,zs,Is
if __name__=="__main__":
    Smax=int(sys.argv[1])
    cnt=Counter(); ex=[]
    for S in range(2,Smax+1):
        for w in lyndon(S):
            K=sum(w)
            if K==0 or 2**S<=3**K: continue
            if w==[0,1] or w==[1,0]: continue
            g=gcd(S,K); a,b=S//g,K//g
            xs,D,_=cycle_pts(w)
            for p,qp in partners(a,b):
                pass
                Z,Sm,tl,alt,zs,Is=test(w,p,qp,xs)
                key=(tl,alt,Z,Sm); cnt[key]+=1
                if tl and alt and not Z and not Sm: ex.append((w,p,qp))
    print("Smax",Smax)
    for k,v in sorted(cnt.items()): print(" twolayer=%d a<1=%d Z=%d S=%d : %d"%(*map(int,k),v))
    print("counterexamples (twolayer & a<1 & no Z & no S):",len(ex))
    for w,p,qp in ex[:15]: print("  ",''.join(map(str,w)),len(w),sum(w),(p,qp))
