# analyse all windows on cycles of (m n + c)/2 ; exact integers
import sys, json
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
def cycle(m,c,n0):
    T=lambda n:(m*n+c)//2 if n&1 else n//2
    xs=[n0];n=T(n0)
    while n!=n0: xs.append(n); n=T(n)
    return xs
def windows(ns,m,c):
    S=len(ns); w=[x&1 for x in ns]; K=sum(w)
    pre=[0]
    for v in w*4: pre.append(pre[-1]+v)
    res=[]
    for p in range(1,S):
        for q in range(0,p+1):
            Js=[];tl=True;alt=True
            for t in range(S):
                n1=pre[t+p]-pre[t]; n2=pre[t+2*p]-pre[t]
                e1=n1-q;e2=n2-2*q;E=max(0,e1,e2)
                J=m**E*ns[t]-2*m**(E-e1)*ns[(t+p)%S]+m**(E-e2)*ns[(t+2*p)%S]
                if max(0,e1,e2)-min(0,e1,e2)>1: tl=False
                # a_t = m^{q-n1} x_{t+p}/x_t  (x=n/c ; ratio same in n units)
                if F(m)**(q-n1)*F(ns[(t+p)%S],ns[t])>=1: alt=False
                Js.append(J)
            res.append(dict(p=p,q=q,J=Js,tl=tl,alt=alt))
    return w,K,res
if __name__=="__main__":
    out=[]
    seen=set()
    for line in open(sys.argv[1]):
        a=line.split(); m,c,S,n0=int(a[0]),int(a[1]),int(a[2]),int(a[3])
        ns=cycle(m,c,n0); assert len(ns)==S
        xs=[F(n,c) for n in ns]; b=xs[0].denominator
        key=(m,tuple(sorted(xs)))
        dup = key in seen; seen.add(key)
        w,K,res=windows(ns,m,c)
        D=2**S-m**K; g=gcd(S,K); A,B=S//g,K//g
        par=partners(A,B) if K>0 else []
        Ws=[]
        for r in res:
            p,q=r['p'],r['q']; Dp=2**p-m**q
            zeros=[t for t,J in enumerate(r['J']) if J==0]
            small=any(0<abs(F(J,c))<1 for J in r['J'])
            Ws.append(dict(p=p,q=q,Dp=Dp,gcd=gcd(D,Dp),prop=(p*K==q*S),partner=(p,q) in par,
                 tl=r['tl'],alt=r['alt'],zeros=zeros,small=small,
                 bdivDp2=(Dp!=0 and (Dp*Dp)%b==0),signs=''.join('0' if J==0 else ('+' if J*c>0 else '-') for J in r['J'])))
        out.append(dict(m=m,c=c,S=S,K=K,g=g,D=D,b=b,xsign=(1 if xs[0]>0 else -1),n0=n0,ns=ns if S<=30 else ns[:5],dup=dup,W=Ws))
    json.dump(out,open(sys.argv[2],'w'))
    print(len(out),"cycles")
