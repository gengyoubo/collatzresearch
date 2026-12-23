# E4: SML-type families. w(n)=u^n v (det(u,v)=+-1 so (|u|,k_u) is a Farey partner of (S(n),K(n)) for all n)
# Also u^n v u^(n+1) v (det=2). For fixed offset j from the end, G_j(n)=4^p D(n) z_{S-j}(n). BM over Q.
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from math import gcd
from core import zvec
def chris(S,K): return [((i+1)*K)//S-(i*K)//S for i in range(S)]
def cyc_pts(w,m=3):
    S=len(w);A=0;k=0
    for i,c in enumerate(w):
        if c: A=m*A+2**i;k+=1
    D=2**S-m**k; xs=[F(A,D)]
    for i in range(S-1):
        x=xs[-1]; xs.append((m*x+1)/2 if w[i] else x/2)
    return xs,D
def BM(s):
    # Berlekamp-Massey over Q; returns connection poly C (C[0]=1) and L
    C=[F(1)];B=[F(1)];L=0;mm=1;b=F(1)
    for n in range(len(s)):
        d=s[n]+sum(C[i]*s[n-i] for i in range(1,L+1))
        if d==0: mm+=1;continue
        T=C[:]; coef=d/b
        C=C+[F(0)]*(len(B)+mm-len(C))
        for i in range(len(B)): C[i+mm]-=coef*B[i]
        if 2*L<=n: L=n+1-L;B=T;b=d;mm=1
        else: mm+=1
    return C[:L+1],L
def rot_eq(a,b):
    return len(a)==len(b) and any(a[i:]+a[:i]==b for i in range(len(a)))
fams={
 'u=chris(2,1),v=chris(3,2)':(chris(2,1),chris(3,2)),
 'u=chris(5,3),v=chris(2,1)':(chris(5,3),chris(2,1)),
 'u=chris(8,5),v=chris(3,2)':(chris(8,5),chris(3,2)),
}
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 24
for name,(u,v) in fams.items():
    p,qp=len(u),sum(u); det=len(u)*sum(v)-len(v)*sum(u)
    print("== family u^n v,",name,"u=",''.join(map(str,u)),"v=",''.join(map(str,v)),"det=",det,"window (p,q')=",(p,qp))
    for kind in ('u^n v','u^n v u^(n+1) v'):
        res={}
        chrisok=True
        for n in range(1,NMAX+1):
            w=u*n+v if kind=='u^n v' else u*n+v+u*(n+1)+v
            S,K=len(w),sum(w)
            if kind=='u^n v' and not rot_eq(w,chris(S,K)): chrisok=False
            xs,D=cyc_pts(w)
            r=zvec(xs,w,3,p,qp)
            for j in range(1,2*p+len(v)+p+1):
                t=S-j
                if t<0: res.setdefault(j,[]).append((n,None,None)); continue
                z=r[t]['z']
                res.setdefault(j,[]).append((n,4**p*D*z, z))
        print("  [%s] (u^n v is a rotation of Christoffel word of (S,K) for all n: %s)"%(kind,chrisok) if kind=='u^n v' else "  [%s]"%kind)
        for j,seq in res.items():
            s=[g for (n,g,z) in seq if n>=(j+2*p)//p+2]   # stable range
            C,L=BM(s)
            # verify recurrence on whole stable seq
            ok=all(sum(C[i]*s[k-i] for i in range(L+1))==0 for k in range(L,len(s)))
            zeros=[n for (n,g,z) in seq if z==0]
            nz=sum(1 for (n,g,z) in seq if z is not None)
            signs=''.join('.' if z is None else '+' if z>0 else '-' if z<0 else '0' for (n,g,z) in seq)
            # char poly roots check: x^L + C1 x^{L-1}+...
            cp=[C[i] for i in range(L+1)]
            def ev(x): return sum(cp[i]*F(x)**(L-i) for i in range(L+1))
            cands=[2**p,3**qp,1,2**(2*p),3**(2*qp),2**p*3**qp,4**p,6**p]
            roots=[c for c in sorted(set(cands)) if ev(c)==0]
            if j<=3 or j%max(1,p)==0 or zeros or L>2:
                print("    j=%2d  BM order L=%d verified=%s roots among {2^p,3^q',...}: %s  zeros n=%s  signs(n=1..)=%s"%(j,L,ok,roots,zeros,signs))
