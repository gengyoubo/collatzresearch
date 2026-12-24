# Tests of cross-layer identities. pure integer arithmetic.
import random, math, itertools, sys
from fractions import Fraction as Fr
from math import gcd
def cnum(w):
    S=len(w);K=sum(w);N=0;c=0
    for t,b in enumerate(w):
        if b: c+=2**t*3**(K-1-N); N+=1
    return c
def Ns(w):
    N=[0]
    for b in w: N.append(N[-1]+b)
    return N
def cyclo(d,X,Y):
    # homogenised cyclotomic Phi_d(X,Y) for d in 1,2,3
    return {1:X-Y,2:X+Y,3:X*X+X*Y+Y*Y}[d]
def bezout(a,b):
    # find u,v with u*b - v*a = 1
    for u in range(0,a+1):
        if (u*b-1)%a==0: return u,(u*b-1)//a
def test_dict(a,b,m,trials=300):
    S,K=m*a,m*b;D=2**S-3**K;P=2**a-3**b
    u,v=bezout(a,b); assert u*b-v*a==1
    bad=0;badP=0
    for _ in range(trials):
        pos=sorted(random.sample(range(S),K));w=[0]*S
        for p in pos:w[p]=1
        c=cnum(w);N=Ns(w)
        M=abs(D)
        lam=pow(2,u,M)*pow(pow(3,v,M),-1,M)%M
        zeta=pow(2,a,M)*pow(pow(3,b,M),-1,M)%M
        tot=0;totP=0;lamP=pow(2,u,abs(P))*pow(pow(3,v,abs(P)),-1,abs(P))%abs(P) if abs(P)>1 else 0
        for t in range(S):
            if w[t]:
                ph=b*t-a*N[t]; psi=(t-u*ph)//a; assert (t-u*ph)%a==0
                tot+= pow(lam,ph,M) if ph>=0 else pow(pow(lam,-1,M),-ph,M)
                tot=tot  # placeholder
                tot=(tot - (pow(lam,ph,M) if ph>=0 else pow(pow(lam,-1,M),-ph,M)) + (pow(lam,ph,M) if ph>=0 else pow(pow(lam,-1,M),-ph,M))*pow(zeta,psi,M))%M
                if abs(P)>1:
                    totP=(totP+pow(lamP,ph,abs(P)))%abs(P)
        if (c-pow(3,K-1,M)*tot)%M: bad+=1
        if abs(P)>1 and (c-pow(3,K-1,abs(P))*totP)%abs(P): badP+=1
    return bad,badP
random.seed(1)
for (a,b) in [(5,3),(8,5),(7,4),(12,7),(13,8),(11,7)]:
    for m in (1,2,3):
        print((a,b,m),'D=',2**(m*a)-3**(m*b),'P=',2**a-3**b,'fails full/Ppart:',test_dict(a,b,m))
