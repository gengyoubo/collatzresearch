import random, math
from fractions import Fraction
from math import gcd, log
from functools import reduce
def lcm(a,b): return a//gcd(a,b)*b
def Cs(u):
    K=len(u); out=[]
    for j in range(K):
        w=u[j:]+u[:j]; s=0; C=0
        for i in range(K):
            C+=3**(K-1-i)*2**s; s+=w[i]
        out.append(C)
    return out
def E(xs):
    P=sum(log(x) for x in xs); L=log(reduce(lcm,xs)); return P-L, P
random.seed(1)
# 1) verify x_j=C_j/D on rational cycle, and identity E(y)=E_C-(K-1)log g, gcd(all C)=g
for t in range(200):
    K=random.randint(2,30); u=[random.choice([1,1,1,2,2,3,4]) for _ in range(K)]
    S=sum(u); D=2**S-3**K
    if D<=0: continue
    C=Cs(u); x=Fraction(C[0],D)
    for j in range(K):
        assert x==Fraction(C[j],D); x=(3*x+1)/2**u[j]
    g=gcd(D,C[0]); assert reduce(gcd,C)==g
    y=[c//g for c in C]; Ey,_=E(y); EC,_=E(C)
    assert abs(Ey-(EC-(K-1)*log(g)))<1e-6
print("identities ok")
# 2) scaled cycles of 3x+Q1: E/logP, and E_C vs (K-1)logD
for K in [10,20,40,80,160]:
    r=[];r2=[]
    for t in range(40):
        while True:
            u=[random.choice([1,1,1,2,2,3,4]) for _ in range(K)]
            if 2**sum(u)>3**K: break
        S=sum(u);D=2**S-3**K;C=Cs(u);g=gcd(D,C[0])
        y=[c//g for c in C]; Ey,Py=E(y); EC,_=E(C)
        r.append(Ey/Py); r2.append(EC/((K-1)*log(D)))
    print(f"scaled K={K}: mean E/logP={sum(r)/len(r):.4f} max={max(r):.4f} | E_C/((K-1)logD) mean={sum(r2)/len(r2):.4f} max={max(r2):.4f}")
# 3) orbit segments of 3x+1 near 2^60
for K in [10,40,160]:
    r=[]
    for t in range(40):
        x=random.getrandbits(60)|1; xs=[]
        while len(xs)<K:
            xs.append(x); x=3*x+1
            while x%2==0: x//=2
        e,p=E(xs); r.append(e/p)
    print(f"orbit K={K}: mean E/logP={sum(r)/len(r):.4f} max={max(r):.4f}")
# 4) real cycles 3x+d small
for d,start in [(5,19),(5,187),(13,131),(29,3811),(-1,17)]:
    xs=[];x=start
    while True:
        xs.append(x); x=3*x+d
        while x%2==0: x//=2
        if x==start: break
    e,p=E(xs); print(f"3x+{d} cycle min {start} K={len(xs)}: E/logP={e/p:.4f}")
