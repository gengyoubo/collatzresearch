import sys, math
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
def cD(w,m=3):
    S=len(w);K=sum(w);c=0;j=0
    for s,b in enumerate(w):
        if b: c=c*m+... if False else c
    # direct
    ones=[s for s,b in enumerate(w) if b]
    c=sum(m**(K-1-j)*2**s for j,s in enumerate(ones))
    return c,2**S-m**K,S,K
def primes(N):
    return [p for p in range(5,N+1) if all(p%q for q in range(2,int(p**.5)+1))]
SMAX=int(sys.argv[1])
fails=0;tot=0
# cocycle check
import random
random.seed(1)
for _ in range(2000):
    u=tuple(random.randint(0,1) for _ in range(random.randint(1,9)))
    v=tuple(random.randint(0,1) for _ in range(random.randint(1,9)))
    cu,_,Su,Ku=cD(u);cv,_,Sv,Kv=cD(v);cw,_,_,_=cD(u+v)
    if cw!=3**Kv*cu+2**Su*cv: fails+=1
print("cocycle fails",fails)
PR=primes(50)
stats={}
expect1=0.0; obs1=[]
defect_fail=0; integ=[]
for S in range(1,SMAX+1):
    passN={N:0 for N in (5,13,50)}; nD=0
    for w in lyndon(S):
        if sum(w)==0: continue
        c,D,S_,K=cD(w)
        G=gcd(c,abs(D)); qs=D//G
        tot+=1
        # a x b defect
        y=(c*pow(D,-1,2**S))%2**S
        r=Fraction(c,D); Delta=r-y
        mm=Delta*D/2**S
        if mm.denominator!=1 or (int(mm)-c*pow(2,-S,abs(D)))%abs(D)!=0: defect_fail+=1
        if Delta==0: integ.append((w,qs,int(r)))
        if abs(qs)==1: obs1.append((''.join(map(str,w)),qs))
        if D>0:
            expect1+=1/D
            if w!=(0,1):
                nD+=1
                for N in passN:
                    ok=all(not(D%p==0) or (c%p**(lambda e:e)(max(e for e in range(40) if D%p**e==0))==0) for p in PR if p<=N)
                    if ok: passN[N]+=1
    if nD: print(S,"D>0 nontriv",nD,"pass frac Σ<=5,13,50:",*["%.3f"%(passN[N]/nD) for N in (5,13,50)])
print("total words",tot,"defect identity fails",defect_fail)
print("Delta==0 words",integ)
print("|q_s|=1:",obs1)
print("heuristic expected # D>0 words with D|c, sum 1/D over Lyndon words:",expect1)
