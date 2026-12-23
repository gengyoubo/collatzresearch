# double zeros on rational cycles: primitive necklaces length S, D=2^S-3^R != 0
import sys
from fractions import Fraction as F
from math import gcd
from collections import Counter
Smax=int(sys.argv[1]); mode=sys.argv[2]  # 'all' q' in 0..p ; 'rnd' q'=round(pR/S)
def necklaces(S):
    seen=set()
    for w in range(1<<S):
        b=tuple((w>>i)&1 for i in range(S))
        rots=[b[i:]+b[:i] for i in range(S)]
        m=min(rots)
        if m in seen: continue
        if len(set(rots))<S: continue  # non-primitive
        seen.add(m); yield m
def cyc_vals(b):
    S=len(b);R=sum(b);D=2**S-3**R
    # x0 = A/D where 2^S x_S = 3^R x0 + A, x_S=x0
    A=0
    for i,v in enumerate(b):
        if v: A=3*A+2**i
    x=F(A,D); xs=[]
    for i in range(S):
        xs.append(x); x = x/2 if b[i]==0 else (3*x+1)/2
    assert x==xs[0]
    return xs,D
stats=Counter(); examples=[]
for S in range(2,Smax+1):
    for b in necklaces(S):
        R=sum(b); 
        if 2**S==3**R: continue
        xs,D=cyc_vals(b)
        Q=xs[0].denominator
        if Q==1: Q=max(x.denominator for x in xs)
        for t in range(S):
            zs=[]
            for p in range(1,S//2+1):   # 2p<=S
                N0=sum(b[(t+i)%S] for i in range(p)); N1=sum(b[(t+p+i)%S] for i in range(p))
                qs = range(p+1) if mode=='all' else [round(p*R/S)]
                for qq in qs:
                    z=xs[t]-2*F(3)**(qq-N0)*xs[(t+p)%S]+F(3)**(2*qq-N0-N1)*xs[(t+2*p)%S]
                    if z==0: zs.append((p,qq))
            ps=set(p for p,_ in zs)
            stats[('zero',D>0,Q==1)]+=len(zs)
            if len(ps)>=2:
                stats[('double',D>0,Q==1)]+=1
                if len(examples)<400: examples.append((S,''.join(map(str,b)),t,xs[t],D,zs))
print(stats)
for e in examples:
    if e[4]>0 or e[3].denominator==1: print(e)
print('--- some D<0 rational')
k=0
for e in examples:
    if e[4]<0 and e[3].denominator>1 and k<15: print(e); k+=1
