import math, collections, numpy as np
cyc=[l.split()[1:] for l in open('all.txt') if l.startswith('C')]
obs=collections.Counter(int(c[0]) for c in cyc)
obsS=collections.defaultdict(list)
for c in cyc: obsS[int(c[0])].append(int(c[1]))
L2,L3=math.log(2),math.log(3)
def E(d,Smax,bins=None):
    ad=abs(d); tot=0.0; parts=collections.Counter()
    phi=1.0
    n=ad; p=2
    while p*p<=n:
        if n%p==0:
            phi*=1-1/p
            while n%p==0:n//=p
        p+=1
    if n>1: phi*=1-1/n
    for S in range(1,Smax+1):
        Ks=np.arange(1,S) if True else None
        a=pow(2,S,ad) if ad>1 else 0
        for K in range(1,S):
            if d>0 and K*L3>=S*L2: break
            if d<0 and K*L3<=S*L2: continue
            if ad>1 and (a-pow(3,K,ad))%ad: continue
            # log|D|
            if d>0: lD=S*L2+math.log1p(-math.exp(K*L3-S*L2))
            else:   lD=K*L3+math.log1p(-math.exp(S*L2-K*L3))
            lN=math.lgamma(S+1)-math.lgamma(K+1)-math.lgamma(S-K+1)-math.log(S)
            t=math.exp(lN+math.log(ad)-lD)
            if t>1: t=1  # at most... cap? (m=1 means every necklace)
            t=math.exp(lN) if abs(lD-math.log(ad))<1e-9 else t*phi
            tot+=t; parts[1<<(S.bit_length())]+=t
    return tot,parts
import random
random.seed(1)
sample=[5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,49,53,55,59,61,65,67,71,73,77,79,83,85,89,91,95,97]
rows=[]
for d in sample+[-x for x in sample]+[1,-1]:
    e,parts=E(d,400)
    rows.append((d,obs[d],e))
for r in rows: print("%5d obs=%3d pred(S<=400)=%.2f"%r)
po=sum(r[1] for r in rows); pp=sum(r[2] for r in rows)
print("total obs",po,"pred",pp)
for d in (5,7,-5):
    for Sm in (100,400,1600):
        print(d,Sm,"%.3f"%E(d,Sm)[0])
