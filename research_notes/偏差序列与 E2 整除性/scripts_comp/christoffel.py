"""Task 4: Christoffel / mechanical words and single swaps.
For each (p,r): (a) doubled lower Christoffel word of slope r/p (period p, r ones);
(b) all length-2p factors of mechanical words of slope 1/log2(3);
(c) all single adjacent swaps (10<->01, i.e. one h_j -> h_j +-1) of (a),(b).
Report v_P-type divisibility: ord = largest e in {0,1,2} with P^e | C (in Z[1/3]), where P=|2^p-3^r|."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
from fractions import Fraction as F
from collections import Counter
from hlib import BC, all_mechanical, LOG23
def ordP(w,p,r):
    B,C=BC(w,p,r); P=abs(2**p-3**r)
    num=C.numerator  # denominator is a power of 3, coprime to P
    if num==0: return 9
    e=0
    while e<2 and num%P==0: num//=P; e+=1
    return e
def christoffel(p,r):
    # lower Christoffel word: w_k = floor((k+1)r/p)-floor(kr/p)
    return [((k+1)*r)//p-(k*r)//p for k in range(p)]
def swaps(w):
    out=[]
    for i in range(len(w)-1):
        if w[i]!=w[i+1]:
            v=w[:]; v[i],v[i+1]=v[i+1],v[i]; out.append(v)
    return out
wins=[(5,3),(8,5),(11,7),(13,8),(16,10),(19,12),(21,13),(24,15),(27,17),(30,19),(41,26),(46,29),(53,34),(84,53)]
for p,r in wins:
    P=abs(2**p-3**r)
    ch=christoffel(p,r); dch=ch+ch
    rows=[]
    o=ordP(dch,p,r)
    sw=Counter(ordP(v,p,r) for v in swaps(dch))
    mech=all_mechanical(2*p,LOG23)
    mo=Counter(ordP(w,p,r) for w in mech)
    msw=Counter(); nsw=0
    for w in mech:
        for v in swaps(w): msw[ordP(v,p,r)]+=1; nsw+=1
    # rotations of the doubled Christoffel (all are doubled periodic words with r ones per period)
    rot=Counter(ordP((ch[i:]+ch[:i])*2,p,r) for i in range(p))
    print(f"(p,r)=({p},{r}) |P|={P} delta={p-r*LOG23:+.4f}: doubledChr ord={o}; its {p} rotations ord={dict(rot)}; "
          f"single swaps of doubledChr ord={dict(sw)}; {len(mech)} mech(log2 3) factors ord={dict(mo)}; {nsw} swaps of them ord={dict(msw)}")
