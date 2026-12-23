"""Task 2b: same as traj_h.py but baseline matched on (n1,n2) exactly: n' in [n/2,2n], first-2p window has the same
(n1,n2) and the orbit has not reached 1 within the window (L'>=2p+1).  Also reports per-(p,r) group sizes."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random, math
from collections import Counter
from hlib import stats, orbit_word
random.seed(5)
Z=[tuple(map(int,l.split()[1:])) for l in open('traj1e8_all.txt') if l.startswith('SZ')]
print("per (p,r):",sorted(Counter((p,r) for _,p,r in Z).items()))
def win(m,p):
    w=[];x=m
    for _ in range(2*p):
        if x==1: return None
        b=x&1; w.append(b); x=(3*x+1)//2 if b else x//2
    return w
show=['maxabs','rng','var','ndist','ac1','even','mod3_0','palfrac','per','sq']
for mode in ('L','O'):
    SD=[];SB=[];miss=0
    for n,p,r in Z:
        w=orbit_word(n,2*p); n1,n2=sum(w[:p]),sum(w[p:])
        got=0
        for _ in range(4000):
            m=random.randint(max(2,n//2),2*n)
            if m==n: continue
            v=win(m,p)
            if v and sum(v[:p])==n1 and sum(v[p:])==n2:
                SB.append(stats(v,p,mode,r)); got+=1
                if got==10: break
        if got: SD.append(stats(w,p,mode,r))  # keep only zeros with a baseline
        else: miss+=1
    print(f"== alpha={mode} zeros used={len(SD)} (no match: {miss}) baseline={len(SB)}")
    for k in show:
        a=[x[k] for x in SD]; b=[x[k] for x in SB]; ma=sum(a)/len(a); mb=sum(b)/len(b)
        sb=math.sqrt(sum((x-mb)**2 for x in b)/(len(b)-1))
        print(f"   {k:8s} zero={ma:8.3f} base={mb:8.3f} z={(ma-mb)/(sb/math.sqrt(len(a))):6.1f}")
