"""Task 2: real integer zeros (n<=1e8, t=0, from zeros_all.exe) vs random windows of comparable orbits.
Baseline for each zero (n,p,r): 20 integers n' in [n/2,2n] whose orbit-to-1 length L' satisfies |L'-L|<=2 (same distance of the
window end from the end of the orbit, approx.), word = first 2p parity bits."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random, math
from collections import Counter
from hlib import stats, orbit_word, BC
random.seed(99)
def olen(n):
    L=1
    while n!=1:
        n=(3*n+1)//2 if n&1 else n//2; L+=1
    return L
Z=[tuple(map(int,l.split()[1:])) for l in open('traj1e8_all.txt') if l.startswith('SZ')]
print("zeros:",len(Z), "distinct (p,r):",len(set((p,r) for _,p,r in Z)))
# exact re-verification: B n + C = 0
bad=0
for n,p,r in Z:
    w=orbit_word(n,2*p); B,C=BC(w,p,r)
    if B*n+C!=0: bad+=1
print("exact check B n + C = 0 failures:",bad)
modes=['L','W','O']
show=['n1','n2','maxabs','rng','var','ndist','ac1','even','mod3_0','pal','palc','palfrac','per','sq','perle_p']
for mode in modes:
    SD=[];SB=[]; byp=Counter()
    for n,p,r in Z:
        L=olen(n)
        SD.append(stats(orbit_word(n,2*p),p,mode,r))
        got=0; tries=0
        while got<20 and tries<20000:
            tries+=1
            m=random.randint(max(2,n//2),2*n)
            if m==n: continue
            if abs(olen(m)-L)<=2:
                SB.append(stats(orbit_word(m,2*p),p,mode,r)); got+=1
    print(f"== alpha={mode}  zeros N={len(SD)}  baseline N={len(SB)}")
    for k in show:
        a=[x[k] for x in SD]; b=[x[k] for x in SB]
        ma=sum(a)/len(a); mb=sum(b)/len(b)
        sb=math.sqrt(sum((x-mb)**2 for x in b)/(len(b)-1))
        z=(ma-mb)/(sb/math.sqrt(len(a))) if sb>0 else float('nan')
        print(f"   {k:8s} zero={ma:8.3f} base={mb:8.3f} z={z:6.1f}")
