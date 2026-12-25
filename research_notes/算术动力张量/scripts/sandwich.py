import numpy as np, math, itertools
from math import comb, log2, gcd

print("="*80)
print("(1) CANDIDATE F = gcd(c(w), |D|).   ring: cycle => F = |D|.   need max_w F < |D|.")
print("="*80)
pc=np.zeros(1,dtype=np.int8)
for k in range(24): pc=np.concatenate([pc,pc+np.int8(1)])
print(f"  {'S':>4}{'R':>4}{'|D|':>11}{'N0':>5}{'max gcd (non-cycle)':>21}{'log/logD':>10}{'#gcd>1':>9}{'frac':>8}")
rows=[]
for S in range(8,24):
    R=max(r for r in range(1,S) if 2**S-3**r>0)
    D=2**S-3**R; Da=abs(D)
    c=np.zeros(1,dtype=np.int64)
    for k in range(S):
        c=np.concatenate([c,(3*c+pow(2,k,Da))%Da])
    sel=(pc[:1<<S]==R); cv=c[sel]
    g=np.gcd(cv,np.int64(Da))
    n0=int(np.count_nonzero(g==Da))
    nz=g[g!=Da]
    mx=int(nz.max()) if len(nz) else 1
    rows.append((S,R,Da,n0,mx))
    print(f"  {S:>4}{R:>4}{Da:>11}{n0:>5}{mx:>21}{log2(mx)/log2(Da):>10.4f}"
          f"{int(np.count_nonzero(nz>1)):>9}{np.count_nonzero(nz>1)/len(nz):>8.4f}")
    del c,cv,g
print()
print("  same, over ALL R (not just critical) -- the worst case anywhere:")
worst=(0,None)
for S in range(8,21):
    for R in range(1,S):
        D=2**S-3**R
        if D<=0: break
        Da=D
        c=np.zeros(1,dtype=np.int64)
        for k in range(S):
            c=np.concatenate([c,(3*c+pow(2,k,Da))%Da])
        cv=c[pc[:1<<S]==R]; g=np.gcd(cv,np.int64(Da)); nz=g[g!=Da]
        if len(nz):
            r=log2(int(nz.max()))/log2(Da)
            if r>worst[0]: worst=(r,(S,R,Da,int(nz.max())))
        del c,cv,g
print(f"    worst ratio log(max gcd)/log|D| = {worst[0]:.4f} at (S,R,|D|,maxgcd) = {worst[1]}")
print("  -> if this ratio approaches 1, no combinatorial bound max_w gcd < |D| can exist.")
