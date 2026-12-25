import numpy as np, math
from math import comb, log2

print("="*80)
print("(7) IS THE PURE-ENTROPY MODEL QUANTITATIVELY RIGHT?")
print("    exact N0 for EVERY (S,R) with D=2^S-3^R>0, S<=22, vs the prediction C(S,R)/D")
print("="*80)
pc=np.zeros(1,dtype=np.int8)
for k in range(22): pc=np.concatenate([pc,pc+np.int8(1)])
tot_pred=0.0; tot_obs=0; rows=[]
for S in range(2,23):
    masks_pc=pc[:1<<S]
    for R in range(1,S):
        D=2**S-3**R
        if D<=0: break
        c=np.zeros(1,dtype=np.int64)
        for k in range(S):
            c=np.concatenate([c,(3*c+pow(2,k,D))%D])
        sel=(masks_pc==R)
        z=int(np.count_nonzero(c[sel]==0)); N=comb(S,R); pred=N/D
        tot_pred+=pred; tot_obs+=z
        if z>0 or pred>=0.5: rows.append((S,R,D,N,pred,z))
        del c
print(f"  {'S':>4}{'R':>4}{'D':>10}{'N=C(S,R)':>11}{'pred N/D':>11}{'actual N0':>11}  note")
for S,R,D,N,pred,z in rows:
    note=""
    if z>0:
        note="trivial cycle (10)^k and its rotations" if (S==2*R) else "sporadic"
    print(f"  {S:>4}{R:>4}{D:>10}{N:>11}{pred:>11.3f}{z:>11}  {note}")
print()
print(f"  TOTAL over all (S,R), 2<=S<=22, D>0:   predicted {tot_pred:.2f}   actual {tot_obs}")
nt_pred=sum(p for S,R,D,N,p,z in [(s,r,d,n,p,z) for s,r,d,n,p,z in rows] if S!=2*R)
print(f"  excluding the R=S/2 diagonal (trivial cycle): predicted {tot_pred - sum(comb(2*k,k)/(4**k-3**k) for k in range(1,12)):.2f}   actual {tot_obs - sum(z for S,R,D,N,p,z in rows if S==2*R)}")
print()
print("  -> the entropy model predicts O(1) cycles per S summed over R; the trivial cycle")
print("     (10)^k supplies exactly the R=S/2 entries and nothing else appears.")
print("     Away from that diagonal the model over-predicts by its whole budget.")
