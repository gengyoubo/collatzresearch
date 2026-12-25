import numpy as np, math, itertools, random
from math import comb, log2

print("="*78)
print("(3b) THE EXCEPTIONAL SET: all (S,R) with D>0 where the entropy model predicts")
print("     at least one cycle (N/D >= 1), and the total expected count.")
print("="*78)
tot=0.0; exc=[]
for S in range(2,2001):
    for R in range(1,S):
        if R*1.5849625007211562 > S: break      # need 3^R < 2^S
        lgD=S*math.log(2)+math.log1p(-math.exp(R*math.log(3)-S*math.log(2)))
        lgN=math.lgamma(S+1)-math.lgamma(R+1)-math.lgamma(S-R+1)
        r=(lgN-lgD)/math.log(2)
        if r>-60: tot+=2.0**r
        if r>=0.0: exc.append((S,R,r))
print(f"  (S,R) with N/D >= 1, S <= 2000:  {len(exc)} of them")
print(f"  {'S':>5}{'R':>4}{'log2(N/D)':>11}   {'S':>5}{'R':>4}{'log2(N/D)':>11}   {'S':>5}{'R':>4}{'log2(N/D)':>11}")
for i in range(0,len(exc),3):
    line=""
    for S,R,r in exc[i:i+3]: line+=f"  {S:>5}{R:>4}{r:>11.2f}   "
    print(line)
print(f"\n  TOTAL expected number of cycles, sum over all (S,R) with S<=2000:  {tot:.4f}")
print(f"  largest S in the exceptional set: {max(s for s,_,_ in exc)}")
print("  -> beyond that S the heuristic predicts < 1 expected cycle at EVERY R.")
print("     The whole content of 'no large cycles' sits in a finite, explicit list,")
print("     and that list is exactly where eps = S - R log2(3) is anomalously small.")

print()
print("="*78)
print("(4) ENTROPY-ISOMORPHIC CONTROL: same S,R,D,N, same multiplicative grid,")
print("    same block/run combinatorics -- only the pairing of 3-powers to ranks changes.")
print("    weights W[k][j] = 3^{pi(k)} * 2^j ; Collatz is pi(k) = R-1-k.")
print("="*78)
rng=np.random.default_rng(7)
print(f"  {'(S,R)':>9}{'D':>10}{'N':>9}{'N/D':>8}{'Collatz':>9}{'perm mean':>11}{'perm=0 frac':>13}{'exp(-N/D)':>11}")
for S,R,ndraw in [(14,9,400),(16,10,400),(18,11,300),(19,12,300),(21,13,120),(22,14,120),(24,15,60)]:
    D=2**S-3**R
    if D<0: continue
    J=np.array(list(itertools.combinations(range(S),R)),dtype=np.int64)
    N=len(J)
    p2=np.array([pow(2,j,D) for j in range(S)],dtype=np.int64)
    P2=p2[J]                                   # (N,R)
    p3=np.array([pow(3,k,D) for k in range(R)],dtype=np.int64)
    def n0(perm):
        acc=np.zeros(N,dtype=np.int64)
        for k in range(R):
            acc=(acc+(P2[:,k]*p3[perm[k]])%D)%D
        return int(np.count_nonzero(acc==0)), acc
    col,_=n0(np.arange(R-1,-1,-1))
    zs=[]
    for _ in range(ndraw):
        zs.append(n0(rng.permutation(R))[0])
    zs=np.array(zs)
    print(f"  ({S:>2},{R:>2}) {D:>9}{N:>9}{N/D:>8.3f}{col:>9}{zs.mean():>11.3f}{(zs==0).mean():>13.3f}{math.exp(-N/D):>11.3f}")
print("  'Collatz' = the true N0.  'perm mean' = mean N0 over random rank-permutations.")
