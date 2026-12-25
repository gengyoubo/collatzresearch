import itertools, math
from math import comb, log2, log

print("="*80)
print("(2) CANDIDATE F = log2 x_min,  x_min = min_i c(sigma^i w)/|D|")
print("    ring+verification: a cycle has x_min > 2^68, so L = 68.")
print("    need a COMBINATORIAL upper bound  max_w F(w) = U < 68.")
print("="*80)
def rots(wv,D):
    """exact c(sigma^i w) for all i, via c_{i+1} = (3^{w_i} c_i + w_i D)/2"""
    S=len(wv); c0=sum(3**sum(wv[i+1:])*2**i for i in range(S) if wv[i])
    out=[c0]; c=c0
    for i in range(S-1):
        c=(3**wv[i]*c + wv[i]*D)//2; out.append(c)
    return out
print(f"  {'S':>4}{'R':>4}{'max_w log2 x_min':>19}{'median':>10}{'0.585*R':>10}{'U<68?':>8}")
for S in range(8,21):
    R=max(r for r in range(1,S) if 2**S-3**r>0)
    D=2**S-3**R; vals=[]
    for js in itertools.combinations(range(S),R):
        wv=[0]*S
        for j in js: wv[j]=1
        vals.append(log2(min(rots(wv,D)))-log2(D))
    vals.sort()
    print(f"  {S:>4}{R:>4}{vals[-1]:>19.3f}{vals[len(vals)//2]:>10.3f}{0.585*R:>10.3f}"
          f"{('yes' if vals[-1]<68 else 'NO'):>8}")
print("  -> max_w grows like ~0.585 R ~ 0.37 S.  It crosses 68 at S ~ 185 and keeps")
print("     growing, so no combinatorial bound of this shape can ever beat L = 68.")

print()
print("="*80)
print("(3) THE CLASSICAL SANDWICH, for comparison -- which side is which")
print("="*80)
print("  exact identity for ANY cycle:  sum_{i: w_i=1} log(1 + 1/(3 x_i)) = S log2 - R log3")
for S,R,wv in [(2,1,[1,0]),(4,2,[1,0,1,0]),(6,3,[1,0,1,0,1,0])]:
    D=2**S-3**R; xs=[c//D for c in rots(wv,D)]
    lhs=sum(log(1+1/(3*xs[i])) for i in range(S) if wv[i])
    rhs=S*log(2)-R*log(3)
    print(f"    S={S} R={R} orbit={xs}:  LHS={lhs:.10f}  RHS={rhs:.10f}  equal: {abs(lhs-rhs)<1e-12}")
print("  => x_min <= R / (3 (S log2 - R log3)) :  an UPPER bound from the ring + Diophantine.")
print("     and x_min > 2^68 is a LOWER bound from COMPUTATION.")
print("  So the classical squeeze is  computation (L)  vs  Baker/Rhin (U)  -- the two")
print("  boxes are 'verification' and 'Diophantine', NOT 'entropy' and 'ring'.")
print("  The proposal asks to replace the Diophantine upper bound by an entropy one;")
print("  (2) says the natural combinatorial upper bound is 0.37 S, i.e. far too weak.")
