import numpy as np, math, itertools, random
from math import comb, log2
from decimal import Decimal, getcontext
getcontext().prec=120

print("="*78)
print("(3) WHERE THE PURE-ENTROPY MODEL IS NOT MERELY WEAK BUT WRONG")
print("    Poisson heuristic: expected #cycles at (S,R) is N/D with N=C(S,R), D=2^S-3^R.")
print("="*78)
L=(Decimal(3).ln()/Decimal(2).ln())          # log2 3
best=None; rows=[]
for S in range(4, 4001):
    R=int((Decimal(S)/L).to_integral_value(rounding='ROUND_HALF_EVEN'))
    if R<1: continue
    eps=Decimal(S)-R*L                        # S - R log2 3 ; D>0 iff eps>0
    a=abs(eps)
    if best is None or a<best:
        best=a
        D=2**S-3**R
        if D>0:
            lgN=math.lgamma(S+1)-math.lgamma(R+1)-math.lgamma(S-R+1)
            lgD=math.log(D)
            rows.append((S,R,float(eps),(lgN-lgD)/math.log(2)))
        else:
            rows.append((S,R,float(eps),None))
print(f"  {'S':>6}{'R':>6}{'eps=S-Rlog2(3)':>18}{'D sign':>8}{'log2(N/D)':>12}{'N/D':>14}")
for S,R,e,lr in rows:
    if lr is None: print(f"  {S:>6}{R:>6}{e:>18.3e}{'  D<0':>8}{'--':>12}{'--':>14}")
    else:
        nd=2.0**lr if lr<900 else float('inf')
        print(f"  {S:>6}{R:>6}{e:>18.3e}{'  D>0':>8}{lr:>12.2f}{nd:>14.3f}")
print()
print("  Poisson P(no cycle) = exp(-N/D) at the D>0 convergents:")
for S,R,e,lr in rows:
    if lr is not None and lr>-3:
        nd=2.0**lr
        print(f"    S={S:>5} R={R:>5}:  N/D={nd:>9.3f}   P(no cycle)=exp(-N/D)={math.exp(-nd):.2e}")
print()
print("  generic (non-convergent) S for comparison, critical R, D>0:")
print(f"  {'S':>6}{'R':>6}{'eps':>10}{'log2(N/D)':>12}")
for S in [40,60,80,120,200,400,800]:
    R=int((Decimal(S)/L).to_integral_value(rounding='ROUND_FLOOR'))
    D=2**S-3**R
    if D<=0: R-=1; D=2**S-3**R
    lgN=math.lgamma(S+1)-math.lgamma(R+1)-math.lgamma(S-R+1)
    print(f"  {S:>6}{R:>6}{float(Decimal(S)-R*L):>10.4f}{(lgN-math.log(D))/math.log(2):>12.2f}")
print("  -> away from the convergents log2(N/D) ~ -0.05 S : the heuristic predicts 'no cycle'")
print("     with only ~0.05 S bits of margin. AT the convergents it predicts SEVERAL cycles.")
print("     What removes those is a lower bound on |S log2 - R log3| (Baker / Rhin /")
print("     Simons-de Weger) -- pure integer ring, no entropy anywhere in it.")
