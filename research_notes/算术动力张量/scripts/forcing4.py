import math, itertools
from math import comb, log2
from sympy import isprime

print("="*78)
print("(5) THE EXCHANGE RATE: one inequality that splits the two halves")
print("="*78)
print("  entropy margin at (S,R)       : log2(N) - S = -(1-H(R/S)) S ~ -0.0501 S bits")
print("  Diophantine deficit           : log2(2^S/D) = -log2(1 - 2^-eps) ~ log2(1/eps) + 0.53")
print("  heuristic says 'no cycle'  <=>  0.0501 S  >  log2(1/eps_{S,R}) + O(1)")
print()
h=lambda p: -p*log2(p)-(1-p)*log2(1-p)
p=math.log(2)/math.log(3)
print(f"  critical density R/S = log_3 2 = {p:.6f},  H = {h(p):.6f},  margin = {1-h(p):.6f} per step")
print()
for name,mu in [("Simons-de Weger (effective): |S log2 - R log3| > R^-13.3", 13.3),
                ("Rhin mu(log3/log2) < 8.616 (so exponent 7.616)", 7.616)]:
    S0=None
    for S in range(10,200000):
        R=p*S
        if (1-h(p))*S > mu*log2(R)+0.6:
            S0=S; break
    print(f"  {name}")
    print(f"     => heuristic margin beats the worst-case deficit for all S >= {S0}")
print()
print("  with the ACTUAL eps values the crossover is far earlier -- see the exceptional")
print("  list in (3b): only a finite explicit set of (S,R) has N/D >= 1.")

print()
print("="*78)
print("(6) PURE-INTEGER-RING ATTEMPT #2: collapse all C(S,R) words into ONE element")
print("    For PRIME D:  N0 = 0  <=>  prod_w c(w) != 0 in F_D.")
print("    Is that single element structured?")
print("="*78)
print(f"  {'(S,R)':>9}{'D':>12}{'D prime':>9}{'N0':>5}{'prod_w c(w) mod D':>20}{'is it 2^a 3^b?':>16}")
for S in range(6,23):
    for R in range(2,S):
        D=2**S-3**R
        if D<=1: break
        if not isprime(D): continue
        J=list(itertools.combinations(range(S),R))
        P=1; z=0
        for js in J:
            c=sum(pow(3,R-1-k,D)*pow(2,j,D) for k,j in enumerate(js))%D
            if c==0: z+=1
            P=(P*c)%D
        # is P in <2,3> ?
        grid=set()
        a=1
        for i in range(0,min(S+2,200)):
            b=a
            for k in range(0,min(R+2,200)):
                grid.add(b); b=(b*3)%D
            a=(a*2)%D
        print(f"  ({S:>2},{R:>2}) {D:>11}{'yes':>9}{z:>5}{P:>20}{('YES' if P in grid else 'no'):>16}")
