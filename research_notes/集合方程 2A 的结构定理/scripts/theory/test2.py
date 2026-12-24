import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd, log2
from collections import Counter
from cyc import *
from attr import R, ordmod, phi

# --- sharpness: coverage of R_n by normalized cycle elements x/d mod a^n
for a, n, K, S in [(7, 2, 5, 18), (15, 2, 4, 18), (21, 2, 4, 20), (31, 2, 4, 22)]:
    Rn = R(a, n)[n]; M = a**n
    seen = set()
    for d, c in cycles_by_vectors(a, K, S):
        if gcd(d, a) != 1: continue
        di = pow(d, -1, M)
        for x in c: seen.add(x * di % M)
    print("a=%d mod a^%d: |R_n|=%d  hit=%d  outside=%d" % (a, n, len(Rn), len(seen & Rn), len(seen - Rn)))

# --- Wieferich a=1093: mod p^2 refinement
p = 1093
o1 = ordmod(2, p); o2 = ordmod(2, p * p)
print("ord_p(2)=", o1, "ord_p^2(2)=", o2)
R2 = R(p, 2)[2]
print("|R_2| =", len(R2), " units mod p^2 =", p * (p - 1), " density among units =", len(R2) / (p * (p - 1)),
      " vs mod-p constraint density", o1 / (p - 1))
cnt = 0; ok = 0
for d, c in cycles_by_vectors(p, 3, 33):
    if gcd(d, p) != 1: continue
    di = pow(d, -1, p * p)
    for x in c:
        cnt += 1; ok += (x * di % (p * p)) in R2
print("1093 cycle elements tested", cnt, "in R_2:", ok)
