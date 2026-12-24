import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from cyc import *
from attr import R, ordmod, phi

def vp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
def primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out

# 1) irregular a: w_a = prod p^{v_p(2^r-1)-v_p(a)} > 1 ; compare densities level1 vs level 2,3
print("a  r  w  dens1  dens2  dens3")
irr = []
for a in range(3, 260, 2):
    r = ordmod(2, a)
    w = 1
    for p in primes(a): w *= p ** (vp(2**r - 1, p) - vp(a, p))
    if w > 1:
        n = 3 if a**3 < 3*10**6 else 2
        Rs = R(a, n)
        ds = [len(Rs[k]) / phi(a**k) for k in range(1, n + 1)]
        irr.append(a)
        print(a, r, w, [round(x, 5) for x in ds])
    else:
        # regular: check level-2 equals level-1
        Rs = R(a, 2)
        if len(Rs[2]) / phi(a * a) != len(Rs[1]) / phi(a): print("REGULAR BUT DROP", a)
print("irregular a < 260:", irr)

# 2) staircase lemma on 3x+d and 7x+d data: classes C_k = d*2^{-k} mod a, counts nonincreasing k=1..r
bad = 0; tot = 0
for a in [3, 7, 15, 31]:
    lst = cycles_by_vectors(a, 5 if a < 10 else 4, 16 if a < 10 else 20)
    if a == 3:
        lst += [(d, c) for d in range(-199, 200, 2) for c in cycles_by_iteration(3, d, 200)]
    r = ordmod(2, a)
    for d, c in lst:
        if 0 in c or gcd(d, a) != 1: continue
        tot += 1
        inv2 = pow(2, -1, a)
        cls = [d * pow(inv2, k, a) % a for k in range(1, r + 1)]
        cnt = [sum(1 for x in c if x % a == cl) for cl in cls]
        K = sum(1 for x in c if x % 2)
        ev = [sum(1 for x in c if x % a == cl and x % 2 == 0) for cl in cls]
        ok = all(cnt[k + 1] == ev[k] for k in range(r - 1)) and cnt[0] == ev[r - 1] + K
        ok = ok and all(cnt[k] >= cnt[k + 1] for k in range(r - 1))
        bad += not ok
print("staircase tested", tot, "bad", bad)
