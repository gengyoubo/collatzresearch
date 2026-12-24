#!/usr/bin/env python3
# Group-theoretic data on the obstruction set + layer-set checks.
from math import gcd
from itertools import combinations
from sympy import factorint, n_order

def cycle_from(a, c, x0, maxit=10000):
    # return odd elements and halving word starting from odd x0
    xs, us = [], []
    x = x0
    for _ in range(maxit):
        xs.append(x)
        y = a * x + c
        u = 0
        while y % 2 == 0:
            y //= 2; u += 1
        us.append(u)
        x = y
        if x == x0:
            return xs, us
    return None

def C_of(a, us):
    K = len(us); s = 0; C = 0
    for i in range(K):
        C += a ** (K - 1 - i) * 2 ** s
        s += us[i]
    return C

obst = [
    ("3x-1 {5,7}", 3, -1, 5),
    ("3x-1 17-cycle", 3, -1, 17),
    ("5x+1 {1,3}", 5, 1, 1),
    ("5x+1 {13,33,83}", 5, 1, 13),
    ("5x+1 {17,43,27}", 5, 1, 17),
    ("181x+1 {27,611}", 181, 1, 27),
    ("181x+1 {35,99}", 181, 1, 35),
    ("3x+13 via 131", 3, 13, 131),
    ("3x+5 via 187", 3, 5, 187),
    ("3x+5 via 347", 3, 5, 347),
]
for m in range(3, 9):
    obst.append((f"F3 m={m} 2^m-3 x+9", 2 ** m - 3, 9, 1))

print("=== obstruction set: multiplicative data ===")
for name, a, c, x0 in obst:
    r = cycle_from(a, c, x0)
    if r is None:
        print(name, "NO CYCLE"); continue
    xs, us = r
    K, S = len(us), sum(us)
    D = 2 ** S - a ** K
    C = C_of(a, us)
    assert c * C == xs[0] * D, (name, c * C, xs[0] * D)
    g = gcd(abs(D), C)
    cw = abs(D) // g
    m = abs(D) // abs(c) if abs(D) % abs(c) == 0 else None
    info = []
    for p, e in sorted(factorint(abs(D)).items()):
        o2 = n_order(2, p); oa = n_order(a % p, p) if a % p else 0
        vpC = 0; t = C
        while t % p == 0:
            t //= p; vpC += 1
        # is a in <2> mod p ?  a in <2> iff a^(ord2... ) use index test
        in2 = pow(a, (p - 1) // gcd(p - 1, (p - 1) // o2 * 1), p)  # placeholder
        H = len({(pow(2, i, p) * pow(a, j, p)) % p for i in range(o2) for j in range(max(oa,1))})
        info.append(f"p={p}^{e} ord2={o2} ord_a={oa} |<2,a>|={H} p-1={p-1} vp(C)={vpC}")
    print(f"{name}: K={K} S={S} word={us} D={D} C={C} c(w)={cw} |c|={abs(c)} m=|D|/c={m}")
    for s in info:
        print("    ", s)

# ---------------- layer sets -----------------
print("\n=== layer check: word (1,4) ===")
us = [1, 4]
for a in (3, 5):
    D = 2 ** 5 - a ** 2; C = C_of(a, us); print(a, "D", D, "C", C, "c(w)", abs(D) // gcd(abs(D), C))

def words(S, K):
    # compositions of S into K positive parts, primitive (not a power), as tuples
    for cuts in combinations(range(1, S), K - 1):
        pts = (0,) + cuts + (S,)
        yield tuple(pts[i + 1] - pts[i] for i in range(K))

def primitive(w):
    K = len(w)
    for d in range(1, K):
        if K % d == 0 and w == w[d:] + w[:d]:
            return False
    return True

def canon(w):
    return min(w[i:] + w[:i] for i in range(len(w)))

# W(.,+,1): words that are positive cycles of a x + 1 for some odd a>=3.
# W(3,+,1): positive cycles of 3x+1.  P_B := {D_3>0}.
print("\n=== enumerate S<=18 : W(.,+,1) vs W(3,+,1) ===")
found = {}
for S in range(1, 19):
    for K in range(1, S + 1):
        seen = set()
        for w in words(S, K):
            cw = canon(w)
            if cw in seen or not primitive(cw):
                continue
            seen.add(cw)
            a = 3
            while a ** K < 2 ** S:
                D = 2 ** S - a ** K
                if C_of(a, cw) % D == 0:
                    found.setdefault((a, S, K), []).append(cw)
                a += 2
nontriv = {k: v for k, v in found.items()}
for k in sorted(nontriv):
    print(k, nontriv[k][:4], "count", len(nontriv[k]))
