#!/usr/bin/env python3
# For 3x+1: for (S,K) with D=2^S-3^K>0, and each prime power q=p^e || D with q<=QMAX,
# decide whether SOME word of type (S,K) has q | C(w)  ("locally hit").
# Report multiplicative data (ord_p 2, ord_p 3, whether 2 is a primitive root) next to it.
import sys
import numpy as np
from sympy import factorint, n_order
from math import log2

QMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 40

def hit_zero(S, K, q, a=3):
    # states: B[s] = bool array of residues r = sum_{i<=t} a^{K-1-i} 2^{s_i} mod q with s_t = s
    if K == 1:
        return a ** 0 % q == 0
    B = np.zeros((S, q), dtype=bool)
    B[0, pow(a, K - 1, q)] = True          # s_0 = 0
    idx = np.arange(q)
    for t in range(1, K):
        # s_t ranges t..S-(K-t)  ; prefix OR over previous s
        pref = np.logical_or.accumulate(B, axis=0)
        NB = np.zeros_like(B)
        coef = pow(a, K - 1 - t, q)
        for s in range(t, S - (K - t) + 1):
            add = (coef * pow(2, s, q)) % q
            NB[s] = np.roll(pref[s - 1], add)
        B = NB
    return bool(B[:, 0].any())

rows = []
nob = 0; nhit = 0
for S in range(2, SMAX + 1):
    for K in range(max(2,(S+1)//2), S):
        D = 2 ** S - 3 ** K
        if D <= 0:
            break
        f = factorint(D, limit=10 ** 6)
        for p, e in f.items():
            q = p ** e
            if q > QMAX or p > 10 ** 6:
                continue
            h = hit_zero(S, K, q)
            o2 = n_order(2, p); o3 = n_order(3, p)
            prim = (o2 == p - 1)
            rows.append((S, K, D, p, e, h, o2, o3, prim))
            if h: nhit += 1
            else: nob += 1
print(f"QMAX={QMAX} SMAX={SMAX}: prime-power components tested={len(rows)} hit={nhit} not-hit={nob}")
print("--- components NOT hit (local obstruction) ---")
for r in rows:
    if not r[5]:
        S, K, D, p, e, h, o2, o3, prim = r
        print(f"S={S} K={K} D={D} q={p}^{e} ord2={o2} ord3={o3} p-1={p-1} 2prim={prim} K/S={K/S:.3f}")
# Does 2-primitive-root ever coincide with non-hit?  (Holden: prim & phi(q)+K-2<S => hit)
print("--- non-hit with 2 primitive root ---")
for r in rows:
    if not r[5] and r[8]:
        print(r[:5], "phi+K-2<S?", (r[3]-1)*r[3]**(r[4]-1) + r[1] - 2 < r[0])
# small q statistics
from collections import Counter
c = Counter()
for r in rows:
    c[(r[3] ** r[4] < 1000, r[5])] += 1
print("q<1000 / hit counts:", dict(c))
