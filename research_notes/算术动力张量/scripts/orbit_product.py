# -*- coding: utf-8 -*-
"""
Replace the moment method by a PRODUCT OVER THE ROTATION ORBIT.

x_i(w) := c(sigma^i w) mod D.   D | c(w)  <=>  x_i = 0 for every i.
For f >= 0 with f(0) = 1,   N0 <= sum_w prod_{i<S} f(x_i).
Fejer choice f_L(x) = |sum_{j<L} e(jx/D)|^2 / L^2  has mean 1/L over a uniform x,
so the random model gives  N * L^{-S} = 2^{(0.95 - log2 L) S}:
exponentially small already at L = 2, with NO moment parameter m.

Also verifies the orbit-gap claim:
  if |X_i| < D/6 for all i (X = representative in (-D/2, D/2]) then every X_i is even,
  the recursion X_{i+1} = 3^{w_i} X_i / 2 holds over Z, and going round the cycle
  X_0 * 3^R / 2^S = X_0, i.e. X_0 * D = 0, i.e. X_0 = 0.
  So max_i |X_i| >= D/6 for every w with D not dividing c(w).
"""
import numpy as np, math, sys
from math import comb
from alignment_moments import build

def orbit(S, D, c, w):
    """yields the array of x_i = c(sigma^i w) mod D for all words, one i at a time"""
    wk = w.copy()
    for _ in range(S):
        yield c[wk].astype(np.float64)
        wk = (wk >> 1) | ((wk & 1) << (S-1))

def run(S, R, Ls=(2, 3, 4)):
    D, c, w = build(S, R)
    N = len(w)
    logP = {L: np.zeros(N) for L in Ls}
    gapmax = np.zeros(N)
    for x in orbit(S, D, c, w):
        d = np.minimum(x, D - x)/D                    # distance to 0, in units of D
        np.maximum(gapmax, d, out=gapmax)
        th = np.pi*x/D
        for L in Ls:
            # |sum_{j<L} e(jx/D)|^2 / L^2 = (sin(L th)/(L sin th))^2
            s = np.sin(th)
            v = np.where(np.abs(s) < 1e-15, 1.0, (np.sin(L*th)/(L*np.where(np.abs(s)<1e-15,1,s)))**2)
            logP[L] += np.log(np.maximum(v, 1e-300))
    del c
    print(f"S={S:>3} R={R:>3} D={D:>10} N={N:>9}")
    print(f"   orbit gap: min over words of max_i dist(x_i,0)/D = {gapmax.min():.4f}"
          f"   (claim: >= 1/6 = 0.1667)   median {np.median(gapmax):.4f}")
    for L in Ls:
        lg = logP[L]
        m = lg.max()
        tot = m + math.log(np.exp(lg - m).sum())      # log sum_w prod f
        rand = math.log(N) - S*math.log(L)
        print(f"   L={L}: log2 sum_w prod f = {tot/math.log(2):+9.3f}"
              f"   random model log2 N/L^S = {rand/math.log(2):+9.3f}"
              f"   ratio 2^{(tot-rand)/math.log(2):+.3f}"
              f"   max_w prod f = 2^{m/math.log(2):+.3f}")
    sys.stdout.flush()
    return S, R, N, D, gapmax.min(), {L: (logP[L].max()+math.log(np.exp(logP[L]-logP[L].max()).sum()))/math.log(2) for L in Ls}

if __name__ == "__main__":
    res = []
    for S in range(12, 26):
        R = int(S/math.log2(3))
        if 2**S - 3**R <= 0: R -= 1
        if comb(S, R) < 100: continue
        res.append(run(S, R))
    print()
    print(f"{'S':>4}{'R':>4}{'min orbit gap':>15}{'log2 bound L=2':>16}{'L=3':>10}{'L=4':>10}")
    for S,R,N,D,gp,b in res:
        print(f"{S:>4}{R:>4}{gp:>15.4f}{b[2]:>16.3f}{b[3]:>10.3f}{b[4]:>10.3f}")
    print()
    print("slope of log2(bound) in S (least squares, S >= 16):")
    import numpy as _np
    Ss = _np.array([r[0] for r in res], float)
    for L in (2,3,4):
        v = _np.array([r[5][L] for r in res])
        sel = Ss >= 16
        a, b0 = _np.polyfit(Ss[sel], v[sel], 1)
        print(f"   L={L}: {a:+.4f} per unit S   (random model: {0.95 - math.log2(L):+.4f})")
