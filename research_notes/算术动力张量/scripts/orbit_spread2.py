# -*- coding: utf-8 -*-
"""
Two follow-ups to orbit_spread.py.

(a) The 2-adic ledger, checked.  Let the parity jumps (X_i odd) sit at i_1<...<i_J with
    cyclic gaps g_1..g_J summing to S.  Claims:
      v_2(X_{i+1}) = g - 1 exactly for the gap g starting at a jump i,  hence |X_{i+1}| >= 2^{g-1},
      and more generally the point at offset s inside that gap has |X| >= 2^{g-1-s}.
    Consequence:  Lambda(w) <= S*log2 D - sum_j g_j(g_j-1)/2.
    Measured: how far is that bound from the truth, and can it ever reach O(S)?

(b) Free-r version.  The tied statement quantifies over w only (r = c(w)).  The clean
    Diophantine statement would quantify over r independently:
       for every w and every r != 0,  Lambda(w, r) = sum_i log2(D/dist(u_i(w) r)) <= beta S.
    If the free version already fails, any proof must use the tie between r and w.
"""
import numpy as np, math, sys
from math import comb
from alignment_moments import build

def ledger(S, R, sample=None, seed=0):
    D = 2**S - 3**R; Da = abs(D)
    c = np.zeros(1, dtype=np.int32); pc = np.zeros(1, dtype=np.int8)
    for k in range(S):
        c = np.concatenate([c, (3*c + np.int32(pow(2, k, Da))) % np.int32(Da)])
        pc = np.concatenate([pc, pc + np.int8(1)])
    w = np.flatnonzero(pc == R).astype(np.int64); del pc
    N = len(w)
    lam = np.zeros(N); odd = np.zeros((S, N), dtype=bool)
    wk = w.copy()
    for i in range(S):
        x = c[wk].astype(np.int64)
        dd = np.minimum(x, Da - x)
        lam += math.log2(Da) - np.log2(np.maximum(dd, 1).astype(np.float64))
        X = np.where(x <= (Da-1)//2, x, x - Da)
        odd[i] = (X & 1).astype(bool)
        wk = (wk >> 1) | ((wk & 1) << (S-1))
    zero = (lam > S*math.log2(Da) - 1e-6)
    J = odd.sum(axis=0)
    # sum of g(g-1)/2 over cyclic gaps between jumps
    pen = np.zeros(N)
    idx = np.arange(N)
    pos = odd.T                                   # N x S
    for n_ in range(0, N, 200000):
        blk = pos[n_:n_+200000]
        for row_i in range(blk.shape[0]):
            js = np.flatnonzero(blk[row_i])
            if len(js) == 0: continue
            g = np.diff(np.concatenate([js, [js[0]+S]]))
            pen[n_+row_i] = (g*(g-1)//2).sum()
    good = ~zero
    bound = S*math.log2(Da) - pen
    print(f"S={S:>3} R={R:>3} D={D:>11} N={N:>9}")
    print(f"   jumps J: min {int(J[good].min())}  median {np.median(J[good]):.0f}  max {int(J[good].max())} of {S}")
    print(f"   ledger bound  S*log2D - sum g(g-1)/2 : min {bound[good].min():.1f}"
          f"  median {np.median(bound[good]):.1f}   (S*log2D = {S*math.log2(Da):.1f})")
    print(f"   truth max_w Lambda = {lam[good].max():.1f}"
          f"   -> ledger overshoots the truth by {bound[good].min()/lam[good].max():.2f}x at best")
    print(f"   per S: ledger_min/S = {bound[good].min()/S:.2f},  truth/S = {lam[good].max()/S:.3f}")
    sys.stdout.flush()

def free_r(S, R, nwords=300, seed=1):
    D = 2**S - 3**R; Da = abs(D)
    rng = np.random.default_rng(seed)
    r = np.arange(1, Da, dtype=np.int64)
    dd0 = np.minimum(r, Da - r)
    logd = math.log2(Da) - np.log2(dd0.astype(np.float64))     # log2(D/dist(r))
    # pick random words
    best = np.inf; worst = -np.inf; argw = None
    inv2 = pow(2, -1, Da)
    for _ in range(nwords):
        ones = rng.choice(S, size=R, replace=False)
        wv = np.zeros(S, dtype=int); wv[ones] = 1
        tot = np.zeros(Da-1)
        u = 1
        for i in range(S):
            idx = (u*r) % Da
            d = np.minimum(idx, Da - idx)
            tot += math.log2(Da) - np.log2(np.maximum(d, 1).astype(np.float64))
            u = (u * inv2 * pow(3, int(wv[i]), Da)) % Da
        m = tot.max()
        if m > worst: worst = m; argw = ''.join(map(str, wv))
    print(f"S={S} R={R} D={D}: free-r  max over {nwords} random words and all r != 0 of"
          f" Lambda(w,r) = {worst:.1f}  = {worst/S:.3f} S   (word {argw})")
    sys.stdout.flush()

if __name__ == "__main__":
    print("=== (a) the 2-adic ledger vs the truth ===")
    for S in (13, 16, 19, 21):
        R = int(S/math.log2(3))
        if 2**S - 3**R <= 0: R -= 1
        ledger(S, R)
    print()
    print("=== (b) free r: does the statement survive decoupling r from w? ===")
    for S in (13, 15, 16, 17):
        R = int(S/math.log2(3))
        if 2**S - 3**R <= 0: R -= 1
        free_r(S, R, nwords=200)
