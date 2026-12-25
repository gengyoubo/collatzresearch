# -*- coding: utf-8 -*-
"""
How long can a NONZERO multiplicative orbit stay near zero?

x_i = c(sigma^i w) mod D,  x_{i+1} = 2^{-1} 3^{w_i} x_i,  d_i = dist(x_i,0)/|D|.
The scale-free form of the question is the logarithmic proximity

      Lambda(w) := sum_{i<S} log2( 1 / d_i )          (= +inf iff D | c(w))

Target:  Lambda(w) <= beta * S  for an absolute beta.  That IMPLIES no cycle.
Trivial bound: beta = log2 D ~ S  (each d_i >= 1/D).  So the gap is a factor S.
The current lemma (one point with d_i >= 1/5) only removes log2(5) = 2.32 from the total.

Measured here: max_w Lambda(w)/S, the far-fraction profile min_w #{d_i >= theta}/S,
the longest near-run, the number of parity jumps, and the structure of the extremal word.
"""
import numpy as np, math, sys
from math import comb
from alignment_moments import build

THETA = (0.02, 0.05, 0.10, 0.20, 0.30, 0.40)

def scan(S, R, want_arg=True):
    D = 2**S - 3**R; Da = abs(D)
    c = np.zeros(1, dtype=np.int32); pc = np.zeros(1, dtype=np.int8)
    for k in range(S):
        c = np.concatenate([c, (3*c + np.int32(pow(2, k, Da))) % np.int32(Da)])
        pc = np.concatenate([pc, pc + np.int8(1)])
    w = np.flatnonzero(pc == R).astype(np.int64); del pc
    N = len(w)
    lam  = np.zeros(N, dtype=np.float64)          # sum log2(1/d)
    far  = {t: np.zeros(N, dtype=np.int16) for t in THETA}
    jump = np.zeros(N, dtype=np.int16)            # X_i odd  (the representative)
    runc = np.zeros(N, dtype=np.int16); runmax = np.zeros(N, dtype=np.int16)
    NEAR = 0.10
    wk = w.copy()
    for pas in range(2):                          # second pass closes cyclic runs
        for i in range(S):
            x = c[wk].astype(np.int64)
            dd = np.minimum(x, Da - x)
            if pas == 0:
                lam += np.log2(Da) - np.log2(np.maximum(dd, 1).astype(np.float64))
                for t in THETA: far[t] += (dd >= t*Da)
                X = np.where(x <= (Da-1)//2, x, x - Da)
                jump += (X & 1).astype(np.int16)
            near = dd < NEAR*Da
            runc = np.where(near, runc + 1, 0).astype(np.int16)
            np.maximum(runmax, runc, out=runmax)
            wk = (wk >> 1) | ((wk & 1) << (S-1))
    runmax = np.minimum(runmax, S)
    zero = (lam > S*math.log2(Da) - 1e-6)         # some d_i = 0  -> D | c
    n0 = int(zero.sum())
    lam2 = np.where(zero, -np.inf, lam)
    j = int(np.argmax(lam2)); mx = float(lam2[j])
    out = dict(S=S, R=R, D=D, N=N, n0=n0, lam_max=mx, lam_med=float(np.median(lam[~zero])),
               runmax=int(runmax[~zero].max()), jump_min=int(jump[~zero].min()),
               jump_med=float(np.median(jump[~zero])),
               far={t: int(far[t][~zero].min()) for t in THETA},
               word=format(int(w[j]), '0%db' % S)[::-1] if want_arg else "")
    return out

def report(o):
    S = o['S']
    print(f"S={S:>3} R={o['R']:>3} D={o['D']:>11} N={o['N']:>9} N0={o['n0']}")
    print(f"    max_w Lambda = {o['lam_max']:9.2f}   /S = {o['lam_max']/S:6.3f}"
          f"   (median {o['lam_med']/S:.3f}/S, uniform model 2.44/S)"
          f"   trivial bound log2 D = {math.log2(abs(o['D'])):.1f}")
    print(f"    min_w #far / S : " + "  ".join(
        f"th={t}: {o['far'][t]/S:.3f}" for t in THETA))
    print(f"    longest near-run (d<0.10) = {o['runmax']} = {o['runmax']/S:.3f} S"
          f"   | jumps: min {o['jump_min']} median {o['jump_med']:.0f} of {S}")
    print(f"    extremal word (bit i = w_i) = {o['word']}")
    sys.stdout.flush()

if __name__ == "__main__":
    res = []
    print("=== D > 0, R near-critical ===")
    for S in range(12, 25):
        R = int(S/math.log2(3))
        if 2**S - 3**R <= 0: R -= 1
        if comb(S, R) < 100: continue
        o = scan(S, R); res.append(o); report(o)
    print()
    print("=== D < 0 (the negative cycles live here) -- the target must FAIL where a cycle exists ===")
    for S, R in [(11,7),(13,9),(15,10),(17,11),(19,12),(20,13),(22,14)]:
        if 2**S - 3**R >= 0: continue
        if not (100 <= comb(S,R) <= 1_500_000): continue
        o = scan(S, R); report(o)
    print()
    print(f"{'S':>4}{'max Lam/S':>11}{'med/S':>8}{'runmax/S':>10}" +
          "".join(f"{'far'+str(t):>10}" for t in THETA))
    for o in res:
        print(f"{o['S']:>4}{o['lam_max']/o['S']:>11.3f}{o['lam_med']/o['S']:>8.3f}"
              f"{o['runmax']/o['S']:>10.3f}" + "".join(f"{o['far'][t]/o['S']:>10.3f}" for t in THETA))
    S_ = np.array([o['S'] for o in res], float)
    L_ = np.array([o['lam_max'] for o in res])
    sel = S_ >= 15
    a, b = np.polyfit(S_[sel], L_[sel], 1)
    print(f"\nfit max_w Lambda = {a:.3f}*S + {b:.2f}  (S >= 15)")
    a2, b2 = np.polyfit(S_[sel], L_[sel]/np.log2(np.abs([o['D'] for o in res]))[sel], 1)
    print(f"fit max_w Lambda / log2 D = {a2:.4f}*S + {b2:.3f}   (if Lambda ~ beta S then this -> beta)")
