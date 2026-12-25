# -*- coding: utf-8 -*-
"""
The log S barrier, measured instead of estimated.

A(w) = (1/S)|Phi(w)|, Phi(w) = sum_{i<S} e_D(c(sigma^i w)),  A(w)=1 <=> D|c(w).
Bound: N0 <= sum_w A(w)^{2m}.  Question: what is the true m*(S) = least m making
the sum < 1, and how does it compare with (i) the random-phase/diagonal prediction
N*m!/S^m and (ii) what the moment is actually computable to?
"""
import numpy as np, math, sys
from math import comb, lgamma

def build(S, R):
    D = 2**S - 3**R
    assert D > 0 and D < 2**31
    c = np.zeros(1, dtype=np.int32)
    pc = np.zeros(1, dtype=np.int8)
    for k in range(S):                      # add a high bit: c -> 3c + 2^k
        c = np.concatenate([c, (3*c + np.int32(pow(2, k, D))) % np.int32(D)])
        pc = np.concatenate([pc, pc + np.int8(1)])
    w = np.flatnonzero(pc == R).astype(np.int64)
    del pc
    return D, c, w

def phi(S, D, c, w):
    wk = w.copy()
    P = np.zeros(len(w), dtype=np.complex128)
    for _ in range(S):
        P += np.exp(2j*np.pi*(c[wk].astype(np.float64))/D)
        wk = (wk >> 1) | ((wk & 1) << (S-1))
    return P

def run(S, R, Mmax=400):
    D, c, w = build(S, R)
    N = len(w)
    P = phi(S, D, c, w); del c
    A = np.abs(P)/S
    a2 = (np.abs(P)**2)/(S*S); del P
    mean_rel = float((a2*S).mean())                 # mean |Phi|^2 / S ; 1 = random phases
    Amax = float(A.max())
    tail = [(d, int((A >= 1-d).sum())) for d in (0.05, 0.1, 0.2, 0.3)]
    # exact moments
    p = np.ones(N); mstar = None; vals = {}
    for m in range(1, Mmax+1):
        p *= a2
        s = float(p.sum())
        if m in (1,2,4,8,16,32,64,128,256): vals[m] = s
        if mstar is None and s < 1.0:
            mstar = m; vals[m] = s
            if m > 300: break
        if mstar is not None and m > mstar + 2: break
        if s == 0.0: break
    # diagonal / random-phase prediction:  N * m! / S^m
    def diag(m): return math.exp(math.log(N) + lgamma(m+1) - m*math.log(S))
    mdiag = next((m for m in range(1, 4000) if diag(m) < 1), None)
    print(f"S={S:>3} R={R:>3} D={D:>10} N={N:>9}  mean|Phi|^2/S={mean_rel:.4f}"
          f"  maxA={Amax:.4f}")
    print(f"        A-tail  " + "  ".join(f"#A>={1-d:.2f}: {k}" for d,k in tail))
    print(f"        exact m* = {mstar}"
          f"   (m*/S = {mstar/S:.3f})   diagonal prediction m = {mdiag} ({mdiag/S:.3f})")
    smp = sorted(k for k in vals if k <= (mstar or 999))
    print(f"        sum_w A^2m at m=" + ", ".join(f"{k}:{vals[k]:.3e}" for k in smp))
    # cost accounting at m*
    if mstar:
        lg_off = 2*mstar*math.log(S)                      # log of S^{2m} tuples
        lg_dia = math.log(N) + lgamma(mstar+1) + mstar*math.log(S)   # N * m! S^m
        print(f"        at m*: off-diагonal tuples S^2m = e^{lg_off:.1f},"
              f"  diagonal mass N*m!*S^m = e^{lg_dia:.1f},"
              f"  required relative cancellation = e^{lg_dia-lg_off-2*mstar*math.log(S)+2*mstar*math.log(S):.1f}")
        print(f"        -> off/diag ratio = e^{lg_off - lg_dia + math.log(N) + mstar*math.log(S) - math.log(N) - mstar*math.log(S):.1f}"
              f"   i.e. (S^m/m!) = e^{mstar*math.log(S)-lgamma(mstar+1):.1f}")
    sys.stdout.flush()
    return S, R, N, mstar, mdiag, Amax, mean_rel

if __name__ == "__main__":
    out = []
    for S in range(12, 26):
        R = int(S/math.log2(3))
        if 2**S - 3**R <= 0: R -= 1
        if comb(S, R) < 100: continue
        out.append(run(S, R))
    print()
    print(f"{'S':>4}{'R':>4}{'N':>10}{'m*':>6}{'m*/S':>8}{'m_diag':>8}{'ratio':>7}{'maxA':>8}")
    for S,R,N,ms,md,Am,mr in out:
        print(f"{S:>4}{R:>4}{N:>10}{ms if ms else -1:>6}{(ms/S if ms else 0):>8.3f}"
              f"{md:>8}{(ms/md if ms and md else 0):>7.2f}{Am:>8.4f}")
