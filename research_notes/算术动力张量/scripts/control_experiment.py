# -*- coding: utf-8 -*-
"""
Control experiment: is the negative-real bias of the big spectral peaks
(a) a statistical side-effect of the known N0 = 0, or
(b) an arithmetic effect readable off the integer carry field?

Four controls at fixed S, R, D:
  P1  translation permutation test   (shift n by a with n_{-a} = 0: exact null)
  P2  same multiplicative lattice, different path weights
  P3  generalized systems that DO have integer cycles (N0 > 0)
  P4  carry field T(s) = sum_j e_D(s 2^j): can it predict the sign with no N0 input?
"""
import numpy as np, math, random
from math import comb

# ---------------------------------------------------------------- enumerator
def enum_counts(S, R, Da, W):
    """W[k][j] = weight contributed by a 1 at position j that has rank k (0-based, from the left).
       Returns the counting function n over Z/Da of sum_k W[k][j_k] over j_0<...<j_{R-1}."""
    if R == 0:
        n = np.zeros(Da, dtype=np.int64); n[0] = 1; return n
    chunks = []
    last = np.asarray(W[R-1], dtype=np.int64)
    def rec(k, start, acc):
        if k == R-1:
            chunks.append((last[start:] + acc) % Da); return
        Wk = W[k]
        for j in range(start, S - R + k + 1):
            rec(k+1, j+1, (acc + Wk[j]) % Da)
    rec(0, 0, 0)
    return np.bincount(np.concatenate(chunks), minlength=Da).astype(np.int64)

def W_collatz(S, R, Da, g=3):
    return [[(pow(g, R-1-k, Da) * pow(2, j, Da)) % Da for j in range(S)] for k in range(R)]

def W_reversed(S, R, Da, g=3):
    return [[(pow(g, k, Da) * pow(2, j, Da)) % Da for j in range(S)] for k in range(R)]

def W_permexp(S, R, Da, rng, g=3):
    p = list(range(R)); rng.shuffle(p)
    return [[(pow(g, p[k], Da) * pow(2, j, Da)) % Da for j in range(S)] for k in range(R)]

def W_linear(S, R, Da, rng, g=3):
    """lattice preserved (every weight is g^a 2^j) but the 3-exponent no longer
       depends on the word: c becomes a LINEAR function of w."""
    e = [rng.randrange(R) for _ in range(S)]
    row = [(pow(g, e[j], Da) * pow(2, j, Da)) % Da for j in range(S)]
    return [row for _ in range(R)]

def W_random(S, R, Da, rng):
    row = [rng.randrange(Da) for _ in range(S)]
    return [row for _ in range(R)]

# ---------------------------------------------------------------- analysis
def spectrum(n, Da):
    Z = np.conj(np.fft.rfft(n.astype(np.float64)))   # Z[t] = sum_r n_r e(+tr/D), t=0..(D-1)/2
    return Z

def analyze(n, Da, Ks=(10, 100, 1000), nperm=3000, seed=0, label=""):
    N = int(n.sum()); n0 = int(n[0])
    Z = spectrum(n, Da)
    re = np.real(Z[1:]); ab = np.abs(Z[1:])          # t = 1..(D-1)/2  (D odd)
    tot = 2.0 * re.sum()                              # must equal D*n0 - N
    sum2 = 2.0 * float((ab**2).sum())                 # sum_{t!=0} |Z|^2 = D*E - N^2
    lam = (N - Da*n0) / sum2                          # max-entropy tilt
    order = np.argsort(-ab)
    out = {"N": N, "n0": n0, "D": Da, "tot": tot, "ident": Da*n0 - N, "lam": lam}
    th = np.angle(Z[1:])
    tvals = (order + 1).astype(np.float64)
    rows = []
    for K in Ks:
        K = min(K, len(ab)); idx = order[:K]
        obs = float((re[idx]/ab[idx]).mean())
        null = float((-lam*ab[idx]).mean())
        rows.append((K, obs, null, obs/null if null != 0 else float('nan')))
    out["rows"] = rows
    # ---- exact permutation null: shifts a with n_{-a} = 0 (so N0 stays 0)
    empt = np.flatnonzero(n == 0)
    perm = {}
    if n0 == 0 and len(empt) > 1:
        rng = np.random.default_rng(seed)
        pick = rng.choice(empt, size=min(nperm, len(empt)), replace=False)
        shifts = (Da - pick.astype(np.int64)) % Da
        shifts = shifts[shifts != 0]
        for K in (10, 100):
            idx = order[:min(K, len(ab))]
            t_ = (idx + 1).astype(np.float64); th_ = th[idx]
            P = np.cos(th_[None, :] + 2*np.pi*np.outer(shifts.astype(np.float64), t_)/Da).mean(axis=1)
            obs = float(np.cos(th_).mean())
            z = (obs - P.mean())/P.std() if P.std() > 0 else float('nan')
            rank = float((P <= obs).mean())
            perm[K] = (obs, float(P.mean()), float(P.std()), z, rank, len(P))
    out["perm"] = perm
    return out

def show(tag, o):
    print(f"--- {tag}:  S,R -> D={o['D']}  N={o['N']}  N0={o['n0']}  N/D={o['N']/o['D']:.3f}")
    print(f"      sum_t!=0 Re Z = {o['tot']:.1f}   identity D*N0-N = {o['ident']}")
    print(f"      {'K':>7}{'obs Re/|Z|':>13}{'null(maxent)':>14}{'excess':>9}")
    for K, obs, null, ex in o["rows"]:
        print(f"      {K:>7}{obs:>13.4f}{null:>14.4f}{ex:>9.2f}")
    for K, (obs, mu, sd, z, rank, m) in o["perm"].items():
        print(f"      shift-null K={K}: obs={obs:+.4f}  shifts mean={mu:+.4f} sd={sd:.4f}"
              f"  z={z:+.2f}  quantile={rank:.4f}  (n={m})")
    print()

# ---------------------------------------------------------------- P1 + P2
def part12():
    print("="*78)
    print("P1/P2  same S,R,D,N -- Collatz vs lattice-preserving reweightings")
    print("="*78)
    for (S, R) in [(13, 8), (16, 10), (21, 13)]:
        D = 2**S - 3**R; Da = abs(D)
        rng = random.Random(12345 + S)
        models = [
            ("M0 collatz  3^{ones after}", W_collatz(S, R, Da)),
            ("M1 reversed 3^{ones before}", W_reversed(S, R, Da)),
            ("M2 permuted 3-exponents", W_permexp(S, R, Da, rng)),
            ("M3 linear in w (lattice kept)", W_linear(S, R, Da, rng)),
            ("M4 random weights (no lattice)", W_random(S, R, Da, rng)),
        ]
        print(f"### S={S} R={R} D={D} N={comb(S,R)}")
        for name, W in models:
            n = enum_counts(S, R, Da, W)
            show(name, analyze(n, Da, seed=S))

# ---------------------------------------------------------------- P3
def part3():
    print("="*78)
    print("P3  systems that DO have integer cycles (N0 > 0)")
    print("="*78)
    print("(a) 3x+1 arithmetic with D < 0  (the negative cycles live here)")
    for (S, R) in [(11, 7), (15, 10), (19, 12), (23, 15)]:
        D = 2**S - 3**R; Da = abs(D)
        if Da < 50: continue
        n = enum_counts(S, R, Da, W_collatz(S, R, Da))
        show(f"3x+1  S={S} R={R}  D={D}", analyze(n, Da, seed=S))
    print("(b) g x + 1 for g = 5,7,9,11  -- scan for N0 > 0")
    hits = []
    for g in (5, 7, 9, 11, 13):
        base = math.log2(g)
        for R in range(3, 10):
            s0 = math.ceil(R*base)
            for S in range(s0, s0+3):
                D = 2**S - g**R; Da = abs(D)
                if Da < 300 or Da > 4_000_000: continue
                if comb(S, R) > 1_500_000: continue
                n = enum_counts(S, R, Da, W_collatz(S, R, Da, g=g))
                hits.append((g, S, R, D, int(n.sum()), int(n[0]), n))
    print(f"      {'g':>3}{'S':>4}{'R':>4}{'D':>12}{'N':>10}{'N0':>6}{'N/D':>8}")
    for g, S, R, D, N, n0, _ in hits:
        print(f"      {g:>3}{S:>4}{R:>4}{D:>12}{N:>10}{n0:>6}{N/abs(D):>8.3f}")
    print()
    pos = [h for h in hits if h[5] > 0]
    neg = [h for h in hits if h[5] == 0]
    pos.sort(key=lambda h: -abs(h[3])); neg.sort(key=lambda h: -abs(h[3]))
    print("  >>> with integer cycles (N0>0):")
    for g, S, R, D, N, n0, n in pos[:6]:
        show(f"{g}x+1 S={S} R={R} D={D} N0={n0}", analyze(n, abs(D), seed=S))
    print("  >>> same families, N0 = 0:")
    for g, S, R, D, N, n0, n in neg[:6]:
        show(f"{g}x+1 S={S} R={R} D={D} N0=0", analyze(n, abs(D), seed=S))

# ---------------------------------------------------------------- P4
def grid_defect_many(ts, S, R, Da, g=3):
    grid = np.array([(pow(g, a, Da)*pow(2, b, Da)) % Da for a in range(R) for b in range(S)],
                    dtype=np.int64)
    ts = np.asarray(ts, dtype=np.int64)
    out = np.empty(len(ts))
    step = max(1, 4_000_000 // len(grid))
    for i in range(0, len(ts), step):
        v = (ts[i:i+step][:, None] * grid[None, :]) % Da
        v = np.minimum(v, Da - v) / Da
        out[i:i+step] = v.mean(axis=1)
    return out

def carry_pred(ts, S, R, Da, g=3):
    """decoupled carry-field predictor  Ztilde(t) = N * prod_m T(t g^m)/S,
       T(s) = sum_{j<S} e_D(s 2^j).   Uses no information about N0."""
    p2 = np.array([pow(2, j, Da) for j in range(S)], dtype=np.int64)
    res = np.empty(len(ts), dtype=np.complex128)
    reTm = np.empty((len(ts), R))
    for i, t in enumerate(ts):
        pr = 1.0 + 0j
        for m in range(R):
            s = (int(t) * pow(g, m, Da)) % Da
            vals = (s * p2) % Da
            T = np.exp(2j*np.pi*vals/Da).sum()
            reTm[i, m] = (T.real/abs(T)) if abs(T) > 1e-12 else 0.0
            pr *= T/S
        res[i] = pr
    return res, reTm

def part4():
    print("="*78)
    print("P4  can the integer carry field predict the sign without knowing N0?")
    print("="*78)
    for (S, R) in [(13, 8), (16, 10), (21, 13)]:
        D = 2**S - 3**R; Da = abs(D)
        n = enum_counts(S, R, Da, W_collatz(S, R, Da))
        Z = spectrum(n, Da); re = np.real(Z[1:]); ab = np.abs(Z[1:])
        N = int(n.sum())
        order = np.argsort(-ab)
        print(f"### S={S} R={R} D={D} N={N}")
        # (i) top peaks: compare arg Z with arg of the carry-field product
        tops = (order[:40] + 1)
        Zt, reTm = carry_pred(tops, S, R, Da)
        dphi = np.angle(Z[tops]) - np.angle(Zt)
        dphi = (dphi + np.pi) % (2*np.pi) - np.pi
        coh = abs(np.exp(1j*dphi).mean())
        print(f"   top-40 peaks: mean Re Z/|Z| = {(re[order[:40]]/ab[order[:40]]).mean():+.4f}")
        print(f"                 carry product: mean Re/|Zt| = {np.mean(Zt.real/np.abs(Zt)):+.4f}"
              f"   frac(Re<0) = {np.mean(Zt.real < 0):.3f}")
        print(f"                 phase coherence |<e^{{i(argZ-argZt)}}>| = {coh:.4f}  (0 = unrelated)")
        print(f"                 mean over m of Re T(t3^m)/|T| = {reTm.mean():+.4f}")
        # control: random frequencies
        rng = np.random.default_rng(7)
        rt = rng.integers(1, Da//2, size=40)
        Zr, reTr = carry_pred(rt, S, R, Da)
        dphr = np.angle(Z[rt]) - np.angle(Zr)
        dphr = (dphr + np.pi) % (2*np.pi) - np.pi
        print(f"   random  t   : mean Re Z/|Z| = {(re[rt-1]/ab[rt-1]).mean():+.4f}"
              f"   carry mean Re/|Zt| = {np.mean(Zr.real/np.abs(Zr)):+.4f}"
              f"   coherence = {abs(np.exp(1j*dphr).mean()):.4f}")
        # (ii) predict-then-test: pick t by grid defect only, then look at Re Z
        M = min(40000, Da//2 - 1)
        samp = rng.choice(np.arange(1, Da//2), size=M, replace=False)
        dfc = grid_defect_many(samp, S, R, Da)
        o2 = np.argsort(dfc)
        print(f"   predict-then-test on {M} random t (rule uses ONLY the grid, never N0):")
        print(f"      {'bucket':>22}{'mean defect':>13}{'frac Re<0':>11}{'mean Re/|Z|':>13}{'mean |Z|/N':>12}")
        for name, idx in [("lowest-defect 1%", o2[:M//100]), ("lowest-defect 10%", o2[:M//10]),
                          ("middle 80%", o2[M//10:9*M//10]), ("highest-defect 10%", o2[9*M//10:])]:
            tt = samp[idx] - 1
            print(f"      {name:>22}{dfc[idx].mean():>13.4f}{np.mean(re[tt] < 0):>11.4f}"
                  f"{np.mean(re[tt]/ab[tt]):>13.4f}{np.mean(ab[tt])/N:>12.5f}")
        print()

if __name__ == "__main__":
    part12(); part3(); part4()
