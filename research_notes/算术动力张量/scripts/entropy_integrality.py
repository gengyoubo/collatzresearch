# -*- coding: utf-8 -*-
"""
High entropy vs the integer ring: three experiments.

A. Spectrum / additive energy of w -> c(w) mod D over the whole family W_{S,R}.
   Tests the sharp L1 barrier:  E_err := (1/D) sum_{t!=0} |Z(t)| >= (E - N^2/D)/max_{t!=0}|Z(t)|.
B. Discrepancy identity  c(w) = 3^R * sum_k 2^{delta_k},  delta_k = j_k - k*log2(3),
   and the concentration statistic L(w) = min_i c(sigma^i w)/3^R, with x_min = 3^R L / D.
C. Multiplicative collapse mod D: index [<2,3>:<2>] divides R.
"""
import sys, math, random, itertools
from fractions import Fraction
import numpy as np

LOG23 = math.log(3, 2)

def c_of(ones, R, S):
    """c(w) = sum_k 3^{R-k} 2^{j_k}, ones = sorted positions (0-indexed)."""
    t = 0
    for k, j in enumerate(ones):      # k = 0..R-1  ->  exponent of 3 is R-1-k
        t += 3**(R-1-k) * (1 << j)
    return t

def word_of(ones, S):
    w = [0]*S
    for j in ones: w[j] = 1
    return w

def ones_of(w):
    return [i for i, b in enumerate(w) if b]

def rotations_c(w):
    """c of every rotation sigma^i w (sigma = left shift)."""
    S = len(w); out = []
    for i in range(S):
        ww = w[i:] + w[:i]
        R = sum(ww)
        out.append(c_of(ones_of(ww), R, S))
    return out

# ---------------------------------------------------------------- A
def family_counts(S, R, D):
    """Histogram of c(w) mod D over all C(S,R) words."""
    W = [[(3**(R-1-k) * pow(2, j, D)) % D for j in range(S)] for k in range(R)]
    chunks = []
    last = W[R-1]
    def rec(k, start, acc):
        if k == R-1:
            seg = np.array(last[start:], dtype=np.int64)
            chunks.append((seg + acc) % D)
            return
        Wk = W[k]
        hi = S - (R - k) + 1
        for j in range(start, hi):
            rec(k+1, j+1, (acc + Wk[j]) % D)
    rec(0, 0, 0)
    vals = np.concatenate(chunks)
    return np.bincount(vals, minlength=D).astype(np.int64), vals

def partA(cases):
    print("=== A. spectrum and additive energy of c mod D over all of W_{S,R} ===")
    print("N = C(S,R), E = sum_r cnt_r^2 (additive energy), Pois = N + N(N-1)/D")
    print(f"{'S':>3}{'R':>4}{'D':>12}{'N':>11}{'N/D':>9}{'E/Pois':>9}{'maxZ/N':>9}{'maxZ/sqrtN':>11}{'Lb(err)':>10}{'zeros':>7}")
    for (S, R) in cases:
        D = 2**S - 3**R
        if D <= 1: continue
        cnt, vals = family_counts(S, R, D)
        N = int(cnt.sum())
        E = int((cnt.astype(np.float64)**2).sum())
        pois = N + N*(N-1)/D
        Z = np.fft.rfft(cnt.astype(np.float64))
        absZ = np.abs(Z); absZ[0] = 0.0
        maxZ = float(absZ.max())
        # sharp lower bound on the L1 error term
        lb = (E - N*N/D) / maxZ if maxZ > 0 else float('inf')
        print(f"{S:>3}{R:>4}{D:>12}{N:>11}{N/D:>9.2e}{E/pois:>9.4f}"
              f"{maxZ/N:>9.2e}{maxZ/math.sqrt(N):>11.3f}{lb:>10.1f}{int(cnt[0]):>7}")
    print()

# ---------------------------------------------------------------- B
def lz_complexity(w):
    s = ''.join(map(str, w)); i, n, c = 0, len(s), 0
    seen = set()
    while i < n:
        for ln in range(1, n-i+1):
            if s[i:i+ln] not in seen:
                seen.add(s[i:i+ln]); i += ln; c += 1; break
        else:
            c += 1; break
    return c

def christoffel(S, R):
    """Lower Christoffel word of slope R/S: w_i = floor((i+1)R/S) - floor(iR/S)."""
    return [ (((i+1)*R)//S) - ((i*R)//S) for i in range(S) ]

def L_stat(w):
    """L(w) = min_i c(sigma^i w)/3^R  and the list of c over rotations."""
    R = sum(w)
    cs = rotations_c(w)
    tp = 3**R
    return min(Fraction(x, tp) for x in cs), cs

def partB(S, R, ntrials=400, seed=7):
    print(f"=== B. discrepancy identity and concentration L(w), S={S}, R={R} ===")
    D = 2**S - 3**R
    print(f"D = 2^{S} - 3^{R} = {D}   3^R/D = {3**R/D:.4f}")
    rng = random.Random(seed)

    # identity check c = 3^R sum 2^{delta_k}
    bad = 0
    for _ in range(200):
        ones = sorted(rng.sample(range(S), R))
        c = c_of(ones, R, S)
        approx = 3**R * sum(2.0**(j - (k+1)*LOG23) for k, j in enumerate(ones))
        if abs(approx/c - 1) > 1e-9: bad += 1
    print(f"identity c = 3^R*sum 2^(j_k - k log2 3): mismatches {bad}/200")

    fams = {}
    # random words
    rs = []
    for _ in range(ntrials):
        ones = sorted(rng.sample(range(S), R))
        rs.append(word_of(ones, S))
    fams['random'] = rs
    fams['christoffel'] = [christoffel(S, R)]
    fams['block 1^R0^(S-R)'] = [[1]*R + [0]*(S-R)]
    # k-run words: R ones in k blocks
    for nb in (2, 4):
        w = [0]*S; per = R//nb; rem = R - per*nb; pos = 0
        step = S//nb
        for b in range(nb):
            cntb = per + (1 if b < rem else 0)
            for t in range(cntb): w[(b*step + t) % S] = 1
        if sum(w) == R: fams[f'{nb}-block'] = [w]

    print(f"{'family':>18}{'LZ':>5}{'L(w)':>12}{'x_min':>14}{'3^R L/D':>14}{'maxdelta-mindelta':>20}")
    for name, ws in fams.items():
        Ls, lzs, xmins, rng_d = [], [], [], []
        for w in ws:
            L, cs = L_stat(w)
            Ls.append(float(L)); lzs.append(lz_complexity(w))
            xmins.append(min(cs)/D)
            ones = ones_of(w)
            dl = [j - (k+1)*LOG23 for k, j in enumerate(ones)]
            rng_d.append(max(dl)-min(dl))
        n = len(ws)
        print(f"{name:>18}{sum(lzs)/n:>5.1f}{sum(Ls)/n:>12.3f}{sum(xmins)/n:>14.4g}"
              f"{sum(3**R*Ls[i]/D for i in range(n))/n:>14.4g}{sum(rng_d)/n:>20.2f}")
    # correlation entropy vs L on the random sample
    xs = [lz_complexity(w) for w in rs]
    ys = [float(L_stat(w)[0]) for w in rs]
    mx, my = sum(xs)/len(xs), sum(ys)/len(ys)
    num = sum((a-mx)*(b-my) for a, b in zip(xs, ys))
    den = math.sqrt(sum((a-mx)**2 for a in xs)*sum((b-my)**2 for b in ys))
    print(f"corr(LZ, L) on {len(rs)} random words: {num/den if den else 0:+.3f}"
          f"   (L: min {min(ys):.3f}, mean {my:.3f}, max {max(ys):.3f}; R = {R})")
    print()

# ---------------------------------------------------------------- C
def partC(cases):
    print("=== C. multiplicative collapse mod D: <2,3> = <2>.<3>, [<2,3>:<2>] | R ===")
    print(f"{'S':>3}{'R':>4}{'D':>10}{'ord_D(2)':>10}{'index':>7}{'| R?':>6}{'|<2,3>|/D':>11}")
    for (S, R) in cases:
        D = 2**S - 3**R
        if D <= 1 or D > 4_000_000: continue
        # ord of 2
        o2, x = 1, 2 % D
        while x != 1:
            x = (x*2) % D; o2 += 1
            if o2 > D: break
        G2 = set()
        x = 1
        for _ in range(o2):
            G2.add(x); x = (x*2) % D
        idx, y = 1, 3 % D
        while y not in G2 and idx <= R+1:
            y = (y*3) % D; idx += 1
        print(f"{S:>3}{R:>4}{D:>10}{o2:>10}{idx:>7}{'yes' if R % idx == 0 else 'NO':>6}"
              f"{o2*idx/D:>11.4f}")
    print()

if __name__ == '__main__':
    A = [(5,3),(8,5),(11,7),(13,8),(16,10),(19,12),(21,13),(22,14),(24,15),(25,15),(26,16)]
    partA(A)
    partB(24, 15)
    partB(30, 19, ntrials=200)
    partC([(5,3),(8,5),(11,7),(13,8),(16,10),(19,12),(21,13)])
