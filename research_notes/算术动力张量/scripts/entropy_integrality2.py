# -*- coding: utf-8 -*-
"""v2: measure the L1 error term directly; discrepancy statistic L(w) as R grows."""
import math, random
from fractions import Fraction
import numpy as np
LOG23 = math.log(3, 2)

def c_of(ones, R):
    return sum(3**(R-1-k) * (1 << j) for k, j in enumerate(ones))

def family_counts(S, R, D):
    W = [[(3**(R-1-k) * pow(2, j, D)) % D for j in range(S)] for k in range(R)]
    chunks = []; last = np.array(W[R-1], dtype=np.int64)
    def rec(k, start, acc):
        if k == R-1:
            chunks.append((last[start:] + acc) % D); return
        Wk = W[k]
        for j in range(start, S - (R - k) + 1):
            rec(k+1, j+1, (acc + Wk[j]) % D)
    rec(0, 0, 0)
    return np.bincount(np.concatenate(chunks), minlength=D).astype(np.int64)

def partA(cases):
    print("=== A. L1 error term of the Fourier count of zeros of c mod D ===")
    print("Err = (1/D) sum_{t!=0} |Z(t)|  -- the triangle-inequality error; need Err < 1 - N/D")
    print(f"{'S':>3}{'R':>4}{'D':>11}{'N':>10}{'N/D':>8}{'E/Pois':>8}"
          f"{'maxZ/N':>8}{'Err':>11}{'Err/sqrtN':>10}{'argmaxT':>10}{'gcd(t,D)':>10}{'zeros':>6}")
    for (S, R) in cases:
        D = 2**S - 3**R
        if D <= 1: continue
        cnt = family_counts(S, R, D)
        N = int(cnt.sum()); E = int((cnt.astype(np.float64)**2).sum())
        pois = N + N*(N-1)/D
        Z = np.fft.rfft(cnt.astype(np.float64)); absZ = np.abs(Z); absZ[0] = 0.0
        err = 2.0*absZ[1:].sum()/D          # D is odd: rfft covers t=1..(D-1)/2
        tmax = int(absZ.argmax()); mz = float(absZ[tmax])
        print(f"{S:>3}{R:>4}{D:>11}{N:>10}{N/D:>8.3f}{E/pois:>8.4f}{mz/N:>8.4f}"
              f"{err:>11.1f}{err/math.sqrt(N):>10.3f}{tmax:>10}{math.gcd(tmax,D):>10}{int(cnt[0]):>6}")
    print()

def christoffel(S, R):
    return [(((i+1)*R)//S) - ((i*R)//S) for i in range(S)]

def L_of(w):
    """L(w) = x_min * D / 3^R  = min over rotations of c(sigma^i w)/3^R."""
    S = len(w); R = sum(w); tp = 3**R
    best = None
    for i in range(S):
        ww = w[i:] + w[:i]
        v = Fraction(c_of([t for t, b in enumerate(ww) if b], R), tp)
        if best is None or v < best: best = v
    return float(best)

def deltas(w):
    R = sum(w)
    return [j - (k+1)*LOG23 for k, j in enumerate(t for t, b in enumerate(w) if b)]

def runs(w):
    S = len(w); return sum(1 for i in range(S) if w[i] == 1 and w[(i-1) % S] == 0)

def partB(Rs, ntrials=120, seed=11):
    print("=== B. L(w) = x_min*D/3^R  as R grows, S = ceil(R*log2 3) so that 0 < eps < 1 ===")
    print("Lch = Christoffel (lowest entropy at this slope); Lrnd = random words")
    print(f"{'R':>4}{'S':>4}{'eps':>7}{'Lch':>8}{'Lch/R':>7}{'Lrnd(mean)':>11}{'Lrnd(max)':>10}"
          f"{'Lrnd(min)':>10}{'runs(rnd)':>10}{'3L<=runs?':>10}{'range(d)rnd':>12}")
    rng = random.Random(seed)
    for R in Rs:
        S = math.ceil(R*LOG23)
        if 2**S - 3**R <= 0: S += 1
        eps = S - R*LOG23
        ch = christoffel(S, R)
        if sum(ch) != R: continue
        Lch = L_of(ch)
        Ls, rs, rg, ok = [], [], [], True
        for _ in range(ntrials):
            ones = sorted(rng.sample(range(S), R))
            w = [0]*S
            for j in ones: w[j] = 1
            L = L_of(w); Ls.append(L); rs.append(runs(w))
            d = deltas(w); rg.append(max(d)-min(d))
            if L > 3*runs(w) + 1e-9: ok = False
        print(f"{R:>4}{S:>4}{eps:>7.3f}{Lch:>8.2f}{Lch/R:>7.3f}{sum(Ls)/len(Ls):>11.2f}"
              f"{max(Ls):>10.2f}{min(Ls):>10.2f}{sum(rs)/len(rs):>10.1f}"
              f"{'yes' if ok else 'NO':>10}{sum(rg)/len(rg):>12.2f}")
    print()

def partB2(R, S, ntrials=4000, seed=5):
    """Does any word beat the Christoffel L?  Search over random + local moves."""
    print(f"=== B2. max of L over sampled words, R={R}, S={S} (Christoffel = upper end?) ===")
    rng = random.Random(seed)
    ch = christoffel(S, R); Lch = L_of(ch)
    best, bw = Lch, ch
    for _ in range(ntrials):
        ones = sorted(rng.sample(range(S), R))
        w = [0]*S
        for j in ones: w[j] = 1
        L = L_of(w)
        if L > best: best, bw = L, w
    # hill climb from Christoffel
    cur, cw = Lch, ch[:]
    for _ in range(3000):
        i = rng.randrange(S); j = rng.randrange(S)
        if cw[i] == cw[j]: continue
        nw = cw[:]; nw[i], nw[j] = nw[j], nw[i]
        L = L_of(nw)
        if L > cur: cur, cw = L, nw
    print(f"  L(Christoffel) = {Lch:.3f}   best random of {ntrials} = {best:.3f}"
          f"   best hill-climb = {cur:.3f}   R = {R}")
    print(f"  hill-climb word = {''.join(map(str,cw))}  runs={runs(cw)}  LZrange(d)={max(deltas(cw))-min(deltas(cw)):.2f}")
    print()

if __name__ == '__main__':
    partA([(5,3),(8,5),(13,8),(16,10),(21,13),(24,15),(25,15),(26,16),(27,17)])
    partB([5,8,10,13,15,18,20,25,30,40,53,60,80,100])
    partB2(15, 24)
    partB2(20, 32)
