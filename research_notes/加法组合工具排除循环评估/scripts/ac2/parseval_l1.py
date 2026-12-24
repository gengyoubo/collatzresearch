"""Fourier counting of words with D | C(w) for 3x+1 length class (S,K).
S_hat(h) = sum_w e(h C(w)/M) computed by DP over increasing s_1<...<s_{K-1} in [1,S-1].
Checks: count = (1/M) sum_h S_hat(h); L1 error bound (1/M) sum_{h!=0}|S_hat| >= 1 - N/M  (lemma);
max_{h!=0}|S_hat|/N (pointwise cancellation, BGK-type quantity); rms/sqrt(N)."""
import numpy as np, math, sys
from math import comb

def factor(n):
    f = {}; d = 2
    while d*d <= n:
        while n % d == 0: f[d] = f.get(d, 0)+1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0)+1
    return f

def shat(S, K, M, a=3, chunk=1 << 18):
    out = np.empty(M, dtype=np.complex128)
    for h0 in range(0, M, chunk):
        h = np.arange(h0, min(M, h0+chunk), dtype=np.int64)
        # term i at position s: a^{K-1-i} 2^s mod M ; phase e(h*t/M)
        def ph(i, s):
            t = (pow(a, K-1-i, M) * pow(2, s, M)) % M
            return np.exp(2j*np.pi*((h*t) % M)/M)
        # state: vector over s (1..S-1) of partial sums with s_i = s
        f0 = ph(0, 0)  # s_0 = 0
        if K == 1:
            out[h0:h0+len(h)] = f0; continue
        cur = np.zeros((S, len(h)), dtype=np.complex128)
        for s in range(1, S):
            cur[s] = f0 * ph(1, s)
        for i in range(2, K):
            cs = np.cumsum(cur, axis=0)  # cs[s] = sum_{t<=s} cur[t]
            nxt = np.zeros_like(cur)
            for s in range(i, S):
                nxt[s] = cs[s-1] * ph(i, s)
            cur = nxt
        out[h0:h0+len(h)] = cur.sum(axis=0)
    return out

def brute_count(S, K, M, a=3):
    from itertools import combinations
    n = 0
    for comb_ in combinations(range(1, S), K-1):
        s = (0,)+comb_
        C = sum(pow(a, K-1-i)*2**s[i] for i in range(K))
        n += (C % M == 0)
    return n

cases = [(8, 5), (12, 7), (13, 8), (16, 10), (18, 11), (21, 13), (24, 15)]
print("S K | D | N=C(S-1,K-1) | N/D | modulus M | count(Fourier) | count(brute) | L1err | 1-N/M | max|S|/N (h!=0) | rms/sqrt(N)")
for S, K in cases:
    D = 2**S - 3**K
    N = comb(S-1, K-1)
    fac = factor(D)
    mods = [D] + [p for p in fac if p != D and p < 3*10**6]
    for M in mods:
        sh = shat(S, K, M)
        cnt = sh.sum().real / M
        nz = np.abs(sh[1:])
        L1 = nz.sum()/M
        bc = brute_count(S, K, M) if N <= 2*10**5 else -1
        print(f"{S} {K} | {D}={fac} | {N} | {N/D:.3g} | {M} | {cnt:.4f} | {bc} | {L1:.4f} | {1-N/M:.4f} | {nz.max()/N:.4f} | {math.sqrt((nz**2).mean()/N):.3f}")
        sys.stdout.flush()
