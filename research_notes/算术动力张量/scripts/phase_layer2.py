# -*- coding: utf-8 -*-
"""Follow-up: where does the required negative mass of Re Z live?"""
import math, random
import numpy as np
from phase_layer import family_counts

def study(S, R):
    D = 2**S - 3**R
    cnt = family_counts(S, R, D); N = int(cnt.sum())
    Z = np.fft.rfft(cnt.astype(np.float64))
    re = np.real(Z)[1:]; ab = np.abs(Z)[1:]        # t = 1..(D-1)/2
    tot = re.sum()                                  # must equal -N/2 when n0 = 0
    print(f"=== S={S}, R={R}, D={D}, N={N} ===")
    print(f"  sum_t Re Z(t) over t=1..(D-1)/2 = {tot:.1f}   (-N/2 = {-N/2:.1f})")
    order = np.argsort(-ab)
    print(f"  {'top-K by |Z|':>14}{'sum Re Z':>14}{'/(-N/2)':>10}{'mean Re/|Z|':>13}")
    for K in (10, 100, 1000, 10000, 100000, len(ab)):
        K = min(K, len(ab)); idx = order[:K]
        s = re[idx].sum()
        print(f"  {K:>14}{s:>14.1f}{s/(-N/2):>10.4f}{(re[idx]/ab[idx]).mean():>13.4f}")
    # is the big peak Diophantine w.r.t. the multiplicative grid?
    tmax = int(order[0]) + 1
    def grid_defect(t):
        vals = []
        for k in range(R):
            g3 = pow(3, R-1-k, D)
            for j in range(S):
                v = (t * g3 % D) * pow(2, j, D) % D
                vals.append(min(v, D-v)/D)
        return sum(vals)/len(vals)
    rng = random.Random(0)
    rnd = [grid_defect(rng.randrange(1, D)) for _ in range(8)]
    print(f"  grid defect  (mean of ||t*3^a 2^b/D||, 0.25 = random):")
    print(f"     at argmax t={tmax}: {grid_defect(tmax):.4f}   random t: {sum(rnd)/len(rnd):.4f}")
    print(f"     Re Z / |Z| at argmax = {re[order[0]]/ab[order[0]]:+.4f}")
    print()

def bispectrum_mass(S, R):
    D = 2**S - 3**R
    cnt = family_counts(S, R, D).astype(np.float64)
    Z = np.fft.fft(cnt)
    tot = 0j
    for s in range(D):
        tot += Z[s] * np.sum(Z * np.conj(np.roll(Z, -s)))
    print(f"=== bispectrum mass, S={S}, R={R}, D={D} ===")
    print(f"  sum_(s,t) B(s,t) / D^2 = {np.real(tot)/D**2:.6g}    sum_r n_r^3 = {(cnt**3).sum():.6g}")
    print()

if __name__ == '__main__':
    bispectrum_mass(13, 8)
    for c in [(13,8),(16,10),(21,13),(24,15)]:
        study(*c)
