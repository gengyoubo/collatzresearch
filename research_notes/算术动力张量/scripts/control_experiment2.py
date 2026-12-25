# -*- coding: utf-8 -*-
"""
Follow-up to the control experiment.
Where does the negative mass actually live, and is the hole at 0 arithmetically
bigger than a generic hole?  (A hole of radius G forces, by Fejer/Parseval,
  sum_{t!=0} Re Z(t) Fhat(t) = -N Fhat(0),
so a big hole concentrates the negative mass in the band |t| <~ D/G.)
"""
import numpy as np, math
from math import comb
from control_experiment import enum_counts, W_collatz, spectrum

def hole_radius(n, r0, Da):
    """largest G with n = 0 on [r0-G, r0+G]."""
    if n[r0 % Da] != 0: return -1
    G = 0
    while True:
        if n[(r0+G+1) % Da] != 0 or n[(r0-G-1) % Da] != 0: return G
        G += 1
        if G > Da//2: return Da//2

def run(S, R, nsamp=4000, seed=1):
    D = 2**S - 3**R; Da = abs(D)
    n = enum_counts(S, R, Da, W_collatz(S, R, Da))
    N = int(n.sum())
    Z = spectrum(n, Da); re = np.real(Z[1:]); ab = np.abs(Z[1:])
    print(f"### S={S} R={R} D={D} N={N} N0={int(n[0])}  typical gap D/N={Da/N:.3f}")

    # ---- A. hole at 0 vs holes at random empty residues
    G0 = hole_radius(n, 0, Da)
    rng = np.random.default_rng(seed)
    empt = np.flatnonzero(n == 0)
    pick = rng.choice(empt[empt != 0], size=min(nsamp, len(empt)-1), replace=False)
    Gs = np.array([hole_radius(n, int(r), Da) for r in pick])
    q = float((Gs >= G0).mean())
    print(f"  A. hole radius at 0: G0 = {G0}   (= {G0/(Da/N):.2f} typical gaps)")
    print(f"     random empty residues: mean G = {Gs.mean():.2f}  max = {Gs.max()}"
          f"  P(G >= G0) = {q:.4f}   (n = {len(Gs)})")

    # ---- B. where the negative mass lives, by frequency magnitude
    cum = np.cumsum(re)
    target = -N/2.0
    print(f"  B. cumulative sum_{{t<=T}} Re Z(t) / (-N/2)   [total = {cum[-1]/target:.4f}]")
    print(f"     {'T/(D/2)':>10}{'T':>12}{'cum/(-N/2)':>13}")
    for frac in (1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5, 1.0):
        T = max(1, int(frac*len(re)))
        print(f"     {frac:>10.4f}{T:>12}{cum[T-1]/target:>13.4f}")

    # ---- C. Fejer band identity from the hole at 0
    #   F(r) = (1/W) * |sum_{u<W} e(ur/D)|^2  vanishes nowhere, so use the
    #   triangular kernel supported on |r| <= G0: Fhat(t) = (1/W)|sum_{u<W} e(-ut/D)|^2 >= 0
    #   with W = G0+1 so that F is supported on |r| <= G0.
    if G0 >= 1:
        W = G0 + 1
        t = np.arange(1, len(re)+1)
        x = np.pi*t/Da
        num = np.sin(W*x)**2
        den = np.sin(x)**2
        Fh = np.where(den > 0, num/den, W*W) / W      # >= 0, Fhat(0) = W
        lhs = 2.0*float((re*Fh).sum())
        print(f"  C. Fejer with W={W}:  sum_t!=0 Re Z*Fhat = {lhs:.1f}   -N*Fhat(0) = {-N*W:.1f}"
              f"   ratio {lhs/(-N*W):.4f}")
        # effective bandwidth: where does the weighted mass sit?
        wmass = np.cumsum(re*Fh)
        for frac in (0.001, 0.01, 0.1, 0.5, 1.0):
            T = max(1, int(frac*len(re)))
            print(f"     band |t|<={T:>10}  weighted cum / total = {wmass[T-1]/wmass[-1]:>8.4f}")
    print()

if __name__ == "__main__":
    for S, R in [(13, 8), (16, 10), (21, 13)]:
        run(S, R)
