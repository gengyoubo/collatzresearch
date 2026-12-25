# -*- coding: utf-8 -*-
"""Within-lattice ensemble: regress the peak bias on N0.
Fix S,R,D.  Draw many weight systems whose weights all lie in the SAME
multiplicative lattice {3^a 2^b mod D}; each has its own N0.  If the peak bias
is a side-effect of N0, it is a function of N0 plus noise, and Collatz sits
inside the ensemble."""
import numpy as np, random
from math import comb
from control_experiment import enum_counts, W_collatz, spectrum

def bias(n, Da, K=100):
    N = int(n.sum()); n0 = int(n[0])
    Z = spectrum(n, Da); re = np.real(Z[1:]); ab = np.abs(Z[1:])
    o = np.argsort(-ab)[:K]
    sum2 = 2.0*float((ab**2).sum()); lam = (N - Da*n0)/sum2
    return n0, float((re[o]/ab[o]).mean()), float((-lam*ab[o]).mean())

def run(S, R, reps=300, seed=11):
    D = 2**S - 3**R; Da = abs(D)
    rng = random.Random(seed)
    n0c, bc, nullc = bias(enum_counts(S, R, Da, W_collatz(S, R, Da)), Da)
    rows = []
    for _ in range(reps):
        # random weight system inside the lattice: W[k][j] = 3^{a(k,j)} 2^j
        W = [[(pow(3, rng.randrange(R), Da)*pow(2, j, Da)) % Da for j in range(S)]
             for k in range(R)]
        rows.append(bias(enum_counts(S, R, Da, W), Da))
    n0s = np.array([r[0] for r in rows], float)
    bs  = np.array([r[1] for r in rows], float)
    nl  = np.array([r[2] for r in rows], float)
    res = bs - nl                     # bias with the N0 tilt removed
    resc = bc - nullc
    print(f"### S={S} R={R} D={D} N={comb(S,R)}   lattice ensemble, {reps} draws")
    print(f"   Collatz       : N0={n0c:>3}  top100 bias={bc:+.4f}  maxent null={nullc:+.4f}  residual={resc:+.4f}")
    print(f"   ensemble      : N0 mean={n0s.mean():.2f} (0..{int(n0s.max())}),"
          f" N0=0 in {int((n0s==0).sum())}/{reps}")
    print(f"   bias vs N0    : corr = {np.corrcoef(bs, n0s)[0,1]:+.3f}"
          f"   | residual vs N0: corr = {np.corrcoef(res, n0s)[0,1]:+.3f}")
    print(f"   maxent null explains: var(bias)={bs.var():.5f}  var(residual)={res.var():.5f}"
          f"  -> R^2 = {1-res.var()/bs.var():.3f}")
    sub = res[n0s == 0]
    if len(sub) > 5:
        z = (resc - sub.mean())/sub.std()
        print(f"   among the {len(sub)} N0=0 draws: residual mean={sub.mean():+.4f} sd={sub.std():.4f}"
              f"  -> Collatz z = {z:+.2f}  quantile={float((sub<=resc).mean()):.4f}")
    print()

if __name__ == "__main__":
    run(13, 8, reps=400)
    run(16, 10, reps=300)
