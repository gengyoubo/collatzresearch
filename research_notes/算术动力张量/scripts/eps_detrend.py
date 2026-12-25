# -*- coding: utf-8 -*-
"""
Remove the eps-drift and ask what is left.

For each system (g,S,R), D = 2^S - g^R:
  y      = mean Re Z/|Z| over a frequency set
  tilt   = max-entropy prediction -lambda|Z|, lambda = (N - D*N0)/(D*E - N^2)
           (this is EXACTLY what knowing N0 explains)
  r1     = y - tilt                      (N0 identity removed)
  r2     = r1 - f_g(eps)                 (eps drift removed, f fitted on N0=0 only)
Then: does r2 know anything about N0?   And what is the signal-to-noise of one cycle?

Two frequency sets:
  'peak' = top-100 by |Z|      (data-selected -> can drift with eps)
  'dyn'  = {g^k 2^-d - 1 mod D}, the frequencies the rotation law actually produces
           (defined with no reference to the data at all)
Also records the cancellation factor the L1 route would have to beat:
  need |sum_{t!=0} Re Z| < D - N  to force N0 = 0;  triangle gives sum_{t!=0}|Z|.
"""
import numpy as np, math, sys
from math import comb
from control_experiment import enum_counts, W_collatz, spectrum

def stats(g, S, R):
    D = 2**S - g**R; Da = abs(D)
    n = enum_counts(S, R, Da, W_collatz(S, R, Da, g=g))
    N = int(n.sum()); n0 = int(n[0])
    Z = spectrum(n, Da); re = np.real(Z[1:]); ab = np.abs(Z[1:])
    sum2 = 2.0*float((ab**2).sum())
    lam = (N - Da*n0)/sum2
    L1 = 2.0*float(ab.sum())
    o = np.argsort(-ab)[:100]
    inv2 = pow(2, -1, Da)
    td = set()
    for k in range(R):
        gk = pow(g, k, Da)
        for d in range(1, S):
            t = (gk*pow(inv2, d, Da) - 1) % Da
            if t: td.add(min(t, Da-t))
    td = np.fromiter(td, dtype=np.int64)
    td = td[(td >= 1) & (td <= len(ab))] - 1
    out = dict(g=g, S=S, R=R, D=D, N=N, n0=n0, eps=S - R*math.log2(g),
               L1=L1, need=Da - N, ndyn=len(td))
    for tag, idx in (("peak", o), ("dyn", td)):
        if len(idx) == 0:
            out[f"y_{tag}"] = out[f"tilt_{tag}"] = out[f"sig_{tag}"] = np.nan; continue
        out[f"y_{tag}"]    = float((re[idx]/ab[idx]).mean())
        out[f"tilt_{tag}"] = float((-lam*ab[idx]).mean())
        out[f"sig_{tag}"]  = float(Da*ab[idx].mean()/sum2)     # d(tilt)/d(N0)
    return out

def main():
    rows = []
    for g in (3,5,7,9,11,13,15,17,19,21,23,25):
        b = math.log2(g)
        for R in range(3, 14):
            for S in range(max(R+1, math.ceil(R*b)-2), math.ceil(R*b)+4):
                D = 2**S - g**R
                if not (500 <= abs(D) <= 3_000_000): continue
                if not (200 <= comb(S, R) <= 1_200_000): continue
                try: rows.append(stats(g, S, R))
                except Exception as e: print("skip", g, S, R, e, file=sys.stderr)
    print(f"collected {len(rows)} systems; N0>0 in {sum(1 for r in rows if r['n0']>0)}")
    print()
    # ---------- L1 accounting (independent of any detrending) --------------
    print("A. how much cancellation would the L1 route need?")
    print("   need |sum_{t!=0} Re Z| < D - N to force N0 = 0; truth is N; triangle gives sum|Z|")
    print(f"   {'S':>4}{'N/D':>8}{'sum|Z|/(D-N)':>14}{'log2 of it':>12}  (g=3 only)")
    for r in sorted((r for r in rows if r['g']==3 and r['D']>0 and r['need']>0), key=lambda r:r['S']):
        f = r['L1']/r['need']
        print(f"   {r['S']:>4}{r['N']/abs(r['D']):>8.3f}{f:>14.1f}{math.log2(f):>12.2f}")
    print()
    # ---------- detrending -------------------------------------------------
    for tag in ("peak", "dyn"):
        y  = np.array([r[f"y_{tag}"] for r in rows])
        ti = np.array([r[f"tilt_{tag}"] for r in rows])
        sg = np.array([r[f"sig_{tag}"] for r in rows])
        n0 = np.array([r['n0'] for r in rows], float)
        ep = np.array([r['eps'] for r in rows])
        gg = np.array([r['g'] for r in rows])
        ok = np.isfinite(y)
        r1 = y - ti
        r2 = r1.copy()
        z = ok & (n0 == 0)
        for G in np.unique(gg):
            sel = (gg == G) & ok
            fit = sel & (n0 == 0)
            if fit.sum() >= 6:
                cf = np.polyfit(ep[fit], r1[fit], 2)
                r2[sel] = r1[sel] - np.polyval(cf, ep[sel])
        print(f"B[{tag}]  frequency set: {'top-100 by |Z|' if tag=='peak' else 'dynamical t = g^k 2^-d - 1'}")
        print(f"   n={ok.sum()}  (N0=0: {z.sum()}, N0>0: {(ok&(n0>0)).sum()})")
        for name, v in (("raw y", y), ("y - tilt", r1), ("y - tilt - f_g(eps)", r2)):
            a = v[ok & (n0==0)]; b = v[ok & (n0>0)]
            if len(b) < 3: continue
            auc = float(np.mean([(bb > a).mean() + 0.5*(bb == a).mean() for bb in b]))
            cr = np.corrcoef(v[ok], n0[ok])[0,1]
            print(f"     {name:<22} N0=0: mean {a.mean():+.4f} sd {a.std():.4f} |"
                  f" N0>0: mean {b.mean():+.4f} | AUC {auc:.3f} | corr(.,N0) {cr:+.3f}")
        # signal to noise of one cycle, after full detrending
        noise = r2[ok & (n0==0)].std()
        print(f"   signal of one cycle (d tilt/d N0): median {np.median(sg[ok]):.5f},"
              f" range {np.nanmin(sg[ok]):.5f}..{np.nanmax(sg[ok]):.5f}")
        print(f"   noise after detrending: {noise:.5f}   ->  SNR median = {np.median(sg[ok])/noise:.3f}")
        big = ok & (np.array([r['S'] for r in rows]) >= 20)
        if big.sum() > 3:
            print(f"   on S >= 20 only: SNR median = {np.median(sg[big])/r2[big & (n0==0)].std():.3f}"
                  f"  (noise {r2[big & (n0==0)].std():.5f})")
        print()

if __name__ == "__main__":
    main()
