# -*- coding: utf-8 -*-
"""Broad scan: is the sign of the peak phase anchoring tied to N0 at all?"""
import numpy as np, math
from math import comb
from control_experiment import enum_counts, W_collatz, spectrum

def stat(S, R, g, nperm=3000, seed=3):
    D = 2**S - g**R; Da = abs(D)
    n = enum_counts(S, R, Da, W_collatz(S, R, Da, g=g))
    N = int(n.sum()); n0 = int(n[0])
    Z = spectrum(n, Da); re = np.real(Z[1:]); ab = np.abs(Z[1:]); th = np.angle(Z[1:])
    order = np.argsort(-ab)
    row = {}
    for K in (10, 100):
        K = min(K, len(ab)); idx = order[:K]
        row[K] = float((re[idx]/ab[idx]).mean())
    # exact shift null, restricted to shifts that keep the SAME zero count
    rng = np.random.default_rng(seed)
    cand = np.flatnonzero(n == n0)
    cand = cand[cand != 0]
    quant = {}
    if len(cand) > 30:
        pick = rng.choice(cand, size=min(nperm, len(cand)), replace=False)
        shifts = (Da - pick.astype(np.int64)) % Da
        for K in (10, 100):
            K = min(K, len(ab)); idx = order[:K]
            t_ = (idx+1).astype(np.float64)
            P = np.cos(th[idx][None,:] + 2*np.pi*np.outer(shifts.astype(np.float64), t_)/Da).mean(axis=1)
            quant[K] = float((P <= row[K]).mean())
    eps = S - R*math.log2(g)
    return dict(g=g, S=S, R=R, D=D, N=N, n0=n0, eps=eps,
                p10=row[10], p100=row[100], q10=quant.get(10), q100=quant.get(100))

def main():
    rows = []
    # 3x+1, both signs of D
    todo = [(3,S,R) for R in range(5,16) for S in range(max(2,math.ceil(R*1.5849)-1), math.ceil(R*1.5849)+3)]
    for g in (5,7,9,11,13,15,17):
        b = math.log2(g)
        todo += [(g,S,R) for R in range(3,10) for S in range(math.ceil(R*b)-1, math.ceil(R*b)+3)]
    seen = set()
    for g,S,R in todo:
        if R >= S or (g,S,R) in seen: continue
        seen.add((g,S,R))
        D = 2**S - g**R
        if abs(D) < 2000 or abs(D) > 4_000_000: continue
        if comb(S,R) > 1_200_000 or comb(S,R) < 300: continue
        try: rows.append(stat(S,R,g))
        except Exception as e: print("skip", g,S,R,e)
    print(f"{'g':>3}{'S':>4}{'R':>4}{'eps':>7}{'D':>11}{'N':>9}{'N0':>5}"
          f"{'top10':>9}{'q10':>7}{'top100':>9}{'q100':>7}")
    for r in sorted(rows, key=lambda r:(r['g'],r['R'],r['S'])):
        q10 = f"{r['q10']:.3f}" if r['q10'] is not None else "  -  "
        q100= f"{r['q100']:.3f}" if r['q100'] is not None else "  -  "
        print(f"{r['g']:>3}{r['S']:>4}{r['R']:>4}{r['eps']:>7.3f}{r['D']:>11}{r['N']:>9}{r['n0']:>5}"
              f"{r['p10']:>9.3f}{q10:>7}{r['p100']:>9.3f}{q100:>7}")
    print()
    import collections
    def summ(sel, name):
        v = [r['p100'] for r in rows if sel(r)]
        q = [r['q100'] for r in rows if sel(r) and r['q100'] is not None]
        if not v: return
        neg = sum(1 for x in q if x < 0.05); pos = sum(1 for x in q if x > 0.95)
        print(f"  {name:<28} n={len(v):>3}  mean top100 = {np.mean(v):+.4f}"
              f"   extreme-negative {neg}  extreme-positive {pos}  (of {len(q)})")
    summ(lambda r: True, "all")
    summ(lambda r: r['n0']==0, "N0 = 0")
    summ(lambda r: r['n0']>0,  "N0 > 0")
    summ(lambda r: r['n0']==0 and r['g']==3, "N0 = 0, g = 3")
    summ(lambda r: r['n0']==0 and r['g']!=3, "N0 = 0, g != 3")
    # correlation of the sign with simple quantities
    import itertools
    z0 = [r for r in rows if r['n0']==0]
    if len(z0) > 5:
        a = np.array([r['p100'] for r in z0])
        for key in ('eps','g','R','S'):
            b = np.array([float(r[key]) for r in z0])
            print(f"    corr(top100, {key:>4}) over N0=0 = {np.corrcoef(a,b)[0,1]:+.3f}")
        b = np.array([r['N']/abs(r['D']) for r in z0])
        print(f"    corr(top100, N/D ) over N0=0 = {np.corrcoef(a,b)[0,1]:+.3f}")

if __name__ == "__main__":
    main()
