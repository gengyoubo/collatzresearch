"""Experiment 6: random samples of n integers from [2^B, 2^(B+1)) (no small-number boundary,
representative bit patterns). eps*(n) as n grows; strict = odd x. Sampling artefact test."""
import sys, time
import numpy as np
from lpcore import *

a, b = int(sys.argv[1]), int(sys.argv[2])
B = int(sys.argv[3]); ns = [int(v) for v in sys.argv[4].split(",")]
specs = [(s.rstrip("0123456789"), int(s[len(s.rstrip("0123456789")):] or 0)) for s in sys.argv[5].split(",")]
rng = np.random.default_rng(12345)
for cls, k in specs:
    for n in ns:
        t0 = time.time()
        xs = np.unique(rng.integers(1 << B, 1 << (B + 1), size=n, dtype=np.int64))
        x, G, names = delta_matrix(len(xs), cls, k, a, b, xs=xs)
        G, names = drop_zero_cols(G, names)
        strict = (x % 2 == 1)
        if "G" in cls or "g" in cls:
            Gu, su, idx = G, strict, np.arange(len(x))
        else:
            Gu, su, idx, cnt = dedupe(G, strict)
        r = max_eps(Gu, su)
        eps = -r.fun if r.status == 0 else float('nan')
        msg = f"[{a}x+{b}] {cls}{k} B={B} n={len(xs)} rows={Gu.shape[0]} dim={Gu.shape[1]} status={r.status} eps*={eps:.3e}"
        if r.status == 0 and eps < 1e-9:
            f = farkas(Gu, su)
            y = f.x; sup = np.nonzero(y > 1e-10)[0]; tot = y[sup].sum()
            xx = x[idx][sup]; yy = y[sup] / tot
            msg += f" | cert support={len(sup)} oddmass={yy[xx % 2 == 1].sum():.4f}"
        print(msg + f" t={time.time()-t0:.1f}s", flush=True)
