"""Experiment 4: window-sum potentials W_k (both padding), U_k (LSB-anchored), M_k (MSB-anchored), k=2..10,
on x in [M0+1, M0+N] (M0=0 or 2^40); strict = odd x (not trivial cycle).
Also counts spectral collisions: odd x with g(x)=0 (single-point certificates)."""
import sys, time
import numpy as np
from lpcore import *

a, b = int(sys.argv[1]), int(sys.argv[2])
N = int(sys.argv[3]); M0 = int(sys.argv[4]); ks = [int(v) for v in sys.argv[5].split(",")]
pads = sys.argv[6].split(",") if len(sys.argv) > 6 else ["W", "U", "M"]
triv = trivial_cycle(a, b)
xs = np.arange(M0 + 1, M0 + N + 1, dtype=np.int64)
for P in pads:
    for k in ks:
        t0 = time.time()
        x, G, names = delta_matrix(N, P, k, a, b, xs=xs)
        G, names = drop_zero_cols(G, names)
        strict = np.array([(xi % 2 == 1) and xi not in triv for xi in x])
        rown = np.asarray(abs(G).sum(axis=1)).ravel()
        coll = int(((rown == 0) & strict).sum())
        Gu, su, idx, cnt = dedupe(G, strict)
        r = max_eps(Gu, su)
        eps = -r.fun if r.status == 0 else float('nan')
        msg = f"[{a}x+{b}] {P}{k} x in [{M0+1},{M0+N}] rows={Gu.shape[0]} dim={Gu.shape[1]} collisions={coll} status={r.status} eps*={eps:.3e}"
        if r.status == 0 and eps < 1e-9:
            f = farkas(Gu, su)
            y = f.x; sup = np.nonzero(y > 1e-10)[0]; tot = y[sup].sum()
            xx = x[idx][sup]; yy = y[sup] / tot
            msg += f" | cert support={len(sup)} oddmass={yy[xx % 2 == 1].sum():.4f}"
            if coll:
                c0 = int(x[np.nonzero((rown == 0) & strict)[0][0]])
                msg += f" | first collision x={c0} bin={bin(c0)[2:]} T={bin(int(Tmap([c0],a,b)[0]))[2:]}"
        print(msg + f" t={time.time()-t0:.1f}s", flush=True)
