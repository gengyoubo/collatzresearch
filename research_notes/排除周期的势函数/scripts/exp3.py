"""Experiment 3: truncation threshold. Class L_k (one-hot of x mod 2^k) and GL_k.
For which k does the LP become feasible on [1,N]?  Expect: only when 2^k ~ N (class ~ unrestricted)."""
import sys, time
import numpy as np
from lpcore import *

a, b = int(sys.argv[1]), int(sys.argv[2])
Ns = [int(v) for v in sys.argv[3].split(",")]
classes = sys.argv[4].split(",") if len(sys.argv) > 4 else ["L", "GL"]
triv = trivial_cycle(a, b)
for cls in classes:
    for N in Ns:
        kmax = int(np.ceil(np.log2(N))) + 3
        for k in range(4, kmax + 1):
            t0 = time.time()
            x, G, names = delta_matrix(N, cls, k, a, b)
            G, names = drop_zero_cols(G, names)
            strict = np.array([xi not in triv for xi in x])
            r = max_eps(G, strict)
            eps = -r.fun if r.status == 0 else float('nan')
            extra = ""
            if r.status == 0 and eps > 1e-9:
                th = r.x[:-1]
                extra = f" ||theta||_inf={np.abs(th).max():.3f}"
            print(f"[{a}x+{b}] {cls}{k} N={N} (2^k/N={2**k/N:.3f}) dim={G.shape[1]} status={r.status} eps*={eps:.3e}{extra} t={time.time()-t0:.1f}s", flush=True)
