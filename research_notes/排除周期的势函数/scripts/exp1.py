"""Experiment 1: feature classes x N x strict-set for 3x+1; max eps and Farkas certificate."""
import sys, time
import numpy as np
from lpcore import *

a, b = 3, 1
if len(sys.argv) > 2:
    a, b = int(sys.argv[1]), int(sys.argv[2])
triv = trivial_cycle(a, b)

def describe(x, y, G, tol=1e-9, top=12):
    sup = np.nonzero(y > tol)[0]
    tot = y[sup].sum()
    odd = sum(y[i] for i in sup if x[i] % 2 == 1)
    s = f"  support={len(sup)}, odd-mass={odd/tot:.4f} (log2/log3={np.log(2)/np.log(3):.4f}, 3x+1 ghost ratio m/n)\n"
    order = sup[np.argsort(-y[sup])][:top]
    xs = set(int(x[i]) for i in sup)
    chain = sum(1 for i in sup if int(Tmap([x[i]], a, b)[0]) in xs)
    s += f"  #support x whose T(x) also in support: {chain}\n"
    for i in order:
        xi = int(x[i])
        s += f"    x={xi:>8} bin={bin(xi)[2:]:>20} y={y[i]/tot:.4f} T={int(Tmap([xi],a,b)[0])}\n"
    return s

specs = [("G", 0), ("g", 0), ("GL", 4), ("GL", 8), ("GH", 4), ("GH", 8), ("GLH", 6),
         ("W", 2), ("W", 3), ("W", 4), ("W", 6), ("W", 8), ("GW", 6), ("GLHW", 6)]
Ns = [int(v) for v in (sys.argv[3].split(",") if len(sys.argv) > 3 else ["1024", "16384", "131072"])]
for cls, k in specs:
    for N in Ns:
        t0 = time.time()
        x, G, names = delta_matrix(N, cls, k, a, b)
        G, names = drop_zero_cols(G, names)
        for sname in ["all", "odd"]:
            if sname == "all":
                strict = np.array([xi not in triv for xi in x])
            else:
                strict = np.array([(xi % 2 == 1) and xi not in triv for xi in x])
            if "g" in cls or "G" in cls:
                Gu, su, idx, cnt = G.toarray(), strict, np.arange(len(x)), None
            else:
                Gu, su, idx, cnt = dedupe(G, strict)
            r = max_eps(Gu, su)
            eps = -r.fun if r.status == 0 else float('nan')
            line = f"[{a}x+{b}] cls={cls}{k} N={N} S={sname} rows={Gu.shape[0]} dim={Gu.shape[1]} status={r.status} eps*={eps:.3e} ({time.time()-t0:.1f}s)"
            print(line, flush=True)
            if r.status == 0 and eps < 1e-9:
                f = farkas(Gu, su)
                if f.status == 0:
                    print(describe(x[idx], f.x, Gu), flush=True)
                else:
                    print("  farkas status", f.status, f.message)
