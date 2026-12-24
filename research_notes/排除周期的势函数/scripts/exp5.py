"""Experiment 5: exact rational verification of Farkas certificates for integer-valued feature classes
(no log): find float certificate, then re-solve exactly on its support with Fractions (sympy),
check y>=0, G^T y = 0 exactly, sum_S y = 1. Exact certificate => no theta in the class with
DeltaPhi>=0 on [1,N] and >0 on S (证 for that N, by Farkas)."""
import sys
import numpy as np
import sympy
from fractions import Fraction
from lpcore import *

a, b = int(sys.argv[1]), int(sys.argv[2])
N = int(sys.argv[3])
specs = [(s.rstrip("0123456789"), int(s[len(s.rstrip("0123456789")):] or 0)) for s in sys.argv[4].split(",")]
stricts = sys.argv[5].split(",")
triv = trivial_cycle(a, b)
for cls, k in specs:
    x, G, names = delta_matrix(N, cls, k, a, b)
    G, names = drop_zero_cols(G, names)
    for sname in stricts:
        strict = np.array([xi not in triv and (sname == "all" or xi % 2 == 1) for xi in x])
        Gu, su, idx, cnt = dedupe(G, strict)
        f = farkas(Gu, su)
        sup = np.nonzero(f.x > 1e-9)[0]
        A = sympy.Matrix(np.rint(Gu[sup]).astype(int).T.tolist())  # d x s
        A = A.col_join(sympy.Matrix([[1 if su[i] else 0 for i in sup]]))
        rhs = sympy.zeros(A.rows, 1); rhs[-1] = 1
        try:
            sol, params = A.gauss_jordan_solve(rhs)
            if params.shape[0] > 0:
                # pick float-guided values: set free params from float solution via least squares fallback
                sol = sol.subs({p: 0 for p in params})
            ok_nonneg = all(v >= 0 for v in sol)
            resid = (A * sol - rhs)
            ok = ok_nonneg and all(v == 0 for v in resid)
        except ValueError as e:
            ok = False; sol = None
        xs = [int(x[idx][i]) for i in sup]
        print(f"[{a}x+{b}] {cls}{k} N={N} S={sname} support={len(sup)} exact_certificate={'YES' if ok else 'no'} "
              f"(min y={min(sol) if sol is not None else None}) support_x(first8)={xs[:8]}", flush=True)
