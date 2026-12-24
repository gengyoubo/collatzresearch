"""Finite-window LP for residue-dependent size potentials (Theorem C notes).

Phi(x) = G_{x mod 2^k}(log x), each G_r Lambda-Lipschitz (Lambda = 1).
Window: integers x in [X, M*X].
Constraints:
  * Lipschitz inside each class:  |Phi(x+2^k) - Phi(x)| <= log(x+2^k) - log(x)
  * Delta Phi(x) = Phi(Tx) - Phi(x) >= 0      for x, Tx in window
  * Delta Phi(x) >= eps                       for x in the strict set
Maximise eps.  Strict set modes:
  'edge'  : one edge class x = e (mod 2^{k+1})
  'all'   : every x
Prediction (notes, section C.4): eps_max <= C * sqrt(2^k / X) for 'edge',
eps_max <= C * 2^k / X for 'all'.
"""
import math
import sys
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def T(x):
    return np.where(x % 2 == 0, x // 2, (3 * x + 1) // 2)


def solve(k, X, M, mode, e=None):
    xs = np.arange(X, M * X + 1, dtype=np.int64)
    n = len(xs)
    idx = lambda v: v - X          # variable index of Phi(v); eps is index n
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    # Lipschitz inside a residue class
    m = 2 ** k
    a = xs[xs + m <= M * X]
    w = np.log(a + m) - np.log(a)
    for sgn in (1, -1):
        for i in range(len(a)):
            rows += [r, r]; cols += [idx(a[i] + m), idx(a[i])]
            vals += [sgn, -sgn]; rhs.append(w[i]); r += 1
    # monotonicity: Phi(x) - Phi(Tx) + eps*[strict] <= 0
    tx = T(xs)
    ok = (tx >= X) & (tx <= M * X)
    if mode == 'edge':
        strict = (xs % (2 * m)) == e
    else:
        strict = np.ones(n, bool)
    for x, y, s in zip(xs[ok], tx[ok], strict[ok]):
        rows += [r, r]; cols += [idx(x), idx(y)]; vals += [1, -1]
        if s:
            rows.append(r); cols.append(n); vals.append(1)
        rhs.append(0.0); r += 1
    A = sp.csr_matrix((vals, (rows, cols)), shape=(r, n + 1))
    c = np.zeros(n + 1); c[n] = -1
    bounds = [(None, None)] * n + [(None, 10.0)]
    bounds[0] = (0, 0)              # fix additive constant
    res = linprog(c, A_ub=A, b_ub=np.array(rhs), bounds=bounds, method='highs')
    assert res.status == 0, res.message
    return -res.fun


if __name__ == '__main__':
    M = 16
    for k in (0, 1, 2, 3):
        m = 2 ** k
        e = 2 * m - 1                # the x = -1 (mod 2^{k+1}) edge class
        print(f'k={k}  window [X,{M}X]  strict edge class e={e} mod {2*m}')
        for X in (125, 250, 500, 1000, 2000, 4000):
            ee = solve(k, X, M, 'edge', e)
            ea = solve(k, X, M, 'all')
            print(f'  X={X:5d}  eps_edge={ee:.4e}  eps_edge*sqrt(X/2^k)={ee*math.sqrt(X/m):.3f}'
                  f'   eps_all={ea:.4e}  eps_all*X/2^k={ea*X/m:.3f}')
        sys.stdout.flush()
