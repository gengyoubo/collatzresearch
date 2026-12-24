"""Numerical exploration of nonnegative real matrix cycle-exclusion certificates.

Maximise t subject to: all weak rule inequalities >= 0 (entrywise), strict entry >= t,
entries in [0, B], cvec[0], M[0][0] (and dvec[0] for strict set c) >= eps.
t > 0  ==> candidate certificate (must be re-verified exactly);  t <= 0 over many
restarts is only evidence of infeasibility.

Usage: python real_cycle_opt.py dim strictset [prime] [restarts]
"""
import sys
import numpy as np
from scipy.optimize import minimize

dim, sset = int(sys.argv[1]), sys.argv[2]
prime = 'prime' in sys.argv[3:]
restarts = int(sys.argv[-1]) if sys.argv[-1].isdigit() else 200
B, eps = 4.0, 1e-3
RULES = [('ad', 'd'), ('bd', 'gd'), ('ae', 'ea'), ('af', 'eb'), ('ag', 'fa'),
         ('be', 'fb'), ('bf', 'ga'), ('bg', 'gb'), ('ce', 'cb'), ('cf', 'caa'),
         ('cg', 'cab')]
if prime:
    RULES[1] = ('bd', 'fd')
STRICT = {'bd': [1], 'ad': [0], 'c': [8, 9, 10]}[sset]
n = dim * dim
NV = 5 * n + 2 * dim


def unpack(x):
    M = {s: x[i * n:(i + 1) * n].reshape(dim, dim) for i, s in enumerate('abefg')}
    c = x[5 * n:5 * n + dim].reshape(1, dim)
    d = x[5 * n + dim:].reshape(dim, 1)
    return M, c, d


def interp(w, M, c, d):
    mats = [c if ch == 'c' else d if ch == 'd' else M[ch] for ch in w]
    out = mats[0]
    for X in mats[1:]:
        out = out @ X
    return out


def cons(x):
    M, c, d = unpack(x[:-1])
    t = x[-1]
    out = []
    for i, (l, r) in enumerate(RULES):
        D = interp(l, M, c, d) - interp(r, M, c, d)
        out.extend(D.ravel())
        if i in STRICT:
            out.append(D[0, 0] - t)
    return np.array(out)


bounds = [(0, B)] * NV + [(-10, 10)]
for i in range(5):
    bounds[i * n] = (eps, B)
bounds[5 * n] = (eps, B)
if sset == 'c':
    bounds[5 * n + dim] = (eps, B)

rng = np.random.default_rng(0)
best = -np.inf
for k in range(restarts):
    x0 = np.append(rng.uniform(0, 2, NV), 0.0)
    res = minimize(lambda x: -x[-1], x0, method='SLSQP', bounds=bounds,
                   constraints=[{'type': 'ineq', 'fun': cons}], options={'maxiter': 500})
    if res.success or True:
        viol = min(0, cons(res.x).min())
        t = res.x[-1] if viol > -1e-7 else -np.inf
        if t > best:
            best = t
            bx = res.x
print(f'opt real dim={dim} strict={sset} {"T-prime" if prime else "T"}: best feasible t = {best:.6g} over {restarts} restarts')
if best > 1e-6:
    M, c, d = unpack(bx[:-1])
    for s in 'abefg':
        print(s, np.round(M[s], 4).tolist())
    print('c', np.round(c, 4).tolist(), 'd', np.round(d, 4).ravel().tolist())
