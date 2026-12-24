"""LP search for cycle-excluding potentials Phi = sum theta_k f_k for x -> T(x),
T(x) = x/2 (x even), (a x + b)/2 (x odd).
Constraint: Delta Phi(x) = theta . (f(Tx) - f(x)) >= eps * [x in S], x in [1, N].
"""
import math
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def Tmap(x, a=3, b=1):
    x = np.asarray(x, dtype=np.int64)
    return np.where(x % 2 == 0, x // 2, (a * x + b) // 2)


def bitlen(x):
    x = np.asarray(x, dtype=np.int64)
    out = np.zeros_like(x)
    y = x.copy()
    while np.any(y > 0):
        m = y > 0
        out[m] += 1
        y >>= 1
    return out


def popcount(x):
    x = np.asarray(x, dtype=np.int64).copy()
    out = np.zeros_like(x)
    while np.any(x > 0):
        out += x & 1
        x >>= 1
    return out


def s3(x):
    x = np.asarray(x, dtype=np.int64).copy()
    out = np.zeros_like(x)
    while np.any(x > 0):
        out += x % 3
        x //= 3
    return out


def trailing(x, bit):
    x = np.asarray(x, dtype=np.int64).copy()
    out = np.zeros_like(x)
    alive = x > 0
    while np.any(alive):
        m = alive & ((x & 1) == bit)
        out[m] += 1
        x[m] >>= 1
        alive = m & (x > 0)
    return out


def v3(x):
    x = np.asarray(x, dtype=np.int64).copy()
    out = np.zeros_like(x)
    m = (x % 3 == 0) & (x > 0)
    while np.any(m):
        out[m] += 1
        x[m] //= 3
        m = (x % 3 == 0) & (x > 0)
    return out


GLOBAL_NAMES = ["bitlen", "log", "s2", "s3", "t1", "t0", "v3"]


def feat_global(x):
    x = np.asarray(x, dtype=np.int64)
    cols = [bitlen(x).astype(float), np.log(x.astype(float)), popcount(x).astype(float),
            s3(x).astype(float), trailing(x, 1).astype(float), trailing(x, 0).astype(float),
            v3(x).astype(float)]
    return sp.csr_matrix(np.column_stack(cols))


def feat_low(x, k):
    """one-hot of x mod 2^k"""
    x = np.asarray(x, dtype=np.int64)
    n = len(x)
    return sp.csr_matrix((np.ones(n), (np.arange(n), x & ((1 << k) - 1))), shape=(n, 1 << k))


def feat_top(x, k):
    """one-hot of the leading k bits (including the leading 1); small x (bitlen<=k) get own index."""
    x = np.asarray(x, dtype=np.int64)
    n = len(x)
    L = bitlen(x)
    sh = np.maximum(L - k, 0)
    key = np.where(L > k, x >> sh, (1 << k) + x)  # top-k in [2^{k-1},2^k); small x in [2^k, 2^{k+1})
    return sp.csr_matrix((np.ones(n), (np.arange(n), key)), shape=(n, 1 << (k + 1)))


def feat_window(x, k, pad="both"):
    """counts of each nonzero length-k window in 0^{k-1} bin(x) 0^{k-1} (finite-support window sum);
    pad='lsb': string bin(x)0^{k-1}-above only (windows start at bit 0..L-1);
    pad='msb': windows end at the top bit (start at bit -(k-1)..L-k);
    plus bitlen column (recovers count of interior zero windows)."""
    x = np.asarray(x, dtype=np.int64)
    n = len(x)
    y = x << (k - 1)
    L = bitlen(x)
    maxL = int(L.max())
    mask = (1 << k) - 1
    rows, cols = [], []
    for i in range(maxL + k - 1):
        w = (y >> i) & mask
        m = w > 0
        if pad == "lsb":
            m &= (i >= k - 1)
        elif pad == "msb":
            m &= (i <= L - 1)
        rows.append(np.nonzero(m)[0]); cols.append(w[m])
    rows = np.concatenate(rows); cols = np.concatenate(cols)
    W = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(n, 1 << k))
    W = W[:, 1:]  # drop all-zero window column
    return sp.hstack([W, sp.csr_matrix(L.reshape(-1, 1).astype(float))]).tocsr()


def build(x, cls, k=0):
    parts, names = [], []
    if "G" in cls:
        parts.append(feat_global(x)); names += GLOBAL_NAMES
    if "L" in cls:
        parts.append(feat_low(x, k)); names += [f"low{r:0{k}b}" for r in range(1 << k)]
    if "H" in cls:
        parts.append(feat_top(x, k)); names += [f"top{r}" for r in range(1 << (k + 1))]
    if "W" in cls or "U" in cls or "M" in cls:
        pad = "both" if "W" in cls else ("lsb" if "U" in cls else "msb")
        parts.append(feat_window(x, k, pad)); names += [f"win{r:0{k}b}" for r in range(1, 1 << k)] + ["W_bitlen"]
    if "I" in cls:  # integer-valued globals (no log)
        F = feat_global(x).toarray()
        parts.append(sp.csr_matrix(F[:, [0, 2, 3, 4, 5, 6]])); names += ["bitlen", "s2", "s3", "t1", "t0", "v3"]
    if "g" in cls:  # only log
        parts.append(sp.csr_matrix(np.log(np.asarray(x, float)).reshape(-1, 1))); names += ["log"]
    return sp.hstack(parts).tocsr(), names


def trivial_cycle(a, b):
    seen = []
    x = 1
    while x not in seen:
        seen.append(x)
        x = x // 2 if x % 2 == 0 else (a * x + b) // 2
    return set(seen[seen.index(x):])


def delta_matrix(N, cls, k=0, a=3, b=1, xs=None):
    x = np.arange(1, N + 1, dtype=np.int64) if xs is None else np.asarray(xs, dtype=np.int64)
    tx = Tmap(x, a, b)
    Fx, names = build(x, cls, k)
    Ft, _ = build(tx, cls, k)
    G = (Ft - Fx).tocsr()
    G.eliminate_zeros()
    return x, G, names


def drop_zero_cols(G, names):
    nz = np.asarray((abs(G)).sum(axis=0)).ravel() > 1e-14
    return G[:, nz].tocsr(), [n for n, z in zip(names, nz) if z]


def dedupe(G, strict):
    """merge identical (row, strict) pairs; returns G_u, strict_u, representative index, multiplicity"""
    Gd = G.toarray() if sp.issparse(G) else G
    key = np.column_stack([np.round(Gd, 12), strict.astype(float)])
    _, idx, inv, cnt = np.unique(key, axis=0, return_index=True, return_inverse=True, return_counts=True)
    return Gd[idx], strict[idx], idx, cnt


def max_eps(G, strict, box=1.0):
    """max eps s.t. G theta >= eps on strict rows, >= 0 others, |theta|<=box, eps<=1."""
    m, d = G.shape
    G = sp.csr_matrix(G)
    sv = sp.csr_matrix(strict.astype(float).reshape(-1, 1))
    A = sp.hstack([-G, sv]).tocsr()  # -G theta + eps*s <= 0
    c = np.zeros(d + 1); c[-1] = -1
    bounds = [(-box, box)] * d + [(0, 1)]
    res = linprog(c, A_ub=A, b_ub=np.zeros(m), bounds=bounds, method="highs")
    return res


def farkas(G, strict, weights=None):
    """find y>=0, sum_{strict} y = 1, G^T y = 0; minimize sum w*y (sparse vertex)."""
    m, d = G.shape
    G = sp.csr_matrix(G)
    w = np.ones(m) if weights is None else weights
    Aeq = sp.vstack([G.T, sp.csr_matrix(strict.astype(float).reshape(1, -1))]).tocsr()
    beq = np.zeros(d + 1); beq[-1] = 1
    res = linprog(w, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * m, method="highs")
    return res
