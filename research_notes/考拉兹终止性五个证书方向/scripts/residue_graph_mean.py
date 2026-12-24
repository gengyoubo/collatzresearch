"""Residue-graph contraction test for YAH class-avoidance problems (Prop 4.7 style).

G_m: nodes = residues mod 2^m (odd residues for S), edge u->v if some n = u (mod 2^m)
has f(n) = v (mod 2^m); weight = log2(multiplier) (T: odd log2(3/2), even -1;
C: odd log2 3, even -1; S: 1 mod 8 log2(3/4), 5 mod 8 -2, 3 mod 4 log2(3/2)).
Remove nodes in the avoided classes.  Remove the single simple cycle realised only
by the 2-adic point -1 (T,S: self-loop at 2^m-1; C: 2-cycle 2^m-1 <-> 2^m-2).
This drop is sound only if the -1 node lies on no other cycle (then an integer
orbit can use the loop during one finite run only); otherwise the loop is kept
and the value is marked '*'.  Report the maximum cycle mean (Karp).  < 0  => every orbit avoiding the classes is
eventually bounded (finite check left) -- a "Prop 4.7" hand proof exists at level m.
> 0 at every m => no finite-level residue argument; integrality must enter.
The 3x-1 graph is the image of the 3x+1 graph under u -> -u, so the same numbers
apply to 3x-1 with conjugate classes.
"""
import math, json, sys
import numpy as np

L3 = math.log2(3)


def pieces(kind):
    # (modulus 2^j, residue, A, s, weight) : f(n) = (A n + B)/2^s with B fixed by class
    if kind == 'T':
        return [(2, 0, 1, 1, -1.0, 0), (2, 1, 3, 1, L3 - 1, 1)]
    if kind == 'C':
        return [(2, 0, 1, 1, -1.0, 0), (2, 1, 3, 0, L3, 1)]
    if kind == 'S':   # odd numbers only
        return [(8, 1, 3, 2, L3 - 2, 1), (8, 5, 1, 2, -2.0, -1), (4, 3, 3, 1, L3 - 1, 1)]


def graph(kind, m, avoid, avoid_mod, drop=True):
    M = 2 ** m
    nodes = [u for u in range(M) if (kind != 'S' or u % 2 == 1) and (u % avoid_mod) not in avoid]
    idx = {u: i for i, u in enumerate(nodes)}
    src, dst, w = [], [], []
    for u in nodes:
        for mod, r, A, s, wt, B in pieces(kind):
            if u % mod != r:
                continue
            for t in range(2 ** s):   # n = u + M t  covers all images mod M
                n = u + M * t
                v = ((A * n + B) >> s) % M if (A * n + B) % (2 ** s) == 0 else None
                assert v is not None
                if v in idx:
                    src.append(idx[u]); dst.append(idx[v]); w.append(wt)
    # drop the cycle realised only by -1
    e = set()
    out = []
    for a, b, c in zip(src, dst, w):
        ua, ub = nodes[a], nodes[b]
        if drop and kind in 'TS' and ua == M - 1 and ub == M - 1:
            continue
        if drop and kind == 'C' and ua == M - 2 and ub == M - 1:
            continue
        if (a, b) in e:
            continue
        e.add((a, b)); out.append((a, b, c))
    return len(nodes), out, idx.get(M - 1)


def on_cycle(V, E, v):
    """Is node v on a cycle of E?"""
    if v is None:
        return False
    adj = [[] for _ in range(V)]
    for a, b, _ in E:
        adj[a].append(b)
    seen, st = set(), list(adj[v])
    while st:
        x = st.pop()
        if x == v:
            return True
        if x in seen:
            continue
        seen.add(x); st.extend(adj[x])
    return False


def karp(V, E):
    if V == 0 or not E:
        return None
    src = np.array([a for a, _, _ in E]); dst = np.array([b for _, b, _ in E])
    w = np.array([c for _, _, c in E])
    D = np.full((V + 1, V), -np.inf); D[0] = 0.0
    for k in range(1, V + 1):
        cand = D[k - 1][src] + w
        row = np.full(V, -np.inf)
        np.maximum.at(row, dst, cand)
        D[k] = row
    best = -np.inf
    with np.errstate(invalid='ignore'):
        for v in range(V):
            if D[V, v] == -np.inf:
                continue
            vals = [(D[V, v] - D[k, v]) / (V - k) for k in range(V) if D[k, v] > -np.inf]
            if vals:
                best = max(best, min(vals))
    return None if best == -np.inf else best


PROBLEMS = [
    ('T full', 'T', [], 8), ('C full', 'C', [], 8), ('S full', 'S', [], 8),
    ('C-0mod4', 'C', [0], 4), ('C-2mod4', 'C', [2], 4),
    ('T-1mod4', 'T', [1], 4), ('T-3mod4', 'T', [3], 4),
    ('C-2mod8', 'C', [2], 8), ('C-4mod8', 'C', [4], 8), ('C-6mod8', 'C', [6], 8),
    ('T-3mod8', 'T', [3], 8), ('T-1or5mod8', 'T', [1, 5], 8), ('T-1or7mod8', 'T', [1, 7], 8),
    ('S-3mod4 (S3)', 'S', [3, 7], 8),
    ('OPEN C-0mod8', 'C', [0], 8), ('OPEN T-1mod8', 'T', [1], 8), ('OPEN T-5mod8', 'T', [5], 8),
    ('OPEN T-7mod8', 'T', [7], 8), ('OPEN T-5or7mod8', 'T', [5, 7], 8),
    ('OPEN S1 (1 mod 8)', 'S', [1], 8), ('OPEN S2 (5 mod 8)', 'S', [5], 8),
]


def main(mmax=10):
    res = []
    for name, kind, avoid, am in PROBLEMS:
        row = {'problem': name}
        for m in range(3, mmax + 1):
            V, E, vm1 = graph(kind, m, avoid, am)
            if on_cycle(V, E, vm1):     # -1 node re-enterable: the loop cannot be dropped
                V, E, _ = graph(kind, m, avoid, am, drop=False)
                tag = '*'
            else:
                tag = ''
            lam = karp(V, E)
            row[m] = None if lam is None else '%.4f%s' % (lam, tag)
        print(json.dumps(row), flush=True)
        res.append(row)
    json.dump(res, open(__file__.replace('.py', '_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10)
