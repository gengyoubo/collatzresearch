"""Longest negative path for nodes that cannot reach any nontrivial SCC (finite part)."""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from trans import transitions
M = int(sys.argv[1]); L = int(sys.argv[2])
T = transitions(L); S = list(T); nA = len(S); idx = {a: i for i, a in enumerate(S)}
node = lambda a, I: idx[a]*M + (-I-1)
rows, cols = [], []
for a in S:
    for I in range(-M, 0):
        for v, d, b, J in T[a]:
            if (I & 1) != ((v[0]+v[2]) & 1) or (3*I+J) % (2*d): continue
            Ip = (3*I+J)//(2*d)
            if -M <= Ip < 0: rows.append(node(a, I)); cols.append(node(b, Ip))
N = nA*M
G = csr_matrix((np.ones(len(rows), np.int8), (rows, cols)), shape=(N, N))
nc, comp = connected_components(G, directed=True, connection='strong')
sz = np.bincount(comp); loops = {r for r, c in zip(rows, cols) if r == c}
bad = (sz[comp] > 1); bad[list(loops)] = True
Gt = G.T.tocsr(); reach = bad.copy(); fr = np.nonzero(bad)[0]
while len(fr):
    nb = np.unique(Gt[fr].indices); nb = nb[~reach[nb]]; reach[nb] = True; fr = nb
print(f'M={M} L={L} A-states={nA} nodes={N} in nontrivial SCC={bad.mean():.3f} can reach SCC={reach.mean():.3f}')
# longest path among finite nodes (memoised DFS, iterative)
fin = ~reach; lp = np.full(N, -1)
succs = [[] for _ in range(N)]
for r, c in zip(rows, cols):
    if fin[r]: succs[r].append(c)
sys.setrecursionlimit(10000)
order = np.nonzero(fin)[0]
for s in order:
    stack = [(s, 0)]
    while stack:
        n, i = stack.pop()
        if lp[n] >= 0 and i == 0: continue
        if i < len(succs[n]):
            stack.append((n, i+1)); c = succs[n][i]
            if lp[c] < 0: stack.append((c, 0))
        else:
            lp[n] = 1 + max([lp[c] for c in succs[n]], default=0)
Iabs = np.arange(N) % M + 1
for lo, hi in [(1, 10), (11, 100), (101, 1000), (1001, 10**4), (10**4+1, 10**5)]:
    if lo > M: break
    m = fin & (Iabs >= lo) & (Iabs <= hi)
    print(f'  |I0| in [{lo},{hi}]: finite nodes {int(m.sum())}, max longest path {lp[m].max() if m.any() else None}')
for a in S:
    m = fin & (np.arange(N)//M == idx[a])
    print('  A0=', a, 'finite nodes', int(m.sum()), 'max path', lp[m].max() if m.any() else None)
