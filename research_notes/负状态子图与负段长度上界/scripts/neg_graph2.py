"""Negative-state subgraph of the (A,I) automaton (signed_lower.md sec.2) + coupling test.
usage: python -I neg_graph2.py M L LB SHOW"""
import sys, os, time, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
import networkx as nx
from trans import transitions, L_

M = int(sys.argv[1]); L = int(sys.argv[2]); LB = int(sys.argv[3]); SHOW = int(sys.argv[4])
T = transitions(L); S = list(T); idx = {a: i for i, a in enumerate(S)}; nA = len(S)
node = lambda a, I: idx[a]*M + (-I-1)
decode = lambda n: (S[n//M], -(n % M)-1)
def succ(a, I):
    for v, d, b, J in T[a]:
        if (I & 1) == ((v[0]+v[2]) & 1) and (3*I+J) % (2*d) == 0:
            yield v, d, b, J, (3*I+J)//(2*d)
t0 = time.time()
rows, cols = [], []
exits = {'zero': 0, 'pos': 0, 'below': 0}
for a in S:
    for I in range(-M, 0):
        for v, d, b, J, Ip in succ(a, I):
            if Ip == 0: exits['zero'] += 1
            elif Ip > 0: exits['pos'] += 1
            elif Ip < -M: exits['below'] += 1
            else: rows.append(node(a, I)); cols.append(node(b, Ip))
N = nA*M
G = csr_matrix((np.ones(len(rows), np.int8), (rows, cols)), shape=(N, N))
nc, comp = connected_components(G, directed=True, connection='strong')
sizes = np.bincount(comp)
loops = {r for r, c in zip(rows, cols) if r == c}
nontriv = sorted({c for c in range(nc) if sizes[c] > 1} | {comp[r] for r in loops})
in_scc = np.isin(comp, nontriv)
print(f'M={M} L={L} A-states={nA} nodes={N} edges={len(rows)} exits={exits} ({time.time()-t0:.1f}s)')
print(f'nontrivial SCCs={len(nontriv)}, nodes in them={int(in_scc.sum())} ({in_scc.mean():.3f})')
# coverage by |I| band
Iabs = (np.arange(N) % M) + 1
for lo, hi in [(1, 10), (11, 100), (101, 1000), (1001, 10**4), (10**4+1, 10**5), (10**5+1, 10**6)]:
    if lo > M: break
    m = (Iabs >= lo) & (Iabs <= min(hi, M))
    print(f'  |I| in [{lo},{min(hi,M)}]: SCC fraction {in_scc[m].mean():.3f}')
# can every negative node reach an SCC? (reverse BFS from SCC nodes)
Gt = G.T.tocsr()
reach = in_scc.copy(); frontier = np.nonzero(in_scc)[0]
while len(frontier):
    nb = np.unique(Gt[frontier].indices); nb = nb[~reach[nb]]
    reach[nb] = True; frontier = nb
print(f'nodes that can reach a nontrivial SCC: {reach.mean():.3f}')
# can SCC reach zero?
zero_src = set()
for a in S:
    for I in range(-M, 0):
        for v, d, b, J, Ip in succ(a, I):
            if Ip == 0: zero_src.add(node(a, I))
print('nodes with a direct edge to I=0:', sorted(decode(n) for n in zero_src)[:20], 'in SCC:', [bool(in_scc[n]) for n in zero_src])

def T1(x): return (3*x+1)/2 if x.denominator % 2 == 1 and (x.numerator % 2) else x/2
def par(x): return x.numerator % 2
def periodic_point(word):
    x = 0
    for i, v in enumerate(word): x = 3**v*x + (v << i)
    return Fr(x, 2**len(word) - 3**sum(word))
def coupled(xs, A):
    """exists r>=0 (p=r+mP>=1) and integer u with T^r x0=x1, T^r x1=x2, and H pattern matching A?"""
    orb = [xs[0]]
    while True:
        y = T1(orb[-1])
        if y == orb[0]: break
        orb.append(y)
    P = len(orb); res = []
    e = [round(np.log(a)/np.log(3)) for a in A]  # A_i=3^(maxH-H_i) -> H_i = -e_i + const
    H = [-x for x in e]; H = [h - H[0] for h in H]   # H relative to H_0
    for r in range(P):
        if orb[r] != xs[1]: continue
        y = xs[1]; n1 = 0; n0 = sum(par(o) for o in orb[:r])
        for _ in range(r): n1 += par(y); y = T1(y)
        if y != xs[2]: continue
        # H_1 = u, H_2 = 2u + (n1-n0) with u integer free (choose q')
        u = H[1]
        if H[2] == 2*u + (n1 - n0): res.append(r)
    return P, res
summary = []
if LB == 0:
    for c in nontriv:
        mem = np.nonzero(comp == c)[0]; Is=[-(m % M)-1 for m in mem]
        print(f'SCC#{c}: size={len(mem)} I in [{min(Is)},{max(Is)}]')
    sys.exit()
for c in nontriv:
    mem = np.nonzero(comp == c)[0]; ms = set(mem.tolist())
    sub = nx.DiGraph()
    for m in mem:
        a, I = decode(m)
        for v, d, b, J, Ip in succ(a, I):
            if -M <= Ip <= -1 and node(b, Ip) in ms:
                sub.add_edge(int(m), node(b, Ip), v=v, d=d, J=J)
    cyc = []
    for k, cy in enumerate(nx.simple_cycles(sub, length_bound=LB)):
        if k >= 5000: break
        cyc.append(cy)
    Is = [-(m % M)-1 for m in mem]
    ncoup = 0; nint = 0; rows_out = []
    for cy in sorted(cyc, key=lambda c: (len(c), max((m % M) for m in c))):
        words = [[], [], []]; seq = []
        for j, m in enumerate(cy):
            e = sub.edges[m, cy[(j+1) % len(cy)]]; a, I = decode(m)
            seq.append(f'[{a},{I},{"".join(map(str,e["v"]))},d{e["d"]},J{e["J"]}]')
            for i in range(3): words[i].append(e['v'][i])
        xs = [periodic_point(w) for w in words]
        a0, I0 = decode(cy[0])
        assert sum(l*A*x for l, A, x in zip(L_, a0, xs)) == I0
        P, rs = coupled(xs, a0)
        isint = all(x.denominator == 1 for x in xs)
        nint += isint; ncoup += bool(rs)
        rows_out.append((len(cy), ' '.join(seq), [str(x) for x in xs], rs, P))
    print(f'SCC#{c}: size={len(mem)} I in [{min(Is)},{max(Is)}]; simple cycles len<={LB}: {len(cyc)}'
          f' (cap 5000); integer triples {nint}; window-coupled (x1=T^p x0, x2=T^p x1, H matches A) {ncoup}')
    shown = 0
    for r in rows_out:
        if shown < SHOW or r[3]:
            if shown >= SHOW + 40: break
            print(f'   len{r[0]}: {r[1]}\n       x=({", ".join(r[2])}) coupled r={r[3]} (P={r[4]})')
            shown += 1
