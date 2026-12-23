"""Multi-scale coupled (A,I) automaton: several functionals I^{(k)} on shared tracks of ONE orbit.
Tracks are positions t+o_j (o_0=0); heights G_j=N_t(o_j)-(q'-multiple) evolve by G_j += b_j-b_0 (G_0=0).
Each functional f=(i0,i1,i2) has H=(G_i0,G_i1,G_i2), A_k=3^{maxH-H_k}; two-layer: span(H)<=1.
Step with bits b: raw_k=A_k 3^{1-b_ik}, d=min raw, J=sum l_k A_k b_ik, legal iff I=b_i0+b_i2 mod 2, 2d|3I+J,
I'=(3I+J)/(2d).  Models:
  single : tracks (0,p,2p),           functionals [(0,1,2)]
  p2p    : tracks (0,p,2p,4p),        functionals [(0,1,2),(0,2,3)]     (scale p and 2p, q''=2q')
  pq     : tracks (0,p,2p,q,2q),      functionals [(0,1,2),(0,3,4)]     (generic p,q)
  trip   : tracks (0,p,2p,3p,4p),     functionals [(0,1,2),(1,2,3),(2,3,4)]  (I^p at t,t+p,t+2p;
           by the exact identity z^{2p}_t = z_t+2r z_{t+p}+r r' z_{t+2p}, this also determines I^{2p}_t)
Negative subgraph: primary functional in [-M,-1]; others in [-M,M] ('free') or [-M,-1] ('allneg').
usage: python -I joint_auto.py model M mode"""
import sys, time, itertools
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

MODELS = {'single': (3, [(0, 1, 2)]), 'p2p': (4, [(0, 1, 2), (0, 2, 3)]),
          'pq': (5, [(0, 1, 2), (0, 3, 4)]), 'trip': (5, [(0, 1, 2), (1, 2, 3), (2, 3, 4)]),
          'p2pL2': (4, [(0, 1, 2), (0, 2, 3)]), 'singleL2': (3, [(0, 1, 2)])}
LAYERS = {'p2pL2': (1, 2), 'singleL2': (2,)}   # max span per functional (default 1 = two-layer)
L = (1, -2, 1)

def hstates(nt, funs, lay=None):
    """reachable height vectors (G_0=0) with all functionals within their layer bound"""
    lay = lay or (1,)*len(funs)
    def ok(G): return all(max(G[i] for i in f)-min(G[i] for i in f) <= l for f, l in zip(funs, lay))
    start = [G for G in itertools.product(range(-4, 5), repeat=nt-1)]
    start = [(0,)+G for G in start if ok((0,)+G)]
    seen = set(start); st = list(start); trans = {}
    while st:
        G = st.pop(); lst = []
        for b in itertools.product((0, 1), repeat=nt):
            G2 = tuple(G[j]+b[j]-b[0] for j in range(nt))
            if ok(G2):
                lst.append((b, G2))
                if G2 not in seen: seen.add(G2); st.append(G2)
        trans[G] = lst
    return sorted(seen), trans

def fun_step(G, b, f):
    H = [G[i] for i in f]; m = max(H); A = [3**(m-h) for h in H]
    raw = [A[k]*3**(1-b[f[k]]) for k in range(3)]; d = min(raw)
    J = sum(L[k]*A[k]*b[f[k]] for k in range(3))
    return d, J, (b[f[0]]+b[f[2]]) & 1, tuple(A)

def build(model, M, mode):
    nt, funs = MODELS[model]
    HS, TR = hstates(nt, funs, LAYERS.get(model)); hidx = {G: i for i, G in enumerate(HS)}
    nf = len(funs)
    rng = [np.arange(-M, 0)] + [np.arange(-M, 0) if mode == 'allneg' else np.arange(-M, M+1) for _ in range(nf-1)]
    sizes = [len(r) for r in rng]; per = int(np.prod(sizes))
    grids = np.meshgrid(*rng, indexing='ij'); vals = [g.ravel() for g in grids]
    def enc(vs):  # values -> local index
        idx = np.zeros_like(vs[0])
        for k in range(nf):
            idx = idx*sizes[k] + (vs[k] - rng[k][0])
        return idx
    rows = []; cols = []; zero_exit = np.zeros(len(HS)*per, bool)
    for G in HS:
        base = hidx[G]*per
        for b, G2 in TR[G]:
            mask = np.ones(per, bool); new = []
            for f in funs:
                d, J, par, _ = fun_step(G, b, f)
                k = funs.index(f); I = vals[k]
                num = 3*I + J
                m = ((I & 1) == par) & (num % (2*d) == 0)
                mask &= m; new.append(num//(2*d))
            if not mask.any(): continue
            # exits of the primary functional to 0
            okr = mask.copy()
            for k in range(1, nf):
                okr &= (new[k] >= rng[k][0]) & (new[k] <= rng[k][-1])
            zero_exit[base + np.nonzero(okr & (new[0] == 0))[0]] = True
            keep = mask.copy()
            for k in range(nf):
                keep &= (new[k] >= rng[k][0]) & (new[k] <= rng[k][-1])
            src = np.nonzero(keep)[0]
            dst = hidx[G2]*per + enc([nv[keep] for nv in new])
            rows.append(base+src); cols.append(dst)
    rows = np.concatenate(rows); cols = np.concatenate(cols)
    N = len(HS)*per
    return HS, per, N, rows, cols, zero_exit, sizes

def analyse(model, M, mode):
    t0 = time.time()
    HS, per, N, rows, cols, zero_exit, sizes = build(model, M, mode)
    G = csr_matrix((np.ones(len(rows), np.int8), (rows, cols)), shape=(N, N))
    nc, comp = connected_components(G, directed=True, connection='strong')
    sz = np.bincount(comp)
    loops = np.unique(comp[rows[rows == cols]])
    nontriv = np.union1d(np.nonzero(sz > 1)[0], loops)
    insc = np.isin(comp, nontriv)
    # reverse reachability to nontrivial SCC, and SCC -> zero exit (forward reach to zero)
    Gt = G.T.tocsr(); reach = insc.copy(); fr = np.nonzero(insc)[0]
    while len(fr):
        nb = np.unique(Gt[fr].indices); nb = nb[~reach[nb]]; reach[nb] = True; fr = nb
    # nodes that can reach a zero-exit (backward from zero_exit)
    rz = zero_exit.copy(); fr = np.nonzero(rz)[0]
    while len(fr):
        nb = np.unique(Gt[fr].indices); nb = nb[~rz[nb]]; rz[nb] = True; fr = nb
    big = sz[nontriv].max() if len(nontriv) else 0
    bigc = nontriv[np.argmax(sz[nontriv])] if len(nontriv) else -1
    big_to_zero = bool(rz[comp == bigc].any()) if bigc >= 0 else False
    # small-|I| SCCs: components all of whose nodes have |primary|<=2
    prim = -(np.arange(N) % per // int(np.prod(sizes[1:]))) - 1 + 0  # primary value index -> value
    prim = (np.arange(N) % per) // int(np.prod(sizes[1:])) - M      # value in [-M,-1]
    smalls = [c for c in nontriv if np.abs(prim[comp == c]).max() <= 2]
    print(f'{model:6s} M={M:5d} {mode:6s} hstates={len(HS):3d} nodes={N:>10,d} edges={len(rows):>11,d} '
          f'nontrivSCC={len(nontriv):6d} largest={big:>10,d} ({big/N:.3f} of nodes) inSCC={insc.mean():.3f} '
          f'reachSCC={reach.mean():.3f} largest->0:{big_to_zero} smallSCC(|I_p|<=2)={len(smalls)} '
          f'sizes={sorted(sz[smalls].tolist())[:8]} ({time.time()-t0:.1f}s)', flush=True)
    return dict(model=model, M=M, mode=mode, N=N, big=int(big), insc=float(insc.mean()))

if __name__ == '__main__':
    model, M, mode = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    analyse(model, M, mode)
