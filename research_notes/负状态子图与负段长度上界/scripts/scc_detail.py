import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from trans import transitions
M = int(sys.argv[1]); T = transitions(1); S = list(T); idx = {a: i for i, a in enumerate(S)}
node = lambda a, I: idx[a]*M + (-I-1)
rows, cols, zsrc = [], [], []
for a in S:
    for I in range(-M, 0):
        for v, d, b, J in T[a]:
            if (I & 1) != ((v[0]+v[2]) & 1) or (3*I+J) % (2*d): continue
            Ip = (3*I+J)//(2*d)
            if Ip == 0: zsrc.append((a, I, v, d, J))
            elif -M <= Ip < 0: rows.append(node(a, I)); cols.append(node(b, Ip))
N = 7*M
G = csr_matrix((np.ones(len(rows), np.int8), (rows, cols)), shape=(N, N))
nc, comp = connected_components(G, directed=True, connection='strong')
big = np.argmax(np.bincount(comp))
inbig = comp == big
print('edges into I=0:'); 
for a, I, v, d, J in zsrc: print('  ', a, I, ''.join(map(str, v)), 'd', d, 'J', J, 'in giant SCC:', bool(inbig[node(a, I)]))
Iabs = np.arange(N) % M + 1
mid = (Iabs > 100) & (Iabs <= M//10)
for a in S:
    for par in (0, 1):
        m = mid & (np.arange(N)//M == idx[a]) & (Iabs % 2 == par)
        print(a, 'I', 'even' if par == 0 else 'odd', 'fraction in giant SCC (100<|I|<=M/10):', round(float(inbig[m].mean()), 4))
# states not in giant SCC in [ -100,-1]
print('not in giant SCC, |I|<=12:', [(S[n//M], -(n % M)-1) for n in range(N) if not inbig[n] and (n % M) < 12])
# longest path from each node to zero avoiding... : is 0 reachable from giant SCC?
Gt = G.T.tocsr()
canz = np.zeros(N, bool)
for a, I, *_ in zsrc: canz[node(a, I)] = True
fr = np.nonzero(canz)[0]
while len(fr):
    nb = np.unique(Gt[fr].indices); nb = nb[~canz[nb]]; canz[nb] = True; fr = nb
print('fraction of negative nodes that can reach I=0 inside window:', canz.mean(), ' giant SCC reaches 0:', bool(canz[inbig].all()))
