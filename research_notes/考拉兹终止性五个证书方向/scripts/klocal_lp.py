"""k-local linear cycle-exclusion certificates for the YAH system T (and T').

Phi(s) = sum over length-k windows gamma of the padded string #^{k-1} s #^{k-1}
of w(gamma).  We ask for w with
    Phi(u l v) >= Phi(u r v)        for every rule l->r and every context,
    Phi(u l v) >= Phi(u r v) + 1    for the strict rule (default bd->gd).
No lower bound / well-foundedness is required.  Because the change of Phi
depends only on k-1 symbols on each side, this is a finite LP.

If infeasible, the Farkas dual is a nonnegative combination of (rule, context)
steps with zero net change of every window count that uses the strict rule:
a "k-local fake cycle".  We print a sparse one.

Usage: python klocal_lp.py k [prime] [strict_rule]
"""
import sys
from itertools import product
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix

T = [('ad', 'd'), ('bd', 'gd'), ('ae', 'ea'), ('af', 'eb'), ('ag', 'fa'),
     ('be', 'fb'), ('bf', 'ga'), ('bg', 'gb'), ('ce', 'cb'), ('cf', 'caa'),
     ('cg', 'cab')]
SIG = 'abefg'


def windows(s, k):
    return Counter(s[i:i + k] for i in range(len(s) - k + 1))


def contexts(k):
    m = k - 1
    lefts, rights = set(), set()
    for j in range(m + 1):
        for x in product(SIG, repeat=j):
            x = ''.join(x)
            lefts.add(('#' * m + 'c' + x)[-m:] if m else '')
            rights.add((x + 'd' + '#' * m)[:m] if m else '')
    return sorted(lefts), sorted(rights)


def build(k, rules, strict):
    lefts, rights = contexts(k)
    m = k - 1
    rows, meta = [], []
    for (l, r) in rules:
        Ls = ['#' * m] if l.startswith('c') else lefts
        Rs = ['#' * m] if l.endswith('d') else rights
        for L in Ls:
            for R in Rs:
                if l.startswith('c') and m and L != '#' * m:
                    continue
                wl, wr = windows(L + l + R, k), windows(L + r + R, k)
                diff = {g: wl[g] - wr[g] for g in set(wl) | set(wr) if wl[g] != wr[g]}
                rows.append(diff)
                meta.append((l, r, L, R))
    keys = sorted({g for d in rows for g in d})
    idx = {g: i for i, g in enumerate(keys)}
    A = lil_matrix((len(rows), len(keys)))
    for i, d in enumerate(rows):
        for g, v in d.items():
            A[i, idx[g]] = v
    isstrict = np.array([(l, r) == strict for (l, r, _, _) in meta])
    return csr_matrix(A), keys, meta, isstrict


def main():
    k = int(sys.argv[1])
    prime = len(sys.argv) > 2 and sys.argv[2] == 'prime'
    rules = [(l, r) if (l, r) != ('bd', 'gd') or not prime else ('bd', 'fd') for (l, r) in T]
    strict = ('bd', 'fd') if prime else ('bd', 'gd')
    if len(sys.argv) > 3:
        strict = tuple(sys.argv[3].split('->'))
    A, keys, meta, isstrict = build(k, rules, strict)
    nr, nv = A.shape
    print(f'k={k} {"T-prime" if prime else "T"} strict={strict}: {nr} constraints, {nv} window weights')
    # primal: A w >= b  <=>  -A w <= -b
    b = isstrict.astype(float)
    res = linprog(np.zeros(nv), A_ub=-A, b_ub=-b, bounds=[(None, None)] * nv, method='highs')
    if res.status == 0:
        print('FEASIBLE: certificate found')
        w = res.x
        nz = [(keys[i], round(w[i], 4)) for i in range(nv) if abs(w[i]) > 1e-9]
        print(nz[:60])
        return
    print('INFEASIBLE (status', res.status, ') -- extracting a sparse fake cycle')
    # dual: y >= 0, y^T A = 0, sum_{strict} y = 1, minimise sum y
    Aeq = csr_matrix(np.vstack([A.T.toarray(), isstrict.astype(float)[None, :]]))
    beq = np.zeros(nv + 1)
    beq[-1] = 1
    dres = linprog(np.ones(nr), A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * nr, method='highs')
    y = dres.x
    used = [(meta[i], y[i]) for i in range(nr) if y[i] > 1e-9]
    used.sort(key=lambda t: -t[1])
    print(f'fake cycle: {len(used)} (rule,context) steps, total weight {y.sum():.4f}')
    for (l, r, L, R), v in used:
        print(f'  {v:8.4f}   {L}[{l}->{r}]{R}')


if __name__ == '__main__':
    main()
