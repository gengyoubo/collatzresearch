"""Nonnegative REAL matrix cycle-exclusion certificates (no well-foundedness).

Phi(c w d) = cvec . M_{w1} ... M_{wn} . dvec,  all entries real >= 0.
  weak   : [l] - [r] >= 0 entrywise            (preserved by nonnegative contexts)
  strict : additionally ([l] - [r])[0][0] > 0, with cvec[0] > 0, M[0][0] > 0
           (and dvec[0] > 0 for c-rules), so Phi(u l v) > Phi(u r v) in every context.
Values may shrink geometrically, so this is NOT well-founded (unlike natural matrices,
where Phi in N forces finitely many strict steps).

Usage: python real_cycle.py dim strictset [prime] [timeout_s]
"""
import sys
from z3 import Real, Solver, And, sat

dim, sset = int(sys.argv[1]), sys.argv[2]
prime = 'prime' in sys.argv[3:]
tmo = int(sys.argv[-1]) if sys.argv[-1].isdigit() else 600

RULES = [('ad', 'd'), ('bd', 'gd'), ('ae', 'ea'), ('af', 'eb'), ('ag', 'fa'),
         ('be', 'fb'), ('bf', 'ga'), ('bg', 'gb'), ('ce', 'cb'), ('cf', 'caa'),
         ('cg', 'cab')]
if prime:
    RULES[1] = ('bd', 'fd')
STRICT = {'bd': [RULES[1]], 'ad': [RULES[0]], 'c': RULES[8:]}[sset]

S = Solver()
S.set('timeout', tmo * 1000)


def var(n, pos=False):
    v = Real(n)
    S.add(v > 0 if pos else v >= 0)
    return v


M = {s: [[var(f'M{s}{i}{j}', i == j == 0) for j in range(dim)] for i in range(dim)] for s in 'abefg'}
cvec = [[var(f'c{j}', j == 0) for j in range(dim)]]
dvec = [[var(f'd{i}', i == 0 and sset == 'c')] for i in range(dim)]


def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


def interp(w):
    mats = [cvec if ch == 'c' else dvec if ch == 'd' else M[ch] for ch in w]
    out = mats[0]
    for X in mats[1:]:
        out = mul(out, X)
    return out


for (l, r) in RULES:
    L, R = interp(l), interp(r)
    S.add(And([L[i][j] >= R[i][j] for i in range(len(L)) for j in range(len(L[0]))]))
    if (l, r) in STRICT:
        S.add(L[0][0] > R[0][0])

res = S.check()
print(f'real dim={dim} strict={sset} {"T-prime" if prime else "T"}: {res}', flush=True)
if res == sat:
    m = S.model()
    for s in 'abefg':
        print(s, [[str(m.eval(x)) for x in row] for row in M[s]])
    print('c', [str(m.eval(x)) for x in cvec[0]])
    print('d', [str(m.eval(x[0])) for x in dvec])
