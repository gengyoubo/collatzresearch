"""Arctic (max-plus) cycle-exclusion certificates over Z, with no positivity / WF.

Phi(c w d) = cvec (x) M_{w1} (x) ... (x) M_{wn} (x) dvec   (max-plus, -inf allowed)
Requirements:
  every rule l->r : [l] >= [r] entrywise              (weak, preserved by contexts)
  every rule in S : [l] >> [r]  (strict where finite)  (strict, preserved by contexts
                     because cvec[0] and every M[0][0] are finite)
No lower bound on Phi.  Any SAT answer is a proof that no SRS cycle uses a rule of S;
for S = {bd->gd} or {ad->d} or {ce,cf,cg} that is equivalent to "no nontrivial Collatz cycle"
(for T) -- so a SAT answer on T must be re-verified independently.  T' (3x-1) must be UNSAT.

Usage: python arctic_z_cycle.py dim K strictset [prime] [timeout_s]
  strictset in {bd, ad, c}
"""
import sys
from z3 import Int, Bool, And, Or, Not, If, Solver, sat, unsat, BoolVal

dim, K, sset = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
prime = 'prime' in sys.argv[4:]
tmo = int(sys.argv[-1]) if sys.argv[-1].isdigit() and len(sys.argv) > 5 else 600

RULES = [('ad', 'd'), ('bd', 'gd'), ('ae', 'ea'), ('af', 'eb'), ('ag', 'fa'),
         ('be', 'fb'), ('bf', 'ga'), ('bg', 'gb'), ('ce', 'cb'), ('cf', 'caa'),
         ('cg', 'cab')]
if prime:
    RULES[1] = ('bd', 'fd')
STRICT = {'bd': [RULES[1]], 'ad': [RULES[0]], 'c': RULES[8:]}[sset]

S = Solver()
S.set('timeout', tmo * 1000)


class A:  # arctic number: (finite flag, value)
    def __init__(self, fin, val):
        self.fin, self.val = fin, val


def var(name, mustfin=False):
    f, v = Bool(name + '_f'), Int(name)
    S.add(v >= -K, v <= K)
    if mustfin:
        S.add(f)
    return A(f, v)


def amax(xs):
    out = xs[0]
    for x in xs[1:]:
        fin = Or(out.fin, x.fin)
        val = If(And(out.fin, x.fin), If(out.val >= x.val, out.val, x.val),
                 If(out.fin, out.val, x.val))
        out = A(fin, val)
    return out


def aplus(x, y):
    return A(And(x.fin, y.fin), x.val + y.val)


def ge(x, y):
    return Or(Not(y.fin), And(x.fin, x.val >= y.val))


def gg(x, y):  # strict, -inf = -inf allowed
    return Or(And(Not(x.fin), Not(y.fin)), And(x.fin, Or(Not(y.fin), x.val > y.val)))


M = {s: [[var(f'M{s}{i}{j}', i == 0 and j == 0) for j in range(dim)] for i in range(dim)]
     for s in 'abefg'}
cvec = [var(f'c{j}', j == 0) for j in range(dim)]
dvec = [var(f'd{i}', i == 0 and sset == 'c') for i in range(dim)]


def mul(X, Y):  # matrices as lists of rows; vectors as 1xn or nx1
    n, m, p = len(X), len(Y), len(Y[0])
    return [[amax([aplus(X[i][k], Y[k][j]) for k in range(m)]) for j in range(p)] for i in range(n)]


def interp(word):
    """word may start with c and/or end with d; returns matrix/vector."""
    mats = []
    for ch in word:
        if ch == 'c':
            mats.append([cvec])
        elif ch == 'd':
            mats.append([[x] for x in dvec])
        else:
            mats.append(M[ch])
    out = mats[0]
    for X in mats[1:]:
        out = mul(out, X)
    return out


for (l, r) in RULES:
    L, R = interp(l), interp(r)
    rel = gg if (l, r) in STRICT else ge
    S.add(And([rel(L[i][j], R[i][j]) for i in range(len(L)) for j in range(len(L[0]))]))
    if (l, r) in STRICT:
        S.add(L[0][0].fin)  # finite first coordinate on the strict side

res = S.check()
print(f'dim={dim} K={K} strict={sset} {"T-prime" if prime else "T"}: {res}')
if res == sat:
    m = S.model()

    def show(x):
        return str(m.eval(x.val)) if m.eval(x.fin) else '-inf'
    for s in 'abefg':
        print(s, [[show(x) for x in row] for row in M[s]])
    print('c', [show(x) for x in cvec])
    print('d', [show(x) for x in dvec])
