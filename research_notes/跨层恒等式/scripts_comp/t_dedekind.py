"""Dedekind-sum / sawtooth relation search (exact rational linear algebra).
For every Lyndon word S<=SMAX with D>0 (3x+1, d=1) and Q>1 compute exact features, then
 (A) global search: is each word-dependent feature in the Q-span of {polys in S,K} + {D,1/D,G,Q,1/Q,
     Dedekind sums of D and Q} + previously listed features?  (constant rational coefficients)
 (B) class search: inside each (S,K) class (coefficients may depend on S,K,D), same question with
     {1, G, Q, 1/Q, s(2,Q), s(3,Q)} as constants.
Relations are found on a random subsample and verified on all words.
python -I -B t_dedekind.py [SMAX]"""
import sys, os, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cl_core import data, all_words, dedekind, saw, gcd
from fractions import Fraction as F
import sympy as sp
from collections import defaultdict

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
t0 = time.time()
random.seed(1)

def features(o):
    S, K, D, G, Q = o['S'], o['K'], o['D'], o['G'], o['Q']
    aD = abs(D)
    rho, fr, w = o['rho'], o['fr'], [int(c) for c in o['w']]
    sw = [saw(f) for f in fr]
    f = {}
    # class constants
    f['1'] = F(1); f['S'] = F(S); f['K'] = F(K); f['S2'] = F(S*S); f['SK'] = F(S*K); f['K2'] = F(K*K)
    f['Spar'] = F(S % 2)
    f['D'] = F(D); f['1/D'] = F(1, D)
    f['s(2,D)'] = dedekind(2, aD); f['s(3,D)'] = dedekind(3, aD); f['s(3^K,D)'] = dedekind(3**K, aD)
    f['s(2^-1 3,D)'] = dedekind(3*pow(2, -1, aD), aD)
    # arithmetic of the word
    f['G'] = F(G); f['Q'] = F(Q); f['1/Q'] = F(1, Q)
    f['s(2,Q)'] = dedekind(2, Q); f['s(3,Q)'] = dedekind(3, Q)
    # real-scale / digit layer
    f['sum frac'] = sum(fr)
    f['sum saw'] = sum(sw)
    f['sum kf'] = F(sum(o['kf']))
    f['sum x'] = sum(o['x'])
    f['sum kappa'] = F(sum(o['kap']))
    f['sum_odd frac'] = sum(fr[t] for t in range(S) if w[t])
    f['sum_odd saw'] = sum(sw[t] for t in range(S) if w[t])
    f['sum km'] = F(sum(o['km']))
    f['sum g'] = F(sum(o['g']))
    f['sum e'] = F(sum(o['e']))
    f['sum e^2'] = F(sum(v*v for v in o['e']))
    f['sum parity bits'] = F(sum((o['km'][t] - o['g'][t]) % 2 for t in range(S)))
    f['sum U/Q'] = F(sum(o['U']), Q)
    f['sum n'] = F(sum(o['n']))
    # Dedekind-type sums of the word
    f['s(rho0,D)'] = dedekind(rho[0], aD)
    f['sum_t s(rho_t,D)'] = sum(dedekind(r, aD) for r in rho)
    f['s(X0 2^-S,D)'] = dedekind(rho[0]*pow(2, -S, aD) % aD, aD)
    f['orbit O'] = sum(sw[t]*sw[(t+1) % S] for t in range(S))
    f['sum saw^2'] = sum(v*v for v in sw)
    f['sum ((2rho/D))'] = sum(saw(2*v) for v in fr)
    f['sum ((3rho/D))'] = sum(saw(3*v) for v in fr)
    f['sum ((rho/2D))'] = sum(saw(v/2) for v in fr)
    return f

BASE_GLOBAL = ['1', 'S', 'K', 'S2', 'SK', 'K2', 'Spar', 'D', '1/D', 's(2,D)', 's(3,D)', 's(3^K,D)', 's(2^-1 3,D)',
               'G', 'Q', '1/Q', 's(2,Q)', 's(3,Q)']
WORDF = ['sum frac', 'sum saw', 'sum kf', 'sum x', 'sum kappa', 'sum_odd frac', 'sum_odd saw', 'sum km', 'sum g',
         'sum e', 'sum e^2', 'sum parity bits', 'sum U/Q', 'sum n',
         's(rho0,D)', 'sum_t s(rho_t,D)', 's(X0 2^-S,D)', 'orbit O', 'sum saw^2', 'sum ((2rho/D))', 'sum ((3rho/D))',
         'sum ((rho/2D))']

rows = []
for w in all_words(SMAX):
    o = data(w)
    if o['Q'] == 1: continue
    rows.append((o['S'], o['K'], o['w'], features(o)))
print('words with Q>1: %d   (feature time %.1fs)' % (len(rows), time.time() - t0))

def incremental(rowsel, names, label, nsample=None, verify_rows=None):
    """For each name in order: test whether it lies in span of the previous ones on the sample;
    if yes, print the relation and verify on verify_rows."""
    samp = rowsel if nsample is None or len(rowsel) <= nsample else random.sample(rowsel, nsample)
    kept = []
    out = []
    for nm in names:
        cols = kept + [nm]
        M = sp.Matrix([[sp.Rational(r[3][c].numerator, r[3][c].denominator) for c in cols] for r in samp])
        ns = M.nullspace()
        if not ns:
            kept.append(nm); continue
        v = ns[0]
        if v[-1] == 0:   # dependency among kept (should not happen)
            kept.append(nm); continue
        v = v / (-v[-1])     # nm = sum c_i kept_i
        lcm = sp.ilcm(*[sp.fraction(c)[1] for c in v])
        rel = {cols[i]: v[i] for i in range(len(cols) - 1) if v[i] != 0}
        # verify on all rows
        bad = 0
        for r in (verify_rows if verify_rows is not None else rowsel):
            val = sum(F(int(sp.fraction(c)[0]), int(sp.fraction(c)[1]))*r[3][k] for k, c in rel.items())
            if val != r[3][nm]: bad += 1
        out.append((nm, rel, bad))
        print('  [%s] %s = %s   (violations on verify set: %d)' % (label, nm,
              ' + '.join('(%s)*%s' % (c, k) for k, c in rel.items()) or '0', bad))
    return kept, out

print('\n(A) GLOBAL constant-coefficient search over all Q>1 words (sample 160 rows):')
names = BASE_GLOBAL + WORDF
kept, outA = incremental(rows, names, 'global', nsample=160)
print('  independent features:', len(kept), 'of', len(names))
print('  time %.1fs' % (time.time() - t0))

print('\n(B) per-(S,K)-class search (class-dependent coefficients), classes with >= 60 words:')
bycls = defaultdict(list)
for r in rows: bycls[r[0], r[1]].append(r)
BASE_CLASS = ['1', 'G', 'Q', '1/Q', 's(2,Q)', 's(3,Q)']
summary = defaultdict(list)
for key in sorted(bycls):
    rs = bycls[key]
    if len(rs) < 60: continue
    print(' class S=%d K=%d D=%d words=%d' % (key[0], key[1], 2**key[0] - 3**key[1], len(rs)))
    kept, out = incremental(rs, BASE_CLASS + WORDF, 'S%dK%d' % key, nsample=70)
    for nm, rel, bad in out: summary[nm].append((key, tuple(sorted(rel)), bad))
print('\nclass summary: feature -> set of supporting-feature tuples (and total violations)')
for nm in summary:
    tups = {}
    for key, t, bad in summary[nm]: tups.setdefault(t, [0, 0]); tups[t][0] += 1; tups[t][1] += bad
    print('  ', nm, {k: v for k, v in tups.items()})
print('total time %.1fs' % (time.time() - t0))
