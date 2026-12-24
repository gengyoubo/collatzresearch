"""Legendre/Kummer-type search: base-2/base-3 digit sums, carries and valuations of C_t, kf_t, km_t, U_t.
Exact integer features per word (3x+1, D>0, all Q), incremental rational span test (global, constant
coefficients) on a random sample of 200 words, verified on all words S<=SMAX.
Also checks: sum_{odd t} v_2(3C_t + D) = S ; v_2(C_t) = zero-run length starting at t ; v_3(C_t) = 0 ;
product identity prod_{odd}(3X_t + dD) = 2^S prod_{odd} X_t (all families).
python -I -B t_digits.py [SMAX]"""
import sys, os, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cl_core import data, all_words, s2, s3, vp
from fam_list import family_objects
from fractions import Fraction as F
import sympy as sp
from collections import Counter

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
random.seed(2)
t0 = time.time()

def run0(w, t):
    S = len(w); l = 0
    while l < S and w[(t+l) % S] == 0: l += 1
    return l

def feats(o):
    S, K, D = o['S'], o['K'], o['D']; C = o['C']; w = [int(c) for c in o['w']]
    f = {}
    f['1'] = 1; f['S'] = S; f['K'] = K; f['S2'] = S*S; f['SK'] = S*K; f['K2'] = K*K
    f['bitlen D'] = D.bit_length(); f['s2 D'] = s2(D); f['s3 D'] = s3(D); f['G'] = o['G']
    f['sum v2 C'] = sum(vp(c, 2) for c in C)
    f['sum s2 C'] = sum(s2(c) for c in C)
    f['sum s3 C'] = sum(s3(c) for c in C)
    f['sum_odd s2 C'] = sum(s2(C[t]) for t in range(S) if w[t])
    f['sum_odd s2 3C'] = sum(s2(3*C[t]) for t in range(S) if w[t])
    f['sum_odd s2 C_{t+1}'] = sum(s2(C[(t+1) % S]) for t in range(S) if w[t])
    f['carries2 (3C+D)'] = sum(s2(3*C[t]) + s2(D) - s2(C[(t+1) % S]) for t in range(S) if w[t])
    f['carries3 (3C+D)*2'] = sum(s3(3*C[t]) + s3(D) - s3(2*C[(t+1) % S]) for t in range(S) if w[t])
    f['sum bitlen C'] = sum(c.bit_length() for c in C)
    f['sum kappa'] = sum(o['kap']); f['sum kf'] = sum(o['kf'])
    f['sum s2 kf'] = sum(s2(v) for v in o['kf']); f['sum s3 kf'] = sum(s3(v) for v in o['kf'])
    f['sum s2 rho'] = sum(s2(v) for v in o['rho'])
    f['sum s2 km'] = sum(s2(v) for v in o['km']); f['sum s2 U'] = sum(s2(v) for v in o['U'])
    f['sum s3 U'] = sum(s3(v) for v in o['U'])
    f['sum kf mod 2'] = sum(v % 2 for v in o['kf']); f['sum km mod2'] = sum(v % 2 for v in o['km'])
    f['zero-run sum l(l+1)/2'] = sum(run0(w, t) for t in range(S))
    return f

rows = []; chk = Counter()
for w in all_words(SMAX):
    o = data(w)
    rows.append(feats(o))
    C = o['C']; S = o['S']; D = o['D']
    chk['words'] += 1
    chk['sum_odd v2(3C+D)=S'] += (sum(vp(3*C[t] + D, 2) for t in range(S) if w[t]) == S)
    chk['v2(C_t)=zero-run'] += all(vp(C[t], 2) == run0(w, t) for t in range(S))
    chk['v3(C_t)=0'] += all(C[t] % 3 for t in range(S))
fam_ok = Counter()
for nm, m, d, w, _ in family_objects():
    o = data(w, m, d); X = o['X']; S = o['S']; D = o['D']
    lhs = 1; rhs = 2**S
    for t in range(S):
        if w[t]: lhs *= (m*X[t] + d*D); rhs *= X[t]
    fam_ok[nm, 'product id', lhs == rhs] += 1
    fam_ok[nm, 'sum_odd v2(mX+dD)=S', sum(vp(m*X[t] + d*D, 2) for t in range(S) if w[t]) == S] += 1
print('pure-word valuation checks (3x+1 D>0):', dict(chk))
print('families:', dict(fam_ok))
print('rows %d  time %.1fs' % (len(rows), time.time() - t0))

names = list(rows[0].keys())
samp = random.sample(rows, 200)
kept = []
for nm in names:
    cols = kept + [nm]
    M = sp.Matrix([[r[c] for c in cols] for r in samp])
    ns = M.nullspace()
    if not ns or ns[0][-1] == 0: kept.append(nm); continue
    v = ns[0]/(-ns[0][-1])
    rel = {cols[i]: v[i] for i in range(len(cols)-1) if v[i] != 0}
    bad = sum(1 for r in rows if sum(F(int(sp.fraction(c)[0]), int(sp.fraction(c)[1]))*r[k] for k, c in rel.items()) != r[nm])
    print('  %s = %s   (violations on all %d words: %d)' % (nm, ' + '.join('(%s)*%s' % (c, k) for k, c in rel.items()) or '0', len(rows), bad))
print('independent: %d of %d   time %.1fs' % (len(kept), len(names), time.time() - t0))
