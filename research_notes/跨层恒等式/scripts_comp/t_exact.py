"""Exact identity checks on all Lyndon words S<=SMAX (D>0, 3x+1) and the obstruction families.
 (I1) E(w) := sum_t e_t m^{K-N_{t+1}} 2^t  equals (X_0 - D n_0)/(2m), and gcd(E, |D|) = G.
 (I1') the same for every rotation t: E_t = -G U_t.
 (V)  p-adic valuations of X_t for p | D: min(v_p(X_t), v_p(D)) = v_p(G); is v_p(X_t) itself constant?
 (S)  sum identities: sum (2-a_t) x_t = -d K * sign?  (exact: sum_t (2 - a_t) X_t = d K D),
      sum kappa = sum (a_t-2) frac_t ; 2m sum e = sum (a_t-2)(n_t - x_t); 2 sum U = sum a U - Q sum e.
python -I -B t_exact.py [SMAX]"""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cl_core import data, all_words, factor, vp, gcd
from fam_list import family_objects
from fractions import Fraction as F
from collections import Counter

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
t0 = time.time()
objs = [('3x+1 D>0', 3, 1, w) for w in all_words(SMAX)] + [(nm, m, d, w) for nm, m, d, w, _ in family_objects()]
cnt = Counter(); vconst = Counter(); vexceed = []
for nm, m, d, w in objs:
    o = data(w, m, d)
    S, K, D, G, Q = o['S'], o['K'], o['D'], o['G'], o['Q']
    aD = abs(D); mm = 2*m
    e, n, X, N, U = o['e'], o['n'], o['X'], o['N'], o['U']
    # I1 for every rotation
    ok = True
    for t0r in range(S):
        Et = 0
        for j in range(S):
            t = (t0r + j) % S
            Nj = sum(w[(t0r + i) % S] for i in range(j+1))
            Et += e[t]*m**(K - Nj)*2**j
        lhs = F(X[t0r] - D*n[t0r], mm)
        if Et != lhs or Et != -G*U[t0r] or gcd(Et, aD) != G: ok = False
    cnt[nm, 'I1 ok'] += ok; cnt[nm, 'objects'] += 1
    # sums
    cnt[nm, 'sum(2-a)X = dKD'] += (sum((2 - o['a'][t])*X[t] for t in range(S)) == d*K*D)
    cnt[nm, 'sum kappa = sum (a-2) frac'] += (sum(o['kap']) == sum((o['a'][t]-2)*o['fr'][t] for t in range(S)))
    cnt[nm, '2m sum e = sum (a-2)(n-x)'] += (mm*sum(e) == sum((o['a'][t]-2)*(n[t]-o['x'][t]) for t in range(S)))
    # valuations
    for p, k in factor(aD).items():
        vs = [vp(x, p) for x in X]
        vG = vp(G, p)
        if any(min(v, k) != vG for v in vs): cnt[nm, 'VALUATION RULE FAILS'] += 1
        if len(set(vs)) == 1: vconst[nm, 'const'] += 1
        else:
            vconst[nm, "nonconst"] += 1; vconst[nm, "nonconst with p|Q (should be 0)"] += (Q % p == 0)
            if len(vexceed) < 12: vexceed.append((nm, o['w'], p, k, vG, vs))
for k in sorted(cnt): print(k, cnt[k])
print('v_p(X_t) constant / nonconstant (over pairs (word,p|D)):', dict(vconst))
print('examples of non-constant v_p(X_t) (name, w, p, v_p(D), v_p(G), v_p(X_t) list):')
for z in vexceed: print('  ', z)
print('time %.1fs' % (time.time() - t0))
