# extras.py -- dichotomy check, signed q_s glue, carry examples, 2-adic precision. usage: python -I extras.py all.json
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter, defaultdict
from math import gcd, log2
from fractions import Fraction as F
from core import numerators, carries
d = json.load(open(sys.argv[1]))
def fam(r):
    f = r['fam']
    if f in ('iv_rational', 'vi_BM'): f += ('_D>0' if int(r['D']) > 0 else '_D<0')
    return f

print("== (1) either-or dichotomy on windows with tl & alt (D>0 objects) ==")
cnt = defaultdict(Counter); neither = []
for r in d:
    if int(r['D']) <= 0: continue
    for W in r['wins']:
        if W['tl'] and W['alt']:
            k = 'zero' if W['zeros'] else ('small' if W['smallI'] else 'neither')
            cnt[fam(r)][k] += 1
            if k == 'neither': neither.append((r['label'], W['p'], W['q'], round(W['muS_T'], 3), round(W['mu_xmin'], 3), r['bw']))
for f in sorted(cnt): print("  %-22s %s" % (f, dict(cnt[f])))
print("  'neither' windows:", len(neither))
for x in neither[:20]: print("    ", x)

print("\n== (2) glue invariant q_s = D/G (signed) and m ==")
qs = defaultdict(Counter)
for r in d:
    q = int(r['D'])//int(r['G'])
    qs[fam(r)][(r['m'], q if abs(q) < 10 else ('|q|>=10', 1 if q > 0 else -1))] += 1
for f in sorted(qs): print("  %-22s %s" % (f, qs[f].most_common(6)))
ok = all(int(r['D'])//int(r['G']) == int(r['d']) for r in d if r['fam'] in ('iii_3x+q', 'iii_3x-q', 'ii_neg3x+1', 'v_mx+1', 'i_trivial'))
print("  q_s == realisation constant d for all primitive integer-cycle families:", ok)
print("  objects with (m, q_s) == (3, +1):", [r['label'] for r in d if r['m'] == 3 and int(r['D'])//int(r['G']) == 1])

print("\n== (3) carry sequences (N=|D|) for named cycles ==")
names = {'3x+1 {1,2}', '3x+1 cycle -17', '3x+13 min 131', 'rat 00111101', '5x+1 min 1', 'rat 00101'}
for r in d:
    if r['label'] in names:
        w = [int(ch) for ch in r['w']]; c, D, K = numerators(w, r['m'])
        k, rho, kap = carries(c, D, w, r['m'], abs(D))
        sig = 1 if D > 0 else -1
        print("  %-16s m=%d D=%d sigma=%+d b_w=%s" % (r['label'], r['m'], D, sig, r['bw']))
        print("     w    =", r['w']); print("     k_t  =", k[:26]); print("     rho_t=", rho[:26]); print("     kap_t=", kap[:26])
        G = gcd(c[0], abs(D))
        if G < abs(D):
            k2, rho2, kap2 = carries(c, D, w, r['m'], G)
            print("     N=G=%d: k_t=%s  kappa all 0: %s  recursion const D/G=%d" % (G, k2[:16], all(v == 0 for v in kap2), D//G))

print("\n== (4) 2-adic precision needed to see integrality/sign from the a-layer ==")
# For x=n/b (b odd>1), digits periodic after preperiod; for integers eventually constant after ~log2|n|.
rows = []
for r in d:
    if r['m'] != 3: continue
    w = [int(ch) for ch in r['w']]; c, D, K = numerators(w)
    x = F(c[0], D); n, b = x.numerator, x.denominator
    if b > 10**6: continue
    seen = {}; k = 0
    while n not in seen:
        seen[n] = k; dg = n & 1; n = (n - dg*b)//2; k += 1
    pre = seen[n]; per = k - pre
    rows.append((fam(r), pre, per, abs(float(x)), b))
agg = defaultdict(list)
for f, pre, per, ax, b in rows: agg[f].append((pre, per, log2(ax) if ax > 0 else 0, b))
for f in sorted(agg):
    L = agg[f]
    print("  %-22s n=%d  mean preperiod %.1f  mean period %.1f  mean log2|x0| %.2f  frac(preperiod <= ceil(log2|x0|)+2) %.3f" % (
        f, len(L), sum(a for a, _, _, _ in L)/len(L), sum(p for _, p, _, _ in L)/len(L), sum(l for _, _, l, _ in L)/len(L),
        sum(1 for a, _, l, _ in L if a <= max(0, int(l)+1)+2)/len(L)))

print("\n== (5) Phi1-type (3x+P) : carries relative to N=|D|/P part ==")
for r in d:
    if r['fam'] == 'iii_3x+q' and r.get('c_bw_div_P') and r['g'] >= 2 and r['label'].startswith('3x+13 '):
        w = [int(ch) for ch in r['w']]; c, D, K = numerators(w)
        P = int(r['c_Phi1']); Q = abs(D)//abs(P)
        k2, rho2, kap2 = carries(c, D, w, 3, Q)
        print("  %s: D=%d P=%d Q=%d  kappa^(Q) all zero: %s ; recursion const D/Q=%d" % (r['label'], D, P, Q, all(v == 0 for v in kap2), D//Q))
