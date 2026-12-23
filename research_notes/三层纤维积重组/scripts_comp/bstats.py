# bstats.py -- b-layer width / reversal stats per family; pair-of-layers counterexample matrix. usage: python -I bstats.py all.json
import sys, json
from collections import Counter, defaultdict
d = json.load(open(sys.argv[1]))
def fam(r):
    f = r['fam']
    if f in ('iv_rational', 'vi_BM'): f += ('_D>0' if int(r['D']) > 0 else '_D<0')
    return f
agg = defaultdict(list)
for r in d: agg[fam(r)].append(r)
print("family  | Wbal min/median/max | M_rev dist (g>=2) | min muS/T over wins (median)")
for f in sorted(agg):
    L = agg[f]; W = sorted(r['b_Wbal'] for r in L)
    M = Counter(r['b_Mrev'] for r in L if r['b_Mrev'] is not None)
    mu = sorted(min(w['muS_T'] for w in r['wins']) for r in L if r['wins'])
    print("%-20s %.3f/%.3f/%.3f  %s  %s" % (f, W[0], W[len(W)//2], W[-1], dict(M), round(mu[len(mu)//2], 3) if mu else None))
# q_s vs d check (sign convention: q_s = d * sign(n))
bad = [r['label'] for r in d if r.get('d') is not None and r['fam'] != 'vi_BM' and int(r['D'])//int(r['G']) != int(r['d'])*r['b_signx']*(1 if int(r['d'])>0 else -1)*(1 if int(r['d'])>0 else -1)]
ok = all(int(r['D'])//int(r['G']) == (int(r['d']) if r['b_signx']*int(r['d'])>0 else -int(r['d'])) for r in d if r.get('d') is not None and r['fam'] != 'vi_BM')
print("q_s == d*sign(n) for all primitive integer realisations:", ok)
# projection-pass matrix
def passes(r):
    a = r['a_m3'] and not r['a_trivword']; b = r['b_signD'] > 0; c = int(r['bw']) == 1
    return a, b, c
print("\nfamilies passing the target projection onto a pair of layers (counterexamples to a 2-layer criterion):")
for name, idx in (("{a,b}", (0, 1)), ("{a,c}", (0, 2)), ("{b,c}", (1, 2)), ("{a,b,c}", (0, 1, 2))):
    fs = Counter(fam(r) for r in d if all(passes(r)[i] for i in idx))
    print("  %-8s %s" % (name, dict(fs)))
print("\n{b,c} passing with word-identity dropped from a (a reads only m):",
      Counter(fam(r) for r in d if r['b_signD'] > 0 and int(r['bw']) == 1))
