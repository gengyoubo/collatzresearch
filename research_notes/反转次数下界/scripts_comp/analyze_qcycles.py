"""M_flip for integer cycles of 3x+q / 3x-q (q<=10^4) with 3|S, 3|R, gcd(a,b)=1.
Compare with rational baseline: exhaustive for S<=30 (mw_table.csv), and for
each cycle with S>30 a random baseline of words with the same (S,R) and
matched aW (rejection sampling from 'perturbed' words, see below)."""
import sys, os, random, collections, csv
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mflip import analyze, int_bound
from math import gcd

random.seed(1)
rows = []
for line in open('qcycles.txt'):
    s, q, S, R, mn, w = line.split()
    s, q, S, R, mn = int(s), int(q), int(S), int(R), int(mn)
    if S % 3 or R % 3 or gcd(S//3, R//3) != 1: continue
    r = analyze(w)
    # sanity: q * x_min = mn (integer cycle of 3x+sq), sign
    from fractions import Fraction as F
    x0 = F(r['c'][0], r['D'])
    assert (r['sign'] == '+') == (s == 1)
    assert abs(x0) * q == mn, (line, x0)
    assert r['zeros'] == 0
    rows.append((s, q, S, R, mn, w, r))
print('cycles with 3|S,3|R,gcd(a,b)=1:', len(rows))
# baseline exhaustive tables
tab = collections.defaultdict(collections.Counter)    # (a,b) -> M counts
tabW = collections.defaultdict(collections.Counter)   # (a,b,aW)-> M counts
for r in csv.DictReader(open('mw_table.csv')):
    a, b, aW, M, c = int(r['a']), int(r['b']), int(r['aW']), int(r['M']), int(r['count'])
    tab[(a, b)][M] += c; tabW[(a, b, aW)][M] += c

def mean(cn):
    n = sum(cn.values()); return sum(k*v for k, v in cn.items())/n if n else float('nan')

# ---- (A) S<=30: compare with exhaustive distribution conditioned on aW
excessA = []; cntA = 0
byab = collections.defaultdict(list)
for s, q, S, R, mn, w, r in rows:
    if S <= 30:
        cntA += 1
        a, b = r['a'], r['b']
        e = mean(tabW[(a, b, r['aW'])])
        excessA.append(r['M'] - e)
        byab[(a, b)].append(r['M'])
print('\n(A) S<=30 integer cycles:', cntA)
for k in sorted(byab):
    print('  (a,b)=%s n=%d  M-hist(int)=%s  mean int=%.2f  mean all-necklace=%.2f' % (
        k, len(byab[k]), dict(sorted(collections.Counter(byab[k]).items())), sum(byab[k])/len(byab[k]), mean(tab[k])))
print('  mean of (M - E[M | a,b,aW]) over these =', sum(excessA)/len(excessA))

# ---- (B) all: summary by a
bya = collections.defaultdict(list)
for s, q, S, R, mn, w, r in rows:
    bya[r['a']].append(r)
print('\n(B) by a: n, M-hist, mean W, min W, #bound-violations (W<3 only)')
for a in sorted(bya):
    L = bya[a]
    hist = collections.Counter(x['M'] for x in L)
    mW = sum(x['aW'] for x in L)/len(L)/a
    viol = sum(1 for x in L if x['aW'] < 3*a and x['M'] > int_bound(a, x['b'], x['aW']))
    w3 = sum(1 for x in L if x['aW'] < 3*a)
    print('  a=%3d n=%4d M=%s meanW=%.2f minW=%.3f W<3:%d viol:%d' % (
        a, len(L), dict(sorted(hist.items())), mW, min(x['aW'] for x in L)/a, w3, viol))

# ---- (C) S>30: matched random baseline.  Baseline words: same (S,R), obtained
# by random adjacent transpositions (10<->01) applied to the integer word,
# 4*S moves (keeps it a binary word with R ones); keep aW within +-a/2.
print('\n(C) S>30 matched baseline (shuffled by adjacent swaps, |daW|<=a/2):')
diffs = []; comp = []
for s, q, S, R, mn, w, r in rows:
    if S <= 30 or S > 150: continue
    a = r['a']; base = []
    tries = 0
    while len(base) < 20 and tries < 400:
        tries += 1
        v = [int(ch) for ch in w]
        for _ in range(4*S):
            i = random.randrange(S); j = (i+1) % S
            v[i], v[j] = v[j], v[i]
        # primitive?
        st = ''.join(map(str, v))
        if any(st == st[k:]+st[:k] for k in range(1, S) if S % k == 0): continue
        rr = analyze(v)
        if rr['zeros'] or abs(rr['aW']-r['aW']) > a/2: continue
        base.append(rr['M'])
    if len(base) >= 5:
        e = sum(base)/len(base)
        diffs.append(r['M']-e); comp.append((a, r['M'], e, len(base)))
print('  cycles compared:', len(diffs), ' mean(M_int - M_base)=%.3f' % (sum(diffs)/len(diffs)))
pos = sum(d > 0 for d in diffs); neg = sum(d < 0 for d in diffs)
print('  M_int > base mean: %d,  < : %d,  = : %d' % (pos, neg, len(diffs)-pos-neg))
gb = collections.defaultdict(list)
for a, M, e, n in comp: gb[(a//10)*10].append((M, e))
for k in sorted(gb):
    L = gb[k]
    print('  a in [%d,%d): n=%d mean M_int=%.2f mean M_base=%.2f' % (k, k+10, len(L), sum(x[0] for x in L)/len(L), sum(x[1] for x in L)/len(L)))

with open('qcycles_mflip.txt', 'w') as fo:
    for s, q, S, R, mn, w, r in rows:
        fo.write('%d %d %d %d %d aW=%d M=%d Ich=%d\n' % (s, q, S, R, mn, r['aW'], r['M'], r['Ich']))
# largest-a examples
print('\nlargest S cycles:')
for s, q, S, R, mn, w, r in sorted(rows, key=lambda x: -x[2])[:12]:
    print('  s=%+d q=%d S=%d R=%d min=%d  W=%.3f M=%d Ich=%d' % (s, q, S, R, mn, r['aW']/r['a'], r['M'], r['Ich']))
