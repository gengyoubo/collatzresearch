"""Task 4 in the project-like regime: candidates vs V and HH over all primitive W<=2 words of (S,K),
plus d-blindness check on the 3x+13 / 3x+5 / 3x+7 integer cycles. Run: python -I -B cand_band.py S K"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase_core import phase
from enum_words import candidates
import numpy as np

S, K = int(sys.argv[1]), int(sys.argv[2])

def gen():
    w = [0]*S
    def rec(t, ones, hmin, hmax):
        if t == S:
            if ones == K: yield w
            return
        for b in (0, 1):
            o2 = ones + b
            if o2 > K or K - o2 > S - t - 1: continue
            h = S*o2 - K*(t + 1)
            lo, hi = min(hmin, h), max(hmax, h)
            if hi - lo > 2*S: continue
            w[t] = b
            yield from rec(t + 1, o2, lo, hi)
    yield from rec(0, 0, 0, 0)

def is_canon(w):
    return all(w[i:] + w[:i] > w for i in range(1, S))

def spearman(a, b):
    ra = np.argsort(np.argsort(a)); rb = np.argsort(np.argsort(b))
    return float(np.corrcoef(ra, rb)[0, 1])

keys = ['cDelta', 'cSq', 'cCos', 'cW', 'cVarh', 'cIncCC', 'cIncAll', 'cR']
rows = []
for w in gen():
    if w[0] != 0: continue
    if not is_canon(w): continue
    o = phase(list(w), profile=False)
    c = candidates(o, list(w))
    rows.append(dict(HH=o['HH'], V=float(o['V']), J=o['J'], **{k: c[k] for k in keys}))
print('S=%d K=%d words %d' % (S, K, len(rows)))
V = np.array([r['V'] for r in rows]); HH = np.array([r['HH'] for r in rows])
for k in keys:
    x = np.array([r[k] for r in rows])
    print('  %-8s spearman vs V %+.3f vs HH %+.3f ; range [%.4g, %.4g]' % (k, spearman(x, V), spearman(x, HH), x.min(), x.max()))
# low-candidate/high-V conflicts
for k in ['cDelta', 'cSq', 'cIncCC', 'cIncAll']:
    x = np.array([r[k] for r in rows])
    bad = np.sum((x <= np.quantile(x, 0.1)) & (V >= np.quantile(V, 0.9)))
    print('  %-8s bottom-10%% candidate but top-10%% V: %d' % (k, bad))
print('  min cDelta over all words %.4f (integer cycles would need <= E ~ 0.05)' % min(r['cDelta'] for r in rows))
# d-blindness: same word, d=1 vs d=q integer cycle
print('\nd-blindness on 3x+q integer cycles (same word, d=1 vs d=q):')
for w, q in [('00111', 5), ('01011', 5), ('0011', 7), ('00011111', 13), ('01011011', 13), ('00110111', 13)]:
    ww = list(map(int, w))
    o1 = phase(ww, 3, 1, backend='mp'); oq = phase(ww, 3, q, backend='mp')
    c1 = candidates(o1, ww); cq = candidates(oq, ww)
    print('  %s q=%d : d=1 HH=%d V=%.3f | d=q HH=%d V=%.2e | cW %.3f/%.3f cVarh %.4f/%.4f cR %.3g/%.3g cDelta %.3f/%.3f cIncCC %.3f/%.3f; classes equal: %s' % (
        w, q, o1['HH'], float(o1['V']), oq['HH'], float(oq['V']), c1['cW'], cq['cW'], c1['cVarh'], cq['cVarh'],
        c1['cR'], cq['cR'], c1['cDelta'], cq['cDelta'], c1['cIncCC'], cq['cIncCC'], o1['r'] == oq['r']))
