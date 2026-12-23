"""Exhaustive enumeration of primitive words (canonical = lexicographically least rotation)
with fixed (S,K), D>0, W<=2; float phase (mp recheck for small HH / small margin).
Run: python -I -B exhaust_band.py S K"""
import sys, os, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase_core import phase
from collections import Counter
import numpy as np

S, K = int(sys.argv[1]), int(sys.argv[2])
assert 2**S > 3**K

def gen():
    # S*h_t integer: hS_t = S*ones - K*t ; require max - min <= 2S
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
    for i in range(1, S):
        r = w[i:] + w[:i]
        if r <= w: return False
    return True

t0 = time.time()
res = []
for w in gen():
    if w[0] != 0 and K < S: continue
    if not is_canon(w): continue
    o = phase(list(w), profile=False)
    res.append((o['HH'], o['J'], float(o['V']), float(o['E']), float(o['dev']), o['Q'], o['w'], float(o['W']), o['margin']))
print('S=%d K=%d Lambda=%.5f  primitive W<=2 words: %d  (%.1fs)' % (S, K, S*math.log(2) - K*math.log(3), len(res), time.time() - t0))
HH = Counter(r[0] for r in res)
print('HH distribution (lowest 10):', sorted(HH.items())[:10])
print('E<0.484: %d of %d ; min rounding margin %.2e' % (sum(1 for r in res if r[3] < 0.484), len(res), min(r[8] for r in res)))
print('HH/S: min %.3f median %.3f ; J/S median %.3f' % (min(r[0] for r in res)/S, np.median([r[0] for r in res])/S, np.median([r[1] for r in res])/S))
low = sorted(res)[:8]
for r in low:
    o = phase(list(map(int, r[6])), backend='mp', dps=50)
    print('  %s HH=%d J=%d e=%s V=%.4f E=%.3f dev=%.3f Q=%d W=%.3f' % (r[6], o['HH'], o['J'], [x for x in o['e'] if x], float(o['V']), float(o['E']), float(o['dev']), o['Q'], float(o['W'])))
vs = sorted(res, key=lambda r: r[2])[:3]
print('smallest V:', [(r[6], r[0], round(r[2], 4)) for r in vs])
