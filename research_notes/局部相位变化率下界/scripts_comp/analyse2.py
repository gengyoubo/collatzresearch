"""Extra slices of enum_rows.csv. Run: python -I -B analyse2.py"""
import os, csv, math
import numpy as np
from collections import Counter
P = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'enum_rows.csv')
rows = list(csv.DictReader(open(P)))
for r in rows:
    for k in r:
        if k != 'w': r[k] = float(r[k])
sub = [r for r in rows if r['HH'] > 0]
h1 = [r for r in sub if r['HH'] == 1]
print('HH=1 words:', len(h1), Counter(int(r['S']) for r in h1))
for r in h1[:8]: print('  ', r['w'], 'E %.3f err %.3f dev %.3f W %.2f Q %d Lam %.4f' % (r['E'], r['err'], r['dev'], r['W'], r['Q'], r['Lam']))
hB = [r for r in sub if r['E'] < 0.484 and r['W'] <= 2]
print('E<0.484&W<=2 (n=%d): HH dist %s' % (len(hB), sorted(Counter(int(r['HH']) for r in hB).items())[:12]))
print('   min V %.4g  min V/normb %.3g  max normb %.3g  S range %d..%d' % (min(r['V'] for r in hB), min(r['V']/r['normb'] for r in hB), max(r['normb'] for r in hB), min(r['S'] for r in hB), max(r['S'] for r in hB)))
print('   max dev %.3f, emax %s' % (max(r['dev'] for r in hB), Counter(int(r['emax']) for r in hB)))
# theorem-type inequality sqrt(HH)/3 - |b| <= sqrt V <= 3 sqrt HH + |b| (H_t<=9 needs W<=2)
W2 = [r for r in sub if r['W'] <= 2]
lo = sum(1 for r in W2 if math.sqrt(r['V']) < math.sqrt(r['HH'])/3 - math.sqrt(r['normb']) - 1e-12)
hi = sum(1 for r in W2 if math.sqrt(r['V']) > 3*math.sqrt(r['HH']) + math.sqrt(r['normb']) + 1e-12)
print('W<=2: violations of lower/upper energy comparison: %d / %d (of %d)' % (lo, hi, len(W2)))
print('W<=2: min sqrt(V)/sqrt(HH) %.3f max %.3f' % (min(math.sqrt(r['V']/r['HH']) for r in W2), max(math.sqrt(r['V']/r['HH']) for r in W2)))
# HH vs log Q at fixed S: split by Q/D
for S in (18, 19, 20):
    ss = [r for r in sub if r['S'] == S]
    for lab, cond in (('G=1', lambda r: r['Q'] == 2**S - 3**r['K']), ('G>1', lambda r: r['Q'] < 2**S - 3**r['K'])):
        t = [r for r in ss if cond(r)]
        if t: print('S=%d %s n=%d mean HH %.2f mean J %.2f mean log2Q %.2f' % (S, lab, len(t), np.mean([r['HH'] for r in t]), np.mean([r['J'] for r in t]), np.mean([math.log2(r['Q']) for r in t])))
    sm = sorted(ss, key=lambda r: r['Q'])[:6]
    print('   smallest Q at S=%d:' % S, [(r['w'], int(r['Q']), int(r['HH']), int(r['J'])) for r in sm])
# fixed S, regress HH on log2Q, and HH on K
for S in (19, 20):
    ss = [r for r in sub if r['S'] == S]
    x = np.array([math.log2(r['Q']) for r in ss]); y = np.array([r['HH'] for r in ss]); k = np.array([r['K'] for r in ss])
    print('S=%d corr(HH,log2Q)=%.3f corr(HH,K)=%.3f corr(HH, W)=%.3f' % (S, np.corrcoef(x, y)[0, 1], np.corrcoef(k, y)[0, 1], np.corrcoef([r['W'] for r in ss], y)[0, 1]))
# minimum HH per S, as function of W band
print('min HH per S for W<=1.5 / W<=2 / all:')
for S in range(8, 21):
    ss = [r for r in sub if r['S'] == S]
    f = lambda c: min([r['HH'] for r in ss if c(r)], default=None)
    print(S, f(lambda r: r['W'] <= 1.5), f(lambda r: r['W'] <= 2), f(lambda r: True),
          ' min J', min(r['J'] for r in ss), ' min HH among G=1 ', min(r['HH'] for r in ss if r['Q'] == 2**S - 3**r['K']))
