"""Refined classification of exhaustive two-scale zeros.
Classes:  Z  : x=0
          CYC: x is a periodic point (rational cycle); sub-labelled by cycle min |.|
          AP : q=k p, r_q=k r_p and p-zeros at t, t+p, ..., t+(2k-2)p  (y_j=3^{j r_p-N(jp)}x_{t+jp} arithmetic => forced)
          NEW: everything else
usage: python -I classify.py file.pkl"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import pickle
from collections import Counter, defaultdict
recs, rows = pickle.load(open(sys.argv[1], 'rb'))
def cycinfo(a, b, maxsteps=3000):
    seen = {}; k = 0; seq = []
    while a not in seen and k < maxsteps:
        seen[a] = k; seq.append(a); a = (3*a+b)//2 if a & 1 else a//2; k += 1
    if a not in seen: return None
    cyc = seq[seen[a]:]
    return seen[a], len(cyc), min(cyc, key=abs), b
allrecs = [(p, r, q, rq, F(a, b)) for (p, r, q, rq, a, b, w) in recs]
cls = Counter(); newrows = []; apdetail = Counter(); cycs = Counter()
for (p, r, q, rq, x) in allrecs:
    if x == 0: cls['Z'] += 1; continue
    a, b = x.numerator, x.denominator
    ci = cycinfo(a, b)
    if ci and ci[0] == 0:
        lab = f'CYC x0={F(ci[2], b)} P={ci[1]}'
        cls['CYC'] += 1; cycs[lab] += 1; continue
    L = 2*q + 2*p + 2
    num = orbit_num(a, b, L); par = [t & 1 for t in num]; xs = [F(t, b) for t in num]
    if q % p == 0 and rq == (q//p)*r:
        k = q//p
        if all(zval(xs, j*p, p, r, par) == 0 for j in range(0, 2*k-1)):
            cls['AP'] += 1; apdetail[(p, q)] += 1; continue
    cls['NEW'] += 1; newrows.append((p, r, q, rq, x, ci))
print('classes over all records:', dict(cls))
print('periodic-point records by cycle:', cycs.most_common())
print('AP-forced by (p,q):', sorted(apdetail.items()))
kc = Counter()
for (p, r, q, rq, x, ci) in newrows:
    k = ('int' if x.denominator == 1 else 'rat') + ('+' if x > 0 else '-')
    k += ' preperiodic' if ci else ' no-cycle<=3000'
    kc[k] += 1
print('NEW by kind:', dict(kc))
# periodicity of words, natural r, gcd, denominators for NEW
mp = Counter(); nat = Counter(); g1 = Counter(); den3 = Counter(); pq = Counter(); denok = 0
L3 = math.log(2)/math.log(3)
for (p, r, q, rq, x, ci) in newrows:
    a, b = x.numerator, x.denominator
    num = orbit_num(a, b, 2*q); w = [t & 1 for t in num]
    m = minperiod(w); mp['periodic(minper<=q)' if m <= q else 'aperiodic'] += 1
    nat['both natural' if (abs(r-p*L3) < 1 and abs(rq-q*L3) < 1) else 'off'] += 1
    G = math.gcd(2**p-3**r, 2**q-3**rq); g1['g=1' if G == 1 else 'g>1'] += 1
    b3 = b
    while b3 % 3 == 0: b3 //= 3
    den3['3|den' if b3 != b else '3 not| den'] += 1
    if (math.gcd(2**p-3**r, 2**q-3**rq)**2) % b3 == 0: denok += 1
    pq[(p, q)] += 1
print('NEW word periodicity:', dict(mp)); print('NEW r natural:', dict(nat)); print('NEW gcd(2^p-3^rp,2^q-3^rq):', dict(g1))
print('NEW 3 in denominator:', dict(den3), ' den(x)/3^k divides gcd(...)^2 :', denok, '/', len(newrows))
print('NEW (p,q) top:', pq.most_common(20))
ints = sorted([(x, p, r, q, rq) for (p, r, q, rq, x, ci) in newrows if x.denominator == 1], key=lambda t: (abs(t[0]), t[1:]))
print('NEW integer x:', len(ints))
for t in ints[:80]: print('  x=%s p=%d r_p=%d q=%d r_q=%d' % (t[0], *t[1:]))
pickle.dump(newrows, open(sys.argv[1].replace('.pkl', '_new.pkl'), 'wb'))
