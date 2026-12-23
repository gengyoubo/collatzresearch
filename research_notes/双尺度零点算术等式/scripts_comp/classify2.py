"""Second-level split of NEW records (from classify.py *_new.pkl):
 TAIL: x_{t+p} already periodic (period P), P | (q-p), r_q - r_p = (q-p)R/P  => z^(q)=z^(p) forced.
 rest: per (p,r_p,q,r_q) counts vs g=gcd(2^p-3^r_p, 2^q-3^r_q)."""
import sys, os, math, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections import Counter, defaultdict
newrows = pickle.load(open(sys.argv[1], 'rb'))
def periodic_from(a, b, maxsteps=3000):
    seen = {}; k = 0; seq = []
    while a not in seen and k < maxsteps:
        seen[a] = k; seq.append(a); a = (3*a+b)//2 if a & 1 else a//2; k += 1
    if a not in seen: return None
    return seen[a], k - seen[a], sum(t & 1 for t in seq[seen[a]:])   # preperiod, P, R
tail = 0; rest = []
for (p, r, q, rq, x, ci) in newrows:
    a, b = x.numerator, x.denominator
    info = periodic_from(a, b)
    if info:
        pre, P, R = info
        if pre <= p and (q-p) % P == 0 and (rq-r)*P == (q-p)*R:
            tail += 1; continue
    rest.append((p, r, q, rq, x))
print('NEW total', len(newrows), ' TAIL-forced', tail, ' remaining', len(rest))
quad = Counter((p, r, q, rq) for (p, r, q, rq, x) in rest)
byg = defaultdict(list)
for (p, r, q, rq), c in quad.items():
    g = math.gcd(2**p-3**r, 2**q-3**rq)
    byg['g=1' if g == 1 else ('g in 5..99' if g < 100 else 'g>=100')].append(c)
for k, l in sorted(byg.items()): print(k, ' quads with >=1 zero:', len(l), ' zeros:', sum(l), ' mean per quad %.2f' % (sum(l)/len(l)))
top = sorted(quad.items(), key=lambda t: -t[1])[:12]
for (p, r, q, rq), c in top:
    print('  (p,r_p,q,r_q)=', (p, r, q, rq), 'count', c, 'g=', math.gcd(2**p-3**r, 2**q-3**rq), 'B-gcd ratio |2^p-3^r|=', abs(2**p-3**r))
kc = Counter(('int' if x.denominator == 1 else 'rat') + ('+' if x > 0 else '-') for (p, r, q, rq, x) in rest)
print('remaining by kind', dict(kc))
ints = sorted(set((x, p, r, q, rq) for (p, r, q, rq, x) in rest if x.denominator == 1), key=lambda t: (abs(t[0]), t))
print('remaining integer zeros:', len(ints))
for t in ints: print('   x=%s (p,r_p,q,r_q)=(%d,%d,%d,%d)' % (t[0], *t[1:]))
pickle.dump(rest, open(sys.argv[1].replace('_new.pkl', '_rest.pkl'), 'wb'))
