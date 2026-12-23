"""Step 3: exhaustive two-scale zeros.  For each p<=PMAX, r_p in RANGE, every word of length 2p gives exactly one
p-zero x* (genuineness lemma).  Follow x*'s orbit and test every q in (p, QMAX] for an exact zero at some r_q>=0.
usage: python -I exhaust.py PMAX QMAX mode   mode=all (0<=r<=p+1) | nat (r in round(p*log2/log3)+-1)"""
import sys, os, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections import Counter, defaultdict
PMAX, QMAX, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
L3 = math.log(2)/math.log(3)

def cyc_info(a, b, maxsteps=3000):
    """detect if a/b is eventually periodic within maxsteps; return (preperiod, period, min element) or None."""
    seen = {}; k = 0
    while a not in seen and k < maxsteps:
        seen[a] = k; a = (3*a+b)//2 if a & 1 else a//2; k += 1
    if a not in seen: return None
    return seen[a], k - seen[a]

recs = []
t0 = time.time()
stats = Counter()
for p in range(1, PMAX+1):
    rr = range(0, p+2) if mode == 'all' else sorted({max(0, round(p*L3)+d) for d in (-1, 0, 1)})
    for r in rr:
        B = (2**p-3**r)**2
        for m in range(4**p):
            w = [(m >> i) & 1 for i in range(2*p)]
            _, C = BC(w, p, r)
            x = -C/B
            a, b = x.numerator, x.denominator
            stats['pzeros'] += 1
            if b == 1: stats['pzeros_int'] += 1
            if b == 1 and a > 0: stats['pzeros_posint'] += 1
            num = orbit_num(a, b, 2*QMAX+1)
            par = [t & 1 for t in num]
            pre = [0]
            for v_ in par: pre.append(pre[-1]+v_)
            for q in range(p+1, QMAX+1):
                n2 = pre[2*q]-pre[q]; n12 = pre[2*q]
                rs = zero_rs(num[0], num[q], num[2*q], n2, n12)
                for rq in rs:
                    recs.append((p, r, q, rq, a, b, tuple(par[:2*q])))
print('time', round(time.time()-t0, 1), 's', dict(stats))
# classify
cls = Counter(); byx = defaultdict(list)
for (p, r, q, rq, a, b, w) in recs:
    byx[(a, b)].append((p, r, q, rq))
out = []
for (a, b), lst in byx.items():
    ci = cyc_info(a, b)
    out.append(((a, b), ci, lst))
def kind(a, b, ci, lst):
    x = F(a, b)
    s = 'int' if b == 1 else 'rat'
    s += '+' if x > 0 else ('0' if x == 0 else '-')
    return s
print('distinct two-scale zeros x:', len(out), ' records (p,r_p,q,r_q):', len(recs))
trivial = nontriv = 0
rows = []
for (a, b), ci, lst in out:
    x = F(a, b)
    # periodic point? (preperiod 0)
    per = ci[1] if (ci and ci[0] == 0) else None
    for (p, r, q, rq) in lst:
        if per:
            num = orbit_num(a, b, 2*per+1); Rr = sum(t & 1 for t in num[:per])
            triv = (p % per == 0 and q % per == 0 and r == p//per*Rr and rq == q//per*Rr)
        else:
            triv = False
        trivial += triv; nontriv += (not triv)
        if not triv: rows.append((p, r, q, rq, x, ci))
print('records: trivial (x periodic, period | p,q, r=N) =', trivial, ' non-trivial =', nontriv)
kc = Counter()
for (p, r, q, rq, x, ci) in rows:
    k = ('int' if x.denominator == 1 else 'rat') + ('+' if x > 0 else ('0' if x == 0 else '-'))
    k += ' periodic' if (ci and ci[0] == 0) else (' preperiodic' if ci else ' no-cycle<=3000')
    kc[k] += 1
print('non-trivial by kind:', dict(kc))
xs_int = Counter(x for (p, r, q, rq, x, ci) in rows if x.denominator == 1)
print('non-trivial integer x values (count of records):', sorted(xs_int.items(), key=lambda t: (abs(t[0]), t[0]))[:60])
import pickle
pickle.dump((recs, rows), open(f'exh_{PMAX}_{QMAX}_{mode}.pkl', 'wb'))
