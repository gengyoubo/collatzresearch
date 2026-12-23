"""Analyze pickled exhaustive records: word periodicity, gcd(B_p,B_q), valuations of C_p, C_q."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import pickle
from collections import Counter
recs, rows = pickle.load(open(sys.argv[1], 'rb'))
L3 = math.log(2)/math.log(3)
def show(p, r, q, rq, x):
    a, b = x.numerator, x.denominator
    num = orbit_num(a, b, 2*q+1); w = [t & 1 for t in num]
    Bp, Cp = BC(w, p, r); Bq, Cq = BC(w, q, rq)
    assert Bp*x + Cp == 0 and Bq*x + Cq == 0 and Bp*Cq == Bq*Cp
    return w, Bp, Cp, Bq, Cq
# 1. degenerate / special
cnt = Counter(); mp = Counter(); gB = Counter(); natc = Counter(); prim = Counter()
pos = []
for (p, r, q, rq, x, ci) in rows:
    if x == 0: cnt['x=0'] += 1; continue
    w, Bp, Cp, Bq, Cq = show(p, r, q, rq, x)
    m = minperiod(w)
    per_div = (m <= q and math.gcd(p, q) % m == 0)
    mp['word length 2q has period <= q' if m <= q else 'word not periodic (minperiod > q)'] += 1
    if m <= q: mp['  ...period divides gcd(p,q)' if per_div else '  ...period does not divide gcd(p,q)'] += 1
    g = math.gcd(2**p-3**r, 2**q-3**rq)
    gB['gcd(2^p-3^rp,2^q-3^rq)=1' if g == 1 else 'gcd>1'] += 1
    nat = (abs(r - p*L3) < 1 and abs(rq - q*L3) < 1)
    natc['both r natural (|r-p log2/log3|<1)' if nat else 'some r off-natural'] += 1
    if x.denominator == 1 and x > 0: pos.append((p, r, q, rq, x, ''.join(map(str, w)), m, g))
print('non-zero non-trivial records:', sum(mp[k] for k in mp if not k.startswith('  ')))
for C in (mp, gB, natc): print(dict(C))
print('positive integer two-scale zeros (p,r_p,q,r_q,x,word,minperiod,gcd):')
for t in pos: print('  ', t)
# valuations at integer x: C = -B x, so v_l(C) = v_l(x) for l not dividing B
# gcd(C_p,C_q)/(|x| gcd(B_p,B_q)) as Z[1/3] check
bad = 0
for (p, r, q, rq, x, ci) in rows:
    if x == 0: continue
    w, Bp, Cp, Bq, Cq = show(p, r, q, rq, x)
    # integral versions: multiply by 3^k
    k = max(v(Cp.denominator, 3) or 0, v(Cq.denominator, 3) or 0) if True else 0
    cp, cq = Cp*3**k, Cq*3**k
    assert cp.denominator == 1 and cq.denominator == 1
    G = math.gcd(cp.numerator, cq.numerator)
    expect = abs(x.numerator) * math.gcd(Bp, Bq) * 3**k
    # G * x.denominator ... general: C = -B a/b, so b | B. gcd(C_p,C_q) = |a| gcd(B_p,B_q)/b up to 3-powers
    exp2 = F(abs(x.numerator) * math.gcd(Bp, Bq), x.denominator) * 3**k
    if F(G) != exp2: bad += 1
print('gcd(3^k C_p,3^k C_q) == 3^k |a| gcd(B_p,B_q)/b  failures:', bad)
# r offsets distribution
off = Counter((r - round(p*L3), rq - round(q*L3)) for (p, r, q, rq, x, ci) in rows if x != 0)
print('(r_p-round(p*log2/log3), r_q-round(..)) top:', off.most_common(12))
pq = Counter((p, q) for (p, r, q, rq, x, ci) in rows if x != 0)
print('(p,q) counts (non-trivial, x!=0), top:', pq.most_common(15))
