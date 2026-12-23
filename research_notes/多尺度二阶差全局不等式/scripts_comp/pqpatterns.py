"""Joint sign patterns at scales p, q, p+q (q'_{p+q} = q'_p + q'_q, so the exact identity Z2 applies):
pattern = (sign z^p_{t+2q}, sign M_{t+q}, sign z^q_t, sign z^{p+q}_t)  and the 3-scale pattern (z^p_t, z^q_t, z^{p+q}_t).
Which patterns occur in integer orbits (-1,-5,-17, real 3x+q cycles scaled, real 3x+1 trajectories) vs rational
cycles (all D>0 necklaces S<=16)?  usage: python -I pqpatterns.py"""
import sys, os, json, random, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from fractions import Fraction as Fr
from ms_core import Cyc, necklaces
from familyq import regen, primitive

def sg(v): return (v > 0) - (v < 0)
def pats_cycle(cy, maxp=None):
    S, R = cy.S, cy.R; c4 = Counter(); c3 = Counter()
    P = range(1, (maxp or S))
    X = [Fr(c, cy.D) for c in cy.C]
    x = lambda t: X[t % S]
    def z(t, p, q): return x(t) - 2*Fr(3)**(q-cy.N(t, p))*x(t+p) + Fr(3)**(2*q-cy.N(t, 2*p))*x(t+2*p)
    def M(s, p, qp, q, qq): return (x(s) - Fr(3)**(qp-cy.N(s, p))*x(s+p) - Fr(3)**(qq-cy.N(s, q))*x(s+q)
                                    + Fr(3)**(qp+qq-cy.N(s, p+q))*x(s+p+q))
    for p in P:
        for q in P:
            if q < p: continue
            qp, qq = round(p*R/S), round(q*R/S)
            for t in range(S):
                a = sg(z(t+2*q, p, qp)); m = sg(M(t+q, p, qp, q, qq)); b = sg(z(t, q, qq)); c = sg(z(t, p+q, qp+qq))
                c4[(a, m, b, c)] += 1
                c3[(sg(z(t, p, qp)), b, c)] += 1
    return c4, c3

def pats_traj(n, rng, k=40):
    xs = [n]; w = []
    while xs[-1] != 1:
        v = xs[-1]; b = v & 1; w.append(b); xs.append((3*v+1)//2 if b else v//2)
    L = len(xs); pre = [0]
    for b in w + [1]: pre.append(pre[-1]+b)
    N = lambda s, kk: pre[s+kk]-pre[s]
    x = lambda t: Fr(xs[t])
    c3 = Counter(); c4 = Counter()
    for _ in range(k):
        p = rng.randrange(1, 30); q = rng.randrange(p, 31)
        if 2*(p+q) >= L: continue
        t = rng.randrange(0, L-2*(p+q))
        if min(xs[t:t+2*(p+q)+1]) < 1000: continue
        qp, qq = round(p*0.6309), round(q*0.6309)
        z = lambda s, pp, qq_: x(s) - 2*Fr(3)**(qq_-N(s, pp))*x(s+pp) + Fr(3)**(2*qq_-N(s, 2*pp))*x(s+2*pp)
        Mv = x(t+q) - Fr(3)**(qp-N(t+q, p))*x(t+q+p) - Fr(3)**(qq-N(t+q, q))*x(t+2*q) + Fr(3)**(qp+qq-N(t+q, p+q))*x(t+2*q+p)
        a = sg(z(t+2*q, p, qp)); b = sg(z(t, q, qq)); c = sg(z(t, p+q, qp+qq))
        c4[(a, sg(Mv), b, c)] += 1; c3[(sg(z(t, p, qp)), b, c)] += 1
    return c4, c3

if __name__ == '__main__':
    rng = random.Random(3)
    fam = {}
    rat4 = Counter(); rat3 = Counter()
    for S in range(3, 12):
        for w in necklaces(S):
            if 2**S <= 3**sum(w): continue
            cy = Cyc(w)
            if cy.Q == 1: continue
            a, b = pats_cycle(cy); rat4 += a; rat3 += b
    fam['rational D>0, S<=11, Q>1'] = (rat4, rat3)
    i4 = Counter(); i3 = Counter()
    for w in ([0, 1, 1], [0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1]):
        a, b = pats_cycle(Cyc(w), maxp=3*len(w)); i4 += a; i3 += b
    fam['-5,-17 (p,q<3S)'] = (i4, i3)
    d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'real_q_999.json')))
    u = sorted(set((r['q'], r['ymin']) for r in d['rows'] if r['src'] == 'real'))
    q4 = Counter(); q3 = Counter()
    for q, y0 in u:
        w = regen(q, y0)
        if 6 <= len(w) <= 20 and primitive(w):
            a, b = pats_cycle(Cyc(w)); q4 += a; q3 += b
    fam['real 3x+q cycles S<=20'] = (q4, q3)
    t4 = Counter(); t3 = Counter()
    for n in rng.sample(range(10**4, 10**6), 3000):
        a, b = pats_traj(n, rng); t4 += a; t3 += b
    fam['3x+1 trajectories (x>=1000)'] = (t4, t3)
    allp3 = sorted(set().union(*[set(v[1]) for v in fam.values()]))
    allp4 = sorted(set().union(*[set(v[0]) for v in fam.values()]))
    print('3-scale patterns (sign z^p_t, sign z^q_t, sign z^{p+q}_t): counts per family')
    print('pattern | ' + ' | '.join(fam))
    for pt in allp3:
        print(pt, '|', ' | '.join(str(fam[k][1].get(pt, 0)) for k in fam))
    print('identity patterns (z^p_{t+2q}, M_{t+q}, z^q_t ; z^{p+q}_t): number of distinct patterns per family:',
          {k: len(v[0]) for k, v in fam.items()})
    only_int = [pt for pt in allp4 if rat4.get(pt, 0) == 0 and any(fam[k][0].get(pt, 0) for k in fam if not k.startswith('rational'))]
    only_rat = [pt for pt in allp4 if rat4.get(pt, 0) > 0 and all(fam[k][0].get(pt, 0) == 0 for k in fam if not k.startswith('rational'))]
    print('4-patterns seen in integer families but never in rational:', only_int)
    print('4-patterns seen in rational but in no integer family:', [(pt, rat4[pt]) for pt in only_rat])
    viol = [pt for pt in allp4 if pt[0] <= 0 and pt[1] <= 0 and pt[2] <= 0 and min(pt[:3]) < 0 and pt[3] >= 0]
    print('patterns violating the forced sign (all three <=0, one <0 => z^{p+q}<0):', viol)
