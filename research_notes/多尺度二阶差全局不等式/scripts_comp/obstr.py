"""Do the negative integer cycles (-5, -17) survive the multi-scale coupled automata?
For each cycle, list windows (p,q') (1<=p<=3S) that are two-layer at every t, and test
  single : I^{(p)}_t<0 for all t                         (infinite negative path in single automaton)
  p2p    : additionally (2p,2q') two-layer and I^{(2p)}_t<0 for all t
  pq     : pairs of windows (p,q'),(p2,q2') both two-layer, both all-negative
  trip   : = single (three shifted copies of the same window)
and report max |I| (the M needed).  Also the 3x+5 cycles / trivial cycle for reference.
usage: python -I obstr.py"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ms_core import Cyc, word_of_orbit
from fractions import Fraction as Fr

def window(cy, p, q):
    vals = []; two = True
    for t in range(cy.S):
        v, A, H = cy.DI(t, p, q)
        if max(H)-min(H) > 1: two = False
        vals.append(Fr(v, cy.D))
    return two, vals

def run(name, w):
    cy = Cyc(w); S, R = cy.S, cy.R
    W = {}
    for p in range(1, 3*S+1):
        for q in range(max(0, (p*R)//S-2), (p*R)//S+3):
            two, vals = window(cy, p, q)
            if two: W[(p, q)] = vals
    neg = {k: v for k, v in W.items() if all(x < 0 for x in v)}
    print(f'{name}: S={S} D={cy.D} Q={cy.Q}; two-layer windows={len(W)}; all-negative two-layer windows={sorted(neg)}')
    for (p, q), v in sorted(neg.items()):
        k2 = (2*p, 2*q)
        two2, v2 = window(cy, 2*p, 2*q)
        status = 'two-layer' if two2 else 'NOT two-layer'
        print(f'   p2p ({p},{q})->({2*p},{2*q}): {status}; signs at 2p: ' + ''.join('-' if x < 0 else ('0' if x == 0 else '+') for x in v2)
              + f'; max|I_p|={max(abs(x) for x in v)}, max|I_2p|={max(abs(x) for x in v2)}')
    ks = sorted(neg)
    pairs = [(a, b) for i, a in enumerate(ks) for b in ks[i+1:] if a[0] != b[0]]
    print(f'   pq: all-negative two-layer window pairs with p != p2: {len(pairs)} (e.g. {pairs[:4]})')
    # windows with long negative runs and zeros (single-scale), list sign strings
    for (p, q), v in sorted(W.items())[:60]:
        s = ''.join('-' if x < 0 else ('0' if x == 0 else '+') for x in v)
        if '-' in s and not all(c == '-' for c in s):
            print(f'   mixed window ({p},{q}): {s}')

if __name__ == '__main__':
    run('-1', [1]); run('-5', [0, 1, 1]); run('-17', [0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1])
    run('3x+1 trivial', [1, 0])
    for x0 in (1, 19, 23):
        run(f'3x+5 cycle {x0}', word_of_orbit(x0, 5)[0])
