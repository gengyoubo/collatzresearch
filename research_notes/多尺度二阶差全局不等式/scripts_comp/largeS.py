"""Multi-scale sign fields on constructed large-S words with macroscopic oscillation (sine words, realsign.py),
S=65, 485, 1539 (D>0, rational cycles, Q huge).  Per scale p: neg fraction of I^{(p)} and of D2_pU, agreement,
zeros, max negative run, two-layer flag, N/T, sum g/T; cross-scale Jaccard (p,2p) and P(neg at 2p | p-triple neg).
usage: python -I largeS.py"""
import sys, os, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from signfield import analyse
from ms_core import sine_word, Cyc

def scales(S):
    if S <= 100: return list(range(1, S))
    base = sorted({1, 2, 3, 5, 8, 12, 19, 27, 41, 46, 53, 65, 84, 106, 130, 149, 168, 212, 233, 306, 317, 401, 485,
                   612, 665, 970, 1054} | {int(round(S*f)) for f in (0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.45)})
    base = [p for p in base if 1 <= p < S]
    return sorted(set(base) | {2*p for p in base if 2*p < S})

if __name__ == '__main__':
    t0 = time.time()
    for (S, R) in ((65, 41), (485, 306), (1539, 971)):
        for amp in (0.2, 0.45):
            try: w = sine_word(S, R, amp)
            except AssertionError: print('skip', S, R, amp); continue
            cy = Cyc(w); pre = [0]
            for b in w: pre.append(pre[-1]+b)
            h = [pre[t]-R/S*t for t in range(S)]
            ps = scales(S)
            r = analyse(w, pset=ps, pairs=False)
            rows = {c[0]: c for c in r['rows']}
            print(f'== (S,R)=({S},{R}) amp={amp} W={max(h)-min(h):.3f} log2 Q={math.log2(cy.Q):.1f} scales={len(ps)} ({time.time()-t0:.1f}s)')
            print('  p  q\'  two  negI  negU  agree  zeros maxrunI  N/T     sumg/T   | Jacc(neg_p,neg_2p)  P(neg_2p | p-triple has a neg)')
            # recompute sign arrays for Jaccard
            sI = {}
            for p in ps:
                q = round(p*R/S)
                sI[p] = np.array([cy.signI(t, p, q) for t in range(S)])
            for p in ps:
                c = rows[p]
                jac = ''; cnd = ''
                if 2*p in sI:
                    a = sI[p] < 0; b = sI[2*p] < 0
                    jac = f'{(a & b).sum()/max(1, (a | b).sum()):.3f}'
                    anyneg = a | np.roll(a, -p) | np.roll(a, -2*p)
                    cnd = f'{(b & anyneg).sum()/max(1, anyneg.sum()):.3f}'
                print(f'{p:5d} {c[1]:4d} {int(c[13])}  {c[2]/S:.3f} {c[5]/S:.3f} {c[7]/max(1,c[8]):.3f} {c[3]:5d} {c[4]:6d}  {c[9]:.4f} {c[11]:+.4f} | {jac} {cnd}')
