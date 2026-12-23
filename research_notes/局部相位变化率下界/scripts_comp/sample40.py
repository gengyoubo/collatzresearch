"""Task 1/2 at 21<=S<=40 near the slope log_3 2: random primitive words with W<=2 (+ Christoffel word),
mpmath dps=50. Run: python -I -B sample40.py [per_SK] [seed]"""
import sys, os, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase_core import phase
from fractions import Fraction as F
import numpy as np

NPER = int(sys.argv[1]) if len(sys.argv) > 1 else 150
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
LOG32 = math.log(2)/math.log(3)

def canon(w):
    S = len(w)
    rots = [tuple(w[i:] + w[:i]) for i in range(S)]
    m = min(rots)
    return m if rots.count(m) == 1 else None      # None: not primitive

def width(w):
    S = len(w); K = sum(w); n = 0; hs = []
    for t in range(S):
        hs.append(S*n - K*t); n += w[t]
    return F(max(hs) - min(hs), S)

def sample(S, K, tries=20000):
    out = set()
    for _ in range(tries):
        w = []; ones = 0
        ok = True
        for t in range(S):
            opts = []
            for b in (0, 1):
                o2 = ones + b; rem = S - t - 1
                if o2 > K or K - o2 > rem: continue
                h = o2 - K*(t + 1)/S
                if -1.0 - 1e-12 <= h <= 1.0 + 1e-12: opts.append(b)
            if not opts: ok = False; break
            b = rng.choice(opts); w.append(b); ones += b
        if not ok: continue
        if width(w) > 2: continue
        c = canon(w)
        if c is not None: out.add(c)
        if len(out) >= NPER: break
    return [list(x) for x in out]

def christoffel(S, K):
    return [((t + 1)*K)//S - (t*K)//S for t in range(S)]

if __name__ == '__main__':
    print('S K Lam  n  | hyp(E<.484): n | HH min/med/max | J/S med | HH/S med | minV | min V/|b|^2 | max |b|_2^2 | recov_fail | Nexc/J | christoffel HH,V,E')
    allrows = []
    for S in range(21, 41):
        Kmax = math.floor(S*LOG32)
        for K in (Kmax, Kmax - 1):
            if 2**S <= 3**K or K < 1: continue
            ws = sample(S, K)
            res = []
            for w in ws:
                o = phase(w, backend='mp', dps=50)
                rec = sum(1 for t in range(S) if round(-float(o['H'][(t+1) % S])/3*float(o['dp'][t])) != o['e'][t])
                res.append((o, rec)); allrows.append((S, K, o, rec))
            if not res: continue
            oc = phase(christoffel(S, K), backend='mp', dps=50)
            HH = [o['HH'] for o, _ in res]
            hyp = [o for o, _ in res if o['E'] < 0.484]
            print('%2d %2d %.4f %3d | %3d | %2d/%4.1f/%2d | %.2f | %.2f | %.3g | %.3g | %.3g | %d | %.2f | %d, %.3g, %.3f' % (
                S, K, float(res[0][0]['Lam']), len(res), len(hyp), min(HH), float(np.median(HH)), max(HH),
                float(np.median([o['J']/S for o, _ in res])), float(np.median([o['HH']/S for o, _ in res])),
                float(min(o['V'] for o, _ in res)), float(min(o['V']/o['normb'] for o, _ in res)),
                float(max(o['normb'] for o, _ in res)), sum(1 for _, r in res if r),
                float(np.mean([o['Nexc']/o['J'] for o, _ in res])), oc['HH'], float(oc['V']), float(oc['E'])))
    hyp = [(S, K, o) for S, K, o, _ in allrows if o['E'] < 0.484]
    print('\nhypothesis-regime samples (E<0.484, W<=2):', len(hyp))
    if hyp:
        print(' HH min', min(o['HH'] for _, _, o in hyp), ' HH/S min %.3f' % min(o['HH']/S for S, _, o in hyp),
              ' max dev %.3f' % max(float(o['dev']) for _, _, o in hyp), ' min V %.3f' % min(float(o['V']) for _, _, o in hyp))
        lowest = sorted(hyp, key=lambda x: x[2]['HH'])[:5]
        for S, K, o in lowest:
            print('  ', o['w'], 'HH', o['HH'], 'e', [x for x in o['e'] if x], 'V %.3f' % float(o['V']), 'Q', o['Q'], 'E %.3f' % float(o['E']))
