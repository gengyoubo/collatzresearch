"""Task 1/2/4: all Lyndon words with D=2^S-3^K>0, 2<=S<=SMAX (3x+1, d=1).
Float backend, with mpmath recomputation when the rounding margin is small or HH=0.
Writes enum_rows.csv. Run: python -I -B enum_words.py [SMAX]"""
import sys, os, math, csv, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase_core import phase, lyndon
from fractions import Fraction as F

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'enum_rows.csv')

def candidates(o, w):
    """word-only candidate statistics (no exact x used)."""
    S = o['S']; L = [float(x) for x in o['L']]; r = o['r']
    # (a) rounding residual: Delta (max) and mean cosine phase coherence, plus sum of squares
    da = [min(abs(((L[t] - r[t]) % 6)), 6 - abs(((L[t] - r[t]) % 6))) for t in range(S)]
    Delta = max(da); sq_a = sum(x*x for x in da)
    cosm = sum(math.cos(2*math.pi*(L[t] - r[t])/6) for t in range(S))/S
    # (b) height discrepancy: W and variance of h
    pre = [0]
    for v in w: pre.append(pre[-1] + v)
    K = sum(w)
    h = [pre[t] - K*t/S for t in range(S)]
    mh = sum(h)/S
    varh = sum((x - mh)**2 for x in h)/S
    # (c) increments at class-change positions vs allowed increments (r_{t+1}-r_t)+6Z
    def dist6(x):
        y = x % 6
        return min(y, 6 - y)
    cc = [t for t in range(S) if r[(t+1) % S] != r[t]]
    inc = [dist6((L[(t+1) % S] - L[t]) - (r[(t+1) % S] - r[t])) for t in range(S)]
    sc_cc = sum(inc[t]**2 for t in cc)
    sc_all = sum(x*x for x in inc)
    # (d) predictor's own recursion residual (control; blind to integrality)
    R = [3**w[t]*L[t] + w[t] - 2*L[(t+1) % S] for t in range(S)]
    sR = sum(x*x for x in R)
    return dict(cDelta=Delta, cSq=sq_a, cCos=cosm, cW=float(o['W']), cVarh=varh,
                cIncCC=sc_cc, cIncAll=sc_all, cR=sR, ncc=len(cc), cc=cc)

if __name__ == '__main__':
    t0 = time.time()
    fields = ['w', 'S', 'K', 'Q', 'integer', 'Lam', 'W', 'E', 'err', 'dev', 'HH', 'J', 'emax', 'V', 'Ve',
              'normb', 'maxb', 'Rmax', 'Nexc', 'margin', 'recov_fail', 'def_at_cc', 'def_at_odd', 'ncc',
              'Bmax', 'Jbound', 'cDelta', 'cSq', 'cCos', 'cW', 'cVarh', 'cIncCC', 'cIncAll', 'cR', 'mp']
    nmp = 0
    with open(OUT, 'w', newline='') as fh:
        wr = csv.writer(fh); wr.writerow(fields)
        for S in range(2, SMAX + 1):
            cnt = 0
            for w in lyndon(S):
                K = sum(w)
                if K == 0 or 2**S <= 3**K: continue
                o = phase(w)
                used_mp = 0
                if o['margin'] < 1e-8 or o['HH'] == 0:
                    o = phase(w, backend='mp', dps=50); used_mp = 1; nmp += 1
                cnd = candidates(o, w)
                e = o['e']; H = o['H']; dp = o['dp']
                rec = sum(1 for t in range(S) if round(-float(H[(t+1) % S])/3*float(dp[t])) != e[t])
                defs = [t for t in range(S) if e[t]]
                dcc = sum(1 for t in defs if t in cnd['cc'])
                dodd = sum(1 for t in defs if w[t])
                # exact U_t = Q (n_t - x_t)/6, B = max |U|
                Q = o['Q']
                U = [Q*(F(n) - x)/6 for n, x in zip(o['n'], o['xs'])]
                assert all(u.denominator == 1 for u in U)
                B = max(abs(int(u)) for u in U)
                def ilog(B, base):
                    k = 0
                    while base**(k+1) <= B: k += 1
                    return k
                Jb = max(-(-S//(1 + ilog(B, 2))), -(-K//(1 + ilog(B, 3)))) if B >= 1 else 0
                row = [o['w'], S, K, Q, int(o['integer']), float(o['Lam']), float(o['W']), float(o['E']),
                       float(o['err']), float(o['dev']), o['HH'], o['J'], max(abs(x) for x in e),
                       repr(float(o['V'])), repr(float(o['Ve'])), repr(float(o['normb'])), float(o['maxb']),
                       o['Rmax'], o['Nexc'], float(o['margin']), rec, dcc, dodd, cnd['ncc'], B, Jb,
                       cnd['cDelta'], cnd['cSq'], cnd['cCos'], cnd['cW'], cnd['cVarh'], cnd['cIncCC'],
                       cnd['cIncAll'], cnd['cR'], used_mp]
                wr.writerow(row); cnt += 1
            print('S', S, 'words', cnt, 'time %.1f' % (time.time() - t0), flush=True)
    print('mp recomputations', nmp)
