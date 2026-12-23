"""Real 3x+1 trajectories n<=NMAX (shortcut map T): multi-scale integer states I^{(p)}_t and I^{(2p)}_t (q''=2q').
Only states with x_t, x_{t+p}, ..., x_{t+4p} >= 1000 (avoid the 4-2-1 tail).  Counts per window: cells, negative,
zero, two-layer; joint (p,2p): 2x2 negative table, Jaccard, violations of the exact sign implication
(I^p at t,t+p,t+2p all <=0 not all 0 => I^{2p}_t<0), longest run where both scales are negative.
usage: python -I traj.py NMAX"""
import sys, time
import numpy as np
from numba import njit

WIN = np.array([(3, 2), (5, 3), (8, 5), (11, 7), (19, 12), (27, 17), (46, 29), (65, 41), (84, 53)], np.int64)

@njit(cache=True)
def sgn(v): return (v > 0) - (v < 0)

@njit(cache=True)
def DI(x, pre, t, p, q):
    H0 = 0; H1 = pre[t+p]-pre[t]-q; H2 = pre[t+2*p]-pre[t]-2*q
    m = max(H0, max(H1, H2)); mn = min(H0, min(H1, H2))
    if m-mn > 15: return 0, 99
    A0 = 3**(m-H0); A1 = 3**(m-H1); A2 = 3**(m-H2)
    return A0*x[t]-2*A1*x[t+p]+A2*x[t+2*p], m-mn

@njit(cache=True)
def run(NMAX, WIN):
    nw = WIN.shape[0]
    out = np.zeros((nw, 14), np.int64)
    x = np.zeros(2000, np.int64); pre = np.zeros(2001, np.int64)
    for n in range(2, NMAX+1):
        L = 0; v = n
        while v != 1:
            x[L] = v; b = v & 1; pre[L+1] = pre[L]+b; L += 1
            v = (3*v+1)//2 if b else v//2
        x[L] = 1; pre[L+1] = pre[L]+1; L += 1
        for k in range(nw):
            p = WIN[k, 0]; q = WIN[k, 1]
            runb = 0
            for t in range(0, L-4*p):
                ok = True
                for j in range(5):
                    if x[t+j*p] < 1000: ok = False
                if not ok:
                    runb = 0; continue
                a, s1 = DI(x, pre, t, p, q)
                b_, _ = DI(x, pre, t+p, p, q)
                c, _ = DI(x, pre, t+2*p, p, q)
                d2, s2 = DI(x, pre, t, 2*p, 2*q)
                if s1 == 99 or s2 == 99 or DI(x, pre, t+p, p, q)[1] == 99 or DI(x, pre, t+2*p, p, q)[1] == 99:
                    runb = 0; continue
                sa = sgn(a); sb = sgn(b_); sc = sgn(c); sd = sgn(d2)
                out[k, 0] += 1
                if sa < 0: out[k, 1] += 1
                if sa == 0: out[k, 2] += 1
                if s1 <= 1: out[k, 3] += 1
                if sd < 0: out[k, 4] += 1
                if sd == 0: out[k, 5] += 1
                if s2 <= 1: out[k, 6] += 1
                if sa < 0 and sd < 0:
                    out[k, 7] += 1; runb += 1
                    if runb > out[k, 9]: out[k, 9] = runb
                else:
                    runb = 0
                if sa < 0 or sd < 0: out[k, 8] += 1
                if sa <= 0 and sb <= 0 and sc <= 0 and (sa < 0 or sb < 0 or sc < 0):
                    out[k, 10] += 1
                    if sd >= 0: out[k, 11] += 1
                if sa < 0 and s1 <= 1 and s2 <= 1 and sd < 0: out[k, 12] += 1
                if sa < 0 and sd >= 0: out[k, 13] += 1
    return out

if __name__ == '__main__':
    NMAX = int(sys.argv[1]); t0 = time.time()
    out = run(NMAX, WIN)
    print(f'n<={NMAX}  ({time.time()-t0:.1f}s)')
    print("(p,q') | cells | neg_p | zero_p | two_p | neg_2p | zero_2p | two_2p | both neg | Jaccard | longest both-neg run | "
          "p-triples <=0 (not all 0) | implication violations | both neg & both two-layer | neg_p but 2p>=0")
    for k in range(WIN.shape[0]):
        o = out[k]; c = max(1, o[0])
        print(f'({WIN[k,0]},{WIN[k,1]}) | {o[0]} | {o[1]/c:.5f} | {o[2]/c:.5f} | {o[3]/c:.3f} | {o[4]/c:.5f} | {o[5]/c:.5f} | '
              f'{o[6]/c:.3f} | {o[7]} | {o[7]/max(1,o[8]):.3f} | {o[9]} | {o[10]} | {o[11]} | {o[12]} | {o[13]}')
