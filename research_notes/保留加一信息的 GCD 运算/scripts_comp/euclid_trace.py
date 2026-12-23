"""euclid_trace.py -- where the sign of '+1' is lost in the Euclid/gcd step.
For every Lyndon word (S<=SMAX): c_t (2c_{t+1}=3^{w_t}c_t+w_t D), D=2^S-3^R, sigma=sign(D).
First Euclid step on (c_t,|D|): c_t = k_t|D| + rho_t.  Check:
   rho_{t+1} == 3^{w} rho_t / 2  (mod |D|)                 (no additive term, sign-free)
   2 k_{t+1} = 3^{w} k_t + w*sigma + kappa_t,  kappa_t=(3^w rho_t - 2 rho_{t+1})/|D|
Also: K=S window survivors of the signed 2-adic residue product criterion; Euclid traces of
near-miss words (|Q|<=QSMALL); size-bound violator among 3x-q cycles.
Run: python -I euclid_trace.py [SMAX=18]
"""
import sys, math
from math import gcd
from collections import Counter, defaultdict

def lyndon(n):
    a = [0] * (n + 1)
    def gen(t, p):
        if t > n:
            if p == n: yield tuple(a[1:])
            return
        a[t] = a[t - p]; yield from gen(t + 1, p)
        for j in range(a[t - p] + 1, 2):
            a[t] = j; yield from gen(t + 1, t)
    yield from gen(1, 1)

def cyc(w):
    S = len(w); R = sum(w); D = 2**S - 3**R
    c0 = 0; N = 0
    for i in range(S):
        if w[i]: N += 1; c0 += 2**i * 3**(R - N)
    c = [c0]
    for t in range(S - 1):
        v = 3 * c[-1] + D if w[t] else c[-1]
        assert v % 2 == 0; c.append(v // 2)
    return S, R, D, c

def cf(a, b):
    q = []
    while b:
        q.append(a // b); a, b = b, a % b
    return q

def main():
    SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    kap = defaultdict(Counter); bad = 0; nw = 0
    near = []; surv = []
    for S in range(1, SMAX + 1):
        for w in lyndon(S):
            if sum(w) == 0: continue
            S_, R, D, c = cyc(w)
            if D == 0: continue
            aD = abs(D); sg = 1 if D > 0 else -1; nw += 1
            G = gcd(c[0], aD); Q = D // G
            k = [ct // aD for ct in c]; rho = [ct % aD for ct in c]
            for t in range(S):
                t1 = (t + 1) % S; m = 3 if w[t] else 1
                if (2 * rho[t1] - m * rho[t]) % aD: bad += 1
                kp = (m * rho[t] - 2 * rho[t1])
                if kp % aD: bad += 1
                kp //= aD
                if 2 * k[t1] != m * k[t] + w[t] * sg + kp: bad += 1
                kap[(sg, w[t])][kp] += 1
            if abs(Q) <= 13: near.append((w, D, G, Q, c, k, rho))
            # K=S signed residue criterion survivors
            M = 2**S; inv = pow(D % M, -1, M); s = 0.0
            for t in range(S):
                if w[t]:
                    r = (c[t] % M) * inv % M
                    L = (r if r else M) if D > 0 else ((M - r) if r else M)
                    s += math.log1p(1 / (3 * L)) if D > 0 else -math.log1p(-1 / (3 * L))
            if s >= abs(S * math.log(2) - R * math.log(3)) * (1 - 1e-12):
                surv.append((''.join(map(str, w)), D, G, Q))
    print('words', nw, ' identity failures:', bad)
    for key in sorted(kap):
        print('  sigma=%+d bit=%d carry distribution:' % key, dict(sorted(kap[key].items())))
    print('K=S signed-residue survivors (word, D, G, Q):')
    for s in surv: print('  ', s)
    print('near-miss words |Q|<=13 (first Euclid step per rotation: k_t | rho_t; CF of c0/|D|):')
    for w, D, G, Q, c, k, rho in sorted(near, key=lambda z: (abs(z[3]), len(z[0])))[:40]:
        print('  w=%s S=%d D=%d G=%d Q=%+d  CF(c0/|D|)=%s' % (''.join(map(str, w)), len(w), D, G, Q, cf(c[0], abs(D))))
        print('     k_t =', k)
        print('     rho_t/G =', [r // G for r in rho])

if __name__ == '__main__':
    main()
