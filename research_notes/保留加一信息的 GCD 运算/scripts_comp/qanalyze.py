"""qanalyze.py -- sign-strictness tests on integer cycles of 3x+Q (Q signed).
Input: qcycles.txt (s q S R min word), s=+1 -> Q=+q, s=-1 -> Q=-q (positive cycles of 3x-q).
Positive frame: X_t>0, X -> (3X+Q)/2 (odd) or X/2.  3x+1 frame: x_t = X_t/Q.
Run: python -I qanalyze.py qcycles.txt
"""
import sys, math
from collections import defaultdict, Counter

def load(fn):
    out = []
    for line in open(fn):
        s, q, S, R, mn, w = line.split()
        s, q, S, R, mn = int(s), int(q), int(S), int(R), int(mn)
        Q = s * q
        X = [mn]
        for t in range(S - 1):
            x = X[-1]
            X.append((3 * x + Q) // 2 if x & 1 else x // 2)
        x = X[-1]; nxt = (3 * x + Q) // 2 if x & 1 else x // 2
        assert nxt == mn and [v & 1 for v in X] == [int(ch) for ch in w]
        out.append((Q, S, R, X, w))
    return out

def f_term(y):
    # (4x+2)/(x(3x+1)) - 4 log(1+1/(3x)) with y=1/(3x): = y(4+6y)/(1+y) - 4 log1p(y)
    if abs(y) < 1e-3:
        return 4*y*y - (10.0/3)*y**3 + 3*y**4   # series (enough for |y|<1e-3)
    return y*(4+6*y)/(1+y) - 4*math.log1p(y)

def main():
    data = load(sys.argv[1] if len(sys.argv) > 1 else 'qcycles.txt')
    print('cycles', len(data), ' Q>0:', sum(1 for d in data if d[0] > 0), ' Q<0:', sum(1 for d in data if d[0] < 0))
    # ---------- (A) Q mod 3 / odd images mod 3
    bad = 0; cnt = Counter()
    for Q, S, R, X, w in data:
        cnt[(Q > 0, Q % 3)] += 1
        for t in range(S):
            if w[t] == '1':
                y = X[(t + 1) % S]
                if (y + Q) % 3 != 0: bad += 1
    print('(A) odd-step image X\' == -Q (mod 3) violations:', bad)
    print('    (Q>0?, Q mod 3) counts:', dict(cnt))
    # ---------- (B) G2-plus-one cut: a=1, b>=2
    nc = 0; badQ = 0; badV = 0; pm1 = []
    for Q, S, R, X, w in data:
        if S < 3: continue
        for t in range(S):
            if w[t] == '1' and w[(t+1) % S] == '1' and w[(t+2) % S] == '0':
                Xa, Ya = X[t], X[(t+1) % S]
                b = 1
                while w[(t+1+b) % S] != '1': b += 1
                Za = X[(t+1+b) % S]
                assert 2*Ya == 3*Xa + Q and (2**b)*Za == 3*Ya + Q
                A2 = Ya - Xa; assert A2 % 2 == 0
                U = A2 // 2; V = Ya - (2**(b-2))*Za
                nc += 1
                if 3*U - 2*V != Q: badQ += 1
                if (V - Q) % 3 != 0: badV += 1
                if abs(Q) == 1:
                    n = (U - 1) // 2
                    pm1.append((Q, S, t, Xa, Ya, Za, b, U, V, n, V - 3*n, (-n-1) if Q < 0 else n))
    print('(B) plus-one cuts:', nc, ' Q!=3U-2V:', badQ, '  V!=Q mod 3:', badV)
    for r in pm1:
        print('    |Q|=1 cut: Q=%+d S=%d t=%d X=%d Y=%d Z=%d b=%d U=%d V=%d n=%d V-3n=%d  n(3x+1 frame)=%d' % r)
    # ---------- (C) T vs 4|Lambda| (absolute form), and size bound
    viol_abs = Counter(); viol_x = 0; worst = []
    sizeP = [0, 0]; sizeN = [0, 0]; ratio_neg = []
    for Q, S, R, X, w in data:
        odd = [X[t] for t in range(S) if w[t] == '1']
        Lam = sum(math.log1p(Q / (3.0 * v)) for v in odd)      # = S log2 - R log3 exactly (identity)
        fsum = sum(f_term(Q / (3.0 * v)) for v in odd)            # = sum 1/x - 4 Lambda in 3x+1 frame
        if fsum <= 0: viol_x += 1
        absdiff = math.copysign(1, Q) * fsum                       # = |T| - 4|Lambda|
        viol_abs[(Q > 0, absdiff > 0)] += 1
        xmin = min(X); aQ = abs(Q)
        if Q > 0:
            sizeP[0] += 1; sizeP[1] += (xmin <= aQ * R / (3 * Lam))
        else:
            sizeN[0] += 1
            sizeN[1] += (xmin <= aQ * R / (3 * abs(Lam)))   # +1 form applied blindly
            ratio_neg.append(xmin / (aQ * R / (3 * abs(Lam))))
    print('(C) sum 1/x - 4 Lambda <= 0 (3x+1 frame) cases:', viol_x)
    print('    (Q>0?, |T|-4|Lambda|>0?) :', dict(viol_abs))
    print('    size bound Xmin <= |Q| R/(3|Lambda|):  Q>0 holds %d/%d ;  Q<0 (blind) holds %d/%d, max ratio %.4f' % (sizeP[1], sizeP[0], sizeN[1], sizeN[0], max(ratio_neg)))
    # ---------- (D) runs bounds for |Q|=1
    print('(D) run-start lower bounds for |Q|=1 cycles (positive frame):')
    for Q, S, R, X, w in data:
        if abs(Q) != 1 or S <= 2: continue
        runs = []  # (start, k, h)
        t0 = next(t for t in range(S) if w[t] == '1' and w[(t-1) % S] == '0') if '0' in w else 0
        t = t0
        while True:
            k = 0
            while w[(t+k) % S] == '1': k += 1
            h = 0
            while w[(t+k+h) % S] == '0': h += 1
            runs.append((t, k, h)); t = (t + k + h) % S
            if t == t0: break
        for i, (t, k, h) in enumerate(runs):
            j = runs[i-1][2]
            if k == 1:
                m = 2**(2 + (h == 1)) * 3**(j % 2)
                Bp, Bm = 1 + m, m - 1
            else:
                m = 2**k * 3**(1 - j % 2)
                Bp, Bm = m - 1, m + 1
            print('    Q=%+d S=%d run start X=%d k=%d h=%d j=%d : 3x+1 bound B=%d, 3x-1 bound B\'=%d' % (Q, S, X[t], k, h, j, Bp, Bm))
    # ---------- (E) 2-adic tail of x = X/Q : 1-density of the periodic block
    def tail_density(a, b):
        # x=a/b, b odd (sign allowed). periodic 2-adic block of a/b.
        if abs(b) == 1: return 0.0 if a * b >= 0 else 1.0
        n = 1; m = abs(b)
        while pow(2, n, m) != 1: n += 1
        M = 2**n
        # write a/b = integer + periodic part; periodic block from value mod 1
        # a/b = -N/(M-1) + k  with 0<=N<M-1 -> block = binary N (n digits)
        fr = (-a * ((M - 1) // m) * (1 if b > 0 else -1)) % (M - 1)
        return bin(fr).count('1') / n
    dens = defaultdict(list)
    for Q, S, R, X, w in data:
        if abs(Q) > 2000: continue
        dens[Q > 0].append(tail_density(X[0], Q))
    for k in (True, False):
        v = dens[k]
        print('(E) 2-adic tail 1-density of x=X/Q, Q>0=%s: n=%d mean=%.4f' % (k, len(v), sum(v)/len(v)))

if __name__ == '__main__':
    main()
