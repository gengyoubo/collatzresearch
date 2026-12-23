"""Exact M_flip for a binary cycle word (python big ints).

word: string/list of 0/1 of length S=3a with R=3b ones (cyclic).
Rational 3x+1 cycle: x_t = c_t / D, D = 2^S - 3^R.
h_t = N(t) - (b/a) t ; y_t = 3^{-h_t} x_t ; f_t = sgn(y_{t+a}-y_t).
I_t = sgn(y_t - 2 y_{t+a} + y_{t+2a}).
Returns dict(M, zeros, aW, Ich, q, sign).
"""
from math import gcd


def cycle_c(w):
    S = len(w); R = sum(w); D = 2**S - 3**R
    N = [0]
    for v in w: N.append(N[-1] + v)
    c0 = sum(3**(R - N[i+1]) * 2**i for i in range(S) if w[i])
    c = [c0]
    for t in range(S - 1):
        v = 3*c[t] + D if w[t] else c[t]
        assert v % 2 == 0
        c.append(v // 2)
    v = 3*c[-1] + D if w[-1] else c[-1]
    assert v == 2*c0
    return c, D, N


def sgn(v):
    return (v > 0) - (v < 0)


def changes(f):
    g = [v for v in f if v]
    return sum(g[i] != g[(i+1) % len(g)] for i in range(len(g))), len(f) - len(g)


def analyze(w):
    w = [int(v) for v in w]
    S = len(w); R = sum(w)
    assert S % 3 == 0 and R % 3 == 0
    a, b = S//3, R//3
    c, D, N = cycle_c(w)
    sD = sgn(D)
    ah = [a*N[t] - b*t for t in range(S)]
    aW = max(ah) - min(ah)
    def Nseg(t, L):  # ones in [t, t+L) cyclic, L<=S
        e = t + L
        return N[e] - N[t] if e <= S else (N[S] - N[t]) + N[e - S]
    f = []; I = []
    for t in range(S):
        t1, t2 = (t+a) % S, (t+2*a) % S
        g1 = Nseg(t, a) - b
        m = max(g1, 0)
        f.append(sD * sgn(3**(m-g1)*c[t1] - 3**m*c[t]))
        g2 = Nseg(t, 2*a) - 2*b
        mm = max(0, g1, g2)
        I.append(sD * sgn(3**mm*c[t] - 2*3**(mm-g1)*c[t1] + 3**(mm-g2)*c[t2]))
    M, z = changes(f); Ich, zI = changes(I)
    q = abs(D) // gcd(abs(D), c[0])
    return dict(a=a, b=b, M=M, zeros=z, aW=aW, Ich=Ich, zerosI=zI, q=q,
                sign='+' if D > 0 else '-', f=f, c=c, D=D)


def int_bound(a, b, aW):
    return max(aW-(3*a-b)+1, 0) + max(aW-(2*a+b)+1, 0)


if __name__ == '__main__':
    # cross-check with C++ output integer_like.txt
    bad = 0; n = 0
    for line in open('integer_like.txt'):
        a, b, q, s, aW, M, I, w = line.split()
        r = analyze(w); n += 1
        if (r['q'], r['sign'], r['aW'], r['M'], r['Ich']) != (int(q), s, int(aW), int(M), int(I)):
            bad += 1
    print('cross-check vs C++:', n, 'words, mismatches', bad)
