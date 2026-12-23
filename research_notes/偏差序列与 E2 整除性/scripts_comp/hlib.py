"""Deviation-sequence utilities for the E2 / h_j study.
Word w (list of 0/1, length 2p); s_j = position (0-indexed) of the j-th 1;  h_j = s_j - floor(j*alpha + beta).
alpha choices: 'L' = log2(3) (user's), 'W' = p/r (window slope), 'O' = 2p/n12 (word's own slope).
beta: chosen to minimise max|h| (scan all breakpoints in [0,1), then best integer shift)."""
import math, random
from fractions import Fraction as F
from math import gcd
LOG23 = math.log2(3)

def word_consts(w):
    c = 0; N = 0
    for k, v in enumerate(w):
        c = 3**v*c + v*2**k; N += v
    return c, N

def BC(w, p, r):
    c1, n1 = word_consts(w[:p]); c12, n12 = word_consts(w[:2*p])
    B = (2**p-3**r)**2
    C = F(3)**(2*r-n12)*c12 - 2**(p+1)*F(3)**(r-n1)*c1
    return B, C

def ones(w):
    return [k for k, v in enumerate(w) if v]

def hseq(w, alpha, beta=None):
    """returns (h list, beta) with beta minimising max|h| (h integer-shifted to be centred)."""
    s = ones(w)
    m = len(s)
    if m == 0: return [], 0.0
    if beta is not None:
        return [s[j]-math.floor(j*alpha+beta) for j in range(m)], beta
    cands = sorted(set(((-j*alpha) % 1.0) for j in range(m)))
    best = None
    for b0 in cands:
        b = b0 + 1e-9
        h = [s[j]-math.floor(j*alpha+b) for j in range(m)]
        lo, hi = min(h), max(h)
        sh = (lo+hi)//2  # integer shift
        mx = max(hi-sh, sh-lo)
        key = (mx, hi-lo)
        if best is None or key < best[0]:
            best = (key, [x-sh for x in h], b+sh)
    return best[1], best[2]

def minperiod(w):
    n = len(w)
    for d in range(1, n+1):
        if all(w[i] == w[i-d] for i in range(d, n)): return d
    return n

def stats(w, p, alpha_mode='L', r=None):
    n12 = sum(w)
    if alpha_mode == 'L': a = LOG23
    elif alpha_mode == 'W': a = p/r
    else: a = (2*p/n12) if n12 else LOG23
    h, b = hseq(w, a)
    m = len(h)
    d = {}
    d['n1'] = sum(w[:p]); d['n2'] = sum(w[p:2*p])
    if m == 0:
        d.update(maxabs=0, rng=0, var=0, ndist=0, ac1=0, even=0, mod3_0=0)
    else:
        mu = sum(h)/m
        var = sum((x-mu)**2 for x in h)/m
        d['maxabs'] = max(abs(x) for x in h); d['rng'] = max(h)-min(h)
        d['var'] = var; d['ndist'] = len(set(h))
        if m > 2 and var > 0:
            d['ac1'] = sum((h[j]-mu)*(h[j+1]-mu) for j in range(m-1))/((m-1)*var)
        else: d['ac1'] = 0.0
        d['even'] = sum(1 for x in h if x % 2 == 0)/m
        d['mod3_0'] = sum(1 for x in h if x % 3 == 0)/m
    d['pal'] = int(w == w[::-1]); d['palc'] = int(w[1:-1] == w[1:-1][::-1])
    d['palfrac'] = sum(1 for k in range(len(w)) if w[k] == w[-1-k])/len(w)
    d['per'] = minperiod(w); d['sq'] = int(w[:p] == w[p:2*p])
    d['perle_p'] = int(d['per'] <= p)
    return d

KEYS = ['maxabs', 'rng', 'var', 'ndist', 'ac1', 'even', 'mod3_0', 'pal', 'palc', 'palfrac', 'per', 'sq', 'perle_p']

def summarize(rows, keys=KEYS):
    out = {}
    n = len(rows)
    for k in keys:
        vals = [r[k] for r in rows]
        out[k] = sum(vals)/n if n else float('nan')
    return out

def mechanical(L, alpha, gamma):
    """lower mechanical word of slope 1/alpha, length L: w_k = floor((k+1)/alpha+gamma)-floor(k/alpha+gamma)."""
    return [math.floor((k+1)/alpha+gamma)-math.floor(k/alpha+gamma) for k in range(L)]

def all_mechanical(L, alpha):
    """all distinct factors of length L of the Sturmian/mechanical words of slope 1/alpha (lower and upper)."""
    cands = set()
    pts = sorted(set([((-k/alpha) % 1.0) for k in range(L+1)]))
    for g0 in pts + [1.0]:
        for g in (g0 - 1e-9, g0 + 1e-9):
            cands.add(tuple(mechanical(L, alpha, g % 1.0)))
    return [list(c) for c in cands]

def orbit_word(n, L):
    w = []
    for _ in range(L):
        b = n & 1; w.append(b)
        n = (3*n+1)//2 if b else n//2
    return w
