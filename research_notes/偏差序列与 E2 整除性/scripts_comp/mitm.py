import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Exact enumeration of all words w in {0,1}^{2p} with B_p=(2^p-3^r)^2 | C_p(w)  (in Z[1/3]).
Split w = w1 w2 (|wi|=p).  3^{n1} C = 3^r(3^r-2^{p+1}) c1 + 2^p 3^{2r-n2} c2   (exact identity, checked below).
So B|C  <=>  F(w1) := 3^r(3^r-2^{p+1})c1 mod B  ==  G(w2) := -2^p 3^{2r-n2} c2 mod B.
Usage: python -I mitm.py p r [outfile]"""
import sys, pickle, time
from hlib import BC, word_consts
from fractions import Fraction as Fr

def halves(p):
    # list of (c, n) for all words of length p, index = word bits (bit k = w_k)
    cs = [0]; ns = [0]
    for k in range(p):
        p2 = 1 << k
        cs = cs + [3*c + p2 for c in cs]
        ns = ns + [n+1 for n in ns]
    return cs, ns

def bits(idx, p):
    return [(idx >> k) & 1 for k in range(p)]

def run(p, r):
    P = 2**p - 3**r; B = P*P
    cs, ns = halves(p)
    if B == 1:
        return P, B, [bits(i, p)+bits(j, p) for i in range(len(cs)) for j in range(len(cs))]
    i3 = pow(3, -1, B)
    K1 = (3**r*(3**r - 2**(p+1))) % B
    pw = [pow(i3, k, B) for k in range(p+1)]
    Fd = {}
    for i, c in enumerate(cs):
        Fd.setdefault((K1*c) % B, []).append(i)
    res = []
    K2 = (-(2**p)*pow(3, 2*r, B)) % B
    for j, c in enumerate(cs):
        g = (K2*pw[ns[j]]*c) % B
        if g in Fd:
            for i in Fd[g]:
                res.append(bits(i, p)+bits(j, p))
    return P, B, res

if __name__ == '__main__':
    p, r = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    P, B, res = run(p, r)
    # exact verification with big rationals
    bad = 0; xs = []
    for w in res:
        Bb, C = BC(w, p, r)
        x = -C/Bb
        d = x.denominator
        while d % 3 == 0: d //= 3
        if d != 1: bad += 1
        xs.append(x)
    print(f"p={p} r={r} P={P} B={B} divisible={len(res)} expected 4^p/B={4**p/B:.3f} bad={bad} time={time.time()-t0:.1f}s")
    if len(sys.argv) > 3:
        with open(sys.argv[3], 'wb') as f: pickle.dump((p, r, P, B, res, xs), f)
