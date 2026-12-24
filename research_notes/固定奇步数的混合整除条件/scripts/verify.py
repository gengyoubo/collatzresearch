"""Exact verification of simcyc/cpm1 output and an independent word-enumeration
cross-check.

(1) For every reported cycle (K c a S xmin | gaps | elements):
    D = 2^S - a^K, C(w) = sum a^{K-1-i} 2^{s_i};  check x = c*C/D exactly,
    gcd(x,c)=1, c | D, rotations reproduce the elements, word primitive.
(2) Independent search by enumerating ALL words (compositions of S into K parts),
    computing the unique primitive c(w) = D/gcd(D,C) (sign so that x>0), and
    collecting those with |c| <= CMAX, for a <= AMAX.  Compare with simcyc sets.
usage: python -I verify.py
"""
import sys, glob, itertools
from math import gcd, log2

def Cw(a, gaps):
    K = len(gaps); s = 0; C = 0
    for i in range(K):
        C += a ** (K - 1 - i) << s
        s += gaps[i]
    return C

def parse(fn):
    out = []
    for line in open(fn):
        if line.startswith('#') or '|' not in line:
            continue
        head, g, el = line.split('|')
        K, c, a, S, x = map(int, head.split())
        out.append((K, c, a, S, x, tuple(map(int, g.split())), tuple(map(int, el.split()))))
    return out

def check(rec):
    K, c, a, S, x, gaps, el = rec
    assert sum(gaps) == S and len(gaps) == K
    D = (1 << S) - a ** K
    for r in range(K):
        g = gaps[r:] + gaps[:r]
        num = c * Cw(a, g)
        assert num % D == 0, rec
        assert num // D == el[r], rec
    assert gcd(x, c) == 1
    assert D % c == 0, ("c does not divide D", rec)
    assert all(gaps[r:] + gaps[:r] != gaps for r in range(1, K)), "non-primitive word"
    return True

def compositions(S, K):
    for cuts in itertools.combinations(range(1, S), K - 1):
        prev = 0; g = []
        for ct in cuts + (S,):
            g.append(ct - prev); prev = ct
        yield tuple(g)

def lyndon_rep(g):
    return min(g[r:] + g[:r] for r in range(len(g)))

def enum_search(K, AMAX, CMAX):
    found = set()
    for a in range(3, AMAX + 1, 2):
        # product formula: (a-CMAX)^K <= 2^S <= (a+CMAX)^K, and S >= K
        Smax = int(K * log2(a + CMAX)) + 1
        for S in range(K, Smax + 1):
            D = (1 << S) - a ** K
            for g in compositions(S, K):
                if lyndon_rep(g) != g or any(g[r:] + g[:r] == g for r in range(1, K)):
                    continue
                C = Cw(a, g)
                h = gcd(D, C)
                c = D // h          # sign of D -> x = C/h > 0
                if abs(c) <= CMAX:
                    # identify cycle by (c, a, min element)
                    els = [c * Cw(a, g[r:] + g[:r]) // D for r in range(K)]
                    found.add((K, c, a, min(els)))
    return found

if __name__ == "__main__":
    files = sorted(glob.glob('c99_K*.txt') + glob.glob('c999_K*.txt') + glob.glob('a3_K*.txt'))
    n = 0
    for fn in files:
        for rec in parse(fn):
            check(rec); n += 1
    print("verified records:", n, "from", len(files), "files")
    # cpm1 big file: format "K c a S x [gaps] [els]"
    for fn in glob.glob('cpm1_*.txt'):
        for line in open(fn):
            if line.startswith('#'):
                continue
            K, c, a, S, x = map(int, line.split()[:5])
            gaps = tuple(eval(line[line.index('['):line.index(']') + 1]))
            els = tuple(eval(line[line.rindex('['):]))
            check((K, c, a, S, x, gaps, els)); n += 1
    print("verified incl. c=+-1 big search:", n)
    # independent cross-check
    for K, AMAX, CMAX in ((2, 601, 99), (3, 301, 99), (4, 61, 99), (5, 21, 99), (6, 7, 99)):
        E = enum_search(K, AMAX, CMAX)
        Ssim = {(r[0], r[1], r[2], r[4]) for r in parse(f'c99_K{K}.txt') if r[2] <= AMAX}
        print(f"K={K} a<={AMAX} |c|<={CMAX}: enumeration {len(E)} cycles, simulation {len(Ssim)}, equal: {E == Ssim}")
        if E != Ssim:
            print("  only enum:", sorted(E - Ssim)[:10]); print("  only sim:", sorted(Ssim - E)[:10])
