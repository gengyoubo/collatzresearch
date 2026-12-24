"""Does combinatorial complexity of w constrain c(w) mod D?

c(w) = sum_{i: w_i = 1} 3^{#ones after i} 2^i,   D = 2^S - 3^R,   x_0 = c(w)/D.

E0  structural checks: rotation law c(sigma w) = (3^{w_0} c(w) + w_0 D)/2 (exact),
    repetition law c(u^k)/D(u^k) = c(u)/D(u).
E1  zero orbits of c mod |D| for all (S,R), S <= SMAX, both signs of D (|D| > 1),
    with the complexity of the zero words.
E2  divisibility by a prime q | D, binned by run count m(w) and by LZ complexity:
    observed fraction vs 1/q.
E3  for near-convergent (S,R) with D > 0: distance of c(w)/D to the nearest integer,
    minimum per m-bin vs the random expectation 1/(2 * bin size).
Usage: python complexity_vs_cmodD.py [SMAX]
"""
import sys
from itertools import combinations
from collections import defaultdict
from fractions import Fraction
from math import comb, log

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 22


def cval(w):
    c, ones_after = 0, 0
    for i in range(len(w) - 1, -1, -1):
        if w[i]:
            c += 3 ** ones_after * 2 ** i
            ones_after += 1
    return c


def words(S, R):
    for pos in combinations(range(S), R):
        w = [0] * S
        for p in pos:
            w[p] = 1
        yield w


def runs(w):  # cyclic number of 1-runs
    S = len(w)
    return sum(1 for i in range(S) if w[i] == 1 and w[i - 1] == 0) or (1 if all(w) else 0)


def lz76(w):
    s = ''.join(map(str, w))
    i, c, n = 0, 0, len(s)
    while i < n:
        l = 1
        while i + l <= n and s[i:i + l] in s[:i + l - 1]:
            l += 1
        c += 1
        i += l
    return c


def canon_rot(w):
    S = len(w)
    return min(tuple(w[i:] + w[:i]) for i in range(S))


def factor_primes(n, bound=10 ** 6):
    n, ps, p = abs(n), [], 2
    while p * p <= n and p < bound:
        while n % p == 0:
            ps.append(p)
            n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


# ---------------- E0
import random
random.seed(1)
okrot = okrep = 0
for _ in range(500):
    S = random.randint(2, 30)
    w = [random.randint(0, 1) for _ in range(S)]
    R = sum(w)
    D = 2 ** S - 3 ** R
    c = cval(w)
    c1 = cval(w[1:] + w[:1])
    okrot += (2 * c1 == 3 ** w[0] * c + w[0] * D)
    k = random.randint(2, 3)
    if R and D:
        okrep += Fraction(cval(w * k), 2 ** (S * k) - 3 ** (R * k)) == Fraction(c, D)
    else:
        okrep += 1
print(f'E0 rotation law exact in {okrot}/500, repetition law in {okrep}/500')

# ---------------- E1
print('\nE1 zero orbits of c mod |D| (|D|>1), S <=', SMAX)
for S in range(1, SMAX + 1):
    for R in range(1, S + 1):
        D = 2 ** S - 3 ** R
        if abs(D) <= 1:
            continue
        zs = set()
        for w in words(S, R):
            if cval(w) % abs(D) == 0:
                zs.add(canon_rot(w))
        for z in sorted(zs):
            z = list(z)
            x0 = Fraction(cval(z), D)
            print(f'  S={S:2d} R={R:2d} D={D:>9d} w={"".join(map(str, z))} x0={x0} runs={runs(z)} LZ={lz76(z)}')

# ---------------- E2
print('\nE2 divisibility by a prime q | D, by run count m (observed/expected)')
targets = []
for S in range(14, SMAX + 1):
    for R in range(max(1, int(S / 1.585) - 2), min(S, int(S / 1.585) + 3)):
        D = 2 ** S - 3 ** R
        for q in set(factor_primes(D)):
            if 50 <= q <= 20000 and comb(S, R) / q >= 30:
                targets.append((S, R, D, q))
targets = sorted(targets, key=lambda t: -comb(t[0], t[1]) / t[3])[:6]
for S, R, D, q in targets:
    byb = defaultdict(lambda: [0, 0])
    byl = defaultdict(lambda: [0, 0])
    for w in words(S, R):
        z = cval(w) % q == 0
        m = runs(w)
        byb[m][0] += 1
        byb[m][1] += z
        lb = lz76(w)
        byl[lb][0] += 1
        byl[lb][1] += z
    row = ' '.join(f'm={m}:{v[1] / (v[0] / q):.2f}' for m, v in sorted(byb.items()) if v[0] >= 5 * q)
    rowl = ' '.join(f'LZ={m}:{v[1] / (v[0] / q):.2f}' for m, v in sorted(byl.items()) if v[0] >= 5 * q)
    print(f'  S={S} R={R} q={q} (D={D}): {row}')
    print(f'                    {rowl}')

# ---------------- E3
print('\nE3 near-convergent D>0: min distance of c/D to Z per run-count bin')
for S, R in [(19, 12), (21, 13), (22, 13), (24, 15)]:
    if S > SMAX + 2:
        continue
    D = 2 ** S - 3 ** R
    if D <= 0:
        continue
    best = defaultdict(lambda: [1.0, 0])
    for w in words(S, R):
        c = cval(w)
        r = c % D
        d = min(r, D - r) / D
        m = runs(w)
        b = best[m]
        b[0] = min(b[0], d)
        b[1] += 1
    print(f'  S={S} R={R} D={D} 3^R/D={3 ** R / D:.1f}:')
    print('    ' + ' '.join(f'm={m}: min={v[0]:.2e} (rand~{1 / (2 * v[1]):.1e})'
                           for m, v in sorted(best.items()) if v[1] >= 20))
