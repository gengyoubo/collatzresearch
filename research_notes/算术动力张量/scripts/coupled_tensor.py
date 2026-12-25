"""Coupled tensors B_ij = w_i w_j (x_i - x_j), C_ijk = w_i (x_j - x_k), and
I_l(w,X) = sum_i w_i w_{i+l} (x_i - x_{i+l})^2, evaluated on the unique rational cycle
x_i = c(sigma^i w) / D.

Checks:
 K1 identity  sum_l I_l = 2 (R sum w x^2 - (sum w x)^2)   (variance of the odd points)
 K2 2-adic distance law  v_2(x_i - x_j) = LCP(sigma^i w^inf, sigma^j w^inf)  (D odd)
 K3 integrality: words with D^2 | Q_l for every l (I_l in Z for all l) but D does not divide c
 K4 pairwise product-formula test: for an integer cycle, |x_i - x_j| >= 2^{LCP(i,j)}.
    Count words whose rational cycle has x_min >= 1 yet violates the test.
 K5 repetition excess rho(w) = max_{i,j} (LCP(i,j) - (j-i mod S)) for random words vs S
"""
import random
from fractions import Fraction
from itertools import combinations
from math import gcd, log2

random.seed(3)


def cval(w):
    c, b = 0, 0
    for i in range(len(w) - 1, -1, -1):
        if w[i]:
            c += 3 ** b * 2 ** i
            b += 1
    return c


def orbit(w):
    S, R = len(w), sum(w)
    D = 2 ** S - 3 ** R
    return [Fraction(cval(w[i:] + w[:i]), D) for i in range(S)], D


def lcp(w, i, j, cap):
    S = len(w)
    L = 0
    while L < cap and w[(i + L) % S] == w[(j + L) % S]:
        L += 1
    return L


def v2(fr):
    n = fr.numerator
    if n == 0:
        return 10 ** 9
    v = 0
    while n % 2 == 0:
        n //= 2; v += 1
    return v


def I(w, X, l):
    S = len(w)
    return sum(w[i] * w[(i + l) % S] * (X[i] - X[(i + l) % S]) ** 2 for i in range(S))


# K0: check the orbit is really a cycle of T
w = [1, 0, 1, 1, 0, 0, 1, 0]
X, D = orbit(w)
ok = all(X[(i + 1) % 8] == ((3 * X[i] + 1) / 2 if w[i] else X[i] / 2) for i in range(8))
print('K0 orbit is a T-cycle:', ok)

# K1, K2
k1 = k2 = tot2 = 0
for _ in range(300):
    S = random.randint(3, 26)
    w = [random.randint(0, 1) for _ in range(S)]
    R = sum(w)
    if R == 0 or 2 ** S == 3 ** R:
        continue
    X, D = orbit(w)
    lhs = sum(I(w, X, l) for l in range(S))
    sx = sum(w[i] * X[i] for i in range(S)); sx2 = sum(w[i] * X[i] ** 2 for i in range(S))
    k1 += lhs == 2 * (R * sx2 - sx ** 2)
    for _ in range(10):
        i, j = random.randrange(S), random.randrange(S)
        if X[i] == X[j]:
            continue
        tot2 += 1
        k2 += v2(X[i] - X[j]) == lcp(w, i, j, 10 * S)
print(f'K1 sum_l I_l = 2(R sum w x^2 - (sum w x)^2): {k1}/300')
print(f'K2 v2(x_i - x_j) = LCP: {k2}/{tot2}')

# K3, K4 exhaustive small S
print('\nK3/K4 exhaustive, primitive words up to rotation')
for S in range(4, 19):
    for R in range(1, S):
        D = 2 ** S - 3 ** R
        if abs(D) <= 1:
            continue
        seen = set()
        nw = fakeI = big = viol = 0
        for pos in combinations(range(S), R):
            w = [0] * S
            for p in pos:
                w[p] = 1
            key = min(tuple(w[i:] + w[:i]) for i in range(S))
            if key in seen:
                continue
            seen.add(key)
            if any(tuple(w[i:] + w[:i]) == tuple(w) for i in range(1, S)):
                continue  # not primitive
            nw += 1
            cs = [cval(w[i:] + w[:i]) for i in range(S)]
            divides = cs[0] % D == 0
            Q_ok = all(sum(w[i] * w[(i + l) % S] * (cs[i] - cs[(i + l) % S]) ** 2
                           for i in range(S)) % (D * D) == 0 for l in range(1, S))
            fakeI += Q_ok and not divides
            if D > 0 and min(cs) >= D:  # rational x_min >= 1
                big += 1
                bad = False
                for i in range(S):
                    for j in range(i + 1, S):
                        L = lcp(w, i, j, 10 * S)
                        if abs(cs[i] - cs[j]) < D * 2 ** L:
                            bad = True; break
                    if bad:
                        break
                viol += bad
        if nw and (fakeI or big):
            print(f'  S={S:2d} R={R:2d} D={D:>8d} words={nw:5d}  I-integral but D!|c: {fakeI:4d}'
                  f'   x_min>=1: {big:4d}  of which fail pair test: {viol:4d}')

# K5
print('\nK5 repetition excess rho(w) = max (LCP - shift) for random words')
for S in [32, 64, 128, 256, 512]:
    vals = []
    for _ in range(20):
        w = [random.randint(0, 1) for _ in range(S)]
        best = 0
        for i in range(S):
            for d in range(1, S):
                L = lcp(w, i, i + d, 3 * S)
                best = max(best, L - d)
        vals.append(best)
    print(f'  S={S}: mean rho={sum(vals) / len(vals):.1f}  max={max(vals)}  2log2 S={2 * log2(S):.1f}')
