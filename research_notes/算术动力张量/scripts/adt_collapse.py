"""Arithmetic Dynamical Tensor (ADT): what the tensor system actually encodes.

For a parity word w of length S with R odd steps, the cycle system
    2 x_{i+1} - 3^{w_i} x_i - w_i = 0   (indices mod S)
is linear: M(w) X = w.  This script checks, exactly (Fractions):
  1. |det M(w)| = |2^S - 3^R| = |D|           (cross-position determinant = D)
  2. the unique solution is the rational cycle x_i = c(sigma^i w)/D  (Cramer)
  3. rational cycle points are 2-adic integers with parity w_i, and p-integral for p not | D
     (so every local condition away from the primes of D is automatic)
  4. moment identities 2^k sum x^k = sum_even x^k + sum_odd (3x+1)^k hold (k=1..5)
  5. the product formula prod_odd (1 + 1/(3x_i)) = 2^S / 3^R holds
  6. table: for each S <= SMAX, over all words with D > 0, how large min_i x_i can be
     (this is the only archimedean information, and it is where integrality bites).
Usage: python adt_collapse.py [SMAX]
"""
import sys
import random
from fractions import Fraction
from itertools import product
from math import log

SMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16


def cycle(w):
    """Exact rational solution of M(w) X = w via the one-step affine maps."""
    S = len(w)
    # x_S = A x_0 + B  with A = 3^R / 2^S
    A, B = Fraction(1), Fraction(0)
    for wi in w:
        A, B = A * Fraction(3 ** wi, 2), (B * 3 ** wi + wi) / 2
    x0 = B / (1 - A)
    xs = [x0]
    for wi in w[:-1]:
        xs.append((xs[-1] * 3 ** wi + wi) / 2)
    return xs


def det_M(w):
    S = len(w)
    M = [[Fraction(0)] * S for _ in range(S)]
    for i, wi in enumerate(w):
        M[i][i] = Fraction(-3 ** wi)
        M[i][(i + 1) % S] += 2
    # Gaussian elimination
    det = Fraction(1)
    for c in range(S):
        p = next((r for r in range(c, S) if M[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p] = M[p], M[c]
            det = -det
        det *= M[c][c]
        for r in range(c + 1, S):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return det


random.seed(0)
ok = {k: 0 for k in ['det', 'parity2', 'pint', 'moments', 'product']}
N = 300
for _ in range(N):
    S = random.randint(2, 24)
    w = [random.randint(0, 1) for _ in range(S)]
    if sum(w) == 0:
        w[0] = 1
    R = sum(w)
    D = 2 ** S - 3 ** R
    xs = cycle(w)
    ok['det'] += abs(det_M(w)) == abs(D)
    # 2-adic parity: x = a/b with b odd  ->  x mod 2 = a*b^{-1} mod 2 = a mod 2
    ok['parity2'] += all(x.denominator % 2 == 1 and (x.numerator % 2) == wi for x, wi in zip(xs, w))
    ok['pint'] += all(abs(D) % x.denominator == 0 for x in xs)   # denominators divide D
    ok['moments'] += all(
        2 ** k * sum(x ** k for x in xs) ==
        sum(x ** k for x, wi in zip(xs, w) if wi == 0) + sum((3 * x + 1) ** k for x, wi in zip(xs, w) if wi == 1)
        for k in range(1, 6))
    prod = Fraction(1)
    for x, wi in zip(xs, w):
        if wi:
            prod *= 1 + 1 / (3 * x)
    ok['product'] += prod == Fraction(2 ** S, 3 ** R)
print('checks over', N, 'random words:', ok)

print('\nS  | words with D>0 | max over w of min_i x_i | #words with all x_i integer (3x+1 cycles)')
for S in range(1, SMAX + 1):
    best, cnt, integral = 0.0, 0, 0
    for w in product((0, 1), repeat=S):
        R = sum(w)
        if R == 0 or 2 ** S <= 3 ** R:
            continue
        cnt += 1
        xs = cycle(list(w))
        m = min(xs)
        best = max(best, float(m))
        if all(x.denominator == 1 for x in xs):
            integral += 1
    print(f'{S:2d} | {cnt:6d} | {best:10.4f} | {integral}')
