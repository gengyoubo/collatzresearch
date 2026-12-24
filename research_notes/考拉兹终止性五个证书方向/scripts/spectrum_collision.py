"""Explicit obstructions to k-local cycle-exclusion certificates.

If n -> ... -> m = T^i(n) (i >= 1, at least one odd step) and the padded canonical
strings of n and m have identical multisets of length-k windows, then every k-local
potential has Phi(s_n) = Phi(s_m), while a certificate would force
Phi(s_n) >= Phi(s_m) + (#odd steps) > Phi(s_m).  So no k-local certificate exists.

Usage: python spectrum_collision.py kmax Nmax
"""
import sys
from collections import Counter


def canon(n):
    return 'c' + ''.join('ab'[int(ch)] for ch in bin(n)[3:]) + 'd'


def spec(s, k):
    p = '#' * (k - 1) + s + '#' * (k - 1)
    return frozenset(Counter(p[i:i + k] for i in range(len(p) - k + 1)).items())


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


kmax, N = int(sys.argv[1]), int(sys.argv[2])
found = {}
for n in range(2, N):
    if len(found) == kmax:
        break
    s = canon(n)
    L = len(s)
    orbit, x, odd = [], n, 0
    while x != 1 and len(orbit) < 2000:
        odd += x % 2
        x = T(x)
        orbit.append((x, odd))
    for k in range(1, kmax + 1):
        if k in found:
            continue
        sp = spec(s, k)
        for (m, o) in orbit:
            if o > 0 and m != n and len(canon(m)) == L and spec(canon(m), k) == sp:
                found[k] = (n, m, o, canon(n), canon(m))
                print(f'k={k}: n={n} -> m={m} ({o} odd steps)   {canon(n)}  ~  {canon(m)}', flush=True)
                break
missing = [k for k in range(1, kmax + 1) if k not in found]
if missing:
    print('no collision found below', N, 'for k =', missing)
