"""Exact rational coefficients in Q(9**(1/m)), for the G9.4 norm criterion."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

from g9_3_angle import data


def check(w):
    s, r = len(w), sum(w)
    g = gcd(s, r)
    m = s//g
    d = m//gcd(m, 2)
    base = 9 if m % 2 else 3  # q**d
    H = data(w)[2]
    cnt = Counter(h//g for h in H)
    width = max(cnt)-min(cnt)  # units of g
    direct, gaps, pairs = ([Q(0)]*d for _ in range(3))

    def add(poly, exponent, coeff):
        k, i = divmod(exponent, d)
        poly[i] += coeff*Q(base)**k

    for i, ci in cnt.items():
        for j, cj in cnt.items():
            y, mass = i-j, ci*cj
            add(direct, y, mass)
            n, a = divmod(y, m)
            chi = Q(9)**n - 1 - Q(8*n, 9)
            assert chi >= 0 and (chi == 0) == (n in (-1, 0))
            add(gaps, a, mass*chi)
            if width < 2*m and y >= m:
                add(pairs, y-m, mass*Q(64, 9))
                if y > m:
                    add(pairs, m-y, mass*Q(64, 9))
    # Subtract the mechanical baseline using the evenly spaced profile.
    for delta in range(1-m, m):
        add(direct, delta, -g*g*(m-abs(delta)))
    assert direct == gaps
    if width < 2*m:
        assert pairs == direct
    if m >= 3:
        assert (not any(gaps[1:])) == (width <= m)
    if width <= m:
        p = cnt[max(cnt)] if width == m else 0
        assert gaps[0] == Q(64,9)*p*(g-p)
    return tuple(v/s**2 for v in direct)


if __name__ == "__main__":
    total = 0
    for s in range(2, 12):
        for w in product((0, 1), repeat=s):
            if 0 < sum(w) < s:
                check(w)
                total += 1
    print(f"exact gap and rationality tests passed for {total} words")
    # An exact equality outside the cycle hypothesis, with g=10, m=80.
    w = [int(i % 80 == 79) for i in range(800)]
    w[79], w[80] = 0, 1
    gap = check(w)
    assert gap[0] == Q(1,10000) and not any(gap[1:])
    Qs, T, _ = data(w)
    assert (T[-1]//3) % (Qs[-1]-Qs[0]) != 0
    print("m=80 example: F-M = 1/10000 exactly, D does not divide c")
