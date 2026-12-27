"""Exact finite checks of the log-dynamics bounds, with no third-party packages."""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd, log


def mechanical_extremes(s, r):
    """Return the two extremal numerators with denominator 2**s - 3**r."""
    weights = [3 ** (r - 1 - k) for k in range(r)]
    low = sum(c << (k * s // r) for k, c in enumerate(weights))
    high = sum(c << ((k * s + r - 1) // r) for k, c in enumerate(weights))
    return low, high


def orbit_numerators(s, gaps):
    """Compose the original branches, then traverse the closed orbit exactly."""
    ones = set()
    pos = 0
    for gap in gaps:
        ones.add(pos)
        pos += gap
    assert pos == s
    intercept = 0
    for i in range(s):
        if i in ones:
            intercept = 3 * intercept + (1 << i)
    den = (1 << s) - 3 ** len(gaps)
    x = intercept
    before_ones, full = [], []
    for i in range(s):
        full.append(x)
        if i in ones:
            before_ones.append(x)
            x = 3 * x + den
        x, remainder = divmod(x, 2)
        assert remainder == 0
    assert x == intercept
    assert min(full) == min(before_ones)
    assert 2 * max(full) == 3 * max(before_ones) + den
    return before_ones


def check(s, gaps, low, high):
    r = len(gaps)
    d = gcd(s, r)
    den = (1 << s) - 3 ** r
    values = orbit_numerators(s, gaps)
    m, M = min(values), max(values)
    # B times r, computed independently of the window test.
    b = [0]
    for a in gaps:
        b.append(b[-1] + r * a - s)
    width = max(b) - min(b)
    totals = [0] * r
    balanced = True
    for k in range(r):
        totals = [t + gaps[(j + k) % r] for j, t in enumerate(totals)]
        if max(totals) - min(totals) > 1:
            balanced = False
            break
    assert balanced == (width < r) == (M < 2 * m)
    assert M != 2 * m
    assert m <= low and M >= high
    assert balanced == (m == low) == (M == high)
    # Check the absolute log-width error by raising the ratios to power r.
    assert M**r * 3**(r*(r-1)) <= (m**r << (width + s*(r-1)))
    assert (M**r << (s*(r-1))) >= (m**r << width) * 3**(r*(r-1))
    if balanced:
        u, v = 1 << (s // d), 3 ** (r // d)
        assert 3 * (u - v) * (2 * m - M) == den * v
        return "balanced"
    gap = M - 2 * m
    if d == 1:
        # (gap / 3**(r-1) + 1)**2 >= 4 * 2**s / 3**r.
        c = 3 ** (r - 1)
        assert (gap + c)**2 * 3**r >= (c*c << (s+2))
        return "coprime"
    if width == r:
        # gap / den >= 1 / (3 * (1 + 2**(s/d) / 3**(r/d))).
        u, v = 1 << (s // d), 3 ** (r // d)
        assert 3 * (u + v) * gap >= den * v
        return "width=1"
    return "other"


def verify(limit):
    counts = Counter()
    for s in range(2, limit + 1):
        for r in range(1, s):
            if 3**r >= 1 << s:
                break
            low, high = mechanical_extremes(s, r)
            n_balanced = 0
            for cuts in combinations(range(1, s), r - 1):
                a = tuple(y - x for x, y in zip((0,) + cuts, cuts + (s,)))
                if any(a[i:] + a[:i] < a for i in range(1, r)):
                    continue
                category = check(s, a, low, high)
                counts[category] += 1
                n_balanced += category == "balanced"
            assert n_balanced == 1
    print(f"S <= {limit}: {sum(counts.values())} cyclic classes, {dict(counts)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions remain active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=18)
    verify(parser.parse_args().limit)
    print("S R lambda min_upper max_lower budget_upper")
    for s, r in [(5, 3), (8, 5), (27, 17), (65, 41), (485, 306)]:
        L, U = mechanical_extremes(s, r)
        D = (1 << s) - 3**r
        print(s, r, f"{log((1 << s) / 3**r):.9f}", f"{L/D:.6f}",
              f"{U/D:.6f}", f"{1/(2**(s/r)-3):.6f}")
