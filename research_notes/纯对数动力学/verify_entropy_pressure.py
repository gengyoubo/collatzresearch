"""Exact rational certificate for g2_entropy_pressure.md. Run with python -B."""
from fractions import Fraction as Q
from itertools import product
from math import comb

A, B = 630929, 10**6
BASE, LIMIT = 71, 342


def bins(k, b, d):
    """Forward recursion, indexed by number of ones."""
    counts = [1]
    for j in range(1, k + 1):
        counts = [x + y for x, y in zip([0] + counts, counts + [0])]
        need = max(0, (A * (j + b - k) + B - 1) // B - int(d == 3))
        for e in range(need):
            counts[e] = 0
    return counts


def reverse_dual(k, b, d, q):
    """Evaluate the positive-part dual by backward recursion, independently."""
    values = [max(0, q + B * e - A * k) for e in range(k + 1)]
    for j in range(k, 0, -1):
        for e in range(j + 1):
            if B * (e + (d == 3)) < A * (j + b - k):
                values[e] = 0
        values = [x + y for x, y in zip(values, values[1:])]
    return (1 if d == 1 else 2) * values[0] // q


def cap(k, b, d):
    assert d in (1, 3) and (d << k) > 1 << b
    counts = bins(k, b, d)
    total = balance = 0
    for e in range(k, -1, -1):
        weight = e * B - k * A
        add = counts[e] * (2 if d == 3 else 1)
        if weight < 0 and balance + weight * add < 0:
            total += balance // (-weight)
            assert reverse_dual(k, b, d, -weight) == total
            return total
        total += add
        balance += weight * add
    # q > maximum possible total positive weight makes the dual floor exact.
    q = 1 + (2 << k) * B * k
    assert reverse_dual(k, b, d, q) == total
    return total


def check_small():
    for k in range(1, 11):
        for d in (1, 3):
            for b in range(1, k + 1 + (d == 3)):
                if (d << k) <= (1 << b):
                    continue
                counts = [0] * (k + 1)
                for v in product((0, 1), repeat=k):
                    if all(B * (sum(v[:j]) + (d == 3)) >= A * (j + b - k)
                           for j in range(1, k + 1)):
                        counts[sum(v)] += 1
                assert counts == bins(k, b, d)
                assert all(c <= comb(k, e) for e, c in enumerate(counts))
                cap(k, b, d)


def certificate():
    m = 1 << BASE
    assert A * 100 > 63 * B and A < 3 * m
    assert 3**A * (3 * m) < (1 << B) * (3 * m - A)
    assert 1000**1000 < (1 << 951) * 630**630 * 370**370
    assert 32**1000 < 31**1000 * 2**49
    assert 2 * sum(Q(1, j * 3**j) for j in (1, 3, 5)) > Q(693, 1000)
    last = m
    cost = Q()
    for j in range(BASE + 1, LIMIT + 1):
        for k, d in [(j - 2, 3), (j, 1)]:
            x = d << k
            assert last < x
            cost += cap(k, BASE, d) * (Q(1, last) - Q(1, x))
            last = x
    tail = Q(32, 2**((LIMIT * 49) // 1000))
    assert cost < Q(529142, 10**6)
    assert cost + tail < Q(53, 100)
    assert (cost + tail) / (4 * Q(693, 1000)) < Q(192, 1000)
    print("mesh endpoints checked:", 2 * (LIMIT - BASE))
    print("finite sum (display only):", float(cost))
    print("tail bound:", tail)
    print("T < 0.53, odd correction < 0.1325, sum of deltas < 0.192")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate checks")
    check_small()
    certificate()
