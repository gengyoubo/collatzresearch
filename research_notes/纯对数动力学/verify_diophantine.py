"""Certified one-sided bounds and local order tests. Standard library only."""
from fractions import Fraction as F
from math import gcd
from random import Random

from verify_log_theory import words
from verify_log_constraints import orbit_numerators, mechanical_extremes


def log_interval(t, n=65):
    """Bounds for log((1+t)/(1-t)), where 0<t<1."""
    partial = sum(2 * t**(2*j+1) / (2*j+1) for j in range(n))
    return partial, partial + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


L0, L1 = log_interval(F(1, 3))
H0, H1 = log_interval(F(1, 5))
N0, N1 = L0 + H0, L1 + H1


def linear(s, r):
    return s*L0-r*N1, s*L1-r*N0


def envelope(s, r):
    """Certified lower and upper bounds for best possible minimum."""
    assert gcd(s, r) == 1
    lo, hi = linear(s, r)
    assert 0 < lo < hi < 1
    return ((1-hi)*r/(6*L1*hi), (1+hi)*(1+L1/r)*r/(6*L0*lo))


def thresholds(bits):
    # Start from neighbouring lower and upper fractions about log_2 3.
    lower, upper = (1, 1), (2, 1)
    todo = list(sorted(bits))
    while todo:
        a, b = lower
        c, d = upper
        assert c*b-a*d == 1 and linear(a,b)[1] < 0 < linear(c,d)[0]
        s, r = a+c, b+d
        lo, hi = linear(s,r)
        if hi < 0:
            lower = s, r
            continue
        assert lo > 0, "increase log precision"
        assert s*b-a*r == 1 and b < r
        old_max, new_min = envelope(c,d)[1], envelope(s,r)[0]
        while todo and new_min > 2**todo[0]:
            power = todo.pop(0)
            X = 2**power
            assert old_max < X < new_min
            old_l, old_h = linear(c,d)
            # Does the previous upper endpoint pass the correction-only test?
            # t/(1+t) < log(1+t) < t for t > 0.
            if old_h * (3*X+1) < d:
                average = "pass"
            elif old_l * (3*X) > d:
                average = "fail"
            else:
                raise ArithmeticError("refine log(1+1/(3X))")
            print(f"2^{power}: previous {c}/{d}, lower {a}/{b}, first {s}/{r}, "
                  f"ratios <{float(old_max/X):.10f} and >{float(new_min/X):.10f} "
                  f"(display rounded), previous budget {average}")
        upper = s, r


def local_checks(limit=18):
    pairs = classes = windows = 0
    for r in range(2, limit):
        s = (3**r).bit_length()
        if s > limit:
            continue
        # Verify that this really is an upper record by exact integer comparison.
        if any((1 << (s-(3**k).bit_length())) >= 3**(r-k) for k in range(1,r)):
            continue
        pairs += 1
        b = pow(s, -1, r)
        a = (s*b-1)//r
        assert 1 << a < 3**b
        den = (1 << s) - 3**r
        best = F(mechanical_extremes(s,r)[0],den)
        lower, upper = envelope(s,r)
        assert lower < best < upper
        for gaps in words(s,r):
            classes += 1
            v = orbit_numerators(s,gaps)
            for j, x in enumerate(v):
                total = 0
                for k in range(1,r):
                    total += gaps[(j+k-1)%r]
                    n = k*s//r-total
                    y = v[(j+k)%r]
                    # h difference minus n log 2 lies between gamma and log 2 - gamma.
                    ratio = F(y, x) / F(2)**n
                    assert F(3**b, 2**a) < ratio < F(2**(a+1), 3**b)
                    windows += 1
    print(f"S <= {limit}, R >= 2: {pairs} records, {classes} classes, {windows} proper windows")


def large_order_checks():
    rng = Random(2026)
    for s,r in [(46,29), (233,147), (12079,7621)]:
        b = pow(s,-1,r)
        a = (s*b-1)//r
        assert (1 << a) < 3**b and (1 << s) > 3**r
        assert linear(s,r)[0]*r > L1
        positions = [0]+sorted(rng.sample(range(1,s),r-1))
        gaps = [t-x for x,t in zip(positions, positions[1:]+[s])]
        v = orbit_numerators(s,gaps)
        ranks = [j*s-r*x for j,x in enumerate(positions)]
        assert sorted(range(r),key=v.__getitem__) == sorted(range(r), key=ranks.__getitem__)
        for _ in range(1000):
            i,j = rng.sample(range(r),2)
            n = (ranks[j]-ranks[i])//r
            top = v[j] << max(0, -n)
            bottom = v[i] << max(0, n)
            assert top * (1 << a) > bottom * 3**b
            assert top * 3**b < bottom * (1 << (a+1))
        print(f"S={s}, R={r}: sample order and 1000 gap tests passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    thresholds([20,30,40,60,68,71,72,75,80,100])
    local_checks()
    large_order_checks()
