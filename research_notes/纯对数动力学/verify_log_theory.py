"""Companion checks for log_theory.md. Python standard library only."""
import argparse
from collections import Counter
from itertools import accumulate, combinations
from math import comb, exp, fsum, gcd, log, log1p, tanh

from verify_log_constraints import orbit_numerators

L = log(2)
TOL = 3e-10


def words(s, r):
    for cuts in combinations(range(1, s), r - 1):
        a = tuple(y - x for x, y in zip((0,) + cuts, cuts + (s,)))
        if all(a <= a[j:] + a[:j] for j in range(1, r)):
            yield a


def height_trace(p, q, r, h):
    """Trace of the r-th power of the walk matrix on [0,h]."""
    if h < 0:
        return 0
    trace = 0
    for start in range(h + 1):
        ways = {start: 1}
        for _ in range(r):
            nxt = Counter()
            for i, count in ways.items():
                for j in range(max(i - p + q, (i - p) % q), h + 1, q):
                    nxt[j] += count
            ways = nxt
        trace += ways.get(start, 0)
    return trace


def band_count(s, r, h):
    d = gcd(s, r)
    p, q = s // d, r // d
    return height_trace(p, q, r, h) - height_trace(p, q, r, h - 1)


def span(v):
    return max(v) - min(v)


def variance(v):
    mean = fsum(v) / len(v)
    return fsum((x-mean)**2 for x in v) / len(v)


def softmax(logs):
    top = max(logs)
    e = [exp(t - top) for t in logs]
    total = fsum(e)
    return [x / total for x in e]


def deficit(prob):
    return fsum(p * log(len(prob) * p) for p in prob)


def partial_products(num, den):
    """Exponentiate descending partial sums of corrections as exact ratios."""
    top = bottom = 1
    for x in sorted(num):
        top *= 3*x + den
        bottom *= 3*x
        yield top, bottom


def dominates(products, other):
    return all(a*d >= b*c for (a, b), (c, d) in zip(products, other))


def profile(s, a):
    r = len(a)
    den = (1 << s) - 3**r
    num = orbit_numerators(s, a)
    eps = [log1p(den / (3 * x)) for x in num]
    p = [e / fsum(eps) for e in eps]
    return num, eps, p


def prefixes(a, p, q):
    return list(accumulate((q * x - p for x in a[:-1]), initial=0))


def verify(limit):
    stats = Counter()
    max_error = 0.
    for s in range(2, limit + 1):
        for r in range(1, s):
            den = (1 << s) - 3**r
            if den <= 0:
                break
            lam = log1p(den / 3**r)
            d = gcd(s, r)
            u, q = s // d, r // d
            mechanical = tuple((i+1)*s//r - i*s//r for i in range(r))
            packed = (1,) * (r-1) + (s-r+1,)
            low, balanced_eps, _ = profile(s, mechanical)
            high, _, pc = profile(s, packed)
            cb = list(partial_products(low, den))
            cc = list(partial_products(high, den))
            dq = deficit(softmax([i*L/q for i in range(q)]))
            kappa = max(balanced_eps) / min(balanced_eps)
            cap = log(r-2 + (1+kappa)*kappa**(-kappa/(1+kappa)))
            histogram = Counter()
            stats['groups'] += 1
            for a in words(s, r):
                stats['classes'] += 1
                num, eps, prob = profile(s, a)
                y = [log(x / den) for x in num]
                b = prefixes(a, u, q)
                width = span(b)
                period = next(i for i in range(1, r+1) if a[i:] + a[:i] == a)
                histogram[width] += period
                # Exact endpoint and rank constraints.
                assert min(high) <= min(num) <= min(low)
                assert max(low) <= max(num) <= max(high)
                v = sorted(num)
                assert all(2*t <= 3*x + den for x, t in zip(v, v[1:]))
                assert (min(num) == min(high)) == (a == packed)
                assert (max(num) == max(high)) == (a == packed)
                if (1 << (s*q)) < 2 * 3**(r*q) and q == r:
                    assert (max(num) // min(num)).bit_length() - 1 == width // q
                # Comparison with packed is proved. Comparison with balanced
                # is only a conjecture; record violations, never assume it.
                c = list(partial_products(num, den))
                assert dominates(cc, c)
                if not dominates(c, cb):
                    stats['balanced_violations'] += 1
                    if stats['balanced_violations'] == 1:
                        print("First violation:", s, r, a)
                # Numerical checks on the log scale.
                W = span(y)
                z = [t + L * j / q for t, j in zip(y, b)]
                tv = fsum(abs(x-1/r) for x in prob)/2
                assert abs(W-L*width/q) <= span(z)+TOL
                assert span(z) <= lam*tv+TOL and tv <= tanh(W/4)+TOL
                g = softmax([L*j/q for j in b])
                assert span([log(x/t) for x, t in zip(prob, g)]) <= span(z)+TOL
                assert deficit(g) >= dq-TOL
                assert deficit(prob) >= dq-L*(q-1)/q*tanh(span(z)/4)-TOL
                assert abs(deficit(prob)-deficit(g)) <= span(z)*max(W,L*width/q)/4+TOL
                assert deficit(prob) <= deficit(pc)+TOL
                assert log(r)-deficit(prob) <= cap+TOL
                M = max(num)/den
                cm = 3*M/(3*M+1)
                assert variance(y)+TOL >= (L/(1+cm))**2*variance(a)
                scale = 2*(lam/r)*max(eps)
                assert deficit(prob)+TOL >= variance(eps)/scale
                assert variance(eps)/scale+TOL >= L**2*variance(a)/(scale*(6*M+1)**2)
                if q == r and (1 << (s*q)) < 2 * 3**(r*q):
                    assert sorted(range(r), key=num.__getitem__) == sorted(
                        range(r), key=b.__getitem__, reverse=True)
                for k in range(1, r):
                    dif = [y[(j+k)%r]-y[j] for j in range(r)]
                    jump = [a[(j+k)%r]-a[j] for j in range(r)]
                    loss, logprod = 0., 0.
                    for j, t in enumerate(dif):
                        f = t + eps[(j+k)%r] - eps[j]
                        coef = f/t if abs(t)>1e-7 else exp(-(eps[j]+eps[(j+k)%r])/2)
                        logprod += log(coef)
                        loss += (t-f)*(t+f)
                        err = abs(dif[(j+1)%r] - f + L*jump[j])
                        max_error = max(max_error, err)
                    assert -lam-1e-7 <= logprod <= -r*min(eps)+1e-7
                    assert abs(loss + fsum(L*j*(2*t+L*j)
                               for j,t in zip(jump, dif[1:]+dif[:1]))) < TOL
                # One elementary transfer, checked using integer numerators.
                if r > 1:
                    i = next(j for j,x in enumerate(a) if x>1)
                    k = (i+r//2)%r
                    new = list(a)
                    new[i] -= 1
                    new[k] += 1
                    changed = orbit_numerators(s, new)
                    for j, (old, now) in enumerate(zip(num, changed)):
                        assert (old < now < 2*old if 0 < (j-i)%r <= (k-i)%r
                                else now < old < 2*now)
            assert sum(histogram.values()) == comb(s-1, r-1)
            for h in sorted({q-1, q, 2*q}):
                assert band_count(s, r, h) == sum(n for t,n in histogram.items() if t<=h)
                stats['counts'] += 1
    assert max_error < TOL
    print(f"S <= {limit}, groups={stats['groups']}, cyclic classes={stats['classes']}, "
          f"band checks={stats['counts']}, max local residual={max_error:.2e}")
    print(f"Balanced majorization counterexamples (exact): {stats['balanced_violations']}")


def examples():
    for s, r in [(27,17), (65,41)]:
        assert gcd(s,r) == 1 and (1 << (s*r)) < 2*3**(r*r)
        counts = [band_count(s,r,n*r-1) for n in [1,2,3]]
        print((s,r), "total", comb(s-1,r-1), "M/m < 2,4,8:", counts)
    for s, r in [(8,5), (27,17), (65,41), (485,306)]:
        a = tuple((i+1)*s//r - i*s//r for i in range(r))
        _, _, p = profile(s,a)
        dq = deficit(softmax([L*i/r for i in range(r)]))
        lam = log1p(((1 << s)-3**r)/3**r)
        print((s,r), "lower, balanced, geometric, packed:",
              *(f"{x:.9f}" for x in (dq-L*(r-1)/r*tanh(lam/4),
                                      deficit(p), dq, deficit(profile(s,(1,)*(r-1)+(s-r+1,))[2]))))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=20)
    verify(parser.parse_args().limit)
    examples()
