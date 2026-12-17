"""G9.3-band.md: integer and rational checks; run with python -B g9_3_band.py."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from g9_3_visits import mech, numerator, pieces, subgroup, visits


def heights(w):
    s, r = len(w), sum(w)
    out = [0]
    for bit in w[:-1]:
        out.append(out[-1]+r-s*bit)
    return out


def fewest_outside(H):
    vals = sorted(H)
    s = len(vals)
    start = best = 0
    for i, v in enumerate(vals):
        while v-vals[start] >= s:
            start += 1
        best = max(best, i-start+1)
    return s-best


def distance(w):
    s = len(w)
    x = int(bytes(48+i for i in w), 2)
    y = int(bytes(48+i for i in mech(s, sum(w))), 2)
    ans = s
    for _ in range(s):
        ans = min(ans, (x ^ y).bit_count())
        y = (y >> 1) | ((y & 1) << (s-1))
    return ans


def all_bands(limit=12):
    words = bands = nonvacuous = 0
    for s in range(2, limit+1):
        for w in product((0, 1), repeat=s):
            r = sum(w)
            D = (1 << s)-3**r
            if not r or D <= 0 or bytes(w) in bytes((w+w)[1:-1]):
                continue
            words += 1
            q = D//gcd(numerator(w, D), D)
            ns = [q*numerator(w[t:]+w[:t], (1 << (2*s)) )//D for t in range(s)]
            assert len(set(ns)) == s
            assert all(2*ns[(i+1) % s] == 3**bit*ns[i]+bit*q for i, bit in enumerate(w))
            H = heights(w)
            p, d = pieces(w), distance(w)
            assert d <= 2*fewest_outside(H)
            top = max(H)
            num, den = (q*r*2**s)**r, (3*D)**r
            best = s
            for v in range(min(H)-s+1, top+1):
                good = [v <= z < v+s for z in H]
                N = sum(good)
                if not N:
                    continue
                bands += 1
                e = s-N
                best = min(best, e)
                j = sum(ok and not good[t-1] for t, ok in enumerate(good))
                assert p <= max(1, e+j)
                excess = max(0, top-v-s+1)
                assert excess*s <= r*(s-r)*(e-j+2)
                # k = 1 + floor(log2(q R 2^S/(3D)) + (max H-v)/R).
                upper = num << (top-v)
                k = ((upper//den).bit_length()-1)//r+1
                assert k > 0 and den << (r*(k-1)) <= upper < den << (r*k)
                vals = [x for x, ok in zip(ns, good) if ok]
                assert max(vals) < 2**k
                assert len({x % 2**k for x in vals}) == N
                clean = 0
                for t, ok in enumerate(good):
                    if ok and all(good[(t+i) % s] for i in range(1, k+1)):
                        clean += 1
                assert N-j*k <= clean <= k+1
                if k < s-1:
                    nonvacuous += 1
            assert best == fewest_outside(H)
    print(f"primitive words {words}, nonempty bands {bands}, k < S-1 on {nonvacuous}")


def sharp_family(s=2357, r=1487, m=95):
    assert gcd(s, r) == 1 and 3*s <= 5*r and 3*r < 2*s
    D = 2**s-3**r
    assert D > m and D % m == 0
    c = mech(s, r)
    h = len(subgroup(m))
    blocks = sorted(((t*r) % s, (t+2) % s) for t in range(s)
                    if (c+c)[t:t+5] == [1, 1, 0, 1, 0])
    assert [z for z, _ in blocks] == list(range(2*(s-r), 4*s-5*r))
    where = {pow(2, i, m)*pow(3, -(i*r//s), m) % m: i for _, i in blocks[:h]}
    assert len(where) == h
    correction = numerator(c, m)*pow(3, 1-r, m) % m
    loc = [where[2**j] for j in range(correction.bit_length()) if correction >> j & 1]
    reference = None
    for ell in range(len(blocks)//h):
        w = c.copy()
        chosen = loc+[i for _, i in blocks[h:(ell+1)*h]]
        for i in chosen:
            assert w[i:i+2] == [0, 1]
            w[i:i+2] = [1, 0]
        e = len(chosen)
        assert e == fewest_outside(heights(w))
        p, d = pieces(w), distance(w)
        assert p == d == 2*e and numerator(w, m) == 0
        table = visits(w, m)
        if reference is None:
            reference = table
        assert table == reference
        g = gcd(D, numerator(w, D))
        print(f"M={m}, groups={ell}, E={e}, p={p}, d={d}, G={g}")


def thresholds():
    assert 2**15849 < 3**10000 and 3**100000 < 2**158497
    # ln(10^6)<14 because e>27/10. ln 2>1/2.
    assert F(27, 10)**14 > 10**6
    assert F(15, 3*10**6)*2 <= F(1, 10**5)
    beta0, beta1 = F(15849, 10000), F(1585, 1000)
    assert (beta0-1)/beta0 > F(369, 1000)
    assert 4*beta1**2/(beta1-1) > F(41445, 10000)**2
    for R, log2ceil, target in [
        (10**6, 20, 3330), (10**8, 27, 4030), (10**10, 34, 4130),
        (72*10**9, 37, 4139), (10**12, 40, 4142), (10**14, 47, 4144)
    ]:
        assert 2**log2ceil > R
        loss = 3+(F(143, 10)*log2ceil+13)/F(369, 1000)
        margin = F(41445, 10000)-F(target, 1000)
        assert margin > 0 and margin**2*R > loss**2
        print(f"R >= {R}: E/sqrt(R) > {target/1000:.3f}")


if __name__ == "__main__":
    thresholds()
    sharp_family()
    all_bands()
