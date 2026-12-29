"""Part XXIX: common range for a chain of ternary history windows.

Run python -B verify_window_chain.py. All checks are integer or rational.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor
from verify_phase_bands import affine, bits, height_ok
from verify_entropy_transfer import construct


def history(v):
    p, c = affine(v)
    d = 1 << len(v)
    return p, c * pow(d, -1, p) % p


def jump(x, v):
    p, r = history(v)
    d = 1 << len(v)
    y = (p*x+d-1)//d
    return y+(r-y) % p


def upper(v):
    d, a = len(v), v.count("1")
    return 3**a * 2**(d-a) - 2**d


def outside(w, n, i):
    return F(n*3**w[:i].count("1"), 2**i)


def entries(w, n, i, d):
    lo = outside(w, n, i)
    hi = lo*F(2**len(w), 3**w.count("1"))
    p, r = history(w[i-d:i])
    first = ceil(lo)
    return range(first+(r-first) % p, floor(hi)+1, p)


def example():
    w, n = construct(), 703
    assert (len(w), w.count("1")) == (2024, 1277)
    assert height_ok(w, n) and bits(n, (1277**2-1).bit_length()) == w[:21]
    cuts = [53, 59, 65, 71, 77]
    blocks = [w[i-6:i] for i in cuts]
    assert blocks == ['111111', '100110', '110111', '011101', '111111']
    domains = [entries(w, n, i, 6) for i in cuts]
    assert [(history(v), upper(v)) for v in blocks[1:]] == [
        ((27, 13), 152), ((243, 107), 422),
        ((81, 20), 260), ((729, 728), 665)]
    assert (domains[0].start, domains[0].stop-1, domains[0].step) == (
        2075222429, 2079378137, 729)

    def solve(i, j):
        pp = dd = 1
        allowance = 0
        for v in blocks[i+1:j+1]:
            p, _ = history(v)
            allowance = p*allowance+dd*upper(v)
            pp *= p
            dd *= 64
        best = None
        valid = strict = 0
        for x in domains[i]:
            path = [x]
            local = True
            for r in range(i+1, j+1):
                v = blocks[r]
                y = jump(path[-1], v)
                local &= (y in domains[r] and
                          64*y-history(v)[0]*path[-1] <= upper(v))
                path.append(y)
            score = dd*path[-1]-pp*x
            if best is None or score < best[0]:
                best = (score, path)
            valid += score <= allowance
            strict += local
        print(cuts[i], cuts[j], "loose, local", valid, strict,
              "min, allowance", best[0], allowance, best[1])
        return valid, strict, best, allowance

    assert solve(0, 3)[:2] == (2, 1)
    assert solve(1, 4)[:2] == (15, 2)
    valid, strict, best, allowance = solve(0, 4)
    assert (valid, strict, best[0], allowance) == (0, 0, 7253911574, 4726510856)
    assert best[1] == [2078352026, 876804763, 3329118089, 4213415090, 47993431418]
    assert all(x in dom for x, dom in zip(best[1], domains))


def checks():
    tested = 0
    signs = set()
    for L in range(2, 9):
        for v in map(''.join, product('01', repeat=L)):
            p, c = affine(v)
            r = (-c*pow(p, -1, 1 << L)) % (1 << L)
            assert bits(r, L) == v
            for j in range(1, L):
                for x in (1, 7, 29):
                    y = x
                    off = F(0)
                    rho = F(1)
                    for part in (v[:j], v[j:]):
                        P, C = affine(part)
                        D = 1 << len(part)
                        z = jump(y, part)
                        assert 0 <= D*z-P*y < D*P
                        assert C <= upper(part)
                        assert (D*z-C) % P == 0
                        err = (D*z-C)//P-y
                        signs.add((err > 0)-(err < 0))
                        off += err/rho
                        rho *= F(P, D)
                        y = z
                    assert y/rho-x == off + F(c, p)
                    # Denominator is odd, so reduction modulo 2**L is defined.
                    delta = off.numerator * pow(off.denominator, -1, 1 << L)
                    assert (x+delta-r) % (1 << L) == 0
                    tested += 1
    assert signs == {-1, 0, 1}
    print("signed errors and joint congruence", tested)


def partial():
    """Encode and recover partial ternary histories at real-valued cuts."""
    count = 0
    for L in range(2, 8):
        for word in map(''.join, product('01', repeat=L)):
            rho = [F(1)]
            for bit in word:
                rho.append(rho[-1]*F(3**int(bit), 2))
            amp = max(max(rho), 1/min(rho))
            for j in range(1, L):
                for t1, t2 in product(range(j+1), range(L-j+1)):
                    x = F(22, 3)
                    back, code = floor(x), []
                    for part, t in ((word[:j], t1), (word[j:], t2)):
                        P, _ = affine(part)
                        A = F(P, 2**len(part))
                        target = A*x
                        prefix, tail = part[:len(part)-t], part[len(part)-t:]
                        p, c = affine(tail)
                        if t:
                            _, r = history(tail)
                            x = ceil(target)+(r-ceil(target)) % p
                        else:
                            x = target+F(1, 5)
                        q = floor(x)-floor(A*back)
                        assert 0 <= q <= 1+amp**2+x-target
                        assert F(c, p) <= t*amp**2/3
                        back = floor(A*back)+q
                        rec = (2**t*back) % p + p*(c//p)
                        decoded = bits((-rec*pow(p, -1, 2**t)) % (2**t), t)
                        code.append(prefix+decoded)
                    assert ''.join(code) == word
                    count += 1
    print("real-cut partial histories", count)


if __name__ == "__main__":
    checks()
    partial()
    example()
