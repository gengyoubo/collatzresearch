"""Exact checks of the elementary bounds in G9-width.md.

No logarithmic forms or Subspace Theorem are used by this program.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def ceil_log(x):
    k = max(0, x.numerator.bit_length() - x.denominator.bit_length())
    return k + int((1 << k)*x.denominator < x.numerator)


def certificate(S, R, q):
    assert S > R >= 2 and q >= 0
    D = 2**S - 3**R
    assert D > 0
    gamma = F(S-R, R)
    # If (S-R)-W <= q, then x0+1 < X and r >= need.
    X = 1 + (q/gamma+3) * 2**S / (3*D)
    L = ceil_log(X)
    cap = L*sum(F(8, 5)**i for i in range(q+1))
    need = R-q/gamma
    # The comparison is rational. Decimals below are for reading only.
    assert cap < need
    print(f"S={S}, R={R}, eta={D/2**S:.9g}, q={q}, L={L}, "
          f"cap={float(cap):.4f} < need={float(need):.4f}, W < {S-R-q}")


def check_width(limit=15):
    count = 0
    for S in range(3, limit+1):
        for R in range(2, S):
            D = 2**S-3**R
            if D <= 0:
                continue
            for starts in combinations(range(S), R):
                m = [R*s-S*i for i, s in enumerate(starts)]
                hi, lo = m.index(max(m)), m.index(min(m))
                r = (lo-hi) % R
                z = (starts[lo]-starts[hi]) % S-r
                deficit = R*(S-R)-(max(m)-min(m))
                assert z >= 0 and deficit == (S-R)*(R-r)+R*z
                rot = sorted((s-starts[hi]) % S for s in starts)
                c = sum(2**s * 3**(R-1-j) for j, s in enumerate(rot))
                # x0 < (3 + deficit/(S-R))/(3*eta).
                assert 3*c*(S-R) < (3*(S-R)+deficit)*2**S
                count += 1
    print(f"integer comparisons of rotated numerator and span: {count} words")


def check_arcs():
    count = 0
    for x in range(1, 4097):
        n, r, z = x, 0, 0
        L = ceil_log(F(x+1))
        term = total = F(1)
        for _ in range(32):
            if n % 2:
                n = (3*n+1)//2
                r += 1
            else:
                n //= 2
                z += 1
                term *= F(8, 5)
                total += term
            assert r <= L*total
            count += 1
    print(f"finite integer arc bounds: {count}")


def check_centered_formula():
    """Verify (7) over exact rationals, independently of the subspace argument."""
    rnd = Random(190537)
    for _ in range(2000):
        blocks = []
        for _ in range(rnd.randrange(1, 8)):
            word = [rnd.randrange(2) for _ in range(rnd.randrange(1, 7))]
            copies = rnd.randrange(1, 9)
            c = 0
            for i, bit in enumerate(word):
                c = 3**bit*c+bit*2**i
            xi = F(c, 2**len(word)-3**sum(word))
            blocks.append((word*copies, xi))
        x = rnd.randrange(1, 10**6)
        y = F(x)
        N = sum(len(w) for w, _ in blocks)
        R = sum(sum(w) for w, _ in blocks)
        center = blocks[-1][1]
        rhs = 3**R * (x-center)
        pre = 0
        for w, xi in blocks:
            for bit in w:
                y = (3**bit*y+bit)/2
            rhs += (xi-center)*2**pre * (2**len(w)-3**sum(w))*3**(R-sum(w))
            R -= sum(w)
            pre += len(w)
        assert rhs == 2**N * (y-center)
    print("centered affine identities: 2000")


if __name__ == "__main__":
    for params in [(485,306,4), (24727,15601,12), (125743,79335,15), (301994,190537,16)]:
        certificate(*params)
    check_width()
    check_arcs()
    check_centered_formula()
