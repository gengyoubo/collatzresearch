"""Exact certificates for the block model in g22_common_height.md §§3–7.
Run python verify_g22_blocks.py. No floating-point pruning is used.
"""
import sys
sys.dont_write_bytecode = True

from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

from verify_g22 import exclusion, rem, rotate, strip


# Prescribed ends around the low point. Each straddles the cyclic seam.
ENDS = {
    14187: (
        "211222222222222222112112222222122222221212222212222222212122"
        "222122212212212222222222212122212212222222211222222212221222"
        "222121222221222212222122212222222122221212222122222122122222"
        "222121222222221212222112222222222112222222212221221221222222"
        "222212222122222212212222212221222211222222121222221121111112"
        "212211121111121221111111211211221121111122111112211111212111"
        "211122111122112111211112211121111211211211112112211211121211"
        "111111121221221111112211111221111112121212221111111111212121"
        "111121211211121221111112121121111121121211111212112111221121"
        "111212112111122121111212121111111111221212111112112"
    ),
    21397: (
        "122221222221122222222222222211211222222212222222121222221222"
        "222221212222212221221221222222222221212221221222222221122222"
        "221222122222212122222122221222212221222222212222121222212222"
        "212212222222212122222222121222211222222222211222222221222122"
        "122122222222221222212222221221222221222122221122222212122222"
        "112122111122211111112212111111111222111121111121122112111112"
        "121112112111111212121112121121121111221111212111211112211112"
        "221111121111122111121111221112121211112111112112122111211121"
        "111221121112112111121112122111211111211211121112121112121112"
        "121121211111212111122121111112211211211111221211111121112211"
    ),
}


def block_word(s, r):
    rng = Random(1)
    B, tail = divmod(r, 10)
    A = B//2
    b = s-r-3*A-8*(B-A)
    assert 0 <= b <= B-A
    weights = [3]*A + [9]*b + [8]*(B-A-b)
    gaps = []
    for weight in weights:
        block = [2]*weight + [1]*(10-weight)
        rng.shuffle(block)
        gaps.extend(block)
    gaps.extend([1]*tail)
    ends = list(map(int, ENDS[s]))
    gaps[:300] = ends[-300:]
    gaps[-(len(ends)-300):] = ends[:-300]
    assert len(gaps) == r and sum(gaps) == s and gcd(s, r) == 1
    assert all(gaps[i*10:i*10+10].count(2) == a for i, a in enumerate(weights))
    assert gaps[10*B:] == [1]*tail
    return gaps


def log_bounds(n):
    """Bound ln n by the atanh series, including the geometric tail."""
    t = Fraction(n-1, n+1)
    m = 32
    lo = 2*sum(t**(2*k+1)/(2*k+1) for k in range(m))
    return lo, lo + 2*t**(2*m+1)/((2*m+1)*(1-t*t))


def exact_pairs(g, w):
    """Minimize over (5) using a proved uniform bound on the exponents (6)."""
    r, s = len(g), len(w)
    D = 2**s-3**r
    assert D > 0 and gcd(s, r) == 1
    x = []
    c = rem(w)
    for a in g:
        x.append(c)
        c, residue = divmod(3*c+D, 2**a)
        assert residue == 0
    assert c == x[0] and all(v % 2 == 1 for v in x)
    twice = bytes(g+g)
    m = 1
    while len({twice[i:i+m] for i in range(r)}) != r:
        m += 1
        assert m <= r
    # Every pair of distinct ends has common past < m. Thus v3 <= m.
    y = sorted(2*x[j] for j in range(r) if g[j-1] == 2)
    best = strip(abs(x[0]-y[0]))[0]
    scanned = 0
    for i, xi in enumerate(x):
        # Outside this closed interval the stripped difference exceeds best.
        radius = best*3**m if g[i-1] == 1 else best
        left, right = bisect_left(y, xi-radius), bisect_right(y, xi+radius)
        for j in range(left, right):
            d, a, b = strip(abs(xi-y[j]))
            assert a == 0 and b <= m
            best = min(best, d)
        scanned += right-left
    return best, D, m, scanned


def self_test():
    total = 0
    for r in range(2, 10):
        for g in product((1, 2), repeat=r):
            s = sum(g)
            if 2**s <= 3**r or gcd(s, r) > 1:
                continue
            w = ''.join('1'+'0'*(a-1) for a in g)
            c = [rem(rotate(w, i)) for i in range(s)]
            assert exact_pairs(g, w)[0] == min(
                strip(abs(x-y))[0] for i, x in enumerate(c) for y in c[:i])
            total += 1
    print("Direct all-pairs cross-checks:", total)


def verify(s, r, threshold, ratio_floor):
    g = block_word(s, r)
    w = ''.join('1'+'0'*(a-1) for a in g)
    l2, u2 = log_bounds(2)
    l3, u3 = log_bounds(3)
    lower = r*(s-r*u3/l2)
    upper = r*(s-r*l3/u2)
    assert lower > threshold and upper-lower < Fraction(1, 10**10)
    E, D, m, scanned = exact_pairs(g, w)
    assert E*1000000 >= ratio_floor*D and E > D
    k, lo, hi, f, h, t, mod, first = exclusion(w)
    assert first-mod < lo <= hi < first
    print(f"S={s} R={r} R*delta={float(lower):.9f} E/D={E/D:.9f} "
          f"m={m} checked={scanned}/{r*(s-r)} anchor={k} "
          f"[{lo},{hi}] (f,h)=({f},{h}) {t} mod {mod}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all certificates are checked")
    self_test()
    verify(14187, 8951, 5, 7997611)
    verify(21397, 13500, 84, 1050662)
