"""Exact checks of the finite identities in G7-three-cuts.md (Python 3.10+)."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod

from g7_resultant import affine, triangle


def rem(w):
    c = 0
    for j, bit in enumerate(w):
        if bit == "1":
            c = 3*c + (1 << j)
    return c


def denom(w):
    return 2**len(w) - 3**w.count("1")


def primitive(w):
    return w not in (w+w)[1:-1]


def mod25_check(limit=17):
    normal = extra = 0
    for S in range(5, limit+1):
        for R in range(3, S):
            A = 3**R
            D = 2**S - A
            if D <= 0:
                continue
            for tail in combinations(range(2, S), R-2):
                gaps = tuple(b-a for a, b in zip((0,1)+tail, (1,)+tail+(S,)))
                x = affine(gaps)
                y = affine(gaps[1:]+gaps[:1])
                G, H = gcd(x,D), triangle(gaps)
                special = (D-10*A) % 25 == 0 and (x-15*A) % 25 == 0
                assert H == G*(5 if special else 1)
                assert (H < D) == (G < D)
                E1, E2 = A*(D+6*x)-9*x*x, A*(D+6*y)-9*y*y
                E3 = A*(25*D+90*x)-81*x*x
                assert E3 - 9*E1 - 4*E2 == 36*y*y
                raw = gcd(E1,E2,E3//gcd(5,x))
                while raw % 2 == 0:
                    raw //= 2
                while raw % 3 == 0:
                    raw //= 3
                assert raw == H
                extra += int(special)
                normal += int(not special)
    print(f"S <= {limit}: {normal} ordinary and {extra} exceptional triples")


def window_check(w, shift, windows):
    v = w[shift:] + w[:shift]
    assert primitive(w) and w != v and denom(w) > 0
    prev = f = 0
    for a, b in windows:
        assert prev <= a < b <= len(w) and w[prev:a] == v[prev:a]
        assert w[a:b].count("1") == v[a:b].count("1")
        f += (rem(w[a:b])-rem(v[a:b])) * 2**a * 3**w[b:].count("1")
        prev = b
    assert w[prev:] == v[prev:] and f == rem(w)-rem(v) != 0
    assert f % gcd(rem(w), denom(w)) == 0


def piece_check(pieces):
    blocks = [v*n for v, n in pieces]
    w = "".join(blocks)
    assert len(blocks[-1]) == max(map(len, blocks))
    assert denom(w) != 0
    centers = [Fraction(rem(v), denom(v)) for v, _ in pieces]
    M = prod(denom(v) for v, _ in pieces)
    r, s, f = w.count("1"), 0, 0
    for j, block in enumerate(blocks):
        coef = M * (centers[j-1] - centers[j])
        assert coef.denominator == 1
        f += int(coef)*2**s*3**r
        s += len(block)
        r -= block.count("1")
    assert f == M * (rem(w) - centers[-1]*denom(w))
    assert f % gcd(rem(w), denom(w)) == 0
    if primitive(w):
        assert f
    return f


def sparse_check():
    for n in range(1, 21):
        # Two balanced windows, equal but unbounded internal rearrangements.
        m = n*n+2
        a, b = "110"*n, "011"*n
        w = a + "11010"*m + b + "11010"*m
        half = len(w)//2
        window_check(w, half, [(0,len(a)), (half,half+len(b))])
    print("20 rotation/window identities")
    bases = ["0","1","10","01","101","110","001","0110"]
    tested = 0
    for pair in product(bases, repeat=3):
        for nn in ((1,2,3), (2,2,2), (3,5,7), (8,7,6)):
            pieces = sorted(zip(pair,nn), key=lambda p: len(p[0])*p[1])
            piece_check(pieces)
            tested += 1
    assert piece_check([("10",3),("10",4)]) == 0
    print(f"{tested} telescoping checks plus repeated-word edge case")
    for m in (4,12,36,100):
        a, b, c = "10"*m + "1", "0011"*m+"0", "10100"*m+"11"
        pieces = [(a,m+1),(b,m),(c,2*m+1)]
        w = "".join(v*j for v,j in pieces)
        assert primitive(w) and denom(w)>0
        f = piece_check(pieces)
        q = denom(w)//gcd(rem(w),denom(w))
        print(f"S={len(w)}, last length={len(c)*(2*m+1)}, "
              f"log2(q)>={q.bit_length()-1}, F bits={abs(f).bit_length()}")


if __name__ == "__main__":
    mod25_check()
    sparse_check()
