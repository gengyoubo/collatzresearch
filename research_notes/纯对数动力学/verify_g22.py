"""Exact G2.2 checks and independent one-dimensional interval exclusions.
Run python verify_g22.py. Only the display of R*delta and E/D uses decimals.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, log2

WORDS = (
    "101101011101001010101101001101011111011111101011011001",
    "1111010110110011011101010010101100100101001101011111011111110110101011110",
    "01010000100110100000101001101011110111110101011111111011111110001101111111111010111111100100",
    "001111111011011110101101111000111110010111010110100101001110110100011000001101001110101101111101111011011111110",
    "1111111010001100101010101100100010110111110000110000011010100101011110111110101110110111111101101110011111110111101111010001111011101001010100111011111111010",
    "11101011111110110111101111111111100100111110011010111101110111011111010101001110100011100111111001111101101110111010010101101110011100111000000101000101011000101001011000111011",
    "110000100100111000100101000100110111101011111011111111011011111110110011101111111011111100111110101000101110011111111011010010010001111010111000011111100111111010110110101111100001001100111011101",
    "1010100100110001111011101010010110101111100111011010111110111010101011000110000101111101010101110110100011010010011100000111110110101111111011111111110101111110101101111101011011101101011011101111011101100110001110",
    "111111011111011100001000101011111001010101111010100110000110010010100010110110010000110111101011111011111101010111101110111111110101101101110111010011011111111111111010101111110011111011110010100101111001001011010011100010110110001111100101111010011110011011011101101111011000011",
)


def rotate(w, i):
    return w[i:] + w[:i]


def rem(w):
    c = 0
    for k, bit in enumerate(w):
        if bit == '1':
            c = 3*c + (1 << k)
    return c


def strip(d):
    assert d > 0
    a = b = 0
    while d % 2 == 0:
        a += 1
        d //= 2
    while d % 3 == 0:
        b += 1
        d //= 3
    return d, a, b


def interval(w):
    """Return the anchor, integer interval, and rotated word using gaps only."""
    s, r = len(w), w.count('1')
    pos = [i for i, bit in enumerate(w) if bit == '1']
    z = [j*s - r*i for j, i in enumerate(pos)]  # R times profile, up to shift
    k = min(range(r), key=z.__getitem__)
    v = rotate(w, pos[k])
    pos2 = [i for i, bit in enumerate(v) if bit == '1']
    levels = [j*s//r - i for j, i in enumerate(pos2)]
    assert min(levels) == 0
    u = sum(Fraction(1, 1 << level) for level in levels)
    D = 2**s - 3**r
    lo = -((-u*3**r)//(6*D))
    hi = (u*2**s)//(3*D)
    return pos[k], lo, hi, v


def window(v, f, h):
    """First f binary steps and h past odd gaps. No full-cycle numerator."""
    m, n = 2**f, 3**h
    forward = (-rem(v[:f])*pow(3, -v[:f].count('1'), m)) % m
    past = [i for i, bit in enumerate(v) if bit == '1']
    suffix = v[past[-h]:] if h else ''
    backward = rem(suffix)*pow(2, -len(suffix), n) % n
    t = forward + m*((backward-forward)*pow(m, -1, n) % n)
    return t, m*n


def exclusion(w):
    anchor, lo, hi, v = interval(w)
    for cost in range(1, len(w)+1):
        for h in range(min(cost, v.count('1'))+1):
            f = cost-h
            t, modulus = window(v, f, h)
            first = lo + (t-lo) % modulus
            if first > hi:
                return anchor, lo, hi, f, h, t, modulus, first
    raise AssertionError("No short exclusion")


def check(w):
    s, r = len(w), w.count('1')
    assert set(w) == {'0', '1'}
    D = 2**s - 3**r
    assert D > 0 and (1 << (s*r)) > 8*3**(r*r)
    assert all(rotate(w, i) != w for i in range(1, s))
    c = [rem(rotate(w, i)) for i in range(s)]
    for i, bit in enumerate(w):
        assert 2*c[(i+1) % s] == (3*c[i]+D if bit == '1' else c[i])
    E, i, j, a, b = min((d, i, j, a, b) for i, j in combinations(range(s), 2)
                        for d, a, b in [strip(abs(c[i]-c[j]))])
    assert E >= D and c[0] % D != 0
    k, lo, hi, f, h, t, mod, first = exclusion(w)
    assert lo*D <= c[k] + D - 1 and c[k] < (hi+1)*D
    assert (c[k]-t*D) % mod == 0 and first-mod < lo <= hi < first
    if s == 54:
        assert (D, E, i, j, a, b) == (1337216809815415, 1347392034448445, 26, 32, 2, 1)
    if s == 157:
        assert (1 << (s*r-8)) > 3**(r*r)
    print(f"{s:3} {r:3} {r*(s-r*log2(3)):.8f} {E/D:.8f} "
          f"pair=({i},{j},{a},{b}) gcd={gcd(c[0],D)} "
          f"anchor={k} [{lo},{hi}] (f,h)=({f},{h}) "
          f"{t} mod {mod}, neighbors={first-mod},{first}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all certificates are checked")
    for word in WORDS:
        check(word)
