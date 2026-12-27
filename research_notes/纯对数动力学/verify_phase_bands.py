"""Finite checks using only local residue windows and integer intervals.
Run python verify_phase_bands.py. Indices refer to binary steps, starting at zero.
"""


def affine(w):
    a, c = 1, 0
    for i, ch in enumerate(w):
        if ch == '1':
            a *= 3
            c = 3*c+(1 << i)
    return a, c


def residue(w, i, f, h):
    """Local binary future and past ending at i, using h odd steps."""
    s = len(w)
    assert 0 <= f <= s and 0 <= h <= w.count('1')
    a, c = affine((w+w)[i:i+f])
    p, q = 1 << f, 3**h
    t = (-c*pow(a, -1, p)) % p
    j = i+s
    for _ in range(h):
        j = (w+w).rindex('1', 0, j)
    _, d = affine((w+w)[j:i+s])
    u = d*pow(2, -(i+s-j), q) % q
    return t + p*((u-t)*pow(p, -1, q) % q)


def bits(n, f):
    out = ''
    for _ in range(f):
        b = n % 2
        out += str(b)
        n = (3**b*n+b)//2
    return out


def height_ok(w, n):
    """Dyadic necessary interval from part IX, no full numerator."""
    s, r = len(w), w.count('1')
    z = [j*s//r-i for j, i in enumerate(k for k, b in enumerate(w) if b == '1')]
    assert min(z) == 0
    denom = 1 << max(z)
    U = sum(denom >> k for k in z)
    P, Q = 1 << s, 3**r
    v = 3*(P-Q)*n*denom
    return Q*U <= 2*v and v <= P*U


def bands(w, n, tighten=False):
    """The basic closed band, optionally intersected with the complementary arc."""
    s, r = len(w), w.count('1')
    p, a, b = 1, 1, 0
    for i, ch in enumerate(w):
        lo, hi = (a*n+p-1)//p, (a*n)//p+b
        if tighten and i:
            lo = max(lo, (a*n)//p+1)
            # Reverse arc includes at least one odd step unless a=3^R.
            hi = min(hi, ((1 << (s-i))*n - int(a < 3**r))//(3**r//a))
        yield lo, hi, p, a, b
        step = int(ch)
        p *= 2
        a *= 3**step
        b = (3**step*b+step+1)//2
    yield (a*n+p-1)//p, (a*n)//p+b, p, a, b


def first_miss(w, n, f, h, tighten=False):
    M = (1 << f)*3**h
    for i, (lo, hi, p, a, b) in enumerate(bands(w, n, tighten)):
        if i == len(w):
            assert lo <= n <= hi
            break
        t = residue(w, i, f, h)
        first = lo+(t-lo) % M
        if first > hi:
            return i, lo, hi, t, M, first-M, first, p, a, b
    return None


EXAMPLES = (
    ("111101011011111001011110111101110110010110010110001100", 47),
    ("111101011011111011001101011010011101111010101110100100", 47),
    ("111110101101111111011110010111111100010100011001010010", 31),
    ("111110101101110111101001110110111101101010010101010010", 31),
)


def check_examples():
    for w, n in EXAMPLES:
        s, r = len(w), w.count('1')
        assert (s, r) == (54, 34) and 8*3**(r*r) < 2**(s*r)
        assert w not in (w+w)[1:-1] and height_ok(w, n)
        assert all(s*w[:i].count('1') >= r*i for i in range(s+1))
        f0 = (r*r-1).bit_length()
        assert f0 == 11 and 0 < 2*n < r*r
        assert bits(n, f0) == w[:f0] and residue(w, 0, f0, 2) == n
        # Independent cross-check of local residues against the rational rotations.
        D = 2**s-3**r
        for i in range(s):
            for f, h in ((1, 1), (1, 2), (2, 2), (4, 3)):
                M = 2**f*3**h
                assert (affine(w[i:]+w[:i])[1] - D*residue(w, i, f, h)) % M == 0
        assert first_miss(w, n, 1, 1, True) is None
        assert affine(w)[1] != n*D  # validation only, not the exclusion test

    w, n = EXAMPLES[0]
    a = first_miss(w, n, 1, 2)
    assert a[:7] == (19, 143, 154, 13, 18, 139, 157)
    print("A: empty phase", a[:7])
    w, n = EXAMPLES[1]
    assert first_miss(w, n, 1, 2) is None
    b = first_miss(w, n, 1, 2, True)
    assert b[:7] == (32, 115, 123, 17, 18, 107, 125)
    print("B: empty with reverse bound", b[:7])
    w, n = EXAMPLES[2]
    assert first_miss(w, n, 1, 2, True) is None
    cuts = list(bands(w, n, True))
    lo = cuts[44][0]
    hi = cuts[49][1]
    x = lo + (residue(w, 44, 1, 2)-lo) % 18
    y = hi - (hi-residue(w, 49, 1, 2)) % 18
    assert (x, y) == (371, 103) and 9*x > 32*y
    print("C: all points pass, incompatible cuts 44 and 49", x, y)
    w, n = EXAMPLES[3]
    x = n
    for i, (lo, hi, p, a, _) in enumerate(bands(w, n, True)):
        assert lo <= x <= hi
        if i == len(w):
            break
        assert x % 6 == residue(w, i, 1, 1)
        b = int(w[i])
        assert x % 2 == b
        x = (3**b*x+b)//2 + 3*int(i == 33)
    assert x == n and first_miss(w, n, 4, 3, True)[0] == 31
    assert n*D-affine(w)[1] == 6*2**33*3**9
    print("D: monotone mod 6 survives with one error, mod 432 fails at 31")


def scan(s, r, h):
    """Overapproximate all ordered local hits with modulus 2*3^h.
    States contain the count of odd steps and the smallest reachable phase
    value for a particular word prefix and residue. Merging equal states is safe.
    On merging keep the largest radius to avoid false exclusions.
    No cutoff on the state space. No evaluation of the full word numerator.
    """
    P, Q = 1 << s, 3**r
    f = (r*r-1).bit_length()
    limit = min((r*r-1)//2, r*P//(3*(P-Q)))
    shift = 3**h
    visited = peak = starts = 0
    for n in range(1, limit+1, 2):
        if n % 3 == 0:
            continue
        prefix = bits(n, f)
        if any(s*prefix[:i].count('1') < r*i for i in range(1, f+1)):
            continue
        starts += 1
        states = {(0, n): 0}
        for i in range(s):
            visited += len(states)
            peak = max(peak, len(states))
            nxt = {}
            for a, x in states:
                b = x % 2
                if i < f and b != int(prefix[i]):
                    continue
                j = a+b
                if j > r or j*s < (i+1)*r:
                    continue
                B = (3**b*states[a, x]+b+1)//2
                t = (3**b*x+b)//2
                if i+1 == s:
                    if n >= t and (n-t) % shift == 0:
                        raise AssertionError(("relaxed survivor", s, r, n, a, x))
                    continue
                upper = (n << (s-i-1))//3**(r-j)
                upper = min(upper, (n*3**j >> (i+1))+B)
                # The two possible lifts modulo 2*shift. A lower lift is
                # sufficient because the normalized path only has to increase.
                for y in (t, t+shift):
                    if y <= upper:
                        nxt[j, y] = max(B, nxt.get((j, y), 0))
            states = nxt
            if not states:
                break
    return starts, visited, peak


def finite(bound=256):
    pairs = starts = visited = peak = 0
    for s in range(2, bound+1):
        for r in range(s//2+1, s):
            # Exact R*delta >= 3. It decreases here as a function of r.
            if 8*3**(r*r) > (1 << (s*r)):
                break
            assert 3**r < 2**s
            data = scan(s, r, min(9, r))
            pairs += 1
            starts += data[0]
            visited += data[1]
            peak = max(peak, data[2])
    print("S <=", bound, "pairs, starts, visited, peak", pairs, starts, visited, peak)
    if bound == 256:
        assert (pairs, starts, visited, peak) == (4229, 3799, 334912, 1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Please run without -O.")
    check_examples()
    finite(256)
