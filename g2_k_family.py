"""Exact checks for G2-K.md. Run with python -B g2_k_family.py."""

from itertools import combinations
from math import gcd, prod


def numerator(word):
    """Translation term of a parity word in forward time."""
    c = 0
    for j, bit in enumerate(word):
        if bit == "1":
            c = 3 * c + (1 << j)
    return c


def state_block(flags, tail):
    state, parts = 1, []
    for bit in flags:
        parts.append(("1001", "0011", "0101", "1010")[state + 2 * bit])
        state *= bit
    return "".join(parts) + ("100", "001")[state] + tail


def separate_block(flags, tail):
    return "".join(("10", "01")[bit] for bit in flags) + tail


def poly_gcd_degree_mod(word, prime=1009):
    """Independent check via polynomial Euclidean division over F_prime."""
    S, R = len(word), word.count("1")
    f = [(-pow(3, R, prime)) % prime] + [0] * (S - 1) + [1]
    g, j = [0] * S, R
    for i, bit in enumerate(word):
        if bit == "1":
            j -= 1
            g[i] = pow(3, j, prime)
    while g and not g[-1]:
        g.pop()
    while g:
        inv = pow(g[-1], -1, prime)
        while len(f) >= len(g):
            offset, t = len(f) - len(g), (f[-1] * inv) % prime
            for i, v in enumerate(g):
                f[offset + i] = (f[offset + i] - t * v) % prime
            while f and not f[-1]:
                f.pop()
        f, g = g, f
    return len(f) - 1


def check(periods, L, r, *, separate=False, tail=None, critical=False):
    d, N = len(periods), prod(periods)
    S, R = N * L, N * r
    assert d >= 2 and min(periods) >= 2
    assert all(gcd(p, q) == 1 for p, q in combinations(periods, 2))
    assert gcd(L, r) == 1 and L < 2 * r
    a, b = 1 << L, 3**r
    assert a > b
    if separate:
        block, ones, zeros = separate_block, r - d, L - r - d
        u = [4**i * 3**(r - i - 1) for i in range(d)]
    else:
        block, ones, zeros = state_block, r - 2*d - 1, L - r - 2*d - 2
        u = [16**i * 9**(d - i) * 3**ones for i in range(d)]
    assert ones >= 0 and zeros >= 0
    if tail is None:
        tail = "0" * zeros + "1" * ones
    assert tail.count("0") == zeros and tail.count("1") == ones
    C = numerator(block([0] * d, tail))
    blocks = []
    for j in range(N):
        flags = [int(j % p == 0) for p in periods]
        part = block(flags, tail)
        assert len(part) == L and part.count("1") == r
        assert numerator(part) == C + sum(x*y for x, y in zip(flags, u))
        if not separate:
            assert (part[4*d + 2] == "1") == (j == 0)
        blocks.append(part)
    w = "".join(blocks)
    assert (w + w).find(w, 1) == S
    c, D = numerator(w), (1 << S) - 3**R
    G = gcd(c, D)
    q = D // G
    assert c >= 3 * D and 5 * G <= D
    delta = a - b
    B = [(a**p - b**p) // delta for p in periods]
    assert all(gcd(x, y) == 1 for x, y in combinations(B, 2))
    P = prod(B)
    M = delta * P
    T = C * P + sum(
        ui * b**(p - 1) * (P // Bi) for ui, p, Bi in zip(u, periods, B)
    )
    J = D // M
    assert J * M == D and J * T == c and gcd(T, P) == 1
    reduced = gcd(delta, C * N + sum(ui * (N // p) for ui, p in zip(u, periods)))
    assert G == J * reduced and G <= J * delta
    assert reduced**3 < M and G**2 < J * D
    assert q % P == 0 and M % q == 0
    assert 1 < a**(sum(periods) - d) <= P <= q <= M < a**sum(periods)
    assert G * a**sum(periods) > a**(N - 1)
    if critical:
        assert S == (3**R).bit_length()  # ceil(R log_2 3), exactly
    kind = "separate" if separate else "state"
    print(f"{kind:9} {str(periods):15} {L:4} {r:4} {S:7} {R:7} "
          f"{G.bit_length()-1:7} {q.bit_length()-1:6} {reduced:6}")
    return w, D, G, J, M


def check_pair():
    x = check((5, 6), 65, 41, tail="1"*35 + "01" + "0"*17, critical=True)
    y = check((5, 6), 65, 41, tail="1"*39 + "0"*22, separate=True, critical=True)
    w, D, G, J, M = x
    assert x[1:] == y[1:] and G == J and J > M**2
    assert min(numerator(w), numerator(y[0])) >= 3 * D
    degrees = (poly_gcd_degree_mod(w), poly_gcd_degree_mod(y[0]))
    assert degrees == (0, 65 * (30 - 1 - 4 - 5))
    assert (D.bit_length(), J.bit_length(), M.bit_length()) == (1949, 1300, 649)
    assert J > (M << 651)
    print("degrees mod 1009:", degrees, "floor(log2(J/M)):", (J//M).bit_length()-1)


def check_small(limit=14):
    total, sharp, eligible = 0, 0, 0
    for S in range(1, limit + 1):
        for z in range(1, 1 << S):
            w = format(z, f"0{S}b")
            R = w.count("1")
            D = (1 << S) - 3**R
            if D <= 0:
                continue
            c = numerator(w)
            G = gcd(c, D)
            assert (5 * G <= D) == (c % D != 0)
            # Width model at epsilon=3/8, checked without real arithmetic.
            W = w.rindex("1") - w.index("1")
            assert G**8 <= (1 << (8 * W)) * D**3
            if c >= 3 * D:
                eligible += 1
                assert 5 * G <= D
                sharp += (5 * G == D)
            total += 1
    print("small words:", total, "c>=3D:", eligible, "sharp:", sharp)


if __name__ == "__main__":
    print("case      periods            L    r       S       R    lg G   lg q    G/J")
    check_pair()
    for d, (L, r) in enumerate(((27, 17), (65, 41), (401, 253)), start=2):
        periods = (2, 3, 5, 7)[:d]
        check(periods, L, r, critical=True)
        check(periods, 4*d + 9, 2*d + 5)
    check((10, 11), 317, 200, critical=True)
    _, D, G, _, _ = check((25, 26), 19, 10)
    # The same R=6500, two different lengths. Even the crude block bound works.
    short_D = (1 << (3**6500).bit_length()) - 3**6500
    assert (3**6500).bit_length() == 10303 and G**2 > D * short_D * 3**38
    check_small()
