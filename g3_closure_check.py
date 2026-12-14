"""Exact checks of the local construction in G3.2-closure.md. No factoring of large marks."""
from math import gcd, log2


def valuation(n, p):
    assert n > 0
    value = 0
    while n % p == 0:
        value += 1
        n //= p
    return value


def verify(m, k, precision=2):
    word = "1" * k + "10000" * m
    S, R = len(word), word.count("1")
    h = 1 + valuation(m // 4, 5)
    assert m % 4 == 0 and k % (4 * 5 ** (h + precision - 2)) == 0
    D = 2**S - 3**R
    assert 0 < D and 2**S < 2*3**R and valuation(D, 5) == h
    # u is the compositional translation of the unmarked word.
    u = 0
    for i, b in enumerate(word):
        if b == "1":
            u = 3*u + 2**i
    assert valuation(u, 5) == h
    Q = D // gcd(D, u)
    assert Q > 1
    P = 5**precision
    assert (29*u - D) % (5**h * P) == 0
    B = 12**S
    x0 = (u * pow(D, -1, B)) % B
    assert D*x0 >= B and (D*x0-u) % B == 0
    # Add a congruence at 5 without trying to divide D modulo 5.
    x0 += B * ((pow(29, -1, P) - x0) * pow(B, -1, P) % P)
    step = B * P
    x = x0 + step
    n = x
    num = u
    e3 = high5 = 0
    for bit in word:
        b = int(bit)
        assert n % 2 == b and (D*n-num) % (5**h * P) == 0
        z = n+1-b
        f = num+(1-b)*D
        assert z % 25 and valuation(f, 5) == h + valuation(z, 5)
        high5 += int(z % 5 == 0)
        e3 += max(valuation(z, 3)-1, 0)
        num = (3**b*num + b*D) // 2
        n = (3**b*n+b) // 2
    assert num == u and n != x and (x-n) % (6**S*P) == 0
    assert 2**S*(x-n) == D*x-u
    assert e3 == R and high5 == m
    print(f"S={S}, R={R}, gap={S-R*log2(3):.8f}, v5(D)={h}, "
          f"v5(mark)=1 at {high5} positions, v5(mark)>=2 nowhere, "
          f"E3/log(3)={e3}, rational denominator bits={Q.bit_length()}")


def check_lifts(max_length=12):
    """Compare the two cut tests with exact valuations, also for rational orbits."""
    trials = ramified = first = second = blocks = block_hits = 0
    for S in range(2, max_length+1):
        for word in range(1, 1 << S):
            R = word.bit_count()
            D = 2**S - 3**R
            if D <= 0:
                continue
            bits = f"{word:0{S}b}"
            terms = []
            r = R
            for j, bit in enumerate(bits):
                if bit == "1":
                    r -= 1
                    terms.append((1, j, r))
            if bits[0] == "0":
                terms.extend([(1, S, 0), (-1, 0, R)])
            F = sum(c * 2**i * 3**j for c, i, j in terms)
            for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
                d = valuation(D, p)
                ell, P = (p-1)*p**d, p**(d+1)
                # Only the quotient modulo p is needed.
                q2, q3 = ((pow(a, ell, P*p)-1)//P for a in (2, 3))
                U = V = 0
                for c, i, j in terms:
                    I, s = divmod(i, ell)
                    J, t = divmod(j, ell)
                    term = c * 2**s * 3**t
                    U += term
                    V += term * (I*q2 + J*q3)
                hit = U % P == 0 and (U//P+V) % p == 0
                assert (F-U-P*V) % (p*P) == 0
                assert hit == (F % (P*p) == 0)
                trials += 1
                ramified += int(d > 0)
                first += int(U % P == 0)
                second += int(hit)
                if d or bits[0] != "1" or bits[-1] != "0":
                    continue
                order = next(i for i in range(1, p) if (3**i-2**i) % p == 0)
                lengths = [len(s) for s in bits.split("0")]
                if any(a % order for a in lengths):
                    continue
                W = sum(2**j*(a//order) for j, a in enumerate(lengths))
                e = valuation(3**order - 2**order, p)
                assert F % p**e == 0
                assert (W % p == 0) == (F % p**(e+1) == 0)
                blocks += 1
                block_hits += int(W % p == 0)
    print(f"two-layer tests={trials}, p|D={ramified}, first={first}, second={second}; "
          f"block tests={blocks}, lifts={block_hits}")


if __name__ == "__main__":
    check_lifts()
    check_lifts_for_example = 3**8*5 + 2**6*(3**8-2**8)
    assert valuation(check_lifts_for_example, 5) == 2
    verify(24, 140)
    verify(120, 700)
