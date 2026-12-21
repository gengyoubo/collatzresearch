"""Integer tests of G2-Levin.md.  No CAS needed.  Run python -B g2_levin.py."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, lcm
from g2_k_family import numerator

# First and second controls use the same words for a reset. Their output states differ.
RESET = ("1100", "0101")
KEEP = ("0101", "1010")
P22 = ("1111111111101000000011", "0111111111100011101000")
P23 = ("11111111111101000000011", "01111111111100011101000")
P2 = ("01", "10")


def prefixes(w, by_ones):
    result = [Fraction(0)]
    for j, bit in enumerate(w, 1):
        if not by_ones or bit == "1":
            result.append(Fraction(numerator(w[:j]), 3**w[:j].count("1")))
    return result


def local_checks():
    for pair in (KEEP, P22, P23, P2):
        x, y = pair
        L, r = len(x), x.count("1")
        assert len(y) == L and y.count("1") == r
        assert numerator(y) - numerator(x) == 3**r - 2**L
        for mode in (False, True):
            assert all(1 + a != b for a, b in zip(prefixes(x, mode), prefixes(y, mode)))
    for s in (0, 1):
        for v in (0, 1):
            for reset in (0, 1):
                z = s if v else reset
                d = 14 if v else 5 + 16*reset
                assert numerator((KEEP if v else RESET)[s]) == d + 9*s - 16*z
    # Exact entropy and exponent estimates in the proof.
    assert 8**1000 < 2**952 * 5**630 * 3**370
    assert 3**63 < 2**100
    assert 1 - Fraction(409, 101*103) > Fraction(960, 1000)


def layout(L, r):
    # 6*x + 7*y = 2*r-L
    x = (L - 2*r) % 7
    y = (2*r-L-6*x)//7
    z = r - 4 - 14*x - 15*y
    assert min(x, y, z) >= 0
    return [P22]*x + [P23]*y + [P2]*z


def large_parameters():
    # Check the parameter certificate. No construction of a 257-million-bit word.
    m, n, L, r = 101, 103, 24727, 15601
    g, a, b = m*n, 1 << L, 3**r
    extra = layout(L, r)
    assert extra == [P23]*925 + [P2]*1722
    assert L == 8 + 23*925 + 2*1722 and r == 4 + 15*925 + 1722
    assert gcd(L, r) == 1 and 100*r > 63*L
    # (a/b)^g < (1 + 1/(2g))^g < 2
    assert 0 < 2*g*(a-b) < b
    assert (2*g+1)**g < 2*(2*g)**g
    cost = Fraction(957, 1000)*g*L
    k0 = (g-1-m-n)*L - cost
    k1 = (g-1-2*m-2*n)*L - cost
    assert k0 > 5992069 and k1 > 947761
    print("parameter certificate only:", g*L, g*r, "log2 K >", k0, "all cuts >", k1)


def build(m, n, L, r):
    g = m*n
    extra = layout(L, r)
    def state(i):
        return int((i-1) % n != 0 or (i-1) % m == 0)
    blocks, base = [], []
    for i in range(g):
        u, v, t = int(i % m == 0), int(i % n == 0), state(i)
        h = u*t
        assert state(i+1) == (h if v else 1)
        w = (KEEP if u else RESET)[t] + (KEEP if v else RESET)[h]
        w += "".join(pair[state(i+1)] for pair in extra)
        assert len(w) == L and w.count("1") == r
        blocks.append(w)
        a, b = 1 << L, 3**r
        base.append(numerator(w) - b*t + a*state(i+1)
                    - 9*3**(r-2)*u + 7*16*3**(r-4)*v)
    assert len(set(base)) == 1
    return blocks


def primitive_component(seq, m, n):
    # For distinct prime m,n, spectra missing order mn are sums of one sequence
    # of period m and one of period n. Check mixed differences on the CRT grid.
    g = m*n
    e = n*pow(n, -1, m)
    f = m*pow(m, -1, n)
    return any(seq[i]+seq[0] != seq[i*e % g]+seq[i*f % g] for i in range(g))


def check_family(m, n, L, r, critical=False):
    assert m != n and all(p > 2 and all(p % j for j in range(2, p)) for p in (m, n))
    assert gcd(L, r) == 1
    g, a, b = m*n, 1 << L, 3**r
    blocks = build(m, n, L, r)
    w = "".join(blocks)
    S, R = len(w), g*r
    D, c = (1 << S) - 3**R, numerator(w)
    assert D > 0 and (w+w).find(w, 1) == S
    if critical:
        assert S == (3**R).bit_length()
    J = D*(a-b)//((a**m-b**m)*(a**n-b**n))
    G = gcd(c, D)
    # At the original cut check that h = 1, and the corrected h = Phi_mn.
    pol = cyclotomics(g)
    raw = [numerator(part) for part in blocks]
    t = [int((i-1) % n != 0 or (i-1) % m == 0) for i in range(g)]
    corrected = [raw[i] - b*t[i] + a*t[(i+1) % g] for i in range(g)]
    assert all(div_exact(raw, pol[d]) is None for d in (1, m, n, g))
    assert [d for d in (1, m, n, g) if div_exact(corrected, pol[d]) is not None] == [g]
    assert J*((a**m-b**m)*(a**n-b**n)) == D*(a-b)
    assert G % J == 0 and (D//G) % ((a**m-b**m)//(a-b)) == 0

    # Rebuild the rotated polynomial at every bit cut and every odd-rank cut.
    # The same constant coefficient scaling on all blocks does not affect gcd.
    for by_ones in (False, True):
        heads = [prefixes(part, by_ones) for part in blocks]
        for k in range(r if by_ones else L):
            coeff = [row[-1] - row[k] + Fraction(a, b)*heads[(i+1) % g][k]
                     for i, row in enumerate(heads)]
            assert primitive_component(coeff, m, n)
    print(f"S={S}, R={R}, g={g}, lg J={J.bit_length()-1}, lg G={G.bit_length()-1}, "
          f"cuts={L+r}, critical={critical}")


def div_exact(f, h):
    f = f[:]
    out = [0]*(len(f)-len(h)+1)
    for i in reversed(range(len(out))):
        out[i] = f[i+len(h)-1]
        for j, x in enumerate(h):
            f[i+j] -= out[i]*x
    return None if any(f) else out


def mul(f, h):
    z = [0]*(len(f)+len(h)-1)
    for j, v in enumerate(f):
        for k, u in enumerate(h):
            z[j+k] += v*u
    return z


def cyclotomics(limit):
    pol = {}
    for n in range(1, limit+1):
        h = [-1] + [0]*(n-1) + [1]
        for j in range(1, n):
            if n % j == 0:
                h = div_exact(h, pol[j])
        pol[n] = h
    return pol


def check_types(limit=15):
    pol = cyclotomics(limit)
    classes, counts = Counter(), [0, 0]
    for S in range(2, limit+1):
        for R in range(1, S):
            g = gcd(S, R)
            if g == 1 or 3**R >= 1 << S:
                continue
            L, r = S//g, R//g
            for idx in combinations(range(S), R):
                w = "".join("1" if k in idx else "0" for k in range(S))
                if (w+w).find(w, 1) != S:
                    continue
                for mode in ("time", "odd"):
                    C = [Fraction(0)]*g
                    for j, s in enumerate(idx):
                        i = s//L if mode == "time" else j//r
                        C[i] += Fraction(2)**(s-i*L)*Fraction(3)**((i+1)*r-1-j)
                    den = lcm(*(f.denominator for f in C))
                    C = [int(v*den) for v in C]
                    spectrum = tuple(d for d in range(1, g+1)
                                     if g % d == 0 and div_exact(C, pol[d]) is None)
                    assert lcm(*spectrum) == g
                    h = [1]
                    for d in range(1, g+1):
                        if g % d == 0 and d not in spectrum:
                            h = mul(h, pol[d])
                    t = g-len(h)+1
                    A = sum(x*(1 << (i*L))*3**((len(h)-1-i)*r) for i, x in enumerate(h))
                    assert gcd(numerator(w), (1 << S)-3**R) % A == 0
                    classes[mode, S, R, spectrum, t] += 1
                    counts[int(t < g)] += 1
    for (mode, S, R, _, t), size in classes.items():
        g = gcd(S, R)
        n, k = S*t//g, R*t//g
        if mode == "time":
            bound = g*sum(comb(n, j) for j in range(k, n+1))
        else:
            bound = S*comb(n-1, k-1)
        assert size <= min(comb(S, R), bound)
    print(f"types={len(classes)}, labelled words x methods={sum(counts)}, nontrivial h={counts[1]}")


if __name__ == "__main__":
    local_checks()
    large_parameters()
    check_family(3, 5, 317, 200, critical=True)
    check_family(11, 13, 401, 253, critical=True)
    check_family(5, 7, 23+8, 15+4)
    check_types()
