"""Exact multi-block elimination for G7. Python 3.10+, no dependencies."""
from itertools import combinations
from math import gcd


def det(rows):
    """Bareiss elimination with row exchanges, including singular matrices."""
    prev, sign = 1, 1
    for i in range(len(rows) - 1):
        pivot = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            rows[i], rows[pivot] = rows[pivot], rows[i]
            sign *= -1
        row = rows[i]
        for lower in rows[i+1:]:
            for j in range(i+1, len(rows)):
                lower[j], rem = divmod(lower[j]*row[i] - lower[i]*row[j], prev)
                assert rem == 0
        prev = row[i]
    return sign*rows[-1][-1]


def affine(gaps):
    s = c = 0
    for a in gaps:
        assert a > 0
        c = 3*c + (1 << s)
        s += a
    return c


def certificate(blocks):
    """Blocks are nonempty tuples of odd-to-odd gaps, including the final gap."""
    d = len(blocks)
    assert d >= 2 and all(blocks)
    s, r = [0], [0]
    for b in blocks:
        s.append(s[-1] + sum(b))
        r.append(r[-1] + len(b))
    S, R = s[-1], r[-1]
    U = [affine(b) for b in blocks]
    g = gcd(*U)
    # A,B here denote d times the minima of the two exponent lists.
    A = min(d*s[i] - i*S for i in range(d))
    B = min((i+1)*R - d*r[i+1] for i in range(d))
    coeff = [2**s[i]*3**(R-r[i+1])*(U[i]//g) for i in range(d)]
    x, y = 2**S, 3**R
    mat = [[coeff[(i-j) % d] * (y if i < j else x)
            for j in range(d)] for i in range(d)]
    delta, rem = divmod(det(mat), 2**(S*d+A) * 3**(R*(d-1)+B))
    assert not rem
    if d == 2:
        h, k, m, n = s[1], S-s[1], r[1], R-r[1]
        assert delta == (2**max(k-h, 0)*3**max(n-m, 0)*(U[0]//g)**2
                         - 2**max(h-k, 0)*3**max(m-n, 0)*(U[1]//g)**2)
    return g*delta


def check(blocks):
    w = sum(blocks, ())
    S, R = sum(w), len(w)
    D = 2**S - 3**R
    assert D > 0
    z = certificate(blocks)
    G = gcd(D, affine(w))
    assert z % G == 0
    d = len(blocks)
    if all(d % k for k in range(2, d)):
        assert (z == 0) == all(b == blocks[0] for b in blocks)
    while z and z % 2 == 0:
        z //= 2
    while z and z % 3 == 0:
        z //= 3
    return 0 < abs(z) < D


def triangle(w):
    """Return the 6-free gcd for the cuts at odd indices 0, 1, 2."""
    assert len(w) >= 3 and w[0] == 1
    zs = [certificate([w[i:j], w[j:] + w[:i]]) for i, j in ((0,1),(1,2),(0,2))]
    H = gcd(*zs)
    assert H
    while H % 2 == 0:
        H //= 2
    while H % 3 == 0:
        H //= 3
    return H


def triangle_check(limit=16):
    counts = {1: 0, 5: 0}
    for S in range(5, limit+1):
        for R in range(3, S):
            D = 2**S - 3**R
            if D <= 0:
                continue
            for pos in combinations(range(2, S), R-2):
                w = tuple(b-a for a, b in zip((0,1)+pos, (1,)+pos+(S,)))
                G = gcd(D, affine(w))
                H = triangle(w)
                assert H in (G, 5*G)
                assert gcd(H, D) == G and (H < D) == (G < D)
                if any(a % 4 != 1 for a in w):
                    all_h = H
                    for j in range(2, R):
                        all_h = gcd(all_h, certificate([w[j:j+1], w[j+1:]+w[:j]]))
                    assert all_h == G
                counts[H//G] += 1
    assert triangle((1,1,3,2,4)) == 25
    print(f"Three cuts: H=G for {counts[1]}, H=5G for {counts[5]}")


def size_counterexample():
    w = (1,1,3,1,2)
    R = len(w)
    minima = []
    for d in range(2, R+1):
        zz = []
        for cuts in combinations(range(R), d):
            parts = [(w+w)[a:b] for a, b in zip(cuts, cuts[1:]+(cuts[0]+R,))]
            z = abs(certificate(parts))
            if not z:
                continue
            while z % 2 == 0:
                z //= 2
            while z % 3 == 0:
                z //= 3
            zz.append(z)
        minima.append(min(zz))
    assert minima == [61, 307, 71, 37] and triangle(w) == 1
    print(f"gaps={w}, D=13, minima={minima}, H=1")


def exhaustive(limit=12):
    for d in (2, 3, 4, 5):
        total = small = 0
        for S in range(d, limit+1):
            for R in range(d, S+1):
                if 2**S <= 3**R:
                    continue
                for pos in combinations(range(1, S), R-1):
                    w = tuple(b-a for a, b in zip((0,)+pos, pos+(S,)))
                    for cuts in combinations(range(1, R), d-1):
                        parts = [w[a:b] for a, b in zip((0,)+cuts, cuts+(R,))]
                        small += check(parts)
                        total += 1
        print(f"d={d}: {total} ordered partitions, {small} strict size certificates")


def families():
    for p, m in ((2, 20), (3, 20), (5, 20), (7, 24), (11, 31), (13, 37)):
        S = (3**(m*p)).bit_length()
        assert (2**S-3**(m*p))**2 > 3**S
        L = (3**m).bit_length() - 2
        starts = [i*S//p for i in range(p+1)]
        if S % p == 0:
            starts[1] += 1
        drift = [p*s - i*S for i, s in enumerate(starts)]
        assert 2**(10*(max(drift)-min(drift))) * p**(5*p) <= 2**S
        # The first and last bits of the core are odd, with m-2 free odd positions.
        pos = [i*(L-1)//(m-1) for i in range(m)]
        gaps = tuple(b-a for a, b in zip(pos, pos[1:]))
        blocks = [gaps+(starts[i+1]-starts[i]-L+1,) for i in range(p)]
        assert check(blocks)
        z = abs(certificate(blocks))
        D = 2**S - 3**(m*p)
        assert z**240 * 2**S < D**240
        print(f"p={p}, m={m}, S={S}, L={L}: q >= 2^{(D//z).bit_length()-1}")


if __name__ == "__main__":
    exhaustive()
    families()
    triangle_check()
    size_counterexample()
