"""Exact checks for G9-block.md. Run with python -B g9_block_check.py."""
from itertools import combinations, product
from math import gcd, lcm


def params(w):
    Q, P, c = 1, 1, 0
    for bit in w:
        if bit == "1":
            c = 3*c + Q
            P *= 3
        Q *= 2
    return Q, P, c


def wedge(a, b):
    Q, P, u = params(a)
    T, R, v = params(b)
    return u*(T-R) - v*(Q-P)


def H(Q, P, j):
    return (Q**j-P**j)//(Q-P)


def rotations(w):
    return [params(w[i:]+w[:i])[2] for i in range(len(w))]


def all_cuts():
    count = powers = 0
    for n in range(2, 13):
        for bits in product("01", repeat=n):
            w = "".join(bits)
            Q, P, c = params(w)
            D = Q-P
            if D <= 0 or not c:
                continue
            cs = rotations(w)
            ws = [wedge(w[:j], w[j:]) for j in range(1, n)]
            assert ws == [v-c for v in cs[1:]]
            assert gcd(*ws) == gcd(c, D)
            count += 1
    for a_len, b_len in product(range(1, 5), repeat=2):
        for bits in product("01", repeat=a_len+b_len):
            a, b = "".join(bits[:a_len]), "".join(bits[a_len:])
            Q, P, _ = params(a)
            T, R, _ = params(b)
            W = wedge(a, b)
            for k, j in product(range(1, 5), repeat=2):
                w = a*k + b*j
                D = Q**k*T**j-P**k*R**j
                if D <= 0 or "1" not in w:
                    continue
                c = params(w)[2]
                ca = params(w[a_len:]+w[:a_len])[2]
                v = b*j+a*k
                cb = params(v[b_len:]+v[:b_len])[2]
                assert ca-c == Q**(k-1)*H(T, R, j)*W
                assert cb-params(v)[2] == -T**(j-1)*H(Q, P, k)*W
                assert (W*gcd(H(T, R, j), H(Q, P, k))) % gcd(D, c) == 0
                assert W or w in (w+w)[1:-1]
                powers += 1
    print(f"all cuts: {count} words, two powers: {powers} decompositions")


def arbitrary_blocks():
    count = 0
    for n in range(3, 10):
        for bits in product("01", repeat=n):
            w = "".join(bits)
            Q, P, c = params(w)
            D = Q-P
            if D <= 0 or w in (w+w)[1:-1]:
                continue
            cs = rotations(w)
            G = gcd(c, D)
            q = D//G
            for i, j in combinations(range(1, n), 2):
                bs = (w[:i], w[i:j], w[j:])
                pp = [params(b) for b in bs]
                d = [t-r for t, r, _ in pp]
                d0 = gcd(*d)
                g = gcd(*(wedge(a, b) for a, b in combinations(bs, 2)))//d0
                assert g and D % d0 == 0
                F = D//d0
                a = q*g//gcd(q*g, F)
                for k in (i, j):
                    assert (cs[k]-c) % (d0*g) == 0
                    assert ((cs[k]-c)//G) % a == 0
                # Row i of D M^{-1} contains the coefficients of c_i.
                rows = []
                for k in range(3):
                    row = [0]*3
                    for t in range(3):
                        coef = 1
                        for off in range(3):
                            if off != t:
                                coef *= pp[(k+off) % 3][int(off > t)]
                        row[(k+t) % 3] = coef
                    rows.append(row)
                e2 = sum((v//d0)**2 for v in d)
                area2 = sum((wedge(b, b2)//d0)**2 for b, b2 in combinations(bs, 2))
                for k, cut in enumerate((i, j), 1):
                    f = [u-v for u, v in zip(rows[k], rows[0])]
                    dot = sum(v*t[2] for v, t in zip(f, pp))
                    assert dot == cs[cut]-c
                    assert sum(v*t for v, t in zip(f, d)) == 0
                    assert (D*a)**2*e2 <= (q*dot)**2*e2 <= q*q*sum(v*v for v in f)*area2
                count += 1
    print(f"arbitrary three-block decompositions: {count}")


def check_blocks(blocks):
    L = len(blocks)
    Q, P, _ = params(blocks[0])
    delta = Q-P
    D = Q**L-P**L
    u = [params(b)[2] for b in blocks]
    N = sum(Q**i*P**(L-1-i)*v for i, v in enumerate(u))
    assert params("".join(blocks)) == (Q**L, P**L, N)
    G = gcd(N, D)
    q = D//G
    den_diff = H(Q, P, L)//gcd(H(Q, P, L), N)
    den_mean = delta//gcd(delta, sum(u))
    base = lcm(den_diff, den_mean)
    assert q % base == 0 and gcd(delta, L) % (q//base) == 0
    # Integer lift: every block translation is multiplied by q.
    U = [q*v for v in u]
    x = [N//G]
    for v in U:
        value, rem = divmod(P*x[-1]+v, Q)
        assert rem == 0
        x.append(value)
    assert x[-1] == x[0]
    x.pop()
    assert len(set(x)) == L
    g = gcd(*(v-U[0] for v in U))
    h = gcd(g, H(Q, P, L))
    a = g//h
    energy = L*sum(v*v for v in U)-sum(U)**2
    norm = L*sum(v*v for v in x)-sum(x)**2
    edges = sum((v-x[i-1])**2 for i, v in enumerate(x))
    assert energy == delta**2*norm+L*P*Q*edges
    assert 12*norm >= L**2*(L**2-1)*a*a
    assert edges >= (4*L-6)*a*a
    for j in range(1, L):
        step = a*gcd(h, H(Q, P, j))
        z = [x[(i+j) % L]-v for i, v in enumerate(x)]
        diff = [U[(i+j) % L]-v for i, v in enumerate(U)]
        assert all(v % step == 0 for v in z)
        assert max(diff) >= (P+Q)*step and min(diff) <= -(P+Q)*step
        assert sum(v*v for v in diff) >= (L*delta**2+8*P*Q)*step**2
        if len(set(U)) == 2:
            assert H(Q, P, j) % h
    return q//base


def equal_blocks():
    total = binary = residual = 0
    for length in range(2, 7):
        for r in range(1, length):
            if 3**r >= 2**length:
                continue
            pool = ["".join("1" if i in pos else "0" for i in range(length))
                    for pos in combinations(range(length), r)]
            for L in range(2, min(6, 16//length)+1):
                for blocks in product(pool, repeat=L):
                    w = "".join(blocks)
                    if w in (w+w)[1:-1]:
                        continue
                    extra = check_blocks(blocks)
                    total += 1
                    binary += len(set(blocks)) == 2
                    residual += extra != 1
    assert check_blocks(("100",)*4+("010",)) == 5
    print(f"primitive equal-block words: {total}, two types: {binary}, residual > 1: {residual}")


def examples():
    w = "011101010"
    cs = rotations(w)
    assert (cs[3]-cs[0], cs[5]-cs[0]) == (407, 231)
    assert params("1111000") == (128, 81, 65)
    assert params("0001111") == (128, 81, 520)
    assert [gcd(455, H(128, 81, j)) for j in range(1, 13)] == [
        1, 1, 7, 65, 1, 7, 1, 65, 7, 1, 1, 455]
    assert 7*65+5*520 == 47*65
    assert 7*5*455**2 == 7245875 < 9016116 == 47**2*12*143+12*128*81*42
    a, b = "1010110110", "0001111101"
    Q, P, u = params(a)
    assert (Q, P, u) == (1024, 729, 1927)
    assert params(b) == (Q, P, 5576)
    g = 3649
    assert [gcd(g, H(Q, P, j)) for j in range(1, 9)] == [1, 1, 1, g]*2
    assert 16*g*g > (Q-P)**2*64*63//12+8*P*Q*(4*8-6)
    for m in range(1, 17):
        A, B = "11010", "10"
        w = A*m+B
        Q, P, c = params(w)
        assert abs(wedge(A, B)) == 18 and Q-P > 18
        assert c % (Q-P)
    print("examples passed")


if __name__ == "__main__":
    all_cuts()
    arbitrary_blocks()
    equal_blocks()
    examples()
