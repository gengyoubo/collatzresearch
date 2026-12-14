"""Exact finite tests for G3.2-rotation.md. These words need not yield integer cycles."""
from math import gcd, lcm, prod


def val(x, p):
    assert x > 0
    d = 0
    while not x % p:
        x //= p
        d += 1
    return d


def numerator(w):
    c = 0
    for i, b in enumerate(w):
        if b == "1":
            c = 3*c + 2**i
    return c


def denom(w):
    return 2**len(w)-3**w.count("1")


def prime_period(w, p):
    S, R = len(w), w.count("1")
    if denom(w) % p == 0:
        return p
    return next(i for i in range(1, p) if pow(2, S*i, p) == pow(3, R*i, p))


def check_word(w, p):
    """Only use rational cycles integral at p. Compute actual orbits of prefix roots."""
    S, R = len(w), w.count("1")
    D, c0 = denom(w), numerator(w)
    d = val(D, p)
    if c0 % p**d:
        return None
    mod = p**(d+2)
    inv = pow(D//p**d, -1, mod)
    z0 = ((c0//p**d)*inv + int(w[0] == "0")) % mod
    lam = pow(2, S, mod)*pow(3, -R, mod) % mod
    order = prime_period(w, p)
    A = B = 1
    C = 0
    c = c0
    roots = set()
    hit_cuts = []
    lifted = set()
    for i, bit in enumerate(w):
        b, nb = int(bit), int(w[(i+1) % S])
        z = ((c//p**d)*inv+1-b) % mod
        F = c + D*(1-b)
        u = -C*pow(A, -1, mod) % mod
        assert (z0-u-B*z*pow(A, -1, mod)) % mod == 0
        if z % p == 0:
            hit_cuts.append(i)
            moved = (z0 + lam*(u-z0)) % mod
            assert (moved == u) == (F % mod == 0)
            if F % mod == 0:
                lifted.add(i)
            if d == 0:
                v = u
                for _ in range(order):
                    roots.add(v)
                    v = (z0+lam*(v-z0)) % mod
                assert v == u
            else:
                assert (pow(lam, order, mod)*(u-z0) - (u-z0)) % mod == 0
        cnext = (3**b*c+b*D)//2
        zn = ((cnext//p**d)*inv+1-nb) % mod
        e = 1+2*b-2*nb
        k = (3**b*(z % p)+e-2*(zn % p))//p
        assert -1 <= k <= 3
        assert (2*(zn//p) - 3**b*(z//p)-k) % p == 0
        A, B, C = A*3**b, 2*B, 3**b*C+B*e
        c = cnext
    assert c == c0 and C == c0+D*int(w[0] == "0")
    if d == 0:
        assert len(roots) % order == int(bool(lifted))
    return d, hit_cuts, lifted


def subsets(weights, modulus):
    table = {0: 0}
    for j, a in enumerate(weights):
        table.update({(t+a) % modulus: bits | (1 << j) for t, bits in table.items()})
    return table


def target_start(prefix, i, p, lift):
    """Solve 2^i*n_i = 3^r*n0 + u_i for a prescribed marked residue."""
    z = 0 if lift else p
    x = 2**i * (z-1+int(prefix[i])) - numerator(prefix[:i])
    return x*pow(3, -prefix[:i].count("1"), p*p) % (p*p)


def compare():
    primes = (11, 13, 17, 19)
    S, R, pairs = 233, 147, 36
    prefix = "10110" + "1"*(R-pairs-3) + "0"*(S-R-pairs-2)
    base = prefix + "10"*pairs
    assert len(base) == S and base.count("1") == R and gcd(S, R) == 1
    M = prod(primes)**2
    D, cbase = denom(base), numerator(base)
    assert gcd(D, M) == 1 and D > 3**(2*pairs)
    weights = [2**(len(prefix)+2*j)*3**(pairs-j-1) % M for j in range(pairs)]
    half = pairs//2
    L, H = subsets(weights[:half], M), subsets(weights[half:], M)
    orders = [prime_period(base, p) for p in primes]
    print("S, R, common prefix length, primes, orders:", S, R, len(prefix), primes, orders)
    for mask in range(16):
        desired = [bool(mask & 1 << j) for j in range(4)]
        x0 = sum(target_start(prefix, i, p, desired[i])*(M//p**2)
                 *pow(M//p**2, -1, p**2) for i, p in enumerate(primes)) % M
        delta = (D*x0-cbase) % M
        bits = next(lo | H[(delta-t) % M] << half for t, lo in L.items()
                    if (delta-t) % M in H)
        w = prefix + "".join("01" if bits & 1 << j else "10" for j in range(pairs))
        c = numerator(w)
        assert (c-D*x0) % M == 0 and c % D != 0
        observed = []
        joint_return = []
        for i, p in enumerate(primes):
            d, hits, lifts = check_word(w, p)
            assert not d and i in hits and ((i in lifts) == desired[i])
            observed.append(i in lifts)
            mod = p*p
            r = w[:i].count("1")
            C = numerator(w[:i]) + 2**i*(1-int(w[i])) - 3**r*(1-int(w[0]))
            u = -C*pow(3, -r, mod) % mod
            lam = pow(2, S, mod)*pow(3, -R, mod) % mod
            z0 = (c*pow(D, -1, mod) + 1-int(w[0])) % mod
            joint_return.append((u, z0, lam, mod))
        period = lcm(*(orders[j] for j in range(4) if not observed[j]))
        assert period == next(k for k in range(1, lcm(*orders)+1)
                              if all((pow(lam, k, mod)-1)*(u-z0) % mod == 0
                                     for u, z0, lam, mod in joint_return))
        print("".join(str(int(v)) for v in observed), f"{bits:09x}", period)


def short_words():
    total = ramified = first = second = ramified_hits = ramified_lifts = 0
    for size in range(2, 11):
        for code in range(1, 1 << size):
            w = f"{code:0{size}b}"
            if denom(w) <= 0:
                continue
            for p in (5, 7, 11, 13, 17, 19):
                result = check_word(w, p)
                if result is None:
                    continue
                d, hits, lifts = result
                total += 1
                ramified += int(d > 0)
                first += len(hits)
                second += len(lifts)
                if d:
                    ramified_hits += len(hits)
                    ramified_lifts += len(lifts)
    print(f"cases={total}, p|D={ramified}, hits={first}, lifts={second}, "
          f"hits with p|D={ramified_hits}, lifts with p|D={ramified_lifts}")


def check_lattices():
    # General integer lattice identity. P need not be squarefree.
    total = short = 0
    for P in range(1, 61):
        modulus = P*P
        for V in range(modulus):
            # The pigeonhole bound gives mu <= P. Handle both signs of a.
            mu = min(max(b, min(b*V % modulus, -b*V % modulus)) for b in range(1, P+1))
            assert 1 <= mu <= P
            for z in (1 + (V-1) % P, V % P + 2*P):
                Q = gcd(P, (z-V)//P)
                assert P <= (1+z)*mu*Q and mu*Q <= z*P
                if (1+z)*mu < P or Q > z:
                    assert Q*mu == z*P
                    short += 1
                total += 1
    print(f"lattice checks={total}, exact short-vector cases={short}")


if __name__ == "__main__":
    check_lattices()
    short_words()
    compare()
