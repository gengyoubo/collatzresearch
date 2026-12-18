"""Exact checks for G9.4-tails.md. No inference of a nontrivial 3x+1 cycle."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod

from g9_3_angle import data
from g9_4_check import log_bounds


def constants():
    lo2, _ = log_bounds(2)
    assert lo2 > Q(69, 100)
    assert 256**175 < 2*255**175 and 128**175 < 4*127**175
    assert Q(1, 225)+Q(1, 175)+(8+Q(1, 175))/256 < Q(1, 24)
    assert 1048**8 < 2**81 and Q(81, 8)+Q(524, 24) < 32
    assert Q(16, 524)/lo2 < Q(1, 16)
    assert 2*(Q(1, 1024)+Q(1, 160))*Q(100, 99) < Q(3, 200)
    assert (Q(3, 200)+Q(80, 6400))/lo2 < Q(1, 25)
    assert 1548 < 2**11 and 11+Q(524, 25) < 32
    assert Q(64, 9)/6400 == Q(1, 900)
    assert Q(45, 128)*Q(9, 64)/900 == Q(45, 819200) > 11*Q(3, 640000)
    e = Q(3, 220000)
    assert Q(101, 100)**225 > 9
    assert Q(64, 9*1539**2)+Q(303, 200)/150000 < e
    assert Q(9, 64)*(2*Q(61, 50)*e+e**2) < Q(3, 640000)


def affine(bits):
    p, c = 1, 0
    for j, b in enumerate(bits):
        if b:
            p, c = 3*p, 3*c+2**j
    return p, c


def classes(w, q, past, future):
    """Group only positions with the same modulus and the same CRT residue."""
    groups = defaultdict(list)
    s = len(w)
    for t in range(s):
        p, c = affine(w[(t+j) % s] for j in range(-past, 0))
        a = q*c*pow(2**past, -1, p) % p
        u, v = affine(w[(t+j) % s] for j in range(future))
        b = -q*v*pow(u, -1, 2**future) % 2**future
        r = a+p*((b-a)*pow(p, -1, 2**future) % 2**future)
        groups[p*2**future, r].append(t)
    return groups


def allowed(key, lower, step=1):
    mod, r = key
    x = lower + step*((step*(r-lower)) % mod)
    if x % 3 == 0:
        if mod % 3 == 0:
            raise ValueError("incompatible CRT class")
        x += step*mod
    return x


def greedy(key, bounds, step=1):
    last = None
    for h in sorted(bounds, reverse=step < 0):
        if last is not None:
            h = step*max(step*h, step*last+1)
        last = allowed(key, h, step)
        yield last


def ceildiv(a, b):
    return -(-a//b)


def envelope(w, q, B, past, future):
    """Only w, q and a known lower bound B enter these arithmetic bounds."""
    s, R = len(w), sum(w)
    if R == 0 or 2**s <= 3**R:
        return None
    if B <= 0 or q <= 0 or q % 2 == 0 or q % 3 == 0:
        raise ValueError("expected B>0, q>0 and gcd(q,6)=1")
    groups = classes(w, q, past, future)
    lam = Q(2**s, 3**R)

    def capacity(floors):
        a = [x for k, ts in groups.items()
             for x in greedy(k, (floors[t] for t in ts))]
        return Q(prod(4*x+2*q for x in a), prod(4*x+q for x in a))

    base = capacity([B]*s)
    if base < lam:
        return None
    upper = []
    for t in range(s):
        arcs = []
        p = 0
        for d in range(s):
            j = (t+d) % s
            # Omit the positive additions going forward. On the return
            # arc even steps decrease x+q and odd steps multiply it by 3/2.
            arcs.append((j, 3**p, 2**d, 2**(R-p), 3**(R-p)))
            p += w[j]

        def feasible(X):
            floors = [B]*s
            for j, a, b, c, d in arcs:
                floors[j] = max(B, ceildiv(a*X, b), ceildiv(c*(X+q), d)-q)
            return capacity(floors) >= lam

        lo, hi = B, B+1
        while feasible(hi):
            lo, hi = hi, 2*hi
        while hi-lo > 1:
            mid = (lo+hi)//2
            if feasible(mid):
                lo = mid
            else:
                hi = mid
        upper.append(lo)
    rows = []
    for k, ts in groups.items():
        a = list(greedy(k, [B]*len(ts)))
        b = list(greedy(k, (upper[j] for j in ts), -1))[::-1]
        if any(x > y for x, y in zip(a, b)):
            return None
        rows.append((k, ts, a, b))
    return lam, base/lam-1, upper, rows


def optimize(lines, slack):
    """Minimize a piecewise linear dual at all within-row crossings."""
    candidates = {Q(0)}
    for row in lines:
        for (a, p), (b, r) in combinations(row, 2):
            if p != r and (a-b)/(p-r) > 0:
                candidates.add((a-b)/(p-r))

    def bound(rho):
        return rho*slack+sum(max(c-rho*p for c, p in row) for row in lines)
    return bound(0), min((bound(r), r) for r in candidates)


@lru_cache(None)
def log_interval(x):
    """Enclose log x for 1 <= x <= 3 by a rational atanh series."""
    assert 1 <= x <= 3
    z = (x-1)/(x+1)
    z2 = z*z
    lo = 0
    for j in range(1, 22, 2):
        lo += 2*z/j
        z *= z2
    hi = lo+2*z/(23*(1-z2))
    scale = 10**10
    return Q((lo*scale)//1, scale), Q(-((-hi*scale)//1), scale)


def lifted(w):
    s, r = len(w), sum(w)
    D = 2**s-3**r
    c = affine(w)[1]
    q = D//gcd(D, c)
    x = [q*c//D]
    for bit in w:
        assert x[-1] % 2 == bit
        x.append((3**bit*x[-1]+q*bit)//2)
    assert x[-1] == x[0] and len(set(x[:-1])) == s
    assert all(y % 3 for y in x)
    return q, x[:-1]


def check_arithmetic(w):
    q, x = lifted(w)
    s, r = len(w), sum(w)
    g = gcd(s, r)
    m = s//g
    h = [-H//g for H in data(w)[2]]
    y = [2*a+q for a in x]
    f = lambda a: Q(4*a+2*q, 4*a+q)
    lam, slack, upper, rows = envelope(w, q, 1, min(2, s-1), min(2, s-1))
    assert prod(map(f, x)) == lam
    assert all(a <= b for a, b in zip(x, upper))
    raw, tight = neighbor_caps(w, upper, rows, q)
    assert all(a <= b <= c for a, b, c in zip(x, tight, raw))
    V = [z**m*Q(3)**(-u) for z, u in zip(y, h)]  # exact m-th powers
    assert max(V) <= min(V)*lam**m
    for j in range(s):
        assert V[j]**g/V[j-1]**g == f(x[j])**s/lam
    # n=2 gives rational upper cutoff 3*scale. Verify both tails without logs.
    scale = sorted(y)[s//3]
    cutoff = 3*scale
    z = 0
    while min(V)*Q(3)**z > scale**m:
        z -= 1
    while min(V)*Q(3)**(z+1) <= scale**m:
        z += 1

    def phi(a):
        b = 2*a+q
        return max((lam*scale/b)**2 if b < lam*scale else Q(0),
                   Q(b, cutoff)**2 if b > cutoff else Q(0))

    for a, u in zip(x, h):
        depth = max(z-u, u-z-m-1)
        if depth > 0:
            assert 9**depth <= phi(a)**m
    lines, plus, minus, used = [], [], [], Q(0)
    for key, ts, low, high in rows:
        assert all(x[j] % key[0] == key[1] for j in ts)
        for A, X, B in zip(low, sorted(x[j] for j in ts), high):
            assert A <= X <= B
            p = lambda a: f(A)/f(a)-1
            used += p(X)
            assert p(X) == Q(2*q*(X-A), (4*A+q)*(2*X+q))
            mid = allowed(key, max(A, (cutoff-q)//2+1))
            lines.append([(phi(a), p(a)) for a in {A, B, mid} if a <= B])
            last = allowed(key, min(B, ceildiv(lam.numerator*scale-q*lam.denominator,
                                              2*lam.denominator)-1), -1)
            points = {a for a in (A, B, mid, last) if A <= a <= B}
            plus.append([(phi(a), log_interval(f(a))[0]) for a in points])
            minus.append([(phi(a), -log_interval(f(a))[1]) for a in points])
    assert used <= slack
    plain, (dual, _) = optimize(lines, slack)
    l2, u2 = log_interval(Q(2))
    l3, u3 = log_interval(Q(3))
    assert l2 <= u2 and l3 <= u3
    up, rp = optimize(plus, s*u2-r*l3)[1]
    down, rn = optimize(minus, r*u3-s*l2)[1]
    best, rho = min((up, rp), (down, -rn))
    assert sum(map(phi, x)) <= min(dual, best) <= max(dual, best) <= plain
    return plain, best, rho, q, scale, dual < plain


def neighbor_caps(w, upper, rows, q=1):
    """One simultaneous sweep. Never assign a sorted class bound to a cut."""
    keys = {j: k for k, ts, _, _ in rows for j in ts}
    raw = [allowed(keys[j], y, -1) for j, y in enumerate(upper)]
    tightened = []
    for j, a in enumerate(raw):
        after = (2*raw[(j+1) % len(w)]-q*w[j])//3**w[j]
        before = (3**w[j-1]*raw[j-1]+q*w[j-1])//2
        tightened.append(allowed(keys[j], min(a, before, after), -1))
    return raw, tightened


def check_neighbor_example():
    w = tuple(map(int,
        "01100111110100111100110101011111001111010001101011101110011110010011111010011001"
        "11101101101110011010101111010110110111001101100111100110011111110000111110011001"
        "1111100010101111"))
    assert (len(w), sum(w)) == (176, 111)
    lam, slack, upper, rows = envelope(w, 1, 3, 2, 2)
    assert slack >= 0 and check_unit_word(w) == "open"
    raw, tight = neighbor_caps(w, upper, rows)
    assert sum(a > b for a, b in zip(raw, tight)) == 85
    assert sum(raw)-sum(tight) == 1600
    top = [x for key, ts, _, _ in rows for x in greedy(key, (tight[j] for j in ts), -1)]
    old = prod(Q(4*x+2, 4*x+1) for _, _, _, hi in rows for x in hi)
    new = prod(Q(4*x+2, 4*x+1) for x in top)
    assert Q(104904, 100000) < old < Q(104905, 100000) < lam
    assert Q(104910, 100000) < lam < Q(104911, 100000)
    assert lam < Q(104958, 100000) < new < Q(104959, 100000)
    print("S=176, R=111: two-bit intervals pass, one neighbor sweep excludes")


def check_unit_word(w):
    """Use no global remainder and no orbit, only two bits on either side."""
    bounds = envelope(w, 1, 3, 2, 2)
    if bounds is None:
        return "empty"
    lam, _, _, rows = bounds
    top = [x for _, _, _, high in rows for x in high]
    lower_product = prod(Q(4*x+2, 4*x+1) for x in top)
    if w == tuple(map(int, "00101111")):
        assert top == [80, 34, 17, 26, 7, 23, 35, 53]
        assert lower_product == Q(10922240, 9976203) > lam
    return "product" if lower_product > lam else "open"


def check_code(w):
    """All translations meeting the height range. No integer lift needed."""
    s, r = len(w), sum(w)
    g = gcd(s, r)
    m, step = s//g, r//g
    h = [-H//g for H in data(w)[2]]
    for n in {0, 1, m//2}:
        for z in range(min(h)-m-n+1, max(h)+1):
            phase = [(v-z) % m for v in h]
            d = [(v-z)//m for v in h]
            inside = [z <= v < z+m+n for v in h]
            assert sum(v < n for v in phase) == n*g
            for j, bit in enumerate(w):
                i = (j+1) % s
                assert d[i]-d[j]+int(phase[j] < step) == bit
                if inside[j]:
                    assert d[j] == 0 or (d[j] == 1 and phase[j] < n)
                if inside[i] != inside[j]:
                    # An alternative bit must put the unknown endpoint inside.
                    alt = h[i]+(1-2*bit)*m if inside[j] else h[j]-(1-2*bit)*m
                    assert z <= alt < z+m+n


if __name__ == "__main__":
    constants()
    assert envelope((1,)*53+(0,)*31, 1, 3, 2, 2) is None
    words = tested = improved = actual = linear = 0
    counts = defaultdict(int)
    example = None
    for s in range(2, 10):
        for w in product((0, 1), repeat=s):
            r = sum(w)
            if not 0 < r < s:
                continue
            check_code(w)
            words += 1
            if 2**s <= 3**r or any(w == w[j:]+w[:j] for j in range(1, s)):
                continue
            a, b, rho, q, scale, gain = check_arithmetic(w)
            tested += 1
            actual += q == 1
            linear += gain
            improved += b < a
            if b < a and b > 0 and example is None:
                example = ("".join(map(str, w)), q, scale, a, b, rho)
            if r > 1 and 2*r >= s:
                counts[check_unit_word(w)] += 1
    print(f"codes={words}, lifts={tested}, q=1 lifts={actual}")
    print(f"improved: product slack={linear}, signed log={improved}")
    print("q=1 tests (R>1, 2R>=S, B=3)", dict(counts))
    print("example (word, q, scale, plain, dual, multiplier)", example)
    check_neighbor_example()
