"""Independent checks for G9.4. Standard library, no assumption of a new cycle."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd

from g9_3_angle import data


def log_bounds(n, terms=48):
    x = Q(n-1, n+1)
    s = 2*sum(x**i/i for i in range(1, 2*terms, 2))
    return s, s + 2*x**(2*terms+1)/((2*terms+1)*(1-x*x))


def angle_bounds():
    # Each positive n < B descends below n. Strong induction then gives 1.
    B = 100000
    for n in range(2, B):
        x = n
        for _ in range(1000):
            x = (3*x+1)//2 if x % 2 else x//2
            if x < n:
                break
        assert 1 <= x < n
    assert 2**1054 < 3**665
    assert (3*B+1)**306 < 2**485 * B**306
    assert 485*665 - 306*1054 == 1

    # Machin's formula and alternating series give rational enclosures.
    def atan_inv(n):
        lo = sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(14))
        return lo, lo + Q(1, 29*n**29)

    def cos_partial(x, k):
        return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(k+1))

    a, b = atan_inv(5)
    c, d = atan_inv(239)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    def sec2(deg):
        lo, hi = deg*pi_lo/180, deg*pi_hi/180
        assert 0 < lo < hi < 1
        return 1/cos_partial(lo, 8)**2, 1/cos_partial(hi, 9)**2

    low, high = log_bounds(3)
    limit_lo, limit_hi = Q(16,9)/high**2, Q(16,9)/low**2
    eps = Q(1,10000)
    left, right = sec2(Q("34.5197"))
    assert limit_hi/(1+low**2/(6*1071**2))**2 + eps < left
    assert right < limit_lo - Q(16,27*1072**2) + eps
    floor = limit_lo - Q(16,27*1539**2)
    assert floor > Q("1.4729516603")
    assert limit_hi < Q("1.4729519106")
    assert sec2(Q("34.51687965"))[1] < floor
    assert sec2(Q("34.51970751"))[1] < floor + eps
    assert limit_hi + eps < sec2(Q("34.51971459"))[0]
    print("verified n < 100000, reduced m >= 1539 and exact angular cutoff m = 1072")


def constants():
    lo2, hi2 = log_bounds(2)
    lo3, hi3 = log_bounds(3)
    a, b, c, d = 6659027209, 4201378396, 630138897, 397573379
    assert Q(a,b) < lo3/hi2
    assert (hi3 + Q(1, 3*2**71))/lo2 < Q(c,d)
    assert b*c-a*d == 1 and b+d > 2**32
    assert Q(4,3)/lo3 < Q(61,50)
    cost = Q(32,9)/300**2
    assert 2*Q(61,50)*cost + cost**2 < Q(1,10000)
    assert 1024**500 < 2*1023**500
    assert Q(1,50) + Q(1,500) + 600*Q(9,640000) < Q(1,32)
    assert 3*(16*32+12) < 2**15 and Q(16,16*32+12) < lo2/2
    assert 485 < 3*2**8 and Q(143,10)+Q(4,3) < 16


def jitter(w, H):
    """Exact integration by midpoints. Each piece of q is affine in Y."""
    s, r = len(w), sum(w)
    g, mean = gcd(s, r), Q(sum(H), s)
    var = (sum((h-mean)**2 for h in H)/s - Q(s*s-g*g,12))/s**2
    cuts = {-Q(g,2), Q(g,2)}
    delta = Q(1,100)
    for j in range(s//g):
        for u in (0, delta, 1-delta):
            y = (mean - j*g + s*(u-Q(1,2)) + Q(g,2)) % s - Q(g,2)
            if y < Q(g,2):
                cuts.add(y)
    near = loss = 0
    cuts = sorted(cuts)
    for low, high in zip(cuts, cuts[1:]):
        y = (low+high)/2
        weight = (high-low)/(g*s)
        phases, offsets = [], []
        for h in H:
            x = (h-mean+y)/s
            z = (x+Q(1,2)) % 1
            d = int(x-z+Q(1,2))
            q = x*x - (z-Q(1,2))**2
            assert q == d*d+(2*z-1)*d >= 0
            special = 1 if z < delta else -1 if z >= 1-delta else 0
            if d not in (0, special):
                assert 11+abs(d) <= 600*q
            near += weight*bool(special)
            loss += weight*q
            phases.append(z)
            offsets.append(d)
        for i, bit in enumerate(w):
            j = (i+1) % s
            assert (phases[i]+Q(r,s)) % 1 == phases[j]
            assert (phases[i]+Q(r,s))//1 + offsets[i]-offsets[j] == bit
    assert near == 2*delta and loss == var


def check_band(w, H):
    s, r = len(w), sum(w)
    g = gcd(s,r)
    b = min(H)
    a = Q(max(H)-b-s+g,s)
    assert a >= 0
    folded = sorted((h-b) % s for h in H)
    assert folded == [i//g*g for i in range(s)]
    if a > Q(1,2):
        return
    # The folded cost bound actually holds up to a = 1/2.
    with localcontext() as ctx:
        ctx.prec = 55
        ell = D(3).ln()
        def sinh(t):
            return (t.exp()-(-t).exp())/2
        m = s//g
        mu = sinh(ell)/(m*sinh(ell/m))
        vals = [(ell*(2*(h-b)-s+g)/s).exp() for h in H]
        A = sum(vals)/s
        B = sum(1/x for x in vals)/s
        eps = D("1e-48")
        gap = (A+B)/2 - mu
        assert -eps <= gap <= D(32)/9*(D(a.numerator)/a.denominator)**2 + eps
        if a <= Q(1,300):
            assert A*B < mu*mu+D("0.0001")
        return a, A*B-mu*mu


if __name__ == "__main__":
    angle_bounds()
    constants()
    count = 0
    for s in range(2, 10):
        for w in product((0,1), repeat=s):
            if not 0 < sum(w) < s:
                continue
            H = data(w)[2]
            jitter(w, H)
            check_band(w, H)
            count += 1
    print(f"rational constants, jitter, decoding and band checks passed for {count} words")
    s, r = 600, 298
    w = [((i+1)*r)//s - (i*r)//s for i in range(s)]
    assert (w[299], w[300]) == (1,0)
    w[299], w[300] = 0,1
    a, gap = check_band(w, data(w)[2])
    assert a == Q(1,300) and gap > 0
    print(f"nonzero excess at a={a}: F-M = {gap:.12g}")
