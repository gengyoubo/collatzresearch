"""Integer checks for G2-fixed-divisor.md. Run python -B g2_fixed_divisor.py."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd

from g2_k_family import numerator


def words(length, weight):
    for positions in combinations(range(length), weight):
        bits = ["0"] * length
        for pos in positions:
            bits[pos] = "1"
        yield "".join(bits)


def primitive(w):
    return (w + w).find(w, 1) == len(w)


def check_family(m, n, L, r, all_tails=False):
    N = m*n
    a, b = 1 << L, 3**r
    assert gcd(m, n) == 1 and min(m, n) >= 2 and a > b
    D = a**N - b**N
    delta = a-b
    Bm, Bn = ((a**k - b**k)//delta for k in (m, n))
    M = delta*Bm*Bn
    assert D % M == 0 and M < a**(m+n)
    tails = list(words(L-4, r-2)) if all_tails else [
        "1"*(r-2)+"0"*(L-r-2), "0"*(L-r-2)+"1"*(r-2)
    ]
    choices = product(tails, repeat=m) if all_tails else [
        tuple(tails[i % 2] for i in range(m))
    ]
    classes, counts = set(), Counter()
    for Y in choices:
        base = [("01" if i == 0 else "10")+"10"+y for i, y in enumerate(Y)]
        blocks = [base[i % m][:2]+("01" if i % n == 0 else "10")+Y[i % m]
                  for i in range(N)]
        w = "".join(blocks)
        assert primitive(w) and w.count("1") == N*r
        if all_tails:
            classes.add(min(w[j:]+w[:j] for j in range(len(w))))
        c = numerator(w)
        T = numerator("".join(base))*Bn + 4*3**(r-2)*b**(n-1)*Bm
        assert c*M == D*T and gcd(T, Bn) == 1
        q = D//gcd(c, D)
        assert q % Bn == 0 and M % q == 0 and q > 1
        counts[q] += 1
    if all_tails:
        assert len(classes) == comb(L-4, r-2)**m == sum(counts.values())
    print("family (m,n,L,r)", (m,n,L,r), "samples", sum(counts.values()),
          "denominators", len(counts), "max multiplicity", max(counts.values()))


def certificate():
    m, n, L, r = 41, 42, 24727, 15601
    N = m*n
    S, R = N*L, N*r
    a, b = 1 << L, 3**r
    assert gcd(m,n) == gcd(L,r) == 1
    assert 0 < 2*N*(a-b) < b and 100*R >= 63*S
    assert 8**1000 < (1 << 951)*5**630*3**370
    lower = (N-1-m-n)*L
    assert 1000*lower > 951*S
    print("certificate S,R", (S,R), "log2 G >", lower,
          "gap in millibits >", 1000*lower - 951*S)


def log_interval(x, k=24):
    """Positive x. Enclose log(x) by a finite series with a geometric tail."""
    z = (Fraction(x)-1)/(Fraction(x)+1)
    s = 2*sum(z**j/j for j in range(1, 2*k, 2))
    rem = 2*abs(z)**(2*k+1)/((2*k+1)*(1-z*z))
    return s-rem, s+rem


def check_rates():
    a, b = log_interval(2)
    c, d = log_interval(3)
    lo, hi = Fraction("0.63092975357145"), Fraction("0.63092975357146")
    assert lo < a/d < b/c < hi
    # H_2 decreases on (1/2,1). Both numerator terms below are positive.
    def ent(x, i):
        return (x*log_interval(1/x)[i]+(1-x)*log_interval(1/(1-x))[i])/(b,a)[i]
    low, high = ent(hi,0), ent(lo,1)
    assert Fraction("0.949955527188") < low < high < Fraction("0.949955527189")
    assert Fraction(30022, 30001*20) < 1-high
    assert Fraction("0.04749777") < low/20 < high/20 < Fraction("0.04749778")
    assert Fraction("0.04754002") < high*(1-high) < low*(1-low) < Fraction("0.04754003")
    print("entropy and exceptional-count rates certified")


def check_filters():
    count = 0
    for L, r, N in [(4,2,4), (5,3,3)]:
        a, b = 1 << L, 3**r
        D = a**N - b**N
        for blocks in product(words(L,r), repeat=N):
            w = "".join(blocks)
            q = D//gcd(numerator(w), D)
            for state in ([0]*N, [1]+[0]*(N-1)):
                C = [numerator(B)-b*state[i]+a*state[(i+1)%N]
                     for i,B in enumerate(blocks)]
                assert sum(x*a**i*b**(N-1-i) for i,x in enumerate(C)) == (
                    numerator(w)+state[0]*D)
                for coeff in ((-1,1), (-1,0,1), (1,-2,1), (1,-1,-1,1)):
                    U = [sum(f*C[(i+j)%N] for j,f in enumerate(coeff))
                         for i in range(N)]
                    if not any(U):
                        continue
                    h = gcd(*U)
                    assert q*min(max(U),-min(U)) >= a*(h//gcd(h,D))
                    count += 1
    print("nonzero block filters checked", count)


def check_prefix(limit=17):
    # On the critical line, 3**R < 2**S < 3**(R+1).
    total = 0
    for S in range(2, limit+1):
        R = max(j for j in range(S) if 3**j < 1 << S)
        D = (1 << S) - 3**R
        seen = set()
        for w in words(S, R):
            if not primitive(w):
                continue
            c = numerator(w)
            y, minimum = c, c
            for bit in w:
                assert y % 2 == int(bit)
                y = (3*y + D)//2 if bit == "1" else y//2
                minimum = min(minimum, y)
            assert y == c
            if c != minimum:
                continue
            total += 1
            G = gcd(c, D)
            assert 3*c <= R*(1 << S)
            t = min(S, (R*(1 << S)//(3*G)).bit_length())
            prefix = w[:t]
            assert 3**(prefix.count("1")+1) > 1 << t
            assert (G, prefix) not in seen
            seen.add((G, prefix))
            if t < S:
                x = (-numerator(prefix)*(D//G)*pow(3**prefix.count("1"), -1, 1 << t))
                assert x % (1 << t) == c//G
    print("critical primitive cycles checked", total)


def check_modular_blocks():
    # Worst-case product bound. "bad" paths have avoided the threshold so far.
    tests = 0
    for d in range(5, 501):
        if gcd(d, 6) != 1:
            continue
        H = 1
        while 4**(H-1) < d:
            H += 1
        bad = set(range(1,d))
        for _ in range(H):
            bad = {4*y*pow(3**k, -1, d) % d for y in bad
                   if 13*min(y, d-y) < d for k in range(3)}
        assert not bad
        tests += 1
    # Verify the characteristic-function phase steps without rounding.
    for d in (5, 7, 25, 35):
        for bits in product("01", repeat=10):
            w = "".join(bits)
            y = pow(3, w.count("1"), d)*pow(3, -1, d) % d
            for j in range(0, len(w), 2):
                k = w[j:j+2].count("1")
                if k == 1:
                    w0, w1 = (w[:j]+p+w[j+2:] for p in ("10", "01"))
                    assert (numerator(w1)-numerator(w0)) % d == y
                y = y*4*pow(3**k, -1, d) % d
    print("moduli checked", tests, "phase words checked", 4*2**10)


if __name__ == "__main__":
    certificate()
    check_rates()
    check_family(3, 2, 7, 4, True)
    check_family(4, 3, 8, 5, True)
    check_family(5, 6, 65, 41)
    check_filters()
    check_prefix()
    check_modular_blocks()
