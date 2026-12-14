"""Exact integer tests for G9-inequality.md. No numerical logarithms."""
from math import comb, gcd
from itertools import combinations


def top(k, j):
    """Sum of the j largest Hamming weights among k-bit words."""
    assert 0 <= j <= 1 << k
    total = 0
    for r in range(k, -1, -1):
        count = min(comb(k, r), j)
        total += count*r
        j -= count
        if not j:
            return total


def count_odd(n, k):
    r = 0
    for _ in range(k):
        r += n % 2
        n = (3*n+1)//2 if n % 2 else n//2
    return r


def family(S, R, bnum, bden, k):
    """Assume 2^W <= bnum/bden, and certify exclusion without computing c."""
    D = 2**S - 3**R
    assert D > 0
    X = (bnum*R*2**S + bden*D)//(2*bden*D)
    assert X < 2**k
    capacity = top(k, S)
    assert capacity < k*R
    print(f"S={S}, R={R}, 2^W<={bnum}/{bden}, X<={X}, "
          f"top({k},{S})={capacity} < {k*R}")


def check_example():
    assert 2**4*3**3 < 8**3
    family(142, 89, 8, 3, 8)
    S, R, k = 142, 89, 9
    D = 2**S-3**R
    X = (4*R*2**S+D)//(2*D)
    table = [count_odd(x, k) for x in range(3, X+1) if x % 3]
    assert len(table) >= S
    cap = sum(sorted(table, reverse=True)[:S])
    assert X == 372 and cap == 770 < k*R
    print(f"2^W<=4, X<={X}, excluding multiples of 3: {cap} < {k*R}")
    # Change one gap of a balanced cyclic word to show that the class is nonempty.
    starts = [(i*S)//R for i in range(R)]
    for i in range(1, R-1):
        if starts[i]+1 >= starts[i+1]:
            continue
        ss = starts.copy()
        ss[i] += 1
        marks = [R*x-S*j for j, x in enumerate(ss)]
        span = max(marks)-min(marks)
        if R < span and 3*span <= 4*R:
            c = sum(2**t*3**(R-1-j) for j,t in enumerate(ss))
            assert gcd(S, R) == 1 and c % D != 0
            print(f"non-mechanical example: move s_{i} by +1, W={span}/{R}")
            return
    raise AssertionError("missing example")


def check_prefixes():
    for k in range(1, 12):
        weights = [count_odd(x, k) for x in range(1, 2**k+1)]
        assert all(weights.count(r) == comb(k, r) for r in range(k+1))
    print("all parity-weight histograms verified through k=11")


def check_words(limit=15):
    tested = 0
    for S in range(2, limit+1):
        for R in range(1, S):
            D = 2**S-3**R
            if D <= 0:
                continue
            for starts in combinations(range(S), R):
                c = sum(2**t*3**(R-1-j) for j,t in enumerate(starts))
                bits = set(starts)
                cs = []
                ci = c
                for i in range(S):
                    cs.append(ci)
                    b = int(i in bits)
                    assert (3**b*ci+b*D) % 2 == 0
                    ci = (3**b*ci+b*D)//2
                assert ci == c
                marks = [R*x-S*j for j,x in enumerate(starts)]
                # Check both sides of the profile bound by exact comparison
                # of individual summands after raising to the R-th power.
                for j, t in enumerate(starts):
                    v = (j+1) % R
                    step = (starts[v]-t) % S or S
                    assert 2**step*cs[starts[v]] == 3*cs[t]+D
                    assert R*step-S == marks[v]-marks[j]
                assert 2*max(cs) <= 3*max(cs[t] for t in starts)+D
                assert (3*max(cs[t] for t in starts))**R <= (R*2**S)**R * 2**(max(marks)-min(marks))
                tested += 1
    print(f"rotation and width checks: {tested} words, including rational and repeated words")


if __name__ == "__main__":
    check_example()
    check_prefixes()
    check_words()
