"""Exact checks for G7-polynomial.md. Coefficients are in increasing order."""
from itertools import combinations
from math import comb, gcd, prod


def multiply_linear(f, a, b):
    return [a * x + b * y for x, y in zip(f + [0], [0] + f)]


def value(f, z):
    v = 0
    for a in reversed(f):
        v = v * z + a
    return v


def determinant(matrix):
    """Fraction-free elimination. The minors used here have positive pivots."""
    prev = 1
    for i, row in enumerate(matrix[:-1]):
        pivot = row[i]
        assert pivot > 0
        for target in matrix[i + 1:]:
            for j in range(i + 1, len(matrix)):
                a = pivot * target[j] - target[i] * row[j]
                target[j], rem = divmod(a, prev)
                assert rem == 0
        prev = pivot
    return matrix[-1][-1]


def check(gaps):
    R, S = len(gaps), sum(gaps)
    D = 2**S - 3**R
    assert D > 0
    c = s = 0
    for a in gaps:
        c = 3*c + 2**s
        s += a
    g = gcd(c, D)
    q, current = D // g, c // g
    nums = []
    for a in gaps:
        assert current % 2 and gcd(current, q) == 1
        nums.append(current)
        current, rem = divmod(3*current + q, 2**a)
        assert rem == 0
    assert current == nums[0]
    N = prod(nums)
    phi = B = [1]
    for x in nums:
        phi = multiply_linear(phi, (3*x + q)//2, (x + q)//2)
        B = multiply_linear(B, q, x)
    assert gcd(*phi) == 1 and phi[0] == 2**(S-R)*N
    assert value(phi, -1) == N and value(phi, -3) == (-q)**R
    r = sum(a >= 2 for a in gaps)
    assert [u % 2 for u in phi] == [int(j == r) for j in range(R+1)]
    if q > 1:
        assert all((u - phi[-1]*comb(R, j)*3**(R-j)) % q == 0
                   for j, u in enumerate(phi))
    # B and C are both scaled by q^R.
    C = [N * comb(S, j) * (-1)**(S-j) for j in range(S+1)]
    A = [u-v for u, v in zip(C, B + [0]*(S-R))]
    assert value(A, 3) == 0
    dA = [j*x for j, x in enumerate(A)][1:]
    dB = [j*x for j, x in enumerate(B)][1:]
    J = S*value(B, 3) - 2*value(dB, 3)
    assert 2*value(dA, 3) == J > 0
    # h = phi(0) * H, so the predicted dyadic determinant is odd at shift r.
    h = phi
    for _ in range(S-R):
        h = multiply_linear(h, 1, 1)
    assert h[1]*value(B, 3) == J*h[0]
    for shift in range(1, S+1):
        for size in range(1, 5):
            mat = [[h[k] if 0 <= (k := shift+i-j) <= S else 0
                    for j in range(size)] for i in range(size)]
            det = determinant(mat)
            assert det > 0 and (shift != r or det % 2 == 1)
    return q, min(nums)


if __name__ == "__main__":
    count = 0
    for S in range(2, 13):
        for R in range(1, S):
            if 3**R >= 2**S:
                continue
            for cuts in combinations(range(1, S), R-1):
                gaps = tuple(j-i for i, j in zip((0,) + cuts, cuts + (S,)))
                if any(gaps[i:] + gaps[:i] < gaps for i in range(1, R)):
                    continue
                check(gaps)
                count += 1
    print(f"All {count} rotation classes with S <= 12 passed (including repeats).")
    for R in (7, 11, 13, 17, 19, 23, 29, 31):
        S = (3**R).bit_length()
        q, least = check([(i+1)*S//R-i*S//R for i in range(R)])
        assert q == 2**S-3**R > 1 and 6*least > R*q
        print(f"R={R:2}, S={S:2}, q={q}, min > R/6")
