"""Part XVII. Exact checks of (5), (7) and the product in section 2.3.
These finite checks do not test the asymptotic subspace theorem.
"""
from fractions import Fraction
from math import gcd
from re import finditer


def prime_part(n, p):
    assert n
    n = abs(n)
    part = 1
    while n % p == 0:
        n //= p
        part *= p
    return part


def check(P, q, L):
    assert gcd(P, q) == gcd(q, 6) == 1
    nums = [P]
    for _ in range(L):
        n = nums[-1]
        nums.append((3*n + q)//2 if n % 2 else n//2)
    word = ''.join(str(n % 2) for n in nums[:-1])
    A = word.count('1')
    X, Y = 3**A * P, (1 << L) * nums[-1]
    prefix = X
    Z = []
    prev = -1
    for run in finditer('1+', word):
        s, end = run.span()
        t = A - word[:s].count('1')
        assert prev < s < end and s+t <= L
        prev = end
        left = (1 << s) * 3**t
        right = (1 << end) * 3**(t-(end-s))
        Z.extend([left, right])
        prefix += q*left
        assert prefix == left*(nums[s]+q)
        prefix -= q*right
        assert prefix == right*nums[end]
    assert prefix == Y
    if Z and X and Y and -q not in nums:
        # Full coordinate system (before passage to a basis).
        # Replace X at 2 and the last qZ at 3, each by Y.
        z = [X] + [q*b for b in Z]
        prod = Fraction(1)
        for inf, two, three in zip(z, [Y] + z[1:], z[:-1] + [Y]):
            prod *= Fraction(abs(inf), prime_part(two, 2)*prime_part(three, 3))
        assert prod <= Fraction(abs(P)*q**len(Z), 1 << L)
        return word, len(Z), True
    return word, len(Z), False


if __name__ == '__main__':
    total = prefixes = products = 0
    for L in range(1, 12):
        for q in (1, 5, 7, 11):
            for sign in (1, -1):
                seen = set()
                for residue in range(1, (1 << L) + 1):
                    p = residue
                    if p % q == 0 and q != 1:
                        p += 1 << L
                    word, count, passed = check(sign*p, q, L)
                    seen.add(word)
                    total += 1
                    prefixes += count
                    products += passed
                assert len(seen) == 1 << L
    print(f'windows={total}, prefix identities={prefixes}, products={products}')
