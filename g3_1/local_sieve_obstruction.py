"""Construct cyclic words surviving all integrality checks at small primes.

Let p/q be an upper convergent of alpha=log_2(3), followed by a lower
convergent P/Q. Their determinant is +/-1, and the upper error p-q*alpha
is larger than the absolute lower error P-Q*alpha. For any integer M,
therefore, we can take (S,R)=a*(p,q)+b*(P,Q) with coprime a>b>0 and
(S,R) congruent to (1,0) mod M. The CRT construction below has b<=M and
a<=M**2+M. Then (S,R) is primitive and 0<S-alpha*R<a/Q.
The determinant gives unique residues for a,b modulo M. Lift b into [1,M]
and use CRT to make a equal to 1 modulo the part of b coprime to M. The
residues already make a coprime to the remaining prime factors of b.

For tests at primes <=Y, choose M divisible by every such odd prime's p-1.
For those primes, 2**S-3**R is 1 modulo p, except at p=3 where it is still
nonzero. It is odd as well. Every point of the rational cycle for every
weight-R word is consequently integral at the tested primes, to all
precisions. All those words are primitive since gcd(S,R)=1. One explicit
noninteger example is the mechanical bit word (intercept 0), by
mechanical_word_no_cycle in MechanicalWord.lean: 3**R+1 is not a multiple
of 8, so D>1 for S>=3.

For the growing cutoff Y=floor(log_2(q)/16), M<=lcm(1,...,Y)<=2**(4*Y).
The lcm bound follows by doubling from powers of two: the quotient of the
lcms at 2m and m divides binom(2m,m), since its prime powers cross (m,2m].
Thus a<=2*sqrt(q) and the positive logarithmic gap tends to zero. The
cycle product gives min(x)>=1/(3*(exp(gap)-1)) for every such word, so
every prescribed fixed real floor is eventually exceeded. The minimum is
odd, since an even state would be followed by a smaller one. The same
argument works for fixed Y.

Rhin's published lower bound (see main_term_certificate.py) implies
Q<484*q**14 via the convergent error bound. Hence R<486*q**15, so Y is
at least log_2(R)/500 for sufficiently large q. The relaxed count can
therefore equal binom(S,R) at arbitrarily large R even with this cutoff.

There is also an exact spacing formula for the mechanical witness. Write
c_z for the numerator of the mechanical word with intercept z/S. If
0 <= z < S-1, let j in [1,S-1] solve j*R+z = S-1 (mod S), and let
u=floor((j*R+z)/S). Increasing the intercept by 1/S changes just bits
j-1,j from 01 to 10. Therefore c_z-c_(z+1)=2**(j-1)*3**(R-1-u).
Dividing by 3**R rewrites this as exp(j*gap/S)*3**((S-1-z)/S)/6 > 1/6.
All intercepts are distinct rotations and already in decreasing order.
Every pair of distinct real states is thus separated by more than
1/(6*(exp(gap)-1)), which also tends to infinity for the CRT family.
Since each adjacent numerator difference is prime to D, and rotating
preserves gcd(c,D), the exact reduced denominator of every state is D.

For a mechanical word, the odd count u before position j satisfies
u < j*R/S+1. Each summand 2**j*3**(R-1-u) in its numerator is therefore
larger than 3**R/9, since 2**S > 3**R. Its minimum exceeds
R/(9*(exp(gap)-1)). A slower growing cutoff Y=floor(log_2(q)/32) makes
M<=q**(1/8) and R*gap < a*(a+b) <= 6*M**4 <= 6*sqrt(R). Hence, for
sufficiently large members of this family, the minimum exceeds
R**(3/2)/108 and pairwise gaps exceed sqrt(R)/72, while every prime
up to log_2(R)/1000 is still covered. This retains the small-prime
obstruction even with growing real size and spacing requirements.
"""

import argparse
from decimal import Decimal
from fractions import Fraction
from math import gcd, isqrt, lcm

from cycle_count_bound import unit_log_bounds


def consecutive_convergents(index: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Certify the requested pair of continued-fraction convergents."""
    terms = 24
    while True:
        low_two, high_two = unit_log_bounds(Fraction(2), terms)
        low_ratio, high_ratio = unit_log_bounds(Fraction(3, 2), terms)
        low, high = 1 + low_ratio / high_two, 1 + high_ratio / low_two
        previous, current = (0, 1), (1, 0)
        for _ in range(index + 2):
            coefficient = low.numerator // low.denominator
            if coefficient != high.numerator // high.denominator or low == coefficient:
                break
            previous, current = current, tuple(coefficient * u + v for u, v in zip(current, previous))
            low, high = 1 / (high - coefficient), 1 / (low - coefficient)
        else:
            return previous, current
        terms *= 2


def primes_through(limit: int) -> list[int]:
    return [n for n in range(2, limit + 1) if all(n % p for p in range(2, isqrt(n) + 1))]


def primitive_pair(
    upper: tuple[int, int], lower: tuple[int, int], modulus: int
) -> tuple[int, int, int]:
    p, q = upper
    P, Q = lower
    determinant = p * Q - P * q
    if abs(determinant) != 1:
        raise ArithmeticError("nonconsecutive convergents")
    a_residue = determinant * Q % modulus
    b = -determinant * q % modulus or modulus
    coprime_part = b
    while (common := gcd(coprime_part, modulus)) > 1:
        coprime_part //= common
    shift = (1 - a_residue) * pow(modulus, -1, coprime_part) % coprime_part
    a = a_residue + modulus * shift
    period = modulus * coprime_part
    if a <= b:
        a += ((b - a) // period + 1) * period
    return a * p + b * P, a * q + b * Q, a


def verify_orbit(S: int, R: int) -> tuple[Fraction, Fraction]:
    """Verify all S mechanical bits, denominators, and sorted gaps exactly."""
    D = 2**S - 3**R
    numerator = 0
    for i in range(S):
        if i * R % S >= S - R:
            numerator = 3 * numerator + 2**i
    start = numerator
    if D <= 1 or gcd(start, D) != 1:
        raise ArithmeticError("expected a positive cycle of full denominator D")
    intercept_numerators = [0] * S
    for i in range(S):
        intercept = i * R % S
        intercept_numerators[intercept] = numerator
        bit = int(intercept >= S - R)
        if numerator % 2 != bit:
            raise ArithmeticError("incorrect mechanical bit")
        numerator = (3 * numerator + D if bit else numerator) // 2
    if numerator != start:
        raise ArithmeticError("cycle did not close")

    inverse_slope = pow(R, -1, S)
    smallest_gap = start
    for z in range(S - 1):
        j = (S - 1 - z) * inverse_slope % S
        u = (j * R + z) // S
        expected_difference = 2 ** (j - 1) * 3 ** (R - 1 - u)
        difference = intercept_numerators[z] - intercept_numerators[z + 1]
        if difference != expected_difference:
            raise ArithmeticError("the exact spacing formula failed")
        smallest_gap = min(smallest_gap, difference)
    return Fraction(intercept_numerators[-1], D), Fraction(smallest_gap, D)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper-index", type=int, default=15)
    parser.add_argument("--prime-cutoff", type=int)
    parser.add_argument("--growth-stride", type=int, choices=(16, 32), default=16)
    parser.add_argument("--verify-orbit", action="store_true", help="iterate all S states exactly")
    args = parser.parse_args()
    if args.upper_index < 1 or args.upper_index % 2 == 0:
        parser.error("the upper convergent index must be odd and positive")
    if args.prime_cutoff is not None and args.prime_cutoff < 2:
        parser.error("the prime cutoff must be at least 2")

    upper, lower = consecutive_convergents(args.upper_index)
    cutoff = args.prime_cutoff
    if cutoff is None:
        cutoff = (upper[1].bit_length() - 1) // args.growth_stride
    primes = primes_through(cutoff)
    M = lcm(*(p - 1 for p in primes))
    S, R, a = primitive_pair(upper, lower, M)
    if gcd(S, R) != 1 or any((pow(2, S, p) - pow(3, R, p)) % p == 0 for p in primes):
        raise ArithmeticError("the primitive pair or its small-prime certificate failed")

    Q = lower[1]
    print(f"S={S}, R={R}, prime cutoff={cutoff}, congruence modulus={M}")
    print(f"All binom({S},{R}) primitive words pass local integrality up to the cutoff.")
    if Q > a:
        floor = Fraction(Q - a, 3 * a)
        approximate_floor = Decimal(floor.numerator) / Decimal(floor.denominator)
        print(f"Every state is strictly above {floor} (about {approximate_floor:.6g}).")
        print(f"The mechanical cycle has pairwise distances strictly above {floor / 2}.")
        print(f"Its minimum is strictly above {floor * R / 3}.")
    if args.verify_orbit:
        minimum, spacing = verify_orbit(S, R)
        print(f"Verified full denominator D, minimum about {float(minimum):.6g}, "
              f"and minimum spacing about {float(spacing):.6g}.")


if __name__ == "__main__":
    main()
