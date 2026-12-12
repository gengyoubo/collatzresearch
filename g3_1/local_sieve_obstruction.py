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

For the first remaining pair (217976794617,137528045312), the mechanical
orbit also witnesses feasibility of the phase-and-priced-band relaxation
in cycle_count_bound.py, including the transferred weights. For an odd
start the mechanical odd positions are b_i=floor(i*S/R). On rotation,
each cumulative halving count b_(j+i)-b_j differs from i*S/R by less
than 1. In the numerator divided by 3**R, every contribution is then
between 1/6 and 2*exp(gap)/3. Dividing by exp(gap)-1 bounds each odd
state between R/(6*(exp(gap)-1)) and 2*R*exp(gap)/(3*(exp(gap)-1)).

The certificate checks that this whole interval lies above 4*B+1 and
within the height profile. At every intersecting band, each class cap
and the total and cumulative caps exceed R or equal R. No allocation
of the R rational states to these bands can violate those caps. Their
denominators are prime to 6, so the parity and inverse congruences used
in the relaxation are valid for them. The endpoint U=end-1 in the
integer band may be just below a rational state. The relaxed prefix
and inverse floor tests still hold with U, since U/x >= 1/2 and the
whole orbit stays above 2*B. For the transferred weight, its predecessor
lower bound uses a power of 3+1/B in the denominator. With rational
minimum m, the actual factor is <= 3+1/m, giving at least
(m/B-1)/(3+1/B) > 1 of slack in the predecessor lower bound. Thus
rounding that bound up to an integer is valid on the witness too.
All orbit sums and transfers are exact on the rational cycle. Thus the
priced phase inequalities alone cannot exclude even one cycle at this
pair, for any eligible cutoffs, prices
or mix weights in this relaxation. Exact integer-prefix tests and
the divisibility by D are separate constraints. For this pair the
modular-power check finds no prime divisor of D up to 50000000.
"""

import argparse
from decimal import Decimal
from fractions import Fraction
from math import gcd, isqrt, lcm

from cycle_count_bound import (
    coprime_to_six_through, phase_point_profile, positive_gap_bounds,
    staying_prefix_counts, unit_log_bounds,
)


def phase_relaxation_witness(S: int, R: int, floor: int) -> tuple[Fraction, Fraction, int]:
    """Certify the mechanical witness without constructing its enormous numerator."""
    if not 3 <= floor or not 0 < R < S or gcd(S, R) != 1 or S < 3:
        raise ValueError("require B >= 3, a primitive pair with 0 < R < S, and S >= 3")
    gap = positive_gap_bounds(S, R)
    if gap is None or gap[1] >= 1:
        raise ValueError("require a certified gap in (0,1)")
    gap_lower, gap_upper, _, _ = gap
    # For g in (0,1), g < exp(g)-1 < g/(1-g).
    lower = Fraction(R, 6) * (1 - gap_upper) / gap_upper
    upper = Fraction(2 * R, 3) / ((1 - gap_upper) * gap_lower)
    profile = phase_point_profile(floor, R, gap_lower)
    if lower <= 4 * floor + 1 or upper >= profile[-1][0]:
        raise ValueError("mechanical height interval is outside the certified witness range")

    checked = 0
    for (first, _), (end, count) in zip(profile, profile[1:]):
        if lower < end and count < R:
            raise ValueError("cumulative capacity is too small for the witness")
        if end <= lower or first >= upper:
            continue
        width = end - first
        total = coprime_to_six_through(end - 1) - coprime_to_six_through(first - 1)
        if total < R:
            raise ValueError("band capacity is too small for the witness")
        # A nonempty cost class of any depth <= 7 contains at least
        # one residue. Verify the capacity formula for that lower limit
        # on its class size, using the largest modulus 3**8.
        for time, prefixes in staying_prefix_counts(floor, end - 1, width.bit_length() + 1):
            lifts = (width - 1) // (1 << time) + 1
            if prefixes * ((lifts - 1) // 3**8 + 1) < R:
                raise ValueError("inverse cost-class capacity is too small for the witness")
        checked += 1
    return lower, upper, checked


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
    if limit < 2:
        return []
    marked = bytearray(b"\x01") * (limit + 1)
    marked[:2] = b"\x00\x00"
    for prime in range(2, isqrt(limit) + 1):
        if marked[prime]:
            start = prime * prime
            marked[start::prime] = b"\x00" * ((limit - start) // prime + 1)
    return [prime for prime, marked_prime in enumerate(marked) if marked_prime]


def small_period_divisors(S: int, R: int, limit: int) -> list[int]:
    """Find prime divisors of D up through limit using modular powers."""
    return [
        prime for prime in primes_through(limit) if prime >= 5
        and pow(2, S % (prime - 1), prime) == pow(3, R % (prime - 1), prime)
    ]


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
    parser.add_argument("--phase-relaxation", type=int, nargs=3, metavar=("S", "R", "B"))
    args = parser.parse_args()
    if args.prime_cutoff is not None and args.prime_cutoff < 2:
        parser.error("the prime cutoff must be at least 2")
    if args.phase_relaxation:
        try:
            lower, upper, checked = phase_relaxation_witness(*args.phase_relaxation)
        except ValueError as error:
            parser.error(str(error))
        lower_approx = Decimal(lower.numerator) / Decimal(lower.denominator)
        upper_approx = Decimal(upper.numerator) / Decimal(upper.denominator)
        print(f"Mechanical odd values lie between about {lower_approx:.7g} and {upper_approx:.7g}.")
        print(f"Verified all capacity conditions in {checked} intersecting bands.")
        if args.prime_cutoff is not None:
            S, R, _ = args.phase_relaxation
            print(f"Prime divisors of D up to {args.prime_cutoff}: {small_period_divisors(S, R, args.prime_cutoff)}")
        return
    if args.upper_index < 1 or args.upper_index % 2 == 0:
        parser.error("the upper convergent index must be odd and positive")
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
