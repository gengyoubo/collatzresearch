"""Exact obstruction to discarding negative Fourier contributions in G3.1.

For coprime S,R in the cone, let h count the numerators c(w) modulo D and
W = sum(h). The conjugate-paired Fourier sum gives
    N = W/D + (1/D) * sum_{t != 0} Re(hat h(t)).
Dropping negative real contributions gives the one-sided error P, the sum
of the positive real contributions divided by D. To certify a lower bound
on P, symmetrize b_j = h_j + h_{-j}, with real spectrum B = 2*Re(hat h).
Parseval and cyclic convolution give the nonzero-frequency moments
    A2 = D * sum_j b_j**2 - (2*W)**2,
    A4 = D * sum_j (b*b)_j**2 - (2*W)**4.
Hölder gives sum_{t != 0} abs(B_t) >= sqrt(A2**3 / A4). The signed sum of
the B_t is 2*(D*h[0] - W), hence at least -2*W. Their positive part is
half their absolute sum plus half their signed sum. Without assuming a
value of h[0], we obtain
    P >= (floor(sqrt(A2**3/A4)) - 2*W) / (4*D).

All moment calculations use integers. Exact convolution packs the entries
as digits with a base larger than the largest possible coefficient.
With --ball-dft, python-flint instead encloses the positive error directly
using a rigorous discrete Fourier transform in complex ball arithmetic.

A divisor d of D can be imposed before estimating the signed sum. The
histogram becomes h[::d], of length m = D/d, with its zero count unchanged.
Its Fourier coefficients are averages of the original coefficients at t,
t+m, ..., t+(d-1)*m, by orthogonality. The resulting upper bound on N is
the average of the positive parts, including the zero frequency. It cannot
increase upon grouping, since taking the positive part is convex.
"""

import argparse
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt


def numerator_histogram(total_steps: int, odd_steps: int, modulus: int) -> list[int]:
    coefficients = [[2**i * 3**j % modulus for i in range(total_steps)]
                    for j in range(odd_steps - 1, -1, -1)]
    counts = [0] * modulus
    for positions in combinations(range(total_steps), odd_steps):
        residue = sum(row[position] for row, position in zip(coefficients, positions)) % modulus
        counts[residue] += 1
    return counts


def cyclic_square_sum(counts: list[int], mass: int) -> int:
    """Return the sum of squared coefficients of the exact cyclic convolution."""
    width = ((mass * mass).bit_length() + 7) // 8
    modulus = len(counts)
    encoded = int.from_bytes(b"".join(value.to_bytes(width, "little") for value in counts), "little")
    product_bytes = memoryview((encoded * encoded).to_bytes(2 * modulus * width, "little"))

    total = 0
    for start in range(0, modulus * width, width):
        low = int.from_bytes(product_bytes[start:start + width], "little")
        high_start = start + modulus * width
        high = int.from_bytes(product_bytes[high_start:high_start + width], "little")
        total += (low + high) ** 2
    return total


def positive_error_lower_bound(counts: list[int], word_count: int) -> Fraction:
    modulus = len(counts)
    symmetric = [count + counts[-index] for index, count in enumerate(counts)]
    mass = 2 * word_count
    second = modulus * sum(count * count for count in symmetric) - mass**2
    if second == 0:
        return Fraction(0)
    fourth = modulus * cyclic_square_sum(symmetric, mass) - mass**4
    absolute_lower = isqrt(second**3 // fourth)
    return max(Fraction(0), Fraction(absolute_lower - mass, 4 * modulus))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("total_steps", type=int, metavar="S")
    parser.add_argument("odd_steps", type=int, metavar="R")
    parser.add_argument("--ball-dft", action="store_true", help="use python-flint's interval DFT")
    parser.add_argument("--divisor", type=int, default=1, metavar="d", help="impose d | c first")
    args = parser.parse_args()
    S, R = args.total_steps, args.odd_steps
    if not 0 < R < S or gcd(S, R) != 1:
        parser.error("require 0 < R < S and gcd(S,R) = 1, so all words are primitive")

    D = 2**S - 3**R
    if D <= 0 or 2**S * 3**R > 10**R:
        parser.error("require the G3.1 cone 3**R < 2**S and 2**S * 3**R <= 10**R")
    if args.divisor < 1 or D % args.divisor:
        parser.error("d must be a positive divisor of D")

    counts = numerator_histogram(S, R, D)
    all_words = comb(S, R)
    if sum(counts) != all_words:
        raise ArithmeticError("incomplete numerator histogram")
    counts = counts[::args.divisor]
    modulus = len(counts)
    words = sum(counts)
    main_term = Fraction(words, modulus)
    allowance = S - main_term
    print(f"S={S}, R={R}, D={D}, d={args.divisor}, N={counts[0]}")
    print(f"Allowed error < {allowance} (about {float(allowance):.6g})")

    if args.ball_dft:
        try:
            from flint import acb, arb, ctx
        except ImportError:
            parser.error("--ball-dft requires python-flint")
        with ctx.workprec(80):
            spectrum = acb.dft(counts)
            positive_error = sum((abs(term.real) + term.real for term in spectrum[1:]), arb(0)) / (2 * modulus)
            print(f"Positive Fourier error in {positive_error}")
            total_upper = positive_error + arb(main_term.numerator) / main_term.denominator
            print(f"Fourier bound on N in {total_upper}")
            if total_upper < S:
                print("Excluded by the Fourier count bound.")
            exceeds_allowance = total_upper >= S
    else:
        lower = positive_error_lower_bound(counts, words)
        print(f"Positive Fourier error >= {lower} (about {float(lower):.6g})")
        exceeds_allowance = lower >= allowance
    if exceeds_allowance:
        print("Discarding negative Fourier contributions cannot certify the required margin.")


if __name__ == "__main__":
    main()
