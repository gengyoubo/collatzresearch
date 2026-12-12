"""Bound the G3.1 solution count via an interval around zero modulo D.

Let W = binom(S,R) and A(H) count words with circular distance from c(w)
to 0 modulo D at most H. Every integer-cycle word contributes to A(H).
Thus A(H) < S rules out a cycle of minimal period S, for any H >= 0 and
regardless of the factorization of D. Nonprimitive words are included, so
the count is an upper bound even when gcd(S,R) > 1.

Under the uniform residue model the interval has expected count
(2*H+1)*W/D for 2*H+1 <= D. By main_term_certificate.py, for q=S//7 >= 5000
we may take H=floor((32/31)**q/4) and still have expected count < 1.
This is a statement about the model. To obtain a certified exclusion we
compute A(H) exactly or need an independent upper bound on its discrepancy.

For a word uv split after m bits, with b odd bits in v,
    c(uv) = 3**b*c(u) + 2**m*c(v).
For fixed half-weights, sort the half-word residues for v. Each u then
requires just a circular interval query on that list. This enumerates only
half-words and does not allocate memory proportional to D.
"""

import argparse
from bisect import bisect_left, bisect_right
from itertools import combinations
from math import comb


def half_residues(
    steps: int, odds: int, multiplier: int, modulus: int
) -> list[int]:
    powers_two = [pow(2, index, modulus) for index in range(steps)]
    powers_three = [multiplier * pow(3, power, modulus) % modulus
                    for power in range(odds - 1, -1, -1)]
    coefficients = [[factor * p % modulus for p in powers_two] for factor in powers_three]
    return [sum(row[position] for row, position in zip(coefficients, positions)) % modulus
            for positions in combinations(range(steps), odds)]


def circular_count(values: list[int], modulus: int, center: int, radius: int) -> int:
    """Count entries within radius of center, where 2*radius+1 < modulus."""
    low, high = center - radius, center + radius
    if low < 0:
        return bisect_right(values, high) + len(values) - bisect_left(values, low + modulus)
    if high >= modulus:
        return len(values) - bisect_left(values, low) + bisect_right(values, high - modulus)
    return bisect_right(values, high) - bisect_left(values, low)


def interval_count(total_steps: int, odd_steps: int, radius: int) -> int:
    """Exactly count length-S, weight-R words within the given radius."""
    if not 0 < odd_steps < total_steps or radius < 0:
        raise ValueError("require 0 < R < S and radius >= 0")
    modulus = 2**total_steps - 3**odd_steps
    if modulus <= 0:
        raise ValueError("require D > 0")
    if 2 * radius + 1 >= modulus:
        return comb(total_steps, odd_steps)

    left_steps = total_steps // 2
    right_steps = total_steps - left_steps
    right_multiplier = pow(2, left_steps, modulus)
    total = 0
    for left_odds in range(max(0, odd_steps - right_steps), min(left_steps, odd_steps) + 1):
        right_odds = odd_steps - left_odds
        left_multiplier = pow(3, right_odds, modulus)
        left = half_residues(left_steps, left_odds, left_multiplier, modulus)
        right = half_residues(right_steps, right_odds, right_multiplier, modulus)
        # Sorting the shorter list also makes each binary search shallower.
        if len(right) > len(left):
            left, right = right, left
        right.sort()
        total += sum(circular_count(right, modulus, (-value) % modulus, radius) for value in left)
    return total


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("total_steps", type=int, metavar="S")
    parser.add_argument("odd_steps", type=int, metavar="R")
    parser.add_argument("--radius", type=int, required=True, metavar="H")
    args = parser.parse_args()
    S, R, H = args.total_steps, args.odd_steps, args.radius
    try:
        bound = interval_count(S, R, H)
    except ValueError as error:
        parser.error(str(error))
    D = 2**S - 3**R
    print(f"S={S}, R={R}, D={D}, H={H}: N <= A(H) = {bound}")
    if bound < S:
        print("Excluded by the residue interval bound.")


if __name__ == "__main__":
    main()
