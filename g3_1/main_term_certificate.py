"""Certify the G3.1 main term on the full cone 3**R < 2**S <= (10/3)**R.

The only external input is the Rhin bound as stated in the proof of Lemma
2.2(i) of Lagarias, Ternary Expansions of Powers of 2 (JLMS, 2009):
    |S*ln(2) - R*ln(3)| > 1/(484*R**13.3), for R >= 1.
https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135390/jlms0562.pdf?sequence=1#page=10

On the cone, R < S and S < 7*R/4 because (10/3)**4 < 2**7. Apply the
binomial theorem at 4/3 and use R > 4*S/7:
    binom(S,R)/2**S <= (7/6)**S*(3/4)**R
                    <= ((7/6)**7*(3/4)**4)**(S/7).
With gap = S*ln(2) - R*ln(3) > 0, exp(gap) > 1 + gap and Rhin give
    (2**S - 3**R)/2**S > gap/(1+gap) > 1/(485*S**14).
Putting q = S//7, the main term is thus less than 485*S**14*(15/16)**q.
The script checks that this is less than (31/32)**q for all q >= 5000,
using one integer comparison and the monotonicity of the successive ratio.

In the remaining range, only the largest R with 3**R < 2**S needs exact
checking. Every smaller R has D > (2/3)*2**S and binom(S,R) <= 2**S/2,
so its main term is below 3/4 and M/S < 3/8 for S >= 2. The binomial bound
follows by induction from Pascal's rule. S = 1 has no cone points.
"""

from fractions import Fraction
from typing import Iterator


TAIL_BLOCK = 5000
TAIL_START = 7 * TAIL_BLOCK


def certify_tail() -> None:
    """Check the rational comparisons used in the unbounded tail proof."""
    tilt = Fraction(7, 6) ** 7 * Fraction(3, 4) ** 4
    q = TAIL_BLOCK
    if not (
        10**4 < 2**7 * 3**4
        and tilt < Fraction(15, 16)
        and 485 * (7 * (q + 1)) ** 14 * 30**q < 31**q
        and 30 * (q + 2) ** 14 < 31 * (q + 1) ** 14
    ):
        raise ArithmeticError("the exact tail checks failed")


def cone_frontier(max_steps: int) -> Iterator[tuple[int, int, int, int]]:
    """Yield (S, R, binom(S,R), D) at the largest possible R for each S."""
    power_two = power_three = power_ten = word_count = 1
    odd_steps = 0
    for total_steps in range(1, max_steps + 1):
        power_two *= 2
        # R can increase by at most one because 2 < 3.
        if 3 * power_three < power_two:
            odd_steps += 1
            power_three *= 3
            power_ten *= 10
            word_count = word_count * total_steps // odd_steps
        else:
            word_count = word_count * total_steps // (total_steps - odd_steps)

        if power_two * power_three <= power_ten:
            yield total_steps, odd_steps, word_count, power_two - power_three


def main() -> None:
    certify_tail()
    best_words, best_denominator = 0, 1
    best_steps = best_odds = 0
    main_at_least_one = []
    for S, R, words, D in cone_frontier(TAIL_START - 1):
        denominator = S * D
        if words * best_denominator > best_words * denominator:
            best_words, best_denominator = words, denominator
            best_steps, best_odds = S, R
        if words >= D:
            main_at_least_one.append((S, R))

    ratio = Fraction(best_words, best_denominator)
    # The non-frontier points and the entire tail cannot exceed this case.
    if ratio <= Fraction(3, 8):
        raise ArithmeticError("frontier maximum does not dominate the outer bounds")
    print(f"Global maximum of M/S: {ratio} at (S,R)=({best_steps},{best_odds})")
    print(f"All pairs with M >= 1: {main_at_least_one}")
    print(f"For every S >= {TAIL_START}: M < (31/32) ** (S//7)")


if __name__ == "__main__":
    main()
