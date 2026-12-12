"""Rational enclosures for logarithms and positive Collatz cycle gaps."""

from fractions import Fraction


def unit_log_bounds(value: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Bound log(value) for 1 <= value <= 2 by the atanh series and its tail."""
    z = (value - 1) / (value + 1)
    z_squared = z * z
    power = z
    partial_sum = Fraction(0)
    for index in range(terms):
        partial_sum += power / (2 * index + 1)
        power *= z_squared
    lower = 2 * partial_sum
    remainder = 2 * power / ((2 * terms + 1) * (1 - z_squared))
    return lower, lower + remainder


def log_bounds(
    value: Fraction, terms: int, log_two: tuple[Fraction, Fraction]
) -> tuple[Fraction, Fraction]:
    """Scale a rational value >= 1 into [1, 2) before applying the series."""
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if value.numerator < value.denominator << exponent:
        exponent -= 1
    low, high = unit_log_bounds(value / (1 << exponent), terms)
    return low + exponent * log_two[0], high + exponent * log_two[1]


def positive_gap_bounds(
    total_steps: int, odd_steps: int, *, quadratic_error: bool = False,
) -> tuple[Fraction, Fraction, tuple[Fraction, Fraction], int] | None:
    """Enclose a positive gap, optionally to error at most its square."""
    terms = 24
    while True:
        log_two = unit_log_bounds(Fraction(2), terms)
        # log(3) = log(2) + log(3/2); use the shared log(2) only once.
        log_three_halves = unit_log_bounds(Fraction(3, 2), terms)
        gap_lower = (total_steps - odd_steps) * log_two[0] - odd_steps * log_three_halves[1]
        gap_upper = (total_steps - odd_steps) * log_two[1] - odd_steps * log_three_halves[0]
        if gap_upper <= 0:
            return None
        width = gap_upper - gap_lower
        if gap_lower > 0 and width * 2**16 <= gap_lower and (not quadratic_error or width <= gap_lower**2):
            return gap_lower, gap_upper, log_two, terms
        terms *= 2
