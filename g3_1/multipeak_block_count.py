"""Certify a count of minimal positive cycles at fixed S, R, and peak count."""

import argparse
from fractions import Fraction
from math import comb

from certified_cycle_logs import log_bounds, positive_gap_bounds, unit_log_bounds


def block_count_bound(total_steps: int, odd_steps: int, peaks: int) -> tuple[int, int]:
    """Return a certified missing block length in peaks and a bound on cycles."""
    even_steps = total_steps - odd_steps
    if not 1 <= peaks <= min(odd_steps, even_steps):
        return 0, 0

    gap = positive_gap_bounds(total_steps, odd_steps)
    if gap is None:
        return 0, 0

    gap_lower, _, log_two, terms = gap
    log_three_halves = unit_log_bounds(Fraction(3, 2), terms)
    if gap_lower >= 1:
        log_gap_lower = log_bounds(gap_lower, terms, log_two)[0]
    else:
        log_gap_lower = -log_bounds(1 / gap_lower, terms, log_two)[1]

    # D = 3**R * expm1(gap) >= 3**R * gap. Compare logarithms to
    # certify (2**E * 3**R)**missing <= D**peaks without forming the powers.
    log_d_lower = odd_steps * (log_two[0] + log_three_halves[0]) + log_gap_lower
    log_weight_upper = total_steps * log_two[1] + odd_steps * log_three_halves[1]
    missing = max(0, min(peaks - 1, peaks * log_d_lower // log_weight_upper))

    bound = comb(odd_steps - 1, peaks - 1) * comb(even_steps - 1, peaks - 1) // peaks
    if missing:
        recorded = peaks - missing
        bound = min(bound, comb(odd_steps - missing, recorded) * comb(even_steps - missing, recorded))
    return missing, bound


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("total_steps", type=int, metavar="S")
    parser.add_argument("odd_steps", type=int, metavar="R")
    parser.add_argument("peaks", type=int, metavar="M")
    args = parser.parse_args()
    if not 0 < args.odd_steps < args.total_steps or args.peaks < 1:
        parser.error("require 0 < R < S and M >= 1")
    missing, bound = block_count_bound(args.total_steps, args.odd_steps, args.peaks)
    print(f"Missing block: {missing} of {args.peaks} peaks")
    print(f"Minimum-period cycles: at most {bound}")


if __name__ == "__main__":
    main()
