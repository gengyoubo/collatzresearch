"""Use D | c to constrain changes in the dyadic levels of a cycle.

Write S=g*s and R=g*r, with gcd(s,r)=1. Start at an odd minimum m.
Let P_i count the halvings before odd state i, b_i=floor(i*s/r), and
d_i=b_i-P_i. If the natural-log gap Lambda is below ln(2)/r, then
d_i>=0 because log_2(x_i/m)=i*s/r-P_i+eta_i with |eta_i|<=Lambda/ln(2).
For phase j=i*s mod r, put Q_j=sum(2**(-d_i)) over that phase.

Set D0=2**s-3**r, which divides D. With a*r+b*s=1, the modular unit
u=2**(-a)*3**(-b) satisfies u**r=1/2 and u**s=1/3 modulo D0. The
odd-step numerator identity gives c/3**(R-1) = sum(u**j*Q_j) mod D0.
For i_j=j*s**(-1) mod r use the real representative
    beta_j=2**floor(i_j*s/r) / 3**i_j
          = 2**(-j/r) * exp(i_j*Lambda/(g*r)).
Take beta_r=1/2. These beta_j decrease strictly, by the gap hypothesis.
The integer-cycle congruence, multiplied by 1-u and telescoped, requires
    J = Q_0 - Q_(r-1)/2 + sum(beta_j*(Q_j-Q_(j-1))) = 0 mod D0.
But J = sum(Q_j*(beta_j-beta_(j+1))) is positive and <= g/2.

Let T be the greatest i_j of a change in Q_j for 1<=j<r (or 0 if
there are none). If d_i <= H throughout the cycle, 2**(H+1)*3**T*J
is a positive integer multiple of D0, so
    D0 <= 2**H*g*3**T.
Since D0 > 3**r*Lambda/g, this forces a phase change close to the
end of the reduced index range whenever H and the gap are small.
The check uses logarithmic intervals and does not construct D0.
"""

import argparse
from fractions import Fraction
from math import gcd

from cycle_count_bound import log_bounds, positive_gap_bounds, unit_log_bounds


def phase_jump_window(total_steps: int, odd_steps: int, max_level: int) -> tuple[int, int]:
    """Return r and an upper bound on r-T for an integer cycle."""
    if not 0 < odd_steps < total_steps or max_level < 0:
        raise ValueError("require 0 < R < S and H >= 0")
    group_size = gcd(total_steps, odd_steps)
    reduced = odd_steps // group_size
    gap = positive_gap_bounds(total_steps, odd_steps)
    if gap is None:
        raise ValueError("require a positive gap")
    gap_lower, gap_upper, log_two, terms = gap
    if gap_upper * reduced >= log_two[0]:
        raise ValueError("the certified gap must be below ln(2)/r")
    inverse_gap_log = log_bounds(1 / gap_lower, terms, log_two)[1]
    group_log = log_bounds(Fraction(group_size), terms, log_two)[1]
    log_three_lower = log_two[0] + unit_log_bounds(Fraction(3, 2), terms)[0]
    upper = (max_level * log_two[1] + 2 * group_log + inverse_gap_log) / log_three_lower
    return reduced, min(reduced, upper.numerator // upper.denominator)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int, metavar="S")
    parser.add_argument("odd_steps", type=int, metavar="R")
    parser.add_argument("max_level", type=int, metavar="H")
    args = parser.parse_args()
    try:
        reduced, window = phase_jump_window(args.steps, args.odd_steps, args.max_level)
    except ValueError as error:
        parser.error(str(error))
    if window < reduced:
        print(f"A phase change must occur at a reduced odd index in [{reduced - window}, {reduced - 1}].")
    else:
        print("The window bound leaves every reduced odd index available.")


if __name__ == "__main__":
    main()
