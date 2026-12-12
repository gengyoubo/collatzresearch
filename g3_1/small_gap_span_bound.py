"""Count possible cycle minima under a bound on the span of odd values.

Let x_i be the successive odd values, starting at the minimum m, and
P_i the number of halvings before x_i. Put e = (S*ln(2)-R*ln(3))/ln(2).
By the product identity, log_2(x_i/m) = i*S/R - P_i + eta_i, where
eta_i is the partial sum of log_2(1+1/(3*x_j)) minus i*e/R. Thus
|eta_i| <= e. If m <= x_i <= C*m, this restricts P_i to a short
integer interval. We impose the exact affine bounds and the congruence
that x_i is odd for each remaining prefix. A primitive cycle contributes
one eligible minimum and S words. An empty prefix search excludes the
subclass in which max(x_i) <= C*m.

The span also gives a lower bound on m. Write L=log_2(C) and d_i as
below. Then d_i<=floor(L+e-t_i). The reciprocal envelope from below is
    m/x_i >= exp(-gap) * 2**(-t_i-floor(L+e-t_i)).
The function after exp(-gap) has integral exp(-gap)/(C*ln(2)) over
[0,1), with total variation at most 2. The phases t_i are the uniform
r-point grid, each repeated g times, so its grid average is at least
its integral minus 2/r. Combine this with
    (3*m+1)*gap >= sum(m/x_i)
from log(1+u)>=u/(1+u), then use exp(-gap)>=1-gap for the rational bound.

There is also an analytic obstruction when e < 1/r, where g=gcd(S,R),
s=S/g and r=R/g. Write b_i=floor(i*s/r), t_i=i*s/r-b_i and d_i=b_i-P_i.
Then d_i>=0 since t_i+eta_i<1. If log_2(C)<1+q/r-e with q<=r, then
d_i<=1, and d_i=1 is possible only for the q phase classes t_i<q/r.

For g=1 take q=1. The only such index is 0, where d_0=0, so the odd
positions are exactly b_i. This is the upper mechanical parity word
with intercept (S-1)/S. MechanicalWord.lean proves this word has full
denominator D at coprime slope. For S>=3, D>1 since 3**R is never 7 mod 8.

For g>1 take q=min(3,r) and fold the block starts to y_j=x_(jr)/2**d_(jr).
The r-step affine identity gives y_(j+1)=a*y_j+A_j, with a=3**r/2**s
and A_j=sum(3**(r-1-i)*2**(b_i-s-d_(jr+i)), 0<=i<r). Only the q phase
classes can vary. Each coefficient before the factor 2**(-d) is less
than 1/3, so max(A_j)-min(A_j)<1/2. A periodic orbit of this recurrence
lies between min(A_j)/(1-a) and max(A_j)/(1-a), as is seen at its own
minimum and maximum. Hence successive y_j differ by less than 1/2.
Each y_j is in (1/2)*Z, so all are equal to y_0=m. The x_(jr) are odd
and therefore also equal to m, contradicting the minimal period.
"""

import argparse
from fractions import Fraction
from math import gcd

from cycle_count_bound import cycle_minimum_upper_limit, log_bounds, positive_gap_bounds


def prefix_minima_bound(
    total_steps: int, odd_steps: int, floor: int, ratio: Fraction, depth: int,
    *, max_nodes: int = 1_000_000,
) -> tuple[int, int]:
    """Return the upper bound on minima and the verified odd prefix depth."""
    if floor < 3 or ratio < 1 or depth < 0 or max_nodes < 1:
        raise ValueError("require B >= 3, C >= 1, depth >= 0 and max_nodes >= 1")
    if not 0 < odd_steps < total_steps:
        return 0, 0
    gap = positive_gap_bounds(total_steps, odd_steps)
    if gap is None:
        return 0, 0
    gap_lower, gap_upper, log_two, terms = gap
    grid_size = odd_steps // gcd(total_steps, odd_steps)
    min_cap = cycle_minimum_upper_limit(odd_steps, grid_size, gap_lower, log_two[0])
    ceiling = (min_cap.numerator - 1) // min_cap.denominator
    if gap_upper < 1:
        decay = 1 - gap_upper
        reciprocal_floor = decay * (decay / (ratio * log_two[1]) - Fraction(2, grid_size))
        minimum_floor = (odd_steps * reciprocal_floor / gap_upper - 1) / 3
        floor = max(floor, -((-minimum_floor) // 1))
    if ceiling < floor:
        return 0, 0

    gap_two_upper = gap_upper / log_two[0]
    log_ratio_upper = log_bounds(ratio, terms, log_two)[1] / log_two[0]
    numerator, denominator = ratio.numerator, ratio.denominator
    # A prefix represents x_i = (3**i*m + offset) / 2**halvings.
    pending = [(0, 0, floor, ceiling)]
    survivors = count_odd_unit_progression(floor, ceiling, 1, 2)
    factor = 1
    depth = min(depth, odd_steps)
    for index in range(1, depth + 1):
        factor *= 3
        projected = Fraction(index * total_steps, odd_steps)
        first = max(index, -((gap_two_upper + log_ratio_upper - projected) // 1))
        last = min(total_steps - (odd_steps - index), (projected + gap_two_upper) // 1)
        if index == odd_steps:
            first = total_steps

        branches = []
        for halvings in range(first, last + 1):
            divisor = 1 << halvings
            span_factor = numerator * divisor - denominator * factor
            if span_factor > 0:
                inverse = pow(factor, -1, 2 * divisor)
                branches.append((halvings, divisor, span_factor, inverse))

        following = []
        next_survivors = 0
        for previous, offset, low, high in pending:
            next_offset = 3 * offset + (1 << previous)
            for halvings, divisor, span_factor, inverse in branches:
                if halvings <= previous:
                    continue
                lower = max(low, -((-next_offset * denominator) // span_factor))
                upper = high
                if divisor > factor:
                    upper = min(upper, next_offset // (divisor - factor))
                    if index == odd_steps:
                        lower = max(lower, -((-next_offset) // (divisor - factor)))
                residue = ((divisor - next_offset) * inverse) % (2 * divisor)
                count = count_odd_unit_progression(lower, upper, residue, 2 * divisor)
                if count:
                    following.append((halvings, next_offset, lower, upper))
                    next_survivors += count
                    if len(following) > max_nodes:
                        return survivors, index - 1
        survivors = next_survivors
        if not survivors:
            return 0, index
        pending = following
    return survivors, depth


def count_odd_unit_progression(lower: int, upper: int, residue: int, modulus: int) -> int:
    """Count values of an odd residue class modulo a power of 2, omitting multiples of 3."""
    first = -((residue - lower) // modulus)
    last = (upper - residue) // modulus
    excluded = (-residue * modulus) % 3
    rejected = (last - excluded) // 3 - (first - 1 - excluded) // 3
    return max(0, last - first + 1 - rejected)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int, metavar="S")
    parser.add_argument("odd_steps", type=int, metavar="R")
    parser.add_argument("ratio", type=Fraction, metavar="C")
    parser.add_argument("--min-value", type=int, default=3, metavar="B")
    parser.add_argument("--depth", type=int, default=64, metavar="ODD_STEPS")
    parser.add_argument("--max-nodes", type=int, default=1_000_000)
    args = parser.parse_args()
    try:
        count, depth = prefix_minima_bound(
            args.steps, args.odd_steps, args.min_value, args.ratio, args.depth, max_nodes=args.max_nodes,
        )
    except ValueError as error:
        parser.error(str(error))
    print(f"Odd span <= {args.ratio}, minimum >= {args.min_value}")
    print(f"After {depth} odd steps: at most {count} minima and {count * args.steps} words in this subclass.")


if __name__ == "__main__":
    main()
