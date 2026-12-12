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

Rotate the reduced time indices by any ell with phase j0=ell*s mod r.
From u**r=1/2, the shifted coefficients
    Q'_j = 2**floor((j+j0)/r)*Q_((j+j0) mod r)
still solve the congruence, after multiplying it by the unit u**(-j0).
They are positive, at most 2*g, and have denominators dividing 2**H.
The same certificate now gives a jump in the last w time indices, with
    w >= the largest integer strictly below
    ((H+1)*ln(2) + 2*ln(g) - ln(Lambda)) / ln(3).
These jumps are exactly changes in the original phase order if the
change at phase 0 is defined by 2*Q_0 != Q_(r-1). In particular every
cyclic time window of length w<r must meet this set of changes. A window
of length zero excludes the cycle. If h phase classes contain an index
with d_i>0, there are at most 2*h+1 changes, since Q_j=g in every other
class. Hence r <= (2*h+1)*w (also automatic when w>=r).

For Lambda<ln(2), the levels are >= -1. Choose k with k/r >
lambda/ln(2), where lambda=Lambda/g, and 1<=k<=r. Multiply by 1-u**k
instead: in the positive sum J_k use beta_j - beta_(j+k) with the
extension beta_(j+r)=beta_j/2. Positivity follows since each ratio of
the second term to the first is at most 2**(-k/r)*exp(lambda) < 1.
On expanding, the coefficient of beta_j is Q'_j-Q'_(j-k), with the
extension Q'_(j+r)=2*Q'_j. Thus an actual jump is again invariant under
rotation. There are at most k+2*h jumps, where h counts phase classes
with any nonzero level: away from these classes, the two coefficients
can only differ across the original cut (k positions).

Let n=1 when negative levels are possible and n=0 otherwise. Then
Q'_j<=2**(1+n)*g, and the differences in beta sum to
(beta_0+...+beta_(k-1))/2 <= k*exp(lambda)/2. Clearing denominators
as before gives D0 <= 2**(H+1+n)*g*k*exp(lambda)*3**T, with exp(lambda)
replaced by 1 for k=1. This gives the enlarged time window. A negative
level requires t_i >= 1-Lambda/ln(2), so at most floor(r*Lambda/ln(2))
phase classes can have one. The support bound includes these possible
classes, and the minimum cap includes their maximal reciprocal gain.

If the odd span is at most C, then d_i+t_i <= log_2(C)+Lambda/ln(2)
where t_i=(i*s mod r)/r. A phase with d_i>0 thus needs t_i at most
log_2(C)+Lambda/ln(2)-1. Its count and H are both bounded in terms of C,
so the window inequality gives an exact zero-count test for this span.

Without a span assumption, let L count the indices with d_i>0. When
S<=2*R, d_(i+1)-d_i <= 1, since the scheduled exponent is at most 2
and every actual odd transition uses at least one halving. From d_0=0,
the maximum H is at most L, and h<=L. Thus r <= (2*L+1)*w(L), which
gives a lower bound on L even for unbounded odd span. In the reciprocal
sum, each of these indices loses at least exp(Lambda)/4 from the upper
envelope exp(Lambda)*2**(-t_i). The integer minimum therefore satisfies
    3*m*Lambda < exp(Lambda)*(R/(2*ln(2)) + g/2 - L/4).
Here the grid bound follows by summing a decreasing function whose total
variation is 1/2. We use exp(Lambda) <= 1/(1-Lambda) for certification.

For the uniform asymptotic corollary, write lambda=Lambda/g and use
Bondareva, Luchin and Salikhov, Theorem 1 (mathnet.ru/eng/cheb619):
lambda > s**(-4.116201) for sufficiently large r. Since s<=2*r and
g*lambda < ln(2)/r, we have g=O(r**3.116201). The offset in the window
is (ln(g)-ln(lambda))/ln(3), so for H<=1 the window is at most 7*ln(r)
for sufficiently large r. If C <= 2**(1+1/(20*ln(r))), the allowed
phase count is at most r/(20*ln(r))+2. Then (2*h+1)*w <= 0.7*r+35*ln(r)
is below r. This excludes that span uniformly over every sufficiently
large r in the small-gap range. For bounded r the same gap condition
bounds g (there are finitely many reduced slopes), so the conclusion
also holds for all sufficiently large R. Without a span assumption,
w(L)=O(L+ln(r)); the support inequality gives L=Omega(sqrt(r)).

The enlarged window gives a wider uniform zero-count region. For
Lambda <= 1/(1000*ln(r)), H<=1 when C<=2**(1+1/(40*ln(r))) and r is
sufficiently large. The positive and negative phase counts give
h <= r/(40*ln(r)) + 2*r*Lambda/ln(2) + 1. Also k <=
1+r*Lambda/ln(2) and g=O(r**4.116201), so the enlarged window is at
most 9*ln(r) eventually. Then (k+2*h)*w <=
9*r*(1/20+5/(1000*ln(2))) + 27*ln(r) < r. Thus these spans are
excluded up to Lambda of order 1/ln(r), uniformly over the period pairs.
More generally, the unrestricted support bound has the shape
    r = O((L+1+r*Lambda)*(L+ln(r))).
For Lambda=O(1/sqrt(r)) this still forces L=Omega(sqrt(r)), since
L=o(sqrt(r)) would make the right-hand side o(r).
"""

import argparse
from fractions import Fraction
from math import gcd

from cycle_count_bound import log_bounds, positive_gap_bounds, unit_log_bounds


def phase_jump_data(
    total_steps: int, odd_steps: int, *, unit_shift: bool = True,
) -> tuple[int, Fraction, Fraction, Fraction, Fraction, int]:
    """Return r, lower ln(3), the window offset, and the gap interval and precision."""
    if not 0 < odd_steps < total_steps:
        raise ValueError("require 0 < R < S")
    group_size = gcd(total_steps, odd_steps)
    reduced = odd_steps // group_size
    gap = positive_gap_bounds(total_steps, odd_steps)
    if gap is None:
        raise ValueError("require a positive gap")
    gap_lower, gap_upper, log_two, terms = gap
    if gap_upper >= log_two[0]:
        raise ValueError("the certified gap must be below ln(2)")
    if unit_shift and gap_upper * reduced >= log_two[0]:
        raise ValueError("the certified gap must be below ln(2)/r")
    inverse_gap_log = log_bounds(1 / gap_lower, terms, log_two)[1]
    group_log = log_bounds(Fraction(group_size), terms, log_two)[1]
    log_three_lower = log_two[0] + unit_log_bounds(Fraction(3, 2), terms)[0]
    return (
        reduced, log_three_lower,
        (2 * group_log + inverse_gap_log) / log_three_lower,
        gap_lower, gap_upper, terms,
    )


def window_length(reduced: int, upper: Fraction) -> int:
    """Cap the window at r and retain only integers strictly below upper."""
    return min(reduced, (upper.numerator - 1) // upper.denominator)


def phase_jump_window(total_steps: int, odd_steps: int, max_level: int) -> tuple[int, int]:
    """Return r and the original window bound when starting at the minimum."""
    if max_level < 0:
        raise ValueError("require H >= 0")
    reduced, log_three_lower, offset, _, _, terms = phase_jump_data(total_steps, odd_steps)
    log_two_upper = unit_log_bounds(Fraction(2), terms)[1]
    return reduced, window_length(reduced, max_level * log_two_upper / log_three_lower + offset)


def phase_support_certificate(
    total_steps: int, odd_steps: int, span: Fraction | None = None,
) -> tuple[int, Fraction, bool]:
    """Return the minimum lifted-state count, strict minimum cap, and span exclusion."""
    if span is not None and span < 1:
        raise ValueError("require C >= 1")
    if total_steps > 2 * odd_steps:
        raise ValueError("require S <= 2R")
    reduced, log_three_lower, offset, gap_lower, gap_upper, terms = phase_jump_data(
        total_steps, odd_steps, unit_shift=False,
    )
    log_two = unit_log_bounds(Fraction(2), terms)
    group_size = odd_steps // reduced
    phase_slack = gap_upper / log_two[0]
    negative_phases = (reduced * phase_slack) // 1
    shift = (reduced * phase_slack / group_size) // 1 + 1
    slope = log_two[1] / log_three_lower
    offset += (1 + int(negative_phases > 0)) * slope
    if shift > 1:
        shift_log = log_bounds(Fraction(shift), terms, log_two)[1]
        offset += (shift_log + gap_upper / group_size) / log_three_lower

    first, last = 0, odd_steps + 1
    while first < last:
        middle = (first + last) // 2
        window = window_length(reduced, middle * slope + offset)
        if (2 * (middle + negative_phases) + shift) * window >= reduced:
            last = middle
        else:
            first = middle + 1
    minimum_support = first

    grid_sum = Fraction(odd_steps, 2) / log_two[0] + Fraction(odd_steps, 2 * reduced)
    grid_sum += group_size * negative_phases
    minimum_cap = (grid_sum - Fraction(minimum_support, 4)) / (3 * gap_lower * (1 - gap_upper))

    excluded = minimum_support > odd_steps
    if span is not None:
        span_level = (log_bounds(span, terms, log_two)[1] + gap_upper) / log_two[0]
        max_level = span_level // 1
        positive_phases = max(0, (reduced * (span_level - 1)) // 1 + 1)
        allowed = min(reduced, negative_phases + positive_phases)
        window = window_length(reduced, max_level * slope + offset)
        excluded |= (2 * allowed + shift) * window < reduced
    return minimum_support, minimum_cap, excluded


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int, metavar="S")
    parser.add_argument("odd_steps", type=int, metavar="R")
    parser.add_argument("max_level", type=int, nargs="?", metavar="H")
    parser.add_argument("--span", type=Fraction, metavar="C")
    parser.add_argument("--min-value", type=int, default=3, metavar="B")
    args = parser.parse_args()
    if args.min_value < 3:
        parser.error("require B >= 3")
    try:
        if args.max_level is not None:
            reduced, window = phase_jump_window(args.steps, args.odd_steps, args.max_level)
            if window == 0:
                print("Excluded by the unrotated phase-jump window.")
            elif window < reduced:
                print(f"A phase change must occur at a reduced odd index in [{reduced - window}, {reduced - 1}].")
            else:
                print("The window bound leaves every reduced odd index available.")
            if args.span is None:
                return
        support, minimum_cap, excluded = phase_support_certificate(args.steps, args.odd_steps, args.span)
    except ValueError as error:
        parser.error(str(error))
    largest_minimum = (minimum_cap.numerator - 1) // minimum_cap.denominator
    print(f"At least {support} odd states have d_i > 0. The minimum is at most {largest_minimum}.")
    if args.min_value > largest_minimum:
        print(f"N=0 for cycles with minimum >= {args.min_value}.")
    elif excluded:
        print(f"N=0 for cycles with odd span at most {args.span}." if args.span else "N=0.")


if __name__ == "__main__":
    main()
