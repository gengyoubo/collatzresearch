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

For the full modulus D, keep all R terms, with q_i=2**(-d_i),
t_i=(i*s mod r)/r and beta_i=2**b_i/3**i=2**(-t_i)*exp(i*Lambda/R).
Then sum(q_i*beta_i)=c/3**(R-1)=0 mod D. Extend time indices cyclically
for q, t and beta (beta_(i+R)=beta_i modulo D). Choose k with
k/r > Lambda/(g*ln(2)) and 1<=k<=r. For k<r choose 1<=h<r with
h*s=k mod r and take mu=2**b_h/3**h. For k=r take h=0 and mu=1/2.
Set I_i=floor(t_i+k/r). Then mu*beta_i = 2**(-I_i)*beta_(i+h) mod D.
With the real representatives on [0,R), the ratio of the right-hand
side to beta_i is at most 2**(-k/r)*exp(Lambda*h/R)<1 for k<r, and
is 1/2 for k=r. Thus multiplying by 1-mu gives the positive sum
    J = sum(q_i*(beta_i-2**(-I_i)*beta_(i+h))) = 0 mod D.
The expanded coefficient at i is q_i-2**(-I_(i-h))*q_(i-h). A nonzero
coefficient is a jump. At most g*k+2*L+2*U coefficients are nonzero,
where L and U count positive and negative levels respectively. Away
from those levels and their shifts, a jump requires I_(i-h)=1.

After a rotation by ell, replace q_i with q'_i=2**F_i*q_(ell+i),
where F_i=floor(t_i+t_ell). The original congruence is multiplied by
beta_ell**(-1), so it is still zero. Each expanded coefficient is
2**F_i times the original coefficient at ell+i: this follows from
I_(i-h)+F_i = F_(i-h)+I_(ell+i-h). Let T be the last nonzero
coefficient in the rotated time order. When Lambda<ln(2), d_i>=-1;
write n=1 if negative levels are possible and n=0 otherwise. Then
q'_i<=2**(1+n). The unweighted beta differences sum to half the
sum of beta_i at the g*k entries in the first k phase classes, so
J <= 2**n*g*k*exp(Lambda). For g=k=1 only beta_0=1 occurs in this sum.

If S<=2R, the scheduled exponent is at most 2 and the actual exponent
is at least 1. Therefore d_(i+1)<=d_i+1, including across the end.
In the rotation by ell, the two denominators at i have binary exponents
at most d_ell+i and d_(ell-h)+i+1, using the growth bound and I<=1.
The numerator 2**b_i cancels at least i of those powers of 2. Hence
2**A*3**T clears J, where A=max(0,d_ell,d_(ell-h)+1). In particular,
A<=1 at all but at most 2*L rotations. Clearing also works with
A=H+1 for H=max(d_i). Since D>3**R*Lambda, we get
    R-T < (A*ln(2) + n*ln(2) + ln(g*k) - ln(Lambda) + Lambda)/ln(3).
Let w(H) be the integer window from using A=H+1 (omit the last
Lambda when g=k=1). At least R-2*L rotations have a jump in their
last w(0) positions. Each jump covers at most w(0) such rotations.
Consequently the exact support bounds are
    R <= 2*L + (g*k+2*L+2*U)*w(0),
    R <= (g*k+2*L+2*U)*w(H).
They hold also if a window is zero or is capped at R. The second
inequality may use H<=L, since d_0=0 and levels increase by at most one.

At most floor(r*Lambda/ln(2)) phases can have negative levels, because
they require t_i >= 1-Lambda/ln(2). For an odd span C, positive levels
require t_i <= log_2(C)+Lambda/ln(2)-1, which also bounds H. These
conditions give a zero-count test under a span hypothesis. Without
any span hypothesis the reciprocal envelope gives
    3*m*Lambda < exp(Lambda)*(R/(2*ln(2)) + g/2 + U - L/4).
Each positive level loses at least exp(Lambda)/4 from the envelope
exp(Lambda)*2**(-t_i), each negative one adds at most exp(Lambda), and
each of the g grids has sum at most r/(2*ln(2))+1/2. This gives a
zero-count test for any independently known lower bound on m.

Uniform asymptotics: use Bondareva, Luchin and Salikhov, Theorem 1
(mathnet.ru/eng/cheb619), to get Lambda/g > s**(-4.116201) for
sufficiently large r. Since k<=r, w(H)<=5*ln(r) eventually for H<=1.
For Lambda<=1/(1000*ln(r)),
    (g*k+2*U)*w(0) <= 5*g*ln(r)+15*R/(1000*ln(2)) < R/4
eventually. Since 2*(w(0)+1)<=12*ln(r), this proves
L >= R/(16*ln(r)) for sufficiently large r, uniformly over g and the
odd span. All these L states satisfy x_i >= 2*m*exp(-Lambda).
Inserting this into the minimum cap gives, for sufficiently large r,
    3*m*Lambda/R < 1/(2*ln(2)) - 1/(100*ln(r)).
Indeed U/R<=Lambda/ln(2), g/R=1/r, and exp(Lambda)<=1+2*Lambda.
The loss 1/(64*ln(r)) dominates the extra terms, whose sum is at
most (1/(500*ln(2))+o(1))/ln(r).
Also C<=2**(1+1/(20*ln(r))) gives H<=1 and
    (g*k+2*L+2*U)*w(1) <= 15*g*ln(r) + R*(1/2+25/(1000*ln(2))) < R.
Thus the count is zero in that span. Bounded r permits only finitely
many S,R in the gap range, since every reduced slope has positive gap.

Counting cycles from integer level windows. For a start with d_i<=0,
record its next n=h+1 levels, including the starting one. Two starts
at the same reduced phase with the same record have the same next h
halving exponents. The affine formula for the odd iterates then gives
2**h | (x-y), using the stronger modulus of all accumulated halvings
and the unit 3**h. Across all cycles, such starts have x <
2*R/(3*Lambda*(1-Lambda)), by m<R/(3*Lambda). Within a single cycle,
equal records have the same starting d and phase, and their distance
is at most 2*m*(exp(Lambda)-exp(-Lambda)) < 4*R/(3*(1-Lambda)).
Choose 2**h at least the corresponding range bound. At each phase,
distinct odd starts must then have distinct records.

There are at most binom(n,j)*8**j records with j nonzero levels and
nonpositive start. For a positive run of length k, its first level is
1. Append a zero at its end and express each of the k changes by the
nonnegative drop 1+d_i-d_(i+1). These drops sum to k+1, giving at most
binom(2*k,k-1)<=4**k choices. Choose the nonzero positions and their
signs; a negative level is always -1. If negatives cannot occur, 4**j
suffices in place of 8**j.

A shorter record can use the accumulated scheduled halvings. If d_- is
1 when a negative level is possible and 0 otherwise, a record with j
nonzero entries has d_start >= -d_- and d_end <= j. Its accumulated
halvings are at least floor(h*S/R)-d_--j. Choose h so a power of two
with exponent floor(h*S/R)-d_- exceeds the range bound. The spacing
then permits at most 2**j starts per record, so double the branching
bound in the capacity calculation for this shorter length.

With K cycles, let L be an upper bound on each cycle's positive count,
and U an upper bound on its negative count. There are at least K*(R-L)
records at nonpositive starts. Counting each occurrence of a nonzero
level in all windows gives total cost at most n*K*(L+U). If v_j is the
record capacity of cost j at one phase, then pricing each nonpositive
start at a and using the available discounts yields
    K*(a*(R-L)-n*(L+U)) <= r*sum((a-j)*v_j for j<a).
We test a=1,...,n+1. The reciprocal estimate bounds L strictly by
4*(R/(2*ln(2))+g/2+U-3*B*Lambda*exp(-Lambda)) when all minima are >=B.
Using both window lengths lets the same inequality rule out individual
cycles on a highly repeated reduced slope and bound K across cycles.

Across cycles we can group starts by scheduled halving exponents instead
of exact phase. At phase theta, the cumulative schedule through j odd
steps is floor(theta+j*S/R). For j<=h these h functions partition the
initial phase interval into at most h+1 cells, including on the discrete
phase grid. Starts within a cell with the same level record have the same
actual halving exponents, so the earlier across-cycle range and residue
spacing apply unchanged. This replaces r in the pricing inequality by
min(r,h+1). The narrower within-cycle range still uses exact phases.

For a record read backwards across h odd transitions, two identical
actual exponent sequences imply 3**h | (x-y) for the two ending states:
subtract the identities 2**P*x=3**h*previous_x+c. Restrict both ends to
nonpositive levels and take 3**h greater than the end-state range. This
keeps at least K*(R-2*L) records and needs no 2**j multiplicity factor.
The same phase groups and price test apply with that number of records.

For a sharper backward price, split the schedule cells at the negative
phase thresholds as well. There are O(n) cells. Each positive run in a
record with nonpositive endpoints must start at 1 after a scheduled
exponent 2. Write a_i for the scheduled exponent minus 1, and r_i for
the actual exponent minus 1. Inside a k-entry positive run, the k-1
values r_i are nonnegative and sum to at most the sum of the a_i.
If S/R<=317/200 and v=k-1, this sum is at most ceil(117*v/200).
The number of interiors is at most binom(v+ceil(117*v/200),v)<=3**v.
For v<24 check the integer inequalities directly. For v>=24, the
generating function at 1/3 bounds the binomial by
3*(3/2)**v * 3**(117*v/200) <= 3**v, using
3**117 < (191/100)**200 and 3*(191/200)**24 < 1.

If a cell has t eligible openings and u negative slots, the count of
records by positive cost is bounded coefficientwise by
    2**u * (1 + z/(1-3*z))**t.
Select openings and their positive lengths, ignoring overlaps, then
select negative positions. At most one end point in the permitted
range can realize any fixed record in a cell by the 3-adic spacing.
For K cycles with positive counts L_tot in total, at least K*R-2*L_tot
records have both endpoints nonpositive, and their total cost is at
most n*L_tot. Thus at price a the aggregate discount C_a gives
    a*K*R - (2*a+n)*L_tot <= C_a.
This prices all cycles of the period pair, without a span hypothesis.

The reciprocal loss is larger at a positive opening. Its phase is less
than S/R-1, since the preceding scheduled exponent is 2, so it loses
at least 2**(-S/R)=exp(-Lambda/R)/3. Other positive positions lose at
least 1/4, in the same envelope after factoring out exp(Lambda).
If M counts positive openings, the loss is at least
exp(-Lambda/R)*(3*L+M)/12. Use cost W=3*L+M for the second price table,
so a run of length k costs 3*k+1. Its generating factor becomes
(1+z**4/(1-3*z**3))**t. The usable records number at least
K*R-2*W_tot/3 and their total cost is at most n*W_tot.

For the asymptotic consequence, let alpha=log_2(3) and gamma=4.116201
as in the BLS bound. With end values bounded by O(R/Lambda), the record
length is at most ((1+gamma)/alpha)*log_2(R)+O(1). The summable total
gap gives Lambda=o(1) uniformly for actual cycles as R tends to infinity.
In particular S/R tends to alpha and the fraction of eligible negative
slots is o(1) uniformly in each record: for any fixed q, positions in
a block of q have phases separated by a positive constant once S/R
is close to alpha, so the shrinking negative interval hits at most
one position per block. Also t<=(117/200)*n+1.
At z=1/14, the records with at most 3*n/50 positive levels number at most
    O(n)*2**o(n)*(12/11)**((117/200)*n+1)*14**(3*n/50) = o(R).
Indeed log_2(12/11)<13/100 and log_2(14)<77/20 give exponent at most
0.30705 per entry, below alpha/(1+gamma). It follows that
L_tot >= (3/56)*(K*R-o(R)). For the weighted count take z=1/2, with
1+z**4/(1-3*z**3)=11/10. Since log_2(11/10)<7/50, the windows with
weighted cost <=9*n/40 also number o(R): the exponent per entry is
at most (117/200)*(7/50)+9/40=0.3069. The window inequality gives
W_tot >= (9/46)*(K*R-o(R)). In the reciprocal bound the negative
fraction and the grid endpoint correction tend to zero (r tends to
infinity). Allowing for the vanishing corrections to the lost
reciprocal weight 3/184 proves, for all sufficiently large R and
uniformly in the odd span,
    3*m*Lambda/R < 1/(2*ln(2))-1/64.

The span test can also group schedules. If C bounds the span, each
level is between ceil(-theta-delta) and floor(log_2(C)+delta-theta),
where delta=Lambda/ln(2). Partition the initial phase by scheduled
exponents and by the endpoints of these level intervals over the
whole record. At most O(h) cells suffice. Using the bounded final
level instead of the cost j in the modulus makes each admissible
record unique in its cell. Thus the sum of the products of allowed
level counts over the cells, divided by R, bounds the number of cycles.

For C<=2**(1+rho) with 0<=rho<1 and Lambda=o(1), every level is in
{-1,0,1}. The phases allowing 1 or -1 lie in intervals of combined
length rho+o(1).
Uniformly over the initial phase, a record of length n contains at most
(rho+o(1))*n points in those intervals. Indeed, for each fixed nonzero
integer l the normalized geometric sum of exp(2*pi*i*l*j*S/R) tends to
zero, since S/R tends to the irrational log_2(3). Trigonometric majorants
of the two limiting intervals give the stated uniform frequency bound.
Write alpha=log_2(3) and gamma=4.116201. With the bounded final level,
n<=((1+gamma)/alpha+o(1))*log_2(R). Thus the O(n) cells admit at most
R**((1+gamma)*rho/alpha+o(1)) total starts. A cycle needs R starts, so
any fixed span C below 2**(1+alpha/(1+gamma)) is excluded for sufficiently
large R. In particular C=2**(13/10) is excluded. On any family with
Lambda bounded below by a positive constant times R**(-a), the same
estimate uses a in place of gamma. Outside the closest upper Farey
ray of order r, Lambda>=ln(2)/r>=ln(2)/R (global_cycle_bound.py), so
any fixed span below 2*sqrt(3) is excluded there for large R.

The backward count also forces a positive fraction of points above any
fixed C below that span threshold, even in cycles of unrestricted span.
For 2<=C<4, mark levels exceeding floor(log_2(C)+delta-theta). Each marked
point exceeds C*m. When log_2(C)+delta<2, unmarked levels are at most 1.
Restrict both endpoints of each backward record to unmarked levels; the
ending value is then below 4*m*exp(Lambda). A marked run of length k
starts at 1 or 2 since levels rise by at most one. Prepending a 1 turns
it into a positive run of length k+1, so there are at most 4**(k+1)
choices, hence at most 16**j choices across j marked positions.

In each phase cell ordinary levels contribute a factor at most
2**((rho+o(1))*n), with rho=log_2(C)-1. The backward residue count
then bounds records with j<=epsilon*n marks by
    O(n)*2**((rho+o(1))*n)*(1+16*z)**n*z**(-epsilon*n),
for any z in (0,1). If rho<alpha/(1+gamma), first choose z small, then
epsilon small to make this o(R). The at least K*R-2*E_tot usable records
have total cost <=n*E_tot, where E_tot counts marked points. It follows
that E_tot is at least a positive
constant times K*R. For C=9/4 take z=2**(-10), epsilon=1/100:
rho<9/50 and log_2(1+16*z)<=3/128 give o(R), so eventually at least
R/104 points per cycle exceed (9/4)*m. The same density conclusion
extends to every fixed C<2*sqrt(3) off the closest upper Farey ray.
"""

import argparse
from collections.abc import Iterator
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd

from certified_cycle_logs import log_bounds, positive_gap_bounds, unit_log_bounds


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
        ((2 if unit_shift else 1) * group_log + inverse_gap_log) / log_three_lower,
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


def phase_choice_products(
    total_steps: int, odd_steps: int, depth: int,
    span_level: Fraction, phase_slack: Fraction,
) -> Iterator[int]:
    """Yield the products of ordinary level choices in all occupied phase cells."""
    reduced = odd_steps // gcd(total_steps, odd_steps)
    negative = int(reduced * phase_slack >= 1)
    schedule = Fraction(total_steps, odd_steps)
    shifts = [(i * schedule) % 1 for i in range(depth + 1)]
    boundaries = {Fraction(0), Fraction(1)}
    for shift in shifts:
        boundaries.add((-shift) % 1)
        boundaries.add((span_level - shift) % 1)
        if negative:
            boundaries.add((1 - phase_slack - shift) % 1)

    def records(phase: Fraction) -> int:
        choices = 1
        for shift in shifts:
            local_phase = (phase + shift) % 1
            lowest = -int(negative and local_phase >= 1 - phase_slack)
            highest = (span_level - local_phase) // 1
            if highest < lowest:
                return 0
            choices *= highest - lowest + 1
        return choices

    ordered = sorted(boundaries)
    for left, right in zip(ordered, ordered[1:]):
        scaled = reduced * left
        if scaled.denominator == 1:
            yield records(left)
        first_inside = Fraction(scaled // 1 + 1, reduced)
        if first_inside < right:
            yield records(first_inside)


def bounded_span_record_count(
    total_steps: int, odd_steps: int, value_range: Fraction,
    span_level: Fraction, phase_slack: Fraction,
) -> int:
    """Bound cycles by grouping their complete level records over phase cells."""
    reduced = odd_steps // gcd(total_steps, odd_steps)
    negative = int(reduced * phase_slack >= 1)
    max_level = span_level // 1
    bits = (value_range.numerator // value_range.denominator).bit_length()
    required = (bits + max_level + negative) * odd_steps
    depth = (required + total_steps - 1) // total_steps
    return sum(phase_choice_products(total_steps, odd_steps, depth, span_level, phase_slack)) // odd_steps


def backward_record_length(value_range: Fraction) -> int:
    """Choose h+1 so two integers at distance below value_range cannot agree mod 3**h."""
    target = value_range.numerator // value_range.denominator
    first, last = 0, target.bit_length()
    while first < last:
        middle = (first + last) // 2
        if 3**middle > target:
            last = middle
        else:
            first = middle + 1
    return first + 1


def record_prices(length: int, branching: int) -> Iterator[tuple[int, int, int]]:
    """Yield each price, its cumulative capacity, and its discounted cost."""
    patterns, capacity, discount = 1, 0, 0
    for price in range(1, length + 2):
        capacity += patterns
        discount += capacity
        yield price, capacity, discount
        patterns = patterns * branching * (length + 1 - price) // price


@lru_cache(maxsize=32)
def scheduled_lift_prices(
    total_steps: int, odd_steps: int, length: int, phase_slack: Fraction, *, weighted: bool = False,
) -> tuple[tuple[int, int, int], ...]:
    """Price backward records with two nonpositive endpoints, across all phases."""
    if not odd_steps < total_steps or 200 * total_steps > 317 * odd_steps:
        raise ValueError("require 1 < S/R <= 317/200")
    group_size = gcd(total_steps, odd_steps)
    reduced = odd_steps // group_size
    scheduled = total_steps // group_size
    shifts = [(i * scheduled) % reduced for i in range(length)]
    negative_start = reduced - (reduced * phase_slack) // 1
    boundaries = {(-shift) % reduced for shift in shifts}
    if negative_start < reduced:
        boundaries.update((negative_start - shift) % reduced for shift in shifts)

    weights: dict[int, int] = {}
    for phase in boundaries:
        openings = (phase + (length - 1) * (scheduled - reduced)) // reduced
        negative_slots = sum((phase + shift) % reduced >= negative_start for shift in shifts)
        weights[openings] = weights.get(openings, 0) + (1 << negative_slots)

    # A positive run starts at level 1 after a scheduled exponent 2.
    # With k positive entries it has at most 3**(k-1) interiors. Choose
    # openings and positive run lengths, ignoring overlap for an upper bound.
    last_lifts = max(0, length - 2)
    patterns = [sum(weights.values())] + [0] * ((4 if weighted else 1) * last_lifts)
    for openings, weight in weights.items():
        for runs in range(1, min(openings, last_lifts) + 1):
            placements = weight * comb(openings, runs)
            interiors = 1
            for lifts in range(runs, last_lifts + 1):
                cost = 3 * lifts + runs if weighted else lifts
                patterns[cost] += placements * interiors
                interiors = interiors * 3 * lifts // (lifts - runs + 1)

    prices = []
    capacity, discount = 0, 0
    for price, count in enumerate(patterns, 1):
        capacity += count
        discount += capacity
        prices.append((price, capacity, discount))
    return tuple(prices)


def excursion_record_support(total_steps: int, odd_steps: int, span: Fraction) -> int:
    """Lower bound the count of odd states above span times their cycle minimum."""
    if span < 2 or not odd_steps < total_steps <= 2 * odd_steps:
        return 0
    _, _, _, gap_lower, gap_upper, terms = phase_jump_data(total_steps, odd_steps, unit_shift=False)
    log_two = unit_log_bounds(Fraction(2), terms)
    phase_slack = gap_upper / log_two[0]
    span_level = (log_bounds(span, terms, log_two)[1] + gap_upper) / log_two[0]
    if span_level >= 2:
        return 0
    value_range = Fraction(4 * odd_steps, 3) / (gap_lower * (1 - gap_upper))
    return excursion_support_from_range(total_steps, odd_steps, span_level, phase_slack, value_range)


def excursion_support_from_range(
    total_steps: int, odd_steps: int, span_level: Fraction, phase_slack: Fraction, value_range: Fraction,
) -> int:
    """Apply the backward record budget with ordinary levels at most one."""
    length = backward_record_length(value_range)
    groups = sum(phase_choice_products(total_steps, odd_steps, length - 1, span_level, phase_slack))
    support = 0
    for price, capacity, discount in record_prices(length, 16):
        deficit = price * odd_steps - groups * discount
        support = max(support, -((-deficit) // (2 * price + length)))
    return max(support, -((groups * capacity - odd_steps) // 2))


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
    negative_states = group_size * negative_phases
    shift = (reduced * phase_slack / group_size) // 1 + 1
    slope = log_two[1] / log_three_lower
    offset += (1 + int(negative_phases > 0)) * slope
    if shift > 1 or group_size > 1:
        shift_log = log_bounds(Fraction(shift), terms, log_two)[1]
        offset += (shift_log + gap_upper) / log_three_lower

    base_window = window_length(odd_steps, offset)
    fixed_jumps = 2 * negative_states + group_size * shift
    support_deficit = odd_steps - base_window * fixed_jumps
    first = max(0, -((-support_deficit) // (2 * (base_window + 1))))
    last = odd_steps + 1
    while first < last:
        middle = (first + last) // 2
        window = window_length(odd_steps, middle * slope + offset)
        if (2 * middle + fixed_jumps) * window >= odd_steps:
            last = middle
        else:
            first = middle + 1
    minimum_support = first

    if minimum_support < odd_steps and not level_record_cycle_bound(
        total_steps, odd_steps, reduced, gap_lower, gap_upper, minimum_support, negative_states, 1,
    ):
        first, last = minimum_support + 1, odd_steps
        while first < last:
            middle = (first + last) // 2
            if level_record_cycle_bound(
                total_steps, odd_steps, reduced, gap_lower, gap_upper, middle, negative_states, 1,
            ):
                last = middle
            else:
                first = middle + 1
        minimum_support = first

    weighted_loss = Fraction(0)
    if 200 * total_steps <= 317 * odd_steps:
        value_range = Fraction(2 * odd_steps, 3) / (gap_lower * (1 - gap_upper))
        length = backward_record_length(value_range)
        for price, _, discount in scheduled_lift_prices(total_steps, odd_steps, length, phase_slack):
            deficit = price * odd_steps - discount
            minimum_support = max(minimum_support, -((-deficit) // (2 * price + length)))
        minimum_weight = 3 * minimum_support
        for price, _, discount in scheduled_lift_prices(total_steps, odd_steps, length, phase_slack, weighted=True):
            deficit = 3 * (price * odd_steps - discount)
            minimum_weight = max(minimum_weight, -((-deficit) // (2 * price + 3 * length)))
        weighted_loss = minimum_weight * (1 - gap_upper / odd_steps) / 12

    grid_sum = Fraction(odd_steps, 2) / log_two[0] + Fraction(odd_steps, 2 * reduced)
    grid_sum += negative_states
    loss = max(Fraction(minimum_support, 4), weighted_loss)
    minimum_cap = (grid_sum - loss) / (3 * gap_lower * (1 - gap_upper))

    excluded = minimum_support > odd_steps
    if span is not None:
        span_level = (log_bounds(span, terms, log_two)[1] + gap_upper) / log_two[0]
        max_level = span_level // 1
        positive_phases = max(0, (reduced * (span_level - 1)) // 1 + 1)
        allowed = min(reduced, negative_phases + positive_phases)
        window = window_length(odd_steps, max_level * slope + offset)
        excluded |= (2 * allowed + shift) * window < reduced
        excluded |= minimum_support > group_size * positive_phases
        if not excluded:
            value_range = span * odd_steps / (3 * gap_lower)
            excluded = bounded_span_record_count(
                total_steps, odd_steps, value_range, span_level, phase_slack,
            ) == 0
    return minimum_support, minimum_cap, excluded


def priced_window_cycle_bound(
    odd_steps: int, phases: int, length: int, lifted: int, negative: int, limit: int,
    *, compressed: bool = False,
) -> int:
    """Apply the distinct-record capacity and cumulative cost inequalities."""
    starts = odd_steps - lifted
    branching = 8 if negative else 4
    if compressed:
        branching *= 2
    return price_window_budget(starts, phases, length, length * (lifted + negative), branching, limit)


def price_window_budget(
    starts: int, groups: int, length: int, cost_budget: int, branching: int, limit: int,
) -> int:
    if starts <= 0:
        return limit
    for price, capacity, discount in record_prices(length, branching):
        coefficient = price * starts - cost_budget
        if coefficient > 0:
            limit = min(limit, groups * discount // coefficient)
    return min(limit, groups * capacity // starts)


def level_record_cycle_bound(
    total_steps: int, odd_steps: int, phases: int, gap_lower: Fraction, gap_upper: Fraction,
    lifted: int, negative: int, limit: int,
) -> int:
    """Bound K at fixed upper counts of positive and negative levels per cycle."""
    within_range = Fraction(4 * odd_steps, 3) / (1 - gap_upper)

    def count_for_range(value_range: Fraction, cap: int, *, group_schedules: bool = False) -> int:
        bits = (value_range.numerator // value_range.denominator).bit_length()
        groups = min(phases, bits + 1) if group_schedules else phases
        cap = priced_window_cycle_bound(odd_steps, groups, bits + 1, lifted, negative, cap)
        required = (bits + int(negative > 0)) * odd_steps
        shorter = (required + total_steps - 1) // total_steps
        if shorter < bits:
            groups = min(phases, shorter + 1) if group_schedules else phases
            cap = priced_window_cycle_bound(
                odd_steps, groups, shorter + 1, lifted, negative, cap, compressed=True,
            )
        if cap and 2 * lifted < odd_steps:
            length = backward_record_length(value_range)
            groups = min(phases, length) if group_schedules else phases
            cap = price_window_budget(
                odd_steps - 2 * lifted, groups, length,
                length * (lifted + negative), 8 if negative else 4, cap,
            )
        return cap

    if not count_for_range(within_range, 1):
        return 0
    return count_for_range(within_range / (2 * gap_lower), limit, group_schedules=True)


def phase_window_cycle_bound(
    total_steps: int, odd_steps: int, phases: int, floor: int, gap_lower: Fraction, gap_upper: Fraction,
    log_two_lower: Fraction, limit: int,
) -> int:
    """Bound K from integer records when S<=2R and the gap is below ln(2)."""
    group_size = odd_steps // phases
    negative = group_size * ((phases * gap_upper / log_two_lower) // 1)
    grid_sum = Fraction(odd_steps, 2) / log_two_lower + Fraction(group_size, 2)
    lifted_cap = 4 * (grid_sum + negative - 3 * floor * gap_lower * (1 - gap_upper))
    if lifted_cap <= 0 or limit == 0:
        return 0
    lifted = min(odd_steps, (lifted_cap.numerator - 1) // lifted_cap.denominator)
    limit = level_record_cycle_bound(total_steps, odd_steps, phases, gap_lower, gap_upper, lifted, negative, limit)
    if limit and 2 * lifted < odd_steps and 200 * total_steps <= 317 * odd_steps:
        value_range = Fraction(2 * odd_steps, 3) / (gap_lower * (1 - gap_upper))
        length = backward_record_length(value_range)
        starts = odd_steps - 2 * lifted
        weight_cap = 3 * lifted_cap / (1 - gap_upper / odd_steps)
        weight = min(4 * lifted, (weight_cap.numerator - 1) // weight_cap.denominator)
        for weighted, budget in ((False, lifted), (True, weight)):
            for price, capacity, discount in scheduled_lift_prices(
                total_steps, odd_steps, length, gap_upper / log_two_lower, weighted=weighted,
            ):
                coefficient = price * starts - length * budget
                if coefficient > 0:
                    limit = min(limit, discount // coefficient)
            limit = min(limit, capacity // starts)
    return limit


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
        excursions = excursion_record_support(args.steps, args.odd_steps, args.span) if args.span else 0
        excluded |= excursions > 0
    except ValueError as error:
        parser.error(str(error))
    largest_minimum = (minimum_cap.numerator - 1) // minimum_cap.denominator
    print(f"At least {support} odd states have d_i > 0. The minimum is at most {largest_minimum}.")
    if excursions:
        print(f"At least {excursions} odd states exceed {args.span} times the minimum.")
    if args.min_value > largest_minimum:
        print(f"N=0 for cycles with minimum >= {args.min_value}.")
    elif excluded:
        print(f"N=0 for cycles with odd span at most {args.span}." if args.span else "N=0.")


if __name__ == "__main__":
    main()
