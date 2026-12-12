"""Certify a deterministic upper bound on the G3.1 solution count.

Let K count cycles of minimal period S with R odd states. Then N = S*K:
each starting point gives one word, and D*x = c determines its starting point.
Distinct cycles have disjoint states. Every odd state is prime to 6, since it
follows the preceding odd state x by the rule (3*x + 1) / 2**e.

Let a be the first integer prime to 6 at or above the supplied lower bound B.
In sorted order the K*R odd states satisfy x_i >= a - 1 + 3*i (zero-based),
because successive numbers prime to 6 have alternating gaps of 2 and 4.
Writing y_i = a - 1 + 3*i, we have
    9*log(1 + 1/(3*x_i)) < 3/y_i < log(y_i/(y_i - 3)).
The cycle product and the telescoping sum therefore imply
    9*K*(S*log(2) - R*log(3)) < log(1 + 3*K*R/(a - 4)),   K > 0.
The right-hand side divided by K is strictly decreasing. A failed comparison
at K rules out all larger counts as well. A separate bound on the number of
possible minima supplies a finite initial search interval.

For B > 18, we also account for the minimum halving cost of reaching each
odd state from its odd predecessor. For x mod 9 equal to 1, 2, 4, 5, 7, 8,
those costs are 2, 1, 2, 3, 4, 1 respectively: 2**e*x must be 4 or 7 mod 9.
Write d_j for the number of odd residue classes mod 18 of cost j, and m_j
for the number of cycle states in those classes. Then sum(m_j) = K*R and
sum(j*m_j) <= K*S. Put b = B - 18 and u_j = 18*m_j/(b*d_j). Separate the
distinct states by residue mod 18 and apply the telescoping bound, then
Jensen within each cost class, to get 54*K*gap < sum(d_j*log(1+u_j)).
For any positive p and nonnegative q, take t_j = p+q*(j-1) and
v_j = max(0, 1/t_j-1). The tangent majorant at v_j gives the linear bound
    K*(54*gap - 18*(p*R + q*(S-R))/b)
        < sum(d_j*(log(1+v_j) - t_j*v_j)).
The candidate prices are chosen from rational values; only the final
inequality is used as a certificate.

Modulo 144, each class has both an incoming cost (from mod 9) and an
outgoing cost min(v_2(3*x + 1), 4) (from mod 16). The two cost sums are
each bounded by K*S. The same tangent argument with a price for each cost
uses 432 in place of 54, and 144 in place of 18, including in b.

For depth h, replace the incoming cost by the cheapest h-step odd
prehistory divided by h. It is determined mod 3**(h+1). The sum of actual
h-step costs over the rotating windows is h*K*S, so the normalized budget
is unchanged. The combined residue modulus is now 16*3**(h+1).

There is also a signed version of the budget. Add a charge to selected
incoming exponents (averaged over the h-step history), and subtract the
matching charge on the outgoing exponent. Each exponent has identical
incoming and outgoing counts under cyclic rotation, so these charges sum
to zero. The mod-16 outgoing classes identify exponents 1 through 3 exactly.
The same cancellation applies to consecutive (1,1) exponents. An h-step
history contains h-1 pairs, so subtract (h-1)/h times the pair charge at
the current forward pair. The forward pair (1,1) occurs at x = 7 mod 8.

The same window budget gives a height restriction without table computation.
If S/R <= 159/100, at least K*R/60 odd states have a 5*t-step prehistory
costing at most 8*t halvings, by averaging over the cyclic windows. Such a
prehistory fixes the target modulo 3**(5*t) once its exponents are fixed.
There are binom(8*t, 5*t) <= 200**t possible exponent lists, by the binomial
theorem with tilt 5/3. Each residue allows at most one odd state in the first
2*243**t integers at or above B. Thus if 200**t <= K*R/120, at least K*R/120
odd states are >= B + 2*243**t. Taking the largest such t yields a
superlinear scale in K*R for the height of this fraction of the states.

For a cycle minimum m, put v_i = log_2(x_i/m), delta = S - R*log_2(3),
and q = R/gcd(S,R). Subtract from v_i the accumulated sum of
log_2(1 + 1/(3*x_j)) - delta/R, and add the maximum of that sum over the
cycle. The adjusted v_i lie above the original v_i by at most delta,
and their fractional parts form a shifted q-point grid, each point
repeated gcd(S,R) times. For an adjusted fractional part t, this gives
m/x_i <= 2**(-max(0, t-delta)). The grid average is at most the integral
over [0,1] plus 1/(2*q), by monotonicity. The integral is bounded by
1/(2*log(2)) + delta/2: up to delta=1 its derivative is 1 - 2**(delta-1),
and after that the integral is constant. The cycle product then gives
    m < R/(3*gap) * (1/(2*log(2)) + 1/(2*q)) + R/(6*log(2)),
where gap = S*log(2) - R*log(3). We intersect this with m < R/(3*gap).
For gap below log(2), phase_jump_bound also gives an integer-cycle
minimum cap by forcing a minimum number of odd states above about 2*m.

All logarithm comparisons use rational intervals, with inconclusive
comparisons retaining the candidate. B=3 needs no verified trajectory range.
Larger B is conditional on every nontrivial cycle staying at or above B.

The optional prefix sieve bounds the count again by the number of possible
minima left after testing parity prefixes. A minimum's first S-1 iterates
must be strictly above it. Each prefix is an affine map on one residue class,
so inequalities for a whole class can be checked using integer arithmetic.

The total additive numerator also bounds a minimum from below. Write
u=exp(gap)-1 and q=2/3. For any prefix of t steps with j odd inputs and
numerator c_t, the remaining suffix has numerator at least
3**(R-j)-2**(R-j), by placing all its odd steps first. Thus
    m*u >= (c_t + 2**t*(1-q**(R-j))) / 3**j.
This bound is nondecreasing along a prefix. It stays nondecreasing when
the positive factors 1-q**k are frozen at a bounded k. Consequently
the prefix count can spend the total gap on every prefix, including the
minimum cost of finishing the cycle.

In odd-to-odd time at a minimum m, let v=v_2(m+1). The first v-1
transitions have exponent 1, because x_j+1=(3/2)**j*(m+1) on that
run. The next has exponent >=2. Since S>R, it occurs by transition R.
Using the odd-prefix numerator at that transition and charging the
remaining minimum cost gives
    m*u >= 1+q**v-2*q**R.
This partitions the candidate minima into residue classes
m=2**v-1 mod 2**(v+1), with a separate lower bound in each class.
Writing beta=log_2(3/2), the inequality forces
m*u >= 1+Omega(u**beta) as u tends to zero on actual cycles: v is at
most log_2(m+1), and the BLS lower gap gives q**R=o(u**beta). It
suffices to check m<=2/u, since larger m already satisfy the claim.
More generally the low band m*u<=1+u**tau requires
2**v>=c*u**(-tau/beta) and has width O(u**(tau-1)). Thus it contains
at most one possible minimum for tau>beta/(1+beta), and none for
tau>beta. These are counts for the low band of every period pair.
The remaining prefix budget makes the low-band count smaller. If
m*u<=1+epsilon, take k to be the least integer with q**k<=epsilon+2*q**R.
The first k shortcut steps are odd, so m=2**k*n-1 and T**k(m)=3**k*n-1.
For a further prefix of t steps with j odd inputs the numerator already
contains the first run's contribution 1-q**k and at least the suffix
allowance q**k*(2**t/3**j)*(1-q**(R-k-j)). Thus every such prefix obeys
    2**t/3**j <= (epsilon+q**k)/(q**k*(1-q**(R-k-j))).
The affine lower estimate T**(k+t)(m) >= m*(3/2)**k*3**j/2**t
then places all R-k remaining odd values at height at least
m/(3*(epsilon+q**k)). In particular the low band has one initial
run of low states and no later low odd states below that height.
For epsilon=u**tau with 0<tau<beta/(1+beta), q**R=o(epsilon) by the BLS
bound and q**k is comparable to epsilon. The low band's n-interval has
length O(Y), where Y=epsilon**(1+1/beta)/u tends to infinity. Use
ceil(log_2(Y))+O(1) more parity bits. This is O(log R), so the right
side is bounded by an absolute constant. The ballot estimate in
cycle_point_bound.py applies also with either first bit and bounds the
remaining prefixes by O(Y**h/(log Y)**(3/2)), with h=H(log_3 2).
Each prefix fixes one class of n modulo its power of 2 because 3**k
is odd. The same bound holds for minima, and multiplying by S bounds
words in this whole low band. The finite calculation uses rational
budget bounds and applies this count on disjoint bands before adding
their capacities over the full minimum interval.

The last predecessor also forces a height cost in that band. If its
halving exponent is e, the last normalized term in c is (1+u)*2**(-e),
and the earlier terms sum to at least 1-q**(R-1). Thus
    max(x_i)/m >= (1+u)/(3*(m*u-1+q**(R-1))) - 1/(3*m).
In particular the band m*u<=1+u**tau requires odd span Omega(u**(-tau)).

A run of v odd values followed by a descent with a extra halvings
ends at a head y satisfying 3**v | (2**a*y+1), since the preceding
head x satisfies (3/2)**v*(x+1)=2**a*y+1. For heads y<=U preceded by
at least h odd values, any two possible pairs (a,y), (a',y') with
a' >= a satisfy 3**h | (2**(a'-a)*y'-y). If 2**(a'-a)*U < 3**h,
this implies equality of the original pairs, since y and y' are odd.
Thus the descent exponents of distinct candidates are separated by
at least floor(h*log_2(3))-bit_length(U)+1. At a global minimum, x>=y
in the run formula and therefore a>v*log_2(3/2). Together with
a<=S-R, the spacing bounds the number of cycle minima preceded by
such a run. For h>=27*R/100 there is at most one for sufficiently
large R: log_2(U)=O(log(R)) by the BLS gap bound, and (S-R)/R tends
to log_2(3/2) by the total gap budget. The width of the allowed
descent exponents is then below the minimum spacing. No assumption
on the maximum of the cycle is needed for this count.

For a stronger zero test, apply Yu's p-adic linear form bound with
p=3, bases 2 and -y, and exponents a and 1. The bases are local units
and their product minus one is nonzero. For y<=U and a<=S-R this
bounds v_3(2**a*y+1) by O(log(U)*log(S-R+2)). In particular, the run
immediately before the minimum of any sufficiently long cycle has
length O(log(R)**2), not a positive fraction of R. The elementary
spacing count remains useful below the resulting explicit threshold.
The finite valuation cutoff uses the smaller of two published bounds:
Yu (2007), as stated in Lemma 3.1 of doi:10.1007/s00025-023-01871-0,
and Bugeaud (1999), Theorem I of his BIRS notes. In the second bound
use the independent rationals 2 and -1/y, exponents a and 1, p=3,
g=2 and E=1. Independency follows from y>=3 odd, and 3 does not
divide y. The constants in the integer helper are rounded upwards.

There is a second packing bound on all cycles using whole odd runs.
A head y follows an exponent e>=2 and starts a run of v=v_2(y+1)
successive odd values with j-th value (3/2)**j*(y+1)-1, 0<=j<v.
The gap contributed by this run is exactly log(1+(1-(2/3)**v)/y),
by telescoping the all-odd affine formula through its last odd input.
The lengths sum to R; the incoming costs e-1 sum to S-R. Each head is
in the exact residue class 2**v-1 modulo 2**(v+1), and its class mod 9
gives a minimum incoming e>=2 because the preceding odd value is a unit
mod 3. The gap-budget lower bound on an odd value also applies to each
head, by rotating the full cycle to start there.

For cutoff X, prices a/X for each unit of run length and b/X for each
extra halving cover all heads above X whenever a*v+b>=1-(2/3)**v.
For a band [L,U), a head of length v contributes at most
(1-(2/3)**v)/L. Below X it also occupies at least one cyclic-point slot
for every run value guaranteed below X by the band endpoint U. Charge
a price z for those slots and add back z times the cumulative capacity
at X. The remaining positive scores fill the nested band capacities.
Thus for K cycles, K*(gap-a*R/X-b*(S-R)/X) is bounded above by that
packed score plus the slot-charge allowance. Classes v above the chosen
precision are pooled, using their minimum length, weight at most 1/y,
and the congruence shared by all of them.

The phase tail offers a second way to price the same runs. For each head
charge only the sum of folded reciprocal excesses of its successive odd
states, each evaluated at its lower height from the band endpoint L.
The phase average pays the common reciprocal tail for all R points.
Heads above X have zero excess, so this version can use arbitrary
nonnegative prices for length and incoming cost. For the pooled long-run
class, the remaining excess is bounded by the geometric reciprocal tail.
Slot prices can also be charged at several nested cutoffs at once,
using the guaranteed occupancy from the run at each cutoff. Each price
is paid back once from the corresponding cumulative capacity, including
when several of the cutoffs count the same generated odd point.

Fixed depth d alone cannot handle the whole near-resonant range: starts
congruent to -1 modulo 2**d rise for all d steps, and the admissible interval
for minima grows at least linearly with R when S = ceil(R*log_2(3)).

Prefix constraints also apply to every state near a global floor B.
For a state n in [L,U], staying above B requires, at each time j,
    (3+1/B)**odd_count(j) * U >= 2**j * B.
Count the binary prefixes obeying all these inequalities by dynamic
programming. Each prefix occupies one residue class modulo 2**j, so
this gives a certified capacity C for the entire band [L,U]. We include
only odd states, and at most two of every three consecutive lifts of
each residue can be prime to 3.
For any band endpoint X, the cycle product then gives
    K*(gap - R/(3*X)) < sum(C_i*(1/(3*L_i)-1/(3*X)))
over the bands below X. All remaining states contribute at most 1/(3*X).

There is also a uniform capacity estimate. For B >= 100, log_2(3+1/B)
is below 8/5. Take j=floor(log_2 B) and X=u*B with u >= 1. A surviving
prefix must have at least (5/8)*(j-log_2 u) odd steps. The binomial theorem
at 5/3 bounds the number of these words by
    u**((5/8)*log_2(5/3)) * 2**j * (65536/84375)**(j/8).
Since (65536/84375)**25 < 2**(-8), and each residue class has at most
2*u+1 lifts, there are at most (2*u+1)*u*B**(24/25) cycle states below X.
In particular, if gap >= (1/(3*u)+epsilon)*R/B with epsilon > 0, then
    K < ((2*u+1)*u/(3*epsilon)) * B**(24/25)/R.

The band estimate can be joined with the reverse budget. For each allowed
parity residue mod 2**j, its lifts visit classes mod 3**(h+1) cyclically,
so we can bound the band capacity separately for each h-step reverse cost.
Choose a tail weight tau=B/X and a nonnegative price mu for extra halvings
above one. A low band with normalized reciprocal at most B/L and class
cost d has surplus at most max(0,B/L-tau-mu*d). Fill that band's total
capacity with the cheapest classes first, capped by their own capacities.
If the sum of these surpluses is C, then
    K*(3*B*gap-tau*R-mu*(S-R)) < C.
Between successive prices where a group's surplus vanishes, the ratio
of C to the coefficient of K is linear-fractional and hence monotone.
It is enough to check zero price and the exact breakpoints.

The phase estimate can use this budget as well. Fold odd values into
[X,2*X) to bound the per-orbit reciprocal sum there, then charge the
excess from values below X. For an upper band endpoint U, an inverse
prefix with a halvings after h odd transitions must satisfy 2**a*U >=
3**h*B. Use these requirements in the mod-3 inverse computation before
pricing its cheapest admissible history. The cyclic point bounds impose
nested capacities on the bands. For any chosen price, the surplus under
these capacities is maximized by filling slots in descending score order.

Successor weights give another certificate. With y=(3*x+1)/2**e on
the odd cycle, the sum of B/x equals the sum of B/y. We may therefore
give a state weight (1-a)*B/x+a*B/y, with 0<=a<=1. For x>=L its
score after an extra-halving price mu is bounded by
    (1-a)*B/L + a*min(1, 2**e*B/(3*L)) - mu*(e-1).
The first four parity bits identify e=1, 2, 3, or e>=4, so the prefix
capacity calculation can track those four groups. For unbounded e,
the unsaturated part of this score is convex in e and the saturated
part is decreasing, so checking their endpoints gives a uniform bound.
The reverse charge can be added to this score as well. The band counts
then track outgoing parity prefixes together with mod-9 incoming costs,
and enforce both the total band capacity and each outgoing-group capacity.
For each exponent e, the successors of a band form an interval and must
obey 2**e*y = 4 or 7 mod 9, since the source x is prime to 3. A successor
can occur only once among disjoint cycles. Thus the capacity of that image
interval in these two residue classes is another cap on the source group.
Two successive exponents e,f can also be projected at once: their final
value z satisfies 2**(e+f)*z = 9*x + 3 + 2**e. Integrality of the source
and its being prime to 3 give two image classes modulo 27. Summing the
image capacities over f gives a second cap on the group of exponent e.
Use --successor-weights to enable these more expensive edge-based bounds.
"""

import argparse
from bisect import bisect_left
from collections import Counter
from collections.abc import Iterable, Iterator
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd

from certified_cycle_logs import log_bounds, positive_gap_bounds, unit_log_bounds
from cycle_point_bound import (
    coprime_to_six_through, cycle_gap_sum_bound, gap_minimum_prefix_counts,
    minimum_gap_count, odd_point_prefix_bounds,
)
from phase_jump_bound import phase_support_certificate, phase_window_cycle_bound


def packed_cycle_bound(
    first_odd: int, odd_limit: int, gap_lower: Fraction, limit: int,
    log_two: tuple[Fraction, Fraction], terms: int,
) -> int:
    """Pack the distinct odd states of all cycles above a common floor."""
    lower, upper = 0, limit + 1
    while upper - lower > 1:
        cycle_count = (lower + upper) // 2
        factor = 1 + Fraction(3 * cycle_count * odd_limit, first_odd - 4)
        _, right_upper = log_bounds(factor, terms, log_two)
        if 9 * cycle_count * gap_lower >= right_upper:
            upper = cycle_count
        else:
            # A comparison that cannot exclude this count also leaves it in the bound.
            lower = cycle_count
    return lower


def required_prefix_odds(floor: int, last: int, depth: int) -> Iterator[int]:
    """Yield the necessary minimum odd count at times 1 through depth."""
    odd_numerators, odd_denominators = [last], [floor]
    for _ in range(depth):
        odd_numerators.append(odd_numerators[-1] * (3 * floor + 1))
        odd_denominators.append(odd_denominators[-1] * floor)
    minimum_odds = 0
    for time in range(1, depth + 1):
        while odd_numerators[minimum_odds] < odd_denominators[minimum_odds] << time:
            minimum_odds += 1
        yield minimum_odds


def staying_prefix_counts(floor: int, last: int, depth: int) -> Iterator[tuple[int, int]]:
    """Yield the number of odd prefixes meeting every necessary floor condition."""
    counts = [0, 1]  # An odd starting point fixes the first bit to 1.
    for time, minimum_odds in enumerate(required_prefix_odds(floor, last, depth), 1):
        if time == 1:
            continue
        next_counts = [0] * (time + 1)
        for odds in range(max(1, minimum_odds), time):
            next_counts[odds] = counts[odds] + counts[odds - 1]
        next_counts[time] = counts[-1]
        counts = next_counts
        yield time, sum(counts)


def low_band_capacity(floor: int, first: int, last: int) -> int:
    """Bound the odd, 3-free integers in the band that can stay above floor."""
    width = last - first + 1
    capacity = coprime_to_six_through(last) - coprime_to_six_through(first - 1)
    interval_depth = width.bit_length() - 1
    if interval_depth < 5 or not capacity:
        return capacity

    for time, count in staying_prefix_counts(floor, last, interval_depth + 2):
        if time >= interval_depth - 6:
            lifts = (width - 1) // (1 << time) + 1
            capacity = min(capacity, count * (lifts - lifts // 3))
    return capacity


def low_band_cycle_bound(floor: int, odd_steps: int, gap_lower: Fraction, limit: int) -> int:
    """Use prefix capacities to cap the number of disjoint cycles."""
    upper = floor + 32 * max(floor, limit * odd_steps)
    first = floor
    weighted = Fraction(0)
    used_capacity = 0
    for _ in range(64):
        if first >= upper or limit == 0:
            break
        next_first = min(first + max(1, first // 4), upper)
        capacity = low_band_capacity(floor, first, next_first - 1)
        weighted += Fraction(capacity, 3 * first)
        used_capacity += capacity

        coefficient = gap_lower - Fraction(odd_steps, 3 * next_first)
        if coefficient > 0:
            margin = (weighted - Fraction(used_capacity, 3 * next_first)) / coefficient
            limit = min(limit, max(0, (margin.numerator - 1) // margin.denominator))
        first = next_first
    return limit


def dyadic_prefix_cycle_bound(floor: int, odd_steps: int, gap_lower: Fraction, limit: int) -> int:
    """Use prefix counts on dyadic intervals to bound cycles above floor."""
    # Starting below 2**(t+1), staying above floor for t steps with j
    # odd steps requires floor < 2*(3 + 1/floor)**j.
    required_odds = 0
    numerator, denominator = 2, floor
    while numerator < denominator:
        numerator *= 3 * floor + 1
        denominator *= floor
        required_odds += 1

    first_power = floor.bit_length() - 1
    tail_height = Fraction(odd_steps, 3) / gap_lower
    last_power = max(first_power, (tail_height.numerator // tail_height.denominator).bit_length()) + 12
    parity_count = sum(comb(first_power - 1, j) for j in range(required_odds - 1, first_power))
    weight = Fraction(0)
    for power in range(first_power, last_power + 1):
        first = max(floor, 1 << power)
        end = 1 << (power + 1)
        capacity = coprime_to_six_through(end - 1) - coprime_to_six_through(first - 1)
        # A length-power parity word fixes one residue modulo 2**power.
        weight += Fraction(min(capacity, parity_count), 3 * first)
        coefficient = gap_lower - Fraction(odd_steps, 3 * end)
        if coefficient > 0:
            bound = weight / coefficient
            limit = min(limit, max(0, (bound.numerator - 1) // bound.denominator))
            if limit == 0:
                return 0
        # Pascal's rule for tails with the first odd bit already fixed.
        if power + 1 == required_odds:
            parity_count = 1
        elif power + 1 > required_odds:
            parity_count *= 2
            if required_odds > 1:
                parity_count += comb(power - 1, required_odds - 2)
    return limit


def split_minimum_cycle_bound(floor: int, odd_steps: int, gap_lower: Fraction, limit: int) -> int:
    """Split cycles by minimum and pool the reciprocal sums above each cutoff."""
    known_units = coprime_to_six_through(floor - 1)
    cutoffs = sorted({floor + (limit >> power) for power in range(2, 11)})
    for cutoff in cutoffs:
        low_cycles = coprime_to_six_through(cutoff - 1) - known_units
        if low_cycles >= limit:
            break
        high_cycles = dyadic_prefix_cycle_bound(cutoff, odd_steps, gap_lower, limit)
        limit = min(limit, low_cycles + high_cycles)
    return limit


def image_band_capacity(
    floor: int, first: int, last: int, modulus: int, residues: tuple[int, ...]
) -> int:
    """Bound surviving odd image values in the specified odd-modulus classes."""
    if last < first:
        return 0
    width = last - first + 1
    depth = width.bit_length() - 1
    odd_residues = [r if r % 2 else r + modulus for r in residues]
    step = 2 * modulus
    capacity = sum((last - r) // step - (first - 1 - r) // step for r in odd_residues)
    for time, prefix_count in staying_prefix_counts(floor, last, depth + 2):
        lifts = (width - 1) // (1 << time) + 1
        whole, partial = divmod(lifts, modulus)
        capacity = min(capacity, prefix_count * (len(residues) * whole + min(len(residues), partial)))
    return capacity


def band_edge_capacities(
    floor: int, first: int, last: int
) -> tuple[int, list[tuple[int, tuple[int, ...]]]]:
    """Bound each outgoing exponent group, split by mod-9 incoming cost."""
    width = last - first + 1
    total = coprime_to_six_through(last) - coprime_to_six_through(first - 1)
    capacities = [total] * 4
    joint = [[total] * 4 for _ in capacities]
    depth = max(4, width.bit_length() + 1)
    minimum_counts = list(required_prefix_odds(floor, last, depth))
    counts = [[0] * 5 for _ in range(4)]
    for tail in product((0, 1), repeat=3):
        bits = (1, *tail)
        if all(sum(bits[:j]) >= minimum_counts[j - 1] for j in range(1, 5)):
            group = tail.index(1) if 1 in tail else 3
            counts[group][sum(bits)] += 1

    for time in range(4, depth + 1):
        if time > 4:
            minimum = minimum_counts[time - 1]
            for group, previous in enumerate(counts):
                updated = [0] * (time + 1)
                for odds in range(max(1, minimum), time):
                    updated[odds] = previous[odds] + previous[odds - 1]
                updated[time] = previous[-1]
                counts[group] = updated
        lifts = (width - 1) // (1 << time) + 1
        eligible_lifts = lifts - lifts // 3
        prefixes = [sum(group) for group in counts]
        estimates = [count * eligible_lifts for count in prefixes]
        total = min(total, sum(estimates))
        capacities = [min(cap, estimate) for cap, estimate in zip(capacities, estimates)]
        whole, partial = divmod(lifts, 9)
        for row, prefix_count in zip(joint, prefixes):
            for i, classes in enumerate((2, 2, 1, 1)):
                row[i] = min(row[i], prefix_count * (whole * classes + min(classes, partial)))

    image_capacities = [0] * 4
    maximum_exponent = ((3 * last + 1) // floor).bit_length() - 1
    for exponent in range(1, maximum_exponent + 1):
        first_image = max(floor, (3 * first + (1 << exponent)) >> exponent)
        last_image = (3 * last + 1) >> exponent
        if first_image > last_image:
            continue
        inverse = pow(2, -exponent, 9)
        residues = tuple((base * inverse) % 9 for base in (4, 7))
        capacity = image_band_capacity(floor, first_image, last_image, 9, residues)
        if last <= 8 * floor:
            second_capacity = 0
            maximum_next = ((3 * last_image + 1) // floor).bit_length() - 1
            constant = 3 + (1 << exponent)
            for next_exponent in range(1, maximum_next + 1):
                halvings = exponent + next_exponent
                inverse = pow(2, -halvings, 27)
                residues = tuple(((constant + offset) * inverse) % 27 for offset in (9, 18))
                first_second = max(floor, (9 * first + constant + (1 << halvings) - 1) >> halvings)
                last_second = (9 * last + constant) >> halvings
                second_capacity += image_band_capacity(floor, first_second, last_second, 27, residues)
            capacity = min(capacity, second_capacity)
        group = min(exponent, 4) - 1
        image_capacities[group] += capacity

    capacities = [min(own, image) for own, image in zip(capacities, image_capacities)]
    total = min(total, sum(capacities))
    return total, [(cap, tuple(row)) for cap, row in zip(capacities, joint)]


def successor_score_caps(
    floor: int, first: int, weight: Fraction, price: Fraction, last: int | None = None
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    """Return bounds for e=1,2,3,>=4, and an arbitrary positive e."""
    baseline = (1 - weight) * Fraction(floor, first)
    saturation = ((3 * first) // floor).bit_length()
    last_exponent = max(4, saturation) if last is None else max(4, ((3 * last + 1) // floor).bit_length() - 1)

    def score(exponent: int) -> Fraction:
        return baseline + weight * min(1, Fraction(floor << exponent, 3 * first + 1)) - price * (exponent - 1)

    tail = max(score(4), score(min(last_exponent, max(4, saturation - 1))),
               score(min(last_exponent, max(4, saturation))))
    one, two, three = score(1), score(2), score(3)
    return one, two, three, tail, max(one, two, three, tail)


def successor_band_cycle_bound(
    floor: int, total_steps: int, odd_steps: int, gap_lower: Fraction, limit: int
) -> int:
    """Use successor weights together with the forward exponent capacities."""
    if limit == 0:
        return limit
    upper = floor + 16 * max(floor, limit * odd_steps)
    bands = []
    first = floor
    for _ in range(52):
        if first >= upper:
            break
        end = min(first + max(1, first // 4), upper)
        total, capacities = band_edge_capacities(floor, first, end - 1)
        bands.append((first, end, total, capacities))
        first = end

    prices = [(Fraction(1, 2**power), Fraction(0)) for power in range(1, 13)]
    prices += [(Fraction(1, 2**outgoing), Fraction(1, 2**incoming))
               for outgoing in (4, 6, 8, 10) for incoming in (3, 5, 7)]
    for weight in (Fraction(0), Fraction(1, 16), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
        for price, reverse_price in ([(Fraction(0), Fraction(0)), *prices] if not weight else prices):
            budget = 3 * floor * gap_lower - (price + reverse_price) * (total_steps - odd_steps)
            if budget <= 0:
                continue
            scores = []
            for first, end, total, capacities in bands:
                group_scores = successor_score_caps(floor, first, weight, price, end - 1)[:4]
                allocations = []
                for score, (capacity, incoming_caps) in zip(group_scores, capacities):
                    for extra_cost, incoming_cap in enumerate(incoming_caps):
                        count = min(capacity, incoming_cap)
                        if count:
                            allocations.append((score - extra_cost * reverse_price, count))
                            capacity -= count
                for score, capacity in sorted(allocations, reverse=True):
                    count = min(total, capacity)
                    if count:
                        scores.append((score, count))
                        total -= count

                tail = successor_score_caps(floor, end, weight, price)[4]
                coefficient = budget - tail * odd_steps
                if coefficient > 0:
                    surplus = sum(count * (score - tail) for score, count in scores if score > tail)
                    ratio = surplus / coefficient
                    limit = min(limit, max(0, (ratio.numerator - 1) // ratio.denominator))
                    if limit == 0:
                        return 0
    return limit


@cache
def reverse_halving_costs(
    depth: int,
    charges: tuple[int, int, int] = (0, 0, 0),
    pair_charge: int = 0,
    next_is_one: bool = False,
) -> tuple[int | None, ...]:
    """Minimum prehistory cost, with optional charges in quarters of a step."""
    if depth == 0:
        return None, 0, 0

    scale = 4 if any(charges) or pair_charge else 1
    minimum_edge_cost = scale + charges[0] + min(pair_charge, 0)
    previous = reverse_halving_costs(depth - 1, charges, pair_charge)
    previous_after_one = reverse_halving_costs(depth - 1, charges, pair_charge, True) if pair_charge else previous
    modulus = 3 * len(previous)
    costs: list[int | None] = [None] * modulus
    for residue in range(1, modulus):
        if residue % 3 == 0:
            continue
        # In each inverse step an admissible exponent is available in [2, 5].
        # Consequently no optimal depth-step history can spend over 5*depth.
        best = 5 * scale * depth
        for exponent in range(1, best // scale + 1):
            edge_cost = scale * exponent + (charges[exponent - 1] if exponent <= 3 else 0)
            if exponent == 1 and next_is_one:
                edge_cost += pair_charge
            if edge_cost + (depth - 1) * minimum_edge_cost >= best:
                if exponent == 1:
                    continue
                break
            preimage, remainder = divmod((residue << exponent) - 1, 3)
            if remainder == 0:
                predecessor_costs = previous_after_one if exponent == 1 else previous
                tail = predecessor_costs[preimage % len(previous)]
                if tail is not None:
                    best = min(best, edge_cost + tail)
        costs[residue] = best
    return tuple(costs)


@cache
def reverse_floor_costs(required: tuple[int, ...]) -> tuple[int | None, ...]:
    """Inverse costs with lower bounds on cumulative halvings at each step."""
    depth = len(required)
    if all(cost == i for i, cost in enumerate(required, 1)):
        return reverse_halving_costs(depth)
    tails = []
    for exponent in range(required[0], 4 * depth + 2):
        remaining = tuple(max(i, bound - exponent) for i, bound in enumerate(required[1:], 1))
        tails.append((exponent, reverse_floor_costs(remaining)))
    costs: list[int | None] = [None] * 3 ** (depth + 1)
    for residue in range(1, len(costs)):
        if residue % 3 == 0:
            continue
        # Choosing an admissible exponent in [2,5] raises the inverse
        # height, so a floor-compatible history costs at most 5*depth.
        best = 5 * depth
        for exponent, tail in tails:
            if exponent + depth - 1 >= best:
                break
            preimage, remainder = divmod((residue << exponent) - 1, 3)
            if remainder == 0:
                cost = tail[preimage % len(tail)]
                if cost is not None:
                    best = min(best, exponent + cost)
        costs[residue] = best
    return tuple(costs)


def reverse_floor_requirements(floor: int, last: int, depth: int) -> tuple[int, ...]:
    """Necessary inverse halving totals before each previous odd value."""
    required = []
    target = floor
    for i in range(1, depth + 1):
        target *= 3
        power = max(i, (target // last).bit_length() - 1)
        if last << power < target:
            power += 1
        required.append(power)
    return tuple(required)


def priced_band_limits(
    floor: int, first: int, last: int, depth: int, distribution: list[tuple[int, int]]
) -> list[tuple[Fraction, int]]:
    """Fill the band's total capacity by increasing reverse cost."""
    width = last - first + 1
    interval_depth = width.bit_length() - 1
    modulus = 3 ** (depth + 1)
    total = coprime_to_six_through(last) - coprime_to_six_through(first - 1)
    groups = [width] * len(distribution)
    for time, prefixes in staying_prefix_counts(floor, last, interval_depth + 2):
        lifts = (width - 1) // (1 << time) + 1
        whole, partial = divmod(lifts, modulus)
        total = min(total, prefixes * (lifts - lifts // 3))
        for index, (_, classes) in enumerate(distribution):
            groups[index] = min(groups[index], prefixes * (whole * classes + min(classes, partial)))

    allocation = []
    for (cost, _), capacity in zip(distribution, groups):
        count = min(total, capacity)
        if count:
            allocation.append((Fraction(cost - depth, depth), count))
            total -= count
    return allocation


def joint_band_cycle_bound(
    floor: int, total_steps: int, odd_steps: int, gap_lower: Fraction, limit: int
) -> int:
    """Bound disjoint cycles using both band capacities and the reverse budget."""
    if limit == 0:
        return limit
    upper = floor + 16 * max(floor, limit * odd_steps)
    overhead = total_steps - odd_steps
    for depth in (1, 3, 5, 7):
        distribution = sorted(Counter(cost for cost in reverse_halving_costs(depth) if cost is not None).items())
        first = floor
        portions: list[tuple[Fraction, list[tuple[Fraction, int]]]] = []
        for _ in range(56):
            if first >= upper or limit == 0:
                break
            next_first = min(first + max(1, first // 4), upper)
            portions.append((Fraction(floor, first), priced_band_limits(floor, first, next_first - 1,
                                                                        depth, distribution)))
            tail = Fraction(floor, next_first)
            intercept = 3 * floor * gap_lower - tail * odd_steps
            if intercept > 0:
                surplus = Fraction(0)
                cost_sum = Fraction(0)
                events = []
                for weight, allocation in portions:
                    for cost, count in allocation:
                        extra_weight = weight - tail
                        surplus += count * extra_weight
                        if cost:
                            cost_sum += count * cost
                            events.append((extra_weight / cost, count * extra_weight, count * cost))
                ratio = surplus / intercept
                for price, expired_weight, expired_cost in sorted(events):
                    coefficient = intercept - price * overhead
                    if coefficient <= 0:
                        break
                    ratio = min(ratio, (surplus - price * cost_sum) / coefficient)
                    surplus -= expired_weight
                    cost_sum -= expired_cost
                limit = min(limit, max(0, (ratio.numerator - 1) // ratio.denominator))
            first = next_first
    return limit


def halving_cost_count_bound(
    total_steps: int,
    odd_steps: int,
    min_value: int,
    cycle_limit: int,
    gap_lower: Fraction,
    log_two: tuple[Fraction, Fraction],
    terms: int,
) -> int:
    """Combine classes with similar halving costs in the reciprocal-sum bound."""
    incoming = (2, 2, 1, 1)
    # Entries give (clipped exponent minus one, consecutive ones, mod-16 classes).
    outgoing = ((0, False, 2), (0, True, 2), (1, False, 2), (2, False, 1), (3, False, 1))
    incoming_costs = [(i, 0, count) for i, count in enumerate(incoming)]
    incoming_prices = [(Fraction(i, 8), 0) for i in (0, 1, 2, 4, 8, 16, 32)]
    joint_prices = [(Fraction(i, 8), Fraction(j, 8)) for i, j in
                    ((2, 0), (4, 0), (8, 0), (16, 0), (2, 1), (4, 1), (4, 2),
                     (8, 2), (8, 4), (16, 4), (16, 8), (32, 8), (32, 16))]

    structures = [(18, incoming_costs, incoming_prices)]
    for depth in (1, 2, 4, 6, 8):
        modulus = 16 * 3 ** (depth + 1)
        if min_value <= modulus or cycle_limit == 0:
            continue
        charge_vectors = [(0, 0, 0)]
        if depth in (1, 4, 8):
            charge_vectors.extend(((-2, 0, 0), (2, 0, 0), (0, -2, 0), (0, 2, 0),
                                   (0, 0, -2), (0, 0, 2), (2, -2, 0), (-2, 2, 0)))
        charge_choices = [(charges, 0) for charges in charge_vectors]
        if depth in (4, 8):
            charge_choices.extend((((0, 0, 0), -2), ((0, 0, 0), 2)))
        for charges, pair_charge in charge_choices:
            scale = 4 if any(charges) or pair_charge else 1
            distribution = Counter(cost for cost in reverse_halving_costs(depth, charges, pair_charge)
                                   if cost is not None)
            outgoing_charges = (*charges, 0)
            pair_correction = Fraction(pair_charge * (depth - 1), scale * depth)
            joint_costs = [(Fraction(cost, scale * depth) - 1 - Fraction(outgoing_charges[j], scale)
                            - pair_correction * pair, j, a * b)
                           for cost, a in distribution.items() for j, pair, b in outgoing]
            structures.append((modulus, joint_costs, joint_prices))

    for modulus, costs, prices in structures:
        if min_value <= modulus or cycle_limit == 0:
            continue
        b = min_value - modulus
        tariffs = []
        for qin, qout in prices:
            slope_counts: Counter[Fraction] = Counter()
            for i, j, count in costs:
                slope_counts[1 + i * qin + j * qout] += count
            if min(slope_counts) > 0:
                tariffs.append((qin + qout, sorted(slope_counts.items())))
        for _ in range(3):
            starting_limit = cycle_limit
            mass = Fraction(modulus * starting_limit * odd_steps, b)
            for relative_total, slopes in tariffs:
                # Choose the common price factor so the tangent points use the target mass.
                multiplicity = 0
                weighted_inverse = Fraction(0)
                price = Fraction(0)
                for relative_slope, frequency in slopes:
                    if price * relative_slope >= 1:
                        break
                    multiplicity += frequency
                    weighted_inverse += frequency / relative_slope
                    price = weighted_inverse / (mass + multiplicity)

                # A nearby dyadic price keeps the log interval arithmetic small.
                bits = 24 + price.denominator.bit_length() - price.numerator.bit_length()
                scale = 1 << bits
                price = Fraction(price.numerator * scale // price.denominator, scale)
                weighted_steps = price * (odd_steps + relative_total * (total_steps - odd_steps))
                coefficient = modulus * (3 * gap_lower - weighted_steps / b)
                if coefficient <= 0:
                    continue

                constant_upper = Fraction(0)
                for relative_slope, frequency in slopes:
                    slope = price * relative_slope
                    if slope >= 1:
                        break
                    _, log_upper = log_bounds(1 / slope, terms, log_two)
                    constant_upper += frequency * (log_upper - 1 + slope)
                ratio = constant_upper / coefficient
                cycle_limit = min(cycle_limit, max(0, (ratio.numerator - 1) // ratio.denominator))
            if cycle_limit == 0 or cycle_limit == starting_limit:
                break

    return cycle_limit


def gap_spending_bounds(odd_steps: int, gap_upper: Fraction) -> tuple[Fraction, tuple[Fraction, ...]] | None:
    """Upper bound exp(gap)-1 and lower bounds on the remaining odd-step factors."""
    if gap_upper >= 1:
        return None
    # After the quadratic term, successive terms of the exponential have ratio <= gap_upper/3.
    upper = gap_upper + gap_upper**2 / (2 * (1 - gap_upper / 3))
    bits = max(1, upper.denominator.bit_length() - upper.numerator.bit_length() + 1)
    factors = [Fraction(0)]
    remaining = Fraction(1)
    for _ in range(min(odd_steps, 4 * bits + 8)):
        remaining *= Fraction(2, 3)
        factors.append(1 - remaining)
    return upper, tuple(factors)


def gap_budget_minimum_floor(odd_steps: int, upper: Fraction, tail: Fraction) -> int:
    """Lower bound the minimum using v_2(m+1) <= floor(log_2(m+1))."""
    first = 1
    last = -((-2 * upper.denominator) // upper.numerator)
    while first < last:
        middle = (first + last) // 2
        valuation_cap = min(odd_steps, (middle + 1).bit_length() - 1)
        if middle * upper >= 1 + Fraction(2, 3)**valuation_cap - 2 * tail:
            last = middle
        else:
            first = middle + 1
    return first


def three_free_progression_count(first: int, last: int, residue: int, modulus: int) -> int:
    """Count indices in an interval whose progression values are prime to 3."""
    if first > last:
        return 0
    forbidden = (-residue * modulus) % 3  # modulus**(-1) = modulus mod 3.
    rejected = (last - forbidden) // 3 - (first - 1 - forbidden) // 3
    return last - first + 1 - rejected


def gap_budget_minimum_count(odd_steps: int, lower: int, upper: int, excess: Fraction, tail: Fraction) -> int:
    """Count candidates by the exact valuation of m+1 and its gap bound."""
    count = 0
    power_two, power_ratio = 2, Fraction(2, 3)
    for _ in range(min((upper + 1).bit_length() - 1, odd_steps)):
        residue = power_two - 1
        modulus = 2 * power_two
        required = max(Fraction(lower), (1 + power_ratio - 2 * tail) / excess)
        offset = (required - residue) / modulus
        first = -((-offset.numerator) // offset.denominator)
        last = (upper - residue) // modulus
        count += three_free_progression_count(first, last, residue, modulus)
        power_two *= 2
        power_ratio *= Fraction(2, 3)
    return count


def gap_budget_band_count(
    odd_steps: int, lower: int, upper: int, excess: Fraction, factors: tuple[Fraction, ...],
) -> int:
    """Charge a forced initial odd run before counting the remaining prefixes."""
    if upper < lower:
        return 0
    deficit = upper * excess - 1
    allowed = deficit + 2 * (1 - factors[-1])
    if allowed <= 0:
        return 0
    length, run_factor = 0, Fraction(1)
    while run_factor > allowed and length < odd_steps:
        length += 1
        run_factor *= Fraction(2, 3)
    if run_factor > allowed:
        return 0

    # Write m = 2**length*n - 1. After the forced odd steps the value is
    # 3**length*n - 1, so the remaining parity prefixes biject with n modulo 2**h.
    modulus = 1 << length
    first, last = (lower + modulus) // modulus, (upper + 1) // modulus
    capacity = three_free_progression_count(first - 1, last - 1, modulus - 1, modulus)
    if not length or not capacity:
        return capacity
    if last - first < 64:
        # When only a few lifts remain, check their actual affine prefixes.
        # This can exclude a single surviving residue regardless of the interval's width.
        depth = min(2 * upper.bit_length(), odd_steps - length - 1)
        run_scale = 3**length
        survivors = 0
        for index in range(first, last + 1):
            minimum = modulus * index - 1
            if minimum % 3 == 0:
                continue
            value = run_scale * index - 1
            budget = (minimum * excess - 1 + run_factor) / run_factor
            offset, scale, odds = 0, 1, 0
            for time in range(1, depth + 1):
                if value % 2:
                    offset = 3 * offset + (1 << (time - 1))
                    scale *= 3
                    odds += 1
                    value = 3 * value + 1
                value //= 2
                tail = factors[min(odd_steps - length - odds, len(factors) - 1)]
                if offset + (1 << time) * tail > scale * budget:
                    break
            else:
                survivors += 1
        return survivors
    depth = min((last - first).bit_length(), odd_steps - length - 1)
    if depth <= 0:
        return capacity
    remaining = factors[min(odd_steps - length - depth, len(factors) - 1)]
    multiplier = max(Fraction(1), (deficit + run_factor) / (run_factor * remaining))
    counts = gap_minimum_prefix_counts(depth, multiplier, odd_start=False)
    for steps, prefixes in enumerate(counts[1:], 1):
        lifts = ((last - first) >> steps) + 1
        capacity = min(capacity, prefixes * (lifts - lifts // 3))
    return capacity


def split_gap_budget_minimum_count(
    odd_steps: int, lower: int, upper: int, excess: Fraction, factors: tuple[Fraction, ...],
    prefix_gap: Fraction,
) -> int:
    """Cover the whole minimum interval by disjoint bands in m*excess - 1."""
    cutoffs = {upper + 1}
    for shift in range(1, upper.bit_length() + 1):
        cutoff = ((1 + Fraction(1, 1 << shift)) / excess) // 1 + 1
        if cutoff <= lower:
            break
        if cutoff <= upper:
            cutoffs.add(cutoff)
    tail = 1 - factors[-1]
    count = 0
    for cutoff in sorted(cutoffs):
        count += min(
            gap_budget_minimum_count(odd_steps, lower, cutoff - 1, excess, tail),
            gap_budget_band_count(odd_steps, lower, cutoff - 1, excess, factors),
            minimum_gap_count(lower, cutoff, prefix_gap),
        )
        lower = cutoff
    return count


def preceding_run_valuation_cap(upper: int, overhead: int) -> int:
    """Explicit 3-adic valuation bound for 2**a*y+1 with odd unit 3<=y<=upper."""
    # Yu: over Q for p=3 and two bases, the constant before H1*H2*log D
    # is < 6e11, using ln(3)>1, ln(2)<1, and (sqrt(3))**6=27.
    # H1=ln(3)<2, H2=ln(upper), D=max(overhead,3).
    yu = 2_000_000_000_000 * upper.bit_length() * max(overhead, 3).bit_length()
    # Bugeaud's bound with p=3,g=2,E=1 has constant after H1 < 108.
    # b' <= overhead+1, ln(ln(3))+0.4 < 1, and 6*ln(3) < 7.
    bugeaud = 108 * upper.bit_length() * max(7, (overhead + 1).bit_length() + 1)**2
    return min(yu, bugeaud)


def preceding_run_minimum_count(
    total_steps: int, odd_steps: int, lower: int, upper: int, run_length: int, alpha_lower: Fraction,
) -> int:
    """Bound minima whose preceding run has length at least run_length."""
    if run_length > odd_steps or upper < lower:
        return 0
    overhead = total_steps - odd_steps
    minimum_descent = max(1, (run_length * (alpha_lower - 1)) // 1 + 1)
    if minimum_descent > overhead:
        return 0
    if lower >= 3 and run_length > preceding_run_valuation_cap(upper, overhead):
        return 0
    count = coprime_to_six_through(upper) - coprime_to_six_through(lower - 1)
    spacing = (run_length * alpha_lower) // 1 - upper.bit_length() + 1
    if spacing > 0:
        count = min(count, 1 + (overhead - minimum_descent) // spacing)
    return count


def prefix_candidate_count(
    total_steps: int,
    odd_steps: int,
    minimum_lower: int,
    minimum_upper: int,
    depth: int,
    stop_at: int | None = None,
    *,
    gap_budget: tuple[Fraction, tuple[Fraction, ...]] | None = None,
) -> int:
    """Count surviving minima, capped at stop_at when provided."""
    depth = min(depth, total_steps)
    # A node represents n = residue + modulus*q and T^[step](n) = value + scale*q.
    # Only an odd n can be a minimum, and its first step is always above n.
    pending = [(1, 2, 2, 3, 1, 1, minimum_upper)]
    survivors = 0
    while pending:
        residue, modulus, value, scale, step, odds, upper = pending.pop()
        if odds > odd_steps or step - odds > total_steps - odd_steps:
            continue

        q_lower = (minimum_lower - residue + modulus - 1) // modulus
        q_upper = (upper - residue) // modulus
        if gap_budget is not None:
            excess, factors = gap_budget
            offset = modulus * value - scale * residue
            remaining = factors[min(odd_steps - odds, len(factors) - 1)]
            minimum = (offset + modulus * remaining) / (scale * excess)
            index = (minimum - residue) / modulus
            q_lower = max(q_lower, -((-index.numerator) // index.denominator))
        if step == total_steps:
            divisor = modulus - scale
            if divisor <= 0:
                continue
            quotient, remainder = divmod(value - residue, divisor)
            if remainder:
                continue
            q_lower, q_upper = max(q_lower, quotient), min(q_upper, quotient)
        elif scale < modulus:
            q_upper = min(q_upper, (value - residue - 1) // (modulus - scale))

        if q_lower > q_upper:
            continue

        remaining = three_free_progression_count(q_lower, q_upper, residue, modulus)
        if not remaining:
            continue
        if step >= depth:
            survivors += remaining
            if stop_at is not None and survivors >= stop_at:
                return stop_at
            continue

        last_start = residue + modulus * q_upper
        for bit in (0, 1):
            next_residue = residue + bit * modulus
            prior_value = value + bit * scale
            prior_is_odd = prior_value % 2
            multiplier = 1 + 2 * prior_is_odd
            next_value = (multiplier * prior_value + prior_is_odd) // 2
            pending.append((
                next_residue, 2 * modulus, next_value, multiplier * scale,
                step + 1, odds + prior_is_odd, last_start,
            ))

    return survivors


def cycle_minimum_upper_limit(odd_steps: int, grid_size: int, gap_lower: Fraction, log_two_lower: Fraction) -> Fraction:
    """Return the strict upper limit on a cycle minimum from the reciprocal bounds."""
    ordinary = Fraction(odd_steps, 3) / gap_lower
    half_inverse_log_two = 1 / (2 * log_two_lower)
    phase = ordinary * (half_inverse_log_two + Fraction(1, 2 * grid_size))
    phase += Fraction(odd_steps, 3) * half_inverse_log_two
    return min(ordinary, phase)


def phase_point_profile(floor: int, odd_steps: int, gap_lower: Fraction) -> list[tuple[int, int]]:
    """Return the height cutoffs and cumulative odd capacities used in the phase bound."""
    reciprocal_scale = Fraction(odd_steps, 3) / gap_lower
    last_power = max(floor.bit_length(), (reciprocal_scale.numerator // reciprocal_scale.denominator).bit_length())
    last_power = min(400, last_power + 7)

    profile = [(floor, 0)]
    for end, capacity in odd_point_prefix_bounds(floor, last_power, subdivision_power=3):
        first, previous = profile[-1]
        profile.append((end, min(capacity, previous + low_band_capacity(floor, first, end - 1))))
    return profile


def phase_point_cycle_bound(
    floor: int, total_steps: int, odd_steps: int, gap_lower: Fraction,
    gap_upper: Fraction, log_two_lower: Fraction, limit: int,
    *, gap_budget: tuple[Fraction, tuple[Fraction, ...]] | None = None,
) -> int:
    """Combine cyclic point counts with a phase-dependent reciprocal tail."""
    if not limit:
        return 0
    phase_average = 1 / (2 * log_two_lower) + Fraction(gcd(total_steps, odd_steps), 2 * odd_steps) + gap_upper
    original = phase_point_profile(floor, odd_steps, gap_lower)
    profile = original
    if gap_budget is not None:
        excess, factors = gap_budget
        if floor * excess < Fraction(5, 3) or original[-1][0].bit_length() > odd_steps:
            tail = 1 - factors[-1]
            profile = [(floor, 0)]
            for end, capacity in original[1:]:
                first, previous = profile[-1]
                available = gap_budget_minimum_count(odd_steps, first, end - 1, excess, tail)
                profile.append((end, min(capacity, previous + available)))

    ordinary_weight = Fraction(0)
    phase_cutoffs = []
    for index, (end, capacity) in enumerate(profile[1:], 1):
        first = profile[index - 1][0]
        ordinary_weight += capacity * (Fraction(1, 3 * first) - Fraction(1, 3 * end))
        tail_per_orbit = Fraction(odd_steps, 3 * end)
        if gap_lower > tail_per_orbit:
            bound = ordinary_weight / (gap_lower - tail_per_orbit)
            limit = min(limit, max(0, (bound.numerator - 1) // bound.denominator))

        coefficient = gap_lower - phase_average * tail_per_orbit
        if phase_average >= 1 or coefficient <= 0:
            continue
        # Fold every odd x into [end,2*end) by a power of 2. Its folded
        # logarithmic phase lies within gap/ln(2) of a shifted r-point
        # grid, r=R/gcd(S,R), since the partial logarithmic corrections
        # have range at most the whole gap. The phase estimate bounds
        # the folded reciprocal sum by R*phase_average/end.
        # Unfolding x<end adds the decreasing excess (1-2**(-k))/x,
        # k=ceil(log_2(end/x)). Unfolding x>=end can only lose weight.
        weight = original_weight = Fraction(0)
        previous = folded_reciprocal_excess(floor, end)
        for (cutoff, cumulative), (_, original_cumulative) in zip(profile[1:index + 1], original[1:index + 1]):
            excess = folded_reciprocal_excess(cutoff, end)
            weight += cumulative * (previous - excess)
            original_weight += original_cumulative * (previous - excess)
            previous = excess
        bound = weight / coefficient
        phase_cutoffs.append((original_weight / coefficient, index, coefficient))
        limit = min(limit, max(0, (bound.numerator - 1) // bound.denominator))
    overhead = total_steps - odd_steps
    limit = priced_phase_cycle_bound(floor, overhead, profile, phase_cutoffs, limit)
    return run_head_cycle_bound(
        profile, odd_steps, overhead, gap_lower, limit, gap_budget=gap_budget,
        phase_average=phase_average, preferred_cutoffs=tuple(index for _, index, _ in sorted(phase_cutoffs)[:3]),
    )


def folded_reciprocal_excess(value: int, cutoff: int) -> Fraction:
    """Give the positive excess at value, including the gap factor 1/3."""
    if value >= cutoff:
        return Fraction(0)
    power = (cutoff // value).bit_length() - 1
    multiplier = 1 << power
    if value * multiplier < cutoff:
        multiplier *= 2
    return Fraction(multiplier - 1, 3 * value * multiplier)


def cumulative_capacity_weight(
    scores: Iterable[tuple[int | Fraction, int, int]], cumulative: list[int],
) -> Fraction:
    """Maximize weight under nested capacity bounds, in score order."""
    remaining = cumulative.copy()
    weight = Fraction(0)
    # At any score threshold, if a processed slot was rejected, some
    # prefix containing it is full. The largest full prefix accounts
    # for every rejected slot, so the number filled is maximal.
    for score, band, available in sorted(scores, reverse=True):
        if score <= 0:
            break
        take = min(available, min(remaining[band:]))
        if take:
            weight += score * take
            for index in range(band, len(remaining)):
                remaining[index] -= take
    return weight


def run_head_band_classes(
    first: int, end: int, factors: tuple[Fraction, ...], incoming: tuple[tuple[int, int], ...],
    gap_budget: tuple[Fraction, tuple[Fraction, ...]] | None,
) -> list[tuple[Fraction, int, int, int]]:
    """Bound run heads by per-head gap, length, incoming cost and residue capacity."""
    classes = []
    last_length = len(factors) - 1
    for length in range(1, len(factors)):
        pooled = length == last_length
        modulus = 1 << (length + int(not pooled))
        residue = (1 << length) - 1
        lower = first
        if gap_budget is not None:
            excess, tail_factors = gap_budget
            ratio = 0 if pooled else 1 - factors[length]
            threshold = (1 + ratio - 2 * (1 - tail_factors[-1])) / excess
            lower = max(lower, -((-threshold.numerator) // threshold.denominator))
        if lower >= end:
            continue
        inverse = pow(modulus, -1, 9)
        weight = (1 if pooled else factors[length]) / Fraction(lower)
        for residue_nine, cost in incoming:
            representative = residue + modulus * ((residue_nine - residue) * inverse % 9)
            count = (end - 1 - representative) // (9 * modulus)
            count -= (lower - 1 - representative) // (9 * modulus)
            if count:
                classes.append((weight, length, cost, count))
    return classes


def run_head_cycle_bound(
    profile: list[tuple[int, int]], odd_steps: int, overhead: int, gap_lower: Fraction, limit: int,
    *, gap_budget: tuple[Fraction, tuple[Fraction, ...]] | None = None,
    phase_average: Fraction | None = None, preferred_cutoffs: tuple[int, ...] = (),
) -> int:
    """Pack positively weighted odd runs against length, excess and point capacities."""
    if not limit or not overhead or len(profile) < 2:
        return limit
    endpoints = [end for end, _ in profile]
    center = bisect_left(endpoints, Fraction(odd_steps, 3) / gap_lower)
    first_cutoff = max(1, min(len(profile) - 1, center - 4))
    last_cutoff = min(len(profile) - 1, center + 6)
    cutoffs = sorted({first_cutoff, last_cutoff, *range(first_cutoff, last_cutoff, 2), *preferred_cutoffs})
    last_cutoff = cutoffs[-1]
    ratio = Fraction(2, 3)
    last_length = min(10, odd_steps + 1)
    factors = tuple(1 - ratio**v for v in range(last_length + 1))
    incoming = tuple(
        (r, next(e - 1 for e in range(2, 8) if pow(2, e, 9) * r % 9 in (4, 7)))
        for r in (1, 2, 4, 5, 7, 8)
    )
    bands = [run_head_band_classes(first, end, factors, incoming, gap_budget)
             for first, end in zip(endpoints[:last_cutoff], endpoints[1:last_cutoff + 1])]
    length_prices = [Fraction(0), Fraction(1, 3)]
    length_prices.extend(factors[v+1] - factors[v] for v in range(1, last_length, 2))
    prices = [(a, max(0, 1 - a * last_length, *(factors[v] - a * v for v in range(1, last_length))))
              for a in length_prices]
    score_scale = 1 << 32
    for index in cutoffs:
        cutoff = endpoints[index]
        cumulative = [count for _, count in profile[1:index + 1]]
        occupied = [run_slots_below(end, cutoff, last_length) for end in endpoints[1:index + 1]]
        models = [(cutoff * gap_lower, prices, bands[:index], False)]
        if phase_average is not None and phase_average < 1:
            phase_coefficient = cutoff * gap_lower - phase_average * Fraction(odd_steps, 3)
            if phase_coefficient > 0:
                phase_prices = [
                    (phase_coefficient * Fraction(a, 4 * odd_steps), phase_coefficient * Fraction(b, 4 * overhead))
                    for a, b in ((0, 0), (1, 0), (0, 1), (0, 2), (1, 1), (2, 1))
                ]
                folded = []
                for first, classes in zip(endpoints[:index], bands):
                    weights = folded_run_weights(first, cutoff, last_length)
                    folded.append([(min(weight, weights[v]), v, e, count) for weight, v, e, count in classes])
                models.append((phase_coefficient, phase_prices, folded, True))
        slot_layers = []
        if len(models) > 1:
            layers = sorted({max(1, index - offset) for offset in (0, 4, 9, 16)})
            for layer in layers:
                end = endpoints[layer]
                slots = [run_slots_below(band_end, end, last_length) for band_end in endpoints[1:index + 1]]
                slot_layers.append((profile[layer][1], slots))
        for initial_coefficient, model_prices, model_bands, use_layers in models:
            # Round gains upward and charges downward on one common grid.
            # The exact prices still determine the coefficient and the allowance.
            gain_bands = []
            for classes in model_bands:
                gains = []
                for weight, length, extra, count in classes:
                    gain = cutoff * weight * score_scale
                    gains.append((-((-gain.numerator) // gain.denominator), length, extra, count))
                gain_bands.append(gains)
            for length_price, extra_price in model_prices:
                coefficient = initial_coefficient - length_price * odd_steps - extra_price * overhead
                if coefficient <= 0:
                    continue
                length_charge = length_price * score_scale // 1
                extra_charge = extra_price * score_scale // 1
                gains = [
                    (gain - length_charge * length - extra_charge * extra, band, length, count)
                    for band, classes in enumerate(gain_bands)
                    for gain, length, extra, count in classes
                    if gain > length_charge * length + extra_charge * extra
                ]
                for slot_price in (Fraction(0), Fraction(1, 8), Fraction(1, 3)):
                    slot_charge = slot_price * score_scale // 1
                    scores = [
                        (gain - slot_charge * min(length, occupied[band]), band, count)
                        for gain, band, length, count in gains
                    ]
                    surplus = slot_price * cumulative[-1] + cumulative_capacity_weight(scores, cumulative) / score_scale
                    bound = surplus / coefficient
                    limit = min(limit, max(0, (bound.numerator - 1) // bound.denominator))
                    if not limit:
                        return 0
                if use_layers:
                    surplus = layered_run_surplus(gains, slot_layers, cumulative) / score_scale
                    bound = surplus / coefficient
                    limit = min(limit, max(0, (bound.numerator - 1) // bound.denominator))
                    if not limit:
                        return 0
    return limit


def run_slots_below(band_end: int, cutoff: int, last_length: int) -> int:
    """Count the initial run values always below cutoff for a head below band_end."""
    slots = 0
    while slots < last_length and band_end * 3**slots <= cutoff * 2**slots:
        slots += 1
    return slots


def layered_run_surplus(
    scores: list[tuple[int, int, int, int]], layers: list[tuple[int, list[int]]], cumulative: list[int],
) -> Fraction:
    """Choose nonnegative slot prices and certify their exact scaled surplus."""
    allowance = 0
    for capacity, slots in reversed(layers):
        thresholds = []
        for score, band, length, count in scores:
            demand = min(length, slots[band])
            if demand:
                thresholds.append(((score + demand - 1) // demand, demand * count))
        remaining = capacity
        for price, demand in sorted(thresholds, reverse=True):
            remaining -= demand
            if remaining < 0:
                allowance += price * capacity
                scores = [(score - price * min(length, slots[band]), band, length, count)
                          for score, band, length, count in scores
                          if score > price * min(length, slots[band])]
                break
    return allowance + cumulative_capacity_weight(((score, band, count) for score, band, _, count in scores), cumulative)


def folded_run_weights(first: int, cutoff: int, last_length: int) -> list[Fraction]:
    """Bound each run's folded excess, pooling the geometric tail at last_length."""
    weights = [Fraction(0)]
    height = Fraction(first + 1)
    for _ in range(last_length):
        value = (height.numerator - 1) // height.denominator
        weights.append(weights[-1] + folded_reciprocal_excess(value, cutoff))
        height *= Fraction(3, 2)
    if height <= cutoff:
        weights[-1] += Fraction(2, 3)**last_length / first
    return weights


def priced_phase_cycle_bound(
    floor: int, overhead: int, profile: list[tuple[int, int]],
    cutoffs: list[tuple[Fraction, int, Fraction]], limit: int,
) -> int:
    """Charge inverse halving costs against the phase surplus below a cutoff."""
    if not limit or not cutoffs:
        return limit
    candidates = sorted(cutoffs)[:32]
    last_band = max(index for _, index, _ in candidates)
    # Leave the far lower bands unpriced if the profile is very long.
    first_band = max(0, min(index for _, index, _ in candidates) - 64)
    endpoints = [value for value, _ in profile]
    for depth in (1, 3, 5, 7):
        previous_candidates = []
        if depth == 7:
            # A preceding value below X can contribute only if the
            # current value is below X*((3+1/B)/2)**depth.
            growth = Fraction(3 * floor + 1, 2 * floor)**depth
            for _, index, coefficient in candidates[:16]:
                end = bisect_left(endpoints, endpoints[index] * growth)
                if end < len(profile):
                    previous_candidates.append((index, end, coefficient))
        allocations = []
        support = max((end for _, end, _ in previous_candidates), default=last_band)
        for band in range(first_band, max(last_band, support)):
            first, end = profile[band][0], profile[band + 1][0]
            required = reverse_floor_requirements(floor, end - 1, depth)
            distribution = sorted(Counter(cost for cost in reverse_floor_costs(required) if cost is not None).items())
            allocations.append(priced_band_limits(floor, first, end - 1, depth, distribution))

        for _, index, coefficient in candidates:
            cutoff = profile[index][0]
            weights = [folded_reciprocal_excess(value, cutoff) for value, _ in profile[:index + 1]]
            unpriced = sum(profile[j + 1][1] * (weights[j] - weights[j + 1]) for j in range(first_band))
            unpriced += profile[first_band][1] * weights[first_band]
            cumulative = [count for _, count in profile[first_band + 1:index + 1]]
            # Every inverse window counts each exponent depth times
            # under rotation. Thus the total per-point extra cost is
            # at most K*(S-R). The band allocations give upper bounds
            # by making the cheapest eligible slots available first.
            for numerator in (0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 16):
                price = coefficient * Fraction(numerator, 32 * overhead)
                scores = [
                    (weights[first_band + band] - price * cost, band, count)
                    for band, allocation in enumerate(allocations[:len(cumulative)])
                    for cost, count in allocation
                ]
                surplus = unpriced + cumulative_capacity_weight(scores, cumulative)
                bound = surplus / (coefficient - price * overhead)
                limit = min(limit, max(0, (bound.numerator - 1) // bound.denominator))
                if not limit:
                    return 0
        if previous_candidates:
            limit = previous_phase_cycle_bound(
                floor, overhead, depth, profile, first_band, allocations, previous_candidates, limit,
            )
    return limit


def previous_phase_cycle_bound(
    floor: int, overhead: int, depth: int, profile: list[tuple[int, int]], first_band: int,
    allocations: list[list[tuple[Fraction, int]]], candidates: list[tuple[int, int, Fraction]], limit: int,
) -> int:
    """Transfer part of the excess to an earlier odd value on each cycle."""
    numerator = floor**depth
    denominator = (3 * floor + 1)**depth

    def previous_lower(first: int, halvings: int) -> int:
        scaled = (first * numerator) << halvings
        return max(floor, (scaled + denominator - 1) // denominator)

    previous_heights = [
        [(cost, count, previous_lower(first, int(depth * (1 + cost)))) for cost, count in allocation]
        for (first, _), allocation in zip(profile[first_band:], allocations)
    ]
    for index, end, coefficient in candidates:
        cutoff = profile[index][0]
        weights = [folded_reciprocal_excess(x, cutoff) for x, _ in profile[:end]]
        early = [folded_reciprocal_excess(previous_lower(x, depth), cutoff) for x, _ in profile[:first_band + 1]]
        later = [
            [(cost, count, folded_reciprocal_excess(previous, cutoff)) for cost, count, previous in band]
            for band in previous_heights[:end - first_band]
        ]
        cumulative = [count for _, count in profile[first_band + 1:end + 1]]
        for mix in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
            # Shifting the excess by a fixed number of odd steps
            # preserves its sum on any cycle. From the actual h-step
            # product, the earlier value is >= 2**A*x/(3+1/B)**h.
            # Thus the new weight decreases with the inverse cost,
            # just like the penalty. Cheapest-slot filling still applies.
            early_weights = [(1 - mix) * w + mix * v for w, v in zip(weights, early)]
            unpriced = sum(profile[j + 1][1] * (early_weights[j] - early_weights[j + 1])
                           for j in range(first_band))
            unpriced += profile[first_band][1] * early_weights[-1]
            for part in range(1, 6):
                price = coefficient * Fraction(part, 8 * overhead)
                scores = [
                    ((1 - mix) * weights[first_band + j] + mix * value - price * cost, j, count)
                    for j, band in enumerate(later)
                    for cost, count, value in band
                ]
                surplus = unpriced + cumulative_capacity_weight(scores, cumulative)
                bound = surplus / (coefficient - price * overhead)
                limit = min(limit, max(0, (bound.numerator - 1) // bound.denominator))
    return limit


def solution_count_upper_bound(
    total_steps: int, odd_steps: int, min_value: int = 3, prefix_limit: int = 0, *,
    successor_weights: bool = False, preceding_run: int = 0, maximum_minimum: int | None = None,
) -> int:
    """Bound words in sols(S, R) under the floor and optional minimum's preceding run length."""
    if min_value < 3:
        raise ValueError("min_value must be at least 3")
    if preceding_run < 0:
        raise ValueError("preceding_run must be nonnegative")
    if not 0 < odd_steps < total_steps:
        return 0
    gap = positive_gap_bounds(total_steps, odd_steps)
    if gap is None:
        return 0
    gap_lower, gap_upper, log_two, terms = gap

    grid_size = odd_steps // gcd(total_steps, odd_steps)
    minimum_limit = cycle_minimum_upper_limit(odd_steps, grid_size, gap_lower, log_two[0])
    largest_minimum = (minimum_limit.numerator - 1) // minimum_limit.denominator
    if maximum_minimum is not None:
        largest_minimum = min(largest_minimum, maximum_minimum)
    if largest_minimum < min_value:
        return 0
    budget_upper = gap_upper
    if gap_upper < 1 and gap_upper - gap_lower > gap_lower**2:
        _, budget_upper, _, _ = positive_gap_bounds(total_steps, odd_steps, quadratic_error=True)
    gap_budget = gap_spending_bounds(odd_steps, budget_upper)
    candidate_floor = min_value
    if gap_budget is not None:
        excess, factors = gap_budget
        tail = 1 - factors[-1]
        candidate_floor = max(candidate_floor, gap_budget_minimum_floor(odd_steps, excess, tail))
    candidate_floor_units = coprime_to_six_through(candidate_floor - 1)
    certified_minima = coprime_to_six_through(largest_minimum) - candidate_floor_units
    if certified_minima <= 0:
        return 0
    if gap_upper < log_two[0] and total_steps <= 2 * odd_steps:
        _, integer_limit, excluded = phase_support_certificate(total_steps, odd_steps)
        if excluded:
            return 0
        integer_maximum = (integer_limit.numerator - 1) // integer_limit.denominator
        largest_minimum = min(largest_minimum, integer_maximum)
        certified_minima = coprime_to_six_through(largest_minimum) - candidate_floor_units
        if certified_minima > 0:
            certified_minima = phase_window_cycle_bound(
                total_steps, odd_steps, grid_size, candidate_floor,
                gap_lower, gap_upper, log_two[0], certified_minima,
            )
    if certified_minima <= 0:
        return 0
    prefix_gap = gap_upper if largest_minimum.bit_length() <= total_steps else 2 * gap_upper
    if gap_budget is not None:
        certified_minima = min(
            certified_minima, split_gap_budget_minimum_count(
                odd_steps, candidate_floor, largest_minimum, excess, factors, prefix_gap,
            ),
        )
    if preceding_run:
        alpha_lower = Fraction(total_steps, odd_steps) - gap_upper / (odd_steps * log_two[0])
        certified_minima = min(certified_minima, preceding_run_minimum_count(
            total_steps, odd_steps, candidate_floor, largest_minimum, preceding_run, alpha_lower,
        ))
    certified_minima = min(certified_minima, minimum_gap_count(candidate_floor, largest_minimum + 1, prefix_gap))
    if certified_minima == 0:
        return 0
    if candidate_floor >= 2**14:
        gap_count = cycle_gap_sum_bound(candidate_floor) / gap_lower
        certified_minima = min(certified_minima, (gap_count.numerator - 1) // gap_count.denominator)
        if certified_minima == 0:
            return 0

    first_odd = candidate_floor
    while first_odd % 6 not in (1, 5):
        first_odd += 1
    lower = packed_cycle_bound(first_odd, odd_steps, gap_lower, certified_minima, log_two, terms)
    lower = halving_cost_count_bound(total_steps, odd_steps, candidate_floor, lower,
                                     gap_lower, log_two, terms)
    lower = low_band_cycle_bound(candidate_floor, odd_steps, gap_lower, lower)
    lower = joint_band_cycle_bound(candidate_floor, total_steps, odd_steps, gap_lower, lower)
    if successor_weights:
        lower = successor_band_cycle_bound(candidate_floor, total_steps, odd_steps, gap_lower, lower)
    lower = split_minimum_cycle_bound(candidate_floor, odd_steps, gap_lower, lower)
    lower = phase_point_cycle_bound(
        candidate_floor, total_steps, odd_steps, gap_lower, gap_upper, log_two[0], lower, gap_budget=gap_budget,
    )
    if lower > 0 and prefix_limit > 0:
        lower = prefix_candidate_count(
            total_steps, odd_steps, candidate_floor, largest_minimum, prefix_limit,
            stop_at=lower, gap_budget=gap_budget,
        )

    return total_steps * lower


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("total_steps", type=int, metavar="S")
    parser.add_argument("odd_steps", type=int, metavar="R")
    parser.add_argument("--min-value", type=int, default=3, metavar="B")
    parser.add_argument("--max-minimum", type=int, metavar="U")
    parser.add_argument("--prefix-limit", type=int, default=0, metavar="STEPS")
    parser.add_argument("--preceding-run-at-least", type=int, default=0, metavar="ODDS")
    parser.add_argument("--successor-weights", action="store_true")
    args = parser.parse_args()
    if (args.total_steps < 1 or args.odd_steps < 0 or args.min_value < 3
            or args.prefix_limit < 0 or args.preceding_run_at_least < 0):
        parser.error("require S >= 1, R >= 0, B >= 3, and nonnegative prefix and preceding-run limits")

    bound = solution_count_upper_bound(
        args.total_steps, args.odd_steps, args.min_value, args.prefix_limit,
        successor_weights=args.successor_weights, preceding_run=args.preceding_run_at_least,
        maximum_minimum=args.max_minimum,
    )
    if args.max_minimum is not None:
        print(f"Counting only cycles with minimum at most {args.max_minimum}.")
    if args.preceding_run_at_least:
        print(f"Counting only cycles whose minimum follows a run of at least {args.preceding_run_at_least} odd values.")
    print(f"S={args.total_steps}, R={args.odd_steps}, B={args.min_value}: N <= {bound}")
    if bound < args.total_steps:
        print("Excluded by the count bound.")


if __name__ == "__main__":
    main()
