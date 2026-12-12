"""Bound the sum of the logarithmic gaps of cycles above a given floor.

On the union of any family of positive cycles, every fixed iterate of T
is injective. For n in [2**t,2**(t+1)), a prefix of t steps with j odd
steps puts T**t(n) below 2*(3+1/B)**j when the cycle minimum is >= B.
If this image is below 2**t, counts from earlier shells bound the number
of such starts. The remaining starts are bounded by a binomial parity
tail, since each word occupies just one residue modulo 2**t.

The odd-point bound instead uses a fixed number m of odd-to-odd
transitions. If the first t shortcut steps contain at most m odd
inputs, the m-th subsequent odd value has not appeared before t. For
an odd start n < X, that odd image is below X*(3+1/B)**m / 2**t. It
is injective on odd cyclic points for fixed m. We take t = ceil(log_2 X)
and count all remaining prefixes, discarding a prefix whenever its
uniform height bound goes below the common floor B. These constraints
give cumulative bounds A(X) on odd cyclic points below X.

For the infinite tail use a = 24/25, b = 9827/10000 and X = 2**t.
For B >= 2**14, log_2(3+1/B) < 317/200. With m = floor(62*t/100),
the good odd images land below 2**(b*t), and the bad words number at
most 2**(959*t/1000), from the generating function at 62/38. Assume
A(2**k) <= C*2**(a*k) for all k<t. For t >= 400, ceil(b*t) < t and
a*(1-b)*t >= 6, so the good images number at most
C*2**(a*ceil(b*t)) <= C*2**(a*t)/32. The bad contribution is below
(4/5)*2**(a*t), since (a-959/1000)*t >= 2/5. Thus the envelope
propagates for C >= 1. Summing by parts on the cutoffs X gives the
gap bound, using A(X_next)*(1/X - 1/X_next)/3 for each interval.
In the tail we group every 25 dyadic cutoffs to bound this sum by a
geometric series.

For the sharper asymptotic count, let Gamma be an absolute upper bound
on the total gap (the coarser cyclic-point estimate in global_cycle_bound
already proves this sum is finite). For any point x of a cycle with S
steps and R odd steps, c=sum_i 3**(R-1-i)*2**P_i with P_i<=S-R+i, so
c<2**(S-R)*3**R<2**(2*S). Since D is a positive integer and D*x=c,
t=floor(log_2(x))<2*S. For each prefix of at most t steps its entire
multiplicative correction over (3**j/2**length) is at most exp(2*Gamma),
using at most two laps of the same cycle. This applies at every height.

Put alpha=log_2(3), p=1/alpha and h=-p*log_2(p)-(1-p)*log_2(1-p).
For a word of length t, let A(j) count its first j odd inputs. Under
independent Bernoulli(p) bits Z_j=A(j)-p*j is a centered bounded walk.
We use a logarithmic boundary at both ends. For either sign of the
increments, survival above -a-g(j), with a>=0 and g(j)=b*ln(j+1), has
probability O_b((1+a)/sqrt(n)) through time n. Here is a derivation
from the flat-boundary inequality of Addario-Berry and Reed, Lemma
3(iii), arxiv.org/abs/0802.2491. Let tau be the first crossing below
-a-g(j), m=floor(n/2) and M a bound on one increment. The flat bound
gives P(tau>j)=O((1+a+g(j))/sqrt(j+1)). Bounded optional stopping yields
    E[Z_m; tau>m] = -E[Z_tau; tau<=m]
        <= a+M+sum_{k=1}^m (g(k)-g(k-1))*P(tau>=k) = O_b(1+a),
since the sum is bounded by a constant times
sum_{k>=1}(1+a+ln(k+1))/k**(3/2). On survival to m, flatten the remaining
boundary at -a-g(n) and apply the flat inequality again. The resulting
bound is O(n**(-1/2)) times E[1+a+g(n)+Z_m; tau>m]. The last expectation
is O_b(1+a) by the stopped-height bound and the crude bound on
g(n)*P(tau>m). This proves the stated survival estimate uniformly in a.

In shell [2**t,2**(t+1)), choose a fixed B with h*B>1 and an integer d>0.
At step j put ell_j=ceil(B*log_2(min(j,t-j)+1)). A point whose j-th
iterate is below 2**(t-d-ell_j) for any 1<=j<=t is counted by the sum of
the cyclic-point capacities below those cutoffs, using injectivity at
each fixed j. Every remaining word satisfies
    Z_j >= -a-b*ln(min(j,t-j)+1)
for constants a,b from d,B and the bounded prefix correction. In
particular Z_t>=-a. For an endpoint in [u,u+1), split the path into
three pieces. The first and reversed last pieces satisfy logarithmic
boundaries starting at shifts a and a+max(u+1,0), respectively. Their
combined survival probability is O((1+max(u,0))/t). Independently, the
middle piece has probability O(t**(-1/2)) to land in the required unit
interval, by the binomial local bound. Each word has tilted probability
2**(-h*t)*(p/(1-p))**Z_t. Undoing the tilt and summing the geometrically
discounted endpoint bins bounds the surviving words by
O(2**(h*t)/(t+1)**(3/2)). The parity-residue bijection counts at most
one starting value in the shell per word.

Let F(t) count all cyclic points below 2**t, and E(t)=2**(h*t)/(t+1)**(3/2).
The shell argument gives
    F(t+1) <= F(t) + sum_{j=1}^t F(t-d-ell_j) + O(E(t)).
For large t all t-d-ell_j>=t/2. Thus the sum of earlier envelopes divided
by E(t) is at most 2**(5/2-h*d)*sum_{k>=1} k**(-h*B). Choose d so this is
strictly below 2**h-1. Since E(t+1)/E(t) tends to 2**h, induction with a
sufficiently large constant gives F(t)=O(E(t)). In particular the count
of *all* cyclic points below X is O(X**h/log(X)**(3/2)). Summing over
shells bounds the total gap of cycles with minima >=X by
O(X**(h-1)/log(X)**(3/2)). Also sum(x**(-h)) over cyclic points converges,
by the summable dyadic factor (t+1)**(-3/2).
"""

import argparse
from bisect import bisect_right
from collections.abc import Iterator
from decimal import Decimal
from fractions import Fraction
from functools import cache, lru_cache
from math import comb

def not_divisible_by_three_through(value: int) -> int:
    return value - value // 3


def coprime_to_six_through(limit: int) -> int:
    return (limit + 5) // 6 + (limit + 1) // 6


def shell_counts(floor: int, stop: int) -> list[tuple[int, int]]:
    """Upper bounds on all and odd cyclic points, through shell stop-1."""
    if floor < 2:
        raise ValueError("require a floor >= 2")
    first_power = floor.bit_length() - 1
    if first_power >= stop:
        return []
    image_limits = []
    numerator, denominator = 2, 1
    for _ in range(stop):
        image_limits.append(numerator // denominator)
        numerator *= 3 * floor + 1
        denominator *= floor

    counts: list[tuple[int, int]] = []
    prefix = [0]
    for power in range(first_power, stop):
        first, end = max(floor, 1 << power), 1 << (power + 1)
        # A positive cycle contains an odd step, after which no state is
        # divisible by 3. Only odd states contribute to the gap identity.
        all_cap = not_divisible_by_three_through(end - 1) - not_divisible_by_three_through(first - 1)
        odd_cap = coprime_to_six_through(end - 1) - coprime_to_six_through(first - 1)
        remaining, remaining_odd = 1 << power, 1 << (power - 1)

        for odd_count in range(power + 1):
            image_limit = image_limits[odd_count]
            if image_limit >= first:
                break
            remaining -= comb(power, odd_count)
            if odd_count:
                remaining_odd -= comb(power - 1, odd_count - 1)
            images = 0
            if image_limit >= floor:
                image_power = image_limit.bit_length() - 1
                index = image_power - first_power
                image_first = max(floor, 1 << image_power)
                available = not_divisible_by_three_through(image_limit)
                available -= not_divisible_by_three_through(image_first - 1)
                images = prefix[index] + min(available, counts[index][0])
            all_cap = min(all_cap, remaining + images)
            odd_cap = min(odd_cap, remaining_odd + images)

        counts.append((all_cap, min(odd_cap, all_cap)))
        prefix.append(prefix[-1] + all_cap)
    return counts


def odd_prefix_distribution(
    floor: int, end: int, steps: int, powers: list[tuple[int, int]],
) -> tuple[int, list[int]]:
    """Count odd-start prefixes with each possible final odd count."""
    # At depths through 'unrestricted', even the all-even upper
    # envelope remains above floor. At depth 1 we require an odd start.
    unrestricted = max(1, (end // floor).bit_length() - 1)
    counts = [0] + [comb(unrestricted - 1, j) for j in range(unrestricted)]
    required = 0
    for depth in range(unrestricted, steps + 1):
        numerator, denominator = powers[required]
        # The bound at depth i with j odd inputs is
        # end*(3+1/B)**j / 2**i. The minimum j grows by at most 1.
        crosses_floor = end * numerator < (floor * denominator) << depth
        if depth == unrestricted:
            if crosses_floor:
                counts = counts[1:]
                required += 1
            continue
        following = [x + y for x, y in zip(counts, counts[1:])]
        if crosses_floor:
            required += 1
        else:
            following.insert(0, counts[0])
        counts = following + [counts[-1]]
    return required, counts


def odd_point_prefix_bounds(floor: int, stop: int, subdivision_power: int = 2) -> Iterator[tuple[int, int]]:
    """Yield cutoffs and odd cyclic point counts below them."""
    if floor < 2:
        raise ValueError("require a floor >= 2")
    first_power = floor.bit_length() - 1
    if first_power >= stop:
        return
    powers = [(1, 1)]
    for _ in range(stop):
        numerator, denominator = powers[-1]
        powers.append((numerator * (3 * floor + 1), denominator * floor))

    cutoffs = [floor]
    counts = [0]
    for power in range(first_power, stop):
        start = 1 << power
        step = 1 << max(0, power - subdivision_power)
        for end in range(start + step, 2 * start + 1, step):
            if end <= floor:
                continue
            steps = (end - 1).bit_length()
            required, distribution = odd_prefix_distribution(floor, end, steps, powers)
            remaining = sum(distribution)
            capacity = counts[-1] + coprime_to_six_through(end - 1) - coprime_to_six_through(cutoffs[-1] - 1)
            capacity = min(capacity, remaining)
            for odd_steps, count in enumerate(distribution, required):
                numerator, denominator = powers[odd_steps]
                image_limit = (end * numerator // denominator) >> steps
                if image_limit >= end - 1:
                    break
                remaining -= count
                images = 0
                if image_limit >= floor:
                    index = bisect_right(cutoffs, image_limit + 1) - 1
                    images = counts[index] + coprime_to_six_through(image_limit)
                    images -= coprime_to_six_through(cutoffs[index] - 1)
                    if index + 1 < len(cutoffs):
                        images = min(images, counts[index + 1])
                capacity = min(capacity, remaining + images)
            cutoffs.append(end)
            counts.append(capacity)
            yield end, capacity


@cache
def cycle_point_certificate(floor: int) -> tuple[list[int], list[int], int, Fraction]:
    """Return monotone count bounds, the tail scale, and the gap bound."""
    if floor < 2**14:
        raise ValueError("the tail certificate requires a floor >= 2**14")
    first_power = floor.bit_length() - 1
    start_tail = max(first_power, 400)
    cutoffs = [floor]
    counts = [0]
    for end, capacity in odd_point_prefix_bounds(floor, start_tail):
        cutoffs.append(end)
        counts.append(capacity)
    for i in range(len(counts) - 2, -1, -1):
        counts[i] = min(counts[i], counts[i + 1])

    weight = Fraction(0)
    scale = 1
    for first, end, capacity in zip(cutoffs, cutoffs[1:], counts[1:]):
        weight += capacity * (Fraction(1, 3 * first) - Fraction(1, 3 * end))
        if (end & (end - 1)) == 0:
            power = end.bit_length() - 1
            envelope = 1 << (24 * power // 25)
            scale = max(scale, (capacity + envelope - 1) // envelope)
    tail = Fraction(50 * scale, 3 * (1 << ((start_tail + 1) // 25)))
    return cutoffs, counts, scale, weight + tail


def cycle_gap_sum_bound(floor: int) -> Fraction:
    """Return a rigorous upper bound on the sum over all cycles above floor."""
    return cycle_point_certificate(floor)[3]


@cache
def minimum_prefix_count(floor: int, steps: int) -> int:
    """Count parity prefixes which could start at a cycle minimum."""
    if steps == 0:
        return 1
    powers = [(1, 1)]
    for _ in range(steps):
        numerator, denominator = powers[-1]
        powers.append((numerator * (3 * floor + 1), denominator * floor))
    # At a minimum n, the required inequality after i steps is
    # n <= T**i(n) <= n*(3+1/B)**j / 2**i. Cancel n on both sides.
    return sum(odd_prefix_distribution(floor, floor, steps, powers)[1])


def minimum_cutoff_for_count(floor: int, capacity: int) -> int:
    """Choose an interval starting at floor with at most capacity minima."""
    if not capacity:
        return floor
    lower = 0
    # Both OOE and OOO satisfy all relative prefix constraints, and
    # any concatenation of them does. Thus this upper depth has too
    # many prefixes, whereas depth zero has just one.
    upper = 3 * capacity.bit_length()
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if minimum_prefix_count(floor, middle) <= capacity:
            lower = middle
        else:
            upper = middle
    # Each prefix occurs in one residue modulo 2**lower.
    return floor + (1 << lower)


@lru_cache(maxsize=256)
def gap_minimum_prefix_counts(steps: int, multiplier: Fraction, *, odd_start: bool = True) -> tuple[int, ...]:
    """Count words satisfying 3**odd_count*multiplier >= 2**depth at every prefix."""
    counts = [int(not odd_start), 1]
    correction = multiplier
    totals = [1]
    for depth in range(1, steps + 1):
        if depth > 1:
            counts = [counts[0], *(a + b for a, b in zip(counts, counts[1:])), counts[-1]]
        if correction < 1 << depth:
            counts = counts[1:]
            correction *= 3
        totals.append(sum(counts))
    return tuple(totals)


def minimum_gap_count(floor: int, cutoff: int, prefix_gap: Fraction) -> int:
    """Bound minima in [floor, cutoff) under a gap budget for their shell-depth prefixes."""
    if cutoff <= floor:
        return 0
    first_shell = floor.bit_length() - 1
    last_shell = (cutoff - 1).bit_length() - 1
    # ln(2)>2/3, and at most last_shell bits are needed for the trivial count.
    exponent = 3 * prefix_gap / 2
    correction_bits = min(last_shell, -((-exponent.numerator) // exponent.denominator))
    multiplier = Fraction(1 << correction_bits)
    if prefix_gap < 1:
        multiplier = min(multiplier, 1 / (1 - prefix_gap))
    counts = gap_minimum_prefix_counts(last_shell, multiplier)
    capacity = 0
    for shell in range(first_shell, last_shell + 1):
        low = max(floor, 1 << shell)
        high = min(cutoff, 1 << (shell + 1))
        available = coprime_to_six_through(high - 1) - coprime_to_six_through(low - 1)
        capacity += min(available, counts[shell])
    return capacity


def gap_sum_cycle_count_bound(floor: int, gap_lower: Fraction, limit: int) -> int:
    """Bound the count of cycles with gap >= gap_lower by splitting at minima."""
    first_cutoff = max(2**14, floor)
    units_below = coprime_to_six_through(floor - 1)
    low_offset = coprime_to_six_through(first_cutoff - 1) - units_below
    if low_offset >= limit:
        return limit
    endpoints, counts, scale, total_gap = cycle_point_certificate(first_cutoff)

    def low_count(cutoff: int) -> int:
        index = bisect_right(endpoints, cutoff) - 1
        units = coprime_to_six_through(cutoff - 1)
        available = counts[index] + units - coprime_to_six_through(endpoints[index] - 1)
        if index + 1 < len(endpoints):
            available = min(available, counts[index + 1])
        else:
            power = (cutoff - 1).bit_length()
            envelope = scale << ((24 * power + 24) // 25)
            available = min(available, envelope)
        if cutoff == floor:
            return 0
        prefix_count = minimum_prefix_count(floor, (cutoff - floor - 1).bit_length())
        gap_capacity = minimum_gap_count(first_cutoff, cutoff, 2 * total_gap)
        return min(units - units_below, low_offset + min(available, gap_capacity), prefix_count)

    def bound(cutoff: int) -> int:
        low_cycles = low_count(cutoff)
        if low_cycles >= limit:
            return limit
        high_limit = cycle_gap_sum_bound(cutoff) / gap_lower
        return low_cycles + (high_limit.numerator - 1) // high_limit.denominator

    limit = min(limit, bound(first_cutoff))
    cutoffs = set()
    for shift in (3, 5, 7, 9):
        cutoff = max(first_cutoff, floor + (limit >> shift))
        capacity = coprime_to_six_through(cutoff - 1) - units_below
        target = capacity - low_offset
        index = bisect_right(counts, target) - 1
        cutoff = max(cutoff, endpoints[index], minimum_cutoff_for_count(floor, capacity))
        if index == len(counts) - 1 and target >= scale:
            power = 25 * ((target // scale).bit_length() - 1) // 24
            cutoff = max(cutoff, 1 << power)
        cutoffs.add(cutoff)
    for cutoff in sorted(cutoffs):
        if cutoff != first_cutoff:
            limit = min(limit, bound(cutoff))
    return limit


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("floor", type=int, metavar="B")
    args = parser.parse_args()
    try:
        weight = cycle_gap_sum_bound(args.floor)
    except ValueError as error:
        parser.error(str(error))
    print(f"B = {args.floor}")
    print(f"Total gap upper bound (rounded): {Decimal(weight.numerator) / Decimal(weight.denominator)}")
    if weight < Fraction(1, 2):
        print("Every cycle above this floor has S = ceil(R*log_2(3)).")


if __name__ == "__main__":
    main()
