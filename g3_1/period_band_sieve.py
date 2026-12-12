"""Count period pairs surviving the reciprocal-capacity bound.

If a cycle has R odd states, fill the certified bands by increasing value
until R places are used. Give each filled place weight 1/(3*band_start).
The sum F(R) is a piecewise affine upper bound on the actual reciprocal
sum, so a cycle requires 0 < S*ln(2) - R*ln(3) < F(R). If K cycles
share R, even with differing S, their odd states are disjoint and their
sum of logarithmic gaps is strictly below F(K*R).

On one segment F(R)=a*R+b, the surviving periods S are integers strictly
between two affine functions of R. With rational intervals for ln(2)
and ln(3), Euclidean floor sums give lower and upper counts over a whole
segment at once. The floor sum uses the recurrence from r_sieve/src/main.rs,
extended to signed inputs for the strict upper endpoint. These counts
are counts of period pairs satisfying a necessary condition.

With --reverse-budget we also intersect the affine conditions
    (3*B - mu/ln(2))*gap < (tau + mu*(alpha-1))*R + C,
where alpha=log_2(3), tau is a tail reciprocal weight, mu prices the
extra-halving budget, and C is the capped surplus from the lower bands.
These are the joint-band inequalities after substituting
S = alpha*R + gap/ln(2). We compute lower envelopes of certified rational
inner and outer lines, then apply the same floor sums to their pieces.

With --published-bounds, use Bařina's convergence verification below 2**71
and Hercher's Corollary 29 and Theorem 27. They give R > 137500000000
and the additional strict upper bound R/(4*(B-1)) on the logarithmic gap,
where B is the inclusive lower bound on cycle entries.
https://doi.org/10.1007/s11227-025-07337-0
https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf

The phase bound uses short cyclic windows whose log_2 heights are close
to a uniformly spaced grid. Averaging over all rotations gives one
uniform affine gap bound, independent of gcd(S,R).
We sharpen it by counting exactly which odd integers can start a window
that stays in [B,2*B). Every odd state outside that band loses at least
1/4 from its phase-based upper bound for B/x.
Counting injective images of cyclic points also gives an absolute upper
bound on the gap, independent of R, via cycle_point_bound.py. Since the
gaps of distinct realized pairs add to at most the same bound, charging
each gap interval its lower endpoint bounds the number of such pairs.
"""

import argparse
from collections import Counter
from collections.abc import Iterator
from fractions import Fraction
from math import isqrt, lcm

from cycle_count_bound import low_band_capacity, priced_band_limits, reverse_halving_costs, unit_log_bounds
from cycle_point_bound import cycle_gap_sum_bound


def floor_sum(n: int, modulus: int, slope: int, intercept: int) -> int:
    """Return sum(floor((slope*i + intercept)/modulus), i in [0,n))."""
    result = 0
    while True:
        slope_q, slope = divmod(slope, modulus)
        intercept_q, intercept = divmod(intercept, modulus)
        result += slope_q * n * (n - 1) // 2 + intercept_q * n
        height = slope * n + intercept
        if height < modulus:
            return result
        n, intercept = divmod(height, modulus)
        modulus, slope = slope, modulus


def affine_floor_sum(first: int, last: int, slope: Fraction, intercept: Fraction) -> int:
    common = lcm(slope.denominator, intercept.denominator)
    a = slope.numerator * (common // slope.denominator)
    b = intercept.numerator * (common // intercept.denominator)
    return floor_sum(last - first + 1, common, a, a * first + b)


def capacity_bands(floor: int, stop: int) -> Iterator[tuple[int, int, int]]:
    """Yield the start, exclusive end, and capacity of each height band."""
    band_first, filled = floor, 0
    for _ in range(256):
        if filled >= stop:
            return
        end = band_first + max(1, band_first // 4)
        capacity = low_band_capacity(floor, band_first, end - 1)
        yield band_first, end, capacity
        filled += capacity
        band_first = end


def band_envelope(floor: int, stop: int) -> Iterator[tuple[int, int, Fraction, Fraction]]:
    """Yield intervals of R and the affine coefficients of F(R) on each."""
    tail_first, filled = floor, 0
    weights = Fraction(0)
    for band_first, tail_first, capacity in capacity_bands(floor, stop):
        weight = Fraction(1, 3 * band_first)
        if capacity:
            yield filled + 1, min(filled + capacity, stop), weight, weights - weight * filled
            weights += weight * capacity
            filled += capacity

    if filled < stop:
        weight = Fraction(1, 3 * tail_first)
        yield filled + 1, stop, weight, weights - weight * filled


def lower_envelope(
    lines: list[tuple[Fraction, Fraction]], begin: int, stop: int
) -> Iterator[tuple[int, int, Fraction, Fraction]]:
    """Split the integer domain into intervals covered by the lowest line."""
    intercepts: dict[Fraction, Fraction] = {}
    for slope, intercept in lines:
        intercepts[slope] = min(intercepts.get(slope, intercept), intercept)

    hull: list[tuple[Fraction, Fraction, Fraction | None]] = []
    for slope, intercept in sorted(intercepts.items(), reverse=True):
        while hull:
            old_slope, old_intercept, old_start = hull[-1]
            crossing = (intercept - old_intercept) / (old_slope - slope)
            if old_start is None or crossing > old_start:
                hull.append((slope, intercept, crossing))
                break
            hull.pop()
        else:
            hull.append((slope, intercept, None))

    first = begin
    for i, (slope, intercept, _) in enumerate(hull):
        last = stop
        if i + 1 < len(hull):
            crossing = hull[i + 1][2]
            assert crossing is not None
            last = min(last, (crossing.numerator - 1) // crossing.denominator)
        if last >= first:
            yield first, last, slope, intercept
            first = last + 1
        if first > stop:
            break


def reverse_budget_lines(
    floor: int, stop: int, *, price_limit: Fraction | None = None, tail_limit: Fraction | None = None
) -> Iterator[tuple[Fraction, Fraction, Fraction]]:
    """Yield the tail weight, price and capped surplus of each certificate."""
    bands = list(capacity_bands(floor, stop))
    min_power = max(16, (stop // floor).bit_length() + 7)
    prices = sorted({Fraction(k, 2**p) for p in range(2, min_power + 1) for k in (1, 2, 3)})
    if price_limit is not None:
        prices = [p for p in prices if p < price_limit]
    tails = [Fraction(floor, end) for _, end, _ in bands]
    if tail_limit is not None:
        tails = [tail for tail in tails if tail < tail_limit]
    if not prices or not tails:
        return

    for depth in (1, 3, 5, 7):
        distribution = sorted(Counter(cost for cost in reverse_halving_costs(depth) if cost is not None).items())
        places = []
        for first, end, _ in bands:
            weight = Fraction(floor, first)
            places.extend((weight, cost, count) for cost, count in
                          priced_band_limits(floor, first, end - 1, depth, distribution))
        for price in prices:
            scores = sorted(((weight - price * cost, count) for weight, cost, count in places), reverse=True)
            used_weight = Fraction(0)
            used_places = position = 0
            for tail in tails:
                # Scores of bands above the cutoff are at most tail, so never contribute.
                while position < len(scores) and scores[position][0] > tail:
                    score, count = scores[position]
                    used_weight += score * count
                    used_places += count
                    position += 1
                yield tail, price, used_weight - tail * used_places


def count_with_reverse_budget(
    begin: int, stop: int, floor: int, *, extra_lines: tuple[tuple[Fraction, Fraction], ...] = ()
) -> tuple[int, int]:
    """Enclose the count after intersecting the original and new certificates."""
    terms = max(40, stop.bit_length() + 12)
    low_two, high_two = unit_log_bounds(Fraction(2), terms)
    low_ratio, high_ratio = unit_log_bounds(Fraction(3, 2), terms)
    lower = [(slope, intercept) for _, _, slope, intercept in band_envelope(floor, stop)]
    lower.extend(extra_lines)
    upper = lower.copy()
    for tail, price, surplus in reverse_budget_lines(floor, stop):
        denom_low = 3 * floor - price / low_two
        denom_high = 3 * floor - price / high_two
        lower.append(((tail + price * low_ratio / high_two) / denom_high, surplus / denom_high))
        upper.append(((tail + price * high_ratio / low_two) / denom_low, surplus / denom_low))
    lower_count, _ = count_period_pairs(begin, stop, lower_envelope(lower, begin, stop))
    _, upper_count = count_period_pairs(begin, stop, lower_envelope(upper, begin, stop))
    return lower_count, upper_count


def count_period_pairs(
    begin: int, stop: int, segments: Iterator[tuple[int, int, Fraction, Fraction]]
) -> tuple[int, int]:
    """Enclose the number of pairs obeying the specified gap bound."""
    terms = max(40, stop.bit_length() + 12)
    low_two, high_two = unit_log_bounds(Fraction(2), terms)
    low_ratio, high_ratio = unit_log_bounds(Fraction(3, 2), terms)
    alpha_low, alpha_high = 1 + low_ratio / high_two, 1 + high_ratio / low_two
    lower_count = upper_count = 0
    for first, last, slope, intercept in segments:
        first = max(first, begin)
        if first > last:
            continue

        upper_slope = alpha_high + slope / low_two
        upper_intercept = intercept / low_two
        upper_count += affine_floor_sum(first, last, upper_slope, upper_intercept)
        upper_count -= affine_floor_sum(first, last, alpha_low, Fraction(0))

        lower_slope = alpha_low + slope / high_two
        lower_intercept = intercept / high_two
        # Integers strictly below t end at ceil(t)-1 = -floor(-t)-1.
        lower_count -= affine_floor_sum(first, last, -lower_slope, -lower_intercept)
        lower_count -= last - first + 1
        lower_count -= affine_floor_sum(first, last, alpha_high, Fraction(0))
    return max(0, lower_count), upper_count


def realized_period_count_bound(begin: int, stop: int, gap_budget: Fraction, limit: int) -> int:
    """Charge each interval of gaps its lower endpoint, cheapest first."""
    if limit == 0:
        return 0
    denominator = 32 * isqrt(stop)
    cutoffs = [gap for i in range(1, 49) if (gap := Fraction(i, denominator)) < gap_budget]
    cutoffs.append(gap_budget)
    selected = previous_count = 0
    lower_gap = Fraction(0)
    remaining = gap_budget
    for upper_gap in cutoffs:
        next_count, upper_count = count_period_pairs(
            begin, stop, iter([(begin, stop, Fraction(0), upper_gap)]),
        )
        capacity = min(upper_count - previous_count, limit - selected)
        if lower_gap:
            affordable = remaining / lower_gap
            taken = min(capacity, (affordable.numerator - 1) // affordable.denominator)
        else:
            taken = capacity
        selected += taken
        remaining -= taken * lower_gap
        if taken < capacity or selected == limit:
            return selected
        lower_gap, previous_count = upper_gap, next_count
    return selected


def phase_gap_slope(floor: int) -> Fraction:
    """Certify gap < slope*R by averaging reciprocals over odd-step windows."""
    low_two, high_two = unit_log_bounds(Fraction(2), 40)
    low_ratio, high_ratio = unit_log_bounds(Fraction(3, 2), 40)
    alpha_low = 1 + low_ratio / high_two
    alpha_high = 1 + high_ratio / low_two
    approximation = Fraction(301994, 190537)
    if alpha_high + 1 / (3 * floor * low_two) > approximation:
        raise ValueError("floor is too small for the chosen phase grid")
    size = approximation.denominator
    lag = (size - 1) * (approximation - alpha_low)

    # For odd values x_j, write v_j = log_2(x_j/B) and let H_j be the
    # cumulative number of halvings since x_0. Then
    # y_j = v_0 + j*approximation - H_j lies in [v_j, v_j+lag].
    # Since v_j >= 0, B/x_j <= 2**(-max(0, frac(y_j)-lag)).
    # The phases frac(y_j) form one sample in each bin of width 1/size.
    # The upper sum of 2**(-t) exceeds its integral by at most 1/(2*size).
    # Shifting the argument by lag increases each sample by at most lag*ln(2).
    reciprocal_average = 1 / (2 * low_two) + Fraction(1, 2 * size) + lag * high_two
    # Every odd value occurs equally often over all cyclic windows, and
    # log(1 + 1/(3*x)) < 1/(3*x) for every odd value x.
    return reciprocal_average / (3 * floor)


def low_window_counts(floor: int, max_size: int, allowed_high: int = 0) -> Iterator[tuple[int, int]]:
    """Count windows starting in [B,2*B) with at most allowed_high values above it."""
    # A state describes x_j = (factor*x_0 + offset) / 2**halvings.
    # The start lies in [lower, upper], restricted to one residue class
    # modulo 2**(halvings+1) and coprime to 3.
    ceiling = 2 * floor - 1
    ceilings = [ceiling]
    for _ in range(allowed_high):
        ceilings.append((3 * ceilings[-1] + 1) // 2)
    pending = [(floor, ceiling, 1, 0, 0, 1, 0)]
    for size in range(1, max_size + 1):
        following = []
        total = 0
        for lower, upper, factor, offset, halvings, residue, high in pending:
            modulus = 1 << (halvings + 1)
            q_low = -((residue - lower) // modulus)
            q_high = (upper - residue) // modulus
            forbidden = (-residue * modulus) % 3
            rejected = (q_high - forbidden) // 3 - (q_low - 1 - forbidden) // 3
            count = q_high - q_low + 1 - rejected
            if count == 0:
                continue
            total += count
            if size == max_size:
                continue

            next_factor = 3 * factor
            next_offset = 3 * offset + (1 << halvings)
            upper_value = (factor * upper + offset) >> halvings
            max_halvings = ((3 * upper_value + 1) // floor).bit_length() - 1
            # A run of high values grows by at most (3*x+1)/2 per entry.
            # Its length is at most the total number of high values so far.
            bands = [(floor, ceiling, high)]
            if high < allowed_high:
                bands.append((ceiling + 1, ceilings[high + 1], high + 1))
            for next_halvings in range(halvings + 1, halvings + max_halvings + 1):
                divisor = 1 << next_halvings
                next_modulus = 2 * divisor
                inverse = pow(next_factor, -1, next_modulus)
                next_residue = ((divisor - next_offset) * inverse) % next_modulus
                for band_low, band_high, next_high in bands:
                    next_lower = max(lower, -((next_offset - band_low * divisor) // next_factor))
                    next_upper = min(upper, (band_high * divisor - next_offset) // next_factor)
                    if next_lower + (next_residue - next_lower) % next_modulus <= next_upper:
                        following.append((
                            next_lower, next_upper, next_factor, next_offset, next_halvings, next_residue, next_high,
                        ))
        yield size, total
        if total == 0:
            return
        pending = following


def low_window_lines(floor: int, phase_slope: Fraction) -> Iterator[tuple[Fraction, Fraction]]:
    """Give gap bounds from counts of windows with few high values."""
    max_size = floor.bit_length()
    low_start_counts = [dict(low_window_counts(floor, max_size, allowed_high)) for allowed_high in (0, 1, 2)]
    high_counts = [(Fraction(0), 0)]
    for allowed_high in (0, 1, 2):
        for size in range(allowed_high + 1, max_size + 1):
            # A window with at most allowed_high high values must start low
            # after stripping j leading high values. For fixed j, rotating
            # the start is injective in a cycle of minimal period.
            count = sum(low_start_counts[allowed_high - j].get(size - j, 0) for j in range(allowed_high + 1))
            # Each high state contributes to `size` cyclic windows with
            # multiplicity. Beyond the counted windows there are at least
            # allowed_high+1 high entries.
            high_counts.append((Fraction(allowed_high + 1, size), count))

    # For a high value the phase envelope is at least 2*B/x and at
    # least 1/2, so its loss is at least 1/4. A high value entered from
    # a low value is less than 3*B, and thus loses at least 1/3.
    # If H states are high and J of them enter from below, then
    # R-H <= (size-1)*J + count, by counting all-low windows inside
    # each run (or directly counting its starts if the orbit is all low).
    entries = [(Fraction(0), 0)]
    entries.extend((Fraction(1, 12 * (size - 1)), count) for size, count in low_start_counts[0].items() if size > 1)
    for entry_weight, entry_count in entries:
        high_weight = Fraction(1, 4) - entry_weight
        for slope, count in high_counts:
            high_loss = high_weight * slope
            yield (
                phase_slope - (high_loss + entry_weight) / (3 * floor),
                (high_loss * count + entry_weight * entry_count) / (3 * floor),
            )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stop", type=int, metavar="R_MAX")
    parser.add_argument("--from-odd", type=int, default=1, metavar="R_MIN")
    parser.add_argument("--min-value", type=int, default=3, metavar="B")
    parser.add_argument("--reverse-budget", action="store_true")
    parser.add_argument(
        "--published-bounds", action="store_true",
        help="apply published convergence and cycle bounds before the local capacity sieve",
    )
    args = parser.parse_args()
    begin, stop, floor = args.from_odd, args.stop, args.min_value
    if not 1 <= begin <= stop or floor < 3:
        parser.error("require 1 <= R_MIN <= R_MAX and B >= 3")

    extra_lines = ()
    named_lines = ()
    if args.published_bounds:
        # Even the open verification interval suffices: 2**71 goes to 1 by halving.
        verified_through = 2**71
        floor = max(floor, verified_through + 1)
        first = max(begin, 137500000001)
        if first > begin:
            print(f"Excluded by published bounds: R in [{begin}, {min(stop, first - 1)}]")
        if first > stop:
            print("Surviving period pairs: 0")
            return
        begin = first
        phase_slope = phase_gap_slope(floor)
        named_lines = (
            ("Hercher gap bound", (Fraction(1, 4 * (floor - 1)), Fraction(0))),
            ("Phase gap bound", (phase_slope, Fraction(0))),
        )
        phase_lines = (named_lines[1][1], *low_window_lines(floor, phase_slope))
        gap_budget = cycle_gap_sum_bound(floor)
        extra_lines = (named_lines[0][1], *phase_lines, (Fraction(0), gap_budget))

    linear = count_period_pairs(begin, stop, iter([(begin, stop, Fraction(1, 3 * floor), Fraction(0))]))
    print(f"R in [{begin}, {stop}], B={floor}")
    results = [("Linear gap bound", linear)]
    band_segments = band_envelope(floor, stop)
    band_label = "Capacity envelope"
    if extra_lines:
        for label, (slope, intercept) in named_lines:
            results.append((label, count_period_pairs(begin, stop, iter([(begin, stop, slope, intercept)]))))
        results.append(("Phase and integer windows", count_period_pairs(
            begin, stop, lower_envelope(list(phase_lines), begin, stop),
        )))
        band_lines = [(slope, intercept) for _, _, slope, intercept in band_segments]
        band_segments = lower_envelope([*band_lines, *extra_lines], begin, stop)
        band_label = "Intersection with capacity envelope"
    results.append((band_label, count_period_pairs(begin, stop, band_segments)))
    if args.reverse_budget:
        reverse_label = "All bounds with reverse budget" if extra_lines else "Capacity and reverse budget"
        results.append((reverse_label, count_with_reverse_budget(
            begin, stop, floor, extra_lines=extra_lines,
        )))
    for label, (lower, upper) in results:
        print(f"{label}: {lower}" if lower == upper else f"{label}: [{lower}, {upper}]")
    if args.published_bounds:
        limit = min(upper for _, (_, upper) in results)
        realized = realized_period_count_bound(begin, stop, gap_budget, limit)
        print(f"Distinct period pairs that can occur in cycles: at most {realized}")


if __name__ == "__main__":
    main()
