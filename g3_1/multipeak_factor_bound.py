"""Check a MultiPeak shape using joint factors of its peak units.

For a modulus q coprime to 6, write the successive peak relations as
P_i*n_i = n_0 + H_i (mod q). P_i is a unit, so
gcd(q, n_0 + H_i + P_i) is exactly gcd(q, z_i). Keep the roots of
(P_m - 1)*n_0 = H_m (mod q), then bound the logarithmic gap for each
root using the joint gcd at each peak. A larger modulus divisible by
q gives an equally strong or stronger certificate.

The optional height check uses only the multiplicative part of each
peak transfer. In prefix coordinates P_i*u_i the heights increase,
and a full turn scales by 2**S/3**R. Lower and upper bounds from each
peak can therefore constrain the residue lifts at every other peak.

When q shares prime factors with the closing denominator, the optional
closure lift retains enough precision to divide out its entire part
supported on q. The resulting closing residue modulo q is unique.
"""

import argparse
from fractions import Fraction
from itertools import accumulate
from math import gcd

from certified_cycle_logs import positive_gap_bounds


def _residue_prefixes(
    ascents: tuple[int, ...], descents: tuple[int, ...], modulus: int,
) -> tuple[list[tuple[int, int]], int, int]:
    inverse_three = pow(3, -1, modulus)
    prefixes = []
    slope, drift = 1, 0
    for ascent, descent in zip(ascents, descents, strict=True):
        prefixes.append((slope, (drift + slope) % modulus))
        drift = (drift + slope * (1 - pow(2 * inverse_three, ascent, modulus))) % modulus
        slope = slope * pow(2, ascent + descent, modulus) * pow(inverse_three, ascent, modulus) % modulus
    return prefixes, slope, drift


def residue_profile(ascents: tuple[int, ...], descents: tuple[int, ...], modulus: int) -> tuple[list[int], int, int]:
    """Return H_i + P_i at the peak starts and the full-loop slope and drift."""
    prefixes, slope, drift = _residue_prefixes(ascents, descents, modulus)
    return [offset for _, offset in prefixes], slope, drift


def _validate_shape(ascents: tuple[int, ...], descents: tuple[int, ...], modulus: int) -> None:
    if not ascents or len(ascents) != len(descents) or min(ascents + descents) < 1:
        raise ValueError("require nonempty, equally long lists of positive ascent and descent lengths")
    if modulus < 2 or gcd(modulus, 6) != 1:
        raise ValueError("require a modulus greater than 1 and coprime to 6")


def _closing_residues(slope: int, drift: int, modulus: int) -> tuple[int, range]:
    class_count = gcd(slope - 1, modulus)
    if drift % class_count:
        return 0, range(0)
    spacing = modulus // class_count
    first = 0
    if spacing > 1:
        inverse = pow((slope - 1) // class_count, -1, spacing)
        first = (drift // class_count * inverse) % spacing
    return class_count, range(first, modulus, spacing)


def _denominator_part(total: int, odds: int, modulus: int) -> int:
    """Extract the largest divisor of 2**total - 3**odds supported on modulus."""
    part = 1
    while True:
        precision = modulus * part
        residue = pow(2, total, precision) - pow(3, odds, precision)
        following = gcd(residue, precision)
        if following == part:
            return part
        part = following


def _closing_residues_for_shape(
    ascents: tuple[int, ...], descents: tuple[int, ...], modulus: int,
    slope: int, drift: int, lift_closure: bool,
) -> tuple[int, range]:
    count, starts = _closing_residues(slope, drift, modulus)
    if not lift_closure or count <= 1:
        return count, starts
    odds = sum(ascents)
    part = _denominator_part(odds + sum(descents), odds, modulus)
    _, lifted_slope, lifted_drift = _residue_prefixes(ascents, descents, modulus * part)
    if lifted_drift % part:
        return 0, range(0)
    return _closing_residues(1 + (lifted_slope - 1) // part, lifted_drift // part, modulus)


def factor_gap_upper_bound(
    ascents: tuple[int, ...], descents: tuple[int, ...], modulus: int, *, lift_closure: bool = False,
) -> tuple[int, Fraction | None, tuple[int, ...]]:
    """Return the closing residue count, gap bound, and forced factor at each peak."""
    _validate_shape(ascents, descents, modulus)
    offsets, slope, drift = residue_profile(ascents, descents, modulus)
    class_count, starts = _closing_residues_for_shape(ascents, descents, modulus, slope, drift, lift_closure)
    if not class_count:
        return 0, None, ()
    forced_factors = tuple(gcd(starts.step, starts.start + offset) for offset in offsets)

    ascent_scales = tuple(1 << a for a in ascents)
    incoming_scales = tuple(1 << b for b in (descents[-1], *descents[:-1]))
    upper = Fraction(0)
    for start in starts:
        budget = sum(
            (
                Fraction(incoming - 1, incoming * (scale * gcd(modulus, start + offset) - 1) + 1)
                for offset, scale, incoming in zip(offsets, ascent_scales, incoming_scales, strict=True)
            ),
            Fraction(0),
        )
        upper = max(upper, budget)
    return class_count, upper, forced_factors


def _relative_peak_caps(
    ascents: tuple[int, ...], descents: tuple[int, ...], gap_lower: Fraction,
) -> tuple[list[Fraction], Fraction, list[int]]:
    """Bound each u_i using the multiplicative factors from its rotation and the whole gap."""
    scales = []
    weights = []
    scale = Fraction(1)
    next_ascents = (*ascents[1:], ascents[0])
    for a, next_a, b in zip(ascents, next_ascents, descents, strict=True):
        scales.append(scale)
        weights.append(Fraction((1 << b) - 1, 3**a))
        scale *= Fraction(1 << (next_a + b), 3**a)
    weighted_prefix = list(accumulate((p * w for p, w in zip(scales, weights, strict=True)), initial=Fraction(0)))
    caps = []
    for p, prefix in zip(scales, weighted_prefix[:-1], strict=True):
        strict_cap = (weighted_prefix[-1] + (scale - 1) * prefix) / (p * gap_lower)
        caps.append(-(-strict_cap.numerator // strict_cap.denominator) - 1)
    return scales, scale, caps


def _propagate_lifts(
    first: list[int], caps: list[int], stride: int, scales: list[Fraction], turn: Fraction,
) -> list[int] | None:
    """Tighten all lifts by the ordering of the normalized heights over one lap."""
    last = [r + stride * ((cap - r) // stride) for r, cap in zip(first, caps, strict=True)]
    if any(r > hi for r, hi in zip(first, last, strict=True)):
        return None

    lower = [p * r for p, r in zip(scales, first, strict=True)]
    upper = [p * hi for p, hi in zip(scales, last, strict=True)]
    tail_lower = list(accumulate(reversed(lower), max))[::-1]
    tail_upper = list(accumulate(reversed(upper), min))[::-1]
    lifts = []
    for j, (lo, hi) in enumerate(zip(accumulate(lower, max), accumulate(upper, min), strict=True)):
        lo = max(lo, tail_lower[j] / turn) / scales[j]
        hi = min(hi * turn, tail_upper[j]) / scales[j]
        offset = (lo - first[j]) / stride
        lift = first[j] + stride * (-(-offset.numerator // offset.denominator))
        if lift > hi:
            return None
        lifts.append(lift)
    return lifts


def propagated_gap_upper_bound(
    ascents: tuple[int, ...], descents: tuple[int, ...], modulus: int, gap_lower: Fraction,
    *, lift_closure: bool = False,
) -> tuple[int, int, Fraction | None]:
    """Return closing roots, height-compatible roots, and a bound using all compatible lifts."""
    _validate_shape(ascents, descents, modulus)
    if gap_lower <= 0:
        raise ValueError("require a positive certified lower bound for the gap")
    prefixes, slope, drift = _residue_prefixes(ascents, descents, modulus)
    class_count, starts = _closing_residues_for_shape(ascents, descents, modulus, slope, drift, lift_closure)
    if not class_count:
        return 0, 0, None

    scales, turn, caps = _relative_peak_caps(ascents, descents, gap_lower)
    inverse = [pow(p * pow(2, a, modulus), -1, modulus) for (p, _), a in zip(prefixes, ascents, strict=True)]
    ascent_scales = tuple(1 << a for a in ascents)
    triple_scales = tuple(3**a for a in ascents)
    descent_scales = tuple(1 << b for b in descents)
    upper = None
    survivors = 0
    for start in starts:
        first = []
        for (_, shift), inv in zip(prefixes, inverse, strict=True):
            lift = (start + shift) * inv % modulus
            first.append(lift if lift % 2 else lift + modulus)
        lifts = _propagate_lifts(first, caps, 2 * modulus, scales, turn)
        if lifts is not None:
            survivors += 1
            bottoms = [scale * lift - 1 for scale, lift in zip(ascent_scales, lifts, strict=True)]
            next_bottoms = (*bottoms[1:], bottoms[0])
            # For an actual peak both expressions lower-bound the same denominator.
            budget = sum(
                (Fraction(b - 1, max(a * lift, b * next_bottom + 1))
                 for a, b, lift, next_bottom in zip(triple_scales, descent_scales, lifts, next_bottoms, strict=True)),
                Fraction(0),
            )
            upper = budget if upper is None else max(upper, budget)
    return class_count, survivors, upper


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ascents", type=int, nargs="+", required=True, metavar="A")
    parser.add_argument("--descents", type=int, nargs="+", required=True, metavar="B")
    parser.add_argument("--modulus", type=int, required=True, metavar="Q")
    parser.add_argument("--propagate-heights", action="store_true")
    parser.add_argument("--lift-closure", action="store_true")
    args = parser.parse_args()
    ascents, descents = tuple(args.ascents), tuple(args.descents)
    odd_steps = sum(ascents)
    try:
        _validate_shape(ascents, descents, args.modulus)
    except ValueError as error:
        parser.error(str(error))
    gap = positive_gap_bounds(odd_steps + sum(descents), odd_steps)
    if gap is None:
        print("Excluded because the cycle gap is nonpositive.")
        return
    if args.propagate_heights:
        count, survivors, upper = propagated_gap_upper_bound(
            ascents, descents, args.modulus, gap[0], lift_closure=args.lift_closure,
        )
        print(f"{survivors} of {count} closing residue(s) satisfy the height bounds modulo {args.modulus}.")
        if count and not survivors:
            print("Excluded because no closing residue admits peak heights in the required intervals.")
            return
    else:
        count, upper, factors = factor_gap_upper_bound(ascents, descents, args.modulus, lift_closure=args.lift_closure)
        if count:
            print(f"{count} closing residue(s) modulo {args.modulus}.")
            print(f"Guaranteed factors at the peak starts: {factors}")
    if not count:
        if args.lift_closure:
            print(f"Excluded because no closing residue survives the denominator lift for modulus {args.modulus}.")
        else:
            print(f"Excluded because there is no closing residue modulo {args.modulus}.")
    else:
        print(f"Rational upper bound for the gap: {upper}")
        print("Excluded by the gap bound." if upper <= gap[0] else "Inconclusive at this modulus.")


if __name__ == "__main__":
    main()
