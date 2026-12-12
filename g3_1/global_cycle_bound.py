"""Bound the actual number of nontrivial cycles with at most T odd states.

All odd states of distinct cycles are disjoint and prime to 6. If K cycles
have at most T odd states each and every state is at least B, then there
are at most K*T distinct odd states. Let delta be a lower bound on the
positive gaps S*ln(2)-R*ln(3) in this period range. Pooling their reciprocal
sums gives the same packing and low-band inequalities as for a fixed pair,
with T replacing R and delta replacing the fixed gap.
The reverse-budget version pools its certificate too: the sums of gaps
and odd counts replace gap and R in the same inequality, with the surplus
C counted once across all cycles. Bounding these sums by K*delta from
below and K*T from above gives another upper bound on the actual K.

For an effective finite bound, let p/q and P/Q be the lower and upper
Farey neighbors of alpha=log_2(3) of order T. They have determinant one
and q+Q>T. Any integer pair (S,R) above alpha with R<=T is an integer
combination a*(P,Q)+b*(p,q) with a>=1. If b>=1 then R>=q+Q>T. Hence b<=0
and its positive gap is at least P*ln(2)-Q*ln(3). Certified log intervals
and a batched Stern-Brocot search construct the two neighbors.

For an asymptotic bound, Theorem 1 of Bondareva, Luchin and Salikhov
(Chebyshevskii Sbornik 19:1, 15-25, 2018, Math-Net article cheb619)
gives gap > S**(-4.116201) for sufficiently large S. Since S<=2*R, all
positive cycle gaps with R<=T are >= c*T**(-4.116201) for one c>0
(absorb the finitely many smaller pairs into c). Use the packing bound
with B=3. Rhin's explicit 13.3 form first gives the polynomial bound on
the distinct cycle minima, K < (484/3)*T**14.3. Thus log(1+3*K*T)=O(log T),
and pooling with the sharper gap gives K=O(T**4.116201*log T).
The asymptotic theorem does not supply the finite bound's numerical cutoff.
Source: https://www.mathnet.ru/eng/cheb619, Theorem 1.

An unconditional subsequence has the stronger order O(T*log T), without
the logarithmic-form theorem. Let T=Q for a lower convergent P/Q that
immediately follows an upper convergent p/q. These are the Farey neighbors
at order T. Writing their absolute errors as e_upper and e_lower, the
determinant gives Q*e_upper+q*e_lower=1, and e_lower<e_upper. Thus the
minimal positive gap in natural-log units exceeds ln(2)/(2*T). The minima
cap is then O(T**2), and the pooled inequality gives O(T*log T).

With --reduced, T bounds only the denominator r of the reduced slope
s/r=S/R, so R itself can be arbitrarily large. The upper Farey endpoint
P/Q is also the smallest possible reduced slope above alpha with Q<=T.
Consequently every odd state contributes at least delta/Q to its cycle's
gap on average, where delta=P*ln(2)-Q*ln(3). If J is the sum of the odd
counts of any finite collection of these cycles, packing gives
    9*J*(delta/Q) < log(1+3*J/(a-4)),
where a is the first integer prime to 6 at or above B. This bounds J
uniformly, including all multiples of each reduced slope. A single
reduced ray (s,r) can be bounded the same way using its own gap per odd
state. With the published measure above, J=O(T**5.116201*log T). Cycles
with reduced denominator in (T/2,T] consume more than T/2 odd states each;
dyadic summation gives O(T**4.116201*log T) cycles under the reduced
denominator cutoff, still without assuming an upper bound on R.
In particular, a cycle with S=g*s and R=g*r has R=O(r**5.116201*log r).
Solving for g gives g=O(R**(4.116201/5.116201)*log(R)**(1/5.116201)).
Thus gcd(S,R) >= R**0.81 is excluded for all sufficiently large R.

Tao's Theorem 3.1 gives a stronger asymptotic bound. In the following,
log is natural and c is an absolute constant in (0, 1), decreased if
necessary. For every B >= 2 and X >= 2, the sum of 1/n over odd n <= X
whose odd orbit minimum is greater than B is O(log(X)/log(B)**c).
In a periodic orbit the odd orbit minimum equals the cycle minimum.
For any collection of cycles above B with J odd states in total,
split their distinct states at X. The periodic gap identity gives
    sum of gaps <= C*log(X)/log(B)**c + J/(3*X),
with an absolute C. The first term uses Tao and the other states each
contribute at most 1/(3*X). Source: https://doi.org/10.1017/fmp.2022.8

Consider K cycles with total odd count J, all with gaps at least delta.
For K >= 4, at most floor(K/2) can have minima <= floor(K/2), since the
minima are distinct. Apply the preceding split to the remaining cycles
with B = floor(K/2) and X = J. For K <= 3 use harmonic packing directly.
This proves K*delta*log(2+K)**c = O(log(2+J)). In particular:

* At fixed (S,R) with gap Lambda > 0, J = K*R and the distinct minima
  give K <= R/(3*Lambda). The linear-form bound above and S <= 2*R
  give log(2+J) = O(log(2+R)) whenever K > 0. Put A = log(2+R)/Lambda.
  Then K = O(A/log(2+A)**c), by considering K <= sqrt(A) and K > sqrt(A)
  separately for large A. Each cycle gives exactly S different solution
  words, so N(S,R) = O(S*A/log(2+A)**c). This also bounds the signed
  excess N(S,R)-M(S,R), since M is nonnegative.
* For cycles with R <= T, or with reduced denominator r <= T, J is
  polynomial in T by the previous bounds. Every individual gap is at
  least a constant times T**(-4.116201), also in the reduced case since
  the original gap is a positive integer multiple of the reduced gap.
  Hence K = O(T**4.116201*log(2+T)**(1-c)) in both cases. Along the
  convergent subsequence above, K = O(T*log(2+T)**(1-c)) in both cases.

For a fixed cutoff B, all cycles with minima <= B contain only finitely
many points in total. Tao's estimate on the other cycles, followed by
B tending to infinity, gives sum(1/n for cyclic odd n <= X) = o(log X).
Splitting the J odd states of any collection of cycles at max(2,J)
then bounds its total gap by o(log J) as J tends to infinity, uniformly
over the choice of cycles. Thus Lambda = o(log R) uniformly for a single
cycle, and the earlier reduced-denominator mass bound improves to
J = o(T**5.116201*log T). These asymptotic statements do not give a
numerical cutoff for the finite calculations below.

A power saving follows by splitting the cycles at a cutoff on their
minima, then counting parity prefixes in the high-minimum group. Use
beta = 199/160, p = 507/1000 and eta = 7/50000. Suppose B >= 2**1892,
and an odd n in [B,B**beta) belongs to a cycle with minimum >= B. Put
t = floor(log_2(n)). The next t steps stay above B. With j odd steps
the trajectory satisfies 2**t*B <= n*(3+1/B)**j, so j >= p*t. For the
last deduction, log_2(3+1/B) < 317/200 follows by raising to power 200
at B=2**14, and (1-(317/200)*p*beta)*1892 >= 1.

In [2**t,2**(t+1)) each parity word of length t represents one integer.
This is the parity-residue bijection, by induction on t: given the
initial parity, the affine branch has odd multiplier on the remaining
residue after one division by 2. For u=507/493 the count of words with
j >= p*t is at most ((1+u)*u**(-p))**t < 2**((1-eta)*t). The latter
comparison is exactly 1000**50000 < 2**49993*507**25350*493**24650.
Summing the reciprocal weights from floor(log_2(B)) gives at most
2**eta*B**(-eta)/(1-2**(-eta)). Including the factor 1/3 from the gap
identity gives at most 10000*B**(-eta), using ln(2) >= 1/2.

For K cycles with R <= T and gaps >= delta, at least K/2 have minimum
>= B=floor(K/2)+1. Split the odd states of those cycles at B**beta.
Since the states are distinct, the preceding estimate and the tail give
    K*delta/2 < 10000*B**(-eta) + K*T/(3*B**beta)
when B >= 2**1892. For K >= 2*(4*T/(3*delta))**(1/beta) the tail
is at most K*delta/4. Thus an explicit upper bound on K is
    max(2**1893, 2*(4*T/(3*delta))**(1/beta), (80000/delta)**(1/(1+eta))).
At fixed (S,R) use T=R and delta=Lambda, then multiply by S to bound
N(S,R), or subtract the main term from that bound to bound N-M.

Write gamma=4.116201. For R <= T, the two nonconstant terms have
exponents (gamma+1)/beta < 4.113529 and gamma/(1+eta) < 4.115625.
In the reduced-denominator problem the tail is J/(3*B**beta) instead,
where the previously proved J=O(T**(gamma+1)*log T) is sufficient.
If that tail is at least K*delta/4, it gives exponent (2*gamma+1)/(1+beta)
< 4.114720, with a power of log T, which is still smaller than
gamma/(1+eta). Thus the number of cycles in either problem is
O(T**4.115625). This improves the worst-case power, while the earlier
logarithmic bounds can still be stronger at a particular gap.

The finite calculation uses the same split with exact binomial tails
and a selection of integer cutoffs, so it does not need B >= 2**1892.

Counting the images of cyclic points gives a stronger power. See
cycle_point_bound.py for the injective image estimate and finite tail
certificate. An asymptotic version uses p=6309/10000 and a=19/20. Below
B=2**14 we discard at most finitely many cycles, each of finite size.
For the other cycles the above argument bounds the bad parity words
in shell t by 2**(a*t), since 10000**10000 < 2**9500*6309**6309*3691**3691.
The good words map below 2**(1+(317/200)*p*t), with (317/200)*p<1.
If shells k<t have at most C*2**(a*k) cyclic points, their image
bound divided by C*2**(a*t) tends to zero. Taking C>=2 to cover the
finitely many initial shells closes the induction. This proof is
uniform over collections of cycles whose minima are >= 2**14.

Consequently the gap sum of any collection with minima >= B is
O(B**(-1/20)). Their minima are among the odd cyclic points, so at
most O(B**(19/20)) cycles have minima below B, including the finite
collection below 2**14. For K cycles each of gap at least delta,
take B to be a sufficiently small constant times K**(20/19). At
least K/2 then have minima >= B, and their total gap is O(K**(-1/19)).
This proves K=O(1+delta**(-19/20)) without a cap on the odd counts,
so the full and reduced denominator counts are O(T**3.910391).
For every sigma in (19/20,1], the sum of the sigma-th powers of the
gaps over all nontrivial cycles converges: subadditivity bounds it
by sum((3*x)**(-sigma)) over the distinct odd cyclic points x, and
their counting exponent is 19/20. The finite certificate with
B=2**71+1 gives a total gap strictly below 0.139, so every eligible
cycle has S=ceil(R*log_2(3)).

The number L of distinct R <= T realized by cycles is smaller still.
Select one cycle per R. At least L/4 selected cycles have gaps at most
C*L**(-20/19), by the gap budget on the half with high minima.

To count pairs with normalized gaps 0 < S-alpha*R < w, choose the
last convergent p/q with q <= T and next denominator Q > T.
Its absolute error e = |p-q*alpha| satisfies 1/(Q+q) < e < 1/Q,
by the continued-fraction determinant and the next complete quotient.
The integer S*q-p*R has absolute value < q*w+T/Q. For each integer
value, the solutions form a progression with R spacing q and gap
spacing e. Thus the count is O((1+q*w)*min(1+T/q,1+w*Q)), which is
O(1+T*w+min(T/q,w*Q)). The linear-form bound gives Q=O(q**gamma),
so the minimum is O(T**(gamma/(gamma+1))*w**(1/(gamma+1))) by taking
the weighted geometric mean. Insert w=O(L**(-20/19)) for the selected
cycles. This gives L=O(T**(19/39)+T**(gamma/(gamma+39/19))), hence
O(T**0.667258). period_band_sieve.py also computes a finite bound on
the number of distinct pairs by charging the cheapest gap bins first.

The closest upper Farey slope contains the entire exceptional stripe.
Let p/q and P/Q be the neighbors at order T. For each pair (S,R)
above alpha with R<=T, write (S,R)=a*(P,Q)-j*(p,q), a>=1 and j>=0.
Put eL=q*alpha-p, eU=P-Q*alpha, so q*eU+Q*eL=1. If j>=1,
    S-alpha*R = a*eU+j*eL >= eU+eL >= 1/max(q,Q).
For an actual cycle whose reduced denominator is <=T off the upper
ray, the full gap is at least its reduced gap. The cycle-count bound
O(1+delta**(-19/20)) therefore bounds the total count of all such
cycles by O(T**(19/20)), even if their unreduced R are unbounded.
The sum of all cycle gaps is finite by the cyclic-point estimate above.
Off the ray each cycle spends at least g*ln(2)/T of that sum, so the
sum of their multipliers is O(T), and the sum of their odd counts is
O(T**2). In particular every off-ray cycle has R=O(T**2).
The very next Farey slope above P/Q is (k*P-p)/(k*Q-q), where
k=floor((T+q)/Q). It bounds the gap *per odd state* from below off the
ray, giving a uniform upper limit on the minimum of every such cycle.
The bound on the minimum works for all multiples of every off-ray slope.

The number of off-ray pairs with 0<S-alpha*R<=w is at most 4*T*w.
If Q>=T/2, j=Q*(S-alpha*R)-R*eU gives 1<=j<=Q*w, and a fixed j
leaves at most two values of R because they are Q apart. Otherwise
q>T/2. Off-ray pairs require eL<=w, and a=q*(S-alpha*R)+R*eL
gives 1<=a<=(q+T)*w. At most two values of R are available for each a
because they are q apart. The ray j=0 contains one reduced pair.
Choose one actual cycle per realized reduced slope. Slopes in the
stripe are bounded by 1+4*T*w, and the others use cycles with full gap
at least w*ln(2), so the count is O(1+T*w+w**(-19/20)). Choosing
w=T**(-20/39) gives O(T**(19/39)) distinct realized reduced slopes.
The same count applies to distinct *unreduced* pairs with R<=T outside
the upper ray, so there are O(T**(19/39))+floor(T/Q) such pairs in
total. A gcd cap G can replace floor(T/Q) by min(G,floor(T/Q)). In
particular at the unbounded sequence of upper convergent denominators
T=Q there is at most one exceptional pair with R<=T.
These estimates isolate the exceptional slope without an irrationality
measure and do not bound the multiplicity of cycles on that slope.
For R<=T there are at most 2*T starting words per cycle, so summing N
off the upper ray and dividing by T gives the sublinear average
O(T**(19/20)). This average places no pointwise bound below S.

The logarithmic prefix boundaries in cycle_point_bound.py put all
cyclic points below X in O(X**h/log(X)**(3/2)), where
h=H(1/log_2(3))=0.949955527... is binary entropy. The gap sum of cycles
with minima >=X is O(X**(h-1)/log(X)**(3/2)), and even the sum of Lambda**h
over all cycles converges: use subadditivity of the h-th power and sum
(3*x)**(-h) over the distinct odd cyclic points. For K cycles each with
gap >=delta, take X a sufficiently small constant times
K**(1/h)*log(K)**(3/(2*h)). At least half of them have minima >=X, so
    K**(1/h)*delta = O(log(K)**(-3/(2*h))).
Thus K=O(1+delta**(-h)/log(2+1/delta)**(3/2)); for small delta, first
dispose of K<=delta**(-h/2), and otherwise log(K) is comparable from
below to log(1/delta). This applies pointwise to N(S,R)/S at delta=Lambda
and requires no hypothesis on the minimum or span. For R<=T or reduced
denominator r<=T, the BLS gap bound gives O(T**(gamma*h)/log(T)**(3/2)).

The off-ray count and average improve to O(T**h/log(T)**(3/2)).
Balancing the Farey stripe with the new gap bound gives
O(T**(h/(1+h))/log(T)**(3/(2*(1+h)))) realized reduced slopes, including
the exceptional one, and the same bound on unreduced pairs off the ray.

For the exceptional slope with denominator Q, let delta_0 be the reduced
gap and L the number of realized multipliers with g*Q<=T. At least L/2
of them have full gap >=L*delta_0/2. Applying the cycle-count bound to
one cycle per such multiplier first gives L=O(1+delta_0**(-h/(1+h))).
Substituting this into the logarithm of the same estimate yields
L=O(1+delta_0**(-h/(1+h))/log(2+1/delta_0)**(3/(2*(1+h)))).
The BLS lower bound on delta_0 and L<=T/Q give
    L=O(1+min(T/Q, Q**(gamma*h/(1+h))/log(2+Q)**(3/(2*(1+h))))).
Balancing the two terms also bounds the total number of realized
unreduced pairs with R<=T by
    O(T**(gamma*h/(1+h+gamma*h))/log(T)**(3/(2*(1+h+gamma*h)))).
"""

import argparse
from decimal import Decimal
from fractions import Fraction

from cycle_count_bound import (
    coprime_to_six_through, low_band_cycle_bound, packed_cycle_bound,
    split_minimum_cycle_bound, unit_log_bounds,
)
from cycle_point_bound import cycle_gap_sum_bound, gap_sum_cycle_count_bound
from period_band_sieve import reverse_budget_lines


def farey_neighbors(
    odd_limit: int,
) -> tuple[tuple[int, int], tuple[int, int], Fraction, Fraction, tuple[Fraction, Fraction], int]:
    """Return both neighboring slopes, lower bounds for their gaps, and log precision."""
    terms = max(24, odd_limit.bit_length() + 8)
    while True:
        log_two = unit_log_bounds(Fraction(2), terms)
        log_ratio = unit_log_bounds(Fraction(3, 2), terms)
        alpha_low, alpha_high = 1 + log_ratio[0] / log_two[1], 1 + log_ratio[1] / log_two[0]
        p, q, P, Q = 1, 1, 2, 1
        while q + Q <= odd_limit:
            mediant = Fraction(p + P, q + Q)
            if mediant <= alpha_low:
                low, high = 1, (odd_limit - q) // Q
                while low < high:
                    k = (low + high + 1) // 2
                    if Fraction(p + k * P, q + k * Q) <= alpha_low:
                        low = k
                    else:
                        high = k - 1
                p, q = p + low * P, q + low * Q
            elif mediant >= alpha_high:
                low, high = 1, (odd_limit - Q) // q
                while low < high:
                    k = (low + high + 1) // 2
                    if Fraction(P + k * p, Q + k * q) >= alpha_high:
                        low = k
                    else:
                        high = k - 1
                P, Q = P + low * p, Q + low * q
            else:
                break
        else:
            upper_gap = (P - Q) * log_two[0] - Q * log_ratio[1]
            if upper_gap > 0:
                lower_gap = q * log_ratio[0] - (p - q) * log_two[1]
                return (p, q), (P, Q), max(Fraction(0), lower_gap), upper_gap, log_two, terms
        terms *= 2


def farey_gap(odd_limit: int) -> tuple[tuple[int, int], Fraction, tuple[Fraction, Fraction], int]:
    """Return the minimizing upper pair and a certified lower gap."""
    _, upper, _, gap, log_two, terms = farey_neighbors(odd_limit)
    return upper, gap, log_two, terms


def off_ray_stripe_count(
    denominator_limit: int, lower_denominator: int, upper_denominator: int, width: Fraction,
) -> int:
    """Bound pairs in the base-2 gap stripe, excluding the upper neighbor's ray."""
    if 2 * upper_denominator >= denominator_limit:
        along_ray = (denominator_limit - 1) // upper_denominator + 1
        return along_ray * (upper_denominator * width // 1)
    along_ray = (denominator_limit - 1) // lower_denominator + 1
    return along_ray * ((lower_denominator + denominator_limit) * width // 1)


def reduced_slope_count_bound(
    denominator_limit: int, floor: int = 3,
) -> tuple[tuple[int, int], Fraction, int, int, int]:
    """Return the exceptional slope, off-ray gap, and bounds on cycles, slopes and pairs."""
    if denominator_limit < 1 or floor < 3:
        raise ValueError("require a denominator limit >= 1 and a floor >= 3")
    lower, upper, lower_gap, upper_gap, log_two, _ = farey_neighbors(denominator_limit)
    q, Q = lower[1], upper[1]
    gap = max(lower_gap + upper_gap, log_two[0] / max(q, Q))
    successor_multiplier = (denominator_limit + q) // Q
    successor_denominator = successor_multiplier * Q - q
    successor_gap = successor_multiplier * upper_gap + lower_gap
    per_odd = max(gap / denominator_limit, successor_gap / successor_denominator)
    minimum_cap = 1 / (3 * per_odd)
    largest_minimum = (minimum_cap.numerator - 1) // minimum_cap.denominator
    floor_units = coprime_to_six_through(floor - 1)
    initial = max(0, coprime_to_six_through(largest_minimum) - floor_units)
    off_ray = gap_sum_cycle_count_bound(floor, gap, initial)
    # The reduced gap is at most r/(3*floor) for every multiplier g.
    full_width = Fraction(denominator_limit, 3 * floor) / log_two[0]
    distinct = min(off_ray, off_ray_stripe_count(denominator_limit, q, Q, full_width))
    if distinct:
        exponent = 20 * (denominator_limit.bit_length() - 1) // 39
        width = Fraction(1, 1 << exponent)
        for scale in (Fraction(1, 16), Fraction(1, 4), Fraction(1), Fraction(4)):
            stripe = width * scale
            small = off_ray_stripe_count(denominator_limit, q, Q, stripe)
            if small < distinct:
                large = gap_sum_cycle_count_bound(floor, max(gap, stripe * log_two[0]), distinct - small)
                distinct = min(distinct, small + large)
    # The exceptional ray's minimum cap holds for every multiplier g.
    ray_possible = Fraction(Q, 3) / upper_gap > floor
    multiples = denominator_limit // Q if ray_possible else 0
    return upper, gap, off_ray, distinct + int(ray_possible), distinct + multiples


def pooled_bound(
    floor: int, first_odd: int, odd_limit: int, initial_cap: int, gap: Fraction,
    log_two: tuple[Fraction, Fraction], terms: int, reverse_budget: bool,
) -> int:
    """Bound objects that each contribute at least gap and at most odd_limit states."""
    # The tiny gap needs high precision; the upper log in the packing test does not.
    packed = packed_cycle_bound(first_odd, odd_limit, gap, initial_cap, log_two, min(terms, 32))
    limit = low_band_cycle_bound(floor, odd_limit, gap, packed)
    if limit and reverse_budget:
        _, log_ratio_high = unit_log_bounds(Fraction(3, 2), terms)
        ratio_upper = log_ratio_high / log_two[0]
        tail_cap = 3 * floor * gap / odd_limit
        for tail, price, surplus in reverse_budget_lines(
            floor, limit * odd_limit, price_limit=tail_cap / ratio_upper, tail_limit=tail_cap
        ):
            coefficient = (3 * floor - price / log_two[0]) * gap
            coefficient -= (tail + price * ratio_upper) * odd_limit
            if coefficient > 0:
                ratio = surplus / coefficient
                limit = min(limit, max(0, (ratio.numerator - 1) // ratio.denominator))
    return limit


def global_cycle_bound(
    odd_limit: int, floor: int = 3, *, reverse_budget: bool = False
) -> tuple[tuple[int, int], Fraction, int, int]:
    """Return the minimizing pair, lower gap, minima cap, and pooled cap."""
    if odd_limit < 1 or floor < 3:
        raise ValueError("require an odd limit >= 1 and a floor >= 3")
    pair, gap, log_two, terms = farey_gap(odd_limit)
    minimum_limit = Fraction(odd_limit, 3) / gap
    last_minimum = (minimum_limit.numerator - 1) // minimum_limit.denominator
    minima = max(0, coprime_to_six_through(last_minimum) - coprime_to_six_through(floor - 1))
    first_odd = floor
    while first_odd % 6 not in (1, 5):
        first_odd += 1
    limit = pooled_bound(floor, first_odd, odd_limit, minima, gap, log_two, terms, reverse_budget)
    limit = split_minimum_cycle_bound(floor, odd_limit, gap, limit)
    limit = gap_sum_cycle_count_bound(floor, gap, limit)
    return pair, gap, minima, limit


def reduced_cycle_mass_bound(
    denominator_limit: int, floor: int = 3, *, reverse_budget: bool = False
) -> tuple[tuple[int, int], Fraction, int]:
    """Bound total odd states when only the reduced slope denominator is bounded."""
    if denominator_limit < 1 or floor < 3:
        raise ValueError("require a denominator limit >= 1 and a floor >= 3")
    pair, gap, log_two, terms = farey_gap(denominator_limit)
    per_odd = gap / pair[1]
    first_odd = floor
    while first_odd % 6 not in (1, 5):
        first_odd += 1

    # log(1+x) <= sqrt(x) gives an initial, explicit upper bound on mass.
    mass_limit = 1 / (27 * (first_odd - 4) * per_odd**2)
    initial_cap = (mass_limit.numerator - 1) // mass_limit.denominator
    if floor >= 2**14:
        gap_mass_limit = cycle_gap_sum_bound(floor) / per_odd
        initial_cap = min(initial_cap, (gap_mass_limit.numerator - 1) // gap_mass_limit.denominator)
    limit = pooled_bound(floor, first_odd, 1, initial_cap, per_odd, log_two, terms, reverse_budget)
    return pair, per_odd, limit


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("odd_limit", type=int, metavar="T")
    parser.add_argument("--min-value", type=int, default=3, metavar="B")
    parser.add_argument("--reverse-budget", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reduced", action="store_true", help="bound only the reduced slope denominator")
    mode.add_argument("--reduced-slopes", action="store_true", help="bound slopes and off-ray cycles")
    args = parser.parse_args()
    if args.reduced_slopes:
        if args.reverse_budget:
            parser.error("--reverse-budget applies to the pooled cycle and state counts")
        try:
            pair, gap, off_ray, distinct, periods = reduced_slope_count_bound(args.odd_limit, args.min_value)
        except ValueError as error:
            parser.error(str(error))
        print(f"Reduced denominator limit {args.odd_limit}, floor {args.min_value}")
        print(f"Exceptional upper slope: {pair[0]}/{pair[1]}.")
        displayed_gap = Decimal(gap.numerator) / Decimal(gap.denominator)
        print(f"Certified lower gap off the exceptional slope about {displayed_gap:.8g}.")
        print(f"At most {off_ray} cycles off that slope and {distinct} distinct reduced slopes overall.")
        print(f"With full odd counts at most {args.odd_limit}, at most {periods} distinct period pairs.")
        return
    if args.reduced:
        try:
            pair, per_odd, mass = reduced_cycle_mass_bound(
                args.odd_limit, args.min_value, reverse_budget=args.reverse_budget
            )
        except ValueError as error:
            parser.error(str(error))
        print(f"Reduced denominator limit {args.odd_limit}, floor {args.min_value}")
        print(f"Closest upper slope: {pair[0]}/{pair[1]}.")
        displayed_gap = Decimal(per_odd.numerator) / Decimal(per_odd.denominator)
        print(f"Certified lower gap per odd state about {displayed_gap:.8g}.")
        print(f"At most {mass} odd states and {2 * mass} total starting words.")
        return
    try:
        pair, gap, minima, pooled = global_cycle_bound(
            args.odd_limit, args.min_value, reverse_budget=args.reverse_budget
        )
    except ValueError as error:
        parser.error(str(error))
    print(f"Odd limit {args.odd_limit}, floor {args.min_value}")
    displayed_gap = Decimal(gap.numerator) / Decimal(gap.denominator)
    print(f"Smallest positive gap at (S,R)={pair}; certified lower gap about {displayed_gap:.8g}.")
    print(f"Distinct minima alone bound the number of cycles by {minima}.")
    print(f"Pooled reciprocal bound: {pooled} cycles.")
    print(f"At most {2 * args.odd_limit * pooled} total starting words in these cycles.")


if __name__ == "__main__":
    main()
