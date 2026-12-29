"""Part XXIV. Exact checks for ordered history and endpoint prediction."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import ceil
from itertools import product

from verify_budget_entropy import powers
from verify_entropy_loss import phase_slots
from verify_phase_bands import EXAMPLES, bits, height_ok, residue


def prediction(slot, f, h, ratio, offset, t):
    """All endpoint residue predictions for the permitted starting grid."""
    F = 1 << f
    M = F * 3**h
    lo, hi = slot
    return tuple(sorted({(t + F * ceil((ratio*x + offset - t)/F)) % M
                         for x in range(lo, hi + 1, M)}))


def rank(P, r, F, M):
    assert P and all((r - p) % F == 0 for p in P)
    return min((r-p) % M // F for p in P)


def check_example():
    w, n = EXAMPLES[1]
    S, R = len(w), w.count('1')
    assert (S, R, n) == (54, 34, 47) and 8 * 3**(R*R) <= 1 << (R*S)
    assert w not in (w+w)[1:-1] and height_ok(w, n)
    assert all(S*w[:i].count('1') >= R*i for i in range(S+1))
    assert bits(n, 11) == w[:11] and 0 < 2*n < R*R < 2**11
    rho = powers(w)
    V = n/rho[-1]-n
    F, H = 2, 3
    M, slots = phase_slots(w, n, 1, 1)
    assert M == 6 and slots[0] == (n, n)
    visits = [i for i in range(S) if w[i] == '1' and rho[i] <= H]
    assert visits == [0, 1, 2, 5, 7, 8, 10, 31, 32, 35, 51]
    groups = defaultdict(Counter)
    mass = missed = directed = Q(0)
    for i, j in zip(visits, visits[1:]):
        P = prediction(slots[i], 1, 1, rho[j]/rho[i], Q(0), 1)
        r = residue(w, j, 1, 1)
        assert r == slots[j][0] % M and r in (1, 5)
        groups[P][r] += 1
        weight = 1/(3*rho[j])
        q = rank(P, r, F, M)
        mass += weight
        missed += weight * int(q > 0)
        directed += weight * q
    assert Q(41119, 100000) < mass/V < Q(41120, 100000)
    assert Q(95342, 100000) < 3*F*missed/V < Q(95343, 100000)
    assert Q(168894, 100000) < 3*F*directed/V < Q(168895, 100000)
    print('weighted miss cost and directed cost / budget:',
          float(3*F*missed/V), float(3*F*directed/V))
    assert groups == {(1,): {1: 3, 5: 2}, (3,): {1: 1, 5: 1}, (5,): {5: 3}}
    # Reassign the more frequent history to the cheaper rank in each group.
    lower = 0
    for P, count in groups.items():
        costs = sorted(rank(P, r, F, M) for r in (1, 5))
        mult = sorted([count[1], count[5]], reverse=True)
        lower += sum(c*m for c, m in zip(costs, mult))
    assert lower == 7 and Q(F*lower, H) == Q(14, 3) > V
    assert Q(3768, 1000) < V < Q(3769, 1000)
    # Prepay the first odd correction only, then use the interior odd count.
    i, j = 10, 31
    ratio = rho[j]/rho[i]
    P = prediction(slots[i], 1, 1, ratio, ratio/3, 1)
    interior = [k for k in range(i+1, j) if w[k] == '1']
    assert P == (1,) and residue(w, j, 1, 1) == 5
    q = rank(P, 5, F, M)
    assert all(rho[k] > H for k in interior)
    assert q == 2 and len(interior) == 12 == 3*F*q
    assert sum(rho[j]/(3*rho[k]) for k in interior) < F*q
    print('arc 10 -> 31: at least', 3*F*q + 1, 'interior odd steps required, found', len(interior))
    print('54 steps, counts:', dict(groups))
    print('lower bound:', Q(F*lower, H), 'budget (display only):', float(V))


def check_grid():
    cases = 0
    for f, h, den in product((1, 2, 3), (1, 2), (2, 5, 7)):
        F, M = 2**f, 2**f * 3**h
        for num, t in product(range(1, 8), range(F)):
            ratio = Q(num, den)
            offset = Q(num-1, 3)
            slot = (1, 1+2*M)
            P = prediction(slot, f, h, ratio, offset, t)
            for x in range(1, 2+2*M, M):
                target = ratio*x+offset
                first = t + F * ceil((target-t)/F)
                for y in range(first, first+M+1, F):
                    assert y-target >= F * rank(P, y % M, F, M)
                    cases += 1
    print('grid inequalities:', cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate checks")
    check_grid()
    check_example()
