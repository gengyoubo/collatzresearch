"""Exact checks for g2_entry_capacity.md, run with python -B."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

from verify_budget_entropy import powers
from verify_entropy_loss import phase_slots
from verify_phase_bands import bits, EXAMPLES, residue


def forced_word(x, error, scale=1):
    chars = []
    for e in error:
        b = x % 2
        chars.append(str(b))
        x = (3**b*x+b)//2 + scale*e
    return ''.join(chars)+str(x % 2)


def power(rows):
    return prod(n**n for n in Counter(rows).values())


def check_tree():
    checks = 0
    for k in range(2, 8):
        for error in product((0, 1), repeat=k-1):
            for scale in (1, 3, 9):
                words = [forced_word(x, error, scale) for x in range(2**k)]
                assert len(set(words)) == 2**k
                for d in range(k+1):
                    same = {}
                    for x, v in enumerate(words):
                        assert same.setdefault(v[:d], x % 2**d) == x % 2**d
                    assert len(same) == 2**d
                    checks += 1
    print('prefix partitions:', checks)


def check_strict():
    for idx, i, j, d, lo, hi in [(1, 2, 32, 4, 107, 119), (3, 15, 30, 6, 169, 325)]:
        w, n = EXAMPLES[idx]
        M, slots = phase_slots(w, n, 1, 1)
        allowed = list(range(lo, hi+1, M))
        for s in (i, j):
            assert slots[s][0] in allowed and slots[s][1] in allowed
        v = [w[s:s+d+1] for s in (i, j)]
        assert len(set(v)) == 2 and v[0][:d] == v[1][:d]
        cells = Counter(x % (2**d) for x in allowed)
        assert max(cells.values()) == 1 < len(set(v)) <= len(allowed)
        live = [x for x in allowed if bits(x, d) == v[0][:d]]
        assert len(live) == 1
        print('entries, prefix, full words, remaining:', len(allowed), v[0][:d], v, live)
        if idx == 1:
            assert (i, j, n, M) == (2, 32, 47, 6)
            assert v == ['11010', '11011'] and live == [107]
            assert all(residue(w, t, 1, 1) % 3 == (2*residue(w, t-1, 1, 1)
                       * 3**int(w[t-1])+2*int(w[t-1])) % 3 for t in range(1, len(w)))
            rho = powers(w)
            extra = 3/max(rho[i+1:i+d+1]+rho[j+1:j+d+1])
            C = sum(1/(3*rho[t]) for t, b in enumerate(w) if b == '1')
            V = n/rho[-1]-n
            assert extra == Q(17179869184, 31381059609)
            assert 0 < V-C < Q(45415, 100000) < Q(54745, 100000) < extra
            assert C + extra - V > Q(933, 10000)
            print('extra, slack, excess (display only):', *map(float, (extra, V-C, C+extra-V)))


def check_lift():
    # Enumerate error-labelled trajectories and actual prefix occupancy.
    # H(V | U) <= log kappa + H(E | U), after clearing all logarithms.
    checks = 0
    for k in range(2, 8):
        for f in range(k):
            for odd in (1, 3, 9):
                for count in (1, 3, 9, 19):
                    entries = [17 + (odd << f)*i for i in range(count)]
                    for ones in (0, 1, k-1):
                        errors = [e for e in product((0, 1), repeat=k-1) if sum(e) == ones]
                        rows = [(forced_word(x, e, 3), e) for x in entries for e in errors]
                        for d in range(f, k+1):
                            bound = (count + (1 << (d-f))-1) >> (d-f)
                            c = Counter(x % 2**d for x in entries)
                            assert max(c.values()) == bound
                            cap = min(2**(k-d), bound)
                            assert power((v[:d], e) for v, e in rows) <= (
                                power(v for v, _ in rows) * cap**len(rows))
                            checks += 1
    print('integer entropy comparisons:', checks)


def check_near_capacity():
    # Isolated entrance experiment: all length-k words of weight a.
    k, a, d = 16, 10, 14
    words = [''.join(v) for v in product('01', repeat=k) if v.count('1') == a]
    assert len(words) == 8008 < 2**d
    assert power(v[:d] for v in words) == 2**4004
    print("fixed-weight example: 8008 words < 16384, suffix entropy = 1/2 bit")


def check_columns():
    checks = 0
    for f in range(1, 7):
        for r in range(1, f+1):
            seen = set()
            orders = defaultdict(set)
            for x in range(1, 1+(1 << (f+r))):
                states = [x]
                for _ in range(r-1):
                    z = states[-1]
                    states.append((3*z+1)//2 if z%2 else z//2)
                prefix = bits(x, f)
                col = tuple((z >> f) % 2 for z in states)
                assert (prefix, col) not in seen
                seen.add((prefix, col))
                perm = tuple(sorted(range(r), key=states.__getitem__))
                orders[prefix].add(perm)
                sorted_col = [col[i] for i in perm]
                drops = sum(a > b for a, b in zip(sorted_col, sorted_col[1:]))
                assert max(states)-min(states) >= (drops-1) * (2 << f)
                checks += 1
            assert all(len(group) <= 1+r*(r-1) for group in orders.values())
    print('dyadic column bijections and sorted range bounds:', checks)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    check_tree()
    check_strict()
    check_lift()
    check_near_capacity()
    check_columns()
