"""Part XIX. Integer interval and entropy certificates for a fixed parity word.
Use exact counts and rational ratios. Only displayed logarithms use floats.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import log2

from verify_phase_bands import EXAMPLES, bands, bits, height_ok, residue

TRIO = '111110101101110111100011110110111101101010010101010010'


def phase_slots(w, n, f, h):
    M = 2**f * 3**h
    slots = []
    for i, (low, high, *_) in enumerate(list(bands(w, n, True))[:-1]):
        r = residue(w, i, f, h)
        a, b = low + (r-low) % M, high - (high-r) % M
        if a > b:
            raise ValueError(f'empty phase {i}')
        slots.append((a, b))
    return M, slots


def groups(slots, M):
    out = defaultdict(list)
    for i, (a, b) in enumerate(slots):
        assert a <= b and (b-a) % M == 0
        out[a % M].append((a, b, i))
    return [sorted(g, key=lambda t: t[1]) for g in out.values()]


def certificate(w, packed, M, k):
    """Compute 2^Phi(k) as a ratio. For each left end scan increasing right ends."""
    S = len(w)
    assert 0 <= k <= S
    words = [(w+w)[S+i-k:S+i] for i in range(S)]
    ids = {s: j for j, s in enumerate(set(words))}
    label = [ids[s] for s in words]
    num, den, witness = 1, 1, None
    for group in packed:
        for left in {a for a, b, i in group}:
            seen = set()
            for a, b, i in group:
                if a < left:
                    continue
                seen.add(label[i])
                capacity = (b-left)//M+1
                if len(seen)*den > num*capacity:
                    num, den, witness = len(seen), capacity, (left, b)
    return Fraction(num, den), witness


def check_word(w, n):
    s, r = len(w), w.count('1')
    assert (s, r) == (54, 34) and (1 << (s*r)) >= 8 * 3**(r*r)
    assert w not in (w+w)[1:-1] and height_ok(w, n)
    assert all(s*w[:i].count('1') >= r*i for i in range(s+1))
    assert bits(n, 11) == w[:11] and 0 < 2*n < r*r < 2**11
    assert residue(w, 0, 11, 2) == n


def curve(w, n, f, h):
    check_word(w, n)
    M, slots = phase_slots(w, n, f, h)
    packed = groups(slots, M)
    values = [certificate(w, packed, M, k) for k in range(len(w)+1)]
    assert all(x <= y <= 2*x for (x, _), (y, _) in zip(values, values[1:]))
    print('k, ratio, witness', [(k, str(x), pair) for k, (x, pair) in enumerate(values)
                                if not k or x != values[k-1][0]])
    return slots, values


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def check_traces(w, indices, inputs, slots, horizon):
    row = inputs
    losses = []
    for j in range(horizon+1):
        counts = Counter(row)
        # H(inputs)-H(row) for distinct equiprobable starts.
        losses.append(sum(c*log2(c) for c in counts.values())/len(inputs))
        if j == horizon:
            break
        assert all(x % 2 == int(w[i-horizon+j]) for x, i in zip(row, indices))
        row = tuple(map(step, row))
    assert all(slots[i][0] <= x <= slots[i][1] and (x-slots[i][0]) % 6 == 0
               for x, i in zip(row, indices))
    print('starts, outputs, cumulative losses', inputs, row, losses)
    return losses


def main():
    w, n = EXAMPLES[2]
    slots, values = curve(w, n, 1, 2)
    assert slots[9] == slots[47] == (137, 137)
    assert values[1][0] == 2
    assert check_traces(w, [9, 47], (91, 274), slots, 1) == [0, 1]

    w = TRIO
    slots, values = curve(w, 31, 1, 1)
    indices = [11, 22, 49]
    assert [slots[i] for i in indices] == [(103, 103), (109, 109), (103, 109)]
    assert [w[i-3:i] for i in indices] == ['110', '000', '010']
    assert [v[0] for v in values[:3]] == [1]*3
    assert values[3] == (Fraction(3, 2), (103, 109))
    assert all(v[0] == Fraction(3, 2) for v in values[3:])
    assert all(a != b or lo != hi or a != lo for (a, b), (lo, hi) in combinations(slots, 2))
    assert check_traces(w, indices, (91, 872, 274), slots, 3) == [0, 2/3, 2/3, 2/3]
    assert check_traces(w, indices, (91, 872, 290), slots, 3) == [0, 0, 2/3, 2/3]
    # Controls: the 3 positive/negative integer cycles have no overcrowding.
    for w, start in [('10', 1), ('110', -5), ('11110111000', -17)]:
        x = start
        singletons = []
        for b in w:
            assert x % 2 == int(b)
            singletons.append((x, x))
            x = step(x)
        assert x == start
        assert certificate(w, groups(singletons, 6), 6, len(w))[0] == 1


if __name__ == '__main__':
    main()
