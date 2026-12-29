"""Part XX: global repetition counts and conditional history entropy.
Every exclusion or distinct-representative check uses integer arithmetic.
Run with python -B verify_entropy_transfer.py.
"""
from collections import Counter, defaultdict
from math import log2
from random import Random

import verify_phase_bands as vb
import verify_entropy_loss as prev

POS = '111101011011111011001101011110011101111000101110100100'


def histogram(w, L):
    z = w+w
    return Counter(z[i:i+L] for i in range(len(w)))


def entropy(counts):
    n = sum(counts.values())
    return sum(c * log2(n/c) for c in counts.values())/n


def positive():
    w = POS
    slots, curve = prev.curve(w, 47, 2, 1)
    assert slots[23] == slots[42] == (253, 253)
    assert slots[25] == slots[44] == (187, 187)
    counts = histogram(w, 8)
    assert Counter(counts.values()) == {1: 52, 2: 1}
    # Two groups of size 2 and capacity 1 would require two repetitions.
    assert len(w)-len(counts) < 2
    assert curve[1][0] == 1 and curve[2][0] == 2
    assert w[21:23] == '10' and w[40:42] == '00'
    print('positive: H8 =', entropy(counts), 'P8 =', len(counts))


def construct():
    S, R, n = 2024, 1277, 703
    prefix = vb.bits(n, (R*R-1).bit_length()+4) + '1'*24
    x, tail = n, ''
    while S*tail.count('1') - R*len(tail) > -18*R:
        g = next(b for b in range(3, 9) if (x << b) % 9 in (4, 7))
        tail = '1' + '0'*(g-1) + tail
        x = ((x << g)-1)//3
    ones = R - prefix.count('1') - tail.count('1')
    v = list('1'*ones + '0'*(S-len(prefix)-len(tail)-ones))
    Random(239).shuffle(v)
    a = low = cut = 0
    for j, bit in enumerate(v, 1):
        a += int(bit)
        z = a*len(v)-j*ones
        if z < low:
            low, cut = z, j
    return prefix + ''.join(v[cut:]+v[:cut]) + tail


def distinct(slots, M):
    # Earliest free position for each successive right endpoint.
    used = set()
    for a, b in sorted(slots, key=lambda ab: ab[1]):
        x = a
        while x in used:
            x += M
        assert x <= b
        used.add(x)
    assert len(used) == len(slots)


def negative():
    w, n = construct(), 703
    S, R = len(w), w.count('1')
    assert (S, R) == (2024, 1277) and 8*3**(R*R) <= 1 << (R*S)
    assert w not in (w+w)[1:-1] and vb.height_ok(w, n)
    assert all(S*w[:i].count('1') > R*i for i in range(1, S))
    assert 0 < 2*n < R*R and vb.bits(n, 21) == w[:21]
    assert (R*R-1).bit_length() == 21 and vb.residue(w, 0, 21, 2) == n
    M, slots = prev.phase_slots(w, n, 3, 2)
    assert M == 72
    distinct(slots, M)
    # Distinct representatives for M imply the same for every divisor.
    counts = histogram(w, 6)
    assert len(counts) == 64
    print('negative: H6, H6/(6 H1) =', entropy(counts),
          entropy(counts)/(6*entropy(histogram(w, 1))))
    miss = vb.first_miss(w, n, 4, 2, True)
    assert miss[:7] == (22, 21645, 21688, 11, 144, 21611, 21755)
    lo, hi = slots[22]
    nxt, end = slots[23]
    assert 0 <= hi-lo < M
    assert not (nxt <= prev.step(lo) <= end and (prev.step(lo)-nxt) % M == 0)
    assert next(i for i, (a, b) in enumerate(zip(vb.bits(n, S), w)) if a != b) == 25
    groups = defaultdict(list)
    for i, (a, b) in enumerate(slots):
        j = S*w[:i].count('1')//R-i
        groups[j, a % 72].append(i)
    z = w+w
    def report(indices):
        c = Counter(z[S+i-6:S+i] for i in indices)
        size = (max(slots[i][1] for i in indices)-min(slots[i][0] for i in indices))//72+1
        return len(indices), len(c), entropy(c), size
    key = max(groups, key=lambda t: len(groups[t]))
    print('largest (floor z, residue), phases, histories, H, slots:', key, report(groups[key]))
    d, histories, _, size = report(groups[24, 71])
    assert (d, histories, size) == (9, 9, 134855354)


if __name__ == '__main__':
    positive()
    negative()
