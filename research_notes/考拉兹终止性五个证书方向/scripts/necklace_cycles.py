"""Necklace cycles of the A-rules of the YAH system.

A necklace is a cyclic word over {a,b,e,f,g} with no end markers.  With exactly one
ternary digit, exactly one A-rule applies at each moment (the ternary digit and the
binary digit to its left), so the dynamics is deterministic on a finite set and every
orbit ends in a cycle.  We record which A-rules occur in these cycles.

Rigidity argument: for a proper cone K and K-nonnegative interpretations, a necklace
step u l v -> u r v satisfies M_v M_u M_l >=_K M_v M_u M_r, and the spectral radius is
monotone for >=_K and invariant under cyclic rotation, so rho(necklace) is weakly
decreasing along necklace steps.  A necklace cycle forces equality at every step.

Usage: python necklace_cycles.py mmax
"""
import sys
from collections import Counter

A = {'ae': 'ea', 'af': 'eb', 'ag': 'fa', 'be': 'fb', 'bf': 'ga', 'bg': 'gb'}


def canon(w):  # canonical rotation
    return min(w[i:] + w[:i] for i in range(len(w)))


def step(w):
    """w is a necklace (string, read cyclically) with one ternary digit."""
    n = len(w)
    i = next(j for j, ch in enumerate(w) if ch in 'efg')
    j = (i - 1) % n  # left neighbour
    lhs = w[j] + w[i]
    rhs = A[lhs]
    lst = list(w)
    lst[j], lst[i] = rhs[0], rhs[1]
    return ''.join(lst), lhs


mmax = int(sys.argv[1])
for m in range(1, mmax + 1):
    from itertools import product
    used = Counter()
    ncyc, lens = 0, []
    seen_cycles = set()
    for bits in product('ab', repeat=m):
        for t in 'efg':
            w = ''.join(bits) + t
            # iterate until a canonical necklace repeats
            hist, order = {}, []
            cur = w
            while canon(cur) not in hist:
                hist[canon(cur)] = len(order)
                nxt, rule = step(cur)
                order.append((canon(cur), rule))
                cur = nxt
            start = hist[canon(cur)]
            cyc = order[start:]
            key = min(c for c, _ in cyc)
            if key in seen_cycles:
                continue
            seen_cycles.add(key)
            ncyc += 1
            lens.append(len(cyc))
            for _, rule in cyc:
                used[rule] += 1
    print(f'binary length {m:2d}: {ncyc:4d} necklace cycles, lengths {sorted(set(lens))[:8]}..., '
          f'rules used: {dict(sorted(used.items()))}', flush=True)
