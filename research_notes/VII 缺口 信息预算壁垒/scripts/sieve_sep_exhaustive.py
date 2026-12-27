"""Exhaustive (S,R) survival vs independent-residue model, WITH minimum phase separation.
Run: python -B sieve_sep_exhaustive.py 27 17
"""
import math
import sys

from sieve_budget import anchored_words, exact_ell, word_c_Q
from sieve_sample import evaluate

L2 = math.log(2.0)
L3 = math.log(3.0)

S = int(sys.argv[1]) if len(sys.argv) > 1 else 27
R = int(sys.argv[2]) if len(sys.argv) > 2 else 17
configs = [
    (2, 2, 2, 3), (3, 2, 2, 3), (4, 2, 2, 3),
    (2, 3, 2, 3), (3, 3, 2, 3), (4, 3, 2, 3),
    (2, 4, 2, 4), (3, 4, 2, 4),
    (2, 5, 2, 5), (3, 5, 2, 5),
]
lam = S * L2 - R * L3
e_lam = math.exp(lam)
m_circ = (1.0 - (2.0 / 3.0) ** R) / (e_lam - 1.0)
ell = exact_ell(S, R)
stats = {c: [0, 0.0, 0, None] for c in configs}
nw = 0
for w in anchored_words(S, R):
    g = list(w)
    nw += 1
    for c in configs:
        d, f, h, sep = c
        s, p, sel, _ = evaluate(S, R, g, d, f, h, sep, m_circ, ell, e_lam)
        if len(sel) < d:
            continue
        st = stats[c]
        st[2] += 1
        st[1] += p
        if s:
            st[0] += 1
            if st[3] is None:
                st[3] = g
print(f"(S,R)=({S},{R}) exhaustive, {nw} rotation classes, phases separated")
print(f"{'d':>3} {'sep':>3} {'f':>2} {'h':>2} {'M':>5} {'words':>7} {'observed':>9} {'predicted':>10} {'obs/pred':>8}")
for c in configs:
    d, f, h, sep = c
    obs, pred, n, g = stats[c]
    print(f"{d:3d} {sep:3d} {f:2d} {h:2d} {2**f*3**h:5d} {n:7d} {obs:9d} {pred:10.1f} {obs/pred if pred else float('nan'):8.3f}"
          + (f"   e.g. Q={word_c_Q(S, R, g)[1]}" if g else ""))
