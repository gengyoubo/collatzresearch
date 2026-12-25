"""Adjacent-swap distance from w to the nearest mechanical (Christoffel) word.

For two words with the same number of 1s, the adjacent-transposition distance equals the
L1 distance between their prefix-count walks:  d(w,v) = sum_t |P_w(t) - P_v(t)|.
We take the minimum over all S rotations of w (the mechanical words of slope R/S with
gcd(S,R)=1 are exactly the rotations of the Christoffel word, so this also minimises over
intercepts).  Normalisations: d/S^2 (worst case R(S-R)), d/S^1.5 (random-walk scale).
"""
import random
from math import gcd

def prefix(w):
    p, s = [], 0
    for x in w:
        s += x; p.append(s)
    return p

def christoffel(S, R):
    return [(i + 1) * R // S - i * R // S for i in range(S)]

def dist(w, S, R):
    pc = prefix(christoffel(S, R))
    best = None
    for r in range(S):
        pw = prefix(w[r:] + w[:r])
        d = sum(abs(a - b) for a, b in zip(pw, pc))
        best = d if best is None else min(best, d)
    return best

random.seed(0)
print(' S    R | block 1^R0^(S-R): d, d/S^2 | random (avg of 40): d, d/S^1.5, d/S^2 | periodic (110)^k')
for S in [41, 82, 164, 328, 656]:
    R = round(S / 1.585)
    while gcd(S, R) != 1:
        R += 1
    blk = [1] * R + [0] * (S - R)
    db = dist(blk, S, R)
    ds = []
    for _ in range(40):
        w = [1] * R + [0] * (S - R); random.shuffle(w); ds.append(dist(w, S, R))
    dr = sum(ds) / len(ds)
    per = ([1, 1, 0] * S)[:S]
    # adjust periodic word to have R ones if possible
    print(f'{S:4d} {R:4d} | {db:7d} {db / S**2:.3f} | {dr:9.1f} {dr / S**1.5:.3f} {dr / S**2:.4f}')
