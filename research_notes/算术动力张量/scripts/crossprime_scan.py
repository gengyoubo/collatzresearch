"""Broad scan, gcd(S,R)=1: joint divisibility z-scores for prime pairs of D, with the
multiplicative orders t_q = ord_q(3/2) and o_q = ord_q(2).  Hypothesis: large |z| only when
some t_q is small (then c/3^R = sum_k theta^{-k} 2^{z_k} mod q collapses to few classes)."""
import numpy as np
from itertools import combinations
from math import comb, gcd, sqrt
exec(open('swap_sunit_corr.py', encoding='utf-8').read().split("part = sys.argv")[0])

def order(a, q):
    a %= q; x, t = a, 1
    while x != 1:
        x = x * a % q; t += 1
    return t

rows = []
for S in range(12, 24):
    for R in range(2, S):
        if gcd(S, R) != 1:
            continue
        N = comb(S, R)
        if N > 900000 or N < 3000:
            continue
        D = 2 ** S - 3 ** R
        f = factor(D)
        ps = sorted(p for p in f if p > 3)
        pairs = [(a, b) for i, a in enumerate(ps) for b in ps[i + 1:] if a * b <= N / 30]
        if not pairs:
            continue
        cs, _ = all_words(S, R)
        for q1, q2 in pairs:
            a = cs % q1 == 0; b = cs % q2 == 0
            e = a.sum() * b.sum() / N; o = int((a & b).sum())
            th = lambda q: order(3 * pow(2, -1, q), q)
            rows.append((S, R, q1, q2, o, e, (o - e) / sqrt(e), th(q1), th(q2), order(2, q1), order(2, q2)))
rows.sort(key=lambda r: -abs(r[6]))
print(f'{len(rows)} prime pairs; sorted by |z|')
print(' S  R    q1    q2    obs     exp      z   t1  t2   o1  o2   (t=ord(3/2), o=ord(2))')
for r in rows:
    print(f'{r[0]:2d} {r[1]:2d} {r[2]:5d} {r[3]:5d} {r[4]:6d} {r[5]:7.1f} {r[6]:+6.1f} {r[7]:4d} {r[8]:3d} {r[9]:4d} {r[10]:3d}')
