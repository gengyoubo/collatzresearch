import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd, log2, log
from functools import reduce
from cyc import *

data = []
for d in range(-499, 500, 2):
    for c in cycles_by_iteration(3, d, 300, maxsteps=2000):
        if 0 not in c: data.append((3, d, c))
for a in [5, 7, 9, 11, 13, 15, 31]:
    for d, c in cycles_by_vectors(a, 4, 16 if a < 16 else 20):
        data.append((a, d, c))
print("cycles", len(data))
# normalise sign: if all negative, flip (A -> -A solves (a,-d))
stats = dict(AP=0, sumfree=0, sidon=0, mixed=0, dyadic_fail=0, odd_dense_fail=0, maxform_fail=0, minodd_fail=0)
ratio_min = {}
for a, d, c in data:
    A = sorted(c)
    if A[0] < 0 < A[-1]: stats["mixed"] += 1; continue
    if A[-1] < 0: A = sorted(-x for x in A); d = -d
    S = set(A); N = len(A); A1 = [x for x in A if x % 2]; K = len(A1)
    if N >= 3:
        diffs = {A[i + 1] - A[i] for i in range(N - 1)}
        if len(diffs) == 1: stats["AP"] += 1; print("AP:", a, d, A)
    # sum-free (x+y=z, x!=y)
    sf = not any((x + y) in S for i, x in enumerate(A) for y in A[i + 1:])
    stats["sumfree"] += sf
    sums = {}
    sid = True
    for i in range(N):
        for j in range(i, N):
            s = A[i] + A[j]
            if s in sums: sid = False; break
            sums[s] = 1
        if not sid: break
    stats["sidon"] += sid
    m, M = A[0], A[-1]
    if m % 2 == 0: stats["minodd_fail"] += 1
    if d > 0 and M != (a * max(A1) + d) // 2: stats["maxform_fail"] += 1
    # dyadic density: for each s in [m, M), (s,2s] contains an even element
    if d > 0:
        for s in A[:-1]:
            if not any(s < x <= 2 * s and x % 2 == 0 for x in A): stats["dyadic_fail"] += 1; break
    key = a
    r = M / m
    if key not in ratio_min or r < ratio_min[key][0]: ratio_min[key] = (r, d, A if N < 15 else (N, K))
print(stats)
for k, v in sorted(ratio_min.items()): print(k, v)
