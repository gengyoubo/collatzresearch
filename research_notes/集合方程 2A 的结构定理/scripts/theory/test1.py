import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sys, random
from math import gcd
from functools import reduce
from cyc import *
from attr import R, ordmod

random.seed(1)
data = []  # (a, d, cycle)
for d in range(-499, 500, 2):
    for c in cycles_by_iteration(3, d, 400, maxsteps=2000):
        data.append((3, d, c))
for a in [5, 7, 181]:
    for d in [1, -1, 3, -3, 5, 7, 9, 11, 13, 15]:
        for c in cycles_by_iteration(a, d, 300, maxsteps=400, bound=10**12):
            data.append((a, d, c))
for a in [3, 5, 7, 9, 11, 13, 15, 17, 21, 23, 25, 27, 31, 33, 35, 45, 63, 105]:
    for d, c in cycles_by_vectors(a, 5 if a < 30 else 4, 16 if a < 30 else 20):
        data.append((a, d, c))
print("cycles:", len(data))

Rcache = {}
bad = {"gcd": 0, "modA": 0, "attr": 0, "cross": 0, "bij": 0}
tested_attr = 0
data = [t for t in data if 0 not in t[2]]
for a, d, c in data:
    A = set(c)
    # bijection / set equation
    lhs = sorted(2 * x for x in A)
    rhs = sorted([x for x in A if x % 2 == 0] + [a * x + d for x in A if x % 2])
    if lhs != rhs: bad["bij"] += 1
    g = reduce(gcd, [abs(x) for x in A])
    if d % g: bad["gcd"] += 1
    # mod a: x in d<2>
    pw = {d * pow(2, j, a) % a for j in range(ordmod(2, a))}
    if any(x % a not in pw for x in A): bad["modA"] += 1
    # attractor mod a^n: x == d * r (mod a^n) for some r in R_n
    n = 3 if a < 40 else 2
    if a not in Rcache: Rcache[a] = R(a, n)
    M = a**n; Rn = Rcache[a][n]
    dset = {d * r % M for r in Rn}
    tested_attr += 1
    if any(x % M not in dset for x in A): bad["attr"] += 1
    # crossing identity at every level s (half-integers): up = down
    xs = sorted(A)
    for s in [x + 0.5 for x in xs]:
        up = sum(1 for x in A if x <= s < T(x, a, d))
        dn = sum(1 for x in A if T(x, a, d) <= s < x)
        if up != dn: bad["cross"] += 1; break
print(bad, "attr tested", tested_attr)
