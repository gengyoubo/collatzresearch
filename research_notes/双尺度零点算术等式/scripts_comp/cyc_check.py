"""Exact (big-int quadratic) re-check of cycle zeros for S<=SMAX, compare with zeros.exe cyc output."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
SMAX = int(sys.argv[1]); cfile = sys.argv[2]
mine = set()
for S in range(1, SMAX+1):
    for w in necklaces(S):
        if sum(w) == 0 or minperiod(w) != S: continue
        D = 2**S - 3**sum(w); c, N = word_consts(w)
        A = orbit_num(c[S], D, S)
        assert A[0] == c[S] and [t & 1 for t in A] == list(w)
        for t in range(S):
            for p in range(1, S):
                n2 = sum(w[(t+p+j) % S] for j in range(p)); n12 = n2 + sum(w[(t+j) % S] for j in range(p))
                for r in zero_rs(A[t], A[(t+p) % S], A[(t+2*p) % S], n2, n12):
                    mine.add((S, ''.join(map(str, w)), t, p, r))
theirs = set()
for line in open(cfile):
    f = line.split()
    if int(f[1]) <= SMAX: theirs.add((int(f[1]), f[2], int(f[3]), int(f[4]), int(f[5])))
print('python exact zeros:', len(mine), ' C zeros:', len(theirs), ' equal:', mine == theirs)
