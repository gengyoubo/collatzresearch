"""Brute-force exact zeros (t=0, all p, all r via exact quadratic) for n<=NMAX; compare with zeros.exe traj output
(only TS lines carry (p,r); also compare total count)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
NMAX = int(sys.argv[1]); fn = sys.argv[2]
tot = 0; ts = {}
for n in range(2, NMAX+1):
    a = [n]
    while a[-1] != 1: y = a[-1]; a.append((3*y+1)//2 if y & 1 else y//2)
    L = len(a); pre = [0]
    for y in a: pre.append(pre[-1] + (y & 1))
    zs = []
    for p in range(1, (L-1)//2+1):
        for r in zero_rs(a[0], a[p], a[2*p], pre[2*p]-pre[p], pre[2*p]):
            zs.append((p, r))
    tot += len(zs)
    if len({p for p, r in zs}) >= 2: ts[n] = zs
lines = [l.split() for l in open(fn) if l.startswith('TS')]
cts = {int(f[1]): [tuple(map(int, s.split(':'))) for s in f[3:]] for f in lines}
summ = [l for l in open(fn) if l.startswith('SUMMARY')][0]
print('python exact: zeros', tot, 'two-scale starts', len(ts)); print('C:', summ.strip())
print('TS sets equal:', {k: sorted(v) for k, v in ts.items()} == {k: sorted(v) for k, v in cts.items()})
