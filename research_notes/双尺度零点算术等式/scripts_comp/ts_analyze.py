"""Exact analysis of real-trajectory two-scale zeros (TS lines of zeros.exe traj output)."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections import Counter
fn = sys.argv[1]
def fac(n):
    n = abs(n); f = []; d = 2
    while d*d <= n:
        while n % d == 0: f.append(d); n //= d
        d += 1
    if n > 1: f.append(n)
    return f
pairs = Counter()
for line in open(fn):
    if not line.startswith('TS'): continue
    f = line.split(); n = int(f[1]); zs = [tuple(map(int, s.split(':'))) for s in f[3:]]
    a = [n]
    while a[-1] != 1: y = a[-1]; a.append((3*y+1)//2 if y & 1 else y//2)
    w = [y & 1 for y in a]
    for (p, r) in zs:
        B, C = BC(w, p, r); assert B*n + C == 0
    print(f'n={n} L={len(a)} zeros (p,r)={zs}')
    for i in range(len(zs)):
        for j in range(i+1, len(zs)):
            (p, r), (q, rq) = zs[i], zs[j]
            if p == q: continue
            Bp, Cp = BC(w, p, r); Bq, Cq = BC(w, q, rq)
            assert Bp*Cq == Bq*Cp
            g = math.gcd(2**p-3**r, 2**q-3**rq)
            k = max(-v(Cp.denominator, 3) if Cp.denominator > 1 else 0, 0)
            m = minperiod(w[:2*q])
            pairs[(p, r, q, rq)] += 1
            print(f'   (p,r_p,q,r_q)=({p},{r},{q},{rq}) 2^p-3^rp={2**p-3**r} 2^q-3^rq={2**q-3**rq} gcd={g} '
                  f'v3(C_p)={v(Cp.numerator,3)-v(Cp.denominator,3)} v3(C_q)={v(Cq.numerator,3)-v(Cq.denominator,3)} '
                  f'v2(C)={v(Cp.numerator,2)}={v(n,2)} x_(p),x_(2p)={a[p]},{a[2*p]} x_(q),x_(2q)={a[q]},{a[2*q]} '
                  f'word(2q) minperiod={m}/{2*q} q/p={q/p:.3f} rq*p-r*q={rq*p-r*q}')
print('pair types:', pairs.most_common())
