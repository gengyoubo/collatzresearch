"""Details for rational-cycle zeros (zeros.exe cyc output), plus list of 3x+5 integer cycles (S<=20) and their zeros."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from collections import defaultdict
Z = defaultdict(list)
for line in open(sys.argv[1]):
    f = line.split(); Z[f[2]].append((int(f[3]), int(f[4]), int(f[5])))
for wd, zs in Z.items():
    w = tuple(map(int, wd)); S = len(w); R = sum(w)
    xs, D = cycle_x(w)
    den = math.lcm(*[x.denominator for x in xs])
    print(f'word {wd} S={S} R={R} D={D} reduced denom Q={den}  as 3x+{den} cycle: min |value| {min(abs(x*den) for x in xs)}')
    byt = defaultdict(list)
    for (t, p, r) in zs: byt[t].append((p, r))
    for t in sorted(byt):
        ps = byt[t]
        nat = [(p, r, round(abs(r - p*R/S), 3)) for p, r in ps]
        print(f'   t={t} x_t={xs[t]} zeros (p,r,|r-pR/S|)={nat}', ' <-- TWO SCALES' if len({p for p, r in ps}) >= 2 else '')
        for i in range(len(ps)):
            for j in range(i+1, len(ps)):
                (p, r), (q, rq) = ps[i], ps[j]
                if p != q:
                    print(f'      gcd(2^p-3^rp,2^q-3^rq)=gcd({2**p-3**r},{2**q-3**rq})={math.gcd(2**p-3**r,2**q-3**rq)}; Q | gcd(B)? {math.gcd(2**p-3**r,2**q-3**rq)**2 % den == 0}; '
                          f'Q|(2^p-3^rp)^2? {(2**p-3**r)**2 % den == 0}')
# 3x+5 integer cycles = rational cycles with reduced denominator dividing 5
print('3x+5 integer cycles (reduced denominator | 5), S<=20, and whether they have nontrivial zeros:')
for S in range(1, 21):
    for w in necklaces(S):
        if sum(w) == 0 or minperiod(w) != S: continue
        D = 2**S - 3**sum(w)
        if D % 5 and abs(D) != 1: 
            # quick reject: reduced denominator divides D; need full check only if 5 | D or |D|==1
            continue
        xs, D = cycle_x(w)
        den = math.lcm(*[x.denominator for x in xs])
        if 5 % den == 0:
            wd = ''.join(map(str, w))
            print(f'  S={S} word {wd} denom={den} values*5={sorted(int(x*5) for x in xs)[:4]}... nontrivial zeros: {Z.get(wd, [])}')
