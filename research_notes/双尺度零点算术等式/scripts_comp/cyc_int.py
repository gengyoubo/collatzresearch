"""Zeros on integer cycles of 3x+d (shortcut), all t, 1<=p<S, plus p up to 3S, exact. d-cycles given by a start value.
z is homogeneous: x -> x/d maps 3x+d orbits to rational 3x+1 orbits, so zeros are the same as for the rational cycle."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
def cyc(x0, d):
    xs = [x0]
    while True:
        x = xs[-1]; y = (3*x+d)//2 if x & 1 else x//2
        if y == x0: return xs
        xs.append(y)
for (x0, d, name) in [(-1, 1, '-1'), (-5, 1, '-5'), (-17, 1, '-17'), (1, 1, '1-2'), (1, 5, '3x+5:1'), (19, 5, '3x+5:19'), (23, 5, '3x+5:23'), (187, 5, '3x+5:187'), (347, 5, '3x+5:347')]:
    try: xs = cyc(x0, d)
    except Exception: continue
    S = len(xs); w = [x & 1 for x in xs]; R = sum(w)
    zs = []; ts = []
    for t in range(S):
        here = []
        for p in range(1, 3*S+1):
            n2 = sum(w[(t+p+j) % S] for j in range(p)); n12 = n2 + sum(w[(t+j) % S] for j in range(p))
            for r in zero_rs(xs[t], xs[(t+p) % S], xs[(t+2*p) % S], n2, n12):
                triv = (p % S == 0 and r == (p//S)*R)
                here.append((p, r, triv))
        nontriv = [(p, r) for p, r, tr in here if not tr]
        triv = [(p, r) for p, r, tr in here if tr]
        res = sorted({p % S for p, r in nontriv})
        if nontriv: zs.append((t, xs[t], nontriv))
        if len(res) >= 2: ts.append((t, xs[t], res))
    print(f'{name}: S={S} R={R} trivial zeros at every p=kS (r=kR); non-trivial zeros (t,x_t,[(p,r)] p<=3S):', zs[:8])
    print(f'      two-scale at distinct residues p mod S (both !=0):', ts)
