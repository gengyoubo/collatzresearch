"""Experiment 2: summary table (eps*, certificate statistics) for many classes / maps / strict sets.
usage: python exp2.py a b N1,N2 classlist strictlist
classlist e.g. G0,GL6,W4 ; strict in {all,odd,nod8,nod16}
"""
import sys, time
from collections import defaultdict
import numpy as np
from lpcore import *

a, b = int(sys.argv[1]), int(sys.argv[2])
Ns = [int(v) for v in sys.argv[3].split(",")]
specs = []
for s in sys.argv[4].split(","):
    i = 0
    while i < len(s) and s[i].isalpha():
        i += 1
    specs.append((s[:i], int(s[i:]) if s[i:] else 0))
stricts = sys.argv[5].split(",")
triv = trivial_cycle(a, b)


def no_descent(x, j):
    """x in [1,N]: T^i x >= x for all 1<=i<=j (necessary for a cycle minimum)"""
    y = x.copy(); ok = np.ones(len(x), bool)
    for _ in range(j):
        y = Tmap(y, a, b)
        ok &= (y >= x)
    return ok


def strict_set(x, name):
    nt = np.array([xi not in triv for xi in x])
    if name == "all":
        return nt
    if name == "odd":
        return nt & (x % 2 == 1)
    if name.startswith("nod"):
        return nt & no_descent(x, int(name[3:]))
    raise ValueError


def parity_cycles_from_lowres(xs, ys, k):
    """residue circulation mod 2^k: edge (x mod 2^k) -> (Tx mod 2^k) weight y. decompose greedily into cycles."""
    mask = (1 << k) - 1
    E = defaultdict(float)
    for xi, yi in zip(xs, ys):
        E[(int(xi) & mask, int(Tmap([xi], a, b)[0]) & mask, int(xi) & 1)] += yi
    cycles = []
    for _ in range(50):
        E = {e: w for e, w in E.items() if w > 1e-10}
        if not E:
            break
        start = max(E, key=E.get)
        path = [start]; seen = {start[0]: 0}; cur = start[1]
        ok = True
        while cur not in seen:
            outs = [e for e in E if e[0] == cur]
            if not outs:
                ok = False; break
            e = max(outs, key=E.get)
            seen[cur] = len(path); path.append(e); cur = e[1]
        if not ok:
            break
        cyc = path[seen[cur]:]
        w = min(E[e] for e in cyc)
        for e in cyc:
            E[e] -= w
        word = "".join(str(e[2]) for e in cyc)
        cycles.append((w, word))
    return cycles


def rational_point(word):
    """periodic point of x->x/2, (a x+b)/2 with given parity word: x = c/(2^n - a^m)"""
    from fractions import Fraction
    n = len(word); m = word.count("1")
    # T^n x = (a^m x + c)/2^n with c accumulated
    A, C = Fraction(1), Fraction(0)
    for ch in word:
        if ch == "1":
            A, C = A * a / 2, (a * C + b) / 2
        else:
            A, C = A / 2, C / 2
    return C / (1 - A)  # x = A x + C


for cls, k in specs:
    for N in Ns:
        t0 = time.time()
        x, G, names = delta_matrix(N, cls, k, a, b)
        G, names = drop_zero_cols(G, names)
        for sname in stricts:
            strict = strict_set(x, sname)
            if ("g" in cls or "G" in cls):
                Gu, su, idx = G, strict, np.arange(len(x))
            else:
                Gu, su, idx, cnt = dedupe(G, strict)
            r = max_eps(Gu, su)
            eps = -r.fun if r.status == 0 else float('nan')
            print(f"[{a}x+{b}] {cls}{k} N={N} S={sname}(|S|={strict.sum()}) rows={Gu.shape[0]} dim={Gu.shape[1]} "
                  f"status={r.status} eps*={eps:.3e} t={time.time()-t0:.1f}s", flush=True)
            if r.status == 0 and eps < 1e-9:
                f = farkas(Gu, su)
                if f.status != 0:
                    print("   farkas status", f.status); continue
                y = f.x; sup = np.nonzero(y > 1e-10)[0]; tot = y[sup].sum()
                xs = x[idx][sup]; ys = y[sup] / tot
                odd = ys[xs % 2 == 1].sum()
                t1 = trailing(xs, 1)
                print(f"   cert: support={len(sup)} oddmass={odd:.4f} maxx={xs.max()} "
                      f"mean_t1={np.dot(ys, t1):.2f} frac(x>N/2)={ys[xs > N/2].sum():.3f} "
                      f"T-closed-frac={np.mean([int(t) in set(xs.tolist()) for t in Tmap(xs,a,b)]):.2f} "
                      f"top5={sorted(zip((-ys).round(3), xs.tolist()))[:5]}", flush=True)
                if "L" in cls:
                    cyc = parity_cycles_from_lowres(xs, ys, k)
                    for w, word in cyc[:6]:
                        print(f"     resid-cycle w={w:.4f} word={word} n={len(word)} m={word.count('1')} "
                              f"r={rational_point(word)}")
