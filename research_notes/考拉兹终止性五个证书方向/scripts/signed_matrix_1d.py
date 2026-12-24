"""Exhaustive 1D search over [s](x)=max(0,m x+k), m in 0..2, k in -2..2 (Hirokawa-Middeldorp-style
negative constants; weakly monotone, i.e. DP/reduction-pair setting), checked on x=0..20, both
composition conventions.  For T and T' and each rule i: is there an interpretation weakly orienting
all rules with rule i strict?  For T also: weakly compatible + violates bd->fd?"""
import itertools
from signed_matrix_exp import T, Tp
funcs = [(m, k) for m in range(3) for k in range(-2, 3)]
X = range(21)
order = "adbgefc"
def ev(word, I, x, ltr):
    for ch in (word if ltr else word[::-1]):
        m, k = I[ch]; x = max(0, m * x + k)
    return x
def table(l, r, ltr, mode):
    syms = sorted(set(l + r)); ok = set()
    for tup in itertools.product(range(len(funcs)), repeat=len(syms)):
        I = {s: funcs[t] for s, t in zip(syms, tup)}
        a = [ev(l, I, x, ltr) for x in X]; b = [ev(r, I, x, ltr) for x in X]
        if mode == "weak" and all(p >= q for p, q in zip(a, b)): ok.add(tup)
        if mode == "strict" and all(p > q for p, q in zip(a, b)): ok.add(tup)
        if mode == "notweak" and any(p < q for p, q in zip(a, b)): ok.add(tup)
    return syms, ok, max(order.index(s) for s in syms)
def find(tabs):
    A = {}
    def rec(pos):
        if pos == len(order): return dict(A)
        for t in range(len(funcs)):
            A[order[pos]] = t
            if all(tuple(A[s] for s in sy) in ok for sy, ok, last in tabs if last == pos):
                r = rec(pos + 1)
                if r: return r
        del A[order[pos]]
        return None
    return rec(0)
for ltr in (True, False):
    for name, R in (("T", T), ("T'", Tp)):
        weak = [table(l, r, ltr, "weak") for l, r in R]
        res = []
        for i, (l, r) in enumerate(R):
            tabs = weak[:i] + [table(l, r, ltr, "strict")] + weak[i + 1:]
            res.append(find(tabs) is not None)
        line = f"{'LTR' if ltr else 'RTL'} {name}: rule-strict feasible: {[R[i][0] for i in range(11) if res[i]]}"
        if name == "T":
            sol = find(weak + [table("bd", "fd", ltr, "notweak")])
            line += f"; weakly compatible AND violating bd->fd: {({s: funcs[t] for s, t in sol.items()} if sol else None)}"
        print(line, flush=True)
