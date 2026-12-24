"""Experiments for signed_matrix.md (signed / low-dimensional matrix interpretations for YAH system T).

Part A: loop analysis of T' (3x-1 version): which rules / C-dependency pairs lie on cycles of the
        rewrite graph reachable from strings encoding the 3x-1 cycle values.
Part B: exhaustive 1D search over [s](x) = max(0, m*x + k) (Hirokawa-Middeldorp style), both
        composition conventions, for T and T'.
Part C: SAT search (YAH encoder + pysat) for natural matrix interpretations (dim 1..3) removing any
        rule of T, T' and for arctic(-below-zero) interpretations in the DP setting.

Run with the venv python:  python signed_matrix_exp.py [A] [B] [C]
"""
import sys, itertools, time
from collections import defaultdict

T = [("ad", "d"), ("bd", "gd"), ("ae", "ea"), ("af", "eb"), ("ag", "fa"), ("be", "fb"),
     ("bf", "ga"), ("bg", "gb"), ("ce", "cb"), ("cf", "caa"), ("cg", "cab")]
Tp = [r if r != ("bd", "gd") else ("bd", "fd") for r in T]
VAL = {"a": (2, 0), "b": (2, 1), "e": (3, 0), "f": (3, 1), "g": (3, 2)}


def value(s):
    assert s[0] == "c" and s[-1] == "d"
    x = 1
    for ch in s[1:-1]:
        m, k = VAL[ch]
        x = m * x + k
    return x


def binstr(n):
    return "c" + "".join("a" if b == "0" else "b" for b in bin(n)[3:]) + "d"


def succ(s, R):
    out = []
    for i, (l, r) in enumerate(R):
        j = s.find(l)
        while j != -1:
            out.append((s[:j] + r + s[j + len(l):], i))
            j = s.find(l, j + 1)
    return out


def tarjan(nodes, edges):
    idx, low, st, on, comp, c = {}, {}, [], set(), {}, [0]
    sys.setrecursionlimit(100000)

    def dfs(v):
        idx[v] = low[v] = len(idx); st.append(v); on.add(v)
        for w, _ in edges[v]:
            if w not in idx:
                dfs(w); low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            while True:
                w = st.pop(); on.discard(w); comp[w] = c[0]
                if w == v: break
            c[0] += 1
    for v in nodes:
        if v not in idx: dfs(v)
    return comp


def partA():
    print("=== Part A: loop rules of T' and sanity check for T ===")
    for name, R, starts in [("T'", Tp, [5, 7, 10, 17, 25, 37, 55, 41, 61, 91, 68, 34]),
                            ("T", T, list(range(2, 200)))]:
        seen, frontier, edges = set(), [binstr(n) for n in starts], defaultdict(list)
        while frontier:
            s = frontier.pop()
            if s in seen: continue
            seen.add(s)
            for t, i in succ(s, R):
                edges[s].append((t, i))
                if t not in seen: frontier.append(t)
        comp = tarjan(list(seen), edges)
        size = defaultdict(int)
        for v in seen: size[comp[v]] += 1
        loop_rules = set()
        for v in seen:
            for w, i in edges[v]:
                if comp[v] == comp[w]:
                    loop_rules.add(i)
        cyc_vals = sorted({value(v) for v in seen if any(comp[w] == comp[v] for w, _ in edges[v])})
        print(f"{name}: {len(seen)} reachable strings, nontrivial SCC sizes "
              f"{sorted([k for k in size.values() if k > 1], reverse=True)[:6]}")
        print(f"  rules on cycles: {sorted(loop_rules)} -> "
              f"{[T[i][0] + '->' + R[i][1] for i in sorted(loop_rules)]}")
        print(f"  values on cycles: {cyc_vals[:40]}")


# ---------------- Part B: 1D max(0, m x + k) ----------------
def partB():
    print("=== Part B: 1D interpretations [s](x)=max(0,m x+k) ===")
    MS, KS = range(0, 4), range(-3, 4)
    funcs = [(m, k) for m in MS for k in KS]
    X = range(0, 61)

    def ap(f, x):
        return max(0, f[0] * x + f[1])

    def ev(word, I, x, ltr):
        seq = word if ltr else word[::-1]   # ltr: apply first letter first
        for ch in seq:
            x = ap(I[ch], x)
        return x

    order = "adbgefc"
    for conv in (True, False):
        for name, R in (("T", T), ("T'", Tp)):
            rules_by_last = defaultdict(list)
            for i, (l, r) in enumerate(R):
                last = max(order.index(ch) for ch in l + r)
                rules_by_last[last].append(i)
            sols = []

            def rec(pos, I):
                if pos == len(order):
                    sols.append(dict(I)); return
                for f in funcs:
                    I[order[pos]] = f
                    ok = True
                    for i in rules_by_last[pos]:
                        l, r = R[i]
                        if any(ev(l, I, x, conv) < ev(r, I, x, conv) for x in X):
                            ok = False; break
                    if ok: rec(pos + 1, I)
                del I[order[pos]]
            rec(0, {})
            strict = []
            for I in sols:
                for i, (l, r) in enumerate(R):
                    if all(ev(l, I, x, conv) > ev(r, I, x, conv) for x in X):
                        strict.append((i, I))
            # among weakly compatible interpretations of T, how many violate bd->fd ?
            viol = 0
            if name == "T":
                for I in sols:
                    if any(ev("bd", I, x, conv) < ev("fd", I, x, conv) for x in X):
                        viol += 1
            sm = sum(1 for I in sols if all(I[s][0] >= 1 and I[s][1] >= 0 for s in "abcdefg"))
            print(f"conv={'left-to-right' if conv else 'right-to-left'} {name}: "
                  f"{len(sols)} weakly compatible (of {len(funcs)}^7), {sm} strictly monotone; "
                  f"rules strictly oriented by some: {sorted({i for i, _ in strict})}"
                  + (f"; violating bd->fd: {viol}" if name == "T" else ""))
            if name == "T" and viol:
                ex = [I for I in sols if any(ev('bd', I, x, conv) < ev('fd', I, x, conv) for x in X)][0]
                print("   example violating bd->fd:", ex)


# ---------------- Part C: SAT via YAH encoder ----------------
def partC():
    print("=== Part C: SAT search with YAH encoder + pysat ===")
    sys.path.insert(0, r"C:/Users/gengy/AppData/Local/Temp/claude/s/648587965014/scratchpad/yah/repo/prover")
    import types, tempfile, os
    import rules as yr
    from main import encode
    from pysat.solvers import Cadical153
    tmp = tempfile.mkdtemp()
    systems = {}
    for name, R in (("T", T), ("Tp", Tp)):
        p = os.path.join(tmp, name + ".srs")
        open(p, "w").write("\n".join(f"{l} -> {r}" for l, r in R) + "\n")
        systems[name] = p
    configs = []
    for name in ("T", "Tp"):
        for rev in (False, True):
            for d, rw in ((1, 8), (2, 5), (3, 4)):
                configs.append((name, rev, False, "natural", d, rw, 0))
    for d, rw, nw in ((1, 6, 2), (2, 4, 2), (3, 3, 1)):
        for rev in (False, True):
            configs.append(("T", rev, True, "arctic", d, rw, nw))
    for (name, rev, dp, kind, d, rw, nw) in configs:
        system = yr.parserules(systems[name], False)
        if rev: system.reverserules()
        if dp: system = yr.dp(system)
        args = types.SimpleNamespace(interpretation=kind, dimension=d, resultwidth=rw - 1, negwidth=nw,
                                     removeany=True, inputwidth=None, marktop=None, markbot=None)
        t0 = time.time()
        E = encode(system, args)
        with Cadical153(bootstrap_with=E.clauses) as S:
            res = S.solve()
        print(f"{name:3s} rev={rev!s:5s} dp={dp!s:5s} {kind:7s} dim={d} values<{rw} neg={nw}: "
              f"{'SAT' if res else 'UNSAT'}  ({len(E.variables)} vars, {time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    parts = sys.argv[1:] or ["A", "B", "C"]
    if "A" in parts: partA()
    if "B" in parts: partB()
    if "C" in parts: partC()
