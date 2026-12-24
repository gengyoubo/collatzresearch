"""Generalized Collatz benchmarks as YAH-style mixed-radix string rewriting systems.

Map  T_{m,d}(x) = x/2 (x even), (m x + d)/2 (x odd), m odd >= 3, d odd.
String  c u_1 ... u_n d  has value  v = 1, then v <- 2v+bit for binary letters,
v <- m v + digit for base-m letters.  c = leading 1, d = right end marker.

Binary letters: a=0, b=1.  Base-m digits 0..M (M >= m-1, M >= k=(m+d)/2).
Rules
  a d -> d                               (x even: halve)
  b d -> [k] d                           (x=2y+1: (m x+d)/2 = m y + k)
  a [t] -> [t//2] bit(t%2)               (m(2x)+t = 2(m x + t//2) + t%2)
  b [t] -> [(m+t)//2] bit((m+t)%2)       (m(2x+1)+t = 2(m x + (m+t)//2) + (m+t)%2)
  c [t] -> c bin(m+t)                    (leading 1 followed by digit t has value m+t)
For (m,d)=(3,1), M=2 and digits e,f,g this is exactly the YAH system.

Usage:  python gen_benchmarks.py      (writes .srs files, runs all checks, prints report)
"""
import os, sys, itertools
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
TERN_NAMES = "efghijklmnopqrstuvwxyz"  # digit letters (skip a,b,c,d)


def make_srs(m, d):
    k = (m + d) // 2
    assert (m + d) % 2 == 0 and k >= 0, "need d odd and d >= -m"
    M = max(m - 1, k)
    dig = {t: TERN_NAMES[t] for t in range(M + 1)}
    bit = {0: "a", 1: "b"}
    rules = [("ad", "d"), ("bd", dig[k] + "d")]
    for t in range(M + 1):
        rules.append(("a" + dig[t], dig[t // 2] + bit[t % 2]))
    for t in range(M + 1):
        q, r = divmod(m + t, 2)
        assert q <= M
        rules.append(("b" + dig[t], dig[q] + bit[r]))
    for t in range(M + 1):
        rules.append(("c" + dig[t], "c" + bin(m + t)[3:].replace("0", "a").replace("1", "b")))
    return dict(m=m, d=d, k=k, M=M, dig=dig, rules=rules)


def value(s, sys_):
    m = sys_["m"]
    inv = {v: t for t, v in sys_["dig"].items()}
    assert s[0] == "c" and s[-1] == "d"
    v = 1
    for ch in s[1:-1]:
        if ch == "a":
            v = 2 * v
        elif ch == "b":
            v = 2 * v + 1
        else:
            v = m * v + inv[ch]
    return v


def enc(n):
    assert n >= 1
    return "c" + bin(n)[3:].replace("0", "a").replace("1", "b") + "d"


def T(x, m, d):
    return x // 2 if x % 2 == 0 else (m * x + d) // 2


def step_leftmost(s, rules):
    """apply the redex with the smallest position (ties: first rule). returns (s', rule index) or None"""
    best = None
    for i, (l, r) in enumerate(rules):
        p = s.find(l)
        if p >= 0 and (best is None or p < best[0]):
            best = (p, i)
    if best is None:
        return None
    p, i = best
    l, r = rules[i]
    return s[:p] + r + s[p + len(l):], i


def check_soundness(sys_):
    """every rule either preserves the value of the string, or applies T exactly once."""
    m, d = sys_["m"], sys_["d"]
    ok = True
    for (l, r) in sys_["rules"]:
        for n in range(1, 64):
            for ctx in [enc(n)[:-1]]:
                if l.startswith("c"):
                    s1, s2 = l + "d", r + "d"
                    s1, s2 = s1, s2
                elif l.endswith("d"):
                    s1, s2 = ctx + l, ctx + r
                else:
                    s1, s2 = ctx + l + "d", ctx + r + "d"
                v1, v2 = value(s1, sys_), value(s2, sys_)
                if not (v1 == v2 or v2 == T(v1, m, d)):
                    ok = False
                    print("UNSOUND", l, r, s1, v1, v2)
    return ok


def simulate(n, sys_, cap=200000):
    """leftmost strategy from enc(n). returns (status, value sequence of T-steps, strings)."""
    s = enc(n)
    seen = {s: 0}
    trace = [s]
    vals = [n]
    for step in range(cap):
        nx = step_leftmost(s, sys_["rules"])
        if nx is None:
            return "NF", vals, trace, None
        s, i = nx
        v = value(s, sys_)
        if v != vals[-1]:
            vals.append(v)
        trace.append(s)
        if s in seen:
            return "LOOP", vals, trace, seen[s]
        seen[s] = len(trace) - 1
    return "CAP", vals, trace, None


def direct(n, m, d, cap):
    vals = [n]
    seen = {n}
    x = n
    while len(vals) < cap:
        if x == 1:
            return "ONE", vals
        x = T(x, m, d)
        vals.append(x)
        if x in seen:
            return "CYCLE", vals
        seen.add(x)
    return "CAP", vals


def find_cycles(m, d, nmax, vcap=10**12, stepcap=10000):
    cycles = {}
    for n in range(1, nmax + 1):
        x, seen = n, []
        S = set()
        for _ in range(stepcap):
            if x in S or x > vcap:
                break
            S.add(x)
            seen.append(x)
            x = T(x, m, d)
        if x in S:
            i = seen.index(x)
            cyc = seen[i:]
            mn = min(cyc)
            cycles[mn] = cyc[cyc.index(mn):] + cyc[:cyc.index(mn)]
    return cycles


def write_srs(sys_, name):
    path = os.path.join(HERE, name + ".srs")
    with open(path, "w", newline="\n") as f:
        f.write("(VAR)\n(RULES\n")
        for l, r in sys_["rules"]:
            f.write("  " + " ".join(l) + " -> " + " ".join(r) + "\n")
        f.write(")\n")
    return path


def loop_witness(sys_, n):
    st, vals, trace, j = simulate(n, sys_)
    assert st == "LOOP"
    loop = trace[j:]  # loop[0] == loop[-1]
    used = Counter()
    for u, v in zip(loop, loop[1:]):
        # identify rule used (verify one-step rewriting)
        found = None
        for i, (l, r) in enumerate(sys_["rules"]):
            p = 0
            while True:
                p = u.find(l, p)
                if p < 0:
                    break
                if u[:p] + r + u[p + len(l):] == v:
                    found = i
                    break
                p += 1
            if found is not None:
                break
        assert found is not None, (u, v)
        used[found] += 1
    return loop, used


def bounded_loop_search(rules, letters, maxlen):
    """search for a cycle in the rewrite graph restricted to strings c w d, |w| <= maxlen.
    any cycle found is a genuine looping derivation."""
    nodes = []
    for L in range(maxlen + 1):
        for w in itertools.product(letters, repeat=L):
            nodes.append("c" + "".join(w) + "d")
    idx = {s: i for i, s in enumerate(nodes)}
    succ = [[] for _ in nodes]
    for i, s in enumerate(nodes):
        for (l, r) in rules:
            p = s.find(l)
            while p >= 0:
                t = s[:p] + r + s[p + len(l):]
                if t in idx:
                    succ[i].append(idx[t])
                p = s.find(l, p + 1)
    # iterative DFS cycle detection
    color = [0] * len(nodes)
    for root in range(len(nodes)):
        if color[root]:
            continue
        stack = [(root, 0)]
        color[root] = 1
        path = [root]
        while stack:
            v, k = stack[-1]
            if k < len(succ[v]):
                stack[-1] = (v, k + 1)
                w = succ[v][k]
                if color[w] == 1:
                    cyc = path[path.index(w):] + [w]
                    return [nodes[x] for x in cyc]
                if color[w] == 0:
                    color[w] = 1
                    stack.append((w, 0))
                    path.append(w)
            else:
                color[v] = 2
                stack.pop()
                path.pop()
    return None


def main():
    benches = [("collatz_3x+1", 3, 1), ("collatz_3x-1", 3, -1), ("collatz_3x+5", 3, 5),
               ("collatz_5x+1", 5, 1), ("collatz_7x+1", 7, 1), ("collatz_3x+7", 3, 7)]
    out = []
    P = lambda *a: out.append(" ".join(str(x) for x in a))
    for name, m, d in benches:
        S = make_srs(m, d)
        path = write_srs(S, name)
        P("=" * 70)
        P(f"{name}: T(x)=(%dx%+d)/2 on odd x; digits base %d: 0..%d; %d rules; file %s"
          % (m, d, m, S["M"], len(S["rules"]), os.path.basename(path)))
        for l, r in S["rules"]:
            P("   ", l, "->", r)
        P("soundness:", check_soundness(S))
        # simulation vs direct iteration for n <= 200
        mism = 0
        stats = Counter()
        for n in range(1, 201):
            st, vals, trace, j = simulate(n, S, cap=20000)
            if st == "NF":
                ds, dv = direct(n, m, d, cap=10**6)
                good = (ds == "ONE" and dv == vals)
            elif st == "LOOP":
                ds, dv = direct(n, m, d, cap=10**6)
                # SRS value sequence must be a prefix-consistent T-orbit that revisits a value
                good = ds == "CYCLE" and all(T(vals[i], m, d) == vals[i + 1] for i in range(len(vals) - 1))
            else:
                good = all(T(vals[i], m, d) == vals[i + 1] for i in range(len(vals) - 1))
            stats[st] += 1
            if not good:
                mism += 1
                P("  MISMATCH n=", n, st)
        P("simulation n<=200:", dict(stats), "mismatches:", mism)
        # cycles
        cyc = find_cycles(m, d, 20000 if m == 3 else 5000)
        P("cycles (min elements, start<=%d):" % (20000 if m == 3 else 5000))
        for mn in sorted(cyc):
            c = cyc[mn]
            odd = [x for x in c if x % 2]
            L, a = len(c), len(odd)
            D = 2 ** L - m ** a
            P(f"   min={mn} prim={__import__('math').gcd(mn,abs(d))==1} len L={L} odd a={a} D=2^L-{m}^a={D} cycle={c if len(c) <= 20 else c[:20] + ['...']}")
        # residues
        for K in (4, 8, 16):
            res = sorted({x % K for mn in cyc for x in cyc[mn] if mn != 1})
            P(f"   residues mod {K} hit by cycle elements: {res}  (missing: {sorted(set(range(K)) - set(res))})")
        # loop witness for the cycle with smallest min > 1 that is visible (min>1)
        cands = [mn for mn in sorted(cyc) if mn > 1]
        if cands:
            for mn in cands[:2]:
                loop, used = loop_witness(S, mn)
                P(f"   LOOP WITNESS from enc({mn})={enc(mn)}: length {len(loop)-1}, rules used "
                  f"{sorted(used)} of {len(S['rules'])}")
                if len(loop) <= 40:
                    P("     " + " -> ".join(loop))
                else:
                    P("     " + " -> ".join(loop[:12]) + " -> ... -> " + loop[-1])
        # divergent-looking orbits
        if m >= 5:
            for n in (7, 9, 11):
                ds, dv = direct(n, m, d, cap=3000)
                P(f"   n={n}: {ds} after {len(dv)} steps, log2(max)={max(dv).bit_length()}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
