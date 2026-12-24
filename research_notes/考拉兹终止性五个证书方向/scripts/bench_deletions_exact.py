"""Exact loop test of single-rule-deleted subsystems against each KNOWN cycle.

For a cycle Z of the map, the set of strings reachable (under ALL strategies) from the binary
encodings of the elements of Z is finite (values stay in Z; each value has finitely many
mixed-radix spellings).  We build that finite graph for the subsystem R \\ {rule} and decide
whether it contains a cycle.  Result 'loops' is a rigorous non-termination witness.
'no loop via Z' is exact for loops that start from the binary spelling of a cycle element
(any loop of R\\{rule} projects to a T-cycle; a loop could in principle live only on
non-binary spellings or on an unknown cycle, so this is not a termination proof).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_benchmarks import make_srs, enc, find_cycles

sys.setrecursionlimit(100000)


def reach(starts, rules, limit=2_000_000):
    seen = set(starts)
    stack = list(starts)
    succ = {}
    while stack:
        s = stack.pop()
        out = []
        for (l, r) in rules:
            p = s.find(l)
            while p >= 0:
                t = s[:p] + r + s[p + len(l):]
                out.append(t)
                if t not in seen:
                    seen.add(t)
                    stack.append(t)
                    if len(seen) > limit:
                        raise RuntimeError("too big")
                p = s.find(l, p + 1)
        succ[s] = out
    return succ


def has_cycle(succ):
    color = {}
    for root in succ:
        if root in color:
            continue
        color[root] = 1
        st = [(root, iter(succ[root]))]
        while st:
            v, it = st[-1]
            w = next(it, None)
            if w is None:
                color[v] = 2
                st.pop()
            elif color.get(w) == 1:
                return True
            elif w not in color:
                color[w] = 1
                st.append((w, iter(succ[w])))
    return False


def main():
    for name, m, d in [("3x-1", 3, -1), ("3x+5", 3, 5), ("3x+7", 3, 7), ("5x+1", 5, 1)]:
        S = make_srs(m, d)
        cyc = find_cycles(m, d, 20000 if m == 3 else 5000)
        cyc = {mn: c for mn, c in cyc.items() if 1 not in c}
        print("=" * 60)
        print(name, "cycles", sorted(cyc))
        rows = []
        for i, (l, r) in enumerate([("-", "-")] + S["rules"]):
            sub = S["rules"] if i == 0 else S["rules"][:i - 1] + S["rules"][i:]
            res = []
            for mn, c in sorted(cyc.items()):
                succ = reach([enc(x) for x in c], sub)
                res.append(f"{mn}:{'LOOP' if has_cycle(succ) else 'none'}({len(succ)})")
            print(f"  {'full system' if i == 0 else 'minus ' + l + '->' + r:16s} " + "  ".join(res))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
