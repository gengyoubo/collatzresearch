"""YAH-style 'avoid residue class' subproblems on the generalized benchmarks.

YAH (Yolcu-Aaronson-Heule, Sec. 4.5) ask, for the unaccelerated map C(n)= n/2 | 3n+1:
  "Do all nonconvergent C-trajectories contain some n = k (mod 8)?"
They prove it for k in {2,3,4,6} and leave k in {1,5,7} (and {5,7}) open ($500 conjectures).
For a benchmark map f, the analogous statement Avoid_f(k) is FALSE if some cycle (not through 1)
avoids class k; a sound method proving Avoid_C(k) must therefore break on f whenever this happens.

We also run YAH's transition-graph argument (Prop. 4.7) as a 'certificate method':
  contraction(k): every simple cycle of the mod-M class-transition graph avoiding k has
                  multiplier m^a / 2^L < 1.
It is only half a proof: contraction gives boundedness of k-avoiding trajectories; one still needs
'no k-avoiding cycle' (the finite base check).  The table shows where the discriminating power sits.
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_benchmarks import find_cycles


def C(x, m, d):
    return x // 2 if x % 2 == 0 else m * x + d


def Tm(x, m, d):
    return x // 2 if x % 2 == 0 else (m * x + d) // 2


def cycles_of(f, m, d, nmax, neg=False):
    out = {}
    rng = range(-nmax, 0) if neg else range(1, nmax + 1)
    for n in rng:
        x, seen, S = n, [], set()
        for _ in range(5000):
            if x in S or abs(x) > 10**15:
                break
            S.add(x); seen.append(x); x = f(x, m, d)
        if x in S:
            c = seen[seen.index(x):]
            key = min(c, key=abs)
            i = c.index(key)
            out[key] = c[i:] + c[:i]
    return out


def transition_graph(f, m, d, M):
    E = {u: set() for u in range(M)}
    lab = {}
    for n in range(M, M + 4 * M * 4):  # enough representatives (period 2M for the halving case)
        u, v = n % M, f(n, m, d) % M
        E[u].add(v)
        lab[(u, v)] = "odd" if n % 2 else "even"
    return E, lab


def simple_cycles(E, nodes):
    nodes = sorted(nodes)
    res = []
    for s in nodes:
        stack = [(s, [s])]
        while stack:
            v, path = stack.pop()
            for w in E[v]:
                if w not in nodes:
                    continue
                if w == s:
                    res.append(path[:])
                elif w > s and w not in path:
                    stack.append((w, path + [w]))
    return res


def contraction(f, m, d, M, k, halving_on_odd):
    E, lab = transition_graph(f, m, d, M)
    nodes = [u for u in range(M) if u != k]
    bad = []
    for cyc in simple_cycles(E, nodes):
        a = sum(1 for u in cyc if u % 2 == 1)
        L = sum(1 for u in cyc if u % 2 == 0) + (a if halving_on_odd else 0)
        if m ** a >= 2 ** L:
            bad.append(cyc)
    return bad


def main():
    benches = [("3x+1", 3, 1, False), ("3x-1", 3, -1, False), ("3x+1 on Z<0", 3, 1, True),
               ("3x+5", 3, 5, False), ("3x+7", 3, 7, False), ("5x+1", 5, 1, False), ("7x+1", 7, 1, False)]
    for form, f, halv in (("C-form n->mn+d", C, False), ("T-form n->(mn+d)/2", Tm, True)):
        print("#" * 72)
        print(form)
        for name, m, d, neg in benches:
            cyc = cycles_of(f, m, d, 20000 if m == 3 else 3000, neg)
            cyc = {k: c for k, c in cyc.items() if 1 not in c}
            print("=" * 60)
            print(f"{name}: cycles (key=min |x|): {sorted(cyc)}")
            for M in (8, 16):
                print(f"  mod {M}:")
                for k in range(M):
                    avoiders = [mn for mn, c in cyc.items() if all(x % M != k for x in c)]
                    bad = contraction(f, m, d, M, k, halv)
                    verdict = ("FALSE (cycle avoids k)" if avoiders else "no avoiding cycle found")
                    print(f"    k={k:2d}: Avoid(k) {verdict:24s} avoiders={avoiders[:6]}"
                          f"  contraction={'PASS' if not bad else 'fail (%d expanding simple cycles, e.g. %s)' % (len(bad), bad[0])}")
            sys.stdout.flush()


if __name__ == "__main__":
    main()
