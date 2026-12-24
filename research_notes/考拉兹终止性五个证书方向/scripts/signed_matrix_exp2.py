"""Follow-up: (1) which DPs the 1D arctic-below-zero solution removes; iterate removal to a fixpoint
(2) for each rule rho, does T' \\ {rho} still loop (from 3x-1 cycle strings)?"""
import sys, types, tempfile, os, warnings
warnings.filterwarnings("ignore")
sys.path.insert(0, r"C:/Users/gengy/AppData/Local/Temp/claude/s/648587965014/scratchpad/yah/repo/prover")
from signed_matrix_exp import T, Tp, binstr, succ, tarjan
from collections import defaultdict
import rules as yr
from main import encode
from arctic import ArcticDecoder
from pysat.solvers import Cadical153

p = os.path.join(tempfile.mkdtemp(), "T.srs")
open(p, "w").write("\n".join(f"{l} -> {r}" for l, r in T) + "\n")
for rev in (False, True):
    system = yr.dp(yr.parserules(p, False) if not rev else (lambda s: (s.reverserules(), s)[1])(yr.parserules(p, False)))
    print(f"--- rev={rev}: DP system ---")
    print(system)
    for d, rw, nw in ((1, 6, 2), (2, 6, 2)):
        system = yr.dp(yr.parserules(p, False) if not rev else (lambda s: (s.reverserules(), s)[1])(yr.parserules(p, False)))
        while any(r.strict for r in system.rules):
            args = types.SimpleNamespace(interpretation="arctic", dimension=d, resultwidth=rw - 1, negwidth=nw,
                                         removeany=True, inputwidth=None, marktop=None, markbot=None)
            E = encode(system, args)
            S = Cadical153(bootstrap_with=E.clauses)
            if not S.solve():
                print(f"  arctic dim{d}: UNSAT; remaining strict:", [str(r) for r in system.rules if r.strict]); break
            m = S.get_model(); model = [None] + [False] * len(E.variables)
            for l in m:
                if abs(l) <= len(E.variables): model[abs(l)] = l > 0
            D = ArcticDecoder(E.full, system.symbols, E.variables, d, rw - 1, nw, True, True)
            interp = D.parseinterp(model)
            rem = D.check(system, interp)
            print(f"  arctic dim{d}: removes", [str(r) for r in rem])
            for r in rem: system.rules.remove(r)
            system.symbols = set((x,) for xs in ((r.left + r.right) for r in system.rules) for x in xs)

print("--- T' minus one rule: still looping? ---")
starts = [5, 7, 10, 17, 25, 37, 55, 41, 61, 91, 68, 34]
for k in range(len(Tp)):
    R = [r if i != k else ("#", "#") for i, r in enumerate(Tp)]
    seen, fr, edges = set(), [binstr(n) for n in starts], defaultdict(list)
    while fr:
        s = fr.pop()
        if s in seen: continue
        seen.add(s)
        for t, i in succ(s, R):
            edges[s].append((t, i)); fr.append(t)
    comp = tarjan(list(seen), edges)
    loops = any(comp[v] == comp[w] for v in seen for w, _ in edges[v])
    print(f"  T' \\ {{{Tp[k][0]}->{Tp[k][1]}}}: {'LOOPS' if loops else 'no loop from these starts'}")
