"""Subproblem analysis for the generalized benchmarks (uses gen_benchmarks.py).

1. Start-residue subproblems: for each class r mod 2^k (k=2,3,4), does some start n = r mod 2^k
   (n <= NMAX) have a non-terminating orbit (enters a cycle not containing 1)?  Rigorous "false"
   witnesses = smallest such n.  For maps with divergent-looking orbits (5x+1) we report separately
   the starts that exceed a value cap (heuristically divergent, NOT a proof).
2. Cycle-minimum classes: residues mod 2^k of minima of cycles not containing 1.
3. Single-rule deletions: bounded loop search (strings c w d, |w| <= Lmax). A cycle found is a
   rigorous non-termination witness of that subsystem; none found is only evidence of termination.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_benchmarks import make_srs, T, find_cycles, bounded_loop_search, enc

NMAX = 20000
VCAP = 10**30


def orbit_fate(n, m, d, cyc_elems):
    x, S = n, set()
    for _ in range(100000):
        if x == 1:
            return "ONE"
        if x in cyc_elems:
            return "CYC"
        if x > VCAP:
            return "BIG"
        if x in S:
            return "CYC?"  # new cycle (should not happen if cyc_elems complete)
        S.add(x)
        x = T(x, m, d)
    return "LONG"


def main():
    benches = [("3x+1", 3, 1, 7), ("3x-1", 3, -1, 7), ("3x+5", 3, 5, 6), ("5x+1", 5, 1, 6)]
    for name, m, d, Lmax in benches:
        print("=" * 70)
        print(name)
        cyc = find_cycles(m, d, 20000 if m == 3 else 5000)
        cyc = {mn: c for mn, c in cyc.items() if 1 not in c}
        elems = {x for c in cyc.values() for x in c}
        fate = {n: orbit_fate(n, m, d, elems) for n in range(1, NMAX + 1)}
        tot = {}
        for f in fate.values():
            tot[f] = tot.get(f, 0) + 1
        print(f" fates of n<={NMAX}: {tot}")
        for K in (4, 8, 16):
            row = []
            for r in range(K):
                cl = [n for n in range(1, NMAX + 1) if n % K == r]
                cy = [n for n in cl if fate[n] == "CYC"]
                bg = [n for n in cl if fate[n] == "BIG"]
                row.append(f"{r}:{'F' if cy else ('?' if bg else 'T')}"
                           f"(cyc {len(cy)/len(cl):.2f}, min {cy[0] if cy else '-'}"
                           + (f", big {len(bg)/len(cl):.2f}" if bg else "") + ")")
            print(f" start classes mod {K}: " + "; ".join(row))
        for K in (4, 8, 16, 32):
            mins = sorted({mn % K for mn in cyc})
            print(f" cycle minima mod {K}: {mins}  (minima {sorted(cyc)})")
        S = make_srs(m, d)
        letters = sorted({ch for l, r in S["rules"] for ch in l + r} - {"c", "d"})
        print(f" rule-deletion bounded loop search, |w|<={Lmax}, letters {letters}")
        full = bounded_loop_search(S["rules"], letters, Lmax)
        print(f"   full system: {'LOOP ' + ' -> '.join(full) if full else 'no loop found'}")
        for i, (l, r) in enumerate(S["rules"]):
            sub = S["rules"][:i] + S["rules"][i + 1:]
            lp = bounded_loop_search(sub, letters, Lmax)
            print(f"   minus {l}->{r}: {'LOOP ' + ' -> '.join(lp) if lp else 'no loop found'}")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
