"""Build markdown tables + CSV from simcyc output files.
usage: python -I maketables.py  -> tables.md, all_cycles_c99.csv, all_cycles_a3.csv
"""
import glob, collections
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify import parse

def load(pattern):
    recs = []
    for fn in sorted(glob.glob(pattern)):
        recs += parse(fn)
    return recs

def by_c_table(recs, title):
    d = collections.defaultdict(lambda: collections.defaultdict(list))
    for K, c, a, S, x, g, el in recs:
        d[c][K].append((a, x, g))
    Ks = sorted({r[0] for r in recs})
    lines = [f"### {title}", "", "| c | " + " | ".join(f"K={K}" for K in Ks) + " |",
             "|---|" + "---|" * len(Ks)]
    for c in sorted(d, key=lambda c: (abs(c), -c)):
        row = []
        for K in Ks:
            items = sorted(d[c][K])
            row.append("; ".join(f"{a}:{x}({','.join(map(str, g))})" for a, x, g in items) or "–")
        lines.append(f"| {c} | " + " | ".join(row) + " |")
    return "\n".join(lines)

def write_csv(recs, fn):
    with open(fn, "w", encoding="utf-8") as f:
        f.write("K,c,a,S,x_min,gaps,elements,D,m=D/c\n")
        for K, c, a, S, x, g, el in sorted(recs, key=lambda r: (r[0], abs(r[1]), -r[1], r[2], r[4])):
            D = (1 << S) - a ** K
            f.write(f"{K},{c},{a},{S},{x},{' '.join(map(str,g))},{' '.join(map(str,el))},{D},{D//c}\n")

if __name__ == "__main__":
    c99 = [r for r in load("c99_K*.txt")]
    a3 = load("a3_K*.txt")
    write_csv(c99, "all_cycles_c99.csv")
    write_csv(a3, "all_cycles_a3_c1001.csv")
    # c=+-1 rows only for K<=6 small table is in c99 anyway
    out = [by_c_table([r for r in c99 if r[0] in (2, 3)], "K=2,3 (|c|<=99, a<2^32)"),
           "", by_c_table([r for r in c99 if r[0] >= 4], "K=4 (a<2^24), K=5 (a<2^20), K=6 (a<2^16), |c|<=99")]
    # a=3 : which c per K
    d = collections.defaultdict(list)
    for K, c, a, S, x, g, el in a3:
        d[K].append((c, x, S))
    out.append("\n### a=3, |c|<=1001\n\n| K | c>0 (x_min, S) | c<0 (x_min, S) |\n|---|---|---|")
    for K in sorted(d):
        pos = sorted([t for t in d[K] if t[0] > 0]); neg = sorted([t for t in d[K] if t[0] < 0], key=lambda t: (-t[0], t[1]))
        f = lambda L: ", ".join(f"{c}:{x}/{S}" for c, x, S in L)
        out.append(f"| {K} | {f(pos)} | {f(neg)} |")
    open("tables.md", "w", encoding="utf-8").write("\n".join(out) + "\n")
    print(len(c99), len(a3))
