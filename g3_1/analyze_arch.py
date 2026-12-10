"""G3.1 数值（三）的分析：读 arch_density.csv（arch_density 的输出）。

ρ∞(S, R) = 有理循环所有元素 ≥ 3 的串的比例（穷举 E 或抽样 S）。
修正主项 M∞ = M·ρ∞，M = C(S, R)/D。抽样到 0 次时，用 3/n 作为 ρ∞ 的 95% 上界。

用法：python analyze_arch.py   （在 g3_1 目录下运行）
输出：arch_summary.txt、arch_by_pair.csv
"""
import csv
import math
from collections import defaultdict

import mpmath as mp

mp.mp.dps = 40
L23 = mp.log(3, 2)
LN2 = math.log(2)


def log2_comb(S, R):
    return (math.lgamma(S + 1) - math.lgamma(R + 1) - math.lgamma(S - R + 1)) / LN2


def delta_log2D(S, R):
    d = S - R * L23
    return float(d), float(S + mp.log(1 - mp.power(2, -d), 2))


out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


rows = []
for r in csv.DictReader(open("arch_density.csv", encoding="utf-8")):
    S, R, n, ok = int(r["S"]), int(r["R"]), int(r["n"]), int(r["ok"])
    d, lD = delta_log2D(S, R)
    lM = log2_comb(S, R) - lD
    rho = ok / n
    rho_hi = rho if ok > 0 else 3 / n
    lMr = lM + math.log2(rho) if ok > 0 else -math.inf
    lMr_hi = lM + math.log2(rho_hi)
    # 有理循环元素的典型大小 X ≈ R/(3Λ)，Λ = δ·ln2（由 ∏(1 + 1/(3xᵢ)) = 2^S/3^R）
    X = R / (3 * d * LN2)
    rows.append(dict(S=S, R=R, method=r["method"], n=n, ok=ok, delta=d, log2M=lM, rho=rho,
                     log2Mrho=lMr, log2Mrho_hi=lMr_hi, X=X))

with open("arch_by_pair.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
    w.writeheader()
    w.writerows(rows)

say(f"(S, R) 组数：{len(rows)}；穷举 {sum(r['method'] == 'E' for r in rows)}，抽样 {sum(r['method'] == 'S' for r in rows)}")
say(f"ρ∞ = 1 的组数 {sum(r['rho'] == 1 for r in rows)}；ρ∞ = 0（抽样/穷举未见）的组数 {sum(r['ok'] == 0 for r in rows)}")

say("M ≥ 1 的组：修正前后")
for r in rows:
    if r["log2M"] >= 0:
        say(f"  (S, R) = ({r['S']}, {r['R']})  δ = {r['delta']:.4f}  M = {2 ** r['log2M']:.3f}  ρ∞ = {r['rho']:.4f}"
            f"  M·ρ∞ = {2 ** r['log2Mrho'] if r['ok'] else 0:.3f}")

say("修正后 M·ρ∞ 最大的 15 组（只看抽样到 ok > 0 的）：")
for r in sorted([r for r in rows if r["ok"] > 0], key=lambda r: -r["log2Mrho"])[:15]:
    say(f"  ({r['S']}, {r['R']})  δ={r['delta']:.4f}  log2 M={r['log2M']:.2f}  ρ∞={r['rho']:.4g}"
        f"  log2(M·ρ∞)={r['log2Mrho']:.2f}  X≈{r['X']:.1f}")

for a, b in ((5, 50), (50, 100), (100, 200), (200, 300)):
    sel = [r for r in rows if a < r["S"] <= b]
    sM = sum(2 ** r["log2M"] for r in sel)
    sMr = sum(2 ** r["log2Mrho"] for r in sel if r["ok"] > 0)
    sMr_hi = sum(2 ** r["log2Mrho_hi"] for r in sel)
    say(f"S ∈ ({a}, {b}]：Σ M = {sM:.4g}；Σ M·ρ∞ = {sMr:.4g}（ok = 0 的组按 3/n 上界算：{sMr_hi:.4g}）")

# ρ∞ 与 X 的关系：X 越大（δ 越小）ρ∞ 越大
say("按有理循环典型大小 X 分组的 ρ∞（抽样组）：")
bins = defaultdict(list)
for r in rows:
    k = int(math.floor(math.log10(r["X"])))
    bins[k].append(r)
for k in sorted(bins):
    v = bins[k]
    say(f"  X ∈ [1e{k}, 1e{k + 1})：{len(v)} 组，ρ∞ 均值 {sum(x['rho'] for x in v) / len(v):.4f}，"
        f"ρ∞ = 0 的 {sum(x['ok'] == 0 for x in v)} 组，S 范围 {min(x['S'] for x in v)}–{max(x['S'] for x in v)}")

# 每个 S 的 max_R log2 M 与 max_R log2(M·ρ∞) 的斜率
for a, b in ((50, 150), (150, 300)):
    pts, pts2 = [], []
    for S in range(a, b + 1):
        v = [r for r in rows if r["S"] == S]
        if not v:
            continue
        pts.append((S, max(r["log2M"] for r in v)))
        pts2.append((S, max(r["log2Mrho_hi"] for r in v)))

    def slope(p):
        n = len(p)
        mx = sum(x for x, _ in p) / n
        my = sum(y for _, y in p) / n
        return sum((x - mx) * (y - my) for x, y in p) / sum((x - mx) ** 2 for x, _ in p)

    say(f"S ∈ [{a}, {b}]：max_R log2 M 斜率 {slope(pts):.4f}；max_R log2(M·ρ∞上界) 斜率 {slope(pts2):.4f}")

with open("arch_summary.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
