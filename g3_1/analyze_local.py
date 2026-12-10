"""G3.1 数值（二）的分析：读 local_dp.csv（local_dp 的输出）。

对每个素数幂 q ∥ D：期望 E_q = C/q，偏差 z = (N − C/q) / sqrt(C/q·(1 − 1/q))
（z 是「把 c(w) mod q 当成独立均匀随机」时的标准化偏差，随机模型下 z ~ N(0, 1)）。
对小因子之积 M：比较 N_M 与 C/M（局部密度之积）以及 ∏N_q / C^{k−1}（各素位独立）。
对 q = D 的行：N_D 就是 (S, R) 处 D ∣ c 的串的真实个数。

用法：python analyze_local.py   （在 g3_1 目录下运行）
输出：local_summary.txt
"""
import csv
import math
from collections import defaultdict

rows = list(csv.DictReader(open("local_dp.csv", encoding="utf-8")))
out = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out.append(s)


P = [r for r in rows if r["kind"] == "P"]
M = [r for r in rows if r["kind"] == "M"]
say(f"(S, R) 组数：{len({(r['S'], r['R']) for r in rows})}；素数幂行 {len(P)}；乘积行 {len(M)}")

zs = []
rel = []
recs = []
for r in P:
    N, C, q = int(r["N"]), int(r["C"]), int(r["q"])
    e = C / q
    sd = math.sqrt(e * (1 - 1 / q))
    z = (N - e) / sd
    zs.append(z)
    rel.append((N - e) / e)
    recs.append((abs(z), z, (N - e) / e, r))

n = len(zs)
mz = sum(zs) / n
vz = sum((z - mz) ** 2 for z in zs) / n
say(f"素数幂：z 的均值 {mz:.3f}，方差 {vz:.3f}（随机模型：0, 1），max|z| = {max(abs(z) for z in zs):.2f}")
for th in (1, 2, 3, 5, 10):
    say(f"  |z| > {th}：{sum(abs(z) > th for z in zs)} / {n}（正态预期 {n * math.erfc(th / math.sqrt(2)):.1f}）")
say("|z| 最大的 15 行（S, R, p, a, q, N, C/q, 相对偏差, z, ord_p 2, ord_p 3）：")
for az, z, rr, r in sorted(recs, key=lambda x: -x[0])[:15]:
    C, q = int(r["C"]), int(r["q"])
    say(f"  S={r['S']} R={r['R']} p={r['p']}^{r['a']} N={r['N']} C/q={C / q:.1f} rel={rr:+.4f} z={z:+.2f}"
        f" ord2={r['ord2']} ord3={r['ord3']}")

# 按 C/q 的大小分组：期望值大时随机模型的 z 应该仍是 O(1)
say("按期望 C/q 分组的 z 方差：")
bins = defaultdict(list)
for az, z, rr, r in recs:
    e = int(r["C"]) / int(r["q"])
    b = int(math.floor(math.log10(max(e, 1e-9))))
    bins[b].append(z)
for b in sorted(bins):
    v = bins[b]
    say(f"  C/q ∈ [1e{b}, 1e{b + 1})：{len(v)} 行，z 方差 {sum(z * z for z in v) / len(v):.3f}，"
        f"max|z| {max(abs(z) for z in v):.2f}")

# 按 ord_p(2) 分组：阶小的素数是否偏离更大
say("按 ord_p(2) 分组的 z 方差（p^1 行）：")
ob = defaultdict(list)
for az, z, rr, r in recs:
    if r["a"] == "1":
        o = int(r["ord2"])
        ob["≤ 20" if o <= 20 else "21–100" if o <= 100 else "101–1000" if o <= 1000 else "> 1000"].append(z)
for k in ("≤ 20", "21–100", "101–1000", "> 1000"):
    if ob[k]:
        say(f"  ord2 {k}：{len(ob[k])} 行，z 方差 {sum(z * z for z in ob[k]) / len(ob[k]):.3f}")

# 独立性：N_M 与 ∏ N_q / C^{k−1}
say("乘积 M（各素位独立性）：")
byp = defaultdict(list)
for r in P:
    byp[(r["S"], r["R"])].append(r)
indep = []
for r in M:
    key = (r["S"], r["R"])
    C, q, N = int(r["C"]), int(r["q"]), int(r["N"])
    ps = byp[key]
    pred = C
    for x in ps:
        pred *= int(x["N"]) / C
    e = C / q
    sd = math.sqrt(max(e, 1e-300))
    indep.append(((N - pred) / math.sqrt(max(pred, 1e-300)), N, pred, e, r))
if indep:
    vz = sum(x[0] ** 2 for x in indep) / len(indep)
    say(f"  {len(indep)} 行；(N_M − ∏N_q/C^(k−1))/sqrt(·) 的方差 {vz:.3f}")
    for zz, N, pred, e, r in sorted(indep, key=lambda x: -abs(x[0]))[:8]:
        say(f"  S={r['S']} R={r['R']} M={r['q']} N_M={N} 独立预测={pred:.1f} C/M={e:.1f} z={zz:+.2f}"
            f" full={r['full']}")

# q = D：真实解数
full = [r for r in rows if r["full"] == "1"]
say(f"q = D 的行（真实 D ∣ c 的串数）：{len(full)} 行")
for r in full:
    C, q, N = int(r["C"]), int(r["q"]), int(r["N"])
    say(f"  S={r['S']} R={r['R']} D={q} N_D={N} 主项 C/D={C / q:.3g}")

with open("local_summary.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
