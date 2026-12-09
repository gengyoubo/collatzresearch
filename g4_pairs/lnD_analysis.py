"""lnD 版本的分析：对 g4_pairs.csv 的 1,000,000 组 (R,S)
  D1 = 2^S − 3^R（D2 = −D1），D3 = 3^S − 2^R（D4 = −D3）。

1. lnD1、lnD3（不构造大整数也能精确：lnD1 = S ln2 + ln(1 − 2^{−δ})，δ = S − R log2 3）
2. 线性拟合 lnD ~ R、lnD ~ R + S，残差的均值、方差、偏度、峰度
3. 无理旋转：取最小 S（2^S > 3^R 的最小 S），y_R = log2(1 + D1/3^R)，检查 y_{R+1} = frac(y_R − log2 3)
4. 自治映射 x ↦ (2x−1)/3（x > 1/2）或 (4x+1)/3（x ≤ 1/2），x_1 = 1/3，与 D1(R, S_min)/3^R 精确比较
5. log2 3 的连分数与渐近分数
6. Λ = S ln2 − R ln3 的经验最小值，与 Λ ≥ S^{−14}/4096（NearMechanicalUncond）比较
7. ln rad ≤ lnD − E_{≤10^7}（E 用 esmall 的 p ≤ 10^7 平方因子命中；p > 10^7 的平方因子未知），比值 ln rad / lnD

用法：python lnD_analysis.py   （在 g4_pairs 目录下运行）
输出：lnD_summary.txt、lnD_pairs.csv、lnD_rotation.csv
"""
import csv
import math
from fractions import Fraction

import numpy as np
import mpmath as mp

mp.mp.dps = 50
LN2, LN3 = math.log(2), math.log(3)
LOG2_3 = math.log2(3)
out_lines = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out_lines.append(s)


def stats(x):
    x = np.asarray(x, dtype=float)
    m = x.mean()
    c = x - m
    v = (c ** 2).mean()
    sk = (c ** 3).mean() / v ** 1.5
    ku = (c ** 4).mean() / v ** 2 - 3.0
    return m, x.var(ddof=1), sk, ku


# ---------- 读入 ----------
pairs = np.loadtxt("g4_pairs.csv", delimiter=",", skiprows=1, dtype=np.int64)
R = pairs[:, 0].astype(float)
S = pairs[:, 1].astype(float)
N = len(R)
idx = {(int(r), int(s)): i for i, (r, s) in enumerate(pairs)}


def load_E(fn):
    E = np.zeros(N)
    with open(fn) as f:
        rd = csv.reader(f)
        next(rd)
        for r, s, p, v in rd:
            E[idx[(int(r), int(s))]] += (int(v) - 1) * math.log(int(p))
    return E


E1 = load_E("esmall_hits_all.csv")
E3 = load_E("esmall_D3_hits_all.csv")

# ---------- 1. lnD ----------
delta = S - R * LOG2_3                      # 2^S / 3^R = 2^δ，δ > 0
lnD1 = S * LN2 + np.log(-np.expm1(-delta * LN2))
lnD3 = S * LN3 + np.log1p(-np.exp(R * LN2 - S * LN3))
assert (delta > 0).all()

# 用 mpmath 抽查（含 δ 最小的几组）
check = list(np.argsort(delta)[:5]) + [0, N // 2, N - 1]
err1 = err3 = 0.0
for i in check:
    r, s = int(pairs[i, 0]), int(pairs[i, 1])
    d1 = mp.log(mp.mpf(2) ** s - mp.mpf(3) ** r)
    d3 = mp.log(mp.mpf(3) ** s - mp.mpf(2) ** r)
    err1 = max(err1, abs(float(d1) - lnD1[i]) / float(d1))
    err3 = max(err3, abs(float(d3) - lnD3[i]) / float(d3))
say(f"N = {N} 组，R ∈ [{int(R.min())}, {int(R.max())}]，S ∈ [{int(S.min())}, {int(S.max())}]")
say(f"lnD 与 mpmath 50 位对照（{len(check)} 组，含 δ 最小的 5 组）：最大相对误差 D1 {err1:.1e}，D3 {err3:.1e}")
say(f"lnD1 范围 [{lnD1.min():.4f}, {lnD1.max():.4f}]，lnD3 范围 [{lnD3.min():.4f}, {lnD3.max():.4f}]")

# ---------- 2. 线性拟合与残差 ----------
def fit(y, cols, names, label):
    X = np.column_stack(cols + [np.ones(N)])
    coef, *_ = np.linalg.lstsq(X, y, rcond=None)
    res = y - X @ coef
    r2 = 1 - (res ** 2).sum() / ((y - y.mean()) ** 2).sum()
    m, v, sk, ku = stats(res)
    terms = " + ".join(f"{c:.9f}·{n}" for c, n in zip(coef[:-1], names))
    say(f"  {label} ≈ {terms} + {coef[-1]:.6f}，R² = {r2:.10f}")
    say(f"     残差：均值 {m:.3e}，方差 {v:.6g}，偏度 {sk:.4f}，超额峰度 {ku:.4f}，最小 {res.min():.4f}，最大 {res.max():.4f}")
    return coef, res


say("\n== 2. 线性拟合 ==")
say(f"  参照：ln2 = {LN2:.9f}，ln3 = {LN3:.9f}")
fit(lnD1, [R], ["R"], "lnD1")
fit(lnD1, [R, S], ["R", "S"], "lnD1")
fit(lnD3, [R], ["R"], "lnD3")
fit(lnD3, [R, S], ["R", "S"], "lnD3")
nat1 = lnD1 - S * LN2          # = ln(1 − 2^{−δ}) ≤ 0
nat3 = lnD3 - S * LN3          # = ln(1 − 2^R/3^S)
m, v, sk, ku = stats(nat1)
say(f"  自然残差 lnD1 − S·ln2 = ln(1 − 2^(−δ))：均值 {m:.5f}，方差 {v:.5f}，偏度 {sk:.3f}，超额峰度 {ku:.3f}，最小 {nat1.min():.4f}")
say(f"  自然残差 lnD3 − S·ln3 = ln(1 − 2^R/3^S)：最小 {nat3.min():.3e}（|·| 至多 2^R/3^S，可忽略）")
say(f"  lnD1 − S·ln2 < −1 的组数 {int((nat1 < -1).sum())}，< −3 的组数 {int((nat1 < -3).sum())}（D1 远小于 2^S，只在 δ 很小时）")

# ---------- 3. 无理旋转 ----------
say("\n== 3. 无理旋转 y_R = log2(1 + D1(R,S_min)/3^R) ==")
RMAX = int(R.max())
p3 = 1
ys, smins, xs_exact = [], [], []
for r in range(1, RMAX + 1):
    p3 *= 3
    smin = p3.bit_length()                 # 最小的 S 使 2^S > 3^R
    d1 = (1 << smin) - p3
    smins.append(smin)
    xs_exact.append(Fraction(d1, p3))
    ys.append(mp.log(1 + mp.mpf(d1) / p3, 2))
L23 = mp.log(3, 2)
maxerr = max(abs(ys[i + 1] - mp.frac(ys[i] - L23)) for i in range(RMAX - 1))
say(f"  R = 1..{RMAX}：max |y_(R+1) − frac(y_R − log2 3)| = {mp.nstr(maxerr, 3)}（50 位精度下的舍入误差）")
yf = np.array([float(y) for y in ys])
steps = np.diff(smins)
say(f"  S_min 的增量只取 {sorted(set(steps.tolist()))}；增量 1 的比例 {np.mean(steps == 1):.6f}（理论 2 − log2 3 = {2 - LOG2_3:.6f}）")
hist, _ = np.histogram(yf, bins=10, range=(0, 1))
say(f"  y_R 的 10 格直方图（均匀分布期望各 {RMAX / 10:.1f}）：{hist.tolist()}")
order = np.argsort(yf)[:6]
say("  y_R 最小的 6 个（D1 相对 3^R 最小）：" + "，".join(f"R={i + 1}, S={smins[i]}, y={yf[i]:.3e}" for i in order))

# ---------- 4. 自治映射 ----------
say("\n== 4. 自治映射 x ↦ (2x−1)/3 若 x > 1/2，否则 (4x+1)/3；x_1 = 1/3 ==")
x = Fraction(1, 3)
ok = True
for r in range(1, RMAX + 1):
    if x != xs_exact[r - 1]:
        ok = False
        say(f"  不一致：R = {r}")
        break
    x = (2 * x - 1) / 3 if x > Fraction(1, 2) else (4 * x + 1) / 3
say(f"  精确有理数迭代 R = 1..{RMAX} 与 D1(R,S_min)/3^R 逐项相等：{ok}")
say("  （原因：x > 1/2 时 S_min 加 1，2(x+1)/3 − 1 = (2x−1)/3；否则加 2，4(x+1)/3 − 1 = (4x+1)/3）")
xf = 1 / 3
drift = []
for r in range(1, RMAX + 1):
    drift.append(abs(xf - float(xs_exact[r - 1])))
    xf = (2 * xf - 1) / 3 if xf > 0.5 else (4 * xf + 1) / 3
first_bad = next((i + 1 for i, d in enumerate(drift) if d > 1e-3), None)
say(f"  浮点迭代的误差：R=50 时 {drift[49]:.2e}，R=500 时 {drift[499]:.2e}；误差首次 > 1e-3 在 R = {first_bad}")
say("  前 12 项：" + "，".join(str(xs_exact[i]) if i < 4 else f"{float(xs_exact[i]):.6f}" for i in range(12)))

# ---------- 5. 连分数 ----------
say("\n== 5. log2 3 的连分数 ==")
a, val = [], L23
for _ in range(22):
    q = int(mp.floor(val))
    a.append(q)
    val = 1 / (val - q)
say(f"  log2 3 = [{a[0]}; {', '.join(map(str, a[1:]))}]")
h0, h1, k0, k1 = 1, a[0], 0, 1
convs = [(h1, k1)]
for q in a[1:]:
    h0, h1 = h1, q * h1 + h0
    k0, k1 = k1, q * k1 + k0
    convs.append((h1, k1))
say("  渐近分数 S/R（R ≤ 10^5），D1 = 2^S − 3^R > 0 时给出 lnD1、E_{≤1e7}、是否在样本中：")
for s, r in convs:
    if r > 10 ** 5:
        break
    above = (1 << s) > 3 ** r
    tag = "2^S>3^R" if above else "2^S<3^R"
    extra = ""
    if above and (r, s) in idx:
        i = idx[(r, s)]
        extra = f"，lnD1 = {lnD1[i]:.4f}（S·ln2 = {s * LN2:.2f}），E1 = {E1[i]:.4f}"
    elif above:
        extra = "，不在 G4 区域样本中" if r <= RMAX else "，超出样本 R 范围"
    say(f"    {s}/{r}：{tag}{extra}")

# ---------- 6. Λ 与 Baker/Rhin ----------
say("\n== 6. Λ = S·ln2 − R·ln3 = δ·ln2 ==")
Lam = delta * LN2
i0 = int(np.argmin(Lam))
say(f"  样本内最小 Λ = {Lam[i0]:.6e}，在 (R,S) = ({int(R[i0])}, {int(S[i0])})")
rhin = Lam * S ** 14 * 4096
say(f"  Λ·S^14·4096 的最小值 = {rhin.min():.3e}（≥ 1 即符合 NearMechanicalUncond 的界；这里远大于 1）")
lamS = Lam * S
say(f"  Λ·S 的最小值 = {lamS.min():.4f}，在 (R,S) = ({int(R[np.argmin(lamS)])}, {int(S[np.argmin(lamS)])})（Λ ≳ c/S 是 log2 3 的偏商有界时的典型行为）")
lo = -np.log(Lam)
for name, b in [("−lnΛ / ln S", lo / np.log(S)), ("−lnΛ / (lnR·lnS)", lo / (np.log(R) * np.log(S)))]:
    j = int(np.argmax(b))
    say(f"  max {name} = {b[j]:.4f}，在 (R,S) = ({int(R[j])}, {int(S[j])})")

# ---------- 7. ln rad ----------
say("\n== 7. ln rad ≤ lnD − E_{≤10^7} ==")
for name, lnD, E in [("D1", lnD1, E1), ("D3", lnD3, E3)]:
    lr = lnD - E
    ratio = lr / lnD
    j = int(np.argmin(ratio))
    say(f"  {name}：E>0 的组 {int((E > 0).sum())}；E 最大 {E.max():.4f}；ln rad/lnD 最小 {ratio.min():.6f}，在 (R,S) = ({int(R[j])}, {int(S[j])})，此处 lnD = {lnD[j]:.4f}，E = {E[j]:.4f}")
    say(f"      ln rad/lnD 的均值 {ratio.mean():.8f}，1 − 比值 的 99.9% 分位 {np.quantile(1 - ratio, 0.999):.3e}")
    jj = int(np.argmax(E / R))
    say(f"      E/R 最大 {E[jj] / R[jj]:.5f}，在 (R,S) = ({int(R[jj])}, {int(S[jj])})")
say("  按 R 每 500 分段：ln rad/lnD 的最小值（D1 | D3）")
for lo_ in range(1, RMAX + 1, 500):
    m_ = (R >= lo_) & (R < lo_ + 500)
    r1 = ((lnD1 - E1) / lnD1)[m_].min()
    r3 = ((lnD3 - E3) / lnD3)[m_].min()
    say(f"    {lo_:>5}–{min(lo_ + 499, RMAX):<5}  {r1:.6f} | {r3:.6f}")

# ---------- 输出 ----------
with open("lnD_pairs.csv", "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["R", "S", "delta", "lnD1", "lnD3", "E1_le1e7", "E3_le1e7", "lnrad1_ub", "lnrad3_ub"])
    for i in range(N):
        w.writerow([int(R[i]), int(S[i]), f"{delta[i]:.10f}", f"{lnD1[i]:.6f}", f"{lnD3[i]:.6f}",
                    f"{E1[i]:.6f}", f"{E3[i]:.6f}", f"{lnD1[i] - E1[i]:.6f}", f"{lnD3[i] - E3[i]:.6f}"])
with open("lnD_rotation.csv", "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["R", "S_min", "y_R", "x_R=D1/3^R"])
    for r in range(1, RMAX + 1):
        w.writerow([r, smins[r - 1], f"{yf[r - 1]:.12f}", f"{float(xs_exact[r - 1]):.12f}"])
with open("lnD_summary.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out_lines) + "\n")
