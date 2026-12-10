"""循环长度下界：给定验证界 B（所有 n < B 都会到 1），求 Farey 夹逼 p₁/q₁ < log₂3 < log₂(3 + 1/B) < p₂/q₂。

对应 Lean：`CollatzLean/CycleLength.lean` 的 `cycle_R_ge`。
非平凡循环所有元素 ≥ B，所以 3^R < 2^S 且 2^S·B^R ≤ (3B+1)^R，即 S/R ∈ (log₂3, log₂(3 + 1/B)]。
若 p₂q₁ − p₁q₂ = 1、2^{p₁} < 3^{q₁}、(3B+1)^{q₂} < 2^{p₂}·B^{q₂}，则 R ≥ q₁ + q₂ 且 S ≥ p₁ + p₂。

用 Stern–Brocot 下降（成块跳步）找最优的夹逼：停在中位分数 (p₁+p₂)/(q₁+q₂) 第一次落进区间时，
这个中位分数就是区间里分母最小的分数，所以 R ≥ q₁ + q₂ 是这种方法能给出的最好结果。

精度：mpmath 120 位，再用 200 位重算一遍确认结果一致；分母小时用精确大整数再验一遍三个条件。
用法：python cycle_length.py   （在 g3_1 目录下运行）
输出：cycle_length.csv、cycle_length_summary.txt
"""
import csv
import math

import mpmath as mp


def bracket(B: int, dps: int):
    mp.mp.dps = dps
    xi = mp.log(3, 2)
    xiB = mp.log(3 + mp.mpf(1) / B, 2)
    lo, hi = (1, 1), (2, 1)
    steps = 0
    while True:
        steps += 1
        mp_, mq = lo[0] + hi[0], lo[1] + hi[1]
        if mp_ < xi * mq:  # 中位分数 < ξ：左端点右移，成块跳
            t = int(mp.ceil((xi * lo[1] - lo[0]) / (hi[0] - xi * hi[1]))) - 1
            t = max(t, 1)
            lo = (lo[0] + t * hi[0], lo[1] + t * hi[1])
        elif mp_ > xiB * mq:  # 中位分数 > ξ_B：右端点左移
            t = int(mp.ceil((hi[0] - xiB * hi[1]) / (xiB * lo[1] - lo[0]))) - 1
            t = max(t, 1)
            hi = (hi[0] + t * lo[0], hi[1] + t * lo[1])
        else:
            break
        if steps > 100000:
            raise RuntimeError("太多步")
    (p1, q1), (p2, q2) = lo, hi
    assert p2 * q1 - p1 * q2 == 1
    assert p1 < xi * q1 and p2 > xiB * q2
    return p1, q1, p2, q2, steps, float(xi - mp.mpf(p1) / q1), float(mp.mpf(p2) / q2 - xiB)


def exact_check(B, p1, q1, p2, q2):
    """精确大整数验证 Lean 需要的三个条件（只在数不太大时做）。"""
    if q2 * (3 * B + 1).bit_length() > 2_000_000 or q1 > 1_000_000:
        return None
    return (p2 * q1 == p1 * q2 + 1) and (2 ** p1 < 3 ** q1) and ((3 * B + 1) ** q2 < 2 ** p2 * B ** q2)


rows, out = [], []
for e in [4, 6, 8, 10, 12, 16, 20, 24, 30, 32, 40, 48, 50, 60, 64, 68, 70, 71, 72, 80]:
    B = 2 ** e
    a = bracket(B, 120)
    b = bracket(B, 200)
    assert a[:4] == b[:4], (e, a, b)
    p1, q1, p2, q2, steps, g1, g2 = a
    ex = exact_check(B, p1, q1, p2, q2)
    rows.append(dict(log2B=e, p1=p1, q1=q1, p2=p2, q2=q2, R_ge=q1 + q2, S_ge=p1 + p2,
                     steps=steps, exact_checked=ex))
    out.append(f"B = 2^{e}: {p1}/{q1} < log2 3 < log2(3+1/B) < {p2}/{q2}；"
               f"非平凡循环 R ≥ {q1 + q2:,}，S ≥ {p1 + p2:,}（精确验证：{ex}）")

with open("cycle_length.csv", "w", newline="", encoding="utf-8") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
    w.writeheader()
    w.writerows(rows)
with open("cycle_length_summary.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
print("\n".join(out))
