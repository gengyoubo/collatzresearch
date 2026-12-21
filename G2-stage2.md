# G2 第二阶段的验证与第三阶段推论

设 w 是长度 S ≥ 1 的本原奇偶串，R ≥ 1，D = 2^S − 3^R > 0，G = gcd(c,D)，δ = S − R log₂3。记 Λ = δ ln 2。
[Lean 主文件](CollatzLean/G2Stage.lean) 的命名空间为 Collatz.Stage。两条定理均不依赖第一阶段的全范围不等式。

| 定理 | 外部输入 | 结论 |
|---|---|---|
| stage2_verified | 1 ≤ n < 2^55 全部到达 1 | δ ≥ 7/8 ⇒ 5G ≤ D |
| stage2_descent | 3 ≤ n < 2^55 且 n ≡ 3 (mod 4) 的起点各有一次严格下降 | 同上 |
| stage3_verified | 1 ≤ n < 2^71 全部到达 1 | δ ≥ 1/2 ⇒ 5G ≤ D |

## 1. 外部计算的准确含义

第二阶段只需排除小于 2^55 的非平凡正周期点。非平凡循环最小元 m ≥ 3 不可能为偶数，也不可能是 1 mod 4，因为后一情形两步后为 (3m+1)/4 < m。于是只须对 3 mod 4 的 2^53 个候选起点分别证明存在一次下降。此处是筛选前的候选数，未逐一重新运行。Lean 中 Descent 是逐点存在下降时间的命题，未指定统一步数上限。

[Oliveira e Silva 的验证记录](https://sweet.ua.pt/tos/3x%2B1.html) 使用同一合并映射，2004 年已报告达到 2^58，足够覆盖第二阶段。[Bařina 的论文](https://link.springer.com/article/10.1007/s11227-025-07337-0) 和[项目记录](https://pcbarina.fit.vutbr.cz/) 报告达到 2^71，覆盖两阶段。这些收敛计算是外部输入，与下面内核检查的壳层证书分开。

## 2. 从整除到最小周期

D 与 6 互素，故 D/G 若大于 1 必至少为 5。反设 5G > D 则 D 整除 c。Böhm–Sontacchi 逆向定理给出起点 n=c/D 的循环，本原性保证最小周期为 S。
n ≤ 2 时两步返回，故 S ≤ 2，Λ ≤ 2 ln 2 − ln 3 < (ln 2)/2。其余情形循环内每个点均 ≥ B。

## 3. 只计奇步所获的 3/4 因子

令 f(x)=1/(3x)，b=x mod 2。偶数时 f(Tx)=2f(x)，奇数时 f(Tx) ≤ (2/3)f(x)。故
$$
4b f(x) \le 3f(x)-3(f(Tx)-f(x)).
$$
沿最小周期求和，差分项消去。结合对数乘积式可得
$$
\Lambda\le\sum_{x\text{ 奇}} f(x)\le\tfrac34\sum_{x\text{ 全部}}f(x).
$$
这里使用整圈的封闭性。不能把 3/4 因子用于任意奇数点子集。

## 4. 壳层有限证书与无限尾部

记 A(u) 为 2^u 以下、所在正循环所有点均 ≥ B 的点数，N(t) 是 [2^t,2^{t+1}) 中此类点数。依据 CycleCount.lean 的 cycShell_card_le，当
$$
2(3B+1)^J\le B^J 2^s
$$
时，有 N(t) ≤ Σ_{j>J} binom(t,j) + A(s)。证书从 A(b)=0 开始，b=log₂B，逐层验证 s∈[b,t]、上述幂不等式、累计上界递推、累计包络和总权重。各行的最优性不影响正确性。

| b | t 范围 | 行数 | 有限权重上界的计算值（约） | Lean 使用的上界 |
|---|---|---:|---:|---:|
| 55 | 55 到 299 | 245 | 0.7420230263 | 3/4 |
| 71 | 71 到 299 | 229 | 0.3942144246 | 2/5 |

t ≥ 300 时取 J = 5⌊(t−3)/8⌋，s=t−2。用已有二项式尾和界和 A(t−2) 的包络，得到
$$
N(t)25^{t+1}\le(41999+25^3)49^{t-2}<\tfrac12 49^{t+1}.
$$
所以尾部权重至多 (49/3)(49/50)^300 ≈ 0.038097593 < 1/20。Lean 用几何级数界处理任意有限截断，覆盖任意有限周期。

第二阶段 Λ ≤ (3/4)(3/4+1/20) = 3/5 < (7/8)ln 2。
第三阶段 Λ ≤ (3/4)(2/5+1/20) = 27/80 < (1/2)ln 2。
两处都是严格小于阈值，因此等号也被排除。2^55 是充分界，未声称为最低界。

## 5. 复核

在 CollatzLean 项目目录运行以下命令。Python 默认只核验，使用 --write 才会重建新表。

~~~text
python g3_1/stage2_audit.py
lake build CollatzLean.G2Stage
~~~

[生成与核验脚本](g3_1/stage2_audit.py) 以整数及有理数计算，输出的小数仅供阅读。[新表](CollatzLean/G2StageData.lean) 与[证书](CollatzLean/G2StageCert.lean) 由 Lean 内核检查，71 版本复用 CycleCert.lean。stage2_descent、stage2_verified、stage3_verified 的公理检查均只有 propext、Classical.choice 和 Quot.sound。外部前提出现在定理参数中。第四阶段 Rδ ≥ 3 仍未解决。
