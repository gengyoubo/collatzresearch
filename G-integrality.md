# 整数性在项目中的用法汇总

后续研究见[纯对数动力学 XVI](research_notes/纯对数动力学/g2_floor_cycles.md)。正有理循环可以检验向下取整后的输入奇偶性，负有理循环可以检验向下取整后的奇步输出模 3 余数。文中另区分了常数集合的全部误放值和落在整数高度对应格上的误放值。

整理日期 2026-12-18。依据 [README](README.md) 与各篇笔记的结论段，没有逐条复核证明。标为“待 CI 编译确认”的 Lean 文件仍以 README 为准。

全部整数性只有一句话：$D\mid c(w)$，即 $k=c/D\in\mathbb Z$。下面按使用方式分为六类，另列两类“只是改写”和“看似整数性”的式子，最后按推出的方向汇总。

## 一、大小型：整数至少为 1，或已验证到某个界

| 形式 | 出处 | 得到什么 |
|---|---|---|
| 循环点 $\ge10^5$ 或 $\ge2^{71}$（计算验证） | [G9.4 §1.1](G9.4.md)、Barina、[CycleMin](CollatzLean/CycleMin.lean) | $m\ge1539$；$\Lambda\le j/(3m)$；$(S,R)$ 靠近 $\log_23$ 的渐近分数（G2.2、G2.3） |
| $D=2^S-3^R\ge1$ 加 Baker/Rhin 型下界（`Logs23.lam_lower`） | [NearMechanicalUncond](CollatzLean/NearMechanicalUncond.lean)、G2.F′、[tails §5.1](G9.4-tails.md) | 最小元 $\le S$ 的多项式；$x_t<2^{16L+10}$ |

**方向**：只约束 $(S,R)$ 和循环点大小，看不到串的排列。

## 二、窗口间距型：窗口相同 ⇒ 差被 $2^L3^P$ 整除 ⇒ 非零差至少 $2^L3^P$

| 形式 | 出处 | 得到什么 |
|---|---|---|
| 间距定理，局部得分 $L+P\log_23-W<$ 阈值 | [Spacing](CollatzLean/Spacing.lean)（G2.1） | 循环必要条件 |
| 近机械词 | `NearMechanical*` | 至多 6 次相邻交换只有平凡循环；交换距离 $d+1>\min(m/4,\sqrt S/4,\ldots)$ |
| 旋转失配 | G2.1.1 | $H_{\min}>S/(2W+15\log_2S+\cdots)$ |
| 复杂度下界 | [G9.3](G9.3.md)、[G9-inequality](G9-inequality.md)、[G9-inner](G9-inner.md) | 非单个机械词；与机械词汉明距离 $\le\sqrt R$ 的串被排除（$R\ge10^6$）；机械段数 $p\le(2-\varepsilon)\sqrt R$ 被排除 |
| 带外切口 | [G9.3-band](G9.3-band.md) | 每个宽 $S$ 的高度带外有超过 $4.03\sqrt R$ 个切口 |
| 带外质量、加权秩 | [G9.4-tails §5–6](G9.4-tails.md)、[atg](G9.4-atg.md) | $\tau>1/256$，$F-M_m>1/900$，$\mathcal L>45S^2/819200$ |

**方向**：全部排除近平衡或结构化的串。项目中成果最多的一类。

## 三、精确解码型：窗口足够长，同余类把整数钉死

| 形式 | 出处 | 得到什么 |
|---|---|---|
| 窗口解码 $a_i$，检查 $T(a_i)=a_{i+1}$ | G2.1.3（`checkCyclicWindowOrbit`） | 逐串精确判定，如 highMismatch65 |
| 窗口误差 $E_L$、进位排除 | `g2_iff_windowError_zero`、`g2_iff_carryExclusion` | 与 G2 等价 |
| 向量 $\vec C=k\vec D$ 与夹角间隙 | [G9.3 §2–3](G9.3-angle.md)、[G9-wedge](G9-wedge.md) | 同向 ⇔ $D\mid c$；不整除时 $\sin^2\theta\ge1/(200(S+1))$ |
| 短窗口包络 | [tails §2](G9.4-tails.md) | 逐串排除（00101111、$S=176$ 例） |
| 进位全零 | [G8.1](G8.1.md)、[G8-small-gap](G8-small-gap.md) | 整数循环上进位全零；非零进位分布受限 |

**方向**：逐串判定或与 G2 等价的改写，不给出一致估计。

## 四、最大公约数与整数组合型：$D$ 整除旋转分子的任何整数组合，非零且小于 $D$ 即矛盾

| 形式 | 出处 | 得到什么 |
|---|---|---|
| $G(w)=\gcd(c,D)$ 旋转不变，$G\le E(w)$ | [GcdBound](CollatzLean/GcdBound.lean)（G2.E） | 组合判据 |
| $\lvert z\rvert^2<3^k$ 即可 | [WindowCombo](CollatzLean/WindowCombo.lean)（G2.E″） | 旋转只在长 $\le k/2$ 的窗口内不同的串不是循环 |
| 两次相邻交换得到自身旋转 | [DoubleSwapFinal](CollatzLean/DoubleSwapFinal.lean)（G2.E′） | 不是循环 |
| 机械词 $\gcd(c,D)=1$ | [ChristoffelClosedForm](CollatzLean/ChristoffelClosedForm.lean) | Christoffel 串不是循环（与 Knight 一致） |
| 分块 $A^kB$ 的行列式吸收因子；$d\mid c$ 旋转不变 | [G9-block](G9-block.md)、[G9-witness](G9-witness.md) | 一类混排被排除 |
| 三切口、归一化证书（$H<D\iff q>1$） | [G7-three-cuts](G7-three-cuts.md)、[normalized](G7-normalized.md)、[sparse](G7-sparse.md) | 按窗口批量排除；两类串的渐近排除 |

**方向**：排除旋转自相似或结构化的串，或逐类排除。

## 五、赋值与素因子型

| 形式 | 出处 | 得到什么 |
|---|---|---|
| $v_2(n_i+1)=a_i$，$v_3$ 递推，全局最小赋值 | [MultiPeak](CollatzLean/MultiPeak.lean)、[MultiPeakValuation](CollatzLean/MultiPeakValuation.lean)（G2.B.3） | 收紧 $\Lambda$ 的上界 |
| 上升段都很长，加 Baker | G2.B.2（Lean 无条件） | 这类循环不存在 |
| 1-循环，加 Baker | [SteinerFinal](CollatzLean/SteinerFinal.lean)（G2.A，Lean 无条件） | 1-循环不存在 |
| 标记整数 $z_t$ 的 3 进重复 | [G3.2-primes](G3.2-primes.md) | $E\ge(2R-S)\ln3$（无条件）；$E\ge cH$ 待证 |
| $2d+1$ 项 S-单位方程，加多项 abc | [G9-nterm](G9-nterm.md)、[G9.1](G9.1.md) | 条件结论：奇数段数 $d\gg R/\ln R$ |

**方向**：Baker 与 abc 是项目中仅有的排除极端不平衡（块少）串的工具，块数一多就失效。G3.2 尚无一致结论。

## 六、消元与多项式型

| 形式 | 出处 | 得到什么 |
|---|---|---|
| 整系数 $B(t)=\prod(1+x_it)$、$J_p(3)/B(3)$ | [G7](CollatzLean/G7.lean)、[G7Wronskian](CollatzLean/G7Wronskian.lean)、[G7Overlap](CollatzLean/G7Overlap.lean) | G7 ⇔ G3；奇公因子整除定理 |
| 三切口二阶整除 | [G8Jets](CollatzLean/G8Jets.lean)、[G8Marked](CollatzLean/G8Marked.lean) | 必要条件 |
| 两点乘 2、3 的幂使之接近，差仍为非零整数 | [G8-integer](G8-integer.md) | 间隙原理配分析接近，尚无一致结论 |
| 进位位置与 Farey 逼近 | [G8-two-sided](G8-two-sided.md)、[arcs](G8-arcs.md)、[multi](G8-multi.md) | 具体参数如 $(75235,47468)$ 的有限排除 |

**方向**：多数只针对具体 $(S,R)$ 或进位模式，缺大小估计。

## 只是改写，没有新信息

* [AlgebraBridge](CollatzLean/AlgebraBridge.lean)：$\mathbb Z[X]/(X^R-2,X^S-3)\cong\mathbb Z/D$。README 已注明不提供新的整除信息。
* [BlockSum](CollatzLean/BlockSum.lean)：$D\mid N_w\iff\mathbb Z/D$ 中 $\sum t^{RS+e_j}=0$。
* [OneSwapClosedForm](CollatzLean/OneSwapClosedForm.lean)、G9_4 的 `gram_iff`、`ThetaZero`。

## 看似整数性，其实对有理循环 $c/D$ 也成立

* 整圈乘积：`tail_product`，以及块形式 $\prod(1+1/z_m)=2^S/3^R$。
* $U_t=k3^{-H_t/S}$，以及其后的 $\sec^2\phi$、$M_m$、各阶矩。$k$ 在尺度不变量中约去。
* 高度关系 [tails (2)](G9.4-tails.md)，以及不取整时的相邻余差方程。

## 按方向汇总

| 方向 | 覆盖 |
|---|---|
| 排除近平衡、结构化串 | 充分（二、四类，加三类逐串）：$\tau>1/256$、汉明距离 $\sqrt R$、段数 $2\sqrt R$、交换距离 $\sqrt S/4$ |
| 排除极端不平衡（块少）串 | 只有 Baker 与 abc（五类）：1-循环、长上升段；文献 $m\le91$ |
| 只约束 $(S,R)$ 与大小 | 一类 |
| **块多且不平衡的串** | **无机制覆盖** |

[G9.3-band](G9.3-band.md) 的“某个带外至多 $4.03\sqrt R$ 个切口”与 [tails](G9.4-tails.md) 的“$T\le S/256$”是同一缺口的两种写法。README 的“任何证明都必须通过的检验”（$3n-1$、$3n+q$、2-adic 与有理数）说明了原因：填补它必须同时用到 $D>0$、分子恰为 $c$、并且只在 $R$ 很大时生效。

## 附：$T\le S/256$ 路线的检验（2026-12-18）

脚本 [g9_4_t256.py](g9_4_t256.py)。数值部分是浮点探测，不是证明。

1. **目标的逻辑地位（严格）。** $T(I)$ 只依赖 $w$ 与 $I$，所以“存在带使 $T\le S/256$”就是 $\tau(w)\le1/256$。与 tails (8) 合起来，它等价于 $S\ge2^{32}$ 时没有非平凡循环。从 $1/6000000$ 放宽到 $1/256$，只移走了 $\tau\in(1/6000000,1/256]$ 的近平衡串，它们本已由 tails §5 排除。
2. **对偶端点引理（严格）。** 若 (4) 成立，则对每个 $s$，(6) 右端在 $\gamma\ge0$ 时 $\ge\sum_i\Phi(B_i)$，在 $\gamma\le0$ 时 $\ge\sum_i\Phi(A_i)$；若 (4) 不成立，对 $\gamma$ 的下确界为 $-\infty$。证明：每行取端点 $B_i$（或 $A_i$），再用 (4) 的对应一侧。数值上 $S=65$、$\ell=u=1$ 的 Christoffel 串 $\tau=0$，最优对偶值仍为 $17.05\gg S/256$。
3. **相邻余差与有理循环（严格）。** $2D'_{t+1}-3^{w_t}D'_t=e_t$ 线性，因 $2^S\ne3^R$ 周期解唯一，即 $b-c/D$ 的轨道。不取整的扫描不会把 $b\ge c/D$ 压到 $c/D$ 以下；若某个合法上限 $b_t<x_t$（$x=c/D$ 的轨道），亏量沿回弧每圈乘 $\lambda$ 而发散，从而排除。联合约束的内容就是与 $c/D$ 比较。
4. **3x+q 检验（数值）。** $5\le q<2000$、最小元 $<20000$、$R\ge2$ 的 2775 个整数循环中，$\tau\le1/256$ 的只有 16 个，全为 $S<20$ 的 Christoffel 旋转。$S\ge20$ 的 2003 个全部 $\tau>1/256$，最长的 $q=1699,S=737$ 有 $\tau\approx10^{4.9}$。
5. **整数信号的尺度（数值）。** 取整损失约为模数 $M=2^u3^v$，有理余量 $U_t-x_t$ 约为 $S/15$。$S=65$：$\ell=u=1$ 不排除平衡串，$\ell=u=2$ 全部排除。$S=485$：$\ell=u=1,2$ 余量为 $22$–$127$，不排除；$\ell=u=3$（$M\le216$）全部排除。排除与否取决于 $c/D$ 模 $M$ 的位置，给不出一致估计。
