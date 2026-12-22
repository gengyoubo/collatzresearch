# CollatzLean：《考拉兹猜想：证明框架》的 Lean 4 形式化

Lean 4.37.0-rc1 + Mathlib。框架文档中标为［已证］的第 0–6 节结论都已形式化并编译通过，
没有 `sorry`，也没有自加公理（见 `Check.lean`）。待证目标 G1（峰值上界）、G2（奇偶串形式的无整数循环）、G3（非平凡循环奇数步数有整数上界）写成命题，**未证明**。

## 文件

| 文件 | 内容（对应框架文档） |
|---|---|
| `CollatzLean/Test.lean` | 测试：√2 是无理数（Mathlib 版 + 自己用无限降下法证明的版本） |
| `CollatzLean/Basic.lean` | 第 0 节：C、T、到达 1、停止时间；C 与 T 的到达性等价 |
| `CollatzLean/Reduction.lean` | 第 1 节：引理 1.1、1.2，猜想 ⇔ 每个 n ≥ 2 停止时间有限 |
| `CollatzLean/Structure.lean` | 第 2 节：k 步公式 2.1、Terras 2.2（双射）、推论 2.3、引理 2.4、2.5、2.6 |
| `CollatzLean/MinimalCounterexample.lean` | 第 3 节：命题 3.1–3.4 |
| `CollatzLean/Cycles.lean` | 第 4、5 节：有界 ⇒ 循环、无非平凡循环 ∧ 无发散轨道 ⇔ 猜想、循环方程 4.2、3ʲ < 2ᵏ、命题 5.1 |
| `CollatzLean/Tree.lean` | 第 6 节：引理 6.1、反向树 ⇔ 到达 1 |
| `CollatzLean/OpenGoals.lean` | 第 7 节：G1–G3 命题及其已证明的关系（G1 ⇒ 无发散轨道、G2 ⇒ 无非平凡循环、G1 ∧ G2 ⇒ 猜想、G2 ⇒ G3） |
| `CollatzLean/WordCycles.lean` | 第 8 节：Böhm–Sontacchi 逆方向（D ∣ c ⇒ c/D 是整数循环，奇偶序列就是 w）、G2 ⇔ 无非平凡循环 |
| `CollatzLean/AffineGcd.lean` | 路线图前两步：仿射半群（拼接 ↦ 复合、自由性）、旋转恒等式 2c′ = 3^{b₀}c + b₀D、G(w) = gcd(c, D) 旋转不变 |
| `CollatzLean/Steiner.lean` | G2.A（1-循环）：命题陈述、G2 ⇒ G2.A、约化形式 D ∣ 2ᵇ − 1、a < 100 的计算验证 |
| `CollatzLean/Spacing.lean` | G2.1：间距定理（命题 9.2）的整数部分：2-adic 精确赋值、3-adic 整除、循环版 2ᴸ3ᴾ < max、重复串只是更短循环 |
| `CollatzLean/CycleHeight.lean` | G2.1：命题 9.1 的两侧高度估计、M ≤ m·2^(W+δ)，以及结合间距定理得到的 m 下界 |
| [`CollatzLean/GcdBound.lean`](CollatzLean/GcdBound.lean) | G2.E：G 整除所有旋转余项；G ≤ E（两两之差去掉 2、3 因子）；E 判据与组合判据（⇒ D ∤ c）；有理循环点的分母 q = \|D\|/G 在旋转下不变，q = 1 ⇔ D ∣ c。[GCD 不等式猜想](G2-GCD.md)给出 G ≤ K_ε·A*·N_τ·D^ε 的陈述、代数因子的四个候选定义和三类反例，附[复核脚本](g2_gcd.py)；[可变常数](G2-K.md)与[分块公因式的反例](G2-Levin.md)是它的前两篇 |
| `CollatzLean/G2Reduction.lean` | 条件归约 **G2.2(C) ∧ G2.4(C) ⇒ G2**（G2.2 限定本原串，G2.4 取精确版：R·δ < C 的所有本原串），以及 G2.2(C) 之下 G2 ⇔ G2.4(C)。**已写入 Lean（待 CI 编译确认）**。Lean 里 C 是任意实数，本文取 C = 3（见 G2.2） |
| `CollatzLean/DoubleSwapFinal.lean` | G2.E′：两次相邻交换得到自身旋转的串不是整数循环（无条件；数值部分用内核计算 + `Logs23` 两对数下界）。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/WindowCombo.lean` | G2.E″：组合判据的无条件闭合（\|z\|² < 3^k 即可，不用知道 D）；窗口定理：旋转只在长度 ≤ k/2 的窗口内与原串不同的串不是整数循环；窗口组合定理（Σλᵢ = 0 时窗口外全部抵消）。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/NearMechanicalUncond.lean` | 对 k ≤ qBr′ ≈ 6.34·10¹⁰⁰ 无条件证明 Rhin 下界 Λ ≥ k^{−14}/4096（log₂3 的渐近分数 16785921/10590737、17087915/10781274 + `Logs23` 的桥）；上游 `CycleMin`、`NearMechanicalCycle`、`NearMechanicalFinite`、`NearMechanicalDistance`、`RotationMismatches`、`ShortCycleWindows` 的所有 Rhin 依赖定理都有只要求 `RhinBoundUpTo C μ K` + `S ≤ K` 的 `*_upTo` 版本（原名定理保留为包装），由此这些定理全部有 S ≤ qBr′ 的无条件版 `*_uncond`（循环最小元素上界、近机械循环长度界/有限检验/1 次与 6 次交换只有平凡循环、交换距离下界、旋转失配下界与周期界、短窗口检验）。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/CycleMin.lean` | G2.F：循环最小元素上界 2ᵏmʲ ≤ (3m+1)ʲ（无条件）、k ≤ 2j、Λ ≤ j/(3m)；Rhin 下界作为假设 ⇒ 3C·m ≤ j·k^μ；**Rhin + G2.F ⇒ 非平凡循环的奇数步数有界** |
| `CollatzLean/SignedSum.lean` | 伸缩和：令 uₜ = 3^{aₜ}·2ᵗ（aₜ = 第 t 步之后的奇数步数），N = 奇数位之和、P = 偶数位之和，则 c = N、D = P − N，整数循环 ⇔ D ∣ (P + N)；循环点的几何级数 c/D = Σ (c/2ᵏ)(3ʲ/2ᵏ)ⁱ |
| `CollatzLean/Completed.lean` | 以 −1（奇数步的不动点）为基点：x = −1 + P/D，x + 1 = 正项几何级数；变形映射族（2、3 换成任意 A、B，A = 2ˢ、B = 3ˢ）的伸缩恒等式 Aᵏ − Bʲ = (A−1)P + (A−B)N；完备化函数 g_w 的函数方程 g_w(−s) = g_{w*}(s)，回文串为偶函数 |
| `CollatzLean/Eulerian.lean` | 交替幂和生成函数 F(z) = −1 + Σ (−1)ⁿ nᵏ z^{n−1}（常数 k）：Euler 数与 Euler 多项式 A_k，F(z)·(1+z)^{k+1} = −A_k(−z)，A_k 的系数回文（函数方程）与次数 |
| `CollatzLean/EulerMellin.lean` | 欧拉乘积对数的 Mellin 变换及变指数倒数幂 Dirichlet 级数的收敛；η(s) = (1 − 2^{1−s})ζ(s) 与 Fermi–Dirac 型 Mellin 积分 |
| `CollatzLean/AlgebraBridge.lean` | 代数桥梁：1 ≤ R < S、D = 2^S − 3^R > 0、gcd(S, R) = 1 ⇒ ℤ[X]/(X^R − 2, X^S − 3) ≃+* ℤ/Dℤ，θ ↦ t = 2^a·3^{−b}（aR = bS + 1）；万有性质：任何环中 x^R = 2、x^S = 3 ⇒ D = 0 且 x 是整数。把 2、3 统一成同一底数 θ 不丢失模 D 的信息。**已写入 Lean（待 CI 编译确认）**；𝒜 = ℤ[1/6, θ] ⊂ ℝ 与这个抽象环同构（Eisenstein）未形式化 |
| `CollatzLean/BlockSum.lean` | 块分解 w = 0 1^{g₀} … 0 1^{g_{k−1}} 与 N_w = Σ 2^{j+G_j}3^{R−G_j}：N_w = 偶数位和 P = c + D，循环 ⇒ D·(n+1) = N_w；N_w 奇、3^R ≤ N_w ≤ 3^R(2^k−1)、块旋转 2^{g₀+1}N_{w′} = 3^{g₀}(N_w + D)、经代数桥梁 D ∣ N_w ⇔ Σ t^{RS+e_j} = 0。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/OddStepSeries.lean` | 合并映射到达 1 当且仅当奇数步级数的部分和趋于正无穷 |
| `CollatzLean/CosProduct.lean` | 余弦的 Euler 乘积：\|u\| < π 时 ∏(1 − 4u²/((2j+1)²π²)) → cos u，由正弦乘积的奇偶拆分 S_{2N}(2x) = S_N(x)·C_N(x) 推出（ln cos 的 ζ(2k) 级数的准备） |
| `CollatzLean/LogCos.lean` | ln cos 的 ζ(2k) 级数：\|u\| < π/2 时 ln cos u = −Σ_{k≥1} (2^{2k}−1)ζ(2k)/(kπ^{2k})·u^{2k}（`hasSum_log_cos_zeta`）；由余弦乘积取对数、ln(1−t) 展开、非负双重级数交换和奇数项和 Σ1/(2n+1)^s = (1−2^{−s})ζ(s) 得到（ln F_x(z) 展开的准备） |
| `CollatzLean/SteinerBaker.lean` | Steiner 定理的大 a 部分：1-循环满足 0 < (a+b)log 2 − a log 3 < 1/(2ᵃ−1)（`one_cycle_log_bound`，无条件）；在 log 2、log 3 线性型下界 `LogMeasure c ν`（Baker 理论，作为假设）下得到 G2.A（`steiner_of_measure`），a < 100 由计算覆盖；`steiner_of_measure_big` 用只比较大小的内核检查（`sizeGo`）把计算覆盖扩大到 a < 20002，于是常数只需满足 a ≥ 20002 时 a^ν ≤ c·(2ᵃ−1)（c = 1/100 时 ν ≤ 1399 即可）；`steiner_of_lam_lower`：由 `LamLower`（与 E. Merle 仓库 one-obstruction-three-faces-lean 中的 `Logs23.lam_lower` 逐字相同）推出 G2.A |
| `CollatzLean/Logs23/*.lean` | 移植自 E. Merle, *one-obstruction-three-faces-lean* 的 `logs23/`（CC BY 4.0，DOI 10.5281/zenodo.23498095）：`lam_lower`（k > 20000 ⇒ 1/(2ᵏ−1) ≤ \|(k+l)log 2 − k log 3\|），无假设。20000 < k < 6.34·10¹⁰⁰ 用 log₂3 的两个相邻渐近分数（`Pont.lean`）；k ≥ 2³³⁴ 用 Laurent 型插值行列式、以正性论证代替零点引理（`CauchyBinet`、`GenVandermonde`、`ExpKernel`、`Confluence`、`Interpolation`、`Proposition`、`Constantes`、`TwoLog`）。改动：路径与导入、去掉对 steiner1978 的依赖、`Matrix.mul_apply` 限定名、一处 `maxRecDepth` |
| `CollatzLean/SteinerFinal.lean` | **G2.A 无条件证明**：`steiner_one_cycle : SteinerOneCycle`、`steiner_reduced : SteinerReduced` |
| `CollatzLean/MultiPeak.lean` | G2.B.1、G2.B.2、G2.B.3a–c、G2.B.3d.1–3、G2.B.3d.4a–d：多峰循环 `PeakCycle m` 的单峰关系、对数恒等式与界 0 < Λ < Σ 1/(2^{aᵢ}−1)；上升段足够长（R < qBr′ 时 aᵢ ≥ 673；一般 aᵢ ≥ 10¹³(⌊log₂ R⌋+1)⁵）的循环不存在 |
| `CollatzLean/MultiPeakValuation.lean` | G2.B.3d.4e 以后的五个三进赋值命题（`def … : Prop`）；前四个已证：`v3_cancellation_unit_iff`、`descent_exponent_modEq`、`cancellation_depth_count`、`valuation_transition_balance`，第五个未证：等值情形的单位抵消模 3 判据 `V3CancellationUnitIff`、下降指数剩余类 `DescentExponentModEq`、深层抵消计数 `CancellationDepthCount`、赋值转移平衡 `ValuationTransitionBalance`、核心难题 `HeightValuationCoupling`（{2,3}-光滑部分下界）。前四个另在有理循环上数值验证（`g3_1/multipeak_valuation_check.py`）。**证明已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/TerrasDensity.lean` | Terras 定理：有限停时的自然密度为 1（`terras_density`）；权重和 Σ_{r<2ᵏ} 3^{jₖ}2^{k−jₖ} = 5ᵏ，坏余数比例 ≤ (3125/3456)^{k/5} |
| `CollatzLean/MasonQ.lean` | 到达 1 的轨道的多项式 Qt、Dt：Qt = x + (3X−2)·Dt，Qt(2/3) = x；由 Mason–Stothers 得 deg Qt + 1 ≤ deg rad((3X−2)·Dt·Qt) |
| `CollatzLean/G5Fixed2S.lean` | G5.1（函数观点：把 2^S − 3^R 两项分开处理，固定 2^S）：f_S(x) = ln(2^S − 3^x) 与直线 S ln2 的距离 dist_S(x) = −ln(1 − e^{x ln3 − S ln2})（`distS_eq`），dist > 0 且严格递增（`distS_pos`、`distS_lt_distS`）；Δ(ε) = −ln(1 − e^{−ε})/ln3、x_c = S ln2/ln3 − Δ，x < x_c ⇔ dist < ε（`lt_xc_iff`），dist = ε 的唯一解是 x_c（`distS_eq_iff`）；**一致线性近似**：∀ε>0 ∃Δ>0 ∀S R，R < S ln2/ln3 − Δ ⇒ S ln2 − ε < ln(2^S − 3^R) < S ln2（`uniform_linear_approx`）；log₃(1/ε) ≤ Δ(ε) ≤ log₃(1/ε) + ε/ln3（`Delta_ge`、`Delta_le`、`Delta_ten_pow`）；ε = S^{−k}：R ln3 < S ln2 − k ln S − 1 ⇒ 0 < S ln2 − ln D < S^{−k}（`linear_approx_poly`）；固定 S 时临界区整数点 < Δ + 1、指数约束区域内 R ≥ cS − 1，比例 O(1/S)（`card_critSet_lt`、`card_regionSet_ge`、`crit_ratio_bound`）；D = X^n ⇒ 0 < S ln2 − n ln X < ε（`perfect_power_log_form`）。全部无条件。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/G5Fixed3R.lean` | G5.2（固定 3^R，S 换成实变量 y）：g_R(y) = ln(2^y − 3^R) 与直线 y ln2 的距离 dist_R(y) = −ln(1 − e^{R ln3 − y ln2})（`distR_eq`），dist > 0 且在 (y₀, ∞) 上严格递减（`distR_pos`、`distR_lt_distR`），y₀ = R ln3/ln2；Δ₂(ε) = −ln(1 − e^{−ε})/ln2、y_c = y₀ + Δ₂，y > y_c ⇔ dist < ε（`yc_lt_iff`），dist = ε 的唯一解是 y_c（`distR_eq_iff`）；**一致线性近似**：∀ε>0 ∃Δ>0 ∀R S，S > R ln3/ln2 + Δ ⇒ S ln2 − ε < ln(2^S − 3^R) < S ln2（`uniform_linear_approx_3R`）；Δ₂ = Δ·log₂3（`Delta2_eq`），log₂(1/ε) ≤ Δ₂ ≤ log₂(1/ε) + ε/ln2；**与 G5.1 是同一个条件**：R < x_c(S,ε) ⇔ y_c(R,ε) < S（`lt_xc_iff_yc_lt`）；ε = R^{−k} 版本（`linear_approx_poly_3R`）；固定 R 时临界区整数点 ≤ Δ₂ + 1、指数约束区域内 S ≥ R·log₂(16/15) − 1，比例 O(1/R)（`card_critSet3_le`、`card_regionSet3_ge`、`crit3_ratio_bound`）；完全幂（`perfect_power_log_form_3R`）。全部无条件。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/G5Glue.lean` | G5.3：把 G5.1、G5.2 放到同一条数轴上（实参数 s、r，自然数是特例：`fs_natCast`、`fr_natCast`、`sc_natCast`、`rc_natCast`）。核心恒等式 b < a ⇒ ln a − ln(a − b) = −ln(1 − b/a)（`log_sub_eq`）。**G5.3.1** 分段函数 F₁（x < S_c 取 s ln2，S_c ≤ x < S₀ 取 ln(2^s − 3^x)，[S₀, R₀] 未定义，R₀ < x ≤ R_c 取 ln(2^x − 3^r)，x > R_c 取 x ln2；用 `Option ℝ`）：恰在 [S₀, R₀] 上未定义（`F1_eq_none_iff`），与真函数之差在 [0, ε) 内（`F1_approx`），在 S_c、R_c 处各跳 ε（`F1_at_sc`、`F1_at_rc`）；S₀ ≤ R₀ ⇔ s ln²2 ≤ r ln²3（`s0_le_r0_iff`）。**G5.3.2** F₂（S₀ = R₀ = a）：只在 x = a 未定义（`F2_eq_none_iff`）；自然数 S、R ≥ 1 不可能 S₀ = R₀（需 (log₂3)² 有理，未形式化）。**G5.3.3** F₃ = f_s + f_r：共同线性区 R_c < x < S_c 内 0 < (s + x) ln2 − F₃ < 2ε（`F3_linear`）、斜率误差 < 2ε（`F3_slope`）；与 F₁ 互斥（`F1_F3_exclusive`）。全部无条件。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/G5UT.lean` | G5.4 统一对数坐标：u = S ln2，v = R ln3，t = u − v = Λ，ln(2^S − 3^R) = F(u, t) = u + ln(1 − e^{−t})（`Fuv_eq`、`log_D_eq`）。区域划分（T(ε) = −ln(1 − e^{−ε})，与 S、R 无关）：[1][2] t ≤ 0 ⇔ D ≤ 0（`D_pos_iff`、`D_nonpos_iff`）；[3] t > T ⇔ 0 < u − F < ε（`region3_iff`），即 G5.1/G5.2 的线性区（`region3_iff_xc`、`region3_iff_yc`，T = Δ·ln3 = Δ₂·ln2）；分界线 t = T ⇔ u − F = ε（`boundary_iff`）；[4] 0 < t < T ⇔ u − F > ε（`region4_iff`）。**[4] 的展开**：S ln2 + ln Λ − Λ ≤ ln D ≤ S ln2 + ln Λ（`log_D_expansion`），即 D ≈ 2^S·Λ，[4] 中 D 的下界等价于 Λ 的下界；Rhin 型下界 ⇒ ln D ≥ S ln2 + ln C − μ ln S − 1（`log_D_ge_of_rhin`），无条件版本 1 ≤ S ≤ qBr′ 时 ln D ≥ S ln2 − 14 ln S − ln 4096 − 1（`log_D_ge_uncond`）。**已写入 Lean（待 CI 编译确认）** |
| `CollatzLean/G7.lean` | G7（高阶约化多项式路线）：循环奇数点 xᵢ，B(t) = ∏(1 + xᵢt)（`Bpoly`），约化算子 L_S = S − (t−1)·d/dt（`Lop`），J = L_S B（`Jpoly`），J_p = L_S^p B（`Jp`）。换元 u = t − 1 后 L_S 把 uᵐ 乘以 S − m（`coeff_Mop`、`Lop_comp`），所以 J_p(3) = Σₘ (S − m)^p·bₘ·2ᵐ、B(3) = Σₘ bₘ·2ᵐ，bₘ ≥ 0，m ≤ R（`Jp_eval_three`）；(S − R)^p ≤ J_p(3)/B(3) ≤ S^p（`ratioP_bounds`），进而 ((log₂3 − 1)R)^p ≤ J_p(3)/B(3) ≤ (2R)^p（`ratioP_ge`、`ratioP_le`）；p = 1 时 J(3)/B(3) = S − 2Σ xᵢ/(1+3xᵢ)（`ratio_eq`）；(aR)^p ≤ K·R^{p−δ} ⇒ R ≤ (K/a^p)^{1/δ}（`R_le_of_moment_bound`）。`G7`：∃ p ≥ 1, K, δ > 0，每个非平凡循环 J_p(3)/B(3) ≤ K·R^{p−δ}。**G7 ⇔ G3**（`G3_of_G7`、`G7_of_G3`、`G7_iff_G3`），全部无条件。**已在本地编译通过** |
| [G7Wronskian.lean](CollatzLean/G7Wronskian.lean) | 从 A+B=C 求导消元，证明 2A′(3)=J₁(3)>0、L^p A=−J_p（p≥1）及 ρ_p ≥ ρ₁^p ≥ ((log₂3−2/3)R)^p。已在本地编译通过。[研究笔记](G7-polynomial.md) 另给出无重根证明、两项辅助多项式的精确消失阶及整数性判据。G7 仍未证明。 |
| [G7Elimination.lean](CollatzLean/G7Elimination.lean) | 两块消元证书、三切口消元恒等式及阈值推论，已在本地编译通过。[分块多项式研究](G7-resultant.md) 给出多块行列式、重复核心串的分母下界及三个切口的联合判据。统一上界尚未证明。 |
| [G7ThreeCuts.lean](CollatzLean/G7ThreeCuts.lean) | 三个二次关系的等价变换、模 5 消元与循环求和。[三切口研究](G7-three-cuts.md) 另用 Grieve–Wang 定理对少数平衡窗口、少数周期段两类串证明渐近 H < D，未覆盖一般本原串。 |
| [G7Dual.lean](CollatzLean/G7Dual.lean) | 对偶数解、模 25 实例、公共因子的一阶消元、三项压缩与分母整除引理。[对偶数与压缩的范围](G7-dual.md) 给出全局固定比例压缩的障碍及双周期串的约分方法。 |
| [G7Coprime.lean](CollatzLean/G7Coprime.lean) | 互质步数的高度求和、几何和消去、切向方程、幂关系与对数比较。[互质步数研究](G7-coprime.md) 给出半模双射、乘法阶判据与固定项数倍式的限制。 |
| [G7Sparse.lean](CollatzLean/G7Sparse.lean) | 商环中的单项表示及大小界、按切口折叠和权重求和。[商环中的稀疏表示](G7-sparse.md) 给出圆周空隙判据、负实根构造的排除及旋转分子组合。 |
| [G7Normalized.lean](CollatzLean/G7Normalized.lean) | 归一化后的整除目标、区间排除、唯一性和 Farey 分母下界。[归一化证书与双向窗口](G7-normalized.md) 给出按窗口批量排除和旋转类计数。 |
| [G7_1.lean](CollatzLean/G7_1.lean) | [命题 G7.1（已被反例否定）](G7.1.md) 互质情形的半圈窗口猜想原文、恰好半圈的等价形式和排除整除的条件推论。 |
| [G7_1Counterexample.lean](CollatzLean/G7_1Counterexample.lean) | 证明 ¬G7.1，验证相容性引理的整数比较。[相容性定理与最小反例](G7.1-counterexample.md) 给出共同候选 47 及两端接合时的差。 |
| [G7Defect.lean](CollatzLean/G7Defect.lean) | [接合差的多项式判据](G7-defect.md) 验证接合恒等式、模 25 一阶非零判据和相邻奇数步的配对因子。另附共同候选的有限分类。 |
| [G8.lean](CollatzLean/G8.lean) | [命题 G8](G8.md) 本原循环串的接合矩阵最终满秩猜想，与 G3 等价。另保留[旧版互质窗口命题](G8-coprime.md)。 |
| [G9.lean](CollatzLean/G9.lean) | [G9](G9.md) 与 G3、G8 等价。[整除条件与不等式](G9-inequality.md)给出四次增长率的条件等价和窗口计数矛盾。 |
| [G9Width.lean](CollatzLean/G9Width.lean) | [G9 大跨度与小间隙](G9-width.md)。给定偶数步数的弧长估计及矛盾条件。子空间定理部分为纸笔推导。 |
| [G9_3.lean](CollatzLean/G9_3.lean) | [G9.3](G9.3.md)：整除 ⇒ 复杂度受限。`G9_3 κ B` 与 `ComplexityFloor κ B`（分段 `PieceMech`、汉明 `MechHamming`）；`iff_G9`：下界成立时 G9.3 ⇔ G9；无条件的 `floor_pieceMech_zero`、`floor_mechHamming_zero`（大的整除串不是单个机械词），故 `pieceMech_zero_iff`；`main_iff`：在纸面门槛 `InnerThreshold`（1.93√R）下 G9.3 ⇔ G9（待 CI 编译确认）。 |
| [G9_4.lean](CollatzLean/G9_4.lean) | [G9.4](G9.4.md) 同向时的严格角度上界（待证）。Lean 证明中心化判据、若干估计及附带反向界前提的 G2、G9 等价关系。[算术张量几何](G9.4-atg.md) 给出秩条件与重复窗口的限制。[检查入口](CheckG9_4.lean) |
| [G10.lean](CollatzLean/G10.lean) | [G10](G10.md)：循环最小元的超多项式下界（原 G2.F）。`G10_iff_G3_of_rhin`：Rhin 下 G10 ⇔ G3；`eq_one_of_G2F`：旧 `G2F` 已排除一切非平凡循环（待 CI 编译确认）。m ≍ 1/(3Δπ_max)；在 Rhin 下与 G3、G9 等价；有理循环说明必须用整数性。与截断 Vojta 不等式的对照见 [G10-Vojta](G10-Vojta.md)，短窗口对数误差的反证尝试见 [G10-V](G10-V.md)。 |
| （尚无 Lean 文件） | [命题 G11](G11.md)：结式证书的零化多项式。**最初的代价版（deg f·ln5 + b·ln M(f) < ln D，M 为 Mahler 测度）是假的**：四个 D/G = 19、29、43、47 的串上穷举无解。修正为精确版 G11′：存在 f，deg f < b = S−R，f(θ) ≡ 0 (mod G)，0 < \|Res(f, 2X^b−3)\| < D；G11′ ⇒ G2 的 gcd(S,R) = 1 一支，在这四个串上成立。已证：G \| Res（强于 [G9-ABC](G9-ABC.md) 命题 A.1 的 rad(G) \| Res，从而不再需要 abc）；Mahler 测度界（S ≤ 18 的 5851 个旋转类里满足代价门槛的从 32 个升到 140 个）；恒等式 \|Res(3X^{2R−S}−4, 2X^{S−R}−3)\| = D。反证法说明 G < D 时 G ≤ D/5，靠估计的证书必败，上界一步必须精确求值。对 G11′ 再用反证法：𝔓_D = (3β^{2R−S}−4) 是主理想，于是 ¬G11′ ⟺ 串是循环 或 类群障碍；3x+5 的两个长 27 的圈上 D/G = 5，障碍很可能出现（5 上方素理想的类阶为 1 或 5，数值上非主，待 PARI/GP 确认），若确认则 G11′ 也是假的。而让 g 自由选又使它退化为 G < D 本身（θ = 3^u·2^v 是模 D 的有理数，取一次的 g 与常数 f = G 即可），剩下的只有构造性版本：不预先知道 G，由串直接造出 f。**构造性版本也不是新入口**：它逐串强于 G11′；Res ≠ 0 与 \|Res\| < D 两半总有一半就是 G2——带余除法的余数接近 D，但非零即 G2；半模多项式 F 非零可证（F(0) = 1），结式中位数却是 D^2.35。唯一走通过的是 Steiner 的 1-圈定理（g 一次，f = 2^b − 1）。另得：𝔓_D 对一切 R 都是主理想（命题 4′）；G11′ 在 S ≤ 18 的 5851 个类上全部成立；换成 X^17 − 2 后 (27,17) 的障碍消失，但证书退化为 5 ∤ c。[复核脚本](g11_check.py) |
| [G8_1.lean](CollatzLean/G8_1.lean) | [命题 G8.1](G8.1.md) 窄带内必有负进位。给出满秩与出现 −1 进位的等价关系，并把 G3 拆为窄带与补区间两个命题。 |
| [G8SmallGap.lean](CollatzLean/G8SmallGap.lean) | [当 δ 趋于零时的进位分布](G8-small-gap.md) 非零进位覆盖区间的端点公式和下界、两次非零进位的整数条件。附[整数筛查](g8_small_gap.py)。 |
| [G8TwoSided.lean](CollatzLean/G8TwoSided.lean) | [双向丢番图逼近](G8-two-sided.md) 两次非零进位的 Farey 邻居定理、幂差互质与[有理数筛查](g8_two_sided.py)。 |
| [G8Arcs.lean](CollatzLean/G8Arcs.lean) | [五组候选的两段轨道检验](G8-arcs.md) 商环同余的整数提升、两段下降原理与[有限计算](g8_arcs.py)。第一组本地排除，第二、三组依赖外部步数界，第四、五组未决。 |
| [G8Multi.lean](CollatzLean/G8Multi.lean) | [三次及以上非零进位](G8-multi.md) 末项区间、三次进位的线性配置数上界与[有限计算](g8_three_check.py)。第一组排除三次，四至八次有局部集中条件。 |
| [G8Integer.lean](CollatzLean/G8Integer.lean) | [假设存在整数循环](G8-integer.md) 两个乘积、缩放差的精确分母、非互质循环的分组高度下界与[整数检验](g8_integer.py)。 |
| [G8Marked.lean](CollatzLean/G8Marked.lean) | [abc 预印本与 G3、G7、G8](G8-abc.md) 三切口二阶差分、旋转分子导数的平均公因数、固定窗口的高度不等式及[整数检验](g8_marked.py)。区分初等推导与采用预印本定理的条件结论。 |
| [G378.lean](CollatzLean/G378.lean) | G3、G7、G8 的统一入口。用 `lake build CollatzLean.G378` 构建。三个原始命题均待证。 |
| [G3Marked.lean](CollatzLean/G3Marked.lean) | 从标记乘积的局部根基下界和长循环上的正比例下界推出 G3。两条下界均作为显式前提。 |
| [G3_2.lean](CollatzLean/G3_2.lean) | [命题 G3.2](G3.2.md) 标记整数的重复素因子对数占比下极限为正。命题待证，已给出统一下界的等价表述及其与 G3 的关系。 |
| [G3_3.lean](CollatzLean/G3_3.lean) | [命题 G3.3](G3.3.md) 线性斜率节省 $S\le(\log_23-\varepsilon)R+C$。已证与 G3 等价，且 ε 的取值无关紧要。 |
| [G3Primes.lean](CollatzLean/G3Primes.lean) | [G3.2 的素数分解](G3.2-primes.md)。无条件的 3 进下界、公共因子间隔界和单素数统一上界。另证窗口上界成立时总占比趋零。 |
| [G3Closure.lean](CollatzLean/G3Closure.lean) | [闭合方程与大素数平方](G3.2-closure.md)。分子整除检验、平移公式和由大小条件恢复精确闭合。 |
| [G3Rotation.lean](CollatzLean/G3Rotation.lean) | [切口之间的进位传播](G3.2-rotation.md)。进位的接合、跨圈差、素数幂提升与多个素数的共同周期。 |
| [G7Overlap.lean](CollatzLean/G7Overlap.lean) | 证明笔记式 (6) 的有序对版本，给出真实轨道的 B(3)、J₁(3) 的整数表示与奇公共因子整除定理。 |
| [G8Jets.lean](CollatzLean/G8Jets.lean) | 从真实循环的 Horner 多项式推导相邻奇数切口展开式和三切口二阶整除定理，见笔记式 (1)、(2)。 |
| [G8Split.lean](CollatzLean/G8Split.lean) | [G8 四块分解](G8-split.md)：B = J + 秩一阵、J 的核 (1,5,…,5^R)；下取整进位的步进恒等式、范围、奇偶，整圈进位加权分子等于 −r₀；代入真实旋转后得到失配分子上界和「满秩 ⇔ 存在奇数进位」（`full_iff_odd_carry`）；单失配时进位必为 −1（`last_carry_of_single`）。影子引理（强制轨道闭式、尾巴每圈乘 3/4、闭合方程 `shadow_eps_cycle` 与显式衰减 `shadow_eps_bound`）；W 族对所有 k 的余数 `W_rem_mod`（c mod D = 3^{R−3}）；一般整数循环的影子引理（`forced_catC`，`shadow_eps_C`，`shadow_eps_C_bound`，`tail_floor`）。笔记含无穷单失配族 W_k 的证明和平凡循环稳定影子族的分类（1 处失配只有 W，2 处失配恰 15 个不可约族，另有 3 个过渡族；S≤22 的少失配串 38 条中 33 条属于这些族；不经过 1、2 的孤立环：1 处失配没有，2 处失配 S≤34 只有 8 条）。待 CI 编译。 |
| `CollatzLean/ChristoffelClosedForm.lean` | 机械词（Christoffel 词）常数项的闭式：0 < R < S、gcd(R,S) = 1 时，任何满足 x^R = 2、x^S = 3 的交换环里 c·(x − 1) = x^{R(S−1) − (a mod S)}（`mechanical_wRem_mul_sub_one`；奇数步的 θ 指数恰好是 R 个连续整数，几何和乘 x − 1 得 x^K(x^R − 1) = x^K）。推论 `mechanical_wRem_coprime`：D > 0 时 gcd(c, D) = 1（`mechanical_word_G_one` 的另一个直接证明，并给出 c 模 D 的逆元 (θ − 1)·θ^{−K}）。**CI 已编译通过** |
| `CollatzLean/FareyMediant.lean` | Farey 中项拼接：R₂S₁ = R₁S₂ + 1（Farey 相邻）、R₁ < S₁、R₂ < S₂ 时，中项 (R₁+R₂)/(S₁+S₂) 的 Christoffel 词（截距 0 的机械词）= Christoffel(S₁,R₁) 接 Christoffel(S₂,R₂)（`mechanical_mediant_append`；由两条取整恒等式 ⌊iR/S⌋ = ⌊iR₁/S₁⌋（i ≤ S₁）、⌊(S₁+j)R/S⌋ = R₁ + ⌊jR₂/S₂⌋（j ≤ S₂）得到）。推论：常数项的 Farey 递推 c(中项) = 3^{R₂}·c(S₁,R₁) + 2^{S₁}·c(S₂,R₂)（`mechanical_mediant_wRem`）。**CI 已编译通过** |
| `CollatzLean/OneSwapClosedForm.lean` | 机械词做一次相邻交换（不跨首尾）后常数项的闭式：记 K = R(S−1) − (a mod S)、N = 2ᵐ·3ʲ（m 是交换位置，j 是其后的奇数步数），10 → 01 时 c′·(x − 1) = x^K + N·(x − 1)，01 → 10 时 c′·(x − 1) = x^K − N·(x − 1)（`swap_up_wRem_mul_sub_one`、`swap_down_wRem_mul_sub_one`）。推论：w′ 是整数循环时 ℤ/D 中 θ^K = ∓θ^{Rm+Sj}·(θ − 1)（`swap_up_cycle_theta`、`swap_down_cycle_theta`）。只是精确改写，排除结果见 `NearMechanicalUncond`。**已写入 Lean（待 CI 编译确认）** |
| `Check.lean` | 打印每个主要定理用到的公理 |

## 待证目标的状态

| 目标 | 已证明的关系 | 目标本身 |
|---|---|---|
| G1 峰值上界 M(x) ≤ K·x² | `noDivergentOrbit_of_G1 : G1 → NoDivergentOrbit` | 未证 |
| G2 奇偶串形式：D ∣ c ⇒ c/D ≤ 2 | `G2_iff_noNontrivialCycle : G2 ↔ NoNontrivialCycle` | 未证 |
| G3 存在整数 R₀，每个非平凡循环（最小周期）的奇数步数 R ≤ R₀ | `G3_of_G2 : G2 → G3`；数学上 G3 ⇔ 非平凡循环只有有限个（未形式化） | 未证（开放问题）。对有理循环不成立，证明必须用整数性 D ∣ c |

`noCycle_and_noDiv_iff_conjecture : NoNontrivialCycle ∧ NoDivergentOrbit ↔ CollatzConjecture`，
所以 `conjecture_of_G1_G2 : G1 → G2 → CollatzConjecture`。

## 代数桥梁（`AlgebraBridge.lean`）

设 1 ≤ R < S，k = S − R，D = 2^S − 3^R > 0，gcd(S, R) = 1，θ = (3/2)^{1/k}，𝒜 = ℤ[1/6, θ]。
命题：𝒜/(θ^R − 2) ≅ ℤ/Dℤ。D 是奇数且 3 ∤ D（R ≥ 1），所以 3/2、2^a、3^{−b} 在 ℤ/D 中有意义。

1. **D = 0**：商环中 2^S = (θ^R)^S = (θ^S)^R = 3^R（θ^S = θ^R·θ^k = 2·3/2 = 3）。
2. **θ 是整数**：gcd(R, S) = 1，取 aR = bS + 1，则 2^a = θ^{aR} = θ^{bS+1} = 3^b·θ，θ = 2^a·3^{−b}。
3. **反向映射**：在 ℤ/D 中 t = 2^a·3^{−b} 满足 t^R = 2、t^S = 3（用 2^S ≡ 3^R），所以 θ ↦ t 定义了商环 → ℤ/D；
   ℤ/D → 商环 → ℤ/D 是恒等，于是两边同构。
4. **要从 𝒜 出发定义映射**，还需要 𝒜 ≅ ℤ[1/6][X]/(X^k − 3/2)：2X^k − 3 对 3 满足 Eisenstein 判别法，
   X^k − 3/2 是 θ 的极小多项式，再对首一多项式做带余除法。

Lean 里形式化的是不需要局部化的等价形式 B = ℤ[X]/(X^R − 2, X^S − 3)（6 在 B 中自动可逆）：
`bridge_univ`（第 1、2 步，对任意交换环）、`bridge_zmod`（第 3 步）、`bridgeEquiv : B ≃+* ZMod D`、
`bridgeEquiv_theta`（θ ↦ t）、`bridge_iso`（gcd(S, R) = 1 时的存在形式）。第 4 步（实数子环 𝒜 的表示）没有形式化。
**待 CI 编译确认**。

注意：这个同构说明「D ∣ c ⇔ c 在 B 中为 0」，两种语言等价，但它本身不提供新的整除信息；
gcd(S, R) = 1 是真正的限制（本原串不保证它，例如 S = 4、R = 2 的 0011）。

## N_w：块分解下的循环方程（`BlockSum.lean`）

从循环中某个偶数步出发，把奇偶串按偶数步分块 w = 0 1^{g₀} 0 1^{g₁} … 0 1^{g_{k−1}}，
G_j = g₀ + … + g_{j−1}，R = G_k，S = k + R，z = y + 1（y 为块起点）。每块 z ↦ r(z + 1)，r = 3^g/2^{g+1}，
展开 k 块并令 z_k = z₀ 得 **D·z₀ = N_w，N_w = Σ_{j<k} 2^{j+G_j}·3^{R−G_j}**。

| 性质 | 内容 | Lean |
|---|---|---|
| 与已有量的关系 | 第 j 个偶数步在位置 j + G_j，其后有 R − G_j 个奇数步，所以 N_w 就是偶数位和 P（`evenSum`），**N_w = c + D**；D ∣ N_w ⇔ D ∣ c | `blockWord_sums`、`Nw_eq_wRem_add_wD` |
| 循环方程 | 轨道按块串走且 T^S(n) = n ⇒ (2^S − 3^R)(n + 1) = N_w | `cycle_Nw` |
| 递推 | N_{k+1} = 3^{g_k}(N_k + 2^{k+G_k}) | `Nw_succ` |
| 奇偶 | N_w 奇（只有 j = 0 项 3^R 是奇数），所以 z₀ 奇、n 偶 | `Nw_odd` |
| 上下界 | 3^R ≤ N_w ≤ 3^R(2^k − 1)，所以 n + 1 ≤ 3^R(2^k − 1)/D | `pow_le_Nw`、`Nw_add_le` |
| 块旋转 | 把第一块移到末尾：2^{g₀+1}·N_{w′} = 3^{g₀}·(N_w + D)（即 z₁ = r₀(z₀ + 1)） | `Nw_rot`、`Nw_rot_int` |
| 代数桥梁 | 环中 x^R = 2、x^S = 3 ⇒ N_w = Σ_j x^{RS + e_j}，e_j = R·j − k·G_j；gcd(S, R) = 1 时 D ∣ N_w ⇔ ℤ/D 中 Σ_j t^{RS+e_j} = 0 | `Nw_cast_theta`、`dvd_Nw_iff` |

以上 Lean 结果**待 CI 编译确认**。下面几条只做了数学推导和数值验证（Python，随机 3000 组间隔序列，外加 −17 循环）：

* **单调性**：把第 j+1 块的一个 1 挪到第 j 块末尾（g_j + 1，g_{j+1} − 1），N_w 恰好减少 2^{j+1+G_{j+1}}·3^{R−G_{j+1}−1}。
  所以 N_w 关于前缀和 G_j 严格递减；固定 (S, R) 时最小值在 g = (R, 0, …, 0)：3^R + 2^S − 2^{R+1}，
  最大值在 g = (0, …, 0, R)：3^R(2^k − 1)。
* **归一化形式**：N_w = 3^R·Σ_j 2^j (2/3)^{G_j}；实数里 N_w = 3^R·Σ_j ρ^j θ^{e_j}，θ = (3/2)^{1/k}，ρ = 2/θ^R = (2^S/3^R)^{1/k}。
  模 D 时 ρ ≡ 1，就是上表的 Σ t^{e_j}。e_j 是一条从 0 出发、步长 R − k·g_j、k 步后回到 0 的闭合游走，
  衡量串偏离机械串的程度。
* **乘积恒等式**：循环的 k 个块旋转 z₀, …, z_{k−1}（偶数元素加 1）满足 ∏ (1 + 1/z_m) = 2^S/3^R。
* **2-adic 一致性**：N_w ≡ 3^R (mod 2^{g₀+1})，D ≡ −3^R (mod 2^S)，所以 y₀/2 ≡ −1 (mod 2^{g₀})，
  正是「接下来 g₀ 步都是奇数步」。
* **3-adic**：3^{g_{k−1}} ∣ N_w（每项的 3 的指数 R − G_j ≥ g_{k−1}），对应最后一块的 g_{k−1} 个奇数步。

## G2 的小命题

G2 ⇔ 无非平凡循环（`G2_iff_noNontrivialCycle`）已在 Lean 中证明，所以下面的小命题都可以用奇偶串 w 的语言来表述：
k = 串长，j = 奇数步个数，c = 常数项，D = 2ᵏ − 3ʲ，整数循环 ⇔ D ∣ c。

### 路线图

```
奇偶串 ⟶ 仿射半群 ⟶ 最大公约数不变量 ⟶ 整数性矛盾
 ✓ AffineGcd   ✓ AffineGcd     ✓ WordCycles（D∣c ⇔ 整数循环）   ✗ 待证（= G2 本身）
```

### 第一层：按串的类型划分

| 小命题 | 内容 | 状态 | Lean |
|---|---|---|---|
| G2.1 | 结构化的串（偏差 W 小、重复多）不是循环 | 命题 9.1 与间距定理已在 Lean 中合成最小元素下界。循环最小元素的上界仍依赖 Rhin 型假设。最平衡的 Christoffel 串已由 Knight 2026 证明不是循环（见下方文献核查） | `Spacing.lean`：`spacing_two`、`spacing_three`、`cycle_spacing`、`periodic_of_shift_parity` |
| G2.2 | 取 C = 3：R·δ ≥ 3 的所有**本原**串（不是更短串的幂次）满足 E(w) < D（δ = S − R·log₂3 > 0，即 D = 2^S − 3^R > 0；E(w) = 旋转余项两两之差去掉 2、3 因子后的最小值，只取**不相等**的两个旋转余项，与 `G_le_of_pair` 要求 z ≠ 0 一致）。**整数形式**：R·δ = RS − R²·log₂3，所以 R·δ ≥ 3 恰好等价于 2^(RS) ≥ 8·3^(R²)（一般地 R·δ ≥ C ⇔ 2^(RS) ≥ 2^C·3^(R²)；两边不会相等）。判断 (S,R) 落在哪一侧只需比较两个整数，不用 log₂3 的近似值，例如 (10,6)（R·δ = 2.94）：2^60 = 1152921504606846976 < 8·3^36 = 1200757082375992968，落在 G2.4 一侧。Lean 的 `G22 C` 对任意实数 C 定义；整数形式是初等等价，未写入 Lean。等价形式：E(w)/D = min \|xᵢ−xⱼ\|·\|xᵢ−xⱼ\|₂·\|xᵢ−xⱼ\|₃，最小值取遍 xᵢ ≠ xⱼ 的有理循环点（D 与 6 互素）。**必须限定本原串**：若 w = uᵐ，则 w 与 u 的有理循环点相同，E(uᵐ)/D(uᵐ) = E(u)/D(u) 不随 m 变，而 R·δ 按 m² 增长。例如平凡循环串的幂次 (10)ᵐ：E = D，R·δ ≈ 0.415·m²（m = 3 时 S = 6、R = 3、D = E = 37、R·δ = 3.74），对任何 C 都是反例。限定本原串对 G2 没有损失：最小周期 S 的循环的奇偶串一定是本原的 | 数值：长度 S ≤ 24 的本原串（D > 0）全部穷举：E ≥ D 的只有平凡循环串 01（R·δ = 0.415），R·δ·E/D 最大 2.12（S = 24、R = 12，串 000000011101111110110001）。R ≤ 17 穷举、R = 30、40 爬山搜索，最坏情形都满足 R·δ·E/D ≤ 2.5。**C 的硬下界**：(S,R) = (27,17)（R·δ = 0.946）的全部 312455 个本原串（旋转算一个）穷举，有 334 个 E ≥ D，最大 E/D = 1.5565，所以 C 必须 > 0.946（E 取遍全部 27 个旋转余项，与 Lean 的 `G22` 一致；只取 17 个奇数位置的旋转余项时是下文的 428 个，前者是后者的子集）。这些串都是 q 很大的 3n+q 的整数循环，例如 3n+1015513 有最小元 48199831 的循环，任意两个元素之差去掉 2、3 因子后都 ≥ 1580599 ≈ 1.56q；所以在 R·δ 小的地方，配对证书对 q > 1 的循环也会失败，C 不能省。**为什么取 3**：在已穷举的范围（S ≤ 24 全部，加上 (27,17)）内，E ≥ D 只出现在 R·δ = 0.415 和 0.946，3 留了约 3 倍余量。定死 C 以后 G2.2 可以被反驳：只要找到一个满足 2^(RS) ≥ 8·3^(R²) 且 E ≥ D 的本原串，它就不成立，那时再调大 C（Lean 的归约对任意 C 成立，不受影响）。搜索 1 < q < 2000、最小元 < 20000 得到的 2783 个 3n+q 循环全部满足 E < D，E/D 最大 0.56。但 R·δ·E/D ≤ 2.5 不是普遍规律：这些循环的串里有 248 个超过 2.5，最大 34（S = 636、R = 311、q = 1307），最短的是 S = 31、R = 18、q = 17；它们的 E/D 都等于 1/q，远小于 1，不影响 C 的选取。**「非连分数分母」不够**：27/17 不是渐近分数，上面 (27,17) 的串就是 E ≥ D 的例子（其幂次即上面那类反例）。平凡的抽屉原理只给出 E/D ≤ M/R，还差约 R·2^W 倍。加强版：用整数组合 Σλᵢcᵢ 代替两两之差（g 整除它，只要 0 < 去掉 2、3 后 < D 就排除），R = 17 的全部 428 个 E 存活者、R = 41 抽样的 3 个存活者都被「系数 ≤ 3 的两项」或「±1 的三项」组合排除。难点在于证明这样的组合不为 0；未证 | — |
| G2.3 | 设 G2.2 成立（C = 3；下面保留字母 C，推导对任意 C 都成立）。记 α = log₂3 的渐近分数为 pₙ/qₙ，对非平凡循环的参数 (S,R) 取 n 使 qₙ ≤ R < qₙ₊₁，则 \|pₙR − qₙS\| < C + 1。等价地，(S,R) = a(pₙ,qₙ) + b(pₙ₊₁,qₙ₊₁)，a, b ∈ ℤ，\|b\| ≤ ⌈C⌉（C = 3 时 b ∈ {−3,…,3}）。也就是说 S/R 是渐近分数，或是 pₙ₊₁/qₙ₊₁ 方向系数有界的中间分数。**注意**：必须指定 n，因为相邻渐近分数向量是 ℤ² 的幺模基，任何 (S,R) 对每个 n 都能这样表示，只有系数界有内容；第一个系数 a 没有绝对上界（约 ≤ (C+1)(aₙ₊₁+1)，aₙ₊₁ 为部分商）。**不能**归约到「R 是渐近分数的分母」：那需要 Legendre 判据 R·δ < 1/2，而 G2.2 只给 R·δ < C；R = 17、S = 27（R·δ = 0.95）就是反例，(27,17) = −2·(19,12) + 1·(65,41) | G2.2 成立即得（初等推导，未写入 Lean）：循环有 δ > 0（`cycle_pow_lt`），G ≤ E（`G_le_of_pair`），循环要求 G = D，故 G2.2 ⇒ R·δ < C。由克拉默法则 b = ±(pₙR − qₙS) = ±(R·εₙ − qₙ·δ)，εₙ = pₙ − qₙα，其中 \|R·εₙ\| < R/qₙ₊₁ < 1、0 < qₙ·δ < C·qₙ/R ≤ C | — |
| G2.4 | G2.3 剩下的 (S,R)（渐近分数及有界系数的中间分数）处，随机型串满足 D ∤ c。**精确版**（`G24 3`）：R·δ < 3（即 2^(RS) < 8·3^(R²)）的所有本原串，D ∣ c ⇒ c/D ≤ 2；不区分结构化 / 随机型（否则还要加上 G2.1，并给出两类的精确二分） | **核心难点**，未证。**已写入 Lean（待 CI 编译确认）的条件归约**：对任意实数 C，G2.2(C) ∧ G2.4(C) ⇒ G2（本文取 C = 3）；反过来 G2 ⇒ G2.4(C)，所以在 G2.2 之下 G2 ⇔ G2.4。证明：取循环的最小周期 S 和奇偶串 u；u 本原（否则周期更小）；R·δ ≥ C 时 G2.2 给出 E(u) < D，与 D ∣ c 矛盾；R·δ < C 时 G2.4 给出 n = c/D ≤ 2。G2.3 在逻辑上用不到 | `G2Reduction.lean`：`WordPrimitive`、`G22`、`G24`、`noNontrivialCycle_of_G22_G24`、`G2_of_G22_G24`、`G24_of_G2`、`G2_iff_G24_of_G22` |

### 第二层：更小的检验命题

| 小命题 | 内容 | 状态 | Lean |
|---|---|---|---|
| G2.A | **1-循环**（串 1ᵃ0ᵇ）：D ∣ 3ᵃ − 2ᵃ ⇒ a = b = 1。等价的约化形式：a ≥ 2 时 (2^{a+b} − 3ᵃ) ∤ (2ᵇ − 1) | **已在 Lean 中无条件证明**（`SteinerFinal.lean`）。文献：Steiner 1977（Baker 型对数线性型下界）。Lean 证明：a < 20002 用内核计算（`steiner_small`、`steiner_size_small`），a > 20000 用移植的 `Logs23.lam_lower`（两对数线性型的粗糙有效下界，插值行列式 + 正性论证，仍属 Baker/Laurent 一类方法） | `Steiner.lean`、`SteinerBaker.lean`、`SteinerFinal.lean`：`steiner_one_cycle`、`steiner_reduced` |
| G2.B | **m-循环**（m 组上升 + 下降段，2m 个参数）的整数性证明 | 拆成 B.1–B.3。文献已证 m ≤ 91（Hercher 2023，大小估计）；纯整数性证明未知 | `MultiPeak.lean` |
| G2.B.1 | 多峰循环的对数恒等式：每段 3^{aᵢ}(nᵢ+1) = 2^{aᵢ}(2^{bᵢ}nᵢ₊₁+1)，2^{aᵢ} ∣ nᵢ+1；Λ = S log 2 − R log 3 = Σ log((nᵢ₊₁+1)/(nᵢ₊₁+2^{−bᵢ}))，0 < Λ < Σ 1/(2^{aᵢ}−1) | **已在 Lean 中证明** | `MultiPeak.lean`：`peak_relation`、`peak_two_pow_dvd`、`peak_log_identity`、`peak_lam_pos`、`peak_lam_lt` |
| G2.B.2 | 排除所有上升段足够长的循环：R < qBr′ 且 Σ 1/(2^{aᵢ}−1) ≤ 10⁻¹⁰¹（特别地，所有 aᵢ ≥ 673）；R ≥ qBr′ 且 Σ ≤ exp(−10¹²ν⁵)；统一形式：所有 aᵢ ≥ 10¹³(⌊log₂ R⌋+1)⁵ 时不存在循环 | **已在 Lean 中无条件证明**（用 `Logs23` 的两对数下界） | `MultiPeak.lean`：`no_peak_cycle_of_sum_le`、`no_peak_cycle_of_sum_le_large`、`no_peak_cycle_long_ascents_bridge`、`no_peak_cycle_long_ascents` |
| G2.B.3 | 排除含大量短上升段或高度不均匀的循环 | 拆成 3a–3e；Σ 1/(2^{aᵢ}−1) 可能远大于 Λ 的下界，B.2 的方法失效 | `MultiPeak.lean` |
| G2.B.3 因子结构 | 去掉 2、3 因子后的单位部分 \(z_i\) 的峰间公因子、分段传递及整圈分布 | 约掉闭合分母中选定的素因子后，可读出每峰及每对端点的模因子。相邻两段下降在固定总长度时，可整除的拆分受约分后分母给出的间距限制 | `MultiPeakFactors.lean`、`MultiPeakResidues.lean`，`g3_1/README.md` 第 27–33 节 |
| G2.B.3a | 精确二进赋值 v₂(nᵢ+1) = aᵢ；对偶地 v₂(3^{aᵢ}uᵢ − 1) = bᵢ | **已写入 Lean**（待 CI 编译确认） | `v2_exact`、`v2_descent` |
| G2.B.3b | 奇数因子 uᵢ = (nᵢ+1)/2^{aᵢ}，加强上界 Λ < Σ 1/(2^{aᵢ}uᵢ − 1) | **已写入 Lean**（待 CI 编译确认） | `u_odd`、`lam_lt_u`、`u_bound_le` |
| G2.B.3c | 循环耦合方程组 3^{aᵢ}uᵢ + 2^{bᵢ} = 2^{a_{i+1}+bᵢ}u_{i+1} + 1 | **已写入 Lean**（待 CI 编译确认） | `coupled`、`coupled_int` |
| G2.B.3d.1 | 3 ∣ u_{i+1} ⇔ 2 ∣ bᵢ | **已写入 Lean**（待 CI 编译确认） | `three_dvd_u_iff` |
| G2.B.3d.2 | 精确三进赋值：v₃(u_{i+1}) = v₃(3^{aᵢ}uᵢ + 2^{bᵢ} − 1)；v₃(2ᵇ − 1) = 0（b 奇）或 1 + v₃(b)（b 偶）；aᵢ + v₃(uᵢ) ≠ v₃(2^{bᵢ} − 1) 时 v₃(u_{i+1}) 的精确值 | **已写入 Lean**（待 CI 编译确认） | `v3_u_succ`、`v3_two_pow_sub_one_odd/even`、`v3_u_succ_of_lt/gt` |
| G2.B.3d.3 | 保留下降段信息的上界 Λ < U₃ = Σ (2^{bᵢ} − 1)/(3^{aᵢ}uᵢ)，逐项严格小于 3b 的上界 | **已写入 Lean**（待 CI 编译确认） | `lam_lt_U3`、`U3_lt_U2` |
| G2.B.3d.4 | 二进与三进赋值的循环相容性 | 拆成 4a–4f | — |
| G2.B.3d.4a | 一般化三进赋值递推：v₃(u_{i+1}) ≥ min(aᵢ + v₃(uᵢ), v₃(2^{bᵢ} − 1))，两者不等时取等 | **已写入 Lean**（待 CI 编译确认） | `v3_u_succ_ge_min`、`v3_u_succ_eq_min` |
| G2.B.3d.4b | 全局最小赋值恒等式：minᵢ v₃(uᵢ) = minᵢ v₃(2^{bᵢ} − 1) | **已写入 Lean**（待 CI 编译确认） | `v3_global_min` |
| G2.B.3d.4c | 全局整除等价：∀i 3ᵏ ∣ uᵢ ⇔ ∀i 3ᵏ ∣ 2^{bᵢ} − 1 ⇔（k ≥ 1）∀i 2·3^{k−1} 整除 bᵢ | **已写入 Lean**（待 CI 编译确认） | `global_dvd_iff`、`global_dvd_iff_b` |
| G2.B.3d.4d | 引入三进赋值的对数上界：Λ < Σ (2^{bᵢ}−1)/3^{aᵢ+v₃(uᵢ)}，Λ < Σ 1/(2^{aᵢ}3^{v₃(uᵢ)} − 1)，Λ < 3^{−min v₃}·Σ (2^{bᵢ}−1)/3^{aᵢ} | **已写入 Lean**（待 CI 编译确认） | `lam_lt_U3_v3`、`lam_lt_u_v3`、`lam_lt_wmin` |
| G2.B.3d.4e | 相等情形下的单位抵消 | 待研究 | — |
| G2.B.3d.4f | 二进、三进单位的整体相容性 | 未解决 | — |
| G2.B.3d.5 | 奇数因子的整体分布估计 | 未解决 | — |
| G2.B.3e | 构造最终矛盾 | 未解决 | — |
| G2.C | 按长度 k 逐个检验：每个 G2(k) 是有限可判定的 | 小的 k 可直接计算；永远只覆盖有限个 k | — |
| G2.D | c mod D 在所有长度 k 的串上等分布，且误差项小于主项 | 未证；误差项需要突破平方根屏障（约 0.6√N） | — |
| G2.E | G(w) = gcd(c, D) 的上界：先证弱化版（如「含两种以上段长的串 G(w) < D」） | 完整版等价于 G2，未证。**已证的部分**：G(w) ≤ E(w)，以及判据「某个旋转余项的整数组合 Σλᵢcᵢ = 2ᵃ3ᵇz，0 < \|z\| < D ⇒ 不是循环」（数值上排除了所有测试过的串，见 G2.2）。**猜想形式**：G ≤ K_ε·A*·N_τ·D^ε，K_ε 与 R 无关，见 [G2-GCD.md](G2-GCD.md)；代数因子 A* 的四个候选定义及各自的反例（圆分块、Aurifeuillean、跨块抵消三族）在那里列出，可变常数见 [G2-K.md](G2-K.md)，分块定义的反例见 [G2-Levin.md](G2-Levin.md)。结式路线的对应命题是 [G11](G11.md) | `GcdBound.lean`：`G_le_of_pair`、`not_cycle_of_pair`、`not_cycle_of_combo`、`den_rotN`、`den_eq_one_iff` |
| G2.E′ | 两次不重叠相邻交换后得到自身旋转的串（间隔 l ≤ m + n，k ≥ 5）不是整数循环：G ≤ \|±3^{a+1} ± 2^{l+2}\| ≤ 3^{l+1} + 2^{l+2}，而 3^k < D² 除 (k,R) = (5,3)、(8,5)、(16,10) 外对一切 3^R < 2^k 成立 | **已写入 Lean（待 CI 编译确认）**：k ≤ 17 与 11 ≤ R ≤ 1110 用内核计算；R ≥ 1111 用 `bridge_gap_thm`/`bridge_value_thm`（Λ ≥ 10⁻¹⁰¹）和 `two_log_lower_thm`；三个特例单独处理 | `DoubleSwapFinal.lean`：`main_ineq`、`big_R_ineq`、`sq_lt_of_lam`、`exc_small`、`not_dvd_of_swap_bound`、`no_cycle_double_swap_rot` |
| G2.E″ | 组合判据的无条件闭合与窗口排除：Σλᵢcᵢ = 2ᵃ3ᵇz，0 < \|z\|，\|z\|² < 3^k ⇒ D ∤ c（k ≥ 5，(16,10) 另需 \|z\| < 6487）；若 w = pre·A·suf 的某个旋转是 pre·B·suf（A ≠ B，窗口长 L，2L ≤ k），则 w 不是整数循环；若多个旋转都只在同一窗口内不同、Σλᵢ = 0，则 z = Σλᵢ c(Bᵢ) | **已写入 Lean（待 CI 编译确认）**；k ≤ 16 的穷举核对：17234 个窗口串，无反例 | `WindowCombo.lean`：`not_dvd_of_G_sq`、`not_cycle_of_pair_sq`、`not_cycle_of_combo_sq`、`wRem_add_two_pow_le`、`no_cycle_window_rot`、`no_cycle_window_combo` |
| G2.F′ | 去掉 Rhin 假设（周期 S ≤ qBr′）：Λ = k log 2 − j log 3 ≥ k^{−14}/4096 对 1 ≤ k ≤ qBr′ 成立；于是周期 S ≤ qBr′ 的循环最小元素 log₂ n ≤ 15 log₂ S + log₂(4096/3)，接近机械串的循环满足 min(n/4, √S/4, S/(120 log₂ S + 112)) < d + 1；至多 6 次相邻交换的近机械循环只有平凡循环；旋转失配数 ≤ B 时 S < (3B(2W₀+28))²；低偏差候选必须通过短窗口整数检查（均限 S ≤ qBr′，无 Rhin 假设） | **已写入 Lean（待 CI 编译确认）**；j ≥ qBr′ 时 Logs23 只给出 exp(−10¹²ν⁵)，仍需 Rhin | `CycleMin.lean`：`RhinBoundUpTo`、`RhinBound.upTo`；各文件的 `*_upTo`；`NearMechanicalUncond.lean`：`rhin14_upTo_qBr`、`cycle_log_min_le_uncond`、`near_mechanical_swap_distance_lower_uncond`、`near_mechanical_swap_distance_sqrt_uncond`、`near_mechanical_cycle_length_bounded_uncond`、`near_mechanical_finite_verification_uncond`、`near_mechanical_one_swap_only_trivial_uncond`、`near_mechanical_six_swaps_only_trivial_uncond`、`cycle_period_bounded_of_rotation_mismatches_uncond`、`cycle_check_short_windows_of_nat_width_uncond` 等 |

### G2.1a 的有限检验

从最小旋转分子的位置开始编号，并使用最小周期。对两个不同位置，记 L 为共享的未来步数，P 为共享过去窗口里的奇数步数，W₀ᵢⱼ 为第 0、i、j 位的前缀偏差振幅。Lean 已证明，每个正整数循环的局部得分 L + P·log₂3 − W₀ᵢⱼ 必须严格小于 δ + log₂(R/(3δ·ln 2))。同一串的有限个见证取最大值后，仍满足该上界。

仅要求离机械词一次相邻交换，尚不足以保证超过阈值。S = 8、R = 5 的 11011100 属于这一类，其最大局部得分约为 2.245，阈值约为 5.074。

算术得分用 ν₂(cᵢ − cⱼ) 和 ν₃(cᵢ − cⱼ) 代替 L 和 P。对整数循环，cᵢ − cⱼ = D(xᵢ − xⱼ)，且 D 与 6 互素，因此得分仍满足同一严格上界，并且至少等于窗口得分。例如 11011100 的第 3、7 位（从 0 开始）有 c₇ − c₃ = 243，算术得分恰为 7，超过约 5.074 的阈值。同一斜率下的 11101100 的最大算术得分约为 3，仍通过这一必要条件。

有限命题 `G21SingleSwap65` 取 S = 65、R = 41。对任意截距的机械词交换一对不同的循环相邻位，再从最小旋转分子处编号，证明存在一对位置同时满足 L ≥ 12、P ≥ 1、W₀ᵢⱼ ≤ 3。这三个界已足够超过该斜率约 10.236 的阈值。枚举时只需取截距 0，再做所有相邻交换并按最小旋转分子去重，因为互素斜率的各截距给出同一旋转类。计算去重得到 46 个旋转类。Lean 定理 g21_single_swap65 逐项核查截距 0 的有效交换，沿旋转恒等式验证最小分子，并用 3/2 ≤ log₂3 ≤ 8/5 的有理区间验证偏差界。证书由 Lean 内核检查。

### 任意长度的机械词相邻交换

`near_mechanical_local_repeat` 给出统一界。设 0 < R < S，从任意截距的机械词出发进行 d 次循环相邻交换。存在同一对不同位置，共享未来至少 max(0, ⌊S/(2d+2)⌋−1) 位，且 W₀ᵢⱼ ≤ |S−R·log₂3| + (d+1)·log₂3。

当 gcd(R,S) = 1 时，模 S 的逆元给出一个非零移位，使机械词和它的旋转只可能在一对相邻位不同。当 gcd(R,S) > 1 时，移位 S/gcd(R,S) 保持原机械词不变，`near_mechanical_shared_window_repeated` 将公共窗口下界提高到 max(0, ⌊S/(2d+1)⌋−1)。每次交换为这类比较最多新增两对相邻错位候选。用隔一位的互不相交窗口试探，一对相邻位最多碰到一个试探窗口。偏差上界来自机械词的前缀计数公式，以及一次交换使任意两个前缀计数之差改变至多 1。

`cyclic_swap_lost_windows_le` 还证明了固定移位及窗口长度 ℓ ≤ S 时，一次交换最多使 2(ℓ+1) 个原先匹配的起点失配。取 S = 65、R = 41、d = 1 时，统一界给出 L ≥ 15，L − W₀ᵢⱼ > 11.5，已超过这组参数的循环阈值约 10.236。

### 距机械词固定交换次数的循环长度上界

设 S 为最小周期，m 为循环最小元素，并从 m 开始读取奇偶串。有限交换得到的词只需与该轨道奇偶串的前 S 位相同。令 F = max(0, ⌊S/(2d+2)⌋−1)，δ = S−R·log₂3。Lean 定理 near_mechanical_cycle_necessary 证明了 F < 2δ + (d+1)·log₂3 + log₂(R/(3δ·ln 2))，也保留了直接用 log₂(m) 的版本。

在 RhinBound C μ 下，当 m ≥ 8(d+1)/(3·ln 2) 时，near_mechanical_cycle_linear_log 给出 S/[4(d+1)] < (μ+1)·log₂ S + (d+1)·log₂ 3 + 2 − log₂(3C)。near_mechanical_cycle_length_bounded 把较小的 m 通过有限集合处理，给出只依赖 C、μ 和交换次数上限 d 的最小周期上界。定理覆盖任意截距和所有交换次数不超过 d 的候选串。

### 可执行的有限验证

`near_mechanical_cycle_length_lt_dyadic` 将对数不等式化为整数证书。取自然数 A、b 满足 μ+1 ≤ A、2⁻ᵇ ≤ C，令 K = 4(d+1)、D = 2(d+1)+2+b。只需验证 K(A(q+1)+D) ≤ 2^q，就有 S < min(2^q, K(Aq+D))。这个界适用于最小元素至少为 K 的候选。`checkSmallCycleMinima` 检查较小初值的下降时间。`checkNearMechanicalWords` 先用整数斜率条件筛选 (S,R)，再检查各截距及交换链的整除条件 (2^S−3^R) ∣ c。`near_mechanical_finite_verification` 将两类检查接入证明。

对于至多一次相邻交换，`near_mechanical_one_swap_only_trivial` 在 `RhinBound (1 / 4096) 14` 假设下排除所有非平凡循环。长度证书给出 S < 1464。Lean 内核验证了 2 至 1200 的初值均能在 81 步内降到自身以下。两组有理斜率界接着给出 S ≥ 149 和 m < 100000。剩余参数下，公共未来窗口至少为 31 位，而循环必要条件要求该长度小于 23。斜率界的整数幂比较也由 Lean 内核核查。

同一 Rhin 型假设下，`near_mechanical_six_swaps_only_trivial` 将排除范围扩大到至多六次循环相邻交换。长度上界为 S < 6244。内核核验了 2 至 16384 的初值均能在 105 步内降到自身以下，随后斜率界给出 S ≥ 401。对于 401 ≤ S < 485，有 m < 2¹⁵，公共窗口下界为 27 位，与循环必要条件给出的严格上界 26.7 位矛盾。对于 485 ≤ S < 6244，有 m < 2²¹，对应界分别为至少 33 位和小于 32.7 位。

### 随长度变化的交换距离与一般结构判据

在 `RhinBound (1 / 4096) 14` 下，若某个周期为 S、最小元素为 m 的循环串能通过 d 次相邻交换从任意截距的机械词得到，则 d+1 > min(m/4, √S/4, S/(120·log₂ S+112))。当 S ≥ 2²⁰ 时，化为 d+1 > min(m, √S)/4。这对每条交换链成立，也适用于最少交换次数。`near_mechanical_swap_distance_lower` 和 `near_mechanical_swap_distance_sqrt` 分别给出这两个界。

`cycle_word_rotation_mismatches_necessary` 可直接用于任意奇偶串。若某个非零循环移位的失配数小于 K，且前缀偏差的两两差均不超过 W，则令 L = max(0, ⌊S/K⌋−1) 后，整数循环必须满足 L < W + δ + log₂(R/(3δ·ln 2))。只要某个结构类能给出足够小的 K 和 W，这个条件就能排除相应候选。

### 低偏差能反推出多大的交换距离

令 α = log₂ 3，W 为前 S 步对数偏差的最大值与最小值之差，计数包括第 0 步和第 S 步。同斜率任意截距的机械词与候选串在每个前缀的奇步计数相差至多 W/α+1。把前缀计数差的绝对值相加，可构造一条长度至多 S(W/α+1) 的相邻交换链。`prefix_count_error_le_of_wordDrift` 与 `near_mechanical_of_small_wordDrift` 分别给出这两个界。

固定 W 时，这个长度阶可以达到。令 S=6k，把串写成 k 个 `00111b` 块，末位 b 由外层机械词选取，使总奇步数 R 满足 0 ≤ S−αR < α。每个块开头都有一对 00，同斜率的机械词在这些互不重叠的位对中各有至少一个 1。一次交换最多移走一个，因此对任意截距，距离至少是 k=S/6。同时 W ≤ 2α+2。对于 k≥2，这族串还有一个至多两处失配的非零循环移位，公共未来窗口至少长 2k−1。旋转失配数能直接反映这样的局部重复。`bounded_wordDrift_linear_swap_distance` 和 `zeroPairBlockWord_shared_window` 形式化了该构造。

扣除名义密度 R/S 后，还有精确阈值。令 C(i) 为前 i 位的奇步数，i 从 0 到 S。若 C(i)−iR/S 的最大值与最小值之差严格小于 1，该串恰好是同斜率某个截距的机械词。Lean 定理 `small_scaled_discrepancy_iff_mechanical` 使用整数尺度 S·C(i)−R·i。

### G2.1.1 最小旋转失配数的必要下界

`minRotationMismatchCount S w` 在 1 ≤ q < S 上取失配位数的最小值 Hₘᵢₙ。最小周期的奇偶串对每个非零位移均有失配。固定一个失配数为 H 的位移时，只要 H·L < S，就存在长度为 L 的公共未来窗口。取 L = ⌊(S−1)/Hₘᵢₙ⌋ 得到 S/Hₘᵢₙ < W+δ+log₂ m+1，其中 m 是循环最小元素。

由于 δ ≤ W，在 `RhinBound (1 / 4096) 14` 下还有 Hₘᵢₙ > S/(2W+15·log₂ S+log₂(4096/3)+1)。若 W ≤ W₀，则 Hₘᵢₙ > S/((2W₀+28)·log₂ S)；若再给出 Hₘᵢₙ ≤ B，则只能有 S < [3B(2W₀+28)]²。以上条件适用于任意奇偶串，长度 S 是轨道的最小周期。

### G2.1.3 低偏差候选的短窗口整数约束

`cyclicWindowResidue` 从每个循环奇偶窗口恢复唯一的模 2^L 代表元 aᵢ。若整个轨道在 [1,2^L) 内，候选串实现正整数周期的充要条件是所有 aᵢ > 0 且 T(aᵢ)=a[(i+1) mod S]。`checkCyclicWindowOrbit` 可直接计算。若 Hₘᵢₙ > 0，通过检查恢复出的周期就是最小周期 S。

在同一 Rhin 型假设下，若宽度上界 B 是自然数，取 L = 2B+15(⌊log₂ S⌋+1)+12 即可覆盖候选轨道的所有元素。`cycle_check_short_windows_of_nat_width` 证明此时任何低偏差循环候选都必须通过整数检查。也可由候选串自身的 δ 选窗，此版本使用 L > W+δ+log₂(R/(3δ·ln 2))，无需 Rhin 型下界。这个约束已经适用于高失配候选，整个低偏差、高失配类的排除仍待证明。G2.1.2 的固定块替换 gcd 上界与 G2.1.4 的统一结构分类也仍待证明。

`highMismatch65Word_no_cycle` 给出一个具体算例。这个 65 位串的宽度至多为 3，最小旋转失配数为 24。候选自身的对数差允许取 L=15。前两个窗口恢复出的状态为 9922 和 21345，由于 T(9922)=4961，整数约束直接排除了这条边。该例的排除无需 Rhin 型下界。

### G2 的窗口误差整除形式

令 aᵢ 是长度 L 的窗口解码状态，bᵢ 是第 i 位，定义有符号误差 eᵢ = (3^bᵢ·aᵢ+bᵢ−2aᵢ₊₁)/2^L。相邻的窗口重叠使这个除法整除。对前缀按 Eₖ₊₁ = 3^bₖ·Eₖ+2^k·eₖ 累积，初值为 0。整圈累积量记为 E_L，满足 c = Da₀+2^L·E_L。因为 D 是奇数，D ∣ c 当且仅当 D ∣ E_L。`g2_iff_windowError` 证明了对任意固定 L，改写整除前提后的命题与 G2 等价。

### 随窗口长度变化的误差序列

`windowError_gcd_eq` 给出 gcd(E_L,D) = gcd(c,D)，而 `windowError_zero_length` 给出 E₀ = c。按窗口长度每延伸一位，新的解码位就是 E_L mod 2，因此
`E_{L+1} = (E_L - D * (E_L mod 2)) / 2`。`windowError_eq_iterate` 证明从 c 直接迭代 `windowErrorNext` 即可恢复所有误差。

当 D > 0 时，c − D(2^L−1) ≤ 2^L·E_L ≤ c。特别地，2^L > c 后，序列落在有限整数区间 −D < E_L ≤ 0。一旦 E_L = 0，后续误差也都为零。当 c < D·2^L 时，E_L = 0 当且仅当 D ∣ c。于是 `g2_iff_windowError_zero` 将 G2 刻画为：对任意满足 G2 分母条件的奇偶串，若误差序列在第 L 步归零，那么此时解码出的整数 a₀ 至多为 2。

### G2 的局部进位形式

令 $x_i$ 为有理周期轨道，取 $\kappa\le1$，把 $\kappa x_i$ 向上取整到窗口同余类，得到 $n_i$。以 $H=2^L$ 除相邻状态的仿射误差，得到整数进位 $d_i=(2n_{i+1}-3^{b_i}n_i-b_i)/H$。从 $u_0=0$ 出发，在有理数上递推 $u_{i+1}=(3^{b_i}u_i-d_i)/2$。若整数候选的起点误差小于 $H$，则 `scaledCarryFails_iff_not_dvd` 证明，出现负数或非整数，或整圈未归零，等价于 $D\nmid c$。

当 $0\le\kappa\le1$ 时，首个非零进位若不等于 $-2$，候选立即被排除。首个进位为 $-2$ 时，下一进位若为偶数，候选仍被排除。`g2_iff_carryExclusion` 证明全称排除命题 `G2CarryExclusion` 等价于 G2。`carryExclusion_and_noDiv_iff` 进一步证明，它与「无发散轨道」（正整数轨道有界）合起来等价于完整的 Collatz 猜想。

### 关系

```
G2 ⇔ 无非平凡循环（Lean 已证）
├── 小的 k：G2.C 计算
├── 结构化的串：G2.1（整数部分 ✓）
├── 远离 log₂3 的 (S,R)（R·δ ≥ 3）：G2.2 ──┐
│                                          ├── 都可以用 G2.D 的等分布来攻（误差项是障碍）
└── G2.3 剩下的 (S,R) 处的随机型串：G2.4 ┘
    检验台阶：G2.A（m = 1）→ G2.B（m ≤ 91）→ 一般的 m
```

### 任何证明都必须通过的检验

| 检验 | 结构 | 结果 |
|---|---|---|
| 3n−1（等价于 3n+1 在负整数上） | 与 3n+1 相同，只是 D 的符号相反 | 有循环（5 → 7 → 10 → 5 等）；G2.A 的对应条件有解 a = 2, b = 1 |
| 3n+q，q = D | 前三个箭头完全相同，不动点变为 q·c/D | 每个串都给出整数循环 |
| 2-adic 整数 / 有理数 | 同上 | 每个串都有循环点 |

所以第四步（整数性矛盾）必须用到：D > 0、分子恰好是 c（不是 q·c）、并且只在 R 很大时生效。按 q 逐个代入的系统检验、各类思路的归结见 [G2-relativize](G2-relativize.md)。

### 分阶段排除与近期笔记（2026-12 中下旬）

下表收录尚未接入上文各节的笔记。各阶段按 δ 与 Rδ 的范围逐段证明 5G ≤ D（即 q ≥ 5）；第四阶段的剩余情形对应 Rδ ≥ 3、δ < 1/2 且 R 无界。

**阶段链**

| 笔记 | 内容 | Lean |
|---|---|---|
| [G2-stage2](G2-stage2.md) | 第二、三阶段：以 2^55、2^71 的收敛验证为外部输入，δ ≥ 7/8 或 δ ≥ 1/2 ⇒ 5G ≤ D | [G2Stage](CollatzLean/G2Stage.lean)、[G2StageCert](CollatzLean/G2StageCert.lean)、[G2StageData](CollatzLean/G2StageData.lean) |
| [G2-stage4](G2-stage4.md) | 第四阶段的有限范围：在 Bařina 2^71 验证下，R < 216172295973 且 Rδ ≥ 3 ⇒ 5G ≤ D；以及筛选方法的局限 | [G2Stage4](CollatzLean/G2Stage4.lean)、[G2Stage4Logs](CollatzLean/G2Stage4Logs.lean) |
| [G2-lambda6](G2-lambda6.md) | 本原奇偶串的统一界 ΛG < 6D | [G2Lambda](CollatzLean/G2Lambda.lean)、[G2LambdaGcd](CollatzLean/G2LambdaGcd.lean) |

**三块内积链**（S = 3s，R = 3r，P = 3^r，Q = 2^s，d = Q − P，H = P² + PQ + Q²）

| 笔记 | 内容 | Lean |
|---|---|---|
| [G2-triple-dot](G2-triple-dot.md) | 从常数项到三块内积：L = H(X₂ − X₀)，M = d(X₀ + X₁ + X₂)；是否存在切口使 0 < \|L\| < H | [G2TripleDot](CollatzLean/G2TripleDot.lean) |
| [G2-join](G2-join.md) | 把奇步的加一项分到两个三块投影 | [G2Join](CollatzLean/G2Join.lean) |
| [G2-join-closure](G2-join-closure.md) | 三刀闭合与整数格点：E(u,v,w) < 7H（等长时 < 28H）⇒ q ≥ 5；切口的存在性未证 | [G2JoinClosure](CollatzLean/G2JoinClosure.lean) |
| [G2-mirror-gcd](G2-mirror-gcd.md) | 两个方向的 gcd 乘积 h₊h₋ = t²·gcd(H/t, E/t²) 与第四阶段上界 | [G2MirrorGcd](CollatzLean/G2MirrorGcd.lean) |
| [G2-norm-dot](G2-norm-dot.md) | 约分后的椭圆内积 | [G2NormDot](CollatzLean/G2NormDot.lean) |
| [G2-ellipse-lift](G2-ellipse-lift.md) | 椭圆格点条件留下的公共小数部分 | [G2Ellipse](CollatzLean/G2Ellipse.lean)、[G2EllipseLift](CollatzLean/G2EllipseLift.lean) |
| [G2-cut-test](G2-cut-test.md) | 选切口不能使 \|L\| < H：给出每种切法都有 \|L\| > H 的本原串 | [G2CutTest](CollatzLean/G2CutTest.lean) |

**110 切口与前缀链**

| 笔记 | 内容 | Lean |
|---|---|---|
| [G2-plus-one](G2-plus-one.md) | 加一项放进相邻奇步：gcd(X, Y) = G；连续奇步转偶步的切口给出 G = gcd(A, B)、q = 3U − 2V | [G2PlusOne](CollatzLean/G2PlusOne.lean) |
| [G2-tail-factor](G2-tail-factor.md) | 110 后缀给出的 gcd | — |
| [G2-prefix-lcm](G2-prefix-lcm.md) | 前缀最小公倍数 K = lcm_i gcd(V, X_i)，G ≤ B/K；判据 B < KD ⇒ 5G ≤ D | — |
| [G2-prefix-multiplicity](G2-prefix-multiplicity.md) | 前缀之间的素数幂重数 | — |
| [G2-interval-bound](G2-interval-bound.md) | 中间子串的加权乘积 Ω^L ∣ H^s·W_L 与重复损失；损失约 S^{5/3} 比特，第四阶段不够用 | — |

**互素参数下的前缀与后缀**（gcd(S, R) = 1）

| 笔记 | 内容 | Lean |
|---|---|---|
| [G2-fixed-divisor](G2-fixed-divisor.md) | 固定分母、固定模数与大公因数的例外；文献中熵猜想（按 v3 量词）的反例族 | — |
| [G2-coprime-prefix](G2-coprime-prefix.md) | 互素步数下的最小点前缀 | — |
| [G2-height-time](G2-height-time.md) | 高度首次非正的时间能否小于周期：给出反例 | — |
| [G2-suffix](G2-suffix.md) | 后缀分子与模 3 反推；精确可达性的等价定理 | [G2Suffix](CollatzLean/G2Suffix.lean)（2026-12-22 接入根模块，CI 已通过，仅依赖三条标准公理） |

**方法检验与汇总**

| 笔记 | 内容 |
|---|---|
| [G2-relativize](G2-relativize.md) | 相对化检验：把 q = 5、7、13 代入检验新思路；"(S,R) 必互素"不成立于 3x+q；gcd、lcm、取模三种组合都归结为在理想 (c, D) 中找可证非零且小于 D 的元素 |
| [G-integrality](G-integrality.md) | 整数性 D ∣ c 在项目中的用法汇总（截至 2026-12-18） |

未归入笔记的 Lean 文件：[G2Resultant](CollatzLean/G2Resultant.lean)，合数模下的结式整除与一个高度多项式例子，与 [G11](G11.md) 的结式路线相关（2026-12-22 起接入根模块，待 CI 编译确认）。

### 文献核查（2026-12）

动手证明之前先查了每个小命题在文献里的状态。「同行评审」指已在期刊发表；预印本和 GitHub 上的结果没有经过审稿，只作参考。

| 小命题 | 文献状态 | 来源 | 对本项目的意义 |
|---|---|---|---|
| G2.1 的极端情形（Christoffel 串 = 最平衡的串） | **已证（同行评审）**：「高循环」（给定长度和奇数步数时元素最大的有理循环，奇偶串是上 Christoffel 串）都不是整数循环 | Knight, *Collatz high cycles do not exist*, Discrete Math. 349(3) 114812 (2026), doi:10.1016/j.disc.2025.114812 | 本项目已在 Lean 中独立证明了更强的结论：`MechanicalWord.lean` 的 `mechanical_word_no_cycle`、`mechanical_word_only_trivial`（机械串只有平凡循环）；闭式 c·(θ − 1) = θ^{R(S−1) − (a mod S)} 见 `ChristoffelClosedForm.lean` |
| G2.1 的一般情形（偏差 W 小但不是 Christoffel） | 有预印本声称，但**有错**：Fernández arXiv:2607.24844 的定理 7.3 已被找到反例（N = 3, r = 1）；第 8 节依赖它 | arXiv:2607.24844；Pith 审稿意见 | 仍是开放问题，值得做 |
| G2.2 / G2.3（E(w) < D） | 没有找到 | — | 用的是本框架自己的记号，可能是新问题 |
| G2.4（G2.3 剩下的 (S,R) 处的随机型串） | 开放（就是 G2 的核心） | — | — |
| G2.A（1-循环） | **已证（同行评审）**：Steiner 1977（用 Baker） | Steiner 1977；Rukhin arXiv:1805.10496 | 只有「不用 Baker」的证明还是新的 |
| G2.B（m-循环） | **已证 m ≤ 91（同行评审）**：Hercher 2023，2026 年 6 月有勘误。m ≤ 101、m ≤ 110 等是未审稿的 Lean 项目（依赖验证到 2⁷¹ + Rhin） | Hercher, J. Integer Seq. 26 (2023) 23.3.5；arXiv:2201.00406；GitHub justinalick/collatz-m-cycles-101-lean、LeeMarshall1113/collatz-m-cycles | 继续推 m 主要靠计算，不建议投入 |
| G2.C（逐个 k 计算） | 已做到很远：非平凡循环至少有 1.375·10¹¹ 个奇数元素，长度至少 10439860591 | Eliahou 1993；Sinisalo 2003；GitHub seanbreeden/collatz-cycle-bounds | 不必再做 |
| G2.D（c mod D 的分布） | 部分结果（未审稿）：固定的 d ∣ D（d ≥ 5，与 6 互素）时，d ∣ c 的串约占 1/d，误差指数小。**d = D 本身（随 k 增长）的情形没有结果** | GitHub konan108/collatz-numerator-equidistribution（Lean，AI 辅助，未审稿） | 固定模数已有人做；「模数 = D」仍开放 |
| G2.E（gcd(c, D) 的上界） | 没有找到对**项数一致**的 gcd 不等式，既无定理也无猜想。已有的 gcd 猜想形状不同：Ailon–Rudnick 猜想和 Silverman 的 Conjecture 10 断言 gcd 无穷多次回到初值（下界不变大），与所需的上界互不蕴含。形状对的都不一致：Silverman 的 Thm 2、Thm 6 条件于 Vojta 且常数依赖 (X,Y,A,k,S)；Corvaja–Zannier、Levin 2019 是定理但常数依赖变量个数；唯一的多项推广 Browkin–Brzeziński n 猜想把指数放大到 2n−5，方向相反；Noubissie 2026 的定量版本中例外超曲面个数对变量个数双指数。abc 不适用（Rozier 的结论是 abc 很不可能蕴含 Collatz，因 Collatz 的表达式项数无界）。G(w) 的旋转不变性有其他 Lean 项目也做了 | Silverman, Monatsh. Math. 145 (2005), arXiv:math/0407415；Levin, Invent. Math. 215 (2019) 493–533；Bugeaud–Corvaja–Zannier, Math. Z. 243 (2003) 79–84；Browkin–Brzeziński 1994；Hölzl–Kleine–Stephan 2025；Noubissie arXiv:2611.11341；Rozier, Experimental Math. 2025, arXiv:2306.15284 | 弱化版可能是新的。猜想的陈述、A* 的候选定义与三类反例见 [G2-GCD.md](G2-GCD.md)；"乘计数因子而不放大指数"这个形状在文献中未见 |
| G2.F（循环最小元素的超多项式下界） | 没有找到。已知的都是上界（Rhin ⇒ m ≲ R^{14.3}）或长度下界 | — | 开放。`CycleMin.lean` 已证：Rhin（作为假设）+ G2.F ⇒ 非平凡循环的奇数步数 j 有界，G2 只剩有限检查；排序下界经动力学至多传给最小元 R^{1.053}，见 [G2F-transfer.md](G2F-transfer.md)；单独设为 [G10](G10.md)：在 Rhin 下 G10 ⇔ G3，且 Lean 的 `G2F` 因未限定最小周期而实际等价于 G2 |

结论：G2.A、G2.B、G2.C 以及 G2.1 的 Christoffel 端点都已有人证明；还开放、值得投入的是 **G2.1 的一般情形、G2.2、G2.E 的弱化版和 G2.F**（G2.4 是核心，最难）。

## 研究方向：像 ζ 函数那样研究循环点

这一节不以「找矛盾」为目标，而是把循环点当作复变量 s 的函数来研究它本身的性质。

### 对象

把映射里的 3、2 换成 3ˢ、2ˢ：奇数步 x ↦ (3ˢx + 1)/2ˢ，偶数步 x ↦ x/2ˢ（s = 1 就是 T）。
对长度 S、奇数步数 R 的串 w，令 uₜ = 3^{aₜ}·2ᵗ（aₜ = 第 t 步之后的奇数步数），

* N(s) = Σ_{奇数位} uₜˢ，P(s) = Σ_{偶数位} uₜˢ；
* 循环点 x_w(s) = N(s) / (2^{Ss} − 3^{Rs})，s = 1 时就是 c/D；
* 奇数步的不动点 f(s) = 1/(2ˢ − 3ˢ)，s = 1 时就是 −1；
* **完备化函数** g_w(s) = x_w(s) / f(s) = (2ˢ − 3ˢ)·N(s) / (2^{Ss} − 3^{Rs})，s = 1 时 g_w(1) = −x。

### 已在 Lean 中证明（`SignedSum.lean`、`Completed.lean`）

| 性质 | 内容 | Lean |
|---|---|---|
| 伸缩恒等式 | 2^{Ss} − 3^{Rs} = (2ˢ − 1)·P(s) + (2ˢ − 3ˢ)·N(s)；在任意域上对任意 A、B 成立 | `telescope_AB`、`wD_eq_sub` |
| 以 −1 为基点 | x = −1 + P/D，且 x + 1 = Σᵢ (P/2ˢ)(3ᴿ/2ˢ)ⁱ（正项级数） | `cycle_point_eq_neg_one_add`、`hasSum_cycle_point_add_one` |
| **函数方程** | g_w(−s) = g_{w*}(s)，w* 是倒读的串（时间反演） | `gAB_reflect`、`gS_neg` |
| 回文串 | w = w* 时 g_w 是 s 的偶函数 | `gAB_palindrome` |
| 回到原问题 | g_w(1) = −c/D | `gS_one`、`gAB_two_three` |

类比：ζ(s) 的函数方程要乘上 Γ 因子和 π 的幂才变成干净的 ξ(s) = ξ(1−s)；这里除以奇数步的不动点 f(s)，
就把 x_w(−s) = −6ˢ·x_{w*}(s) 里的 −6ˢ 消掉，得到干净的 g_w(−s) = g_{w*}(s)。

### 数值观察（未证明）

* **极点**：分母的零点是 sₙ = 2πin/Λ，Λ = S·ln 2 − R·ln 3，全部在虚轴上。连分数分母处 Λ 极小，极点间距 2π/Λ 很大，
  所以「2ˢ 与 3ᴿ 有多接近」变成了极点间距。留数是 N(sₙ)/(Λ·3^{R·sₙ})，由串上的指数和决定。
* **显式公式**：对串 11010010（x = 19/25 = 0.76），极点部分分式和 Σ Res/(1 − sₙ) 收敛到约 4.04，而不是 0.76，
  说明还需要一个整函数修正项。

### 开放问题

1. 找出显式公式的修正项，把 x_w(1)（或 g_w(1)）写成「极点之和 + 修正」（类比 Riemann 显式公式）。
2. N_w(s)、g_w(s) 的零点分布；回文串的零点关于 s = 0 对称，是否落在某条线上？
   整数循环的串（如 3n−1 的真循环）的零点有没有特殊之处？
3. 把所有串合成一个函数：例如对所有有理循环 γ 取 Euler 乘积 ∏ (1 − q_γ^{−s})^{−1}（类比 Selberg / Ruelle ζ 函数）。

## 交替幂和生成函数 F(z)

### 定义

给一个指数序列 k₁, k₂, …，定义

  F(z) = Σ_{n≥1} (−1)ⁿ · n^{kₙ} · z^{n−1}。

开头的 −1 正好是 n = 1 那一项（(−1)¹·1^{k₁} = −1）。
这个 −1 和上一节的基点 −1（奇数步的不动点，x = −1 + P/D）是同一个数。

z = 1 时形式上得到交替和 Σ (−1)ⁿ n^{kₙ}。当指数序列有上界时，级数在 |z| < 1 内绝对收敛。若 z 从左趋于 1 时有有限极限，该极限就是交替和的 Abel 和。

### 常数 k：Euler 多项式（已在 Lean 中证明，`Eulerian.lean`）

kₙ ≡ k 时可以完全算出来：

  **F(z) = −A_k(−z) / (1 + z)^{k+1}**，

其中 A_k 是 Euler 多项式：A₁ = 1，A₂ = 1 + z，A₃ = 1 + 4z + z²，A₄ = 1 + 11z + 11z² + z³，A₅ = 1 + 26z + 66z² + 26z³ + z⁴，…
它的系数（Euler 数）满足 E(k+1, i+1) = (i+2)·E(k, i+1) + (k−i)·E(k, i)。

| 性质 | 内容 | Lean |
|---|---|---|
| 首项 | F 的常数项是 −1 | `FPS_coeff_zero` |
| 乘 n = 求导 | Σ n^{k+1} zⁿ = z·d/dz Σ nᵏ zⁿ | `powPS_succ` |
| Euler 多项式的递推 | A_{k+1} = (1 + kz)·A_k + z(1 − z)·A_k′ | `eulPS_succ` |
| 闭式（不交替） | (Σ_{n≥1} nᵏ zⁿ)·(1 − z)^{k+1} = z·A_k(z) | `powPS_mul` |
| 闭式（交替） | **F(z)·(1 + z)^{k+1} = −A_k(−z)** | `X_mul_FPS`、`FPS_mul` |
| 次数 | i ≥ k 时 E(k, i) = 0，A_k 是 k − 1 次多项式 | `eul_eq_zero` |
| **函数方程** | E(k, i) = E(k, k−1−i)，即 A_k(z) = z^{k−1}·A_k(1/z) | `eul_palindrome` |

（Lean 里是形式幂级数 ℤ⟦X⟧ 上的恒等式，所以不涉及收敛问题。）

### 与 ζ 函数的对照

| ζ(s) | F(z)（常数 k） | 状态 |
|---|---|---|
| 函数方程 ξ(s) = ξ(1−s) | A_k 系数回文：z ↔ 1/z 对称 | Lean 已证 |
| 黎曼猜想：非平凡零点都在一条线上 | A_k 的零点**全是负实数**（在一条射线上），并且关于 z ↔ 1/z 成对 | 已知定理（Frobenius 1910），未形式化；k ≤ 12 数值验证 |
| 负整数处的值 ζ(−k) | Abel 值 F(1) = −A_k(−1)/2^{k+1} = −η(−k) = (2^{k+1} − 1)·ζ(−k) | k ≤ 12 精确验证，未形式化 |
| 平凡零点 ζ(−2m) = 0 | k 为偶数时 A_k 是奇数次回文多项式，−1 必是零点，所以 F(1) = 0 | 由回文性直接推出 |

例：k = 1 时 F(z) = −1/(1 + z)²，F(1) = −1/4 = −η(−1)；k = 2 时 F(z) = −(1 − z)/(1 + z)³，F(1) = 0。

### 变化的 kₙ：怎么接到考拉兹串上

真正要研究的是 kₙ 随 n 变化的情形。两种自然的选法：

1. **kₙ = 第 n 步的奇偶位 bₙ ∈ {0, 1}**，按串的长度 S 周期重复。
   把 n 按模 S 分组，每组是 (−z)^S 的几何级数（乘以 m 的 ≤ 1 次多项式），所以 F 是**有理函数**，
   极点只在 (−z)^S = 1 上，阶数 ≤ 2。常数 k 时的「全部零点在负实轴上」在这里是否还成立，是第一个要看的问题。
2. **kₙ = aₙ = 第 n 步之后的奇数步数**（伸缩和里的指数）。这时 nᵏ 的增长随串变化，更接近 N、P 本身。

两者可以合成一个两变量函数：把 3^{aₜ}·2ᵗ 换成 y^{aₜ}·zᵗ，就是上一节的 N(y, z)、P(y, z)
（`NAB`、`PAB`，A = z、B = y）。伸缩恒等式 z^S − y^R = (z − 1)P + (z − y)N 对任意 y、z 成立（`telescope_AB`）。

### 欧拉乘积的 Mellin 恒等式

设 $\sigma=\operatorname{Re}s>0$ 且 $\sum_{m\ge1}|b_m|m^{-\sigma}<\infty$。
若对每个 $t>0$ 都有收敛的乘积分解 $-F_k(e^{-t})=\prod_{m\ge1}(1-e^{-mt})^{b_m}$，则

$$
\mathcal M[\log(-F_k(e^{-t}))](s)=-\Gamma(s)\zeta(s+1)B(s),\qquad
B(s)=\sum_{m\ge1} b_m m^{-s}.
$$

Lean 定理 `mellin_log_neg_alternatingPowerSeries` 用 `HasProd` 表达乘积分解。
`mellin_eulerProductLog` 直接从因子对数的级数出发。Lean 中的下标 `n` 对应公式中的 `n + 1`。

### 交错 zeta 函数与 Fermi–Dirac 积分

| 恒等式 | 条件 | Lean |
|---|---|---|
| $\eta(s)=\sum_{n\ge1}(-1)^{n-1}n^{-s}=(1-2^{1-s})\zeta(s)$ | $\operatorname{Re}s>1$ | `hasSum_alternating_zeta` |
| $\int_0^\infty \frac{t^{s-1}}{1+e^t}\,dt=(1-2^{1-s})\Gamma(s)\zeta(s)$ | $\operatorname{Re}s>1$ | `mellin_inv_one_add_exp` |
| 同上 | $\operatorname{Re}s>0$，$s\ne1$ | `mellin_inv_one_add_exp_of_re_pos` |
| $\int_0^\infty \frac{dt}{1+e^t}=\log 2$（上式在 $s=1$ 的值） | $s=1$ | `mellin_inv_one_add_exp_one` |
| $\int_0^\infty t^{s-1}\log(1+e^{-t})\,dt=(1-2^{-s})\Gamma(s)\zeta(s+1)$ | $\operatorname{Re}s>0$ | `mellin_log_one_add_exp_neg` |

证明：$1/(1+e^t)=\sum_{n\ge1}(-1)^{n-1}e^{-nt}$、$\log(1+e^{-t})=\sum_{n\ge1}(-1)^{n-1}e^{-nt}/n$，再用 Mathlib 的 `hasSum_mellin` 逐项积分；η 与 ζ 的关系由奇偶拆分得到。
推广到 $\operatorname{Re}s>0$ 用的是解析延拓：左边由 `mellin_differentiableAt_of_isBigO_rpow_exp` 在右半平面可微，右边在 $s\ne1$ 处可微；右半平面去掉 $1$ 是连通的（四个凸集拼接），再用恒等定理 `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` 从 $\operatorname{Re}s>1$ 延拓过去。
$s=1$ 单独处理：Mathlib 的 `riemannZeta 1` 是约定值，$(1-2^0)\cdot\zeta(1)=0$ 不是极限值，所以直接用原函数 $-\log(1+e^{-t})$ 算出 $\log 2$。
第三个积分的被积因子就是 $P_S$ 中的 $\log(1+e^{-y})$。

### 交替倒数幂 Dirichlet 级数

`alternatingReciprocalSeries` 定义 $H_k(s)=\sum_{n\ge1}(-1)^n/n^{s+k_n}$。
若存在统一下界 $k_n\ge a$，则在 $\operatorname{Re}s+a>1$ 时绝对收敛（`summable_norm_alternatingReciprocalTerm`）。
正整数指数可取 $a=1$，所以 $\operatorname{Re}s>0$ 足以保证绝对收敛。
若统一下界 $a>1$，`hasSum_alternatingReciprocalSeries_zero` 证明实数级数
$X=\sum_{n\ge1}(-1)^n/n^{k_n}$ 收敛且 $H_k(0)=X$。
只要求 $k_n$ 为正整数时，取 $k_{2j}=1$、$k_{2j-1}=2$，偶数项的和按调和级数发散，奇数项的绝对值之和有限，因此 $X$ 发散到 $+\infty$。

### 开放问题

1. 让 kₙ 偏离常数（例如只改一位），A_k 的实零点怎样移动？会不会离开实轴？（类比：零点对扰动的稳定性。）
2. 对真实的考拉兹串（以及 3n − 1 的真循环 5 → 7 → 10 → 5），F 的零点、极点和 F(1) 有什么规律？
   整数循环的串和非循环的串在 F 上能不能区分？
3. 变化 kₙ 时，F(1) 的 Abel 值是否还能写成 ζ / η 在若干点的值的组合（上面 mod 6 加权时得到
   (1 − 2^{k+1})(1 − 3^{k+1})ζ(−k)，正好出现 2 和 3）？

## 奇数步级数的发散形式

令 $R_i(x)$ 为合并映射 $T$ 的前 $i$ 步中的奇数步数。`TReachesOne_iff_oddStepSeries_diverges` 证明，对每个 $x\ge1$，轨道到达 $1$ 当且仅当 $\sum_{i=1}^N 2^i/4^{R_i(x)}\to+\infty$。到达 $1$ 后，通项每两步重复。始终未到达 $1$ 时，奇数轨道值至少为 $3$，因此可用几何级数比较证明收敛。全称版本是 `collatzConjecture_iff_oddStepSeries_diverges`。

## 使用

```
lake build                 # 编译全部
lake env lean Check.lean   # 检查公理
```

注意：第一次编译时多个文件并行加载 Mathlib 可能内存不足（"failed to allocate"）；
此时逐个编译即可，例如 `lake build CollatzLean.Structure`。
用 VS Code 安装 "Lean 4" 扩展后打开本文件夹，可以交互查看每一步证明的目标状态。
