# 带符号 / 非良基载体上的矩阵解释与 YAH 系统 𝒯（维数 1、2、3）

记号。𝒯：`ad→d, bd→gd, ae→ea, af→eb, ag→fa, be→fb, bf→ga, bg→gb, ce→cb, cf→caa, cg→cab`（a,b＝二进制 0,1；e,f,g＝三进制 0,1,2；c＝左端 ◁；d＝右端 ⊿）。𝒯′：把 `bd→gd` 换成 `bd→fd`（3x−1）。两种复合约定：**LTR**（YAH 的数值读法，首字母先作用，$[uv]=[v]\circ[u]$）与 **RTL**（项记法 $u(v(x))$，d 在最内层，$[uv]=[u]\circ[v]$）。SRS 终止性在串反转下不变，所以两种约定都合法，结论须对两者都检验。
标注：**【文献】** 有出处；**【证】** 本笔记给出完整短论证；**【实验】** 本地脚本结果（脚本在 `scripts/signed_matrix_exp.py`、`signed_matrix_exp2.py`、`signed_matrix_1d.py`，日志在 `scripts/out/signed_*.log`）；**【推断】** 未完全写细的主张。

总判断（先行）：
1. 所有“负系数”框架都只是在非良基载体上补一个良基条件：要么截断到 ℕ（$\max\{0,\cdot\}$），只得到弱单调，因此**只能用在依赖对（DP）/约化对里**；要么限制定义域到一个锥 / 多面体，矩阵必须保锥。没有一个框架真正离开良基序。
2. **【证】维数 1 对 𝒯 与 𝒯′ 都是死的**：任何 1 维仿射单调解释（ℕ、或 ℝ 上的 δ-序）若弱定向 11 条规则，则 a,b,e,f,g 的斜率全为 1、平移全为 0，因而一条规则也删不掉。证明只用斜率的乘法交换性，与约定、与 bd→gd/fd 无关。
3. **【证】维数 2 的“带符号”解释不比非负实矩阵强**：二维闭尖锥都是单纯锥，共轭后变成 $\mathbb R^2_{\ge0}$ 上的非负矩阵；只在第一分量上排序的“绝对正”序会迫使第一行为 $(m,0)$，直接退化到维数 1。维数 3 起才有真正新的锥（≥4 条极射线的多面体锥、Lorentz 锥）。
4. **【证 + 实验】转移引理**：𝒯′ 的 3x−1 循环（值 5,7,10 与 17-循环）用到了 𝒯′ 的**全部 11 条**规则，也用到全部三条 C-依赖对。所以对 𝒯 的任何一步有用的删规则（或删 C-依赖对）证书都必须**不**弱定向 `bd→fd`；又因为它弱定向 `bd→gd`，必有某点 $x$ 使 $[gd](x)\not\ge[fd](x)$。这是显式的“+1 被用到”的代数痕迹：证书在右端必须把三进制数字 1 排得**不低于**数字 2，与数值序相反。
5. **【实验】** 自然矩阵（维数 1/2/3，系数上限 7/4/3，两种约定）在 𝒯 与 𝒯′ 上都删不掉任何规则；arctic-below-zero（维数 1、2）在 DP 框架下把问题恰好削到三条 C-依赖对 `c#e→c#b, c#f→c#aa, c#g→c#ab` 后卡住，与转移引理的预测一致。
6. **【证】** “𝒯 有指数长推导”这一前提不成立（至少未被证明）：c 与 d 是墙，推导分解为独立段，只有 `c w d` 段可能长，其长度 = Collatz 步数 × 多项式；已证下界只有二次。所以 DC 不强迫解释具有指数增长；真正的障碍是第 2–4 条的代数刚性。

---

## Q1. ℤ/ℚ/ℝ 上带负系数解释的精确定义、严格性与良基条件

### Takeaway
三个主流框架：(i) Hirokawa–Middeldorp 的负常数，$f_{\mathbb N}=\max\{0,f_{\mathbb Z}\}$，只要求 $f_{\mathbb Z}$ 弱单调，得到的是约化对而非单调代数；(ii) Fuhs 等的 max-多项式，可含减法，但含减法时 ≿ 不再单调，需要“非单调约化对”的额外条件（可用规则 ≈、一般可用规则）；(iii) 矩阵解释的实数 / 多面体推广，良基性靠 δ-序或把定义域限制到线性不等式系统（Waldmann 2015）。arctic below zero 用 ℤ∪{−∞} 系数，另加绝对正条件。

### Cited Findings
- **Hirokawa–Middeldorp (AISC 2004, LNCS 3249, 185–198)**，§3 负常数：ℤ 上 $>$ 非良基，而直接限制到 ℕ 会使 $x-1$ 无定义；按 Dershowitz–Hoot 的观察，把解释改为 $p_{\mathbb N}(x)=\max\{0,x-1\}$。**Def. 3**：若每个 $f_{\mathbb Z}$ 在所有自变量上弱单调，则诱导代数 $f_{\mathbb N}(x_1,\dots,x_n)=\max\{0,f_{\mathbb Z}(x_1,\dots,x_n)\}$。**Lemma 4**：此时 $(\ge_{\mathbb N},>_{\mathbb N})$ 是约化对。作者指出这种序**没有（弱）子项性质**；对 $C_\varepsilon$-相容性，取 $\mathrm{cons}_{\mathbb N}(x,y)=\max\{x,y\}$ 即可。负**系数**（如 $x-y$）需另一套方法（§4）— [Hirokawa–Middeldorp 2004 PDF](https://www.jaist.ac.jp/~hirokawa/materials/04aisc.pdf)
- 这些解释在 DP 框架下使用：Thm 1 要求依赖图的每个环有约化对 $(\gtrsim,>)$ 使 $R\subseteq\gtrsim$、$C\subseteq\gtrsim\cup>$ 且至少一条 DP 严格 — [同上](https://www.jaist.ac.jp/~hirokawa/materials/04aisc.pdf)；TTT 使用 $x-1$、$x-y$ 型解释 — [Hirokawa–Middeldorp, Tyrolean Termination Tool (IC 2007)](https://typeset.io/pdf/tyrolean-termination-tool-techniques-and-features-1el5xsgs84.pdf)
- **Fuhs, Giesl, Middeldorp, Schneider-Kamp, Thiemann, Zankl, “Maximal Termination”（RTA 2008；AIB-2008-03 修订版）**：用（可能带负系数的）多项式加 max 函数。**Def. 13**：max-多项式集 $P_M$ 是含 $M$ 与变量、对 $+,-,*,\max$ 封闭的最小集。只用不含减法的 max-多项式时，$(\gtrsim_{Pol},\succ_{Pol})$ 是 $C_\varepsilon$-相容的单调约化对。含减法时 ≿ 可能不单调：Ex. 4 说明直接用 Thm 2 会错误地证明终止；**Thm 5**（非单调约化对处理器）要求 (a) $P\cup U(P)$ 不复制且 $U(P)\subseteq\approx$，或 (b) $R\subseteq\approx$；作者随后用单调性规格 ν 与“一般可用规则”（Def. 7, Thm 10）放宽 — [Fuhs et al., Maximal Termination, tech. report](https://verify.rwth-aachen.de/giesl/papers/MAXPOLOreport.pdf)
- **矩阵解释的多面体定义域**：Waldmann (RTA 2015, LIPIcs 36, 318–333) 把矩阵解释限制到“满足一组线性不等式的定义域”，用可表为约束程序的证书证明这种限制是容许的；与复杂度界、依赖对正交，并讨论与可用规则判据的关系。全文的精确定义（是否允许负系数、严格序如何定义）本次没有读到 — [DROPS 摘要页](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.RTA.2015.318)；[作者页](https://www.imn.htwk-leipzig.de/~waldmann/etc/polyhedral)
- 有理数矩阵在一定条件下可变换为更大维数的自然数矩阵（Lucas, AISC 2010；摘要未列条件）— [arXiv:1007.0143](https://arxiv.org/abs/1007.0143)；实数矩阵严格强于有理数矩阵，有理数矩阵又严格强于自然数矩阵，维数层级也无穷（Neurauter–Middeldorp, LPAR 2012，仅核对摘要）— 见前一轮笔记 `考拉兹终止性构造证书/interpretation_limits.md` Q1
- Neurauter–Zankl–Middeldorp (LPAR 2010) 把三角矩阵的多项式 DC 界推广到实（代数）数矩阵 — [Springer 页（经检索摘要）](https://www.doi.org/10.1007/978-3-642-16242-8_39)
- arctic below zero：系数取 ℤ∪{−∞}，需附加条件保证良基；在 Coq/CoLoR 中验证 — [Koprowski–Waldmann 2009](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- YAH 的 prover 同时实现自然矩阵、arctic、tropical 三类解释；arctic 允许负宽度（`--negwidth`），但代码明确拒绝“全终止 + 负数”（`Arctic interpretations can only use nonnegative numbers in full termination`），即负数只在 DP（相对 top 终止）模式下可用 — 本地仓库 `yah/repo/prover/main.py`（[rewriting-collatz](https://github.com/emreyolcu/rewriting-collatz)）

### Inferences
- **【证】δ-序下单调性迫使对角主元 ≥1。** 在 ℝ≥0 上用 $x>_\delta y\iff x\ge y+\delta$ 时，1 维仿射 $mx+k$ 要保持 $>_\delta$，必须 $m\delta\ge\delta$，即 $m\ge1$。矩阵情形下对应“第一行第一列 ≥1”（EWZ 的严格单调条件）。所以实数框架**不能**用斜率 <1 来压缩。
- **【证】负常数在全终止中不可用。** $\max\{0,x+k\}$（$k<0$）在 $x\in[0,-k]$ 上为常数，不严格单调，所以只能作为约化对用在 DP 里。这与 YAH prover 的实现限制一致。
- **【证】锥序的统一形式。** 设定义域 $D\subseteq K$，$K$ 为闭凸锥，弱序 $x\ge_K y\iff x-y\in K$，严格序 $x>y\iff x-y\in K$ 且 $\lambda(x-y)\ge1$（$\lambda$ 为在 $D$ 上下有界的线性泛函）。仿射映射 $x\mapsto Mx+v$ 弱单调 $\iff MK\subseteq K$（保锥），并须 $MD+v\subseteq D$。规则 $\ell\to r$ 弱定向 $\iff$ $[\ell](x)-[r](x)\in K$ 对一切 $x\in D$。当 $D=K\cap\mathbb Z^d$ 且 $D$ 张成 $K$ 时，这等价于 $(M_\ell-M_r)K\subseteq K$ 且 $v_\ell-v_r\in K$。正交锥 $K=\mathbb R^d_{\ge0}$ 时就是 EWZ 的逐项比较。Waldmann 2015 的多面体定义域即 $K$ 为多面体的情形（具体形式待核实）。
- **【证】只在第一分量上排序会塌缩到维数 1。** 若弱序为 $x\ge y\iff x_1\ge y_1$（$K$ 是半空间 $\{x_1\ge0\}$，非尖锥），保锥条件 $MK\subseteq K$ 迫使 $M$ 的第一行为 $(m_{11},0,\dots,0)$，$m_{11}\ge0$。于是第一分量自成一个 1 维仿射解释，其余分量对序没有贡献，下面 Q2 的 1 维定理直接适用。一般地，$K$ 的线性空间 $L=K\cap(-K)$ 被所有 $M$ 保持；商掉 $L$ 后得到尖锥上的低维解释。所以可以不失一般性地只考虑尖锥。

### Gaps
- Waldmann 2015 全文（定义域的精确形式、负系数条件、对 SRS 的实验）没有读到；Neurauter–Middeldorp 的实数矩阵 δ-序条件只依据标准论证，没有读到原文条款。
- 2021 年 YAH 之后，检索没有发现把矩阵解释（任何变体）用于 Collatz 重写系统的新论文 — [检索结果仅返回 YAH 与相关旧文](https://arxiv.org/abs/2105.14697)。

---

## Q2. 维数 1、2、3 的结构性不存在定理与增长约束

### Takeaway
维数 1：**严格证明**任何单调仿射解释（ℕ，或 ℝ 上 δ-序）都删不掉 𝒯 或 𝒯′ 的任何规则；DP 框架下的 $\max\{0,mx+k\}$ 在无穷远处同样塌缩。维数 2：带符号锥序等价于非负实矩阵；SAT 实验显示小系数自然矩阵删不掉任何规则，arctic-below-zero 在 DP 下卡在三条 C-依赖对上。维数 3 起出现非单纯锥，但没有理论或实验证据表明它们越过转移引理的障碍。DC 方面，“指数长推导”不成立，DC 只给出“单步 arctic 不可能”这一条。

### Cited Findings
- 单步严格相容的自然矩阵解释 ⇒ DC 至多指数；arctic ⇒ 线性；多项式有界矩阵解释可用加权自动机歧义度刻画 — [Waldmann RTA 2010](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf)
- 一元 Zantema 系统：任意维自然矩阵解释都删不掉任何规则（加 DP 也不行），证明用 Berstel–Soittola；作者说明这一论证对混合进制失效，并推测 𝒯 可能根本没有矩阵解释证明 — [YAH, arXiv:2105.14697 §3.1.1, §6](https://arxiv.org/abs/2105.14697)
- 𝒯 删去任一条规则后的 11 个子系统都被自动证出（自然矩阵维数 ≤5，arctic ≤4），所以对任一规则 ρ，$\mathrm{SN}(\{\rho\}/\mathcal T)$ 等价于 Collatz — [YAH §4](https://arxiv.org/abs/2105.14697)；[JAR 版本](https://link.springer.com/10.1007/s10817-022-09658-8)
- **【实验】自然矩阵、删任一规则（`removeany`）**：𝒯 与 𝒯′，LTR 与 RTL，维数 1（系数 <8）、2（<5）、3（<4）全部 UNSAT（3 维约 6–9 s）— `scripts/out/signed_C.log`
- **【实验】arctic below zero，DP 框架**：维数 1（值 <6，负宽度 2）与维数 2（值 <6，负宽度 2）迭代删除后，正向系统都恰好剩下 `c# e → c# b`、`c# f → c# a a`、`c# g → c# a b` 三条 DP，此后 UNSAT。所有 A/B 型 DP 与 `c#X → a#…/b#…` 型 DP 都被删掉。反向系统中维数 1 只删掉 `d# b → g#`，维数 2 剩 `d# a→d#, d# b→d# g, e# a→e#, g# b→g#` — `scripts/out/signed_exp2.log`
- **【实验】1 维 $\max\{0,mx+k\}$ 穷举**：见下方“1D 穷举结果”一条（`scripts/out/signed_1d.log`）。

### Inferences
- **定理 1（维数 1）【证】.** 设 $[s](x)=m_sx+k_s$，$m_s\ge1$（ℕ 上严格单调或 ℝ 上 δ-单调所必需），$k_s\ge0$，且 11 条规则全部弱定向。斜率在复合下相乘且交换，所以规则给出（两种约定相同）：$m_b\ge m_g$（bd）、$m_am_f\ge m_em_b$（af）、$m_g\ge m_f$（ag）、$m_e\ge m_f$（be）、$m_e\ge m_b$（ce）、$m_f\ge m_a^2$（cf）。于是 $m_e\ge m_b\ge m_g\ge m_f\ge m_a^2$，且 $m_am_f\ge m_em_b\ge m_f^2$，得 $m_a\ge m_f\ge m_a^2$，即 $m_a\le1$。因此 $m_a=m_f=1$，$m_em_b\le1$，所以 a,b,e,f,g 的斜率全为 1。此时它们都是平移，复合交换，规则化为 $k_a\ge0$、$k_b\ge k_g$、$k_a+k_f\ge k_e+k_b$、$k_g\ge k_f$、$k_e\ge k_f$、$k_e\ge k_b$、$k_f\ge2k_a$ 等。同样的链给出 $k_a\ge k_f\ge2k_a$，所以 $k_a=0$，进而 $k_f=0$，$k_e+k_b\le0$，于是 $k_e=k_b=k_g=0$。a,b,e,f,g 都被解释为恒等，每条规则两边的解释相同，**没有规则能严格下降**。这个论证没有用到 bd 规则右端是 g 还是 f，所以对 𝒯′ 同样成立。注意真实语义（a,b 斜率 2，e,f,g 斜率 3）违反的正是 $m_f\ge m_a^2$（$3<4$），来自首位规则 `cf→caa`。
- **推论 1′（1 维负常数，DP 框架）【证】.** 取 $[s](x)=\max\{0,m_sx+k_s\}$，$m_s\in\mathbb Z_{\ge0}$。$x\to\infty$ 时 $\max$ 不起作用，同一条斜率链给出 $m_a\in\{0,1\}$。若 $m_a=1$，则所有斜率为 1，大 $x$ 时平移常数满足同一组不等式，所以全为 0，即 a,b,e,f,g 在 ℕ 上都是恒等。若 $m_a=0$，链给出 $m_b=m_g=m_f=0$，于是 a,b,f,g 都是常数，解释只是一个“读最后几个符号”的有限抽象。这类抽象中，$[bd]\ge[fd]$ 化为 $B\ge F$，而它已由 `be→fb` 蕴含（$B\ge F$）。所以它同时是 𝒯′ 的合法约化对，由下面的转移引理，它删不掉任何 C-依赖对。结论：**1 维带负常数解释在 DP 框架下也只能删掉平凡的 A/B 型 DP**，这与 arctic 实验一致。
- **命题 2（维数 2 带符号 = 非负实矩阵）【证】.** ℝ² 中有非空内部的闭尖锥都由两条极射线 $r_1,r_2$ 张成。令 $P=[r_1\ r_2]$，则 $P^{-1}K=\mathbb R^2_{\ge0}$。保锥映射 $M$ 满足 $P^{-1}MP\ge0$（逐项）。所以任何“二维整数矩阵 + 锥序”的解释在 ℝ 上共轭于 $\mathbb R^2_{\ge0}$ 上的非负实矩阵解释，δ-序由泛函 $\lambda$ 给出。格的差别（$K\cap\mathbb Z^2$ 不一定是 $\mathbb N r_1+\mathbb N r_2$）只影响良基性的细节，不影响可表达的序。加上 Q1 的“半空间序塌缩到 1 维”，**二维中“负系数”不提供超出 ℝ≥0 矩阵的能力**。三维起，尖锥可以有 ≥4 条极射线（如四棱锥），或者是非多面体锥（Lorentz 锥 $x_1\ge\sqrt{x_2^2+x_3^2}$），这时保锥矩阵类不再共轭于非负矩阵，是真正新的类。
- **【证】高维为何能逃出定理 1：首位 / 末位符号的秩亏。** 定理 1 的关键不等式 $m_f\ge m_a^2$ 来自 `cf→caa`。LTR 约定下它是 $M_fM_c\ge M_aM_aM_c$，只需在 $M_c$ 的像上成立。1 维中 $m_c\ge1$，像就是全空间；维数 ≥2 时 $M_c$ 可以是秩 1 的（严格单调只要求 $(M_c)_{11}\ge1$，YAH 的 ◁ 本身就是常数 $1$）。于是首位规则只约束一条射线，交换规则（`ae→ea` 等）却约束全矩阵。同理，RTL 约定下 $M_d$ 的秩亏把动态规则限制到 $M_d$ 的像上。**任何二维以上的证书都必须让 $M_c$ 或 $M_d$ 秩亏**，否则斜率论证（谱半径 $\rho$ 对逐项序单调、$\rho(AB)=\rho(BA)$）会重现定理 1 型的约束。这是推断，没有写成完整定理：非交换矩阵下没有 $\rho(AB)=\rho(A)\rho(B)$，所以 1 维的链不能逐字搬过来。
- **【证】DC 不强迫指数增长（修正任务前提）.** 含 c 的规则左端都以 c 开头，右端也以 c 开头；含 d 的规则左右两端都以 d 结尾。所以任一含 c 的 redex 都从 c 开始，任一含 d 的 redex 都在 d 结束：c 和 d 是墙，任意串分解为互不影响的段 $[c]\,w\,[d]$，$w\in\{a,b,e,f,g\}^*$。无墙段和 $w\,d$ 段只有交换规则和吞掉二进制数字的规则，推导长度是二次的；$c\,w$ 段只把三进制数字转成二进制数字并右移，也是多项式的。只有 $c\,w\,d$ 段执行 Collatz，长度 ≈（Collatz 步数）×（每步进制转换 $O(n)$）。$n$ 位数的总停止时间猜想为 $O(n)$，没有已知的超多项式下界。所以 DC(𝒯) 的已证下界只有 $\Omega(n^2)$（例如 $c\,f^n e^m d$、或 $a^ne^m$ 的交换），“𝒯 有指数长推导”没有依据。后果：(a) 单步 arctic（线性 DC）不可能，这一条成立；(b) 单步自然矩阵**不**因 DC 被排除，多项式有界（甚至二次）的矩阵解释在 DC 意义下仍然可能。真正的障碍是上面的代数刚性和下面的转移引理，不是增长率。
- **【推断】三维。** 对 3 维，自然矩阵小系数 SAT 为 UNSAT（上文），arctic 3 维（值 <3，负宽度 1）在 DP 下也 UNSAT，但系数范围太小，不能当作不存在的证据。转移引理给出的必要条件与维数无关，三维以上证书仍须满足 Q3 的条件。

### Gaps
- 没有维数 2 的完整不存在定理（ℝ≥0 或 ℕ）。实验只覆盖小系数；理论上缺少非交换情形下替代 $m_f\ge m_a^2$ 链的不变量（候选：$M_c$ 像射线上的 Perron 向量比较）。
- 没有读到 Neurauter–Middeldorp 2012 的分离例子，无法判断实数矩阵在维数 2、3 上对 𝒯 是否真比自然矩阵强。
- 非多面体锥（Lorentz 锥）上的矩阵解释在终止性文献中是否出现过，没有找到。

---

## Q3. 能定向 𝒯 的带符号解释能否也定向 𝒯′？`bd→gd` 与 `bd→fd` 的代数条件

### Takeaway
不能同时有用。𝒯′ 的循环用到全部 11 条规则和全部三条 C-依赖对，所以任何（任意代数、任意维数、带不带符号）删得掉 𝒯 的某条规则或某条 C-DP 的一步证书，都必须**违反** $[bd]\ge[fd]$。由于它满足 $[bd]\ge[gd]$，必存在 $x$ 使 $[gd](x)\not\ge[fd](x)$。这就是“证书用到了 +1”的显式条件，在矩阵语言下是 $(M_f-M_g)$ 与 $M_d$ 乘积中出现正项。

### Cited Findings
- 𝒯 终止 ⇔ Collatz（YAH Thm 3.17）；𝒯 与 3x−1 系统只差 `t⊿→2⊿` 的一个数字 — [YAH](https://arxiv.org/abs/2105.14697)；前一轮报告 `reports/考拉兹终止性构造证书.md`
- 相对终止 / 删规则：若扩展单调代数使所有规则弱下降、$R'$ 严格下降，则 $\mathrm{SN}(R)\iff\mathrm{SN}(R\setminus R')$（EWZ08 Thm 2、Zantema 2005 Thm 1，经 YAH 转述）— [YAH §2](https://arxiv.org/abs/2105.14697)
- **【实验】𝒯′ 的循环规则集**：从 3x−1 循环值 {5,7,10} 与 {17,25,37,55,82,41,61,91,136,68,34} 的二进制串出发，可达串共 173 个，非平凡强连通分量大小为 164 和 9；**落在环上的规则恰为全部 11 条**；环上的值正是这两个循环。对照：𝒯 从 2..199 出发的 11427 个可达串中没有任何环 — `scripts/out`（`signed_matrix_exp.py A` 的输出，见脚本）
- **【实验】一条 5-循环路径**：`cabd →(bd→fd) cafd →(af→eb) cebd →(ce→cb) cbbd →(bd→fd) cbfd →(bf→ga) cgad →(cg→cab) cabad →(ad→d) cabd`，用到 7 条规则（这条路径已手算核对数值 5→7→7→10→10→5）；17-循环和其他归约次序补齐其余 5 条（`ae, ag, be, bg, cf`，由强连通分量计算得出）— `scripts/out/signed_A.log`
- **【实验】YAH 已发表证书的逐步检查**（`scripts/check_yah_bdfd.py`，解析 `yah/repo/proofs/collatz-T-NN.log`，YAH 的复合约定是 RTL：`natural.py` 中 $M_{st}=M_sM_t$，$v_{st}=M_sv_t+v_s$）。对 𝒯∖{ρ} 的每一步，检查 $[bd]\ge[fd]$ 与 $[gd]\ge[fd]$：
  - ρ ∈ {`ae`, `ag`, `be`, `bg`, `cf`}（𝒯′∖{ρ} 仍有环的 5 个）：**第一步全部违反 $[bd]\ge[fd]$，且 $[gd]\not\ge[fd]$**（自然 4 维、自然 1 维、arctic 3 维、arctic 2 维、自然 3 维）。
  - ρ ∈ {`af`, `ce`}：**每一步**都满足 $[bd]\ge[fd]$ 与 $[gd]\ge[fd]$，即这两个证书对 +1 不敏感。
  - ρ ∈ {`ad`, `bf`, `cg`}：有的步违反，有的不违反（不被强迫）。
  - 例：𝒯∖{`ae→ea`} 的第一步中 $M_d=0,v_d=0$，$v_f=(0,1,1,0)$，$v_g=v_b=(1,1,0,0)$，所以 $[fd]=v_f$ 的第 3 分量超过 $[gd]=[bd]$ 的第 3 分量 — `scripts/out/check_yah_bdfd.log`
- **【实验】𝒯′ 去掉一条规则后是否仍有环**：去掉 `ae→ea`、`ag→fa`、`be→fb`、`bg→gb`、`cf→caa` 中任一条后仍有环；去掉 `ad, bd, af, bf, ce, cg` 中任一条后，从上述起点出发没有环 — `scripts/out/signed_exp2.log`

### Inferences
- **转移引理【证】.** 设 $\mathcal A$ 是任意扩展单调代数（ℕ/ℤ/ℝ 矩阵、锥序、arctic、序数……），它弱定向 𝒯 的 10 条公共规则，并使某条 ρ 严格下降。若 $\mathcal A\models[bd]\ge[fd]$，则 $\mathcal A$ 也是 𝒯′ 的合法删规则证书，从而 $\mathrm{SN}(\{\rho\}/\mathcal T')$。但实验表明 ρ 落在 𝒯′ 的某个环上，有无穷推导无穷次使用 ρ，矛盾。所以 $\mathcal A\not\models[bd]\ge[fd]$。又 $\mathcal A\models[bd]\ge[gd]$，由传递性得：
  $$\exists x\in D:\ [gd](x)\not\ge[fd](x).$$
  DP 版本相同：约化对弱定向可用规则（a、b 开头的 8 条，含 bd 规则），𝒯′ 的环串都以 c 开头，c-规则作用在顶端就是 C-DP 步，三条 C-DP 都在环上，所以删掉任何一条 C-DP 的约化对都必须违反 $[bd]\gtrsim[fd]$。A/B 型 DP 可以由子项判据或 1 维 arctic 删除，不受此约束（与实验一致）。
- **显式矩阵条件【证】.** 仿射矩阵、正交锥（逐项序）时：
  - **RTL**（d 最内层，$[fd](x)=M_f(M_dx+v_d)+v_f$）：$[gd]\ge[fd]$ 对一切 $x\in\mathbb N^d$ 成立 $\iff$ $(M_g-M_f)M_d\ge0$ 且 $(M_g-M_f)v_d+v_g-v_f\ge0$（逐项）。所以有用的 𝒯 证书必须满足：**$(M_f-M_g)M_d$ 有正元，或 $(M_f-M_g)v_d+(v_f-v_g)$ 有正分量。**
  - **LTR**（$[fd](x)=M_d(M_fx+v_f)+v_d$）：必须满足 **$M_d(M_f-M_g)$ 有正元，或 $M_d(v_f-v_g)$ 有正分量。**
  - 一般锥序 $K$：RTL 时须存在 $y\in[d](D)$ 使 $(M_g-M_f)y+(v_g-v_f)\notin K$；LTR 时须存在 $x\in D$ 使 $M_d\big((M_g-M_f)x+(v_g-v_f)\big)\notin K$。
  - arctic 版本把 $(+,\times)$ 换成 $(\max,+)$：$M_d\otimes M_f$ 某个元素严格大于 $M_d\otimes M_g$ 的对应元素（LTR），或者常数部分同样如此。
- **含义【推断】.** 数值上 $g=3x+2>f=3x+1$。任何对数值单调的解释都满足 $[gd]\ge[fd]$，因而必然失败。有用的证书必须在右端上下文中把“三进制 1”排得不低于“三进制 2”，也就是在 d 的像上**反数值序**。这同时与 `ag→fa`、`be→fb`、`bf→ga` 中 f、g 的作用相容才行：这几条只约束 f、g 在二进制数字左侧 / 右侧的组合，不直接约束 $[fd]$ 与 $[gd]$ 的比较，所以反数值序并不自相矛盾。它是对 SAT 搜索的一个廉价剪枝：在编码中强制“$M_d(M_f-M_g)$ 有正元或 $M_d(v_f-v_g)$ 有正分量”（LTR），可以排除所有必然无用的解。
- **对 1 维的推论【证】.** 定理 1 下 f、g 都是恒等，$[gd]=[fd]$，条件无法满足，与定理 1 一致。推论 1′ 的常数分支中 $B\ge F$ 已由 `be→fb` 蕴含，条件同样无法满足。所以 1 维在 𝒯 与 𝒯′ 之间根本无法区分，这是 1 维失败的第二个独立理由。
- **对 YAH 子系统证明的预测，已验证【证 + 实验】.** 对 ρ ∈ {`ae→ea`, `ag→fa`, `be→fb`, `bg→gb`, `cf→caa`}，𝒯′∖{ρ} 仍有环，而 YAH 证出了 𝒯∖{ρ}。由转移引理，这 5 个证书链中至少有一步（在 `bd→gd` 尚未被删时）违反 $[bd]\ge[fd]$，或在删去 `bd→gd` 的那一步上不能把 `bd→fd` 也严格定向。逐步检查显示，5 个证书都在**第一步**就违反了 $[bd]\ge[fd]$，与预测完全一致。所以“+1 敏感”的低维自然 / arctic 证书确实存在（维数 1–4），这一必要条件本身并不难满足；难的是在**完整** 𝒯 上同时满足它和其余 11 条弱定向。`af`、`ce` 两个证书每一步都满足 $[bd]\ge[fd]$，强烈提示 𝒯′∖{`af→eb`} 与 𝒯′∖{`ce→cb`} 终止（若删 `bd→gd` 的那一步也严格定向 `bd→fd`，同一证书就直接证明了它们终止；严格性未逐条核对）。
- **1 维对完整 𝒯 失败、对 𝒯∖{`af→eb`} 成功的原因【证】.** 定理 1 的链用到 `af→eb` 给出的 $m_am_f\ge m_em_b$。YAH 对 𝒯∖{`af→eb`} 的证书正是 1 维的（$[d]=[e]=2x+2$，其余为恒等），$m_e=2>m_b=1$，恰好落在这条被删掉的不等式上。同理，其余被 1 维证出的子系统（`bd`、`ag`）都缺少链中的一环。
- **与 D|c 障碍的关系【推断】.** 转移引理说明，在重写框架里，“区分 3x+1 与 3x−1”被压成一个**局部**的有限代数条件（只涉及 $M_d,M_f,M_g,v$）。这比 $D\mid c$ 弱得多，是必要条件而非充分条件；它把 T2 检验（`dc_barrier.md`）变成了可以直接加进 SAT 编码的约束。

### Gaps
- “𝒯′∖{ρ} 对 6 条规则无环”只是从 3x−1 已知循环值出发的有限检查，没有证明这些子系统终止。
- YAH 证书检查只核对了弱不等式 $[bd]\ge[fd]$，没有核对删 `bd→gd` 那一步的严格性，所以“𝒯′∖{`af`}、𝒯′∖{`ce`} 终止”仍是提示而非结论。ASCII 证书解析器只在 11 个日志上用过（`bd≥gd` 在 `bd→gd` 尚在的每一步都为真，可作为解析正确的旁证）。
- 没有对“强制反数值序”的 SAT 编码做实验，不知道它对搜索效率的影响。
