# 多尺度二阶差全局不等式：文献与技术调研（截至 2026-12）

记号：循环字 $s\in\{0,1\}^S$（$K$ 个奇步），$N(t)=\sum_{i\le t}s_i$，高度 $U(t)$ 为沿循环的累积对数高度（主项 $N(t)\log3-t\log2$，加修正项 $\sum\log(1+1/(3x))$），$\Delta^2_pU(t)=U(t+2p)-2U(t+p)+U(t)$。标签：【证】已发表证明；【启】启发式/未审稿；【推】本笔记的推论（未见文献）。

## 问题一：平衡字 / Sturmian / Christoffel 字的高度函数、差分与 Collatz 循环（Steiner、Eliahou、Simons–de Weger、Hercher、Halbeisen–Hungerbühler、Knight）

### Takeaway
文献中把"字的形状"与循环约束联系起来的唯一精确工具是 Halbeisen–Hungerbühler 的**前缀和（高度函数）支配单调性**：$\varphi(s)$ 在高度函数的偏序下单调，循环最小元的上确界由 Christoffel（最平衡）字取到。所有已证的循环下界（Eliahou、HH、Simons–de Weger、Hercher）最终都是"$x_{\min}>X_0$（计算验证） + $\log_23$ 的连分数/Baker"组合；没有找到任何使用多尺度二阶差的文献。

### Cited Findings
- 【证】Halbeisen–Hungerbühler (Acta Arith. 78, 1997)：对字 $s$（长 $l$，$n$ 个 1），有理循环点为 $x_0=\varphi(s)/(2^l-3^n)$，$\varphi(s)=\sum_j s_j3^{s_{j+1}+\dots+s_l}2^{j-1}$；拼接公式 $\varphi(s\bar s)=3^{n(\bar s)}\varphi(s)+2^{l(s)}\varphi(\bar s)$；有理循环要么全正要么全负（Lemma 1, Lemma 2 归于 Lagarias）。 — [HH 1997](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- 【证】HH Lemma 4（关键）：若 $s\ne t\in S_{l,n}$ 且对所有 $k$ 有 $\sum_{i\le k}s_i\le\sum_{i\le k}t_i$（即高度函数逐点支配），则 $\varphi(s)>\varphi(t)$。证明是逐次交换"01→10"。这就是"高度函数 $N(t)$ 的形状 ⇒ 循环数值"的精确单调性。 — [HH 1997](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- 【证】HH Lemma 5 / Cor. 1：$M_{l,n}:=\max_{s}\min_{t\in\sigma(s)}\varphi(t)$ 由 $\tilde s_i=\lfloor in/l\rfloor-\lfloor(i-1)n/l\rfloor$（即 Christoffel/机械字）取到，给出显式公式；证明用"把旋转对齐到高度函数与直线 $kn/l$ 最大偏差点"（图 1 的 staircase）。由此得改进的 Eliahou 判据：若 $\forall n,l<L$：$M_{l,n}/(2^l-3^n)\le m$ 且 Collatz 已验证到 $m$，则非平凡循环长度 $\ge L$。 — [HH 1997](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- 【证】HH Prop. 2：$l\ge160$ 时 Christoffel 字由块 $Z=110$、$A=11010$ 组成，并用前缀计数不等式 $\varepsilon_Z(k),\varepsilon_A(k)$ 估计 $\varphi$——即一种"两尺度块分解"的估计。 — [HH 1997](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- 【证】Eliahou (Discrete Math. 118, 1993)：用 $\log_23$ 的连分数（单侧丢番图逼近）得到非平凡循环长度下界。 — [MaRDI Q685592](https://portal.mardi4nfdi.de/entity/Q685592)；Hercher 记其结论为 $K>10^7$，后经 Hercher–Puchert 改进到 $K>7.2\cdot10^{10}$。 — [Hercher JIS 2023](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
- 【证】Steiner (1977)：唯一的"circuit"（1-循环：一段连续奇步后接一段连续偶步）是平凡循环，用 Baker 线性对数形式下界与有理逼近矛盾。 — [Lagarias, Theorem J 页](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/theorem-J.html)；Steiner 对 $qx+1$ 的推广见 [Fibonacci Quarterly 19-3](https://www.mathstat.dal.ca/FQ/Scanned/19-3/steiner.pdf)
- 【证】Simons (Math. Comp. 74, 2005)：排除 2-循环；下界来自循环中数的比值逼近，上界来自 Laurent–Mignotte–Nesterenko 线性形式，最后数值检查 $\log_23$ 的收敛子。 — [AMS](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)；Simons–de Weger 推广到 $m$-循环（$m$=局部极小数）。 — [RUG](https://research.rug.nl/en/publications/on-the-non-existence-of-m-cycles-for-generalized-syracuse-sequenc/)
- 【证】Hercher (JIS 26, 2023, Art. 23.3.5)：$m\ge92$。方法：令 $T(n_i)=\sum_{t<k_i}1/C^t(n_i)$（局部极小 $n_i$ 后奇步上的倒数和）；Lemma 11 / Cor. 13 证明**一项、相邻两项或相邻三项**的平均 $<\frac{97}{54}\cdot\frac1{X_0}$（用了"$\ell_i\ge2$ 时 $n_i$ 与 $(n_i-1)/2$ 轨道合并"的 Lemma 9，从而 $n_i>2X_0$）；Theorem 14 推到任意多个连续项；Theorem 16 用 $\sum T(n_i)$ 夹住 $(K+L)/K$；Lemma 20：存在 $1<\delta<2$ 使 $k_{i+j}\le\delta^j\log(n_{i+1})/\log2$（游程长度增长受控）；Lemma 22 求开区间内最小分母分数，迭代得 $K$ 下界超过 Simons–de Weger 的上界。Section 4 给出与 $m$ 无关的版本：验证到 $X_0\ge3\cdot2^{69}$ 即可得 $K\ge1.375\cdot10^{11}$。 — [Hercher JIS 2023](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)、[arXiv:2201.00406](https://arxiv.org/abs/2201.00406v3)
- 【证】平衡字：Morse–Hedlund 定理，无限字为 Sturmian 当且仅当非周期且平衡（等长因子的 1 数相差 ≤1）；有限平衡字恰为 Sturmian 字的有限因子，Christoffel 字是其中极端者。 — [arXiv math/0308140](https://arxiv.org/pdf/math/0308140)、[TCS 2024 (unipa)](https://iris.unipa.it/retrieve/979a9693-1ea2-4536-ba4a-49c888580c1f/1-s2.0-S0304397524005528-main.pdf)；De Luca–Fici：每个含 $a$ 个 0、$b$ 个 1 的平衡字夹在上下 Christoffel 字之间，并给出平衡字计数。 — [arXiv:2211.09417](https://arxiv.org/html/2211.09417v3)
- 【证】Knight，"Collatz high cycles do not exist"，Discrete Math. 349(3):114812 (2026)，DOI 10.1016/j.disc.2025.114812：high cycle 的奇偶向量是上 Christoffel 字，非平凡有理 high cycle 不全是整数。 — [researchr](https://researchr.org/publication/Knight26/bibtex)（未取得全文，描述来自二手转述 [arXiv:2607.24844](https://arxiv.org/html/2607.24844v1)）
- 【启/未审稿】Fernández–Ibáñez，arXiv:2607.24844 (2026-07)：重新证明 $\max_{d\in D_{N,r}}C_{\min}(d)$ 由 Christoffel 字唯一（旋转意义下）取到（Thm 7.3，本质即 HH Lemma 5 的唯一性加强），并据此给出某元素 $\le1/(2^{N/r}-3)$。论文自承 $N\le2r$ 部分已知于 Lagarias；唯一性证明有跳步；不使用高度函数或差异度。 — [arXiv:2607.24844](https://arxiv.org/html/2607.24844v1)
- 【启/不可信】Sha，arXiv:2112.12962（math.GM，2026-01 版）声称无非平凡循环，无同行评议。 — [arXiv](https://arxiv.org/html/2112.12962v16)

### Inferences
- 【推】用户的 balance 条件 $|N(t+p)-N(t)-pK/S|<1$ 对循环字意味着 $N(t+p)-N(t)\in\{\lfloor pK/S\rfloor,\lceil pK/S\rceil\}$，从而 $\Delta^2_pN(t)\in\{-1,0,1\}$ 对所有 $p$ 成立。但由 HH Lemma 5，平衡（Christoffel）字恰是使 $x_{\min}$ **最大**的字；整数循环要排除的是 $x_{\min}>X_0$ 的情形，所以"越平衡越危险"。多尺度二阶差大（不平衡）反而使 $\varphi_{\min}$ 变小、更容易被 $X_0$ 验证排除。这与用户报告中"Sturmian 字几乎无负值，带起伏的字约一半为负"一致：二阶差约束与 HH 单调性方向相同，可考虑把"尺度 $p$ 上起伏幅度 $A$"转化为 $\varphi_{\min}\le M_{l,n}\cdot e^{-cA}$ 型不等式（HH Lemma 4 的定量化）。未见文献做此定量化。
- 【推】Hercher 的"一、二、三个连续 $T(n_i)$ 的平均"本质上是在**局部极小这一离散尺度**上做多尺度平均（Lemma 11→Cor.13→Thm 14），并非对高度函数做二阶差。Simons–de Weger 的 $m$ 是高度函数一阶差变号次数；用户的 $\Delta^2_p$ 负段可视为尺度 $p$ 上的"宏观 $m$"。二者都只能配合 $x_{\min}>X_0$ 与连分数使用。
- 【推】Hercher 的 Theorem 16 背后是恒等式 $S\log2-K\log3=\sum_{\text{奇步}}\log(1+\tfrac1{3x})\approx\sum\tfrac1{3x}$，这正是 $U(S)-U(0)=0$；即高度函数的"全周期一阶差"约束。

### Gaps
- 未找到 Knight 2026 全文，无法确认其证明是否用了高度函数/平衡度的定量估计。
- 未找到任何把 $\Delta^2_p$（多尺度）与 $\varphi(s)$ 或 $2^S-3^K$ 联系起来的文献。
- Simons–de Weger 原文（$m$-循环上界的 Baker 部分）未取得全文。

## 问题二：调和分析工具——正定函数、Fejér 核、Marchaud / Kolmogorov–Landau、Erdős–Turán

### Takeaway
多尺度二阶差之间的恒等式就是 Fejér 核卷积；Marchaud 不等式和离散 Kolmogorov–Landau 不等式都是成熟理论，但它们只对**任意**序列成立，因此对 Collatz 字不提供算术信息，只能作为把局部量转成全局量的"胶水"。

### Cited Findings
- 【证】Marchaud 型不等式（用二阶光滑模控制一阶光滑模）在 $L_p$ 中的直接证明：Ditzian, Proc. AMS 103 (1988)。 — [AMS](https://www.ams.org/journals/proc/1988-103-01/S0002-9939-1988-0938668-8)；锐 Marchaud（Dai–Ditzian 2005，Littlewood–Paley 方法）被引于 [arXiv:1901.03907](https://arxiv.org/pdf/1901.03907)。离散序列版本未在检索中找到专门文献。
- 【证】离散 Kolmogorov 型不等式：Ditzian (Proc. Roy. Soc. Edinburgh A, 1983) 以 $\Delta_h$ 代替导数给出序列空间上的类比与最佳常数估计。 — [Cambridge](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/discrete-and-shift-kolmogorov-type-inequalities/550BFE4609332EE00F4230795C8066B9)；Kwong–Zettl：$\ell^p$ 上差分 Landau 不等式最佳常数仅在 $p=1,2,\infty$ 已知，许多 $p$ 下离散常数严格大于连续常数；专著 *Norm Inequalities for Derivatives and Differences* (Springer LNM, 1992)。 — [Cambridge (Extremals in Landau's inequality for the difference operator)](https://resolve.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/abs/extremals-in-landaus-inequality-for-the-difference-operator/A5D5D1F61A5E7B8779E7C985281F88DC)
- 【证】Erdős–Turán 不等式（1948）用前 $H$ 个 Fourier 系数界定差异度：$D\lesssim\frac1{H+1}+\sum_{h\le H}\frac1h|\hat\mu(h)|$；Koksma 不等式与多维 Erdős–Turán–Koksma 见 Kuipers–Niederreiter。 — [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Tur%C3%A1n_inequality)、[arXiv:1502.06738](https://ar5iv.labs.arxiv.org/html/1502.06738)

### Inferences
- 【推】用户的恒等式是 $\Delta_{np}=\Delta_p(1+E^p+\dots+E^{(n-1)p})$ 的平方：$\Delta^2_{np}U=\Delta^2_pU*F_n$，$F_n$ 为步长 $p$、长 $2n-1$ 的三角（Fejér）核；$n=2$ 即 $(1,2,1)$。在 $\mathbb Z/S$ 上 Fourier 化，$\widehat{\Delta^2_pU}(k)=(e^{2\pi ikp/S}-1)^2\hat U(k)$，模为 $4\sin^2(\pi kp/S)|\hat U(k)|$。因此"所有尺度 $p$ 的 $\Delta^2_p$ 联合"等价于知道 $|\hat U(k)|$ 加相位；$\sum_p|\Delta^2_pU|_2^2=\sum_k|\hat U(k)|^2\sum_p16\sin^4(\pi kp/S)$（Parseval），后者对 $k\ne0$ 与 $k$ 无关地 $=6S$（当 $\gcd(k,S)=1$），即多尺度平方和只是 $\|U-\bar U\|_2^2$ 的常数倍——**多尺度 $L^2$ 不等式不比单一的 $L^2$ 振幅界多含信息**。需要非二次（如符号、$L^\infty$、正定性）结构才可能有新信息。
- 【推】离散 Marchaud 恒等式：$\frac{\Delta_pU(t)}p=\frac{\Delta_{2^Jp}U(t)}{2^Jp}-\sum_{j<J}\frac{\Delta^2_{2^jp}U(t)}{2^{j+1}p}$（由 $\Delta_{2q}=2\Delta_q+\Delta^2_q$ 逐层得到）。取 $2^Jp=S$ 时首项是闭合条件 $U(S)-U(0)=0$。所以"局部斜率 = 各二进尺度二阶差的加权和"是恒等式，任何由此得到的不等式要有内容，必须额外输入 $\Delta^2$ 的符号或大小的算术约束。
- 【推】$\Delta^2_pU\ge0$ 对所有 $p,t$ 等价于 $U$ 在循环群上"中点凸"，在 $\mathbb Z/S$ 上只有常数（加闭合斜率 0 时）；因此任何非平凡循环在每个尺度上都必有负二阶差——负段不可能全局消失，只能控制其总量。这与用户报告的结论（负段 $\Theta(S)$）相容。

### Gaps
- 未找到在 $\mathbb Z/S$（循环群）上专门的离散 Marchaud 或多尺度二阶差的文献；未找到正定函数/Bochner 方法应用于 Collatz 高度函数的文献。

## 问题三：Fourier / 2-adic / 多尺度方法在 Collatz 循环上的应用（Tao、Lagarias、Wirsching、Bernstein–Lagarias、Monks、Rozier、2024–2026）

### Takeaway
Tao 2019 的 Fourier 方法针对"几乎所有轨道"（对数密度），依赖 Syracuse 随机变量在 $\mathbb Z/3^n$ 上特征函数的衰减，不处理单个循环；没有找到任何把 Fourier/多尺度方法用于排除整数循环的已证结果。

### Cited Findings
- 【证】Tao, "Almost all orbits of the Collatz map attain almost bounded values"（Forum Math. Pi 2022）：对任何 $f\to\infty$，对数密度意义下几乎所有 $N$ 有 $\mathrm{Col}_{\min}(N)<f(N)$；核心是 Syracuse 随机变量（取值于 $\mathbb Z/3^n$）特征函数衰减估计。 — [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562)；推广到广义 Collatz 映射见 [arXiv:2111.06170](https://arxiv.org/abs/2111.06170)
- 【证】Lagarias, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56 (1990) 33–53：有理循环（本原循环）的结构。 — [EUDML](https://eudml.org/doc/206298)
- 【证】Hercher 引 Terras：几乎所有整数轨道进入平凡循环（密度意义）。 — [Hercher JIS 2023](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
- 【启】2025–2026 检索未发现被接受的新循环不存在结果；仅有 math.GM 未审稿声明（Sha）及 Fernández–Ibáñez 的重述性预印本。 — [arXiv:2112.12962](https://arxiv.org/html/2112.12962v16)、[arXiv:2607.24844](https://arxiv.org/html/2607.24844v1)

### Inferences
- 【推】Tao 的方法需要对起点取平均（概率测度），而循环是单个确定性对象；其 3-adic 特征函数衰减反映的是 $\varphi(s)\bmod3^n$ 的分布，可类比为"循环条件 $(2^S-3^K)\mid\varphi(s)$ 对随机字成立的概率约为 $1/(2^S-3^K)$"的启发，但不能对存在性作结论。

### Gaps
- Wirsching、Bernstein–Lagarias（2-adic 共轭映射）、Monks、Rozier 的原文本轮未检索到（工具调用预算所限）。项目记忆记载 Rozier 指出 abc 不适用于循环问题，本轮未重新核实。
- 未检索 Barina 最新验证上界 $X_0$ 的 2025–2026 数值，Hercher 文中 $X_0=695\cdot2^{60}$ 为写作时值。

## 问题四：此类不等式方法的已知障碍

### Takeaway
最根本的障碍：任何只依赖字 $s$（包括 $U$、$\Delta^2_pU$ 在内）的、对所有有理循环成立的不等式，都不能排除整数循环，因为每个字都给出一个（正的）有理循环 $\varphi(s)/(2^S-3^K)$；有效的判据必须使用整除性 $2^S-3^K\mid\varphi(\cdot)$ 或与整数相关的输入（$x_{\min}>X_0$、轨道合并引理）。

### Cited Findings
- 【证】每个字 $s$ 唯一对应一个 $\mathbb Q_{(2)}$ 中的循环 $x_0=\varphi(s)/(2^{l}-3^{n})$，且有理循环全正或全负。 — [HH 1997](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- 【证】Knight 2026：Christoffel（high cycle）字对应的有理循环不全为整数——说明"整数性"本身可以排除特定字族，但用的是算术而非不等式。 — [researchr](https://researchr.org/publication/Knight26/bibtex)
- 【证】所有已证循环下界的结构：(i) 整数性输入（$x_{\min}>X_0$ 来自计算验证；Hercher Lemma 9 的轨道合并给出 $n_i>2X_0$）；(ii) $\sum1/x$ 小 ⇒ $S/K$ 极接近 $\log_23$；(iii) 连分数（Eliahou、HH、Hercher Lemma 22）或 Baker（Steiner、Simons、Simons–de Weger）。 — [Hercher JIS 2023](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)、[Lagarias Theorem J](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/theorem-J.html)、[Simons 2005](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)

### Inferences
- 【推】障碍的精确表述：设 $P(s)$ 是关于字的任一性质（多尺度二阶差不等式属于此类）。若 $P$ 对所有本原有理循环的字成立，则 $P$ 不排除任何字。要排除整数循环，$P$ 必须对某些字为假，且需证明整数循环的字一定使 $P$ 为假——这只能通过 (a) 整除性、(b) $x$ 的大小（$x_{\min}>X_0$）、(c) 整数特有引理（如合并引理、模 $2^k$ 的 $n\equiv-1$）进入。注意 (b) 在有理循环中也有类比（$x_{\min}=\varphi_{\min}/(2^S-3^K)$），所以 (b) 本质上是"$2^S-3^K$ 很小"的丢番图条件。
- 【推】因此一条可行的"多尺度全局不等式"路线是：把 $\Delta^2_p$ 起伏量化进 HH Lemma 4 的单调性，得到 $\varphi_{\min}(s)\le M_{S,K}\cdot G(\text{起伏})$，再与 $2^S-3^K$ 的连分数下界和 $x_{\min}>X_0$ 联立。这会改进 Eliahou/HH 判据的常数，但只能抬高循环长度下界，不能单独证明无循环——与 Hercher 的 $m$-循环结果同类型（$m$ 有界才能配合 Baker 上界闭合）。
- 【推】与用户项目记忆"b 层条件对 $D_u$ 盲"、"负循环的提升堵死了局部自动机"是同一障碍的不同面：$3x+D$ 循环与负循环都是有理循环，字层面的条件无法区分。

### Gaps
- 未找到文献对"字层面条件无法排除整数循环"作为元定理的正式陈述；上述为基于 HH 循环公式的直接推论。
