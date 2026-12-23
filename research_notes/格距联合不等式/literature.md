# 文献调研：“非零整数绝对值 ≥ 1”范式在 Collatz 循环排除中的用法，以及格约化方法

日期 2026-12-23。范围：Steiner、Simons、Simons–de Weger、Hercher、Eliahou、Belaga–Mignotte（Kaneda 短证明）、Lagarias 1990、de Weger 论文中的约化方法、近年格方法。记号同 [保留加一信息的 GCD 运算/theory.md](../保留加一信息的%20GCD%20运算/theory.md)：$D=2^S-3^K$，$\Lambda=S\log2-K\log3$，$S=K+L$。标注【原文】表示已读原文核实，【二手】表示仅来自检索摘要或书目，【推】表示本笔记的推导。

## Q1. 现有循环证明如何实例化“非零整数 ≥ 1”：非零量、上界、|d| 怎样进入

### Takeaway
所有已发表的循环排除证明都只用了三处“整数 ≥ 1”：(a) $D\ne0$，经 Baker/Rhin 给出 $|\Lambda|\ge K^{-C}$；(b) 链方程中的 $a_i\ge1$（$x_i=2^{k_i}a_i-1$），给出 $x_i\gtrsim2^{k_i}$；(c) 计算验证给出的 $x_{\min}>X_0$。这三处都不是“循环元素的整系数组合非零”这一类，因此都对 $q$ 线性协变。Belaga 界 $a_{\min}<|d|k^C$ 正好显式写出这种线性：除去 $|d|$ 后，界只依赖奇长 $k$。

### Cited Findings

**Steiner 1977（1-循环）**
- 【原文，经 Simons–de Weger 转述】Steiner 证明的关键不等式是 $0<(k+\ell)\log2-k\log3<1/x_{\min}$。右边对 $k$ 指数小，因为连续 $k$ 个奇数推出 $x_0=a2^k-1\ge2^k-1$。于是 $k\ge5$ 时 $(k+\ell)/k$ 必为 $\log_23$ 的渐近分数；上界来自 Baker 二元对数线性型定理，再用部分商的下界和数值计算排除 — [Simons–de Weger v1.44 §1.4](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)
- 【原文】Lagarias 的评价是，Steiner 的结论相对于所用数论工具的强度“相当弱” — 同上
- 在 Steiner 证明里，“非零整数”有两个：$2^{k+\ell}-3^k\ne0$（进入 Baker），以及 $a\ge1$（给出 $x_0\ge2^k-1$）【推】

**Simons 2005（2-循环）**
- 【原文】自然推广是 $0<\Lambda<1/x_0+1/x_1$，但渐近分数论证在 $k_0$ 或 $k_1$ 很小时失效。Simons 利用 $k_0,k_1$ 的平均值，把 $1/x_0+1/x_1$ 上界写成 $ce^{-d(K+L)}$，并用 Laurent–Mignotte–Nesterenko 的二元对数线性型下界得到 $K$ 的上界。$m>2$ 时系数 $d$ 变负，方法失效 — [Simons–de Weger v1.44 §1.4](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)；期刊版 [Math. Comp. 74 (2005)](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)

**Simons–de Weger 2005/2010（m-循环），完整链条【原文】**（均见 [v1.44 PDF](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)；期刊版 Acta Arith. 117 (2005) 51–70，[IMPAN](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/117/1/82263/theoretical-and-computational-bounds-for-m-cycles-of-the-3n-1-problem)）
- 链方程：$x_i=2^{k_i}a_i-1$，$y_i=3^{k_i}a_i-1$，$3^{k_i}a_i-1=2^{k_{i+1}+\ell_i}a_{i+1}-2^{\ell_i}$。矩阵形式为 $M\mathbf a=(2^{\ell_i}-1)_i$，$\det M=(-1)^{m-1}\Delta$，$\Delta=2^{K+L}-3^K$。$\Delta M^{-1}$ 的元素是 $m_{i,j}=2^{\alpha_{ij}+\beta_{ij}}3^{K-k_i-\alpha_{ij}}>0$，由 $a_i>0$ 推出 $\Delta>0$
- 脚注 2 原话的意思：公分母为 $q$ 的有理解对应 3n+q 问题的解。即对固定 $(k_i,\ell_i)$ 恰有一个有理解，“整数”只是附加条件
- Lemma 4：$0<\Lambda<\sum1/x_i$（用 $\log(1+x)<x$ 与链方程的乘积）；Corollary 5：$0<\Lambda<m/x_{\min}\le m/X_0$
- Lemma 6（chaining）：$x_{i+1}<b^\delta x_i^\delta$，$\delta=\log_23$。证明用到 $a_i\ge1$
- Lemma 7：$0<\Lambda<m\,c_m\,2^{-\frac{\delta-1}{\delta^m-1}K}$。证明中 $\prod x_i\ge(1+X_0^{-1})^{-m}\prod2^{k_i}a_i\ge(\cdots)2^K$，**这里明确写了“简单估计 $a_i\ge1$”**
- Lemma 12（Rhin 对 $x\log2+y\log3$ 的专用下界）：$\Lambda>e^{-13.3(0.46057+\log K)}$，即 $\Lambda>cK^{-13.3}$。Corollary 13：$x_{\min}<m\,e^{13.3(0.46057+\log K)}$
- Lemma 14：Lemma 7 与 Lemma 12 矛盾给出 $K<K_1(m)$，$K_1(m)/(m\delta^m)\to13.3\log\delta/(\log2(\delta-1))\approx15.107$。上界随 $m$ 指数增长（$\delta^m$）
- 下界侧（广义 Crandall 引理 Lemma 10）：若 $q_n+q_{n+1}\le(\log2)X_0/m$，则 $K>q_n$。这一步用的是 $x_{\min}>X_0$（计算）与渐近分数最佳逼近性
- 结论：$m\le75$ 无非平凡 m-循环（v1.44；期刊版 v1.3 为 $m\le68$）；$m\ge78$ 只有上下界

**Hercher 2023（m ≤ 91）**
- 【原文】改进点在 $\sum_iT(n_i)$（$T(n_i)$ 为从局部极小出发的奇元倒数和）的上界：$\delta<\frac{K+L}{K}<\delta+\frac{1}{3K\log2}\cdot\frac{97}{54}\cdot\frac{m}{X_0}$（Cor. 17），以及利用 $k_i$ 增长受限（$n_{i+1}<n_i^\delta$）的 Theorem 21。再用连分数引理（区间内分数的最小分母）迭代提升 $K$ 的下界，直到超过 Simons–de Weger 的上界 $K<1.4784\,m\delta^m<2.2\cdot10^{20}$（$m=91$）。$X_0=704\cdot2^{60}$（Bařina） — [arXiv:2201.00406v3](https://arxiv.org/abs/2201.00406)；[JIS 26 (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
- 【原文】不依赖 $m$ 的当前界：$K>7.2\cdot10^{10}$（Hercher–Puchert）；Eliahou 早先用连分数与当时的 $X_0$ 得到 $K>10^7$ — 同上
- Hercher 的 Lemma 8：连续 $k$ 个奇数推出 $n\equiv-1\pmod{2^k}$，$n\ge2^k-1$，即同一个 $a\ge1$ — 同上

**Eliahou 1993**
- 【二手】Discrete Math. 118 (1993) 45–56。方法：用连分数得到 $\log_23$ 的足够精细的单侧逼近，给出依赖当时 $X_0$ 的循环长度下界（具体线性组合形式未从原文核实，见 Gaps） — [MaRDI 条目](https://portal.mardi4nfdi.de/entity/Q685592)；[Halbeisen–Hungerbühler](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf) 讨论了其判据和改进（有理循环的最优长度界）
- 其中的“整数 ≥ 1”仍是 $x_{\min}>X_0$ 与 $D>0$；不用 Baker【推】

**Belaga–Mignotte / Belaga / Kaneda（3x+d 循环）——与 $\gcd(q,b_w)\cdot F\ge1$ 最接近的类比**
- 【原文】Kaneda 2015 Theorem 2.1：$d$ 为奇数，$a_{\min}$ 为奇长 $k$ 的 $(3x+d)$-正循环的最小元，则 (a) $a_{\min}\le|d|\,k\,3^k$；(b)（Belaga）$a_{\min}<|d|\,k^C$（$k\ge2$），$C>0$ 可有效计算 — [Kaneda, Fibonacci Quart. 53(2) 2015](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)；[arXiv:1010.6206](https://arxiv.org/abs/1010.6206)
- 【原文】证明：循环闭合给出 $a=d\cdot\frac{\sum_j3^{k-1-j}2^{n_1+\cdots+n_j}}{2^{n_1+\cdots+n_k}-3^k}$（即 $a=d\,c/D$）。$d>0$ 时，由 $a$ 是最小元推出 $3^i/2^{n_{k-i+1}+\cdots+n_k}<1$（对所有 $i$），从而分子每项 $<1$，得 $a<dk/(3(1-3^k/2^S))$；再用 $1-3^k/2^S\ge1/(3^k+1)$ 得 (a)，或用 Baker 推论 $1-3^k/2^S>k^{-C}$ 得 (b)。$d<0$ 对称处理（$1-2^S/3^k$）。脚注说明该估计来自 Baker 定理（Lagarias 澄清）— 同上
- 【原文】推论：对每个奇数 $d$ 和每个 $k$，奇长为 $k$ 的 $(3x+d)$-循环只有有限个 — 同上
- 【二手】Belaga 2003（Acta Arith.）给出显式版本：上界 $d\,k^{c_0}$，可取 $c_0=32$；最大元 $<dk^{c_0}(3/2)^k$ — 据 [Lagarias 注释书目 II, arXiv:math/0608208](https://arxiv.org/pdf/math/0608208)（原文未读）
- 【原文】3x+d 循环猜想（Belaga–Mignotte 2000 的表述）：对每个 $d\equiv\pm1\pmod6$，$(3x+d)$-循环个数有限 — [Kaneda](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)

**Lagarias 1990（有理循环）**
- 【二手】“The set of rational cycles for the 3x+1 problem”，Acta Arith. 56 (1990) 33–53（不是 Pacific J.）。含 Böhm–Sontacchi 定理：长 $n$ 的每个 0-1 奇偶向量恰对应一个周期 $n$ 的有理数；引入“本原循环”（元素与 $d$ 互素）和本原循环存在性猜想 — [EuDML](https://eudml.org/doc/206298)；书目信息与转述见 [arXiv:math/0309224](https://arxiv.org/pdf/math/0309224)、[JIS Cox](https://cs.uwaterloo.ca/journals/JIS/VOL15/Cox/cox10.pdf)

### Inferences
- 【推】Belaga 界的 $|d|$ 依赖不是技术性的，而是精确的尺度协变：$a=d\cdot c/D$，所以 $a_{\min}/|d|=c_{\min}/|D|=x_{\min}$ 与 $d$ 无关。界 (b) 等价于 $x_{\min}<k^C$，这是关于有理循环点 $x=c/D$ 的命题，对一切 $d$ 同时成立。所以 Belaga 界本身**不含**任何 $\gcd$ 信息。用户的 $\gcd(q,b_w)F(w)\ge1$ 若要比 Belaga 强，$F$ 必须包含 Belaga 证明里没有的东西。
- 【推】把 Belaga 界与整数性合并：对 3x+1 整数循环 $x_{\min}\in\mathbb Z_{\ge1}$；对 3x+q 本原循环 $x_{\min}\in\frac1{|q|}\mathbb Z$。Belaga 的上界 $x_{\min}<k^C$ 与这两者都相容，所以它只能和**另一个下界**（Steiner/Simons–de Weger 里的 $x\ge2^{k_i}a_i-1$，或计算的 $X_0$）配合才能得矛盾。用户框架中的对应物是：需要一个对 $b_w$ 敏感的**下界**，即“某个 $(1/b_w)\mathbb Z$ 中非零元素大于某量”，而文献中出现的唯一同类下界是 $a_i\ge1$。
- 【推】$a_i\ge1$ 在 3x+q 下的形态：链方程对 3x+q 写成 $M\mathbf a=q(2^{\ell_i}-1)_i/\ldots$ 后，$a_i$ 变为 $\frac1q$ 的倍数，$x_i=2^{k_i}a_i-q$ 型。也就是说 Simons–de Weger 的 Lemma 6–7 里用到的“$a_i\ge1$”恰好就是一个“格距 1”不等式，而它在 $T_q$ 下自动退化成“格距 $1/q$”。这是文献中“格距进入不等式”的唯一实例，且它只在 $k_i$ 大（m 小）时有力。

### Gaps
- 未读 Steiner 1977 原文（Proc. 7th Manitoba Conf.）与 Rhin 1987 原文，所用 Baker/Rhin 常数只经 Simons–de Weger 转引。
- Belaga 2003 的显式常数 $c_0=32$ 只来自书目摘要，未核原文。Belaga–Mignotte 的 3x+d 论文 “Embedding the 3x+1 conjecture in a 3x+d context” 刊于 Experimental Math. 7(2)（卷号对应 1998 年；检索摘要称“2000 年论文”，年份不一致，未核实）（[Project Euclid](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)），未读全文。
- Eliahou 1993 下界的确切形式（据记忆为 $301994a+17087915b+85137581c$ 型）未能从检索到的来源核实。
- Lagarias 1990 关于分母分布的具体定理未读原文。

## Q2. Baker–Davenport 约化与 LLL：如何把“非零 + 小”变成有限检验

### Takeaway
标准流程是三步：Baker 型下界给出巨大但有限的指数上界（$K<10^{10^5}$ 量级）；用连分数（二元情形）或 LLL 逼近格（多元情形）把上界降到可枚举范围；最后逐一检验。在 Collatz 中，这个格是指数对 $(K,K+L)$ 关于 $\delta=\log_23$ 的二维逼近格，不是循环元素的格。

### Cited Findings
- 【原文】Simons–de Weger §6.2：以 $\delta$ 的连分数（算到 $a_{200001}$）为工具，若 $K>J_2(m)$ 则 $(K+L)/K$ 必为奇数下标渐近分数；用“冠军”部分商 $A(m)$ 得改进上界 $K<K_2(m)$，$K_2(m)/(m\delta^m)\to\log\delta/((\delta-1)\log2)\approx1.1358$ — [v1.44](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)
- 【原文】§7.2 逼近格：取 $C=\lfloor\frac{X_0}{m}\frac{\log2}{2K_2(m)}\rfloor$，$\Gamma=\begin{pmatrix}1&0\\ [C\delta]&C\end{pmatrix}$，解对应格点 $\Gamma(-K,K+L)^T=(-K,\Lambda_0)$，$\Lambda_0=(K+L)C-K[C\delta]\approx\frac{C}{\log2}\Lambda$，满足 $\|\cdot\|_\infty\le K_2(m)$。用欧几里得算法得约化基后暴力枚举，候选数约 $mK_2(m)/X_0$。作者称这是比连分数更强的变体，背景见 de Weger 论文 §1.4 与第 3 章。由此得 $69\le m\le75$ 无解，$m=76,77$ 剩下 4 组 $(K,L)$ 候选 — 同上
- 【原文】de Weger 博士论文 *Algorithms for Diophantine Equations*（Leiden 1988；CWI Tract 65, 1989）是“逼近格 + LLL 约化上界”的原始系统阐述 — [CWI Tract 65 PDF](https://math.deweger.net/proefschrift/CWITract65.pdf)；[CWI 仓储](https://ir.cwi.nl/pub/13190/13190D.pdf)（目录含 “Reducing the upper bound” 一节）
- 【二手】Baker–Davenport 约化（Dujella–Pethő 形式）通常足以处理二到三个对数的线性型；LLL 对三个及以上对数更稳健 — 见 [arXiv:2107.03097](https://arxiv.org/pdf/2107.03097) 等应用论文对方法的描述
- 【原文】Hercher 2023 不用 LLL，而是用连分数引理（区间 $(\alpha,\beta)$ 内分数的最小分母），并迭代 $K$ 的下界 — [arXiv:2201.00406](https://arxiv.org/abs/2201.00406)

### Inferences
- 【推】Collatz 的对数线性型只有两个对数（$\log2,\log3$），所以 LLL 在这里退化为连分数；de Weger 的格只用于剪枝已由 Baker 有界化的指数空间，不提供新的“非零性”。“非零 + 小”的“小”永远来自 $\Lambda<m/x_{\min}$，“非零”永远来自 $D\ne0$。
- 【推】在用户框架中，若要套用 Baker–Davenport 流程，需要一个**依赖于 $w$ 内部结构**的线性型（例如对数线性型中出现 $\log(1+1/3x_t)$ 之类循环元素的项），而这些不是固定代数数的对数，Baker 理论不能直接作用。

### Gaps
- 未逐页读 de Weger 论文中 LLL 约化引理的确切陈述（只确认了章节与用法）。

## Q3. 是否有人对循环元素向量或 c(w) mod D 用格/LLL

### Takeaway
没有找到经同行评审的、对循环元素向量或 $c(w)\bmod D$ 做格约化的工作。所有已发表的格方法都作用在指数对 $(K,S)$ 上。一篇 2026 年 arXiv 人机协作论文明确把“对指数格做 LLL”列为死路。

### Cited Findings
- 【原文】Simons–de Weger 的格是 $\delta$ 的二维逼近格，作用在 $(-K,K+L)$ 上 — [v1.44 §7.2](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)
- 【二手，未经同行评审】arXiv:2603.11066（“Exploring Collatz Dynamics with Human-LLM Collaboration”）称：对指数格的 LLL 约化找到的短向量不产生循环方程，且格维数随循环长度增长；整除条件 $D\mid c$ 只是部分过滤，普遍排除仍未解决 — [arXiv:2603.11066](https://arxiv.org/abs/2603.11066)
- 【二手】arXiv:2101.04067 “Collatz Cycles and 3n+c Cycles”给出以 $2^\ell-3^n$ 为分母的循环存在公式，不用格约化 — [ResearchGate 条目](https://www.researchgate.net/publication/348403557_Collatz_Cycles_and_3nc_Cycles)
- 【二手】arXiv:2612.31378（2026，除子扰动 Collatz 映射，“denominator escape”）构造了精确整数循环，但研究的是不同映射 — [arXiv:2612.31378](https://arxiv.org/html/2612.31378)

### Inferences
- 【推】对循环元素做格约化的天然对象是 $\mathbf x=\operatorname{adj}(M)\mathbf v/\det M$；整数循环要求 $\mathbf x\in\mathbb Z^K$，格 $\{\mathbf y\in\mathbb Z^K: M\mathbf y\equiv0\}$ 的指数为 $|D|$。找“短非零向量”等价于在 $\mathbb Z^K/M\mathbb Z^K\cong\mathbb Z/D$（循环情形）中找小元素，这就是 G2-relativize 的“理想 $(c,D)$ 中可证非零且小于 $D$ 的元素”。文献中没有人给出这样一个对一切 $w$ 有效的构造；LLL 只能对每个固定 $w$ 数值地做，维数为 $K$，不产生一致的证明。

### Gaps
- 检索只覆盖 arXiv 与常见期刊；没有找到 2018–2026 期间同行评审的“Collatz cycles via lattice reduction”文章，不能排除会议论文或非英语文献。

## Q4. 已知壁垒：为什么只能对固定 m（或固定 K）得到有限性

### Takeaway
壁垒是两个量级的错位：Baker/Rhin 下界是 $\Lambda\gg K^{-13.3}$（多项式），而上界 $\Lambda<m/x_{\min}$ 要变成 $K$ 的指数小量，需要 $x_{\min}\ge2^{cK}$，这只在 $m$ 有界时由 $a_i\ge1$ 与 chaining 给出（$x_{\min}\ge2^{K(\delta-1)/(\delta^m-1)}$）。当 $m$ 与 $K$ 同阶时 $x_{\min}$ 没有指数下界，只剩计算下界 $X_0$，于是只能得到 $K$ 的下界，而得不到矛盾。

### Cited Findings
- 【原文】Lemma 7 的指数 $\frac{\delta-1}{\delta^m-1}K$ 随 $m$ 指数衰减；上界 $K<K_1(m)\approx15.1\,m\delta^m$。$m\le63$ 时它与计算下界 $K>5.75\cdot10^{15}$ 矛盾，经连分数改进到 $m\le68$，经逼近格到 $m\le75$。作者明确说可排除的 $m$ 的上限“强烈依赖 $X_0$” — [Simons–de Weger v1.44](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)
- 【原文】Simons 的 2-循环方法在 $m>2$ 时系数变负，界失效；Brox 证明 $m<2\log K$ 的 m-循环只有有限个 — 同上 §1.4
- 【原文】Simons–de Weger 预计 $m=78$ 及以后“可能要久得多”；Hercher 的 $m\le91$ 同样依赖 $X_0=704\cdot2^{60}$，并把下一个 $K$ 门槛 $1.375\cdot10^{11}$ 归结为验证到 $3\cdot2^{69}$ — [arXiv:2201.00406](https://arxiv.org/abs/2201.00406)
- 【原文】Belaga 界对每个 $d$、每个 $k$ 只给有限性，不给 $k$ 一致的个数界 — [Kaneda](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)
- 【原文】Corollary 13：$x_{\min}<m\,e^{13.3(0.46057+\log K)}$，即最小元至多是 $K$ 的多项式 — [Simons–de Weger v1.44](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)

### Inferences
- 【推】用用户的语言：文献中的“格距 1”只来自 $a_i\ge1$，它的强度是 $2^{k_i}$，即单个奇数游程的长度。$m$ 个游程把这个强度摊薄到 $2^{K/\delta^m}$。而 3x+q 的反例（$q\ge5$ 时每个大 $K$ 都有有理循环且 $x_{\min}\in\frac1q\mathbb Z$）说明：任何只用 $a_i\in\frac1{q}\mathbb Z_{>0}$ 这种格距的论证都必须在 $q=1$ 和 $q\ge5$ 之间区分出“$\log_3q$”级别的高度，这在 $K\to\infty$ 时相对于 $K^{13.3}$ 可以忽略。所以 $\gcd(q,b_w)F(w)\ge1$ 要有效，$F$ 必须随 $K$（或 $m$）指数增长且不依赖于 $m$ 有界，这正是现有文献缺少的部分。
- 【推】Belaga 界 $x_{\min}<k^C$ 与 Corollary 13 是同一件事（一个用奇长 $k=K$，一个加上 $m$ 因子）。用户若想把 $\gcd$ 留在不等式里，自然候选是把 Corollary 13 的“$\Lambda<m/x_{\min}$”换成“$\Lambda<\sum1/x_i$ 且 $x_i\in\frac{1}{b_w}\mathbb Z$”，但 $1/x_i\le b_w$ 方向只给出上界变弱，信息方向相反；需要的是下界侧的格距（例如两个循环元素之差 $x_i-x_j\in\frac1{b_w}\mathbb Z\setminus\{0\}$ 推出 $|x_i-x_j|\ge1/b_w$），文献中未见此类用法。

### Gaps
- 未找到文献讨论“循环元素之差的非零性”或“$c(w)\bmod D$ 的小代表元”作为排除工具；也未找到把 $\gcd(c,D)$ 写进 Baker 型不等式的工作。
- 2026 年末的 RH/ERH/abc 形式化证明（见项目记忆）是否带来针对 $2^S-3^K$ 的更强下界（比 $K^{-13.3}$ 好），本轮未检索。
