# 高熵奇偶串的循环最小元下界：文献调研

记号：$K$（或 $R$）为循环中奇数个数，$L$ 为偶数个数，$S=K+L$，$\delta=\log_23\approx1.585$，$\Lambda=S\log2-K\log3$，$x_{\min}$ 为循环最小元，$m$ 为局部极小数（即奇数游程数，= Brox 的 descent 数）。"已核实"表示本次读到了原文或权威文献目录的原文条目；"未核实"表示只见到二手摘要。

## 问题 1：经典循环下界（Steiner、Simons、Simons–de Weger、Hercher、Eliahou、Brox、Belaga–Mignotte、Halbeisen–Hungerbühler、Lagarias 1990、Luca）中哪些依赖块数，为什么随复杂度退化

### Takeaway
已知的所有"结构类"有限性/下界结果，参数都是游程数 $m$（局部极小数、descent 数、ascent 块数），而且它们的最小元下界都是同一个机制：逐点整数性 $x_i\equiv-1\pmod{2^{k_i}}$ 加上"链式"增长 $x_{i+1}<x_i^{\delta}$，得到 $x_{\min}\gtrsim2^{K(\delta-1)/(\delta^m-1)}$。这个下界只在 $m\lesssim\log_\delta K$ 时非平凡，正好对应 Brox 的阈值 $m<2\log K$。没有任何已知结果处理正熵串（典型串的 $m\asymp K$）。

### Cited Findings
- **Simons–de Weger（已核实，v1.44 原文）。** 定义 $m$-循环为有 $m$ 个局部极小的周期轨道；记 $x_i=2^{k_i}a_i-1$，$y_i=3^{k_i}a_i-1=2^{\ell_i}x_{i+1}$，得到"链方程" $3^{k_i}a_i-1=2^{k_{i+1}+\ell_i}a_{i+1}-2^{\ell_i}$。由此得到的矩阵 $M$ 满足 $\det M=\pm(2^{K+L}-3^K)$，每组 $(k_i,\ell_i)$ 恰有一个有理解；脚注说明，公分母为 $q$ 的有理解对应 $3n+q$ 问题的解 — [Simons–de Weger v1.44](https://deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)
- Simons–de Weger 引理 4：$0<\Lambda<\sum_{i}1/x_i$；推论 5：$0<\Lambda<m/x_{\min}$ — 同上
- Simons–de Weger 引理 6（链式）：$x_{i+1}<b^{\delta}x_i^{\delta}$，其中 $b\approx0.646$。证明只用到 $x_{i+1}\le\frac12(2^{k_i})^{\delta-1}(x_i+1)$ 与 $a_i\ge1$ — 同上
- Simons–de Weger 引理 7：$0<\Lambda<m\,c_m\,2^{-\frac{\delta-1}{\delta^m-1}K}$，$c_m<0.30577$（$m\ge30$）。证明是把 $\prod x_i\ge(1+X_0^{-1})^{-m}2^K$（来自 $x_i+1=2^{k_i}a_i$）与链式上界 $\prod x_i\lesssim x_0^{(\delta^m-1)/(\delta-1)}$ 比较，**等价于 $x_{\min}\gtrsim c\cdot2^{K(\delta-1)/(\delta^m-1)}$**。作者称所得上界"对 $m$ 呈指数" — 同上
- Simons–de Weger 主定理：$1\le m\le75$ 无非平凡 $m$-循环；$m\ge78$ 时 $K<1.3993\,m\delta^m$（$78\le m\le90$）、$x_{\min}<339.14\,m^2\delta^m$ 等，全部上界都是 $\delta^m$ 型（约 $e^{0.46057m}$）。下界来自 Crandall 引理的推广（引理 10：若 $q_n+q_{n+1}\le(\log2)X_0/m$，则 $K>q_n$）— 同上
- Simons–de Weger 对 Steiner 的复述：Steiner（1977/78）1-循环的关键（隐含）不等式是 $0<(k+\ell)\log2-k\log3<1/x_{\min}$，且 $x_0=a2^k-1\ge2^k-1$，所以右边对 $k$ 指数小。这一论证在 $m=2$ 时"自然推广"为 $\Lambda<1/x_0+1/x_1$，但 $k_0$ 或 $k_1$ 可能很小，收敛子论证失效；Simons（2004）用 $k_0,k_1$ 的平均值修补，可到 $m=2$，但 $m>2$ 时指数系数 $d$ 变负 — 同上
- Simons（2005）*Math. Comp.* 74, 1565–1572：不存在非平凡 2-循环；Simons（2007）*J. Number Theory* 123, 10–17：归纳证明，"不能推广到 $m\ge3$" — [Lagarias 文献目录 II](https://arxiv.org/pdf/math/0608208)
- **Brox（2000）**，"Collatz cycles with few descents"，*Acta Arith.* 92, 181–188：descent 数 $d(C)<2\log|C|$ 的 $3x+1$ 循环只有有限个，用 Baker–Feldman 界，原则上有效（未读原文；以 Lagarias 目录条目为准）— [Lagarias 文献目录 II](https://arxiv.org/pdf/math/0608208)；期刊信息见 [mathdoc 引文](https://geodesic.mathdoc.fr/export_citation/10_4064_aa_92_2_181_188/bib)
- **Luca（2005）**，*SUT J. Math.* 41, 31–41：把相邻 $\ell_j$ 相同的段称为块；任何非平凡循环至少有 $C_1\log n$ 个 ascent（$L_j=1$ 的块），改进 Mimuro（2001），用对数线性形式（未读原文）— [Lagarias 文献目录 II](https://arxiv.org/pdf/math/0608208)
- **Hercher（2023）**，"There are no Collatz $m$-cycles with $m\le91$"，*J. Integer Seq.* 26, Art. 23.3.5（已核实，arXiv 原文）。定理 16（Eliahou 式）：$\delta<\frac{K+L}K<\delta+\frac1{3K\log2}\sum_{i=1}^mT(n_i)$，其中 $T(n_i)$ 是从第 $i$ 个局部极小开始的上升段内奇数倒数之和。推论 17：$\sum T(n_i)\le\frac{97}{54}\cdot\frac m{X_0}$。引理 20：$n_{i+1}<n_i^{\delta}$。定理 21 把极小值分为"小 $n_i$"和"$k_i$ 增长"两组 — [Hercher arXiv:2201.00406](https://arxiv.org/abs/2201.00406)
- Hercher 中 $x_{\min}$ 的下界**全部是计算验证得到的 $X_0$**（$X_0=704\cdot2^{60}$），不是从串结构推出的。引理 9 用到合并：若 $\ell_i\ge2$，则 $(n_i-1)/2$ 的轨道会并入循环，所以 $n_i>2X_0$ — 同上
- Hercher：若 $X_0\ge1536\cdot2^{60}=3\cdot2^{69}$，则 $K>1.375\cdot10^{11}$（推论 29，C++ 程序跟踪 $n_i$ 模 $2^k$ 的剩余类）— 同上
- **Eliahou（1993）**，*Discrete Math.* 118, 45–56：非平凡循环周期 $p=301994A+17087915B+85137581C$，$B\ge1$；最小周期 $\ge17087915$；用 $\log_23$ 的连分数和 $n<2^{40}$ 的验证 — [Lagarias 文献目录 I](https://arxiv.org/pdf/math/0309224)
- **Halbeisen–Hungerbühler（1997）**，*Acta Arith.* 78, 227–239：给出长度为 $k$ 的有理循环最小元的"最优"**上界** — 同上
- **Belaga（2003）**，*Acta Arith.* 106, 197–206：$3x+d$ 循环（长 $l$、奇长 $k$）的最小元 $\mathrm{prg}(C)\le d/(2^{l/k}-3)$，所以 $\log_23<l/k\le\log_2(d+3)$（**上界**）— [Lagarias 文献目录 II](https://arxiv.org/pdf/math/0608208)
- **Lagarias（1990）**，"The set of rational cycles for the $3x+1$ problem"，*Acta Arith.* 56, 33–53：有无穷多个 $k$，使 $T_k$ 有至少 $k^{1-\epsilon}$ 个周期 $\le\log k$ 的互异循环；也有无穷多个 $k$ 没有周期 $<k^{1/3}$ 的循环 — [Lagarias 文献目录 I](https://arxiv.org/pdf/math/0309224)
- Lagarias 目录 II 认为，用超越数论刻画周期轨道类型的论文有 Steiner（1978）、Belaga–Mignotte（1999）、Brox（2000）、Simons（2005）、Simons–de Weger（2005）— [Lagarias 文献目录 II](https://arxiv.org/pdf/math/0608208)

### Inferences
- **核心观察。** Simons–de Weger 引理 7 推出的最小元下界 $x_{\min}\gtrsim2^{K(\delta-1)/(\delta^m-1)}$ **只用了逐点整数性**（$x_i+1=2^{k_i}a_i$、$a_i\ge1$），没有用全局整除 $D\mid C$。这与本项目 G9-inner 的机制同类：前者按游程分段，后者按机械段分段。
- **退化方式是双指数。** 链式不等式 $x_{i+1}<x_i^\delta$ 绕 $m$ 步累积成 $\delta^m$，所以下界只在 $m\le\log_\delta K\approx2.17\log K$ 时对 $K$ 指数非平凡。这与 Brox 的 $d(C)<2\log|C|$ 量级一致；二者用 Baker 的方式不同，此处是推断。
- 典型（正熵）串有 $m\asymp K/4$ 个游程，比这一阈值高出指数量级。本项目的 $(2-\varepsilon)\sqrt R$ 机械段结果在"复杂度参数"上已经远超文献中的 $O(\log K)$ 游程，因为一个机械段可以包含很多游程。
- 文献中的最小元**下界**（Steiner 的 $2^k-1$、Simons–de Weger 的链式）全部属于"少块"类型；Halbeisen–Hungerbühler、Belaga、Fernández–Ibáñez 给的都是**上界**。
- Lagarias 1990 说明，对 $3x+k$ 的有理循环，短周期循环可以大量存在。这与项目备忘录中"每个串都是某个 $3x+Q$ 的循环"的缩放障碍相符：任何下界都必须区分分母为 1 的情形。

### Gaps
- Brox、Luca、Steiner 原文未读到（付费期刊），引用的是 Lagarias 目录的摘要；Brox 的 "$2\log|C|$" 中对数的底未核实。
- 未找到任何把 $x_{\min}$ 下界写成游程数 $m$ 以外的复杂度量（因子复杂度、熵、机械段数）的函数的文献。

## 问题 2：用串结构表示的最小元结果；循环元素的 2 进/3 进分布

### Takeaway
现有文献中，"最小元 vs 串结构"的结果只有两类：少块时的指数下界（问题 1），以及对一般串的上界（Christoffel 词极值、Belaga、Halbeisen–Hungerbühler）。关于循环元素 2 进分布的结构性结果只有逐点同余（$x\equiv-1\bmod 2^k$、合并引理）；没有找到"整个循环的 2 进树"或差异估计类结果。

### Cited Findings
- **Fernández–Ibáñez（2026-07）**，"Christoffel words as extremal structures in Collatz dynamics"，arXiv:2607.24844（已读 HTML 版）。定义 $C(d)=\sum_{i=1}^N2^{i-1}3^{r_i(d)}d_i$，周期点 $x=C(d)/(2^N-3^{r_0})$，$C_{\min}(d)=\min_jC(\tau^jd)$。定理 7.3：在固定长度和 1 的个数的串中，Christoffel 词在旋转意义下是 $C_{\min}$ 的唯一最大者。定理 8.2：若 $N/r>\log_23$，轨道上有某元素 $\le1/(2^{N/r}-3)$。这是**上界**，不用整除条件。论文对"远离 Christoffel 的串"只有定性结论（每次 $10\to01$ 移动严格增大 $C$），讨论部分称非 Christoffel 串"strictly suboptimal"，这属启发式；定理 6.3 的证明有一步不完整 — [arXiv:2607.24844 HTML](https://arxiv.org/html/2607.24844v1)
- Hercher 引理 8（经典）：若 $n,C(n),\dots,C^{k-1}(n)$ 都是奇数，则 $n\equiv-1\pmod{2^k}$，所以 $n\ge2^k-1$。引理 9（合并）：$\ell_i\ge2$ 时 $(n_i-1)/2$ 并入同一轨道。推论 29 的程序跟踪每个 $n_i$ 模 $2^k$ 的剩余类，并用"剩余类中最小正元"作为 $n_i$ 的下界 — [Hercher arXiv:2201.00406](https://arxiv.org/abs/2201.00406)
- López–Stoll（2009），"The $3x+1$ conjugacy map over a Sturmian word"，*Integers* 9, A13, 141–162：研究共轭映射 $\Phi:\mathbb Z_2\to\mathbb Z_2$ 在 2 进展开为 Sturmian 词的点上的值，给出广义连分数展开；数值例子表明 $\Phi(x)$ 的 2 进展开具有"满复杂度"（未读原文）— [Lagarias 文献目录 II](https://arxiv.org/pdf/math/0608208)

### Inferences
- Hercher 推论 29 的"剩余类最小正元"在实质上就是项目里的"相同 $\ell$ 前缀 $\Rightarrow2^\ell\mid n_t-n_u$"思想的局部版本，但它只用来逼近计算得到的 $X_0$，不产生随 $K$ 增长的下界。
- López–Stoll 的结论（Sturmian 输入 → 满复杂度输出）提示：在 2 进共轭下，低复杂度与高复杂度并不保持，复杂度判据可能需要在"奇偶串一侧"而不是"元素 2 进展开一侧"表述。

### Gaps
- 没有找到关于"整数循环全部元素的 2 进前缀树"的任何文献（数字树、超度量差异、van der Corput 型），也没有找到针对 Collatz 的此类工具。
- Halbeisen–Hungerbühler 的确切上界公式没有读到原文。

## 问题 3：可用工具（2 进树、S-单位/近碰撞、熵–算术刚性）

### Takeaway
熵–算术刚性方向（Furstenberg ×2×3、Rudolph–Johnson、Host、BLMV 有效版）讨论的是 $\mathbb R/\mathbb Z$ 上的不变测度或闭集，结论是"正熵 ⇒ Lebesgue"或"非稠密 ⇒ 靠近小分母有理数"。循环点 $c_i/D$ 本身就是 ×2 作用下（近似）有限轨道上的有理点，所以这类定理的输出（"是有理数"）对循环是平凡的。目前没有看到能把"高熵"直接转化为"整数性 ⇒ 大最小元"的现成工具。Baker/Matveev 型界只在项数（块数）有界或增长缓慢时有效，正是问题 1 的退化来源。

### Cited Findings
- Bourgain–Lindenstrauss–Michel–Venkatesh，"Some effective results for ×a×b"，*Ergodic Theory Dynam. Systems*（2009）：给出 Furstenberg 定理与 Rudolph–Johnson 定理的有效版本。核心假设是测度在尺度 $1/N$ 划分上的 Shannon 熵 $\gtrsim c\log N$，作者"未优化指数"（摘要信息）— [EPFL PDF](https://infoscience.epfl.ch/record/129276/files/blmv.pdf?version=1)；[Cambridge](https://www.cambridge.org/core/product/01225FAD40EEBC38F3AE1A5C119D0267)
- 定量 Furstenberg 型陈述：每个点 $x$，要么 ×2×3 轨道 $\varepsilon$-稠密，要么 $x$ 离某个分母 $\le n$ 的有理数距离 $\le\delta$（据 arXiv:2510.17744 对 BLMV 的引用，未读原文）— [arXiv:2510.17744](https://arxiv.org/pdf/2510.17744)
- Brox 用 Baker–Feldman，Simons–de Weger 用 Rhin（1987）与 Laurent–Mignotte–Nesterenko 二元对数形式；二者都需要先把 $\Lambda$ 证明为对 $K$ 指数小，而这一步正是由少块链式不等式提供的 — [Simons–de Weger v1.44](https://deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)；[Lagarias 文献目录 II](https://arxiv.org/pdf/math/0608208)

### Inferences
- **熵刚性用不上的原因（推断）。** Rudolph/BLMV 刻画的是不变测度，要求在所有尺度上有正熵。一个循环对应的轨道测度是有限原子测度，熵为 0；"奇偶串高熵"是符号层面的复杂度，并不是 $\mathbb R/\mathbb Z$ 上测度的熵。要用这类定理，需要构造一个由串诱导、在 ×2 与 ×3 下近似不变的测度（例如 $\{c_i/D\}$ 或 $\{n_i2^{-S}\}$ 的经验分布），并证明它在尺度 $2^{-\ell}$（$\ell\lesssim\log m$）上熵大。即使做到，结论也只是"等分布"，还要再接整数性才能推出 $m$ 大。这条路尚无文献先例。
- **S-单位/近碰撞（推断）。** $2^\ell\mid n_t-n_u$ 型同余把 $n_t-n_u$ 写成 $2^\ell\cdot$整数，若再沿轨道推进可得到 $3^a2^b$ 型差。多点情形相当于多项 $S$-单位方程。Evertse–Schlickewei–Schmidt 的解数界随项数呈指数（这是一般知识，本次未检索核实）；高熵串需要的项数随 $K$ 增长，这与 Brox 的 $\log K$ 阈值是同一种退化。
- 本项目"单对前缀碰撞只给多项式"的现象与此一致：要超越多项式，需要同时利用很多对碰撞（即整个 2 进前缀树），而文献中没有对应工具。

### Gaps
- 未找到"数字树/超度量差异"用于互异整数集合下界的现成定理（例如"$N$ 个互异正整数、其 2 进前缀树等于给定树 ⇒ 最大元 $\ge$ …"）。这本质上是项目自己的组合问题，未见文献。
- Host、Hochman–Lindenstrauss 等熵结果没有逐篇核实，上面只核实了 BLMV。

## 问题 4：Tao 2019 的熵/3 进机制对高熵串循环最小元有无作用

### Takeaway
没有直接作用。Tao 的结果是对数密度意义下的"几乎所有起点"，循环是零密度集；其核心估计（3 进循环群上偏斜随机游走的特征函数高频界）处理的是随机起点的 Syracuse 变量分布，不涉及单个周期轨道。论文摘要和 Hercher 对它的引用都没有提到循环。

### Cited Findings
- Tao，"Almost all orbits of the Collatz map attain almost bounded values"，*Forum Math. Pi* 10（2022）e12：对任意 $f\to\infty$，对数密度意义下几乎所有 $N$ 有 $\mathrm{Col}_{\min}(N)\le f(N)$。关键是 Syracuse 首达随机变量的近似输运性质、3 进循环群上偏斜随机游走特征函数的高频估计，以及二维更新过程与"三角形并集"的相互作用。摘要页没有提到周期轨道 — [arXiv:1909.03562](https://arxiv.org/abs/1909.03562)
- Hercher 在引言中只把 Tao 当作"几乎所有轨道"的背景结论引用，与循环的讨论分开 — [Hercher arXiv:2201.00406](https://arxiv.org/abs/2201.00406)

### Inferences
- 可借鉴的是技术而非结论：Tao 的特征函数估计本质上是"Syracuse 偏移 $\sum3^{-j}2^{-s_j}$ 在 $\mathbb Z/3^n$ 上的等分布"，而循环的 $c(w)=\sum3^{R-1-j}2^{s_j}$ 恰是同类对象。可以设想用高熵串族上 $c(w)\bmod p$ 的分布来控制 $D\mid c(w)$ 的概率，但那又回到 $D\mid C$ 的全局条件，与"不依赖 $D\mid C$"的目标相反。这是推断，没有文献支持。

### Gaps
- 没有读 Tao 正文，所以不能排除正文中有关于周期轨道的附注。

## 问题 5：截至 2026 年 12 月的新进展

### Takeaway
没有找到 Hercher（2023，$m\le91$）之后、经同行评审的新块数结果或最小元下界。2025–2026 年的检索结果是：一篇关于 Christoffel 词极值的 arXiv 预印本（只给上界），以及若干声称"证明无非平凡循环"的预印本或期刊文章，其论证本身承认缺少 $|2^s-3^r|$ 的下界等关键步骤，不可信。

### Cited Findings
- Fernández–Ibáñez（2026-07，arXiv:2607.24844）：见问题 2 — [arXiv](https://arxiv.org/abs/2607.24844)
- arXiv:2112.12962（多次修订至 2026）：定理 3.1 给出 $m_c\ge(3^r-2^r)/(2^s-3^r)$；作者在后期版本中承认，排除非平凡循环还需要 $|2^s-3^r|$ 的正下界，文中没有提供 — [arXiv:2112.12962](https://arxiv.org/abs/2112.12962)
- arXiv:2502.00948（2026-04 版）称其引理 B.1 以较弱形式出现在 Knight 新近发表的论文中 — [arXiv:2502.00948](https://arxiv.org/pdf/2502.00948)
- Laurore（*Applied Mathematics*，SCIRP，2025）声称改进 Eliahou 2021 年的长度下界 $n>17026679261$ 并推出无非平凡循环；可信度低，未核实 — [SCIRP](https://www.scirp.org/journal/paperinformation?paperid=143316)
- ccchallenge.org 列出"任何非平凡循环至少 17087915 个元素"，并提到一个 Lean 验证的"十五个对齐块"最小起点结果（未核实一手来源）— [ccchallenge.org](https://ccchallenge.org/)

### Inferences
- 从块数角度看，状态仍是 Simons–de Weger / Hercher 的 $m\le91$ 加上 Brox 的 $m<2\log K$ 渐近有限性。高熵（$m\asymp K$）情形没有任何文献结果。本项目的机械段方法可能是目前唯一超出 $O(\log K)$ 游程阈值的结构类下界（这是相对于本次检索范围的判断）。

### Gaps
- 未检索到 Hercher 之后是否有人把 $m$ 推到 92 以上（$X_0$ 已有新进展，按 Hercher 的方法可直接推进，但没找到出版物）。
- 项目备忘录提到 2026 年末 abc/Vojta 有新的证明声明；本次没有检索它们是否被用于循环问题（备忘录中的 Rozier 指出 abc 不直接适用）。
