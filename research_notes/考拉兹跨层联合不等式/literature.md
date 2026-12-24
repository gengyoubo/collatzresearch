# 3x+1 环的无条件不等式：哪些机制真正用到了 "+1"（文献调研，截至 2026-12）

> 记号：加速映射 $C(n)=n/2$（偶），$C(n)=(3n+d)/2$（奇）。一个环含 $K$ 个奇数（o-step）、$L$ 个偶数（e-step），$N:=K+L$，$\delta:=\log_2 3$。环方程（Lagarias 1990 / Kaneda 2014 式 (2.2)、(3.1)）：
> $$x\,(2^{N}-3^{K}) \;=\; d\cdot A(v),\qquad A(v)=\sum_{i=0}^{K-1}3^{K-1-i}2^{k_i}\ \ (v=\text{奇偶向量}).$$
> 关键观察贯穿全文：$d$ 在环方程中**只作为整体乘子**出现。

## 问题 1：经典无条件结果（Steiner、Eliahou、Simons–de Weger、Hercher、Belaga–Mignotte、Kaneda）用的是什么不等式？

### Takeaway
所有经典结果都由三块拼成：(i) 乘积恒等式 $2^{N}=\prod_{n\in\Omega_o}(3+d/n)$ 给出 $N/K$ 与 $\log_2 3$ 的极窄夹逼；(ii) $\log_2 3$ 的连分数 / Baker 型线性形式下界把"窄区间"变成"$K$ 极大"；(iii) 计算验证上界 $X_0$ 给出 $x_{\min}>X_0$。只有 (iii) 和环的组合结构（$m$-cycle 计数）使结论对 3x+1 成立；(i)(ii) 对一切 $d$ 同形。

### Cited Findings
- **Hercher 定理 16（沿用 Eliahou 1993 的方法）**：对任意 $m$-cycle，
  $$\delta<\frac{K+L}{K}<\delta+\frac{1}{K\cdot 3\log 2}\sum_{i=1}^{m}T(n_i),\qquad T(n_i)=\sum_{t=0}^{k_i-1}\frac{1}{C^t(n_i)}.$$
  证明来自 $\prod_{n\in\Omega}n=\prod_{n\in\Omega}C(n)$ 推出 $2^{K+L}=\prod_{n\in\Omega_o}(3+\tfrac1n)$，再用 AM–GM 得 $3^K<2^{K+L}\le(3+\mu)^K$，$\mu=\frac1K\sum_{n\in\Omega_o}\frac1n$ — [Hercher, JIS 26 (2023) Art. 23.3.5 / arXiv:2201.00406v3](https://arxiv.org/abs/2201.00406v3)
- Hercher 的辅助引理：Remark 7 $T(n_i)<3/n_i<3/X_0$；Lemma 8 连续 $k$ 个 o-step 的奇数满足 $n\equiv-1\pmod{2^k}$；Lemma 9 若 $\ell_i\ge2$，则 $n_i$ 与 $(n_i-1)/2$ 的轨道合并；Lemma 20 $n_{i+1}<n_i^{\delta}$，$k_{i+j}\le\delta^j\log(n_i+1)/\log2$ — [Hercher arXiv:2201.00406](https://arxiv.org/abs/2201.00406v3)
- **主定理证明链**（Theorem 23）：从 Simons–de Weger 的 $K>7\cdot10^{11}$ 出发，用 $X_0=704\cdot2^{60}\approx8.1\cdot10^{20}$ 得到 $\delta<N/K<\delta+6.9\cdot10^{-32}$，再用连分数（Lemma 22：开区间内分母最小的分数）得 $K>5.2\cdot10^{15}$，迭代 7 轮后 $K>7.94\cdot10^{21}$，超过 Simons–de Weger 给出的上界 $K<1.4784\,m\,\delta^{m}<2.2\cdot10^{20}$，矛盾，故无 $m\le91$ 的 $m$-cycle — [Hercher](https://arxiv.org/abs/2201.00406v3)
- Hercher 指出：Simons–de Weger 2005 得 $m\ge68$，2010 更新版用新 $X_0$ 得 $m\ge76$；Hercher 2018 得 $m\ge77$；依赖 $X_0$ 的 $K$ 下界（Eliahou $K>10^7$ → Hercher/Puchert $K>7.2\cdot10^{10}$）。论文还证明：只要验证到 $X_0\ge1536\cdot2^{60}=3\cdot2^{69}$，即可得 $K\ge1.375\cdot10^{11}$ — [Hercher](https://arxiv.org/abs/2201.00406v3)；存在一份勘误，修正 Theorem 21 证明中不等式推导的错误 — [Corrigendum (JIS)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
- Simons–de Weger：Acta Arith. 117 (2005) 51–70，"Theoretical and computational bounds for m-cycles of the 3n+1 problem" — [IMPAN](https://impan.pl/pl/wydawnictwa/czasopisma-i-serie-wydawnicze/acta-arithmetica/all/117/1/82263/theoretical-and-computational-bounds-for-m-cycles-of-the-3n-1-problem)；Simons 2005（Math. Comp.）用 Laurent–Mignotte–Nesterenko 的二元对数线性形式下界把 Steiner 的 1-cycle 证明推广到 2-cycle — [AMS Math. Comp. 74 (2005)](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)
- Steiner (1977)：除平凡 (1;2) 外无 1-cycle；Simons 2005：无 2-cycle；Eliahou 1993：非平凡环周期 $p=301994a+17087915b+85137581c$（$a,b,c\ge0$，$b\ge1$，$ac=0$），依赖 $\ln3/\ln2$ 的连分数；截至 2025 年环长最好下界为 217976794617 个奇项（无 shortcut 时 355504839929）— [Wikipedia: Collatz conjecture](https://en.wikipedia.org/wiki/Collatz_conjecture)
- **Kaneda / Belaga（3x+d 一般情形）**：若 $a_{\min}$ 是奇长 $k$ 的 $(3x+d)$-环最小元，则 (a) $a_{\min}<|d|\,k\,3^{k}$；(b)（Belaga）$a_{\min}<|d|\,k^{C}$（$k\ge2$，$C$ 可有效计算），(b) 依赖 Baker 定理给出的 $1-3^k/2^{N}>k^{-C}$。推论：对每个 $d$、每个 $k$，奇长 $k$ 的 $(3x+d)$-环只有有限多个；最大元 $a_{\max}<|d|k^{C}(3/2)^k$（Belaga–Mignotte）。作者注：估计精度"高度依赖于 $\log2,\log3$ 线性组合的丢番图逼近" — [Kaneda, arXiv:1010.6206](https://arxiv.org/pdf/1010.6206)
- Belaga–Mignotte, "Embedding the 3x+1 conjecture in a 3x+d context", Exp. Math. 7 (1998) 145–151：把 3x+d 猜想拆为发散性与"环有限"两部分；实验给出 $d=-1,5$ 等的环 — [Project Euclid](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)；Cox 指出 Belaga–Mignotte 的环表并不完整 — [Cox, JIS 15](https://cs.uwaterloo.ca/journals/JIS/VOL15/Cox/cox10.pdf)

### Inferences
- 把 Hercher 定理 16 的推导对 $3x+d$ 重做：$2^{K+L}=\prod_{n\in\Omega_o}(3+d/n)$，于是 $\mu$ 换成 $\mu_d=\frac{d}{K}\sum 1/n\le d/x_{\min}$。**整个上界只依赖比值 $x_{\min}/d$**。这正是"齐次性"：所有 Archimedean 不等式在 $(x,d)\mapsto(\lambda x,\lambda d)$ 下不变。
- $d$ 的**符号**是唯一被 Archimedean 层看到的信息：$d>0$ 时 $N/K>\log_23$（$2^N>3^K$），$d<0$ 时 $N/K<\log_23$。核对：3x−1 的 $\{5,7\}$ 环 $K=2,L=1$，$N/K=1.5<1.585$；$\{17,\dots\}$ 环 $K=7,N=11$，$2^{11}=2048<3^7=2187$。所以负整数环（等价 3x−1）在"哪一侧逼近 $\log_23$"上就已与 3x+1 分开，但这不是"+1 排除环"，只是区分 $d$ 的正负（我自己的计算，与 Kaneda 对 $d<0$ 情形分别处理的式 (2.8)–(2.10) 一致）。
- Hercher 的 Lemma 8/9 形式上写了 "−1"、"$(n-1)/2$"，但对 $3x+d$ 有直接类比（$n\equiv-d\pmod{2^k}$、$(n-d)/2$）；它们是组合/2-adic 结构，不是"d=1 才成立"的东西（推断，未见文献专门讨论）。

### Gaps
- 未取得 Simons–de Weger 原文全文，无法逐字给出其 $K<1.4784\,m\,\delta^m$ 上界的推导细节（Hercher 引用为其 2010 版 Theorem 3 附近的结果）。
- Steiner 1977 的原证明是否用到计算验证界（而非仅 Baker + 连分数），本次未能核实原文。
- 未找到 Brox 的相关论文。

## 问题 2：哪些论证依赖 $x_{\min}\ge X_0$（计算验证界），哪些是纯结构性的？对 3x+d / 3x−1 哪一步失效？

### Takeaway
"排除 $m\le91$""$K\ge2.18\cdot10^{11}$"这类结论**全部**依赖 $X_0$；不依赖 $X_0$ 的只有"给定长度只有有限多个环""$x_{\min}<|d|k^C$"这类有限性/上界结论，而它们对每个 $d$ 都成立、无法区分 $d=1$。对 3x+d，失效的恰恰是"所有 $n\le X_0$ 都进入平凡环 ⇒ $x_{\min}>X_0$"这一步。

### Cited Findings
- Hercher 定义 $X_0$ 为"已知所有 $n\le X_0$ 都进入平凡环"的最大数，论文写作时 $X_0=704\cdot2^{60}$；Remark 7 等所有 $T(n_i)$ 上界都形如 $c/X_0$ — [Hercher](https://arxiv.org/abs/2201.00406v3)
- Hercher 的 Corollary 19 明确是"Provided that $X_0\ge704\cdot2^{60}$"的条件性陈述；Table 1 的"对所有 $m$，$K>7.2\cdot10^{10}$"同样依赖已知 $X_0$ — [Hercher](https://arxiv.org/abs/2201.00406v3)
- Barina (J. Supercomputing 81, Art. 810, 2025) 把验证界推到 $2^{71}$ — [Springer](https://link.springer.com/article/10.1007/s11227-025-07337-0)；Angeltveit 2026 预印本提出新算法，认为类似资源下可达 $2^{77}$ — [arXiv:2602.10466](https://arxiv.org/html/2602.10466v1)
- Belaga/Kaneda 的 $a_{\min}<|d|k^C$ 与 $a_{\min}<|d|k3^k$ 不依赖任何计算界，仅用 Baker 定理与环的极小性 — [Kaneda](https://arxiv.org/pdf/1010.6206)

### Inferences
- 由于 $2^{71}>3\cdot2^{69}=1536\cdot2^{60}$，Hercher Corollary 29 的条件已被 Barina 2025 满足，因此 $K\ge1.375\cdot10^{11}$ 已成立；Wikipedia 引的 217976794617 与此一致（推断）。
- **对 3x+d 精确失效点**：Hercher 证明链 = [结构不等式 $\delta<N/K<\delta+\frac{d\,m'}{K\,X}$] + [$X$ 的下界] + [连分数] + [Simons–de Weger 的 $K$ 上界（随 $m$）]。前、后三项对 $d$ 都成立（只把 $X$ 换成 $X/d$）；唯一不成立的是"$x_{\min}>X_0$"：对 $d=5,7,13,\dots$ 及 $d=-1$ 存在小 $x_{\min}$ 的环（如 3x−1 的 5, 17），所以没有可用的 $X_0$。换言之，**这些定理对 3x+1 的特殊性 = 一个计算事实**。
- 纯结构的上界（Belaga）是 $x_{\min}\lesssim|d|k^C$，与 $X_0$ 下界合起来才给出 $k$ 的下界；永远得不到"$k$ 无上界 ⇒ 矛盾"的无条件证明。

### Gaps
- 未找到任何把 Hercher/Simons–de Weger 证明链逐条移植到 $3x+d$ 的文献（只能自行推断）。

## 问题 3：3x+d、负整数、5x+1、有理环的已知结果；它们满足/违反哪些不等式？

### Takeaway
Lagarias 1990 把问题彻底统一：每个周期奇偶向量恰好对应一个有理数环；$3x+d$ 的整数环 ≡ 分母为 $d$ 的 3x+1 有理环。因此任何对有理环成立的（Archimedean、2-adic、组合）不等式都**不可能**区分 $d=1$；能区分的只有"分母 $=1$"的整除条件 $(2^N-3^K)\mid A(v)$。

### Cited Findings
- Lagarias (Acta Arith. 56 (1990) 33–53) "The set of rational cycles for the 3x+1 problem"，关键词：primitive cycles, rational cycles — [IMPAN](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)；对 shortcut 映射，"任何周期奇偶序列恰由一个有理数生成"，生成有理数为 $\dfrac{3^{m-1}2^{k_0}+\dots+3^0 2^{k_{m-1}}}{2^n-3^m}$ — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)
- Kaneda 把（广义）环猜想重述为纯算术问题：环猜想 ⇔ 若 $(2^n-3^k)\mid A_k(n_1,\dots,n_{k-1})$ 则要么 $n_1+\dots+n_{k-1}\ge n$，要么 $n=2k,\ n_i=2$；$3x+d$ 版本是 $(2^n-3^k)\mid d\,A_k$ — [Kaneda](https://arxiv.org/pdf/1010.6206)
- Kaneda：$d\equiv3\pmod6$ 可约化为 $d'\equiv\pm1\pmod 6$；$(3x+d)$-环猜想：对 $d\equiv\pm1\pmod6$ 环数有限；整数上 3x+1 的已知环 (1)、(−1)、(−5,−7)、(−17,−25,−37,−55,−41,−61,−91) — [Kaneda](https://arxiv.org/pdf/1010.6206)
- Gupta (arXiv:2008.11103)：$3n+k$ 族的环生成函数；环结构在族内"继承"且不变；某些 $k$ 可有任意多个环 — [arXiv:2008.11103](https://arxiv.org/abs/2008.11103)
- Knight, "Collatz high cycles do not exist", Discrete Math. 349(3) (2026) 114812：在奇分母有理环中，上 Christoffel 词参数化给定长度与奇密度的 high cycles，并证明这些 high cycle 都不全是整数 — [researchr](https://researchr.org/publication/Knight26/bibtex)，转述自 [Fernández–Ibáñez arXiv:2607.24844](https://arxiv.org/pdf/2607.24844)
- Fernández–Ibáñez (2026-07)：Christoffel 词在旋转意义下是 $C_{\min}(d)$ 在 $D_{N,r}$ 上的唯一最大化者；与 Knight 结合，当 $N/r\in(\log_23,2]$ 时唯一极值奇偶模式不能对应全整数环 — [arXiv:2607.24844](https://arxiv.org/abs/2607.24844)

### Inferences
- **负整数环 / 3x−1**：满足 $N/K<\log_23$ 一侧的同型夹逼，满足 Belaga 上界（$d=-1$）；只是"违反"$x_{\min}>X_0$。
- **5x+1**：自行验证 $\{13,33,83\}$（$13\to66\to33\to166\to83\to416\to\dots\to13$）与 $\{17,43,27\}$ 为环。乘积恒等式变为 $2^{N}=\prod(5+1/n)$，即 $N/K\in(\log_25,\ \log_25+\mu/(5\ln2))$；同一机制完全适用，只是常数换成 $\log_25$（我的推导，未找到专门文献）。所以 5x+1 环也不违反任何"结构不等式"。
- **Knight 2026 是目前唯一明确利用"整数性（分母=1）"的无条件非存在结果**，但只覆盖 high cycles（Christoffel 型极值模式）这一子类，而非全体环。它是否对 $3x+d$ 的 high cycle 同样"非整数"（即是否真正区分 $d=1$），本次未能读到原文确认。
- 这与用户记忆"b-level conditions blind to $D_u$"完全一致：文献里能区分 $d$ 的只有整除层，Archimedean/2-adic 层都对 $d$ 齐次。

### Gaps
- 未取到 Lagarias 1990、Knight 2026 原文；Belaga–Mignotte 的 $d=5,7,13$ 环具体表与 5x+1 环的文献来源未逐一核对。

## 问题 4：2024–2026 年是否有"跨层联合不等式"（奇偶向量 × 2-adic × Archimedean）？现状如何？

### Takeaway
没有找到同行评审的、把 Baker 界与 2-adic 约束联合起来无条件排除环的结果。2026 年的可靠新进展是 Knight（整数性 + Christoffel 组合）与 Fernández–Ibáñez（极值奇偶词），以及计算界提升；其余"排除所有环"的说法来自未审稿的 Zenodo 预印本。

### Cited Findings
- Dhiman–Pandey (arXiv:2601.12772, 2026)：对奇素数 $q$ 与奇数 $d$，$T_{q,d}$ 的任意步转移关系在 base-2 Büchi 算术中不可一阶定义（由 Cobham–Semënov 定理），故无有限自动机能识别它；不直接给出环的存在/不存在 — [arXiv:2601.12772](https://arxiv.org/abs/2601.12772)
- arXiv:2603.11066（人机协作探索）：把模吸引子视作"phantom cycles"，探索性、条件性，不证明非存在 — [arXiv:2603.11066](https://arxiv.org/html/2603.11066)
- Zenodo "The Δₖ Automaton"（2025-09）声称结合 Baker–Matveev 下界与指数上界排除全部非平凡环，并对截断以下做计算；未经审稿 — [Zenodo 17233993](https://zenodo.org/records/17233993)；另有 Zenodo 预印本声称 $m\le122$ 无环，同样未审稿 — [globalresearchspace 索引](https://globalresearchspace.com/space?star=W7240539581)
- 一般性：Conway (1972) 证明 Collatz 型自然推广算法不可判定；Kurtz–Simon (2007) 证明全称问题是 $\Pi^0_2$-完全 — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)

### Inferences
- 任何声称"结合 Baker 下界与指数上界"排除全部环的论证，若其所有步骤对 $d$ 齐次，则必然同时"排除"3x−1 的 5、17 环或 3x+5 的环——这是检验此类预印本的快速反例测试（与用户记忆"先用 −5/−17 环测试新判据"一致）。
- 用户记忆称 RH/ERH/abc 已于 2026 年 11–12 月有 Lean 验证的证明，且 Rozier 指出 abc 不直接适用于 Collatz 环；本次检索**未核实**这两点，也未发现任何将这些新定理用于 Collatz 环的文献。

### Gaps
- 未在 Mathlib/Lean 社区找到 Collatz 环不等式的形式化（本次检索预算内未专门搜索）。
- Tao (2019) "Almost all orbits attain almost bounded values" 本次未取原文；其方法针对轨道分布而非环，按 Hercher 的转述只涉及 $\liminf C^k(n)\le f(n)$ 对几乎所有 $n$ 成立 — [Hercher 引言](https://arxiv.org/abs/2201.00406v3)。是否对 $3x+d$ 同样成立未核实。

## 问题 5：是否存在"+1（$d=1$）进入不等式从而排除环"的已知定理，而不只是通过 $x_{\min}\ge X_0$？

### Takeaway
在本次检索范围内：**没有**一个排除一般非平凡环的无条件定理以 Archimedean/2-adic 不等式方式使用 $d=1$。$d$ 只以三种方式出现：符号（决定 $N/K$ 在 $\log_23$ 哪一侧）、尺度（$x_{\min}/|d|$）、整除（$(2^N-3^K)\mid dA(v)$）。只有整除层能区分 $d=1$，目前唯一走这条路的正式结果是 Steiner/Simons 型（$m=1,2$ 小情形，靠 Baker + 连分数 + 整数解枚举）和 Knight 2026（high cycles）。

### Cited Findings
- Kaneda 的环方程 $a=\dfrac{d\,A_k(n_1,\dots,n_{k-1})}{2^{n}-3^{k}}$ 与其逆命题（任何满足该式的整数都在某个 $(3x+d)$-环上）表明，$d$ 的唯一作用是整除条件中的乘子 — [Kaneda](https://arxiv.org/pdf/1010.6206)
- Steiner 1-cycle、Simons 2-cycle 的证明都是对"circuit 方程"做 Baker 型线性形式下界 + 连分数 — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)；[Simons, Math. Comp. 2005](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)
- Knight 2026：high cycles 不全为整数 — [researchr](https://researchr.org/publication/Knight26/bibtex)

### Inferences
- 1-cycle（circuit）方程推导：若奇数 $n=a2^k-d$ 连续 $k$ 个 o-step 后再 $\ell$ 个 e-step 回到自身，则 $a\,(2^{k+\ell}-3^k)=d\,(2^{\ell}-1)$（由 Hercher Lemma 8 的 $d$ 版本推出）。$d=1$ 时 Steiner 证明仅有平凡解；$d=-1$ 时 $\{5,7\}$ 就是一个 circuit（$k=2,\ell=1$：$a\cdot(8-9)=-1\cdot1$，$a=1$，$n=1\cdot4+1=5$）。所以 Steiner 定理**确实**以整除/大小比较的方式使用了 $d=1$——"$2^{k+\ell}-3^k$ 远大于 $2^\ell-1$"在 $d$ 较大时可被 $d$ 抵消。这是文献中"+1 真正进入"的最干净例子，但只适用于固定小 $m$。
- 因此用户想要的"联合不等式"若要真正区分 3x+1，必须至少含一个**非齐次于 $d$** 的分量（整除/高度层，如 $(2^N-3^K)\mid A(v)$ 的数论约束），否则必被 3x−1、3x+5、有理环反例同时满足。

### Gaps
- 未找到任何把 Steiner 型整除论证推广到任意 $m$ 而不依赖 $X_0$ 的文献。
