# 文献综述：$\{2,3\}$-单位小和的下界，以及 Collatz 循环排除中的多收敛分数／多窗口论证

检索日期 2026-12-22。本笔记是 [上一轮文献笔记](../变号过渡区间的丢番图条件/literature.md) 的续篇：那里已经整理过的 Steiner、Böhm–Sontacchi、Eliahou、Simons–de Weger 链方程、Hercher 的 $m\le91$、Pillai/Bennett/Scott–Styer、ESS 计数界、Bertók–Hajdu、Knight 与 Fernández–Ibáñez、2026-12 的 abc 形式化，这里不再重复，只在需要时引用。证据等级沿用：**【证】**同行评审或公认的证明；**【算】**计算结果；**【称】**已公开但未经独立核实；**【推】**本笔记的推论。原始 PDF 的文本抽取放在 `C:\Users\gengy\AppData\Local\Temp\claude\s\478572106675\scratchpad\txt2\`（`cwi1716.txt` 为 Evertse–Győry–Stewart–Tijdeman 综述，`gu.txt` 为 Gu v6，`bugeaud1609.txt`，`wald.txt`），连分数计算脚本为同目录上一级的 `scripts2\cf.py`。临时目录可能被系统清理。

记号：$\delta=\log_23$，$\Lambda(A,B)=A\ln2-B\ln3$。项目的首个幸存类为 $(a,b)=(114\,208\,327\,604,\ 72\,057\,431\,991)$，$D_u=2^a-3^b>0$；"$b$ 层"指平移 $a$ 的差分，"$b\pm1$ 层"指以 $P=2^a-3^{b\pm1}$ 为分母的原始差分，"幺模伙伴"指满足 $|Ab-Ba|=1$ 的窗口 $(A,B)$。

## 问题一：$|2^A-3^B|$ 的下界（Baker、Rhin、Laurent/BBM、Ellison、Tijdeman、连分数）在 $A\approx10^{11}$ 处的可用性

### Takeaway
在 $A\approx10^{11}$ 处，两项形式 $|2^A-3^B|$ 的**精确**最小值完全由 $\log_23$ 的连分数决定，已知且可算：首个幸存类的 $\Lambda_u\approx5.51\times10^{-12}\approx2^{-37.40}$，即 $D_u\approx2^{a-37.4}$。所有超越数论下界都远弱于此：Rhin 型约为 $2^{-489}$，Laurent/BBM12 型约为 $2^{-28\,000}$，Ellison 的 $2^xe^{-x/10}$ 约为 $2^{-1.6\times10^{10}}$，后者在这个尺度上毫无用处。两项界只能控制 $D_u$ 本身的大小；它们对"既小又看得见 $D_u$"的**多项**形式不提供任何信息。

### Cited Findings
- **Ellison（1971）。** 用 Baker 方法得到有效结果：对任意 $\delta>0$ 与正整数 $a,b,m,n$，当 $x$ 足够大（依赖 $\delta,a,b,m,n$）时，$|am^x-bn^y|\ge m^{(1-\delta)x}$。特例 $|2^x-3^y|>2^xe^{-x/10}$ 对 $x\ge12$、$x\ne13,14,16,19,27$ 以及一切 $y$ 成立【证】。所以任务描述中的"$x>27$"与原文一致（$27$ 是最后一个例外）。原始出处是 Séminaire de Théorie des Nombres de Bordeaux 1970–1971，Exp. No. 12。见 [Waldschmidt, "Perfect Powers: Pillai's works and their developments", arXiv:0908.4031, §2](https://arxiv.org/abs/0908.4031)。
- **Herschfeld（1935–36）。** 用初等方法证明：$x>5$ 或 $y>3$ 时 $|2^x-3^y|>10$；$x>8$ 或 $y>5$ 时 $|2^x-3^y|>100$【证】。见 [Waldschmidt arXiv:0908.4031 §1](https://arxiv.org/abs/0908.4031)。
- **Rhin（1987）。** 线性无关测度 $\nu(1,\log2,\log3)\le7.616$，因此 $\mu(\log3)\le8.616$。Zudilin 的综述进一步说，$\mathbb Q\log2+\mathbb Q\log3$ 中任何非零元的无理指数都 $<8.616$【证】。见 [Zudilin, "An essay on irrationality measures of π and other logarithms", arXiv:math/0404523](https://arxiv.org/abs/math/0404523)。注意，这个结论**不**直接给出 $\log3/\log2$ 本身的无理测度。Collatz 文献中实际使用的是 SdW 的 Lemma 12：$\Lambda>e^{-13.3(0.46057+\log K)}$（见上一轮笔记）。
- **Laurent 型二对数界，以 Bennett–Bugeaud–Mignotte 2012 的 Theorem 4 形式出现。** Gu（2026）把它写成 $\ln\Lambda\ge-25.2\ln3\cdot\max\{10,\ln(3K)+0.38\}^2$（两个高度取 $1$ 与 $\ln3$，并用了 $N/\ln3+K<3K$），借此得到 $K<10^{40}$ 的上界【证，Gu 转引】。同一篇文章还用 BBM12 的 Theorem 6（**3 进**二对数界）得到：若 $x_{i+1}<2^{247}$，则 $k_i\le\nu_3(x^{-2}-4^{\ell_i})\le36.1\cdot988(\ln3)^4\max\{\cdots\}^2<10^9$【证，Gu 转引】。来源：BBM12 = Bennett, Bugeaud, Mignotte, "Perfect powers with few binary digits and related Diophantine problems, II", *Math. Proc. Cambridge Philos. Soc.* 153(3) (2012) 525–540；见 [Gu v6, Lemma 2.1](https://zenodo.org/records/25225225)。
- **Stroeker–Tijdeman（1982）。** $c>13$ 时 $|3^x-2^y|=c$ 至多一解，用的是对数线性无关测度【证】。见 [Waldschmidt arXiv:0908.4031](https://arxiv.org/abs/0908.4031)。（上一轮已经列出，这里只为完整性保留。）
- **Tijdeman（1973）。** 对固定素数集，相邻 $S$-单位之间的间隔有有效下界，常数可以借助 Baker 的对数线性形式有效计算出来。标准表述为 $n_{i+1}-n_i\ge n_i/(\log n_i)^C$。1974 年的续篇证明，间隔也可以小到 $n_i/(\log n_i)^{C'}$ 这一量级【证；具体不等式据二手转述，原文未读】。见 [Tijdeman, "On integers with many small prime factors", Compositio Math. 26 (1973) 319–330](https://www.numdam.org/item/CM_1973__26_3_319_0/)；[Tijdeman, "On the maximal distance between integers composed of small primes", Compositio Math. 28 (1974)](https://www.numdam.org/item/CM_1974__28_2_159_0)。
- **$\log_23$ 的连分数与幸存类的位置**【算，mpmath 80 位精度，脚本 `scripts2\cf.py`】。
  - 部分商：$[1;1,1,2,2,3,1,5,2,23,2,2,1,1,55,1,4,3,1,1,15,1,9,2,5,7,1,1,4,8,1,11,1,20,2,1,10,1,4,1,\dots]$。
  - $10^{10}$–$10^{12}$ 范围内的收敛分数 $p/q$ 及 $\Lambda(p,q)$：$10\,439\,860\,591/6\,586\,818\,670$，$\Lambda\approx+1.012\times10^{-11}$（$2^{-36.52}$）；$103\,768\,467\,013/65\,470\,613\,321$，$\Lambda\approx-4.612\times10^{-12}$（$2^{-37.66}$）；$217\,976\,794\,617/137\,528\,045\,312$，$\Lambda\approx+8.99\times10^{-13}$（$2^{-40.02}$）。
  - 首个幸存类 $b=72\,057\,431\,991=65\,470\,613\,321+6\,586\,818\,670$，$a=114\,208\,327\,604=103\,768\,467\,013+10\,439\,860\,591$。所以 $(a,b)$ 是这两个相邻收敛分数的**中间分数**（mediant），它们之后的部分商是 2。
  - $a-b\delta\approx7.95\times10^{-12}$，$\Lambda_u\approx5.511\times10^{-12}\approx2^{-37.40}$，所以 $D_u/2^a\approx\Lambda_u$。
  - 两个幺模伙伴是这两个收敛分数：$a\cdot65\,470\,613\,321-b\cdot103\,768\,467\,013=+1$，$a\cdot6\,586\,818\,670-b\cdot10\,439\,860\,591=-1$。并且 $\Lambda_u$ 恰好等于两个伙伴的 $\Lambda$ 之和。
  - 在 $K=b$ 处，Laurent/BBM 型界给出 $\ln\Lambda\ge-19\,412$（$\log_2\ge-28\,005$）；Rhin/SdW 型界给出 $\ln\Lambda\ge-338.6$（$\log_2\ge-488.5$）；Ellison 给出 $\log_2(e^{-a/10})\approx-1.65\times10^{10}$。

### Inferences
- 【推】**强度排序**（以 $\log_2(|2^A-3^B|/2^A)$ 计）：连分数的精确值约 $-37$ 到 $-40$；Rhin 约 $-489$；Laurent/BBM 约 $-28\,000$；Ellison 约 $-1.6\times10^{10}$。在 $B\lesssim10^{12}$ 内，连分数的最佳逼近性质给出**严格**的最小值，超越数论只在已算连分数的范围之外才需要（例如 Gu 要处理 $K$ 一直到 $10^{40}$）。所以问题的瓶颈不在两项界，而在多项形式。
- 【推】幸存类是中间分数这一点很重要。两个伙伴的 $\Lambda$ 符号相反，于是 $2^{A_1}>3^{B_1}$、$2^{A_2}<3^{B_2}$，并有 $D_u=2^{A_2}(2^{A_1}-3^{B_1})+3^{B_1}(2^{A_2}-3^{B_2})$（直接展开即可验证）。这是一个精确的三项 $\{2,3\}$-恒等式：$D_u$ 被写成两个伙伴差 $P_1=2^{A_1}-3^{B_1}$、$P_2=2^{A_2}-3^{B_2}$ 的 $\{2,3\}$-单项式组合，两者大小分别约为 $2^{A_1-36.5}$ 与 $2^{A_2-37.7}$。所以，"能看见 $D_u$"的形式天然会经过伙伴层的大量。
- 【推】Gu 的 Lemma 2.1 还显示，**3 进**二对数界（BBM12 Thm 6）已经被用来限制 Collatz 块内 $3$ 的赋值，即 $k_i\le\nu_3(\cdots)<10^9$。项目中的 3 进超额 $e_1,e_2$（$v_3(X)=v_{P_1}+e_1$，$v_3(Y)=e_2$）是同一类量，可以直接套用同类工具，得到 $e_i\le C(\log\text{高度})^2$ 型的有效上界。

### Gaps
- Ellison、Rhin、Laurent 2008 和 BBM12 的原文都没有直接读到。Ellison 的不等式取自 Waldschmidt 的综述，BBM12 的两个定理取自 Gu 的引用形式。
- 没有找到 $\log3/\log2$ 本身的最新有效无理测度（Rhin 之后的改进）的可靠来源。
- 没有核实已计算出的 $\log_23$ 部分商的总数，以及是否存在公开的大规模 b-file。

## 问题二：多于两项的 $S$-单位和的下界（Evertse 1984 及其有效化）；对系数中等、指数约 $10^{11}$ 的形式能给出什么

### Takeaway
Evertse（1984）的主定理是子空间定理的推论。在**项数 $n$ 固定**、没有消失子和、$\gcd=1$ 的条件下，它给出一个乘积公式型下界：和的"$S$-自由部分"至少为 $H^{1-\epsilon}$。这个结论**不可有效计算**，例外集无法描述，常数依赖于 $n$。可以有效计算的只有两元情形（三项方程 $ax+by=cz$，Győry 的界只对系数呈 $\log A$ 依赖），以及若干"同底"的三、四项特殊形状（Bugeaud 2016，$k\le3$ 个非零数字）。像 $2^m+3^n+1$ 这样互素底的四项问题，作者本人称其有效化"probably rather difficult"。对项数约为 $10^{11}$ 的 Collatz 形式，这些结果全部失效。更根本的是，项数达到 $\log_2H$ 量级时，"小和"可以平凡地构造出来（二进制展开），所以任何"守恒律"都必须利用 Collatz 单项式集合的特殊结构。

### Cited Findings
- **Evertse 1984 的原始文献。** J.-H. Evertse, "On sums of S-units and linear recurrences", *Compositio Math.* 53 (1984) 225–244【证】。见 [Numdam](https://www.numdam.org/item/CM_1984__53_2_225_0)。
- **主定理的精确表述（取自综述，下称 EGST）。** 设 $\Delta>0$，$0\le\delta<1$。射影点 $x=(x_0:\dots:x_n)$ 称为 $(\Delta,\delta,S)$-可容许的，如果其坐标都是 $S$-整数，且 $\prod_{v\in S}\prod_{k=0}^n|x_k|_v\le\Delta\,\mathcal H(x)^\delta$。满足 $x_0+\dots+x_n=0$、且没有消失子和的可容许点只有有限个（Theorem 1，Evertse [20]）【证】。有理数情形是 Corollary 1.3：满足 $\sum x_i=0$、无消失子和、$\gcd(x_0,\dots,x_n)=1$ 且 $\prod_j\{x_j\}_S\le\Delta(\max_j|x_j|)^\delta$ 的整数组 $(x_0,\dots,x_n)$ 只有有限个，其中 $\{x\}_S=|x|\prod_{p\in T}|x|_p$ 是 $T$-自由部分【证】。见 [Evertse, Győry, Stewart, Tijdeman, "S-unit equations and their applications"（1988 年综述，CWI 存档）, §2 与 §5](https://ir.cwi.nl/pub/1716/1716D.pdf)。
- **有效性的明确划分（EGST 原话的转述）。** Theorems 1–3（一般 $S$-单位方程、二元方程的解数界、"至多两解"）不可有效计算，方法给不出解的大小上界。Theorems 4–5 基于 Baker 的对数线性形式，是有效的【证】。见 [EGST §0](https://ir.cwi.nl/pub/1716/1716D.pdf)。
- **有效的二元情形。** Győry 的 Corollary 4：若 $(a,b,c)$ 是 $S$-正规化三元组，则 $ax+by=cz$ 在 $S$-整数中的每个解都满足 $\max(|x|,|y|,|z|)<\exp(t^{Ct}P^{4/3}\log A)$，其中 $A=\max(a,b,c,3)$，$t=|T|$，$P=\max T$。证明用的是 $p$ 进 Baker 界：对每个 $p\in T$ 估计 $|z|_p$，再用乘积公式合起来【证】。见 [EGST §5, Corollary 4](https://ir.cwi.nl/pub/1716/1716D.pdf)。取 $T=\{2,3\}$ 时，右端是 $A$ 的多项式。
- **非退化条件不可去掉。** EGST 给出了 $T=\{2,3\}$ 下的六项例子：它对一切 $k,\ell$ 都有解，原因是存在消失子和、并且两两互素失效【证】。同一节还说明，van der Poorten–Schlickewei 的条件"$\gcd=1$ 且无消失子和"是充分必要的。见 [EGST §2, p.117](https://ir.cwi.nl/pub/1716/1716D.pdf)。
- **专门针对 $\{2,3\}$ 的应用。** Theorem 7（回答了 Newman 的猜想）：每个整数表示成 $2^\alpha3^\beta+2^\gamma+3^\delta$ 的方式至多有绝对常数 $C$ 种；具有两个以上两两不交表示的整数只有有限个。Theorem 6(c)：具有两个"互素且完全不交"的 $S$-表示的整数只有有限个。两者都来自 Corollary 1.3，**不可有效**【证】。见 [EGST §6](https://ir.cwi.nl/pub/1716/1716D.pdf)。
- **Bugeaud（arXiv:1609.07926，2016）：有效与无效的分界线。**
  - Theorem 1.1：对任意固定的非零数字个数 $k$，$[u_j^{(k)}]_S<(u_j^{(k)})^\epsilon$。作者明说其证明 "rests on the Schmidt Subspace Theorem"，无法估计速度。
  - 用对数线性形式能得到有效估计，但"(apparently) only for $k\le3$"。Theorem BES（$k=2$，Bugeaud–Evertse 与 Stewart）和 Theorem 1.2（$k=3$）给出 $[u]_S\le u^{1-c_4}$，常数可有效计算，但 $c_4$ 很小。
  - 作者指出，即使 $|S|$ 很小，"estimates for linear forms in three or more logarithms are needed"，因此完全解出 $2^a+2^b+1=3^x5^y$ 都不容易。
  - Problem 4.4（作者原话 "probably rather difficult"）：给出 $2^m+3^n+1$ 的最大素因子关于 $\max\{m,n\}$ 的有效下界【证／公开问题】。
  - 见 [Bugeaud, "On the digital representation of integers with bounded prime factors", arXiv:1609.07926](https://arxiv.org/abs/1609.07926)。
- **Bugeaud（arXiv:2604.27490，2026-04）。** 对与 $q_1\cdots q_t$ 互素的 $z$ 和 $d\ge2$，给出 $|z^d-q_1^{a_1}\cdots q_t^{a_t}|$ 及其最大素因子的有效下界，并且下界随 $z^d$ 趋于无穷【称，只读了摘要】。见 [arXiv:2604.27490](https://arxiv.org/abs/2604.27490)。这仍然属于"两项"范畴（一个完全幂对一个 $S$-单位）。

### Inferences
- 【推】**把 Evertse 定理改写成下界形式。** 取 $x_{n+1}=-\Sigma$，其中 $\Sigma=\sum_{i=0}^n\alpha_i2^{s_i}3^{r_i}$。若 $|\alpha_i|\le A$，则 $\prod_k\{x_k\}_S\le A^{n+1}\{\Sigma\}_S$。由 Corollary 1.3，除有限个例外（依赖 $n,\epsilon,A$）外，非退化且 $\gcd=1$ 的和满足
  $$|\Sigma|\ \ge\ \{\Sigma\}_S=\frac{|\Sigma|}{2^{v_2(\Sigma)}3^{v_3(\Sigma)}}\ \ge\ H^{1-\epsilon},\qquad H=\max_i|\alpha_i2^{s_i}3^{r_i}|.$$
  系数还可以随 $H$ 增长，只要 $(n+1)\log A/\log H<1-\delta$ 即可（把 $A^{n+1}$ 吸收进 $\Delta H^{\delta'}$）。这正是"小和必须退化"的原理：在项数固定时，一个和若比最大项小 $H^{\epsilon}$ 倍以上，它要么有消失子和，要么落在有限例外集里。
- 【推】**它对守恒律为什么没用。**
  1. Collatz 循环点 $x_s=c_s/D$ 中的 $c_s$ 有 $R\approx10^{11}$ 个单项式，$b$ 层或 $b\pm1$ 层的线性形式在乘以 $D$ 之后，项数也是这个量级，而 Evertse 的常数和例外集都依赖 $n$。
  2. 结论不可有效计算，例外集完全可能恰好包含指数约 $10^{11}$ 的那些解，所以没有任何数值内容。
  3. 一旦 $n\gtrsim\log_2H$，下界本身就是假的：任何 $|m|<2^{S}$ 都能写成至多 $S$ 个 $\pm2^j$ 之和，此时"小和"是平凡的。所以，对 $\sim S$ 项的形式，不存在任何**只依赖于"它是 $\{2,3\}$-单项式之和"**的下界。
- 【推】**守恒律能否成立，取决于单项式集合的结构。** Collatz 和 $c(u)=\sum_{j:u_j=1}3^{\#\{1\in u(j,|u|)\}}2^j$ 中的单项式沿一条**单调格路**排列：$2$ 的指数严格递增，$3$ 的指数单调不增，系数全为 $+1$。差分形式是两条格路的带号和。合适的问题是"两条（或几条）单调格路之差的下界"，而不是一般的 $S$-单位和。现有文献中唯一处理这种结构的，是 Collatz 自身的乘积恒等式路线（SdW/Hercher/Gu），它把一切归约为两项形式 $\Lambda$。
- 【推】**有效工具的可及范围。** 有效结果只覆盖两种情形：(a) 两项，或"两大项加若干小项"，例如 $|\alpha_1u_1+\alpha_2u_2+\text{小项}|$，先对两大项用 Baker（多对数，Matveev/Laurent 型），再把小项当误差；(b) 同底的、项按大小有很大间隔的"间隔型"和（Stewart 1980 的数字表示方法、Bugeaud 的 $k\le3$ 结果）。如果项目中"看得见 $D_u$"的形式能化成 (a)，例如主项为 $2^{A_2}P_1+3^{B_1}P_2$（见问题一中 $D_u$ 的伙伴分解），就有可能得到有效下界。一般的三项以上互素底问题仍然开放（Bugeaud Problem 4.4）。

### Gaps
- 没有读到 Evertse 1984 原文和 Evertse–Győry 的专著 *Unit Equations in Diophantine Number Theory*（Cambridge, 2015），所以没有引用书中关于多元情形有效结果的具体章节或定理。
- 没有找到任何针对"单调格路型 $\{2,3\}$-和"（即 Collatz 型 $c(u)$ 之差）下界的文献。
- Stewart 1980 年关于"两种进制下非零数字个数"的有效结果，只在 Bugeaud 的引文中间接看到，没有读原文，这里不引用具体界。

## 问题三：Collatz 循环文献中组合多个收敛分数／多个窗口的论证；有没有把"小差"与"大差"耦合，或用到相邻收敛分数的 $\gcd(2^a-3^b,2^A-3^B)=1$

### Takeaway
所有已发表或公开的论证都只在**阿基米德层面**组合多个收敛分数：通过整数行列式 $J=qN-pK$（或 $vN-uK$），把循环自身的小量 $\Lambda$ 与某个收敛分数的小量 $\lambda$ 耦合起来；$J$ 只能是 $0$ 或 $|J|\ge1$，$J\ne0$ 时 $\Lambda$ 不能太小。**最接近**"相邻层耦合"的是 Gu v6（2026-12，未经评审）的辅助多项式：它在高度相差很大的几个峰值处，同时比较同一分数 $U_i/b_i$ 的 3 进条件 $3^{k_i}\mid U_i$ 与 2 进条件 $2^{\ell_i+k_{i+1}}\mid U_i+b_i$，属于 Thue–Siegel 型"两点同时逼近"原理，结果是有效的。**没有找到**任何利用 $\gcd(2^a-3^b,2^A-3^B)=1$ 的 Collatz 论证。而且这个互素性是初等的，按中国剩余定理，它意味着 $b\pm1$ 层的同余信息与 $D_u$ 相互独立，耦合只能通过大小实现。

### Cited Findings
- **Gu v6 中的"两个辅助对"论证（Lemma 2.1）。** 记 $\epsilon=N-\delta K=\Lambda/\ln2$。对整数 $(u,v)$，$vN-uK=v\epsilon+K(v\delta-u)$ 是整数。先取 $(u,v)=(7354673373747273033,\,4640282259296926456)$，其中 $|v\delta-u|<4\times10^{-20}$：若 $K\le4\times10^{18}$，则该整数的绝对值 $<1$，只能为 $0$，于是 $v\mid K$ 且 $0<K<v$，矛盾。再取第二对（$v\approx3.46\times10^{40}$，$6\times10^{-42}<v\delta-u<7\times10^{-42}$）：整数为正，所以 $v\epsilon>0.93$，进而 $\min_ix_i<169v/(0.93\ln2)<2^{144}$【称，未经评审】。见 [Gu, "Nontrivial Collatz cycles have at least 170 local minima", Zenodo 25225225, v6, 2026-12-15](https://zenodo.org/records/25225225)。
- **Gu v6 中的"收敛分数行列式"论证（Proposition 3.1）。**
  - 取收敛分数 $p=325919355854421968365$，$q=205632218873398596256$，$\lambda=p\ln2-q\ln3\approx8.9007\times10^{-23}$，令 $J=qN-pK$，于是 $J\ln2=q\Lambda-K\lambda$。
  - 因为 $K\lambda<\ln2$，有 $J\ge0$。$J=0$ 时，由互素性得 $(N,K)=a(p,q)$，并且 $\Lambda=a\lambda\ge\lambda$；$J>0$ 时 $\Lambda>\ln2/q>\lambda$。
  - 再用模算术 $K\equiv77692117359936589403\,J\pmod q$ 排除 $J\in\{1,2\}$，最后只剩 $(N,K)=a(p,q)$，$a\in\{1,2\}$，$166+a\le m\le169$。
  - 这两种周期再用 Reichelt 等人公开的整数计算排除【称，未经评审；计算部分来自未评审的 GitHub 仓库】。来源同上。
- **Gu v6 的核心新工具：两素数处的同时逼近（§5–6）。**
  - 在局部极大 $Y_i$ 处，令 $U_i=Y_i+1$，$b_i=2^{\ell_i}-1$，则 $3^{k_i}\mid U_i$，$2^{\ell_i+k_{i+1}}\mid U_i+b_i$。作者的说法是：两个相邻的长上升对同一个分数 $U_i/b_i$ 施加了很强的整除条件。
  - 构造一个在 $(0,\dots,0)$ 和 $(-1,\dots,-1)$ 处具有指定消失阶的整系数多项式（$n=2$ 或 $3$ 元），用它比较几个极大处的这些条件；高度相差越大，效果越好（要求 $T_i/T_{i+1}\le r\le0.002386$）。
  - Proposition 5.1 给出不等式 $(1-\sigma)^{1/n}(\prod\rho_i)^{1/n}M_n\le1+\sum(\rho_i-1)+V+1/T_1+I_n$，其中 $M_n$ 由各极大处的 3 进指数 $A_i$ 与 2 进指数 $B_i$ 组合而成。证明用了 Siegel 引理、结式型零点估计（Lemma 5.2）和 Wronskian 型零点估计（Lemma 5.3）。
  - 结果是 Theorem 1.2：$k_j\le H\exp(0.319658j+0.19)$（$j\ge87$），对**任意轨道**成立，不依赖周期性。作为对比，单步只有 $h_{i+1}<\delta h_i$，对应速率 $\ln\delta\approx0.4606$【称，未经评审】。来源同上。
- **Gu 的计算输入。** 使用 Bařina 的 $2^{71}$ 验证界（经评审，见上一轮笔记）。Table 1（从 $2^B$ 以下的局部极小出发，连续 $r$ 次上升的总长度上界 $W$）以及最后两个周期的排除，都来自 2026 年的三个 GitHub 计算仓库：[Daley](https://github.com/Chris-Reichelt/collatz-m130-k23-records)、[Marshall](https://github.com/LeeMarshall1113/collatz-m-cycles)、[Reichelt](https://github.com/Chris-Reichelt/collatz-verified-extensions)【算，未经评审】。见 [Gu v6 §2、§4 与参考文献](https://zenodo.org/records/25225225)。
- **搜索结果为阴性。** 针对"adjacent convergents / two convergents / $2^a-3^b$ coprime"与 Collatz 循环排除的检索，没有找到使用相邻收敛分数之间 $\gcd$ 的论证。检索到的相关条目只用收敛分数构造"悖论序列"（[arXiv:2502.00948](https://arxiv.org/abs/2502.00948)），或讨论不同映射族的公共循环（[arXiv:2008.11103](https://arxiv.org/abs/2008.11103)）。
- **上一轮已收录、此处只作对照的模板。** Eliahou 把周期写成三个收敛分数分子的非负组合，信息只涉及比值 $S/R$；SdW 用二维逼近格；Hercher 用相邻 1–3 块的引理控制 $\sum T(n_i)$。它们都不涉及 $D$ 的因子结构（见 [上一轮笔记](../变号过渡区间的丢番图条件/literature.md) 问题一）。

### Inferences
- 【推】**初等互素引理（本笔记自证，未见文献）。** 设 $\Delta=|aB-Ab|$。若 $p^e$ 同时整除 $2^a-3^b$ 与 $2^A-3^B$，则 $2^{aB}\equiv3^{bB}\equiv2^{Ab}\pmod{p^e}$，所以 $p^e\mid2^\Delta-1$；同理 $p^e\mid3^\Delta-1$。因此
  $$\gcd(2^a-3^b,\,2^A-3^B)\ \big|\ \gcd(2^\Delta-1,\,3^\Delta-1).$$
  对幺模伙伴（$\Delta=1$），右端为 $\gcd(1,2)=1$。对 $b\pm1$ 层更直接：$(2^a-3^b)-(2^a-3^{b\pm1})=\pm2\cdot3^{\min(b,b\pm1)}$，而 $D_u$ 与 $6$ 互素，所以 $\gcd(D_u,2^a-3^{b\pm1})=1$。
- 【推】**由此得到的结构性结论。** 按中国剩余定理，"模 $P$（$b\pm1$ 层或伙伴层）的整数性"与"模 $D_u$ 的整数性"是相互独立的同余条件。只用这些层的整除关系，无论怎样组合，都推不出 $D_u\mid(\cdot)$。这与上一轮报告的结论一致：$b$ 层的局部条件拼出的是 $E\mid c$，拼不出 $D\mid c$。要把 $b$ 层的小差和 $b\pm1$ 层的大差耦合起来，媒介只能是**阿基米德大小**，或者 Gu 式的**跨层 2 进／3 进同时逼近**（对同一个有理数在两个不同素数处施加条件，再用辅助多项式把它们转化为高度不等式）。
- 【推】**Gu 的 $J=qN-pK$ 与项目的伙伴窗口是同一机制。** 在比例类 $(S,R)=k(a,b)$ 中，对伙伴 $(A,B)$ 有 $J=BS-AR=\pm k$，从而 $\pm k\ln2=B\Lambda_{\rm cyc}-R\,\Lambda(A,B)$。这只是 $\Lambda_{\rm cyc}=k\Lambda_u$ 的重述，不含新信息。所以，伙伴窗口在阿基米德层面的作用已被收敛分数论证用尽；新的信息只能来自伙伴窗口差分中的**整数结构**（2 进与 3 进赋值）。
- 【推】**Gu 的辅助多项式可能是最合适的移植对象。** 项目的变号方程 $2^mY+3^vX=\Delta$ 带有赋值数据 $v_2(Y)=L_2$、$v_3(X)=v_{P_1}+e_1$，形式上对应 Gu 的 $(B_i,A_i)$：同一对整数轨道在 2 进和 3 进处分别"贴近"某个值。Gu 的方法要求参与比较的几个点高度相差很大（比值 $\le0.0024$）。比例类循环的各个变号处高度相近，这可能是移植的主要障碍。不过 $b\pm1$ 层与 $b$ 层的差分大小相差约 $2^{35}$，或许正好提供 Gu 所需的"高度分离"。这只是一个猜想性的方向。

### Gaps
- Gu v6 只读了 §1–4 与 §5–6 的主要命题，没有逐行核实证明。v4（2026-12-14，标题为 "There are no Collatz m-cycles with m ≤ 169"）与 v6 之间的改动没有变更说明。
- 没有找到 Simons–de Weger 之后、用**多个线性形式**同时做格约化的 Collatz 工作。
- 没有找到任何发表的、把"$b$ 层差分小"与"$b\pm1$ 层差分大"放在同一不等式里的论证。

## 问题四：$\gcd(2^a-3^b,2^A-3^B)$ 与 $2^a-3^b$ 素因子的已知结果（Bugeaud–Corvaja–Zannier、Corvaja–Zannier、Stewart、Levin），以及它们是否相关

### Takeaway
Bugeaud–Corvaja–Zannier（2003）证明 $\gcd(a^n-1,b^n-1)\le e^{\epsilon n}$；Corvaja–Zannier 把它推广为：对乘法无关的 $S$-单位，$\gcd(u-1,v-1)<\max(|u|,|v|)^\epsilon$。两者都依赖子空间定理，**不可有效**。对本问题，它们是多余的：由问题三的初等引理，$\gcd(2^a-3^b,2^A-3^B)$ 整除 $\gcd(2^\Delta-1,3^\Delta-1)$，对幺模伙伴和 $b\pm1$ 层恰好等于 1；BCZ 只在 $\Delta$ 很大时，才给这个右端一个非平凡上界。关于 $2^a-3^b$ 的素因子，有效结果只有 Baker 型的"最大素因子 $\to\infty$"，它对 $a\approx10^{11}$ 时 $D_u$ 的因子结构毫无约束；$D_u$ 有约 $1.14\times10^{11}$ 位，实际上无法分解。

### Cited Findings
- **Bugeaud–Corvaja–Zannier。** Y. Bugeaud, P. Corvaja, U. Zannier, "An upper bound for the G.C.D. of $a^n-1$ and $b^n-1$", *Math. Z.* 243 (2003) 79–84：对乘法无关的整数 $a,b\ge2$ 和任意 $\epsilon>0$，$n$ 充分大时 $\gcd(a^n-1,b^n-1)\le\exp(\epsilon n)$【证】。见 [DOI 10.1007/s00209-002-0449-z](https://doi.org/10.1007/s00209-002-0449-z)；2026 年的跟进论文称它为整数情形中基本的一般定量结果，见 [arXiv:2606.07959](https://arxiv.org/abs/2606.07959)。
- **Corvaja–Zannier 的 $S$-单位推广。** 对乘法无关的 $S$-单位 $u,v\in\mathbb Z$，除有限个例外外 $\gcd(u-1,v-1)<\max(|u|,|v|)^\epsilon$。后来他们又推广到 $\overline{\mathbb Q}^*$ 的有限生成子群；Levin 给出了多变量多项式版本【证，据二手转述】。见 [arXiv:2606.07959](https://arxiv.org/abs/2606.07959)；[Corvaja, RIMS Kôkyûroku 1710 讲稿](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1710-01.pdf)。Levin 2019 和 Silverman 的 Vojta 联系已列在上一轮笔记中。
- **有效的素因子结果。** 两元 $S$-单位方程 $ax+by=cz$ 的解有有效上界（Győry，见问题二）。由此可以有效地推出：对任意固定的素数集 $T'\supset\{2,3\}$，$2^n-3^m$ 只有有限个能是 $T'$-单位，也就是 $P(2^n-3^m)\to\infty$ 是有效的【证（推论关系）】。见 [EGST §5 Corollary 4](https://ir.cwi.nl/pub/1716/1716D.pdf)。Bugeaud 的 Theorem BES 用 Stewart 的二元递推最大素因子下界，给出 $P[u^{(2)}_j]>(\log u)^{1/2}\exp(\log\log u/(105\log\log\log u))$ 这一量级【证】。见 [arXiv:1609.07926](https://arxiv.org/abs/1609.07926)。
- **三项的素因子问题仍开放。** Bugeaud 的 Problem 4.4（$2^m+3^n+1$ 的最大素因子的有效下界）至今没有解决【公开问题】。见 [arXiv:1609.07926](https://arxiv.org/abs/1609.07926)。

### Inferences
- 【推】**BCZ 与项目对象的精确关系。** $\gcd(2^a-3^b,2^A-3^B)\mid\gcd(2^\Delta-1,3^\Delta-1)$ 的右端正是 BCZ 研究的对象（$a=2$，$b=3$，$n=\Delta$）。所以 BCZ 推出：对非幺模的窗口对，$\gcd(2^a-3^b,2^A-3^B)\le e^{\epsilon|aB-Ab|}$（$\Delta$ 充分大时，不可有效）。在项目中，窗口对 $(a,b)$ 与 $(a,b\pm1)$ 的 $\Delta=a$，但它们的 $\gcd$ 由差 $2\cdot3^{b}$ 直接判定为 1，用不上 BCZ。
- 【推】**gcd 理论对 $D\mid c(w)$ 本身的作用**仍如上一轮笔记所说：$c(w)$ 有 $2m$ 个 $\{2,3\}$-单项式，属于 Levin 的多变量 gcd 情形，只对固定 $m$ 给出有限性，而且不可有效。
- 【推】$D_u$ 的素因子分布对证明不可用：没有任何有效定理能说明 $D_u$ 在 $a\approx10^{11}$ 处有什么具体的素因子，也无法计算。所以，任何"读出 $x_s\bmod D_u$"的论证，只能把 $D_u$ 当作一个整体整除条件来用，不能逐个素因子去用。

### Gaps
- 没有找到 Stewart 专门研究 $P(2^n-3^m)$（不同指数）的定理原文。检索只找到 $P(a^n-b^n)$（相同指数）的 Stewart 结果，以及二元递推序列的一般结果。
- Corvaja–Zannier 推广的原始出处（期刊与年份）只见于二手转述。

## 问题五：2025–2026 年关于 Collatz 循环（滑动窗口、平衡字、多收敛分数）的新预印本，以及 abc、RH、ERH 的状态核查（只报告上一轮笔记之后的新信息）

### Takeaway
上一轮笔记之后有三项实质更新。(1) Gu 的预印本已更新到 v6（2026-12-15），改名为 "Nontrivial Collatz cycles have at least 170 local minima"，并新增一条对任意轨道成立的上升长度增长定理。它未经评审，依赖未评审的 GitHub 计算。(2) RH 的 Lean 证明（Alpöge 借助 Claude 完成）于 2026-11-20 公开，11-21 获 Lean FRO 与 Mathlib Initiative 联合认证"陈述与证明均正确"。据报道，它覆盖 RH 及其对 Dirichlet $L$-函数的推广，**不**覆盖 Dedekind zeta（即通常所说的 ERH）。(3) abc 的两份形式化仍在等待"陈述忠实性"的确认，状态与上一轮相同。没有找到研究滑动窗口变号或 $b\pm1$ 层耦合的新工作。

### Cited Findings
- **Gu v6。** Zenodo 记录 25225225，2026-12-15，作者 Qiyuan (Alex) Gu（University of Chicago），CC BY 4.0，标为预印本，没有评审信息。v4 的记录（25217438，2026-12-14）页面提示有更新版本，"latest" 链接指向 v6。v6 的主要内容如下【称，未经评审】：
  - Theorem 1.1：除 $(1,2)$ 外，每个循环在最小周期内至少有 170 个局部极小。
  - Theorem 1.2：对任意正奇数起点与 $H\ge\max\{9\,283\,000,\log_2(x_0+1)\}$，有 $k_j\le H\exp F(j)$。
  - 对假想的 $m\le169$ 循环，有 $4\times10^{18}<K<10^{40}$，$\min x_i<2^{144}$；所有小于 $2^{86}$ 的局部极小都落在三个相邻极小之内。
  - 见 [Zenodo 25225225](https://zenodo.org/records/25225225)；[Zenodo 25217438（v4）](https://zenodo.org/records/25217438)。
- **2026 年 GitHub 上的 Collatz 计算仓库**（Daley、Marshall、Reichelt）。它们给出"从小极小出发的若干连续上升"的长度上界，以及 137 个局部极小情形的整数排除，被 Gu 当作计算输入【算，未经评审】。见 [Gu v6 参考文献 Dal26/Mar26/Rei26](https://zenodo.org/records/25225225)。
- **RH 的 Lean 证明。**
  - 2026-11-20，Levent Alpöge 公开一份四页说明和一个 Lean 存档，据报道共 175,187 个文件、17,374,215 行。
  - 11-21，Lean FRO 与 Mathlib Initiative 联合声明 "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct"。
  - 据报道，两个独立的比对工具（comparator、con-leche）确认定理陈述与 Mathlib 中经过审定的定义完全一致；Sutherland 的公开记录显示全部模块编译无误。
  - 范围：RH 及其对 Dirichlet $L$-函数的推广，不含 Dedekind zeta、Hecke $L$-函数或一般自守 $L$-函数。尚未经过人类期刊评审【称，机器核查已通过，二手报道】。
  - 见 [The Next Web 报道](https://thenextweb.com/news/lean-mathlib-certify-riemann-hypothesis-proof-alpoge-claude)；相关 arXiv 文章 [arXiv:2612.09198](https://arxiv.org/abs/2612.09198)、[arXiv:2612.00887](https://arxiv.org/abs/2612.00887)（只见到标题，未读）。
- **abc 的现状。** Wikipedia 当前版本仍写着 "Both formalizations as of December 2026 await validation that they capture the problem's statement"；OpenAI 证明中阈值的显式化依赖一份关于 Vojta 猜想的配套预印本。条目没有报告新的人类评审结论或错误【称】。见 [Wikipedia: abc conjecture](https://en.wikipedia.org/wiki/Abc_conjecture)。
- **其他 2026 年预印本**（均未评审，只看了检索摘要）：
  - [arXiv:2603.11066](https://arxiv.org/abs/2603.11066)（"Exploring Collatz Dynamics with Human-LLM Collaboration"）把某些峰值与 $\log_23$ 偶数下标收敛分数的分子联系起来，提出 "Carry Independence Conjecture"；其中对 Sturm 平衡字的维数估计是启发式的【称】。
  - J. Park 的"机器验证的条件理论"称循环比值必须是 $\log_23$ 的近收敛分数（误差约 $2^{-71}$），是条件结果【称】。见 [ResearchGate](https://www.researchgate.net/publication/405718077_A_Machine-Verified_Conditional_Theory_of_the_Collatz_Conjecture)。
  - [msharpe248/collatz](https://github.com/msharpe248/collatz) 仓库称在 Lean 中证明了"无条件的 Sturm 情形"，但把 Lagrange 定理与三距离定理作为假设【称】。
  - rstation.ai 上有关于临界 Sturm 行程的近似界的条目【称】。见 [rstation.ai paper 85](https://rstation.ai/problems/collatz/papers/85)。

### Inferences
- 【推】**用户记忆需要修正。** 已认证的是 RH 及 Dirichlet $L$-函数的推广（通常称 GRH）。按现有报道，Dedekind zeta 的 ERH **不在**范围内。具体命名应以 Alpöge 的原始说明为准。
- 【推】RH 和 Dirichlet-GRH 对 Collatz 循环问题没有已知的直接作用。它们控制的是素数在算术级数中的分布，比如有效 Chebotarev 和最小原根，而循环问题的障碍在 $\{2,3\}$-单项式的阿基米德与 2 进、3 进结构里。我没有找到任何把 RH 或 GRH 用于 Collatz 循环的工作。
- 【推】Gu v6 是本轮唯一与"多窗口耦合"直接相关的新工作，它的推进完全来自**跨峰值的 2 进与 3 进同时逼近**，而不是更强的超越数论下界。这支持了以下判断：如果守恒律能够证明，工具更可能是 Thue–Siegel–Bombieri 型的辅助多项式或间隙原理，而不是 Evertse 型的 $S$-单位和定理。

### Gaps
- 没有读到 Alpöge 的 RH 说明原文，也没有读到 arXiv:2612.09198 和 2612.00887 的正文；RH 的范围（是否含 Dedekind zeta）只来自二手报道。
- 没有找到 2025–2026 年研究滑动窗口 $N_i$、窗口变号或 $b\pm1$ 层耦合的 Collatz 预印本。
- Gu v4 到 v6 之间是否修正过错误，没有找到说明。
