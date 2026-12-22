# 文献综述：排除 Collatz 循环的丢番图方法与"局部到整体"的拼接工具

检索日期 2026-12-22。证据等级：**【证】**同行评审或公认的证明；**【算】**计算结果；**【称】**已公开但未经独立核实的声明；**【推】**本笔记的推论。原始 PDF 的全文抽取（Hercher 2023、Simons–de Weger 2010 v1.44、Lagarias 注释书目 I/II、Hercher 勘误）保存在临时目录 `C:\Users\gengy\AppData\Local\Temp\claude\s\478572106675\scratchpad\txt\`，可能被系统清理。

本项目的记号：用 $S$ 表示总步数，$R$ 表示奇步数，$D=2^S-3^R$。文献多用 $K$（奇数个数）、$L$（偶数个数），对应关系为 $K=R$，$K+L=S$。$\delta=\log_23$。所谓 $m$-循环，是指奇偶字恰有 $m$ 个极大的 1 游程，也就是循环中有 $m$ 个局部极小。

## 问题一：循环排除结果的丢番图核心（局部还是整体，用什么工具）

### Takeaway
所有已证明的循环排除结果共用同一个框架。第一步是一个**逐块的局部方程**：Steiner/Davison 的 circuit 方程，或 Simons–de Weger 的"链方程"。第二步把这些局部方程沿循环连乘，**整体**地化成一个极小的线性形式 $\Lambda=S\log2-R\log3$。第三步用 $\log_23$ 的连分数、格约化给出下界，用 Baker/Rhin 型超越数论给出上界，两者夹逼。局部方程本身从未单独导出矛盾。整体矛盾总是来自阿基米德大小，经乘积公式累积而成；整除信息本身最后总是退化为 $D\mid c$。截至 2026-12，同行评审的最好结果仍是 $m\le91$（Hercher 2023，2026-06 有勘误，结论不变）。$m\le169$（Gu，Zenodo，2026-12）只是未经评审的声明。

### Cited Findings

**Steiner（1977 年会议，1978 年出版）：1-循环。**
- Davison 指出，"circuit"（一段奇数接一段偶数）构成循环，当且仅当指数丢番图方程 $(2^{k+l}-3^k)h=2^l-1$ 有正整数解，其中 $h=(n+1)/2^k$，$n$ 为循环中最小的奇数。Steiner 证明唯一正解是 $(k,l,h)=(1,1,1)$，用的是 Baker 的对数线性形式【证】。见 [Lagarias, Annotated Bibliography I, 条目 48、158](https://arxiv.org/abs/math/0309224)。
- Simons–de Weger 把 Steiner 的论证拆成四步：比值 $(k+l)/k$ 的不等式；$k$ 的数值下界，由此 $(k+l)/k$ 必为 $\delta$ 的收敛分数；用 Baker 二对数定理给出 $k$ 的上界；$\delta$ 部分商的有效下界。他们还指出，关键（隐含）不等式是 $0<(k+l)\log2-k\log3<1/x_{\min}$。在 1-循环中，单个块就是整个循环，所以**局部等于整体**【证】。见 [Simons–de Weger v1.44 (2010) §1.4](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)。
- Rozier（1990）引用 Waldschmidt 的有效无理测度 $|\log3/\log2-p/q|>q^{-15}$，简化了 Steiner 的证明。Rozier（1991）又用同一界证明：对任意 $k$，同奇偶分块数 $\le k$ 的循环只有有限个【证】。见 [Lagarias Bib. I, 条目 151–152](https://arxiv.org/abs/math/0309224)。

**Böhm–Sontacchi（1978）：有理循环的闭式。**
- 周期为 $n$、含 $m$ 个奇步的循环中，有理点必有形式 $x=\sum_{k=0}^{m-1}3^{m-k-1}2^{v_k}/(2^n-3^m)$，其中 $0\le v_0<\dots<v_m=n$。由此任何整数循环元素都满足 $|x|<3^n$。线性性还给出：每个周期为 $k$ 的符号序列至多对应一个有理循环，原则上可以有效枚举【证】。见 [Lagarias Bib. I, 条目 26](https://arxiv.org/abs/math/0309224)。这就是项目中的 $x=c(w)/D$。

**Eliahou（1993）、Crandall（1978）、Halbeisen–Hungerbühler（1997）：循环长度下界（整体论证）。**
- Eliahou 证明，非平凡循环的周期必为 $p=301994A+17087915B+85137581C$，其中 $A,B,C\ge0$，$B\ge1$，$A$、$C$ 中至少一个为 0。因此 $p\ge17{,}087{,}915$。方法是 $\log_23$ 的连分数，加上 $n<2^{40}$ 的计算验证【证+算】。见 [Lagarias Bib. I, 条目 53](https://arxiv.org/abs/math/0309224)。
- Eliahou 的核心恒等式在 Hercher 2023 的定理 16 中重新给出。由循环性有 $\prod_{n\in\Omega}n=\prod C(n)$，得到 $2^{K+L}=\prod_{n\text{ odd}}(3+1/n)$；再用算术-几何平均不等式，得 $\delta<\frac{K+L}{K}<\delta+\frac{\mu}{3\log2}$，其中 $\mu=\frac1K\sum1/n$【证】。见 [Hercher, JIS 2023, Thm 16](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)。这是纯整体的乘积公式，不涉及任何局部整除。
- Crandall 引理：若 $p_n/q_n$ 是 $\delta$ 的收敛分数且 $n\ge4$，则 $K>\min\{q_n,\,2x_{\min}/(q_n+q_{n+1})\}$【证】。见 [SdW v1.44, Lemma 1](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)。
- Halbeisen–Hungerbühler（Acta Arith. 78 (1997) 227–239）用循环最小元给出有理循环长度的"最优"界，改进了 Eliahou 的估计。若验证到约 $2.1\times10^{14}$，长度下界跳到 102,225,496【证】。见 [EuDML 记录](https://eudml.org/doc/206944)；[Lagarias Bib. I, 条目 80](https://arxiv.org/abs/math/0309224)。Cox–Ghosh–Sultanow 把这些方法推广到 $3n+c$ 循环【称，只看了摘要】。见 [arXiv:2101.04067](https://arxiv.org/abs/2101.04067)。

**Simons（2005, Math. Comp. 74, 1565–1572）：2-循环。**
- 利用 $k_0,k_1$ 的平均值，Simons 把 $1/x_0+1/x_1$ 有效地上界为 $ce^{-d(K+L)}$，然后用 Laurent–Mignotte–Nesterenko 的二对数线性形式界给出 $K$ 的上界。但 $m>2$ 时 $d$ 变为负数，这一路线失效【证】。见 [SdW v1.44 §1.4](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)。
- Simons 2007（JNT 123）另给了一个归纳证明。该方法适用于固定 $q$（$\gcd(6,q)=1$）的 $3x\pm q$ 问题，能得到 2-循环的有限列表，但推广不到 $m\ge3$【证】。见 [Lagarias Bib. II, 条目 95](https://arxiv.org/abs/math/0608208)。

**Simons–de Weger（Acta Arith. 117 (2005) 51–70；v1.44 修订版 2010）：$m$-循环。这是与本项目最接近的"局部方程拼成整体"模板。**
- **局部链方程。** 设 $x_i=2^{k_i}a_i-1$ 为局部极小，上升 $k_i$ 步到达极大 $y_i=3^{k_i}a_i-1$，再下降 $\ell_i$ 步，满足 $y_i=2^{\ell_i}x_{i+1}$。合起来得到
  $$3^{k_i}a_i-1=2^{k_{i+1}+\ell_i}a_{i+1}-2^{\ell_i}\quad(i=0,\dots,m-1,\ \text{下标模 }m).$$
  这正是"$2^{\alpha}X-3^{\beta}Y=Z$"型的局部方程【证】。见 [SdW v1.44 §2.1](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)。
- **拼接成矩阵方程。** 把 $m$ 条链方程写成 $M\mathbf a=(2^{\ell_i}-1)_i$。$M$ 的对角线为 $-3^{k_i}$，循环上对角线为 $2^{k_{i+1}+\ell_i}$，且 $\det M=(-1)^{m-1}\Delta$，其中 $\Delta=2^{K+L}-3^K=D$。用 Böhm–Sontacchi 的论证求逆，得 $\Delta M^{-1}=(m_{ij})$，其中 $m_{ij}=2^{\alpha_{ij}+\beta_{ij}}3^{K-k_i-\alpha_{ij}}>0$。所以 $m$-循环与 $(k_i,\ell_i,a_i)$ 的正整数解一一对应；给定 $(k_i,\ell_i)$，恰有一个有理解，但大多不是整数。论文脚注明说：**公分母为 $q$ 的有理解对应 $3n+q$ 问题的解**【证】。见 [SdW v1.44 §2.2](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)。
- **整体上界（乘积公式）。** 把链方程改写为 $\frac{2^{k_{i+1}+\ell_i}}{3^{k_i}}\frac{a_{i+1}}{a_i}=1+\frac{2^{\ell_i}-1}{3^{k_i}a_i}$，沿循环相乘，得 $2^{K+L}/3^K=\prod_i\bigl(1+\frac{2^{\ell_i}-1}{3^{k_i}a_i}\bigr)$，于是 $0<\Lambda=(K+L)\log2-K\log3<\sum_i1/x_i\le m/X_0$（Lemma 4，Cor. 5）【证】。
- **局部增长约束（chaining）。** 由 $x_{i+1}<b^{\delta}x_i^{\delta}$（Lemma 6，$b\approx0.646$）沿循环链接，再与 $\prod x_i\ge(1+X_0^{-1})^{-m}2^K$ 比较，得到 $0<\Lambda<mc_m2^{-\frac{\delta-1}{\delta^m-1}K}$（Lemma 7）。这是把局部增长不等式**整体化**的关键一步【证】。
- **超越数论下界。** 对 $x\log2+y\log3$ 这一特例，Rhin 的结果优于 Laurent–Mignotte–Nesterenko 和 Matveev，给出 $\Lambda>e^{-13.3(0.46057+\log K)}$（Lemma 12）。与 Lemma 7 比较，得到 $K$、$L$、$x_{\min}$ 关于 $m$ 的指数型上界，例如 $91\le m\le515{,}619$ 时 $K<1.4784\,m\delta^m$【证】。
- **下界与小解消去。** 推广的 Crandall 引理（Lemma 10：若 $q_n+q_{n+1}\le(\log2)X_0/m$，则 $K>q_n$），加上二维"逼近格"（用欧几里得/连分数算法求约化基，再枚举范数 $\le K_2(m)$ 的格点），在 v1.44 中排除了 $m\le75$；$m=76,77$ 只剩少数几组 $(K,L)$【证+算】。已发表的 2005 版结论是 $m\le68$。见 [SdW v1.44, Thm 3、§7](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)；[Acta Arith. 页面](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/117/1/82263/theoretical-and-computational-bounds-for-m-cycles-of-the-3n-1-problem)；[Lagarias Bib. II, 条目 101](https://arxiv.org/abs/math/0608208)。
- "每个 $m$ 只有有限个 $m$-循环"最早由 Brox（Acta Arith. 92 (2000)）得到：$d(C)<2\log|C|$ 的循环只有有限个（$d$ 为下降数），证明用 Baker–Feldman 界，原则上有效。Luca（2005）证明任何循环至少有 $C_1\log n$ 个"上升"；Mimuro（2001）处理符号序列 $1^i(10^j)^k$ 的情形。三者都用对数线性形式【证】。见 [Lagarias Bib. II, 条目 18、68、74](https://arxiv.org/abs/math/0608208)。
- Simons 2008（Acta Arith. 131）把 Simons–de Weger 的证明推广到 $3x+q$、$px+1$ 等广义序列，并指出这些问题在小 $m$ 上可以有 $m$-循环【证】。见 [Lagarias Bib. II, 条目 96](https://arxiv.org/abs/math/0608208)。

**Hercher（JIS 26 (2023) Art. 23.3.5；arXiv:2201.00406）：$m\le91$。**
- 记 $T(n_i)=\sum_{t<k_i}1/C^t(n_i)$，即第 $i$ 块中奇数的倒数和，则有 $\delta<\frac{K+L}K<\delta+\frac{1}{3K\log2}\sum_{i=1}^mT(n_i)$（Thm 16）。改进完全来自对 $\sum T(n_i)$ 的更好上界。具体做法是：用**相邻 1–3 块的局部引理**（例如 Lemma 11：$T(n_i)<\frac{35}{18X_0}$，或 $T(n_i)+T(n_{i+1})<2\cdot\frac{35}{18X_0}$）控制平均值，再配合增长引理 $k_{i+j}\le\delta^j\log(n_i+1)/\log2$。然后迭代 Lemma 22（区间内最小分母分数的连分数刻画）：$K$ 的下界从 $5.2\times10^{15}$ 逐轮升到 $7.94\times10^{21}$，超过 SdW 的上界 $K<1.4784\,m\delta^m<2.2\times10^{20}$，于是 $m\le91$ 不可能。全过程不用 Baker，只用连分数，以及 SdW 上界中已含的 Rhin 界【证】。见 [Hercher JIS PDF, Thm 16/21/23, Lemma 11/20/22](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)；[arXiv:2201.00406](https://arxiv.org/abs/2201.00406)。
- 文中使用的验证界是 $X_0=695\cdot2^{60}$（Barina）。对一切 $m$ 有 $K>7.2\times10^{10}$（Hercher–Puchert）。Cor. 29：若 $X_0\ge1536\cdot2^{60}=3\cdot2^{69}$，则每个非平凡循环有 $K>1.375\times10^{11}$【证+算】。来源同上。
- **勘误。** 期刊页列出一份勘误，日期为 2026-06-14（[JIS 期刊页](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)）。全文已读：Thm 21 证明中第 14 页底部的不等式 $T(n_{m-m_2+1+\ell})<\frac3{(2^v-1)^\delta}$ 推导有误；改用凸函数 $S(x)=\sum3/(2^{x_i}-1)$ 在多面体顶点处取最大值的论证，重新得到同一个估计。约束条件是 $x_i\ge1$、$x_{i+1}\le\delta x_i$、$\sum x_i\ge\frac{m_2}mK$。勘误中**没有**说主结论 $m\le91$ 改变。致谢 Xinjun Wang 指出错误【证】。见 [Hercher 勘误 PDF](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)。

**广义 $3x+d$（Belaga–Mignotte）与 $3x+k$（Lagarias）。**
- Belaga–Mignotte（Exp. Math. 7 (1999)）：存在有效可算的绝对常数 $c$，使 $3x+d$ 映射至多有 $dk^c$ 个含 $\le k$ 个奇数的周期轨道，证明用 Baker–Wüstholz【证】。Belaga（Acta Arith. 106 (2003)）进一步给出：最小元 $\le d/(2^{l/k}-3)$，$\log_23<\text{length}/\text{oddlength}\le\log_2(d+3)$，奇长为 $k$ 的循环数 $\le dk^{c_0}$（可取 $c_0=32$），最大元 $<dk^{c_0}(3/2)^k$【证】。见 [Lagarias Bib. I, 条目 18](https://arxiv.org/abs/math/0309224)；[Bib. II, 条目 10–14](https://arxiv.org/abs/math/0608208)。Belaga–Mignotte 还整理了 $D=2^l-3^k$（$l\le114$）的已知因子表，并说明这类 $D$ 给出循环很多的 $3x+D$ 问题【算】（同上，条目 14）。
- Lagarias（Acta Arith. 56 (1990)）：$T_k$ 中与 $k$ 互素的整数循环恰好对应 $3x+1$ 的有理循环 $x/k$。他猜想每个 $T_k$ 都有这样的循环；证明了无穷多个 $k$ 有至少 $k^{1-\epsilon}$ 个周期 $\le\log k$ 的循环，无穷多个 $k$ 没有周期 $<k^{1/3}$ 的循环；并给出 $C(k,1.01k)\le5k(\log k)^5$【证】。见 [Lagarias Bib. I, 条目 108](https://arxiv.org/abs/math/0309224)。

**2025–2026 的新进展。**
- Barina 把验证上限推到 $2^{71}$（J. Supercomput. 81:810，2025-05-02 发表，经同行评审）【算】。见 [Springer](https://link.springer.com/article/10.1007/s11227-025-07337-0)。由于 $2^{71}=2048\cdot2^{60}\ge1536\cdot2^{60}$，Hercher Cor. 29 的前提成立，可推出 $K>1.375\times10^{11}$【推】。
- 第三方 GitHub README 称：在 $N=2075\cdot2^{60}$ 下，非平凡循环至少有 72,057,431,991 个奇步，下一次跳跃到 137,528,045,312 需要 $N\gtrsim2^{71.88}$【称】。见 [seanbreeden/collatz-cycle-bounds](https://github.com/seanbreeden/collatz-cycle-bounds/blob/master/README.md)。**这与 Hercher Cor. 29 矛盾**：后者在 $3\cdot2^{69}$ 下就给出 $>1.375\times10^{11}$。可能的原因是 README 只用 Eliahou 型的收敛分数方法，没有用 Hercher 的 $T(n_i)$ 改进。注意，72,057,431,991 正是项目"首个幸存类"中的 $b$。
- Angeltveit（arXiv:2602.10466，2026-02）提出新的验证算法，称用与 Barina 相当的资源可验证到 $2^{77}$【称】。见 [arXiv:2602.10466](https://arxiv.org/html/2602.10466v1)。
- Alex Gu（University of Chicago），"There are no Collatz m-cycles with m ≤ 169"，Zenodo 预印本 v4，2026-12-14 发表，页面提示已有更新版本。方法是一个"辅助多项式论证"：把相隔很远的高度上的峰值放在一起处理，限制局部极小沿循环的增长速度；再结合对数线性形式与已发表的验证计算，把 $m\le169$ 缩到两对步数，最后用已有的整数计算排除。页面没有说明经过同行评审【称，未核实】。见 [Zenodo 25217438](https://zenodo.org/records/25217438)。
- ResearchGate 上有一份标题为 "Non-existence of Collatz m-cycles for m ≤ 95" 的预印本，我只见到标题，第二次检索没有找到正文、作者或日期【称，无法核实】。见 [ResearchGate](https://www.researchgate.net/publication/408180567_NON-EXISTENCE_OF_COLLATZ_m-CYCLES_FOR_m_95)。

### Inferences
- 【推】项目中的偏离块转移公式 $2^md_{s_2}-3^vd_e=c(\beta')-c(\beta)$ 与 SdW 链方程 $2^{k_{i+1}+\ell_i}a_{i+1}-3^{k_i}a_i=2^{\ell_i}-1$ 同型：已知右端、两个 $\{2,3\}$-幂系数、两个未知整数。SdW 的经验是，把 $m$ 条这样的方程沿循环拼起来，行列式恰为 $\pm D$。所以"局部线性方程组 + 整数性"**整体上恰好等价于 $D\mid c$**，不多出任何信息。任何把变号处局部方程拼成循环的尝试，只要只用等式和整除，最后都会回到 $D\mid c$。新信息只能来自不等式，即大小约束。
- 【推】在 SdW 和 Hercher 中，局部不等式变成整体矛盾，靠的是两个机制。(i) 乘积/对数恒等式 $\Lambda=\sum_i\log(1+\cdot)$，它把每块的"小量"加成一个可与 Baker/Rhin 下界比较的数。(ii) 局部增长约束的链式传播（$x_{i+1}<b^\delta x_i^\delta$；$k_{i+j}\le\delta^j\cdot$），配合凸优化/多面体顶点论证（Hercher 勘误），把"每块都不能太小"变成"总和必须大"。项目的 $F$ 三项和 $F(s)+t_uF(s+a)+t_u^2F(s+2a)=0$ 与 $d_{s+1}=\tfrac{3^{w_s}}2d_s$ 属于同一类线性传播关系，可以尝试套用 (ii)。
- 【推】在已知的排除证明中，$q=1$ 的特殊性只通过验证界 $X_0$（即 $x_{\min}>X_0$）进入：对 $3x+q$，乘积恒等式变为 $2^{K+L}=\prod(3+q/n)$，其余步骤不变。这与项目第四节的"相对化"结论一致：任何只看字形状的局部论证都必须在 $q\approx D$ 时失效。
- 【推】由 SdW 的 $m_{ij}$ 公式，$\Delta a_i=\sum_jm_{ij}(2^{\ell_j}-1)$ 是 $2m$ 个带符号 $\{2,3\}$-单项式之和。所以固定 $m$ 时，循环问题是变量个数固定的 S-单位问题（见问题二）。$m$ 无界时则不是。

### Gaps
- Simons 2005 和 Steiner 1978 的原文没有直接读到，细节来自 SdW v1.44 和 Lagarias 书目的转述。
- Gu 的 $m\le169$ 预印本没有读到全文，"辅助多项式"是否真把多个局部峰值约束合成了新的整体不等式，无法判断；也不清楚 v4 之后的新版本是否改动了结论。
- 没有找到 Hercher 本人或其他作者在 2024–2026 年发表的、经同行评审的 $m$ 界改进。
- README 的 72,057,431,991 与 Hercher Cor. 29 的 $1.375\times10^{11}$ 之间的矛盾没有找到第三方裁定。

## 问题二：Pillai 方程与 S-单位方程（已知结果，能否用于局部方程）

### Takeaway
系数和右端都固定、只有指数未知时，Pillai 型方程 $\pm ra^x\pm sb^y=c$ 的解数至多为 2（Bennett；Scott–Styer，有有限个可计算的例外）。S-单位方程的非退化解数有只依赖于项数 $n$ 和秩 $r$ 的一致上界（Evertse–Schlickewei–Schmidt）。但这些上界在 $n\ge3$ 时都**不可有效计算**（依赖子空间定理）；有效结果只在两项时成立（Baker）。项目的局部方程 $2^mX+3^vY=Z$ 中，$X$、$Y$ 是一般整数，不是 S-单位，所以这些结果**不能直接套用**。它在整数上总可解，内容全在大小界里，本质上是二维格问题。

### Cited Findings
- Bennett（Canad. J. Math. 53 (2001)）：对非零整数 $a,b,c$（$a,b\ge2$），$a^x-b^y=c$ 至多有两组正整数解 $(x,y)$。这个"两组"在某种意义上是最优的【证】。见 [Bennett, B-CJM-Pillai.pdf](https://secure.math.ubc.ca/~bennett/B-CJM-Pillai.pdf)。
- Scott–Styer，"The generalized Pillai equation $\pm ra^x\pm sb^y=c$"：在 $(ra,sb)=1$ 时，除有限个可在有限步内找出的例外外，解数至多为 2【证】。见 [arXiv:1102.4834](https://arxiv.org/abs/1102.4834)。
- Pillai 猜想 $c>13$ 时 $|3^x-2^y|=c$ 至多一解，依据是 $3^2-2^3=1$、$3^3-2^5=-5$、$3^5-2^8=-13$。Stroeker–Tijdeman（1982）用对数线性独立测度证明了这一点【证】。见 [Waldschmidt 综述 "Perfect Powers: Pillai's works and their developments", arXiv:0908.4031](https://arxiv.org/abs/0908.4031)。Bennett 用 Thue–Siegel 超几何方法、不用对数线性形式，处理了 $|(N+1)^x-N^y|=c$，例外对包括 $(N,c)=(2,1),(2,5),(2,7),(2,13),(2,23),(3,13)$【证】。见 [Bennett, B-Pillai.pdf](https://secure.math.ubc.ca/~bennett/B-Pillai.pdf)。
- Evertse–Schlickewei–Schmidt（Annals 155 (2002)）：设 $\Gamma\subset(K^*)^n$ 的秩为 $r$，则 $a_1x_1+\dots+a_nx_n=1$ 在 $\Gamma$ 中的非退化解个数 $\le\exp((6n)^{3n}(r+1))$。$n=2$ 时，Beukers–Schlickewei 可取 $2^{9(r+1)}$【证】。见 [Annals 页面](https://annals.math.princeton.edu/2002/155-3/p04)。Evertse 的讲义把指数写成 $(6n)^{4n(r+1)}$，两个版本不一致（[Evertse, Toronto 讲义](https://pub.math.leidenuniv.nl/~evertsejh/04-toronto.pdf)），以期刊版为准。Erdős–Stewart–Tijdeman 的构造表明，指数对 $r$ 的线性依赖基本最优【称，二手转述】。
- 多变量 gcd 版本：Levin（Invent. Math. 215 (2019) 493–533）用子空间定理，对 S-单位自变量处多变量多项式的 gcd 给出上界，推广了 Bugeaud–Corvaja–Zannier、Hernández–Luca、Corvaja–Zannier 的二变量结果，并证明了环面爆破上 Vojta 猜想的一些特例【证，只读了摘要】。见 [DOI 10.1007/s00222-018-0831-z](https://doi.org/10.1007/s00222-018-0831-z)。Silverman（2004）指出，Vojta 猜想蕴含对 S-单位 $\alpha,\beta$ 有 $\gcd(\alpha-1,\beta-1)\le\max(|\alpha|,|\beta|)^\epsilon$（除例外集外）【证】。见 [arXiv:math/0407415](https://arxiv.org/abs/math/0407415)。

### Inferences
- 【推】变号处的方程 $|c(\beta')-c(\beta)|=2^m|d_{s_2}|+3^v|d_e|$ 中，右端 $Z$ 由块决定，变化不定；$X=d_{s_2}$、$Y=d_e$ 只受整除 $2^{L_2}3^{e_2}\mid X$、$3^{v_1+e_1}\mid Y$ 约束，余因子是任意整数。只有当余因子有界（即 $|d|$ 几乎是纯 $\{2,3\}$-幂）时，它才化为 Scott–Styer 型的 $\pm r2^x\pm s3^y=Z$，每个 $(r,s,Z)$ 至多两组解。项目数据中，$N_i=b$ 处约 70–90% 的位置 $e=0$，且 $|d|$ 远大于 $2^L$，所以这种退化一般不发生。
- 【推】由于 $\gcd(2^m,3^v)=1$，$2^mX+3^vY=Z$ 对任何 $Z$ 都有整数解，解集是一维格的陪集 $(X_0+3^vt,\,Y_0-2^mt)$。"异号且大小受限的解是否存在"，就是"$Z/(2^m3^v)$ 能否被某个分母很小的分数逼近"，属于连分数或二维格约化问题，正是 SdW §7 逼近格方法处理的那一类。这比 Pillai/S-单位理论更合用。
- 【推】整体条件 $D\mid c(w)$ 等价于 $\gcd(2^S-3^R,\,c(w))=D\approx2^S$，而 $c(w)$ 是 $2m$ 个 $\{2,3\}$-单项式之和（问题一的推论）。Levin 型 gcd 定理说，在 Zariski 闭例外集之外，这个 gcd 是 $\le2^{\epsilon S}$ 的小量。因此对固定 $m$，它推出"有限个循环"（Brox/SdW 已经有效地证明了这一点），但常数不有效，而且依赖变量个数 $2m$。所以它对 $m$ 无界的一般循环无能为力。这与本项目此前关于 gcd 猜想的结论一致：朴素版本因分圆、Aurifeuille 型代数因子而不成立，只在固定 $R$ 下成立，对 $R$ 一致时仍是开放问题。

### Gaps
- 没有找到专门研究"$a2^x-b3^y=c$，其中 $a,b$ 带 $\{2,3\}$-整除约束、大小受限的未知整数"的文献。最接近的是 Scott–Styer（$r,s$ 固定）和 Bennett 的 Pillai 结果。
- Amoroso–Viada 对 ESS 界的改进没有读到原文，不引用具体数字。
- Levin 2019 只读了摘要，例外集在 $\{2,3\}$-单位情形下的具体形状（是否包含所有"分圆型"代数因子）需要看原文。

## 问题三：指数丢番图方程的局部-整体原理（Skolem / Bertók–Hajdu）及其对本问题的适用性

### Takeaway
Skolem 猜想及 Bertók–Hajdu 的"Hasse 型原理"说：项数固定、底数固定、只有指数未知的指数方程若无解，则存在某个模数 $M$，使它模 $M$ 也无解。这一原理对"几乎所有"方程成立，并有可运行的算法。但它**不适用于**本项目的系统，原因有三：项数 $2m$ 无界；有非指数未知量（循环元 $x$，或 $d_s$ 的余因子）；而且整数性条件 $D\mid c$ 的模数本身随未知指数变化。更根本的是，对每个奇偶字，有理循环 $c(w)/D$ 在所有 $p\nmid D$ 处都是 $p$-进整数，$\times D$ 后还是 $3x+D$ 的真整数循环。所以**固定模数的局部障碍原则上不可能排除所有循环**，障碍只能来自 $p\mid D$ 的素数或阿基米德位。

### Cited Findings
- Bertók–Hajdu（Math. Comp. 85 (2016) 849–860，DOI 10.1090/mcom/3002）：提出一个类似 Skolem 猜想的、指数丢番图方程的 Hasse 型原理；证明它在某种意义上对"几乎所有"方程成立；在此基础上给出解指数丢番图方程的一般方法；借助 Erdős–Pomerance–Schmutz 关于 Carmichael $\lambda$ 函数结果的推广，使所需模数的搜索系统化【证】。适用的方程形如 $a_1b_{11}^{\alpha_{11}}\cdots b_{1l}^{\alpha_{1l}}+\dots+a_kb_{k1}^{\alpha_{k1}}\cdots=c$，即系数和底数固定、指数未知。算法已用 Sage 实现。见 [arXiv:1407.6499](https://arxiv.org/abs/1407.6499)；[Hajdu 的报告幻灯片](https://www.renyi.hu/conferences/erdos100/slides/hajdu.pdf)。
- 已知的成立情形：Schinzel 证明了一项的情形；Hajdu–Tijdeman 对一族底数乘法独立的方程证实了 Skolem 猜想（用 Mihăilescu 对 Catalan 方程的结果）；Bérczes–Hajdu–Tijdeman 给出续篇。Skolem 的原始表述不完全精确，结果依赖所取的版本【证】。见上面的检索汇总和 [Le–Miyazaki, arXiv:2508.17601](https://arxiv.org/abs/2508.17601)（2025-08，四项连续底数情形）。
- 线性递推序列的版本：在简单线性递推序列上，"Skolem 猜想"（指数局部-整体原理）已对 2 阶、以及某些 3 阶族成立。在该猜想与 $p$-进 Schanuel 猜想之下，简单 LRS 的 Skolem 零点问题可判定【证/条件】。见 [Bilu et al., "Skolem Meets Schanuel", arXiv:2204.13417](https://arxiv.org/abs/2204.13417)。
- Collatz 方面：SdW 明确指出，任何 $(k_i,\ell_i)$ 都恰有一个有理解，公分母为 $q$ 的有理解对应 $3n+q$ 问题的整数解（[SdW v1.44 §2.2 脚注](https://deweger.net/papers/%5B35a%5DSidW-3n+1-v1.44%5B2010%5D.pdf)）。Lagarias（1990）把 $3x+1$ 的有理循环与 $T_k$ 的整数循环等同起来，并猜想每个 $T_k$ 都有循环（[Lagarias Bib. I, 条目 108](https://arxiv.org/abs/math/0309224)）。Bernstein（1994）与 Bernstein–Lagarias 的 2-进共轭映射表明，每个奇偶序列都对应唯一的 2-进整数（[Lagarias Bib. I, 条目 22](https://arxiv.org/abs/math/0309224)）。

### Inferences
- 【推】**2、3 处的局部条件自动满足。** $D$ 与 6 互素，所以 $c(w)/D\in\mathbb Z_2\cap\mathbb Z_3$；对 $p\nmid D$，同样有 $c/D\in\mathbb Z_p$。整数性只在 $p\mid D$ 处有内容，而这些素数随 $(S,R)$ 变化。项目中的 $v_2(d_s)=L_s$、$3^{e}\mid d_s$ 是 2、3 进信息，对一切有理循环成立（项目理论笔记已证明 $v_2(x^*_u-x_s)=a+L_s$ 对任何 $\mathbb Z_{(2)}$ 有理循环成立）。所以它们必须配合**阿基米德**大小界才能产生矛盾。这与 Hasse 原理的标准形态一致：局部可解、整体不可解的障碍要么来自所有位置的乘积公式（例如 $\prod_v|x|_v=1$），要么来自某种 Brauer–Manin 型的整体相容性。在 Collatz 的语言里，乘积公式就是"$|d|\ge2^L3^e$，即非零整数的 $\{\infty,2,3\}$-高度 $\ge1$"。项目已经在用这一形式。
- 【推】Bertók–Hajdu 框架要求方程固定。若把"字族"参数化为有限个指数（例如 Steiner 的 $(k,l)$、Mimuro 的 $1^i(10^j)^k$），再把循环元 $x$ 消去成整除关系 $(2^{k+l}-3^k)\mid(2^l-1)$，就变成"指数序列的整除"问题，类似于 $\gcd(2^n-3^m,\cdot)$。它本身不是 Skolem 框架下的"$=0$ 方程"，所以要用 Bugeaud–Corvaja–Zannier/Levin 的 gcd 方法，或 Baker 方法（Steiner、Mimuro 的做法），而不是模 $M$ 筛法。
- 【推】在项目层面，这意味着"能否让局部整数条件在整个循环中同时成立"这个问题，单靠同余/整除层面的局部信息，答案总是"能"：取 $q=D$ 的 $3x+q$ 循环即可，项目的相对化实验已经观察到这一点。要得到"不能"，必须引入 (a) $q=1$ 的阿基米德信息（例如 $x_{\min}>X_0$，或 $|d|<1$），并且 (b) 用乘积/求和恒等式把各个变号处的阿基米德余量累加起来。现有文献中，只有 SdW/Hercher 的 $\Lambda$ 机制做到了 (b)。

### Gaps
- 没有找到任何把 Skolem/Bertók–Hajdu 原理用于 Collatz 循环、或用于项数无界的指数和的工作。
- 没有找到关于"Collatz 循环方程的 Hasse 原理失败"的明确文献。上面的论证是本笔记自己的推导，基于有理循环理论。

## 问题四：Sturm 字、Christoffel 字、平衡字与奇偶向量，以及"变号/穿越"

### Takeaway
现有文献只处理了平衡字/Christoffel 字这个**极值端点**。Knight（2026）证明 Christoffel 字参数化的"高循环"都不是整数循环；Fernández–Ibáñez（2026 预印本）证明，在固定长度和 1 的个数的字中，Christoffel 字（在旋转意义下）是 $C_{\min}$ 的唯一最大化者，因而给出最小元的最优界。López–Stoll 和"实数 3x+1"文献研究了 Sturm 奇偶向量的 2-进与实数性质。**没有找到任何工作研究滑动窗口统计在一般循环字上的变号/穿越点，或研究这些点上的局部丢番图方程。**

### Cited Findings
- Knight，"Collatz high cycles do not exist"，Discrete Math. 349(3) (2026) 114812。据引用它的论文转述：上 Christoffel 字参数化给定长度和奇数密度的高循环（分母为奇数的有理循环），且这些高循环都不能全由整数组成【证，二手转述】。见 [DOI 10.1016/j.disc.2025.114812](https://doi.org/10.1016/j.disc.2025.114812)；书目记录见 [researchr](https://researchr.org/publication/Knight26/bibtex)。
- Fernández、Ibáñez，"Christoffel words as extremal structures in Collatz dynamics"，arXiv:2607.24844（2026-07-24）。主定理为"Christoffel words are, up to rotation, the unique maximizers of $C_{\min}(d)$ on $D_{N,r}$"。推论是关于循环存在性的限制，以及用长度和奇数比例表示的轨道最小元显式界。按检索摘要的转述，该文与 Knight 的结果合起来表明：当 $N/r\in(\log_23,2]$ 时，唯一的极值奇偶模式不可能对应整数循环；Sturm 情形是开放方向【称，预印本】。见 [arXiv:2607.24844](https://arxiv.org/abs/2607.24844)。项目 README 记录了该文定理 7.3 的反例（见项目报告《滑动窗口函数 Ni》）。
- López–Stoll（Integers 9 (2009) A13）研究 2-进展开为 Sturm 字时的 $3x+1$ 共轭映射 $\Phi$，给出 $\Phi(x)$ 在 2-进度量下收敛的广义连分数展开。数值例子表明 $\Phi(x)$ 的 2-进展开具有满复杂度【证+算】。见 [Lagarias Bib. II, 条目 67](https://arxiv.org/abs/math/0608208)。
- 实数扩展中，有工作研究奇偶向量为 Sturm 字的轨道，并指出"最终周期 2-进整数的奇偶向量是否最终周期"仍未证明【称】。见 [arXiv:2101.12747](https://arxiv.org/abs/2101.12747)（"The 3x+1 periodicity conjecture in $\mathbb R$"）。
- Rozier–Terracol（arXiv:2502.00948）定义奇偶向量的"ones-ratio"，并把仿射恒等式中的余项视为只依赖于奇偶向量的量【称，只看了检索摘要】。见 [arXiv:2502.00948](https://arxiv.org/abs/2502.00948)。
- Sinisalo（2003），"On the minimal cycle lengths of the Collatz sequences"，用 Farey 邻居给出 $\log_23$ 的 60 个有理逼近，以及循环长度下界的敏感性分析（据 README 转述）【称】。见 [README](https://github.com/seanbreeden/collatz-cycle-bounds/blob/master/README.md)。
- 词组合学一侧：Bugeaud–Reutenauer 用整数 Ostrowski 数系参数化 Christoffel 字的共轭，并描述其边框（DMTCS 27:3，2025-11）。这是纯组合工作，不涉及 Collatz【证】。见 [arXiv:2202.05486](https://arxiv.org/abs/2202.05486)。
- 块计数型结果最接近项目的"变号个数"问题：Brox 证明下降数 $d(C)<2\log|C|$ 的循环只有有限个；Luca 证明上升数 $\ge C_1\log n$。两者都是"块数必须随长度对数增长"的定理，方法是对数线性形式【证】。见 [Lagarias Bib. II, 条目 18、68](https://arxiv.org/abs/math/0608208)。

### Inferences
- 【推】项目的"比例类中不存在本原平衡字"（$\mu=b$ 为整数），与 Knight 及 Fernández–Ibáñez 只处理 Christoffel 端点的事实互补：第四阶段需要的是 $\rho^{ab}$ 约为 3–9 的中间区域，那里没有现成理论。
- 【推】Brox/Luca 型定理与项目的"$F$ 至少变号两次"同属"结构事件计数"。Brox/Luca 的下界来自"每个块对 $\Lambda$ 贡献一个可控小量，块太少则 $\Lambda$ 太小，与 Baker 矛盾"。若想把"变号次数"或"变号处的偏离块重量"变成整体约束，可以照此模仿：给每个变号区间分配一个对某个全局线性形式的贡献，再用乘积恒等式求和。
- 【推】Fernández–Ibáñez 的"Christoffel 字最大化 $C_{\min}$"可以看成一个整体极值原理。若能对 $D\mid c$ 的字证明某种"偏离 Christoffel 字的代价"下界，它可能与项目的 T1（块质量正则性）衔接。但该文只是预印本，且已知有反例。

### Gaps
- Knight 2026 的全文没有读到，具体方法（是否用丢番图逼近、如何证明非整数性）只来自二手转述。
- 没有找到任何关于奇偶字上滑动窗口和 $N_i$、其水平集或变号点的 Collatz 文献；也没有找到 "Lagarias–Shallit" 关于 Collatz 平衡字的合作论文（可能不存在；Shallit 与 Collatz 相关的已知工作是 Shallit–Wilson 1991 的有限自动机论文，本轮未核实）。
- Halbeisen–Hungerbühler 的最优界是否由"均匀分布"（平衡）奇偶向量取到，没有从原文确认。

## 问题五：2026 年 12 月 abc/Vojta 的状态，以及有效 abc 能否解决局部方程或循环问题

### Takeaway
2026 年 12 月有两份 abc 的 Lean 形式化证明：OpenAI 的（2026-12-12 公开，Sutherland 当日核查通过）和 Alpöge 等人借助 Claude 完成的（2026-12-07 宣布，Sutherland 于 12-13 至 12-16 核查了全部 41 条陈述，含一般 Vojta 猜想）。截至 2026-12 的报道，两者都在等待确认形式化陈述是否忠实于原猜想，尚无人类同行评审结论。即使接受它们，abc 也只是三项陈述。OpenAI 预印本中的有效形式带有 $\mathrm{tow}_6$ 量级的常数，对数值计算毫无用处。Collatz 的循环方程项数无界。Rozier（Exp. Math. 2025）明确认为"abc 成立几乎不可能蕴含 Collatz 成立"。Vojta/gcd 型结果只对固定项数（固定 $m$）给出有限性，而这已有更好的有效结果。

### Cited Findings
- Wikipedia（abc conjecture 条目）："On December 12, 2026, a Lean-formalized proof of the conjecture was published by OpenAI"，同日由 Andrew Sutherland 核查。另一份由 Levent Alpöge、一位匿名合作者和 Anthropic 的 Claude 完成的形式化证明于 12-07 宣布；Alpöge 于 12-12 把混淆版本发给 Sutherland，后者在 12-13 至 12-16 核查，12-16 在 GitHub 公开。"Both formalizations as of December 2026 await validation that they capture the problem's statement."【称，形式化已通过机器核查，陈述忠实性待定】。见 [Wikipedia: abc conjecture](https://en.wikipedia.org/wiki/Abc_conjecture)。
- 同一条目：OpenAI 预印本给出显式界 $c\le\max\{\mathrm{tow}_6(10^{15}N),\,\mathrm{rad}(abc)^{1+\epsilon}\}$，$N=1+\lceil1/\epsilon\rceil$【称】。已知的无条件有效界是指数型的：Stewart–Tijdeman 1986，Stewart–Yu 1991、2001。"The general Pillai's conjecture follows from the ABC conjecture."【证（蕴含关系）】。同上。
- 二手报道：截至 12-14，OpenAI 的 Lean 证明已通过机器检查，但"no mathematician has yet vouched for it"【称】。见 [matweb.cz 解说](https://www.matweb.cz/en/abc-conjecture-proved-by-ai-two-claims-in-one-week/)。Sutherland 报告 Alpöge–Claude 的全部 41 条陈述都有 Lean 接受的证明，"All 448 checks pass"，并强调陈述忠实性不在其结论范围内；最初发布的文件中主定理处为 `sorry`【称，聚合站来源】。见 [Magica 报道](https://magica.com/news/sutherland-independent-lean-checks-alpoge-anonymous-claude-statements)。Rubinstein 的说明页（[alpoge_41_statements](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)，Draft 0.5，12-07）当时记录文件只含 `sorry`、未编译。这是 2026-12-19 会话的记录，本轮没有重新打开。
- Rozier，"Are the Collatz and abc conjectures related?"，Exp. Math.（2025）1–10，arXiv:2306.15284（v2，2025-10-21）。在 abc 之下，奇偶模式中恰含一个偶项、长为 $j$ 的序列，其起点 $n\ge K(\epsilon)2^{(1-\epsilon)j}$。证明是对三项方程 $1+3^kA=2^{j-k}B$ 用 abc。结论原话是 "the validity of the abc conjecture is very unlikely to imply that of the Collatz conjecture"，原因是一般迭代公式 "involve an unbounded number of terms which are mostly sums of powers of 2 and 3"。论文没有讨论循环【证（条件结果）】。见 [arXiv:2306.15284 v2 HTML](https://arxiv.org/html/2306.15284v2)。
- Silverman：Vojta 猜想蕴含 S-单位处的 gcd 界。Levin 2019 对固定变量数的情形无条件地证明了这类界（用子空间定理，不可有效计算）【证】。见 [arXiv:math/0407415](https://arxiv.org/abs/math/0407415)；[Levin, Invent. Math. 2019](https://doi.org/10.1007/s00222-018-0831-z)。

### Inferences
- 【推】**abc 对变号局部方程的作用。** 取 $a=2^m|X|$，$b=3^v|Y|$，$c=|Z|=a+b$（若互素）。abc 给出 $|Z|\le K_\epsilon\,(6\,\mathrm{rad}(X')\,\mathrm{rad}(Y')\,\mathrm{rad}(Z))^{1+\epsilon}$，其中 $X'$、$Y'$ 是去掉 2、3 后的余因子。只有当 $Z$ 和余因子都高度"强幂"（powerful）时，这个界才有约束力。而 $Z=c(\beta')-c(\beta)$ 是一般整数，所以 abc 对单个局部方程基本没有约束。有效 abc 的常数（$\mathrm{tow}_6$）又让任何数值应用都无从谈起。
- 【推】**abc/Vojta 对整体条件的作用。** $D\mid c(w)$ 中的 $c(w)$ 有 $2m$ 项。abc 只控制三项。Vojta/Silverman/Levin 的 gcd 界控制固定项数的情形：对固定 $m$ 给出有限性（不可有效），但 Brox/SdW/Hercher 早已有效地得到"每个 $m$ 有限"甚至"$m\le91$ 不存在"。对 $m$ 无界的循环，所有这些工具的常数都依赖项数，无法一致。这与 Rozier 的判断以及本项目此前的判断（即使一般 Vojta 成立，也只对固定簇适用）一致。
- 【推】abc 蕴含一般 Pillai 猜想（$|ax^m-by^n|$ 的下界），但项目方程中的 $X$、$Y$ 不是完全幂，所以这条蕴含也不适用。

### Gaps
- 没有读到 OpenAI abc 预印本或 Alpöge 41 条陈述的原文，无法确认其中有没有"$n$ 项 abc"（$n$-conjecture）或一致于项数的版本。若有一致于项数的有效 $n$-conjecture，情况会不同，但没有找到任何此类声明。
- 没有找到任何把 2026 年的 abc/Vojta 证明应用于 Collatz 循环的工作。
