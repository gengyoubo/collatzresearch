# 偏差序列 h 与 E2 整除性：文献调研

范围：Collatz 奇偶字相对斜率 $\log_23$ 的 Sturm/Christoffel 字的偏差 $h_j=s_j-\lfloor j\log_23+\beta\rfloor$，与 $(2^S-3^K)\mid\varphi(s)$、$(2^p-3^r)^2\mid C_p(w)$ 这类整除条件之间的文献联系。检索日期 2026-12-23。标签：【证】已发表或已证；【称】预印本声称；【启】启发式；【推】本笔记的推断。

## 问题一：Christoffel/Sturm 字与 Collatz 循环的已知结果（H–H、Knight、Fernández–Ibáñez 等）

### Takeaway
文献只处理了偏差 $h\equiv$ 常数这一个端点，也就是 Christoffel 字本身：它是极值字（H–H 1997；Fernández–Ibáñez 2026），并且不给出整数循环（Knight 2026）。Knight 的全文这次仍然没有拿到（ScienceDirect 返回 403），其证明方法没有一手来源。最可能的机制是"旋转等于一次交换"带来的 θ-恒等式，它推出 $\gcd(c,D)=1$。这一点与项目内 `MechanicalWord.lean` 一致，但属于推断。

### Cited Findings
- 【证】Halbeisen–Hungerbühler, "Optimal bounds for the length of rational Collatz cycles", Acta Arith. 78(3) (1997) 227–239。在奇分母有理数上给出循环长度相对最小元的最优界。后续文献把这一框架称为"所有约化后分母为奇数的有理数"上的分析。— [EuDML](https://eudml.org/doc/206944)；[Cox–Ghosh–Sultanow, arXiv:2101.04067](https://arxiv.org/pdf/2101.04067)（推广到 $3n+c$）
- 【称】Fernández–Ibáñez, "Christoffel words as extremal structures in Collatz dynamics", arXiv:2607.24844（2026-07-24）。主定理 7.3：在长 $N$、含 $r$ 个 1 的字集 $D_{N,r}$ 上，$C_{\min}(d)$（旋转类的最小代表）的最大值**在旋转意义下唯一**取于 Christoffel 字 $d^{chr}_{N,r}$。引理 6.1：使 $\mu$ 最小的旋转满足"每个尾段中 1 的密度 $\le r/N$"，即一种单侧偏差条件。定理 8.1：$N=2r$ 时只有平凡循环，$N>2r$ 时没有周期轨道。Remark 3.1 只用 $\log_23$ 无理来保证分母非零，**全文没有讨论 $2^N-3^r$ 的整除性或 gcd**。— [arXiv HTML](https://arxiv.org/html/2607.24844v1)；[摘要页](https://arxiv.org/abs/2607.24844)
- 【证，二手】Knight, "Collatz high cycles do not exist", Discrete Math. 349(3) (2026) 114812, DOI 10.1016/j.disc.2025.114812。按 Fernández–Ibáñez 第 9 节的转述：Knight 考虑奇分母的有理循环，证明上 Christoffel 字参数化给定长度与奇数密度的"高循环"，并证明这些高循环都不能全由整数组成。转述只给结论，**没有提到同余、整除、gcd 或大小论证中的任何一种**。— [arXiv:2607.24844 §9](https://arxiv.org/html/2607.24844v1)；[researchr 书目](https://researchr.org/publication/Knight26/bibtex)
- 【未核实】rstation.ai 上一组 AI 生成的"论文"把 Knight 的非整数性证明描述为"旋转后 Christoffel 字分子之间的相消"或"反转恒等式"。来源不可靠，只能作为线索。— [rstation.ai papers/4](https://rstation.ai/problems/collatz/papers/4)；[papers/27](https://rstation.ai/problems/collatz/papers/27)
- 【证】Simons–de Weger、Steiner、Hercher 的非存在结果（$m$-循环，$m\le91$）都依靠循环元素的大小估计、$|S\log2-K\log3|$ 的线性型下界/连分数，以及验证到很大界的计算，而不是整除或 gcd 论证。— [Hercher, JIS 26 (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)；[arXiv:2201.00406](https://arxiv.org/pdf/2201.00406)
- 【证】Lagarias, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56(1) (1990) 33–53, DOI 10.4064/aa-56-1-33-53。研究 $3x+1$ 映射在奇分母有理数上的循环集合（每个本原字恰给一个有理循环），并计数"不可约"循环，即循环置换互不相同的循环。这次只拿到书目与二手描述。— [IMPAN](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)；[EuDML](https://eudml.org/doc/206298)；[Brent 的转述, arXiv math/0204170](https://arxiv.org/pdf/math/0204170)
- 【证】Belaga–Mignotte 的 $3x+d$ 框架：对 $d=2^S-3^K$，**每个**长 $S$、含 $K$ 个 1 的字都给出 $3x+d$ 的整数循环。Belaga 给出最小元的有效多项式上界 $a_{\min}<|d|k^C$。Cox 提出猜想："$3n+d$ 循环存在仅当 $d\mid2^{K+L}-3^K$"。— [Belaga, Acta Arith. 106 (2003)](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/106/2/82606/effective-polynomial-upper-bounds-to-perigees-and-numbers-of-3x-d-cycles-of-a-given-oddlength)；[Kaneda, Fibonacci Q. 53(2)](https://www.mathstat.dal.ca/FQ/Abstracts/53-2/kaneda.pdf)；[Cox, JIS 15](https://ftp6.gwdg.de/pub/EMIS/journals/JIS/VOL15/Cox/cox10.tex)
- 【证/启】López–Stoll 研究 Sturm 字作为奇偶向量时的 $3x+1$ 共轭映射 $\Phi$：数值证据显示 $\Phi$ 把 Sturm 字映为满复杂度的无穷字，即 Sturm 结构在 2-adic 像中不保留（证据性结论）。Rozier 证明每个无穷 0-1 序列恰是一个 2-adic 整数的奇偶序列。— [Integers m28](https://emis.univie.ac.at/journals/INTEGERS/papers/m28/m28.pdf)；[Rozier, arXiv:1805.00133](https://arxiv.org/html/1805.00133v6)；[arXiv:2101.12747](https://arxiv.org/pdf/2101.12747)

### Inferences
- 【推】**Knight 型结论最可能的机制（与项目一致）。** 设 $c(w)=\sum_j3^{K-1-j}2^{s_j}$，$D=2^S-3^K$，$\gcd(S,K)=1$。循环上从一个奇元素走到下一个奇元素，对应字按奇块旋转，并且 $c(\mathrm{rot}\,w)\equiv3\cdot2^{-a}c(w)\pmod D$。Christoffel 字的特殊性在于：某个固定旋转量 $\tau$ 下，$\mathrm{rot}^\tau w$ 与 $w$ 只差一次相邻交换 $10\leftrightarrow01$，而一次交换只让 $c$ 改变单项 $\pm3^\alpha2^\beta$。合起来得到 $(\theta-1)c\equiv\pm3^\alpha2^\beta\pmod D$，其中 $\theta$ 是 $\{2,3\}$-单位，所以 $\gcd(c,D)=1$，$|D|>1$ 时 $x=c/D\notin\mathbb Z$。项目 [computation_invariants.md](../奇偶串的算术不变量/computation_invariants.md) 已推导出这个 θ-恒等式，并在 27,597 个字上验证；项目记忆称 `MechanicalWord.lean` 中有机械字版本。Knight 的原文是否就是这样证明的，**未能核实**。
- 【推】**θ-形式正好把 h 和整除性连接起来。** 按同一份项目笔记，$c(w)=\sum_j2^{\kappa_j}t_j$，其中 $\kappa_j=s_j-s_j^{\rm Chr}$ 就是用户的偏差 $h_j$（取 $\beta$ 使参考字是 Christoffel 字），而 $t_j$ 模 $D$ 构成 θ 的几何级数。所以
  $$D\mid c(w)\iff\sum_i2^{h_i}\theta^i\equiv0\pmod D .$$
  这是"偏差序列 → 整除"的精确字典：$h\equiv0$ 时左边是 $(\theta^K-1)/(\theta-1)$ 型的单位倍，不为零；一般 $h$ 是有界整数序列（平衡度决定界），整除等价于一个以 $2^{h_i}$ 为系数、在 $\theta$ 处取零的多项式同余。文献中**没有找到**任何人研究这个多项式在 $h$ 有界或 $h$ 有某种结构时的零点。
- 【推】Fernández–Ibáñez 引理 6.1 的尾段密度条件，就是"最小旋转的偏差 $h$ 单侧有界"。这是文献里唯一把偏差序列写成定理条件的地方，但它服务于大小（极值）论证，与整除无关。
- 【推】Belaga–Mignotte 屏障对用户的问题是决定性的：任何只用 "$\varphi/D$ 的整除" 加上字层结构的论证，都会被 $3x+D_u$ 的整数循环满足，因为后者对**所有**字成立。所以"整除性迫使 $h$ 周期/对称"不可能作为纯字层定理成立，除非引入只对 $3x+1$（$d=1$）成立的信息，例如大小或正性。这与项目记忆"b 层条件对 $D_u$ 盲"和"负循环障碍"一致。

### Gaps
- Knight 2026 的全文仍未取得（ScienceDirect 403，没有 arXiv 版本），证明方法只能推断。
- Lagarias 1990 的定理细节（分母集合、"不可约"定义的精确含义）只有二手描述。
- 没有找到 Steiner（1977）、Brox（2000）、Böhm–Sontacchi（1978）、Eliahou（1993）的可访问原文，这次没有重新核对其中是否有 Sturm/Christoffel 论证。已知的二手描述都是大小 + 连分数论证。

## 问题二：结构化字（平衡、旋转、回文）上 $\varphi(s)$ 模 $2^S-3^K$ 的整除结果

### Takeaway
除了 Christoffel/机械字的 $\gcd=1$（Knight；项目 Lean）以外，文献中**没有**关于"偏离 Christoffel 的字"的 $\varphi\bmod D$ 结果。没有回文、对称或重复结构迫使整除的定理，平方模 $(2^p-3^r)^2$ 的版本也没有。已有的是否定性/结构性结果：整除谓词不是半线性的，并且每个可容许模式都有 2-adic "幽灵循环"。

### Cited Findings
- 【称】Dhiman–Pandey（arXiv:2601.12772, 2026）把循环方程写成 $(2^x-3^y)\mid C(y,\vec\sigma)$。他们无条件证明：固定奇步数时，这个整除谓词**不是半线性的**（不可用 Presburger 定义）；并且每个可容许模式在 $\mathbb Z_2$ 中都有唯一解（"幽灵循环"），整除检验正是区分幽灵循环与真循环的条件。— [arXiv:2601.12772](https://arxiv.org/html/2601.12772v1)
- 【称】Fernández–Ibáñez 的结构结果只涉及大小（$C_{\min}$ 的极值），不涉及整除。— [arXiv:2607.24844](https://arxiv.org/html/2607.24844v1)
- 【证】Rozier：奇偶序列与 2-adic 整数一一对应；有理循环由字唯一决定。— [arXiv:1805.00133](https://arxiv.org/html/1805.00133v6)

### Inferences
- 【推】"非半线性"意味着字的整除集合没有有限自动机或线性约束能刻画的描述。这与项目里"自动机/多尺度判据都通过 −5/−17 循环"的经验相符，也说明"整除 ⇒ $h$ 有简单的周期、回文结构"在一般意义下不太可能。
- 【推】对 $(2^p-3^r)^2\mid C_p$：模 $P_p=2^p-3^r$ 的一阶条件是两半的平移关系 $r_0C_1\equiv C_0$（见 [双尺度零点算术等式.md](../../../reports/双尺度零点算术等式.md)），在 θ-形式下是两段偏差多项式在 $\theta$ 处的值成比例；二阶条件才涉及 $x_t$。没有任何文献处理过这种"平方模"的字条件。

### Gaps
- 没有找到 Monks–Yazinski、Wirsching（"3n+1 semigroup"）、Bernstein–Lagarias（共轭映射）关于 $\varphi\bmod D$ 的具体陈述。这次的检索只覆盖了 Belaga，这三项是未核实的空白，不是"不存在"。

## 问题三：$\varphi(s)$ 模 $m$ 的等分布（"整除概率 ≈ 1/D"的启发式是否有定理支撑）

### Takeaway
唯一严格的等分布定理是 Tao（2019/2022）：模 $3^n$，Syracuse 随机变量 $\sum3^{i-1}2^{-a_{[1,i]}}$（$a_i$ 取几何分布）在细尺度上近似均匀，特征函数在 $3\nmid\xi$ 处为 $O_A(n^{-A})$。对模数 $2^S-3^K$ 或一般素数 $\ell$、对固定长度、固定 1 数的字，**没有**等分布定理。"$D\mid\varphi$ 的概率约为 $1/D$，与结构无关"仍是启发式。

### Cited Findings
- 【证】Tao，*Almost all orbits of the Collatz map attain almost bounded values*。定义 $\mathrm{Syrac}(\mathbb Z/3^n)\equiv2^{-a_1}+3\cdot2^{-a_{[1,2]}}+\dots+3^{n-1}2^{-a_{[1,n]}}\pmod{3^n}$，$(a_i)\sim\mathrm{Geom}(2)^n$（式 1.29）。命题 1.17：对 $3\nmid\xi$，$\mathbb E\,e^{-2\pi i\xi\,\mathrm{Syrac}/3^n}\ll_An^{-A}$，常数关于 $n,\xi$ 一致。命题 1.14 是等价的细尺度振荡界 $\ll_Am^{-A}$。注 1.15 的熵论证（$4^{n+o(n)}$ 个元组映到 $3^n$ 个剩余类）**预测**更强的 $\exp(-cm)$ 界，但没有证明。证明用二维更新过程与"三角形并"的相互作用。— [arXiv:1909.03562](https://arxiv.org/abs/1909.03562)（引文取自 PDF 第 1 节）
- 【证】与 $2^a3^b$ 型稀疏指数和相关的一般工具：Kerr–Mérai–Shparlinski 用 Korobov 型引理处理模素数幂的 $g^n$ 和；Garaev–Rudnick–Shparlinski 处理指数随素数增长的稀疏多项式和；Untrau 处理以固定阶子群为指标的指数和的等分布。它们都不直接给出 $\sum3^{K-1-i}2^{a_i}\bmod\ell$ 在字上的分布。— [arXiv:2001.03380](https://arxiv.org/pdf/2001.03380v1)；[arXiv:2309.11887](https://arxiv.org/pdf/2309.11887)；[Untrau, Math. Proc. Camb. Phil. Soc.](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/7C23DB7A4E037FE9F0DB0508D443E9A1/S0305004123000361a.pdf/equidistribution-of-exponential-sums-indexed-by-a-subgroup-of-fixed-cardinality.pdf)
- 【启】$qn+1$ 一般问题的随机种子模型中，每个奇偶向量的密度为 $2^{-k}$。这只是类比。— [arXiv:2005.00346](https://arxiv.org/pdf/2005.00346)

### Inferences
- 【推】Tao 的结果是 **3-adic** 的（模 $3^n$、分子在 $\mathbb Z[1/2]$ 中），对应"向后"的 Syracuse 偏移；用户需要的是模 $D=2^S-3^K$（与 6 互素）。在模 $D$ 时 $2^S\equiv3^K$，θ-形式 $\sum2^{h_i}\theta^i$ 是 $\mathbb Z/D$ 上的"随机系数多项式在固定点的值"。对素因子 $\ell\mid D$，等分布需要关于 $\langle2,3\rangle\subset(\mathbb Z/\ell)^\times$ 的指数和估计。$\ell$ 小或 $\langle2,3\rangle$ 小时，存在 Belaga 式的真实偏差（例如 $h$ 周期时出现分圆因子）。这正是项目已知的"代数例外 = 周期字"。
- 【推】即使有模 $\ell$ 的等分布，也只能说明**大多数** $h$ 不整除，不能排除**单个**整除字。所以等分布路线只能给出启发式，不能给出非存在证明。这与先前报告"固定模数同余无法加强"一致。

### Gaps
- 没有找到"$\varphi(w)\bmod p$ 对 $w\in D_{S,K}$（固定 1 数）等分布"的任何定理，包括限制在平衡字或 $|h|\le B$ 的字上的版本。
- 没有找到把 Tao 的特征函数方法移植到模 $2^S-3^K$ 的工作。

## 问题四：2026 年 12 月的最新状态

### Takeaway
截至 2026-12-23，直接相关的最新工作是 Knight（Discrete Math. 2026，已发表）和 Fernández–Ibáñez（arXiv 2026-07，预印本）。这次检索没有发现 8 月以后关于 Collatz 循环 Sturm/Christoffel 结构的新预印本。"Christoffel 字 $\gcd(c,D)=1$"在文献中只有二手转述支持（Knight 的结论蕴含非整数性，不一定显式写成 gcd），项目内有 Lean 版本。

### Cited Findings
- 【证，二手】Knight 2026：高循环（上 Christoffel 字）非整数。— [researchr](https://researchr.org/publication/Knight26/bibtex)；[arXiv:2607.24844 §9](https://arxiv.org/html/2607.24844v1)
- 【称】Fernández–Ibáñez 2026：Christoffel 字是 $C_{\min}$ 的唯一极大化者；他们把这一结果与 Knight 结合，得出：$N/r\in(\log_23,2]$ 时，极值奇偶模式不对应整数循环。项目 README 记录其定理 7.3 有反例（见《滑动窗口函数 Ni》报告），所以该文的主定理本身需要谨慎对待。— [arXiv:2607.24844](https://arxiv.org/abs/2607.24844)；[Pith 评审页](https://pith.science/paper/2607.24844)
- 【称】Dhiman–Pandey 2026：整除谓词非半线性。— [arXiv:2601.12772](https://www.arxiv.org/abs/2601.12772)
- 【未核实】arXiv:2607.01718 "A Coordinate System for Collatz Dynamics" 被检索摘要描述为"用 Christoffel 字刻画高循环的奇偶向量"，这次没有打开核实。— [arXiv:2607.01718](https://arxiv.org/pdf/2607.01718)

### Inferences
- 【推】对用户的问题（整除是否迫使 $h$ 有周期、对称、重复或同余结构），文献的现状是：$h\equiv$ 常数端点已排除；中间区域完全空白；Belaga–Mignotte 屏障加上非半线性结果说明，纯字层的结构定理不可能成立，必须注入 $d=1$ 特有的大小或正性信息。

### Gaps
- 没有拿到 Knight 原文，无法确认他是否显式证明 $\gcd(c,D)=1$，还是用其他方式（例如大小比较）得到非整数性。
- Lean 方面：没有找到 Knight 定理的公开形式化；`MechanicalWord.lean` 是项目内部文件。
