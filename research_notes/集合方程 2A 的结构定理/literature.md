# 集合方程 $2A = A_0 \sqcup (aA_1 + bc)$ 的文献调研（截至 2026-12）

记号：$A\subset\mathbb Z$ 有限，$A_0=A\cap 2\mathbb Z$，$A_1=A\cap(2\mathbb Z+1)$，$a$ 奇，$b=\pm1$，$c$ 奇。方程等价于 $A$ 是 $T(n)=n/2$（偶）/ $(an+bc)/2$（奇）的有限不变集（若再要求 $T|_A$ 为双射则为若干圈之并；方程 $2A=A_0\sqcup(aA_1+bc)$ 中“$\sqcup$ 且等于 $2A$”恰好表示 $T:A\to A$ 为双射，故 $A$ = 有限个圈之并）。生成函数形式：$P_A(z^2)=P_{A_0}(z)+z^{bc}P_{A_1}(z^a)$（对负元素需用 Laurent 多项式）。

标注约定：**[已核]** = 本次检索中读到原文或可靠摘要；**[未核]** = 来自记忆/二手，需再查。

---

## Q1. 该方程是否是已知 tiling / digit set / IFS 框架的特例？哪些结构定理有类比？

### Takeaway
不是任何现成框架的直接特例：自仿射 tile / digit set 理论处理的是**单一收缩映射族** $x\mapsto A^{-1}(x+d)$ 的吸引子（或 $\mathbb Z$ 上 $A\oplus B=\mathbb Z$ 的平移铺砌），而本方程混合了一个收缩分支 $x/2$ 和一个扩张分支 $(ax+bc)/2$（$a\ge3$），Hutchinson/Mauldin–Williams 的压缩不动点论证不适用。最可借鉴的模板是 Coven–Meyerowitz 的“分圆多项式整除 ⇔ 组合结构”范式、Tijdeman 的伸缩定理（$rA$ 仍铺砌）、以及 Klarner–Rado/Hoffman–Klarner 的“仿射闭集 = 有限个等差数列之并”定理。

### Cited Findings
- Coven–Meyerowitz (1999, J. Algebra; arXiv math/9802122)：对有限 $A\subset\mathbb Z_{\ge0}$，令 $S_A$ = 满足 $\Phi_s(x)\mid A(x)$ 的素数幂 $s$ 之集。(T1) $A(1)=\prod_{s\in S_A}\Phi_s(1)$；(T2) 若 $s_1,\dots,s_k\in S_A$ 是不同素数的幂，则 $\Phi_{s_1\cdots s_k}\mid A(x)$。T1+T2 ⇒ $A$ 铺砌 $\mathbb Z$；铺砌 ⇒ T1；$|A|$ 至多两个素因子时铺砌 ⇒ T2。 — [MathWorld: Coven–Meyerowitz Conditions](https://mathworld.wolfram.com/Coven-MeyerowitzConditions.html); [arXiv math/9802122](https://ar5iv.labs.arxiv.org/html/math/9802122) [已核摘要]
- T2 对一般铺砌集是否必要（Coven–Meyerowitz 猜想）仍公开；Kiss–Londner–Matolcsi–Somlai（Discrete Analysis 2025）证明对“函数铺砌”CM 条件可以不成立。 — [arXiv 2411.03854](https://arxiv.org/pdf/2411.03854)
- 一篇 2026-09 单作者预印本声称证明 T2 必要性（完整解决 CM 猜想），**无独立确认**。 — [arXiv 2609.22280](https://arxiv.org/pdf/2609.22280) [未核，谨慎]
- Newman (1977)：$\mathbb Z$ 的任何有限集铺砌都是周期的，$C=B+M\mathbb Z$，$|A||B|=M$，最小周期 $M\le 2D$（$D$=直径）；$|A|$ 为素数幂时 T1 ⇔ 铺砌。Łaba–Zakharov 把最小周期上界改进到 $\exp(c(\log D)^2/\log\log D)$。 — [arXiv 2406.14824](https://arxiv.org/html/2406.14824v2); [Łaba–Londner, arXiv 2106.14042](https://arxiv.org/pdf/2106.14042)
- Tijdeman 伸缩定理：若有限 $A$ 铺砌 $\mathbb Z$ 且 $\gcd(r,|A|)=1$，则 $rA$ 以同一补集铺砌 $\mathbb Z$；Coven–Meyerowitz 用它证明铺砌集也铺砌某个 $\mathbb Z_M$，$M$ 与 $|A|$ 素因子相同。 — [arXiv 2406.14824](https://arxiv.org/html/2406.14824v2)
- Granville–Łaba–Wang 的一般铺砌证明后被发现有错（Forum Math. Pi 2022 综述指出）。 — [Łaba–Londner, Forum Math Pi](https://www.doi.org/10.1017/fmp.2022.3)
- 整自仿射 tile：$T=A^{-1}(T+D)$，$D$ 为 $\mathbb Z^n/A\mathbb Z^n$ 的完全剩余系（标准 digit set）时 tile 测度为正（Bandt）；Lagarias–Wang 证明 $q$ 为素数且满足附加条件时“测度为正 ⇔ $D$ 标准”，并猜测该条件多余；Kirat–Lau 对 $|\det|=3$ 给出支持证据。非标准 digit set 可产生无格铺砌的 tile。 — [Kirat–Lau DCG 28](https://www.math.cuhk.edu.hk/~kslau/publication/068-DiscretCompGeom-v28-1.pdf); [Lagarias–Wang II](https://www.math.hkust.edu.hk/~yangwang/Reprints/jfaa97.pdf); [Rossi–Steiner–Thuswaldner arXiv 2110.09112](https://arxiv.org/pdf/2110.09112)
- Odlyzko (1978, PLMS) 分类恰含 $b$ 个非负元素的可行 digit set（$b=2$ 只有 $\{0,a\}$；$b=10$ 有无穷多个，分三族）；“乘积型 digit set”被 Lagarias–Wang 推广，是 tile digit set 的主要来源。 — [Lagarias–Wang, Trans. AMS 348 (1996)](https://www.ams.org/tran/1996-348-01/S0002-9947-96-01538-3/); [Odlyzko 摘要（聚合站）](https://www.bohrium.com/paper-details/non-negative-digit-sets-in-positional-number-systems/812019310980497408-823)
- Klarner–Rado (1974)：由起点经有限个仿射映射生成的最小集；“per-set” = 有限个无穷等差数列之并。Hoffman–Klarner (1978, 1979, Pacific J. Math.) 在 gcd 条件下刻画仿射闭集何时为 per-set；Chvátal–Klarner–Knuth 问题 14 被 Hoffman–Klarner 肯定解决。 — [PJM 78 (1978)](https://msp.org/pjm/1978/78-2/p05.xhtml); [PJM 83 (1979)](https://msp.org/pjm/1979/83-1/p08.xhtml); [Lagarias 文献目录 I, arXiv math/0309224](https://arxiv.org/pdf/math/0309224)
- Shamazov–Talambutsa (arXiv 2507.06875, v2 2026-02)：仿射半群轨道集 $\langle F:s\rangle$ 的增长；Erdős 上界 $O(x^{\sigma+\varepsilon})$（$\sum a_i^{-\sigma}=1$），多重集下界 $\Omega(x^\sigma)$；$f_i$ 构成精确覆盖系时轨道集有正密度。 — [arXiv 2507.06875](https://arxiv.org/abs/2507.06875)

### Inferences
- 生成函数方程 $P_A(z^2)=P_{A_0}(z)+z^{bc}P_{A_1}(z^a)$ 在形式上最接近 CM 的“$A(x)B(x)\equiv \frac{x^M-1}{x-1}$”型分圆整除方程，但本方程是**线性的、含两种不同伸缩 $z\mapsto z^2,z^a$**，因此自然的工具是：在 $2$-幂次单位根 $\zeta_{2^k}$ 处取值（$z\mapsto z^2$ 把 $\zeta_{2^{k+1}}$ 送到 $\zeta_{2^k}$，$z\mapsto z^a$ 在 $\mu_{2^k}$ 上是置换），这恰好把方程转成 $A \bmod 2^k$ 的剩余分布关系——即“循环元素的 2-adic 剩余模式”。在 $a$ 的幂次单位根处 $z^a$ 塌缩，可得 $A\bmod a^k$ 的信息（类比“3x+1 圈中无 3 的倍数”）。这是 Berg–Meinardus 立方单位根求和的有限集版本。
- 在 $z=1$ 求导得精确恒等式 $\Sigma A_0=(a-2)\Sigma A_1+bc|A_1|$（经典“圈和”关系）；二阶导给出二阶矩关系。高阶矩生成一族 Newton 型恒等式；是否能推出“$A$ 由少数参数决定”是一个可尝试的新结构命题（推论，非文献）。
- Tijdeman 伸缩定理的类比：本方程对 $A\mapsto rA$（$r$ 与 $2a$ 互素）在 $c\mapsto rc$ 下不变，因此解集在伸缩下封闭——“本原解”（$\gcd(A)=1$ 或 $\gcd(A,c)=1$）的分类问题与 Lagarias 1990 的 $3x+k$ 有理圈对应（见 Q3）。
- Klarner–Rado 是“集合方程 ⇒ 结构（周期性）”的唯一现成完整定理模板，但它处理的是无限的**仿射闭包**（$S=\{1\}\cup\bigcup f_i(S)$），而本问题是有限集上的**双射**方程；两者方向相反（前向闭 vs. 前后向都闭）。

### Gaps
- 未找到任何文献把 $2A=A_0\sqcup(aA_1+bc)$ 明确写作 graph-directed IFS 或 Mauldin–Williams 系统；未找到“非压缩混合 IFS 的有限不变集”结构定理。
- 未读到 Lagarias–Wang “Tiling the line with translates of one tile”(Invent. Math. 1996) 和 Kenyon (1992) 原文，未核其中 $\mathbb Z$ 上 digit-tile 结构定理。
- 未找到 Fuglede/谱集理论与 Collatz 圈的任何联系。

---

## Q2. Collatz 生成函数的函数方程（Berg–Meinardus, Opfer, Wirsching）

### Takeaway
Berg–Meinardus 证明 3x+1 猜想等价于某函数方程在单位圆盘内的解空间是 2 维；该“核空间”猜想至今未证（Opfer 2011 的声称证明已撤回）。这些方程编码的是**整个轨道结构**，而非有限圈集；有限圈集对应的是同一方程的多项式（Laurent 多项式）解，文献中几乎没有单独研究。

### Cited Findings
- Berg–Meinardus (1994, Results Math. 25, 1–12)：$f_m(z)=\sum_n T^{(m)}(n)z^n=p_m(z)/(1-z^{2^m})^2$，$\deg p_m=2^{m+1}-1$；递推 $f_{m+1}(z^3)=f_m(z^6)+\frac1{3z}\sum_{j=0}^2\omega^j f_m(\omega^jz^2)$；二元生成函数 $F(z,w)$ 满足 $F(z^3,w)=\frac{z^3}{(1-z^3)^2}+wF(z^6,w)+\frac w{3z}\sum_j\omega^jF(\omega^jz^2,w)$，且该方程唯一决定 $F$；3x+1 猜想等价于其 Conjecture 2、3（生成函数的有理性/齐次方程解空间为 $c_0+c_1\frac{z}{1-z}$）。 — [Lagarias 文献目录 I, 条目 20](https://arxiv.org/pdf/math/0309224) [已核]
- Berg–Meinardus (1995, Rostock Math. Kolloq. 48, 11–18)：齐次方程 $h(z^3)=h(z^6)+\frac1{3z}\sum_j\omega^jh(\omega^jz^2)$ 的整函数解只有常数；转化为方程组 $h(z)+h(-z)=2h(z^2)$，$h(z^3)-h(-z^3)=\frac2{3z}\sum_j\omega^jh(\omega^jz^2)$；再化为 $\varphi(3\xi)+\varphi(3\xi+\tfrac32)=\varphi(2\xi)+\varphi(2\xi+1)+\varphi(2\xi+2)$，$\varphi(\xi+3)=\varphi(\xi)$。 — [Lagarias 文献目录 I, 条目 21](https://arxiv.org/pdf/math/0309224); [Rostock 页面](https://www.math.uni-rostock.de/math/pub/romako/heft48/berg2.html) [已核]
- 2025 arXiv 论文重述：圆盘内全纯齐次解只有 $c_0+c_1z/(1-z)$ 仍是猜想；Opfer 指出 Collatz 猜想 ⇔ 核 $K=\Delta_2$，Berg–Meinardus 与 Wirsching 证明单方程与方程组形式解集相同。 — [arXiv 2510.06736](https://www.arxiv.org/pdf/2510.06736); [Opfer, Hamburger Beiträge 2011（已撤回）](https://epub.sub.uni-hamburg.de/epub/volltexte/2018/80559/pdf/hbam2012_11.pdf)
- 代数数域整数环上 Collatz 型映射的函数方程推广。 — [arXiv 2111.07882](https://arxiv.org/pdf/2111.07882)
- Lagarias 等：3x+1 逆轨道生成函数几乎总有自然边界。 — [arXiv 1408.6884](https://arxiv.org/pdf/1408.6884)

### Inferences
- 关键对照：$A$ 是圈之并 ⇔ 指示函数 $\mathbf 1_A$ 是转移算子的**有限支撑不动向量**；Berg–Meinardus 的齐次方程刻画的是**无限**不变测度/函数。若把方程限制到 Laurent 多项式，则 $P_A$ 是“有限支撑本征向量”，非平凡圈存在 ⇔ 有限支撑核维数 > 1（对固定 $(a,c)$）。这是一个干净的线性代数重述，但单独不给新结构（推论）。
- Berg–Meinardus 的 $\sum_j\omega^j h(\omega^jz^2)$ 正是“在 $a$ 次单位根上平均”= 抽取 $n\equiv$ 某类 mod $a$ 的部分；对有限集，这给出 $A$ 在 mod $a$ 下的约束。

### Gaps
- 未核 Opfer 撤回的具体原因（记忆：证明中假设的解析延拓/幂级数论证有缺陷）[未核]。
- 未找到任何文献研究这些函数方程的**多项式解**（即有限圈集）本身的结构。

---

## Q3. 广义 Collatz 映射的有限不变集/周期轨道

### Takeaway
已知定理大多是计数/界类型（Böhm–Sontacchi 的显式公式、Belaga–Mignotte 的 $d^{k^c}$ 界、Lagarias 的有理圈计数），以及 Conway 型不可判定性；没有找到对“圈之并”这一**集合**的非平凡加法/组合结构定理。

### Cited Findings
- Böhm–Sontacchi (1978)：由线性性，周期 $k$ 的圈至多 $2^k$ 种（奇偶模式），可有效求出；3x+1 周期 $n$、含 $m$ 个奇数的有理圈元素 $x=\frac{\sum_{k=0}^{m-1}3^{m-k-1}2^{v_k}}{2^n-3^m}$，$0\le v_0<\dots<v_m=n$；整数圈元素 $|x|<3^n$。 — [Lagarias 文献目录 I, 条目 26](https://arxiv.org/pdf/math/0309224) [已核]
- Lagarias (1990, Acta Arith. 56, 33–53)：研究 $T_k(x)=(3x+k)/2$ 或 $x/2$（$k\equiv\pm1\bmod 6$）满足 $(x,k)=1$ 的整数圈 ↔ 3x+1 的有理圈 $x/k$；猜测每个 $T_k$ 都有这样的圈；无穷多 $k$ 有 $\ge k^{1-\epsilon}$ 个周期 $\le\log k$ 的圈，无穷多 $k$ 没有周期 $<k^{1/3}$ 的圈；$C(k,1.01k)\le 5k(\log k)^5$。 — [Lagarias 文献目录 I, 条目 108](https://arxiv.org/pdf/math/0309224); [EuDML](https://eudml.org/doc/206298) [已核]
- Belaga–Mignotte (Exp. Math. 7 (1998/99) 145–151)：$3x+d$（$d\equiv\pm1\bmod6$）至多 $d^{k^c}$ 个含 $\le k$ 个奇数的周期轨道，$c$ 绝对且可算（用 Baker–Wüstholz）；把 3x+d 猜想拆成“无发散轨道”+“有限多个圈”。 — [Lagarias 文献目录 I, 条目 18](https://arxiv.org/pdf/math/0309224); [Project Euclid](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)
- 例：$3x+5$ 至少有圈 $\{1,8,4,2\}$ 与 $\{5,20,10\}$，后者元素恒 $\equiv0\pmod 5$（即 $\gcd(A,c)>1$ 的“非本原”圈来自 $3x+1$ 圈伸缩）。 — [Lagarias 文献目录 I, 条目 19](https://arxiv.org/pdf/math/0309224)
- Kaneda (Fibonacci Quart. 53, 2015)：对 $d\equiv\pm1\pmod 6$ 期望 $3x+d$ 圈数有限；给出 Belaga 型最小元界。Holden（Fib. Quart. 49）研究正 $d$ 的本原圈存在性。 — [arXiv 1010.6206](https://arxiv.org/pdf/1010.6206); [Holden](https://www.mathstat.dal.ca/FQ/Papers1/49-2/HoldenD.pdf)
- Matthews–Watts (1984, 1985)、Leigh (1986)：$T(x)=(m_ix-r_i)/d$；若轨道无界且 mod $d$ 均匀分布则 $m_1\cdots m_d>d^d$；$T$ 在 $\mathbb Z_d$ 上强混合；Leigh 引入两个 Markov 链编码 mod $md^k$ 的迭代。 — [Lagarias 文献目录 I, 条目 114, 123, 124](https://arxiv.org/pdf/math/0309224) [已核]
- Matthews 猜想（通常表述）：若 $|m_0\cdots m_{d-1}|<d^d$ 则所有轨道终将进入圈且圈数有限；$>d^d$ 时几乎所有轨道发散。 — [Tremblay arXiv 1907.13302 引述](https://arxiv.org/pdf/1907.13302); [MathWorld Matthews Map](https://mathworld.wolfram.com/MatthewsMap.html) [搜索摘要把它误写成“结果”，实为猜想；未核原文]
- Conway (1972) “Unpredictable iterations”/FRACTRAN：存在固定的广义 Collatz 函数其停机问题不可判定。 — [Lagarias 文献目录 I](https://arxiv.org/pdf/math/0309224)
- Kohl 的 RCWA（residue-class-wise affine）群与 GAP 包：研究双射 RCWA 映射的圈型、tame/wild 判别（图论判据）；两类转置乘积的圈结构有 88 种情形（计算）。 — [Kohl cycles 预印本](https://stefan-kohl.github.io/preprints/cycles.pdf); [graphcrit](https://stefan-kohl.github.io/preprints/graphcrit.pdf); [Wikipedia RCWA](https://en.wikipedia.org/wiki/Residue-class-wise_affine_group)
- Pierantoni–Ćurčić (1996)：用离散 Fourier 变换把广义 Collatz 映射延拓到实轴。 — [Lagarias 文献目录 I, 条目 139](https://arxiv.org/pdf/math/0309224)

### Inferences
- 本方程的 $(a,b,c)$ 族正是 Lagarias 1990 / Belaga–Mignotte 的 $ax\pm c$ 族（$a$ 一般化）。按 Lagarias 的对应，$A$ 的本原解 ↔ $an\pm1$ 映射的分母为 $c$ 的有理圈。因此“$c$ 从 3 到 1000”的实验正好在 Lagarias $C(k,y)$ 计数的范围内，可直接与其上下界比较。
- Belaga–Mignotte 的界是“圈数”界，不是“集合结构”；任何新结构定理需在此之外（例如：$|A_1|$、$\Sigma A$、mod $2^k$/mod $a^k$ 分布、或 $A$ 作为集合的加法能量）。

### Gaps
- Möller (1978, Acta Arith.) 关于广义映射的结果未检索到原文；Matthews 2010 综述（Ultimate Challenge）中圈数猜想的精确表述未核。
- 未找到 Leigh/Matthews 关于“圈的剩余类分布”的定理性陈述。

---

## Q4. 3x+1 圈作为集合的已知结构事实

### Takeaway
已知结构几乎全是“长度/最小元”下界（基于 $\log_2 3$ 连分数 + 数值验证）和平凡同余事实（无 3 的倍数）；未找到任何关于圈的加法组合性质（Sidon 性、加法能量、和集）的结果。

### Cited Findings
- Eliahou (1993, Discrete Math. 118)：$\mathbb Z^+$ 上非平凡圈周期 $p=301994A+17087915B+85137581C$，$A,B,C\ge0$，$B\ge1$，$A,C$ 至少一个为 0；故 $p\ge 17087915$（基于 $\log_23$ 连分数与 $n<2^{40}$ 的验证）。 — [Lagarias 文献目录 I, 条目 53](https://arxiv.org/pdf/math/0309224) [已核]
- Halbeisen–Hungerbühler (1997, Acta Arith. 78)：有理圈最小元的“最优”上界；若验证到 $\approx2.1\times10^{14}$ 则周期下界升至 102,225,496。 — [同上, 条目 80](https://arxiv.org/pdf/math/0309224) [已核]
- 若验证到 $2^{61}+1$，则不存在含少于 6,586,818,670 个奇数的非平凡圈（Oliveira e Silva 到 2008 年已验证至 $\approx5.476\times10^{18}$，使之无条件）。 — [Lagarias 文献目录, 条目 137 附近](https://arxiv.org/pdf/math/0309224) [已核摘录，作者名在截断处未读到——疑为 Oliveira e Silva 或 Simons–de Weger 相关]
- Simons–de Weger (2005, Acta Arith.) 排除 $m\le 68$ 的 $m$-cycles；Hercher (2023, J. Integer Seq.) 推进到 $m\le 91$。 — [Hercher arXiv 2201.00406](https://arxiv.org/abs/2201.00406) [未核本次，来自项目记忆]
- 对 3x+1：$T(x)$ 的奇分支像 $\equiv 2\pmod 3$ 类，圈中元素不被 3 整除（因 3 的倍数无前驱）。 — 标准事实，见 [Lagarias Overview arXiv 2111.02635](https://arxiv.org/pdf/2111.02635) [未核具体页]
- 对一般 $a$：Chvátal–Klarner–Knuth 1972 问题 1（$x\mapsto2x+1,3x+1$ 从 1 可达集能否划分为无穷等差数列）由 Coppersmith (1975) 肯定解决。 — [Lagarias 文献目录 I, 条目 37](https://arxiv.org/pdf/math/0309224)

### Inferences
- “无元素被 $a$ 整除（当 $\gcd(c,a)=1$）”在集合方程里直接可见：$2A\cap a\mathbb Z$ 只能来自 $A_0$，于是 $A\cap a\mathbb Z$ 在 $x\mapsto x/2$ 下封闭且有限，只能为 $\{0\}$ 或空——这是方程层面的一行证明，可作为新结构定理的“第 0 层”。
- 类似地，$A \bmod a^k$ 的像受 $T$ 的“前驱不存在”约束；配合 2-adic 剩余（来自 $\zeta_{2^k}$ 取值）构成一个 $\mathbb Z_2\times\mathbb Z_a$ 双重剩余结构——可能是寻找新定理的方向（推论）。
- 项目记忆提示：基于 $b$ 层/符号变化的局部条件对 $3x+D_u$ 型圈“盲”、自动机/多尺度判据也会通过负数圈 $-5,-17$；任何新结构定理应首先在负 $c$ 或 $b=-1$ 的已知圈上测试。

### Gaps
- 未找到任何关于 Collatz 圈的 Sidon 性、加法能量、和集大小的文献（检索“additive combinatorics Collatz cycle”无相关结果）。
- 2020–2026 年未找到以“set equation”“invariant finite set”命名的 Collatz 研究；检索命中的“{1,2,4} 不变集证明”预印本（Preprints.org, HAL）均不可信。 — [Preprints 202503.0929](https://www.preprints.org/manuscript/202503.0929/v6); [HAL hal-04987153](https://hal.science/hal-04987153v2/document)
- “Digit-count laws and invariant sets for Collatz-type maps”（rstation.ai）未核来源质量。 — [链接](https://rstation.ai/problems/collatz/papers/76) [未核]
- $\mathbb F_2[x]$ 上的 Collatz 类比（arXiv 2510.07530；Matthews–Leigh 1987 证明存在发散轨道）可作为“多项式版集合方程”的可解模型，但未深入阅读。 — [arXiv 2510.07530](https://arxiv.org/pdf/2510.07530)
