# 相位变化能量 𝒱 下界的文献调研（2026-12-23）

背景：[carry_energy.md](../三层纤维积重组/carry_energy.md) §2 定义 $p_t=(n_t-L_t)/H_t$，$\mathcal V=\sum_t(p_{t+1}-p_t)^2$，并证明 $\sqrt{\mathcal H}/3-\eta\le\sqrt{\mathcal V}\le3\sqrt{\mathcal H}+\eta$。缺口是独立证明 $\sqrt{\mathcal V}>\eta$。本文收集可能给出“相位不能保持常值”的文献结论。标记约定：【已证】为文献中的定理；【未核】为本次检索未打开原文、只凭摘要或二手来源；【推断】为本笔记自己的判断。

## 问题一：分布不规则性与 Kronecker 序列的经典下界能否给出 𝒱>0

### Takeaway
Roth/Schmidt 类下界针对“任意 N 点集”的 L² 或 L∞ 偏差，下界只有 $\sqrt{\log N}$ 或 $\log N$ 量级（未归一化计数），对单个有理旋转周期轨道不提供正的“相位增量”下界；Denjoy–Koksma 给的是上界方向（Birkhoff 和偏差 ≤ 变差），正好解释为什么 Christoffel 字高度范围 ≤1，但它本身不阻止零能量。

### Cited Findings
- 【已证】Roth (1954)：$[0,1]^d$ 中任意 $N$ 点集的 L² 偏差函数范数 $\gtrsim(\log N)^{(d-1)/2}$；$d=2$ 时为 $\sqrt{\log N}$。Davenport (1956) 证明 $d=2$ 时阶数最优；Roth、Frolov 推广到所有维数的最优性 — [Bilyk 综述](https://www-users.cse.umn.edu/~dbilyk/papers/bilyk-survey.pdf)；[Roth 原文 Irregularities of distribution I](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6400-11511_2006_Article_BF02392553.pdf)
- 【已证】Schmidt (1972)：$d=2$ 时 L∞（星）偏差 $\gtrsim\log N$，van der Corput 点集达到；Schmidt (1977) 把 Roth 界推广到 $L^p$，$1<p<\infty$ — [Bilyk 综述](https://www-users.cse.umn.edu/~dbilyk/papers/bilyk-survey.pdf)；[Dick–Pillichshammer 等 arXiv:1308.4252](https://arxiv.org/pdf/1308.4252)
- 【已证】Denjoy–Koksma 不等式：若 $|\alpha-p/q|<1/q^2$、$\varphi$ 有界变差，则对任意 $x$，$\left|\sum_{k=0}^{q-1}\varphi(x+k\alpha)-q\int\varphi\right|\le\operatorname{Var}(\varphi)$。名称来自 Herman (1979)。各来源对严格不等号和求和端点写法略有出入 — [Wikipedia: Denjoy–Koksma inequality](https://en.wikipedia.org/wiki/Denjoy%E2%80%93Koksma_inequality)；[arXiv:1302.3075](https://arxiv.org/pdf/1302.3075)
- 【未核，本次未抓取】三距离定理：$\{k\alpha\}$，$0\le k<N$ 把圆周分成的间隔长度至多取三种值 — [Wikipedia: Three-gap theorem](https://en.wikipedia.org/wiki/Three-gap_theorem)

### Inferences
- 【推断】Sturmian/Christoffel 字的高度 $h_t$ 就是旋转 $t\mapsto t\cdot K/S$ 上指示函数 $\mathbf 1_{[0,K/S)}-K/S$ 的 Birkhoff 和。该函数变差为 2，Denjoy–Koksma 在周期 $S$ 处给出 $|h_S|\le$ 常数，在中间时刻给出 Ostrowski 型的 $O(\sum a_i)$ 界。这解释了 $H_t\in[1,9]$ 的有界性，属于上界工具。
- 【推断】Roth 型下界的对象是“点集偏离均匀”，$S$ 点的有理旋转轨道 $\{tK/S\}$ 恰是等距格点，偏差为 $1/S$ 量级。它与 $p_t$ 的变化无直接对应，不能作为 𝒱 的独立正下界来源。若想利用，需要先把 $p_t$ 写成某个“非等距点集”的偏差函数，目前没有现成文献做这件事。
- 【推断】由 Denjoy–Koksma 可知平滑预测量 $L_t$ 本身沿周期变化很小，这与 carry_energy 中 $|b_t|<4\times10^{-12}$ 的漂移估计一致。𝒱 的下界必须来自整数舍入（$n_t$ 的模 6 约束），不能来自预测量。

### Gaps
- 未找到“周期旋转上舍入误差平方增量和”的现成下界定理。本次检索中，对线性型舍入误差的增量平方和没有找到直接文献。
- Ostrowski 展开下 $\{n\alpha\}$ 偏差的 Hardy–Littlewood 精确公式本次未检索到原文，不列出具体常数。

## 问题二：Mahler 3/2 问题、Z-数与 {ξ(p/q)ⁿ} 的分布宽度下界

### Takeaway
这一方向与 Collatz 相位最接近，并有一族成熟的“相位不能停留在短区间”定理：FLP (1995) 与 Dubickas (2006/2009) 证明 $\limsup-\liminf\{\xi(p/q)^n+\eta\}\ge1/p$；Bugeaud–Dubickas (2005) 与 Lu–Zheng (2026) 刻画达到极值的 ξ，结果均为 Sturmian 字。但这些证明的核心步骤是“由舍入得到的有界整数序列不是最终周期的”，再用 Morse–Hedlund 复杂度论证。Collatz 循环恰好是周期情形，所以这些定理不能直接套用，只能借用其方法框架。

### Cited Findings
- 【已证】Flatto–Lagarias–Pollington, *On the range of fractional parts {ξ(p/q)ⁿ}*, Acta Arith. 70(2) (1995) 125–147：对 $\xi>0$ 与互素 $p>q>1$，$\limsup\{\xi(p/q)^n\}-\liminf\{\xi(p/q)^n\}\ge1/p$；$p/q=3/2$ 时为 1/3 — [Lu–Zheng arXiv:2603.16794](https://arxiv.org/html/2603.16794v2)；[EuDML 条目](https://eudml.org/doc/206742)；[MathWorld](https://mathworld.wolfram.com/PowerFractionalParts.html)
- 【已证】Dubickas, Bull. London Math. Soc. 38 (2006) Thm 1 与 J. Number Theory 117 (2006) Thm 2：对实数 $\xi\ne0,\eta$ 及有理数 $\alpha=p/q$（$p>q\ge1$，且 $\xi\notin\mathbb Q$ 或 $\alpha\notin\mathbb Z$），$\limsup\{\xi\alpha^n+\eta\}-\liminf\{\xi\alpha^n+\eta\}\ge1/p$；证明对 $\alpha=-p/q$ 也成立 — [Lu–Zheng arXiv:2603.16794](https://arxiv.org/html/2603.16794v2)
- 【已证，未核原文】Dubickas, *Powers of a rational number modulo 1 cannot lie in a small interval*, Acta Arith. 137(3) (2009)：$\{\xi(p/q)^n\}$ 不能全部落在长度严格小于 $1/p$ 的区间；长度恰为 $1/p$ 时是否可能仍是公开问题 — [Bugeaud–Dubickas CR 条目（含后续说明）](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/j.crma.2005.06.007/)；[Lu–Zheng 参考文献表](https://arxiv.org/html/2603.16794v2)
- 【已证】Bugeaud–Dubickas, *Fractional parts of powers and Sturmian words*, C. R. Math. 341 (2005) 69–74：整数底 $b\ge2$，用组合字刻画全部无理 $\xi>0$ 使 $\{\xi b^n\}$ 全落在长度 $1/b$ 的半开或开区间；长度 $<1/b$ 不可能 — [Comptes Rendus](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/j.crma.2005.06.007/)；[Numdam](https://www.numdam.org/item/CRMATH_2005__341_2_69_0)
- 【已证】Lu–Zheng, arXiv:2603.16794（2026-03）Thm 1.1：$r=q/p$ 时 $\limsup-\liminf\{\xi(-p/q)^n+\eta\}\ge(1+r-r^2)/p$，$(3,2)$ 时为 $11/27$。Thm 1.2（序列形式）：对 $0<r<1$ 与任何有界、非最终周期的整数序列 $S$，令 $S_n(x)=\sum_i s_{n+i}x^i$，则 $\limsup S_n(-r)-\liminf S_n(-r)\ge1+r-r^2$，且对所有 $r$ 可取等 — [arXiv:2603.16794v2](https://arxiv.org/html/2603.16794v2)
- 【已证】Lu–Zheng 的方法：令 $x_n=\lfloor\xi(-p/q)^n+\eta\rfloor$，$s_n=-px_n-qx_{n+1}$ 为有界整数序列；用 Dubickas 的 Lemma 1（对 $\alpha=p^2/q^2$）证明 $(s_n)$ 非最终周期；再用 Morse–Hedlund 子字复杂度论证得最优常数 — [arXiv:2603.16794v2](https://arxiv.org/html/2603.16794v2)
- 【已证】Lu–Zheng, *Alternating geometric progressions modulo one and Sturmian words*, Comb. Number Th. 15 (2026) 227–238（arXiv:2603.22045）：整数 $b\ge2$ 时，用 Sturmian 字刻画全部无理 $\xi$ 使 $\{\xi(-b)^n\}$ 落在长度 $b^{-1}+b^{-2}-b^{-3}$ 的区间，即达到极值者恰为 Sturmian 型 — [arXiv:2603.22045](https://arxiv.org/abs/2603.22045)
- 【已证】Dubickas–Mossinghoff, *Lower bounds for Z-numbers*, Math. Comp. 78 (2009)：若 $Z_{3/2}$-数存在，它大于 $2^{57}$ — [AMS](https://www.ams.org/mcom/2009-78-267/S0025-5718-09-02211-X/)
- 【已证，细节未核】Akiyama–Frougny–Sakarovitch, *Powers of rationals modulo 1 and rational base number systems*, Israel J. Math. 168 (2008) 53–91：引入 $p/q$ 有理底表示（从低位向高位逐位计算，每个正整数表示唯一），并应用于 $\{\xi(p/q)^n\}$ 分布（Mahler 问题）。本次抓到的 PDF 抽取文本乱码，具体定理（如 Theorem 3 关于 $[0,1)$ 子集测度的结论）无法逐字核对 — [Springer DOI](https://link.springer.com/doi/10.1007/s11856-008-1056-4)；[Akiyama 预印本](https://www.math.tsukuba.ac.jp/~akiyama/papers/3half_H65fullTH-060406.pdf)
- 【已证，摘要级】Eliahou–Verger-Gaugry, *The number system in rational base 3/2 and the 3x+1 problem*，arXiv:2504.13716（2025，将刊于 C. R. Math.）：指出 3/2 有理底表示的自然问题与 Collatz 函数密切相关；摘要未给循环或进位方面的定理 — [arXiv:2504.13716](https://arxiv.org/abs/2504.13716)
- 【已证】Mahler (1968) 的问题：是否存在 $\xi>0$ 使 $\{\xi(3/2)^n\}\in[0,1/2)$ 对所有 $n$ 成立，至今公开 — [arXiv:2603.16794](https://arxiv.org/html/2603.16794v2)；[MathWorld](https://mathworld.wolfram.com/PowerFractionalParts.html)

### Inferences
- 【推断】结构对应。FLP/Dubickas 的整数部分递推 $qx_{n+1}=px_n+s_n$（$s_n$ 有界）与 carry_energy 的 $2k_{t+1}=a_tk_t+w_t+\kappa_t$ 以及 $2U_{t+1}=a_tU_t-Qe_t$ 同型：乘数为 $3^{w_t}$（而非常数 $p$），“数字” $s_n$ 对应 $w_t+\kappa_t$ 或 $-Qe_t$。“相位 $\{\xi\alpha^n\}$ 落在短区间”对应“$p_t$ 几乎常值”，即 $\mathcal V$ 小。
- 【推断】关键差异。上述所有下界的证明都依赖“舍入产生的数字序列非最终周期”（由 $\xi\notin\mathbb Q$ 或 $\alpha\notin\mathbb Z$ 推出）。在 Collatz 循环中，周期性是前提，数字序列天然是周期的，这一步失效。周期情形下这类方法只给“有理点”，即本项目中的 $G=D$、$Q=1$、$\mathcal H=0$ 情形，恰好就是要排除的对象。所以 FLP 型定理不能直接给出 $\sqrt{\mathcal V}>\eta$。
- 【推断】可借用的部分：(a) Lu–Zheng Thm 1.2 的“序列形式”把问题化为有界整数序列 $S$ 的生成函数在 $x=\pm r$ 处的振幅，与 carry_energy 中的 $U_t$ 递推可以对照，振幅下界对应的子字复杂度论证或许能改写成“若 $e$ 非零则振幅 ≥ 常数”。但这一步仍是带缺陷的方向，与 §2 的双向不等式等价，不独立。(b) 极值结构是 Sturmian 字（Bugeaud–Dubickas、Lu–Zheng），这与本项目中 Christoffel 字为最优/极端的现象一致，提示“最平滑相位”的候选对象恰是 Christoffel 循环本身。
- 【推断】Z-数问题中 Mahler 用到的映射 $g\mapsto(3g+(g\bmod2))/2$ 型递推与 Collatz 型映射相近；这一联系常被提及，但本次检索未找到可引用的原文页面，见 Gaps。

### Gaps
- 未打开 FLP 原文，不确定 1/p 是否最优，也未核对其证明是否给出有限区段（而非 lim sup/lim inf）的定量版本。有限区段版本恰是区段判据 $|p_j-p_i|>4\cdot10^{-12}(j-i)$ 所需要的。
- AFS 2008 的定理逐字内容未能取得（IRIF 站点返回 403，Tsukuba PDF 抽取文本乱码）。
- Mahler Z-数映射与 Collatz 映射对应关系的原始出处未核。

## 问题三：Collatz 专门文献（循环界、平均路径偏差、Sturmian 字）

### Takeaway
已知的循环下界（Simons–de Weger、Hercher）走的是“连分数 + 线性对数型”的路线，控制的是 $\Lambda=S\log2-K\log3$ 与最小元的大小关系，没有“循环偏离平均路径的能量下界”这类结论。2026 年 Fernández–Ibáñez 证明 Christoffel 字在旋转意义下唯一最大化某个控制迭代值的泛函 $C_{\min}$，这是最接近“平衡字最优”的现成结论，但同样是上界/极值型，不给零能量的排除。

### Cited Findings
- 【已证】Simons–de Weger, *Theoretical and computational bounds for m-cycles of the 3n+1-problem*, Acta Arith. 117 (2005) 51–70：$m$-循环（$m$ 个局部极小段）给出非平凡循环 $m\ge68$；更新版本用更大的已验证起始值得到 $m\ge76$ — [geodesic.mathdoc 条目](https://geodesic.mathdoc.fr/articles/10.4064/aa117-1-3)；[Hercher arXiv:2201.00406](https://arxiv.org/pdf/2201.00406v2)
- 【已证】Hercher (J. Integer Seq. 26, 2023)：不存在 $m\le91$ 的 $m$-循环 — [JIS](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)；[arXiv:2201.00406v3](https://arxiv.org/abs/2201.00406v3)
- 【已证】Simons (Math. Comp. 74, 2005) 2-循环：用逼近给出循环比值下界，用 Laurent–Mignotte–Nesterenko 线性对数型给出上界，再检查 $\log_23$ 的渐近分数 — [AMS](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)
- 【二手，需谨慎】NAW 2004 科普文称：$K\ge4$ 时闭合循环要求 $(K+L)/K$ 为 $\log3/\log2$ 的渐近分数 — [NAW 2004](https://www.nieuwarchief.nl/serie5/pdf/naw5-2004-05-3-218.pdf)。该说法是在 $m$-循环特殊设定下的结论，不能作为一般循环的定理引用。
- 【已证】Rozier, *Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding*, Integers 19 (2019)：给出奇偶序列逆变换的新公式；任意周期都存在 2-adic 循环；最终周期序列密度为零 — [arXiv:1805.00133](https://arxiv.org/html/1805.00133v6)
- 【已证，摘要级】Fernández–Ibáñez, *Christoffel words as extremal structures in Collatz dynamics*，arXiv:2607.24844（2026-07）：定义奇偶字上的泛函 $C(d)$（给出迭代值的显式表达）及其旋转最小值 $C_{\min}(d)$；证明在固定长度 $N$、固定 1 的个数 $r$ 的字中，Christoffel 字在旋转意义下是 $C_{\min}$ 的唯一最大者；由此得到循环位置限制及轨道最小元的显式界（具体界未在摘要中给出） — [arXiv:2607.24844](https://arxiv.org/abs/2607.24844)
- 【已证，摘要级】López–Stoll, arXiv:2101.12747（2021）：研究 3x+1 共轭映射 Φ 作为实数级数，发现以 Sturmian 字为奇偶向量时轨道的显著行为 — [arXiv:2101.12747](https://arxiv.org/abs/2101.12747)
- 【已证，摘要级】Rozier–Terracol, *Paradoxical behavior in Collatz sequences*, arXiv:2502.00948：用奇偶向量与 1 的比例，提出与字典序相容的偏序 — [arXiv:2502.00948](https://arxiv.org/pdf/2502.00948v2)
- 【未核，本次未抓取】Tao (2019)，*Almost all orbits of the Collatz map attain almost bounded values*：核心是 Syracuse 随机变量模 $3^n$ 的近似均匀分布 — [arXiv:1909.03562](https://arxiv.org/abs/1909.03562)

### Inferences
- 【推断】Simons–de Weger/Hercher 路线中的“循环比值下界”是对 $\Lambda$ 的下界（线性对数型），对应本项目中“$D$ 与 $\Lambda$ 的大小”，而不是对相位能量的下界。项目参数 $(S,K)=3(a,b)$ 已在这类连分数框架内选定，故这些结果不能补上 𝒱 的缺口。
- 【推断】Fernández–Ibáñez 的极值结论若其 $C(d)$ 与 carry_energy 的 $M_t$ 或 $\sum_t 3^{h_t}$ 型量相同，则“Christoffel 唯一最大化”可用来证明非 Christoffel 字的相位偏离某个上界；但它只排序字，不给单个字上的整数舍入下界。值得读全文核对 $C(d)$ 的定义。
- 【推断】Tao 的方法是概率/平均意义的均匀分布，无法用于单个特定循环。

### Gaps
- 未找到 Belaga、Eliahou 关于“循环偏离平均路径”的定量下界文献；本次检索没有发现此类结论。
- Fernández–Ibáñez 的 $C(d)$ 公式与最小元界本次未取得（摘要页未给出）。

## 问题四：平衡字（Sturmian/Christoffel）的刚性与计数

### Takeaway
标准结论是：有限字平衡（任意两段等长因子中 1 的个数差 ≤1）当且仅当其前缀和与直线 $tK/S$ 的偏差落在宽度 <1 的带内；对互素 $(S,K)$，这样的循环字恰为 Christoffel 字的共轭类（1 个）。宽度 $W>1$ 的计数与刚性结论本次没有找到可直接引用的定理。

### Cited Findings
- 【已证】对每对正整数有唯一的下、上 Christoffel 字，编码欧氏线段的数字逼近 — [De Luca–Fici arXiv:2211.09417](https://arxiv.org/html/2211.09417v3)
- 【已证，摘要级】Fernández–Ibáñez 2026 把 Collatz 奇偶结构与平衡字经典理论联系，Christoffel 字为旋转意义下唯一的极值 — [arXiv:2607.24844](https://arxiv.org/abs/2607.24844)
- 【已证】Morse–Hedlund (1938/1940) 的 Sturmian 轨道理论（子字复杂度 $n+1$）是 Lu–Zheng 证明的核心引理来源 — [Lu–Zheng 参考文献表](https://arxiv.org/html/2603.16794v2)

### Inferences
- 【推断】本项目条件 $W\le2$ 允许非 Christoffel 字。高度范围 ≤W 的循环字个数对固定 W 是可计算的组合量（可用转移矩阵或“带内格路”计数），但本次检索未找到现成公式；这与 Bugeaud–Dubickas/Lu–Zheng 的“极值即 Sturmian”现象一致：区间长度达到下界时字被迫是 Sturmian，宽度放大后字族迅速变大。
- 【推断】对 𝒱 下界的策略建议：(1) 先在 Christoffel 字（唯一的 $W<1$ 情形）上证明 $\sqrt{\mathcal V}>\eta$，此时 $H_t$ 只取两值，$p_t$ 的变化由舍入到模 6 类的周期序列决定，问题退化为 Lu–Zheng Thm 1.2 型的“周期整数序列生成函数振幅”；(2) 再用 Fernández–Ibáñez 型极值排序把一般字的相位与 Christoffel 字比较。两步都需要新证明，文献只提供框架。

### Gaps
- 未找到“前缀和偏差 ≤W 的循环二元字计数”或“偏差 ≤W 则与 Christoffel 字 Hamming 距离有界”的定理出处。
- 未找到 Brox 等人关于 Collatz 与 Sturmian 字的文献；检索无结果，不能确认存在。
