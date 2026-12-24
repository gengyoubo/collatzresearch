# 动力系统方法与谱方法能否排除 3x+1 的非平凡循环（按 $a,b,c$ 三层拆分）

记号：$T_{a,c}(x)=x/2$（$x$ 偶），$T_{a,c}(x)=ax+c$ 或加速版 $(ax+c)/2$（$x$ 奇），$a,c$ 奇。$b$（符号）统一处理为 $c$ 可取负。对一个 $K$ 奇步、$S$ 偶步的字 $w$：$D=2^S-a^K$，$C=C_a(w)$，循环点 $x=cC/D$。标注：【证】完整证明（自证或经典），【算】有范围的计算，【猜】启发式。数值脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/m7d/dyn_spec.py`（`python -I` 运行）。

**总判断（一句话）：** 动力系统与谱方法落入一个**二分法**：定义在 $\mathbb Z_2$ 或 $\mathbb Z_{(2)}=\mathbb Q\cap\mathbb Z_2$ 上的一切共轭不变量对 $c$（含符号）和对奇数 $a$ **完全盲**【证】；定义在 $\mathbb Z$ 上、能看见 $c$ 的那些算子（仿射特征向量、模 $D$ 平移、Koopman 不变函数、Berg–Meinardus 函数方程、Siegel 的 $(p,q)$-adic Wiener–Tauberian 判据）则**逐字等价于**整数性条件 $D\mid cC$ 或循环本身【证】。没有哪一个落在两者之间。结论：**不可行**（作为排除工具）；只能作为重述或作为"必须用到哪些非动力学信息"的诊断。

## 问题一：2-adic 动力学（与移位共轭、保测、遍历）对 $c$ 和符号是否盲？

### Takeaway
完全盲，而且比预想更强：对任意奇 $a$、奇 $c$（含负），$(\mathbb Z_2,T_{a,c},\text{Haar})$ 都与同一个 $(\tfrac12,\tfrac12)$-Bernoulli 单边移位共轭，所以 $a$、$b$、$c$ 三层在 2-adic 层面**全部不可见**【证】。

### Cited Findings
- Lagarias 1985 证明 3x+1 映射延拓到 $\mathbb Z_2$ 后与单边移位共轭，$\Phi\circ S\circ\Phi^{-1}=T$；Bernstein–Lagarias 1996 进一步指出 $T$ 保持 2-adic Haar 测度、强混合，并与移位**度量共轭**，因此是 Bernoulli 的 — [Bernstein–Lagarias, The 3x+1 conjugacy map (Canad. J. Math. 1996)](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)；[Lagarias 注释书目 I](https://www.arxiv.org/pdf/math/0309224v6)
- 共轭映射 $\Phi$ 在 $\mathbb Z/2^n$ 上诱导置换；$n\ge6$ 时其阶为 $2^{n-4}$；"周期性猜想"（$\Phi$ 把 $\mathbb Q\cap\mathbb Z_2$ 映到自身）蕴含无发散轨道，"不动点猜想"说 $\Phi$ 恰有两个奇不动点——两者都**不是**关于循环的陈述 — [Bernstein–Lagarias](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)；[Yazinski, arXiv:1102.5547](https://arxiv.org/pdf/1102.5547)
- 每个无穷 0-1 序列恰是一个 2-adic 整数的奇偶序列 — [Rozier, arXiv:1805.00133](https://arxiv.org/pdf/1805.00133)
- 【证，自证，初等】**标度共轭**：$c$ 奇时 $M_c(x)=cx$ 是 $\mathbb Z_2$ 的保 Haar 测度的同胚（$c$ 是 2-adic 单位），且 $cx\equiv x\pmod 2$，故 $T_{a,c}\circ M_c=M_c\circ T_{a,1}$。$c=-1$ 时即"符号层"。所以 $\Phi_{a,c}=M_c\circ\Phi_{a,1}$。
- 【证，标准论证】对任意奇 $a,c$，长度 $n$ 的奇偶向量映射 $Q_n:\mathbb Z/2^n\to\{0,1\}^n$ 是双射（Lagarias 的论证不依赖 $a=3$）。【算】对 $(a,c)\in\{(3,1),(3,-1),(3,5),(3,13),(5,1),(181,1),(3,9)\}$、$n=12$ 逐一验证为双射。因此 $T_{a,c}$ 在 $\mathbb Z_2$ 上都与同一移位共轭——**连乘数 $a$ 也看不见**。

### Inferences
- 2-adic 遍历论的一切不变量（熵 $\log2$、混合性、谱型、周期点个数）对全部奇 $(a,c)$ 取同一值。所以不存在"在 $\mathbb Z_2$ 上定义、共轭不变、且排除 3x+1 循环"的判据：它会同时排除 $5x+1$ 的 $\{13,33,83\}$、$3x-1$ 的 $\{5,7\}$、$3x+13$ 的 131 循环等全部障碍集循环。
- 能区分 $c$ 的唯一结构是**格 $\mathbb Z\subset\mathbb Z_2$ 的位置**：$M_c$ 不保持 $\mathbb Z$（像是 $c\mathbb Z$）。这已经是算术信息而非动力学信息。

### Gaps
- 未取得 Lagarias 1985 原文（只经 Bernstein–Lagarias 与书目转引）；"任意奇 $a$ 的 $Q_n$ 双射"在文献中的首次出处未核实（论证本身是标准的）。

## 问题二：整数动力学的不变量——乘积公式、Lyapunov/漂移、Tao 2019

### Takeaway
乘积公式 $\prod_j(a+c/x_j)=2^S$ 是标度不变且符号对称的**恒等式**，每个障碍集循环都满足它；它的作用是让搜索有限（$x_{\min}\le c/(2^{S/K}-a)$），不是排除【证】。漂移/随机模型对 $c$ 盲。Tao 定理在逻辑上与任意多（有限个）非平凡循环**相容**，不只是"循环密度为零"那么简单【证】。

### Cited Findings
- Tao：对任意 $f(N)\to\infty$，对数密度意义下几乎所有 $N$ 满足 $\mathrm{Colmin}(N)<f(N)$；Tao 指出把它加强为"几乎所有 $N$ 的轨道最小值被一个常数界住"大概与完整猜想几乎一样难 — [Tao, arXiv:1909.03562 (Forum Math. Pi 2022)](https://arxiv.org/pdf/1909.03562)
- Gonçalves–Greenfeld–Madrid 把 Tao 的结果推广到一类广义 Collatz 映射 — [arXiv:2111.06170](https://arxiv.org/pdf/2111.06170)
- Kontorovich–Lagarias 的随机模型用于 3x+1 与 5x+1；5x+1 的模型预测几乎所有轨道发散，而 5x+1 有真实循环 — [Kontorovich–Lagarias, Stochastic models for the 3x+1 and 5x+1 problems, arXiv:0910.1944](https://arxiv.org/pdf/0910.1944)（仅读到标题/书目层面）
- 乘积公式与由它得到的 $x_{\min}$ 界、以及 Belaga 的 $\mathrm{prg}\le d/(2^{l/k}-3)$：见 [混合整除条件报告](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md)

### Inferences
- 【证】**Tao 与循环相容的精确理由**：若存在最小元为 $m$ 的非平凡循环，其吸引域里每个 $N$ 都有 $\mathrm{Colmin}(N)\le m$，而 $m\le f(N)$ 对大 $N$ 成立——吸引域里的点**满足** Tao 的结论。所以 Tao 型定理（"几乎所有轨道降到 $f(N)$ 以下"）根本不区分"降到 1"与"降到另一个循环"；它的对数密度例外集也与此无关。要排除循环需要"降到某个**固定**常数以下且该区间已验证"，那正是 Tao 说的难题。
- 【算】实例：$3x+5$ 在 $1\le x\le20000$ 内的吸引域分布为 最小元 1:2836, 5:4000, 19:9740, 23:1856, 187:694, 347:823，另 51 个超出 $10^7$ 截断；$3x+13$ 有 10 个吸引子，131 循环吸引 5084 个。这些映射几乎所有轨道都"几乎有界"，却有多个循环且各自吸引正比例起点。任何 Tao 型论证的输出都与之相容。
- 漂移 $\mathbb E\log(\text{乘子})=\tfrac12\log\tfrac34<0$ 对所有 $c$ 相同（因为由 2-adic Haar 测度计算，见问题一），所以对 $c$ 盲；$5x+1$ 的正漂移不阻止循环，3x+1 的负漂移也不能推出无循环。循环自身的 Lyapunov 指数恒为 $\tfrac1S\log\prod(a+c/x_j)/2^S=0$，对所有循环都一样。
- 乘积公式在 $x\mapsto\lambda x,\ c\mapsto\lambda c$ 下不变，在 $(x,c)\mapsto(-x,-c)$ 下不变：用到了 $a$ 层，但对 $b,c$ 只通过比值 $c/x_j$ 进入——正是"标度障碍"的形状。

### Gaps
- GGM 推广所覆盖的具体映射类（是否含 $3x+d$）未核对原文。

## 问题三：拓扑/符号不变量——Artin–Mazur zeta、周期点计数、Lefschetz

### Takeaway
在 $\mathbb Z_2$ 上，$\#\mathrm{Fix}(T^n)=2^n$，$\zeta(z)=1/(1-2z)$，对所有 $(a,c)$ 相同【证+算】。在 $\mathbb Z$ 上的 zeta 就是循环的生成函数，"3x+1 只有平凡循环"等价于它等于平凡值——是重述而非工具【证】。

### Cited Findings
- 移位共轭见问题一 — [Bernstein–Lagarias](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)
- 【算】对 $(3,1),(3,-1),(3,5),(3,13),(5,1)$、$n\le14$，所有 $2^n$ 个字的周期点 $x=\beta/(1-\alpha)$ 都有奇分母（即在 $\mathbb Z_{(2)}$ 中），与"$\mathbb Z_2$ 上周期点全为有理数"一致。$\mathbb Z$ 上（含负数、去掉 0）的整周期点个数 $n=1..14$：
  - $3x+1$：1,3,4,3,1,6,1,3,4,3,12,6,1,3
  - $3x-1$：**完全相同**（$x\mapsto-x$ 在 $\mathbb Z$ 上共轭）
  - $3x+5$：1,3,7,3,11,9,1,3,7,13,12,9,1,3
  - $3x+13$：1,3,4,7,1,6,1,63,4,3,12,10,1,3（$n=8$ 的 63 即 $13=2^8-3^5$ 的满载）
  - $5x+1$：0,2,0,2,5,2,14,2,0,7,0,2,0,16

### Inferences
- 【证】在 $\mathbb Z_{(2)}$ 上 $M_c$ 也是双射，所以有理周期点的计数同样对 $c$ 盲。只有整周期点计数看得见 $c$，而它就是"数满足 $D\mid cC$ 的字"。
- 【证】**符号层在 $\mathbb Z$ 上也看不见**：$x\mapsto-x$ 把 $T_{a,c}$ 共轭到 $T_{a,-c}$，故 $3x+1$ 与 $3x-1$ 在 $\mathbb Z$ 上的周期点计数完全一样（见上表）。3x+1 的正数部分与 $3x-1$ 的正数部分（含 $\{5,7\}$ 和 17-循环）的差别**只**来自 $\mathbb Z$ 的序（正负号），即阿基米德位置。任何不使用"正"这一信息的 $\mathbb Z$ 上共轭不变量都会被 $3x-1$ 循环击破。
- Lefschetz 型公式需要流形/上同调结构；$\mathbb Z_2$ 是 Cantor 集，其"Lefschetz 数"就是 $2^n$，无信息；$\mathbb Z$ 是离散的，没有非平凡拓扑。【判断】此路无内容。

### Gaps
- 未找到研究"$\mathbb Z$ 上 $T_{a,c}$ 的 Artin–Mazur zeta 是否有理"的文献；若循环有限，它是 $\prod(1-z^{L_i})^{-1}$，有理性等价于循环有限——与 Belaga–Mignotte 等有限性结果同级，与存在性无关。

## 问题四：循环在映射之间的转移（$x\mapsto cx$）

### Takeaway
$3x+c$ 的整数循环 $\leftrightarrow$ $3x+1$ 的分母整除 $c$ 的有理循环，是精确双射【证】。这正是 Lagarias 1990 有理循环理论；它把"哪个 $c$ 有循环"转成"3x+1 的有理循环的分母是多少"，对 $c=1$ 恰好要求分母为 1——即整数性本身。

### Cited Findings
- Lagarias 1990 有理循环、以及"每个字 $w$ 认领一个本原 $c(w)=D/\gcd(D,C)$" — [Lagarias 1990, Acta Arith. 56](https://eudml.org/doc/206298)；[混合整除条件报告](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md)
- 【算】标度检查：字 $w=(1,1,0,1,0,0,1,0)$ 的周期点满足 $x_{3x+5}=5x_{3x+1}$、$x_{3x-1}=-x_{3x+1}$（脚本输出 True, True）。

### Inferences
- 转移是共轭，所以它只能**搬运**循环，不能创造或消灭；对 3x+1 而言，所有其他 $c$ 的循环都是 3x+1 的有理循环。于是"非平凡循环不存在"⟺"3x+1 的非平凡有理周期点都不是整数"，这就是 $D\nmid C$——没有新约束。

### Gaps
- 无。

## 问题五：Conway 不可判定性对"统一方法"的限制

### Takeaway
Conway 1972 证明一般（任意模数）广义 Collatz 函数的某些迭代问题不可判定；Kurtz–Simon 2007 证明广义 Collatz 问题是 $\Pi^0_2$-完全的；两者都**不**适用于 $3x+1$ 本身，也不适用于模 2 的 $ax+c$ 族【证，文献】。它排除的是"对所有广义 Collatz 映射一致有效的判定方法"，而不是专门针对 $a=3,c=1$ 的论证。

### Cited Findings
- Conway, "Unpredictable Iterations"（1972 Boulder 数论会议，49–52 页）用广义 Collatz 函数模拟 Minsky 机 — [Lagarias 注释书目 II](https://arxiv.org/pdf/math/0608208)；[bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Problem)
- Kurtz–Simon (TAMC 2007)：广义 Collatz 问题不可判定（$\Pi^0_2$-完全），"该证明不能用于原始 Collatz 猜想" — [Undecidable problems: a sampler, arXiv:1204.0299](https://arxiv.org/pdf/1204.0299)；[bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Function)

### Inferences
- 对固定 $(a,c,K)$，乘积公式使循环搜索有限，因此"$T_{a,c}$ 有 $K$ 奇步非平凡循环"是**可判定**的【证】。Conway 型障碍只针对无界 $K$ 加上任意模数的统一问题。
- 推论（启发式）：一个对全部 $(a,b,c)$ 统一的动力学判据不可能存在于任意模数的世界里；但模 2 的 $ax+c$ 族的"是否有非平凡循环"是否可判定，**未知**。

### Gaps
- 未找到关于"模 2 的 $ax+c$ 族循环问题"可判定性的结果。

## 问题六：谱方法 I——$\mathbb Z_2$、$\mathbb Z/2^n$ 上的转移（Perron–Frobenius）算子

### Takeaway
加速映射的转移算子 $Pf(x)=\tfrac12 f(2x)+\tfrac12 f\big((2x-c)/a\big)$ 在 $L^2(\mathbb Z_2)$ 上与 Bernoulli 移位的转移算子酉等价：特征值 1 单重，其余为可数重 Lebesgue 谱，**与 $(a,c)$ 无关**【证】。不存在"在 $\mathbb Z_2$ 上没有满足条件的特征空间"这种可区分 $c=1$ 的陈述。

### Cited Findings
- 度量共轭到移位（Bernoulli）— [Bernstein–Lagarias](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)
- 【证】由问题一的共轭 $\Phi_{a,c}$（保 Haar），$P_{a,c}=U_\Phi P_{\text{shift}}U_\Phi^{-1}$。

### Inferences
- 在 $\mathbb Z/2^n$ 上，$T$ 本身没有良定义（除以 2 丢最高位），能良定义的是奇偶向量双射 $Q_n$ 与 $\Phi\bmod 2^n$；它们依赖于 $c\bmod 2^n$，但关系 $Q_{n,c}=Q_{n,1}\circ M_c^{-1}$ 说明差别只是坐标变换。Bernstein–Lagarias 的阶 $2^{n-4}$ 等结构关于的是 $\Phi$ 而不是整数循环。
- 任何"有限 2-adic 精度"的谱都无法区分循环与非循环：每个长度-$n$ 字在 $\mathbb Z_2$ 都有周期点（$2^n$ 个），整数性在任何有限 2-adic 精度下都看不见（它是关于分母的全局条件）。

### Gaps
- 未查到有人把 $P$ 限制到 $\mathbb Z$ 的某种 Banach 空间并研究其点谱。

## 问题七：谱方法 II——"特征向量就是循环"的算子（仿射回映、模 $D$ 平移）

### Takeaway
沿字 $w$ 的回映 $x\mapsto(a^Kx+cC)/2^S$ 可线性化为 $M_w=\begin{pmatrix}a^K&C\\0&2^S\end{pmatrix}$ 作用于 $(x,c)^\top$：循环 $\Leftrightarrow$ $(x,c)$ 是特征值 $2^S$ 的整特征向量。特征线恒为 $\mathbb Q(C,D)$，原始整向量为 $(C,D)/g$；$c=\pm1$ 有循环 $\Leftrightarrow D/g=\pm1$——逐字就是混合整除条件【证】。在 $\mathbb Z/|D|$ 上，由于 $2^S\equiv a^K$，回映变成**平移** $x\mapsto x+cC\cdot2^{-S}$；其置换矩阵特征值 1 的重数为 $\gcd(D,cC)$，循环 $\Leftrightarrow$ 重数 $=|D|$ $\Leftrightarrow$ 算子为恒等【证】。这是用户所说的"没有满足条件的特征空间"的最干净实现，但它就是整数性本身。

### Cited Findings
- 【算】重数检查（脚本第 3 部分）：$3x-1$ $\{5,7\}$：$D=-1$，重数 1/1（循环）；$5x+1$ $\{13,33,83\}$：$D=3$，3/3；$181x+1$ $\{27,611\}$：$D=7$，7/7；**同一个字** $w=(1,1,1,1,4)$（$S=8,K=5,D=13$）：$3x+1$ 重数 1/13（无循环），$3x+13$ 重数 13/13（循环）。
- 循环与 $D\mid cC$ 的等价 — [混合整除条件报告](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md)；[Kaneda 2015](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)

### Inferences
- 三层使用：特征值 $a^K/2^S$（或 $2^S$）只用 $a$ 层，对 $b,c$ 盲；特征向量的第二坐标就是 $c$，因此 $c$ 层**以且仅以**"特征线上整点的 $c$ 坐标"出现；符号 $b$ 是该坐标的符号。
- 重数 $\gcd(D,cC)$ 对 $c=1$ 化为 $\gcd(D,C)$：要证无循环，需对每个非平凡字证 $\gcd(D,C)<|D|$，即 $D\nmid C$——这是 Steiner/Simons–de Weger 链的起点，谱语言没有添加任何杠杆。
- 改用 $\mathbb Z[1/2]$-模、$\mathbb Z[1/a]$-模或 $\ell^2(\mathbb Z)$ 编码整数性：$\mathbb Z[1/2]$ 中 $D$ 仍是非单位（奇），条件不变；$\mathbb Z[1/a]$ 中同理；若对 $D$ 的素因子取局部化则条件消失。所以"整数性"恰好是"在 $D$ 的素因子处局部整"——是 $D$ 的素因子处的 $p$-adic 条件，不是谱条件。

### Gaps
- 无。

## 问题八：谱方法 III——Koopman 不变函数、Berg–Meinardus 函数方程、Opfer 2011、Siegel 的 $(p,q)$-adic 谱

### Takeaway
Koopman 算子 $Uf=f\circ T$ 在 $\mathbb Z_{>0}$ 上的（有界）不变函数空间维数 = 吸引子个数（循环 + 发散类）；Collatz ⟺ 维数为 1【证，平凡】。Berg–Meinardus 把它写成单位圆盘上全纯函数的函数方程，Collatz ⟺ 解空间只有平凡解；Opfer 2011 声称算出该核并证明猜想，后自行撤回。Siegel 的 Wiener–Tauberian 判据是最精致的谱重述。三者都是**等价重述**，都没有排除任何循环。

### Cited Findings
- Berg–Meinardus, "The 3n+1 Collatz problem and functional equations", Rostock. Math. Kolloq. 48 (1995) 11–18，给出 Collatz 猜想的两个解析版本（来自其 1994 年 Results Math. 文章）— [Rostock 摘要页](https://www.math.uni-rostock.de/math/pub/romako/heft48/berg2.html)
- Berg–Meinardus 证明 Collatz 猜想等价于：某齐次函数方程在单位圆盘上的全纯解只有常数加 $z/(1-z)$ 的倍数 — 经 [arXiv:2111.07882（代数数域上的 Collatz 型函数方程）](https://arxiv.org/pdf/2111.07882) 转述（原文未读）
- Opfer 2011（Hamburger Beiträge 2011-09，"An analytic approach to the Collatz 3n+1 problem"）把 Berg–Meinardus 方程改写为两个线性算子，声称其公共解空间二维；未经同行评审，后撤回，作者附注称第 11 页关于"顶点恰好覆盖全部偶数一次"的论证不完整 — [i-programmer 2011-06-04](https://www.i-programmer.info/news/112-theory/2525-collatz-conjecture-proved.html)（只说"发现缺陷、已撤回"）；附注内容经搜索摘要转述，见 [Scribd 存档](https://www.scribd.com/document/410797215/hbam2011-09-pdf)（未直接读取，可信度中等）
- Siegel：对 Collatz 型映射 $H$ 构造 $\chi_H:\mathbb Z_p\to\mathbb Z_q$；非零整数 $x$ 是周期点 ⟺ 存在不是非负整数的有理 $p$-adic $z$ 使 $\chi_H(z)=x$；借助 $(p,q)$-adic Wiener–Tauberian 定理，"$x$ 是否为周期点"本质上等价于 $\widehat{\chi_H-x}$ 的平移张成是否在某非阿基米德函数空间中稠密；摘要未声称排除任何循环 — [Siegel, arXiv:2412.02902（博士论文）](https://arxiv.org/abs/2412.02902)；[Siegel Part I, arXiv:2007.15936](https://arxiv.org/abs/2007.15936)

### Inferences
- 【算】Koopman 维数实例（$1\le x\le20000$）：$3x+1$ 只见吸引子 1；$3x+5$ 见 6 个循环（含非本原的 $\{5,\dots\}=5\cdot\{1,\dots\}$）；$3x+13$ 见 10 个；$5x+1$ 见 3 个循环且 18895 个起点超出 $10^7$。对 $ax+c$ 的 Berg–Meinardus 类比方程 $f(2n)=f(n)$、$f(2n+1)=f\big(an+\tfrac{a+c}2\big)$，每个吸引域的指示函数的生成函数都是一个独立解，所以 $3x+5$ 的解空间至少 6 维。任何声称"解空间极小"的证明若不显式用到 $c=1$，就会对 $3x+5$、$3x+13$ 给出错误结论——这是检验 Opfer 型论证的现成方法。
- Opfer 缺口的位置（"覆盖全部偶数"）正是整数格 $\mathbb Z$ 进入论证的地方：函数方程中 $c$ 只通过下标 $an+(a+c)/2$ 出现，如何保证所有正整数都被"恰好一次"连到 1 就是 Collatz 本身。【猜】缺口不是偶然的技术性失误，而是二分法的必然：解析部分对 $c$ 不敏感，组合部分等价于原问题。
- Siegel 的 $\chi_H$ 对 $ax+c$ 满足 $\chi_{a,c}=c\,\chi_{a,1}$（由标度共轭，推断），其周期点判据等价于 Lagarias 有理循环：$\chi_{a,1}(z)=x/c$ 且 $z$ 有理。稠密性判据把整数性换成"Fourier 平移张成是否稠密"——仍是等价重述。
- 三层使用：Koopman/BM 方程通过整数下标使用 $c$（看得见 $c$，故不盲），但只以等价方式使用；对 $b$，正整数上的方程区分 $3x+1$ 与 $3x-1$（用到了序），这一点是它比 2-adic 方法多出的唯一信息。

### Gaps
- 未读到 Berg–Meinardus 1994 原文的精确方程，也未读到 Opfer 撤回附注原文。Wirsching 的 LNM 1681（《The Dynamical System Generated by the 3n+1 Function》）未检索到可引用的具体陈述，未纳入。

## 问题九：逐项判决与击破它们的反例

### Takeaway
所有方法要么对 $c$/符号盲（被障碍集任一循环击破），要么等价于 $D\nmid C$（不可行但无害）。能区分 3x+1 的信息只有两样：**格 $\mathbb Z\subset\mathbb Z_{(2)}$**（区分 $c$）和 **$\mathbb Z$ 的序**（区分 $\pm c$）。这两样都不是共轭不变量，所以本质上是算术与阿基米德信息——回到 Baker/Steiner/Simons–de Weger 的路线。

### Cited Findings
- 障碍集来源：[混合整除条件报告](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md)；[跨层联合不等式报告](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/跨层联合不等式/report.md)
- Hercher 已排除 $m\le91$ 的 $m$-循环 — [Hercher, JIS 26](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)

| 方法 | 用到的层 | 判决 | 击破的反例 / 等价对象 |
|---|---|---|---|
| 2-adic 共轭、保测、遍历、混合、熵 | 无（$a,b,c$ 全盲） | 不可行【证】 | 任一障碍集循环（$5x+1$、$181x+1$、$3x-1$、$3x+13$…）；$\mathbb Z_2$ 上 $T_{a,c}\cong$ 移位 |
| $\mathbb Z_{(2)}$ 有理周期点计数 / zeta | 无（$x\mapsto cx$ 共轭） | 不可行【证】 | $3x+13$ 131 循环（= 3x+1 分母 13 的有理循环） |
| 乘积公式、Lyapunov、漂移 | $a$；$c$ 仅经 $c/x$ | 部分可行：给出有限搜索界，不排除【证】 | 所有障碍集循环都满足该恒等式；F3（$c=9$） |
| Tao 型几乎所有定理 | $a$（漂移）；对 $c$ 盲 | 不可行，逻辑上与循环相容【证】 | $3x+5$：多吸引子各占正比例，仍"几乎有界" |
| $\mathbb Z$ 上 Artin–Mazur zeta / 周期点计数 | $a,c$；对 $b$ 盲 | 等价于原问题【证】 | $3x-1$ 与 $3x+1$ 计数完全相同（$x\mapsto -x$） |
| 循环转移 $x\mapsto cx$ | $c$ | 等价（Lagarias 有理循环）【证】 | — |
| Conway / Kurtz–Simon | — | 只限制"跨任意模数的统一方法"【证，文献】 | 不适用于固定 $(a,c)$ |
| $\mathbb Z_2$ 上转移算子谱 | 无 | 不可行【证】 | 谱对所有 $(a,c)$ 相同 |
| 仿射特征向量 $M_w$、模 $D$ 平移谱 | $a$（特征值）、$c$（特征向量坐标） | 等价于 $D\mid cC$【证】 | 同一字：3x+1 重数 1/13，3x+13 重数 13/13 |
| Koopman / Berg–Meinardus / Opfer | $a,c$，及序（$b$） | 等价；Opfer 证明有缺口已撤回 | $3x+5$ 解空间 $\ge6$ 维：不用 $c=1$ 的论证必错 |
| Siegel $(p,q)$-adic Wiener–Tauberian | $a$；$c$ 经标度 | 等价重述，未排除循环 | — |

### Inferences
- 【证，二分法】设 $I$ 是从 $(X,T_{a,c})$ 构造、在共轭下不变的量。若 $X=\mathbb Z_2$ 或 $\mathbb Z_{(2)}$，则 $I$ 与 $c$ 无关（$M_c$ 共轭）；$X=\mathbb Z_2$ 时还与 $a$ 无关。若 $X=\mathbb Z$，则 $I(T_{a,c})=I(T_{a,-c})$（$x\mapsto-x$）。因此任何"排除 3x+1 正循环"的共轭不变量判据，或在 $\mathbb Z_{(2)}$ 上会排除 $3x+13$ 的 131 循环（矛盾），或在 $\mathbb Z$ 上会排除 3x+1 的负循环 $\{-5,-7\}$、$-17$-循环（矛盾）。可行的判据必须**同时**使用 $\mathbb Z$ 的格结构和正性，而它们不是动力学不变量。
- 推论：在"标度障碍"之外，这里新得到的是"**序障碍**"——$\mathbb Z$ 上的一切共轭不变量对符号层盲，正好由 $3x-1$ 的两条循环见证。今后的谱/动力学判据应先确认它显式依赖正性（例如通过阿基米德大小 $x_{\min}\le c/(2^{S/K}-a)$），否则必被 $3x-1$ 击破。
- 唯一"部分可行"的东西是乘积公式给出的有限性（对固定 $K$ 的可判定性），它属于算术 + 阿基米德的混合，不属于纯动力学。

### Gaps
- 未找到文献明确陈述"$\mathbb Z_2$ 上 $T_{a,c}$ 对所有奇 $a,c$ 共轭"（本笔记给出初等证明与计算验证）。未找到任何在 2026 年 12 月前用谱方法排除 3x+1 非平凡循环的已发表结果；按本笔记的二分法，预期也不会有纯谱方法的结果。
