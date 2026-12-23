# 移位副本之间次序反转（crossing）次数下界：文献调研

背景：[order_reversal.md](../比例移位的次序反转/order_reversal.md) 中，最小周期 $3a$、奇步 $3b$ 的假想正循环，三行 $Y_i(t)=3^{-h_{t+ia}}x_{t+ia}$ 每列严格全序，过 $a$ 列后置换一个三循环，故至少 2 次两两反转；反转只在 $Y=9X+2$（或宽度更大时 $9X+1$ 等）发生。问题：反转数能否被迫随 $a$ 增长。调研日期 2026-12-23。工具调用约 15 次，部分原始论文（Angenent 1988/1990 为扫描版、Jenkinson–Zamboni 2004 付费）未能读到全文，相关条目已标明。

## 问题一：圆映射/扭转映射理论（Birkhoff 序、Angenent 交叉数、Matano 零点数）能否给出交叉次数下界

### Takeaway
扭转映射理论把"移位副本互不交叉"（Birkhoff/良序轨道）与零熵、极小化轨道联系起来，非 Birkhoff 轨道迫使正熵；但我没有找到任何"非 Birkhoff 周期轨道的交叉数随周期增长"的定理。Matano/Angenent 的零点数不增性是沿**梯度流（时间）**的，不是沿轨道下标的，且依赖映射的单调性，而 Collatz 的反转恰恰来自奇偶分支的非单调性，因此不能直接套用。

### Cited Findings
- Petrisor 定义：周期轨道良序当且仅当其序列与所有移位 $\tau_{ij}\mathbf x$ 可比较（$\mathbf x\le\tau_{ij}\mathbf x$ 或反之）；良序 $(p,q)$ 轨道称 Birkhoff 轨道，否则称 non-Birkhoff；Aubry 图中两序列可比较当且仅当图不相交。 — [Petrisor, Twist number and order properties of periodic orbits, arXiv:1105.4404](https://arxiv.org/abs/1105.4404)
- 同文：Aubry–Mather 理论中非退化极小化与相应 mini-max $(p,q)$ 轨道是良序的，极小化轨道扭转数为 0；正扭转映射的 $(p,q)$ 轨道扭转数下界为 $-q/2$（这是扭转数的界，不是交叉数的界）。 — [arXiv:1105.4404](https://ar5iv.arxiv.org/html/1105.4404)
- 同文明确：扭转数不是良序的充分判据，存在扭转数为 0 的坏序 (3,5) 轨道；该文不讨论交叉数或 lap number，也不给非 Birkhoff 轨道交叉数下界。 — [arXiv:1105.4404](https://ar5iv.arxiv.org/html/1105.4404)
- Angenent 1990（ETDS 10）给出单调递推关系的正熵判据；转述称：若 $h_{top}=0$，则每个 $\gcd(p,q)=1$ 的 $(p,q)$ 型周期轨道必为 Birkhoff 轨道（归功于 Boyland）。逆否：互素型非 Birkhoff 周期轨道 ⇒ 正熵。 — [Angenent, Monotone recurrence relations, their Birkhoff orbits and topological entropy（PDF 为扫描件，内容据检索摘要）](https://doi.org/10.1017/S014338570000537X)
- 非 Birkhoff 周期轨道悬挂后形成非平凡辫；扭转映射若有某转数的周期轨道，则也有该转数的 Birkhoff 轨道。 — [Boyland, A topological version of a theorem of Mather on twist maps, ETDS](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/311D61A49F57746E56D6AAD6F8BE5A13/S0143385700002662a.pdf/a-topological-version-of-a-theorem-of-mather-on-twist-maps.pdf)
- Angenent 与 Boyland–Hall：某转数处无本质不变圆 ⇒ $h_{top}>0$，但这些拓扑证明不给熵的定量下界。 — [arXiv:1703.01815](https://arxiv.org/pdf/1703.01815)
- Angenent 1988 用 Conley–Zehnder Morse 理论构造具有指定振荡行为（oscillation）的周期轨道；其参考文献引用 Matano 的 lap-number 不增性。 — [Angenent, The periodic orbits of an area preserving twist map, CMP 115 (1988)](https://doi.org/10.1007/BF01218016)
- Matano 1982：一维半线性抛物方程解的 lap number 不增；零点数作为整数值离散 Lyapunov 函数沿时间不增。 — [Fiedler, Discrete Ljapunov functionals and ω-limit sets, M2AN 1989](https://numdam.org/item/M2AN_1989__23_3_415_0/)；[arXiv:1501.06258（零点数论证综述性使用）](https://arxiv.org/pdf/1501.06258)

### Inferences
- **结构对应（推断）**：Collatz 归一化后，同奇偶的两行一步后次序保持（order_reversal.md 证明二），即"单调分支不产生交叉"，这与 Poincaré 的"单调提升保持循环序"同源；反转完全来自两行奇偶不同（或宽差 $g=2$ 时的特殊算术）。圆映射文献中，非单调度一映射才可能有非扭转轨道，这与此一致，但文献只给"存在/熵"层面的结论。
- **零点数不能直接用**：Matano/Angenent 的不增性需要 (i) 沿一个连续时间参数，(ii) 方程的单调（合作）结构。若把 $d(t)=Y_1(t)-Y_0(t)$ 的符号变化当作"零点数"，它沿列 $t$ 推进时，单调分支下符号不变，反转处才变——这只是重述反转，不产生下界。闭合条件（三循环置换）只给出符号变化数的**奇偶性**/最小值 2。
- **纯组合不可能迫使增长**：三元素置换的三循环可由恰好两次相邻对换实现，与 $a$ 无关；因此任何只依赖"序 + 循环闭合"的论证，最佳下界就是 2。增长必须来自算术（反转点处 $Y=9X+2$ 的整除/模条件、反转点间的剩余类互斥等）。
- 熵类结论（非 Birkhoff ⇒ 正熵）对单条 Collatz 循环没有直接对应物：Collatz 映射本身熵就为正（2-adic 移位共轭），不提供额外约束。

### Gaps
- 未找到"非 Birkhoff $(p,q)$ 周期轨道与其移位副本的交叉数 ≥ f(q)"形式的定理；Angenent 1988/1990 全文为扫描件未读到，不能排除其中含有交叉数估计（我所见摘要中没有）。
- 未找到 Matano 不增性的"沿离散轨道下标"版本。

## 问题二：区间/圆映射周期轨道的置换模式（twist 模式、Blokh–Misiurewicz 转数理论）

### Takeaway
区间映射转数理论把"twist（扭转）轨道"定义为给定转数下最简单的模式（与圆旋转同序），并证明 twist 模式熵最小；但文献给出的是熵与强迫关系，不是"非 twist 轨道至少有几处交叉"的计数下界。

### Cited Findings
- Blokh 1995 引入区间模式的转数与 Sharkovskii–Misiurewicz 型序；twist 轨道是给定转数的最简单轨道；Blokh–Misiurewicz 定义：若存在映射只含该循环且无其他同转数循环，则该循环是 twist。 — [Blokh–Misiurewicz, Entropy of twist interval maps, Israel J. Math.](https://doi.org/10.1007/BF02773795)；[预印本](https://people.cas.uab.edu/~ablokh/ijm.pdf)
- 给定转数 $\rho$ 的 twist 模式熵最小，等于 $\log\lambda(\rho)$，$\lambda(\rho)$ 为显式方程的根；转数闭包构成转数区间。 — [Blokh–Misiurewicz 预印本](https://people.cas.uab.edu/~ablokh/ijm.pdf)
- 圆旋转的周期轨道与其区间映射对应物共轭，所用映射的 modality 比区间映射至多多 2。 — [Blokh–Misiurewicz, Rotating an interval and a circle, Trans. AMS 351 (1999)](https://www.ams.org/tran/1999-351-01/S0002-9947-99-02367-3/)
- 倍乘映射 $t\mapsto2t$ 的轨道"有序"（保持循环序，像旋转）当且仅当含于某半圆 $[\mu,\mu+1/2]$；此类闭不变集恰为 Sturm 子移位的嵌入。 — [Bullett–Sentenac, Ordered orbits of the shift, square roots, and the devil's staircase, Math. Proc. Camb. Phil. Soc. 115 (1994)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/ordered-orbits-of-the-shift-square-roots-and-the-devils-staircase/FCF6897070095CB61A71F2858D76772E)；[arXiv:2605.06962 的转述](https://arxiv.org/html/2605.06962)

### Inferences
- Bullett–Sentenac 是与本问题最接近的"二进制移位"类比：Collatz 的奇偶序列就是 2-adic 移位轨道。"三行永不反转"对应"有序轨道 = Sturm/平衡"；而真实循环最小周期 $3a$ 时奇偶字不可能是立方，从而必然非平衡（见问题四），对应非有序轨道。文献只做二分（有序/非有序），不计数。
- 若要量化，可考虑的现成量：置换 $F|_P$ 的逆序对数（inversions）、或 Blokh–Misiurewicz 的 modality/熵差。没有找到把这些量下界与周期联系起来的结果；且如上，组合上存在仅偏离 twist 一个对换的长周期模式（推断，未找到文献明确陈述）。

### Gaps
- 未找到"非 twist 周期 $q$ 模式的逆序/交叉数下界"的文献陈述；预期它只能是常数（组合推断），但未经文献证实。

## 问题三：Collatz 专门文献——m-cycle（局部极小数）与反转数的关系

### Takeaway
Hercher 证明不存在 $m\le91$ 的 m-cycle，m 是局部极小数 = 奇步极大连续段（o-run）个数。它是奇偶字的"段数"，与三行反转数没有已知联系；而且在宽度 $W<3$ 的窄带内，段数自动是 $\Theta(a)$，远大于 92，所以 Hercher 的结果在此情形下不提供任何新信息。

### Cited Findings
- Hercher 定义：m-cycle 为恰有 m 个局部极小（因而 m 个局部极大）的非平凡循环；每个局部极小 $n_i$ 为奇数，其后恰 $k_i$ 个 o-step 到局部极大，再 $\ell_i$ 个 e-step 到下一个局部极小；$K=\sum k_i$ 为奇数元个数。定理 23：不存在 $m\le91$ 的 m-cycle。 — [Hercher, There are no Collatz m-cycles with m ≤ 91, arXiv:2201.00406 / JIS 26 (2023) 23.3.5](https://ar5iv.labs.arxiv.org/html/2201.00406)
- 方法：$\delta<(K+L)/K<\delta+\frac{1}{3K\log2}\sum T(n_i)$，用连分数提升 $K$ 下界至 $K>7.94\cdot10^{21}$，超过 Simons–de Weger 对 $m\le91$ 的上界约 $2.2\cdot10^{20}$。 — [arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Simons–de Weger 先前界的数值在不同版本中记载不一（期刊版写 $m\ge68$，arXiv 早期版写 $m\ge76$）；另有勘误修正定理 21 证明中一个不等式推导。 — [JIS 期刊版](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)；[勘误](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
- Halbeisen–Hungerbühler 的旋转方法（奇偶向量的循环左移 $\lambda_l$ 轨道）被推广到 $3n+c$ 循环。 — [Cox–Ghosh–Sultanow, Collatz cycles and 3n+c cycles, arXiv:2101.04067](https://arxiv.org/pdf/2101.04067)
- 二进制向量的旋转与 $3n+c$ 循环相联，"左旋距离"为从 $B_{\min}$ 到 $B_{\max}$ 的旋转次数。 — [MDPI AppliedMath 2(1) 5](https://mdpi.com/2673-9909/2/1/5)

### Inferences
- **m 与反转数无直接联系（推断）**：m 只依赖奇偶字中 "10" 过渡的个数，反转数依赖同一字与其移位 $a$ 后副本在归一化值上的比较。反转表（order_reversal.md）中 $j=1$ 型是 $(u,v)=(1,0)$、$j=2$ 型是 $(1,1)$，后者两行同为奇步，与局部极小位置无关。我没有找到、也构造不出"反转 ⇒ 局部极小"的引理。
- **窄带中 m 自动很大（简单推导）**：$h$ 在一个长 $\ell$ 的 0 段上下降 $\ell\beta$，故 $\ell\le W/\beta$。当 $W<3$、$\beta>1/2$ 时 $\ell\le5$，0 段个数（= m）至少 $3(a-b)/5$；而 $a$ 在剩余候选里极大（例如 $a\approx1.14\times10^{11}$），故 $m\gg92$。Hercher 的 $m\ge92$ 只对"段很长"即 $W$ 很大的循环有约束力，与小 $W$ 区域正交。因此"借 Hercher 白得反转下界"不可行。
- 反方向倒有意义：Hercher/Simons–de Weger 的方法本质是"少段 ⇒ 每段 $T(n_i)$ 和可控 ⇒ 连分数逼近矛盾"，相当于用大 $W$ 换算术；与 order_reversal 中"小 $W$ ⇒ 反转点受限"互补。

### Gaps
- 未找到 Eliahou、Lagarias 关于循环元素排序（rotations 的大小顺序）可直接用于移位副本比较的结果；Halbeisen–Hungerbühler 原文未读到。

## 问题四：平衡词/Christoffel 词与旋转次序——非平衡度能否量化次序违反

### Takeaway
已证：给定互素 $p<q$，长 $q$、1 的个数为 $p$ 的平衡词恰有 $q$ 个且属同一轨道；长 $Q$、斜率 $p/q$ 的平衡轨道唯一，是 $b^{Q/q}$ 的幂。因而最小周期 $3a$ 的循环奇偶字必非平衡。Jenkinson 用 majorization 给出平衡词的极值刻画（偏序中的最小元），但这些是"极值/偏序"结论，不是"次序违反次数 ≥ 不平衡度"的定量下界。

### Cited Findings
- Jenkinson：$W_{p,q}$ 中恰有 $q$ 个平衡词且同属一个轨道；若长 $Q$ 非平衡词 $w$ 的斜率为 $p/q$，$b\in W_{p,q}$ 平衡，则 $P(w)<P(b^{Q/q})$，其中 $P$ 为所有循环移位按字典序排列后的二进制值之积；平衡轨道是 majorization 偏序 $(W_{p,q},\prec)$ 的最小元，并等价于部分和、对称均值不等式、双随机矩阵、有限次 transfer 的刻画；标准差在平衡轨道处最小。 — [Jenkinson, Balanced words and majorization](https://webspace.maths.qmul.ac.uk/o.m.jenkinson/bal3.pdf)
- Jenkinson–Zamboni, Characterisations of balanced words via orderings, Theoret. Comput. Sci. 310 (2004) 247–271，被引用为通过循环移位的序刻画平衡词的来源。 — [The most unbalanced words $0^{q-p}1^p$ and majorization, arXiv:1501.00871](https://arxiv.org/pdf/1501.00871)
- 后续工作证明最不平衡词 $0^{q-p}1^p$ 是该偏序的最大元。 — [arXiv:1501.00871](https://arxiv.org/pdf/1501.00871)
- Bucci–De Luca–Zamboni 等给出基于因子字典序的 Sturm 词新刻画；Glen–Justin–Widmer 用字典序刻画有限/无限 Sturm 与 episturm 词。 — [arXiv:1205.5946](https://ar5iv.arxiv.org/html/1205.5946)；[arXiv:0708.4409](https://arxiv.org/pdf/0708.4409)

### Inferences
- **"最小周期 $3a$ ⇒ 非平衡"是 W 下界的同一事实**：$d_t=h_{t+a}-h_t$ 为整数，$d_t+d_{t+a}+d_{t+2a}=0$；平衡立方字对应 $d\equiv0$，即三行完全重合（order_reversal 第 4 节的最小周期 $a$ 情形）。非立方 ⇒ $d\not\equiv0$ ⇒ 列内高度差非零。
- **可尝试的量化方向（启发式，未证）**：Jenkinson 的 transfer 刻画说任何同斜率字可由平衡字经有限次 transfer 得到；若每次 transfer 在三行比较中至多引入有限个反转，则反转数 ≤ C·(transfer 数)——这给的是**上界**方向，与所需下界相反。要得下界，需要"每个不平衡区段必须以反转来'结清'"之类的局部—全局论证，文献中没有。
- **对 rational cycle 的检验（关键启发）**：Lagarias 的观点是每个奇偶字都给出一个有理循环；三行严格全序与"三循环闭合 ⇒ ≥2 反转"对有理循环同样成立。若某个只用序结构的论证能迫使反转数随 $a$ 增长，它必须对所有有理循环成立；而"立方 Christoffel 字只做一次局部交换"的字很可能只产生常数个反转（未计算验证）。所以下界论证必须用到整数性（$j\ge1$、$Y=9X+2$ 型的模 3、模 2 条件及反转点剩余类互斥 $\Rightarrow$ 高度间距 $\ge1/a$），这正是 order_reversal 证明三的机制。建议先在有理循环上数值检验"反转数"分布，排除纯组合下界的可能。
- Jenkinson–Zamboni 2004 的精确定理（据我记忆：平衡 ⇔ 移位在字典序排好的轨道上作用为 $i\mapsto i+p\bmod q$ 的旋转）未能从原文核实，引用时应标为待核。Borel–Laubie（Christoffel 共轭的字典序 = 旋转序）同样未核实。

### Gaps
- 未读到 Jenkinson–Zamboni 2004 原文与 Borel–Laubie 1993 原文，无法确认是否含"不平衡度 ↔ 序违反数"的定量结果；在所读文献中未见此类结果。
- 未找到任何把"三行移位比较的反转数"与字的不平衡度（如 $W$、$\max|d_t|$）定量联系起来的文献。
