# 七种方法全部撞上同一道二分墙

**直接结论：七种方法里没有一种能单独排除 3x+1 的非平凡循环。** 每一种都落在同一个二分法的某一侧。一侧对加数 $c$ 或符号 $b$ 盲，于是被**标度障碍**（每个非平凡字都是 $3x+Q_1(w)$ 的真实循环）或新发现的**序/符号障碍**（$x\mapsto-x$ 在 $\mathbb Z$ 上把 $3x+1$ 共轭成 $3x-1$）击破。另一侧看得见 $c$ 和符号，但**逐字等价**于整除性 $D\mid C$ 本身，没有提供杠杆。具体判决如下：集合论"$A\cap B\cap C=\emptyset$"不可行；环论不可行；谱理论不可行；动力系统除乘积公式给出的有限搜索外不可行。群论、赋值理论和代数几何部分可行，但它们能证明的东西对 3x+1 都是已知结果或只覆盖受限情形。真正站得住的部分结果只有五条：固定 $K$ 的有限性；$K=2$ 无循环（群关系 $D\mid2^{|u-v|}-1$ 加尺寸）；$K\mid S$ 无循环；$a=2^m-j$ 族上的 Levin 型"有限集加代数族"结构；以及"每个字都有见证素数"在 $S\le22$ 内逐字成立，但不存在规范的见证选择。abc 与 Vojta 的状态存在来源冲突，本报告把它们当作假设处理。更重要的是，即使 abc 成立，它在这里也**严格弱于** Baker，所以这一冲突不影响判决。值得继续的方向只剩一条带量化目标的路线：把"每个字的见证素数"升级为一致的 gcd 指数 $\delta_S$，并把它与 Baker 加验证界在收敛分母附近拼接起来。

下文用【证】表示有完整证明（自证或经典定理），【算】表示有范围的精确计算，【猜】表示启发式或猜想，【推】表示尚未逐条核验的推断。记号：字 $w=(u_1,\dots,u_K)$，$S=\sum u_i$，$s_0=0$，$s_i=u_1+\dots+u_i$；$D_a=2^S-a^K$，$C_a(w)=\sum_{i<K}a^{K-1-i}2^{s_i}$；本原加数 $c_a(w)=|D_a|/\gcd(D_a,C_a)$。3x+1（循环部分）$\iff$ 对每个非平凡字 $D_3\nmid C_3(w)$。

## 三层是纤维积而非三个集合，这决定了一切拆分的命运

先把用户的三层拆分写成精确的数学对象。对固定字 $w$，满足循环条件的参数集是
$$R(w)=\{(a,b,c):\ a\ge3\ \text{奇},\ b=\operatorname{sign}D_a(w),\ c\in c_a(w)\cdot(\text{奇数})\},$$
它**不是乘积集**：$b$ 由 $a$ 决定，$c$ 的理想 $c_a(w)\mathbb Z$ 也随 $a$ 变化【证】([set_group.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/set_group.md))。这是 Lagarias 有理循环理论按乘数 $a$ 展开后的形式 ([Lagarias 1990, Acta Arith. 56](https://eudml.org/doc/206298))，$3x+d$ 的版本是 $(2^n-3^k)\mid d\,A_k$ ([Kaneda 2015](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf))。把它投影到各层，信息量一目了然。**a 层单独为零信息**：$2^S\ne3^K$，取 $c=\pm c_3(w)$ 就得到真实循环，所以每个字都在 $W(3,*,*)$ 里。**b 层坍缩为 Archimedes 条件** $2^S>3^K$，因为 3 是最小可用乘数。**c 层是理想** $c_a(w)\mathbb Z$，"$c=1$"就是 $c_a(w)=1$。

三类障碍族决定了每种方法的命运，它们各自恰好偏离 $(3,+,1)$ 的一个分量。**标度障碍**【证】：由于 $Q_1(w)\mid D$ 且 $\gcd(D,6)=1$，每个非平凡字都是 $3x+Q_1$、也是 $3x+Q_1^2$ 的正整数循环，后者的局部模 6 数据与 $d=1$ 完全相同；因此任何只依赖（字、局部类、$x/c$）的判据都无法挑出 $c=1$ ([跨层联合不等式/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/跨层联合不等式/report.md))。典型见证是 $3x+13$ 的最小元 131 循环和 $3x+5$ 的 187、347 循环。**序/符号障碍**【证，本轮新增】：$x\mapsto-x$ 在 $\mathbb Z$ 上把 $T_{a,c}$ 共轭到 $T_{a,-c}$，所以 $\mathbb Z$ 上的一切共轭不变量都分不清 3x+1 的正循环与 3x−1 的 $\{5,7\}$、17 循环。【算】$\mathbb Z$ 上 $n=1..14$ 的整周期点计数，$3x+1$ 与 $3x-1$ 逐项相同：1,3,4,3,1,6,1,3,4,3,12,6,1,3 ([dynamics_spectral.md 问题三](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/dynamics_spectral.md))。**乘数障碍**【算】：$c=\pm1$ 时，在 $a<2^{1000}$（$K\le6$）和 $a<2^{128}$（$K\le40$）内只有七条非平凡本原循环，分别属于 $5x+1$、$181x+1$、$3x-1$，外加 $K=1$ 的 Mersenne 族 $a=2^S-1$ ([固定奇步数的混合整除条件/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md))。它们迫使任何判据必须用到 $a=3$ 的具体算术，也就是 $\log_23$ 的连分数。

由此得到统一图景【证】：一个排除判据要成功，必须**同时**用到 $\mathbb Z$ 的格结构（区分 $c$）、$\mathbb Z$ 的序（区分 $\pm c$）和 $a=3$。前两者都不是动力学共轭不变量，而三者合在一起，在任何"重述"层面上就是 $D_3\mid C_3$。所以每种方法要么少一样配料而被击破，要么三样齐全而等价于原问题。

## 七种方法的判决表

| 方法 | 用到的层 | 判决 | 能证明什么 | 被谁击破 / 等价于什么 |
|---|---|---|---|---|
| 集合论 $A\cap B\cap C=\emptyset$ | 各层投影 | **不可行**【证】 | 两条干净的重述：b 层 $\iff2^S>3^K$；c 层是理想 $c_a(w)\mathbb Z$ | 层分离版：交集含 $(1,4),(1,1,5),(1,3,3),(3,12),(6,9)$ 及 Mersenne 字（$5x+1$、$181x+1$、$a=2^S-1$）；含 $A$–$C$ 耦合版：逐字等价于原问题 |
| 群论（阶、剩余类、$\langle2,3\rangle\bmod D$） | a 层 + 模 $D$ 乘法数据 | **部分可行**【证+算】 | $K=2$ 无循环（$D\mid2^{\lvert u-v\rvert}-1$ 加 $D\le(4a+1)/3$）；轮换相容性自动成立；纯乘法判据的盲性定理 | 纯群判据被 $3x+D$ 的真实循环击破；"$\operatorname{ord}_p2$ 奇"被 $5x+1$ 的 $K=3$ 循环与 17 循环击破；$K\ge3$ 时剩下加法问题 $\sum h_i\equiv0$，等价于 $D\mid C$ |
| 环论（理想、$\mathbb Z[\theta]$、$\mathbb Z_2,\mathbb Z_3,\mathbb Z[1/6]$） | a 层 | **不可行**（仅 $K\mid S$ 部分可行）【证】 | $K\mid S$ 时 $c=\pm1$ 只有平凡循环 | $\mathbb Z[\theta]/(\theta-3)\cong\mathbb Z/D$ 使理想成员关系逐字等价；2-adic、3-adic 对每个字都有解；分圆因子 $D_1$ 在 2.5% 的 $g>1$ 字上失效，F3 甚至由分圆因子制造循环 |
| 赋值理论 $v_p(C)<v_p(D)$ | c 层 | **部分可行**（存在性）/ 不可行（规范选择）【算】 | $S\le22$ 内 3,446,252 个非周期字每个都有见证素数 | 最大素因子、最大素数幂、"本原"素因子、最小素因子、$D_1$ 全部有反例；131、187、347 循环的字就是天然反例 |
| 代数几何（整点、S-单位、Levin、abc、Vojta） | a 层系数、c 层有限位置、b 层实位置 | **部分可行**【证+推】 | 固定 $K$ 有限（初等）；$a=2^m-j$ 族上"有限集 + 代数族"（Levin，解释 F3） | sign-blind 的 Vojta/gcd 不等式被 $-5$、$-17$ 负循环直接违反；对 $a$ 一致的版本被 $5x+1$、$181x+1$ 违反；带符号版本等价于原问题；常数依赖 $K$ |
| 动力系统（2-adic 共轭、乘积公式、Tao、zeta） | 视空间而定 | **不可行**（乘积公式部分可行）【证】 | 乘积公式 $\prod(a+c/x_j)=2^S$ 给出 $x_{\min}\le c/(2^{S/K}-a)$，固定 $(a,c,K)$ 时可判定 | $\mathbb Z_2$ 上 $T_{a,c}$ 对**一切奇 $(a,c)$** 与同一 Bernoulli 移位共轭；$\mathbb Z_{(2)}$ 上 $M_c$ 共轭使计数对 $c$ 盲；$\mathbb Z$ 上 $x\mapsto-x$ 使计数对符号盲；Tao 型定理与有限多个循环相容（$3x+5$ 的 6 个吸引子） |
| 谱理论（转移算子、特征空间、Koopman） | 视算子而定 | **不可行**【证】 | 循环 $\iff$ 模 $D$ 平移算子为恒等 $\iff$ 特征值 1 重数 $=\lvert D\rvert$ | $\mathbb Z_2$ 上的转移算子谱与 $(a,c)$ 无关；$M_w$ 特征向量、模 $D$ 平移、Berg–Meinardus、Siegel 判据都逐字等价于 $D\mid cC$；Opfer 2011 的证明在"整数格进入"处出缺口并已撤回 |

## 盲的一侧：四种方法看不见 $c$ 或符号

集合论的失败最干净。称一个证明是"层分离"的，如果它对每一层分别证明一个对整层成立的性质 $P_A,P_B,P_C$，再取交。由包含关系，交集至少含 $\{2^S>3^K\}\cap W(*,*,1)$。【算】$S\le18$ 内后者恰好是 $5x+1$ 的 $(1,4),(1,1,5),(1,3,3)$、$181x+1$ 的 $(3,12),(6,9)$ 以及 Mersenne 字 $(S)$；这些字都不是 3x+1 的循环，例如 $(1,4)$ 的 $c_3=23$ ([set_group.md 问题一](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/set_group.md))。允许成对耦合也无济于事：只要没有 $A$–$C$ 耦合，就仍被同一批字击破；一旦加入 $A$–$C$ 耦合，最弱的可用形式就是"3x±1 的循环字除平凡字外都有 $D_3<0$"，这就是原猜想。所以**不存在**"每层都可独立证明"的中间形态。

群论的问题不在于群关系太少，而在于群关系**从不会不相容**。轮换恒等式 $2^{u_1}C_a(\sigma w)=a\,C_a(w)+D_a(w)$ 是精确整数等式【证，并对 80000 组随机 $(w,a)$ 验证零失败】，所以轮换作用就是乘以 $\langle2,a\rangle$ 中的单位 $a^j2^{-s_j}$。作用闭合所需的唯一关系 $a^K\equiv2^S\pmod D$ 正是 $D$ 的定义。全部信息因此都在**加法**条件 $\sum_ih_i\equiv0$（$h_i\in H$）里。由此得到盲性定理【证】：只依赖 $(a,S,K)$ 和 $D$ 各因子群数据的判据看不见 $c$，因此会同时"排除"$3x+D$ 的真实循环。【算】局部数据也印证这一点：同一个素数、同一个 $\langle2,3\rangle\bmod p$，可解性会随 $(S,K)$ 翻转。例如 $p=13$ 在 $(8,5)$ 不可解，在 $(12,6),(16,10),(20,11),(24,12)$ 可解；在 $21\le S\le44$ 的相关区域内，$\le2\cdot10^5$ 的素数幂因子都能被某个字单独命中。决定可解性的是字数相对 $p$ 的大小，而不是群结构。文献的分工与此一致：Holden 用"2 是模 $q$ 原根且 $\varphi(q)+K-2<S$"证明 $3x+d$ 循环**存在** ([Holden, Fibonacci Quart. 49(2), 2011](https://www.mathstat.dal.ca/FQ/Papers1/49-2/HoldenD.pdf))；群论站在构造循环的一边，排除只能来自尺寸。$K\ge3$ 时模 $D$ 的"S-单位方程"没有 Evertse–Schlickewei–Schmidt 型有限性，因为那些定理只在特征 0 中成立，这就是群论在 $K\ge3$ 失效的结构原因。

动力系统的盲性比预想更强。对任意奇 $c$，$M_c(x)=cx$ 是 $\mathbb Z_2$ 上保 Haar 测度的同胚，且 $T_{a,c}\circ M_c=M_c\circ T_{a,1}$【证】；奇偶向量映射 $Q_n:\mathbb Z/2^n\to\{0,1\}^n$ 对任意奇 $a$ 都是双射【证，并对 7 组 $(a,c)$、$n=12$ 验证】。所以 $(\mathbb Z_2,T_{a,c})$ 对**全部**奇 $(a,c)$ 都与同一个 $(\tfrac12,\tfrac12)$-Bernoulli 移位共轭，$a,b,c$ 三层全部不可见。这是 Lagarias 共轭定理的推广 ([Bernstein–Lagarias, Canad. J. Math. 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf))。熵、混合性、周期点计数（$2^n$）、Artin–Mazur zeta（$1/(1-2z)$）和转移算子谱都与 $(a,c)$ 无关。Tao 的"几乎所有轨道"定理在逻辑上与有限多个循环相容：循环吸引域里的点同样满足 $\mathrm{Colmin}(N)<f(N)$，Tao 本人也指出加强到"被常数界住"几乎与完整猜想一样难 ([Tao, arXiv:1909.03562](https://arxiv.org/pdf/1909.03562))。【算】$3x+5$ 在 $x\le20000$ 内有 6 个吸引子各占正比例，仍然"几乎有界"。

代数几何的 Vojta 框架也落在这一侧，只是位置更微妙。把循环写成环面 $\mathbb G_m^K$ 沿 $Z=\{D_a=C_a=0\}$ 的 blowup 上的整点问题，c 层就是有限位置上的计数函数 $N_E(y)=\log\gcd(D_a(y),C_a(y))$，b 层是实位置 ([algebraic_geometry.md 问题 3](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/algebraic_geometry.md))。但 Vojta 不等式的局部高度只读 $|\cdot|_v$ ([Wikipedia: Vojta's conjecture](https://en.wikipedia.org/wiki/Vojta%27s_conjecture))，而 $\operatorname{sign}D$ 是半代数条件，不在任何位置上。于是 sign-blind 的"$N_E<\log|D|$"在 $K=2$（$-5$ 循环，$D=-1$）和 $K=7$（$-17$ 循环，$D=-139$）处就被违反【证】。这正是序障碍在几何语言下的形态，也与此前记录的"负循环障碍"一致。

## 等价的一侧：看得见 $c$ 的方法都只是换坐标

环论把问题换到 $R=\mathbb Z[t]/(t^K-2^S)$。由 $R/(t-3)\cong\mathbb Z/D$ 和带余除法，得到 $D\mid C_3(w)\iff C_w(\theta)\in(\theta-3)R$【证】，理想成员关系与原整除逐字等价。多项式视角 $\mathbb Z[a]$ 看起来更有希望：$\deg C=K-1<K=\deg D$，所以 $D\nmid C$ 在 $\mathbb Q[a]$ 中恒成立。但这是次数原因，不能特化到 $a=3$；只有当 $a$ 与 $2^m$ 代数相关、首项相消时才出现多项式整除，F3 族 $(2^m-3)x+9$ 就是这样产生的 ([ring_valuation.md 问题一](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/ring_valuation.md))。完备化则完全失明：$D$ 为奇且 $3\nmid D$，所以 $x=C/D\in\mathbb Z_2\cap\mathbb Z_3$ 对每个字成立，而 $x\in\mathbb Z[1/6]\iff x\in\mathbb Z$。

谱理论给出了用户设想的"没有满足条件的特征空间"的最干净实现，可惜它就是整数性。沿字的回映线性化为 $M_w=\begin{pmatrix}a^K&C\\0&2^S\end{pmatrix}$，循环 $\iff(x,c)$ 是特征值 $2^S$ 的整特征向量，原始整向量为 $(C,D)/g$【证】。在 $\mathbb Z/|D|$ 上，由于 $2^S\equiv a^K$，回映变成平移 $x\mapsto x+cC\cdot2^{-S}$，其特征值 1 的重数为 $\gcd(D,cC)$；循环 $\iff$ 重数 $=|D|$。【算】同一个字 $(1,1,1,1,4)$（$S=8,K=5,D=13$）：在 $3x+1$ 下重数 1/13，在 $3x+13$ 下重数 13/13。Koopman 不变函数空间、Berg–Meinardus 函数方程 ([Rostock 摘要](https://www.math.uni-rostock.de/math/pub/romako/heft48/berg2.html)) 和 Siegel 的 $(p,q)$-adic Wiener–Tauberian 判据 ([Siegel, arXiv:2412.02902](https://arxiv.org/abs/2412.02902)) 都是等价重述。Opfer 2011 声称计算出 Berg–Meinardus 核并证明了猜想，后来撤回，缺口在"顶点恰好覆盖全部偶数"这一步 ([i-programmer](https://www.i-programmer.info/news/112-theory/2525-collatz-conjecture-proved.html))。这正是整数格进入论证的位置。【猜】这个缺口不是偶然：解析部分对 $c$ 不敏感，组合部分等价于原问题。【算】类比方程在 $3x+5$ 上的解空间至少 6 维，可以作为检验此类论证的现成反例。

赋值理论处在两侧的交界上。"$\exists p\mid D:\ v_p(C)<v_p(D)$"与无循环同义；它的价值只取决于能否**规范地**选出 $p$。【算】$S\le22$ 内全部 3,446,252 个非周期字都有见证素数，其中 84,627 个合数 $D$ 的字只有唯一见证。但每一种规范选择都有反例 ([ring_valuation.md 问题二](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/ring_valuation.md))：

| 规范选择 | 失败字数 | 比例 | 首个反例 |
|---|---|---|---|
| 最大素因子 $P(D)$ | 6,688 | 0.19% | $(8,4)$，$D=5^2\cdot7$，$7\mid C$ |
| 最大素数幂 | 3,864 | 0.11% | $(11,3)$，$D=43\cdot47$ |
| "本原"素因子 | 1,517 | 0.05% | $(15,6)$，$D=7\cdot23\cdot199$，仅 199 见证 |
| 最小素因子 | 248,643 | 7.2% | — |
| 分圆因子 $D_1$（$g>1$） | 34,031 | 2.5% | $(6,2)$，$C=5=D_1$ |

障碍循环就是天然反例：把 $3x+13$ 的 131 循环所在的字当作 3x+1 的字，$D=13\cdot186793$，最大素因子 186793 满幂整除 $C$，唯一见证 13 恰被 $c=13$ 吸收。另有 12% 的字所在的 $(S,K)$ 根本没有"本原"素因子，所以 $2^S-3^K$ 不满足 Zsigmondy 型定理，这条路在定义层面就不完整。规模上，$P(2^S-3^K)\to\infty$ 只有 $\log D$ 多项式量级的下界 ([Bugeaud 1998](https://dml.cz/bitstream/handle/10338.dmlcz/120540/ActaOstrav_06-1998-1_8.pdf); [Stewart, arXiv:1008.1274](https://arxiv.org/pdf/1008.1274))。而【算】在最危险的长度类里，$S=80$ 时 $\log_2P(D)=18.6$，字数的 $\log_2$ 却是 72.2，所以按等分布启发式，$P(D)\mid C$ 的字有天文数字之多【猜】。

## 真正立得住的只有五条部分结果

**第一，固定 $K$ 的有限性。** 对 $a=3$ 这是初等的：乘积恒等式 $2^S=\prod_j(3+1/x_j)\le4^K$ 给出 $S\le2K$，字只有有限多个【证】。最早由 Böhm–Sontacchi 1978 得到，Baker 把 $x_{\min}$ 的界压到 $|d|K^{C+1}$ ([Kaneda, arXiv:1010.6206](https://arxiv.org/pdf/1010.6206); [Belaga, Acta Arith. 106 (2003)](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/106/2/82606/effective-polynomial-upper-bounds-to-perigees-and-numbers-of-3x-d-cycles-of-a-given-oddlength))。这就是 Steiner→Simons–de Weger→Hercher 链的核心；Hercher 借此排除了 $m\le91$ 的 $m$-循环 ([Hercher, arXiv:2201.00406](https://arxiv.org/abs/2201.00406))。几何方法在这里没有带来新东西。

**第二，$K=2$ 无循环。** $C=a+2^u\equiv0\pmod D$ 是二项式，零点条件退化为群关系 $a\equiv-2^u$；平方得 $D\mid2^{|v-u|}-1$，所以 $\operatorname{ord}_D2$ 为奇数。再加上尺寸 $D\le(4a+1)/3$，对 $a=3$ 有 $2^S-9\le13/3$，与 $D>0$ 时 $S\ge4$ 矛盾【证】。注意 $5x+1$、$181x+1$ 的 $D=7$ 满足全部群条件，所以真正起作用的是 $a=3$ 的尺寸。群论只在 $C$ 为二项式时有效，$K\ge3$ 时即告失效。

**第三，$K\mid S$ 无循环。** 令 $X=2^{S/K}$，乘积恒等式迫使 $X=a\pm1$，于是所有 $x_j=1$【证】([固定奇步数的混合整除条件/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md))。这是环论唯一有排除力的地方，但它用的是乘积恒等式这种尺寸信息，而不是理想结构。

**第四，$a=2^m-j$ 族上的 Levin 型结构。** 此时 $(2^m,y_1,\dots,y_K)$ 全是 S-单位，Levin 2019 的 gcd 定理可用 ([Levin, Invent. Math. 215 (2019)，摘要转述](https://academicnewsletter.sufe.edu.cn/info/451820); [Silverman, arXiv:math/0407415](https://arxiv.org/abs/math/0407415))。它给出：对固定 $K,j,c$，整数循环除有限多个外都落在有限多个子环面平移上，也就是"代数族"【推】。F3 恰是这样的族：$D=9C$ 对 $m=3..25$ 全部成立【算】。这为"猜想 M"在这一子集上提供了无条件依据，但 Levin 的假设（$D,C$ 加入 $X=2^m$ 后是否仍互素、是否在原点同时为零）尚未逐条核验，常数也不可计算。它对 3x+1 本身无关，因为 $a=3$ 固定。

**第五，逐字见证素数存在，但没有规范选择。** 上一节已述【算】。这条结果的意义在于：它把"无循环"落实为一个可逐字检查的有限证书，同时以反例说明任何只依赖 $(S,K)$ 和 $D$ 因子结构的选法都会失败。

abc 与 Vojta 不改变上述清单，原因有两层。其一是状态冲突。项目记忆称 2026 年 11–12 月 RH、ERH、abc 已有 Lean 检验的证明，Alpöge 于 12 月 7 日声称证明一般 Vojta；Wikipedia 称 OpenAI 于 12 月 12 日公布 Lean 形式化的 Vojta 证明，Sutherland 于 12 月 15 日核验，但仍在等待"陈述是否忠实"的确认 ([Wikipedia: Vojta's conjecture](https://en.wikipedia.org/wiki/Vojta%27s_conjecture))；另一些报道则指出 12 月 7 日公布的 Lean 文件中主定理全是 `sorry` ([xenospectrum](https://xenospectrum.com/en/alpoge-abc-vojta-lean-statements/); [DataCamp](https://www.datacamp.com/blog/abc-and-vojta-conjectures-claudes-new-proof-claims))；本轮检索到的部分网页摘要仍称 abc 未证。两类说法可能指不同版本，本轮未能确认，所以四份笔记都只把 abc 和 Vojta 当作假设使用。其二，即使它们成立，作用也有限。abc 用在 $3^K+D=2^S$ 上只给出 $D\gg2^{S(1-\varepsilon)}$，从而 $x_{\min}\ll K\,3^{\varepsilon K}$，**弱于** Baker 的 $K^{C+1}$【证】。用在 $Dx=C$ 上则是 $K+2$ 项关系，$n$-项 abc 的指数 $2n-5$ 随项数增长而失效，与 Kaneda 的失败尝试一致 ([Kaneda §4](https://arxiv.org/pdf/1010.6206))；Rozier 的成功恰好落在"只有一块"、三项关系的情形 ([Rozier, arXiv:2306.15284](https://arxiv.org/pdf/2306.15284))。【算】若 3x+1 有 $x_{\min}\ge2^{71}$ 的循环，它迫使的 abc 质量只需 $q\ge1.039$（$K=10^3$）、$1.00003$（$K=10^6$），趋于 1，而 abc 对每个固定 $\varepsilon$ 只排除有限多个三元组。障碍循环的质量在 0.77 到 1.43 之间，有高有低，所以 abc 质量既不分离障碍集，也不是循环的必要条件。Vojta 是"每个簇一个常数"的陈述，簇族 $X_K$ 维数无界，常数和例外集都没有一致性；对固定 $K$，Levin 已无条件给出 Vojta 能给的 gcd 不等式。

## 值得继续的只有一条带量化目标的路线

剩下唯一不落在"盲"或"等价"中的对象，是**依赖字 $w$ 的见证**，即证明 $\gcd(D,C)<D$ 的一致版本。把它量化为一致 gcd 指数
$$\delta_S=\min\Big\{\frac{\log c_3(w)}{\log D}:\ w\ \text{本原、非平凡},\ D>0,\ \text{长度 }S\Big\}.$$
若能证明 $\delta_S\ge\delta>0$ 对一切 $S$ 成立，循环就全部排除，因为循环要求比值为 0。【算】$S\le22$ 的全部本原字（$S=22$ 时 1,694,582 个）给出：

| $S$ | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|
| $\delta_S$ | 0.261 | 0.422 | 0.293 | 0.290 | 0.309 | 0.409 | 0.268 | 0.319 | 0.327 |
| 取到最小值的 $c(w)$ | 11 | 73 | 25 | 29 | 47 | 215 | 41 | 103 | 145 |

【猜】启发式预言 $\delta_S$ 会下降到约 0.05：长度 $S$ 的字约有 $2^{0.95S}$ 个，"$D/c\mid C$"的概率约为 $c/D$，所以最小的 $c(w)$ 约为 $D^{0.05}$。这个余量与此前 G2-GCD 笔记中分圆块字给出的临界余量一致，也与 $3x+5$ 在 $S=27$ 处给出的分母下界约束 $\delta\le\log_25/27\approx0.086$ 相容 ([跨层联合不等式/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/跨层联合不等式/report.md))。所以 $\delta_S$ 就是 G2 余量在循环问题中的直接化身：证明它一致为正，强度与一致于项数的 Levin 型 gcd 界相当，目前是开放问题。

现实的做法是把它与 b 层拼接，分两段处理。远离 $\log_23$ 收敛分母的 $S$ 上，$D$ 不小，c 层只需一个弱的 $\delta$；收敛分母附近 $D\approx3^K/K^C$ 偏小，交给 b 层，即 Baker 的 $x_{\min}\ll K^{C+1}$ 加上验证界 $x_{\min}\ge2^{71}$ ([Barina 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0))，后者已在 Hercher 链中用到极限。两段各自都需要对 $K$ 一致的常数，这正是现有 Levin、Vojta 定理不提供的东西。所以具体的下一步按代价排列如下。最便宜的一步是用抽样把 $\delta_S$ 推到 $S\ge40$，特别是在收敛分母类 $(27,17),(65,41),(84,53)$ 及其倍数上，检验它是否确实下降、下降到多少，以及取到最小值的字是否总是分圆块字或 Christoffel 邻域；如果最小值始终由代数族取到，就应把 $\delta_S$ 改写成"排除代数例外后"的全局形式，这也符合项目一贯的 abc/Vojta 式陈述要求。第二步是把"每个字一个见证素数"从 $S\le22$ 推到更大的 $S$，并统计见证素数与 $C$ 的哪种结构相关，寻找依赖 $w$ 的规范选法；必须先用 131、187、347 三条循环的字检验，任何把大素因子当见证的选法都会在那里失败。第三步是把 $K=2$ 的群加尺寸论证与 Beukers 的有效界结合，无条件证明 $K=2$、$c=\pm1$ 时只有 $a=5,181$ 和 $3x-1$，这是离新定理最近的一步。第四步是逐条核验 Levin 定理在 $a=2^m-j$ 上的假设，把第四条部分结果从【推】升级为【证】。

此外，四份笔记共同给出了一个应当固化的过滤器。任何新判据都要依次通过三道测试：**标度测试**（对同一个字的 $3x+Q_1^2$ 版本是否同样成立）、**符号测试**（是否显式用到 $D>0$，用 $-5$、$-17$ 循环检验）、**乘数测试**（用 $5x+1$ 的 $\{1,3\},\{13,33,83\}$、$181x+1$ 和 F3 检验）。通不过前两道，判据就落在盲的一侧；三道都通过但证明中出现 $D\mid C$ 的任何改写，判据就落在等价的一侧。

## Conclusion

这一轮把此前的"标度障碍"扩展成了完整的二分法，并补上了第二块墙：$\mathbb Z$ 上 $x\mapsto-x$ 带来的**序障碍**。它说明符号层不能指望任何共轭不变量，只能通过阿基米德大小（$x_{\min}\le c/(2^{S/K}-a)$ 这类不等式）显式进入。由此可以看清三层拆分的真实价值。它不能用来分而治之，因为三层是纤维积，拆开就失明，合上就等于原题。它的作用是诊断：一个方法缺了哪一层，就一定被哪一族障碍循环击破。七种方法里真正产生排除力的地方，无一例外都是**尺寸**与**二项式或乘积结构**的结合，例如 $K=2$、$K\mid S$、固定 $K$；这些都是 $C$ 的项数或自由度受限的情形。

所以未来的突破不会来自换一种代数语言，而要来自一个对项数一致的 gcd 不等式，也就是在排除代数族之后证明 $\delta_S$ 一致为正，再与 Baker 加验证界在收敛分母附近拼接。这个目标与 G2 余量是同一个问题，难度没有因为换了框架而降低。它的好处是第一次把"如何利用 $(a,b,c)$ 三层"压缩成一个可以先在数据上证伪的单一数值目标。
