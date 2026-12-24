# 符号是免费的，丢掉的是 +1 的大小

**结论：按 $d=\varepsilon q$（$\varepsilon$ 为符号，$q=|d|$ 为数值）拆开 3x+1 中的 "+1" 后，符号 $\varepsilon$ 并没有丢，丢的是数值 $q=1$。** 【证】循环点满足 $x=d\cdot c/D$，且 $c>0$ 恒成立，所以 $\operatorname{sign}x=\operatorname{sign}d\cdot\operatorname{sign}D$。一旦固定 $D=2^S-3^R>0$，正循环的符号就自动是 $+1$，3x−1 的全部正循环都落在 $D<0$ 一侧。gcd 看不见符号，因为理想 $(D)=(-D)$、$(1)=(-1)$。但符号本来就由 $(S,R)$ 免费给出，不需要 gcd 保留。【证】+1 真正落进黑箱的位置是 **Euclid 算法的第一步**：写 $c_t=k_t|D|+\rho_t$ 后，余数满足齐次递推 $\rho_{t+1}\equiv3^{w_t}\rho_t/2\pmod{|D|}$，非齐次项 $+D$ 消失。+1 的符号和大小完整地留在被丢弃的商 $k_t$ 与进位 $\kappa_t$ 里。【证】四种"保号 gcd"构造最终都归结为同一组信息 $\{D>0,\ |q_s|=1\}$。【算】在十余个现有判据中，能被 3x−1 循环实际违反的那几个，大多只是把 $D>0$ 重新编码了一遍。真正的额外排除力只来自代表元的 $\pm1$ 偏移和一阶正性的定量使用，它们在 $x>2^{71}$ 的尺度上都可以忽略。【证】次序反转对符号是对称的，对 $|q|$ 是敏感的；它用到的整数性只有 $Q_3$ 那一半。所以下一步不该再追符号，应当找一个能碰到 $P$ 部分的"单位格距"不等式。这正好引向用户提出的联合不等式 $\gcd(q,b_w)\cdot F(w)\ge1$。

记号：奇偶串 $w$ 长 $S$、含 $R$ 个 1；$D=2^S-3^R$；旋转分子 $c_t>0$ 满足 $2c_{t+1}=3^{w_t}c_t+w_tD$，$c=c_0$；$G=\gcd(c,|D|)$；**带符号约化分母** $q_s=D/G$；$\sigma=\operatorname{sign}D$；$T_q(x)=(3x+q)/2$（奇）或 $x/2$（偶）。用户的 $d=\varepsilon q$ 对应这里的 $q_s=\sigma\cdot|q_s|$。标签：【证】已证明，【算】精确计算，【启】启发式论证，【猜】猜想。

## 每个串恰好属于一个 $d=\varepsilon q$，而 gcd 只读出 $q$

先把用户的拆分落到串上。【证】由 $2^Sx_0=3^Rx_0+d\,c$ 得 $T_d$ 的周期点 $x_0=d\,c/D$。约化后 $c/D=(c/G)/q_s$，其中 $c/G>0$ 且与 $q_s$ 互素。因此 $n_t=c_t/G$ 恰好是 $T_{q_s}$ 的一个**正整数**循环，各点与 $q_s$ 互素。反过来，$T_q$ 的任何本原正整数循环，其串都满足 $q_s=q$。于是全部本原串按 $q_s\in\{q:\gcd(q,6)=1\}$ 划分，每个串属于唯一一个**带符号**的 $d$。在这个划分下，**$w$ 是 3x+1 正循环 $\iff q_s=+1$，$w$ 是 3x−1 正循环 $\iff q_s=-1$**；整数性 $|D|\mid c$ 就是 $|q_s|=1$，正性就是 $\operatorname{sign}q_s=\operatorname{sign}D$。这是 Kaneda 一般公式 $a=d\,A_k/(2^{n}-3^k)$ 与其逆命题的带符号读法 ([Kaneda, arXiv:1010.6206](https://arxiv.org/abs/1010.6206))，也与 [G2-plus-one](../CollatzLean/G2-plus-one.md) 中的 $q=D/G=3U-2V$ 一致。Kaneda 还指出，在同一个循环里正整数与负整数不会混在一起，所以只需研究正循环，同时允许 $d$ 取负值 ([Kaneda](https://arxiv.org/pdf/1010.6206))。Halbeisen–Hungerbühler 对有理循环也给出了"要么全正要么全负"的引理 ([Halbeisen & Hungerbühler 1997](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf))。

【算】数据与此完全吻合。$S\le16$ 的 8799 个本原项链中，$\operatorname{sign}q_s=\operatorname{sign}D$ 无一例外 ([theory.md Q1](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/theory.md))。扩大到 $S\le24$ 的全部 **1,465,019** 个 Lyndon 字（$D>0$ 的 1,320,954 个，$D<0$ 的 144,065 个），**$|q_s|=1$ 的只有 4 个**：`01` 的 $q_s=+1$，即平凡循环 $\{1,2\}$；`1`、`011`、`00011110111` 的 $q_s=-1$，即 3x−1 的 $\{1\}$、$\{5,7,10\}$ 和 17 循环 ([computation.md](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/computation.md)，[sc24.txt](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/scripts_comp/sc24.txt))。这与 3x−1 在正整数上的已知循环一致 ([OEIS A037084](https://oeis.org/A037084))。

由此可以精确回答"gcd 丢了什么"。$G$ 决定 $|q_s|=|D|/G$，所以 gcd **精确保留了数值 $q$**；它丢掉的只是 $\varepsilon$，而 $\varepsilon=\operatorname{sign}D$ 是 $(S,R)$ 层面的量，只看 $R/S$ 落在 $\log_32$ 的哪一侧。理想语言下更直白：$(D):(c)=(q_s)$，+1 性质就是"这个商理想是单位理想"，而 $(1)=(-1)$，理想天生看不见单位的符号。Kaneda 把正整数循环猜想改写成纯算术命题时，前提里显式写着 $2^n-3^k>0$ ([Kaneda](https://arxiv.org/pdf/1010.6206))，这正是 $\varepsilon=+1$ 被一次性用掉的地方。【证】所以一旦证明里用到 $D>0$，3x−1 的循环串就自动落在适用范围之外，"符号严格"在整除层面已经**用尽**。

【启】这里要纠正一个容易产生的误解：3x−1 检验（项目记忆中"先对 −5/−17 循环检验"）对**全范围**证明是必要的，但它只涉及有限个串。若 Finite Cycles Conjecture 成立，$D<0$ 侧满足 $|q_s|=1$ 的串只有上面 3 个，都在 $S\le11$ ([arXiv 2307.11990](https://arxiv.org/pdf/2307.11990))。对渐近论证，真正的对手是 $|q_s|\ge5$ 的 3x+q 循环，它们在每个大 $R$ 上都有实例。【算】$S\le16$ 中 $q_s\in\{5,7,11,13\}$ 的串分别有 3、1、2、8 个，$q_s=-11$ 的有 1 个；任何只依赖剩余类或绝对值的检验都区分不了它们与 $q_s=\pm1$ 的串 ([theory.md Q2](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/theory.md))。**应当优先保留的是 $q=1$，其次才是 $\varepsilon$。**

## +1 在 Euclid 第一步落进被丢弃的商

"+1 什么时候没了"有一个精确答案。【证】把旋转分子写成 $c_t=k_t|D|+\rho_t$，其中 $0\le\rho_t<|D|$。代入 $2c_{t+1}=3^{w_t}c_t+w_tD$ 后得到两条式子：
$$\rho_{t+1}\equiv\tfrac{3^{w_t}}{2}\rho_t\pmod{|D|},\qquad 2k_{t+1}=3^{w_t}k_t+w_t\sigma+\kappa_t,\quad \kappa_t=\frac{3^{w_t}\rho_t-2\rho_{t+1}}{|D|}\in\mathbb Z .$$
**余数一侧是齐次的，加项 $+D$（缩放后的 +1）在模 $|D|$ 时整个消失**；$G=\gcd(\rho_t,|D|)$ 只继承余数一侧。+1 及其符号 $\sigma$ 被原样转移进商的递推，那是一个"带进位的 $3x+\sigma$"。整数循环 $\iff$ 全部 $\rho_t=0$ $\iff$ 全部 $\kappa_t=0$，此时商序列 $k_t$ 就是轨道本身。【算】对 $S\le18$ 的全部 31,041 个 Lyndon 字逐位置核对这两条式子，**失败数为 0**。例如 `00011110111` 的商序列就是 3x−1 循环 $136,68,34,17,25,37,55,82,41,61,91$，余数全为 0，连分数退化为 $[136]$。近失字 `00111101`（$D=13$，$G=1$）的商序列 $69,34,17,26,40,61,92,46$ 近似一条 3x+1 轨道，偏差由非零进位吸收 ([computation.md 问题 2](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/computation.md)，[et18.txt](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/scripts_comp/et18.txt))。这是 [G8.1](../CollatzLean/G8.1.md)"整数循环上进位全零"的 Euclid 版本。

同一件事有三种代数表述。【证】其一，仿射关系 $2^aY=3X+D$ 在模 $D$ 后变成齐次关系 $2^aY\equiv3X$，$\gcd(X,Y)=\gcd(X,D)$ 用的正是这一步；它对 $D$ 的两种符号都成立。其二，理想层面 $(1)=(-1)$，单位被商掉。其三，[AlgebraBridge](../CollatzLean/AlgebraBridge.lean) 的 $\mathbb Z[\theta]/(\theta^R-2,\theta^S-3)\cong\mathbb Z/D$ 本身是齐次的，所以同样看不见 +1，README 也注明它"不提供新的整除信息" ([theory.md Q1](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/theory.md))。

【算】那么能否用带符号的 Euclid 统计把符号找回来？不能。$S=24$ 时，$D>0$ 的 645,920 个字与 $D<0$ 的 52,950 个字，平均连分数长度分别为 15.02 和 16.17，长度为偶的比例都是 0.499；$S=17$ 到 24 各档在 0.497–0.514 之间，没有稳定偏向。对 $c/D$ 带符号地按 floor 展开时，$D<0$ 的非整数情形奇偶性恰好翻转，所以只多带了一个符号位；$|q_s|=1$ 的整数情形连这一位也不带。2 进尾部同样如此：$x\mapsto-x$ 使尾部按位取反，$|q_s|>1$ 时 1 的密度为 0.504 对 0.498，看不出偏向 ([computation.md 问题 2](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/computation.md))。**能与 gcd 同步计算、又保留 +1 的量，只有商与进位 $(k_t,\kappa_t)$，或者原始向量 $(X_0,q_s)$ 本身**（$(c,D)=G\,(X_0,q_s)$）；而商的动力学属于大小信息，不属于整除信息。

## 四种"保号 gcd"都退化为 $\{D>0,\ |q_s|=1\}$

既然 gcd 本身看不见符号，自然要问：换一种运算能否同时保留整除与 +1？笔记检验了四种构造，结论相同。【证】**带符号 Euclid**：$c/D$ 的连分数首项 $\lfloor c/D\rfloor$ 带符号，但全部信息就是有理数 $x_0=(c/G)/q_s$；在相邻切口上，扩展 Euclid 给出 $q_s=3U-2V$，而 $V$ 的两个剩余类都可局部实现。**正有理数 $x_{\min}$ 配 $\Lambda>0$**：$n_{\min}\le qR/(3\Lambda)$ 与 $n_{\min}\ge3^{R-1}/G$ 合并后只得到 $D\gtrsim3^R\Lambda/R$，这是恒等式的推论。**带单位的理想或正锥**：$c\in D\cdot\mathbb Z_{>0}$ 等价于 $D>0\wedge D\mid c$；非负组合 $\sum\lambda_tc_t\ge D\sum\lambda_t$ 只是 $x_{\min}\ge1$；混合符号组合的符号由 $c_t$ 的次序决定，而次序完全由串决定。**阿基米德加 2 进加 3 进三元组**：$D\equiv(-1)^S\pmod3$，$D\equiv-3^R\pmod4$，$|q_s|=1$ 时三处读数自动一致；但在 $|q_s|=1$ 未知时，每一处都只是 $q_s$ 的一个剩余类或符号条件，被无穷多个 $q$ 满足 ([theory.md Q2](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/theory.md))。

所以对用户问题的精确回答是：**区分 3x+1 与 3x−1 的最小信息是 $\operatorname{sign}D$，前提是已知 $|q_s|=1$；区分 3x+1 与 3x+q（$q\ge5$）的最小信息是 $|q_s|=1$，而这正是 gcd 等式 $G=|D|$ 本身。** 丢失发生在下游：一旦论证只用对一切 $q$ 都成立的关系，例如对 $D$ 或 $G$ 取模，或者对 $n_t=c_t/G$ 只用"是整数"而不用"$n_t/q_s$ 是整数"，就等于把 $q_s=1$ 放宽成了 $q_s$ 任意。这是 Belaga–Mignotte 的 3x+d 嵌入在判据层面的反映：$S_d(d)=d$，即 $d$ 总是 3x+d 的不动点，相当于 3x+1 的 1 ([Belaga & Mignotte 1998](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf))；Kaneda 注 2.2(2) 的"$d\equiv3\pmod6$ 可约化"也是同一现象 ([Kaneda](https://arxiv.org/pdf/1010.6206))。【启】正确的不变量是 **x 单位下的单位格距**：$x_t=c_t/D\in\mathbb Z$ 意味着任何非零整系数组合的绝对值至少为 1，对 $T_q$ 只能保证至少 $1/|q|$。项目中"窗口间距型"判据（[G-integrality](../CollatzLean/G-integrality.md) 第二类）就来源于此。

## 携带符号的判据大多只是在重新编码 $D>0$

【算】笔记对现有判据做了两套测试：$S\le24$ 的全部 Lyndon 字，以及 $q\le10^4$ 的 19,159 个本原整数 $3x\pm q$ 循环（$Q>0$ 的 18,171 个，$Q<0$ 的 988 个）([computation.md 问题 1](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/computation.md))。下表把它们按"是否在符号上严格"分成两组。

| 判据 | 对 $x\to-x$ 对称？ | 3x−1 循环 | $|q|\ge5$ 循环 |
|---|---|---|---|
| GCD：$G=|D|$ | 是 | 全部通过 | 全部违反 |
| E2 捕获：存在 $0<F(\widetilde D_2)<1$ | 是（$F$ 取绝对值） | 通过 | 可能被捕获 |
| 成对交叉恒等式（3x+1 框架） | 是 | 4 个 $|q_s|=1$ 循环都无交叉，空真 | 大量违反（$g=0$、$|g|=1$、反向） |
| $M_{\rm flip}\le B$、$W\ge3-\beta+1/a$ | 是（推导不用正性） | 按推导应通过 | 不适用 |
| 带符号 mod 3：$Q\equiv1\pmod3\iff G\equiv D\pmod3$ | **否** | **3 个全部违反** | 约一半违反 |
| 加一切口：3x+1 框架下参数 $n\ge0$ | **否** | **违反**（$n=-1,-5,-8$） | 不适用 |
| 窄带的 $|T|>4|\Lambda|$ | **否** | **全部违反** | $Q<0$ 全部违反 |
| 大小界 $X_{\min}\le qR/(3\Lambda)$ | **否** | **$\{1\}$ 违反**（比值 1.216） | $Q>0$ 全部成立 |
| E2 游程界 $u\ge B$ | **否** | 镜像界 $B'$ 被取等 | 不适用 |

几行数据值得单独看。【算】"正框架下每个奇步像 $X'\equiv-Q\pmod3$"在 19,159 个循环上零违反，所以 **$G\equiv D\pmod3$ 是一个只看 $G$ 模 3 就保留 +1 符号的 GCD 检查**，它排除全部 3x−1 循环，但对 $|Q|\ge5$ 只排除约一半。【算】加一切口共 295,589 个，$Q=3U-2V$ 与 $V\equiv Q\pmod3$ 都零失败。3x−1 三个循环的切口参数在正框架下是 $n=0,4,7$，换到 3x+1 框架后是 $n'=-n-1=-1,-5,-8$，即 $q=+1$ 的同一族 $(8n'+3,12n'+5,9n'+4)$ 落在 $n'\le-1$ 一侧。**在这个局部参数化里，+1 的符号就是不等式 $n\ge0$**；整除和 gcd 等式对两种符号完全一样。【算】$|T|-4|\Lambda|$ 逐奇点展开为 $4y^2-\tfrac{10}3y^3+\cdots>0$（$y=1/(3x)$），在 3x+1 框架下对两种符号都成立；改写成绝对值形式后，18,171 个 $Q>0$ 全为正，988 个 $Q<0$ 全为负，例如 $\{5,7,10\}$ 的 $\sum1/X=0.4429<4\log(9/8)=0.4711$。【算】大小界的 "+" 形式盲用于 $Q<0$ 时，988 个中只有不动点 $\{1\}$ 违反（$1>1/(3\log1.5)=0.822$），修正形式 $X_{\min}\le|Q|(R/|\Lambda|+1)/3$ 给出 1.155。【算】E2 游程界的镜像版 $B'$（$k=1$ 时 $B-2$，$k\ge2$ 时 $B+2$）被 3x−1 循环恰好取等：$\{5,7,10\}$ 的起点 5 对 $B'=5$，17 循环的起点 17 对 $B'=17$ ([qan.txt](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/scripts_comp/qan.txt))。

【证】这些现象有统一的解释。判据中的符号只有两个来源。第一个是**一阶正性**，即 $\Lambda>0$ 或权重 $1/x>0$，它等价于 $D>0$。第二个是**代表元的选取**：在同余类 $x\equiv\rho\pmod m$ 中取 $\rho$ 还是 $\rho-m$，造成 $\pm1$、$\pm2$ 级别的偏移。只用理想或剩余类的推导（GCD、$F(\cdot)$、交叉恒等式）两个来源都看不到。上表中被 3x−1 违反的判据，在 $D>0$ 的字上与各自的 3x+1 框架版本完全相同，**不给 $D>0$ 字增加任何排除力**。阿基米德的符号差只出现在二阶：3x+1 有 $\Lambda=\sum(\tfrac1{3x}-\tfrac1{18x^2}+\cdots)$，3x−1 有 $-\Lambda=\sum(\tfrac1{3y}+\tfrac1{18y^2}+\cdots)$，一阶项完全对称，差别的相对量级是 $1/x\le2^{-71}$ ([theory.md Q1](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/theory.md))。

【算】笔记用一个可计算的例子量化了代表元偏移的价值。$x_t\bmod2^K$ 由字决定，记为 $\rho_{t,K}$；正整数循环必有 $x_t\ge\rho_{t,K}$，对称信息只能给出 $|x_t|\ge\min(\rho,2^K-\rho)$。把它代入 $\Lambda=\sum_{w_t=1}\log(1+1/(3x_t))$，若不等式不成立就排除该字。

| $K$ | $D>0$ 带符号 | $D>0$ 对称 | $D<0$ 带符号 | $D<0$ 对称 |
|---:|---:|---:|---:|---:|
| 0（只用 $x\ge1$） | 653,619 | 653,619 | 0 | 0 |
| 2 | **924,693** | 653,619 | 0 | 0 |
| 4 | 1,189,050 | 1,072,223 | 18,252 | 7,088 |
| 8 | 1,312,569 | 1,284,041 | 127,892 | 122,233 |
| 12 | 1,320,657 | 1,320,299 | 143,500 | 143,122 |
| 24 | 1,320,951 | 1,320,948 | 144,059 | 144,059 |

**$K=2$ 时带符号版本多排除约 27 万个字，到 $K=24$ 只多 3 个**，没有真实循环被误排除；$K=S$ 时 $D>0$ 侧的幸存字为 `01`、`01011`（$Q=5$）、`00111101`（$Q=13$）([sc24.txt](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/scripts_comp/sc24.txt))。【启】原因很直接：$K$ 增大后 $\rho$ 与 $2^K-\rho$ 同为 $2^K$ 量级，$\pm$ 的差别只剩相对 $O(2^{-K})$ 的修正。对 $x_{\min}>2^{71}$ 的真实候选，代表元偏移可以忽略。**在任何渐近型判据里，+1 的符号要么经一阶正性进入，要么完全看不见。**

## 次序反转对符号对称、对 $|q|$ 敏感，只摸到 $Q_3$ 那一半

这一节修正之前的一个说法。[反转次数下界报告](反转次数下界.md)写的是"反转理论保留了 +1 的符号，丢掉的是 +1 的大小"。按本轮结果，准确的说法是：**它对符号是对称的；它保留的是 +1 的大小，但只在 $Q_3$ 因子上保留；它丢掉的是 $P$ 部分。** 这里 $D=P\cdot Q_3$，$P=2^a-3^b$，$Q_3=2^{2a}+2^a3^b+3^{2b}$。

【证】先看符号。对 3x−1，若 $Y>3^gX$，下一步差为 $3(Y-3^gX)-(3^gu-v)\ge3-1>0$，所以反转只能从 $3^gX=Y+j$（$j\ge1$）开始，并要求 $3j<3^gu-v$。$g\le1$ 无解；$g=2$ 只剩两型，$Y=9X-1$ 与 $Y=9X-2$，所要求的高度 $W\ge2+\beta$ 与 $W\ge3-\beta$ 与 3x+1 的表**逐行对应**。【算】$(a,b)=(11,7)$ 时 $P=-139<0$，$Q_3\mid c$ 的串是 3x−139 循环。在 $S=33,R=21$ 上找到 2 个（最小元 1495、1367，$W=3.091$、$3.636$），每个都恰有两次反转，位型为 $(2,1,1)$，换到 x 单位正是 $Y=9X-2$。镜像定理有了实例 ([theory.md Q3](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/theory.md))。

【证】再看大小。在 $n$ 单位下，反转要求 $3j<q(3^gu-v)$，$j\ge1$。$q=1$ 时最小 $g=2$；$|q|\ge5$ 时 $g=0$ 即可。**+1 在穿越不等式里的价值等于把高度平移 $\log_3|q|$**：3x+1 禁止比 1 更近的近平局，$T_q$ 允许近到 $1/|q|$。【算】在 $|q|<120$ 的 $T_q$ 循环中，$k\ge2$、$\beta\in(1/2,2/3)$ 的有 22 个，**其中 7 个违反 $W\ge3-\beta$**：3x+11（$W=1.857$，$g=1$ 反转），5 个 3x+59（$W$ 低至 1.2，含 $g=0$ 反转，两种方向都有），以及 3x−77（$W=2.182$，镜像方向）([theory.md Q3](../CollatzLean/research_notes/保留加一信息的%20GCD%20运算/theory.md))。

【证＋算】最后是算术强度。并行笔记证明了：$Q_3\mid c$ $\iff$ 约化分母整除 $P$ $\iff$ 每一列 $J_t=x_{t+a}-3^kx_t\in\mathbb Z$；order_reversal、two_swaps 与 reversal_sieve §3–4 对 3x+P 循环原样成立，只有 $X<2^{73}$ 的有限筛用到 $P\mid c$ ([反转次数下界/theory.md Q4](../CollatzLean/research_notes/反转次数下界/theory.md))。本轮在 $(a,b)=(5,3),(7,4),(8,5),(11,7)$ 上各取 4000 个随机串独立复核，两者 4000/4000 一致。3x+13 例也复核了：$S=24,R=15$ 上恰有 1 个循环，最小元 131，$W=2.750$，两次反转均为 $(2,1,1)$，x 单位下 $Y=9X+2$ 精确成立，与 3x+1 位型相同。由 $\gcd(P,Q_3)=1$ 得 $G=\gcd(c,P)\cdot\gcd(c,Q_3)$。反转理论看见因子 $\gcd(c,Q_3)$，GCD 判据看见完整的 $G$，二者合并后剩下的独立条件只有 $P\mid c/Q_3$，即在 $Q_3$ 整的串中区分 $q_s=1$ 与 $q_s\mid P$。**这仍是 3x+P 的 Belaga–Mignotte 型障碍**，3x+13 与 3x−139 的实例说明任何不显式使用 $P$ 部分大小的组合都会被它们通过。

## 文献里只有计算验证是 3x+1 专属的

【证】文献中 +1 的符号只以两种方式进入。第一种是阿基米德不等式：Kaneda 定理 2.1 中，$d>0$ 时用逆映射得到"后缀比值 $3^i/2^{\cdots}<1$"，$d<0$ 时用正向公式得到"前缀比值 $2^{\cdots}/3^i<1$"，两种情形配合 Baker 型下界给出**完全对称**的 $a_{\min}<|d|k^C$ ([Kaneda](https://arxiv.org/pdf/1010.6206))。Eliahou 判据中 $\log_2(3+1/m)$ 的"+"来自 $\prod(1+1/(3x_i))=2^S/3^K$，只用到 $\log_23$ 的单侧逼近 ([Halbeisen & Hungerbühler 1997, Theorem 2](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf))。Halbeisen–Hungerbühler 排除长度区间时说，第 17 个收敛子不危险，只是因为 $2^{p_{17}}-3^{q_{17}}$ 为负 ([同上 §4.4](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf))。对 3x−1 正好是另一侧收敛子起作用，**换的只是方向**。第二种是计算验证下界，例如 Hercher 用"全部 $\le3\cdot2^{69}$ 的整数进入平凡循环"推到 $m\le91$ 无 $m$-循环 ([Hercher, arXiv:2201.00406](https://arxiv.org/abs/2201.00406))，Eliahou 用 $2^{40}$ 得到长度 $\ge17{,}087{,}915$ ([MaRDI Q685592](https://portal.mardi4nfdi.de/entity/Q685592))。只有这一类事实对 3x−1 必然失效，因为 3x−1 有 $\{5,7,10\}$ 和 17 循环 ([OEIS A037084](https://oeis.org/A037084))。

天然的"带符号 gcd"候选是 Dedekind 和：它沿 Euclid 链逐步计算，对 $h\to-h$ 变号 ([Hall & Huxley 1993](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hallhuxl.pdf))，Euclid 步数的奇偶偏差也受它的符号控制 ([arXiv:2206.03214](https://arxiv.org/abs/2206.03214))。但检索**没有找到任何把 Dedekind 和或 Jacobi 符号用于 Collatz 循环的文献**。【启】而且按第一节的结论，$D>0$ 固定后符号已经用尽，Dedekind 和 $s(c\bmod D,D)$ 能提供的新信息只能是 $c\bmod D$ 的位置分布，不是 $\pm$ 号。用 Hasse 原理的语言说，$D\mid c$ 是全部有限位上的条件，+1 的符号是实位条件。Rozier–Terracol 研究的"paradoxical"序列（系数 $3^q/2^p<1$ 而迭代仍不下降）正是 +1 的加性贡献压过乘性收缩的情形 ([Rozier & Terracol, arXiv:2502.00948](https://arxiv.org/abs/2502.00948))，它也属于大小信息。未读到 Steiner 1977 原文、Simons 2005 全文和 Tao 2019 全文，"Simons 方法适用于 $3x\pm q$"只来自检索摘要。

## Conclusion

问题的重心从"如何保留 +1 的符号"移到了"如何保留 $q=1$ 并让它碰到 $P$ 部分"。符号 $\varepsilon$ 由 $D>0$ 一次付清，在渐近尺度上没有剩余价值；数值 $q$ 一直由 gcd 等式 $G=|D|$ 精确记录，但所有下游论证（取模、剩余类、齐次化、次序反转的 $Q_3$ 部分）都只用了它的一个对 3x+P 也成立的弱化。【猜】需要的是一个覆盖 $P$ 部分的单位格距不等式：在理想 $(c,D)$ 中找到一个可证非零、且由 x 单位尺寸可证小于 $D$ 的元素，即 [G2-relativize](../CollatzLean/G2-relativize.md) 的归结。用户提出的联合不等式 $\gcd(q,b_w)\cdot F(w)\ge1$ 恰好是这一形式：$\gcd$ 因子承载整除，$F(w)$ 承载"非零元至少相距 1"的大小信息，下一轮正研究它。

操作上有两条直接建议。第一，做 gcd 时把 Euclid 第一步的商与进位 $(k_t,\kappa_t)$ 一并保留：整数循环等价于全部 $\kappa_t=0$，这是 +1 唯一没被商掉的载体，也是把 $F(w)$ 写成可计算对象的自然入口。第二，任何新判据先过两道检验：对 $\pm1$ 的镜像（检查它是否只是在重新编码 $D>0$），以及对 3x+13、3x−139 这类 3x+P 循环（检查它是否碰到了 $P$ 部分）。只通过第一道检验的判据，在 $x>2^{71}$ 的尺度上不会带来新的排除力。
