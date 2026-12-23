# 三层纤维积重组：以奇偶串 w 为底的 a/b/c 三层，阿代尔解释与重组定理

记号（沿用项目报告）：奇偶串 $w$ 长 $S$、含 $K$ 个 1，1 的位置为 $s_0<\dots<s_{K-1}$；$D=2^S-3^K$；$c(w)=\sum_j3^{K-1-j}2^{s_j}>0$；仿射映射 $A_w(x)=(3^Kx+c)/2^S$，于是 $T^S=A_w$ 在奇偶串为 $w$ 的点上成立；循环点 $x_0=c/D$（3x+d 时为 $d\,c/D$）；$G=\gcd(c,|D|)$，$b_w=|D|/G$，带符号约化分母 $q_s=D/G$；$\sigma=\operatorname{sign}D$；$\Lambda=S\log2-K\log3$。旋转分子满足 $2c_{t+1}=3^{w_t}c_t+w_tD$，余数为 $\rho_t=c_t\bmod|D|$，进位为 $\kappa_t$。标签：【证】纸笔证明，【算】精确计算（脚本在 `scripts_theory/` 下，即 `C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\research_notes\三层纤维积重组\scripts_theory\f1.py`–`f3.py`，Python 大整数与 `Fraction`），【启】启发，【猜】猜想。

## Q1 "以 w 为底的纤维积"的精确化：阿代尔解释

### Takeaway
每个串 $w$ 确定**一个整体有理点** $x_0(w)=c/D\in\mathbb Q$。三层都是"嵌入 $\mathbb Q\to\mathbb Q_v$ 后再取商"：嵌入本身总是单射，信息只在**取商**时丢失。保留 $x_0$ 本身（对角）的纤维积是无损的，但也是同义反复：它只是 $w\mapsto x_0(w)$ 的图像。最小的精确不变量是一个整数，即**实现映射** $w\mapsto q_s(w)$。整数 3x+1 正循环 $\iff q_s(w)=+1$。真正的技巧是挑选一组中间商：它们的纤维积仍然精确，而且每一层都能**对一切 $w$ 统一地**估计。

### Cited Findings
- BSL 定理（Böhm–Sontacchi，Lagarias 表述）：对任意 0-1 向量，存在唯一的 $x\in\mathbb Q_{(2)}$，它在 $T$ 下周期为 $n$ 且奇偶序列以该向量开头；这样的有理数形如 $x=\rho/(2^\lambda-3^\omega)$ — [arXiv:1805.00133（Rozier，引 Lagarias）](https://arxiv.org/pdf/1805.00133)；"$T^\ell(x)=x$ 当且仅当 $x=\varphi(u)/(2^\ell-3^h)$" — [arXiv:2101.12747](https://arxiv.org/pdf/2101.12747)
- 3x+1 共轭映射 $\Phi$ 是 $\mathbb Z_2$ 上的螺线管型（solenoidal）双射，它把 2 进移位共轭到 $T$；Periodicity Conjecture 断言 $\Phi(\mathbb Q\cap\mathbb Z_2)=\mathbb Q\cap\mathbb Z_2$ — [Bernstein & Lagarias, Canad. J. Math. 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)
- 分母为奇数的有理数在 $\mathbb Z_2$ 中的展开最终是周期的 — [Rozier, Parity sequences…](https://www.ipgp.fr/~rozier/pub/Parity.pdf)
- 项目已证：gcd 看不见单位的符号，因为 $(D)=(-D)$；一旦 $D>0$，符号就由 $(S,K)$ 免费给出；+1 在 Euclid 第一步落进商与进位 $\kappa_t$；整数循环 $\iff$ 全部 $\rho_t=0\iff$ 全部 $\kappa_t=0$ — [保留加一信息的 GCD 运算.md](../../../reports/保留加一信息的%20GCD%20运算.md)
- 项目已证：分母规则 $\operatorname{den}(L)=b_w/\gcd(b_w,M_L)$；成比例比较的乘子分子含 $\Phi_1=P$，所以对 $P$ 部分盲（定理 4，多点 $\Phi_1$ 盲性） — [格距联合不等式.md](../../../reports/格距联合不等式.md)
- 项目已证：次序反转只摸到 $Q_3$ 部分 — [反转次数下界.md](../../../reports/反转次数下界.md)

### Inferences
**【证】命题 1.1（仿射余循环）。** $w\mapsto A_w$ 是从自由幺半群到仿射群 $\mathrm{Aff}(\mathbb Z[1/2])$ 的幺半群同态。具体地，$A_{uv}=A_v\circ A_u$，并且
$$c(uv)=3^{K_v}c(u)+2^{S_u}c(v).$$
循环点就是 $A_w$ 的不动点 $c/D$。【算】用 2000 对随机 $(u,v)$ 核对上式，失败 0 次（`f1.py`）。

**【证】命题 1.2（各位置上的动力学）。** 线性部分 $\lambda_w=3^K/2^S$ 满足乘积公式 $|\lambda|_\infty|\lambda|_2|\lambda|_3=1$，分位置看：
- $v=\infty$：$|\lambda|<1\iff D>0$。此时 $A_w$ 在 $\mathbb R$ 上压缩，不动点 $x_0>0$ 是吸引点。这一层就是 b 层。
- $v=2$：$|\lambda|_2=2^S$，在 $\mathbb Q_2$ 上扩张；但奇偶约束从 $\mathbb Z_2$ 里选出唯一点 $x^*_w=\Phi^{-1}$-像。因为 $D$ 是奇数，$x^*_w=c/D\in\mathbb Z_2$ 恒成立。所以**每个串都能在 2 进层实现**（BSL），a 层本身从不构成障碍。
- $v=3$：$|\lambda|_3=3^{-K}$，在 $\mathbb Z_3$ 上压缩；因为 $3\nmid D$，有 $x_0\in\mathbb Z_3^\times$（当 $K\ge1$）。这一层也免费。
- $v=p\nmid6D$：$|\lambda|_p=1$，$A_w$ 是 $\mathbb Z_p$ 的等距映射，不动点 $c/D\in\mathbb Z_p$ 自动成立。
- $v=p\mid D$：$\lambda\equiv1\pmod{p^{v_p(D)}}$。**在 $\mathbb Z/|D|$ 上，$A_w$ 就是平移 $x\mapsto x+\tau(w)$，其中 $\tau(w)=c\cdot2^{-S}\bmod|D|$**，因为 $3^K\equiv2^S\pmod D$。整数不动点存在 $\iff\tau(w)=0$。

这就是"剩余类忘掉仿射项 $+D$"的精确含义。模 $D$ 之后乘子退化为 1，+1 的全部信息落在平移量 $\tau$ 上。$\tau$ 与余数 $\rho$ 只差一个可逆因子：$\tau=\rho_0\cdot2^{-S}$。

**【证】表 1.3：各层映射及其核（即丢失的信息）。**

| 层 | 映射（$\mathbb Q\to$ 位置 $\to$ 商） | 核 / 丢失的信息 | 单独能判定什么 |
|---|---|---|---|
| a：2 进完整值 | $\mathbb Q\hookrightarrow\mathbb Z_{(2)}\subset\mathbb Z_2$ | 无（单射） | 全部，但读出需要 $x_0$ 本身（见命题 1.4） |
| a：有限精度 | $x\mapsto x\bmod2^M$（Terras 剩余，由前 $M$ 个奇偶位决定） | $2^M\mathbb Z_{(2)}$ | 无：每个串都可实现 |
| a：乘数参数 | $m=3$ 与 $(S,K)$；$\lambda=3^K/2^S$ | 换乘数 | 决定 $D$ 与 $c$ 的形式 |
| b：符号 | $\mathbb Q\to\mathbb R\to\{\pm\}$ | $\mathbb R_{>0}$（大小） | $\sigma=\operatorname{sign}D$ |
| b：大小 | $\mathbb Q\to\mathbb R$，$\Lambda=\sum_{\rm odd}\log(1+1/3x_t)$ | 无（但不可直接判整） | 尺寸界 $x_{\min}\le K/(3\Lambda)$ |
| c：分数部分 | $\mathbb Q\to\mathbb Q/\mathbb Z=\bigoplus_p\mathbb Q_p/\mathbb Z_p$，$x_0\mapsto\{x_0\}=F_{\rm carry}$ | $\mathbb Z$（整数部分，即大小与符号） | 整性（精确） |
| c：理想 | $x\mapsto(x)$，即 $(v_p(x))_p$ | $\{\pm1\}$ | 整性（精确），不含符号 |
| c：剩余 / 平移 | $\tau=c2^{-S}\bmod|D|$ | 仿射项（大小） | 整性（精确） |
| c：$Q_3$ 部分 | $v_p$，$p\mid Q_3$（反转判据） | $P$ 部分 | 只能判 $Q_3\mid c$ |
| c：有限位置集 $\Sigma$ | $v_p$，$p\in\Sigma$ | $\Sigma$ 之外的素数 | 对 $\gcd(q_s,\Sigma)=1$ 的串全盲（命题 3.1） |

**【证】命题 1.3（无损但平凡）。** 所有层取完整局部分量时，以 $W$ 为底的纤维积就是图像 $\{(w,x_0(w))\}$。相容性（各分量来自同一个 $x_0$）自动成立，因为 $x_0$ 是 $w$ 的函数。任何对"$w$ 是正整数 3x+1 循环"**精确**的中间不变量 $I(w)$，都必须决定指示量 $\mathbf 1[q_s(w)=1]$，即同时决定 $\sigma$ 与 $[b_w=1]$。精确的组合有：(符号, 理想)、(符号, $\mathbb Q/\mathbb Z$)、(符号, $\tau$)、(2 进完整值)、(2 进截断, 实数值)（见 Q2 的命题 2.3）。不精确的组合有：(符号, $Q_3$ 部分)、(符号, 有限 $\Sigma$ 上的整性)、(符号, 2 进截断)。所以纤维积框架的价值**不在于"不丢信息"**，因为精确组合很容易写出；价值在于每个分量能否**对一切 $w$ 统一地**被界住。

**【证】命题 1.4（2 进尾部同时编码 b 层与 c 层）。** 对 $x_0=n/b$（$b>0$ 为奇数，既约），$x_0$ 的 2 进数字最终是周期的，周期为 $\operatorname{ord}_b(2)$。周期为 1 当且仅当 $b=1$。此时尾部为 $0^\infty$ 当且仅当 $x_0\ge0$，为 $1^\infty$ 当且仅当 $x_0<0$。所以**仅凭 2 进整数 $x^*_w$ 的数字串，就能同时读出符号（b）与 $b_w$（c）**。【算】在 8 个串上核对（单行脚本，未存档；取 400 位 2 进数字的后 200 位求最小周期）：`01` 给出 $x_0=2$，尾部 $0^\infty$；3x−1 的三个串在 $d=+1$ 下给出 $x_0=-1,-10,-136$，尾部都是 $1^\infty$；`01011` 的 $x_0=58/5$ 尾部周期为 4，`00111101` 的 $908/13$ 周期为 12，`001011` 的 $116/37$ 周期为 36，`00010111` 的 $824/175$ 周期为 60，每一个都等于 $\operatorname{ord}_{b_w}(2)$。代价在于：读出尾部需要约 $\log_2x_0+\operatorname{ord}_{b_w}(2)$ 位数字，这与直接算出 $x_0$ 一样多。

### Gaps
- 检索没有找到任何把 Collatz 循环问题写成阿代尔或纤维积形式的文献。上面的表与命题都是在本笔记中直接推导的。
- 共轭映射 $\Phi$ 本身不与数字移位交换，所以"奇偶串 $w^\infty$"（$\Phi$ 一侧）与"$x^*_w$ 的数字尾部"（命题 1.4 一侧）之间的组合关系，除了 BSL 之外没有找到显式描述。

## Q2 乘积公式作为黏合：它推出什么，是否有新东西

### Takeaway
把 $\prod_v|x|_v=1$ 用于可由串计算的量，**恰好**重现项目已有的三样东西：格引理 $|L|\ge1/b_w$（因而"整数 $\ge1$"）、分母规则，以及无穷位置的 $\Lambda$ 恒等式。在有限位置上，循环乘积恒等式只是伸缩求和，不含信息。乘积公式是一个**等式**，只在各位置之间重新分配"大小"。真正把不同位置**以不等式**连起来的工具是 Baker（∞ 配 S-单位 $\{2,3\}$）、Yu 的 $p$ 进 Baker，以及子空间定理与 Corvaja–Zannier 的 gcd 界（∞、2、3 联合）。本轮发现的唯一新形式是 a×b 缺陷格 $(2^S/D)\mathbb Z$（命题 2.3），但它精确地化归为平移量 $\tau$，不带新信息。

### Cited Findings
- Bugeaud–Corvaja–Zannier：对乘法独立的 $a,b\ge2$ 与任意 $\varepsilon>0$，当 $n$ 充分大时 $\gcd(a^n-1,b^n-1)<\exp(\varepsilon n)$，证明方法是把子空间定理用于 S-单位与 S-整数的线性组合 — [MPIM 摘要](https://www.mpim-bonn.mpg.de/print/6588)；[Corvaja–Zannier, arXiv:math/0311030](https://arxiv.org/pdf/math/0311030)；[Ailon–Rudnick, arXiv:math/0202102](https://arxiv.org/pdf/math.NT/0202102)
- 已发表的循环排除证明只用过三处"整数 $\ge1$"：$D\ne0$ 经 Rhin 下界、链方程中的 $a_i\ge1$、计算验证的 $x_{\min}>X_0$；三者都随 $q$ 线性缩放 — [格距联合不等式.md，引 Simons–de Weger](../../../reports/格距联合不等式.md)；[Simons–de Weger v1.44](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)
- 格引理：循环元素张成的 $\mathbb Z$-模恰为 $(1/q_s)\mathbb Z$ — [格距联合不等式.md](../../../reports/格距联合不等式.md)

### Inferences
**【证】命题 2.1（"整数 $\ge1$" 就是乘积公式）。** 对 $x\in\mathbb Q^\times$，
$$|x|_\infty=\prod_p|x|_p^{-1}\ge\prod_p\max(1,|x|_p)^{-1}=\frac1{\operatorname{den}(x)}.$$
取 $x=L$ 为循环元素的 $\mathbb Z[1/6]$ 线性组合：$\operatorname{den}(L)\mid b_w/\gcd(b_w,M_L)$（分母规则），于是 $|L|\ge\gcd(b_w,M_L)/b_w$。整数循环（$b_w=1$）给出 $|L|\ge1$。也就是说，c→b 方向的黏合**完全**由乘积公式承担，而它对 3x+q 只给出 $|x|\ge1/q$，这正是项目里反复出现的"随 $q$ 缩放"现象的来源。

**【证】命题 2.2（循环乘积在各位置上的分解）。** 由 $\prod_t x_{t+1}/x_t=1$ 在每个位置 $v$ 取对数：
- $v=\infty$：$\Lambda=\sum_{w_t=1}\log(1+\frac1{3x_t})$。这是非平凡等式，因为 $\log(1+u)\approx u$ 把大小与 $\Lambda$ 联系起来。
- $v=p\ge5$：$\sum_{\rm odd}[v_p(3x_t+1)-v_p(x_t)]=0$。由于 $3x_t+1=2^{a_t}x_{t'}$（$t'$ 为下一个奇位），这是伸缩求和，恒成立。Iwasawa 对数 $\log_p$ 的版本同样伸缩：$S\log_p2-K\log_p3=\sum[\log_p(3x_t+1)-\log_p(3x_t)]$ 化为 $0=0$。
- $v=2,3$：只是在计数（$v_2$ 的游程与 $3\nmid x_t$）。

所以在一切位置中，**只有无穷位置给出含信息的等式**。

**【证】命题 2.3（a×b 缺陷格）。** 令 $y_M=x_0\bmod2^M\in[0,2^M)$（a 层，只用前 $M$ 位奇偶），$r=c/D\in\mathbb R$（b 层），缺陷 $\Delta_M=r-y_M$。那么：
1. $D y_M\equiv c\pmod{2^M}$，所以 $\Delta_M\in(2^M/D)\mathbb Z$。
2. $m_M:=D\Delta_M/2^M\equiv c\cdot2^{-M}\pmod{|D|}$。取 $M=S$ 时 $m_S\equiv\tau(w)$。
3. 若 $0\le r<2^M$，则 $w$ 是正整数循环 $\iff\Delta_M=0$。
4. 对最小旋转有 $x_{\min}\le K/(3\Lambda)$，所以只要 $K/(3\Lambda)<2^S$（除极端近临界串外都成立），取 $M=S$ 就够了。

【算】在 $S\le18$ 的全部 31,041 个 Lyndon 字上核对第 1、2 条，**失败 0 次**；$\Delta_S=0$ 只出现在 `01`（$r=y=2$）（`f1.py`）。

【启】缺陷格的间距 $2^S/D\approx1/\Lambda$（项目三倍类中约 $6\times10^{10}$）远大于格引理的 $1/b_w\le1$，初看像一个强得多的格。但 $\Delta$ 的取值范围 $(-2^S,r]$ 也放大了同样的倍数，可能取值约 $|D|$ 个，恰好是 $\tau\in\mathbb Z/|D|$。所以**把 ∞ 与 2 两个位置黏合，得到的仍然是 c 层的平移量**，没有新信息。这与项目里"每条路最后都回到 $\rho_t$ 动力学"的经验一致。

**【证】命题 2.4（$D$ 与 $c$ 上的乘积公式是同义反复）。** $|D|_2=|D|_3=1$，所以 $|D|_\infty\prod_{p\mid D}|D|_p=1$ 恒成立。整数循环 $\iff\prod_{p\mid D}|c|_p\le|D|^{-1}\iff D\mid c$，仍是原条件。

**【启】真正的跨位置不等式（黏合定理）目录。**

| 黏合方向 | 工具 | 用在何处 |
|---|---|---|
| c→b | 乘积公式（命题 2.1） | "$x\ge1$"，格引理 |
| a→b | Baker / Rhin：$|\Lambda|\ge e^{-C\log K}$，处理 S-单位 $2^S3^{-K}$ | Steiner、Simons–de Weger |
| a→c | Yu 的 $p$ 进 Baker：$v_p(2^S-3^K)$ 有界 | $D$ 的素因子结构 |
| a→c（双窗口） | 子空间定理与 Corvaja–Zannier：$\gcd(2^S-3^K,2^{s'}-3^{r'})\le|D|^{o(1)}$（非成比例时，除有限例外） | 非成比例窗口能看见 $P$ |
| b↔c | 计算验证 $x_{\min}>2^{71}$ | 尺寸界 |

由此得到一个解读：已有的 $m$-循环证明本身就是一个三层纤维积。a 层贡献 Baker 下界，b 层贡献 $\Lambda$ 恒等式，c 层通过乘积公式贡献 $x\ge1$（以及链上的 $a_i\ge1$）。它在 $m$ 无界时失效，原因是 c→b 的黏合只给出 $x\ge1$，而需要的是 $x\ge2^{cK}$。

### Gaps
- 没有找到把子空间定理直接用于循环方程 $x(2^S-3^K)=\sum_j3^{K-1-j}2^{s_j}$ 的文献。把它看成 $K+2$ 项的 S-单位方程时，已知的解数界随项数指数增长，对 $K\to\infty$ 无用；这一点是推断，没有找到文献给出具体数字。
- 关于 Yu 的 $p$ 进下界与 Rhin 常数，本轮没有逐篇核对原文，常数取自项目报告中的引用。

## Q3 障碍族测试：哪一层分离它，分离在公共 $w$ 下是否保留

### Takeaway
每个障碍族都被**某一层**分离；在以 $w$ 为底的纤维积里，分离永远保留，因为每个串恰好落在实现映射 $q_s^{(m)}$ 的一根纤维中。困难不在信息丢失，而在于 c 层的判断（$q_s=1$？）**依赖乘数**（5x+1），而且**依赖全部素数**（3x+P 与有限位置集定理）。四个"共享不变量"候选（$q_s$、$(\sigma,\tau)$、进位 $\kappa$、2 进 $x^*_w$）都精确，也都等价于算出 $q_s$。

### Cited Findings
- Belaga–Mignotte 把 3x+1 嵌入 3x+d 族，$d$ 是 $S_d$ 的不动点；实验支持"对 $\gcd(d,6)=1$，正循环只有有限个"的猜想 — [Belaga & Mignotte, Exp. Math. 7(2) 1998](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)；Kaneda 给出 3x+d 循环最小元的界，并陈述了有限性猜想 — [arXiv:1010.6206](https://arxiv.org/pdf/1010.6206)
- 5x+1 的循环 $\{1,3,8,4,2\}$ 满足二择定理全部尺度不变假设；−17 循环需要用正性排除；3x+P 循环由数值层分离 — [零点刚性与多窗口排除.md](../../../reports/零点刚性与多窗口排除.md)
- 自动机、多尺度与双零点判据都放过 −5/−17 循环 — 项目记忆 `negative-cycle-obstruction.md`
- 每个本原串恰好属于一个带符号的 $d=q_s$；$S\le24$ 的 1,465,019 个 Lyndon 字中 $|q_s|=1$ 的只有 4 个 — [保留加一信息的 GCD 运算.md](../../../reports/保留加一信息的%20GCD%20运算.md)

### Inferences
**【证＋算】表 3.1（各族在三层上的状态）。**

| 族 | a 层（2 进与乘数） | b 层（符号与大小） | c 层（整性） | 分离层 | 公共 $w$ 下是否保留 |
|---|---|---|---|---|---|
| 有理循环（$b_w>1$） | 可实现（BSL） | $D>0$ 即可 | 失败 | c | 保留：$q_s\ne\pm1$ |
| 3x+P（如 3x+13） | 可实现 | 正 | 只在 $P$ 部分失败；$Q_3$ 部分通过 | c，且必须是 $P$ 部分 | 保留，但一切 $\Phi_1$ 盲的判据放过它 |
| 3x−1 / 负循环（−1、−5、−17） | 可实现 | **失败**（$D<0$） | 通过（$b_w=1$） | b | 保留：$q_s=-1$ |
| 5x+1 $\{1,3,8,4,2\}$，串 `11000` | 乘数 $m=5$ | 正 | 在 $m=5$ 下通过 | a（乘数参数） | 保留：同一个串在 $m=3$ 下有 $c=5$、$D=23$，$q_s=23$；在 $m=5$ 下有 $c=D=7$，$q_s=1$【算 `f2.py`】 |
| Belaga–Mignotte 3x+d | 每个串都在 $d=q_s(w)$ 处实现 | 符号 $=\sigma$ | 只在 $d=q_s$ 时通过 | c（数值） | 保留：纤维结构本身 |

**【证】命题 3.1（有限位置集不够用）。** 设 $\Sigma$ 是有限素数集，判据只用"$x_0$ 在 $\Sigma$ 上整"、符号与 2 进有限精度。那么每个 $q_s(w)$ 与 $\Sigma$ 互素且 $q_s>0$ 的串都通过它。证明：这样的串满足 $v_p(x_0)\ge0$ 对 $p\in\Sigma$，符号为正，2 进层自由。【算】$D>0$ 的非平凡 Lyndon 字中，在全部 $p\le50$ 上都整的比例，$S=10..18$ 依次为 0.26、0.39、0.28、0.36、0.43、0.55、0.43、0.46、0.27，没有趋于 0 的迹象（`f1.py`）。所以**任何固定的有限位置集都给不出证书**；c 层必须触及随 $w$ 移动的素数 $p\mid D(w)$。这是 Hasse 类比失效的真正位置（见 Q4）。

**【证】命题 3.2（共享不变量候选，全部精确，全部等价于 $q_s$）。**

| 候选 | a 层怎么读 | b 层怎么读 | c 层怎么读 | 精确判据 |
|---|---|---|---|---|
| $q_s(w)$ | 由 $(m,S,K,w)$ 计算 | 符号 | $|q_s|$ | $q_s=1$ |
| $(\sigma,\tau(w))$ | $\tau=c2^{-S}\bmod|D|$ 由串算出 | $\sigma$ | $\tau=0$ | $\sigma=+,\tau=0$ |
| 进位 $\kappa\in\{-1,0,1,2\}^S$ | 字母表与奇偶约束 | $f_0=-c(\kappa)/D\in[0,1)$ | $\kappa\equiv0$ | $\kappa\equiv0$ 且 $D>0$ |
| 2 进 $x^*_w$ | 数字 | 尾部 $0^\infty$ 还是 $1^\infty$ | 尾部周期 $\operatorname{ord}_{b_w}(2)$ | 尾部为 $0^\infty$ |

【启】每一行的"c 层读法"都是完整的猜想。进位 $\kappa$ 是其中唯一让三层**各自都有非平凡约束**的对象：a 层给出字母表 $\{-1,0,1,2\}$，b 层给出 $|c(\kappa)|<D$，c 层给出 $\kappa\equiv0$。所以如果要选一个"处理后回来仍保留处理前信息"的公共载体，$\kappa$ 最合适。但项目已证 (N)"$c(\kappa)\ne0$" 等价于猜想（[格距联合不等式.md](../../../reports/格距联合不等式.md)）。

**【启】为什么"某一层就能杀掉，但单层判据看不见其他层"。** 由表 3.1，a 层在固定乘数下从不构成障碍，b 层只贡献 1 位信息（$\sigma$）外加尺寸。实质性的分离全部在 c 层，而且必须同时满足三条：（i）对 3x−1 镜像不对称，即用到 $\sigma=+$；（ii）看见 $P$ 部分；（iii）依赖 $m=3$。项目里已试过的每个判据都至少缺一条。

### Gaps
- 5x+1 的其余两个循环（$\{13,\dots\}$、$\{17,\dots\}$）没有在本轮重算。
- "3x+d 正循环有限"至今只是猜想；Belaga–Mignotte 2006 年的表覆盖 $1<d<20000$，本轮没有取得原表。

## Q4 Hasse 原理与 Brauer–Manin 类比

### Takeaway
固定 $w$ 时，"簇"是零维线性方程 $Dx=c$。Hasse 原理平凡地成立（$\mathbb Z=\mathbb Q\cap\prod_p\mathbb Z_p$，再加 $\mathbb R$ 上的符号），Brauer–Manin 障碍是空的。**对 $d=1$，不存在"处处局部可实现、但整体不可实现"的串**：有理循环在 $p\mid b_w$ 处局部失败，3x+q 循环满足的是另一个方程（$d=q$）。真正的现象发生在**族**上：坏位置 $p\mid D(w)$ 随 $w$ 移动，所以合适的类比是"族中局部可解纤维的计数"（Serre 问题、Loughran–Smeets）以及指数型局部-整体原理（Skolem、Bertók–Hajdu），而不是单个簇上的 Brauer–Manin。数值上，按局部密度乘积给出的期望，与各纤维 $q_s=q$ 的实际计数高度吻合。这说明在 $S\le22$ 的尺度上，**没有可见的互反律型隐藏关联**。

### Cited Findings
- Loughran–Smeets 研究族中有有理点的纤维的计数，并给出局部处处可解纤维数的上界 $B^{n+1}/(\log B)^{\Delta(\pi)}$；当 $\Delta=0$ 时，局部处处可解纤维的比例是局部密度之积 — [Loughran & Smeets, GAFA 2016, arXiv:1511.08027](https://arxiv.org/pdf/1511.08027)
- Bertók–Hajdu 提出指数型丢番图方程的 Hasse 型原理：无非负整数解，当且仅当对某个合适的模 $m$ 无同余解。这是 Skolem 猜想的一个变体，已证明对"几乎所有"方程成立，一般情形仍是猜想 — [Bertók & Hajdu, Math. Comp. 85 (2016), arXiv:1407.6499](https://arxiv.org/pdf/1407.6499)；[Hajdu 报告幻灯片](https://www.renyi.hu/conferences/erdos100/slides/hajdu.pdf)
- 3x+d 框架：$d$ 是 $S_d$ 的不动点 — [Belaga & Mignotte 1998](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)

### Inferences
**【证】命题 4.1（单个串上的 Hasse 原理平凡成立）。** 整模型 $\mathcal X_w=\operatorname{Spec}\mathbb Z[x]/(Dx-c)$。$\mathcal X_w(\mathbb Z_p)\ne\varnothing\iff v_p(c)\ge v_p(D)$，$\mathcal X_w(\mathbb Z)\ne\varnothing\iff D\mid c$，所以"处处局部"推出"整体"（$\mathbb Z$ 是 PID，一元线性方程）。正性只在 $\mathbb R$ 上读，独立于有限位置。零维簇 $\operatorname{Spec}\mathbb Q$ 上 Brauer 类的赋值是常数，Brauer–Manin 配对平凡。结论：**单个串上不可能有 BM 型障碍**。

**【证】命题 4.2（互反律只看得见 a 层）。** Hilbert 互反律或二次互反律用于 $2,3,D$ 生成的元素时，得到的关系对一切串都成立。例如 $2^S\equiv3^K\pmod D$ 推出 Jacobi 符号恒等式 $(2/D)^S=(3/D)^K$；又 $D\equiv-3^K\pmod8$（$S\ge3$），所以 $(2/D)$ 由 $K$ 的奇偶决定。这些都是 $(S,K)$ 层面的恒等式，**不含循环信息**。要看见循环必须涉及 $c$ 或 $x_t$，而整数循环使 $c\equiv0\pmod D$，相应符号退化为 0。乘积公式 $\sum_v\log|x|_v=0$ 是 $\mathrm{GL}_1$ 的互反律，Q2 已说明它在有限位置上伸缩、在 ∞ 上给出 $\Lambda$ 恒等式。

**【算】命题 4.3（局部密度启发式与纤维计数，`f2.py`、`f3.py`）。** 设 $c\bmod|D|$ 像随机数，则 $P(q_s=q)=\varphi(|q|)/|D|$（要求 $q\mid D$ 且符号匹配）。对 $S\le22$ 的全部 Lyndon 字：

| $q$ | 观测 | 朴素期望 | 加 b 层过滤 $x_{\min}\ge1/|q|$（$S\le20$） |
|---|---:|---:|---:|
| +1 | 1（仅 `01`） | 4.05 | 2.45（含 `01` 自身贡献 1） |
| −1 | 3 | 3.05 | 3.02 |
| 5 | 3 | 3.89 | 3.30 |
| 13 | 8 | 9.12 | 8.84 |
| −23 | 8 | 8.78 | 8.77 |
| 47 | 6 | 7.00 | 6.40 |
| 37 | 3 | 4.14 | 4.12 |
| −17 | 2 | 2.20 | 2.20 |

【启】各纤维的观测值都落在 Poisson 涨落之内。$q=+1$ 的偏低（观测 1，期望 2.45，扣掉 `01` 后为 0 对 1.45，$P\approx0.23$）不显著。这说明：在已检验的范围内，c 层数据 $c\bmod D$ 与 a、b 层数据**统计上独立**，看不到任何"互反律型"的整体约束。如果存在 BM 型障碍，它应当表现为某些纤维被系统性压低，而数据中没有出现。

**【启】过滤的作用就是 c→b 黏合。** 朴素和 $\sum_{D>0}1/D$ 按 $S$ 分段约为 $1/S$，对数发散。这是因为 $K\approx S/2$ 的大量串有 $D\approx2^S$。实际上这些串的实循环点 $x_{\min}<1$，乘积公式（整数 $\ge1$）直接排除了它们。加上过滤后，每个 $S$ 的贡献从 $S=20$ 的 0.052 降到 0.0131（`f3.py`）。【猜】在 Barina 的 $x_{\min}>2^{71}$ 过滤下，剩下的质量只来自 $\Lambda$ 极小的近临界串，启发式期望应当收敛到远小于 1，但本轮没有计算这一数值。

**【猜】命题 4.4（"族上的 Skolem 型原理"的正确形式）。** 对固定的 $(S,K)$，模 $D$ 本身就是一个证书（$\tau(w)\ne0$），所以逐 $(S,K)$ 的 Skolem 型陈述是平凡的。非平凡的形式应当是：**存在一个与 $(S,K)$ 无关、只依赖有界信息的模数族**来证明 $q_s\ne1$。命题 3.1 表明，它不能是固定的有限素数集。类比 Bertók–Hajdu，"模数"只能取 $D$ 的因子，例如非成比例窗口的 $\gcd(D,D')$，而 Corvaja–Zannier 说这样的 gcd 是 $|D|^{o(1)}$，几乎总是 1。这是项目里"非成比例二阶差"路线在 Hasse 语言下的翻译。

### Gaps
- 没有找到把 Brauer–Manin 或 Loughran–Smeets 框架用于 Collatz 的文献；上面只是结构类比。
- $W$ 不是代数簇（指数 $S,K,s_j$ 在变），所以没有现成的"族上 Brauer 群"可用。能否把 $W$ 嵌入某个 S-单位簇的整点族、从而定义一个非常值 Brauer 类，仍是开放问题。

## Q5 交付：$F(a,b,c;w)$ 的定义与重组定理

### Takeaway
$F(w)$ 可以写成一个带相容映射的三元组：仿射元 $A_w$（a 层）、实数据 $(\sigma,r)$（b 层）、平移量 $\tau$（c 层）。重组定理是若干精确等价，都能直接证明。**新的相容条件只有语言上的新**（仿射平移、a×b 缺陷格、2 进尾部读符号与分母），信息上都等价于项目已用过的 $G=|D|$、$D>0$、$\rho/\kappa$ 动力学。这次重述本身没有带来新的杠杆。杠杆只可能来自一条**跨层不等式**（Baker 或子空间定理型），而且它必须对一切 $K$ 统一成立、看见 $P$ 部分，并用到 $m=3$。

### Cited Findings
- 进位分解：$f_{t+1}=(3^wf_t-\kappa_t)/2$，$\kappa\in\{-1,0,1,2\}$，$f_0=-c(\kappa)/D$；$\kappa\equiv0\iff b_w=1$ — [格距联合不等式.md](../../../reports/格距联合不等式.md)
- 余数与商的分离递推，在 $S\le18$ 的 31,041 个字上失败 0 次 — [保留加一信息的 GCD 运算.md](../../../reports/保留加一信息的%20GCD%20运算.md)
- BSL 与共轭映射 — [Bernstein & Lagarias 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)

### Inferences
**定义 5.1。** 对乘数 $m=3$ 与本原串 $w$，令
$$F(a,b,c;w)=\big(\underbrace{A_w=(\lambda_w,\,c(w)/2^S)}_{a},\ \underbrace{(\sigma,r)=(\operatorname{sign}D,\,c/D)}_{b},\ \underbrace{\tau=c\,2^{-S}\bmod|D|}_{c}\big).$$
相容映射如下：
- $\pi_{a\to b}$：$\sigma=\operatorname{sign}(1-\lambda_w)$，$r=\mathrm{Fix}_{\mathbb R}(A_w)$；
- $\pi_{a\to c}$：$\tau=A_w|_{\mathbb Z/|D|}$ 的平移量（命题 1.2）；
- $\pi_{a\times b\to c}$：$D(r-y_S)/2^S\equiv\tau$（命题 2.3）；
- 2 进读出：$x^*_w$ 的尾部 $\leftrightarrow(\sigma,\operatorname{ord}_{b_w}(2))$（命题 1.4）；
- 公共载体：进位 $\kappa(w)$，满足 $\kappa\equiv0\iff\tau=0$。

**【证】定理 5.2（重组定理）。** 对本原串 $w\ne$ `01` 的旋转，下列各条等价：
1. $w$ 是 3x+1 的正整数循环的奇偶串；
2. $\sigma=+$ 且 $\tau(w)=0$；
3. $q_s(w)=+1$；
4. $\sigma=+$ 且 $\kappa(w)\equiv0$；
5. $x^*_w$ 的 2 进尾部为 $0^\infty$；
6. 当 $K/(3\Lambda)<2^S$ 时，对最小旋转有 $\Delta_S=0$，即 Terras 剩余等于实循环点。

证明：1⇔3 是带符号分类（项目已证）；2⇔3 由命题 1.2 与 $\gcd(2,D)=1$ 得到；4 来自进位分解；5 是命题 1.4；6 是命题 2.3。【算】在 $S\le18$ 全部字上，2、3、6 三条一致（`f1.py`）。

**表 5.3：相容条件的新旧对照。**

| 条件 | 状态 |
|---|---|
| $\sigma=+$（$D>0$） | 已用（GCD 报告：符号免费） |
| $G=|D|$ / $q_s=1$ | 已用 |
| $\rho_t$、$\kappa_t$ 动力学 | 已用 |
| $\Lambda$ 恒等式与 $x\ge1$ | 已用（经典） |
| 仿射平移 $\tau=c2^{-S}\bmod|D|$ | **语言新**，信息上等于 $\rho_0$ |
| a×b 缺陷格 $(2^S/D)\mathbb Z$ | **形式新**，信息上等于 $\tau$ |
| 2 进尾部同时读出 $\sigma$ 与 $b_w$ | 项目内新，数学上是标准事实 |
| 局部密度匹配（命题 4.3） | **新的经验结论**：$c\bmod D$ 与 a、b 层统计独立 |
| 有限位置集不足（命题 3.1） | 新的明确陈述（此前只隐含在 3x+P 分析里） |

**【启】是否有杠杆。** 没有，至少没有直接的。纤维积的精确性很容易达到，Q1 列出了多个精确组合。难点始终是：c 层的读出（$\tau=0$？）要对随 $w$ 移动的素数 $p\mid D(w)$ 统一地做出，而现有黏合工具里只有乘积公式能统一使用，可它只给 $x\ge1$。可以继续推进的方向只有一条：在 a→c 方向寻找对 $P$ 可见的 Corvaja–Zannier 型不等式，把 $\tau$ 与一个非成比例窗口的平移量 $\tau'$ 联系起来。这就是项目已有的【猜】"非成比例二阶差的 (N)+(B)"。

**【猜】可检验的下一步。** 对非成比例窗口 $(s',r')$，同一个循环在 $\mathbb Z/\gcd(D,D')$ 上同时是两个平移，平移量分别为 $\tau$ 与 $\tau'$。按 Corvaja–Zannier，$\gcd(D,D')$ 几乎总是 $|D|^{o(1)}$，所以这条联合约束只能在 $p$ 进精度 $|D|^{o(1)}$ 上起作用。它要产生矛盾，必须与 b 层的尺寸界（$x_{\min}>2^{71}$、$X(\Lambda')^2<1$）配合，形成一个 S-单位型乘积不等式。本轮没有构造出这样的不等式。

### Gaps
- 定理 5.2 第 6 条中的条件 $K/(3\Lambda)<2^S$：本轮没有对项目三倍类做数值检验。按 $\Lambda\approx1.65\times10^{-11}$、$K\approx2.2\times10^{11}$ 估算，$K/(3\Lambda)\approx4.4\times10^{21}\ll2^S$，应当成立，但这只是估算。
- 没有找到能把 $\tau$ 与 $\tau'$ 统一联系起来的已知不等式；Corvaja–Zannier 的界是无效的（ineffective），无法直接用于有限化。
