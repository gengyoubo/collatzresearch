# Skolem–Mahler–Lech 与 Strassmann 能否控制带权二阶差 $z_t$ 的精确零点（情况 A）

日期 2026-12-23。标记：【证】纸笔证明，【算】精确计算，【启】启发，【猜】猜想。脚本在 `C:\Users\gengy\AppData\Local\Temp\claude\s\282334157074\scratchpad\padic\`（`python -I` 运行，均 <1 分钟）：`core.py` 公共例程（循环点、$z_t$、$x^*_W$，全部 `Fraction`），`phi.py` 共轭映射的可微性与 Mahler 系数，`dft.py` 循环上 $z_t$ 的 Fourier 支撑，`family.py` 字族 $uv^n$ 的递推与零点，`strass.py` 7-adic Strassmann 指标。临时目录可能被清理。未改动任何用户文件。

记号沿用 [非比例二阶差三条件.md](../../../reports/非比例二阶差三条件.md)：$z_t=x_t-2\cdot3^{q'-N_t(p)}x_{t+p}+3^{2q'-N_t(2p)}x_{t+2p}=\mu_L(x_t-x^*_{W_t})$，$W_t=w[t,t+2p)$，项目 $S=3a\approx3.4\times10^{11}$，伙伴 $(p,q')$，$\gcd(p,S)=1$。

**结论先行。**
1. 【证】SML 与 Strassmann 只对"低复杂度参数化"给出零点有限性或计数。循环位置 $t\in\mathbb Z/S$ 上，$t\mapsto z_t$ 是周期序列，作为线性递推是**完全退化的**（特征根全是 $S$ 次单位根），所以 SML 在 $t$ 方向上是空话；ESS、Schmidt、Amoroso–Viada 的界都要求非退化，而且以阶数为输入，阶数 $\approx S$ 时界是天文数字。
2. 【证】【算】唯一真正有效的场景是**字族**：$w_n=uv^n$（窗口固定、位置固定）时，$D_n(x_0(w_n)-x^*_W)$ 恰好满足特征多项式 $(E-2^s)(E-3^k)(E-1)$ 的三项递推。于是零点集要么是全体 $n$（只在 $u,v$ 全为 1，即不动点 $-1$ 时出现），要么至多 2 个（指数和的 Descartes 法则），$\ell$-adic Strassmann 指标也给出每个剩余类的显式上界。265 个随机族中，除这两类，没有一个族在 $n<40$ 内有零点。
3. 【证】项目的循环是**一个**字，不是参数族中的一员；把它嵌入族 $uv^n$ 只控制"同族其他成员"的零点，不控制它自身的 $S$ 个位置。所以这条路线不能给出 $|E|$ 小于 signed_lower §5 的门槛 $2.37\times10^9$。
4. 【算】自然的 2-adic 参数化（Lagarias/Bernstein–Lagarias 共轭 $\Phi$）不是解析函数：其逆 $Q=\Phi^{-1}$ 的 Mahler 系数满足 $v_2(a_k)-v_2(k!)\approx-k$，差商在周期点 1 处按周期 4 振荡而不收敛。Strassmann 无从下手。3-adic 方向上，$x_t$ 是"过去字"在 Cantor 空间上的连续函数，同样没有解析结构。
5. 【启】Collatz 文献中的 $p$-adic 工作（Lagarias、Bernstein–Lagarias、Monks、Rozier、Tao、Siegel）都用 2-adic/3-adic 的**连续性、测度、Fourier**，没有用 SML/Strassmann 计零点的先例。本轮未检索到任何先例。

---

## Q1. 定理的精确陈述与定量版本（含 2026 年底状态）

### Takeaway
SML 说的是：线性递推的零点集等于有限个算术级数之并再加一个有限集；非退化时零点有限。经典证明走 $p$-adic 插值和 Strassmann 定理（一个非零的 $p$-adic 收敛幂级数在 $\mathbb Z_p$ 上的零点个数，不超过最大系数中最后一个的指标）。定量结果都只依赖**阶数**（或根的个数与重数），对低阶有效；阶数大时界会爆炸。本轮没找到经典 Skolem 问题（判定是否有零）在 2026 年底被解决的证据。

### Cited Findings
- SML 定理：递推序列 $a_h=\sum_iA_i(h)\alpha_i^h$ 若有无穷多零点，零点"周期地出现"。精确地说，零点集是有限个完整算术级数之并，加上预周期中有限个孤立零点。若有无穷多零点，序列必退化，即某个 $\alpha_i/\alpha_j$ 是单位根 — [Encyclopedia of Mathematics: Skolem–Mahler–Lech theorem](https://encyclopediaofmath.org/wiki/Skolem-Mahler-Lech_theorem)
- 历史：Skolem 原始论证由 Mahler 推广到代数数域，再由 Lech 与 Mahler 推广到任意特征 0 的域；Cassels 给出了绕开技术细节的嵌入论证 — [EoM](https://encyclopediaofmath.org/wiki/Skolem-Mahler-Lech_theorem)。（年份 Skolem 1934、Mahler 1935、Lech 1953 是通行说法，EoM 页面本身没写年份。）
- $p$-adic 证明：取素数 $p$，使每个根满足 $\alpha_i^{p-1}\equiv1\pmod p$。对每个剩余类 $r\bmod(p-1)$，$m\mapsto a_{r+(p-1)m}$ 延拓为单位圆盘上的 $p$-adic 解析函数。若它在单位圆盘中有无穷多零点，就恒为零，于是零点成公差 $p-1$ 的级数。van der Poorten–Rumely 指出只要 $n$ 个零点（$n$ 为阶数）就够 — [EoM](https://encyclopediaofmath.org/wiki/Skolem-Mahler-Lech_theorem)
- 用 Mahler 系数写的 SML 证明：递推序列经 Mahler 展开延拓到 $\mathbb Z_p$；Strassmann 定理说非零解析函数只有有限个零点；参考 Schikhof《Ultrametric Calculus》 — [Evan Chen, p-adic analysis 第二部分](https://blog.evanchen.cc/p-adic-2/)
- Evertse–Schlickewei–Schmidt（Annals 2002）：$K$ 为特征 0 的域，$\Gamma\subset(K^*)^n$ 秩为 $r$，方程 $a_1x_1+\dots+a_nx_n=1$ 在 $\Gamma$ 中的非退化解个数有只依赖 $n,r$ 的显式上界。它与线性递推的零点重数密切相关 — [Annals 155-3](https://annals.math.princeton.edu/2002/155-3/p04)；[arXiv math/0409604](https://arxiv.org/abs/math/0409604)。后人把它写成 $\exp(C_kd)$，$d$ 是秩 — [arXiv 2605.28781 的转述](https://arxiv.org/pdf/2605.28781)
- Schmidt（Acta Math. 182, 1999）"The zero multiplicity of linear recurrence sequences"：$k$ 个不同根、重数 $\le a$ 的非退化序列，零点重数 $\le c(k,a)$；对 $t$ 阶非退化递推是三重指数界 $\exp\exp\exp(O(t\log t))$。ESS 先处理了单根情形 — [Project Euclid](https://projecteuclid.org/journals/acta-mathematica/volume-182/issue-2/The-zero-multiplicity-of-linear-recurrence-sequences/10.1007/BF02392575.pdf)（PDF 本轮未能抓到正文，常数来自检索摘要，引用前需核对）
- Amoroso–Viada（Acta Arith. 147, 2011, 387–396）"On the zeros of linear recurrence sequences"：把 Schmidt 的界降了一层指数。零点重数 $\le(8ka)^{8k}$；单根 $t$ 阶序列的零点集至多是 $(8t)^{4t^5}$ 个算术级数之并 — [IMPAN 页面](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/147/4/83761/on-the-zeros-of-linear-recurrence-sequences)；[UniTo 预印本](https://iris.unito.it/retrieve/3af09598-298a-4e17-96d9-201733dbe045/AcatArith2.pdf)（数字来自检索摘要）
- van der Poorten–Schlickewei（J. Austral. Math. Soc. 51, 1991）：两个递推有无穷多公共项时，它们沿某些子级数重合；依赖 $p$-adic Schmidt 子空间定理 — [EoM](https://encyclopediaofmath.org/wiki/Skolem-Mahler-Lech_theorem)
- 近况：Bacik–Ouaknine–Purser–Worrell 给出判定 LRS 是否有 $p$-adic 零点、并计算全部 $p$-adic 零点的算法；输出无条件正确，终止性依赖 $p$-adic Schanuel 猜想；他们没有解决经典 Skolem 问题 — [arXiv 2504.14413](https://arxiv.org/abs/2504.14413v2)；[STACS 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol364-stacs2026/html/LIPIcs.STACS.2026.8/LIPIcs.STACS.2026.8.html)

### Inferences
- 【证】所有定量界都以阶数（或指数多项式的项数）为输入，而且至少是指数增长。若 $z_t$ 只能写成 $\approx S$ 项的指数多项式，最好的 Amoroso–Viada 界 $(8S)^{8S}$ 也远远大于 $S$，完全无用。
- 【证】SML 本身不可有效：它不给出零点位置的界。Strassmann 在**单个**剩余类内可有效，代价是要算出系数的 $p$-adic 赋值。

### Gaps
- Schmidt 1999 与 Amoroso–Viada 2011 的精确常数，本轮没有从 PDF 正文核对，只来自检索摘要。
- 本轮没有找到 2026 年 Skolem 问题的新进展，例如五阶及以上的无条件可判定性；用户记忆中提到的 2026 年 abc/Vojta 证明也与 SML 的定量版本无直接关系。

## Q2. $z_t$ 能否写成某个自然参数的 $p$-adic 解析函数或指数多项式？

### Takeaway
逐项检查任务列出的五个候选。(a) 沿循环的 $t$：周期序列，属于退化递推，SML 是空话。(b) 对起点 $x_0$：$z_t$ 是仿射函数，零点只有一个 $x^*_W$，信息量为零。(c) 3-adic 起点：参数空间是字的 Cantor 空间，不是 $\mathbb Z_3$ 中的圆盘，没有解析结构。(d) 字族 $uv^n$：**真正有效**，得到三项指数多项式，零点至多 2 个，或恒为零。(e) $p$-轨道：只是 (a) 的重排，没有新的递推。

### Cited Findings
- 【证】(a) 任何周期为 $S$ 的序列都满足 $z_{t+S}=z_t$，即特征多项式 $X^S-1$ 的线性递推。其最小递推阶等于离散 Fourier 变换 $\hat z$ 的支撑大小，特征根是单位根，所以是退化序列，SML 的结论"零点集为级数之并"平凡成立。$S$ 为素数时，Chebotarev（Tao 的不确定性原理）给出 $|\operatorname{supp}z|+|\operatorname{supp}\hat z|\ge S+1$，即零点数 $\le|\operatorname{supp}\hat z|-1$。这是 $t$ 方向上唯一的"SML 型"计数，它只在 $z$ 的 Fourier 支撑稀疏时才有用。
- 【算】`dft.py`（精确 $z_t$、浮点 DFT）：

| 循环 | $S,K$ | 窗口 $(p,q')$ | 零点数 | $|\operatorname{supp}\hat z|$ |
|---|---|---|---|---|
| 平凡 $\{1,2\}$ | 2,1 | (1,1) | 1 | 2 |
| −17 | 11,7 | (3,2) | 2 | 10（$\hat z_0=\sum z_t=0$） |
| −5 | 3,2 | (1,1) | 0 | 3 |
| 随机有理字 | 13,8 / 17,10 / 19,12 | Farey 邻居 | 0 | 13 / 17 / 19（满支撑） |

  −17 的 $z=(-\tfrac23,-\tfrac23,-\tfrac13,-1,-2,-\tfrac43,0,2,5,0,-1)$，乘以 $3^{E_t}$ 后与报告中的 $I_t$ 一致。素数 $S=11$ 时，不确定性原理给出零点 $\le9$，实际是 2，界接近空话。
- 【证】(b) 固定长为 $2p$ 的字 $W$，$z_t$ 是 $x_t$ 的仿射函数，斜率 $\mu_L\ne0$，所以恰有一个零点 $x^*_W$（报告中的双射定理）。`core.xstar` 正是用"两点插值"求出它。作为 2-adic 解析函数，Strassmann 指标为 1，但这只是重述 $z_t=\mu_L(x_t-x^*_W)$。
- 【算】(c)/(2-adic 参数) 共轭映射 $\Phi$（满足 $T\circ\Phi=\Phi\circ\sigma$，$\Phi^{-1}(x)=\sum_i(T^ix\bmod2)2^i$）是 2-adic 孤立映射（solenoidal），对每个 $2^n$ 都诱导出模 $2^n$ 的置换 — [Bernstein–Lagarias, Canad. J. Math. 48 (1996)](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)。循环元素就是 $x_t=\Phi(\sigma^t\omega)$，$\omega$ 是周期二进制数。`phi.py` 检验 $Q=\Phi^{-1}$ 是否解析：
  - 差商 $(Q(x_0+2^n)-Q(x_0))/2^n\bmod 8$，$n=1..39$：$x_0=0$ 时恒为 5（即 $-1/3$，可微）；$x_0=1$（平凡循环点）时为 `7715` 周期振荡，**不收敛**；$x_0=5,7$ 进入同一振荡；$x_0=27$ 无规律。
  - Mahler 系数 $a_k$：$v_2(a_k)-v_2(k!)$ 从 0 单调漂向 $-118$（$k=128$），大约是 $-k$。所以 $a_k/k!\not\to0$，$Q$ 在 $\mathbb Z_2$ 上不是解析函数，只是连续函数（Mahler 定理）。
- 【证】$x_0=1$ 处不可微的原因：周期点 $x$（周期 $S$、奇数 $K$）满足自相似 $Q(x+2^{n+S}y)-Q(x)=2^S\,[Q(x+3^K2^ny)-Q(x)]$，差商每过 $S$ 层就乘上单位 $3^K$，在 2-adic 意义下不收敛（除非 $3^K=1$）。**循环点恰好是 $Q$ 的非光滑点**，Strassmann 所需的局部幂级数在这里不存在。
- 【证】(c) 3-adic 方向：$x_t=(3^nx_{t-m}+c_m)/2^m$，其中 $n$ 是过去 $m$ 步中的奇步数，所以 $x_t\equiv c_m2^{-m}\pmod{3^n}$。$x_t$ 是"过去无穷字"的 3-adic 连续函数 $\Psi$，$x^*_W$ 是"未来字"的函数，零点条件是 $\Psi(\text{过去})=x^*(\text{未来})$。参数空间是 $\{0,1\}^{\mathbb N}$，Cantor 空间上连续函数的零点集可以是任意闭集，SML/Strassmann 都不适用。
- 【证】【算】(d) 字族 $w_n=uv^n$，$|v|=s$，$v$ 中有 $k$ 个 1，窗口 $(p,q')$ 和位置 $t=0$ 固定，$2p\le|u|$（于是 $W$ 和 $x^*_W$ 与 $n$ 无关）。则 $N(n):=D_n\,(x_0(w_n)-x^*_W)$，$D_n=2^{|u|+ns}-3^{k_u+nk}$，满足
  $$N(n+3)-(A+B+1)N(n+2)+(AB+A+B)N(n+1)-AB\,N(n)=0,\quad A=2^s,\ B=3^k,$$
  即 $N(n)=c_1A^n+c_2B^n+c_3$。`family.py` 在 265 个随机族（$|u|\le12$，$|v|\le6$）上逐项精确验证了这个递推。
- 【算】零点：265 族中只有 2 族在 $n<40$ 内有零点。一族是 $u=0^6$、$v=1000$、$(p,q')=(3,1)$，零点只在 $n=0$；另一族是 $u=1^8$、$v=111$，对一切 $n$ 都为零，这是不动点 $x=-1$，三项系数全为零，正是 SML 的"整条级数"情形。
- 【证】三项正实底数的指数和 $c_1A^n+c_2B^n+c_3$ 至多有 2 个实零点（指数和的 Descartes 符号法则：零点数 $\le$ 系数变号数）。这是一个有效界，只用到实分析，不需要 $p$-adic。
- 【算】`strass.py`：取 $\ell=7$（2、3 都是单位），对每个剩余类 $r\bmod6$ 写 $N(r+6m)=\sum_ic_i\lambda_i^r\exp(m\log_7\lambda_i^6)$，算 Taylor 系数 $B_j$ 的 7-adic 赋值，再取 Strassmann 指标（最小赋值的最后一个指标）。34 个随机族中，各类的最大指标为 0（22 族）或 1（12 族），都 $\le$ 项数 $-1=2$。所以每族在 $\mathbb Z_7$ 中至多 $6\times1$ 个零点，这是有效的 Strassmann 计数。
- 【证】(e) $p$-轨道 $t_k=t_0+kp\bmod S$ 只是 $\mathbb Z/S$ 的重排（$\gcd(p,S)=1$），$k\mapsto z_{t_k}$ 仍是周期 $S$ 的序列，退化性不变。轨道上有 $x_{t+p}=(3^{N_t(p)}x_t+C(w[t,t+p)))/2^p$，但仿射系数随窗口字变化，是一个"随机仿射迭代"，不是常系数递推。零点处 $e_{t+p}=e_t+1$，其中 $e_t=1/(a_t-1)$，$a_t=\rho\prod(1+\tfrac1{3x_u})$。这是关于 $1/x_u$ 的解析表达式，但变量个数 $\approx q'$，不是单变量。

### Inferences
- 【证】(d) 推广到多参数族 $u_0v_1^{n_1}u_1v_2^{n_2}\cdots$ 时，$N$ 是 $(n_1,n_2,\dots)$ 的多变量指数多项式。由 Laurent 的多变量 SML（零点集是有限个陪集平移之并），零点集同样结构化。【启】Christoffel 字和 Farey 族正是这种迭代替换族（Stern–Brocot 树上 $w\mapsto$ 拼接），所以"沿 Farey 路径的零点"是可控的。
- 【证】但对**固定的** Christoffel 字，$x_t$ 的分子 $c_t=\sum_j3^{K-1-j}2^{\lfloor(j+\theta_t)S/K\rfloor}$ 是 Beatty 指数和，作为 $t$ 的函数不是指数多项式（对 $t$ 的依赖通过 $\lfloor\cdot\rfloor$ 进入）。SML 不适用。

### Gaps
- 没有证明：存在一个固定的低复杂度族 $\mathcal F$，使项目循环的**全部** $S$ 个位置都是 $\mathcal F$ 中不同参数值的同一位置函数。若存在，(d) 的计数就能转移到 $|E|$ 上；本轮找不到这样的构造，见 Q3。

## Q3. 哪种表述有望给出"零点稀少"？障碍何在

### Takeaway
没有。SML 和 Strassmann 只在"一个解析函数、一个参数"时计数；整数循环的 $S$ 个位置不是一个低次解析函数在 $S$ 个参数值上的取值。任何把它们强行写成单一函数的办法（Lagrange 插值、DFT、$X^S-1$ 递推），复杂度都是 $\approx S$，得到的界 $\ge S$，远大于 signed_lower §5 的门槛 $2.37\times10^9$（$S\approx3.4\times10^{11}$）。−17 循环与平凡循环有零点，这又限制任何"无零点"定理的形状。

### Cited Findings
- 【证】复杂度障碍：$\mathbb Z/S$ 上的任何函数都是次数 $<S$ 的多项式插值，也是 $\le S$ 项的指数多项式（DFT）。Strassmann 指标与 SML 级数个数都由这个复杂度控制，而 Q2 的【算】显示一般循环字的 $\hat z$ 是满支撑。所以单从 $t$ 方向得到的零点上界不会低于 $S-1$ 的量级。
- 【证】ESS 型 $S$-单位方程表述：$z_t=0\iff c_tD_p^2=D\cdot\kappa''_t$，两边都是 $2^\alpha3^\beta$ 的 0/1 系数和，项数约为 $K+4q'$。ESS 的界只依赖项数 $n$ 和秩 $r=2$，但随 $n$ 至少指数增长。这里 $n\sim10^{11}$，界完全空洞，而且每个 $t$ 是不同的方程，不是同一方程的不同解。
- 【证】Belaga–Mignotte 壁垒：对 $3x+d$，$|d|\ge5$ 的循环没有零点，因为 $b_w>1$ 的分母强迫非零。所以在这里壁垒以另一种形式出现：唯一有零点的整数循环是 $q=\pm1$ 的平凡循环和 −17 循环（[caseA_check.md](../非比例二阶差三条件/caseA_check.md)）。任何"零点稀少"定理必须允许 −17 的 $2/11$ 零点密度，也必须允许平凡循环的 $1/2$ 密度。字族计数（Q2(d)）对 $q$ 不敏感，不区分它们 — [Belaga–Mignotte, Exp. Math. 1998](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)
- 【证】非光滑性障碍（Q2 的 `phi.py`）：自然的 2-adic 参数化在循环点处恰好不可微，不存在 Strassmann 所需的幂级数展开。

### Inferences
- 【启】唯一结构上可行的方向是"重整化"：若循环字在项目窗口尺度上近似 Christoffel 结构，就能写成 Stern–Brocot 替换的复合 $w=\sigma_1\circ\cdots\circ\sigma_m(\text{01})$。每一层替换把 $x_t$ 变成上一层的仿射函数，系数是 $2^\alpha3^\beta$。零点条件于是变成多层仿射方程，每层项数很少。这比 SML 更像"Rauzy 归纳 + 每层 Strassmann"。但项目的循环字未知，未必接近 Christoffel；signed_lower 的 2-adic 粗糙性（每约 76 位就有一次错位）说明它与 $p$-平移差别很大，层数也可能是 $\approx\log S$ 的多项式量级。这是【猜】，没有验证。
- 【启】概率启发：$I_t\in\mathbb Z$ 的典型大小是 $10^4$–$10^9$（报告 §2），若 $\Pr(I_t=0)\approx1/|I_t|_{\text{typ}}$，则 $\mathbb E|E|\approx S/10^4$ 到 $S/10^9$，即 $3\times10^7$ 到 $3\times10^2$，低于 $2.37\times10^9$。所以 $|E|$ 项本身不太可能触发门槛，难点在负段长度 $\sum\lambda_s(\lambda_s+1)$，而 SML/Strassmann 对负段长度毫无说法（负段是不等式信息，不是代数零点）。
- 【证】$e_{t+p}=e_t+1$ 给出的"连续零点 $\le9\times10^9$"是尺寸论证。SML 类定理不能改进它，因为 $e_t$ 沿轨道不是解析函数的取值。

### Gaps
- 没有在项目尺度检验任何结论。缩比类中，除平凡循环外的正整数循环不存在，"零点稀少"的猜想无法在正循环上直接检验（与 caseA_check 的局限相同）。
- 结式方法（与本文件同目录的另一条线）可能与"重整化 + 每层少项方程"互补，本文件没有涉及。

## Q4. Collatz 文献中的 $p$-adic 分析

### Takeaway
文献用的都是 2-adic 共轭和连续性（Lagarias、Bernstein–Lagarias、Monks、Rozier）、3-adic 分布和 Fourier 衰减（Tao），以及 $(p,q)$-adic 函数论和 Fourier 分析（Siegel）。本轮没有检索到任何用 SML、Strassmann 或线性递推零点计数来研究 Collatz 循环的工作。

### Cited Findings
- Bernstein–Lagarias（Canad. J. Math. 48 (1996) 1154–1169）："3x+1 共轭映射" $\Phi$ 把 2-adic 移位共轭到 $3x+1$ 映射（附加 $\Phi(0)=0$ 时唯一），它是 solenoidal，模 $2^n$ 的置换阶为 $2^{n-4}$（$n\ge6$）。他们提出周期性猜想（蕴含无发散轨道）和不动点猜想（$\Phi$ 恰有两个奇不动点）。Bernstein 1994 的 Proc. AMS 论文给出了显式公式，Lagarias 1985 给出过同一函数的构造 — [Lagarias 主页 PDF](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)；[Cambridge](https://resolve.cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13)
- "Pseudoperiodicity and the $3x+1$ conjugacy function"（arXiv 1102.5547）继续研究 $\Phi$ 的模结构 — [arXiv 1102.5547](https://arxiv.org/pdf/1102.5547)（本轮未读正文）
- Rozier："Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding" — [arXiv 1805.00133](https://arxiv.org/pdf/1805.00133)（本轮未读正文）
- Tao（Forum Math. Pi 2022）：对任意 $f\to\infty$，几乎所有 $N$（对数密度）有 $\mathrm{Col}_{\min}(N)<f(N)$。证明在 Syracuse 形式下做 2-adic 分析 — [arXiv 1909.03562](https://arxiv.org/abs/1909.03562v5)。（论文的核心工具是 Syracuse 随机变量在 $\mathbb Z/3^n$ 上的 Fourier 衰减；这一点本轮的检索摘要没有直接确认。）
- Siegel：博士论文 "(p,q)-adic Analysis and the Collatz Conjecture"（USC 2022，arXiv 2412.02902，467 页）；"The Collatz Conjecture & Non-Archimedean Spectral Theory – Part I"（arXiv 2007.15936）；"The Hydra Map and Numen Formalisms for Collatz-Type Problems"（arXiv 2601.17030，2026 年 1 月），把 Hydra 映射推广到整体域的整数环，背景是 $p$-adic Haar 测度上的积分与 Fourier 分析 — [arXiv 2601.17030](https://arxiv.org/abs/2601.17030)；[arXiv 2412.02902 目录](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsarx,edsarx.2412.02902)；[arXiv 2007.15936](https://arxiv.org/abs/2007.15936)

### Inferences
- 【启】Siegel 的 numen $\chi_H$ 是 $\mathbb Z_2\to\mathbb Z_3$（$(p,q)$-adic）函数，周期点对应 $\chi_H$ 在有理参数上的整数值（"对应原理"）。这与本项目的"$x_t$ 由过去字 3-adic 决定"在形式上一致。据我所知 $\chi_H$ 是 $(p,q)$-adic 连续而非解析，与 `phi.py` 中 $\Phi^{-1}$ 的非解析性同类。这一条来自记忆，本轮没有抓取全文核实。
- 【启】文献整体走"测度/Fourier/连续性"路线，不走"解析/零点计数"路线，这与 Q2 的结论一致：自然参数化不是解析的。

### Gaps
- Monks、Rozier、Siegel 论文正文本轮未读，无法确认其中是否有任何 Strassmann 型计数。
- 未检索 Lagarias 1990 "The set of rational cycles for the 3x+1 problem"（Acta Arith.）的具体内容；它讨论有理循环与周期奇偶序列的对应，与 $x^*_W$ 的双射定理同源，值得后续核对。
