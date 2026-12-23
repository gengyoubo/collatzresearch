# 格距联合不等式 $\gcd(q,b_w)\cdot F(w)\ge1$：把 gcd 留作格距系数

日期 2026-12-23。标记：【证】纸笔证明，【算】精确计算（Python `Fraction`，脚本在草稿目录 `C:\Users\gengy\AppData\Local\Temp\claude\s\282334157074\scratchpad\lattice_theory\`：`t1.py` 分母规则，`t3.py` 尺寸统计，`t4.py` 两点比较的变号分类，均用 `python -I` 运行），【启】启发，【猜】猜想。未改动项目其他文件。

记号：长 $S$、含 $K$ 个 1 的本原奇偶串 $w$；$T(x)=(3x+1)/2$（奇）、$x/2$（偶）；有理循环点 $x_t=c_t/D$，$D=2^S-3^K$；$G=\gcd(c,|D|)$；$b_w=|D|/G$，带符号的 $q_s=D/G$（见[保留加一信息的 GCD 运算/theory.md](../保留加一信息的%20GCD%20运算/theory.md) Q1）。三倍类 $(S,K)=k(a,b)$，$\gcd(a,b)=1$，$\Phi_1=P=2^a-3^b$，$D=\prod_{d\mid k}\Phi_d(2^a,3^b)$（齐次分圆因子）。$r_t(s)$ 为窗口 $[t,t+s)$ 内奇步数，$\varepsilon_t(s)=\sum_{\text{奇 }u\in[t,t+s)}\log(1+\tfrac1{3x_u})$，$\Lambda=S\log2-K\log3=\varepsilon_t(S)$。

**结论先行。**
* 【证】用户的不等式在被实现的循环上就是 $b_w F(w)\ge1$。这是一个纯字层面的命题，而且当 $F=|L|$、$L$ 为循环元素的非零 $\mathbb Z[1/6]$ 组合时它自动成立。所以全部难度在于另外两件事：(N) 对所有串**可证**地有 $L\ne0$，(B) 对所有非平凡、$D>0$ 的串有 $|L|<1$。这正是 Liouville/Baker 范式。
* 【证】**分母规则**：$L=\mu_Lx_0+\kappa_L$，$L$ 的分母（去掉 2、3 后）恰为 $b_w/\gcd(b_w,M_L)$，其中 $M_L$ 是"形式乘子"$\mu_L=\sum\lambda_j3^{r_{t_j}}2^{-t_j}$ 的分子。两点比较的 $M\propto2^{s'}-3^{r'}$。【算】2869 个随机形式，0 个失败。
* 【证】**$\Phi_1$ 盲性定理**：凡是由循环平均强迫变号的线性比较（精确 $y$ 归一化），都有 $\Phi_1\mid M_L$，所以看不见 $P$ 部分。对两点比较还有更强的结论：在近临界条件 $\max(S,s')\Lambda<\log3$ 下，**任何**会变号的两点族都必须与 $(S,K)$ 成比例。【算】在 $(65,41)$、$(130,82)$、$(485,306)$ 的随机串上，变号族全部成比例，没有例外。推论：$\gcd(S,K)=1$ 时，两点穿越不等式不携带任何算术信息。
* 【证】并行线索的进位 $(k_t,\kappa_t)$ 给出 $F_{\rm carry}=\{x_0\}\in(1/b_w)\mathbb Z\cap[0,1)$。它与阿基米德型 $F$ 正好互为对偶：(B) 免费，而 (N)"进位不全为零"等价于猜想本身。
* 【启】同时满足"看得见 $P$"和"项目参数下阿基米德量级小于 1"的线性形式，只剩下非成比例窗口的二阶差（$D_2$/E2 型，$M\propto D_u^2$）。它的缺口是缺少变号强迫。建议先试它，并把"计算 $M_L$、检查 $\Phi_1\mid M_L$"作为今后一切新判据的必过滤器。

## Q1. 不等式的精确化：$b_w F\ge1$ 与"可证非零的小格点"的等价性

### Takeaway
【证】在被 $3x+\varepsilon q$ 实现的串上 $b_w\mid q$，所以 $\gcd(q,b_w)=b_w$。又因为每个串都被 $q=b_w$（$\varepsilon=\operatorname{sign}D$）实现，用户的不等式等价于对所有串成立的 (A) $b_wF(w)\ge1$。(A) 加上对 $D>0$ 非平凡串成立的 (B) $F<1$，就推出没有非平凡 3x+1 循环。在格表述下，这恰好等于"对每个串找到一个可证非零、绝对值小于 1 的循环元素整系数组合"。$F=1/b_w$ 使问题变成同义反复，所以实质内容在于非零性和小性**怎样被证明**。

### Cited Findings
- 带符号分类：$w$ 是 $T_q$ 的正整数循环 $\iff b_w\mid q$ 且 $\varepsilon=\operatorname{sign}D$；当 $q=q_s$ 时由 $n_t=c_t/G$ 实现 — [保留加一信息的 GCD 运算/theory.md Q1](../保留加一信息的%20GCD%20运算/theory.md)
- **【证】引理 1（格恰为 $(1/b_w)\mathbb Z$）。** 设 $g=\gcd_t c_t$。由 $2^{a_t}c_{t+1}=3c_t+D$ 得 $g\mid D$，所以 $g\mid G$。又 $G\mid c_t$ 对一切 $t$ 成立（$\gcd(c_t,|D|)$ 与 $t$ 无关，因为 $\gcd(D,6)=1$），所以 $g=G$。于是 $m_t=c_t/G$ 的公因子为 1，$\mathbb Z\langle x_t\rangle=\tfrac1{q_s}\mathbb Z$，$\mathbb Z[\tfrac16]\langle x_t\rangle=\tfrac1{q_s}\mathbb Z[\tfrac16]$。特别地，最小正格点 $1/b_w$ 可以由某个（Bezout）整系数组合达到 — 推导
- **【证】定理 1（重述）。** 设 $L_w=\sum\lambda_tx_t$，$\lambda\in\mathbb Z^S$（含 $2^{-\alpha}3^{-\beta}$ 时乘去），$F(w):=|L_w(x(w))|$。若 $L_w(x(w))\ne0$，则 $b_wF\ge1$，这就是 (A)。若再对所有 $D>0$ 非平凡串有 (B) $F<1$，则 $b_w>1$，即 3x+1 无非平凡循环。反之，若猜想成立，取 $L_w$ 为 Bezout 组合，(A)(B) 成立。所以"存在满足 (A)(B) 的格型 $F$"$\iff$ 猜想。非平凡性全在于 $L_w$ 的**选择规则必须统一**，而且非零性 (N) 与 (B) 都要能对一切串证明 — 推导
- **【证】内置一致性检验。** 平凡串 `10`（循环 1→2，$D=1$，$b=1$）：任何非零整组合都 $\ge1$，所以任何合法 $F$ 都有 $F(\texttt{10})\ge1$，(B) 必须把它排除在外。3x−1 的串 `1`、`110`、`00011110111`（$D<0$，$b=1$）同样迫使 $F\ge1$。用户的 $\varepsilon$ 正好处理这一点：(B) 只对 $D>0$ 要求。【算】`10` 的元素为 $(1,2)$，最小间距恰为 1，取到边界 — `t2.py`
- 经典先例：Steiner 的 1-循环和 Simons–de Weger 的 $m$-循环都是这一范式。非零性来自唯一分解（$\Lambda=S\log2-K\log3\ne0$），下界来自 Baker 理论，上界来自尺寸 $\Lambda\le\sum1/(3x)$。Simons–de Weger 证明了每个固定 $m$ 只有有限个 $m$-循环，且 $m\le68$ 时没有非平凡循环 — [Simons & de Weger, Acta Arith. 117 (2005)](https://eudml.org/doc/278746)；后续推进到 $m\le91$ — [Hercher, arXiv 2201.00406](https://arxiv.org/pdf/2201.00406)

### Inferences
- 【证】用户的系数 $\gcd(q,b_w)$ 在不等式里起的作用只有一个：保证 3x+q 检验不被误伤（$q\ge5$ 时 (A) 只要求 $F\ge1/b_w$）。在 $n$ 单位下（$n_t=qx_t$），格距是 $q/\mathrm{denom}(L)$，穿越阈值也正比于 $q$，**$q$ 两边相消**。所以联合不等式永远退化为字层面的 $\mathrm{denom}(L)\cdot F_L(w)\ge1$。"把 gcd 留作格距"的正确写法是把 $\gcd(q,b_w)$ 换成更细的 $\mathrm{denom}(L)=b_w/\gcd(b_w,M_L)$，见 Q2。
- 【启】(A) 与 (B) 两半中必有一半是难的：阿基米德型 $F$ 的 (N) 免费、(B) 困难；算术型 $F$（进位、分数部分）的 (B) 免费、(N) 等价于猜想（Q3）。

### Gaps
- 没有找到文献把"可证非零的小格点"明确写成 Collatz 循环问题的一般框架。Steiner 原文（1977 Manitoba 会议论文集）本轮没有取到原文。

## Q2. 格的推广：任意线性形式的分母看见 $b_w$ 的哪一部分

### Takeaway
【证】$L$ 的 6-自由分母恰为 $b_w/\gcd(b_w,M_L)$，$M_L$ 是形式乘子 $\mu_L$ 的分子。成比例的平移比较（$(s',r')=m(a,b)$）有 $M=\prod_{d\mid m}\Phi_d$，永远看不见 $\Phi_1=P$；非成比例的比较有 $M=2^{s'}-3^{r'}$，按 Corvaja–Zannier 型 gcd 界【启】几乎看得见整个 $b_w$。

### Cited Findings
- **【证】定理 2（分母规则）。** 由 $x_t=(3^{r_t}x_0+\tilde c_{t})/2^t$ 得 $x_t=\rho_tx_0+\kappa_t$，$\rho_t=3^{r_t}2^{-t}$，$\kappa_t\in\mathbb Z[\tfrac12]$。于是 $L=\sum\lambda_jx_{t_j}=\mu_Lx_0+\kappa_L$，$\mu_L=\sum\lambda_j\rho_{t_j}\in\mathbb Z[\tfrac16]$，$\kappa_L\in\mathbb Z[\tfrac16]$。因为 $x_0=m_0/q_s$ 且 $m_0$ 模 $b_w$ 可逆，所以 $L\equiv m_0\mu_L/q_s\pmod{\mathbb Z[\tfrac16]}$，6-自由分母 $=b_w/\gcd(b_w,M_L)$。$\mu_L=0$ 时 $L$ 是循环恒等式（如 $2^sx_{t+s}-3^rx_t=\tilde c$），永远是整数，不含信息 — 推导；【算】随机串 $S\le22$、1–4 项、系数分母 $2^{\le4}3^{\le3}$，共 2869 例，失败 0 — `t1.py`
- 规则中的"$\mu_L\bmod b_w$"正是并行线索的余数动力学 $\rho_{t+1}\equiv3^w\rho_t/2\pmod{|D|}$：线性形式能抽取的整除信息**只有**余数一侧 — [保留加一信息的 GCD 运算/computation.md 结论三](../保留加一信息的%20GCD%20运算/computation.md)
- **【证】两点比较。** $L_t=x_{t+s}-3^{r_t(s)-r'}2^{s'-s}x_t$ 的 $\mu\propto1-2^{s'}3^{-r'}$，所以 $M\propto2^{s'}-3^{r'}$，分母为 $b_w/\gcd(b_w,2^{s'}-3^{r'})$。
  - 成比例 $(s',r')=m(a,b)$：$2^{ma}-3^{mb}=\prod_{d\mid m}\Phi_d(2^a,3^b)$，只看见 $d\nmid m$ 的那些 $\Phi_d$ 部分，**永远看不见 $\Phi_1=P$**。
  - 三倍类：$m=1$ 看见 $Q_3$ 部分，与次序反转一致（$J_t$ 为整数 $\iff Q_3\mid c$）；$m=2$ 时 $M=P(2^a+3^b)$，而 $\gcd(2^a+3^b,Q_3)=\gcd(2^a+3^b,(2^a+3^b)^2-2^a3^b)=1$，所以仍只看见 $Q_3$；$m=3$ 时 $M=D$，什么都看不见 — 推导；与[反转次数下界/theory.md](../反转次数下界/theory.md) 的分圆盲性一致
  - $\gcd(S,K)=1$（$k=1$）时，唯一的成比例比较是 $m=1$，$M=D$，看不见任何东西。
- **【证】二阶差。** 对 $L=x_{t+2s}-2x_{t+s}+x_t$，$\mu=(\rho_1-1)^2+\rho_1(\rho_2-\rho_1)$。两窗奇数相同时 $\mu\propto D_u^2$，$D_u=2^s-3^r$，分母为 $b_w/\gcd(b_w,D_u^2)$ — 推导；与项目记录"$D_2$ 是对 $D_u$ 可见的小形式"一致
- 非成比例情形：对乘性独立的 $S$-单位 $u,v$，除有限个例外有 $\gcd(u-1,v-1)<\max(|u|,|v|)^{\epsilon}$；整数幂版本 $\gcd(a^n-1,b^n-1)<\exp(\epsilon n)$ 属于 Bugeaud–Corvaja–Zannier。证明用 Schmidt 子空间定理，不是有效的 — [Corvaja–Zannier, arXiv math/0311030](https://arxiv.org/abs/math/0311030v2)；[ar5iv 版](https://ar5iv.labs.arxiv.org/html/math/0311030)
- 3x+13 例（$a=8$，$b_w=13=P$）：$2$ 是模 13 的原根，$3\equiv2^4$，所以 $13\mid2^{s'}-3^{r'}\iff s'\equiv4r'\pmod{12}$，$(8,5)$ 满足。小 $P$ 会有大量"偶然整"的比较，大 $P$ 不会 — 推导；循环数据见 `t2.py`（$S=24,K=15,D=2428309=13\cdot186793$，$x_{\min}=131/13$）

### Inferences
- 【启】取 $u=2^S3^{-K}$、$v=2^{s'}3^{-r'}$。非成比例时两者乘性独立，Corvaja–Zannier 给出 $\gcd(b_w,2^{s'}-3^{r'})\le|D|^{o(1)}$（除有限例外，且不可有效化）。所以非成比例的比较在算术上**看得见** $P$。这里把定理套到 $\mathbb Z[1/6]$ 中 $u-1$ 的分子上，是对原定理的直接改写，未逐条核对假设。
- 【证】一般规则：**比较的形式乘子与循环自身的比值越"成比例"，分母看见的越少。** 精确地，可见部分 $=b_w/\gcd(b_w,M_L)$，$M_L$ 在形式变量 $z=3^b/2^a$ 下是多项式 $f(z)$ 的值；$f(1)=0\iff\Phi_1\mid M_L$。

### Gaps
- 没有给出 $\gcd(2^S-3^K,2^{s'}-3^{r'})$ 的**有效**上界；文献中的结果都是 $\epsilon$ 型，附带有限个不可计算的例外。

## Q3. 候选 $F$ 的逐一检验，以及进位 $(k_t,\kappa_t)$

### Takeaway
【证＋算】五类候选都卡在同一处。阿基米德型（$x_{\min}$、最小间距、穿越阈值、$\Lambda$）的 (N) 免费，但 (B) 在临界区失败；要么就是 (B) 只能以 $\Phi_1$ 盲的方式成立。算术型（Bezout/LLL、进位）的 (B) 免费，但 (N) 等价于猜想。线性穿越型满足 $\Phi_1$ 盲性定理，所以 3x+P 必然通过。唯一的结构性候选是非成比例的二阶差。

### Cited Findings
**(i) $F=x_{\min}=c_{\min}/|D|$。** (A) 平凡。(B) 失败：【算】$5\le S\le18$、$K=\lfloor S\log_32\rfloor$ 的本原串中，$x_{\min}\ge1$ 的比例大多为 1.0，最低 0.333（$S=11$）；$(65,41)$ 的随机串 $x_{\min}\approx240$–$421$，$(485,306)$ 约 $3.8\times10^3$ — `t3.py`、`t4.py`。它尺度协变（$n_{\min}=qx_{\min}$），区分不了 $q$ — [保留加一信息的 GCD 运算/theory.md 表](../保留加一信息的%20GCD%20运算/theory.md)

**(i′) $F=$最小间距 $\min_{s\ne t}|x_s-x_t|$。** (N) 免费：本原串的元素互不相同。(B) 小 $S$ 时常成立【算】：除 $S=5,8$（比例 1.0）、$S=16$（0.27）外，间距 $\ge1$ 的比例为 0。但它随规模增长：$(65,41)$ 时为 10–16，$(130,82)$ 时为 6–7，$(485,306)$ 时为 106。原因是 $F\le(x_{\max}-x_{\min})/(S-1)$，而在 $x\sim X$ 的临界区这远大于 1 — `t3.py`、`t4.py`。机制上，$x_{t+s}-x_t$ 在位相同处齐次演化（$L_{t+1}=\tfrac{3^w}2L_t$），不变号；只在位不同处变号，跳幅是 $X$ 量级，与单位格距无关 — 推导

**(ii) 穿越（反转）不等式。**
- 【证】一般穿越引理：若 $L_{t+1}=A_tL_t+B_t$（$A_t>0$）且 $L$ 在 $t\to t+1$ 变号，则 $|L_t|<|B_t|/A_t$。与格距合并得 $\mathrm{denom}(L)\,|B_t|>A_t$，在 $q=1$ 时为 $|B_t|>A_t$。这只给出局部位型约束（次序反转中的 $g\ge2$），不给矛盾 — 推导；实例见 [order_reversal.md](../比例移位的次序反转/order_reversal.md)
- **【证】定理 3（两点族的变号分类）。** $y$ 归一化族 $L_t=x_{t+s}-3^{r_t(s)-r'}2^{s'-s}x_t$ 的符号等于 $\operatorname{sign}(\varepsilon_t(s)-\Lambda')$，其中 $\Lambda'=s'\log2-r'\log3$。所以族变号 $\iff\Lambda'\in(\min_t\varepsilon_t,\max_t\varepsilon_t)\subset(0,\Lambda)$。行列式恒等式 $S\Lambda'-s'\Lambda=(s'K-Sr')\log3$。若不成比例，左边绝对值 $\ge\log3$，但 $0<\Lambda'<\Lambda$ 给出 $|S\Lambda'-s'\Lambda|<\max(S,s')\Lambda$。因此当 $\max(S,s')\Lambda<\log3$ 时，**只有成比例族能变号**，于是 $\Phi_1\mid M$。系数高度有界时 $s'\le s+\log_2H<S+O(1)$，条件就是 $S\Lambda\lesssim\log3$。由循环乘积 $\prod_t(y_{t+s}/y_t)=1$，变号被**强迫**当且仅当 $\Lambda'=s\Lambda/S$，即 $s\in(S/k)\mathbb Z$ — 推导
- 【算】$(65,41)$（$S\Lambda=0.745$）3 个随机串、$(130,82)$（$S\Lambda=2.98$，超出定理条件）2 个、$(485,306)$（$S\Lambda=0.496$）1 个。对所有 $s<S$、$s'\in[s-6,s+2]$ 搜索，变号族分别为 2、11、2 个，**非成比例 0 个**。例如 $(65,41)$ 中只有 $s=63,64$ 配 $(s',r')=(65,41)$，即用 $2^{1,2}$ 补齐到整周期，$M=D$，什么都看不见 — `t4.py`
- **【证】定理 4（多点 $\Phi_1$ 盲性）。** 设 $Y_t=\sum_j\lambda_jy_{t+s_j}$ 在 $y$ 单位下由循环平均强迫变号（$\sum_j\lambda_j=0$），并且有整性，即 $\lambda_j\in3^{\beta s_j}\mathbb Q$，$\beta=b/a$。由于 $x^a-3$ 是 Eisenstein 多项式，$1,3^{1/a},\dots,3^{(a-1)/a}$ 在 $\mathbb Q$ 上线性无关，所以 $\sum\lambda_j=0$ 在每个陪集 $s_j\bmod a$ 内分别成立。每个陪集给出 $f(z)=\sum\lambda_j'z^{m_j}$，$f(1)=0$，故 $(z-1)\mid f$，在 $z=3^b/2^a$ 处 $\Phi_1\mid M_L$。所以**一切由循环平均强迫变号的精确线性比较都对 $P$ 盲**，3x+P 循环必定通过它们 — 推导
- 3x+13 检验：反转处 $Y=9X+2$ 精确成立，与 3x+1 位型相同。$q=-139$ 的镜像例也通过 — [保留加一信息的 GCD 运算/theory.md Q3](../保留加一信息的%20GCD%20运算/theory.md)

**(iii) E2 零点偏移、二阶差。** 非成比例窗口下 $M\propto D_u^2$，看得见 $P$（Q2）。阿基米德主项约为 $X(\Lambda')^2$。非成比例时 $\Lambda'\gtrsim\log3/S$，项目参数下 $S\approx3.4\times10^{11}$、$X\ge2^{71}$，主项约为 $2.4\times10^{21}\cdot(3.2\times10^{-12})^2\approx0.025$，**小于 1**【启】。缺的是变号强迫：两个窗口比值不同，循环平均不强迫它变号（定理 4 的逆否）— 推导；负循环 −5/−17 能通过 automaton、多尺度、双零点判据，见项目记忆"Negative-cycle obstruction"

**(iv) 格基约化或最短向量。** 由引理 1，最短非零值恰为 $1/b_w$，由 Bezout 组合达到，所以 $F_{\rm LLL}=1/b_w$ 是同义反复。有界高度 $H$ 的形式中，核的秩为 $S-1$，非零性只能靠逐串计算 $b_w$ 来认证，不可能统一证明 — 推导

**(v) 关于 $\Lambda$ 线性的量。** $\Lambda\ne0$ 免费，Baker/Rhin 给出下界，与 $\Lambda\le K/(3x_{\min})$ 合并得 $x_{\min}\le K/(3\Lambda)$。但它所在的格是 $\mathbb Z\log2+\mathbb Z\log3$，不是 $(1/b_w)\mathbb Z$；它对 $|q|$ 盲，只能与 $x_{\min}\ge2^{71}$ 这类计算结合，给出有限化 — [Simons & de Weger](https://eudml.org/doc/278746)；[保留加一信息的 GCD 运算/theory.md 表](../保留加一信息的%20GCD%20运算/theory.md)

**(vi) 进位 $(k_t,\kappa_t)$（并行线索）。**
- 【证】设 $D>0$，$f_t=\{x_t\}=\rho_t/D$，$k_t=\lfloor x_t\rfloor$。由 $2x_{t+1}=3^wx_t+w$ 得 $\kappa_t:=2k_{t+1}-3^wk_t-w=3^wf_t-2f_{t+1}\in\{-1,0,1,2\}$。于是 $f_{t+1}=(3^wf_t-\kappa_t)/2$：分数部分本身是一个"以 $-\kappa_t$ 为数字"的 $3x+d_t$ 型有理循环，$f_0=-c(\kappa)/D$，其中 $c(\kappa)$ 是把循环分子中的 +1 换成 $\kappa_t$ 后的同型分子。
- 由此 $F_{\rm carry}:=f_0=|c(\kappa)|/D\in(1/b_w)\mathbb Z\cap[0,1)$。(B) 免费；(A) 与 (N) 要求 $\kappa\not\equiv0$。而 $\kappa\equiv0\iff f\equiv0\iff b_w=1$（全零进位时 $2\rho_{t+1}=3^w\rho_t$ 精确成立，绕一圈得 $\rho_0(2^S-3^K)=0$）。所以进位型 $F$ 的困难部分**恰好就是猜想**。
- 附加恒等式：$\sum_t\kappa_t=\sum_{\text{奇}}f_t-\sum_{\text{偶}}f_t$，即对 $\sum(3^{w_t}-2)f_t$ 求和 — 推导；进位分解在 $S\le18$ 的 31,041 个字上复核零失败 — [保留加一信息的 GCD 运算/computation.md](../保留加一信息的%20GCD%20运算/computation.md)

### Inferences
- 【证】三条检验汇总如下。
  - 区分 $q=1$ 与 $q=P$：只有 $\Phi_1\nmid M_L$ 的形式（非成比例比较、二阶差）以及算术型（进位、Bezout）做得到。
  - 区分 3x+1 与 3x−1：靠 $\varepsilon=\operatorname{sign}D$，与 $F$ 的选择无关。
  - 逃出 Belaga–Mignotte：(A) 对一切串自动成立，Belaga–Mignotte 不构成矛盾。但 (B) 必须对 $D>0$ 的一切非平凡串成立、对 `10` 不成立，所以 $F$ 必须"认得"平凡循环。
- 【启】固定类型 $F$ 的量级问题。一个看见 $P$、又能证非零的形式，其值落在 $(1/b_w)\mathbb Z\setminus\{0\}$ 中。阿基米德估计要给出 $<1$，就必须利用循环在该形式上的**近消去**，而近消去恰好来自循环平均（成比例）。定理 3、4 说明这一机制必然带来 $\Phi_1\mid M$。所以线性、可强迫、看见 $P$ 这三者不能兼得；至少要放弃其一，改用非线性形式，或者用 $\Lambda>0$、尺寸等非强迫的符号来源。
- 【证】进位与阿基米德型正好互为对偶。一个自然的联合策略是：用阿基米德不等式约束进位串 $\kappa$ 的形状（它是一个 $\{-1,\dots,2\}$ 值的字，且 $|c(\kappa)|<D$），再证明这种形状下 $c(\kappa)\ne0$。【猜】这等价于对数字集 $\{-1,0,1,2\}$ 的"广义 3x+d 有理循环"做非零性判定，目前没有工具。

### Gaps
- 二阶差的阿基米德量级 $\approx0.025$ 只是按 $X=x_{\min}$ 的粗估。$x$ 在循环上跨越 $3^W$ 倍，严格的 (B) 需要对所有位置控制，本轮没有做。
- 定理 3 只覆盖两点族。多点非强迫形式的变号何时可证，没有一般结论。

## Q4. 先试哪个 $F$，以及需要证明什么

### Takeaway
【启】优先试**非成比例窗口的二阶差** $D_2$ 型形式 $L$：分母规则保证它看见 $b_w/\gcd(b_w,D_u^2)$（含 $P$），项目参数下主项的阿基米德量级小于 1。缺失的环节是可证的非零性与符号，而它不可能来自循环平均（定理 4），必须来自 $\Lambda>0$、正性或非线性的跨尺度乘积。

### Cited Findings
- 次序反转只用到 $Q_3$ 部分，有限筛 $X<2^{73}$ 才碰到 $P$ — [reversal_sieve.md](../比例移位的次序反转/reversal_sieve.md)，[反转次数下界/theory.md](../反转次数下界/theory.md)
- 本文定理 2–4（分母规则、两点变号分类、多点 $\Phi_1$ 盲性）— 上文 Q2、Q3

### Inferences
- 【证】**需要证明的命题**（任选一条即可推出猜想；每条都比原问题更具体，但都尚未解决）：
  1. 【猜】存在统一规则 $w\mapsto(s,u,v)$（两个非成比例窗口），使二阶差 $L$ 满足 (N) $L\ne0$（不靠 $b_w>1$），且对 $D>0$ 非平凡串满足 (B) $|L|<1$。
  2. 【猜】存在一个对 $P$ 可见的非线性量，例如两个尺度比较量的乘积 $J^{(a)}_tJ^{(a')}_{t'}$，其符号由拓扑强迫。线性限制（定理 4）对它不适用。
  3. 【猜】进位字 $\kappa$ 的阿基米德形状约束可推出 $c(\kappa)\ne0$。
- 【启】**可以马上做的事。**
  1. 在 Lean 中形式化引理 1 与定理 2（分母规则）。它们是纯代数，成本低，可作为今后一切窗口判据的公共基础设施。
  2. 给每个新判据算出 $M_L$。若 $\Phi_1\mid M_L$，或 $L$ 的变号来自循环平均，就直接判定它对 3x+P 无效，不必再做 3x+13 实验。
  3. 对现有 $D_2$/E2 笔记中的形式，逐一按 Q2 算出可见部分，并核查它们的符号来源。
- 【证】对用户原话的回答：gcd 作为格距系数，正确的放法是 $\mathrm{denom}(L)=b_w/\gcd(b_w,M_L)$，而不是 $\gcd(q,b_w)$；后者在实现的循环上恒等于 $b_w$，$q$ 会在两边相消。保留了 $\mathrm{denom}(L)$ 之后，"+1 的大小信息"被精确地分配到 $b_w$ 的各个分圆因子上。现有方法只用到了 $\Phi_{d>1}$ 那几块。

### Gaps
- 没有对二阶差形式做大规模数值实验，例如在近失字上统计 $|L|$ 与 $1/\mathrm{denom}(L)$ 的比值；这是下一步最便宜的计算。
- Corvaja–Zannier 型 gcd 界不可有效化，因此"非成比例比较看见几乎整个 $b_w$"在任何具体 $(S,K)$ 上都需要单独计算验证。
