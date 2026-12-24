# 数字结构 / 进位系统 / 自动机视角：是否都归结为 $D\mid C$

记号：$K$ 个奇步，$S$ 次除 2，奇步间隔 $a_0,\dots,a_{K-1}\ge1$，$\sum a_i=S$，$s_i=a_0+\dots+a_{i-1}$，
$$D=2^S-3^K,\qquad C=\sum_{i=0}^{K-1}3^{K-1-i}2^{s_i},\qquad x=C/D,\qquad g=\gcd(C,D),\quad D'=|D|/g .$$
标注：**[证明]** 本文给出完整论证；**[计算]** 脚本验证（`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/dg1/checks.py`，`python -I`）；**[文献]** 有出处；**[推断]** 由前述推出但非严格；**[启发]** 启发式。

**总结论（一句话）**：所有以 2、3 为基（2-adic、3-adic、base 6、混合基 $2^a3^b$、实数进位展开）的数字条件只能看到位置 $\{\infty,2,3\}$；而 $\gcd(D,6)=1$ 使 $x=C/D$ 在 $\mathbb Z_2,\mathbb Z_3$ 中自动整，且实展开总收敛。整性信息只在 $p\mid D$ 处，因此每一种“数字/自动机”判据要么无约束，要么**恰好等价于** $D\mid C$（即 $D'=1$）；关于 $C(w)$ 的数字和/复杂度判据对 $q$ 不变，过不了 scaling 过滤器。

---

## 1. 2-adic：$x$ 的 2-adic 展开、周期长度与 Lagarias 共轭

### Takeaway
"$x$ 的 2-adic 展开最终为常数（周期 1）" $\iff x\in\mathbb Z\iff D'=1\iff D\mid C$，这是**精确等价**，没有任何多余信息。一般地 $x=C/D$ 的 2-adic 数字最终周期**恰为** $\operatorname{ord}_{D'}(2)$；而奇偶序列 $Q(x)$ 的周期恒为 $S$（与是否整无关）。

### Cited Findings
- Akin 用 2-adic 观点解释 3x+1：有理 2-adic 数 $\iff$ 数字最终周期；整数恰是最终周期为 1 的 2-adic 数（非负整数尾部全 0，负整数尾部全 1）。— [Akin 2004, *Why is the 3X+1 problem hard?*](https://math.sci.ccny.cuny.edu/document/Akin2004_WhyThreeXisHard.pdf)
- Akin Theorem 5：若 $Q_a(x)$（$ax+1$ 的奇偶序列）有理，则 $x$ 有理；其逆（Rationality Conjecture 6）未证。— [Akin 2004](https://math.sci.ccny.cuny.edu/document/Akin2004_WhyThreeXisHard.pdf)
- Akin 对"为何难"的回答：我们是在不可数的 $\mathbb Z_2$ 中一个特定可数子集上，试图证明一种（对 Haar 测度）完全非典型的行为。— [Akin 2004](https://math.sci.ccny.cuny.edu/document/Akin2004_WhyThreeXisHard.pdf)
- Bernstein–Lagarias (Canad. J. Math. 1996)：3x+1 共轭映射 $\Phi=Q^{-1}$ 把 $T$ 共轭到 2-adic shift，是 solenoidal 双射（等价于 2-adic 等距）；Periodicity Conjecture：$\Phi(\mathbb Q\cap\mathbb Z_2)=\mathbb Q\cap\mathbb Z_2$；Fixed Point Conjecture：$\Phi$ 恰有两个奇不动点（$-1$ 与 $1/3$）。— [Bernstein–Lagarias 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)；[Yazinski, arXiv:1102.5547](https://arxiv.org/pdf/1102.5547)
- Periodicity Conjecture 等价于"每个有理 2-adic 整数的 $T$-轨道最终周期"。— [Edgington, arXiv:1206.0553](https://arxiv.org/pdf/1206.0553)

### Inferences
- **[证明] 定理 1.1（2-adic 周期 = 阶）**：$\gcd(D,2)=1$，写 $x=C/D=c'/d'$ 既约，$|d'|=D'$。对奇数 $D'>1$，$x$ 的 2-adic 数字最终周期长度恰为 $\operatorname{ord}_{D'}(2)$（标准：$2^\ell x-x\in\mathbb Z\iff D'\mid 2^\ell-1$ 的尾部判别）。$D'=1$ 时周期为 1。**[计算]** 300 个随机词（$K\le6$）中周期与 $\operatorname{ord}_{D'}(2)$ 不一致数 = 0。
- **[证明] 推论 1.2**："数字尾部为常数" $\iff \operatorname{ord}_{D'}(2)=1\iff D'\mid 1\iff D\mid C$。所以这一数字条件就是 $D\mid C$ 本身，换了语言而已。
- **[证明] 奇偶序列周期与数字周期脱钩**：对**任意**词 $w$，$Q(x)$ 是周期 $S$ 的纯周期 2-adic 数（**[计算]** 已验证），与 $D'$ 无关；而 $x$ 自身数字周期 $\operatorname{ord}_{D'}(2)$。整数周期轨道 $\iff$ 共轭 $\Phi$ 把周期 $S$ 的序列送到周期 1 的数字串。Bernstein–Lagarias 的 solenoidal 性只保证 $\Phi$ 模 $2^n$ 是置换，不控制"周期长度"这一全局量。
- **[证明] 周期长度能说什么**：$2^S\equiv 3^K\pmod{D'}$，故 $\operatorname{ord}_{D'}(2)\mid S\iff 3^K\equiv1\pmod{D'}$。**[计算]** 随机词中这只占约 2.2%；且 $\operatorname{ord}_{D'}(2)\ge\log_2(D'+1)$ 是平凡下界。两者都不排除 $D'=1$，因为 $D'=1$ 时一切同余都自动成立。即：**周期长度只是 $D'$ 的函数，问"周期能否为 1"就是问 $D'=1$。**
- **[推断] 自动机解释**：2-adic 长除法 $C\div D$（LSB 优先）是状态集 $\mathbb Z/D'$ 的有限自动机，数字周期 = 该自动机中轨道的环长；"进入吸收态 0" $\iff D\mid C$。状态数随 $D\sim2^S$ 指数增长，没有对所有 $K$ 一致的有限自动机——与记忆中"automaton 判据都放过 $-5/-17$ 环"一致：$3x+1$ 在 $-5$（$K=2,S=3$，$C=5,D=-1$）与 $-17$（$K=7,S=11$）上 $D\mid C$ 成立 **[计算]**，2-adic 尾部全 1，完全合法。

### Gaps
- 未取得 Lagarias 1990 "The set of rational cycles for the 3x+1 problem"（Acta Arith. 56）原文，仅见其在 Bernstein–Lagarias 参考文献中的条目；其中关于"哪些分母出现"的精确结论未核实。
- Monks–Yazinski（autoconjugacy）原文未获取，只见 Edgington 的后续工作摘要。

---

## 2. 3-adic：过去词编码与 2-adic/3-adic 一致性

### Takeaway
$x_{j+1}\bmod 3^m$ 由最近 $m$ 个间隔精确决定（公式见下，已验证）；对环，过去词的 3-adic 级数、未来词的 2-adic 级数、实数级数三者收敛到**同一个有理数 $C/D$**，一致性是自动的。"2-adic 周期 + 3-adic 一致"之外不产生任何新约束；整性只在 $p\mid D$ 处判定，等价于 $D\mid C$。

### Cited Findings
- Akin/Bernstein–Lagarias 只处理 2-adic；我未找到 Wirsching LNM 1681 的可读原文来核对其 3-adic 结果的精确表述（见 Gaps）。
- Böhm–Sontacchi 型公式 $x=C/D$ 的推导在 Bernstein–Lagarias 引用的 Lagarias 1990 rational cycles 框架内（参考文献条目见 [Bernstein–Lagarias 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)）。

### Inferences
- **[证明] 定理 2.1（过去词公式）**：令 $A_r=a_j+a_{j-1}+\dots+a_{j-r+1}$（从最近一步向前累加）。由 $x_{i+1}=(3x_i+1)/2^{a_i}$ 迭代 $m$ 次：
$$x_{j+1}=\sum_{i=0}^{m-1}3^i\,2^{-A_{i+1}}+3^m2^{-A_m}x_{j+1-m},\qquad\text{故}\quad x_{j+1}\equiv\sum_{i=0}^{m-1}3^i2^{-A_{i+1}}\pmod{3^m}.$$
$m=1$ 给出 $x_{j+1}\equiv2^{-a_j}\equiv(-1)^{a_j}\pmod 3$。**[计算]** 200 个随机有理环、$m<3K$，失配 0。
- **[证明] 推论 2.2（三种展开同一极限）**：对周期词令 $m=nK\to\infty$：
  - 3-adic：$x=\dfrac{1}{1-3^K/2^S}\sum_{i<K}3^i2^{-A_{i+1}}=\dfrac{\sum_i 3^i2^{s_{K-1-i}}}{2^S-3^K}=\dfrac CD$（在 $\mathbb Z_3$ 中收敛，因 $|3^K|_3<1$）；
  - 2-adic：$x=-\dfrac{C}{3^K}\sum_{n\ge0}(2^S/3^K)^n$（在 $\mathbb Z_2$ 收敛）；
  - 实数：$x=\dfrac{C}{2^S}\sum_{n\ge0}(3^K/2^S)^n$（$D>0$ 时收敛）。
  三者是同一有理数在 $\mathbb R,\mathbb Q_2,\mathbb Q_3$ 的展开，任何"两种展开相容"的条件都恒真。
- **[证明] 命题 2.3（位置分解）**：$x\in\mathbb Z\iff \forall p:\ v_p(x)\ge0$。$p=2,3$：$v_p(D)=0$ 故自动成立；$p\mid D$：$v_p(C)\ge v_p(D)$。所以整性 $=\bigwedge_{p\mid D}[v_p(C)\ge v_p(D)]=[D\mid C]$。这与"按素数 $p$ 的 $K$ 步返回映射：$p\nmid D$ 无约束，$p\mid D$ 为平移"完全吻合：2、3 恰属于"无约束"一类。
- **[推断]** 因此 2-adic 的"未来词"与 3-adic 的"过去词"作为一对**同时**周期的编码，信息总量等于词 $w$ 本身；它们决定的是有理数 $C/D$，而非它是否为整数。

### Gaps
- Wirsching《The Dynamical System Generated by the 3n+1 Function》(LNM 1681, 1998) 中 3-adic 前驱密度结果未能获取原文核对。

---

## 3. 十进/base 6/混合基 $2^a3^b$ 展开与数字和（Stewart, Senge–Straus, 双基表示）

### Takeaway
(i) 任何以 $\{2,3\}$ 生成的基展开：$C/D$ 有限展开 $\iff D'$ 的素因子 $\subseteq\{2,3\}\iff D'=1\iff D\mid C$——又是精确等价。(ii) Stewart/Senge–Straus 只排除"两基数字和都很小"的整数，其下界约为 3（对 $n\le10^{100}$），而环元素（含 $3x+Q_1$ 的整数环）数字和是典型的 $\approx\frac12\log_2x$；且 $C(w)$ 的双基链长 $K$ 远大于一般整数的最短双基长度 $\asymp\log C/\log\log C$，即 $C$ 并不"异常可压缩"。(iii) 一切只依赖 $C(w)$ 的判据对 $q$ 不变，被 scaling 过滤器直接否决。

### Cited Findings
- Senge–Straus (1973)：$a,b$ 乘法独立时，两基数字和都 $\le K$ 的正整数只有有限个（证明依赖 Thue–Siegel–Roth，非有效）。— [Bugeaud 等, arXiv:1706.09804](https://arxiv.org/pdf/1706.09804)；[Spiegelhofer, arXiv:2105.11173](https://arxiv.org/pdf/2105.11173)
- Stewart (J. Reine Angew. Math. 319 (1980) 63–72) 用 Baker 线性型理论使之有效：$s_a(n)+s_b(n)>\dfrac{\log\log n}{\log\log\log n+C(a,b)}-1$（$n>25$；原文记号 $\log_2,\log_3$ 为迭代对数），$C(a,b)$ 未显式。— [arXiv:1706.09804](https://arxiv.org/pdf/1706.09804)
- 双基数系统：每个 $n$ 有长度 $O(\log n/\log\log n)$ 的 $\{2^a3^b\}$ 和表示（Dimitrov–Jullien–Miller），且 Dimitrov–Howe 证明有无穷多 $n$ 的最短表示长度 $\gg\log n/\log\log n$。— [Dimitrov–Howe, arXiv:1001.4133 / PAMS 2011](https://arxiv.org/pdf/1001.4133)；[Berthé–Imbert, DMTCS](https://dmtcs.episciences.org/450/pdf)
- Cobham (1969)：在两个乘法独立基下都可被有限自动机识别的 $\mathbb N$ 子集必最终周期。— [Cobham's theorem](https://en.wikipedia.org/wiki/Cobham%27s_theorem)；[Rigo–Waxweiler, arXiv:0907.0624](https://arxiv.org/pdf/0907.0624)

### Inferences
- **[证明] 命题 3.1（有限进位展开）**：对任意 $B=2^a3^b$ 或混合基 $(B_1,B_2,\dots)$ 且各 $B_i$ 素因子 $\subseteq\{2,3\}$，既约 $c'/D'$ 有有限展开 $\iff D'$ 只含素因子 2、3；由 $\gcd(D,6)=1$ 得 $\iff D'=1$。实数展开的周期为 $\operatorname{ord}_{D'}(6)$（base 6）等，同 §1 只是 $D'$ 的函数。**这是"进位系统必然遇到 $D\mid C$"的最干净形式。**
- **[证明] 命题 3.2（$C$ 是单调双基链）**：$C=\sum_i 3^{K-1-i}2^{s_i}$，3 的指数严格降、2 的指数严格升——恰为密码学中的"double-base chain"。故环条件 $\iff D$ 整除一条长度 $K$、指数界 $(K-1,S-1)$ 的单调双基链。这是 $D\mid C$ 的改写，不是新约束。
- **[计算] $C$ 不异常**：$\log C\approx S\log2\approx1.1K$；$\log C/\log\log C$ 在 $K=100$ 时约 23，$K=1000$ 时约 157，远小于链长 $K$。所以"$C$ 双基复杂度 $\le K$"不比一般整数更强，Dimitrov–Howe 型计数下界无从发力。
- **[计算] 数字和**：Stewart 下界 $\frac{\log\log n}{\log\log\log n}$ 在 $n=10^6,10^{20},10^{100}$ 分别约 2.7、2.9、3.2。对 2000 个随机词构造的 $3x+Q_1$ 整数环元素 $x=C/g$（$x>10^6$），$s_2(x)/\log_2x$ 均值 0.531、$s_3(x)/\log_3x$ 均值 1.058，与随机整数（0.5、1.0）无差别。环元素数字和远在 Stewart 下界之上，Stewart/Senge–Straus 无法排除任何东西。
- **[证明] scaling 否决**：$3x+q$ 的环元素为 $x_q=qC/D$，满足 $D\,x_q=qC$。取 $q=Q_1=D/g$ 得整数 $x_q=C/g$。故：(a) 任何只关于 $w$、$C(w)$、$s_2(C),s_3(C)$、双基长度的性质对 $3x+1$ 与 $3x+Q_1$ 相同，不能排除；(b) 关于 $x$ 的数字判据必须用到 $q=1$，即用到 $x=C/D$——而 §1–§3.1 表明 2/3 基判据对 $C/D$ 的唯一整性信息是 $D'=1$。
- **[推断] Baker 的同源性**：Stewart 定理本身由 Baker 线性型证明，与 Steiner/Simons–de Weger/Hercher 用来下界 $|2^S-3^K|$ 的工具相同，属于**阿基米德位置**的信息，只能给出环长下界（已知 $m\le91$ 无 $m$-环，见记忆），不能处理 $p\mid D$ 处的整除。
- **[推断] Cobham 无杠杆**：Collatz 映射在 base 2 下是有限转换器（$3x+1$ 的进位 $\in\{0,1,2\}$），但 Cobham 定理涉及"同时 2-自动与 3-自动"的集合；环元素集（若猜想成立为 $\{1\}$，否则有限集）在任意基下平凡自动，定理不给信息。单个词的不动点问题需要 $\sim D$ 个状态的自动机，见 §1。

### Gaps
- Conway (1972) 广义 Collatz 映射不可判定、Kurtz–Simon (2007) $\Pi^0_2$-完全性：本轮未取得原文核对，仅凭已有知识（可在 [Lagarias 注释书目 arXiv:math/0309224](https://www.arxiv.org/pdf/math/0309224v6) 中查）。它们说明"一般性自动机/数字方法"对广义映射不可能成功，但不直接涉及 $D\mid C$。
- 未找到任何文献将 Senge–Straus/Stewart 直接用于 Collatz 环；搜索结果中无此类工作（"未发现"本身是信号）。

---

## 4. 文献定位与总判定

### Takeaway
Akin、Bernstein–Lagarias 的 2-adic 框架明确把难点定位为"整数是 $\mathbb Z_2$ 中测度零的非典型可数集"，与本笔记结论一致：数字/进位/自动机视角在 $\{\infty,2,3\}$ 上工作，而环的整性障碍住在 $p\mid D$ 上。

### Cited Findings
- 共轭 $\Phi$ 的 solenoidal 性（模 $2^n$ 置换）与 Periodicity/Fixed Point 猜想。— [Bernstein–Lagarias 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)
- Akin：整数 = 周期 1 的 2-adic 数；generic 点轨道不进入环；问题难在非典型可数集。— [Akin 2004](https://math.sci.ccny.cuny.edu/document/Akin2004_WhyThreeXisHard.pdf)
- 双基长度上下界；Stewart/Senge–Straus。— [arXiv:1001.4133](https://arxiv.org/pdf/1001.4133)；[arXiv:1706.09804](https://arxiv.org/pdf/1706.09804)

### Inferences — 判定表
| 方法 | 看到的位置 | 结论 |
|---|---|---|
| 2-adic 数字尾部 / 周期 $\operatorname{ord}_{D'}(2)$ | 2 | **[证明]** $\equiv D\mid C$ |
| 奇偶序列 $Q(x)$ 周期 $S$ | 2 | **[证明]** 对一切 $w$ 成立，无约束 |
| 3-adic 过去词展开 | 3 | **[证明]** 恒收敛到 $C/D$，无约束 |
| 2-adic 与 3-adic 相容 | 2,3 | **[证明]** 自动成立，无约束 |
| base 6 / $2^a3^b$ 有限展开 | 2,3（有限性⇔分母） | **[证明]** $\equiv D\mid C$ |
| 实数展开 / 大小 | $\infty$ | 环长下界（Baker），非排除 |
| $s_2,s_3$ 数字和（Stewart） | $\infty$（Baker） | **[计算]** 无约束；作用于 $C$ 时被 scaling 否决 |
| $C$ 的双基链长 | — | **[计算]** $K\gg\log C/\log\log C$，无约束；$q$-不变 |
| 有限自动机 / Cobham | 2 或 2,3 | **[推断]** 状态数 $\sim D'$，退化为长除法 $\equiv D\mid C$ |

- **[推断] 总判定**：本方向**必然**遇到 $D\mid C$。原因是结构性的：$\gcd(D,6)=1$ 使 2、3 处的一切数字信息（无论多精细）都落在 $\mathbb Z_2\cap\mathbb Z_3\cap\mathbb Q\supset\{C/D\}$ 内，而"$C/D\in\mathbb Z$"按位置分解后的非平凡部分只在 $p\mid D$。唯一可能跳出的路线是把数字条件与 $p\mid D$ 处的信息**耦合**（例如证明某个 2-adic 数字统计量迫使 $\operatorname{ord}_{D'}(2)$ 很大），但这等于在 $D'$ 上做文章，仍是 $D\mid C$ 的形式；并需注意 $-5,-17$ 环（$D\mid C$ 成立）与 $3x+Q_1$ 环作为反例检验。

### Gaps
- 未核实是否有工作用"$\operatorname{ord}_{D'}(2)$ 与 $S$ 的关系"做环排除；本轮搜索未见。
