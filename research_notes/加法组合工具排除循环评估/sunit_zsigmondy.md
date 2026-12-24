# S-单位方程与 Zsigmondy（本原素因子）能否提供"使用整数性的第三条路"排除 3x+1 非平凡循环

记号同前：奇元素 $x_1,\dots,x_K$（下标模 $K$），$3x_j+1=2^{u_j}x_{j+1}$，$S=\sum u_j$，$D=2^S-3^K$，$C_j$ 为第 $j$ 个轮换的 $C$，$Dx_j=C_j$。标记：【证】完整证明（自证或引用定理），【算】有范围的精确计算，【猜】启发式，【推】未逐条核验的推断。
脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/ac4/sunit.py`（障碍循环的乘积恒等式、逐素数平衡、$|S_X|$、成对 abc 质量；2000 个随机字的有理循环），`.../ac4/rho.py`（阈值，Dickman 部分数值不准，正文改用已知值）。
本笔记**不重复**上一轮已有结论（固定 $K$ 有限、无规范见证素数、12% 的 $(S,K)$ 无本原素因子、循环方程本身不是 S-单位方程）。

**判决总表**

| 工具 | 判决 | 能给出什么 | 被谁击破 / 为何无杠杆 |
|---|---|---|---|
| 成对 S-单位方程 $3x_j+1=2^{u_j}x_{j+1}$ + Beukers–Schlickewei 计数 | **可用但无杠杆**【证】 | 若全部 $x_j$ 落在秩 $r$ 的群里，则 $K\le2^{8r+8}$，即 $r\ge\log_2K/8-1$ | 同一组 $K$ 个方程被**每个字的有理循环**满足（$S$ 换成 $D\prod C_j$ 的素因子），所以它不用整数性；只排除"光滑循环" |
| Størmer/Lehmer（相邻光滑数对）+ 验证界 $2^{71}$ | **可用但无杠杆**【证，依赖两项已发表计算】 | 任何非平凡正循环中，每对相邻奇元素 $x_j,x_{j+1}$ 至少有一个含 $>97$ 的素因子 | 排除的是零密度类；对标度族 $3x+d$ 同样成立（把 $d$ 的素数并入），不区分 $c$ |
| 乘积闭包 $\prod(3x_j+1)=2^S\prod x_j$、逐素数平衡 | **不适用**【证+算】 | 仅推出已知的 $3\nmid x_j$ | 对每个字的有理循环恒成立（2000/2000）；在 $p\nmid D$ 处自动成立，在 $p\mid D$ 处的"非负性"逐字等价于 $D\mid C$（Parseval 过滤器） |
| Zsigmondy/Bang 本原素因子（$2^n-1$、$3^n-1$、$2^S-3^K$） | **不适用**【证】 | 无 | $3x_j+1$ 不是整除序列，本原素因子定理无对象；$2^n-1,3^n-1$ 只进入 $\operatorname{ord}_p2,\operatorname{ord}_p3$，落入上一轮的群论盲性定理；$2^S-3^K$ 已知无 Zsigmondy 性 |
| abc 用于每个三元组 $(3x_j,1,2^{u_j}x_{j+1})$ | **可用但无杠杆**【证，以 abc 为假设】 | $3x_j<\kappa_\varepsilon\operatorname{rad}(6x_jx_{j+1})^{1+\varepsilon}$：排除"相邻两元都高度幂满"的循环 | 典型整数的根近似等于自身，无矛盾；障碍循环成对质量 $\le0.87$【算】；对乘积用 abc 是 $K$ 项关系，失效 |

总判断：S-单位/Zsigmondy 能提供的"整数性用法"只有一种，即**唯一分解给出的根（radical）大小**。它是真正不同于 $D\mid C$ 和尺寸（乘积公式）的第三种用法，但它能排除的只是"元素光滑或幂满"的循环，这是零密度类；对一般循环它与"$x_j$ 是任意有理数且 $D\prod C_j$ 的素因子集足够大"无法区分。

## 问题 1：多轮换 S-单位系统——把 $\prod x_j$ 的素因子并入 $S$，计数能否给出矛盾？

### Takeaway
每个相邻对 $3x_j+1=2^{u_j}x_{j+1}$ 确实是 $S_X$-单位方程 $a+b=1$（$a=3x_j/(2^{u_j}x_{j+1})$，$b=1/(2^{u_j}x_{j+1})$），$K$ 个解两两不同，于是 Beukers–Schlickewei 给出 $K\le2^{8r+8}$。但这只排除秩 $r<\log_2K/8-1$ 的"光滑循环"；而且同一组方程被每个字的有理循环满足，所以这个计数**不使用**整数性，不是一般循环的排除工具。

### Cited Findings
- Beukers–Schlickewei：$\Gamma\subset(\mathbb C^*)^2$ 秩 $r$ 时，$x+y=1$ 在 $\Gamma$ 中至多 $2^{8r+8}$ 个解；界只依赖秩 — [Beukers 讲义 s-units.pdf](https://webspace.science.uu.nl/~beuke106/s-units.pdf)；[Koymans–Pagano, arXiv:1610.08377](https://arxiv.org/pdf/1610.08377)（转述该界并推广到正特征）
- Evertse 讲义给出 S-单位方程的一般理论与 $n$ 项情形（界随 $n$ 超指数增长）— [Evertse, 00-equation.pdf](https://pub.math.leidenuniv.nl/%7Eevertsejh/00-equation.pdf)
- Størmer 定理：给定有限素数集 $P$，两端都 $P$-光滑的相邻整数对只有有限多个；Lehmer 的计数界为 $(2^k-1)\max(3,(p_k+1)/2)$，并有显式大小界；3-光滑对 4 个，5-光滑 10 个，7-光滑 23 个 — [Wikipedia: Størmer's theorem](https://en.wikipedia.org/wiki/St%C3%B8rmer%27s_theorem)
- 最大的一对相邻 100-光滑数是 $x=9591468737351909375$ 与 $x+1$（Luca–Najman 表；CHM 算法在 227-光滑搜索中才找到它）— [Conrey–Holmstrom–McLaughlin, Smooth neighbors, arXiv:1212.5161](https://arxiv.org/pdf/1212.5161)；[Luca–Najman, arXiv:1005.1533](https://arxiv.org/pdf/1005.1533)
- 所有 $n<2^{71}\approx2.36\times10^{21}$ 都已验证收敛到 1 — [Wikipedia: Collatz conjecture](https://en.wikipedia.org/wiki/Collatz_conjecture)（上一轮报告引 Barina 2025）

### Inferences
- 【证】**解两两不同。** 第 $j$ 个解是 $\big(\tfrac{3x_j}{3x_j+1},\tfrac1{3x_j+1}\big)$，由 $x_j$ 决定，循环中 $x_j$ 互异，故 $K$ 个解互异。若所有 $x_j$ 的素因子落在 $P$ 中，令 $\Gamma=\langle-1,2,3,P\rangle^2$（秩 $r=|P\cup\{2,3\}|$），得 $K\le2^{8r+8}$，即
  $$r\ \ge\ \tfrac18\log_2K-1 .$$
  【算】$K=10^6$ 时 $r\ge1.5$，$K=10^{11}$ 时 $r\ge3.6$，$K=10^{20}$ 时 $r\ge7.3$。这只是"循环元素合起来至少用到个位数个素数"，任何实际候选都远超此数（障碍循环 $|S_X|$ 已达 20–26，见问题 2）。
- 【证】**Størmer 版本强得多，且只需一对。** $3x_j$ 与 $3x_j+1=2^{u_j}x_{j+1}$ 是相邻整数；若 $x_j,x_{j+1}$ 都 100-光滑，则它们是相邻 100-光滑对，故 $3x_j\le9591468737351909375<3\cdot2^{71}$。而非平凡循环的每个元素都 $\ge2^{71}$（验证界），矛盾。结论：**任何非平凡正循环中，每对相邻奇元素至少有一个含大于 97 的素因子。** 这是一个真定理（依赖 $2^{71}$ 验证和 Luca–Najman/CHM 的完整 100-光滑表），而且是用唯一分解（整数性）证的。
- 【猜】但它排除的类测度为零：$\sim2^{71}$ 大小的数 97-光滑的概率约为 $\rho(u)$，$u=\log(3\cdot2^{71})/\log97\approx11$，$\rho(11)$ 在 $10^{-12}$ 量级（已知 $\rho(10)\approx2.8\times10^{-11}$，此值未在本轮取得来源，见 Gaps）。
- 【证】**它不用整数性：有理循环满足同一系统。** 对任意字 $w$，有理循环 $x_j=C_j/D$ 精确满足 $3x_j+1=2^{u_j}x_{j+1}$（【算】2000 个随机字 0 例外，见问题 2），并且所有 $x_j$ 是 $S'$-单位，$S'=\{2,3\}\cup\operatorname{supp}(D\prod_jC_j)$。所以 Beukers–Schlickewei 对整数循环和有理循环给出同一个结论"$|S|\gtrsim\log K$"。整数性只把 $S'$ 缩小为 $\operatorname{supp}(\prod C_j/D)$，而没有任何机制让它小于 $\log K$ 量级——要得到矛盾，必须先从别处证明循环元素光滑，而 $D\mid C_j$ 不提供这一点。
- 【证】**多轮换差、比也不产生新的单位方程。** 跨 $m$ 步：$2^{s}x_{j+m}=3^mx_j+C^{(m)}_j$，其中 $C^{(m)}_j$ 是 $m$ 个 $\{2,3\}$-单位之和，不是单位；把它展开就回到 $m+2$ 项方程，Evertse–Schlickewei–Schmidt 的界随项数超指数增长（[Evertse 讲义](https://pub.math.leidenuniv.nl/%7Eevertsejh/00-equation.pdf)），与上一轮"对 $K$ 不一致"的结论相同。两步之比 $x_{j+1}/x_j=(3+1/x_j)/2^{u_j}$ 也只是同一方程的改写。
- 【证】**标度检验。** $3x+d$：$3x_j+d=2^{u_j}x_{j+1}$，把 $d$ 的素因子并入 $S$，仍是 $a+b=1$ 型方程，结论相同；$3x+13$ 的 131 循环（$K=15$，$|S_X|=20$）、$3x+5$ 的 187/347 循环（$K=17$，$|S_X|=24,26$）远在界内【算】。所以该工具不区分 $c$，属于盲的一侧；但它是真定理，不会被任何真实循环"击破"，只是对一般循环无力。
- 判定：**可用（排除光滑循环），不是第三条路的可用实现。**

### Gaps
- Evertse 1984 对 $\mathbb Q$ 上 S-单位方程的原始界（我记得形如 $3\cdot7^{d+2s}$）未取得原文核实；本笔记改用 Beukers–Schlickewei 的 $2^{8r+8}$。
- 下界方向（存在 $S$ 使 $a+b=c$ 有 $\exp(s^{2-\sqrt2-\varepsilon})$ 个解，Konyagin–Soundararajan；更早 Erdős–Stewart–Tijdeman）为记忆，未检索核实；若成立，则即使最优计数也只能给出 $r\gtrsim(\log K)^{1/(2-\sqrt2)}$，仍远小于实际。
- 3x+1 非平凡循环 $K$ 的当前最佳下界数值本轮未检索（上一轮只引 Hercher 的 $m\le91$）。
- Dickman 函数值 $\rho(10),\rho(11)$ 来自记忆；脚本的欧拉积分不准，未采用。

## 问题 2：Zsigmondy / 本原素因子与乘积闭包 $\prod(3x_j+1)=2^S\prod x_j$

### Takeaway
乘积闭包和由它推出的逐素数平衡 $\sum_jv_p(x_j)=\sum_jv_p(3x_j+1)$（$p$ 奇）是 $K$ 个方程在 $\mathbb Q$ 上的形式推论，对每个字的有理循环都成立；整数性只额外给出 $v_p\ge0$，在 $p\nmid D$ 处自动，在 $p\mid D$ 处等价于 $D\mid C$。Zsigmondy 型定理在这里没有可作用的整除序列。两者都**不适用**。

### Cited Findings
- 上一轮：$2^S-3^K$ 在 12% 的字所在的 $(S,K)$ 上没有"本原"素因子，二元序列不满足 Zsigmondy 型定理 — [ring_valuation.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/ring_valuation.md)
- 上一轮群论盲性定理：只依赖 $(a,S,K)$ 与 $D$ 各因子群数据的判据看不见 $c$ — [report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/report.md)
- Rozier 2023 在"除一项外全为奇"的有限 Collatz 序列类上用 abc 提高起点下界，并指出该数论结果对非平凡循环研究是核心的；没有排除循环 — [Rozier, arXiv:2306.15284](https://arxiv.org/pdf/2306.15284)

### Inferences
- 【证】**乘积闭包是形式恒等式。** 把 $3x_j+1=2^{u_j}x_{j+1}$ 对 $j$ 相乘即得 $\prod(3x_j+1)=2^S\prod x_j$，不需要整数性。【算】2000 个随机字（$K\le12$）的有理循环 $x_j=C_j/D$：闭合与乘积恒等式 0 例外；13 条障碍/真实循环（$3x\pm1$、$5x+1$、$181x+1$、$3x+13$、$3x+5$）全部满足乘积恒等式和逐素数平衡（sunit.py）。
- 【证】**平衡式的内容。** 对奇素数 $p$：$\sum_jv_p(x_j)=\sum_jv_p(3x_j+1)$。$p=3$ 给出 $v_3(\prod x_j)=0$，即 $3\nmid x_j$（已知）。$p\ge5$ 时，对 $p$-整的 $x_j$ 它说"$x_j\equiv0$ 与 $x_j\equiv-3^{-1}\pmod{p^e}$ 的命中次数按 $e$ 累加后相等"，是一个只涉及剩余 $0$ 与 $-1/3$ 的逐点陈述。
- 【证】**Parseval 过滤器下的判定。** 对有理循环，$p\nmid D$ 时 $x_j$ 是 $p$-整的，平衡式照样成立，所以它在这些素数上是自动的（盲）；$p\mid D$ 时两边各含 $-Kv_p(D)$ 并相消，平衡式仍成立，而"$v_p(x_j)\ge0$ 对所有 $j$"正是 $v_p(D)\le v_p(C_j)$，即 $D\mid C$ 的 $p$ 部分。所以它对剩余 0 的逐点陈述要么自动，要么逐字等价于 $D\mid C$。**不通过** Parseval 过滤器（落在"等价"一侧）。
- 【证】**"奇素数集在 $x\mapsto3x+1$ 下封闭"不受标度、符号、乘数影响。** $ax+c$ 循环有 $\prod(ax_j+c)=2^S\prod x_j$；$3x-1$、$5x+1$、$181x+1$、$3x+13$、$3x+5$ 的循环都满足【算】。所以任何只从这一闭包导出的判据同时被三类障碍击破。
- 【证】**Zsigmondy 无对象。** 本原素因子定理（Bang、Zsigmondy、Bilu–Hanrot–Voutier）作用于整除序列 $a_n\mid a_m$（$n\mid m$），例如 $2^n-1$、$3^n-1$ 或 Lucas 序列。循环中的 $(3x_j+1)_j$ 不是这样的序列。$2^n-1$ 与 $3^n-1$ 的本原素因子 $q$ 只通过 $\operatorname{ord}_q2$、$\operatorname{ord}_q3$ 进入问题，属于上一轮群论盲性定理覆盖的乘法数据；$2^S-3^K$ 不是单指标序列，已知无 Zsigmondy 性质。【推】唯一可能的接口是"本原素因子 $q\mid D$ 不能出现在更短的 $D'$ 中"，上一轮已用 $(15,6)$ 等反例说明它不能作规范见证。
- 【证，以 abc 为假设】**abc 用于每个相邻三元组。** $(3x_j,1,2^{u_j}x_{j+1})$ 互素（$c=1$ 时），abc 给出 $3x_j+1<\kappa_\varepsilon\operatorname{rad}(6x_jx_{j+1})^{1+\varepsilon}$，只排除"相邻两元的根都约 $\le x^{1/2}$"的高度幂满循环。【算】障碍循环成对质量最大值：$3x+1$ 平凡 0.774，$5x+1$ 0.65–0.82，$181x+1$ 0.76–0.87，$3x-1$ 0.57–0.63，$3x+13$ 0.531，$3x+5$ 0.533–0.536；都远小于 1，与 abc 相容。对乘积 $\prod$ 或跨多步用 abc 会变成 $K+2$ 项关系，$n$-项 abc 的指数随项数增长而失效（上一轮已述）。判定：可用但无杠杆。

### Gaps
- 未找到任何把 Zsigmondy/本原素因子用于 Collatz 循环排除的文献；检索结果只有 Rozier 2023（abc）与 Kaneda（[arXiv:1010.6206](https://arxiv.org/pdf/1010.6206)）。
- 未测试"相邻对 abc 质量"在大 $S$ 随机字有理循环上的分布（有理循环的三元组含 $D$，即 $3C_j+D=2^{u_j}C_{j+1}$，与 $3x+D$ 的整数循环相同，因此不会提供区分）。

## 问题 3：过滤器检验汇总

### Takeaway
本轮评估的工具没有一个被真实循环"击破"成假命题——它们本身都是真定理或真恒等式；但它们全部对 $c$ 盲（标度过滤器下同样成立），因而不能单独排除 $c=1$ 的循环。乘积闭包另外在 Parseval 过滤器下落入"等价"一侧。

### Cited Findings
- 过滤器定义（标度、符号、乘数）与障碍集 — [report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/report.md)

### Inferences
| 工具 | 标度（$3x+d$：131；187、347） | 符号（$3x-1$：$\{5,7\}$、17 循环） | 乘数（$5x+1$、$181x+1$、F3） | Parseval |
|---|---|---|---|---|
| S-单位计数 / Størmer | 同样成立（$d$ 的素数并入 $S$），不区分 $c$ | 同样成立（$3x_j-1=2^ux_{j+1}$ 也是 $a+b=1$） | 同样成立 | 不涉及剩余 0；用的是根的大小 |
| 乘积闭包 / 平衡 | 成立【算】 | 成立【算】 | 成立【算】 | 自动或等价于 $D\mid C$ |
| Zsigmondy | 无对象 | 无对象 | 无对象 | — |
| 成对 abc | 相容（质量 ≤0.54）【算】 | 相容（≤0.63） | 相容（≤0.87） | 不涉及 |
- 【证】障碍循环都很短、元素很小，因此全部落在 Størmer/Beukers–Schlickewei 的有限例外集之内；这正说明这些工具"只排除大且光滑"的循环。

### Gaps
- 未对 F3 族（$(2^m-3)x+9$）的元素做光滑性统计。

## 问题 4：文献与 abc 状态

### Takeaway
没有找到用 S-单位计数或 Zsigmondy 排除 Collatz 循环的文献；Rozier 2023 的 abc 结果只针对"一块"的序列类。abc 状态（2026 年 12 月）来源冲突：本轮检索未找到已完成 Lean 证明的记录，与项目记忆相矛盾；本笔记只把 abc 当假设，且结论不依赖它。

### Cited Findings
- Rozier 2023：在假设 abc 下提高某类有限 Collatz 序列（除一项外均为奇）的起点下界 — [arXiv:2306.15284](https://arxiv.org/pdf/2306.15284)
- Rozier–Terracol 2025 研究"悖论"序列，数值上除平凡循环外有限多次出现，支持 Terras 猜想 — [arXiv:2502.00948](https://arxiv.org/pdf/2502.00948)
- Kaneda 关于循环的两点注记（含 abc 尝试） — [arXiv:1010.6206](https://arxiv.org/pdf/1010.6206)
- Beukers–Schlickewei 界 $2^{8r+8}$ — [Beukers 讲义](https://webspace.science.uu.nl/~beuke106/s-units.pdf)；[arXiv:1610.08377](https://arxiv.org/pdf/1610.08377)
- abc 状态：2026 年的检索结果显示 Mochizuki 证明的形式化（Mochizuki 与 ZEN 两个项目）仍有"严重障碍"（New Scientist 2026 年 7 月报道，经检索摘要转述，未读原文）；有 2026 年论文在**假设** abc 下由 AxiomProver 给出 Lean 证明 — [arXiv:2603.29970](https://arxiv.org/pdf/2603.29970)；Mason–Stothers（函数域 abc）已进 mathlib — [arXiv:2408.15180](https://arxiv.org/pdf/2408.15180)。本轮未检索到 2026 年 12 月已完成的 abc Lean 证明。与项目记忆（"RH/ERH/abc 在 2026 年 11–12 月有 Lean 检验证明"）及上一轮报告所引 Wikipedia/xenospectrum 的说法冲突，未能裁决。

### Inferences
- 【证】本轮所有判决都不依赖 abc：S-单位与 Størmer 是无条件定理；成对 abc 只排除幂满循环，即使 abc 已证也不改变"无杠杆"判决。

### Gaps
- abc 2026 年 12 月状态只检索一次，结果与记忆冲突；需要直接查看 Sutherland 核验页或 openai/math 仓库确认。
