# 负状态子图与负段长度上界：文献调研

背景（取自[允许变号时的二阶差下界](../E2%20上界与%20GCD%20判据/signed_lower.md)第 2–4 节）：状态 $A_t\in\{1,3\}^3$ 是有限自动机，扩充为 $(A_t,I_t)$，递推为 $2dI_{t+1}=3I_t+J_t$，$J_t$ 取有限多个值，$I_t$ 的分母与 6 互素，且有奇偶约束 $I_t\equiv v_0+v_2\pmod 2$。目标是证明 $I_t<0$ 的合法路径不能任意长，或者给出长度上界。

调研截止 2026-12-23。标注【证】的是已发表或已核实的定理，【启】的是启发式模型或猜想，【推】的是本笔记自己的推论，尚未写成证明。

## Q1. 负整数上的 Collatz：负循环及其对自动机/2-adic 论证的阻碍

### Takeaway
在负整数上，Collatz 映射已知有 3 个循环（经过 −1、−5、−17），猜想没有别的，但这一点同样没有证明。有理循环要么全正、要么全负。因此任何“负段不能任意长”的论证都必须用到能排除负循环的信息，单靠局部转移规则做不到。

### Cited Findings
- 【证/猜】把映射推广到全体整数后，除 0 和 1 的循环外还有 −1、−5、−17 三个循环。Böhm–Sontacchi 猜想这五个就是全部循环，至今未证。来源：Lagarias 注释书目的 HTML 版 — [Lagarias, annotated bibliography 节点](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/anhtml/node8-an1.shtml)；[Wikipedia: Collatz conjecture](https://en.wikipedia.org/wiki/Collatz_conjecture)（按非 shortcut 映射给出：−1→−2→−1 长 2，−5→−14→−7→−20→−10→−5 长 5，−17 的循环长 18）。
- 【证】Halbeisen–Hungerbühler（Acta Arith. 78.3, 1997）第 1–2 节：在 $\mathbb Q_{(2)}$ 中，伪循环与 Collatz 循环是同一集合（Lemma 1）。他们定义 $\varphi(s)=\sum_j s_j3^{s_{j+1}+\dots+s_l}2^{j-1}$，有拼接公式 $\varphi(s\bar s)=3^{n(\bar s)}\varphi(s)+2^{l(s)}\varphi(\bar s)$。Lagarias 的 Lemma 2 给出 $\phi_s(x)=(3^{n}x+\varphi(s))/2^{l}$，所以由字 $s$ 生成的唯一循环点是 $x_0=\varphi(s)/(2^{l}-3^{n})$。由于 $\varphi>0$，**循环的符号就是 $2^l-3^n$ 的符号**，即“Cycles are either positive or negative”。来源：[Halbeisen–Hungerbühler, Optimal bounds for the length of rational Collatz cycles](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)。
- 【证】Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. 56 (1990) 33–53，系统研究 $\mathbb Q_{(2)}$ 中的有理循环，与 $3x+k$ 映射相联系 — [IMPAN](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)；[EUDML](https://eudml.org/doc/206298)。
- 【证】2-adic 框架：$T$ 在 $\mathbb Z_2$ 上连续、保测度且遍历。奇偶向量映射 $Q$ 是 2-adic 等距，每个无限奇偶序列恰好对应一个 2-adic 整数 — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)。
- 【证】Bernstein–Lagarias 共轭映射 $\Phi$（Canad. J. Math. 48 (1996) 1154–1169）是 solenoidal 双射，在每个 $\mathbb Z/2^n$ 上诱导置换；$n\ge6$ 时这个置换的阶为 $2^{n-4}$。周期性猜想推出整数上没有发散轨道；不动点猜想认为 $\Phi$ 只有两个奇不动点（−1 和 1/3）。对 $ab$ 奇的 $ax+b$ 映射有同样的结果；$x\mapsto kx$ 把 $3x+1$ 共轭到 $3x+k$ — [Bernstein–Lagarias PDF](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)；[Yazinski, arXiv:1102.5547](https://arxiv.org/pdf/1102.5547)。
- 【证】Monks–Yazinski（Discrete Math. 275 (2004) 219–236）：$T$ 有唯一的非平凡自共轭 $\chi$，把奇偶向量逐位取反。整数中唯一自共轭的循环是 {1,2}，自共轭循环只含正元。对有理 2-adic 整数 $x$，$x$ 与 $\chi(x)$ 奇偶向量中 1 的极限比例之和为 1 — [Monks 摘要](https://monks.scranton.edu/files/pubs/autoconjabs.txt)。
- 【证】2026 年的算法论文 arXiv:2602.10466 指出，它的 $n<2^N$ 验证算法不加实质修改即可用于负整数（用 $(3n-1)/2$ 形式）。这是计算验证，不是新的理论界 — [arXiv:2602.10466](https://arxiv.org/pdf/2602.10466)。

### Inferences
- 【推】$x\mapsto -x$ 把负整数上的 $3x+1$ 共轭到正整数上的 $3x-1$，这是初等事实。所以“负段”问题本质上是另一个带非平凡循环的 Collatz 型系统，局部规则无法区分正负两侧。这与记忆中的“b 层条件对 $D_u$ 盲”是同一类现象。
- 【推】把 Halbeisen–Hungerbühler 的 $\varphi$ 拼接公式移植到 $I$ 递推：沿长度 $n$ 的一段，
  $$2^n\Big(\prod d\Big) I_{t+n}=3^nI_t+\Phi(J\text{-字}),$$
  $\Phi$ 由 $J_t$ 与 $d$ 的序列按同样的拼接规则给出。与原 Collatz 的区别在于 $J_t$ 可正可负，所以 $\Phi$ 不再保号，“循环全正或全负”的二分不能直接搬过来。用户的 $J_t<3+2d$ 引理（只允许 $(1,-1)$ 一种反向变号）可以看成这种二分的部分替代。
- 【推】最直接可用的 2-adic 工具是：奇偶向量与 $\bmod 2^n$ 剩余类一一对应（Terras/Everett 型引理，[Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture) 的“$Q$ 是 2-adic 等距”）。在 $I$ 递推中，若 $d$ 在一段内只取有限多个与 2 互素的值，则长度 $n$ 的转移字决定 $I_t\bmod 2^n$。所以若 $|I_t|\le M$ 且 $n>\log_2(2M)+O(1)$，$I_t$ 被字唯一确定。长负段于是要么被迫贴近该字的“周期点” $\Phi/(2^n\prod d-3^n)$，即一个负的 $(A,I)$ 循环，要么 $|I|$ 必须增长。这把“负段长度上界”化归为两件事：(a) 列出 $(A,I)$ 图中所有负循环（$|I|$ 有界时状态有限，可穷举）；(b) 用整数循环的全局信息（如 $Q>1$ 时无零点、$\sum g_t>0$）排除它们。

### Gaps
- Böhm–Sontacchi 的原始文献在本次检索中未直接核实，只有二手引用。
- 未找到任何专门研究“Collatz 型仿射递推中负值段长度”的论文。这一具体问题在文献中似乎没有现成结果（检索未见，不代表不存在）。

## Q2. 仿射递推 / 广义 Collatz 自动机：不可判定性、2-adic 共轭、Tao、循环下界与 Baker 方法

### Takeaway
对一般分段仿射整数映射，“不存在无限路径”（mortality/termination）是不可判定的，而且是 $\Pi^0_2$ 完全的，二维时已不可判定。因此不存在通用算法，必须利用用户系统的具体结构（有限状态、$J_t$ 有界、扩张率 $3/(2d)$）。循环下界文献（Eliahou、Simons–de Weger、Hercher）的核心是对循环取乘积的恒等式加 $\log_2 3$ 的连分数逼近，这正是 signed_lower.md 第 2 步所用的同类工具。

### Cited Findings
- 【证】Conway（1972）：广义 Collatz 问题在算法上不可判定，可以编码停机问题。Kurtz–Simon（TAMC 2007, LNCS 4484, 542–553）：全称形式（所有 $n>0$ 都到达 1）是 $\Pi^0_2$ 完全的。Ben-Amram 2015 证明模数固定为 6480 时依然如此 — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)；[Kurtz–Simon 论文条目](https://researchr.org/publication/KurtzS07)；[Kurtz 1990 Usenet 帖](https://utzoo.superglobalmegacorp.com/usenet/b181/comp/theory/1085.txt)。MathWorld 指出这些证明不能用于原始 Collatz 问题 — [MathWorld](https://mathworld.wolfram.com/CollatzConjecture.html)。
- 【证】Ben-Amram, *Mortality of iterated piecewise affine functions over the integers: decidability and complexity*（STACS 2013；Computability 1(1) 2015, 19–56）：整数上的 mortality 在二维已不可判定，整数和连续情形都是 $\Pi^0_2$ 完全；一维分段仿射函数的 mortality 是 PSPACE 完全，任意维仿射（不分段）函数可在多项式时间判定。不可判定性的证明用的正是 Collatz 变体 — [Dagstuhl LIPIcs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2013.514)；[Wikipedia: Mortality](https://en.wikipedia.org/wiki/Mortality_(computability_theory))。
- 【证】Carelli, *Loop Termination and Generalized Collatz Sequences*（arXiv:2605.15094，2026-05，ICALP 2026）：单变量线性约束整数循环的终止性在多项式时间内可判定，**条件是**一个关于广义 Collatz 序列的长期猜想成立；反过来，任何判定程序都会解决该猜想的一些未决实例。若单变量循环有循环迹，则必有长度不超过 2 的循环迹 — [arXiv:2605.15094](https://arxiv.org/abs/2605.15094)。
- 【证】Tao（Forum Math. Pi 10 (2022) e12）：对任意 $f(N)\to\infty$，按对数密度几乎所有 $N$ 都满足 $\mathrm{Colmin}(N)<f(N)$。论文认为，几乎所有 $N$ 的一致有界版本可能与完整猜想一样难 — [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562)；[IAS 摘要](https://ias.edu/node/268996)。Gonçalves–Greenfeld–Madrid 推广到更一般的映射 — [arXiv:2111.06170](https://arxiv.org/pdf/2111.06170)。
- 【证】Steiner（1977）：除 (1;2) 外没有 1-循环。Simons（2005）：没有 2-循环。Simons–de Weger（Acta Arith. 117 (2005) 51–70）：$k\le68$ 时没有 $k$-循环，2010 年的更新提高到 76。Hercher（J. Integer Seq. 26 (2023) Art. 23.3.5）：没有 $m\le91$ 的 $m$-循环，即任何非平凡循环至少有 92 个局部极小 — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)；[Hercher JIS](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)；[arXiv:2201.00406](https://arxiv.org/pdf/2201.00406)；[勘误](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)；[Simons–de Weger 条目](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/117/1/82263/theoretical-and-computational-bounds-for-m-cycles-of-the-3n-1-problem)；[Rukhin 给出 Steiner 定理的三个代数证明, arXiv:1805.10496](https://arxiv.org/pdf/1805.10496)。
- 【证】Hercher 的方法（从 arXiv PDF 原文核实）：定义 $X_0$ 为已验证上界，写作时 $X_0=704\cdot2^{60}$。在循环上取乘积 $\prod n=\prod C(n)$，再用 AM-GM 得到
  $$\delta=\frac{\log3}{\log2}<\frac{K+L}{K}<\delta+\frac{1}{K\cdot3\log2}\sum_{i=1}^m T(n_i)$$
  （Theorem 16）。其中 $T(n_i)$ 是从局部极小 $n_i$ 起一段奇步的倒数和。他对连续至多三个 $T(n_i)$ 的平均给出上界（Remark 7、Lemma 11、Cor. 13），并用“前驱合并”论证：若某段结构允许一个更小的数合并进循环，那个数必须大于 $X_0$。最后用连分数引理（Lemma 22）得到矛盾。PDF 正文中没有找到 Baker 或 linear forms 字样 — [arXiv:2201.00406](https://arxiv.org/pdf/2201.00406)。
- 【证】Eliahou（Discrete Math. 118 (1993) 45–56）：非平凡循环的周期必须形如 $p=301994a+17087915b+85137581c$（$b\ge1$，$ac=0$），由 $\ln3/\ln2$ 的连分数得到。Halbeisen–Hungerbühler（1997）改进了 Eliahou 判据 — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)；[MaRDI 条目](https://portal.mardi4nfdi.de/entity/Q685592)；[Halbeisen–Hungerbühler](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)。
- 【证】最新数值：Wikipedia 称截至 2025 年，循环长度的最好下界是 217976794617（非 shortcut 计为 355504839929）；验证上界为 $2^{71}\approx2.36\times10^{21}$，两者均引 Barina, J. Supercomputing 81(7) 810 (2025) — [Wikipedia](https://en.wikipedia.org/wiki/Collatz_conjecture)；[Barina 2025 PDF](https://link.springer.com/content/pdf/10.1007/s11227-025-07337-0.pdf)。注意：Hercher 原文写的是 $K>7.2\cdot10^{10}$（Hercher–Puchert），并在讨论 $K\ge1.375\cdot10^{11}$ 所需的验证范围 — [Hercher JIS](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)。几个数字的口径（$K$ 为奇数个数还是总长）需要对照原文。
- 【书】Wirsching, *The Dynamical System Generated by the 3n+1 Function*, LNM 1681（Springer 1998），重点是前驱集 — [Springer](https://link.springer.com/chapter/10.1007/BFb0095987)。

### Inferences
- 【推】用户的 $(A,I)$ 系统是一个**一维**分段仿射映射，分段由有限自动机状态和位 $v$ 决定。Ben-Amram 的二维不可判定结果并不直接覆盖它，但 Carelli 2026 表明连单变量情形的终止性都与开放的 Collatz 型猜想等价。因此“负段有界”不可能纯靠通用判定程序得到，必须用到整数循环本身的全局约束（$\sum g_t>0$、$Q>1$ 时无零点、$W+2/a<2$ 的两层条件）。
- 【推】Hercher 的结构对用户最有借鉴价值。乘积恒等式加 AM-GM 给出 $\sum 1/x$ 型的全局量，再对局部极小附近的“游程”做精细上界。用户 signed_lower.md 的 $V(A)$ 势函数加线性规划，本质上是 Hercher 的“连续若干 $T(n_i)$ 平均上界”的自动化版本。若要界定负段长度，可以在负段上做同样的事：对负段内 $\sum|g_t|$ 用势函数逐段下界，再与全局恒等式 $\sum g_t<T/2$ 比较。负段越长，$N$ 越大，最终与 $Z+2N>0.125T$ 一类不等式冲突的条件需要逐项推出。这仍是需要验证的方向。
- 【推】Tao 的结果是“几乎所有”型的，不能直接排除单条路径，对“所有负段”的上界没有直接帮助。

### Gaps
- Simons–de Weger 2005 是否使用 Baker 型线性形式下界（以及 LLL 约化），本次没有读到全文核实。常见说法认为他们用了，但这里列为未核实。Steiner 1977 是否用到 Baker 定理同样未核实。
- Kurtz–Simon 的完整论文（[作者 PDF](http://www.cs.uchicago.edu/~simon/RES/collatz.pdf)）未读，具体构造和对单变量情形的含义未核对。
- Lagarias 注释书目第 I、II 部分（[arXiv:math/0309224](https://arxiv.org/abs/math/0309224)、[arXiv:math/0608208](https://arxiv.org/pdf/math/0608208)）中有关负整数和 $3x+k$ 的条目没有逐条通读。

## Q3. 带整性约束的仿射随机游走中“同号/同漂移连续游程”的界，以及 2025–2026 新进展

### Takeaway
对于“仿射随机游走中某符号或漂移的最长连续游程”，现有文献只有启发式随机模型（Lagarias–Weiss、Kontorovich–Lagarias，用大偏差/Chernoff 界预测轨道统计），没有对确定性整数轨道的严格上界。2025–2026 年的 Lean 形式化都是局部结果或未审稿的自称证明，没有涉及负段问题。

### Cited Findings
- 【启】Lagarias–Weiss（Ann. Appl. Probab. 1992）：两个随机模型，一个模拟 $T\bmod 2^j$ 的随机游走，一个模拟 $T^{-1}\bmod 3^j$ 的分支随机游走，都预测 limsup 常数 $\gamma_0\approx41.677647$，与 $10^{11}$ 以内的数据吻合。Kontorovich–Lagarias 的综述（arXiv:0910.1944）讨论了重复随机游走模型中的大偏差理论，原因是长度为 $j$ 的输入有指数多个 — [arXiv:0910.1944](https://arxiv.org/abs/0910.1944)；[Lagarias–Weiss DOI](https://www.doi.org/10.1214/AOAP/1177005779)。arXiv:1510.01610 讨论了用 Chernoff 界得到的 $\gamma_{RW}$ — [arXiv:1510.01610](https://arxiv.org/pdf/1510.01610)。
- 【证】Lean 形式化现状。SamuelSchlesinger/collatz-conjecture 只形式化了 Steiner 定理的结构引理和单个奇步的情形（`no_one_cycle_b_eq_one`），没有完整的 Steiner 定理 — [文档页](https://samuelschlesinger.github.io/collatz-conjecture/docs/Collatz/Steiner.html)。Lean Zulip 上有带三个假设的条件性“无非平凡循环”形式化，审稿者要求假设与已发表结果逐字一致 — [Zulip 存档](https://leanprover-community.github.io/archive/stream/113488-general/topic/Conditional.20no-cycle.20proof.20for.20Collatz.20.E2.80.94.20feedback.20welcome.html)。
- 【注意】2026 年 7 月下旬，一个 AI 辅助的 Lean 仓库声称否证 Collatz，实际利用了 Lean 4 内核在带幻影参数的嵌套归纳类型上的可靠性漏洞。2026-07-28 发布的 Lean 4.32.2 修复了此漏洞 — [Gigazine 报道](https://gigazine.net/gsc_news/en/20260803-collatz-lean-kernel-bug)。Zenodo 上 2026 年 2–3 月的“完整证明”带公理，未审稿 — [Zenodo 18928636](https://zenodo.org/records/18928636)。
- 【启/未审】arXiv:2112.12962（Sha，v16，2026-01）声称不存在非平凡循环，是单作者、反复修改的预印本，不应采信 — [arXiv:2112.12962](https://arxiv.org/abs/2112.12962)。

### Inferences
- 【推】随机模型给出的直觉是：在 $(A,I)$ 系统中，每步对数增量 $\log(3/(2d))$ 的平均符号决定负段的“典型”长度，大偏差给出长度 $n$ 的负段的指数稀有性。但这只是启发式，对单个整数循环不构成证明。严格的替代是 Q1 中的 2-adic 剩余类计数：在 $|I|\le M$ 时，负段长度 $n\gtrsim\log_2 M$ 必然迫使轨道落在一条确定的周期字上。
- 【推】对 CollatzLean 项目：若要形式化负段界，最可行的路线是 (i) 在 Lean 中证明拼接公式和“字决定 $I\bmod 2^n$”的引理（初等，适合 Mathlib 的 `ZMod`/`padicValNat`）；(ii) 用有限枚举（`decide`）列出 $(A,I)$ 图中 $|I|$ 有界的所有负循环；(iii) 用项目已有的全局不等式排除它们。Lean 4.32.2 的内核漏洞事件提示 CI 要固定到已修复的版本。

### Gaps
- 检索未找到对“整数约束仿射随机游走中同号游程长度”的严格定理。可能相关的方向（Diophantine 随机游走、$S$-单位方程对游程的限制）本次没有深入检索。
- 记忆中提到“late-2026 abc/Vojta 有 Lean 证明”以及 Knight 2026 的 MechanicalWord.lean。本次检索没有重新核实，也没有找到它们与负段问题的直接联系。
