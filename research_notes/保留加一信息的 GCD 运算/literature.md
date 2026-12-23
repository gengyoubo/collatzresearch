# 保留"+1"及其符号信息的 GCD 运算：文献调研

记号：奇数步 K（或 k、n），总步数 S（或 l、n），D = 2^S − 3^K，c = φ(s) 为循环分子（正单项式之和，恒 > 0）。3x+d 循环点 a = d·c/D（Kaneda 式 (3.1)）。

## 问题一：已证的 Collatz 循环结果在哪里真正用到 q = +1 及其符号

### Takeaway
文献中 "+1 的符号" 只以两种方式进入：(i) 阿基米德不等式——循环点 a = d·c/D 与 c > 0 推出 sign(a) = sign(d)·sign(D)，以及最小元不等式给出 "所有后缀比值 3^i/2^{…} < 1"，从而 2^S > 3^K、且 S/K ≤ log₂(3 + 1/min)（Eliahou 判据，只用 log₂3 的单侧逼近）；(ii) 计算验证下界 min > X₀（只对 3x+1 正整数成立）。gcd/整除条件本身（D | c）对 d 与 −d 完全相同。

### Cited Findings
- 3x+d 的一般公式：Kaneda 写出 a = d·A_k(n₁,…,n_{k−1})/(2^{n₁+…+n_k} − 3^k)（式 2.2/3.1），并证明反方向：若整数 a 满足此式，则 a 在某个奇长度整除 k 的 3x+d 循环里。这就是 Böhm–Sontacchi 型 "整除 ⇔ 循环"，与项目中 D | c 完全对应。— [Kaneda, Two remarks on the Collatz cycle conjecture (arXiv:1010.6206)](https://arxiv.org/abs/1010.6206)
- 符号不混合：Kaneda 指出若 d > 0 且 a > 0 则所有迭代为正，d < 0 且 a < 0 则全负，"positive integers and negative integers cannot be mixed in a cycle"；并且 (f_d^n(a)) 与 (f_{−d}^n(−a)) "等价"，因此只需考虑正循环、允许 d 取负值。— [Kaneda (arXiv:1010.6206)](https://arxiv.org/pdf/1010.6206)
- 有理循环同样 "要么全正要么全负"（Halbeisen–Hungerbühler 引理 1："Cycles are either positive or negative"）。— [Halbeisen & Hungerbühler, Optimal bounds for the length of rational Collatz cycles, Acta Arith. 78 (1997)](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- d 的符号如何进入最小元不等式（Kaneda 定理 2.1 证明）：
  - d > 0 情形：用逆映射 a_{i−1} = (2^{n_i}a_i − d)/3，a 为最小元，得 3^i/2^{n_{k−i+1}+…+n_k} < 1 对所有 i 成立（式 2.3），特别 3^k + 1 ≤ 2^{n₁+…+n_k}，即 D > 0。
  - d < 0 情形：由正向公式得 2^{n₁+…+n_i}/3^i < 1 对所有 i 成立（式 2.8），特别 3^k ≥ 2^{n₁+…+n_k} + 1，即 D < 0。
  - 两种情形都用 Baker 型下界 1 − 3^k/2^n > k^{−C}（或 1 − 2^n/3^k > k^{−C}）得到 a_min < |d|·k^C（Belaga）。即：+d 的符号决定的是 "前缀比值对哪一侧单调有界"——d>0 约束后缀（逆向），d<0 约束前缀（正向）。— [Kaneda (arXiv:1010.6206)](https://arxiv.org/pdf/1010.6206)
- Kaneda 把（正整数）Collatz 循环猜想改写为纯算术命题：若 2^n − 3^k > 0 且 (2^n − 3^k) | A_k(n₁,…,n_{k−1})，则要么 n₁+…+n_{k−1} ≥ n，要么 n = 2k 且全部 n_i = 2。注意前提里显式出现 "2^n − 3^k > 0"——这正是 d = +1、a > 0 的符号信息。— [Kaneda (arXiv:1010.6206)](https://arxiv.org/pdf/1010.6206)
- 3x+d 中 d ≡ 3 (mod 6) 可约化到 d' ≡ ±1 (mod 6)，因为 3 与 2^n − 3^k 互素（Kaneda 注 2.2(2)）。这是 "gcd 看不见缩放" 的另一形式。— [Kaneda (arXiv:1010.6206)](https://arxiv.org/pdf/1010.6206)
- Eliahou 判据：若 k(m) 是使 k/n(k) ≤ log₂(3 + 1/m) 的最小整数，则每个正整数 Collatz 循环 C 满足 |C| ≥ k(min C)；取 m = 2^40 得 17 087 915。这里 "3 + 1/m" 的 "+" 正是 +1 的符号：它来自 Π(1 + 1/(3x_i)) = 2^S/3^K ≤ (1 + 1/(3m))^K。— [Halbeisen & Hungerbühler 1997, Theorem 2 (Eliahou)](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)；[Eliahou 1993, Discrete Math. 118 (MaRDI 条目)](https://portal.mardi4nfdi.de/entity/Q685592)
- Eliahou 1993 的结论：若非平凡循环的最小元 > 2^40，则循环长度可写为 301994a + 17087915b + 85137581c（a,b,c ≥ 0，b ≥ 1，ac = 0）；证明依赖 log₂3 的 **单侧** 丢番图逼近（连分数）。— [MaRDI: Q685592](https://portal.mardi4nfdi.de/entity/Q685592)
- 单侧逼近的直接证据：Halbeisen–Hungerbühler 在排除长度区间时写道，第 17 个收敛子 "不危险" 的原因 "simply that 2^{p17} − 3^{q17} is negative"——即对正循环，只有使 2^S − 3^K > 0 一侧的收敛子有用；对 3x−1（正循环要求 D < 0）恰好是另一侧收敛子起作用。— [Halbeisen & Hungerbühler 1997, §4.4](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- Halbeisen–Hungerbühler 的最优判据（定理 4）只对 "positive Collatz cycle in Q_(2)" 陈述，也用 Crandall 定理（收敛子 p_k/q_k，n > min(q_k, 2m·q_k + q_{k+1})）；Lagarias 用 x₀ ≤ 2^40 的验证得到长度 ≥ 301 994。— [同上 §4.1](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- Steiner 1977（1-循环不存在）与 Simons 2005（2-循环）用连分数给出 log₂3 足够精确的单侧逼近；Simons 的 2-循环方法据称适用于 3x ± q（gcd(6,q)=1）。— [MaRDI Q685592 摘要及 Rukhin arXiv:1805.10496 的转述](https://arxiv.org/pdf/1805.10496)；[Simons, Math. Comp. 74 (2005)](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)（页面 403，未能直接读取，表述来自检索摘要）
- Simons–de Weger（Acta Arith. 117 (2005)）：m ≤ 68 无 m-循环（后续版本到 76），用 Rhin 超越性结果 + 大规模计算；Hercher 推进到 m ≤ 91，所用的验证范围为全部 ≤ 3·2^69 的整数进入平凡循环。— [Hercher, arXiv:2201.00406](https://arxiv.org/abs/2201.00406)；[JIS 版本](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
- 3x−1 在正整数上等价于 3x+1 在负整数上；已知循环含 1、5、17（长度 2、5、18），≤ 10^8 全部到达 1、5 或 17。— [OEIS A037084](https://oeis.org/A037084)；[OEIS wiki: 3x−1 problem](https://oeis.org/wiki/3x-1_problem)
- 广义循环猜想：Z 上 3x+1 只有 (1)、(−1)、(−5,−7)、(−17,−25,−37,−55,−41,−61,−91)（奇数记法）。— [Kaneda (arXiv:1010.6206)](https://arxiv.org/pdf/1010.6206)
- Belaga–Mignotte 1998 把 3x+1 嵌入 S_d(n) = odd(3n+d)，注意 S_d(d) = d（d 总是 3x+d 的不动点，相当于 3x+1 的 1）；他们给出 1 < d < 20000 的原始循环表并猜测完整。— [Belaga & Mignotte, Exp. Math. 7 (1998)](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)；[EuDML](https://eudml.org/doc/232941)
- 3x+d 循环猜想（每个 d 只有有限个循环）仍未证明，Kaneda 指出文献中至少对 d ≥ −1 有此猜想。— [Kaneda](https://arxiv.org/pdf/1010.6206)
- Lagarias 1990 研究有理循环（分母 k 的 D_k 上的吸引子）；Brent 据此观察 "scaling and covariance" 现象。— [Brent, 3x+1 dynamics on rationals with fixed denominator (arXiv:math/0204170)](https://arxiv.org/abs/math/0204170)

### Inferences
- **关键观察（由上面公式直接推出）**：c > 0 恒成立，故 a = d·c/D 的符号 = sign(d)·sign(D)。整除条件 |D| | c 与 sign(d)、sign(D) 无关——这就是 gcd 丢掉的全部 "符号信息"。因此：
  - 3x+1 正循环 ⇔ D > 0 且 D | c；
  - 3x+1 负循环（= 3x−1 正循环，如 {5,7}, {17,…}）⇔ D < 0 且 |D| | c。
  所以项目里一旦固定 D > 0，"+1 的符号" 在整除层面已经**用尽**：在 D > 0 的串上，3x−1 不可能有正循环；3x−1 的 {5,7}、{17,…} 全部落在 D < 0 一侧。gcd 判据真正看不见的是 **缩放**（d → d·t，Belaga–Mignotte：3x+D 对每个串都有整数循环 c 本身）与 **q = D/G 是否为 1**，而不是 +/− 号本身。
- 剩下仍未被 gcd 用到、但由 +1 符号决定的信息是 **阿基米德/序信息**：Kaneda 式 (2.3) "对最小元起点，所有后缀比值 3^i/2^{…} < 1"（即最小元旋转是一个 "ballot/Christoffel 下界" 型串）以及 Eliahou 型 S/K ≤ log₂(3 + 1/min)。这两条都是实位（archimedean place）上的条件，非阿基米德的 gcd 不可能看见。若要 "在做 gcd 的同时保留 +1"，可行的形式是把 gcd 条件与这类实不等式**配对**（如 G(w) 与最小元 c_min/D 一起追踪），而不是希望 gcd 本身区分符号。
- 3x−1 情形的对偶：d < 0 时约束换成前缀比值 2^{…}/3^i < 1、以及 2^S < 3^K，所以 log₂3 的 "另一侧" 收敛子起作用（与 Halbeisen–Hungerbühler 对 p17 的评论一致）。

### Gaps
- 未读到 Steiner 1977 原文（Manitoba 会议录），无法逐行确认其不等式链；只有二手转述。
- Simons 2005 的 "方法适用于 3x ± q" 来自检索摘要，AMS 页面 403，未核实原文措辞。
- Lagarias 1990 "The set of rational cycles for the 3x+1 problem"（Acta Arith. 56）原文未取到；Wirsching 关于 3x−1 的具体结果、Ellison 的论述均未找到可引用来源。

## 问题二：保留符号/次序信息的算术工具（与 gcd 对照）

### Takeaway
最直接的 "带符号的 gcd" 是 Dedekind 和：它由 Euclid 算法/连分数逐步计算（Barkan–Hickerson–Knuth 公式、Rademacher 互反律），且对 h → −h 变号；但**未发现任何把 Dedekind 和或 Jacobi 符号用于 Collatz 循环的文献**。Collatz 文献中实际起作用的 "保号" 工具只有连分数的单侧逼近和 Baker 型对数线性型下界。

### Cited Findings
- Hall–Huxley 给出 Barkan 的 Dedekind 和计算式：D(p/q) 用 p/q 连分数（由 Euclid 算法得到）的部分商与长度表示，并说明 Barkan、Hickerson 的计算式隐含在 Knuth 中；他们用 D(p/q) 的三项递推直接证明互反律。— [Hall & Huxley, Dedekind sums and continued fractions, Acta Arith. (1993)](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hallhuxl.pdf)
- 互反律使 Dedekind 和可通过 Euclid 算法快速计算；Dedekind 和与 Euler 类（SL₂(Z) 的上同调）相关。— [Burrin, Reciprocity of Dedekind sums and the Euler class (arXiv:1609.03588)](https://arxiv.org/abs/1609.03588)
- Euclid 算法步数的奇偶偏差与 Ito 关于 Dedekind 和的猜想相关（Dedekind 和的符号控制偏差）。— [Bias in the number of steps in the Euclidean algorithm and a conjecture of Ito on Dedekind sums (arXiv:2206.03214)](https://arxiv.org/abs/2206.03214)
- Dedekind 和的组合几何视角（格点计数）。— [Beck et al., Dedekind sums: a combinatorial-geometric viewpoint (arXiv:math/0112076)](https://arxiv.org/abs/math/0112076)
- 检索 "Dedekind sums Collatz" 未得到任何相关论文。— [检索结果中的 Collatz 与 Dedekind 文献互不相交，例如 arXiv:1304.4716](https://ar5iv.labs.arxiv.org/html/1304.4716)
- 检索 "Collatz Jacobi symbol / quadratic residue 2^k − 3^m" 未得到使用二次剩余的循环文献；相关结果是 Mihăilescu（Catalan）定理用于排除 3^x + 1 = 2^y 型表示。— [arXiv:1208.2556](https://arxiv.org/abs/1208.2556)
- Rozier 指出 abc 与 Collatz 都依赖整数的某种表示（素因子分解 vs 奇偶序列）；Rozier–Terracol 研究 "paradoxical" 序列：系数 3^q/2^p < 1 而迭代仍回到不小于起点——这正是 +1 的加性贡献压过乘性收缩的情形，他们认为大概率只有有限个。— [Rozier, arXiv:2306.15284](https://arxiv.org/abs/2306.15284)；[Rozier & Terracol, arXiv:2502.00948](https://arxiv.org/abs/2502.00948)

### Inferences
- Dedekind 和 s(h,k) 是 gcd(h,k) 的 Euclid 过程的 "带符号累加器"：同一 Euclid 链给出 gcd（丢符号）与 s(h,k)（奇函数，s(−h,k) = −s(h,k)，这是锯齿函数为奇函数的标准事实，非从上述来源逐字核实）。若把 "D | c" 看作 Euclid(c, D) 的终点，则 s(c mod D, D) 或 s(3, D)、s(2, D) 之类是自然的 "保号伴随量"。但：由于问题一的观察，在 D > 0 已固定的情况下，符号本身已被用尽，Dedekind 和能提供的新信息只能是 c mod D 的**分布/位置**信息（它相当于 Σ((ic/D))((i/D)) 的相关），而不是 ± 号。这是启发式，无文献支持。
- Jacobi/Kronecker 符号对 −1 的敏感性（(−1/n) = (−1)^{(n−1)/2}）作用于模 n 的符号，而 +1 vs −1 在 3x+q 中是**实位**的符号；用 Hasse 原理的语言：整除 D | c 是所有有限位的条件，+1 的符号是实位条件（c > 0 ⇒ sign 匹配）。因此 "在 gcd 中保留 +1 符号" 在原理上要求把实位信息（不等式、序、单侧逼近）与有限位信息耦合，例如 "有理循环点 c/D 的最小旋转 ≥ X₀" 或 Kaneda 后缀比值条件。这是推论，非文献结论。
- 连分数 "单侧" 收敛子（只取 2^S − 3^K > 0 的一侧）是现有文献中唯一同时出现在 gcd 风格算术（Euclid 算法）与 +1 符号之间的工具；最近整数连分数/半正规连分数可作为带符号余数的 Euclid 过程，但未找到其在 Collatz 中的应用。

### Gaps
- 未找到 Dedekind 和、Rademacher 互反律、Jacobi 符号、最近整数连分数在 Collatz 循环问题上的任何应用（多次检索为空）。
- 未找到 "有序环/正锥上的 gcd" 应用于此类问题的文献。

## 问题三：近期（2019–2026）关于 3x+1 与 3x−1 区别 / "+1 为何重要" 的工作

### Takeaway
未找到专门比较 3x+1 与 3x−1、或解释 "+1 的必要性" 的 2024–2026 论文。Tao 2019 的定理只陈述于正整数上的 3x+1；未能确认其是否用到 +1 的符号。

### Cited Findings
- Tao：对任意 f(N) → ∞，在对数密度意义下几乎所有 N 有 Col_min(N) < f(N)；他说明完整猜想 "out of reach of the methods of this paper"。— [Tao, arXiv:1909.03562](https://arxiv.org/abs/1909.03562)
- 广义映射的推广：存在 "Generalized Collatz maps with almost bounded orbits" 把 Tao 方法推广到一类广义映射。— [arXiv:2111.06170](https://arxiv.org/abs/2111.06170)
- Tremblay 的广义 3x+1 映射工作把正整数与负整数循环分别对应不同参数 λ。— [arXiv:1909.00213](https://arxiv.org/abs/1909.00213)；[arXiv:1907.13302](https://arxiv.org/abs/1907.13302)
- Cox–Ghosh–Sultanow 把 Halbeisen–Hungerbühler 的最优界推广到 3n+c 循环。— [arXiv:2101.04067](https://arxiv.org/abs/2101.04067)
- Kaneda 定理 2.1 对 d > 0 与 d < 0 给出完全对称的界 a_min < |d|k·3^k 与 a_min < |d|k^C——也就是说，有限性/上界类结果对符号是对称的，符号只决定用哪一侧的不等式。— [Kaneda](https://arxiv.org/pdf/1010.6206)

### Inferences
- 已证结果中，真正 "3x+1 专有" 的只有计算验证（3x−1 有 {5,7}、{17,…}，验证下界不可能对它成立）。其它所有工具（Baker 下界、Belaga 界、单侧连分数）对 ±d 对称，只换方向。所以证明中若要用到 "+1" 而非 "−1"，最终必须借助某个对 3x−1 失效的事实；项目记忆中已有的 "负循环检验"（任何新判据先对 −5/−17 循环检验）与此一致。
- Tao 的随机模型中 +1 只影响偏移量 3^{-n}·(…)，主项是 Syracuse 随机变量的 3-adic 分布；推测同样论证对 3x−1 成立，但未核实。

### Gaps
- 未能读到 Tao 论文全文，无法确认是否有关于负整数/3x−1 的注记。
- 未找到 2024–2026 年 "why +1 matters" 的专门文献；Conway 广义 Collatz 不可判定性与符号无关，未深入。
