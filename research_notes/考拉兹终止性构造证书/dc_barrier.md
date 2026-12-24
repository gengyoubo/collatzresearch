# D | c 障碍：文献中的元结果、成功方法里不可约化的成分、以及"D|c-free"证书的判据

记号：$T(x)=x/2$（$x$ 偶），$T(x)=(3x+1)/2$（$x$ 奇）。长 $L$、含 $a$ 个奇步的奇偶字 $w$ 给出 $D=2^L-3^a$，$c(w)=\sum_{i<a}3^{a-1-i}2^{k_i}$，2-adic 唯一周期点 $x_w=c/D\in\mathbb Q\cap\mathbb Z_2$。$T_d$ 表示 $3x+d$ 的同型映射。$q_w=D/\gcd(c,D)$。
标注：**【文献】** 有出处；**【证】** 本文给出完整短论证；**【推断】** 本文提出、未严格写细或未验证的主张。

总判断（先行）：
1. 已发表的"障碍"只有两类：(i) 可计算性障碍（Conway 1972、Kurtz–Simon 2007：广义 Collatz 映射的整体问题不可判定 / $\Pi^0_2$ 完全），它只排除**对一切广义映射一致有效**的方法；(ii) Lagarias、Tao 的启发性说明（伪随机性、需要超越数论或新的 2 与 3 幂分离）。没有找到 natural-proofs 或 relativization 式的**形式化**屏障定理【文献 + Gaps】。
2. 本文把用户的"相对化检验"写成一条精确的共轭引理：$(\mathbb Z,\le,T_d)\cong(\tfrac1d\mathbb Z,\le,T_1)$。由此得出：任何证书都必须用到"整数格 $\mathbb Z$ 的尺度与常数项 $+1$ 的比较"。$D\mid c$ 恰好是"$x_w\in\mathbb Z$"这一**成员关系**；所有已知成功的循环排除结果，都只通过成员关系的**阿基米德推论**（"地板"：$x\ge1$、$x\ge 2^{k}-1$、$x\ge X_0$）使用整数性，再配上 Diophantus 上界（连分数 / Baker / Rhin）【证 + 推断】。
3. 由此得到一个"地板 + Baker"模板，可以通过全部测试（$3x+5,3x+13$、负整数、$3x-1$、有理环）。它在高熵字（游程数 $m\asymp a$）上失效，因为那里没有随 $a$ 增长的地板。逐点排序函数 $\Phi(x\bmod2^k,\log x)$ 被用户的定理 C 限制为 $\varepsilon\lesssim\Lambda k2^k/X$，与 $\log(1+\tfrac1{3x})$ 同阶。所以它最多重新表述"和恒等式"，不能独立给出终止性【证（用户定理 C）+ 推断】。

---

## 问题 1：已发表或论证充分的 Collatz 障碍结果有哪些？各自精确排除了什么？

### Takeaway
严格的障碍定理只针对**广义** Collatz 映射：Conway 证明某个广义映射的迭代问题不可解，Kurtz–Simon 证明广义 Collatz 问题不可判定（据二手资料为 $\Pi^0_2$ 完全）。这两个结果排除的是"对所有分段仿射映射一致有效的判定或证明方法"，不涉及 $3x+1$ 本身。关于 $3x+1$ 本身，只有启发性的难度说明：Lagarias 的"伪随机性 + 超长循环两道根本困难"，Tao 的"证明需要超越数论或新的 2、3 幂分离方法，并且必须用到 $3x+1$ 的特殊性（$5x+1$ 的轨道似乎发散）"。

### Cited Findings
- Conway 构造了一个广义 $3x+1$ 函数，其迭代可以模拟通用计算机；问题"从 $n$ 出发是否某次迭代为 2 的幂"不可解。$3x+1$ 猜想本身可以改写成"某次迭代是 2 的幂" — [Lagarias, The 3x+1 Problem: An Overview, §5(4), arXiv:2111.02635](https://arxiv.org/abs/2111.02635)
- Lagarias 指出，Conway 框架中的停机函数是**部分定义**的，与 $3x+1$ 不同；不可判定性被编码在"非常稀薄的整数集"里 — [Lagarias, Overview §7](https://arxiv.org/abs/2111.02635)
- Lagarias 给出三条理由，怀疑 $3x+1$ 不够复杂、无法通用：(1) 太简单；(2) 若猜想成立，"到达 1 前的最大值" $F(n)$ 是递归函数，而编码通用机需要比任何给定递归函数增长更快的函数；(3) 关于 $1/2^n$ 等差数列测度（Terras、Everett）的完全混合性 — [Lagarias, Overview §7](https://arxiv.org/abs/2111.02635)
- Lagarias：即使不是通用的，猜想也可能在某个公理系统中不可证（每个 $F(n)$ 可证而 $\forall n\,F(n)$ 不可证）。他明确列出两道"根本困难"：一是证明迭代确实具有显式的伪随机性，二是排除巨大的非平凡循环；后者"用已知数论方法似乎无法处理"，但对特定奇偶模式的循环可以得到部分结果 — [Lagarias, Overview §7](https://arxiv.org/abs/2111.02635)
- de Mol：$3x+1$ 可以编码为标签系统 $T(3,2)$（规则 $0\mapsto12,\ 1\mapsto0,\ 2\mapsto000$）的可达性问题 — [Lagarias, Overview §7](https://arxiv.org/abs/2111.02635)
- Kurtz–Simon (TAMC 2007) 在 Conway 工作的基础上证明，广义 Collatz 问题的一个自然推广在递归意义下不可判定 — [researchr: KurtzS07](https://researchr.org/publication/KurtzS07)；该证明不能用于原始 Collatz 问题 — [MathWorld: Collatz Problem](https://mathworld.wolfram.com/CollatzProblem.html)；它被描述为 $\Pi^0_2$ 完全（二手，未读原文） — [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Problem)
- Tao：弱 Collatz 猜想（无非平凡循环）等价于方程 $(2^{a_{k+1}}-3^k)n=\sum3^{k-j}2^{a_j}$ 在 $n>1$ 时无解；Baker 定理给出 $2^a-3^k\gg2^a/a^C$，所以超越数论是主要工具；证明要么用超越数论，要么发展 2 与 3 幂"指数分离"的新方法；把 $3n+1$ 换成 $5n+1$ 后轨道似乎发散，说明证明必须用到问题的特殊结构 — [Tao, The Collatz conjecture, Littlewood–Offord theory, and powers of 2 and 3 (2011)](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- Tao 2011 的博文称，随机游走（漂移 $\tfrac12\log\tfrac34<0$）只是**典型** $n$ 的启发；2-adic 遍历理论能给出类似结果，但"关于整数本身说得很少"；$x\mapsto10x$ 型动力系统说明，典型行为可以完全理解，而具体轨道仍然够不着 — [Tao 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- 2-adic 延拓以 2-adic 测度为不变测度，并且是遍历的 — [Lagarias, Overview §5(3)](https://arxiv.org/abs/2111.02635)
- Tao 2019 证明了"几乎所有轨道达到几乎有界的值"，但这不是完整证明 — [Quanta, 2019-12-11](https://www.quantamagazine.org/mathematician-terence-tao-and-the-collatz-conjecture-20191211/)
- $5x+1$ 有非平凡循环，例如 $\{13,33,83,208,104,52,26\}$；Terras 的论证把 3 换成 5 后几乎原样成立 — [John D. Cook blog](https://www.johndcook.com/blog/2019/09/16/collatz-conjecture-skepticism/)；[EMS 文章 "T. Tao and the Syracuse conjecture"](https://ems.press/content/serial-article-files/24003)

### Inferences
- **【证】逻辑复杂度。** "存在非平凡正整数循环"是 $\Sigma^0_1$ 命题（有限见证），所以"无非平凡循环"是 $\Pi^0_1$ 命题。它若为假，就能被有限计算推翻；若在 PA 中独立，则在 $\mathbb N$ 中为真。"无发散轨道"是 $\Pi^0_2$ 命题。所以 Kurtz–Simon 的 $\Pi^0_2$ 完全性在算术层级上与"无发散"部分相当，而"无循环"部分低一层。**任何循环排除证书都只是一个 $\Pi^0_1$ 命题的证明**，不受 Kurtz–Simon 层级论证的直接约束。
- **【推断】不可判定性真正排除的东西。** 对任意证明系统 $P$，若"$P$ 证明 $f$ 全域收敛"的方法对一切广义 Collatz 映射 $f$ 一致适用并且完备，就与 Kurtz–Simon 矛盾。所以证书**必须利用 $(3,1)$ 的特定数值**：显式计算的 $X_0$、Baker / Rhin 对 $\log2,\log3$ 的常数、$\log_23$ 的连分数。这正是用户的二分法中"必须用到 $a=3$"的计算论版本。
- **【推断】"几乎所有"类结果与循环相容。** 有小循环的 $3x+d$ 同样可以满足"几乎所有轨道几乎有界"（循环本身就是有界轨道），所以 Tao 型结果在结构上不可能排除循环。它们自动通过所有测试，但对 $D\mid c$ 没有信息增益。

### Gaps
- 没有找到针对 Collatz 的 natural-proofs、relativization 或 algebrization 式的**形式化**屏障定理。用户仓库中的 `G2-relativize.md` 是目前看到的最接近的形式化表述。
- 没有读到 Kurtz–Simon 原文，$\Pi^0_2$ 完全性的精确陈述（是对"全域收敛到 1"还是对"所有轨道有限"）未核实。
- 广义映射的"存在循环"问题是否不可判定，没有找到明确文献。

---

## 问题 2：Steiner、Simons–de Weger、Hercher 等的循环排除中，$D\mid c$ 与尺寸 / Baker 输入各起什么逻辑作用？能否改写成终止型证书？

### Takeaway
这些证明**从不使用"$D$ 整除 $c$"这一算术事实**。整数性只以两种阿基米德"地板"进入：(a) 计算验证给出 $x_{\min}>X_0$；(b) "$k$ 个连续奇步 ⇒ $x\equiv-1\pmod{2^k}$"再加正性，得到 $x\ge2^k-1$。然后与上界对撞：上界来自循环恒等式 $L\log2-a\log3=\sum\log(1+\tfrac1{3x_i})$，以及连分数 / 最小分母引理，或 Baker / Rhin 线性型下界。所以它们是"地板 + Diophantus"证明，属于用户二分法之外的第三类，代价是只对游程数 $m$ 有界的字有效。它们可以改写成**字空间上的覆盖证书**，但不能改写成 $\mathbb Z$ 上一致连续类的逐点排序函数（用户定理 C）。

### Cited Findings
- **Hercher (JIS 26 (2023) Art. 23.3.5)：** 不存在 $m\le91$ 的 $m$-循环（$m$ 为局部极小数）。Simons–de Weger 证明了 $m\ge76$，用新的验证上界可得 $m\ge83$，本文得到 $m\ge92$。只需验证 $\le1536\cdot2^{60}=3\cdot2^{69}$ 的整数都进入平凡环 — [JIS 页面](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)；[arXiv:2201.00406](https://arxiv.org/abs/2201.00406v3)。JIS 页面列有一份 2026-06-14 的勘误，内容未读到。
- Hercher 证明的逻辑结构（读的是 ar5iv 全文，经工具摘要） — [ar5iv 2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)：
  - 循环乘积恒等式 $2^{K+L}=\prod_{\text{odd}}(3+1/n)$。由 AM-GM 得 $\delta<(K+L)/K<\delta+\mu/(3\log2)$，其中 $\delta=\log_23$，$\mu$ 是 $1/n$ 在奇项上的平均（定理 16）。
  - $X_0$ 只作为每个循环元的下界进入：$T(n_i)<3/n_i<3/X_0$（注 7）。
  - 引理 8：若 $n,C(n),\dots,C^{k-1}(n)$ 全为奇数，则 $n\equiv-1\pmod{2^k}$，**从而 $n\ge2^k-1$**。
  - 引理 20：相邻极小之间 $n_{i+1}<n_i^\delta$。
  - 引理 22（最小分母引理，基于连分数）：$(K+L)/K$ 落在宽度约 $\sum T/K$ 的区间内，所以 $K$ 至少是该区间中有理数的最小分母。这是"整数性"在本文中的另一个使用点：$K,L$ 是整数。
  - 起点 $K>7\cdot10^{11}$，上界 $K<1.4784\,m\,\delta^m$，两者都取自 Simons–de Weger。迭代地抬高 $K$ 的下界直到 $>7.94\cdot10^{21}$，与上界 $<2.2\cdot10^{20}$ 矛盾（定理 23）。
  - 摘要明确说：本文**不用** Baker/Rhin；整数性通过同余和最小分母引理进入，**不是**通过 $D\mid c$。
- **Simons–de Weger (Acta Arith. 117 (2005) 51–70)：** 对每个固定 $m$ 只有有限个 $m$-循环；$1\le m\le68$ 无非平凡循环；方法用到 G. Rhin 的超越性结果和大量计算；2010 更新版借新的 $X_0$ 得到 $m\ge76$（二手：Lagarias 注释书目） — [Lagarias, Annotated Bibliography II, arXiv:math/0608208](https://arxiv.org/pdf/math/0608208)
- **Steiner (1977)：** 唯一的"circuit"（1-循环）是平凡环。方法是先证明任何解都给出某个对数的连分数渐近分数，再验证该逼近违反 Baker 的线性型有效估计，剩余情形逐一检查渐近分数 — [Lagarias 1985, Theorem J 页](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/theorem-J.html)
- Simons (Math. Comp. 74 (2005))：把 Steiner 的 1-循环证明推广到 2-循环，用 Laurent–Mignotte–Nesterenko 界替代 Baker 界 — [AMS Math. Comp. 页面](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)
- Eliahou：任何非平凡循环的奇数个数至少 6,586,818,670；周期长度下限为 10,439,860,591（随验证上界更新） — [Lagarias, Overview §6, (W2)](https://arxiv.org/abs/2111.02635)。Lagarias 说这些排除"基于涉及 Diophantus 逼近的数论方法" — 同上
- 用户仓库的文献调研（作为数据）：所有已知结构类下界都是同一机制，即逐点同余 $x_i\equiv-1\pmod{2^{k_i}}$ 加上链式增长 $x_{i+1}<x_i^\delta$，得到 $x_{\min}\gtrsim2^{K(\delta-1)/(\delta^m-1)}$，只在 $m\lesssim\log_\delta K$ 时非平凡 — `research_notes/高熵串的最小元下界/literature.md`

### Inferences
- **【证】1-循环证明的重构，显示 $D\mid c$ 完全不出现。** 设奇极小元 $n$ 之后先走 $a$ 个奇步，再走 $b$ 个偶步回到 $n$。
  1. 地板：$T^j(n)=(3/2)^j(n+1)-1$ 对 $j<a$ 为奇数，推出 $2^a\mid n+1$，再由 $n>0$ 得 $n\ge2^a-1$。这里用到格 $\mathbb Z$（"正整数 $\equiv-1$ 模 $2^a$ 至少是 $2^a-1$"）和序，**没有用到 $D\mid c$**。
  2. 闭合：$n(2^{a+b}-3^a)=3^a-2^a$，所以 $n<3^a/D$。
  3. 上界：由 Baker / Rhin 型界 $\Lambda=(a+b)\log2-a\log3\ge(a+b)^{-C}$ 得 $D=3^a(e^\Lambda-1)\ge3^a(a+b)^{-C}$，所以 $n<(a+b)^C$。
  4. 矛盾：$2^a-1<(1.6a)^C$，所以 $a$ 有界，剩下的有限情形逐一检查。

  对 $3x+d$（正 $d$）：地板变成 $n\ge2^a-d$（若 $d<2^a$），上界变成 $n<d(a+b)^C$。对固定的 $d$，仍然只得到"有限多个 1-循环"，真循环（如 $3x+5$ 的 $\{1,8,4,2\}$）由最后的有限检查保留。取 $d=D_u$ 时地板消失。所以这个证明**自动**通过 $+1/+d$ 测试，区别只在地板中的 $d$ 和基础计算。对有理环 $x_w=c/D$（$D\nmid c$），第 1 步不成立（$\mathbb Z_2$ 中的同余不给出实数下界），所以证明不会多排除任何有理环。
- **【推断】一般原则（"成员关系 vs 地板"）。** $D\mid c\iff x_w\in\mathbb Z$ 是**成员关系**。已知的成功证明只使用它的单调阿基米德推论，例如 $x\in\mathbb Z_{>0},\ x\equiv r\pmod{2^k}\ (0<r<2^k)\Rightarrow x\ge r$，以及 $x\in\mathbb Z_{>0}\setminus[1,X_0]\Rightarrow x>X_0$（由计算）。完全使用地板就等价于成员关系：若 $x_w>0$ 不是整数，最小正剩余 $r_k(x_w)$ 无界，所以"对一切 $k$ 有 $r_k\le x_w$"$\iff x_w\in\mathbb Z_{>0}$。**只截断到 $k\approx\log_2 x$ 量级并配合上界**，才是这些证明获得信息的方式。
- **【推断】改写为终止型证书。** 这些证明可以改写成**字空间覆盖证书**：给出有限个字族 $\mathcal W_j$（按 $m$、游程长度分类），每族配一条地板引理（下界 $\ell_j(w)$）和一条 Diophantus 上界（$u_j(w)$），并证明 $\ell_j>u_j$。这是对"循环候选"的良基归纳（例如对 $m$），**不是**整数上的逐点排序函数。用户的定理 C（`剩余类依赖的尺寸函数/report.md`，Lean `G3.C_holds`）给出形式障碍：若 $\Phi(x)=G_{x\bmod2^k}(\log x)$ 一致连续且 $\Delta\Phi\ge0$ 最终成立，则 $\Delta\Phi\to0$；定量地，严格量至多 $\varepsilon\lesssim\Lambda k2^k/X$，与 $\log(1+\tfrac1{3x})$ 同阶。所以逐点排序函数至多复现循环和恒等式，不能取代 Baker 那一步。
- **【推断】Hercher 证明的骨架。** 其中唯一依赖 $+1$ 的输入是 $X_0$（对 $3x+1$ 的计算验证）和引理 8 的 "$-1$"（对 $3x+d$ 是 "$-d$"）。整个论证对**实数 $x_i\ge X_0$ 的有理环同样成立**。所以它实际证明的是："不存在 $m\le91$、所有元 $\ge X_0$、并满足引理 8 型地板的正有理环"。整数性只用于地板。

### Gaps
- Steiner 原文（Congr. Numer. XX, 1978, 553–559）没有读到，无法确认他在剩余情形中是检查"$D\mid(3^a-2^a)$"（即用了 $D\mid c$）还是只比较大小。上面的重构是 【证】级的独立论证，不是对原文的转述。
- Simons–de Weger 原文没有读到，$m$-循环的上界 $K<1.4784\,m\,\delta^m$ 是否用到 Rhin 界，只有 Hercher 的引用和二手摘要。
- 任务背景中提到的验证上界 $2^{71}$ 没有找到一手来源。Hercher 用的是 $3\cdot2^{69}$ 的充分条件。

---

## 问题 3：有没有"模有理环的终止性"的文献？有没有把 Krasikov–Lagarias 型前驱计数与循环排除结合的工作？

### Takeaway
没有找到"先证明一切轨道进入只剩 2-adic / 有理信息的区域，再处理有理环"这种两段式框架的文献。相关的拼图有：Lagarias 1990 研究有理环集合（分母 $k$ 的有理环 ↔ $3x+k$ 的整数环）；Belaga–Mignotte 把 $3x+1$ 嵌入 $3x+d$ 框架，把猜想拆成"无发散"与"循环有限"；Krasikov–Lagarias 证明至少 $X^{0.84}$ 个 $\le X$ 的整数到达 1。没有发现把前驱计数与循环排除结合的工作。本文论证这种结合在结构上无效，因为计数对循环不可见。

### Cited Findings
- $T$ 可以延拓到奇分母有理数上；把分母为 $k$ 的有理 $T$-轨道乘以 $k$ 去分母，就得到 $T_{3,k}$ 的轨道。所以 $3x+k$ 的整数环 ↔ $3x+1$ 分母为 $k$ 的有理环 — [Lagarias, Overview §4](https://arxiv.org/abs/2111.02635)
- Lagarias, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56 (1990) 33–53，关键词：primitive cycles, rational cycles — [IMPAN 页面](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)。摘要原文未读到（EuDML 返回 403）。
- Belaga–Mignotte, "Embedding the 3x+1 conjecture in a 3x+d context" (Exp. Math. 7(2))：把 $3x+d$ 猜想分为"无发散"与"$S_d$ 只有有限个循环"两部分 — [Project Euclid PDF](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)；"对每个 $d\equiv\pm1\pmod6$，$(3x+d)$-循环有限"仍是猜想；Belaga 证明了奇长 $k$ 的循环最小元有 $|d|\,k\,C^k$ 型上界（有效常数），所以固定奇长时有限 — [Kaneda, Fibonacci Quarterly 53(2)](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)；Holden 给出某个 $d$ 存在本原环的充分条件 — [Holden, FQ 49(2)](https://www.mathstat.dal.ca/FQ/Papers1/49-2/HoldenD.pdf)
- Krasikov–Lagarias：对充分大的 $X$，$[1,X]$ 中迭代到 1 的整数至少有 $X^{0.84}$ 个 — [Lagarias, Overview §6, (W5)](https://arxiv.org/abs/2111.02635)
- Yolcu–Aaronson–Heule 把 Collatz 编码为混合二进制–三进制串的改写系统，其终止性等价于 Collatz 猜想；他们证明了一个旧的一元表示系统不存在"自然"矩阵解释的终止证明（加上依赖对也不行），并自动证明了若干弱化版本（有的需要 5 维矩阵） — [arXiv:2105.14697](https://arxiv.org/abs/2105.14697)

### Inferences
- **【证】前驱计数对循环不可见。** 一个非平凡循环若存在，其元素个数至少在 $10^{10}$ 量级（Eliahou），但仍是有限个，与 $X$ 无关，所以在任何 $[1,X]$ 中只占有限个点。因此"到达 1 的整数在 $[1,X]$ 中占 $X-o(X)$"甚至"占 $X-O(1)$"都与循环共存。只有**精确的**"所有 $n\le X$ 都到达 1"才排除 $X$ 以下的循环，而这就是计算验证 $X_0$。所以前驱计数与循环排除结合时，唯一的接口是：计数结果**不能**加强 $X_0$ 地板，除非它被提升为"在某个显式集合上全覆盖"。
- **【推断】"模有理环的终止性"的自然形式。** 可以写成：(T1) 每个正整数轨道最终进入集合 $R_\infty$，其中 $R_\infty$ 是轨道"在所有尺度上都由 2-adic 数据决定"的点（例如长期处于某个有理环 $c/D$ 的 2-adic 邻域 $|x-x_w|_2\le2^{-L}$ 中）；(T2) $R_\infty\cap\mathbb Z_{>0}$ 中只有平凡环。(T2) 恰好就是"有理环 $c/D$ 是否为正整数"，即 $D\mid c$；(T1) 是无发散部分加上"长时间跟随幽灵环"的分析。这个分解**没有回避** $D\mid c$，只是把它隔离出来。要回避，(T2) 必须换成"地板 + Baker"型论证（问题 2）。
- **【推断】** Lagarias 1990 和 Belaga–Mignotte 的框架天然满足 $+d$ 敏感性（它们把 $d$ 作为参数），但只给出固定奇长或固定 $d$ 的有限性，不给出 $d=1$ 的特殊结论。

### Gaps
- 没有找到 Krasikov–Lagarias 方法对 $3x+d$ 的推广是否成立的文献（预计成立，未证实）。
- 没有找到"模有理环终止"或"2-adic 跟随时间"的系统研究；Bernstein–Lagarias 的 2-adic 共轭映射本次没有检索。

---

## 问题 4：对 $+1$（相对 $+d$）敏感的证书应该是什么样子？具体候选形式及其失效方式

### Takeaway
精确的必要条件来自一条共轭引理：$T_d$ 在 $\mathbb Z$ 上与 $T_1$ 在 $\tfrac1d\mathbb Z$ 上同构，并且保序。所以证书必须使用某个在 $\mathbb Z\to\tfrac1d\mathbb Z$ 下**不**保持的性质，也就是格的尺度相对常数 $+1$ 的位置："正元 $\ge1$"、同余地板、计算区间 $[1,X_0]$、以及和恒等式中的 $1/x_i$ 项。由此给出 8 条测试和 5 类候选框架。只有"地板 + Baker"覆盖证书和 YAH 型改写解释在原理上能全部通过；前者卡在高熵字上，后者卡在解释是否存在上。

### Cited Findings
- 每个字恰是某个 $3x+q$ 的整数循环，$q=D/\gcd(c,D)$；例如 $0011$ 给出 $3x+7$ 的循环 $5\to11\to20\to10$；$(S,R)=(24,15)$ 处有一个 $q=13$ 的本原串。只用对一切 $q$ 都成立的性质的论证，会把真实存在的 $3x+5,3x+7,3x+13$ 循环一起排除 — 用户笔记 `CollatzLean/G2-relativize.md`
- $3x-1$ 的改写系统与 YAH 系统 $\mathcal T$ 只差一条规则，而它的循环用到了全部 11 条规则，所以改写证书必须在符号层面区分 $q=\pm1$ — 用户笔记 `research_notes/排除周期的势函数/theory.md`（基于 [YAH, arXiv:2105.14697](https://arxiv.org/abs/2105.14697)）
- 2-adic 连续势、"低位 + 对数尺度"势、Livšic 型局部权重势都被压成常数，障碍是幽灵环与负环 — 同上
- 自动机 / 数字判据的三分：有界局部判据被挡住；无界全局判据 ⇔ $D\mid C$；大小 / 正性判据是独立的 Baker 型障碍 — 用户笔记 `research_notes/数字进位与自动机视角/report.md`
- Tao：需要超越数论，或者新的 2、3 幂分离方法 — [Tao 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)

### Inferences

**引理 S（尺度相对化）【证】.** 设 $d$ 为奇整数，$d\ne0$，令 $\varphi_d(n)=n/d$。则 $\varphi_d:\mathbb Z\to\tfrac1d\mathbb Z$ 满足 $\varphi_d\circ T_d=T_1\circ\varphi_d$，且保持 2-adic 奇偶。$d>0$ 时保序，$d<0$ 时反序。
*证明.* $n$ 偶：$T_1(n/d)=n/(2d)$。$n$ 奇：$n/d$ 是 2-adic 奇数，$T_1(n/d)=(3n/d+1)/2=(3n+d)/(2d)=\varphi_d(T_d n)$。$\square$
**推论.** 结构 $(\mathbb Z_{>0},\le,T_d,\bmod2^k)$ 与 $(\tfrac1d\mathbb Z_{>0},\le,T_1,\bmod2^k)$ 同构。因此，任何只用到 $T_1$ 在"某个包含 $T_1$-不变、奇分母的有序离散子群"上成立的性质的证明，必然同时适用于一切 $T_d$，从而被 $3x+5$ 等的真循环推翻。$d=-1$ 时 $3x-1\cong T_1|_{\mathbb Z_{<0}}$，所以负循环 $-1,-5,-17$ 测试与 $3x-1$ 测试是同一条。证书必须包含一个**尺度量**：$\mathbb Z$ 的正元最小为 1，而 $\tfrac1d\mathbb Z$ 的正元最小为 $1/d$。最常见的入口是 $\log(1+\tfrac1{3x})$ 或者同余地板。

**测试清单【推断】.** 候选方法 $\mathcal M$ 应当满足：
- **T1（$+d$）：** 在 $3x+5$（循环 $\{1,8,4,2\}$、$\{19,\dots\}$ 等）、$3x+13$、$3x+D_u$ 上，$\mathcal M$ 的论证必须断开。最好能指出断开发生在哪一步（哪个不等式含 $d$）。
- **T2（符号 / $3x-1$）：** 在 $\mathbb Z_{<0}$ 上断开（$-1,-5,-17$ 循环）。等价地，必须使用正性。
- **T3（有理环）：** 对一切字 $w$，$x_w=c/D$ 是 $T_1$ 的有理循环；$\mathcal M$ 不得推出"$x_w$ 不存在于 $\mathbb Q$ 或 $\mathbb Z_2$ 中"，只能推出"$x_w\notin\mathbb Z_{>0}$"。
- **T4（平凡环）：** $\mathcal M$ 必须容许 $\{1,2\}$。所以必须有基础计算，或者有在 $x$ 小时失效的不等式。
- **T5（非等价性 / 信息增益）：** 对单个字，$\mathcal M$ 的判断不应归结为计算 $c\bmod D$。可操作的版本是：$\mathcal M$ 的证书对**无穷字族**一致成立，验证代价与族大小无关。
- **T6（计算论）：** $\mathcal M$ 不可能对一切广义 Collatz 映射一致完备（Kurtz–Simon），所以必须显式含有 $(3,1)$ 的特定常数或计算。
- **T7（定理 C 测试）：** 若 $\mathcal M$ 是逐点势函数 $\Phi(x\bmod2^k,\log x)$，其严格量必须衰减为 $O(k2^k/x)$；只有利用 $1/x$ 级修正项的势才有希望。
- **T8（高熵测试）：** 在游程数 $m\asymp a$ 的字（正熵族）上，$\mathcal M$ 的地板必须随 $a$ 增长。这是已知方法全部失败的地方。

**候选框架及失效方式【推断】.**

| 框架 | 形式 | T1–T4 | 失效方式 |
|---|---|---|---|
| F1 地板 + Baker 覆盖证书 | 字族 $\mathcal W_j$，地板 $\ell_j(w)$（同余 / 计算），上界 $u_j(w)=c/D$ 加 Baker / Rhin / 连分数，证明 $\ell_j>u_j$ | 自动通过（地板含 $d$：$n\ge2^k-d$；计算 $X_0$ 只对 $d=1$ 成立；有理环没有地板） | T8：高熵字没有随 $a$ 增长的地板，$X_0$ 是常数而 Baker 上界 $\sim a^C$ 增长。Simons–de Weger 和 Hercher 正是在 $m\approx92$ 处停住 |
| F2 尺度–剩余联合排序函数 $\Phi=G_{x\bmod2^k}(\log x)$ | 逐点 $\Delta\Phi\ge0$ | 若 $G_r$ 一致连续：定理 C 迫使 $\Delta\Phi\to0$ | 严格量 $\lesssim\Lambda k2^k/X$，与 $\tfrac1{3x}$ 同阶，只能复现和恒等式 |
| F2′ 二阶修正势 $\Phi=\log x+\psi(x\bmod2^k)/x+\dots$ | 让 $1/x$ 项显式进入 | 在 $\varphi_d$ 下变成 $\log n-\log d+d\,\psi/n$，对 $d$ 敏感，原理上能通过 T1 | 绕圈求和时 $\log x$ 部分抵消，剩下的正是 $\sum\log(1+\tfrac1{3x_i})$ 与 $\Lambda$ 的比较。所以它等价于 F1 的上界部分，仍然需要地板 |
| F3 前驱树归纳不变量 | Krasikov–Lagarias 型差分不等式 | 对循环不可见（问题 3） | 只能给出密度，不能给出"全覆盖"；与循环排除没有接口 |
| F4 YAH 改写 + 序敏感解释 | 混合基串改写系统上的单调代数（矩阵 / arctic / 非良基扩展） | 定义域是有限串，即正整数，幽灵环与负环天然不在其中；$3x-1$ 的系统只差一条规则，所以通过 T1–T3 | 解释是否存在未知；一元系统已被证明没有自然矩阵解释；矩阵解释受增长率（Berstel）限制 |
| F5 纯 Baker 输入 | 只用 $\lvert2^L-3^a\rvert$ 下界 | $D$ 与 $d$ 无关，所以 T1 不通过 | 必须与地板配对，否则对 $3x+D_u$ 同样"成立" |

**最有希望的具体形式【推断】.** 截断地板证书：对旋转 $w^{(j)}$ 记 $x_j=c(w^{(j)})/D$，$r_k^{(j)}$ 为 $x_j$ 模 $2^k$ 的最小正剩余。若存在 $j$ 与 $k\le\kappa(w)$ 使 $r_k^{(j)}>x_j$，则 $w$ 不是正整数循环。这是 Hercher 引理 8 的推广。对单个字取 $\kappa=\infty$ 时它等价于 $D\mid c$（T5 不通过）；要获得信息增益，必须在**字族**上一致证明 "$\max_{j,\,k\le\kappa}(r_k^{(j)}-x_j)>0$"，例如用用户的进位转换器 / 自动机，把 $r_k^{(j)}$ 的分布与实数值 $x_j$（Baker 控制其大小）同时控制。在 $\varphi_d$ 下该条件变成 $r_k(dx_j)>dx_j$，含 $d$，所以通过 T1。它在高熵族上能否一致成立，是 T8 的具体化，目前没有证据支持或反对。

### Gaps
- F2′ 是否能与定理 C 的定量界相容并给出非平凡结论，没有做数值实验。可以复用 `排除周期的势函数/scripts/thmC_lp.py`，加入 $\psi/x$ 项再测。
- 截断地板证书在随机字上的"触发深度" $\kappa(w)$ 的分布（预计 $\approx\log_2x_{\max}+O(1)$）没有计算。
- 没有找到文献讨论"成员关系 vs 阿基米德推论"这一区分；它是本文的归纳，需要用更多已发表证明（Brox 2000、Eliahou 1993、Halbeisen–Hungerbühler）逐一核对。
