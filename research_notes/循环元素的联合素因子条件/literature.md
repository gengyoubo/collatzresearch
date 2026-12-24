# 循环元素的联合素因子条件：文献与类比数学

设定：奇数循环元素满足 $x_{j+1}=(a x_j+bc)/2^{u_j}$；若 $p\mid x_j$ 且 $p\mid x_{j+k}$，则 $p\mid bc\cdot C_{j,k}$，其中
$C_{j,k}=\sum_{i<k} a^{k-1-i}2^{U_{j,i}}$。闭合后 $x_j=c\,C_j/D$，$D=2^S-a^K$。

标注约定：**[已核实]** 表示本次检索中打开过原文或摘要页并确认；**[未核实]** 表示仅来自搜索摘要、二手转述或背景知识。

---

## 问题 1：有没有文献研究 Collatz 轨道/循环元素的素因子，或使用 $\gcd(x_j,x_{j+k})$？

### Takeaway
没有找到任何文献把 $\gcd(x_j,x_{j+k})$ 或"相邻元素的公共素因子"当作排除循环的工具。能找到的只有平凡的"本原性"说法：公因子可以约掉（$3n+c$ 循环乘以 $d$ 后变成 $3n+cd$ 循环）。经典的循环排除方法（Steiner、Simons–de Weger、Hercher）都只用 Baker 线性型和连分数，不涉及元素的素因子结构。

### Cited Findings
- Cox–Ghosh–Sultanow 的论文《Collatz Cycles and $3n+c$ Cycles》（arXiv:2101.04067）把 Halbeisen–Hungerbühler 关于有理循环长度最优界的方法推广到 $3n+c$ 循环。**[已核实：标题、作者、摘要]** — [arXiv:2101.04067](https://arxiv.org/abs/2101.04067)
- 搜索摘要称，同一篇论文说"本原的 $3n+c$ 循环，其元素没有公因子"，并给出例子：$c=-1$ 时奇元素为 $(85,119)$ 的循环有公因子 17，可约化为 $(5,7)$。**[未核实：只出现在搜索摘要里，摘要页上没有这段]** — [arXiv:2101.04067 PDF](https://arxiv.org/pdf/2101.04067)
- 另一篇搜索结果称：若 $(a_1,\dots)$ 是 Collatz 循环，则 $(da_1,\dots)$ 是 $3x+d$ 循环；$d$ 与 $2^n-3^k$ 有公因子时更容易整除，所以 $3x+d$ 循环一般比 Collatz 循环多。**[未核实，来源为搜索摘要]** — [arXiv:2008.11103](https://arxiv.org/pdf/2008.11103)
- 加法型 Collatz 轨迹的标准做法是：$\gcd(a,d)=\delta$ 时先除以 $\delta$，化为互素情形。**[未核实，来源为搜索摘要]** — [arXiv:1611.03919](https://arxiv.org/pdf/1611.03919)

### Inferences
- 文献里"公因子"只以"本原化/约化"的形式出现，也就是 $\gcd$ 整体可以约掉，这正是项目记忆里"每个字都是某个 $3x+Q_1^2$ 循环"的缩放障碍（scaling obstruction）。另外，"$p\mid x_j,\ p\mid x_{j+k}\Rightarrow p\mid bc\,C_{j,k}$"这个推导只用到轨道段的递推，没用到闭合条件，所以它对轨道段同样成立，属于项目所说的 closure filter 类条件，对 $D\mid C$ 是盲的。
- 上一轮的 Størmer 结论（"每对相邻奇元素至少有一个含大于 97 的素因子"，得 $|L|\ge\lceil K/2\rceil$）在文献中对应的是 S-单位方程 $3x+1=2^u y$（$x,y$ 都是 97-光滑数）的有限性。项目记忆已经记录，这类一步结论已有 Luca–Najman 型结果，不属于新的联合素因子技术。

### Gaps
- 没有逐条检索 Lagarias 的两份注释书目（arXiv math/0309224、math/0608208），寻找含 "gcd / common divisor / prime factor of cycle elements" 的条目。原因是工具调用预算有限，而书目 PDF 很长。Belaga、Steiner、Eliahou、Halbeisen–Hungerbühler、Simons 的工作据背景知识都不使用元素间 gcd **[未核实]**。
- Cox–Ghosh–Sultanow 关于"本原循环无公因子"的原文措辞没有打开 PDF 核对。

---

## 问题 2：线性递推、S-单位和、算术动力学中的 gcd 界，哪些能用到 $C_{j,k}$？

### Takeaway
最强的相关结果是 Levin 的定理（Invent. Math. 2019）。它对**固定的**一对互素多项式 $f,g$ 和**固定的**变量个数 $n$，给出 S-单位点上 $\log\gcd(f(u),g(u))<\varepsilon\max h(u_i)$（例外集是有限个子环面平移的并）。$C_j$ 是 $K$ 项 $\{2,3\}$-单位和，对应的多项式次数和变量个数都随 $K$ 增长，所以 Levin 定理在每个固定的 $K$ 上成立，但对 $K$ 不一致。项目记忆里的"GCD 猜想对固定 $R$ 成立，对 $R$ 一致时是开问题"，说的正是同一个障碍。

### Cited Findings
- **Bugeaud–Corvaja–Zannier（BCZ03）**：设 $a,b$ 乘法无关，则 $n$ 充分大时 $\log\gcd(a^n-1,b^n-1)<\varepsilon n$。证明依赖 Schmidt 子空间定理。原载 Math. Z. 243 (2003) 79–84，DOI 10.1007/s00209-002-0449-z。**[已核实：Xiao 论文中的转述及 DOI]** — [Xiao, arXiv:2110.01751](https://arxiv.org/abs/2110.01751)；[DOI](https://doi.org/10.1007/s00209-002-0449-z)
- **Corvaja–Zannier（CZ03）与 Hernández–Luca（HL03）**：设 $S=\{\infty,p_1,\dots,p_t\}$，则除有限个例外外，所有乘法无关的 S-单位整数 $u,v$ 满足 $\log\gcd(u-1,v-1)\le\varepsilon\max\{\log|u|,\log|v|\}$。**[已核实：Xiao 论文 Theorem 1.9 的转述]** — [arXiv:2110.01751](https://arxiv.org/pdf/2110.01751)；CZ 原文为 [arXiv:math/0311030](https://arxiv.org/abs/math/0311030)，Monatsh. Math.
- **Corvaja–Zannier（CZ05a）**：$\Gamma\subset\mathbb G_m^2$ 是有限生成群，$f,g\in\overline{\mathbb Q}[x,y]$ 互素、非常数、不同时在原点为零。则对每个 $\varepsilon>0$，存在有限个代数子群平移的并 $Z$，使得在 $\Gamma\setminus Z$ 上 $\log\gcd(f(u,v),g(u,v))<\varepsilon\max\{h(u),h(v)\}$。**[已核实：Xiao Theorem 1.10]** — [arXiv:2110.01751](https://arxiv.org/pdf/2110.01751)
- **Levin（Lev19）**，"Greatest common divisors and Vojta's conjecture for blowups of algebraic tori"，Invent. Math. (2019) 493–533，DOI 10.1007/s00222-018-0831-z。定理：给定 $n$、有限生成群 $\Gamma\subset\mathbb G_m^n(\overline{\mathbb Q})$、互素非常数多项式 $f,g$（不同时在原点为零），对所有 $\varepsilon>0$，存在有限个真代数子群平移的并 $Z$，使得在 $\Gamma\setminus Z$ 上
  $$\log\gcd(f(u_1,\dots,u_n),g(u_1,\dots,u_n))<\varepsilon\max_i h(u_i).$$
  $Z$ 依赖于 $f,g,\varepsilon$（以及 $n,\Gamma$），文中没有给出对 $n$ 或单项式个数的一致性。**[已核实：Xiao Theorem 1.1 原文转述，以及期刊摘要]** — [arXiv:2110.01751](https://arxiv.org/pdf/2110.01751)；[期刊摘要转载](https://academicnewsletter.sufe.edu.cn/info/451820)
- **Xiao（arXiv:2110.01751 v3，2023）**：把 Levin 的结果推广到"几乎 S-单位"，即 $h_{\bar S}(u)\le\delta h(u)$。显式版本（Theorem 1.4）为 $\log\gcd<C\delta^{1/2}\sum_i h(u_i)$，其中 $C=6(\deg f+\deg g)n^2$，例外集 $Z$ 是真 Zariski 闭集。**常数随次数和变量个数增长。** 文中还给出两条线性递推 $F(m),G(n)$ 的 gcd 结果（Theorem 1.5/1.7）：大 gcd 的解落在有限条直线上，或落在对数邻域内。**[已核实：PDF 原文]** — [arXiv:2110.01751](https://arxiv.org/pdf/2110.01751)
- **Grieve–Wang**，"Greatest common divisors with moving targets and consequences for linear recurrence sequences"，Trans. AMS 373 (2020) 8095–8126（arXiv:1902.09109）。用带移动目标的子空间定理处理非退化线性递推的 gcd。**[已核实：搜索结果中的期刊页和 arXiv 条目，未打开全文]** — [AMS](https://www.ams.org/tran/2020-373-11/S0002-9947-2020-08220-8/)；[arXiv:1902.09109](https://arxiv.org/abs/1902.09109v1)
- **Silverman**，"Generalized greatest common divisors, divisibility sequences, and Vojta's conjecture for blowups"（arXiv:math/0407415，Monatsh. Math. 2005）。假设 Vojta 猜想（对爆破）成立，导出广义 gcd 的上界；全部结论都以 Vojta 猜想为条件。**[已核实：搜索摘要和 arXiv 条目]** — [arXiv:math/0407415](https://arxiv.org/abs/math/0407415)
- **算术动力学中的本原素因子**：Rice（2007）证明，次数 $\ge2$、首一整系数多项式迭代生成的刚性整除序列，除有限项外都有本原素因子。Ingram–Silverman 推广到数域上的有理函数，但要求 0 是周期点（Rice 允许 0 是预周期点）。Faber–Granville 研究 $x_{n+\Delta}-x_n$ 分子的"双本原"素因子，给出了 Ingram–Silverman 猜想的反例类。**[部分核实：Ingram–Silverman 与 Faber–Granville 的 arXiv 条目；Rice 的结论来自搜索摘要]** — [Ingram–Silverman arXiv:0707.2505](https://arxiv.org/pdf/0707.2505)；[Faber–Granville arXiv:0903.1344](https://arxiv.org/pdf/0903.1344)；[Chen–Gassert–Stange arXiv:1608.02177](https://arxiv.org/pdf/1608.02177)

### Inferences
- **$C_j$ 的 S-单位项数**：$C_j=\sum_{i=0}^{K-1}3^{K-1-i}2^{U_{j,i}}$ 是 $K$ 项 $\{2,3\}$-单位之和。要套用 Levin，有两种写法。
  1. 取变量 $x_i=2^{U_{j,i}}$（$i<K$）和 $y=3$，则 $f_K=\sum_i y^{K-1-i}x_i$，$g_K=x_K-y^K$（$x_K=2^S$）。这里 $n=K+1$，$\deg f_K=K$。**多项式本身随 $K$ 变化**，Levin 定理对每个 $K$ 单独给出一个例外集 $Z_K$ 和"充分大"阈值，彼此之间毫无一致性。按 Xiao 的显式常数，$C=6(\deg f+\deg g)n^2\sim 12K^3$，量级上完全吞掉 $\varepsilon$。
  2. 若只看两个变量 $(2^S,3^K)$，则 $C_j$ 不是 $(2,3)$-单位的固定多项式（其中 $U_{j,i}$ 是 $K$ 个独立指数），定理不适用。
- **固定 $K$ 时没有新信息**：固定 $K$ 时 $D\mid C$ 只有有限个解，这是平凡的，项目记忆"Fixed-K mixed divisibility：fixing K is trivial over c"已经记录。Levin 型定理在固定 $K$ 时给出的也只是"例外集之外有限"，比已知结论弱：它不可有效化，而且例外集 $Z_K$ 中的子环面平移恰好可能包含 $3x+Q_1^2$ 型的整族解。
- **与项目 GCD 猜想的关系**：记忆中"global form with Levin-style $A^*$ holds for fixed $R$, open uniformly in $R$"与上面的分析同构，其中 $R$ 对应项数或变量个数 $n\sim K$。目前所有 gcd 定理都来自 Schmidt 子空间定理，而子空间定理的例外子空间个数和阈值在维数趋于无穷时不一致，这是方法本身的限制，不是技术细节。
- **动力学本原素因子不适用**：Rice、Ingram–Silverman 的框架是**单一**的、次数 $\ge2$ 的多项式或有理映射迭代，高度按 $d^n$ 指数增长。Collatz 映射是逐段仿射的（次数 1，分支由 2-adic 条件选择），不属于这个框架。BCZ 型的 $\gcd(a^n-1,b^n-1)$ 也只覆盖两项 S-单位差。

### Gaps
- 没有打开 Levin 原文核对 $Z$ 对 $f,g$ 的具体依赖；以上依赖关系依据的是 Xiao 对 Levin 定理的转述，以及子空间定理的一般性质。
- Ailon–Rudnick（$\mathbb C[T]$ 上 $\gcd(a^n-1,b^n-1)$ 的函数域版本）只在搜索摘要中被提到，没有打开核实。
- 没有找到 $\gcd(C_j,C_l)$ 形式（两个多项 S-单位和之间）的任何专门结果。

---

## 问题 3：Corvaja–Zannier/Levin 型 gcd 界能否对 $(C_j,D)$ 或 $(C_j,C_{j+k})$ 给出 3x+1 循环的全局不等式？

### Takeaway
在已知技术下不能。原因有两层。（i）循环存在等价于 $D\mid C_j$，也就是 $\log\gcd(C_j,D)=\log D\approx S\log2$，这正是 gcd 定理要排除的"大 gcd"情形。但定理只对固定项数成立，例外集也随项数变化，所以得到的是逐个 $K$ 的不可有效化的有限性，而这一点本来就是平凡的。（ii）$\gcd(x_j,x_{j+k})\mid bc\,C_{j,k}$ 对任意轨道段都成立，不使用闭合条件，因此不可能单独排除循环。

### Cited Findings
- Levin 和 CZ 的定理都写成"对所有 $\varepsilon>0$，存在例外集 $Z$（依赖 $f,g,\varepsilon$）"，方法是 Schmidt 子空间定理。**[已核实]** — [arXiv:2110.01751](https://arxiv.org/pdf/2110.01751)
- Xiao 的显式版本中常数 $C=6(\deg f+\deg g)n^2$ 随次数和维数增长。**[已核实]** — [arXiv:2110.01751](https://arxiv.org/pdf/2110.01751)
- Silverman 的 gcd 上界以 Vojta 猜想为条件；Vojta 猜想中的例外集和常数依赖于具体的簇（包括维数）。**[已核实：条件性；常数依赖簇是 Vojta 猜想的标准表述，属背景知识]** — [arXiv:math/0407415](https://arxiv.org/abs/math/0407415)

### Inferences
- **项数增长**：$(C_j,D)$ 对应 $K+1$ 项（$C_j$ 有 $K$ 项，$D$ 有 2 项），$(C_j,C_{j+k})$ 对应 $2K$ 项 S-单位。环面维数随 $K$ 线性增长，因此一致性失败。要得到全局不等式，需要一种 "uniform-in-$n$" 的 gcd 定理，形如
  $$\log\gcd\bigl(\textstyle\sum_{i\le n}\alpha_i u_i,\ \sum_{i\le n}\beta_i v_i\bigr)\le\varepsilon\max h+O(n\log n)$$
  并且例外集可以显式描述。这远远超出现有结果，本质上和 $n$ 项 S-单位方程的一致有效化（Newman 型问题）同样困难。
- **例外集吸收循环族**：即使有一致的定理，例外集（子环面平移）也会包含 $3x+D$、$3x+Q_1^2$ 这类"对每个字都成立"的代数族。项目记忆里的缩放障碍说明，任何只看 $C$ 与 $D$ 代数结构的条件都会被这些族满足，所以 gcd 界最多给出"$c=1$ 时 $D\mid C$ 不在一般位置"，还需要额外排除例外族，回到原问题。
- **$\gcd(x_j,x_{j+k})\le C_{j,k}$ 的作用**：它对轨道段成立，属于 closure filter，单独使用对循环无效。它要有用，只能在与闭合式 $x_j=cC_j/D$ 联立时发挥作用，例如推出 $\gcd(C_j,C_{j+k})\cdot\gcd(\cdots)$ 与 $D$ 的关系。但这又回到问题 2 中多项 S-单位和的 gcd，没有已知界可用。
- **Størmer 型"至少一半元素有大于 97 的素因子"**：结论正确但很弱，只是一步 S-单位方程的有限性。把它推广成联合条件（例如相隔 $k$ 步的两个元素同为 $P$-光滑）会变成 $k+1$ 项的 S-单位方程，解数的上界随 $k$ 指数增长（Evertse–Schlickewei–Schmidt 型），同样不一致 **[未核实具体常数]**。

### Gaps
- 没有找到任何文献尝试把 Corvaja–Zannier/Levin 定理用于 Collatz 循环（检索"Collatz gcd S-unit"没有相关结果）。

---

## 问题 4：2026 年 12 月前后有没有改变局面的新 gcd 结果？

### Takeaway
没有找到"对项数或变量个数一致"的 gcd 界。2026 年的相关预印本都停留在两项（$a^n-1,b^n-1$）或两个未知数的 S-单位方程上。

### Cited Findings
- Nguyen-Dang，"On the sequence $\gcd(a^n-1,b^n-1)$"，arXiv:2606.07959（v1 2026-06-06，v2 2026-08-25）。结论：$g_n$ 满足常系数线性递推，当且仅当 $a,b$ 乘法相关；$a^n-1$ 与 $b^n-1$ 的公共线性整除序列因子都是周期的。工具是 BCZ 界加局部赋值论证。**[已核实：摘要]** — [arXiv:2606.07959](https://arxiv.org/abs/2606.07959)
- Ziegler，"On the number of solutions to $S$-unit equations"，arXiv:2609.15487（2026-09-14）。对 $a_1x+a_2y=a_3$，固定 $a_1,a_2$ 且 $a_3$ 高度充分大时，解数至多 $(|S|-1)/2$，结果可有效化。只涉及两个未知数，没有 gcd 结果。**[已核实：摘要]** — [arXiv:2609.15487](https://arxiv.org/abs/2609.15487)
- Bajpai–Bennett，"Effective $S$-unit equations beyond 3 terms: Newman's conjecture"（arXiv:2308.05162，2023），用 Baker 理论处理多于三项的有效 S-单位方程，适用于特殊结构。**[未核实：仅搜索摘要]** — [ar5iv 2308.05162](https://ar5iv.labs.arxiv.org/html/2308.05162)
- Wang–Yasufuku（arXiv:1907.09324）把 CZ/Levin 的 gcd 结果推广到更一般的情形。**[未核实：仅搜索摘要]** — [arXiv:1907.09324](https://arxiv.org/pdf/1907.09324)

### Inferences
- 项目记忆称 2026 年 11–12 月 abc/RH 已有 Lean 检验的证明，Alpöge 于 12 月 7 日声称证明了一般 Vojta 猜想（本次未重新核实）。即使 Vojta 对爆破簇成立（从而 Silverman 的 gcd 猜想成立），例外集和常数仍然依赖簇，而这里的簇维数随 $K$ 增长。所以它对 Collatz 循环也只给出逐个 $K$ 的结论，不给全局不等式。这与项目记忆中 Rozier 的观察"abc does not apply"一致。

### Gaps
- 没有系统扫描 2026 年 10–12 月 arXiv math.NT 的全部 gcd 相关预印本，只做了关键词检索，可能有遗漏。
- Alpöge 的 Vojta 声明是否覆盖可有效化或一致性，本次没有核实。
