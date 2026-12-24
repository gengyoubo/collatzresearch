# 固定奇步数 $K$ 的循环方程：$qx+1$、$qx+c$、$3x+d$ 的文献调研

记号：对 $T(x)=(qx+c)/2^{v_2(qx+c)}$（只在奇数上迭代），一个含 $K$ 个奇元素、总除 2 次数为 $S$ 的循环满足
$$
x_0\,(2^S-q^K)=c\sum_{i=0}^{K-1} q^{K-1-i}\,2^{s_i},\qquad 0=s_0<s_1<\dots<s_{K-1}<S .
$$
记 $D=2^S-q^K$。用户的想法是"固定 $K$，对所有 $(q,c)$ 解 $D\mid c\cdot\Sigma$"。

> 说明：Lagarias 两份注释书目（math/0309224、math/0608208）的条目原文已通过 PDF 抽取逐字核对；Belaga 2003、Simons 2008、Franco 1990 原文未读到，只依据书目注释。

---

## Q1. Steiner 单回路定理及其推广（Simons、Simons–de Weger、Brox、Hercher）能否推广到 $qx+1$ / $qx+c$？

### Takeaway
能推广，而且已有人做过：Steiner 自己在 1981 年把 1-回路推广到 $Qx+1$（$Q=5$ 只有回路 $\{13,208\}$，$Q=7$ 没有）。Simons 2007 的 2-循环方法适用于 $3x\pm q$；Simons 2008（Acta Arith. 131）把 Simons–de Weger 的 $m$-循环判据推广到 $3x+q$、$px+1$ 和逆 Collatz 问题。也就是说，"固定回路数/块数，对广义映射分类"的思路在 2008 年已经系统化。

### Cited Findings
- Davison (1977)：回路即"一串奇数接一串偶数"。回路是循环，当且仅当 $(2^{k+l}-3^k)h=2^l-1$ 有正整数解；Steiner (1978) 用 Baker 线性型方法证明唯一正解是 $(k,l,h)=(1,1,1)$，即只有 $\{1,2\}$。Lagarias 的注释还指出：非正整数上恰有回路循环 $\{-1\}$ 和 $\{-5,-7,-10\}$。— [Lagarias, Annotated Bibliography I, math/0309224](https://arxiv.org/pdf/math/0309224)
- Steiner (1981a)，"On the 'Qx+1' problem, Q odd"，Fibonacci Quart. 19 (1981) 285–288：对奇数 $Q>3$，$Q=5$ 时唯一的回路循环是 $\{13,208\}$，$Q=7$ 时没有回路循环，方法仍是 Baker。Steiner (1981b) 同刊 293–296 讨论 $Q>7$ 的一般情形，并给出 $\log_2(5/2)$、$\log_2(7/2)$ 的计算数据。— [math/0309224](https://arxiv.org/pdf/math/0309224)
- Rozier (1990) 用 Waldschmidt 界 $|\log3/\log2-p/q|>q^{-15}$ 给出 Steiner 定理的简化证明；Rozier (1991) 证明：按奇偶块分组后，对任意固定 $k$，块数 $\le k$ 的 $3x+1$ 循环只有有限个。— [math/0309224](https://arxiv.org/pdf/math/0309224)
- Brox (2000)，Acta Arith. 92, 181–188：满足 $d(C)<2\log|C|$ 的 $3x+1$ 循环只有有限个（$d(C)$ 为下降次数）。特别地，对固定 $r$，$d(C)<r$ 的循环有限，且原则上可以有效地全部算出。— [Lagarias, Annotated Bibliography II, math/0608208](https://arxiv.org/pdf/math/0608208)
- Simons (2005)，Math. Comp. 74, 1565–1572：$3x+1$ 没有非平凡 2-循环。Simons (2007)，J. Number Theory 123, 10–17：给出另一证明，并勾勒出 $3x-1$ 恰有一个 2-循环（最小元 17）。该方法对固定的 $q$、$\gcd(6,q)=1$ 的 $3x\pm q$ 能给出 2-循环的有限清单，但不能推广到 $m\ge3$。— [math/0608208](https://arxiv.org/pdf/math/0608208)
- Simons–de Weger (2005)，Acta Arith. 117, 51–70：对每个固定 $m$，$m$-循环有限（有限性此前已由 Brox 得到）；$1\le m\le 68$ 无非平凡循环，后来推进到 $m\le74$。— [math/0608208](https://arxiv.org/pdf/math/0608208)
- Simons (2008)，"On the (non-)existence of m-cycles for generalized Syracuse sequences"，Acta Arith. 131 (2008) 217–254：把 Simons–de Weger 的证明推广，给出 $3x+q$、$px+1$、逆 Collatz 问题 $m$-循环不存在的判据，并注明这些问题对小 $m$ 可以有 $m$-循环。— [math/0608208](https://arxiv.org/pdf/math/0608208)；[IMPAN 页面](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/131/3/82891/on-the-non-existence-of-m-cycles-for-generalized-syracuse-sequences)
- Hercher (2023)，J. Integer Seq. 26, Art. 23.3.5：$3x+1$ 无 $m\le 91$ 的 $m$-循环。有勘误，涉及 Theorem 21 证明中的一步，作者给出了替代论证。— [JIS](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)；[arXiv:2201.00406](https://arxiv.org/abs/2201.00406)

### Inferences
- 手工核对 Steiner 的 $5x+1$ 回路：$13\to33\to83\to13$，$K=3$，$S=7$，$D=2^7-5^3=3$，$\Sigma=25+5\cdot2+4=39=3\cdot13$。可见这个回路之所以存在，正是因为 $|2^S-q^K|$ 非常小（$=3$）。
- 用户的"固定 $K$（或固定块数）"框架在 $3x+1$ 上就是 Steiner/Brox/Simons–de Weger 路线；在 $px+1$、$3x+q$ 上已有 Simons 2008。新意不能落在"框架本身"上。

### Gaps
- Simons 2008 正文未读到：具体判据形式、对哪些 $(p,m)$ 给出了完整分类，未核实。
- Steiner 1981b 对 $Q>7$ 的具体结论未读到原文。

---

## Q2. Belaga–Mignotte 的 $3x+d$ 结果：给定奇元素个数的循环是否有限？精确陈述是什么？

### Takeaway
是。对固定的 $d$ 和固定奇长 $k$，$3x+d$ 的循环个数有限，且有多项式上界 $d\,k^{c}$；最小元有初等上界 $d/(2^{l/k}-3)$。这正是"固定 $K$，对一族常数 $d$"的定理，但乘数仍固定为 $q=3$。

### Cited Findings
- Belaga–Mignotte (1999)，"Embedding the 3x+1 Conjecture in a 3x+d Context"，Experiment. Math. 7(2) 145–151：对 $d\ge-1$、$d\equiv\pm1\pmod 6$，存在可有效计算的绝对常数 $c$，使得至多含 $k$ 个奇数的周期轨道至多有 $d\,k^{c}$ 个（用 Baker–Wüstholz 1993）。— [math/0309224](https://arxiv.org/pdf/math/0309224)；[Project Euclid PDF](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)
- Belaga (2003)，"Effective polynomial upper bounds to perigees and numbers of (3x+d)-cycles of a given oddlength"，Acta Arith. 106(2) 197–206，DOI 10.4064/aa106-2-9。对长 $l$、含 $k$ 个奇元素的循环 $C$：
  $$\mathrm{prg}(C)\le \frac{d}{2^{l/k}-3},\qquad \log_2 3<\frac{l}{k}\le\log_2(d+3).$$
  上界是紧的。奇长为 $k$ 的循环个数 $U_{d,k}\le d\,k^{c_0}$，可取 $c_0=32$；最大元 $S<d\,k^{c_0}(3/2)^k$。— [math/0608208](https://arxiv.org/pdf/math/0608208)；[IMPAN 页面](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/106/2/82606/effective-polynomial-upper-bounds-to-perigees-and-numbers-of-3x-d-cycles-of-a-given-oddlength)
- Kaneda (arXiv:1010.6206) 给出 Belaga 最小元界的简短证明，并把 Collatz 循环猜想改写成纯算术问题。— [arXiv:1010.6206](https://arxiv.org/abs/1010.6206)
- Belaga–Mignotte (2006b) 给出 $1<d<20000$ 的 $3x+d$ 本原循环表（猜测是完整的）。(2006c) 列出 $l\le114$ 的"Collatz 数" $2^l-3^k$ 的已知因子，并指出 $D=2^l-3^k$ 形式的 $3x+D$ 问题有大量本原循环。— [math/0608208](https://arxiv.org/pdf/math/0608208)

### Inferences
- 由 Belaga 不等式 $l/k\le\log_2(d+3)$ 可知：对固定 $K$ 和 $d$，$S$ 有界，所以 $(s_i)$ 只有有限种选择，有限性几乎是平凡的。非平凡的内容是关于 $k$ 的多项式（而不是指数）计数界。对一般 $q$，类比结论应为 $\mathrm{prg}\le c/(2^{S/K}-q)$，推导是同一个初等论证，属于推断，未见文献明确写出。

### Gaps
- Belaga 2003 原文未读；$c_0=32$ 的条件（例如是否要求 $k$ 足够大）未核实。

---

## Q3. Crandall 1978、Franco 1990/Franco–Pomerance 1995、Möller、Lagarias 1990：$qx+1$ 循环与"固定 $K$、所有 $q$"

### Takeaway
"固定 $K=2$、遍历所有 $q$"已被 Franco 的博士论文（1990）明确做过：$|q|<10^{11}$ 时，只有 $q=\pm1,\pm3,5,-11,-91,181$ 有周期 2 轨道。方法基于 Beukers 1981 关于 $x^2$ 与 $2^n$ 接近程度的不等式。这是与用户想法最直接重合的已知结果。

### Cited Findings
- Crandall (1978)，Math. Comp. 32, 1281–1292：研究 $C_{q,r}(x)=(qx+r)/2^{e_2(qx+r)}$。他猜想除 $(q,r)=(3,1)$ 外，每个 $C_{q,r}$ 至少有一条不经过 1 的轨道，并对 $r\ge3$ 全部证明；$r=1$ 时对 $q=5,181,1093$ 证明。$q=5,181$ 时给出不含 1 的周期轨道；$q=1093$ 时用 $2^{q-1}\equiv1\pmod{q^2}$（Wieferich）证明 1 之上不存在高度为 2 的数，同一论证也适用于 $q=3511$。他还证明 $3x+1$ 不存在长度小于 17985 的非平凡循环。— [math/0309224](https://arxiv.org/pdf/math/0309224)
- 二手来源（Artin 原根猜想综述）称这两条循环为 $5x+1$ 的 $13,33,83$ 和 $181x+1$ 的 $27,611$，并称"每个 Wieferich 数都是 Crandall 数"且这类 $q$ 相对密度为 1。— [arXiv math/0412262](https://arxiv.org/pdf/math/0412262)（二手，未核对原始出处）
- Franco (1990)，UC Berkeley 博士论文 "Diophantine Approximation and the qx+1 Problem"：第二部分给出判定固定 $q$ 是否有周期 2 轨道（$C_q^{(2)}(x)=x$）的方法，并证明 $|q|<10^{11}$ 时只有 $q=\pm1,\pm3,5,-11,-91,181$ 有这样的轨道。方法用到 Beukers 的不等式 [Acta Arith. 38 (1981) 389–410]。— [math/0309224](https://arxiv.org/pdf/math/0309224)
- Franco–Pomerance (1995)，Math. Comp. 64, 1333–1336：满足 Crandall 猜想的 $q$ 的集合渐近密度为 1；更强地，$\{q: C_q^{(2)}(m)\ne1\ \forall m\}$ 密度为 1。— [math/0309224](https://arxiv.org/pdf/math/0309224)
- Lagarias (1990)，"The set of rational cycles for the 3x+1 problem"，Acta Arith. 56, 33–53：研究 $T_k(x)=(3x+k)/2$ 在 $(x,k)=1$ 下的整数循环（对应 $3x+1$ 的有理循环 $x/k$），猜想每个 $T_k$ 都有这样的循环。结论：无穷多个 $k$ 至少有 $k^{1-\epsilon}$ 个周期 $\le\log k$ 的循环；无穷多个 $k$ 没有周期 $<k^{1/3}$ 的循环；并有计数界 $C(k,1.01k)\le 5k(\log k)^5$ 等。— [math/0309224](https://arxiv.org/pdf/math/0309224)
- Simons (2008)，"Exotic Collatz cycles"，Acta Arith. 134, 201–209：对 $px+q$（$\gcd(p,q)=1$，$p\ge5$ 奇）研究本原 $m$-循环。在一个猜想的前提下，对每个 $p$ 存在 $q$ 使循环个数任意多。— [math/0608208](https://arxiv.org/pdf/math/0608208)

### Inferences
- 核对 $181$：$2^{15}-181^2=32768-32761=7$。$x=27$：$7\cdot27=189=181+2^3$；$x=35$：$7\cdot35=245=181+2^6$。两个 $K=2$ 循环都来自 $|2^S-q^2|=7$ 极小。核对 $5$：$K=2$ 时 $2^5-5^2=7$，$7\cdot x=5+2^a$，$a=1$ 给出 $x=1$（$1\to3\to1$，即 $5x+1$ 的平凡类循环）。$q=\pm1,\pm3$ 是平凡情形。负的 $q$ 涉及符号约定，未核对。
- $K=1$：$x(2^S-q)=c\cdot1$。$c=1$ 时必须 $x=1$、$q=2^S-1$（Mersenne 数），所以"$K=1$ 有循环的 $q$"有无穷多个，但都是经过 1 的平凡循环。故"对每个 $K$ 只有有限个 $q$"的命题必须排除 $x=1$ 这类平凡解。
- 一般而言，取 $c=D=2^S-q^K$ 时，每个奇偶模式都给出整数循环 $x_0=\Sigma$（这正是 Lagarias 有理循环 / Belaga–Mignotte "Collatz 数"的观点）。所以"对所有 $c$"一侧是平凡可解的。真正的问题是 $\gcd$/本原性，以及 $c=1$ 时 $|D|$ 很小的 Pillai 型逼近问题。
- 对固定 $K\ge2$、$c=1$：非平凡循环需要 $|2^S-q^K|\le\Sigma/x_0$，大致 $\ll q^{K-1}\cdot$（小因子）。这是 $q^K$ 与 $2^S$ 的有理逼近，按 Baker/Beukers 型下界，对固定 $K$ 应只有有限个 $q$；但我没有找到对一般 $K$ 明确陈述此结论的文献（Franco 只处理了 $K=2$，且是计算到 $10^{11}$，未见无条件的全局有限性定理）。

### Gaps
- Möller (1978)（"Über Hasses Verallgemeinerung des Syracuse-Algorithmus"，Acta Arith. 34）的具体内容在本次检索中未核实。
- Franco 论文中 $K=2$ 是否证明了对所有 $q$ 的有限性（而非只计算到 $10^{11}$），未能读到原文。
- "对每个 $K$，$qx+1$ 只有有限个 $q$ 有非平凡 $K$-奇元循环"：未找到任何文献给出这个定理，应视为开放或未见记载。

---

## Q4. $|2^S-q^K|$ 很小：Pillai 方程、Bennett、Mihăilescu 的作用；Wieferich 素数的联系

### Takeaway
Bennett (2001) 的结论是：对固定 $(a,b,c)$，$a^x-b^y=c$ 至多两组解。这给出"固定 $D$、$q$ 时 $(S,K)$ 至多两组"，但没有回答"固定 $K$、所有 $q$"的问题。Wieferich 素数在 $qx+1$ 文献中只出现于 Crandall 的"1 之上无高度 2 的数"论证，与特殊循环无关。

### Cited Findings
- Bennett (2001)，"On some exponential equations of S. S. Pillai"，Canad. J. Math. 53, 897–922：对 $a,b\ge2$ 和非零整数 $c$，$a^x-b^y=c$ 至多两组正整数解 $(x,y)$。— [Bennett PDF](https://secure.math.ubc.ca/~bennett/B-CJM-Pillai.pdf)（标题、页码来自检索摘要，未打开全文）
- Crandall 对 $q=1093$ 的论证基于 $2^{q-1}\equiv1\pmod{q^2}$，Lagarias 注明它同样适用于 3511。这只用于证明某轨道不回到 1，不产生循环。— [math/0309224](https://arxiv.org/pdf/math/0309224)
- 已知的 Wieferich 素数只有 1093、3511，搜索上限约 $1.45\times10^{17}$。— [OEIS wiki](https://oeis.org/wiki/Wieferich_primes)

### Inferences
- 对固定 $K$：$q^K$ 落在 $2^S$ 附近、$|D|$ 很小的情形，就是 Pillai 型 $2^S-q^K=D$ 的解。Bennett 定理表明，固定 $(q,D)$ 时这样的 $(S,K)$ 至多两组。因此对固定的 $q$，"异常小分母"至多出现两次（固定 $D$ 意义下）。这对"固定 $q$、遍历 $K$"有用，对"固定 $K$、遍历 $q$"作用有限。$K=2$ 时问题变成 $x^2+D=2^n$ 型（广义 Ramanujan–Nagell），正好是 Beukers 1981 的领域，这解释了 Franco 为何使用 Beukers 不等式。
- 未发现"$q$ 为 Wieferich 素数时 $qx+1$ 有特殊循环"的说法，该说法应视为不成立或无出处。

### Gaps
- 没有读到 Beukers 1981 不等式的确切形式。
- 未找到 Mihăilescu 定理被用于 $qx+1$ 循环分类的文献。

---

## Q5. 2024–2026 的新工作（arXiv、Lean）

### Takeaway
没有找到 2024–2026 年对广义 Collatz 映射做"固定 $K$ 循环分类"的论文或 Lean 形式化。近期相关工作主要是 Hercher 2023 的 $m\le91$，以及几篇非同行评审的 arXiv 预印本。

### Cited Findings
- Bouhamidi，arXiv:2601.17573 与 arXiv:2601.06208（2025–2026）：研究模 $2^p+2^q$ 的 Collatz 型映射族、"可容许三元组"及循环长度界，与固定 $K$ 分类不直接相关。— [arXiv:2601.06208](https://arxiv.org/html/2601.06208)；[arXiv:2601.17573](https://arxiv.org/abs/2601.17573)
- Tremblay（arXiv:1909.00213、1907.13302）：广义 $3x+1$ 映射的循环搜索与计数，摘要只称两个问题的循环数"可能有限"，不是定理级结果。— [arXiv:1909.00213](https://arxiv.org/abs/1909.00213)
- arXiv:2005.00346 "On the Collatz general problem qn+1" 声称证明了每个奇数 $q\ge3$ 时 $F_q$ 只有有限个循环。这是未经同行评审的预印本，结论远强于已知结果，应视为不可靠。— [arXiv:2005.00346](https://arxiv.org/pdf/2005.00346)

### Inferences
- 新颖性评估：
  1. "固定 $K$/固定块数 $m$ 做分类"：$3x+1$ 已由 Steiner、Brox、Simons–de Weger、Hercher 完成；$3x+d$ 由 Belaga–Mignotte、Belaga 完成；$px+1$、$3x+q$ 由 Steiner 1981 和 Simons 2008 完成。
  2. "固定 $K=2$，所有 $q$"已由 Franco 1990（计算到 $10^{11}$）完成。
  3. "对一般固定 $K\ge3$，同时遍历所有 $q$ 和所有 $c$，给出完整的参数化/有限性定理"：本次检索未找到。这可能是新的，但"所有 $c$"一侧是平凡的（取 $c=D$），有价值的版本应表述为本原循环（$\gcd(x,c)=1$）在 $c=1$ 或 $c$ 有界时、关于 $q$ 的有限性或分类。

### Gaps
- 未检索 Lean/Mathlib 中是否有 $qx+1$ 循环的形式化。
- Simons 2008（Acta Arith. 131）正文可能已部分覆盖"固定 $m$、一般 $p$"，需读原文确认后才能定论新颖性。
