# 进位传播与跨素数耦合：能否绕开 $D\mid C$？

记号：$K$ 个奇步，$S$ 次减半，$D=2^S-3^K$，$C=\sum_{i=0}^{K-1}3^{K-1-i}2^{s_i}$，$x_0=C/D$；整数环 $\iff D\mid C$。
标记：**[proven]** 本文给出完整证明；**[computed]** 由脚本验证；**[heuristic]**；**[inferred]** 推断；**[lit]** 文献。
脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/cr1/carry.py`、`.../cr1/stats.py`（`python -I` 运行）。

总结论（一句话）：进位、自动机、base-6 元胞自动机、2-adic/3-adic 展开、跨素数耦合、阿基米德与 Baker 型组合，这几种看法最后要么是平凡的伸缩求和恒等式，要么只是"$x_0$ 的 2-adic/实数展开的周期尾巴是否为 $0^\infty$"，而后者**正好等价于** $D\mid C$。没有找到能分开"假想的 $3x+1$ 环"和"$3x+D$ 缩放环"的统计量；从结构上看也不可能有，因为两者的奇偶字 $w$ 完全一样。

## 问题 1：二进制进位结构与环上的"进位平衡"恒等式

### Takeaway
$3x+1$ 就是"乘 3"的 3 状态进位转换器，初始进位取 1。沿环把 Kummer 型恒等式加起来，得到 $\sum_j\big(s_2(3x_j)-s_2(x_j)\big)=S-K$。它对任何整数环都成立，是纯粹的伸缩求和，只记录了长度/大小，**不含整除信息**。对 $3x+d$ 有完全同型的恒等式，缩放环 $C_j$ 照样满足。

### Cited Findings
- **[proven + computed]** 转换器：从低位读起，状态是进位 $c\in\{0,1,2\}$；读入位 $b$ 后令 $t=3b+c$，输出 $t\bmod 2$，新状态为 $\lfloor t/2\rfloor$。初态 $c=d$ 输出 $3x+d$。对 $d=1$，在 2000 个随机 60 位奇数上实际只出现状态 $\{0,1,2\}$ — 脚本 `cr1/carry.py`
- **[lit]** Stérin–Woods 构造了一个准元胞自动机：每一行用二进制表示一次迭代，按列看则是在 3 进制（base 3′）中迭代同一映射。他们证明 Collatz 过程内嵌了一个"3 进制→2 进制"的转换算法，并在 2-adic 扩展中把 cyclic Collatz 猜想重述为一个可达性（也称"预测"）问题 — [Stérin & Woods, arXiv:2007.06979](https://arxiv.org/abs/2007.06979v4)；[ar5iv 全文](https://ar5iv.labs.arxiv.org/html/2007.06979)
- **[lit]** 同文 Lemma 5：从低位读起、以进位状态起步的转换器输出 $3x+1$ 的二进制；"+1"由一个非局部规则提供。Lemma 6：按 3 进制从高位读起的转换器输出 $\lfloor x/2\rfloor$，末状态给出 $x$ 的奇偶 — [ar5iv](https://ar5iv.labs.arxiv.org/html/2007.06979)
- **[lit]** 他们还证明：迭代 $O(\log x)$ 步后约一半比特的预测问题属于 $NC^1$ 但不在 $AC^0$ 中 — [arXiv:2007.06979](https://arxiv.org/abs/2007.06979v4)
- **[proven]** Kummer 型恒等式 $s_2(a+b)=s_2(a)+s_2(b)-\mathrm{carry}(a,b)$（脚本在 1000 对随机 80 位数上验证）。由此
  \[
  s_2(x_{j+1})=s_2(3x_j+d)=s_2(3x_j)+s_2(d)-\mathrm{carry}(3x_j,d).
  \]
  $d=1$ 时 $3x_j$ 是奇数，加 1 的进位数恰好是 $3x_j$ 末尾连续 1 的个数，即 $u_j=v_2(3x_j+1)$，所以 $s_2(x_{j+1})=s_2(3x_j)+1-u_j$。又 $s_2(3x)=2s_2(x)-\mathrm{carry}(x,2x)$。沿环求和后 $s_2$ 伸缩相消：
  \[
  \boxed{\sum_{j}\big(s_2(3x_j)-s_2(x_j)\big)=S-K,\qquad \sum_j \mathrm{carry}(x_j,2x_j)=\sum_j s_2(x_j)+K-S.}
  \]
  对一般的 $d$：$\sum_j\big(s_2(3x_j)-s_2(x_j)\big)+K\,s_2(d)-\sum_j\mathrm{carry}(3x_j,d)=0$。在随机字 $K=5,8,13,21$ 生成的 $3x+D$ 缩放环 $C_j$ 上验证成立（例如 $K=21$：$21+315-336=0$）— 脚本 `cr1/carry.py`

### Inferences
- **[proven]** 进位平衡恒等式只是 $s_2(x_K)=s_2(x_0)$ 的伸缩求和，对**任意**整数环成立：$3x+1$ 环、$3x+d$ 环、缩放环 $C_j$ 都满足（$d=D$ 时用对应的版本）。对一条轨道段，右边多出一项 $s_2(x_K)-s_2(x_0)$，启发式地约等于 $\tfrac12(K\log_2 3-S)$，也就是比特长度变化的一半。所以这个恒等式等价于"长度守恒"，属于 size 信息，不是 integrality 信息。**[heuristic]**
- **[proven]** 恒等式本身就要求 $x_j$ 是整数（有限的 $s_2$），因此它不能用来**检验** $C/D$ 是否为整数。把它挪到 $C_j=Dx_j$ 上，只得到 $d=D$ 版本，而这个版本对所有字都自动成立。这就是 scaling filter：进位平衡通不过它，不能排除任何字。
- 唯一与字直接挂钩的"进位"统计量是 $\sum u_j=S$，即末尾进位总数。它是字 $w$ 的属性，$3x+1$ 假想环与 $3x+D$ 缩放环共享这个值。

### Gaps
- 没有找到专门研究"Collatz 中的进位"并给出环结论的同行评审文献。arXiv:1907.00775（祖先的二进制表达）只把进位用于刻画祖先的二进制形式；Durmagambetov 系列只是 preprints.org 上未评审的预印本，不可依赖 — [arXiv:1907.00775](https://arxiv.org/pdf/1907.00775)，[preprints.org 202401.0227](https://www.preprints.org/manuscript/202401.0227)

## 问题 2：跨素数耦合（$\mathbb Z/2^a3^b$、adelic 图景）能否触及 $p\mid D$？

### Takeaway
不能。对 $p\nmid 6D$，所有局部数据都由字 $w$ 决定。对 $p\mid D$，回归映射是平移 $r\mapsto r+C\,2^{-S}$，可整性在 $p$ 处 $\iff p\mid C$。2-adic/3-adic 的"进位动力学"只是 $w$ 的函数，它们与 $x\bmod p$ 的任何联合条件都只能经过 $C(w)\bmod p$ 起作用，也就是回到 $D\mid C$。

### Cited Findings
- **[lit]** 每个 2-adic 整数与它在 $T$ 下的奇偶序列一一对应，并且每个无穷 0/1 序列都恰好是一个 2-adic 整数的奇偶序列（Rozier；这是 Lagarias 结果的重述）— [Rozier, arXiv:1805.00133](https://arxiv.org/abs/1805.00133v3)
- **[lit]** Bernstein–Lagarias 的共轭映射 $\Phi$ 把 2-adic 移位共轭到 $T$，在每个 $\mathbb Z/2^n$ 上诱导置换。周期性猜想 $\Phi(\mathbb Q\cap\mathbb Z_2)=\mathbb Q\cap\mathbb Z_2$ 仍未解决 — [Bernstein & Lagarias](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)
- **[proven + computed]** 分母不变性：$C_{j+1}=(3C_j+D)/2^{u_j}$ 且 $\gcd(D,6)=1$，所以 $\gcd(C_{j+1},D)=\gcd(3C_j,D)=\gcd(C_j,D)$，约化分母 $D'=D/g$ 沿环不变。脚本中 $K=8$ 的例子里 $g=7$ 恒定 — `cr1/carry.py`
- **[proven + computed]** 余数动力学：$r_j:=C_j \bmod D$ 满足 $r_{j+1}\equiv 3\cdot 2^{-u_j}\,r_j \pmod D$，即乘以一个单位。绕环一周的乘子是 $3^K2^{-S}\equiv1\pmod D$，所以**每个** $r_0$ 都自洽。可整 $\iff r_0=0\iff D\mid C$。在 $K=13$ 的随机字上逐步验证 — `cr1/carry.py`

### Inferences
- **[proven]** 设 $L=\operatorname{ord}_{D'}(2)$。$x_0=C/D$ 的 2-adic 展开最终以周期 $L$ 重复。周期尾巴对应 $\mathbb Z/(2^L-1)$ 中的一个元素，且 $D'\mid 2^L-1$；尾巴在 $T$ 下的演化就是上面的 $r\mapsto 3\cdot2^{-u}r$。"展开有限"（正整数）$\iff$ 尾巴是 $0^\infty$ $\iff D'=1\iff D\mid C$。在自动机语言里，**整数环问题就是"转换器的周期尾巴是否平凡"**，并不比 $D\mid C$ 更弱，也不更强。3 进制展开同理，周期为 $\operatorname{ord}_{D'}(3)$。
- **[inferred]** 2-adic 进位只能读出 $x\bmod 2^a$，3-adic 只能读出 $x\bmod 3^b$，而对环来说两者都由 $w$ 决定（$x_0 \bmod 2^S$ 由前 $S$ 个奇偶位决定）。$\mathbb Z/(2^a3^b)$ 上任何联合不变量 $F$ 都是 $w$ 的函数，所以 $F(w)$ 对假想的 $3x+1$ 环和对 $3x+D$ 缩放环取值相同，后者对所有 $w$ 都存在。结论：仅用 $\{2,3\}$ 处的数据构造的条件**无法通过 scaling filter**，或者说它只能是 $w$ 上的条件，而不是 integrality 条件。
- **[inferred]** 要触及 $p\mid D$，唯一的通道是 $C(w)\bmod p$。$p$ 处的回归映射是平移，没有不动点结构可用，"耦合"只剩下 $C\equiv 0$ 这一个比特。一个非乘积型的 adelic 不变量只有一个自然候选：积公式 $|x|_\infty\prod_p|x|_p=1$。它等价于高度 $H(x_0)=\max(C/g,\,D')$，即"size 加分母"，也不比 $D\mid C$ 多出什么。

### Gaps
- 没有文献给出一个"非乘积型" $\mathbb Z_2\times\mathbb Z_3$ 不变量，能对 $p\mid D$ 处的可整性施加约束。本文认为这类不变量从结构上不存在（见上面的 inferred），但这不是对所有可能构造的形式证明：它只覆盖"不变量是 $w$ 的函数"的情形。

## 问题 3：阿基米德（首位）与 2-adic（末位）的组合

### Takeaway
size 与 Baker 的组合（$\prod(3+1/x_j)=2^S$，下界 $|S\log2-K\log3|$）只依赖比值 $x_j/d$，在缩放 $x\mapsto Dx,\ d\mapsto D$ 下不变。它唯一用到的可整性输入，是"小于 $2^{71}$ 左右的整数都已被计算验证收敛"这一枚举事实。把首位进位和末位进位放在一起，也不会产生乘积恒等式之外的东西。

### Cited Findings
- **[lit]** Simons–de Weger（Acta Arith. 117 (2005) 51–70）用 Baker 型下界加计算排除了 $m$-cycles（$m$ 个局部极小），Hercher 把范围推到 $m\le 91$ — [Hercher, arXiv:2201.00406](https://arxiv.org/abs/2201.00406v2)；[Simons–de Weger 条目](https://geodesic.mathdoc.fr/articles/10.4064/aa117-1-3)。不同来源对原文的界给出 $m\ge 68$ 与 $m\ge 76$ 两种说法，见 [Lagarias 注释书目 II](https://arxiv.org/pdf/math/0608208)，二者有冲突，未逐字核对原文。
- **[lit]** Kari 的思路：乘数的素因子整除基数时，乘法是元胞自动机；在 6 进制下乘 3 和乘 3/2 都是局部、可逆的 CA，这个乘 3 的 CA 改一下就能模拟 Collatz 函数 — [Kari, DLT 2012 (LNCS 7410) 条目](https://research.utu.fi/converis/portal/detail/Publication/21792693?lang=en_US)，[Kari 讲稿](https://www.ci2ma.udec.cl/disco/slides/discoKari.pdf)；Wolfram NKS 也给出了 6 进制下乘 $(3/2)^n$ 的可逆规则 — [NKS p.903](https://wolframscience.com/nksonline/page-903c/)

### Inferences
- **[proven]** 对 $3x+d$ 环有 $\prod_j(3+d/x_j)=2^S$，只依赖 $x_j/d$。$3x+1$ 的假想环 $\{C_j/D\}$ 和 $3x+D$ 的整数环 $\{C_j\}$ 有相同的比值序列，因此任何"大小 + Baker"论证都无法区分两者。可整性只能通过外部输入 $x_{\min}\ge 2^{71}$ 进来，这个输入来自对整数的枚举，本身就是 closure 型的 integrality 内容。
- **[proven]** 在 6 进制 CA 图景中，正整数对应有限构型，有理数 $C/D$ 对应空间上最终周期的构型（周期尾巴）。整数环 $\iff$ 尾巴平凡 $\iff D\mid C$，与问题 2 相同。CA 的局部性（进位不跨越 6 的因子）只是把 2-adic 与 3-adic 的数据装进同一张时空图，没有引入 $p\mid D$ 的信息。
- **[inferred]** 首位数字（实数）与末位数字（2-adic）能耦合的唯一方式，是要求同一个有理数在两处的展开一致。对整数这是"展开有限"，对 $C/D$ 这是"实分数部分 $\{x_j\}=r_j/D$ 与 2-adic 尾巴给出同一个 $r_j$"。两者都归结为 $r_0=0$。

### Gaps
- Kari 原文只读到了摘要和二手描述，没有核实他用 CA 时空图对 Collatz 给出的具体约束形式（2021 年 arXiv:2105.14697 提到 Kari 把它写成时空图约束）。
- Feinstein 的"不可证明"论文（arXiv:math/0312309）依赖"每步奇偶位像随机抽取"的假设。没有找到明确指出其缺陷的公开文献；常见看法是它把启发式随机性当成了形式定理，但这一点没有找到来源 — [arXiv:math/0312309](https://arxiv.org/abs/math/0312309)

## 问题 4：数值检验——能否用某个统计量区分假想环与轨道段？

### Takeaway
**[computed]** 进位密度、$s_2$ 密度、$s_3$ 密度、末尾 1 的游程，这几项在 $3x+D$ 缩放环、$3x+1$ 轨道段（$2^{60}$、$2^{200}$ 附近）和随机整数之间都看不出差别（约 0.50、0.50、1.00、2.0）。唯一明显的差别是平均 $u=S/K$：环约为 $\log_2 3\approx1.585$，下降中的轨道段约为 2。但这是字 $w$ 的属性，假想 $3x+1$ 环与缩放环的这个值完全相同。

### Cited Findings
- **[computed]** `cr1/stats.py` 的结果，列依次为 carry$(x,2x)$/bitlen、$s_2$/bitlen、$s_3$/trit 数、平均 $u$、末尾 1 的个数，每组 40 个样本：
  - $3x+D$ 缩放环，$K=200$：0.497、0.501、0.999、1.585、1.82
  - $3x+1$ 轨道段，$2^{200}$ 附近，$K=200$：0.500、0.505、1.010、1.98、2.00
  - 随机 80 位奇数：0.507、0.514、0.999、—、2.02
  - 实际 $3x+d$ 环（$d\le500$，$K\ge10$，$n=320$）：0.507、0.593、1.115、1.97、1.98。$s_2$ 与 $s_3$ 密度偏高、$u$ 偏大，是小数字效应：元素很小、首位占比大，且 $d/x$ 不可忽略，所以 $S/K>\log_2 3$。
  - $3x-1$ 环 $\{17,25,37,55,41,61,91\}$：$u$ 平均 1.571
  - $2^{60}$、$K=200$ 的轨道段因为下降到 $2^{20}$ 以下全部被过滤掉，没有数据。
- 缩放环末尾 1 的均值是 1.82，比随机的 2.0 低。这同样由字决定：$\sum u=S$ 比较小，而 $x_j$ 的末位由下一个 $u_j$ 决定。

### Inferences
- **[heuristic]** 假想 $3x+1$ 环的元素满足 $x\ge2^{71}$，在 2-adic 下与 $C_j$ 只差一个 2-adic 单位 $D$ 的乘法，因此末位统计相同；首位统计都是 Benford 型的"随机"。两者唯一的区别是 $D\mid C$ 这一个同余条件，任何局部数字统计都看不到它。
- **[inferred]** 统计量要能分开两者，必须对全局数字串的"有限性/尾巴"敏感，而这恰好就是 $D\mid C$（问题 2）。

### Gaps
- 没有对 $K$ 达到 $10^{10}$ 量级（实际假想环的规模）的字做抽样，计算上不可行；样本只覆盖 $K\le200$。

## 问题 5：文献综述（进位 / 自动机 / 2-adic 表述）

### Takeaway
现有的进位与自动机工作（Stérin–Woods、Kari、Wolfram、Bernstein–Lagarias、Rozier）都只是**重写**了映射，或者把环问题重述为可达性或周期性问题，没有一项给出能排除非平凡环的不变量。它们对有理/2-adic 环的处理，都把"可整性"留成了"展开是否有限或最终为零"。

### Cited Findings
- Stérin–Woods：把 cyclic 猜想在 2-adic 扩展中重述为可达性问题；并构造任意出现在 Collatz 环中的有理数的 2-adic 展开（反向 CQCA）— [arXiv:2007.06979](https://arxiv.org/abs/2007.06979v4)；Stérin 博士论文 [Maynooth](https://mural.maynoothuniversity.ie/id/eprint/19476/1/Tristan%20Sterin%20thesis.pdf)
- Rozier：2-adic 整数与奇偶序列的双射，以及欧氏嵌入 — [arXiv:1805.00133](https://arxiv.org/abs/1805.00133v3)
- Bernstein–Lagarias：共轭映射 $\Phi$，在 $\mathbb Z/2^n$ 上诱导置换；周期性猜想未解决 — [PDF](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)
- Kari、Wolfram：6 进制下的可逆 CA — [Kari](https://research.utu.fi/converis/portal/detail/Publication/21792693?lang=en_US)，[NKS](https://wolframscience.com/nksonline/page-903c/)
- Feinstein：声称"不可证明"，依赖随机性假设 — [arXiv:math/0312309](https://arxiv.org/abs/math/0312309)
- Hercher：不存在 $m\le91$ 的 $m$-cycle — [arXiv:2201.00406](https://arxiv.org/abs/2201.00406v2)

### Inferences
- **[inferred] 二分法再次成立：**
  - 进位或自动机条件如果是局部的（有限窗口），就被 closure filter 和 scaling filter 挡住；
  - 如果是全局的（尾巴平凡、展开有限），就**等价于** $D\mid C$；
  - 如果再与 size 组合，就是 Baker/Simons–de Weger 型论证，可整性只通过枚举下界进入。

  这与 memory 中"七方法二分法"的结论一致。
- 唯一可能有用的方向，是研究 $\operatorname{ord}_{D'}(2)$ 的尾巴周期 $L$ 与字结构之间的关系，例如证明对平衡字 $r_0\ne0$。但这正是"$D\nmid C$"本身，只是换了一种说法。

### Gaps
- Lagarias 注释书目中可能还有"carries"条目，本次没有逐条检索（工具调用数有限）。
- 1907.00775 与 Colussi（arXiv:1703.03918）只读了检索摘要，没有核实其中是否有关于环的结论。
