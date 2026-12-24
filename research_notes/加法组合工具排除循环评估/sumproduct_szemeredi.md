# 和积定理、Erdős–Szemerédi 与 Szemerédi 定理能否作为"第三种整数性用法"排除 3x+1 循环

记号沿用 [七种方法/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/report.md)：字 $w=(u_1,\dots,u_K)$，$S=\sum u_i$，$D=2^S-3^K$，$C(w)=\sum_{i<K}3^{K-1-i}2^{s_i}$，长度类 $(S,K)$ 的字数 $N=\binom{S-1}{K-1}$。循环集 $X=\{x_1,\dots,x_K\}$ 满足 $3x_j+1=2^{u_j}x_{j+1}$。【证】=有完整证明（自证或经典定理），【算】=有范围的精确计算，【猜】=启发式。

计算脚本与输出（`python -I` 运行）：
- `C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/ac2/sp_cycles.py`，输出 `sp_cycles_out.txt`（143 条真实循环的 $|X+X|,|X\cdot X|,|X-X|$、最长 AP、共点直线统计；对照组为 3x+1 的轨道片段；伸缩检验）。
- `C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/ac2/parseval_l1.py`，输出 `parseval_out.txt`（对 7 个长度类、所有 $h \bmod M$ 精确计算 $\hat S(h)=\sum_w e(hC(w)/M)$，$M=D$ 及 $D$ 的素因子）。

---

## 问题一：文献中是否已有人用和积 / Szemerédi 类工具处理 Collatz 循环？

### Takeaway
在本轮检索范围内没有找到任何把和积定理、Erdős–Szemerédi 或 Szemerédi/Green–Tao 应用于 Collatz 循环的工作。最接近的是 Tao 2019 的 Fourier 衰减方法，但它针对的是 3-adic 模数上的 Syracuse 随机变量，结论是"几乎所有轨道"，对循环（零测度对象）没有说明。

### Cited Findings
- 检索"sum-product Collatz cycles exponential sums"只返回一般性的循环文献（Hercher 的 $m\le91$、Gupta 的广义序列与指数丢番图方程、若干预印本），没有和积方法的应用 — [Hercher, arXiv:2201.00406](https://arxiv.org/pdf/2201.00406)；[On Cycles of Generalized Collatz Sequences](https://ar5iv.labs.arxiv.org/html/2008.11103)
- 检索"Collatz additive combinatorics arithmetic progressions sum-product"只返回 Tao 2019 及其报道，未见加法组合进路 — [Quanta 2019](https://www.quantamagazine.org/mathematician-terence-tao-and-the-collatz-conjecture-20191211/)；[Tao, Forum Math. Pi](https://cambridge.org/core/services/aop-cambridge-core/content/view/1008CC2DF91AF87F66D190C5E01C907F/S2050508622000087a.pdf/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values.pdf)
- Tao 的关键估计是：3-adic 循环群上一个偏斜随机游走的特征函数在高频处的估计，方法是研究二维更新过程与每个频率对应的三角形并集之间的相互作用；结论是对任意 $f(N)\to\infty$，几乎所有 $N$（对数密度意义下）有 $\mathrm{Col_{min}}(N)\le f(N)$。摘要页没有提到周期轨道 — [Tao, arXiv:1909.03562](https://arxiv.org/abs/1909.03562)
- 此前笔记已记录：Tao 本人指出把结论加强为"被常数界住"几乎和完整猜想一样难；$3x+5$ 有 6 个吸引子各占正比例，仍满足 Tao 型结论 — [七种方法/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/report.md)

### Inferences
- Tao 的特征函数 $\mathbb E\,e(\xi\,\mathrm{Syrac}(\mathbb Z/3^n)/3^n)$ 与本问题的 $\hat S(h)=\sum_w e(hC(w)/D)$ **同形**：都是 $\sum_i 3^{\cdot}2^{\pm s_i}$ 在某个模数上的相位和。区别在于 Tao 的模数 $3^n$ 与 2 的幂无关，而循环的模数 $D=2^S-3^K$ 正是 2 与 3 的关系所在。并且 Tao 用的是 $L^\infty$（逐点衰减）估计去证**分布**结论，不证逐点结论。问题四说明这一差别对循环是致命的。【推】
- 文献空白本身是一个信号：加法组合学派的主要人物（Bourgain、Tao、Green）都熟悉 Collatz，却没有出现这种应用。这与下文的结构性原因一致。【猜】

### Gaps
- 检索只用了 3 组英文关键词，未覆盖中文或俄文文献，也没有检索 Lagarias 注释书目 2011 之后的更新。不能排除存在零散的预印本。

---

## 问题二：$\mathbb Z$（或 $\mathbb R$）上的和积理论：Erdős–Szemerédi、Elekes、Solymosi、Chang

### Takeaway
不适用，并且被**标度过滤器 (a)** 逐字击破。实数上的和积不等式都对伸缩 $X\mapsto\lambda X$ 不变，而 3x+1 的有理循环 $X/d$ 与 $3x+d$ 的整数循环 $X$ 有完全相同的 $|X+X|$、$|X\cdot X|$。更根本的是，循环关系 $3X+1\subset2^{\mathbb N}X$ 在 Elekes 的点线框架里只贡献 $K$ 个关联（每个元素一个），恰好是平凡量级；所有和积定理都需要超线性（$\ge K^{1+\delta}$）的巧合才能推出结构。【证】实测上，真实循环和对照组都处在"和集、积集都几乎最大"的一端，与 Erdős–Szemerédi 下界相距甚远，没有矛盾可言。【算】

### Cited Findings
- 当前已发表的实数和积指数：$\max(|A+A|,|AA|)\ge|A|^{4/3+2/1167-o(1)}$（Rudnev–Stevens，Math. Proc. Cambridge 2021）；其后有 $4/3+10/4407$（Cushman）等改进，另有一份未核实的预印本声称 $135/101$ — [Rudnev–Stevens, arXiv:2005.11145](https://arxiv.org/abs/2005.11145)；[arXiv:2609.25711（未核实）](https://arxiv.org/pdf/2609.25711)
- Elekes 线引理：若 $m$ 条直线在网格 $A\times B$ 上各含 $\ge c_1n$ 个点，且其中没有 $c_2n$ 条平行或共点，则 $m<C\,n$。结构定理的另一面是：大量富线必含大的平行族或共点族；平行与共点对应 $\mathrm{Aff}(\mathbb R)$ 中的陪集族 — [arXiv:2110.09692](https://ar5iv.labs.arxiv.org/html/2110.09692)；[Electron. J. Combin. 32(1) P37](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i1p37/pdf)
- Elekes 最早把 Szemerédi–Trotter 用于和积问题 — [arXiv:2110.09692](https://ar5iv.labs.arxiv.org/html/2110.09692)

### 本轮自证与计算

**命题 2.1（伸缩不变性 ⇒ 过滤器 (a)）【证】。** 设 $w$ 是非平凡字，$d=c(w)=D/\gcd(D,C)$。3x+1 沿 $w$ 的有理循环 $X_{\mathbb Q}=\{C(\sigma^jw)/D\}$ 满足 $3X_{\mathbb Q}+1\subset2^{\mathbb N}X_{\mathbb Q}$，而 $X_d=dX_{\mathbb Q}$ 是 $3x+d$ 的**整数**循环。$|A+A|,|AA|,|A-A|$、加法/乘法能量、最长 AP 长度都在 $A\mapsto dA$ 下不变。所以任何只用这些量的判据，对 $X_{\mathbb Q}$ 和对整数集 $X_d$ 给出同样的结论。【算】$3x+13$ 的 131 循环（$K=15$）与 $X/13$：$(K,|X+X|,|XX|)=(15,107,120)$ 两边相同，并且 $3x+1=2^u x'$ 对 $X/13$ 逐项成立。Chang 的整数和积定理（用到唯一分解）同样只用到"整数性 mod 伸缩"，清分母后对有理数照样成立，因此也逃不过这一条。

**命题 2.2（Elekes 共点结构与平凡能量）【证】。** 点 $(x_j,x_{j+1})\in X\times X$ 落在直线 $y=(3x+1)/2^{u}$ 上，所有这些直线**共点于** $(-\tfrac13,0)$。等价地，$x_{j+1}=g_j\,(x_j+\tfrac13)$，其中 $g_j=3\cdot2^{-u_j}$。这正是 Elekes 结构定理中的"共点族"情形，即 $X$ 与 $X+\tfrac13$ 之间的乘法关系。但关联总数只有 $K$（一个置换），而 $K\times K$ 网格配 $U$ 条线可以容纳 $\Theta(K\min(U,K))$ 个关联。由此得到的乘法能量下界是
$$E^\times(X,X+\tfrac13)\ \ge\ \sum_u n_u^2\ \ge\ K^2/U,$$
其中 $n_u=\#\{j:u_j=u\}$。这是平凡量级 $K^2$。Balog–Szemerédi–Gowers 需要 $E\ge K^3/L$ 才能推出结构。所以 $3X+1\subset2^{\mathbb N}X$ **不迫使**任何和积结构，也就不可能与 Erdős–Szemerédi 矛盾。

**命题 2.3（单关系敏感性）【证】。** 长度为 $K$ 的轨道片段 $x_1\to\dots\to x_K$（不闭合）满足 $K-1$ 条关系，循环只多一条闭合关系。任何能写成"关联计数 $\ge$ 某个 $K^{1+\delta}$"形式的和积推论，都无法区分 $K$ 与 $K-1$ 个关联，因此对循环成立的和积性质对普通轨道片段同样成立。而轨道片段对每个起点都存在。

**【算】实测（`sp_cycles_out.txt`）。** 共 143 条真实循环：$3x\pm1$、$5x+1$、$181x+1$、$3x+d$（$d\le997$，起点 $\le2\cdot10^4$）以及 $ax+9$（含 F3 的 $a=13,29,61$）。
- 106/143 是加法 Sidon 集（$|X+X|=K(K+1)/2$），135/143 是乘法 Sidon 集。剩下的偏差都很小，并且只出现在元素很小的循环中，例如 $3x+17$ 的 $K=18$ 循环 $|X+X|=99$（$K(K+1)/2=171$）、$3x+31$ 的 $K=12$ 循环有 4 项 AP。
- 共点直线条数 $U\le7$，最富的一条线上有约 $K/2$ 个点，$\sum n_u^2\approx K^2/2$。例如 $3x+29$ 的 $K=41$ 循环：$U=5$，最富线 28 点，$\sum n_u^2=851\ll K^3=68921$。
- 对照组：3x+1 从 $[10^{12},10^{13}]$ 随机起点出发、长度 $K=5..70$ 的轨道片段（非循环）。$K\le40$ 时 100% 同时是加法和乘法 Sidon 集；$K=70$ 时为 33/41 和 41/41。循环与非循环在这些统计量上无法区分。
- 障碍循环（$5x+1$、$181x+1$、$3x-1$ 的 $\{5,7\}$ 与 17 循环、F3）全部是 Sidon 集，与"3x+1 的假想循环"无法区分。

### Inferences
- 判决：**不适用**。被**标度过滤器 (a)**（命题 2.1）击破，也被乘数过滤器 (c) 和符号过滤器 (b) 击破：和积量对 $a$ 和 $\operatorname{sign}c$ 都不敏感，$5x+1$、$3x-1$ 的循环在统计上与 $3x+d$ 的循环相同。更深层的原因是命题 2.2 和 2.3：循环关系是**稀疏**的（$K$ 个关联），而和积理论只对**稠密**的巧合（$K^{1+\delta}$）起作用。【证】
- 唯一有结构的对象是共点中心 $-\tfrac13=-c/a$。它把"+1"变成了乘法的平移中心，但这个中心同样在伸缩下协变（$-d/3$），没有带来新的整数性信息。【证】

### Gaps
- 没有核验 Chang 定理在 $\mathbb Q$ 上的原文表述，只用了"清分母"这一初等推理。

---

## 问题三：Szemerédi 定理 / Green–Tao（等差数列）

### Takeaway
不适用。理由有两层。第一，假想循环集在 $[x_{\min},x_{\max}]$ 中的密度至多 $K/(x_{\max}-x_{\min})$，而 $x_{\min}\ge2^{71}$ 远大于目前所知的任何可用密度阈值。Szemerédi 定理没有前提可用。第二，即使能得到 AP，也推不出矛盾，因为真实循环中本来就含 3 项、4 项 AP，"循环不含 $k$-AP"不是循环的必要条件。并且 AP 长度在伸缩下不变，所以又被过滤器 (a) 击破。【证+算】

### Cited Findings
- （本问题主要靠自证和计算；Szemerédi/Green–Tao 的表述属于经典结果，本轮没有另行检索原文。）验证界 $x_{\min}\ge2^{71}$ — [Barina 2025，经七种方法报告转引](https://link.springer.com/article/10.1007/s11227-025-07337-0)

### 本轮计算
- 【算】143 条真实循环中最长 AP 为 4（$3x+31$ 的 $K=12$ 循环，最小元 13），多条循环有 3 项 AP（$3x+13$ 的 131 循环、$3x+11$、$3x+17$、$3x+23$ 等）。由命题 2.1，$X/31$ 是 3x+1 的有理循环并含 4 项 AP，所以"无 4-AP"不是循环的必要条件。
- 【算】3x+1 的大起点轨道片段中，$K\le40$ 时最长 AP 恒为 2，$K=70$ 时出现 3。AP 结构与"是否闭合成循环"无关。

### Inferences
- 判决：**不适用**。Szemerédi 方向（"稠密 ⇒ 有 AP"）缺前提，因为循环集是零密度的稀疏集。反方向（"循环 ⇒ 无/有 AP"）没有任何结构性理由，并被真实的 $3x+d$ 循环（过滤器 (a)）直接否定。Green–Tao 只涉及素数和它的稠密子集，而循环元素没有理由是素数。【证】
- 把 Szemerédi 用在"轨道"上（例如寻找轨道里的 AP）属于轨道的统计性质，Tao 型结论已经说明这类结论与有限多个循环相容。【推】

### Gaps
- 没有检索"Collatz 轨道中的等差数列"这一具体方向的文献。

---

## 问题四：有限域和积 / BGK 指数和能否打破 Parseval 屏障

### Takeaway
不能，而且这一点可以精确证明。对任意模数 $M$（$M=D$ 或 $p\mid D$），用三角不等式界住 Fourier 误差项，得到的界**恒** $\ge1-N/M$，恰好等于证明"计数 $=0$"所需的阈值。所以**任何质量的逐点指数和界都不够**，BGK 也不例外。更糟的是，逐点上界越好，这个 $L^1$ 下界越大。【证】数值上，$\hat S(h)$ 对典型的 $h$ 已经是平方根抵消（$\mathrm{rms}/\sqrt N\approx1$），逐点最大值只有 $0.14N$–$0.37N$，但 $L^1$ 误差界仍然约为 $\sqrt N$，比阈值大两三个数量级。【算】BGK 和 Glibichuk–Konyagin 在这里真正能证明的，是**存在**性方向：当 $N\gg p$ 时，$p\mid C$ 的字确实存在。这和群论"站在构造一边"的结论一致。

### Cited Findings
- BGK 定理：对固定 $\alpha>0$ 存在 $\beta(\alpha)>0$，使得若乘法子群 $H\le\mathbb F_p^*$ 满足 $|H|>p^\alpha$，则 $\max_{a\ne0}|\sum_{x\in H}e(ax/p)|\le p^{-\beta}|H|$。证明用加法组合（和积现象），并顺带给出 Bourgain–Katz–Tao 定理的一个证明 — [Kurlberg 讲义](https://people.kth.se/%7Ekurlberg/eprints/short_expsum.pdf)；[Kowalski, arXiv:2401.04756](https://arxiv.org/abs/2401.04756v1)
- BGK 之前，这一估计只在 $|H|>p^{1/4+\varepsilon}$（Konyagin）时已知 — [Kurlberg, arXiv:0705.4573](https://arxiv.org/pdf/0705.4573)
- Bourgain–Glibichuk 推广到任意有限域，附加条件是 $H$ 不能大部分落在子域的乘法平移中 — [检索摘要，Bourgain–Glibichuk 2011](https://katalog.lib.cas.cz/KNAV/EdsRecord/edsair,edsair.doi...........86938e9fdcd3495cfda4f63dea686daa)
- Glibichuk–Konyagin：存在常数 $C$，使得对任意 $\delta>0$、素数 $p$ 及 $|H|>p^\delta$ 的子群 $H$，有 $N'H=\mathbb Z_p$，其中 $N'\le C^{1/\delta}$（OCR 文本，需核对原文）— [Glibichuk–Konyagin, arXiv:math/0702729](https://arxiv.org/abs/math/0702729)
- 和积现象在 $\mathbb F_p$ 中的综述 — [arXiv:0904.2075](https://arxiv.org/pdf/0904.2075)
- 更新的子群/区间指数和估计 — [Di Benedetto et al., arXiv:2003.06165](https://arxiv.org/pdf/2003.06165)

### 本轮自证：$L^1$ 屏障引理

设 $W$ 是长度类 $(S,K)$ 的字集，$|W|=N$，$\hat S(h)=\sum_{w\in W}e(hC(w)/M)$，计数
$$Z_M=\#\{w:\ M\mid C(w)\}=\frac NM+E,\qquad E=\frac1M\sum_{h\ne0}\hat S(h).$$

**引理 4.1【证】。** $\displaystyle \frac1M\sum_{h\ne0}|\hat S(h)|\ \ge\ 1-\frac NM.$

*证明.* 由 Parseval，$\sum_{h\bmod M}|\hat S(h)|^2=M\cdot\#\{(w,w'):C(w)\equiv C(w')\}\ge MN$，所以 $\sum_{h\ne0}|\hat S|^2\ge MN-N^2=N(M-N)$。又 $|\hat S(h)|\le N$，于是 $\sum_{h\ne0}|\hat S|\ge\sum_{h\ne0}|\hat S|^2/\max_{h\ne0}|\hat S|\ge N(M-N)/N=M-N$。∎

**推论 4.2【证】。** 要用 $Z_M\le N/M+\frac1M\sum_{h\ne0}|\hat S(h)|$ 推出 $Z_M=0$，需要右端 $<1$，即 $L^1$ 误差 $<1-N/M$，这与引理 4.1 矛盾。所以**任何**通过三角不等式（逐 $h$ 取绝对值）的论证都不能证明 $Z_M=0$，不论逐点界多强。若逐点界改进为 $\max_{h\ne0}|\hat S|\le\eta N$，下界反而变成 $(1-N/M)/\eta$，更远离目标。$M=D$ 与 $M=p\mid D$ 都适用。当 $N<M$（Parseval 屏障的情形）时，主项 $N/M<1$，证明"计数为 0"等价于证明误差恰好等于 $-N/M$，这需要相位的精确相消，也就是 $\mathbf 1_{M\mid C}$ 本身。

**补充：为何 BGK 甚至无法直接套用【证】。** (i) $\hat S(h)$ 不是子群和，而是路径和 $\sum_{0<s_1<\dots<s_{K-1}<S}\prod_i e(h\,3^{K-1-i}2^{s_i}/M)$，单调约束破坏了乘积结构，所以 BGK（以及多线性指数和）不能直接因子分解。(ii) 当 $p\nmid D$ 时，每个字的有理循环 $X_{\mathbb Q}$ 都能约化到 $\mathbb F_p$，并在那里满足 $3X+1\subset\langle2\rangle X$。所以 $\mathbb F_p$ 上关于这一构形的任何和积陈述，对每个字都成立，没有排除力。信息只存在于 $p\mid D$ 处，而那里恰好就是上面的计数问题。(iii) BGK 要求 $|\langle2,3\rangle\bmod p|>p^\alpha$；对一切 $p\mid D$ 一致成立的这种下界，本轮没有找到。

### 本轮计算（`parseval_out.txt`，对全部 $h\bmod M$ 精确计算，并用穷举复核计数）

| $(S,K)$ | $D$ | $N$ | $M$ | $Z_M$ | $L^1$ 误差 | $1-N/M$ | $\max_{h\ne0}\lvert\hat S\rvert/N$ | $\mathrm{rms}/\sqrt N$ |
|---|---|---|---|---|---|---|---|---|
| (8,5) | 13 | 35 | 13 | 0 | 4.35 | −1.69 | 0.229 | 0.84 |
| (12,7) | 23·83 | 462 | 1909 | 0 | 15.86 | 0.758 | 0.372 | 0.98 |
| (12,7) | | | 23 | 14 | 16.18 | — | 0.062 | 0.87 |
| (13,8) | 7·233 | 792 | 1631 | 0 | 20.10 | 0.514 | 0.235 | 0.94 |
| (16,10) | 13·499 | 5005 | 6487 | 0 | 48.88 | 0.229 | 0.188 | 1.00 |
| (16,10) | | | 499 | 35 | 58.19 | — | 0.106 | 1.31 |
| (18,11) | 11·7727 | 19448 | 84997 | 0 | 92.08 | 0.771 | 0.226 | 0.97 |
| (21,13) | 502829（素数） | 125970 | 502829 | 0 | 222.7 | 0.750 | 0.209 | 0.98 |
| (24,15) | 13·186793 | 817190 | 2428309 | 0 | 540.8 | 0.664 | 0.144 | 0.99 |
| (24,15) | | | 186793 | 50 | 548.8 | — | 0.056 | 1.12 |

读法：
- $L^1$ 误差约为 $\sqrt N$（222.7 对 $\sqrt{125970}=355$），比阈值 $1-N/M<1$ 大两三个数量级。引理 4.1 在所有情形中都成立，而且远未取等。
- 典型 $h$ 已经是**平方根抵消**（$\mathrm{rms}/\sqrt N\approx1$），即 BGK 型估计能期望的最好情形。即便如此，三角不等式也毫无用处。
- 单个素因子上的计数 $Z_p$ 都是**正的**（$p=23$：14 个字；$p=499$：35 个；$p=186793$：50 个，而 $N/p\approx4.4$）。所以只看一个 $p\mid D$ 的筛法不能排除，必须用完整的 $D$。这与"每个字都有见证素数、但没有规范选择"的已知结论一致。$(24,15)$ 正是 $3x+13$ 的 131 循环所在的类：$13\cdot186793=D$。
- $(8,5)$ 中 $N/D=2.69>1$，计数却是 0。这里的排除来自 $C(w)$ 的具体值，不来自任何分布论证。

### Inferences
- 判决：**不适用**（作为排除工具）。被 **Parseval 屏障 (d)** 精确击破，由引理 4.1 和推论 4.2 给出，是证明而不是启发式。BGK 改善的是 $\max|\hat S|$，而推论 4.2 说明这个量的任何改善都无济于事。【证】
- **可用的部分**：BGK 与 Glibichuk–Konyagin 给出 $C(w)\bmod p$ 在 $N\ge p^{1+\varepsilon}$ 时的等分布，从而证明 $p\mid C$ 的字**存在**。它们站在"构造循环"的一边，与 Holden 用原根构造 $3x+d$ 循环同属一侧。对 3x+1 而言，这只能解释为什么局部（单素数）障碍不存在。【推】
- 若想绕过引理 4.1，唯一的出路是不取绝对值，利用不同 $h$ 之间相位的**相关性**（例如 $\hat S(2h)$ 与 $\hat S(h)$ 之间由轮换恒等式 $2^{u_1}C(\sigma w)=3C(w)+D$ 带来的关系）。但所有 $h$ 的相位信息合起来就是 $\mathbf 1_{D\mid C}$，等价于原问题。这落在"等价的一侧"。【推】

### Gaps
- 没有找到"$|\langle2,3\rangle\bmod p|\ge p^\alpha$ 对一切 $p\mid2^S-3^K$ 成立"的文献结果，所以 BGK 在本问题上连前提是否满足都不确定。
- Bourgain 的多线性指数和估计是否能处理单调路径约束，本轮没有检索原文。
- 计算只覆盖 $S\le24$；$N>D$ 的收敛分母类（例如 $(27,17)$，$N=5311735>D=5077565$）因内存限制没有做全 $h$ 计算。引理 4.1 在那里依然成立，但主项 $N/D>1$，问题的性质不同。

---

## 总判决

### Takeaway
三种工具都**不能**提供"第三种整数性用法"。整数 / 实数上的和积与 AP 定理对伸缩不变，因此被标度过滤器 (a) 击破；循环关系本身也只是 $K$ 个稀疏关联，触发不了任何和积结构定理。有限域上的和积 / BGK 指数和被 Parseval 屏障 (d) 精确击破（引理 4.1），只能为存在性服务。

### Cited Findings
- 见以上各节。

### Inferences

| 工具 | 具体表述 | 判决 | 能给出什么 | 被哪个过滤器击破 | 标记 |
|---|---|---|---|---|---|
| Erdős–Szemerédi / Solymosi / Rudnev–Stevens（$\mathbb R$） | $\max(\lvert X+X\rvert,\lvert XX\rvert)\ge K^{4/3+c}$ | 不适用 | 无：循环集实测几乎是双向 Sidon 集，下界自动满足 | (a) 伸缩不变；(b)(c) 统计上无法区分 | 证+算 |
| Elekes 点线 / Szemerédi–Trotter | $K$ 个点在 $U$ 条共点于 $(-\tfrac13,0)$ 的线上 | 不适用 | 只给 $E^\times(X,X+\tfrac13)\ge K^2/U$，平凡量级 | 稀疏性（命题 2.2、2.3）；(a) | 证+算 |
| Chang（$\mathbb Z$，用唯一分解） | $\lvert XX\rvert$ 小 ⇒ $\lvert hX\rvert$ 大 | 不适用 | 前提 $\lvert XX\rvert\le L\lvert X\rvert$ 不成立 | (a)：清分母后对 $\mathbb Q$ 成立 | 证 |
| Szemerédi / Kelley–Meka / Green–Tao | 稠密 ⇒ AP | 不适用 | 无：循环集零密度 | (a)：真实循环含 3-、4-AP，AP 长度伸缩不变 | 证+算 |
| BKT / BGK / Glibichuk–Konyagin（$\mathbb F_p$，$p\mid D$） | $\max_{h\ne0}\lvert\hat S(h)\rvert\le N p^{-\beta}$ | 不适用（排除）/ 部分可用（存在性） | $N\gg p$ 时 $p\mid C$ 的字存在 | (d)：引理 4.1，$L^1$ 误差 $\ge1-N/M$ | 证+算 |
| Tao 型 3-adic Fourier 衰减 | 特征函数高频衰减 | 不适用 | "几乎所有轨道"的分布结论 | (d) 与"有限多个循环相容" | 推 |

- 统一原因【证】：和积理论只对**稠密的巧合**（关联数 $\ge K^{1+\delta}$、能量 $\ge K^3/L$）给出结构，而循环关系是**一个置换**，只有 $K$ 个关联，只比普通轨道片段多一条。它能被利用的唯一途径是逐点、精确地检验 $D\mid C$，这又回到"等价的一侧"。指数和方法则受引理 4.1 约束：对 $N<D$ 的类，三角不等式在原理上就不可能证明计数为 0。
- 正面副产品：引理 4.1 是 Parseval 屏障的一个**精确**形式，可以作为今后筛选判据的第四道过滤器。凡是"对每个 $h$ 逐点估计 $\hat S(h)$ 再求和"的论证，都可以立即判为不可行，无需再测试障碍循环。【证】

### Gaps
- "第三种整数性用法"是否存在，本轮没有给出否定性定理，只说明了这三类工具不是。剩下未被排除的方向只有一个：利用 $\hat S(h)$ 在不同 $h$ 之间的**相位相关**，而不取绝对值。但本轮的推断是，它在信息上等价于 $D\mid C$。
