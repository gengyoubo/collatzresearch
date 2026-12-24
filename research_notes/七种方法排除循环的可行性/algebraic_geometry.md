# 代数几何 / 丢番图几何方法（整点、S-单位方程、abc、Vojta）能否排除 3x+1 非平凡循环

标记：【证】有证明（经典定理或本笔记自证），【算】有计算并写明范围，【猜】启发式或猜想，【推】本笔记的推断。
记号：$T(n)=an+c$（奇）/ $n/2$（偶）。循环有 $K$ 个奇元素、间隔 $u_i$、$S=\sum u_i$、$s_0=0$、$s_i=u_1+\dots+u_i$。$D=2^S-a^K$，$C_a(w)=\sum_{i<K}a^{K-1-i}2^{s_i}$，$xD=cC_a(w)$。本原加数 $c(w)=D/\gcd(D,C_a(w))$。三层：a 层＝乘数（簇的系数），b 层＝符号 $\operatorname{sign}D$（实位置），c 层＝加数 $c$（$p\mid D$ 处的整性）。
脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/m7c/abcq.py`（abc 质量、F3、3x+1 所需质量），`.../m7c/gcdratio.py` 及同目录内联脚本（$a=3$ 本原字的 $\log c(w)/\log D$ 最小值）。

**总判决：部分可行，但对 3x+1 没有新东西。** 固定 $K$ 时有限性是初等的（不需要几何）；固定 $K$、$a$ 可变时，几何方法给出"例外集＝代数族"的结构，与 F3 吻合，这一块真正有用。对 3x+1 本身，所有现成的丢番图几何定理（ESS、子空间、Levin gcd、Vojta）的常数和例外集都依赖维数 $K$，而 3x+1 需要对 $K$ 一致。abc 用在 $3^K+D=2^S$ 上**严格弱于** Baker；用在 $Dx=C$ 上要 $K+2$ 项，$n$-项 abc 的指数随项数增长，失效。Vojta 的局部高度只看 $|\cdot|_v$，看不见 b 层的符号，所以任何 sign-blind 的整点不等式都会被 $3x+1$ 的负循环（$-5$、$-17$，即 $3x-1$ 循环）击破；加上符号以后，"所需不等式"逐字等价于原问题。

---

## 问题 1：固定 $K$ 的循环方程作为 S-单位方程 / 整点问题——ESS、子空间、Thue–Mahler、Baker 能给什么？对 $K$ 一致时哪里失效？

### Takeaway
对 $a=3$，固定 $K$ 的有限性是初等的（Böhm–Sontacchi 1978），Baker 给出有效的多项式界 $x_{\min}\ll |d|K^{C}$（Belaga–Mignotte 1998、Belaga 2003）。循环方程本身**不是** S-单位方程（未知数 $x$ 不是单位），S-单位理论只在"$a$ 可变"或"gcd 形式"下有用，而它的所有界都依赖项数 $n\approx 2K$，因而对 $K$ 不一致。

### Cited Findings
- 固定奇长 $k$ 时，$3x+d$ 的循环个数有限（Kaneda 推论 2.3）；Kaneda 指出这一有限性最早由 Böhm–Sontacchi 1978 得到（Atti Accad. Naz. Lincei 64, 260–264）—— [Kaneda, Two remarks on the Collatz cycle conjecture, arXiv:1010.6206](https://arxiv.org/pdf/1010.6206)
- Kaneda 定理 2.1(b)：最小元 $a_{\min}<|d|k^{C+1}/3$，其中 $C$ 来自 Baker 定理给出的 $1-2^{S}/3^{k}>k^{-C}$；推论 2.4(b)（Belaga–Mignotte）：$a_{\max}<|d|k^{C}(3/2)^k$。Kaneda 的 Remark 2.2 明确说明：估计的精度"高度依赖于 $\log2,\log3$ 线性组合的丢番图逼近精度" —— [Kaneda arXiv:1010.6206](https://arxiv.org/pdf/1010.6206)
- Belaga 2003 给出固定奇长下 perigee 与 $3x+d$ 循环个数的有效多项式上界 —— [Belaga, Acta Arith. 106 (2003) 197–206](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/106/2/82606/effective-polynomial-upper-bounds-to-perigees-and-numbers-of-3x-d-cycles-of-a-given-oddlength)
- Belaga–Mignotte 1998 用线性对数形式把 3x+1 嵌入 3x+d —— [Belaga–Mignotte, Exp. Math. 7](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)（引自上一轮报告，本轮未重读原文）
- Evertse–Schlickewei–Schmidt：$a_1x_1+\dots+a_nx_n=1$、$x_i$ 属于秩 $r$ 的乘法群时，非退化解（无真子和为零）的个数有一个只依赖 $n$ 和 $r$ 的显式上界 —— [ESS, Ann. of Math. 155 (2002) 807–836](https://annals.math.princeton.edu/2002/155-3/p04)。界的具体形式：我记得是 $\exp((6n)^{3n}(r+1))$，但一次检索的转述写成 $\exp((6n)^{4n(r+1)})$ —— [Evertse 讲义](https://pub.math.leidenuniv.nl/%7Eevertsejh/00-equation.pdf)。本轮没有读到原文，**形式未核实**；不论哪种，都是 $n$ 的超指数。
- Levin 2019：在 S-单位处取值的多变量多项式的 gcd 上界，推广了 Bugeaud–Corvaja–Zannier、Corvaja–Zannier，并证明了环面 blowup 上 Vojta 猜想的特殊情形；主要工具是 Schmidt 子空间定理 —— [Levin, Invent. Math. 215 (2019) 493–533，摘要转述](https://academicnewsletter.sufe.edu.cn/info/451820)；背景是 Silverman 的"Vojta for blowups ⇒ 广义 gcd" —— [Silverman, arXiv:math/0407415](https://arxiv.org/abs/math/0407415)

### Inferences
- 【证】$a=3$、固定 $K$ 时有限性不需要任何几何。由乘积恒等式 $2^S=\prod_j(3+1/x_j)\le4^K$ 得 $S\le2K$，所以字只有有限多个，每个字至多一个循环。Baker 的作用是把 $x_{\min}$ 的界从 $K3^K/(3D)$ 降到 $K^{C+1}$；这就是 Steiner→Simons–de Weger→Hercher 链（$m\le91$）的核心。
- 【推】循环方程 $x(2^S-3^K)=\sum3^{K-1-i}2^{s_i}$ 中 $x$ 是任意整数，不是 S-单位，所以它**不是**单位方程，ESS 的解数界不能直接计数循环。能把它变成单位理论问题的只有 gcd 形式：令 $y_i=2^{u_i}\in\Gamma=\langle2\rangle$，则"存在 $3x+c$ 循环" ⇔ $D(y)/c\mid C(y)$ ⇔ $\log\gcd(D(y),C(y))\ge h(y)-\log|c|-O(K)$。这正是 Levin 定理的对象。固定 $K$ 时 Levin 给出：除去一个 Zariski 闭集（子环面平移的有限并）外，$\log\gcd\le\varepsilon h(y)+C_{K,\varepsilon}$。但 $a=3$ 时固定 $K$ 本来就有限，所以 Levin 只在 $a$ 可变时有新内容（见问题 3）。
- 【推】对 $K$ 一致时失效的三个具体原因：(i) 项数 $n=2K$（$K$ 个 $C$ 项加 $x2^S$、$x3^K$）随 $K$ 增长，ESS 界是 $n$ 的超指数，Levin 的常数和例外集依赖 $n$ 且不可计算；(ii) 例外集随维数变化，每个维数都有新的"代数族"（项目 G2-GCD 笔记中的分圆块字、Aurifeuillean 块字、telescoping 族）；(iii) 退化解（真子和为零）在循环问题中对应的是周期字和块结构，恰好是 gcd 变大的来源。
- 【推】$a$ 可变、$K$ 固定、$c=\pm1$ 时，纯部分（$D\mid c$）是广义 Ramanujan–Nagell（$K=2$）或 Thue 方程 $a^K-2^rZ^K=-d$（$K\ge3$），Thue–Mahler 给出有限性（上一轮报告已证）；混合部分不是单位方程，没有现成定理。

### Gaps
- ESS 界的精确形式（$3n$ 还是 $4n(r+1)$）没有读到原文核实。
- Böhm–Sontacchi 1978、Brox 2000 原文都没有读到。检索未找到 Brox 2000 的内容，任务中提到的"Brox 2000 有限性"本轮**无法核实**。
- Belaga–Mignotte 1998 中 Baker 常数 $C$ 的数值没有取得；Hercher 用的是 Rhin 型显式界，具体常数本笔记不引用。

---

## 问题 2：abc / Vojta 对 3x+1 循环到底推出什么？

### Takeaway
即使 abc 已证，用在 $3^K+D=2^S$ 上只得到 $D\gg 2^{S(1-\varepsilon)}$，从而 $x_{\min}\ll K\,3^{\varepsilon K}$，**比 Baker 的 $K^{C}$ 还弱**。Rozier 证明 abc 只对"只有一个偶项"的序列有用（三项关系），对一般循环字要 $K+2$ 项，$n$-项 abc 的指数 $2n-5$ 随项数增长，无用（Kaneda 尝试失败）。Vojta 即使成立，其常数和例外集也依赖维数 $K$，不能处理 3x+1 所需的 $K\to\infty$。

### Cited Findings
- Rozier 定理 2.1：假设 abc，对每个 $\varepsilon>0$，存在 $K(\varepsilon)$ 使长度 $j$、"除一项外全奇"的序列的首项 $n\ge K(\varepsilon)2^{(1-\varepsilon)j}$。证明的关键是这类序列只给一个三项关系 $1+3^kA=2^{j-k}B$，然后对它用 abc —— [Rozier, Are the Collatz and abc conjectures related?, arXiv:2306.15284v2, Exp. Math.](https://arxiv.org/pdf/2306.15284)
- Rozier 指出，此前 Collatz 与 abc 之间"文献中显然没有直接关系"，并提到 Kaneda 尝试过用 $n$-猜想 —— [Rozier arXiv:2306.15284](https://arxiv.org/pdf/2306.15284)
- Kaneda：作者尝试从 Browkin–Brzeziński 的 $n$-项 abc 猜想推出循环结论，"没有成功" —— [Kaneda arXiv:1010.6206 §4](https://arxiv.org/pdf/1010.6206)；$n$-猜想见 Browkin–Brzeziński, Math. Comp. 62 (1994) 931–939（引自 Kaneda 参考文献 [5]）
- Vojta 猜想（Wikipedia 表述）：$\sum_{v\in S}\lambda_{D,v}(P)+h_{K_X}(P)\le\varepsilon h_H(P)+C$，对 Zariski 开集 $U$ 中的 $P$ 成立；常数 $C$ 和 $U$ 都依赖簇 —— [Wikipedia: Vojta's conjecture](https://en.wikipedia.org/wiki/Vojta%27s_conjecture)
- 状态（截至 2026-12）：Wikipedia 称 OpenAI 于 2026-12-12 公布 Lean 形式化的 Vojta 证明，Sutherland 于 12-15 核验；Alpöge 等的另一份形式化也经 Sutherland 核验；两者都还在等待"是否忠实刻画了问题陈述"的确认 —— [Wikipedia: Vojta's conjecture](https://en.wikipedia.org/wiki/Vojta%27s_conjecture)。**来源冲突：** 12-07 公布的 Alpöge 41 个 Lean 文件中主定理全是 `sorry` —— [xenospectrum](https://xenospectrum.com/en/alpoge-abc-vojta-lean-statements/)、[DataCamp](https://www.datacamp.com/blog/abc-and-vojta-conjectures-claudes-new-proof-claims)。两者可能指不同版本（12-07 的声明文件 vs 12-13～16 带时间戳的版本），本轮未能确认。abc 的 Lean 检验状态见项目记忆（OpenAI 仓库加 Sutherland 页面），本轮未重新核实。

### Inferences
- 【证】abc 用在 $(3^K,D,2^S)$ 上：$2^S\le\kappa_\varepsilon\operatorname{rad}(6D)^{1+\varepsilon}\le\kappa_\varepsilon(6D)^{1+\varepsilon}$，故 $D\gg_\varepsilon2^{S/(1+\varepsilon)}$。代入 $x_{\min}\le K/(3\ln(2^S/3^K))\approx K3^K/(3D)$，得 $x_{\min}\ll K\,3^{\varepsilon' K}$，是指数界；Baker 给出 $D\ge3^K K^{-C}$，从而 $x_{\min}\ll K^{C+1}$。**abc 在这里严格弱于 Baker**，因为平凡估计 $\operatorname{rad}(D)\le D$ 已经把 abc 的全部力量用完；abc 只有在 $D$ 的根很小时才有额外信息，而循环问题不提供这一点。
- 【算】循环迫使的 abc 质量趋于 1。若 3x+1 有 $x_{\min}\ge2^{71}$ 的循环，则 $D\le K3^{K-1}/2^{71}$，于是三元组 $(3^K,D,2^S)$ 的质量 $q=\log2^S/\log\operatorname{rad}\ge S\log2/\log(6D)$。数值（abcq.py）：$K=1000$ 时 $q\ge1.039$，$K=15601$ 时 $q\ge1.0023$，$K=10^6$ 时 $q\ge1.00003$，$K=10^8$ 时 $q\to1.000000$。abc 对每个固定 $\varepsilon$ 只排除有限多个 $q>1+\varepsilon$ 的三元组，所以只能排除有限多个 $K$，而小 $K$ 早已被 Hercher（$m\le91$）和 Eliahou 型下界排除。**结论：abc 对 3x+1 循环给不出新的有限性或长度下界。**
- 【算】障碍集的三元组 $(a^K,|D|,2^S)$ 大多是 abc-hit（$q>1$）：$3x-1$ 的 $\{5,7\}$：$q=1.226$；$-17$ 循环（$D=-139$）：$1.143$；$5x+1$ $K=3$（$5^3+3=2^7$）：$1.427$；$181x+1$：$1.327$；$3x+13$ 的 131 循环（$K=15,S=24$）：$1.009$；$3x+5$ 的 187、347 循环（$K=17,S=27$）：$1.086$。但 $5x+1$ 的 $\{1,3\}$ 只有 $0.816$，平凡循环 $0.774$，F3 族（$m=3..25$）多在 $0.86$–$0.97$ 之间（只有 $m=5,7,16$ 超过 1）。所以"abc-质量"既不能把障碍循环与 3x+1 分开，也不是循环存在的必要条件。
- 【证】用在 $Dx=C$ 上：$x2^S=x3^K+\sum_{i<K}3^{K-1-i}2^{s_i}$ 是 $K+2$ 项的关系。Browkin–Brzeziński 的 $n$-猜想只给出 $\max\le\operatorname{rad}^{2n-5+\varepsilon}$，指数 $2K-1$ 远超可用范围，所以完全失效。这与 Kaneda 的失败一致。Rozier 的成功恰好落在"只有一块"的情形（$r$ 块的字给出 $r+2$ 项）。
- 【推】Vojta（若成立）对固定 $K$ 推出 Silverman 型 gcd 不等式，但 Levin 2019 已无条件给出环面上的这一结果，所以对固定 $K$，Vojta 没有比 Levin 更多的东西。对 $K\to\infty$，Vojta 是"每个簇一个常数"的陈述，簇族 $X_K$ 的维数无界，常数 $C_{K,\varepsilon}$ 和例外集 $Z_K$ 没有一致性。项目 G2-GCD 笔记已检索过：文献中**没有**对项数一致的 gcd 猜想，Noubissie（arXiv:2611.11341）的定量 Levin 界中例外超曲面个数是 $N$ 的双指数。

### Gaps
- 已证 abc 是否**有效**（有可计算常数），以及有效形式中 $\kappa_\varepsilon$ 的大小，本轮未核实。即使有效，上面的推导表明它仍不如 Baker。
- Baker 的显式 abc 形式 $c<\tfrac65 r(\log r)^\omega/\omega!$ 能否给出比线性对数形式更好的 $D$ 下界，本轮未检索；在最坏情况下 $(\log r)^\omega/\omega!$ 可以接近 $r$，看起来不会更好。
- 任务背景中的"Rozier 证明 abc 不直接适用于 Collatz 循环"：Rozier 2023 原文只说 abc 改进了一类特殊序列的下界，并提到 Kaneda 的失败；**没有**找到 Rozier 关于"abc 不适用于循环"的正式定理，这一说法应理解为本笔记上面的推断。

---

## 问题 3：三层能否在几何上自然分离？用 Vojta 的"位置"框架表述循环问题，需要什么高度不等式？它被障碍集违反吗？

### Takeaway
可以形式化为：a 层＝簇的系数，c 层＝有限位置 $p\nmid2$ 上的计数函数（gcd），b 层＝实位置。但 Vojta 型不等式的局部高度只看 $|\cdot|_v$，看不见 $\operatorname{sign}D$。因此 sign-blind 的版本被 $3x+1$ 的负循环（$-5$、$-17$）、$5x+1$、$181x+1$ 直接击破；加上符号以后，所需不等式就是原问题。【算】的 gcd 指数数据表明，c 层可以证明的一致不等式最多给出 $c(w)\ge D^{\delta}$，$\delta$ 很小（启发式约 0.05），只能排除非收敛分母的 $S$；收敛分母附近仍需 b 层的 Baker 加验证界。两层互补，但都不对 $K$ 一致。

### Cited Findings
- Silverman：把 Vojta 用于沿光滑子簇做的 blowup，得到非常一般的 gcd 陈述 —— [Silverman, Monatsh. Math. 145 (2005)，arXiv:math/0407415](https://arxiv.org/abs/math/0407415)
- Levin 2019 无条件证明了环面 blowup 上 Vojta 猜想的特殊情形（gcd 形式），工具是子空间定理 —— [Levin, Invent. Math. 215 (2019)，摘要转述](https://academicnewsletter.sufe.edu.cn/info/451820)
- Vojta 不等式的形式：$\sum_{v\in S}\lambda_{D,v}(P)+h_{K_X}(P)\le\varepsilon h(P)+C$，局部高度 $\lambda_{D,v}$ 由绝对值 $|\cdot|_v$ 定义 —— [Wikipedia: Vojta's conjecture](https://en.wikipedia.org/wiki/Vojta%27s_conjecture)
- Rozier/Kaneda 关于 abc 只能处理三项关系的事实见问题 2 —— [Rozier](https://arxiv.org/pdf/2306.15284)、[Kaneda](https://arxiv.org/pdf/1010.6206)

### Inferences
**几何表述【推】。** 对固定的 $(a,K)$，取 $X_K=\mathbb G_m^K$，坐标 $y_i=2^{u_i}$，令
$$D_a(y)=\prod_i y_i-a^K,\qquad C_a(y)=\sum_{i<K}a^{K-1-i}\prod_{j\le i}y_j,$$
$Z=\{D_a=C_a=0\}$（余维 2），$\pi:\tilde X_K\to X_K$ 为沿 $Z$ 的 blowup，例外除子为 $E$。点 $y$ 落在 $\Gamma^K$（$\Gamma=\langle2\rangle$）中。
- **a 层** 就是簇 $(X_K,D_a,C_a)$ 本身，即系数 $a^K$。
- **c 层** 是 $p\nmid 2$ 处 $E$ 的计数函数：$N_E(y)=\sum_{p\nmid2}\lambda_{E,p}(y)=\log\gcd(D_a(y),C_a(y))$。$ax+c$ 沿 $w$ 有整数循环 $\iff N_E(y)=\log|D_a(y)|-\log|c(w)|$，且 $c(w)\mid c$。
- **b 层** 是实位置：$\lambda_{\{D_a=0\},\infty}(y)=\log(H(y)/|D_a(y)|)$ 度量 $2^S$ 离 $a^K$ 多近，这就是 Baker 控制的量。但 $\operatorname{sign}D_a(y)$ **不是**任何局部高度能读到的量，它是半代数条件。

于是"3x+1 无非平凡正循环"在这一语言里等于：对一切 $K$、一切非平凡本原 $y\in\Gamma^K$，若 $D_3(y)>0$，则 $N_E(y)<\log D_3(y)$。

**被障碍集检验【证+算】。**
1. **去掉符号的版本是假的。** 若不等式只用绝对值（Vojta 型都是这样），那么它对 $D<0$ 的点同样成立，但 $3x+1$ 的负循环正是 $D_3(y)<0$、$N_E(y)=\log|D_3(y)|$ 的点：$-5$ 循环（$K=2,S=3,D=-1$），$-17$ 循环（$K=7,S=11,D=-139$），以及 $-1$（$K=1$）。所以任何 sign-blind 的"$N_E<\log|D|$"在 $K=2$ 和 $K=7$ 就被违反。这正是项目记忆中"负循环障碍"在几何语言下的版本。
2. **对 $a$ 一致的版本是假的。** 在 $a=5$ 的簇上，$\{1,3\}$（$K=2$，$D=7$）和 $\{13,33,83\},\{17,43,27\}$（$K=3$，$D=3$）满足 $N_E=\log|D|$；$a=181$ 上的两条循环也一样。所以 a 层不能被"一致化"掉，不等式必须用到 $a=3$ 的具体算术（$\log_23$ 的连分数）。
3. **加上符号、限定 $a=3$、要求等号不成立**，就是原问题本身，等价，没有化简。
4. **可证明的弱化版本：一致 gcd 指数。** 定义 $\delta_S=\min\{\log c(w)/\log D:\ w\text{ 本原、非平凡},\ a=3,\ D>0,\ \text{长度 }S\}$。若能证明 $\delta_S\ge\delta>0$ 对所有 $S$ 成立，就排除了全部正循环（因为循环要求 $c(w)=1$，即比值为 0）。【算】（gcdratio 内联脚本，$S\le22$，枚举全部本原字，例如 $S=22$ 时 1,694,582 个）：

| $S$ | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|
| $\delta_S$ | 0.261 | 0.422 | 0.293 | 0.290 | 0.309 | 0.409 | 0.268 | 0.319 | 0.327 |
| 取到最小值的 $c(w)$ | 11 | 73 | 25 | 29 | 47 | 215 | 41 | 103 | 145 |

   数据范围内 $\delta_S\approx0.26$–$0.42$。但启发式【猜】显示它会下降：长度 $S$、$K\approx S/\log_23$ 的字约有 $2^{H(1/\log_23)S}\approx2^{0.95S}$ 个，"$D/c\mid C$"的概率约为 $c/D$，所以最小的 $c(w)$ 约为 $D^{0.05}$。这与项目 G2-GCD 笔记中分圆块字给出的临界余量 $\approx0.05$ 一致。在 $D$ 不小（$S$ 不靠近 $K\log_23$ 的收敛分母）时，$c(w)=1$ 的期望个数 $\approx2^{0.95S}/D$ 可求和，这是 c 层能处理的部分；在收敛分母处 $D\approx3^K/K^C$，期望个数会变大，c 层失效，必须交给 b 层（$x_{\min}\le K^{C+1}$ 加上 $x_{\min}\ge2^{71}$ 的验证界）。
5. **结构结论。** 几何的"按位置分解"确实把问题分成两半：有限位置给 gcd（c 层），实位置给 Baker（b 层）。但 (i) 符号不在任何位置上；(ii) 两半各自都需要对维数 $K$ 一致的常数，而 Levin/Vojta 都不提供；(iii) 一致的 gcd 指数 $\delta$ 至多约 0.05，正好是项目 G2 已知的余量，是开放问题。

**$a$ 可变时几何真正有用的地方【推】。** 若把乘数限制为 $a=2^m-j$（$j$ 固定），那么 $(2^m,y_1,\dots,y_K)$ 全部是 S-单位，Levin 定理适用：对固定 $K,j,c$，$ax+c$ 的 $K$ 奇步整数循环除有限多个外都落在有限多个子环面平移上，这恰好就是"代数族"。F3（$c=9$、$a=2^m-3$、$K=3$、$S=3m$）就是这样的族：【算】$D=9\cdot C$ 对 $m=3..25$ 全部成立（abcq.py）。所以猜想 M（上一轮报告）在 $a\in2^{\mathbb N}-j$ 这类子集上可以由 Levin 无条件推出（形式为"有限个子环面平移加有限集"，常数不可计算）。但一般的 $a$ 不在有限生成群里，Levin 不适用；这也与 3x+1 无关（$a=3$ 固定）。

### Gaps
- Levin 2019 原文付费墙，定理条件（$f,g$ 互素、不同时在原点为零）是通过项目已有笔记（Grieve–Wang arXiv:1902.09109、Huang–Levin arXiv:2207.14432 的转述）核对的，本轮未重读。"$a=2^m-j$ 时可用 Levin 推出猜想 M"是推断，尚未逐条验证假设，例如 $D(X,y)$ 与 $C(X,y)$ 在 $X=2^m$ 加入后是否仍互素、是否在原点同时为零。
- $\delta_S$ 只算到 $S=22$，看不到下降到 0.05 的趋势；要验证启发式需要 $S\ge40$ 的抽样，或使用 G2-GCD 的构造族。
- 没有找到把 Collatz 循环写成 Vojta 框架整点问题的文献；检索也未发现有人做过。

---

## 问题 4（数值）：障碍循环与 3x+1 的 abc 质量对照

### Takeaway
障碍集循环的 $(a^K,|D|,2^S)$ 多为 abc-hit（$q$ 在 1.009–1.43 之间），但也有 $q<1$ 的（$5x+1$ 的 $\{1,3\}$、F3 族）。3x+1 的假想大循环只需要 $q\ge1+O(1/K)$。所以 abc 质量**既不分离障碍集与 3x+1，也不能排除 3x+1**。

### Cited Findings
- abc 猜想的陈述、abc-hit 的概念以及 $\mathcal H_\mu$ 稀疏子集 —— [Rozier arXiv:2306.15284](https://arxiv.org/pdf/2306.15284)
- 障碍集循环的来源（Ramanujan–Nagell、$5^3+3=2^7$、Catalan $3^2-2^3=1$）见上一轮报告与 [Wikipedia: Ramanujan–Nagell](https://en.wikipedia.org/wiki/Ramanujan%E2%80%93Nagell_equation)

### Inferences
【算】（abcq.py，sympy 分解）

| 循环 | $K$ | $S$ | $D$ | $q$ |
|---|---|---|---|---|
| $3x-1$ {5,7} | 2 | 3 | −1 | 1.2263 |
| $3x-1$ 17-循环 | 7 | 11 | −139 | 1.1433 |
| $5x+1$ {1,3} | 2 | 5 | 7 | 0.8158 |
| $5x+1$ {13,..},{17,..} | 3 | 7 | 3 | 1.4266 |
| $181x+1$ (27),(35) | 2 | 15 | 7 | 1.3266 |
| $3x+13$ (131) | 15 | 24 | 2428309 | 1.0086 |
| $3x+5$ (187),(347) | 17 | 27 | 5077565 | 1.0861 |
| 平凡 $3x+1$ {1} | 1 | 2 | 1 | 0.7737 |
| F3，$m=3..25$ | 3 | $3m$ | $9(a^2+3a+3)$ | 0.857–1.080（只有 $m=5,7,16$ 超过 1） |

3x+1 的假想循环（$x_{\min}\ge2^{71}$）所需的下界：$q\ge1.039$（$K=10^3$）、$1.0023$（$K=15601$）、$1.00034$（$K=10^5$）、$1.00003$（$K=10^6$）。作为对照，在每个 $K$ 取最优 $S$ 时，实际 $D$ 所对应的 $S\log2/\log(6D)$ 在 $K=306$ 时是 1.015，$K=15601$ 时是 1.0005。这说明问题完全在 $1+o(1)$ 的尺度上，abc 的"每个 $\varepsilon$ 只有有限个例外"对此无效。

### Gaps
- 没有对大收敛分母 $K$（306、15601、…）的 $D$ 做因子分解，无法算出它们真实的 $\operatorname{rad}$ 和 $q$；上表给出的只是用 $\operatorname{rad}\le6D$ 得到的下界。

---

**最终判决（供报告撰写）：部分可行。**
- 能证明的：固定 $K$ 的有限性（初等，Böhm–Sontacchi；有效界来自 Baker，Belaga–Mignotte）；$a$ 可变时，在 $a=2^m-j$ 这类 S-单位平移子集上，"整数循环＝有限集＋代数族"可以由 Levin 2019 推出【推，待逐条核验】，并能解释 F3。
- 不可行的：对 3x+1 一致于 $K$ 的排除。具体被三件事击破：(1) sign-blind 的 Vojta/gcd 不等式被 $-5$、$-17$ 负循环直接违反（$N_E=\log|D|$），带上 $a$ 可变又被 $5x+1$、$181x+1$ 违反；(2) abc 在 $3^K+D=2^S$ 上弱于 Baker，在 $Dx=C$ 上项数无界，所需质量只是 $1+O(1/K)$；(3) 带符号、$a=3$ 的所需不等式"$N_E(y)<\log D(y)$"逐字等价于原问题，而可能证明的弱化版（一致 gcd 指数 $\delta>0$）的真实余量约为 0.05，正是 G2 中已知开放的余量，并且现有 Levin/Vojta 定理的常数都依赖维数 $K$。
