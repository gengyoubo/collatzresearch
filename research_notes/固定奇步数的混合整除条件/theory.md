# 固定奇步数 $K$ 的混合整除条件：$ax+c$ 循环的理论分析

记号：$T(n)=n/2$（$n$ 偶），$T(n)=an+c$（$n$ 奇），$a\ge3$ 奇，$c$ 奇。一个有 $K$ 个奇元、总共 $S$ 次减半、间隔 $w=(u_1,\dots,u_K)$（$u_i\ge1,\ \sum u_i=S$）的循环，其起点奇元为
$$x=\frac{c\,C_a(w)}{D},\qquad D:=2^S-a^K,\qquad C_a(w)=\sum_{i=0}^{K-1}a^{K-1-i}2^{s_i},\ s_0=0,\ s_i=u_1+\dots+u_i .$$
（用户的“符号 $b$”：$ax+c$ 的负循环 $\leftrightarrow$ $ax-c$ 的正循环，$x\mapsto -x$。下文统一用正循环、允许 $c<0$。）

计算脚本均在 `C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/`（`fixk.py` 固定 $K$ 搜索；`threexd.py` 3x+d；`one_periodic.py` 1 是否周期；`nearmiss.py` $a^K$ 与 $2^S$ 的近似表），均以 `python -I` 运行。下文“[计算]”指这些脚本的输出（本次会话实际运行）。

---

## 问题一：整除条件本身——它何时“等价于”循环存在？“固定 $K$ 解所有 $(a,c)$”哪些部分是平凡的？

### Takeaway
（已证明）$D\mid c\,C_a(w)$ 与“沿 $w$ 存在整数循环”完全等价：只要起点是整数，整条轨道自动是奇整数、且每步 2-赋值恰好是 $u_i$。因此对固定 $(a,w)$，**本原**（$\gcd(x,c)=1$）循环恰好只出现在一个 $c=\pm Q(a,w)$，$Q=|D|/\gcd(D,C_a(w))$——这是 Lagarias 有理循环对应的直接类比；所以“固定 $K$ 解出全部 $(a,c)$”是平凡的枚举，真正非平凡的是**固定 $c$**（尤其 $c=\pm1$）后问哪些 $(a,S,w)$ 满足 $Q(a,w)\mid c$。

### Cited Findings
- **引理 1（整性与奇性，自证）**：设 $D$ 奇、$c$ 奇，且 $x_0=cC_a(w)/D\in\mathbb Z$。沿 $w$ 的第 $j$ 个点是 $x_j=cC_a(\sigma^j w)/D$（$\sigma$ 为循环移位），它是分母为奇数的有理数；又 $2^{u_j}x_{j}=ax_{j-1}+c\in\mathbb Z$，故分母整除 $\gcd(D,2^{u_j})=1$，$x_j\in\mathbb Z$。$C_a(\cdot)$ 的首项 $a^{K-1}\cdot 2^0$ 为奇、其余项为偶，所以 $C_a$ 为奇，$x_j$ 为奇，于是 $v_2(ax_{j-1}+c)=u_j$ 恰好成立。结论：**$D\mid cC_a(w)$ 对一个旋转成立 ⇔ 对所有旋转成立 ⇔ 真实循环存在**。— [自证；与 Kaneda 对 3x+d 的公式 (2.2) 一致](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)
- **引理 2（本原性 / Lagarias 型对应，自证）**：令 $g=\gcd(D,C_a(w))$，$Q=|D|/g$。则 $x\in\mathbb Z\iff Q\mid c$；写 $c=\pm tQ$，则 $x=\pm t\,C_a(w)/g$，且因 $\gcd(C_a(w)/g,\,Q)=1$ 有 $\gcd(x,c)=t$。所以**每个 $(a,w)$ 恰好给出一个本原的 $c$（即 $|c|=Q$，符号随 $D$）**，其余都是它的 $t$ 倍放大。这是 Lagarias 1990 “3x+1 的有理循环集合”在一般 $a$ 下的类比（有理循环 $\leftrightarrow$ 乘上分母后的 $3x+k$ 整数循环）。— [Lagarias 1990, Acta Arith. 56](https://eudml.org/doc/206298)
- 3x+d 文献也采用同样约化：$d\equiv3\pmod 6$ 的情形总可化到 $\gcd(d,6)=1$；正负循环不混合，可只研究正循环并允许 $d<0$。— [Kaneda 2015, Fibonacci Quart. 53(2)](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)
- **引理 3（乘积恒等式，自证）**：由 $ax_j+c=2^{u_j}x_{j+1}$ 连乘得
$$\prod_{j=1}^K\Big(a+\frac{c}{x_j}\Big)=2^S,\qquad D\,e_K(x)=\sum_{i=1}^{K}c^i a^{K-i}e_{K-i}(x)$$
（$e_i$ 为 $x_1,\dots,x_K$ 的初等对称多项式）。于是 $c>0$ 的正循环满足
$$a^K<2^S\le\Big(a+\tfrac{c}{x_{\min}}\Big)^K,\qquad 0<D\le (a+c/x_{\min})^K-a^K\approx \frac{Kc\,a^{K-1}}{x_{\min}},$$
$c<0$ 时不等号反向。定义“归一化间隙” $\varepsilon:=|D|/a^{K-1}$，则 $|c|\sum_j 1/x_j\le\varepsilon\le a\big(e^{(|c|/a)\sum 1/x_j}-1\big)$，即 $\varepsilon\approx |c|\sum_j 1/x_j$。— [自证；$c=3$ 情形同 Kaneda 2015 的 (2.3)–(2.5)](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)

### Inferences
- “混合整除条件” $D\mid cC_a(w)$ 应分解为两部分：**纯部分** $D\mid c$（此时**每个**长度 $S$、$K$ 段的本原词都给出循环），和**混合部分** $D\nmid c$ 但 $\gcd(D,C_a(w))\ge |D|/|c|$。$c=\pm1$ 时（除 Catalan 例外，见问题二）全部是混合部分。
- 对固定 $(a,K,c)$，$S$ 被 $K\log_2(a+|c|)$ 界住，所以循环个数平凡有限；真正的问题是“$a$ 变动时”是否有限。
- 用户的 $x$ 取“最小元”只是在同一循环的 $K$ 个旋转中取最小者，不影响存在性。

### Gaps
- 未取得 Lagarias 1990 全文，无法核对其对“不可约（irreducible）循环”的确切计数约定，仅依赖二手描述（Brent、Bell–Lagarias 的引用）。

---

## 问题二：$c=\pm1$（$ax+1$ 与 $ax-1$）——各 $K$ 的完整或部分分类；对每个 $K$，$a$ 的集合是否有限？

### Takeaway
（已证明）$K=1$：$ax+1$ 的正循环恰为 $a=2^S-1$、$x=1$（Mersenne 族，无穷），$ax-1$ 恰为 $a=2^S+1$、$x=1$；这就是全部。（已证明）对任意 $K$，若 $K\mid S$ 则只有平凡循环；$K=2$ 必有 $S$ 奇、$D\equiv7\pmod 8$、$D$ 的素因子 $\equiv\pm1\pmod8$、$\operatorname{ord}_D(2)$ 为奇数且 $D\mid 2^{|u-v|}-1$。（计算）$ax+1$：$K=2$ 只有 $a=5$（$\{1,3\}$）与 $a=181$（$\{27,611\},\{35,99\}$），$a<2^{750}$ 内无其它；$K=3$ 只有 $a=5$（$\{13,33,83\},\{17,27,43\}$），$a<2^{73}$；$K=4,5,6,7$ 在搜索范围内无。$ax-1$：只有 $3x-1$ 的 $\{5,7\}$（$K=2$）与 $\{17,\dots,91\}$（$K=7$）。（猜想，有启发式支持）对每个 $K\ge2$ 只有有限多个 $a$；这**未被证明**，Baker 型下界不够强，abc 只能给出“最小元很小”。

### Cited Findings
- **定理 A（$K=1$，自证，完全）**：$x=c/(2^S-a)$。正循环 ⇔ $a=2^S-d$，$d>0$，$d\mid c$，$x=c/d$。$c=1$：$d=1$，$a=2^S-1$，$x=1$；$c=-1$：$a=2^S+1$。这是全部 $K=1$ 循环。— [自证；计算 `fixk.py 1 200 ±1` 给出 $S\le200$ 的 199/200 个且仅此](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/fixk.py)
- **定理 B（$K\mid S$ 只有平凡循环，自证）**：设 $c=1$，$S=Km$，$X=2^m$。由引理 3，$a^K<X^K\le(a+1)^K$，故 $X=a+1$；于是 $X^K=\prod(a+1/x_j)\le(a+1)^K=X^K$，等号迫使所有 $x_j=1$，即 $1$ 的不动点重复 $K$ 次（非本原）。$c=-1$ 同理（$X=a-1$）。一般 $c>0$：$a=2^m-j$，$1\le j\le c$，且 $x_{\min}\le c/j$。— 自证
- **推广（代数因子，自证）**：若 $g=\gcd(S,K)\ge2$，令 $X=2^{S/g},Y=a^{K/g}$，则 $D=X^g-Y^g=(X-Y)\,\Phi$，$\Phi\ge gY^{g-1}$，故 $D\ge g\,a^{K-K/g}$；配合 $D\lesssim Kca^{K-1}/x_{\min}$ 得 $x_{\min}\lesssim (Kc/g)\,a^{K/g-1}$。$g=K$ 时退化成定理 B。— 自证
- **定理 C（$K=2,\ c=1$ 的结构，自证）**：(i) $S$ 偶由定理 B 排除，故 $S$ 奇；(ii) $a^2\equiv1\pmod 8$ 且 $S\ge3$ 时 $D\equiv-1\equiv7\pmod 8$；(iii) $\gcd(a,D)=1$ 且 $a^2\equiv2\cdot4^{(S-1)/2}\pmod p$，故 2 是模 $p$ 的平方剩余，$p\equiv\pm1\pmod8$；(iv) $x_1-x_2=(2^u-2^v)/D\in\mathbb Z$ 给出 $D\mid 2^{|u-v|}-1$，而 $u+v=S$ 奇，故 $|u-v|$ 奇，$\operatorname{ord}_D(2)$ 为奇数；(v) $Dx_1x_2=a(x_1+x_2)+1$，又 $x_1\neq x_2$ 为奇数，故 $D\le(4a+1)/3$；(vi) 单一条件 $D\mid a+2^u$ 已蕴含 $D\mid a+2^{S-u}$（因 $a^2\equiv 2^S$）。— 自证
- **$K=2$ 与 Ramanujan–Nagell 方程**：$x^2+7=2^n$ 的全部解为 $x=1,3,5,11,181$（$n=3,4,5,7,15$）。$5x+1$ 的 $\{1,3\}$ 用的是 $5^2+7=2^5$，$181x+1$ 的两个循环用的是 $181^2+7=2^{15}$，二者都是 $D=7$ 的 Ramanujan–Nagell 解。— [Wikipedia: Ramanujan–Nagell equation](https://en.wikipedia.org/wiki/Ramanujan%E2%80%93Nagell_equation)；[计算 `fixk.py 2 1500 1`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/fixk.py)
- 广义方程 $x^2+D=2^n$：Apéry（1960）证明 $D\equiv7\pmod8$、$D\ne7$ 时至多两个解；Beukers 证明若有两个解则 $D=23$ 或 $D=2^k-1$；$D=7$ 有 5 个解，是唯一例外。（我只核对到二手综述，未读 Beukers 原文。）— [Bérczes–Pink 综述](https://www.maths.tcd.ie/EMIS/journals/ASUO/mathematics/vol22-1/Berczes_A.__Pink_I..pdf)；[广义 Lebesgue–Ramanujan–Nagell 综述 arXiv:2001.09617](https://arxiv.org/pdf/2001.09617)
- **$K=3$ 验证**：$2^7-5^3=3$；$w=(1,1,5)$：$C=25+5\cdot2+2^{2}=39=3\cdot13$，给出 $\{13,33,83\}$；$w=(1,3,3)$：$C=25+10+2^4=51=3\cdot17$，给出 $\{17,27,43\}$。— [计算 `fixk.py 3 220 1`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/fixk.py)
- **$c=\pm1$ 计算结果汇总**（对每个 $S$ 只有一个候选 $a=\lceil 2^{S/K}\rceil-1$（$c=1$），或 $\lfloor 2^{S/K}\rfloor+1$（$c=-1$），并枚举全部本原词）：

  | $K$ | $S$ 上限（$a$ 的范围） | $ax+1$ 的循环 | $ax-1$ 的循环 |
  |---|---|---|---|
  | 2 | 1500（$a<2^{750}$） | $a=5$：$\{1,3\}$；$a=181$：$\{27,611\},\{35,99\}$（均 $D=7$） | $a=3$：$\{5,7\}$（$D=-1$） |
  | 3 | 220（$a<2^{73.4}$） | $a=5$：$\{13,33,83\},\{17,27,43\}$（$D=3$） | 无 |
  | 4 | 72（$a<2^{18}$） | 无 | 无 |
  | 5 | 52（$a\lesssim1351$） | 无 | 无 |
  | 6 | 44（$a\lesssim161$） | 无 | 无 |
  | 7 | 40（$a\lesssim52$） | 无 | $a=3$：$\{17,25,37,41,55,61,91\}$（$D=-139$） |

  — [计算 `fixk.py`，输出 `big.txt`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/big.txt)
- **$D=\pm1$ 与 Catalan**：$K\ge2$ 时 $a^K+1=2^S$ 不可能（$K$ 偶则 $\equiv2\pmod4$；$K$ 奇则 $a+1$ 乘以一个 $>1$ 的奇因子）。$a^K-1=2^S$ 由 Mihăilescu（Catalan）只有 $3^2-2^3=1$。所以 $c=-1$ 的**纯部分**恰好是 $3x-1$ 的 $\{5,7\}$，$c=1$ 没有纯部分。— [自证 + Catalan/Mihăilescu 定理（标准结果）](https://en.wikipedia.org/wiki/Ramanujan%E2%80%93Nagell_equation)
- **含 1 的循环（$x_{\min}=1$ ⇔ $C_a(w)=D$）**：对奇数 $q\le2\cdot10^6$，在 40 个奇步、大小上限 $q^{12}$ 之内，只有 Mersenne 数和 $q=5$ 使 1 是 $qx+1$ 的周期点。— [计算 `one_periodic.py 2000001 40`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/one_periodic.py)。Crandall 猜想（每个奇数 $q>3$，$qx+1$ 都有不到达 1 的轨道）被 Franco–Pomerance（1995）在渐近密度意义下对几乎所有 $q$ 证明。— [Math. Comp. 64 (1995)](https://www.ams.org/journals/mcom/1995-64-211/S0025-5718-1995-1297468-4/)
- **$K=2$、$x_{\min}=1$ 的约化（自证）**：$a+1=2^ut$，$at+1=2^v$ 推出 $u=v_2(t-1)$，并且 $t^2-\dfrac{t-1}{2^{u}}$ 是 2 的幂。$t=3$ 给出 $a=5$；计算到 $a<2^{750}$ 没有其它解，但我没有找到有限性证明。

### Inferences
- **循环只出现在“异常好”的 $a^K\approx2^S$ 处**：找到的每个循环都有很小的归一化间隙（$181$：$\varepsilon=7/181\approx0.039$；$5^3$：$\varepsilon=0.12$），并且由 $\varepsilon\approx\sum 1/x_j$ 可以直接估计最小元的大小（$181$：$2/\varepsilon\approx51$，实际 $27$）。反过来小 $\varepsilon$ 并不够：$759250125^2-2^{59}$（$\varepsilon\approx0.012$）、$3251^3-2^{35}$（$\varepsilon\approx0.008$）都是很好的近似，但 $ax-1$ 在这里没有循环。— [计算 `nearmiss.py`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/nearmiss.py)
- **有限性的启发式**：$c=1$ 时每个 $S$ 只有一个候选 $a\approx2^{S/K}$；$D$ 大致均匀分布在 $(0,Ka^{K-1})$；本原词约有 $\binom{S-1}{K-1}/K$ 个，每个满足 $D\mid C$ 的“概率”约为 $1/D$。期望个数约为 $\sum_S S^{K-1}2^{-S(K-1)/K}\log(\cdot)<\infty$，所以 $K\ge2$ 时期望只有有限多个 $a$。$K=1$ 是例外：此时没有自由的词，$D\le1$ 被尺寸强制成恰好等于 1，所以出现无穷族。
- **Baker 方法为何不够**：$a$ 变动时，二元对数线性形下界只给出 $|2^S-a^K|\ge a^{K-C(\log S)^2}$，远弱于需要的 $a^{K-1}$。Pillai 猜想或 abc 给出 $|2^S-a^K|\gg_\varepsilon a^{K-1-\varepsilon}$，**恰好**卡在上界 $Ka^{K-1}/x_{\min}$ 之下一点点，所以只能推出：
  **（abc 条件下）$x_{\min}\ll_{K,\varepsilon}|c|\,a^{\varepsilon}$**。证明：$2^S=a^K+D$ 两两互素，$\operatorname{rad}\le2a|D|$，于是 $a^K\ll(2a|D|)^{1+\varepsilon}$，得到 $|D|\gg a^{K-1-\varepsilon'}$，再与引理 3 的上界比较即可。（用户的记忆笔记称 abc 已在 2026 年末有 Lean 检验的证明；我没有独立核实，所以这里仍把它写成条件结果。）
- **无条件的“元素不能都小”（自证）**：对本原循环（$K\ge2$，各 $x_j$ 互不相同），由 $ax_1+c=2^{u_1}x_2$ 与 $ax_2+c=2^{u_2}x_3$ 消去 $a$ 得
  $$c\,(x_2-x_1)=2^{u_1}x_2^2-2^{u_2}x_1x_3,$$
  所以 $2^{\min(u_1,u_2)}\le|c|\,|x_2-x_1|<|c|x_{\max}$，从而 $a<|c|(x_{\max}^2+1)$，即 $x_{\max}>\sqrt{a/|c|-1}$。推论：**不存在 $x$ 有界、$a\to\infty$ 的无穷循环族**（这一点只对 $K\ge2$ 成立，$K=1$ 的 Mersenne 族正是 $x\equiv1$）。与 abc 的结论合起来：$K\ge2$ 的循环必须同时有很小的最小元和至少 $\sqrt a$ 量级的最大元。

### Gaps
- “对每个固定 $K\ge2$，$ax+1$ 只有有限多个 $a$ 有 $K$ 奇步循环”：**未证明**，我也没有找到文献证明。它看起来介于 Pillai 猜想与“$D$ 无界的广义 Ramanujan–Nagell”之间。
- $K=4..7$ 的搜索范围在 $a$ 上很小（$K=7$ 时只到 $a\approx52$），只能作为弱证据。
- 没有拿到 Crandall 1978 原文，无法核对他列出的 $qx+1$ 循环表（例如 181）；Franco–Pomerance 页面返回 403，只看到了二手摘要。

---

## 问题三：固定 $c$（$c=3$ 与 3x+d）——纯部分与混合部分；用户的 $ax+3$ 数据怎么解释？

### Takeaway
（已证明）固定 $c$ 和 $K\ge2$ 时，纯部分 $2^S-a^K=d\mid c$ 只有有限多个 $a$：$K=2$ 是 Ramanujan–Nagell 型方程，$K\ge3$ 是 Thue 方程。（已证明 + 计算）用户的 $ax+3$（$a\le1000$）结果完全由三类构成：$K=1$ 的两个族 $a=2^S-1$（$x=3$，即 $x=1$ 循环乘 3）和 $a=2^S-3$（$x=1$，纯部分 $d=3$），以及 $181x+1$ 的循环乘 3（$81=3\cdot27$，$105=3\cdot35$）。$181$ 的循环对 $c=3$ 是**非本原**的。在搜索范围内，$ax+3$ 的本原 $K\ge2$ 循环只有 $5x+3$ 的 $\{43,109,137\},\{53,67,169\},\{61,77,97\}$，它们来自纯等式 $5^3+3=2^7$。

### Cited Findings
- **纯部分有限（自证 + 经典定理）**：$a^K+d=2^S$，$d$ 固定。$K=2$：写 $2^S=2^r Z^2$（$r\in\{0,1\}$），得到 $a^2-2^rZ^2=-d$，且 $Z$ 是 2 的幂；这是广义 Ramanujan–Nagell 方程，解只有有限多个（且有显式界）。$K\ge3$：写 $S=Km+r$，得到 Thue 方程 $a^K-2^rZ^K=-d$，由 Thue 定理解有限。— [Bérczes–Pink 综述](https://www.maths.tcd.ie/EMIS/journals/ASUO/mathematics/vol22-1/Berczes_A.__Pink_I..pdf)（$K=2$ 部分）；Thue 定理为标准结果
- **纯部分的威力，以 $c=7$ 为例**：$D=7$ 的 Ramanujan–Nagell 解 $a\in\{3,5,11,181\}$ 使**每个**本原词都成为 $ax+7$ 的循环。$181x+7$ 在 $K=2$ 有 7 个循环（$w=(u,15-u)$，$u=1..7$），$11x+7$ 有 3 个，$5x+7$ 有 2 个，$3x+7$ 有 1 个。混合部分的例子：$87x+7$，$D=2^{13}-87^2=623=7\cdot89$，$C=87+2=89$，给出 $\{1,47\}$。— [计算 `fixk.py 2 200 7`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/fixk.py)
- **$c=3$ 计算**：$K=2$，$S\le300$（$a<2^{150}$），只有 $a=5$（$\{3,9\}=3\cdot\{1,3\}$）和 $a=181$（$\{81,1833\},\{105,297\}$）。$K=3$，$S\le120$（$a<2^{40}$），只有 $a=5$ 的 5 个循环：$K=3$、$S=7$ 的本原项链共 $\binom62/3=5$ 个，因为 $D=3\mid c$，它们全部实现；其中 $\{39,99,249\},\{51,81,129\}$ 是 $5x+1$ 循环乘 3，其余 3 个是本原的。$c=-3$ 时 $K=2,3$ 无循环。— [计算 `fixk.py 2 300 3`, `fixk.py 3 120 3`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/fixk.py)
- **3x+d（$a=3$ 固定）**：对 $d\le1000$、$K\le5$ 枚举 $Q(3,w)$，各 $K$ 拥有本原循环的不同 $d$ 的个数分别为 $8,10,11,13,10$。最小的几个 $d$：$K=1$：$1,5,13,29,61,\dots$（即 $2^S-3$）；$K=2$：$7,11,17,23,55,\dots$；$K=3$：$5,37,43,97,\dots$；$K=4$：$25,35,47,55,\dots$；$K=5$：$13,19,71,95,\dots$。例如 $3x+5$ 有 $x=1$（$K=1$）以及 $19,23$（$K=3$）；$3x+13$ 有 $x=1$ 以及 7 个 $K=5$ 循环。$d\in\{31,41,49,53,\dots\}$（$\gcd(d,6)=1$ 中有 284 个）在 $K\le5$ 内没有本原循环。— [计算 `threexd.py 1000 5`](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/threexd.py)
- **Belaga 的近地点界**：若 $a_{\min}$ 是奇长度 $k$ 的 $(3x+d)$-循环的最小元，则 $a_{\min}\le|d|k3^k$（Kaneda），以及 $a_{\min}<|d|k^{C}$（$k\ge2$，$C$ 可有效计算，用到 Baker 定理）。$(3x+d)$-循环猜想说：对每个 $d\equiv\pm1\pmod 6$，循环只有有限多个。— [Kaneda 2015](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)；[Belaga–Mignotte 1998, Exp. Math. 7(2)](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)

### Inferences
- 对固定 $c$，“哪些 $a$ 有循环”应按 $c$ 的因子分层看：$ax+c$ 的每个循环都是某个 $ax+c'$（$c'\mid c$）的本原循环乘 $c/c'$。所以 $ax+3$ 的循环集合 $=$（$ax+1$ 的循环）$\times3\ \cup$（$ax+3$ 的本原循环）。用户看到的 $a=181$ 完全来自第一类。
- 对 $a=3$，固定 $K$ 时可能的 $S$ 由 $3^K<2^S\le(3+d/x_{\min})^K$ 决定，本质上和 Belaga 的方法相同；固定 $K$ 的反演对 3x+d 只是把 Lagarias 对应按 $K$ 分层。
- 本原循环的“出现时机”：对固定 $K$，$Q(3,w)$ 的最小值随 $K$ 没有单调规律（$K=3$ 时为 5，$K=5$ 时为 13，$K=4$ 时为 25），它取决于 $2^S-3^K$ 与 $C_3(w)$ 的公因子大小，也就是混合部分。

### Gaps
- 没有核实 Belaga–Mignotte 2006 预印本里 $1<d<20000$ 的原始循环表，不能和本次 $d\le1000,\ K\le5$ 的数据交叉比对。
- $K\ge6$、$d\le1000$ 的 3x+d 枚举量太大（$K=9$ 时约 $\binom{88}{8}$ 个词），没有完成。

---

## 问题四：是否有多项式恒等式或代数因子生成 $K\ge2$ 的无穷族？与 GCD 猜想的分圆/Aurifeuillean 因子有什么关系？

### Takeaway
（已证明）对 $K\ge2$，不存在 $x$ 有界的无穷族（问题二的 $a<|c|(x_{\max}^2+1)$）；在“$a=2^m-j$、指数关于 $m$ 线性”的多项式族里，可除性要求 $C(X)$ 与 $D(X)$ 成比例，进而迫使 $x$ 为常数，与前一条矛盾，所以这类族只给出平凡循环。代数因子 $\gcd(S,K)>1$ 在这里起的作用与 GCD 猜想中**相反**：它把 $D$ 推大，从而**排除**循环（定理 B），而不是制造例外。

### Cited Findings
- **多项式族论证（自证）**：设 $X=2^m$，$a=X-j$，$S=Km+s$，各间隔 $u_i=mk_i+e_i$。这时 $D(X)$ 和 $C(X)$ 都是 $X$ 的（系数含 $2^{e}$ 的）多项式，$\deg C\le\deg D$。若对无穷多个 $m$ 都有 $D(X)\mid cC(X)$，作带余除法 $q'C=pD+q'R$（$\deg R<\deg D$）。当 $X$ 充分大时 $|cq'R|<|D|$，所以 $R\equiv0$，即 $C=\lambda D$，$x=c\lambda$ 是常数。由问题二的“元素不能都小”，$K\ge2$ 不可能（$K=1$ 恰好对应 $x$ 为常数的 Mersenne 族）。$S$ 偶、$a=2^m\pm1$ 的 $K=2$ 情形可以直接验算：$2^u\equiv2^m\pmod{2^{m+1}\mp1}$ 只在 $u=m$ 时成立，给出平凡循环。— 自证
- **代数因子（自证）**：$\gcd(S,K)=g$ 时 $2^S-a^K=(X-Y)(X^{g-1}+\dots+Y^{g-1})$。第二个因子 $\ge gY^{g-1}$，和尺寸上界合起来得到 $x_{\min}\lesssim(Kc/g)a^{K/g-1}$；$g=K$ 时只剩平凡循环。— 自证

### Inferences
- 用户以前的笔记里，GCD 猜想的朴素版本因分圆 / Aurifeuillean 代数因子而失败（代数因子让 gcd 系统性地变大）。在混合整除条件里，代数因子影响的是 $D$ 的**大小下界**，所以它是**障碍**而不是循环的来源。真正产生循环的是"算术上偶然"的近似：Ramanujan–Nagell 的 $D=7$，以及 $5^3+3=2^7$。
- 因此"固定 $K$、对所有 $a$ 求解"在结构上分成三块：可完全分类的 $K=1$；由 Thue / Ramanujan–Nagell 控制、有限的纯部分；以及只有启发式有限性的混合部分。

### Gaps
- 指数不按 $m$ 线性的"稀疏族"（例如 $a$ 取 $\sqrt2\cdot2^m$ 的连分数收敛分子之类）没有排除；对这类族目前只有启发式论证。

---

## 问题五：这对 3x+1（$a=3,c=1$）意味着什么？

### Takeaway
固定 $K$ 的反演对 $a=3$ **没有给出新信息**：整除条件对每个 $a$ 都是分开的，$a=3$ 那一层正是经典的 Steiner / Eliahou / Simons–de Weger 框架（$3^K<2^S<(3+1/x_{\min})^K$ 迫使 $S/K$ 是 $\log_23$ 的极佳有理逼近）。它的价值在于对比：其它 $a$ 的循环都出现在 $a^K$ 与 $2^S$ 的"异常近似"处，而 $\log_23$ 的已验证下界 $x_{\min}$ 使这样的近似对实际可达的 $K$ 不存在。

### Cited Findings
- 3x+1 在 $\mathbb Z$ 上已知的循环为 $\{1\}$、$\{-1\}$、$\{-5,-7\}$、$\{-17,\dots,-91\}$（奇长度分别为 1,1,2,7）。这与本次 $3x-1$ 的计算结果（$\{5,7\}$，$K=2$；$\{17,\dots,91\}$，$K=7$）一致。— [Kaneda 2015](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)；[计算](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/mk/big.txt)
- 固定长度 Collatz 循环的有限性和界最早由 Böhm–Sontacchi 得到，之后有更强的界。— [Kaneda 2015 历史注记](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)
- 用户的记忆笔记：Hercher 证明了 $m\le91$ 时没有 $m$-循环；abc 不能直接用于固定的 $a=3$（Rozier）。（来自用户先前的笔记，本次没有重新核对。）

### Inferences
- 区别要讲清楚：Steiner 的“1-循环”（circuit）指**一段**连续奇步加**一段**连续偶步，不等于 $K=1$。对 $a=3$，$K=1$ 只有 $x=1$（定理 A：$3=2^2-1$）；$K=2$ 时 $D=2^S-9$，由定理 B，$S$ 偶时只有平凡循环，$S$ 奇时 $S=3$ 已被 $x_{\min}\ge1$ 的尺寸约束排除（$2^3=8<9$）。
- 3x−1 的 $\{5,7\}$ 是 Catalan 等式 $3^2-2^3=1$ 的纯部分实例；$\{17,\dots\}$（$K=7$，$D=-139$）则是混合部分的实例。

### Gaps
- 没有在本次会话中核实最新的 3x+1 循环长度下界数值（Eliahou 型界、Barina 的验证上限），所以没有写入具体数字。
