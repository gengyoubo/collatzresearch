# 环论与赋值论方法：能否借 $an+bc$ 三层拆分排除 3x+1 非平凡循环

标记：【证】=有完整证明（自证或经典定理）；【算】=本轮穷举计算，范围写明；【猜】=启发式/猜想。
记号：字 $w$ 有 $K$ 个奇步、$S$ 次减半，$s_0=0<s_1<\dots<s_{K-1}\le S-1$；$D=2^S-a^K$，$C_a(w)=\sum_{i=0}^{K-1}a^{K-1-i}2^{s_i}$（Horner：$C\leftarrow aC+2^{s_i}$）。$3x+1$ 的非平凡循环 $\iff$ 存在非平凡字 $w$，$D\mid C_3(w)$ $\iff$ 对所有 $p\mid D$ 有 $v_p(C)\ge v_p(D)$。
脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/m7b/`（`val.py`/`val_aper.py` 逐字赋值统计，`pd.py` 最危险长度类的 $P(D)$ 对比字数，`obstr.py` 障碍循环的赋值表），输出 `val22_aper.txt`。均用 `python -I` 运行。

## 问题一：环论——能否在某个环里证明 $C_3(w)\notin(D)$？

### Takeaway
四个环论视角（$\mathbb Z[a]$ 多项式、$\mathbb Z[\theta]$/分圆因子、$\mathbb Z_2,\mathbb Z_3,\mathbb Z[1/6]$、Bernstein–Lagarias 共轭）**全部是"等价于原问题"或"对问题盲视"**：多项式整除从不成立但不能传递到 $a=3$；$\mathbb Z[\theta]/(\theta-3)\cong\mathbb Z/D$ 使理想成员关系与原整除逐字等价；2-adic/3-adic 环里 $x=C/D$ 总存在。唯一有实际排除力的环论结果是已知的 $K\mid S$（定理 B）情形。S-单位/子空间定理对固定 $K$ 给出的有限性在 3x+1 中**平凡**（因 $S<2K$），一致于 $K$ 的版本没有。判定：**不可行（等价于原问题），仅 $K\mid S$ 部分可行**。

### Cited Findings
- (i) $\mathbb Z[a]$ 视角【证，自证】：$D(a)=2^S-a^K$，$\deg C_a(w)=K-1<K$ 且 $C\ne0$，故在 $\mathbb Q[a]$ 中 $D\nmid C$ 恒成立；由 Capelli 判别，$t^K-2^S$ 在 $\mathbb Q$ 上不可约 $\iff$ 不存在素数 $q\mid K$ 使 $2^S$ 为 $q$ 次幂（$2^S>0$ 排除 $-4b^4$ 情形），即 $\iff\gcd(S,K)=1$。因此多项式层面"只有平凡"是**次数原因**，与 $a$ 的取值无关；$a=3$ 处的整除是数值巧合，不是多项式整除的特化。前轮报告的 F3 族（$c=9$，$a=2^m-3$）正说明：当 $a$ 与 $2^m$ 代数相关时首项相消、$\deg D$ 降到 $K-1$，多项式整除才可能出现 — [固定奇步数的混合整除条件/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md)。$a=3$ 固定时不存在这种参数族，所以 $\mathbb Z[a]$ 的信息对 3x+1 为空。
- (ii) 数域视角【证，自证】：令 $\theta$ 为 $t^K-2^S$ 的根，$R=\mathbb Z[t]/(t^K-2^S)$。由 $R/(t-3)\cong\mathbb Z/(3^K-2^S)=\mathbb Z/D$ 与带余除法 $C_w(t)=(t-3)Q(t)+C_w(3)$，得
  $$D\mid C_3(w)\iff C_w(\theta)\in(\theta-3)R .$$
  即"$C\in(D)$"与"$C_w(\theta)$ 被 $\theta-3$ 整除"**逐字等价**；$(\theta-3)$ 是范数为 $\pm D$ 的理想，它在 $\mathbb Z$ 上方的素理想恰是 $\theta\equiv3$ 的一次素理想 $\mathfrak p=(p,\theta-3)$，$p\mid D$。换环后条件不变，没有新信息。
- (ii') 分圆因子【证+算】：$g=\gcd(S,K)>1$ 时 $2^S-3^K=\prod_{d\mid g}\Phi_d^{\hom}(2^{S/g},3^{K/g})$。$K\mid S$ 时 $c=\pm1$ 只有平凡循环（前轮定理 B，用乘积恒等式）— [report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md)。但一般 $g>1$ 时，最低因子 $D_1=2^{S/g}-3^{K/g}$ **不是**通用见证：$S\le22$ 的 1,343,373 个 $g>1$ 非周期字中有 34,031 个（2.5%）满足 $D_1\mid C$，例 $(S,K)=(6,2)$，$s=(0,1)$：$C=3+2=5=D_1$【算，`val22_aper.txt`】。F3 族说明分圆因子甚至能**制造**循环（$c=9$）。
- (iii) 2-adic / 3-adic / $\mathbb Z[1/6]$【证】：$D$ 为奇且 $D\equiv2^S\not\equiv0\pmod3$，故 $x=C/D\in\mathbb Z_2\cap\mathbb Z_3$ 对**每个**字都成立；$D$ 的素因子都不是 2、3，所以 $x\in\mathbb Z[1/6]\iff D\mid C\iff x\in\mathbb Z$。2-adic 与 3-adic 完备化对循环问题盲视，$\mathbb Z[1/6]$ 与 $\mathbb Z$ 等价。每个字都对应 $\mathbb Z_2$ 中的一个有理周期点，这正是 Lagarias 有理循环理论的出发点。
- (iii') Bernstein–Lagarias 共轭：$\Phi:\mathbb Z_2\to\mathbb Z_2$ 把 3x+1 映射与移位共轭；"周期性猜想"断言 $\Phi$ 把有理 2-adic 整数映到自身，它会推出无发散轨道，而非排除循环；$\Phi$ 有显式公式但逆无方便公式 — [Bernstein–Lagarias 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)；[Yazinski, Pseudoperiodicity](https://arxiv.org/pdf/1102.5547)。周期点在 $\Phi$ 下对应最终周期的奇偶序列，整数周期点问题在这里只是被重新编码。
- (iv) S-单位/子空间定理：Bugeaud–Corvaja–Zannier 用 Schmidt 子空间定理证明 $\gcd(a^n-1,b^n-1)\le\exp(\varepsilon n)$（$a,b$ 乘法独立，$n$ 充分大），Corvaja–Zannier 推广到 S-单位 — [Corvaja–Zannier, arXiv math/0311030](https://arxiv.org/pdf/math/0311030)。这类结果需要**固定项数**；$C$ 是 $K$ 个 $\{2,3\}$-单位之和，项数随 $K$ 增长。
- 固定 $K$ 的有限性在 3x+1 中平凡【证】：由乘积恒等式 $\prod_j(3+1/x_j)=2^S$ 得 $3^K<2^S\le4^K$，即 $S\le2K$，固定 $K$ 只有有限个字。Belaga–Mignotte 对 $3x+d$、固定奇长给出的循环有限性及计数 $\le d\,k^c$ 属于 $d$ 一般的情形 — [Belaga–Mignotte, Exp. Math. 7](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)。

### Inferences
- 环论只能"换坐标"：理想 $(D)$、$(\theta-3)$、$\mathfrak p$ 的成员关系都与 $D\mid C$ 等价。要得到排除力，必须引入环论之外的**尺寸**信息。$K\mid S$ 的定理 B 用的正是乘积恒等式这种尺寸信息，而不是理想结构。
- 子空间定理/Levin 型 gcd 界（$\gcd(D,C)\le H^\varepsilon$，排除代数例外）若对一致于 $K$ 的项数成立，即可直接推出无循环（因为循环要求 $\gcd=D$）。但已知形式的常数对项数呈指数依赖，一致版本是开放问题，强度与原问题同级【猜】。这与用户记忆"GCD 猜想：Levin 型 $A^*$ 全局形式对固定 $R$ 成立、一致于 $R$ 开放"完全吻合。
- 对 $an+bc$ 的三层拆分而言，环论视角在 $a$ 层（多项式）有内容（F3 的来源），在 $a=3$ 固定后内容消失。

### Gaps
- 没有读到 Corvaja–Zannier 及 Levin 对"项数随参数增长"的显式依赖，无法给出一致版本到底差多少。
- 没有逐一计算 $g>1$ 时**最高**分圆因子 $\Phi_g^{\hom}$ 的见证失败率，只测了 $D_1$。

## 问题二：赋值论——能否按某种规范选取 $p\mid D$，证明 $v_p(C)<v_p(D)$？

### Takeaway
不可行。对每个非平凡字，必有某个 $p$ 满足 $v_p(C)<v_p(D)$；这一点与"无循环"同义，并已在 $S\le22$ 内逐字验证。但**任何规范选择**都有反例字：最大素因子 $P(D)$、最大素数幂、"本原"素因子、最小素因子、分圆因子 $D_1$，在 $S\le22$ 内全部失败。最自然的反例正是障碍集里的循环：$3x+13$ 的 131 循环所在的字，$P(D)=186793$ 整除 $C$；$3x+5$ 的 187、347 循环所在的字，71 与 14303 都整除 $C$。启发式上，在最危险的长度类里 $\log_2P(D)$ 远小于 $\log_2\#\text{字}$，所以对规范素数 $p$，满足 $p\mid C$ 的字的数量会以指数增长。

### Cited Findings
- 逐字统计【算，`val_aper.py 22`】：$2\le S\le22$、$D>0$、非周期字共 3,446,252 个（含轮换，已去掉 1,438 个周期字和平凡字），**每个**字都有见证素数，这在 $S\le22$ 内重新验证了无循环。见证素数个数的分布：1 个 842,756，2 个 1,605,575，3 个 621,506，4 个 344,135，$\ge5$ 个 32,280。在 $D$ 为合数的字中，有 84,627 个**只有唯一**见证。

  | 规范选择 | 失败字数（该 $p$ 满幂整除 $C$） | 比例 | 首个反例 |
  |---|---|---|---|
  | 最大素因子 $P(D)$ | 6,688 | 0.19% | $(S,K)=(8,4)$，$s=(0,1,3,6)$，$D=175=5^2\cdot7$，$7\mid C$，仅 5 见证 |
  | 最大素数幂 $p^{v_p}$ | 3,864 | 0.11% | $(11,3)$，$s=(0,1,5)$，$D=43\cdot47$，仅 43 见证 |
  | "本原"素因子（不整除任何 $2^s-3^k$，$s\le S$，$k\le K$，$(s,k)\neq(S,K)$） | 1,517（在 3,029,470 个有本原素因子的字中） | 0.05% | $(15,6)$，$s=(0,1,3,5,8,9)$，$D=7\cdot23\cdot199$，本原素数为 7、23，**都**整除 $C$，仅 199 见证 |
  | 最小素因子 | 248,643 | 7.2% | — |
  | 分圆因子 $D_1$（$g>1$） | 34,031 | 2.5% | $(6,2)$，$s=(0,1)$ |

  另有 416,782 个字（12%）所在的 $(S,K)$ **没有**任何"本原"素因子：$D$ 的每个素因子都已整除某个更小的 $2^s-3^k$。所以二元序列 $2^S-3^K$ 不满足 Zsigmondy 型定理，这条路在定义层面就不完整。
- 障碍集里的循环就是天然反例【算，`obstr.py`】。$3x+13$ 的 131 循环：$K=15$，$S=24$，$D=2^{24}-3^{15}=2428309=13\cdot186793$，$v_{186793}(C)=1=v(D)$，$v_{13}(C)=0$。把这个字当作 $3x+1$ 的字看，**最大素因子失败**，唯一见证是 13，而 13 被 $c=13$ 吸收。$3x+5$ 的 187、347 循环：$K=17$，$S=27$，$D=5\cdot71\cdot14303$，71 与 14303 都整除 $C$，唯一见证是 5。$5x+1$、$181x+1$ 的循环有 $D\in\{3,7\}$ 为素数且 $p\mid C$；$3x-1$ 的 17 循环有 $|D|=139$ 为素数且整除 $C$；$3x-1$ 的 $\{5,7\}$ 有 $D=-1$，没有任何素数。F3 实例：$13x+9$ 的 $D=3^2\cdot211$，$61x+9$ 的 $D=3^2\cdot3907$，都是大素数整除 $C$，3 由 $c=9$ 吸收。
- 规模对比【算，`pd.py`】：在最危险的长度类 $K=\lfloor S/\log_23\rfloor$ 上，$\log_2P(D)$ 常常远小于 $\log_2\binom{S-1}{K-1}$。例：$S=52$ 时 $D=5\cdot7\cdot233\cdot877\cdot25121\cdot14753$，$\log_2P=14.6$，而 $\log_2\#\text{字}=46.1$；$S=80$ 时 $\log_2P=18.6$，$\log_2\#\text{字}=72.2$。按等分布启发式，$P(D)\mid C$ 的字约有 $\#\text{字}/P(D)$ 个，是天文数字【猜】。
- $P(2^S-3^K)\to\infty$ 只是定性结论：Mahler 推广 Thue，证明 $|3^m-2^n|$ 的最大素因子随 $\max(m,n)$ 趋于无穷 — [arXiv 2604.27490 引述](https://arxiv.org/pdf/2604.27490)（预印本，未核实原文）；Bugeaud 给出 $P[ax^m+by^n]$ 有效趋于无穷 — [Bugeaud 1998, Acta Ostrav.](https://dml.cz/bitstream/handle/10338.dmlcz/120540/ActaOstrav_06-1998-1_8.pdf)。Stewart 对 $a^n-b^n$（**同指数**）给出 $P\gg n^{1+c/\log\log n}$ — [Stewart, On divisors of Lucas and Lehmer numbers](https://arxiv.org/pdf/1008.1274)。这些下界都只是 $\log D$ 的多项式量级，远小于 $2^{0.95S}$ 级的字数。
- 有限域视角【证，自证】：在 $\mathbb F_p$（$p\mid D$）中，$C\equiv0\iff\sum_i3^{-i}2^{s_i}\equiv0$，这是子群 $\langle2,3\rangle\subset\mathbb F_p^*$ 中 $K$ 个元素的和。当 $p$ 较小，或 $\operatorname{ord}_p(2)$、$\operatorname{ord}_p(3)$ 较小时，由 Cauchy–Davenport 型和集增长，$K$ 稍大就能取遍所有剩余类，包括 0。所以"小阶 $p$"与"Wieferich 型 $p$"（$v_p(D)\ge2$）都不能作为通用见证。
- abc 能给什么【证，在 abc 成立的前提下】：对 $2^S=3^K+D$ 用 abc，得 $\operatorname{rad}(6D)\gg_\varepsilon2^{S(1-\varepsilon)}$，从而 $|2^S-3^K|\gg2^{(1-\varepsilon)S}$，且 $\prod_{p\mid D}p^{v_p(D)-1}\ll2^{\varepsilon S}$（$D$ "几乎无平方因子"）。代入乘积恒等式 $x_{\min}\le1/(2^{S/K}-3)$，只能得到 $x_{\min}\ll K\,2^{\varepsilon S}$ 量级，推不出矛盾；这与前轮"$x_{\min}\ll|c|a^\varepsilon$"的结论一致。Rozier 2023 用 abc 提高"除一项外全奇"的有限 Collatz 序列起点的下界，摘要说两猜想乍看无关，没有声称排除循环 — [Rozier, arXiv 2306.15284](https://arxiv.org/abs/2306.15284)。abc 的状态：用户记忆称 2026 年末已有 Lean 检验的证明；本轮检索到的网页摘要仍称 abc 未证明。两者冲突，本轮未核实，这里只把 abc 当作假设使用。

### Inferences
- 赋值判据"$\exists p\mid D:\ v_p(C)<v_p(D)$"就是"无循环"本身。任何规范的 $p$ 选择，若只依赖 $(S,K)$ 和 $D$ 的因子结构，就必然在某些字上失败，因为同一个长度类里的字数远大于单个素因子 $p$，$C\bmod p$ 会取遍所有剩余类。131、187、347 三个障碍循环直接给出反例：大素因子满幂整除 $C$，唯一见证是被 $c$ 吸收的小素数。
- 能逃过这一点的只有"**依赖字 $w$** 的 $p$ 选择"，例如"$C$ 与 $D$ 的某个公共结构决定的 $p$"。但证明这样的 $p$ 存在，就是证明 $\gcd(C,D)<D$，回到问题一第 (iv) 项的一致 gcd 界，强度与原问题同级【猜】。
- 对三层拆分 $an+bc$：赋值方法在 c 层就是本原加数 $c(w)=D/\gcd(D,C)$ 的计算，"$c(w)=1$"无法通过选取单个素数排除。障碍集（$c=13$、$c=5$、$c=9$ 的循环）说明，大素数整除 $C$ 是常态，小素数作见证也是常态。
- 部分可行的仅有：(a) $D$ 为素数的长度类，任意 $p$ 都等价于整个判据，不构成简化；(b) abc 推出 $v_p(D)\le1$ 几乎处处成立，可以把"满幂"条件简化为"$p\mid C$"，但不减少需要检查的素数。

### Gaps
- 没有找到 $P(2^S-3^K)$ 的有效显式下界原文（Mahler 是无效的；Bugeaud 的有效版本只读到摘要）。
- 等分布启发式（$C_w\bmod p$ 在字上近似均匀）没有严格证明，只在 $S\le22$ 的统计上与之相符（各规范 $p$ 的失败率约为 $1/p$ 量级）。
- abc 已被证明一说与检索结果冲突，未独立核实。
