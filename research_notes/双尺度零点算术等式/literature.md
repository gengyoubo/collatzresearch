# 双尺度零点等式 $B_pC_q=B_qC_p$ 的数论文献：$2^a-3^b$ 的 gcd、$\ell$-进赋值与 S-单位方程

（调研日期 2026-12-23。标记：**【文献·已证】** 有原始来源的定理；**【文献·二手】** 只见于综述或二手引用、未读原文；**【推】** 本笔记的推导，未见于文献；**【启】** 启发式。）

设置回顾（取自 [reports/负状态子图与负段长度上界.md](../../../reports/负状态子图与负段长度上界.md)）：$B_p=(2^p-3^{r_p})^2$，$C_p$ 是由奇偶字决定的 $\sum 3^{i}2^{a_i}$ 型和（即 Böhm–Sontacchi / Halbeisen–Hungerbühler 的 $\varphi(s)$）。那份报告的核心结论是：(L1)–(L4) 型局部条件只是"三条独立有理 Terras 轨道"的商，**有理循环（包括负循环、$3x+5$ 循环）都满足它们**。下面所有文献结论都要放在这个背景下读：一个对所有有理循环都成立的等式，不可能单独迫使字周期。

## 问题一：$\gcd(2^a-3^b,\,2^c-3^d)$ 的已知上界与结构

### Takeaway
无条件、但**不可有效化**的结论已有：把 $2^a-3^b$ 写成 $3^b(u-1)$，$u=2^a3^{-b}$ 是 $\{2,3\}$-单位；Bugeaud–Corvaja–Zannier 及其 S-单位推广（Corvaja–Zannier、Hernández–Luca）给出：只要 $u,v$ 乘法独立，$\gcd(u-1,v-1)\le\max(|u|,|v|)^{\varepsilon}$，例外有限。乘法相关（$(a,b)\parallel(c,d)$）时 gcd 必含公共因子 $2^g-3^h$ 及其分圆因子，这正是用户记忆中"naive GCD 猜想因分圆因子而假"的来源。所有这些界的常数都不可计算，无法直接用于具体的 $p,q$。

### Cited Findings
- 【文献·已证】Bugeaud–Corvaja–Zannier, *An upper bound for the G.C.D. of $a^n-1$ and $b^n-1$*, Math. Z. 243 (2003) 79–84：$a,b\ge2$ 乘法独立时，对任意 $\varepsilon>0$，$n$ 充分大时 $\gcd(a^n-1,b^n-1)\le\exp(\varepsilon n)$；证明用 Schmidt 子空间定理（不可有效）。— [DOI 10.1007/s00209-002-0449-z](https://doi.org/10.1007%2Fs00209-002-0449-z)；表述见 [arXiv 2606.07959](https://arxiv.org/abs/2606.07959)、[MPIM 摘要](https://www.mpim-bonn.mpg.de/print/6588)
- 【文献·二手】该界近乎最优：由 Adleman–Pomerance–Rumely 可得无穷多 $n$ 使 gcd $\ge\exp(\exp(c\log n/\log\log n))$。— [MPIM 摘要 (Cohen–Sonn 引述)](https://www.mpim-bonn.mpg.de/print/6588)
- 【文献·二手】Corvaja–Zannier 与 Hernández–Luca（2003，独立）把 $a^n,b^n$ 换成任意乘法独立的 S-单位整数 $u,v$：$\gcd(u-1,v-1)<\max(|u|,|v|)^{\varepsilon}$，例外有限。— [Corvaja–Zannier, arXiv math/0311030](https://arxiv.org/pdf/math/0311030)；[Silverman, arXiv math/0407415](https://arxiv.org/abs/math/0407415)（Monatsh. Math. 145 (2005)）指出 Vojta 猜想（对爆破）蕴含该型 gcd 界，在 S-单位情形恢复上述定理。
- 【文献·二手】Levin (2019) 推广到多变量：对 S-单位点 $\mathbf u$，$\log\gcd(f(\mathbf u),g(\mathbf u))<\varepsilon\max h(u_i)$，**除去一个真 Zariski 闭集**。这就是用户记忆里"Levin 式 $A^*$"——例外集合是代数的（子环面平移），对应分圆/Aurifeuillean 因子。— [Xiao, arXiv 2110.01751](https://arxiv.org/pdf/2110.01751)；最新的定量化（理想成员证书）见 [arXiv 2611.11341](https://arxiv.org/pdf/2611.11341)
- 【文献·已证】Nguyen-Dang (arXiv 2606.07959, v2 2026-08)：$a,b$ 乘法独立时，任何满足线性递推且对所有 $n$ 同时整除 $a^{n+N}-1,b^{n+N}-1$ 的整数序列最终是周期的；$\gcd(a^n-1,b^n-1)$ 本身满足线性递推当且仅当 $a,b$ 乘法相关。— [arXiv 2606.07959](https://arxiv.org/abs/2606.07959)
- 【文献·已证】Zsigmondy：$3^n-2^n$ 对每个 $n\ge2$ 都有本原素因子（$3-2=1$ 只排除 $n=1$；$3+2=5$ 非 2 的幂，$n=2$ 不例外）。— [Wikipedia: Zsigmondy](https://en.wikipedia.org/wiki/Zsigmondy%27s_theorem)；本原部分见 [OEIS A109325](https://oeis.org/A109325)、[A129734](https://oeis.org/A129734)
- 【文献·已证】Pillai 型：Stroeker–Tijdeman (1982) 证明 $c>13$ 时 $|3^x-2^y|=c$ 至多一个正整数解。Ellison (1971) 用 Baker 方法给出 $|2^x-3^y|>2^xe^{-x/10}$（$x$ 充分大；原文阈值在综述摘录中被截断，常见引述为 $x\ge12$，未核实）。— [Waldschmidt, Perfect Powers: Pillai's works…, arXiv 0908.4031](https://arxiv.org/pdf/0908.4031)；[Ellison 原文 numdam](https://www.numdam.org/article/STNB_1970-1971____A10_0.pdf)；[Bennett, Pillai](https://secure.math.ubc.ca/~bennett/B-Pillai.pdf)

### Inferences
- 【推】$\gcd(2^p-3^{r_p},2^q-3^{r_q})=\gcd(u_p-1,u_q-1)$（两者与 6 互素，可把 $3^{-r}$ 当单位去掉），$u_p=2^p3^{-r_p}$。$u_p,u_q$ 乘法相关 $\iff$ $(p,r_p)\parallel(q,r_q)$。相关时，设 $(p,r_p)=m(g,h)$，$(q,r_q)=m'(g,h)$，则 $2^g-3^h$ 及 $\Phi_d$ 型因子 $\prod_{d\mid\gcd(m,m')}\Phi_d(2^g,3^h)$ 是公因子，gcd 指数级大。不相关时 gcd 次指数（无条件但不可有效）。
- 【推】在用户设置里 $r_p/p,\ r_q/q$ 都接近 $\beta=\log2/\log3$。若 $p\ne q$ 且两者都取"最优" $r$，比例 $p:r_p=q:r_q$ 只在 $(p,r_p),(q,r_q)$ 是同一原始向量 $(g,h)$ 的倍数时发生；因此 gcd 的"大"情形正好对应**周期字**（周期 $g$ 的字在尺度 $mg$ 上）。这是"代数例外 = 周期结构"的数论对应。
- 【推】于是 $B_pC_q=B_qC_p$ 推出 $B_p/\gcd(B_p,B_q)\mid C_p$。非相关情形 $\gcd(B_p,B_q)\le \max(B_p,B_q)^{\varepsilon}$（有限例外外），所以 $C_p$ 必须被 $B_p$ 的"几乎全部"整除，即 $C_p/B_p$ 几乎是整数——这恰好是"尺度 $p$ 上有理循环点几乎是整数"的条件，并不比单尺度条件强多少。

### Gaps
- Hernández–Luca 原文标题/期刊未直接取得（二手引用一致指向 2003）。
- 没有找到 $\gcd(2^a-3^b,2^c-3^d)$ 的**有效**（可计算常数）上界；所有已知界经由子空间定理，不可有效化。
- 没找到专门研究 $\gcd(2^p-3^{r_p},2^q-3^{r_q})$ 在 $r\approx\beta p$ 窄带内分布的文献。

## 问题二：$\ell$-进赋值 $v_\ell(2^a-3^b)$ 与 $v_\ell(\varphi(s))$

### Takeaway
$v_2,v_3$ 是平凡的（$2^a-3^b$ 与 6 互素；$\varphi(s)$ 的 3-进赋值为 0、2-进赋值为最小指数）。对 $\ell\ge5$，$\{(a,b):\ell\mid2^a-3^b\}$ 是 $\mathbb Z^2$ 的子格 $\Lambda_\ell$，格上 $v_\ell$ 由 $\ell$-进对数的线性型 $a\log_\ell2-b\log_\ell3$ 决定（LTE 的二元版本），上界由 Yu 的 $p$-进对数线性型给出（本次未取得原文）。没有找到对 $\varphi(s)$ 的 $\ell$-进赋值的系统文献。

### Cited Findings
- 【文献·已证】Collatz 循环方程：长 $K+L$、含 $K$ 个奇步的循环元素 = (2、3 幂积之和)/($2^{K+L}-3^K$)，由此有 $\delta<(K+L)/K$（$\delta=\log3/\log2$）及其上界；Eliahou 用连分数得 $K>10^7$ 量级，Hercher–Puchert 改进到 $K>7.2\cdot10^{10}$。— [Hercher, JIS 26 (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)
- 【文献·已证】$3x+d$ 循环的显式公式，分母为 $2^{n_1+\dots+n_k}-3^k$；固定 $d$ 与奇长度 $k$ 只有有限多个循环；Belaga 的最小元界是 $k$ 的多项式。— [Kaneda, Fibonacci Quarterly 53-2](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)
- 【文献·二手】Belaga–Mignotte 称 $2^j-3^k$ 为"Collatz 数"，制作了 $l\le114$ 的 $2^l-3^k$ 因子分解表；$d$ 整除 $2^{K+L}-3^K$ 时 $3x+d$ 拥有大量原始循环（因为任意字的 $\varphi(s)$ 乘 $d/(2^{K+L}-3^K)$ 都是整数）。— [Belaga–Mignotte, Exp. Math. 7(2)](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)；[Holden, FQ 49-2](https://www.mathstat.dal.ca/FQ/Papers1/49-2/HoldenD.pdf)；[Lagarias 注释书目 II](https://arxiv.org/pdf/math/0608208)
- 【文献·二手】Cox 猜想：$3n+d$ 循环存在仅当 $d\mid2^{K+L}-3^K$（未证）。— [Cox, JIS 15](https://cs.uwaterloo.ca/journals/JIS/VOL15/Cox/cox10.pdf)
- 【文献·已证】Halbeisen–Hungerbühler 的拼接公式与有理循环长度最优界（报告已引）。— [Halbeisen–Hungerbühler PDF](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)

### Inferences
- 【推】$v_2(2^a-3^b)=v_3(2^a-3^b)=0$（$a,b\ge1$）。$\varphi(s)=\sum_{i=0}^{k-1}3^{k-1-i}2^{a_i}$（$0\le a_0<\dots$）：$v_3(\varphi)=0$（末项 $3^0 2^{a_{k-1}}$，其余项被 3 整除），$v_2(\varphi)=a_0$。所以 $B_p,B_q$ 与 6 互素，$C_p,C_q$ 的 2、3 部分完全由字首决定，**2、3 进赋值不提供任何约束**。
- 【推】$\ell\ge5$：映射 $(a,b)\mapsto 2^a3^{-b}\bmod\ell$ 的核 $\Lambda_\ell$ 的指数等于 $\langle2,3\rangle\subset(\mathbb Z/\ell)^\times$ 的阶。对 $(a,b)\in\Lambda_\ell$，$2^a3^{-b}\in1+\ell\mathbb Z_\ell$，$\log_\ell$ 在其上是等距，故 $v_\ell(2^a-3^b)=v_\ell(a\log_\ell2-b\log_\ell3)$。因此 $\ell^e\mid B_p$ 等价于 $(p,r_p)$ 落入一个指数 $\asymp\ell^{e}$ 的子格（$e\ge1$ 时额外提升条件是线性的）。$B_p,B_q$ 同被 $\ell^e$ 整除 = 两个向量同落该子格——与问题一的"乘法相关"互为局部版本。
- 【推】系数范围：$k$ 个奇步、总长 $n$ 的字，$a_i$ 严格递增且 $a_{k-1}\le n-1$，故 $3^k-2^k\le\varphi(s)\le2^{n-k}(3^k-2^k)$（下界 $a_i=i$，上界 $a_i=n-k+i$），对应有理周期点 $x\in[(3^k-2^k)/(2^n-3^k),\,2^{n-k}(3^k-2^k)/(2^n-3^k)]$。这与 Böhm–Sontacchi 型最小/最大元估计一致，但此处推导未逐字核对原文。
- 【启】$C_p$ 与 $C_q$ 的模 $\ell$ 值随字的变化近乎均匀分布（字有指数多个），所以单个 $\ell$ 的同余条件过滤掉的比例约 $1/\ell$，对指数多的候选无决定性作用——与报告"固定模数同余无法加强"一致。

### Gaps
- Yu Kunrui 的 $p$-进对数线性型界（给出 $v_\ell(2^a-3^b)\ll\ell\cdot\log a\log b$ 型上界）本次未取得原文 URL，未核实具体常数。
- 未找到研究 $v_\ell(\varphi(s))$ 随字分布、或 $\ell\mid\varphi(s)$ 强迫字结构的文献。
- Böhm–Sontacchi (1978) 原文未取得。

## 问题三：$(2^S-3^K)\mid\varphi(s)$ 能否迫使字结构（周期/旋转）

### Takeaway
没有任何已知定理说整除性 $(2^S-3^K)\mid\varphi(s)$ 迫使字周期。已证的非存在结果（Steiner 1-循环、Simons–de Weger $m\le68/75$、Hercher $m\le91$、Knight 2026 高循环）全部依靠**大小估计 + $|S\log2-K\log3|$ 的对数线性型下界/连分数**，加上计算到 $X_0\approx 2^{71}$ 的验证，而非 $\ell$-进或 gcd 论证。反过来，$3x+d$ 理论说明整除性是"可满足的"：取 $d=2^S-3^K$ 时**每个**字都给出整数循环，所以单靠"$\varphi\equiv0$ 模某个 $2^S-3^K$ 因子"的算术等式无法排除非周期字。

### Cited Findings
- 【文献·已证】Steiner (1977/78)：除平凡循环外不存在 1-循环。— 二手：[arXiv 2205.10582](https://arxiv.org/pdf/2205.10582)、[Helms 笔记](https://www.uni-kassel.de/fg_pur/helms/math/collatz/CollatzLoopConcatenated1.pdf)
- 【文献·已证】Simons–de Weger, *Theoretical and computational bounds for m-cycles of the 3n+1 problem*, Acta Arith. 117 (2005) 51–70：$m\le68$ 无非平凡 $m$-循环；后续（de Weger）到 $m\le75$。— [Hercher arXiv 2201.00406](https://arxiv.org/abs/2201.00406v3)
- 【文献·已证】Hercher (JIS 2023)：不存在 $m\le91$ 的 $m$-循环；证明链为"$\sum T(n_i)$ 上界 → $(K+L)/K$ 落入 $(\delta,\delta+\epsilon)$ → 区间内最小分母（连分数）→ $K$ 下界迭代"。另有勘误修正 Theorem 21 证明中的一个不等式，不影响结论。— [JIS 论文](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)；[勘误](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
- 【文献·已证】Knight, *Collatz high cycles do not exist*, Discrete Math. 349(3) (2026) 114812。本次未找到其 Lean 形式化（项目记忆中称 Christoffel 字 gcd=1 已在 MechanicalWord.lean 中，属于项目内部）。— [researchr 书目](https://researchr.org/publication/Knight26/bibtex)
- 【文献·已证】旋转不变性：循环的局部极小的任何轮换给出同一结果（循环元素对字的轮换等价）。— [Hercher JIS](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)

### Inferences
- 【推】"两个尺度上同时为零"在有理层面自动成立于以下情形：(i) 字在尺度 $g$ 上周期、$p,q$ 都是 $g$ 的倍数（此时 $C_p/B_p$ 与 $C_q/B_q$ 都是同一个有理周期点的函数）；(ii) 任何 $3x+D$ 系统的真循环，只要等式只用到 $\varphi$ 与 $2^S-3^K$ 的比值（项目记忆"b 层条件对 $D_u$ 盲"）。所以若等式 $B_pC_q=B_qC_p$ 对 $3x+D$ 的非周期循环也成立，它就**不可能**迫使周期性；必须先检查它是否用到了 $D=1$。
- 【推】反之，若能证明 $B_pC_q=B_qC_p$ 仅在 $(p,r_p)\parallel(q,r_q)$ 时可解，结合问题一，就把"周期"与"乘法相关"连起来了；但目前已知的 gcd 定理只在有限例外外成立且不可有效，无法排除具体的大 $p,q$。

### Gaps
- 未找到任何"$\varphi(s)\equiv0\pmod{2^S-3^K}$ 迫使字为某字的幂"的定理或反例研究；也未找到用两个尺度同时整除来约束循环的文献。
- Knight 2026 的方法细节（是否用到旋转/Christoffel 结构）本次未读原文。

## 问题四：S-单位方程（Evertse–Schlickewei–Schmidt）能否说明"双尺度零点"只有退化解

### Takeaway
ESS 给出 $a_1x_1+\dots+a_nx_n=1$ 在秩 $r$ 群中**非退化**解个数 $\le\exp((6n)^{3n}(r+1))$，只依赖项数 $n$ 和秩。用户的方程项数随 $p,q$ 增长（$C_p$ 有约 $k\approx\beta p$ 项，乘开后 $B_pC_q-B_qC_p$ 有 $O(pq)$ 项），而且系数固定为 $\pm1$ 的 $\{2,3\}$-单位和——这正是 ESS **不能**用的情形：ESS 是对固定 $n$、变动单位的有限性，而且"退化解"（存在零子和）不等于"周期字"。结论：ESS 本身不能证明只有周期解。

### Cited Findings
- 【文献·已证】Evertse–Schlickewei–Schmidt, *Linear equations in variables which lie in a multiplicative group*, Ann. Math. 155 (2002) 807–836：非退化解（无真非空子和为零）个数 $\le\exp((6n)^{3n}(r+1))$；指数形式各处摘录略有不同（Evertse 讲义给 $e^{(6n)^{4n(r+1)}}$），需查原文。— [Annals](https://annals.math.princeton.edu/2002/155-3/p04)；[Evertse 讲义](https://pub.math.leidenuniv.nl/~evertsejh/04-toronto.pdf)
- 【文献·已证】$n=2$ 时 Beukers–Schlickewei 界 $2^{9(r+1)}$；对秩的线性依赖最优（Erdős–Stewart–Tijdeman 构造）。— [arXiv 2605.28781](https://arxiv.org/pdf/2605.28781)；[Evertse–Zannier 函数域推广 arXiv math/0401231](https://arxiv.org/abs/math/0401231)

### Inferences
- 【推】ESS 的正确用法：把 $p,q$ 固定、把字的"块数"固定为 $m$（$m$-循环），则 $C_p$ 只有 $2m$ 个单项式（项目记忆"$c$ 恰有 $2m$ 个单项式"），方程变为固定项数 $n\approx 4m^2$ 的 S-单位方程，$r=2$。此时 ESS 给出非退化解有限（个数 $\le\exp((6n)^{3n}\cdot3)$，天文数字），但**无法**判断这些有限解是否只有周期型；退化解（零子和）需要单独分析，可能对应块的成对抵消，未必是周期。
- 【推】$m$ 不固定时，项数无界，ESS 无效；这与 Simons–de Weger / Hercher 只能处理有界 $m$ 的局面一致——S-单位方法本质上也是"有界块数"工具。

### Gaps
- 未找到把 Collatz $m$-循环方程直接作为 S-单位方程、用 ESS/子空间定理处理的文献。

## 问题五：2026 年 abc 等进展对上述问题的影响

### Takeaway
据单一来源报道，OpenAI 于 2026-12-11 发布 abc 猜想证明预印本并通过 MIT Sutherland 的第三方形式验证（两处失败据称在四项情形的例外集，与整数 abc 无关）；IUT 的 Lean 形式化仍处早期。即便 abc 成立，它给出 $|2^p-3^r|\gg_\varepsilon 3^{r(1-\varepsilon)}$ 型 Pillai 强形式下界，但**不直接**给出两数 gcd 的界（gcd 界需要 Vojta 对爆破，Silverman 2005）；Rozier 已指出 abc 不适用于循环问题（项目记忆）。

### Cited Findings
- 【文献·二手】OpenAI abc 证明，预印本日期 2026-12-11，经第三方形式验证；目前仅一个媒体来源。— [Xenospectrum](https://xenospectrum.com/en/openai-abc-conjecture-lean-mochizuki-iut/)
- 【文献·已证】Mochizuki 2026-04 报告：IUT Lean 形式化处于定义阶段。— [RIMS PDF](https://www.kurims.kyoto-u.ac.jp/~motizuki/Formalization%20of%20IUT%20(2026-04).pdf)
- 【文献·已证】Vojta（爆破）$\Rightarrow$ S-单位 gcd 界。— [Silverman arXiv math/0407415](https://arxiv.org/abs/math/0407415)

### Inferences
- 【推】对 $2^p-3^r=c$ 用 abc：$3^r\le K_\varepsilon\,\mathrm{rad}(6c)^{1+\varepsilon}\le K_\varepsilon(6|c|)^{1+\varepsilon}$，故 $|2^p-3^r|\gg_\varepsilon 3^{r(1-\varepsilon)}$，比 Ellison 的 $2^pe^{-p/10}$ 强；若 abc 带可计算常数，此界可有效化。但它控制的是 $|B_p|$ 的大小，不是 $\gcd(B_p,B_q)$，也不触及 $C_p$ 的字结构。

### Gaps
- OpenAI abc 证明的常数是否可计算、Lean 证明覆盖范围，本次未核实原始文件（项目记忆另有 openai/math 仓库指针）。
- 用户记忆称 Alpöge 于 12-07 宣布一般 Vojta 证明；若属实，Silverman 意义下 gcd 界（含代数例外集）将成为定理——本次未检索核实。
