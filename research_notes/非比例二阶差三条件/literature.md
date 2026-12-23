# 非比例窗口二阶差：文献与壁垒（2026-12-23）

记号沿用 [格距联合不等式](../../../reports/格距联合不等式.md)：$D=2^S-3^K$，$b_w=|D|/G$，线性形式 $L$ 的分母为 $b_w/\gcd(b_w,M_L)$，两点比较 $M_L\propto2^p-3^r$，二阶差 $M_L\propto(2^p-3^r)^2$。标记：【证】已证，【启】启发，【未证】宣称未核实。

## Q1：$\gcd(2^p-3^r,\,2^S-3^K)$ 的已知结果、有效性与 2026 年末状态

### Takeaway
一般的 gcd 上界（BCZ、Corvaja–Zannier、Levin）都来自 Schmidt 子空间定理，**不可有效化**。但对本问题有一个初等且完全有效的约化：$\gcd(2^p-3^r,2^S-3^K)$ 整除 $\gcd(2^N-1,3^N-1)$，其中 $N=|pK-rS|$ 是行列式。取 Farey 邻居 $|pK-rS|=1$，gcd 就**严格等于 1**，$P$ 可见性不需要任何深刻定理。2026 年 12 月的 Vojta 证明宣称与 gcd 有效界之间没有已核实的联系。

### Cited Findings
- Bugeaud–Corvaja–Zannier (Math. Z. 243 (2003) 79–84)：$a,b$ 乘法无关时，对任意 $\varepsilon>0$，除有限个 $n$ 外 $\log\gcd(a^n-1,b^n-1)\le\varepsilon n$；证明用子空间定理 — [DOI 10.1007/s00209-002-0449-z](https://doi.org/10.1007%2Fs00209-002-0449-z)；[MPIM 摘要](https://www.mpim-bonn.mpg.de/print/6588)
- OEIS A086892 记录 $a(n)=\gcd(2^n-1,3^n-1)$，并记有 Ailon–Rudnick 猜想：$a(n)=1$ 对无穷多个 $n$ 成立 — [OEIS A086892](https://oeis.org/A086892)
- Corvaja–Zannier：对乘法无关的 S-单位 $u,v\in\mathbb Z$，除有限个例外，$\gcd(u-1,v-1)<\max(|u|,|v|)^\varepsilon$。例外集是有限个一维子环面的平移（可有效确定）加上一个有限集（不可有效确定） — [arXiv math/0311030](https://arxiv.org/abs/math/0311030v2)
- Levin (Invent. Math. 2019, 493–533) 把这些结果推广到 S-单位处取值的多元多项式 gcd，并证明了代数环面爆破上 Vojta 猜想的特殊情形，工具同样是子空间定理；该文声明推广了 Bugeaud–Corvaja–Zannier、Hernández–Luca、Corvaja–Zannier 的结果 — [摘要（SUFE 学术简报）](https://academicnewsletter.sufe.edu.cn/info/451820)；前驱：[Silverman, arXiv math/0407415](https://arxiv.org/abs/math/0407415)
- Noubissie（arXiv 2611.11341，2026-11-08）：对"几乎单位"处取值的多项式，给出 Xiao 型 gcd 不等式（建立在 Levin、Corvaja–Zannier 之上）的**有效**加细，并显式界定例外超曲面的个数和总次数。摘要没有说明它是否覆盖 $\gcd(u-1,v-1)$ 这一具体情形 — [arXiv 2611.11341](https://arxiv.org/abs/2611.11341)
- Bajpai–Bennett 在有效 S-单位计算里用到了具体的 gcd，例如 $\gcd(2^{180}-1,3^{180}-1)=439564261361225$ — [arXiv 2308.05162](https://arxiv.org/pdf/2308.05162)
- Bugeaud（arXiv 2604.27490，2026-04）：给出 $|z^d-q_1^{a_1}\cdots q_t^{a_t}|$ 的有效下界。摘要没有专门处理 $2^a-3^b$ — [arXiv 2604.27490](https://arxiv.org/abs/2604.27490)
- **2026 年末 Vojta 状态**：
  - OpenAI 在 2026-12-12 宣布 Lean 形式化证明；Sutherland 的检查页（2026-12-15 更新）写明"all checks pass"，内容含 TruncatedVojta、EffectiveVojta、UnboundedVojta 三个模块。其中 EffectiveVojta 要求例外集与常数可计算（`Partrec`），另两者只断言 $\exists C$。该页同时说明"Lean 陈述是否对应论文主张"是另一回事，并未由这些检查解决；页面没有提到 S-单位或 gcd — [Sutherland vojta 页](https://math.mit.edu/~drew/vojta)
  - Wikipedia 称 Alpöge–匿名合作者–Claude 的 Lean 证明也经 Sutherland 验证（时间戳 12-13 至 12-16），两份形式化都"等待确认其陈述捕捉了问题本身" — [Wikipedia: Vojta's conjecture](https://en.wikipedia.org/wiki/Vojta%27s_conjecture)；[alpoge-anon-claude 仓库](https://github.com/AndrewVSutherland/alpoge-anon-claude)
  - 这与早期报道存在时间差：DataCamp 截至 12-08 的报道称 Alpöge 12-07 在 X 上的宣称只附带 41 个含 `sorry` 的 Lean 文件，当时"只有陈述、没有证明"（Daniel Litt 语）；该报道还说其中 abc 常数显式但为指数塔量级 — [DataCamp](https://www.datacamp.com/blog/abc-and-vojta-conjectures-claudes-new-proof-claims)

### Inferences
- 【证】**初等行列式约化**（本笔记推导，已用 Python 复核小值）。设 $d\mid2^p-3^r$ 且 $d\mid2^S-3^K$；因 $\gcd(D,6)=1$，2、3 模 $d$ 可逆。由 $2^{pK}\equiv3^{rK}\equiv2^{Sr}$ 得 $d\mid2^N-1$；由 $3^{rS}\equiv2^{pS}\equiv3^{Kp}$ 得 $d\mid3^N-1$，其中 $N=|pK-rS|$。所以
  $\gcd(2^p-3^r,2^S-3^K)\mid\gcd(2^N-1,3^N-1)=A086892(N)$。
  前几项为 $N=1..24$：1,1,1,5,1,7,1,5,1,11,23,455,1,1,1,85,1,133,1,275,1,23,47,455。对 $N\in\{1,2,3,5,7,9,13,14,15,\dots\}$，这个 gcd **恰为 1**。
- 推论：二阶差的 $M_L\propto(2^p-3^r)^2$，所以 $\gcd(b_w,M_L)$ 的素因子都整除 $\gcd(2^N-1,3^N-1)$。只要选 $(p,r)$ 使 $|pK-rS|=1$（$(r/p)$ 与 $K/S$ 是 Farey 邻居，即连分数相邻收敛子或中间分数），二阶差的分母就是**整个** $b_w$，包括 $P=\Phi_1$ 那一块。BCZ 的不可有效性因此被绕开：要的不是"一般 gcd 小"，而是"行列式小"，后者可以由选择保证。
- 代价是 Farey 邻居 $(p,r)$ 一般满足 $p\lesssim S$，且 $|\Lambda'|=|p\log2-r\log3|$ 由行列式恒等式 $S\Lambda'-p\Lambda=\pm\log3$ 决定，约为 $\log3/S$ 量级。这正是 [格距联合不等式](../../../reports/格距联合不等式.md) 里主项 $X\Lambda'^2$ 的估算前提。
- Vojta/abc 的新宣称即使成立，最多给出 $\gcd\le|D|^\varepsilon$ 型界，常数为天文数字。它们对本问题无用武之地，因为上面的初等约化已经给出精确值 1。

### Gaps
- 没有拿到 Levin 2019 的全文定理陈述：哥伦比亚大学的 PDF 无法解析，arXiv 版本也没找到。
- Noubissie 2611.11341 是否覆盖 $\gcd(u-1,v-1)$、常数多大，未读全文。
- 没有核实 OpenAI 或 Alpöge 的 Vojta 形式化是否包含 gcd 推论。

## Q2：三对数线性形式与"二阶差"型量的下界

### Takeaway
Baker/Laurent/Mignotte 的工具只处理 $\sum b_i\log\alpha_i$（$\alpha_i$ 为固定代数数、$b_i$ 为整数），或 S-单位方程 $\sum u_i=0$。$2^{2p}A-2\cdot2^p3^rB+3^{2r}C$ 中 $A,B,C$ 是循环元素的分子，高度约为 $|D|$，**不是固定的代数数**，所以这些工具不能直接给出它的非零性或下界。文献中没有找到把"二阶差"或"double Baker"用于 Collatz 或 S-单位的工作。

### Cited Findings
- Mignotte–Voutier "A kit for linear forms in three logarithms"（附 Laurent 的附录）用 Laurent/Waldschmidt 插值行列式给出三对数形式的显式下界，明显优于一般的 Matveev 型界。流程是：先用 Matveev 得 $B_1$，再在非退化情形用插值行列式得 $B_2$，退化情形回到 Laurent 的二对数界 $B_3$，迭代收缩 — [arXiv 2205.08899](https://arxiv.org/abs/2205.08899v2)；[演讲稿](https://ntrg.math.unideb.hu/PV2023Talk.pdf)
- Laurent 1994（Acta Arith. 66）：用插值行列式处理二对数形式，实对数情形常数降到 100 以下 — [IMPAN](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/66/2/108147/linear-forms-in-two-logarithms-and-interpolation-determinants)
- Bennett–Blass–Glass–Meronk–Steiner (1997) 改进了 Philippon 零点估计，处理三个正有理数的对数，正是为 Collatz 循环（Steiner 型）服务 — [JTNB 1997](https://jtnb.centre-mersenne.org/item/JTNB_1997__9_1_97_0.pdf)；[EuDML](https://eudml.org/doc/248016)
- 已发表的循环排除只用到 $\Lambda=S\log2-K\log3$ 的下界（Rhin）和链方程中的 $a_i\ge1$ — [Simons–de Weger v1.44](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)；[Hercher, arXiv:2201.00406](https://arxiv.org/abs/2201.00406)

### Inferences
- 【启】二阶差 $L=x_{t+2s}-2x_{t+s}+x_t$ 在两窗奇数个数相同的情形下化为 $\mu_Lx_0+\kappa_L$，$\mu_L\propto(2^p-3^r)^2/2^{2p}$。Baker 型输入只能控制 $|\Lambda'|$，因为 $|2^p-3^r|\approx3^r|\Lambda'|$，Laurent 的二对数界对它有效。$L$ 本身的非零性则等价于 $x_0\ne-\kappa_L/\mu_L$，这是关于循环点的算术命题，不是对数形式命题。所以 (N) 无法由三对数理论给出。
- 只有当 $L$ 能写成"$\Lambda'$ 或 $\Lambda$ 的多项式 + 可控误差"时，Baker 才进入；这时得到的是上界 $|L|\lesssim X\Lambda'^2$，正好是 (B) 的方向，而不是 (N)。

### Gaps
- 没有找到任何以"二阶差""double Baker"或二阶插值行列式处理 Collatz 循环的文献（多次检索为空）。
- 三对数显式常数（Mignotte–Voutier Thm 2.1）未摘录。

## Q3：Collatz 循环文献中的多尺度 / 元素差分 / 凸性论证

### Takeaway
主线文献（Steiner、Eliahou、Simons–de Weger、Hercher、Belaga/Kaneda）全部只用 $\Lambda$ 的逼近，加上元素尺寸的单调性或链式估计；没有找到以循环元素的差分、二阶差或凸性为核心的已发表论证。

### Cited Findings
- Eliahou 1993 用连分数得到非平凡循环的奇步数 $K>10^7$，后经 Hercher 等人推到 $K>7.2\cdot10^{10}$；Simons–de Weger 证明 $m\ge68$（2010 版推到 75/76） — [Hercher, JIS 26](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf)；[arXiv:2201.00406](https://arxiv.org/abs/2201.00406)
- Hercher：不存在 $m\le91$ 的 Collatz $m$-循环 — [arXiv:2201.00406](https://arxiv.org/pdf/2201.00406)
- Kaneda 给出 $(3x+d)$ 循环起点的显式公式，分母为 $2^{n_1+\cdots+n_k}-3^k$，并得 $a_{\min}<|d|k^C$（$C$ 有效） — [arXiv 1010.6206](https://arxiv.org/pdf/1010.6206)；[Fibonacci Quart. 53(2)](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)
- arXiv 2101.04067 把循环长度下界归结为对一切 $n,l<L$ 验证 $M_{l,n}/(2^l-3^n)\le m$ — [arXiv 2101.04067](https://arxiv.org/pdf/2101.04067)
- Rozier 2023 讨论的是假设 abc 时 shortcut 型有限序列起点的下界，摘要不涉及循环 — [arXiv 2306.15284](https://arxiv.org/abs/2306.15284)

### Inferences
- 【启】非比例二阶差在已发表文献中没有先例。最接近的是 Simons–de Weger 的多段（$m$ 个局部最小）链估计，它本质上是一阶的尺寸比较。

### Gaps
- 没有检到 Halbeisen–Hungerbühler、Brox、Lagarias 综述的全文，无法排除其中有二阶差的片段。

## Q4：壁垒——为什么这类方法通常失败

### Takeaway
最硬的壁垒是 Belaga–Mignotte 的 $3x+d$ 嵌入：任何只依赖字 $w$ 与 $|D|$、对 $d$ 尺度协变的论证，都会同时作用于 $3x+d$ 的循环，而后者确实存在。非比例二阶差的 $P$ 可见性（由 Q1 的行列式约化保证）恰好是一种非协变信息，所以它绕开了"$\Phi_1$ 盲"。剩下的 (N) 和 (B) 仍须分别对 $3x+P$、$3x-1$ 与负循环 $-5$/$-17$ 做反例测试。

### Cited Findings
- Belaga–Mignotte 把 3x+1 嵌入 $3x+d$ 族，把猜想拆成"无发散轨道"与"仅有有限多个循环"两部分，并给出循环表 — [Exp. Math. 7(2) 1998](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)
- 小 $d$ 下 $3x+d$ 循环的个数近似服从 Poisson 分布 — [Cox, JIS 15](https://cs.uwaterloo.ca/journals/JIS/VOL15/Cox/cox10.pdf)
- Holden 用 Belaga 的 "Collatz numbers" $2^j-3^k$ 构造 $3x+d$ 的本原循环 — [Holden, Fibonacci Quart. 49](https://www.mathstat.dal.ca/FQ/Papers1/49-2/HoldenD.pdf)
- 有理解对应 $3n+q$ 问题，已知界全部随 $q$ 线性缩放 — [Simons–de Weger v1.44](https://math.deweger.net/papers/[35a]SidW-3n+1-v1.44[2010].pdf)

### Inferences
- 【证】由 Q1 的约化：对 $3x+d$ 循环（$d=\pm b_w$ 的倍数），二阶差 $L$ 的分母是 $b_w/\gcd(b_w,(2^p-3^r)^2)$。$|pK-rS|=1$ 时它等于 $b_w$，于是 $L\in(1/b_w)\mathbb Z$ 对 3x+1 与 $3x+P$ 一视同仁。区分二者只能靠 (B)：在 $3x+P$ 的实现里，$L$ 以 $x$ 为单位的值相同，但 $b_w$ 可以等于 $P$ 本身。所以 (B) 必须证明 $|L|<1/\text{something}$ 依赖 $D>0$ 与 3x+1 特有的尺寸，而不是单靠格结构。这一点与格距笔记"$q$ 在两边相消"一致：可见性只保证 $L\in(1/b_w)\mathbb Z$，不保证 $|L|<1$ 有矛盾含义，矛盾仍需 $L\ne0$。
- 【启】(N) 的主要风险：二阶差没有循环平均强迫的变号，$L=0$ 在某些串上可能成立（例如 $x$ 在三点上恰好"几何线性"）。建议先在 $-5$/$-17$ 循环和 3x+13 实现上计算 Farey 邻居窗口的二阶差。
- 统一性壁垒：Farey 邻居 $(p,r)$ 随 $(S,K)$ 变，窗口位置 $t$ 也需统一选择；Hercher 型方法只在 $m$ 有界时得到指数尺寸，而 (B) 需要 $X\Lambda'^2<1$ 在所有位置成立。

### Gaps
- 没有找到 Belaga–Mignotte 是否讨论过"非尺度协变"判据的文献。
- 没有文献核验 Farey 邻居窗口的二阶差在负循环上的取值；这是一项计算，不是文献问题。
