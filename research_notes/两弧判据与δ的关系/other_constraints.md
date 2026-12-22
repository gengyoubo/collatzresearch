# 两弧证书失效区（近 log₂3 收敛分数、小 η）可用的其他约束

记号：$w$ 为本原圆字，长 $S$，重 $R$。$D=2^S-3^R>0$，$\eta=D/2^S$，$c=c(w)$，$G=\gcd(c,D)$，$q=D/G$。$x_j=c_j/D$ 是位置 $j$ 处的有理循环点，其中 $c_j$ 是从 $j$ 起旋转后的 $c$，满足 $c_{j+1}=(3c_j+D)/2$（奇步）或 $c_j/2$（偶步）。$\rho(w)=\min_{\text{切法}}|\Delta|/D$ 为两弧证书。

可信度标注：**[证]** 为纸笔证明（本文或项目笔记）；**[算]** 为数值检验，注明范围；**[猜]** 为启发式或推测。

本次脚本都在 `C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/`，分别是 [gap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap.py)、[gap2.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap2.py)、[strip.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/strip.py)、[band.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/band.py) 和 [relq.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/relq.py)。每个运行时间不超过约 2 分钟。

## 问题 1：多切口、格与 gcd 证书能否在近收敛分数类上给出 0<|Y|<D？

### Takeaway
两弧证书可以重写成"两个有理循环点之差"：$\Delta=D(x_b-x_a)$，所以 $\rho(w)=\min_{a\ne b}|x_a-x_b|$。所有 $\Delta$ 的 gcd **恰好等于 $G$**，因此用 gcd、LLL 或扩展欧几里得组合多个 $\Delta$，等价于直接计算 $G$，不构成证明。真正有效的加强是**去掉 $\Delta$ 中的 2、3 因子**。由于 $\gcd(G,6)=1$，这一步合法，并且对 $q$ 敏感。去因子后的证书 $\rho_6$ 在 $S\le16$ 的全部本原项链上都成功；在 $(27,17)$、$(46,29)$、$(65,41)$、$(149,94)$ 的样本中，它把两弧证书 100% 的失效几乎全部修复。它就是 [G9-inner](../../G9-inner.md) 中"切口差 $2^\ell3^v\mid n_t-n_u$"整数性机制的证书形式。

### Cited Findings
- **[证] 恒等式 $\Delta=D\,(x_b-x_a)$。** 由已验证的拼接恒等式 $c_{uv}D_u-c_uD_{uv}=-2^{S_u}\Delta$（[computation_invariants.md](../奇偶串的算术不变量/computation_invariants.md) 问题 2），并用 $c_u=2^{S_u}x_b-3^{R_u}x_a$，可得 $\Delta=D(c_u-x_aD_u)/2^{S_u}=D(x_b-x_a)$。这里 $a,b$ 是弧 $u$ 的起点和终点。等价写法是 $|\Delta|=|D_uD_v|\,|x_u^*-x_v^*|$，其中 $x_u^*=c_u/D_u$ 是弧 $u$ 自身的不动点。由此 $\rho(w)$ 等于有理循环点在排序后的最小间距，可以在 $O(S\log S)$ 时间内算出。**[算]** 在 2136 个 $S\le22$ 的随机本原字上，它与暴力 $O(S^2)$ 的 $\rho$ 完全一致，0 个不符。见 [gap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap.py)。
- **[证] 所有两弧 $\Delta$ 的 gcd 恰为 $G$。** 设 $y_j=qx_j$，它是 $3x+q$ 的整数循环。$\Delta=G(y_b-y_a)$。若 $d$ 整除所有 $y_b-y_a$，则偶步给出 $y/2\equiv y$，即 $d\mid y$；奇步给出 $(3y+q)/2\equiv y$，即 $d\mid y+q$。所以 $d\mid q$，又 $d\mid y$，而 $\gcd(y,q)=1$，故 $d=1$。$d$ 为奇数，因为 $y$ 的奇偶性混合出现。只取两段长为 1 的弧，就分别得到 $c_a/2$ 和 $(c_{a'}+D)/2$，它们与 $D$ 的 gcd 已经是 $G$，这一步就是对 $(c,D)$ 做欧几里得算法。**[算]** 在 2136 个字上 gcd(全部 Δ) ≠ G 的情况为 0。见 [gap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap.py)。这与 [G7-resultant.md](../../G7-resultant.md) §6 的结论相同：三切口 gcd 给出 $H\in\{G,5G\}$，且 $q>1\iff H<D$。
- **[证] 一般整系数组合（LLL 或 Dirichlet）对 $q$ 盲。** 每个 $\sum\alpha_i\Delta_i$ 都可写成 $A'c+B'D$，其中 $A',B'$ 为整数（先去掉 6 的幂）。它为 0 当且仅当 $q\mid A'$ 且 $B'=-A'y/q$。Dirichlet 原理保证系数小的组合能使 $|\cdot|<D$，但对 $q=1$ 的真循环，这个组合恰好是 0。所以"组合非零"不能从结构上证明，与 [G2-relativize.md](../../G2-relativize.md) §7"两半不可兼得"一致。（推导。）
- **[算] 四点形式 $x_a-x_b-x_c+x_d$（$\{a,b\}\ne\{c,d\}$）的数值。** 在 $(27,17)$、$(46,29)$ 的随机字与近机械字上各取 40 个，最小非零值的中位数为 0.0013–0.0061，最大为 0.074，都远小于 1。160 个字中没有出现精确为 0 的情况。这个值很小，但它的非零性没有结构上的保证，所以不是证书。见 [gap2.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap2.py) 第 [4] 段。
- **[证] 去 6 因子的两弧证书 $\rho_6(w)=\min_{a\ne b}\mathrm{free}_6(c_a-c_b)/D$。** 因 $G\mid\Delta$、$\gcd(G,6)=1$、本原字有 $\Delta\neq0$，所以 $G\mid\mathrm{free}_6(\Delta)$，于是 $q\ge1/\rho_6$。**结构来源：** 若旋转 $t,u$ 有长 $\ell_f$ 的公共前缀（共同未来），又有长 $\ell_b$、含 $v$ 个 1 的公共后缀（共同过去），则 $\Delta_{t,u}=3^{r}2^{-\ell_f}\Delta_{t+\ell_f,u+\ell_f}$，并且 $3^{v}\mid\Delta_{t,u}$。因此
  $$\mathrm{free}_6(\Delta_{t,u})\le D\,|x_t-x_u|\,/\,(2^{\ell_f}3^{v}).$$
  于是只要 $|x_t-x_u|<2^{\ell_f}3^{v}$，就有 $q>1$。在整数循环的语言里，这就是 [G9-inner.md](../../G9-inner.md) 第 44–46 行的 $2^\ell3^v\mid n_t-n_u$。**[算]** free₆ 在沿公共块平移下不变，抽查中 0 个失败（[strip.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/strip.py)）。
- **[算] $\rho_6$ 的成功率。** $S\le16$ 的全部 7550 条本原项链中，$\rho\ge1$ 有 143 条，$\rho_6\ge1$ 有 0 条，$\rho_6<1/q$ 的反例有 0 条（[relq.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/relq.py)）。近收敛分数类的样本（随机字与近机械字各半）：

  | 类 | η | ρ≥1 比例 | ρ₆≥1 比例 | ρ 中位数 | ρ₆ 中位数 |
  |---|---|---|---|---|---|
  | (27,17) | 0.038 | 1.00 | 0.00 | 4.24 | 0.023 |
  | (35,22) | 0.087 | 0.67 | 0.00 | 1.67 | 0.0028 |
  | (46,29) | 0.025 | 1.00 | 0.02 | 6.88 | 0.0079 |
  | (65,41) | 0.011 | 1.00 | 0.00 | 14.9 | 0.0074 |
  | (149,94) | 0.0093 | 1.00 | 0.00 | 17.7 | 5.8e-14 |
  | (485,306) | 0.0010 | 1.00 | 0.17（6 个中 1 个） | 164 | 0.064 |

  样本数依次为 100、100、100、60、40、15、6。见 [strip.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/strip.py)。
- **[算] G7 的二次两块证书 $Z$ 同样失效。** 在切于奇步的全部切口对上取最小的 free₆(Z)，失效比例为：(24,15) 0.83，(27,17) 0.97，(35,22) 0.98，(46,29) 1.00。$Z_{\min}/D$ 的中位数为 5–118，比两弧 ρ 更差。见 [gap2.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap2.py) 第 [5] 段。

### Inferences
- "多切口格"有两种用法。一是 gcd 或 LLL，它等价于计算 $G$，不构成证明。二是**单个、可证非零的元素加上 2、3 进去因子**。前一节的数据只支持第二种。原 ρ 失效的原因是阿基米德尺度：近收敛类的点 $x\sim 1/\eta$ 很大，相邻点间距超过 1。去 2、3 因子后，比较对象从"间距 vs 1"变为"间距 vs $2^{\ell_f}3^{v}$"，其中 $\ell_f+\ell_b$ 是两点共同上下文的长度。这里差出的是指数级的量。
- ρ₆ 并不是"计算 $G$"的变形。它只用一个结构元素和一次大小比较，也就是说成功的原因是可证明的，即存在长的重复因子，而不是数值上碰巧。

### Gaps
- 没有给出 ρ₆ 的理论上界。可以证明的保证增益只有约 $S$：由鸽笼原理，长为 $\lfloor\log_2S\rfloor$ 的双侧上下文必有重复。见问题 2 关于第四阶段的缺口。
- 3 弧及 $k$ 弧的去因子版本没有单独测试。按恒等式 $\Delta=D(x_b-x_a)$，任意可证非零的 $k$ 点形式都必须给出新的非零性论证，目前没有候选。

## 问题 2：大小约束（2^71、乘积公式、逐点 Z(w)）与两弧证书是否互补？是否存在两者都失效的区域？

### Takeaway
未去因子的两弧 ρ 与 $2^{71}$ 大小界属于同一类约束，都是阿基米德型的。**ρ 被大小界完全覆盖**：所有 ρ<1 的样本，其 $x_{\min}$ 都在 200 以下。因此 ρ 不提供互补信息，只是一个不依赖计算验证的弱化版本。两者都失效的区域就是第四阶段的幸存参数。真正与大小界互补的是去因子的 ρ₆：大小界排除不平衡的字（$Z(w)$ 小），ρ₆ 依赖长重复因子，对平衡字最强。第四阶段剩下的是"$Z(w)\ge0.31R$，同时最长双侧重复上下文短于约 73"的中等复杂度字。这一区域是否为空**未证明** [猜]。

### Cited Findings
- **[算] ρ 的标度律。** 对近机械字，$\log_2(\rho S/\mathrm{spread})$ 在所有测试类中稳定在 $-1.2$ 到 $-1.4$，即 $\rho\approx0.4\cdot\mathrm{spread}/S$，相当于点近似格状排列。对随机字，$\rho\approx\mathrm{spread}/S^2$ 量级，相当于生日碰撞。测试类为 (21,13) 到 (485,306)，另有 (100,60)、(200,120) 作对照，每类 60–200 个样本。失效比例主要由 $x$ 的尺度决定（$x\sim1/\eta$），而不是由 $S$ 决定：
  - (306,193)，η=0.068，随机字失效比例 0.33；
  - (27,17)，η=0.038，失效比例 1.00；
  - (100,60)，η=0.97，失效比例 0。

  见 [gap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap.py) 与 [gap2.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap2.py)。
- **[算] ρ<1 时 $x_{\min}$ 都很小。** 在 (24,15)、(35,22)、(111,70)、(176,111) 各 400 个随机字中，ρ<1 的字的最大 $x_{\min}$ 依次为 20、41、192、189。ρ<1 与"$x_{\min}$ 偏小"之间**没有**单调关系：在 (24,15) 中，ρ<1 的组的 $x_{\min}$ 中位数反而更大。见 [gap2.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/gap2.py) 第 [6] 段。
- **[证/引] 大小界。** 有理点满足逐点区间 $\frac{1}{3(e^\Delta-1)\pi_i}\le x_i<\frac1{3\eta\pi_i}$，所以 $m\approx1/(3\Delta\pi_{\max})$（[G10.md](../../G10.md) §1）。乘积公式给出 $0<\Lambda\le\sum_{x\text{ 奇}}1/(3x)$（[G2-stage4.md](../../G2-stage4.md) 一）。在 Bařina 的 $2^{71}$ 验证下，四组 $R<216172295973$ 的参数都被归为 $R\delta<3$（[G2-stage4.md](../../G2-stage4.md) 二）。验证界来源见 [Bařina, J. Supercomputing 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0)。Hercher 采用 $X_0=704\cdot2^{60}$，并给出 $\sum T(n_i)\le K(3/4)/X_0$ 与 $\delta<(K+L)/K<\delta+\frac{1}{3\log2}\frac{3/4}{X_0}$（Theorem 27、Definition 4；[Hercher, arXiv 2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)）。
- **[推导] 第四阶段的数量级。** 首个幸存参数为 $(S,R)=(342624982812,216172295973)$，满足 $R\delta>3$（[G2-stage4.md](../../G2-stage4.md) 三）。由 $\Lambda>3\ln2/R$ 得 $x_{\min}<R^2/(9\ln2)\approx2^{72.7}$。大小界要求 $x_{\min}>2^{71}$，即 $Z(w)>3\Lambda\cdot2^{71}\approx0.31R$（取 $R\delta\approx3$）。同时 $S\approx2^{38.3}$，$S^2\approx2^{76.6}$。
  - **未去因子的 ρ：** 对平衡字，$\rho\approx\mathrm{spread}/S\gtrsim2^{71}/2^{38}$，比 1 大约 $2^{33}$ 倍。所以 ρ 在第四阶段无效 [猜，基于标度律外推]。
  - **ρ₆：** 需要一对点满足 $|x_t-x_u|<2^{\ell_f}3^{v}\approx2^{L}$。鸽笼原理只保证 $L\ge\log_2S\approx38$，差约 $2^{34}$。随机字的典型最长重复约为 $2\log_2S\approx77$，熵率为 $h<1$ 的带状字约为 $2\log_2S/h$。两者都超过所需的约 73 [猜]。
- **[算] 带状字（高度限制在宽度为 band·S 的带内，用来模拟 Z(w) 大的幸存字）。** 带越窄，最长重复越长，ρ₆ 越小；ρ 始终 ≫1。
  - (149,94)：band=0.6 时 lg ρ₆ 中位数为 −28.0，最长重复 36；随机字分别为 −3.5 和 14。
  - (485,306)：band=0.6 时 lg ρ₆ 为 −29.1，最长重复 52；随机字为 −1.6，6 个中最大为 +2.1。

  这说明 ρ₆ 失效的样本都是高复杂度的随机字，而这些字恰好 $x_{\min}$ 小，会被大小界排除。见 [band.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/otherc/band.py)。
- **[引] 单对重合的已知上限。** [G9-inner.md](../../G9-inner.md) 第 151 行构造了一族串，在这族串上单对给出的 $2^\ell3^v<3^K=O(S^{4\log_23})$，指数低于 14.3。所以对**一般** G10（Rhin 指数）来说，单对重合不够用。但第四阶段只要求约 $S^{1.9}$ 的增益，这个上限并不排除 ρ₆ 在第四阶段成功。

### Inferences
- **互补关系。** η 较大时，ρ、ρ₆ 和大小界都有效。η 小而 $S$ 不太大（例如 S≲10¹⁰）时，大小界单独就够，ρ 多余。第四阶段（Rδ≥3，R≥2.16×10¹¹）中，大小界只剩 $Z(w)\ge0.31R$ 的字，ρ 完全无效，ρ₆ 对低复杂度字有效。两者都失效的字必须同时满足"高度长时间贴近顶部"和"长为约 73 的双侧上下文几乎都不重复"。后者要求 $S\approx2^{38}$ 个位置中的上下文基本互不相同，前者限制了高度轨迹。能否证明这两个条件不相容，是最直接的下一步问题。它是一个组合计数问题：在 $Z(w)\ge0.31R$ 的约束下，长 73 的因子复杂度能否接近 $S$。
- 两组判断不能混用。ρ₆ 的成功率数据（问题 1 的表）是对 $S\le485$ 的样本；第四阶段的结论只是外推。

### Gaps
- 没有对 $Z(w)\ge cR$ 的字证明最长双侧重复的下界。上面的熵估计属于启发式。
- 未测试真实第四阶段规模的字，因为 $S\sim3\times10^{11}$ 无法枚举。

## 问题 3：Baker／对数线性形式与连分数如何进入现有的 m-循环排除？

### Takeaway
已发表的循环排除都在 $(S,R)$ 和 $m$（局部极小数）层面工作。它们的工具是乘积公式或倒数和、计算验证界 $X_0$、$\log_23$ 的连分数，以及线性形式下界（Rhin，指数 13.3）或 Laurent–Mignotte–Nesterenko 型下界。这些工具不处理单个字的理想 $(c,D)$。在 3x+q 推广下，它们对 $q$ 敏感**只**通过 $X_0$，以及 $q$ 出现在乘积公式中这两条途径。

### Cited Findings
- Hercher 的方法是初等的：乘积公式 $2^{K+L}=\prod(3+1/n)$，配合平均不等式，得到 $\delta<(K+L)/K<\delta+\frac{1}{3K\log2}\sum T(n_i)$（Theorem 16）。Lemma 22 给出开区间 $(\alpha,\beta)$ 中分数的最小分母，用它对 $\log_23$ 附近的区间迫使 $K$ 很大（Theorem 23）。$m$ 通过 Theorem 21 进入：各块极小值满足 $n_{i+1}<n_i^{\delta}$，再迭代。最后得到对 $m\le91$ 有 $K>7.94\times10^{21}$，与 Simons–de Weger 的上界 $K<2.2\times10^{20}$ 矛盾。该文**不**直接调用 Baker、Rhin 或 LMN 的界。见 [Hercher, JIS 26 (2023) Art. 23.3.5 / arXiv 2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)，勘误见 [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)。
- Simons–de Weger 的论文为 *Theoretical and computational bounds for m-cycles of the 3n+1-problem*，Acta Arith. 117 (2005) 51–70。原文证明 $m\ge68$，2010 年更新版本证明 $m\ge76$。用更新的验证界可得 $m\ge83$（据 Hercher 的转述）。见 [mathdoc 页面](https://geodesic.mathdoc.fr/articles/10.4064/aa117-1-3) 与 [Hercher](https://arxiv.org/abs/2201.00406v3)。
- Eliahou 的论文为 Discrete Math. 118 (1993) 45–56。由循环的最大和最小元把 $S/R$ 夹在 $\log_2(3+1/M)$ 与 $\log_2(3+1/m)$ 之间，再用 $\log_23$ 的收敛分数得出循环长度的下界。这一点是二手转述，未读原文。见 [MaRDI 条目](https://portal.mardi4nfdi.de/entity/Q685592) 与 [Martiny 的讲稿](https://www.mathematics.pitt.edu/sites/default/files/Martiny%2020-min-grad.pdf)。
- Simons 的 2-循环工作（Math. Comp. 2005）沿用 Steiner 的方法。见 [AMS 摘要](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)。
- Rhin（1987）用 Padé 型构造得到 $\mathbb Q\log2+\mathbb Q\log3$ 中非零元的无理性指数 $<8.616$，对应 $\nu(1,\log2,\log3)\le7.616$。见 [Zudilin 关于对数无理性测度的综述](https://arxiv.org/pdf/math/0404523)。项目在使用形如 $\Delta\ge CR^{-\mu}$、$\mu=13.3$ 的界（[G10.md](../../G10.md) §2）。两者的关系没有核对，参见 Gaps。
- **[引] Rhin 界在 Collatz 中的位置。** 在 Rhin 下 G10 ⇔ G3（[G10.md](../../G10.md) §2）。$m<R/(3\eta)\lesssim R^{1+\mu}$，所以线性形式下界只给最小元的**上界**。

### Inferences
- 在近收敛分数区，Baker／Rhin 的作用是**限制 η 有多小**：$\eta\gtrsim S^{-\mu}$。由此 $x_{\min}\lesssim R^{1+\mu}$，所以 ρ₆ 所需的重复长度 $L$ 至多为 $(1+\mu)\log_2R$，是对数级。这说明 ρ₆ 型证书的要求在任何 $(S,R)$ 上都只是"有 $O(\log S)$ 长度的双侧重复，并且落在 $x$ 不太大的位置"。它的增益是重复长度的指数，与 Baker 界只差多项式。这是 ρ₆ 方向值得投入的定量理由 [猜]。
- 连分数结构（Hercher Lemma 22，Eliahou）决定了哪些 $(S,R)$ 会进入第四阶段（[G2-stage4.md](../../G2-stage4.md) 中的 $(a,b),(p,q)$ 格）。它对单个字没有约束。

### Gaps
- 没有读到 Simons–de Weger、Steiner、Eliahou 的原文，所以没有核对其中 Rhin／LMN 的具体常数（例如 $|K\log2-L\log3|$ 下界的确切形式）。"μ=13.3"只有项目内来源。我找到的 Rhin 1987 二手资料给出的是 8.616／7.616，两者可能是不同的不等式（齐次线性形式与无理性指数），未核实。
- Laurent–Mignotte–Nesterenko（1995）两对数界在这些论文中的使用细节未查到。

## 问题 4：文献中是否有"在理想 (c, 2^S−3^R) 中找小元素"或"子字分解后模 D 的循环方程"这类证书？

### Takeaway
没有找到直接对应的已发表证书。最接近的有三处：Lagarias（1990）的有理循环，即 3x+q 的对应；Belaga–Mignotte（1998）的 3x+d 嵌入；以及 Simons–de Weger 和 Hercher 的块结构（局部极小、m-循环）。这些框架都把"整数性"留给 $X_0$ 和乘积公式处理，没有把它写成理想中的小元素。

### Cited Findings
- Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. 56 (1990) 33–53。它研究分母固定的有理循环，正是本项目"每个字恰为某个 3x+q 的循环"的来源框架。见 [EUDML](https://eudml.org/doc/206298)、[IMPAN](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)。全文未读。
- Belaga–Mignotte, *Embedding the 3x+1 conjecture in a 3x+d context*, Exp. Math. 7 (1998) 145–151。文中提出 3x+d 的无发散猜想与有限循环猜想，并举了 d=5 的 19、31、49 循环。Belaga（2003）给出 3x+d 循环最小元约为 $|d|\,k\,3^k$ 的界，Kaneda 给出简证。见 [Project Euclid PDF](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf) 与 [Kaneda, Fibonacci Quart. 53](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)。这些来自检索摘要，全文未读。
- Holden 延续 Belaga–Mignotte，并采用 Lagarias 的本原循环推广。见 [Holden, Fibonacci Quart. 49](https://www.mathstat.dal.ca/FQ/Papers1/49-2/HoldenD.pdf)。
- [G9-inner.md](../../G9-inner.md) 与本文问题 1 的 ρ₆ 是同一机制：Terras 型的 2 进前缀同余，加上反向的 3 进同余，再加上点的互异性。

### Inferences
- 在已发表的工作中，"3x+d 有循环"被当作现象，还没有被当成检验工具。本项目的相对化检验在这些文献中没有对应物 [据检索所见]。

### Gaps
- Böhm–Sontacchi（1978）与 Steiner（1977）的原文没有检索到可读版本。
- 没有系统检索 2024–2026 年的预印本中是否有"理想小元素"型证书。

## 问题 5：候选约束排序与相对化检验

### Takeaway
在两弧证书失效的区域，最有希望的是 **ρ₆**，即去 2、3 因子的两弧证书，也就是双侧公共上下文的整数性；其次是**大小界**。两者在机制上互补，并且都通过相对化检验。其余候选要么等价于计算 $G$，要么在近收敛类上同样失效，要么非零性无法证明。

### Cited Findings
| 排名 | 约束 | 状态 | 近收敛类表现 | 相对化检验 |
|---|---|---|---|---|
| 1 | ρ₆：$\mathrm{free}_6(\Delta_{t,u})<D$；等价地 $\lvert x_t-x_u\rvert<2^{\ell_f}3^{v}$ | 有效性 [证]；成功率 [算] | $S\le16$ 全部成功；(27,17)–(149,94) 样本中 98–100% 成功；(485,306) 6 个中 5 个成功 | **通过**：3x+q 循环满足 $\lvert y_t-y_u\rvert\ge2^{\ell_f}3^{v}$，所以 $\rho_6\ge1/q$。7550 条项链上 0 违例 |
| 2 | 大小界：$x_{\min}<2^{71}$，即 $Z(w)<3\eta2^{71}$；乘积公式 | [证]，依赖 Bařina 验证 | 在 $S\lesssim10^{11}$ 的近收敛类上全部有效；第四阶段只剩 $Z\ge0.31R$ 的字 | **通过**：验证界是 3x+1 特有的，3x+5 有 19 的循环 |
| 3 | 多点同余（$k$ 个点模 $2^\ell$ 同余，跨度 $\ge(k-1)2^\ell$，即 G9-inner 式 (3)） | [证]（项目） | 未单独测试；是 ρ₆ 的多点版本，鸽笼原理给出约 $S$ 的增益 | 通过 |
| 4 | Baker／Rhin／连分数（Simons–de Weger、Hercher） | [证]（文献） | 只约束 $(S,R)$ 与 $m$，不针对单个字 | 只通过 $X_0$ 通过 |
| 5 | 未去因子的 ρ、G7 二次 Z、三切口 H | [证]＋[算] | ρ 与 Z 失效 97–100%；H∈{G,5G} 是精确的，但 $H<D$ 与 $q>1$ 等价，不是独立证据 | ρ、Z 对 $q$ 敏感，但太弱；H 等价于计算 G |
| 6 | gcd 或 LLL 组合多个 Δ；四点形式 | [证] gcd=G；[算] 四点形式值 ≪1 | 数值上总"成功" | **不构成证明**：非零性等价于 $q\nmid A'$，对 $q$ 盲 |

各行来源：问题 1 与问题 2 的脚本，以及 [G9-inner.md](../../G9-inner.md)、[G2-relativize.md](../../G2-relativize.md)、[G7-resultant.md](../../G7-resultant.md)、[Hercher](https://ar5iv.labs.arxiv.org/html/2201.00406)。

### Inferences
- 建议的下一步有两项。
  - 其一，把 ρ₆ 写成 Lean 判据。这只需要第 2 节的恒等式和 free₆ 整除，形式与 `G_dvd_certificate` 相同。
  - 其二，证明或证伪下面的组合命题：在第四阶段参数下，$Z(w)\ge0.31R$ 的本原字必有一对位置，其双侧公共上下文长度 $L\gtrsim73+\log_2(\text{该处 }x/x_{\min})$。若成立，则与 $2^{71}$ 大小界合起来就完成第四阶段 [猜]。
- 反方向的风险是 [G9-inner.md](../../G9-inner.md) §5 那类"单对重合只有多项式增益"的构造。需要检查这类构造能否同时满足 $Z(w)\ge0.31R$，且最长重复小于约 73。若能，就需要多点版本，或者新的算术信息。

### Gaps
- ρ₆ 的成功率只在 $S\le485$ 上测过，大 $S$ 的结论全部是外推。
- 3x+q 循环的数据只用到 $S\le16$ 的穷举，没有用更长的 3x+q 循环表做相对化压力测试。
