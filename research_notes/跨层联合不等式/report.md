# 标度障碍迫使联合不等式回到整除层

**直接结论：没有。** 在不假设 $G<D$ 或 $\mathcal H>0$ 的前提下，本轮没有找到、也没有证明任何"只被 3x+1 正整数循环 $(3,+1,1)$ 违反、其他广义循环都满足"的跨层联合不等式。原因不在于搜索不够，而在于一条已经证明的**标度障碍**：任一非平凡奇偶字 $w$ 本身就是 $3x+Q_1(w)$ 的正整数循环（Lagarias 有理循环双射）。所以凡是只读奇偶字、局部模 6 类以及 $x_t/d$ 这类按 $d$ 缩放后不变的实数尺寸的不等式，都必然被某个真实循环满足，从而失效。在 $S\le18$ 的 26787 个非平凡字和 115 条真实循环上检验了七类候选，结果是：三条是假命题（Φ1、Φ3、Φ4 的增长型）；三条与 $G<D$ 逐字等价（$\mathcal H\ge2$、$R_2\ne R_3$、$\mathcal E\ne0$）；唯一非循环且在数据上成立的是 Steiner–Eliahou–Hercher 的"阿基米德尺寸 + 验证界"链（Φ2），它只能排除有限长度。由此得到一个明确的负面结论和一张配料清单。任何成功的不等式都必须以**不齐次于 $d$** 的方式用到 $d=1$，途径只有绝对尺度 $x\ge X_0$ 或"$1$ 没有素因子"这一整除事实。它还必须用到 $D>0$ 和 $m=3$，必须看见 $P=\Phi_1$ 部分，并且对 $Q_1\in\{5,7,13,17,23,\dots\}$ 保持沉默。下一轮最值得做的是一个"尺寸迫使结构、结构排除整除"的三段式：b 层的大尺寸迫使字接近 Christoffel 字，c 层再沿用 Knight 2026 的非整数性结果。本报告提出这一方案，但它的关键稳定性引理尚未被证明。

## 先统一两份笔记对 $(a,b,c)$ 的不同读法

commit [de6c3da](https://github.com/gengyoubo/collatzresearch/commit/de6c3da483ee7eae08585554fe6470bbf0295932) 只新增了 `research_notes/跨层恒等式/` 下的 26 个文件，正文里**没有出现** "$a,b,c$" 记号，也没有"三个层次"或"广义循环"等字样。两份笔记各自从上下文还原这组记号，读法不同。框架笔记沿用本地报告 [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md) 的记号，读作 $(m,\sigma,b_w)$：a 层是乘数 $m=3$（2、3 进位置），b 层是符号 $\sigma=\operatorname{sign}D=+$（实位置），c 层是格距 $b_w=|D|/G=1$（$p\mid D$ 的有限位置）。计算笔记读作 $(m,d,D>0)$：乘数为 3，加数 $d=+1$，并且是正循环。

两种读法在内容上完全一致，只是分量的排列顺序不同。由【证】完全双射 $x^{(d)}_t=d\,x^{(1)}_t$ 可知，"$w$ 是 $3x+d$ 的整数循环"等价于 $Q_1(w)\mid d$，所以"$d=1$"等价于 $Q_1=1$，也就是 $b_w=1$；"$D>0$"就是 $\sigma=+$。两种读法因此都收敛到仓库中最紧凑的粘合量
$$(m,q_s)=(3,+1),\qquad q_s=D/G,\qquad w\neq\texttt{01}.$$
在前一轮的 9,740 个对象中，只有平凡循环满足这个二元组。负循环是 $(3,-1)$，5x+1、7x+1、181x+1 循环是 $(m,1)$，其余对象都有 $|q_s|\ge5$。三族纯障碍各自恰好偏离 $(3,+,1)$ 的一个分量（[三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)）。下文统一用 $(m,\sigma,Q_1)$ 指代这三个分量。

还需要注意，commit 内部的"三层"是另一种切分：实数尺度层（$L_t,\Lambda,A$）、局部数位层（$e_t,r_t,R_2,R_3$）、分母素因子层（$G,Q,P,Q_3$）（[跨层恒等式/computation.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)）。它的局部数位层大致对应 a 层中 2、3 进的有限精度部分，实数尺度层对应 b 层。用户问题中的"三个层次"按 a/b/c 理解。上面这些对应关系属于【推断】，尚未经用户确认。

## commit 证明的全是恒等式，等价链把下界锁死

commit 中纸笔证明的内容都是**对一切字成立的恒等式**。第一条是缺陷加权和恒等式 (I1)：
$$\mathcal E_t=\sum_{j=0}^{S-1}e_{t+j}\,m^{K-N_{t,j+1}}2^{j}=\frac{X_t-Dn_t}{2m}=-G\,U_t,\qquad \gcd(\mathcal E_t,|D|)=G.$$
第二条是零频公式 $c\equiv3^{K-1}H_w(\lambda_P)\pmod P$，其中 $H_w(z)=\sum_{w_t=1}z^{\varphi_t}$；实数侧对应地有 $A=H_w(3^{1/a})$。第三条是三位刻画：当 $x_0<\min(2^S,3^K)$ 时，整数循环 $\iff R_2=R_3$。【算】(I1) 在 26788 个字和 34 个障碍循环的每个旋转起点上零违例；把提升 $n_t$ 随机扰动 $6\cdot[-5,5]$ 后，在 3000/3000 个字上仍然成立。commit 自己的总评是这些恒等式"对一切字成立，因此本身不含循环信息"，本轮"没有得到任何新的排除定理"（[跨层恒等式/theory.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)）。

循环论证的位置很明确。在项目条件 $(S,K)=3(a,b)$、$W\le2$、最近点舍入之下，前篇 carry_energy.md 已经证明
$$G<D\iff Q>1\iff\mathcal H\ge2,$$
(I1) 又补上 $\mathcal E\neq0\iff Q>1$（[carry_energy.md §1](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)）。于是"证明 $\mathcal H>0$"逐字等于"项目类中没有非平凡整数循环"。carry_energy 后面几节都以"若 $\mathcal H>0$"为前提：§3 的间距界 $\mathcal H\ge J$，§4 中 $\mathcal H=2$ 时 $G=\gcd(D,2^k-3^m)$ 的三组分类，以及 §2 的相位能量夹逼 $\tfrac{\sqrt{\mathcal H}}3-\eta\le\sqrt{\mathcal V}\le3\sqrt{\mathcal H}+\eta$。这些结果只能细化非零能量的结构，从来推不出 $\mathcal H>0$。原文自己也警告"不能把由 $e$ 算出的 $\mathcal V$ 再当作独立正下界"。§5 留下的唯一"非循环"目标，是只用 $L_t$ 和模 6 数据证明某段上 $|p_j-p_i|>4\cdot10^{-12}(j-i)$。【推断】由于 $e_t=\operatorname{round}(-\tfrac{H_{t+1}}3(p_{t+1}-p_t))$，这个目标与 $\mathcal H>0$ 在信息上等价，只是换了一种输入方式，难度没有降低。因此，下文凡是列为"禁用"的前提，都指整条等价类：$G<D$、$Q>1$、$\mathcal E\ne0$、$\mathcal H>0$、$\kappa\not\equiv0$、$\Delta_S\ne0$、$R_2\ne R_3$、$\sqrt{\mathcal V}>\eta$。

## 每个字都是 $3x+Q_1$ 的真实循环

决定性的观察来自 Lagarias 1990 的有理循环理论。每个周期奇偶向量恰好对应一个有理循环 $x_0=c(w)/D$，因此 $3x+d$ 的整数循环就是分母整除 $d$ 的 3x+1 有理循环（[Lagarias, Acta Arith. 56 (1990)](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)；[Kaneda, arXiv:1010.6206](https://arxiv.org/pdf/1010.6206) 给出 $3x+d$ 版本 $(2^n-3^k)\mid d\,A_k$）。在循环方程 $x(2^N-3^K)=d\,A(v)$ 中，$d$ **只作为整体乘子**出现。

计算笔记把这一点加强为【证】：**每个非平凡字本身就是某个真实循环**。由于 $Q_1\mid D$ 且 $\gcd(D,6)=1$，$Q_1$ 是合法的加数。取 $d=Q_1$ 时，所有 $x_t=Q_1C_t/D$ 都是整数，并且在 $D>0$ 时为正。【算】测试床中 3x+d 型的 103 条循环全部满足 $Q_1\mid d$，零例外。所以 $S\le18$ 的全部 26787 个非平凡有理循环字同时都是障碍族成员，而不仅仅是那 103 条。局部模 $2m$ 类只依赖 $d\bmod3$。【算】bedan_out.txt 中，凡 $d\equiv1\pmod6$ 的循环（$13,19,31,43,\dots,-11,-17,-23,\dots$），局部类序列与 $d=1$ 逐项相同，没有例外。

由此得到【证】**标度障碍命题**。设谓词 $\Phi$ 只依赖于 $(w,\ r(w,d\bmod6),\ x_t/d)$，且"$\Phi\Rightarrow x_t\notin\mathbb Z$"的推理对 $d$ 一致成立。那么对任一非平凡字 $w$，存在一个真实整数循环使 $\Phi$ 成立，所以 $\Phi$ 不可能只被 $d=1$ 违反。这里要修正计算笔记中的一个细节。笔记说 $Q_1\equiv5\pmod6$ 时"取 $d=7Q_1$"，但 $7Q_1\equiv5\pmod6$，局部类并不与 $d=1$ 一致。正确的选择是 $d=Q_1^2$。因为 $Q_1^2\equiv1\pmod6$、$Q_1\mid Q_1^2$ 且 $Q_1^2>0$，$w$ 也是 $3x+Q_1^2$ 的正整数循环，局部数据与 $d=1$ 完全相同。命题因此对所有 $Q_1$ 成立，不再需要分情况讨论。

文献调研独立地得到同一个结论。把 Hercher 定理 16 的推导对 $3x+d$ 重做，得到 $2^{K+L}=\prod_{n\in\Omega_o}(3+d/n)$，所以整个上界只依赖比值 $x_{\min}/d$。在所有阿基米德不等式里，$d$ 只以三种方式出现：符号（决定 $N/K$ 在 $\log_23$ 的哪一侧）、尺度（$x_{\min}/|d|$）、整除（$(2^N-3^K)\mid dA(v)$）（[Hercher, arXiv:2201.00406](https://arxiv.org/abs/2201.00406v3)；[Kaneda](https://arxiv.org/pdf/1010.6206)）。commit 的分界原则讲的是同一件事：只有"经过 $X_t\bmod D$"的量（$G,\mathcal E,\mathcal H,\sum((x_t))$）会随 $d$ 改变，而它们都与 $Q>1$ 等价（[跨层恒等式/computation.md 问题 4](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)）。【证】$\mathcal H$ 之所以"看得见" $d$，唯一原因是把格 $r_t+6\mathbb Z$ 放在尺度 1 上取最近点。在 $x_t\gg6$ 时，$\mathcal H>0$ 就是"$C_t/D$ 不落在整数格上"，即 $D\nmid C$。所以 $\mathcal H$ 恰好携带所需信息，这也正是它无法被独立证明的原因。

## 七类候选在 26787 个字上的结局

下表汇总计算笔记在 $S\le18$ 的全部非平凡 3x+1 字和 115 条真实循环上的检验结果（本地脚本，全部用 Fraction 与大整数精确算术）。

| 候选 | 用到的层 | 26787 字上的结果 | 结论 |
|---|---|---|---|
| Φ1：$x^{(1)}_{\min}<1$ | 实数 | **4993 例失败（18.6%）**，如 `00111` 的 $19/5$ | 假命题 |
| Φ2：$x^{(1)}_{\min}<X_0$ | 实数 + 验证界 | 全部成立，最大值 $319/13\approx24.54$ | 非循环，但只能排除有限长度 |
| Φ3：$x^{(1)}_{\min}<Q_1$ | 实数 × 分母 | **恰好 7 例失败**，正是 3x+13 的七条 $S=8$ 循环字 | 假命题 |
| Φ4：$Q_1\ge f(S)$，$f$ 增长 | 分母 | 3x+5 在 $S=27$ 处 $Q_1=5$ | 增长型被数据否定；$f\equiv2$ 就是猜想本身 |
| Φ5：$\mathcal H\ge2$ | 局部 × 实数 | 全部成立 | 循环论证 |
| Φ6：$R_2\ne R_3$ | 2 进 × 3 进 × 实数 | 全部成立 | 循环论证 |
| Φ7：$\mathcal E\neq0$ | 三层 | 全部成立 | 循环论证 |

失败的方式本身给出了定量约束。【证】由双射可知，只要某条 $3x+d$ 循环满足 $x^{(d)}_{\min}\ge d\,Q_1$，任何形如 $x^{(1)}_{\min}<g(Q_1,S,K)$ 的阈值就被击破。所以 $g$ 至少要满足 $g(13,8,5)>24.54$、$g(5,27,17)>69.4$、$g(23,19,12)>128.8$。分母型下界 $Q_1\ge2^{\delta S}$ 必须有 $\delta\le\log_25/27\approx0.086$。若 $f(S)\to\infty$，则 Φ4 蕴含"每个 $d$ 只有有限多个 $3x+d$ 循环"，这是尚未解决的 Lagarias 型猜想。【算】作为 3x+1 字时，障碍字的能量最小可到 $\mathcal H_1=2$（3x−17 的 73 循环，$S=6$），因此 $\mathcal H\ge cS$ 型加强必须有 $c\le1/3$。负循环 $-1,-5,-17$ 使用相同的局部规则，只是 $D<0$。5x+1 的 13、17 循环有 $D=3>0$ 且 $\Lambda>0$。所以 $\Phi$ 必须显式用到 $D>0$ 和 $m=3$ 的算术。

唯一的幸存者 Φ2 来自乘积公式 $\Lambda=\sum_{w_t=1}\log(1+\tfrac1{3x_t})<K/(3x_{\min})$，即 $x_{\min}<K/(3\Lambda)$。它配合验证界 $x_{\min}\ge X_0$ 和 $\log_23$ 的连分数，就是 Eliahou、Simons–de Weger、Hercher 的经典链。Hercher 用 $X_0=704\cdot2^{60}$ 排除了 $m\le91$ 的 $m$-循环，并证明 $X_0\ge3\cdot2^{69}$ 时 $K\ge1.375\cdot10^{11}$（[Hercher, arXiv:2201.00406](https://arxiv.org/abs/2201.00406v3)）。Barina 2025 已把验证推到 $2^{71}$，超过这个条件（[Barina, J. Supercomputing 2025](https://link.springer.com/article/10.1007/s11227-025-07337-0)）。这条链对 3x+1 的全部特殊性都集中在"$x_{\min}>X_0$"这一个计算事实上。对 $d=5,7,13$ 或 $d=-1$，存在 $x_{\min}$ 很小的循环，所以没有可用的 $X_0$。

【启/算】Φ2 不能推广到一切长度。在 $\log_23$ 的渐近分数处，下 Christoffel 字的有理循环 $x_{\min}$ 在 $(485,306)$ 处约为 $0.65\cdot K/(3\Lambda)\approx2^{16}$；在 $(24727,15601)$ 处约为 $2^{27}$。由 Dirichlet 定理，$\Lambda<1/K$ 的情形有无穷多个，所以 $K\gtrsim2^{36}$ 时 $x_{\min}$ 可以超过 $X_0$。这一外推只基于 4 个数据点，$x_{\min}\gtrsim cK/\Lambda$ 的严格下界并未证明。不过已知结果与它方向一致：Fernández–Ibáñez 证明 Christoffel 字是 $C_{\min}$ 在给定 $(N,r)$ 上的唯一最大化者（[arXiv:2607.24844](https://arxiv.org/abs/2607.24844)）。单靠"尺寸"不足以排除循环，剩下的区域 $x_{\min}\ge X_0$ 必须交给纯算术。

## 成功不等式必须同时具备的七种配料

综合标度障碍、候选失败模式和前几轮的 $\Phi_1$ 盲性定理，可以列出一份精确的配料清单。缺少任何一种，就会被某个已知族满足，或者退化为循环论证。各项的状态在表中标出。

| # | 配料 | 若缺失，被谁通过 | 依据 |
|---|---|---|---|
| 1 | 以**不齐次于 $d$** 的方式用到 $d=1$：绝对尺度 $x\ge X_0$，或"1 没有素因子"，即存在 $p\mid D$ 使 $v_p(C)<v_p(D)$ | 每个字作为 $3x+Q_1^2$ 的循环 | 【证】标度障碍 |
| 2 | $\sigma=+$（$D>0$，$\Lambda>0$） | −1、−5、−17（−17 在多个尺度上与正侧同型） | 【算】+ [多尺度二阶差全局不等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/多尺度二阶差全局不等式.md) |
| 3 | $m=3$ 的算术，不能只用"$\Lambda>0$ 与正性" | 5x+1 的 $\{1,3,8,4,2\}$、13、17 | 【算】+ [零点刚性与多窗口排除.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/零点刚性与多窗口排除.md) |
| 4 | 看见 $P=\Phi_1$ 部分（$\Phi_1\nmid M_L$），唯一入口是零频量 $H_w(\lambda_P)$ 或 $\sum_te_t\lambda_P^{\varphi}$ | 3x+P 型循环，如 3x+13 的 131（$c\bmod13\ne0$，而 $c\equiv0\bmod186793$） | 【证】$\Phi_1$ 盲性，[格距联合不等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/格距联合不等式.md)、[theory.md 问题 2](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md) |
| 5 | 对 $Q_1\in\{5,7,11,13,17,23,\dots\}$ 保持沉默：只能推出 $Q_1\ne1$，不能推出 $Q_1\ge6$ 或增长界 | 3x+5（$S=27$）、3x+23（$S=43$） | 【算】Φ4 数据 |
| 6 | 是**不等式而非恒等式**，并对一切 $K$ 统一成立 | 所有障碍族（恒等式齐次协变） | 【证】commit 总评 |
| 7 | 证明不经过禁用等价类（$G<D$、$\mathcal H>0$、$\mathcal E\ne0$、$R_2\ne R_3$、$\kappa\not\equiv0$、$\sqrt{\mathcal V}>\eta$ 等），也不是 B 类整数性刻画的改写 | 逻辑上即原命题 | 【证】carry_energy §1 + (I1) |

另有一条容易被忽视的形式要求：平凡循环 `01` 也是真实循环，必须在假设中显式排除，不能指望 $\Phi$ 自动排除它。

这张表说明"联合"本身不是难点。【推断】任何三层合取，例如 $m=3\wedge D>0\wedge\kappa\equiv0$，都已经只被平凡循环满足（[三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)），但那只是整数性的改写。难点在于第 1、4、5 项的交集：需要一个只在 $p\mid D$ 处起作用的算术事实，它要看得见 $\Phi_1$，并且只能区分"分母为 1"和"分母为任意 $\ge5$ 的与 6 互素的数"。【推断】仓库里唯一真正满足第 1、2、3、6、7 项并完成过排除的三层不等式，是 Steiner/Simons–de Weger 链：a 层 Baker 下界，b 层 $\Lambda$ 恒等式，c 层经乘积公式得到 $x\ge1$。它缺的正是第 4 项，并且粘合量 $x\ge1$ 太弱，矛盾需要 $x\ge2^{cK}$，所以只能处理块数 $m\le91$。文献层面同样没有发现以阿基米德或 2 进不等式方式使用 $d=1$ 来排除一般循环的无条件定理。最接近的是 Steiner 的 1-循环方程 $a(2^{k+\ell}-3^k)=d(2^\ell-1)$，其中 $d=1$ 以整除加大小比较的方式进入；以及 Knight 2026 对 high cycles 的非整数性结果（[Knight, Discrete Math. 349 (2026)](https://researchr.org/publication/Knight26/bibtex)）。

## 下一轮按"尺寸迫使结构、结构排除整除"推进

基于以上约束，下一轮的构造不应再寻找新的恒等式或新的等价刻画，而应把配料 1 的两条途径串联起来。【推断，未证明】建议的三段式如下。b 层用验证界把非平凡循环推进 $x_{\min}\ge X_0$ 区域。a 层的稳定性引理再断言：在该区域里，字必须"接近" Christoffel 字（高度极差小、与平衡字的编辑距离受控）。这里的动机是 Fernández–Ibáñez 的唯一最大化结论（[arXiv:2607.24844](https://arxiv.org/abs/2607.24844)）。c 层最后把 Knight 2026 的非整数性从 Christoffel 字本身推广到它的邻域。这条路径自然满足配料 1、2、6、7。配料 3 和配料 4 是否满足，取决于 Knight 的证明是否用到 $m=3$ 并看见 $\Phi_1$，这需要读原文核实。最大的风险在稳定性引理：$\Lambda$ 极小时，$K/(3\Lambda)$ 非常大，可能有大量非平衡字也落入 $x_{\min}\ge X_0$ 区域。第一步应当用计算验证这一点：在若干渐近分数 $(S,K)$ 上枚举或抽样，测量 $x_{\min}\ge\theta\cdot K/(3\Lambda)$ 的字离 Christoffel 字有多远。如果距离不随 $\theta\to$ 常数而收缩，这条路就应当放弃。

配料 4、5 的第二条线是 commit 自己留下的零频量算术。对 $p\mid P$，如果 $\operatorname{ord}_p(\lambda_P)>Wa$，那么 $H_w(\lambda_P)\equiv0\pmod p$ 就是 $\mathbb F_p$ 上指数范围有界的稀疏消没和问题，可以考虑借用有限域上稀疏多项式根数的上界（[跨层恒等式/theory.md 问题 6](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)）。但按标度障碍，$c\bmod P$ 只依赖 $w$，对 $d$ 不变，单独使用必败。它只能作为配料 1 中"找到某个 $p\mid D$ 使 $v_p(C)<v_p(D)$"的工具，并且必须与尺寸信息组合，才能对 $Q_1=5,13,\dots$ 保持沉默。另外，项目参数下 $P=2^a-3^b$（$a\approx1.14\times10^{11}$）的分解未知，在 $(S,K)=3(a,b)$ 上至今没有任何计算。更现实的做法是先在小的三倍类上建立"$\operatorname{ord}_p(\lambda_P)$ 对比高度范围"的经验分布，判断这条约束能否在没有循环假设的情况下产生非平凡输出。

最后，建议把本轮的负面结论固化为每个新判据必须先通过的过滤器。这套过滤器分四步。第一步，声明判据用到哪几层、每层取了什么商。第二步，用 5x+1 $\{1,3,8,4,2\}$、−17 循环、3x+13 的 min 131 循环三个代表做测试（[三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)）。第三步，做**标度测试**：把候选应用到同一个字的 $d=Q_1^2$ 版本，如果它同样成立，而且推理对 $d$ 一致，就立即判定失败。第四步，在"每窗恰含 $b$ 个 1"的字族中置换窗口，看 $Z\bmod P$ 是否改变，以此检查 $\Phi_1$ 盲性。其中标度测试最便宜，也最有判别力。它可以直接在测试床脚本里实现；也可以在 CI 编译的 Lean 库中写成一条元定理（"只依赖 $(w,r,x/d)$ 的谓词不能分离 $d=1$"），供以后的判据引用。

## Conclusion

这一轮最重要的认识转变是：问题的瓶颈不在"如何把三层粘在一起"，而在于 $d$ 在循环方程中只是一个整体乘子。所有阿基米德、2 进和局部模 6 信息在 $(x,d)\mapsto(\lambda x,\lambda d)$ 下都不变，而每个非平凡字都在某个 $3x+Q_1^2$ 中真实存在，所以这类信息天生无法单独区分 3x+1。能区分 $d=1$ 的只有两个非齐次事实：计算验证给出的绝对尺度，以及"1 没有素因子"这一整除事实。前者已被 Hercher 用到极限，只能处理有限长度；后者一旦写成层间量（$\mathcal H$、$\mathcal E$、$R_2-R_3$），就逐字回到 $G<D$。

因此，一个真正新的联合不等式必须让第一个事实**强迫**某种结构，再让第二个事实在这种结构上**以不等式形式**失效，同时看见 $\Phi_1$ 并对 $Q_1\ge5$ 保持沉默。"尺寸迫使近 Christoffel 结构、Knight 型算术排除近 Christoffel 字"是目前唯一同时有已发表结果支撑两端的候选。它的成败取决于一条尚无人证明的稳定性引理，所以下一轮的第一件事应当是用数据检验这条引理是否可能成立。
