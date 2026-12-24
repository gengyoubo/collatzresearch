# 终止性证书必须读到整数的“地板”

**结论先行。** 三条构造性路线里，只有“有限数字串上的重写系统 + 单调代数解释”（Yolcu–Aaronson–Heule，下称 YAH）同时保留了三样东西：阿基米德大小、常数 $+1$、正性。所以它是唯一原理上不会退化成循环可除性条件 $D\mid c$（$D=2^L-3^a$，$(2^L-3^a)x=c(w)$）的证书形式。它目前只证出了弱命题：去掉任一条规则后的 11 个子系统、Farkas 变体、mod 4 的全部剩余类和 mod 8 的 2、3、4、6 类。完整系统 $\mathcal T$、加速系统的 $S_1,S_2$，以及 mod 8 的 1、5、7 类都没有证出，后三类各有 \$500 悬赏 ([YAH](https://arxiv.org/abs/2105.14697))。2-adic 共轭对 $c$ 盲，它的整数性检验与 $D\mid c$ 就是同一个条件。Tao 型和前驱树型的密度结果对循环看不见。逐点势函数 $\Phi=G_{x\bmod 2^k}(\log x)$ 被定理 C 压成 $\Delta\Phi\to0$。已发表的循环排除证明（Steiner、Simons–de Weger、Hercher）实际上**从不用 $D\mid c$**：整数性只以“地板”的形式进入（$x\ge1$、$x\ge2^k-1$、$x>X_0$），再与 Baker 或连分数给出的上界相撞。本报告的核心判断是：不塌缩到 $D\mid c$ 的证书，必须在**无穷多个字上一致地**使用整数格的尺度（正元 $\ge1$）与常数 $+1$ 之间的比较，而不是逐字判定 $c\bmod D$。为此给出 8 条可操作检验，以及按成本和收益排序的三个下一步。最先该做的是对照实验：同一个 prover 在 $3x+1$ 的系统 $\mathcal T$ 和只差一个字符的 $3x-1$ 系统 $\mathcal T'$ 上各跑一遍。

标注约定：**【文献】** 有出处；**【笔记已证】** 研究笔记中给出了完整短论证或本地计算；**【推断】** 本报告或笔记提出、未完全写细或未经验证的主张与提议。

## 混合进制重写把常数 +1 压进一个字符

**【文献】编码。** YAH 的系统 $\mathcal T$ 有 7 个符号：$f(x)=2x$，$t(x)=2x+1$，$0,1,2$ 分别为 $3x,3x+1,3x+2$，$\triangleleft(x)=1$，$\triangle(x)=x$。规则分三组：动态规则 `f⊿→⊿`、`t⊿→2⊿`；进制交换规则 `f0→0f, f1→0t, f2→1f, t0→1t, t1→2f, t2→2t`；首位规则 `◁0→◁t, ◁1→◁ff, ◁2→◁ft`。定理 3.17 说 $\mathcal T$ 终止当且仅当 Collatz 猜想成立。辅助规则只保值，动态规则每用一次执行一次 $T$；辅助部分本身终止，可以用 $[f]=[t]=[\triangleleft]=x+1$、$[0]=[1]=[2]=4x$ 证明 ([YAH §3](https://arxiv.org/abs/2105.14697))。证书由 SAT（CaDiCaL）搜出，形式是 $\mathbb N^d$ 上的仿射矩阵解释或 arctic（max-plus）解释，配合逐条删除规则（相对终止 $\mathrm{SN}(R/S)$）和依赖对（relative top termination）。

**【文献】已做到哪一步。** $\mathcal T$ 删去任一条规则后的 11 个子系统全部在 30 秒内证出，自然矩阵维数 $\le5$，arctic 维数 $\le4$。所以对任一条规则 $\ell\to r$，证出 $\mathrm{SN}(\{\ell\to r\}/\mathcal T)$ 就等价于解决 Collatz 猜想。Farkas 变体由 5 维 arctic 解释证出。加速系统 $S$（$n\equiv1\ (8)$ 时映到 $(3n+1)/4$，$n\equiv5\ (8)$ 时映到 $(n-1)/4$，$n\equiv3\ (4)$ 时映到 $(3n+1)/2$）的 11 个删规则子系统证出 9 个；剩下的 $S_1,S_2$ 投入数千 CPU 小时仍无解，二者分别等价于“非收敛轨道必含 $n\equiv1$”和“必含 $n\equiv5\pmod 8$”。Theorem 4.9/4.10 证明了非收敛轨道不能避开 mod 4 的任一类，也不能避开 mod 8 的 2、3、4、6 类 ([YAH §4](https://arxiv.org/abs/2105.14697))。Prop 4.7 的手工证明表明，这类结论本质上是“有限剩余图上所有允许的简单环都压缩”，例如复合映射 $(3n+8)/8$、$(3n+1)/4$。到 2026 年底，我们没检索到解决猜想 4.11–4.14 的报告，也没找到这些证书在 CeTA/IsaFoR 中被认证的记录，作者 2023 年的 Dagstuhl 报告也没有新定理 ([幻灯片](http://emreyolcu.com/talks/encoding-collatz.pdf))。

**【文献】唯一严格的负面结果。** Zantema 的一元系统 $Z$ 在任意维数下都没有自然矩阵解释能删掉任何一条规则，加上依赖对也不行（Thm 3.8/3.10）。证明的思路是：$f(k)=v^\top M^k w$ 是 $\mathbb N$-有理序列，由 Berstel–Soittola 定理，它在某个算术级数的每个剩余类上最终单调；但轨道 $8n+1\mapsto12n+2\mapsto6n+1\mapsto9n+2$ 用到了全部规则，要求 $f(8n+1)>f(9n+2)$，矛盾。作者明确指出这个论证在混合进制下失效，因为那里找不到单一矩阵 $M^n$ ([YAH §3.1.1](https://arxiv.org/abs/2105.14697))。对 $\mathcal T$ 是否存在矩阵或 arctic 证书，至今没有任何定理。

**【笔记已证】3x−1 只差一个字符。** $T'(2x+1)=3x+1$ 对应三进制数字 1，所以 $3x-1$ 的系统是 $\mathcal T'=X\cup\{$`f⊿→⊿`, `t⊿→1⊿`$\}$，与 $\mathcal T$ 只差 `t⊿→2⊿` 右端的一个数字。本地模拟从 ◁ft⊿（值 5）出发，得到 ◁f1⊿(7) → ◁01⊿(10) → ◁2⊿(5) → ◁f1⊿，**字符串字面重复**。所以 $\mathcal T$ 的任何证书都必须用到这个“2”，只看规则形状的方法（左右长度、符号计数）一定失败。3x−1 在正整数上的循环与 $3x+1$ 的负循环 $-1,-5,-17$ 通过 $n\mapsto-n$ 一一对应；$\mathcal T$ 用首位标记 ◁ 只表示正整数，负循环是被定义域排除的，不是被证书排除的。还有一点：3x−1 的 5-循环在 $C$ 形式下是 $5,14,7,20,10$，模 8 余 $\{5,6,7,4,2\}$，避开了 0、1、3。因此“必含 $3\pmod 8$”这条已证结论（Arctic D3、V12 证书）对 $3x-1$ 不成立，这个证书**确实用到了 $+1$**。mod 4 的四条，以及“必含 2、4、6 mod 8”，都没有被 5-循环否定，可能只是对 $c$ 不敏感的弱结论。

**【推断】紧凑编码把 $d$ 锁死在 $\pm1$。** $T_d(2x+1)=3x+(3+d)/2$。只有 $(3+d)/2\in\{0,1,2\}$，即 $d\in\{-3,-1,1\}$ 时，右端才是单个三进制数字。$d=5$ 时要进位，进位可能沿末尾无界传播，必须引入 $i(x)=x+1$ 一类的符号（Schaeffer 的 hybrid 方案）；这与 YAH 的 $d<c$ 紧凑条件一致 ([YAH App. C.2](https://arxiv.org/abs/2105.14697))。hybrid 系统连平凡的 $W(n)=3n/2$ 都没有证出。所以在 $\mathcal T$ 框架内，真正要防的对照系统是 $\mathcal T'$，不是 $3x+5$。

## 解释的表达力在三个地方被卡住

**【文献】复杂度上界。** 单步严格相容的自然矩阵解释推出推导复杂度（DC）至多指数；arctic 推出线性；多项式解释推出双指数；“多项式有界”的矩阵解释可以用加权自动机的歧义度完全刻画，并且可判定 ([Waldmann RTA 2010](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf)；[Hofbauer–Lautemann 1989](https://link.springer.com/chapter/10.1007/3-540-51081-8_107))。域层级 $\mathbb R\supsetneq\mathbb Q\supsetneq\mathbb N$ 和维数层级都严格且无穷，所以没有“维数够大就完备”的定理 ([Neurauter–Middeldorp 2012](https://unpaywall.org/10.1007%2F978-3-642-28717-6_25))。arctic below zero 允许 $\mathbb Z\cup\{-\infty\}$ 系数，但要另加“绝对正”条件来保证良基 ([Koprowski–Waldmann 2009](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772))。可以说，现有的“非良基解释”技巧都是在非良基载体上补一个良基条件，并没有真正离开良基序。

**【推断，附短论证】完整 $\mathcal T$ 不可能有单步 arctic 证明。** 取串 $\triangleleft f^n0^m\triangle$。最右的 $f$ 用 `f0→0f` 穿过 $m$ 个 0 后被 `f⊿→⊿` 吃掉，依次处理每个 $f$，可以得到长度至少 $nm$ 的推导。所以 DC 至少是串长的二次函数，与单步 arctic 蕴含的线性 DC 矛盾。另外，即使只看动态步，单步 arctic 也会推出 $\sigma_\infty(x)=O(\log x)$，这本身就是一个公开的定量猜想。这说明证书只能是多步相对终止，或者依赖对框架下的弱单调代数。这里说的是复杂度障碍，不是不存在性障碍。

**【推断】Berstel 障碍与定理 C 是同一个现象。** 一元情形下，$\Phi(n)=v^\top M^nw$ 在每个剩余类上都形如 $P(n)\alpha^n$，正好是 $\Phi=G_{x\bmod p}(\cdot)$ 型，其中 $p$ 固定、$G_r$ 正则增长。仓库里的定理 C（Lean：`G3Potential.lean` 中的 `G3.C_holds`）是它的连续版本：若每个 $G_r$ 一致连续，且 $\Delta\Phi\ge0$ 最终成立，则 $\Delta\Phi\to0$，所有 $G_r$ 渐近相等。定量上，严格量满足 $\varepsilon\lesssim\Lambda k2^k/X$。这个界还告诉我们逃逸窗口在哪里：$k\approx\log_2X-O(\log\log X)$ 时，右端变成 $O(\Lambda k)$，不再构成约束。混合进制解释读入全部约 $\log x$ 位数字，正好处在这个窗口里，这是它在原理上值得追求的**唯一**结构性理由。

**【推断】2-adic 连续势必然无用。** $T$ 在 $\mathbb Z_2$ 上拓扑共轭于移位 ([Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf))，周期点 $c(w)/D$ 在 $\mathbb Z_2$ 中稠密。所以任何 2-adic 连续的 $\Phi$ 都无法在周期点附近严格下降。有效证书必须在 2-adic 拓扑下不连续，必须使用阿基米德量。对重写系统，这具体化为一条必要条件：**证书必须本质性地用到首位规则 `◁·`**。否则它对左无限串也成立，从而与 2-adic 周期点矛盾。

**【文献 + 推断】可计算性给出的界限。** 广义 Collatz 映射的整体收敛问题是 $\Pi^0_2$-完全的 ([Kurtz–Simon 2007](https://researchr.org/publication/KurtzS07)，二手转述)。固定维数的矩阵解释是可检验的证书类，所以有证书的映射构成 $\Sigma^0_1$ 集，必然漏掉无穷多个收敛映射。这不排除 $3x+1$ 本身有证书，只说明证书的存在必须依赖 $(3,1)$ 的具体算术。另外，“无非平凡循环”是 $\Pi^0_1$ 命题，比 Kurtz–Simon 的层级低一层，不受它直接约束。

## 整数结构变换要么对 c 盲，要么只在密度意义下看见大小

下表对照各变换是否保留三条特征：序与大小（i）、常数（ii）、正性（iii）。

| 变换 | (i) 大小 | (ii) $c=1$ | (iii) 正性 | 已知成果 | 与 $D\mid c$ 的关系 |
|---|---|---|---|---|---|
| 2-adic 共轭 $\Phi$ / $Q_\infty$ | 丢失（等距） | 丢失（$x\mapsto kx$ 共轭到 $T_{3,k}$） | 丢失（$-1$ 是不动点） | Bernoulli 性；周期性猜想 ⇔ 所有 $3x+k$ 无发散 | 周期点 $=c/D$，整数性检验就是 $D\mid c$ |
| 基 6 可逆元胞自动机（Kari） | 保留（$\log_63\notin\mathbb Q$） | 保留 | 保留（有限支撑） | 轨道含一切有限词 | 有限构形不塌缩；推广到无限构形就回到 2/6-adic |
| CQCA（Stérin–Woods） | 保留 | 保留 | 保留 | 三进到二进的转换用 $\Theta(\log x)$ 步；NC¹∖AC⁰ | 2-adic 推广把循环问题变成可达性问题，仍是 $D\mid c$ |
| YAH 二–三进重写 | 保留 | 保留 | 保留 | 弱化命题的自动证明 | 不塌缩，难度全部转移到证书搜索 |
| Tao / Syracuse 随机变量 | 测度意义下保留 | 推测对 $3\nmid k$ 一致 | 保留 | 几乎所有轨道 $\mathrm{Colmin}<f(N)$ | 密度零的例外看不见，对循环盲 |
| 前驱树计数 | 计数意义下保留 | 只通过剩余类 | 保留 | $\pi_1(x)\ge x^{0.84}$ | 只看到 1 所在的分支 |

各行出处：[Bernstein–Lagarias](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)、[Kari 幻灯片](https://www.ci2ma.udec.cl/disco/slides/discoKari.pdf)、[Stérin–Woods](https://arxiv.org/abs/2007.06979v4)、[Tao](https://arxiv.org/pdf/1909.03562)、[Krasikov–Lagarias](https://arxiv.org/abs/math/0205002)。

**【文献】** 周期性猜想 $\Phi(\mathbb Q\cap\mathbb Z_2)=\mathbb Q\cap\mathbb Z_2$ **等价于**“对所有 $k\equiv\pm1\pmod 6$，$3x+k$ 在 $\mathbb Z$ 上无发散轨道” ([Bernstein–Lagarias](https://websites.umich.edu/~lagarias//doc/bernstein.pdf))。这是 2-adic 方法的天花板：它对 $k$ 一致，所以最多解决“无发散”这一半；$3x+5$ 有正循环，它不可能解决“无循环”这一半。**【笔记已证】** 前驱计数对循环看不见：非平凡循环的元素是有限个，所以“$[1,X]$ 中到达 1 的有 $X-O(1)$ 个”与循环存在相容。计数要想加强地板 $X_0$，只能提升为显式集合上的全覆盖，而那就是计算验证。

## 已知的循环排除证明只用地板，不用可除性

**【文献】** Hercher 证明了不存在 $m\le91$ 的 $m$-循环，只需验证 $\le3\cdot2^{69}$ 的整数 ([JIS 26 (2023)](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html))。证明结构 ([ar5iv](https://ar5iv.labs.arxiv.org/html/2201.00406)) 分五步：从乘积恒等式 $2^{K+L}=\prod(3+1/n_i)$ 出发；引理 8 说 $k$ 个连续奇步推出 $n\equiv-1\pmod{2^k}$，从而 $n\ge2^k-1$；引理 20 给出 $n_{i+1}<n_i^{\delta}$，其中 $\delta=\log_23$；引理 22 是基于连分数的最小分母引理；最后迭代地抬高 $K$ 的下界，直到与上界 $K<1.4784\,m\,\delta^m$ 矛盾。本文**不用** Baker/Rhin，也**不用** $D\mid c$。Simons–de Weger 用 Rhin 界得到 $m\le68$ ([Lagarias 书目](https://arxiv.org/pdf/math/0608208))，Steiner 用 Baker 界排除了非平凡 1-循环 ([Lagarias 1985](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/theorem-J.html))。Tao 认为，弱 Collatz 猜想的证明要么靠超越数论，要么需要新的 2、3 幂分离方法 ([Tao 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/))。

**【笔记已证】1-循环证明的重构。** 设奇数极小元 $n$ 后先走 $a$ 个奇步，再走 $b$ 个偶步回到 $n$。地板：$T^j(n)=(3/2)^j(n+1)-1$ 对 $j<a$ 为奇数，推出 $2^a\mid n+1$，再由 $n>0$ 得 $n\ge2^a-1$。闭合方程 $n(2^{a+b}-3^a)=3^a-2^a$ 给出 $n<3^a/D$。Baker 型下界 $\Lambda=(a+b)\log2-a\log3\ge(a+b)^{-C}$ 给出 $n<(a+b)^C$。两者相撞推出 $a$ 有界，剩下有限个情形逐一检查。对 $3x+d$，地板变成 $n\ge2^a-d$，上界变成 $d(a+b)^C$，真循环由最后的有限检查保留下来。对有理环 $c/D$，$\mathbb Z_2$ 中的同余不给出实数下界，所以证明不会多排除任何有理环。**整个过程只用到“正整数 $\equiv-1\pmod{2^a}$ 时至少为 $2^a-1$”这一地板，从未计算 $c\bmod D$。**

**【推断】成员关系与地板的区别。** $D\mid c\iff x_w\in\mathbb Z$ 是成员关系。若对一切 $k$ 使用地板，又会等价于成员关系：若 $x_w>0$ 不是整数，它模 $2^k$ 的最小正剩余 $r_k(x_w)$ 无界。已知证明获得信息的方式是**只截断到 $k\approx\log_2x$ 量级，再配一个 Diophantus 上界**。所以它们属于用户二分法（对 $c$ 盲，或 $\equiv D\mid c$）之外的第三类，即“地板 + Diophantus”。代价是只对游程数 $m$ 有界的字有效：高熵字（$m\asymp a$）上没有随 $a$ 增长的地板，而 Baker 上界会随 $a$ 增长。

**【笔记已证】引理 S（尺度相对化）。** 对奇数 $d\ne0$，令 $\varphi_d(n)=n/d$，则 $\varphi_d\circ T_d=T_1\circ\varphi_d$，且 $\varphi_d$ 保持 2-adic 奇偶；$d>0$ 时保序，$d<0$ 时反序。证明只需两行：$n$ 奇时 $T_1(n/d)=(3n+d)/(2d)$。推论有两条。第一，$(\mathbb Z_{>0},\le,T_d,\bmod2^k)\cong(\tfrac1d\mathbb Z_{>0},\le,T_1,\bmod2^k)$，所以证书必须使用一个在 $\mathbb Z\to\tfrac1d\mathbb Z$ 下不保持的量：正元最小值是 1，而不是 $1/d$。第二，$d=-1$ 时负循环检验与 $3x-1$ 检验是同一条。笔记还给出了一个具体例子：每个字都是某个 $3x+q$ 的整数循环，$q=D/\gcd(c,D)$；例如字 $0011$ 对应 $3x+7$ 的循环 $5\to11\to20\to10$。

## 不塌缩的证书必须通过八道检验

**【推断】检验清单。** 下表来自笔记 `dc_barrier.md`。任何候选方法都应逐条过一遍，失败的那一条应能指认到具体的不等式。

| 编号 | 检验 | 通过标准 |
|---|---|---|
| T1 | $+d$ | 在 $3x+5$（$\{1,8,4,2\}$）、$3x+7$、$3x+13$、$3x+D_u$ 上论证必须断开，并能指出含 $d$ 的那一步 |
| T2 | 符号 / $3x-1$ | 在 $\mathbb Z_{<0}$ 上断开（$-1,-5,-17$）；在重写框架里，就是 $\mathcal T'$ 上的同一证书必须失败（5-循环 $5\to7\to10$、17-循环） |
| T3 | 有理环 | 只能推出 $c/D\notin\mathbb Z_{>0}$，不得推出 $c/D$ 在 $\mathbb Q$ 或 $\mathbb Z_2$ 中不存在 |
| T4 | 平凡环 | 容许 $\{1,2\}$：要么有基础计算，要么有在小 $x$ 处失效的不等式 |
| T5 | 信息增益 | 对单个字的判断不能归结为计算 $c\bmod D$；证书对无穷字族一致成立，验证代价与族大小无关 |
| T6 | 可计算性 | 显式含有 $(3,1)$ 的特定常数或计算（Kurtz–Simon） |
| T7 | 定理 C | 若是逐点势 $G_{x\bmod2^k}(\log x)$，严格量衰减为 $O(\Lambda k2^k/x)$；只有显式含 $1/x$ 级项，或 $k$ 随 $\log x$ 增长的势才有希望 |
| T8 | 高熵 | 在游程数 $m\asymp a$ 的字族上，地板必须随 $a$ 增长；所有已知方法都死在这里 |

**【推断】候选框架对照。** F1“地板 + Baker 覆盖证书”（字族 $\mathcal W_j$，每族配地板 $\ell_j$ 与上界 $u_j$，证明 $\ell_j>u_j$）自动通过 T1–T4，但在 T8 失败，Simons–de Weger 和 Hercher 正是停在 $m\approx92$ 处。F2 逐点势在 T7 失败。F2′ 二阶修正势 $\log x+\psi(x\bmod2^k)/x$ 在 $\varphi_d$ 下变成 $\log n-\log d+d\psi/n$，对 $d$ 敏感；但绕圈求和后，$\log x$ 部分抵消，剩下的正是 $\sum\log(1+\tfrac1{3x_i})$ 与 $\Lambda$ 的比较，等价于 F1 的上界部分，仍然需要地板。F3 前驱树在“对循环不可见”这一点上失败。F5 纯 Baker 下界中的 $D$ 与 $d$ 无关，所以 T1 不通过。F4 YAH 重写加序敏感解释：定义域是有限串，所以 T2、T3 天然通过；与 $\mathcal T'$ 只差一个字符，所以 T1 可以检验；它卡在解释是否存在。还要注意，这类证书一旦存在，就推出“对一切压缩字 $w$，$c(w)/D(w)\notin\mathbb Z_{>0}$”这一全局数论定理，所以它多半要隐式编码某种 $|2^L-3^a|$ 的下界（启发式，未证）。

**【推断】截断地板证书：F1 与 T5 的接口。** 对字 $w$ 的每个旋转 $w^{(j)}$，记 $x_j=c(w^{(j)})/D$，$r_k^{(j)}$ 为 $x_j$ 模 $2^k$ 的最小正剩余。若存在 $j$ 与 $k\le\kappa(w)$ 使 $r_k^{(j)}>x_j$，则 $w$ 不是正整数循环。这是 Hercher 引理 8 的推广。取 $\kappa=\infty$ 时它退化为 $D\mid c$；只有在**字族上一致地**证明 $\max_{j,k\le\kappa}(r_k^{(j)}-x_j)>0$（例如用进位转换器或自动机控制 $r_k^{(j)}$ 的分布，同时用 Baker 界控制 $x_j$ 的实数大小），才获得信息增益。在 $\varphi_d$ 下条件变成 $r_k(dx_j)>dx_j$，含 $d$，所以通过 T1。它能否在高熵族上一致成立，就是 T8 的具体形式，目前没有证据支持或反对。

**【推断】按成本排序的三个下一步。** 第一步成本最低，信息量最大：做 $\mathcal T$ 与 $\mathcal T'$ 的差分实验。用 YAH 仓库 ([rewriting-collatz](https://github.com/emreyolcu/rewriting-collatz)) 的 prover，把 Table 1 的 11 个删规则子系统和 mod 4/mod 8 系统逐一换成 `t⊿→1⊿` 版本，看哪些子结论在 $3x-1$ 下仍然可证。仍可证的属于对 $c$ 不敏感的弱结论；只在 $\mathcal T$ 下可证的，其证书矩阵中 `2` 与 `1` 两个符号的解释之差，就是“+1 被使用”的显式痕迹。由此得到一组经过 T1/T2 筛选的种子证书。之后再把 $\mathcal T$ 的完整目标收窄到 $S_1,S_2$（mod 8 的 1、5 类），作为中间靶标。第二步，计算截断地板证书的触发深度 $\kappa(w)$：对随机字和高熵字族，测 $\kappa(w)$ 与 $\log_2x_{\max}$ 的差（预计为 $O(1)$），并复用 `排除周期的势函数/scripts/thmC_lp.py`，加入 $\psi/x$ 项，检验 F2′ 是否能突破定理 C 的 $\Lambda k2^k/X$ 定量界。如果高熵族上 $\kappa(w)-\log_2x_{\max}$ 的分布有一致上界，并且能用有限转换器描述，那就是 T8 的第一个正面信号。第三步，把 YAH 的已知证书（Farkas 变体、mod 4、mod 8 的 2/3/4/6 类）移植到 Lean，作为 `CollatzLean` 的可检验构件。检验只是逐元素比较矩阵和向量，系数小、维数不超过 5，成本低，但数学增益也低；优先移植第一步筛出的“+1 敏感”证书，例如 Arctic D3、V12 的 mod 8 第 3 类证书。

## 结论

关于“如何避开 $D\mid c$”，主要的新认识是：可除性与地板是同一个整数性事实的两种读法。前者是成员关系，后者是它的单调阿基米德推论。目前所有成功的循环排除证明只走了后一条路，而且只截断到 $\log x$ 的量级。定理 C 与 Berstel 障碍从两侧把逃逸窗口钉在同一个地方：证书读到的 2-adic 精度 $k$ 必须随 $\log_2x$ 增长，固定精度的剩余类势在原理上就被排除。这样一来，研究对象从“找一个更聪明的势函数”变成了一个可检验的问题：**有没有一个有限转换器或矩阵解释，能在正熵字族上一致地产生截断地板？** YAH 的混合进制解释和截断地板证书是这个问题的两种写法。一边可以用 SAT 搜索，一边可以用数值实验测量，两边都能用 $\mathcal T'$ 和 $3x+d$ 当负对照。

仍需说明的不确定性有五点。第一，$\mathcal T$ 有没有矩阵或 arctic 证书，没有任何定理支持或否定。第二，“证书必须隐式编码 $|2^L-3^a|$ 下界”只是启发式。第三，Kurtz–Simon 的精确陈述、Steiner 原文的剩余情形处理方式都没有读到一手资料。第四，Table 1 中 11 个子结论在 $3x-1$ 下的真假还没有逐条核对，这正是第一步实验要回答的问题。第五，高熵字是所有已知方法共同的死角，不应期望任何单一框架在没有新丢番图输入的情况下越过它。
