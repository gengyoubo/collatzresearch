# Freiman 定理与 Balog–Szemerédi–Gowers（加法能量）能否提供"第三种整数性用法"来排除 3x+1 非平凡循环

标记：【证】完整证明（自证或经典定理）；【算】有范围的精确计算；【猜】启发式；【推】未逐条核验的推断。
记号：字 $w=(u_1,\dots,u_K)$，$S=\sum u_i$，$D=2^S-3^K$，$C(w)=\sum_{i<K}3^{K-1-i}2^{s_i}$；循环奇元素集 $X=\{x_0,\dots,x_{K-1}\}$，$3x_j+1=2^{u_j}x_{j+1}$；有理循环 $x_j=C(\sigma^jw)/D$；本原加数 $Q_1(w)=c(w)=D/\gcd(D,C(w))$。
计算脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/ac1/fb.py`（输出 `fb_out.txt`），`.../ac1/modp.py`（输出 `modp_out.txt`），均以 `python -I` 运行，循环由直接迭代生成。

**总判决（一句话）：** Freiman 与 BSG 都**不适用**，而且原因比"前提不满足"更强：一切加法组合不变量在伸缩 $x\mapsto\lambda x$（$\lambda\in\mathbb Q^\*$）下不变，而有理 3x+1 循环乘以 $Q_1$ 恰好是 $3x+Q_1$ 的真实整数循环，乘以 $-1$ 则是 3x−1 型循环，所以它们**被标度过滤器与符号过滤器在定义层面击破**【证】。整数性在加法组合里只能以两种形式出现：(α) 尺寸（相异整数间距 $\ge1$，Sidon 型计数），即已知方法 (i)，且远弱于 $x_{\min}\ge2^{71}$；(β) 指数/格条件 $[\langle X\cup\{1\}\rangle:\mathbb Z]=Q_1=1$，即已知方法 (ii) $D\mid C$。没有第三种。

---

## 问题一：Freiman 定理——用哪个集合、哪个倍增量？整数性是否非平凡地进入？

### Takeaway
最自然的应用是对循环奇元素集 $X$（或 $X\cup 2^UX\cup(3X+1)$）取倍增常数 $\sigma=|X+X|/|X|$；但真实循环与假想循环的 $X$ 几乎都是 Sidon 集（$\sigma\approx(K+1)/2$，最大可能值），Freiman 的"小倍增"前提完全不满足；即便满足，结论也对伸缩不变，被标度障碍击破。**判决：不适用（缺"小倍增"前提）+ 被标度/符号过滤器击破。**

### Cited Findings
- Freiman 定理：若 $|A+A|\le K|A|$，则 $A$ 含于维数 $\le d(K)$、大小 $\le f(K)|A|$ 的（真）广义等差数列中；定理对任意无挠阿贝尔群成立，表述本身"在 Freiman 同构下"进行 — [Wikipedia: Freiman's theorem](https://en.wikipedia.org/wiki/Freiman%27s_theorem)；[Ben Green, Additive Combinatorics 讲义](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf)
- 【算】真实循环的倍增（`fb_out.txt`）：$5x+1$ 的 $\{1,3\},\{13,33,83\},\{17,43,27\}$、$181x+1$ 的两条、$3x-1$ 的 $\{5,7\}$、F3（$m=3..8$）全部是 Sidon 集，$\sigma=(K+1)/2$，能量 $E=2K^2-K$（平凡值）。$3x-1$ 的 17 循环（$K=7$）：$\sigma=3.714$，Sidon 比例 $|X+X|/\binom{K+1}{2}=0.929$，$E=107$（平凡 91）；与 3x+1 的 $-17$ 循环数值**完全相同**（$x\mapsto -x$）。$3x+5$ 的 187、347 循环（$K=17$）：$\sigma=8.53,\ 8.94$（上限 9）；$3x+13$ 的 131 循环（$K=15$）：$\sigma=7.13$（上限 8）；$3x+29$ 的 3811 循环（$K=41$）：$\sigma=21$，恰为 Sidon。偏离 Sidon 最多的是 $3x+17$ 的 23 循环（$K=18$，Sidon 比例 0.579）——元素很小（相对 $K^2$）。
- 【算】假想 3x+1 循环（有理循环乘以分母）：在 $\log_23$ 收敛分母附近的长度类 $(K,S)=(17,27),(41,65),(53,84),(100,159),(306,485)$ 各取 3 个随机字，全部**精确 Sidon**，$E=2K^2-K$。
- 【证】伸缩相等：对字 $(1,4),(1,1,1,1,4),(1,1,1,2,1,1,4),(1,2,1,2,1,2,1,1,4),(1,1,2,1,2,2,1,3)$，有理 3x+1 循环与整数 $3x+Q_1$ 循环（$Q_1=23,13,1,13085,1631$）的 $\sigma$ 与 $E$ 逐一相等，且后者经直接验证是真实循环（`fb_out.txt`）。这是一般事实的实例：$x\mapsto\lambda x$ 是一切阶的 Freiman 同构。
- 2026 年 rStation 上有一篇自称经评审接收的预印本（作者 u/lyapunov_weaver），把 Green–Ruzsa / Tao–Vu 的 Freiman 型包含定理用于 3x+1 轨道状态集 $B$：对正循环给出 $\log(2+\max B)\le C\kappa^8\log^3(\kappa+2)$，对长度给出 $n\le\exp(C\kappa^8\log^3(\kappa+2))$（$\kappa=|B+B|/|B|$）；作者明确说"大倍增仍与 Collatz 反例相容"，不排除循环，且未处理 $3x+d$ — [rStation paper 31](https://rstation.ai/problems/collatz/papers/31)；[rStation post 40](https://rstation.ai/r/collatz/posts/40)。该来源非传统期刊，评审人匿名，帖子评论中还被指出过一处反向的二项式不等式（作者承认），可信度应视为低–中。

### Inferences
- 【证】倍增上界与 Freiman 的方向相反：Freiman 只对 $\sigma=O(1)$ 有内容，而 $K$ 元集的 $\sigma\le(K+1)/2$。循环集落在 $\sigma\asymp K$ 的极端端，Freiman 结论（含于维数 $d(\sigma)$ 的 GAP）此时是空话（任何 $K$ 元集都含于维数 $K$ 的 GAP）。
- 【证】rStation 定理的形式"小倍增 ⇒ 高度/长度有界"与 $x_{\min}\ge2^{71}$ 合起来只能推出 $\kappa\gtrsim(71/C)^{1/8}$，而循环的实际 $\kappa\approx K/2$，所以它对循环**没有排除力**；它的逆否命题（长循环必须大倍增）由 Sidon 数据自动满足。
- 【证】Freiman 定理的整数版本与有理版本等价：每个有限 $A\subset\mathbb Q$ 乘以公分母后 Freiman 同构于 $\mathbb Z$ 中的集合。所以"$X\subset\mathbb Z$"这一事实在 Freiman 框架里**不提供任何信息**；它只在"GAP 步长为整数、因而直径 $\ge |A|-1$"这种**尺寸**形式下出现（rStation 论文的整数性用法也正是高度界与 2-adic 整除，见问题五）。
- 【推】Freiman 型判据若要有用，必须找到一个**循环必然具有小倍增**的集合；本轮尝试的 $X$、$3X+1$、$\bigcup_u 2^uX$ 都没有（问题二的交叉能量同样平凡）。

### Gaps
- 未找到同行评审期刊中把 Freiman 定理用于 Collatz 循环的论文；rStation 论文的证明未独立核验。
- 无法**证明**一般假想 3x+1 循环是 Sidon 集（只有随机字的计算与启发式：元素 $\gtrsim2^{71}$、加法巧合概率极小）。不过判决不依赖于此：即使有小倍增，标度论证照样击破。

---

## 问题二：BSG / 加法能量——$X$ 与 $2^UX$、$3X+1$ 的能量是否足够大？

### Takeaway
循环关系 $3x_j+1=2^{u_j}x_{j+1}$ 只贡献 $K$ 个精确重合，即交叉能量中 $r(0)=K$、贡献 $K^2$，而 BSG 需要 $E(A,B)\ge\delta|A|^{3/2}|B|^{3/2}$ 且 $\delta$ 与 $K$ 无关；实际 $\delta\approx1/K$，BSG 结论退化为 $O(1)$ 大小的子集。**判决：不适用（能量 $\delta\sim1/K$，缺"大能量"前提）+ 被标度/符号/乘数过滤器击破。**

### Cited Findings
- BSG：若 $E(A,B)\ge\delta|A|^{3/2}|B|^{3/2}$，则存在 $A'\subset A,B'\subset B$，$|A'|,|B'|\gg\delta^{O(1)}|A|$，使 $|A'+B'|\ll\delta^{-O(1)}|A|$；它是 Cauchy–Schwarz 的部分逆 — [Note on the Theorem of Balog, Szemerédi, and Gowers (Combinatorica 2024)](https://link.springer.com/article/10.1007/s00493-024-00092-5)；[arXiv:2308.10245](https://arxiv.org/html/2308.10245v2)；Shkredov 的能量综述 [EJC v21i3p44](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i3p44/pdf/)
- 【算】取 $A=aX+c$，$B=\bigcup_{u\in U}2^uX$（$U$ 为循环中出现的 $u$ 值），$E(A,B)=\sum r_{A-B}(t)^2$（`fb_out.txt`）：所有循环 $\max_t r(t)=K$（恰为循环关系在 $t=0$ 处），归一化 $\delta=E/(|A||B|)^{3/2}$：$K=2$ 时 0.442（$5x+1$、$181x+1$、$3x-1$ 完全相同），$K=3$ 时 0.24–0.31（$5x+1$、F3、$3x+5$），$K=7$ 的 17 循环 0.130，$K=15$ 的 131 循环 0.051，$K=17$ 的 187/347 循环 0.040，$K=41$ 的 3811 循环 0.013——随 $K$ 以约 $1/K$ 衰减。
- 【算】$X$ 自身能量：假想 3x+1 循环（$K\le306$）全部取平凡值 $E=2K^2-K$，即 $\delta=E/K^3\approx2/K$。
- 2026 年 rStation 论文给出 3x+1 轨道集的能量**上界** $E(B)\le C_0n^3/(\log\log\log n)^c$（用 polynomial BSG 与 Freiman 包含），并说明不推出无循环 — [rStation paper 31](https://rstation.ai/problems/collatz/papers/31)（可信度同上）。

### Inferences
- 【证】循环关系对能量的贡献上界：$K$ 个关系最多使 $r(0)\ge K$，贡献 $K^2\ll K^3$。要让 BSG 有内容，需要 $\gg K^3$ 个加法重合，即"几乎所有元素对之间都有加法关系"，而循环只提供一条长为 $K$ 的链。BSG 的设计对象（稠密能量）与循环的结构（稀疏的链式仿射关系）不匹配。
- 【证】能量 $E(\lambda A,\lambda B)=E(A,B)$，且 $x\mapsto -x$ 也是伸缩，所以任何能量判据对有理 3x+1 循环与 $3x+Q_1$ 整数循环、对负 3x+1 循环与 3x−1 循环给出相同值（数据中 $-17$ 循环与 17 循环逐项相同）。
- 【算】乘数过滤器：$K=2$ 的 $5x+1$、$181x+1$、$3x-1$ 与 3x+7、3x+11 等的统计量**逐位相同**（$\sigma=1.5$，$E=6$，交叉能量 10，$r_{\max}=2$），$K=3$ 的 $5x+1$、F3 与 $3x+5$、$3x+37$ 也相同。小 $K$ 时加法统计量只是 $K$ 的函数，看不见 $a$、$c$。
- 【推】唯一与能量相关、且确实带有整数性的现象是：小 $d$ 的真实 $3x+d$ 循环会出现额外加法巧合（例如 $3x+17$ 的 23 循环 $E=1462$ 远大于平凡值 630），原因是元素小、$K$ 个奇数挤在 $[1,x_{\max}]$ 中。这是方法 (i)"尺寸"的体现，且方向是**真实循环有更多结构**，不能用来排除。

### Gaps
- 未尝试其他加权能量（如以 $2^{-u}$ 加权、乘法能量 $E_\times(X)$、和积型 $|X+X|+|X\cdot X|$）的系统计算；但由问题三的元定理，凡伸缩不变的量都同样失败（乘法能量对伸缩也不变：$E_\times(\lambda X)=E_\times(X)$）。

---

## 问题三：统一原因——整数性在加法组合中能以什么形式出现？

### Takeaway
【证】令 $Y=X\cup\{1\}$（把常数 1 当作集合元素，循环关系变成齐次线性关系 $3x_j+1\cdot1-2^{u_j}x_{j+1}=0$）。则对有理循环，$\langle Y\rangle=\tfrac{1}{Q_1}\mathbb Z$，所以"$X\subset\mathbb Z$"$\iff[\langle Y\rangle:\langle1\rangle]=Q_1=1\iff D\mid C$。任何在伸缩下不变的性质（全部加法组合不变量）都看不见这个指数。所以 Freiman/BSG 型方法用到整数性只有两条路：尺寸（方法 i）或指数（方法 ii），不存在第三种。

### Cited Findings
- 有理循环与 $3x+d$ 整数循环的对应、本原加数 $c(w)=D/\gcd(D,C)$：[Lagarias 1990, Acta Arith. 56](https://eudml.org/doc/206298)；[Kaneda 2015](https://www.mathstat.dal.ca/FQ/Papers1/53-2/KanedaM2172015.pdf)；项目笔记 [七种方法/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/七种方法排除循环的可行性/report.md)、[混合整除条件/report.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/固定奇步数的混合整除条件/report.md)
- Freiman 同构与"有理集与整数集等价"是加法组合的标准约定 — [Green 讲义](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf)；[Ruzsa, Sumsets and structure](https://www.math.cmu.edu/users/af1p/Teaching/AdditiveCombinatorics/Additive-Combinatorics.pdf)
- 【算】伸缩相等在 5 个字上逐一验证，见问题一。

### Inferences
- 【证】（指数引理）$\gcd(C(\sigma^jw),D)$ 与 $j$ 无关：由 $2^{u_j}C(\sigma^{j+1}w)=3C(\sigma^jw)+D$ 及 $\gcd(D,6)=1$。故 $\langle\{C_j/D\}\cup\{1\}\rangle=\tfrac{g}{D}\mathbb Z$，$g=\gcd(C_0,D)$，指数 $=D/g=Q_1(w)$。
- 【证】（盲性元定理）设 $\Phi$ 是有限子集 $Y\subset\mathbb Q$（带标记元素"常数"）的任一性质，满足 $\Phi(\lambda Y)=\Phi(Y)$，$\lambda\in\mathbb Q^\*$。则 $\Phi$（字 $w$ 的有理 3x+1 循环）$=\Phi$（$3x+Q_1(w)$ 的真实循环），且 $\Phi$（负 3x+1 循环）$=\Phi$（对应 3x−1 循环）。倍增、能量、Freiman 维数、BSG、Plünnecke、Sidon 性、sum-free 性、乘法能量都属于此类。因此它们必然被标度过滤器 (a) 与符号过滤器 (b) 击破。
- 【证】（尺寸形式）$\mathbb Z$ 中唯一的非伸缩不变的"加法组合"事实是相异整数间距 $\ge1$。例如 Erdős–Turán：$[1,N]$ 中 Sidon 集大小 $\le\sqrt N+O(N^{1/4})$。若循环集是 Sidon 的，得 $x_{\max}\gtrsim K^2$；对 $K=10^6$ 也只给 $\approx10^{12}$，远弱于已知 $x_{\min}\ge2^{71}\approx2.4\times10^{21}$（`fb_out.txt`）。这正是方法 (i)。
- 【推】因此"利用全部 $K$ 个元素同时是整数"在加法层面等价于"$Y$ 的群由 1 生成"，即 $Q_1=1$，这是方法 (ii) 的逐字重述；同时性没有带来额外信息，因为由指数引理，一个 $x_j$ 是整数 ⇒ 全部是整数（这在混合整除条件报告中已作为引理证明）。

### Gaps
- 元定理只覆盖伸缩不变的判据；同时用到"$\mathbb Z$ 的序 + 绝对尺寸 + $a=3$"的非齐次判据不在其内，但那正是已知的 Baker/Hercher 路线。

---

## 问题四：$\mathbb Z/D$ 中的加法组合（Littlewood–Offord / 和集覆盖）——Tao 2011 的路线

### Takeaway
在 $\mathbb Z/q$（$q=2^S-3^K$）中，$C(w)$ 的取值集是受限 $K$ 重和集，加法组合能证明它**很大、近似等分布**，但排除循环需要它**恰好避开 0**，这是逐点信息。Tao 2011 用 Littlewood–Offord 只得到条件性结论"若无循环则 $q\gg k$ 或 $q\gg(1+\varepsilon)^k$"，比 Baker 弱，并明言 Baker 之后此类技巧"不再有多大用处"。**判决：可用但只给已知结果（弱于 Baker 的分离界）；对排除循环被 Parseval 屏障击破。**

### Cited Findings
- Tao 的 2011 博文：固定 $k$ 时形如 $\sum3^{k-i}2^{a_i}$ 的和两两不同；典型点附近单形 $\Delta$ 含维数 $\asymp k$ 的立方体，生成一个生成元与 $q$ 互素的平行多面体；$d$ 维这样的平行多面体至少有 $\min(q,d+1)$ 个元素。由此（假设弱 Collatz 猜想）得命题 6：$2^a-3^k\gg k$；命题 7（草图，Riesz 积 + Bohr 集）：$2^a-3^k\gg(1+\varepsilon)^k$。Baker 给出 $q\gg2^a/a^C$ 后，$q$ 超过任何立方体的体积，Littlewood–Offord 只能说明等分布，不能迫使避开 0；Tao 不知道除超越数论外任何分离 2、3 的幂的方法 — [Tao, The Collatz conjecture, Littlewood-Offord theory, and powers of 2 and 3 (2011)](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)
- 同一博文评论区（至 2026 年 1 月）未出现把 Freiman/能量用于循环的实质讨论，仅有一条评论泛泛提及"加法组合方法" — 同上链接。
- 【算】受限和集 $\{C(w)\bmod p\}$ 的覆盖（`modp_out.txt`）：
  - $(S,K)=(8,5)$，$D=13$，字数 $N=35$（$N/D=2.69$）：命中 $\mathbb Z/13$ 中 **12 个剩余类，恰好缺 0**。
  - $p\mid D$ 且 $p\le N$ 的小素数（如 $(14,8)$ 的 11,19,47；$(16,10)$ 的 13,499；$(20,12)$ 的 5,59,1753）：全部剩余类含 0 都被命中。
  - $p=D$ 或大素因子：$(11,6)$ 命中 243/1319，$(21,13)$ 命中 113441/502829，$(22,13)$ 命中 281290/2599981，0 均未命中；$S\le22$ 的这些类中 $D\mid C$ 计数均为 0。

### Inferences
- 【证】$(8,5)$ 例子说明：即使 $N>D$，和集也可以覆盖除 0 外的全部剩余类，而同一组字在 $3x+13$ 下全部是真实循环（标度障碍）。所以任何"和集够大 ⇒ 含 0"的论证（Cauchy–Davenport、Kneser、Littlewood–Offord）在这里都推不出想要的方向；"避开 0"必须是逐点信息，这正是过滤器 (d)。
- 【证】方向性：小素数处和集覆盖全部剩余类，这支持**存在**（与 Holden 用原根构造 $3x+d$ 循环同一机制），而不是排除。
- 【推】Tao 的命题 6、7 的逆否形式"$q$ 小 ⇒ 有循环"是加法组合在本问题中唯一自然的定理形态，它属于"构造循环"一侧，与群论判据的处境一致。

### Gaps
- 未读 Tao 博文中命题 7 的完整证明细节；未核实是否有后续论文把命题 7 无条件化或推广到 $3x+d$。

---

## 问题五：2020–2026 文献中"加法组合 × Collatz"的现状

### Takeaway
同行评审文献中**未找到**把 Freiman 或 BSG 用于排除 Collatz 循环的工作；最接近的是 Tao 2011 的 Littlewood–Offord 讨论（条件性、弱于 Baker），以及 2026 年 rStation 上的非传统预印本（给出轨道集的倍增/能量限制，自承不排除循环）。Tao 2019/2022 的"几乎所有轨道"定理用的是 3-adic 上的 Fourier 衰减，不是 Freiman/BSG。

### Cited Findings
- Tao, "Almost all orbits of the Collatz map attain almost bounded values"（Forum Math. Pi 2022）：用 3-adic 循环群上的斜随机游走与特征函数衰减 — [arXiv:1909.03562](https://arxiv.org/abs/1909.03562v3)；[NSF PAR 版本](https://par.nsf.gov/servlets/purl/10527592)
- rStation paper 31（2026-10-25，v2）："integer rigidity"指引理 7：线段上整数值 Freiman 5-同态必形如 $f(x_i)=a+ux_i+\frac{3^{o_i}}{2^i}h_0$，$2^{n-1}\mid h_0$；对循环与无穷正轨道，该同态为整数仿射。整数性的使用位置：$\mathbb Z$ 中的 GAP 步长、2-adic 整除 $2^\ell\mid h$ 与 $D_u$ 为奇、高度界（$x<3^{r+1}\Rightarrow x+1\le3^{r+1}$）。论文只处理 $3x+1$，未讨论 $3x+d$；列出"足够大加法复杂度的非平凡循环"为未解决的可能性 — [rStation paper 31](https://rstation.ai/problems/collatz/papers/31)
- 检索 "Collatz additive energy / Balog–Szemerédi–Gowers / Freiman sumset" 只返回标准教材与上述 rStation 页面 — 例如 [Freiman's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Freiman%27s_theorem)、[Isabelle/HOL 中的 BSG 形式化](https://www.cl.cam.ac.uk/~lp15/papers/Alexandria/BalogSzemGowers.pdf)

### Inferences
- 【推】rStation 论文中整数性的三处用法分别对应：GAP 步长与高度界 → 尺寸（方法 i）；2-adic 整除 → 局部条件（项目记忆已记录：sign-change/局部条件只等价于 $E\mid c$，对 $D_u$ 盲）。按问题三的元定理，若把它推广到 $3x+d$，结论只会多出 $\log d$ 项，不会区分 $d=1$。它对循环的限制（小倍增 ⇒ 有界）与 Sidon 型真实循环无冲突，因而**不是第三种用法**。
- 【推】Tao 指出"分离 2、3 的幂只有超越数论"的判断，与项目此前"排除力只来自尺寸 + 二项式/乘积结构"的结论一致。

### Gaps
- rStation 论文未经传统同行评审，证明细节未独立核验；未检索到 2020–2026 年 arXiv 上以 "Collatz" + "Freiman"/"sumset"/"additive energy" 为题的论文（可能存在但未被搜索引擎返回）。
- Simons 2008 "Exotic Collatz cycles"、Franco 1990 未读（与本题间接相关）。

---

### 判决表（供报告撰写者直接使用）

| 工具 | 最佳具体形式 | 计算到的量（真实/假想循环） | 判决 | 击破它的过滤器 |
|---|---|---|---|---|
| Freiman | $X$ 或 $X\cup2^UX\cup(3X+1)$ 的倍增 $\sigma$ | 真实：$\sigma=(K+1)/2$ 或接近（Sidon 比例 0.58–1.00）；假想（$K\le306$）：精确 Sidon | **不适用**（缺小倍增前提）【算+证】 | 标度 (a)、符号 (b)【证，伸缩不变】；$K\le3$ 时乘数 (c) 数值逐位相同【算】 |
| BSG / 能量 | $E(3X+1,\ 2^UX)$；$E(X)$ | $r_{\max}=K$，$\delta=E/(|A||B|)^{3/2}\approx0.44\to0.013$（$K=2\to41$），$\sim1/K$；$E(X)=2K^2-K$ | **不适用**（缺大能量前提）【算+证】 | 同上 |
| $\mathbb Z/q$ 中 Littlewood–Offord / 和集覆盖（Tao 2011） | $\{C(w)\bmod q\}$ 的大小 | $(8,5)$：12/13，恰缺 0；小 $p$ 全覆盖 | **可用但只给已知结果**：条件性 $q\gg k$、$q\gg(1+\varepsilon)^k$，弱于 Baker【引】 | Parseval 屏障 (d)；标度 (a)（同一字在 $3x+13$ 下是循环） |
| 整数性在加法组合中的全部形式 | 尺寸 / 指数 $[\langle X\cup\{1\}\rangle:\mathbb Z]=Q_1$ | Sidon ⇒ $x_{\max}\gtrsim K^2$，远弱于 $2^{71}$ | 分别等于方法 (i)、方法 (ii)，**无第三种**【证】 | — |
