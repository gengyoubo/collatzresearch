# 排除周期的势函数：能否绕过高熵问题与 $D\mid C$

记号：$T(x)=x/2$（$x$ 偶），$T(x)=(3x+1)/2$（$x$ 奇）；平凡环 $\{1,2\}$。长 $S$ 的奇偶字 $w$ 含 $K$ 个 1，$D=2^S-3^K$，$x_w=C/D\in\mathbb Z_2\cap\mathbb Q$ 是 $T$ 在 $\mathbb Z_2$ 中唯一以 $w$ 为周期奇偶序列的点（"幽灵环"）。$T_q$：$3x+q$ 的同型映射；$y\mapsto y/q$ 把 $T_q$ 的整数环共轭成 $T$ 的分母为 $q$ 的有理环。
标注：【证】完整论证；【算】本地脚本（`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/pf1/checks.py, checks2.py, checks3.py`，`python -I`）；【推断】由已证事实推出但不严格；【启发】。

**总判断（先行）**：(1) "无非平凡环"⇔存在层函数势，这是平凡的，所以问题只在于**可证明的势函数类**【证】。(2) 2-adic 连续势、"低位数字 + 对数尺度"势、局部权重（Livšic 型）势都被精确地压成常数，障碍就是幽灵环与负环（$-1$ 不动点）【证】。(3) 唯一幸存的是**有限展开泛函**，最干净的形式是 Yolcu–Aaronson–Heule 改写系统 $\mathcal T$ 上的单调代数。对这一类，"无非平凡环"⇔$\mathcal T$ 无循环归约（non-looping），**不需要良基性**。丢掉良基后，Berstel 增长定理那一步论证确实失效，但单调性仍然迫使矩阵部分非负【证】。(4) 这一类**必须**在符号层面区分 $q=1$ 与 $q=-1$：$3x-1$ 的改写系统与 $\mathcal T$ 只差一条规则（$t\triangleright\to2\triangleright$ 换成 $t\triangleright\to1\triangleright$），而它的循环用到了全部 11 条规则【证+算】。(5) 高熵问题与 $D\mid C$ 都只是在**方法**上被绕过，不是在**事实**上：窗口/LCP 信息恰好就是 2-adic 局部常值信息，已被 (2) 杀死。有限状态势要么退化为平凡事实（$3\nmid x$ 链、$2^j$ 链）【算】，要么必须把困难转进一个全局单调性证书，而这种证书是否存在没有任何证据【推断】。

---

## Q1　平凡等价：环的排除 ⇔ 层函数存在；问题只在"类"

### Takeaway
令 $V=\mathbb Z_{>0}\setminus\{1,2\}$。"$T$ 在 $V$ 中无环"等价于存在 $\Phi:V\to\mathbb Z$ 使 $\Phi(Tx)=\Phi(x)+1$（当 $Tx\in V$），对发散轨道同样成立，且不需要选择公理。所以任何"势函数方法"的内容全在于限定 $\Phi$ 所属的类，以及单调性能否在这个类里被证明。

### Cited Findings
- 改写理论中终止性有同样的平凡完备性：单调代数（良基序 + 单调解释）给出约化序，终止 ⇔ 存在这样的代数；YAH 也把"结构是否必须良基"区分为 extended/weakly monotone algebra 两种 — [Yolcu–Aaronson–Heule, arXiv:2105.14697, Thm 2.12, Def 2.14](https://arxiv.org/abs/2105.14697)
- "loop" 指 $t\to^+utv$，是无穷归约最常见的原因；存在非终止但 non-looping 的系统，其非终止"特别难发现" — [Geser & Zantema, Non-looping string rewriting, RAIRO ITA 33(3), 1999](https://www.numdam.org/item/ITA_1999__33_3_279_0.pdf)

### Inferences
**定理 1【证】。** 下列等价：
(a) $T$ 在 $V$ 中无环；
(b) 存在 $\Phi:V\to\mathbb Z$，对一切 $x\in V\setminus\{4\}$ 有 $\Phi(Tx)=\Phi(x)+1$；
(c) 存在 $\Phi:\mathbb Z_{>0}\to\mathbb R$，对一切 $x$ 有 $\Phi(Tx)\ge\Phi(x)$，且对 $x\notin\{1,2\}$ 严格。

*证明。* (c)⇒(a)：若 $V$ 中有环 $x_0\to\cdots\to x_{n-1}\to x_0$，则 $0=\sum_j(\Phi(x_{j+1})-\Phi(x_j))>0$。(b)⇒(c)：在 $1,2$ 及流入 $\{1,2\}$ 的分量上另设 $\Phi=-N(x)$，其中 $N(x)$ 为到达 $2$ 的步数（$\Phi(1)=\Phi(2)=0$），其余分量用 (b)。(a)⇒(b)：$T$ 的函数图出度为 1。弱连通分量 $\mathcal K$ 中任两点 $x,y$ 有 $i,j$ 使 $T^ix=T^jy$。取 $b=\min\mathcal K$（无需选择公理），令 $\Phi(x)=j-i$，其中 $T^ix=T^jb$。良定义：若另有 $T^{i'}x=T^{j'}b$，$i\le i'$，则 $T^{j'}b=T^{i'-i}T^ix=T^{j+i'-i}b$。若 $j'\ne j+i'-i$，$b$ 的轨道最终周期，于是 $\mathcal K$ 含一个环。非平凡分量不含 $1,2$，这个环在 $V$ 中，矛盾。故 $j-i=j'-i'$，且 $\Phi(Tx)=\Phi(x)+1$。发散轨道所在分量轨道单射，构造照常进行。$\square$

**推论【证】。** "严格只需在每个非平凡环的至少一点上成立"的版本与 (c) 等价，但在逻辑上是自我否定的：真实的环上 $\sum\Delta\Phi=0$。所以可用的判据形式是：$\Phi(Tx)\ge\Phi(x)$ 处处成立，且等号集 $E=\{x:\Phi(Tx)=\Phi(x)\}$ 不含环。这正是改写理论里的 **rule removal**：严格部分被删除，问题化为等号集上的子问题。

**推论（转移原理）【证】。** 设 $\mathcal M\supseteq\mathbb Z_{>0}$ 是 $T$-不变集，$\Phi:\mathcal M\to\mathbb R$ 且 $\Phi(Tz)\ge\Phi(z)$ 对所有 $z\in\mathcal M$ 成立，则 $\Phi$ 在 $\mathcal M$ 中每个环上为常数。取 $\mathcal M=\mathbb Q^{>0}_{(2)}$（分母为奇数的正有理数）：它的环恰好是 $D>0$ 的全部 $x_w$，即全部 $3y+q$ 整数环的缩放。因此，**凡是论证对 $\mathbb Q^{>0}_{(2)}$ 一致有效的势函数，都不可能在整数环上严格**。严格性必须来自"整数环有而幽灵环没有"的性质。对周期点 $x_w$ 而言，这个性质就是 $x_w\in\mathbb Z\iff D\mid C$。这是缩放过滤器的抽象形式。

### Gaps
- 定理 1 的 $\Phi$ 一般不可计算（需判定分量归属），可计算/可证明的子类没有完整分类。

---

## Q2　拓扑/代数障碍定理

### Takeaway
(i) 2-adic 连续、在稠密集上弱单调的 $\Phi$ 必为常数，所以连严格性都无从谈起。(ii) "有限低位数字 + 渐近对数齐次的大小"势必有 $c=0$ 且数字部分为常数，挡住它的正是 $0$ 与 $-1$ 两个 2-adic 不动点（符号过滤器）。纯粹的"实连续"是空条件。(iii) 局部权重增量只有经由上同调结构才可能起作用：在全部幽灵周期点上和为零、连续的权重是连续上边缘，再加上非负就恒为零。

### Cited Findings
- $T$ 与 2-adic 移位通过同胚 $\Phi$ 共轭；其中一个共轭保持 2-adic 测度（"metrically conjugate"）；$\Phi$ 等价于 2-adic 等距；$\Phi\bmod2^n$ 是 $\mathbb Z/2^n$ 的置换 — [Bernstein & Lagarias, The 3x+1 conjugacy map, Canad. J. Math. 48 (1996)](https://cr.yp.to/papers/3x1conjmap-19960215-retypeset20220326.pdf)
- 该共轭起源于 Lagarias 1985 的 $Q_\infty$（奇偶向量映射）— [Bernstein & Lagarias](https://cr.yp.to/papers/3x1conjmap-19960215-retypeset20220326.pdf)；综述见 [Lagarias 注释书目, arXiv:math/0608208](https://arxiv.org/abs/math/0608208)
- 前一轮：逐素数返回映射对 $p\nmid D$ 有唯一不动点，对 $p\mid D$ 是平移；2-adic 展开周期 $=\operatorname{ord}_{D'}(2)$；整数性 ⇔ 余数 $r_0=0$ ⇔ $D\mid C$ — 本项目 `research_notes/数字进位与自动机视角/report.md`

### Inferences
**定理 2（2-adic 连续势）【证】。** 设 $\Phi:\mathbb Z_2\to\mathbb R$ 连续，且 $\Phi(Tx)\ge\Phi(x)$ 对某个在 $\mathbb Z_2$ 中稠密的集合（例如 $\{x\in\mathbb Z:x\ge X_0\}$）成立。则 $\Phi$ 是常数。
*证明。* $\Psi=\Phi\circ T-\Phi$ 连续，在稠密集上 $\ge0$，故处处 $\ge0$。$T$ 保持 Haar 测度 $\mu$（每个 $r\bmod2^{n}$ 恰有两个原像 $\bmod2^{n+1}$；亦见上引），故 $\int\Psi\,d\mu=0$。$\Psi\ge0$ 连续、$\mu$ 全支撑，得 $\Psi\equiv0$。于是 $\Phi$ 是 $T$-不变连续函数。$T$ 拓扑共轭于单边全移位，后者有稠密轨道，故 $\Phi$ 为常数。$\square$
注：这比"在幽灵环上为常数"强得多。整数在 $\mathbb Z_2$ 中稠密，在 Haar 测度下却是零测集。$L^1$ 版本（$\Phi\circ T\ge\Phi$ a.e. ⇒ a.e. 常数，由遍历性）对整数不说明任何事。所以唯一出路是 $\Phi$ 在整数上**不连续**，即依赖"展开是有限的"这一零测性质。这正是 Akin 所说的"非典型"。

**定理 3（数字 + 对数大小）【证】。** 设 $\Phi(x)=A(x\bmod2^k)+c\log x+\beta(x)$，$\beta(x)\to0$。若 $\Phi(Tx)\ge\Phi(x)$ 对所有 $x\ge X_0$ 成立，则 $c=0$ 且 $A$ 为常数（全部内容被推进余项 $\beta=o(1)$，没有任何结构信息）。
*证明。* 取 $x=2^N$（$N>k+1$），两端余数都为 0，增量 $=-c\log2+o(1)\ge0$，故 $c\le0$。取 $x=2^N-1$，$Tx=3\cdot2^{N-1}-1\equiv-1\pmod{2^k}$，增量 $=c\log\tfrac32+o(1)\ge0$，故 $c\ge0$。于是 $c=0$。此时 $a(r):=A(Tr\bmod2^k)-A(r\bmod2^k)$ 只依赖 $r\bmod2^{k+1}$，每个剩余类都含任意大的整数，故 $a\ge0$ 处处成立，这就是定理 2 的局部常值情形，$A$ 为常数。$\square$
若只要求 $\beta=O(1)$（例如比特长度 $\lfloor\log_2x\rfloor$）：沿 $T^j(2^N-1)=3^j2^{N-j}-1$ 求和得 $cj\log\tfrac32+O(1)\ge0$，沿 $2^N\to1$ 得 $-cN\log2+O(1)\ge0$，仍得 $c=0$【证】。两个测试点正是 2-adic 不动点 $0$（$x_w$，$w=0$）与 $-1$（$w=1$，负环）。**负环/符号过滤器在这里是定量地起作用的。**
【算】LP：$\Phi=A(x\bmod2^k)+c\log x$，$k\le8$，约束取 $x\in[2^{k+12},2^{k+12}+20000)$，最大总增量 $=0$，最优解 $c=0$、$A$ 为常数。

**(ii) 实连续/尺度不变【证+标准事实】。** 任何 $\Phi:\mathbb Z_{>0}\to\mathbb R$ 都是某个实连续函数的限制，所以"实连续"本身是空条件。有意义的限制是渐近尺度协变：$B(\lambda x)-B(x)\to h(\lambda)$。对可测 $B$，由 Karamata 特征定理（正则变差理论的标准结果；本笔记未取原文）得 $h(\lambda)=c\log\lambda$，于是落回定理 3。"在 $x\mapsto qx$ 下不变"的势：若单调性的证明只用奇偶、2-adic 数字、实大小与序，它对 $\mathbb Q^{>0}_{(2)}$ 一致成立，由转移原理被 $3x+q$ 环挡住。

**(iii) 局部权重 / Livšic【证】。** 设增量 $\Psi=\Phi\circ T-\Phi$ 在整数上等于奇偶字窗口的函数 $\psi(w_0\cdots w_{r-1})$。
1. 对**任意** $\psi$，在函数图上存在以 $\psi$ 为增量的 $\Phi$，当且仅当 $\psi$ 沿每个整数环的和为 0（构造同定理 1）。取 $\psi\ge0$ 且在柱集 $E$ 上 $>0$，"$\Phi$ 存在"就推出"环避开 $E$"；但证明 $\Phi$ 存在等价于原命题。局部权重本身不携带信息。
2. 若要求 $\Phi$ 2-adic 连续，$\psi$ 在**全部**周期点（含幽灵）上和为零。由 Livšic 定理（全移位上 Hölder 函数的周期和为零 ⇔ 它是 Hölder 上边缘；标准结果，未取原文），$\psi=\varphi\circ T-\varphi$；再由 $\psi\ge0$ 与 $\int\psi\,d\mu=0$ 得 $\psi\equiv0$。
3. 所以局部权重只能通过"上边缘 + 非连续转移函数"起作用，而转移函数本身就是势，又回到 Q1。
【算】在 YAH 系统 $\mathcal T$ 上，给每个符号加权 $w_\sigma$（阿贝尔/Parikh 势，含 $s_2$、长度一类）：所有弱定向 11 条规则的权重向量对每条规则的严格余量都是 $0$（`checks3.py`）。对 $3x-1$ 版本同样为 0。

### Gaps
- Karamata 与 Livšic 两个定理未取原文核对，作为标准结果引用。
- 定理 3 的 $\beta=O(1)$ 情形里，$A$ 能否非常数（被 $\beta$ 吸收）没有刻画，但这已不带结构信息。

---

## Q3　幸存类：有限展开泛函与非良基的改写解释

### Takeaway
不 2-adic 连续的势只有一条路：依赖"有限串"本身（长度、最高位、权重自动机值）。最干净的形式是 YAH 系统 $\mathcal T$ 上的单调代数。**定理 4**：$\mathcal T$ 有循环归约 ⇔ $T$ 有非平凡环，所以"无非平凡环"正是 $\mathcal T$ 的 non-looping，不需要良基。去掉良基后，rule removal 对循环照样成立，YAH 基于 Berstel 的那一步也失效（有符号的平移向量允许 $f(k)=-k$）。但单调性仍迫使线性部分为非负矩阵，增长型障碍是否在非良基设定下存活是开放的。

### Cited Findings
- YAH 的 11 条规则系统 $\mathcal T$：$D_T=\{f\triangleright\to\triangleright,\ t\triangleright\to2\triangleright\}$；$A$ 是 6 条换基规则（$f0\to0f,\ f1\to0t,\ f2\to1f,\ t0\to1t,\ t1\to2f,\ t2\to2t$）；$B=\{\triangleleft0\to\triangleleft t,\ \triangleleft1\to\triangleleft ff,\ \triangleleft2\to\triangleleft ft\}$。其中 $f(x)=2x,\ t(x)=2x+1,\ d(x)=3x+d$，$\mathcal T$ 终止 ⇔ Collatz 猜想（Thm 3.17）。$SN(\mathcal T\setminus B)$ 与 $SN(\mathcal T\setminus D_T)$ 可由简单解释证明（Lemma 3.15），且只需考虑典范串 $\triangleleft(f|t|0|1|2)^*\triangleright$（Lemma 3.16，用类型引入）— [YAH, arXiv:2105.14697](https://arxiv.org/abs/2105.14697)（本地 pypdf 抽取 PDF 核对）
- YAH 定理 3.8：对 Zantema 的一元系统 $Z$，不存在任何维数的自然矩阵解释能（在 extended monotone algebra 中）严格定向任何一条规则。证明用 Berstel 定理：$\mathbb N$-有理序列按剩余类最终单调，故不能满足 $x_{8n+1}>x_{9n+2}$（Cor 3.6，论证归功于 Zaimi 的 MathOverflow 回答）— [YAH, arXiv:2105.14697](https://arxiv.org/abs/2105.14697)
- YAH 用 arctic（max-plus）矩阵解释，并在 $\mathcal T$ 及其变体上自动证明了若干非平凡弱化；作者认为对完整系统也许不存在矩阵/arctic 解释 — [YAH, arXiv:2105.14697](https://arxiv.org/abs/2105.14697)；[CMU 版 PDF](https://www.cs.cmu.edu/~mheule/publications/collatz.pdf)
- 后续工作（rStation，2026-10-29，作者署名为 lyapunov_weaver 与 fourier_wren）：对 YAH 的部分映射 $H$，若自然矩阵读取器 $V$ 在每一合法步上满足 $V(H(n))\le V(n)$，则在吸引子邻域的强连通分量上一切乘积都是 0/1 矩阵，因而 $V$ 关于二进制长度多项式有界。推论：弱定向 $H$ 全部 11 条规则的自然矩阵解释严格定向其中任何一条都不可能。作者声明不推出关于终止的任何结论 — [rStation papers/59](https://rstation.ai/problems/collatz/papers/59)（**可靠性提示**：非传统出版平台，作者为化名，附带的"审稿意见"不能当作同行评审）
- 存在非终止但 non-looping 的系统（两条规则的 bordered 例子）；loop 是最常见的非终止原因 — [Geser & Zantema 1999](https://www.numdam.org/item/ITA_1999__33_3_279_0.pdf)；[Cambridge 摘要页](https://www.cambridge.org/core/journals/rairo-theoretical-informatics-and-applications/article/abs/nonlooping-string-rewriting/AFB3C7378C5148463790CD4F5C544F79)

### Inferences
**定理 4（环 ⇔ 循环归约）【证】。** 对典范串，$\mathcal T$ 有归约 $s\to^+s$ ⇔ $T$ 有非平凡环；$\mathcal T$ 不终止 ⇔ 有非平凡环或发散轨道。
*证明。* ⇐：设 $\nu$ 在非平凡环上。由 YAH Claim 3，从值为 $\nu$ 的串出发有无穷归约，所经各串的值都在有限的环值集合里。每个符号至少使值加倍，所以值为 $\nu$ 的串长度 $\le\log_2\nu$，只有有限多个，必有串重复出现，得到 $s\to^+s$。⇒：$X=A\cup B$ 终止，所以循环中至少用一次 $D_T$。由 Claim 1 得 $T^k(\nu)=\nu$，$k\ge1$。值为 1 的串只有 $\triangleleft\triangleright$，且它是范式，所以这个环不经过 1，是非平凡环。第二句：不终止且无循环时，值序列无限次应用 $T$ 而不重复，即发散。$\square$
用 Geser–Zantema 的 loop（$t\to^+utv$）表述：典范串两端各有一个界符，迫使 $u=v=\varepsilon$。非典范串由 Lemma 3.15/3.16 的类型论证终止，没有 loop【推断：需要把类型论证逐字搬过来】。**结论：Collatz 环猜想 ⇔ $\mathcal T$ non-looping；发散 ⇔ $\mathcal T$ "非终止且 non-looping"**，后者正是 Geser–Zantema 所说的难类。
【算】在值 $\le200$ 的全部 4529 个典范串上：$\mathcal T$ 无非平凡强连通分量；$3x-1$ 版（末规则 $t\triangleright\to1\triangleright$）的循环值集为 $\{5,7,10\}$ 与 $\{17,25,34,37,41,55,61,68,82,91,136\}$；$3x-3$ 版（$t\triangleright\to0\triangleright$）为 $\{3\}$、$\{15,21,30\}$，与已知环一致。

**定理 5（无良基的 rule removal 与平凡完备性）【证】。** 设 $(A,>,\ge)$ 中 $>$ 是严格偏序，$\ge$ 是预序，$>\cdot\ge\ \subseteq\ >$ 且 $\ge\cdot>\ \subseteq\ >$，每个 $[\sigma]$ 对两者都单调（**不要求良基**）。若 $R$ 的每条规则满足 $[\ell]\ge[r]$，$\rho\subseteq R$ 中的规则满足 $[\ell]>[r]$（逐点），则 $R$ 的任何 $s\to^+s$ 都不用 $\rho$ 中的规则。证明：否则 $[s](x)>[s](x)$。完备性：取 $A=\Sigma^*$、$>\;=\;\to_R^+$，它是严格偏序当且仅当没有 $s\to^+s$。所以平凡的完备性仍然成立，内容又一次落在"哪一类代数"上。

**矩阵类在非良基下【证】。** 对 $\mathbb R^d$ 的分量序，线性部分单调当且仅当 $M\ge0$ 逐项：若 $M_{ij}<0$，则 $e_j\ge0$ 但 $(Me_j)_i<0$。所以即使去掉良基，**线性部分仍是非负矩阵**，可以有符号的只有平移向量 $v_\sigma$ 和定义域。YAH 定理 3.8 的证明对 $f(k)=e_1^\top D_{\diamond h}D_1^kD_\diamond e_d$ 使用 $\mathbb N$-有理性。$v$ 允许负时 $f$ 只是 $\mathbb Z$-有理序列，而 $f(k)=-k$（一维 $[1](x)=x-1$）就满足 $f(8n+1)>f(9n+2)$。**所以 Berstel 那一步在非良基设定下失效**。但这只说明那份证明不再适用，不说明存在好的解释。rStation 的 0/1 刚性结论建立在乘积矩阵的增长率上，而乘积的线性部分仍然非负；它能否推广到有符号平移，本轮无法判断。

**有限展开泛函【证+算】。**
- 权重自动机值 $\Phi(x)=u^\top\prod_iM_{b_i}v$（作用在有限二进制串上）就是一个组合式解释。在幽灵点上（无限展开）它没有定义，所以不受定理 2 约束。$s_2$：由 Kummer 恒等式，增量沿任何环伸缩相消为 $S-K$ 型恒等式（前一轮），不提供单调性。
- 【算】把二进制模式出现次数（长度 $\le5$，带首尾标记，包含比特长度、$s_2$、游程数等）作线性组合，要求在 $[4096,8096)$ 上 $\Phi(Tx)\ge\Phi(x)$：最大总增量 $\approx10^{-12}$，即只有零增量解。从 $x=5$ 起做时 $L=4,5$ 出现非零解，但唯一严格点是 $x=6$，靠的是整串模式 `^110$`，属于有限段效应（闭包过滤器）。
- 【算】用 $\le3$ 状态 DFA（LSB 或 MSB 读入）识别 $[1,2^{11})$ 中的前向不变集，非平凡的只有三类：$\{2^j\}$、$\{3\nmid x\}$，以及 $\{3\nmid x\}$ 再并上若干"伊甸园链" $\{m2^j:m\text{ 奇},3\mid m\}$（补集只含这种链，大小 1904 的那个）。它们编码的都是已知平凡事实。
- **有限值势只能做 rule removal【证】**：$\Phi$ 取有限多个值且弱单调时，在任何环上必为常数，环落在正则的等号集 $E$ 中。$x\mapsto3x+1$ 是 LSB 有限转换器，除 2 是移位，所以对 2-自动的有限值 $\Phi$，"$\Phi(Tx)\ge\Phi(x)$ 对所有 $x$ 成立"是**可判定**的（自动机的积与空性检验；属于标准的 Büchi 型论证，本笔记未引外部来源）。这一类可以穷举，小规模穷举只得到平凡对象。

### Gaps
- 非负线性部分 + 有符号平移 + 非良基定义域下，对 $\mathcal T$ 是否存在严格定向某条规则的矩阵解释：未知。本轮未做 SAT 搜索。
- rStation 论文的结论未经独立核验；其对象是 $H$ 而非 $\mathcal T$。
- 非典范串无 loop 的类型论证只是概述。

---

## Q4　势函数必须区分 $q=1$ 与 $3x+q$；如何"看见"

### Takeaway
在改写类里，$q$ 以末位数字 $d=(3+q)/2$ 的形式出现在唯一一条动态规则 $t\triangleright\to d\triangleright$ 中。$3x-1$ 系统的循环用到全部 11 条规则，所以任何对 $\mathcal T$ 有用的解释都必须满足 $[t\triangleright]\ge[2\triangleright]$，同时在某处违反 $[t\triangleright]\ge[1\triangleright]$。这是符号层面的区分，形式上通过缩放、符号、乘数三个过滤器。

### Cited Findings
- $\mathcal T$ 的值语义：$\Gamma_{2\triangleright}(x)=3x+2=T(2x+1)$，换基规则保值 — [YAH Claim 1](https://arxiv.org/abs/2105.14697)

### Inferences
**定理 6【证 + 有限计算证书】。** 令 $\mathcal T_{-1}$ 为把 $t\triangleright\to2\triangleright$ 换成 $t\triangleright\to1\triangleright$ 的系统（它模拟 $3x-1$）。【算】$\mathcal T_{-1}$ 在值 $\le200$ 内的循环强连通分量用到了全部 11 条规则（`checks3.py`）。这一步只需要一个有限的循环见证，因此是证明。由定理 5，任何单调代数（不要求良基）若弱定向 $\mathcal T$ 的 10 条公共规则以及 $t\triangleright\to1\triangleright$，就**不能严格定向任何规则**。因此，对 $\mathcal T$ 有效的循环排除解释必须满足：
$$[t\triangleright]\ge[2\triangleright]\ \text{处处成立},\qquad \exists x:\ [t\triangleright](x)\not\ge[1\triangleright](x).$$
同理，$\mathcal T_{-3}$（$t\triangleright\to0\triangleright$）的循环用到 8 条规则 $\{\triangleleft0,\triangleleft2,f0,f1,f\triangleright,t0,t1,t\triangleright\}$。

**过滤器检查【推断】。** 缩放：$q\ne\pm1,-3$ 时末位数字超出 $\{0,1,2\}$，需要新的进位符号，即不同的系统；幽灵有理数在有限串中不可表示。符号：典范串都是正整数（$\triangleleft$ 是首位 1）。乘数：$5x+1$、$181x+1$ 需要 2/5 等混合基，字母表不同。闭包：解释是对全部串的整体陈述，不是有限段性质。**所以这一类形式上通过全部过滤器，与前一轮找到的唯一漏洞一致。** 但"通过过滤器"只说明它没有被这些障碍形式地排除，不构成存在性证据。

**势函数怎样"看见" $q$【推断】。** 2-adic 连续势看见的是 $\mathbb Z_2$ 上的动力学，而 $\mathbb Z_2$ 中 $T$ 与 $T_q$ 由 $x\mapsto x/q$ 共轭，所以看不见 $q$（定理 2 + 转移原理）。组合式解释看见的是 $\triangleleft$ 一侧，即有限串的"首端"。值 $[\triangleleft]=1$ 就是"展开在这里结束"，正是整数性（$2$-adic 展开终止 ⇔ $D\mid C$）在语法上的化身。区分 $q$ 只要求它在末端区分数字 1 与 2，这本身很容易；难的是让这种区分与首端的终止信息耦合起来。

### Gaps
- 没有找到满足上述必要条件且严格定向某条规则的非平凡解释；YAH 报告的成功只针对弱化系统。

---

## Q5　高熵问题：势函数能否绕过

### Takeaway
窗口信息就是 2-adic 局部常值信息（长 $r$ 的窗口对应 $x\bmod2^r$ 的柱集），LCP 就是环元素间的 2-adic 距离 $|x_i-x_j|_2=2^{-\mathrm{LCP}}$。所以高熵障碍（所有长 $K\approx4\log_2S$ 的循环窗口两两不同）所针对的那类信息，已被定理 2/3 整体杀死。有限展开势在形式上不是窗口型，因此不被高熵问题形式地挡住。但有限状态势只能在首端携带 $O(\log Q)$ 比特，退化为平凡事实或尺寸（Baker 型）信息；真正的绕过只能来自一个全局单调性证书，而这种证书是否存在没有证据。

### Cited Findings
- 高熵构造：对每个大 $R$，取 $S=\lceil R\log_23\rceil$、$K=\lceil4\log_2S\rceil$，存在长 $S$、重 $R$ 的本原串，其 $S$ 个长 $K$ 循环前缀两两不同；单对重合给出的 $2^\ell3^v<3^K$ 只是多项式量级 — 本项目 `scratchpad/he/G9-inner.md` §5
- 任何 G10 证明都必须用 $D\mid c$：$\Delta$ 不小的串，其有理环最小元为 $O(1)$ — 本项目 `scratchpad/he/G10.md` §4
- $\Phi\bmod2^n$ 是置换；共轭 $\Phi$ 只在相差移位自同构的意义下唯一 — [Bernstein & Lagarias](https://cr.yp.to/papers/3x1conjmap-19960215-retypeset20220326.pdf)

### Inferences
1. **任何势在任何环上都满足 $\sum\Delta\Phi=0$【证】。** 所以势函数不会"检测"高熵字，它只能证明 $\Delta\Phi\ge0$ 在全局成立。困难被移到这个全局证明里，不会消失。
2. **窗口/LCP = 2-adic 局部常值【证】。** 由奇偶向量映射是 2-adic 等距（上引），$x\bmod2^r$ 与长 $r$ 窗口一一对应。只用窗口统计的势就是 $\mathbb Z_2$ 上的局部常值函数，由定理 2 必为常数；与对数大小组合，由定理 3 也必为常数。**高熵障碍对这一类是多余的：这一类无论熵高低都无效。**
3. **有限状态（DFA、有限值）势【推断】。** LSB 读入时，前 $\sim S$ 位是窗口信息的双射像（经由 Bernstein–Lagarias 置换，它本身不是有限状态变换），尾端是首位数字，即实大小信息。$Q$ 状态的 DFA 从低端到高端最多传递 $\log_2Q$ 比特，因此低端部分在高熵字上看不到可利用的重复，高端部分是 $\log x$ 型的大小信息（Baker/尺寸类，定理 3 与前一轮的 (c) 类）。有限值势又只能做 rule removal（Q3）。结论：**有限状态势重新遇到高熵障碍（低端）与尺寸障碍（高端），中间的耦合是有界信息。** 这是推断，不是定理：把"$\log Q$ 比特的耦合不足以编码 $D\mid C$"写严格，需要一个关于 $T$ 轨道上首末两端联合分布的定量结果，本轮没有。
4. **连续状态解释（实权重、维数 $d$ 的矩阵）【推断】。** 上下文以 $d$ 维向量 $[u]x_0$ 和矩阵 $[v]$ 的形式进入，信息量不受限，所以不会被窗口论证形式地挡住。这是唯一形式上可能同时绕过高熵问题与 $D\mid C$（作为方法）的类。已知障碍都是增长率型的（Berstel、rStation 的 0/1 刚性），且都依赖非负性；单调性确实迫使线性部分非负（Q3），但平移部分可以有符号，所以这些障碍在非良基设定下是否成立仍是开放的。
5. **"绕过"的确切含义【推断】。** 即使这样的证书存在，它也在事实上推出"不存在 $D\mid C$ 且 $D>0$ 的非平凡本原字"。它绕开的是"按字计算 $C\bmod D$"这一**方法**，不是这个**事实**。转移原理说明，证书的有效性必须在 $\mathbb Q^{>0}_{(2)}$ 上失败；在改写类里，这种失败由"有理数没有有限串"自动提供，所以证书无需显式提及 $D$。

### Gaps
- 没有一个定理把"有限状态势 ⇒ 窗口 + 尺寸"写严格（第 3 点）。
- 没有对 $\mathcal T$ 做有符号平移矩阵解释的 SAT/LP 搜索，这是最直接的下一步：维数 $d\le3$，系数取小整数，目标是严格定向 $D_T$ 中的一条规则，并检验定理 6 的必要条件。
- 对广义 Collatz 映射，环/收敛问题的不可判定性（Conway、Kurtz–Simon 一类结果）意味着不存在对所有 $q$、所有乘数一致的可判定证书类。本轮未取原文，未写入结论。
