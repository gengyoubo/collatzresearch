# 排除周期（non-looping / acyclicity）而非终止性的势函数：文献调研

（调研日期 2026-12-24。标记：**[已核]** = 本次亲自读到原文或摘要页；**[未核]** = 仅来自搜索摘要或记忆，需复查。）

## Q1 重写理论：证明“无环/无 loop”而不证终止的方法

### Takeaway
重写理论中“证明 non-looping”远不如“证明终止”或“证明非终止”成熟：现有文献主要是 Geser–Zantema (1999) 的手工判据（forward closures + 保 loop 的变换），以及反方向的“非 loop 型非终止”证明（Endrullis–Zantema 正则闭集、Emmes–Enger–Giesl pattern rules）。没有找到一个类似 matrix interpretation 那样可自动搜索、专门证明 “不存在 $s\to^+ s$” 的标准工具；Termination Competition 也没有 “cycle-freeness” 类别（未找到相关证据）。

### Cited Findings
- **[已核]** Geser, Zantema, *Non-Looping String Rewriting*, RAIRO Theor. Inform. Appl. **33**(3) (1999) 279–301, DOI 10.1051/ita:1999118。定义 loop 为 $t\to^+ u\,t\,v$；给出四类判据：loop 由 looping forward closures 刻画；dummy elimination 保持 loop 的存在；dummy introduction 亦然；bordered 系统可约化为更大字母表上的更小系统且保持 loop 的存在与不存在。给出 2 规则、2 字母、有无穷归约但无 loop 的 SRS（此前最小例子为 3 规则）。— [Cambridge](https://www.cambridge.org/core/journals/rairo-theoretical-informatics-and-applications/article/nonlooping-string-rewriting/AFB3C7378C5148463790CD4F5C544F79)
- **[已核（摘要级）]** Endrullis, Zantema, *Proving non-termination by finite automata*（RTA 2015；arXiv:1505.00478，早期版本 arXiv:1405.5662）：找一个非空正则语言，在重写下封闭且不含正规形，从而证明非终止，可处理 non-looping 非终止系统。— [arXiv 1505.00478](https://www.arxiv.org/pdf/1505.00478); [TU/e 页](https://research.tue.nl/en/publications/proving-looping-and-non-looping-non-termination-by-finite-automat/)
- **[已核（摘要级）]** Emmes, Enger, Giesl, *Proving Non-Looping Non-Termination Automatically*, IJCAR 2012：9 条推理规则推导 “pattern rules”，并给出检测非 loop 非终止的充分条件。— [RWTH PDF](https://verify.rwth-aachen.de/giesl/papers/IJCAR12.pdf)
- **[未核]** 单规则 SRS 是否存在 “非终止且 non-looping” 的例子是公开问题（搜索摘要所述）。— [搜索结果指向 arXiv 1505.00478 / 相关综述](https://www.arxiv.org/pdf/1505.00478)
- **[已核]** Kfoury, *String Rewriting Systems: Brief Introduction and Sample of Open Problems*, arXiv:2608.19397（2026-08，v2 2026-09）：摘要页未提 Collatz 或 non-looping。— [arXiv](https://arxiv.org/abs/2608.19397)

### Inferences
- 关键区分：loop $t\to^+utv$（含上下文）与 cycle $t\to^+ t$。Collatz 的非平凡周期对应的是 **cycle**（见 Q2 推论），比 loop 更特殊；因此需要证明的是“重写关系在规范串上无圈（acyclic）”，这比 non-looping 还弱。
- 一般原理（本人推导，非引文）：关系 $\to$ 无圈 $\iff$ 存在到某个**全序集（不必良基）**的严格单调映射。对可数集合可取值域为 $\mathbb Q$。所以“排除周期的势函数”= **去掉良基性要求的单调代数（monotone algebra）**。例如把 natural matrix interpretation 的载体从 $\mathbb N^d$ 换成 $\mathbb Z^d$（矩阵仍取非负使单调性保持，首分量严格下降），则得到的是“无圈证书”而非“终止证书”。我没有找到系统研究这类“非良基单调代数 / 无圈证书”的论文——这是一个文献空白（或我检索不到）。
- arctic（max-plus）解释中 Koprowski–Waldmann 已允许“arctic below zero”（整数项），YAH 引为 [KW09]；但其用途仍是终止，不是无圈。

### Gaps
- 未找到 Termination Competition 中任何“cycle / acyclicity / non-looping 证明”类别；未能确认 TPDB 是否有 “NO loops” 证明格式。
- 未查到 Zantema–Ketema–Bruggink 的 cycle rewriting（循环串重写）文献细节；那是“在环形串上重写”的终止，不是“无圈”，不要混淆。
- Payet 的 loop detection（TRS 非终止）只用于找 loop，不证 loop 不存在；未检索全文。

## Q2 Yolcu–Aaronson–Heule 细节

### Takeaway
YAH 用混合二进–三进制串重写系统 $\mathcal T$ 使 “$\mathcal T$ 终止 $\iff$ Collatz 收敛”，用 SAT 搜索 natural/arctic 矩阵解释，证明了若干弱化命题（Farkas 变体、mod 4 全部和 mod 8 的 2,3,4,6 类），并证明 Zantema 一进制系统不存在 natural matrix interpretation 证明（Berstel 型障碍）。论文全部针对终止（收敛），**没有任何系统专门只针对周期**。四个 \$500 悬赏猜想（mod 8 的 1、5、7 类及 {5,7}）在我检索范围内未见解决报告。

### Cited Findings
- **[已核]** Yolcu, Aaronson, Heule, *An Automated Approach to the Collatz Conjecture*, arXiv:2105.14697（v1 2021-05-31，v3 2022-12-31），J. Automated Reasoning（Springer, DOI 10.1007/s10817-022-09658-8，2023 在线）；会议版 CADE-28 (2021)。— [arXiv](https://arxiv.org/abs/2105.14697); [Springer](https://link.springer.com/10.1007/s10817-022-09658-8)
- **[已核]** Zantema 一进制系统 $Z$（5 符号 7 规则）：$h11\to1h$, $11h\diamond\to11s\diamond$, $1s\to s1$, $\diamond s\to\diamond h$, $h1\diamond\to t11\diamond$, $1t\to t111$, $\diamond t\to\diamond h$；Theorem 3.2（[Zan05, Thm 16]）：$Z$ 终止 $\iff$ Collatz 猜想。— [arXiv PDF §3.1](https://arxiv.org/pdf/2105.14697)
- **[已核] Berstel 障碍**：Theorem 3.5（Berstel 定理推论）：$\mathbb N$-有理序列 $x_n=v^\top M^n w$ 在适当周期 $p$ 的每个子序列上为 $(1+o(1))P(n)\alpha^n$，最终单调不减；Corollary 3.6：不存在 $\mathbb N$-有理序列满足对所有 $n$ 有 $x_{8n+1}>x_{9n+2}$。由此 Theorem 3.8：对 $Z$ 不存在任何维数的 natural matrix interpretation 能（在其余规则弱下降下）严格移除哪怕一条规则；Theorem 3.10：加 dependency pairs 也不行。— [arXiv PDF](https://arxiv.org/pdf/2105.14697)
- **[已核]** 混合基系统 $\mathcal T$：符号 $f,t$（二进位 $2x,2x+1$）、$0,1,2$（三进位 $3x,3x+1,3x+2$）、$\triangleleft$（=1，最高位）、$\triangleright$（尾标记），模拟 $T(n)=n/2$ 或 $(3n+1)/2$；规则分 X（交换相邻位的进制，保值）与 D$_T$（作用 $T$）。Claim 1：$N\to_X N'$ 则 $\mathrm{Val}(N')=\mathrm{Val}(N)$；$N\to_{D_T}N'$ 则 $\mathrm{Val}(N')=T(\mathrm{Val}(N))$。Lemma 3.16：只需考虑规范形 $\triangleleft(f|t|0|1|2)^*\triangleright$（用 type introduction）。Theorem 3.17：$\mathcal T$ 终止 $\iff$ $T$ 收敛。— [arXiv PDF §3.2](https://arxiv.org/pdf/2105.14697)
- **[已核]** 注意其“收敛”定义（Def 1.2）：轨道到达含 $z$ 的周期；故“不收敛”同时包含**发散轨道**和**非平凡周期**，论文未将二者分开。— [arXiv PDF](https://arxiv.org/pdf/2105.14697)
- **[已核]** 自动证明的弱化：Farkas 变体（Theorem 4.2，对所有 $n$ 轨道含 1）；Theorem 4.9：若存在不收敛 Collatz 轨道，它不能避开 mod 4 的任一类；Theorem 4.10：不能避开 mod 8 的 2,3,4,6 类。— [arXiv PDF §4](https://arxiv.org/pdf/2105.14697)
- **[已核] \$500 悬赏**：Conj 4.11/4.12/4.13：所有不收敛轨道含 $n\equiv1$ / $5$ / $7\pmod 8$；Conj 4.14：含 $n\equiv5$ 或 $7\pmod8$（{1,5} 与 {1,7} 版本已证）。Conj 4.14 等价于部分函数 $H(n)=3n/4\ (n\equiv0\bmod4)$, $(9n+1)/8\ (n\equiv7\bmod8)$, 否则 $\bot$ 的收敛性（Prop 4.15）。— [arXiv PDF](https://arxiv.org/pdf/2105.14697)
- **[已核]** 论文还指出 natural matrix interpretation 单步证明蕴含派生复杂度至多指数（arctic 则线性），故倾向派生复杂度更小的模拟系统（如 Syracuse 版本 $S$）。— [arXiv PDF §4.3](https://arxiv.org/pdf/2105.14697)
- **[已核（二手）]** Heule 2025-08 暑校讲义把 Collatz 作为“远超 NP”的终止问题展示；未见新定理。— [CMU slides](https://www.cs.cmu.edu/~mheule/MSS/04-collatz.pdf)

### Inferences
- **周期 ⇔ 串圈（本人推导）**：在规范形下每个数字符号至少乘 2，$\triangleleft=1$，故 $\mathrm{Val}(N)\ge 2^{|N|-2}$，固定值的规范串只有有限多个。若 $T$ 有非平凡周期 $n_0\to\cdots\to n_0$，沿周期无限重复模拟，只经过有限多个串，必有串重复，得 $s\to^+_{\mathcal T}s$。反之串圈投影到 $\mathrm{Val}$ 给出 $T$ 的周期（若圈全由 X 规则组成则值不变——需排除 X 子系统自身有圈；X 子系统终止 [YAH 已证 $\mathcal X$ 终止]，所以圈中必含 D$_T$ 步）。故：**“Collatz 无非平凡周期” $\iff$ “$\mathcal T$ 在规范串上（除 $\triangleleft\triangleright$ 外）无圈”**。这正好是“去掉良基性的单调代数”所要证明的对象。
- **Berstel 障碍是否在无圈版本中消失（推测）**：Cor 3.6 依赖 $\mathbb N$-有理序列的最终单调性。若解释载体改为 $\mathbb Z^d$ 且允许向量 $v,w$ 含负分量，则序列成为 $\mathbb Z$-有理序列，不再有最终单调性（可振荡），Theorem 3.8 的证明不能直接搬过来。但矩阵 $M$ 仍需非负以保证单调性，序列仍是 $v^\top M^n w$ 的形式，Perron–Frobenius 主导项可能依然迫使单调——需要具体检查，不能断言障碍消失。
- 与 $D\mid C$ 障碍的关系：值的函数 $\Phi(\mathrm{Val})$ 必须对每个可能周期单独下降，等价于整数性；而串上的势可以依赖**表示（进位排列）**，这是唯一可能绕过的地方，但对周期而言，一条圈经过的串都在有限集合里，势只需在这有限集合上“线性化”这个圈——等价于证明该圈不存在。

### Gaps
- 2023–2026 年未找到 YAH 方向的新论文（新弱化、或任何 \$500 猜想被解决）；Quanta/Nautilus 只有 2020 年报道。
- 未核实 Zantema 2005 原文（*Termination*，RTA/JAR）中是否讨论过“无圈”。

## Q3 Collatz 势函数 / Lyapunov 函数与秩函数可判定性

### Takeaway
没有找到任何同行评审文献给出“只排除 Collatz 非平凡周期的势函数”；网上的“Lyapunov certificate for Collatz”均为 Zenodo/preprints 未审稿稿件。程序分析方面：单路径线性约束循环的线性秩函数（LRF）存在性在整数上 coNP 完全；多路径/分段仿射循环终止不可判定（Tiwari 2004；Ben-Amram 2015 二维整数分段仿射 mortality $\Pi^0_2$ 完全，证明用 Collatz 变体）。Carelli (ICALP 2026) 把一维线性约束循环的终止判定与广义 Collatz 猜想直接挂钩。

### Cited Findings
- **[已核]** Ben-Amram, Genaim, Ouaknine, Worrell, *Termination Analysis of Linear-Constraint Programs*, Found. Trends Program. Lang. 10(1-2) (2026) 1–145，arXiv:2509.06752。要点：
  - 仿射 SLC 循环：Tiwari (2004) 在 $\mathbb R$ 上可判定；Braverman (2006) 在 $\mathbb Q$ 上可判定（齐次情形 $\mathbb Z$ 归约到 $\mathbb Q$）；Hosseini–Ouaknine–Worrell (2019) 在 $\mathbb Z$ 上无限制可判定。
  - 例 3.3：`while (x≥0) x:=−2x+1` 在 $\mathbb Z$ 上终止而在 $\mathbb Q$ 上不终止（唯一不终止初值 $x=1/3$）。
  - Open Problem 2：一般 SLC 循环终止在 $\mathbb R,\mathbb Q,\mathbb Z$ 上是否可判定——开放。
  - Theorem 3.7（Tiwari）：MLC（多路径）循环终止在 $\mathbb Z,\mathbb Q,\mathbb R$ 上不可判定，即使各路径互斥（确定性）；Theorem 3.8（Ben-Amram et al. 2012）：两路径 $x\mapsto A_0x$ 或 $A_1x$（按 $x_i\le0$ 分支）已不可判定。
  - 二维确定性分段仿射循环终止：$\mathbb Q,\mathbb R$ 上不可判定（Blondel et al. 2001），$\mathbb Z$ 上不可判定（Ben-Amram 2015）。
  - 整数 SLC 循环 LRF 存在性 coNP 完全（Ben-Amram–Genaim 2014），MLC 亦 coNP 完全；多种字典序 LLRF 定义下的复杂度表（coNP 完全或 $\Sigma^P_2$）。
  — [arXiv 2509.06752](https://arxiv.org/abs/2509.06752)
- **[已核（摘要级）]** Ben-Amram, *Mortality of Iterated Piecewise Affine Functions over the Integers: Decidability and Complexity*, STACS 2013 (LIPIcs)，期刊版 Computability 2015：二维整数上不可判定（$\Pi^0_2$ 完全）；一维仿射 PTIME、一维分段仿射 PSPACE 完全；不可判定性证明使用 Collatz 问题的变体。— [Dagstuhl](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2013.514)
- **[已核（摘要级）]** Carelli, *Loop Termination and Generalized Collatz Sequences*, arXiv:2605.15094（2026-05-14），ICALP 2026：一维整数线性约束循环终止在一个关于广义 Collatz 序列的长期猜想成立的前提下多项式时间可判定；反之判定程序会解决该猜想的特定开放实例；若一维循环有循环轨迹，则有长度 $\le2$ 的循环轨迹。— [arXiv](https://arxiv.org/abs/2605.15094)
- **[已核（摘要级），非审稿]** Perišić, *Cycle Tree Potentials*（Zenodo 2025-10）：在加速 Collatz 映射的剩余类图上用差分约束 $\varphi(r)\ge\varphi(\mathrm{succ}(r))+w(r)$ 作势函数证书；搜索摘要指出它并未证明每个圈的总权为正。不可依赖。— [Zenodo](https://zenodo.org/records/17315582/files/Cycle_Tree_Potentials.pdf)
- **[已核（摘要级），可疑]** Santana arXiv:2601.03297（声称有限多个周期、无发散轨道）、Bork arXiv:1208.2556（声称无其他周期）——未审核，应视为不可靠。— [arXiv 2601.03297](https://arxiv.org/abs/2601.03297v3); [arXiv 1208.2556](https://arxiv.org/pdf/1208.2556)

### Inferences
- 剩余类图上的差分约束势（Perišić 式）在原理上只能证明“图上的某些圈不可实现”，而 Collatz 剩余类图（mod $2^k$）中每个圈都可被某个 2-adic 整数实现、且对应的“有理周期” $n=C/D$ 总存在——判定实际整数周期又回到 $D\mid C$。这与记忆中的“七种方法二分”一致。
- 秩函数理论的结论（LRF/LLRF 存在性 coNP）只针对线性约束循环；Collatz 作为含 `mod 2` 分支的循环属于 MLC/分段仿射，终止不可判定，**线性（字典序）秩函数不存在**（因为需要的是在无穷多值上严格下降而 $3n+1$ 分支增大；任何 LRF 在单路径 $x\mapsto(3x+1)/2$ 上不下降）——这是显然的推论，未找到专门论文陈述“Collatz 无 LLRF”。

### Gaps
- 未检索到 Lagarias 综述中关于“potential function”的具体段落；Kontorovich–Lagarias 随机模型中的漂移 $\mathbb E[\log T(n)/n]=\tfrac12\log\tfrac34<0$ 是熟知结果但本次未核引文。
- Krasikov–Lagarias 差分不等式（预像计数下界 $x^{0.84}$）是否可视为势函数：未找到相关讨论。
- Tao (2019/2022) 使用的是 Syracuse 随机变量的特征函数衰减，不是势函数；本次未核。
- 广义 Collatz 映射“是否存在周期”的不可判定性（Conway 1972；Kurtz–Simon 2007 $\Pi^0_2$ 完全针对收敛）——周期存在性的精确复杂度本次未核。

## Q4 动力系统中排除周期轨道的判据

### Takeaway
连续/实映射中有 Bendixson–Dulac 的离散类比（McCluskey–Muldowney 1998），但它依赖光滑性与复合矩阵，不适用于整数分段仿射映射。没有找到适用于 Collatz 类整数映射的 Sharkovskii/Dulac 型离散判据。

### Cited Findings
- **[已核（摘要级）]** McCluskey, Muldowney, *Bendixson–Dulac criteria for difference equations*, J. Dyn. Differ. Equ. **10** (1998) 567–575, DOI 10.1023/A:1022677008393：给出排除 $\mathbb R^n$ 中差分方程非平凡周期轨道的条件。— [MaRDI](https://portal.mardi4nfdi.de/wiki/Publication:1272717)
- **[已核（摘要级）]** Dulac 判据的思想与 Lyapunov 方法类似，都依赖构造一个具适当性质的函数。— [arXiv 1502.04651](https://arxiv.org/pdf/1502.04651)

### Inferences
- 对离散映射，“严格 Lyapunov 函数 $\Phi(f(x))<\Phi(x)$ 在某集合上成立”立即排除该集合内的周期（沿周期求和得 $0<0$）。这是唯一通用的“只排除周期”工具；Dulac 型判据本质上是把它推广到“体积/面积收缩”的不变量。对整数映射，等价的形式是：存在 $\Phi:\mathbb Z_{>0}\setminus\{1,2\}\to\mathbb R$ 使 $\Phi(T(n))<\Phi(n)$；这种 $\Phi$ 的存在**等价于**无非平凡周期（由可数 DAG 嵌入 $\mathbb Q$），所以问题全在于 $\Phi$ 的结构类（有限自动机可计算、加权自动机、矩阵解释等）。
- Sharkovskii 定理需要区间上的连续映射；Collatz 的 2-adic 连续延拓 $T:\mathbb Z_2\to\mathbb Z_2$ 与移位共轭（Lagarias），在 $\mathbb Z_2$ 上每个周期都存在（对应所有有理周期），因此 Sharkovskii 型拓扑判据不可能区分整数周期——这又是 $D\mid C$ 障碍的拓扑版本（推论）。

### Gaps
- 未找到 Sharkovskii 定理的整数/非阿基米德类比被用于 Collatz 的文献。

## Q5 截至 2026-12 的状态

### Takeaway
在我检索到的范围内：(a) 没有发表的、专门“只证无圈”的重写/自动机工具；(b) YAH 的四个 \$500 猜想未见解决；(c) 程序分析领域最新进展是 Ben-Amram–Genaim–Ouaknine–Worrell 2026 综述与 Carelli ICALP 2026；(d) 网上所有“Collatz Lyapunov 证书证明无周期”的说法均为未审稿稿件。

### Cited Findings
- 综述 2026 年出版、列出 16 个开放问题（含 SLC 终止可判定性）。— [arXiv 2509.06752](https://arxiv.org/abs/2509.06752)
- Carelli ICALP 2026。— [arXiv 2605.15094](https://arxiv.org/abs/2605.15094)
- Heule 2025 讲义仍将 Collatz 视为开放终止问题。— [CMU slides](https://www.cs.cmu.edu/~mheule/MSS/04-collatz.pdf)

### Inferences
- 对本项目最可操作的方向：在 YAH 系统 $\mathcal T$ 上搜索 **$\mathbb Z$ 载体（非良基）的矩阵/arctic 解释**，要求每条 D$_T$ 规则严格下降、X 规则弱下降。成功即为“无非平凡周期”的证明（不证收敛）。可先用已知存在周期的 $3x+5$、$3x-1$ 类系统作负例测试（对应记忆中“负周期障碍”的建议）：任何候选证书方法若对 $3x+5$ 版本也“成功”则必错。

### Gaps
- 未能检索 2026 年 Termination Competition 结果与 TPDB 中 Collatz 相关条目（`Zantema/z079.srs` 等）的最新状态。
