# 数字进位与自动机视角：自动机方法能否排除 3x+1 非平凡环，还是必然回到 $D\mid C$？

记号：环有 $K$ 次奇步、$S$ 次减半，$D=2^S-3^K$，$C=\sum_{i=0}^{K-1}3^{K-1-i}2^{s_i}$（$0=s_0<\dots<s_{K-1}<S$），$x=C/D$；整数环 $\iff D\mid C$。
标记：**[证明]** 本笔记给出完整论证或标准定理直接推出；**[计算]** 本地 Python 验证；**[文献]** 引自来源；**[启发]** 启发式；**[推断]** 由已引事实推出但未严格证明。

脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/au1/cyc.py`（枚举 $S\le 24$ 全部字，用时约 41 秒）。

---

## Q1. "字 $w$ 由正整数环实现"是不是 $w$ 的正则性质？$D\mid C$ 的字集能否被有限/下推自动机识别？

### Takeaway
预期答案"不正则"**是错的方向**：如果考拉兹猜想（环的部分）成立，正整数环字集就是 $\{(10)^n\}$ 及其旋转，是**平凡的正则语言**。因此"证明不正则"做不到（它会推出存在无穷多环）；"证明正则"也排除不了任何环。真正的内容是"这个语言**等于**平凡语言"，而这一步就是 $D\mid C$。另一方面，**正性条件 $D>0$ 本身**（与 $D\mid C$ 无关）在计数层面不是上下文无关的：这是第二道独立的障碍（$\log_2 3$ 无理）。

### Cited Findings
- **[计算]** 在 $3x+1$ 作用于 $\mathbb Z$ 时，枚举全部 $S\le 24$、$1\le K\le S$ 的字（字长 $S$，第 $s_i$ 位为 1），满足 $D\mid C$ 的字恰好对应已知的四个环：$x=1$（字 `10`）、$x=-1$（字 `1`）、$\{-5,-7\}$（字 `110`/`101`）、$-17$ 环（长 11 的字 `11110111000` 及其旋转，例如 $-25,-37,-41,-55,-61,-91$）。没有别的 $D\mid C$ 字。这与项目记忆"负环 −5/−17 能通过所有自动机判据"一致。
- **[证明]** 在"$\mathbb Z$ 上只有这四个环"的假设下，$L_{\rm cyc}=\{w: D(w)\mid C(w)\}$ 是有限个本原字的共轭类之幂的并，所以是正则语言。正环语言 $L^+=\{w:D>0,\,D\mid C\}$ 在猜想下等于 `10` 的旋转之幂，同样正则。
  所以：(a) 任何"$L^+$ 不正则"的证明都会推出存在无穷多环，在猜想成立时不可能做到；(b) "$L^+$ 正则"与非平凡环的存在相容（有限个额外环仍然正则），排除不了任何东西。自动机的正则/非正则二分与环问题**正交**。
- **[证明]** 正性障碍。$C>0$，所以 $x>0\iff D>0\iff S>K\log_2 3$。语言 $L_{>0}=\{w\in\{0,1\}^*:2^{|w|}>3^{|w|_1}\}$ 的 Parikh 像是 $\{(a,b)\in\mathbb N^2: a+b>b\log_2 3\}$，即一个斜率为无理数 $\log_2 3-1$ 的锥。它不是半线性集（半线性集的边界方向是有理的），由 Parikh 定理，$L_{>0}$ **不是上下文无关语言**，所以有限自动机和下推自动机都识别不了它。
  这正是"符号过滤器"（$3x-1$ 环即 $D<0$ 侧的环）在自动机层面的表现：自动机连"$D$ 的符号"都判断不了，更不用说 $D\mid C$。
- **[文献]** Dhiman–Pandey（arXiv:2601.12772，v1 2026-01-19，v2 2026-06-08）断言：广义映射 $T_{q,d}$ 的任意步转移关系在以 2 为基的 Büchi 算术 $\mathrm{BA}_2$ 中不可一阶定义（若可定义，则 $\{q^y\}$ 也可定义，这与 Cobham–Semënov 定理矛盾），因此没有读二进制的有限自动机能识别该关系。同一文 v1 还写出了环方程，定义 2-adic "ghost cycles"，并断言固定 $y$ 时 $\{(x,C):(2^x-3^y)\mid C\}$ 不是半线性集 — [arXiv abs](https://arxiv.org/abs/2601.12772); [v1 html](https://arxiv.org/html/2601.12772v1)。注意：这是未经同行评审的预印本，摘要工具认为其中引理 6.3 的论证不严格。
- **[文献]** Shallit–Wilson《The 3x+1 problem and finite automata》说明：轨道到达给定点（例如恰好 $i$ 步到 1）的输入集合，其二进制表示构成正则语言 — [PDF](https://cs.uwaterloo.ca/~shallit/Papers/wilson.pdf)（文件字体编码导致无法抽取原文定理；出处 Bull. EATCS 46 (1992) 是凭记忆，**未核实**）。
- **[证明]**（标准）对任意 $a,b$，$x\mapsto ax+b$ 在 LSB-first 二进制下可由带进位的有限状态 transducer 实现，$x\mapsto x/2$ 就是移位。所以 $3x+1$、$3x-1$、$3x+d$、$5x+1$、$181x+1$ 的单步图都是 2-同步（$\mathrm{BA}_2$ 可定义）关系；固定奇偶前缀 $w$（长 $n$）的整数集是模 $2^n$ 的一个剩余类（Bernstein–Lagarias 指出 $\Phi \bmod 2^n$ 是 $\mathbb Z/2^n$ 上的置换 — [Bernstein–Lagarias](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)）。

### Inferences
- **[推断]** 自动机方法只有两种用法。(i) 有界步数：任何由有界段落定义的性质都在 $\mathrm{BA}_2$ 中，对每个 $ax+b$ 都可定义，因而被"闭包过滤器"与"乘数过滤器"挡住，看不到 $c=1$ 的特殊性。(ii) 无界迭代：一离开正则/Presburger/$\mathrm{BA}_2$ 世界，余下的判据正是"$C/D$ 是否为整数"，也就是 $D\mid C$。
- **[推断]** 自动机视角下有两道**彼此独立**的障碍：①**整除障碍** $D\mid C$（固定 $K$ 时对 $S$ 非半线性）；②**大小/符号障碍** $D>0$（$\log_2 3$ 无理，非上下文无关）。②比①"便宜"（Baker 型线性形式下界可处理），但它已经超出下推自动机的能力。

### Gaps
- $L_{\rm cyc}$ 的正则性在无条件下无法判定（等价于一部分环猜想）。"无穷多本原环字能否构成正则语言"（即泵引理形式 $uv^nw\in L_{\rm cyc}\ \forall n$ 是否可能）我没有找到文献；**[启发]** 2-adic 上 $x_{uv^nw}\to$ $v$ 的 ghost 点，而 $D_n$ 指数增长，这种情形几乎不可能，但没有证明。
- Shallit–Wilson 的原文定理陈述未能抽取。

---

## Q2. Cobham / Cobham–Semënov / Furstenberg ×2×3 刚性能否迫使环集合周期化从而导出矛盾？

### Takeaway
不能，而且原因是结构性的：**每个奇偶字 $w$ 都有一个有理数 ghost 环 $x_w=C/D\in\mathbb Q\cap\mathbb Z_2\cap\mathbb Z_3$**。它的 2-adic 与 3-adic 展开**都是最终周期的**，即在所有进制下都是"最自动"的对象。Cobham 和 Furstenberg 只能区分"周期"与"非周期/无理"，而真环和 ghost 环都落在周期一侧。在自动机语言里，"是整数"等价于"展开的周期平凡"，也就是 $D/\gcd(C,D)=1$，即 $D\mid C$。

### Cited Findings
- **[文献]** Cobham 定理：一个集合若在两个乘法独立的基 $k,l$ 下都是自动的，则它最终周期（等价地，在一个有限集之外是有限个等差数列之并）— [Wikipedia: Cobham's theorem](https://www.Wikipedia.org/wiki/Cobham%27s_theorem); [Allouche–Shallit, Automatic Sequences, Cobham's theorem 章](https://www.cambridge.org/core/books/automatic-sequences/cobhams-theorem/C070C48818D5A1C8602FE789386D264D)。
- **[文献]** Furstenberg 交集猜想（关于 ×p、×q 不变闭集交的维数）已于 2019 年由 Shmerkin（Annals 189(2)）与 Wu（Annals 189(3), 707–751）独立证明。但关于测度的 ×2×3 猜想仍然开放 — [Wu, Annals](https://annals.math.princeton.edu/2019/189-3/p02); [Shmerkin, Annals](https://annals.math.princeton.edu/2019/189-2/p01)；第三个证明见 [Austin arXiv:2009.01292](https://arxiv.org/pdf/2009.01292)。
- **[文献]** Dhiman–Pandey 定理 4.1：每个可容许模式在 $\mathbb Z_2$ 中有唯一的环方程解（因为 $2^x-3^y$ 是奇数，是 $\mathbb Z_2$ 的单位），称作 ghost cycle。引理 5.1：它是自然数 $\iff$ 二进制展开有限 $\iff (2^x-3^y)\mid C$ — [v1 html](https://arxiv.org/html/2601.12772v1)。
- **[证明]** 设 $D'=|D|/\gcd(C,D)$。$x_w$ 的 2-adic 展开最终周期，周期等于 $\mathrm{ord}_{D'}(2)$；因为 $3\nmid D$，3-adic 展开也最终周期。所以 $x_w$ 在 2 进制和 3 进制下都"自动"，Cobham 定理（它对周期对象不施加任何限制）给不出矛盾。整数性 $\iff D'=1\iff D\mid C$。
- **[证明]**（依据 Furstenberg 1967 的经典定理：$\mathbb T$ 上 ×2、×3 不变的闭集要么有限，要么是整个 $\mathbb T$；此处凭背景知识，未单独核对原文）环轨道是有限集，有理点的有限不变集正是 Furstenberg 定理**允许的例外**。所以 ×2×3 刚性同样分不开真环与 ghost 环。

### Inferences
- **[推断]** 任何"Cobham 型"论证都必须先证明某个集合是**无穷**的、并且同时是 2-自动和 3-自动的，然后得到矛盾。但环集合在猜想下是有限的（因而在所有基下都自动），所以没有矛盾可以导出。要让 Cobham 起作用，必须找一个在"存在非平凡环"时**无理/非周期**的对象，而所有与单个环相关的对象（$x$、轨道、奇偶字）都是有理/周期的。这就是 Cobham 在环问题上失效的根本原因。
- **[推断]** 过滤器检验：$3x+d$ 的环、$5x+1$ 的环、$3x-1$ 的环同样给出有理的、两进制都周期的点，所以 Cobham/Furstenberg 型论证必然通不过缩放、乘数和符号三个过滤器，除非额外用到 $c=1$ 的算术信息（那就回到 $D\mid C$）。
- **[启发]** Cobham 可能有用的唯一方向是**发散轨道**：发散轨道是无理的 2-adic 点（Lagarias 周期性猜想说 $\Phi$ 把有理数映到有理数）。但这与环问题无关。

### Gaps
- 没有找到任何文献把 Cobham–Semënov、Durand 或 Bès 的推广用于 3x+1 环；Dhiman–Pandey 只用它证明不可定义性（负面结果）。

---

## Q3. 不可判定性（Conway、Kurtz–Simon、小图灵机）与终止性证明器（Yolcu–Aaronson–Heule）遇到的障碍是不是 $D\mid C$？

### Takeaway
不可判定性结果是**一致性**的结论（针对整个广义 Collatz 函数族），对单一的 $3x+1$ 映射没有逻辑约束力。Yolcu–Aaronson–Heule 证明了一些弱化版本；他们的负面结果（一元编码下自然矩阵解释不存在）是一种**增长率障碍**（Berstel/Soittola 的 $\mathbb N$-有理序列理论），不是 $D\mid C$。混合二进制–三进制系统是否存在矩阵解释仍然开放。不过，一个成功的终止性证书必然同时排除环，而且必须是专门针对 $+1$ 规则的局部数字规则证书，因此它**不受**缩放和乘数过滤器的形式约束（$3x-1$、$5x+1$ 的系统是不同的规则集，本身不终止）。

### Cited Findings
- **[文献]** Kurtz–Simon《The Undecidability of the Generalized Collatz Problem》，TAMC 2007，LNCS 4484，542–553：在 Conway 1972 的基础上证明广义 Collatz 问题（全体输入是否都到达 1）是 $\Pi^0_2$-完全的 — [researchr](https://researchr.org/publication/KurtzS07); [Lagarias 注释书目 II](https://arxiv.org/pdf/math/0608208); [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Problem)。
- **[文献]** Michel《Small Turing machines and generalized busy beaver competition》，TCS 326 (2004)：TM(2,4) 和 TM(3,3) 中有一些机器，其停机问题取决于目前开放的 Collatz-like 问题。多数 busy-beaver 冠军机器的行为也是 Collatz-like 的 — [Michel 综述 arXiv:0906.3749](https://arxiv.org/pdf/0906.3749); [Michel LMCS 2015](https://lmcs.episciences.org/1611/pdf)。
- **[文献]** Yolcu–Aaronson–Heule《An Automated Approach to the Collatz Conjecture》（CADE 2021；J. Automated Reasoning 2023；arXiv:2105.14697 v3 2022-12-31）— [arXiv](https://arxiv.org/abs/2105.14697); [JAR](https://link.springer.com/10.1007/s10817-022-09658-8)。从全文（arXiv v3）读到的要点：
  - 他们构造了一个混合二进制–三进制的串重写系统 $\mathcal T$，证明它终止 $\iff$ 考拉兹猜想成立（Thm 3.17），另有混合系统 $\mathcal L$（Thm 3.19）。
  - 负面结果（Thm 3.8 / 3.10）：对 Zantema 的一元系统 $\mathcal Z$（Zantema 2005 证明它终止 $\iff$ 考拉兹），**不存在**能直接删去任一规则的自然矩阵解释，即使加上 dependency pairs 也不存在。证明靠 Berstel 定理：$\mathbb N$-有理序列沿某个等差子列最终单调，因此不可能对所有 $n$ 有 $x_{8n+1}>x_{9n+2}$（Cor 3.6）。
  - 自动证明的弱化版本：玩具函数 $W$（Thm 4.1）；Farkas 变体 $F'$（Thm 4.2，需要 arctic 或较大矩阵）；Thm 4.9（非收敛轨道不能回避任何模 4 剩余类）；Thm 4.10（不能回避模 8 的 2、3、4、6 类）。对模 8 的 1、5 类（以及 0、7 类），他们给出 500 美元悬赏猜想 4.11、4.12。
  - 结论部分原话的意思是：可能**根本不存在**能证明 $\mathcal T$ 终止的矩阵解释，作者认为这本身就是一个有意义的结果。
  - 他们在相关工作中提到 Kari 的 base-6 元胞自动机（乘 3 与乘 3/2），以及 Kauffman 的 string arithmetic。
- **[文献]** Stérin–Woods 指出，在 base 6 中 Collatz 过程可以写成局部元胞自动机，因为没有长距离进位 — [arXiv:2007.06979](https://arxiv.org/pdf/2007.06979v2)。Kari 的 base-6 CA 只找到二手描述 — [Kari 幻灯片](https://www.ci2ma.udec.cl/disco/slides/discoKari.pdf)。

### Inferences
- **[证明]** 对固定映射，"存在非平凡环"是 $\Sigma^0_1$ 命题（有限见证）。所以"无非平凡环"是 $\Pi^0_1$ 命题：如果它是假的，就可以被有限计算证伪。整个族的不可判定性（Conway/Kurtz–Simon）不意味着这个具体命题不可证。
- **[推断]** 矩阵解释是一个加权自动机（$(\max,+)$ 或 $(+,\times)$ 半环上的有限维表示），可以看作"李雅普诺夫函数"：沿每条重写严格下降。因为环上各步下降量之和必须为 0，所以存在这样的解释就直接蕴含不存在非平凡环，同时也排除发散。它与 $D\mid C$ 的关系：
  - 解释定义在**有限**数字串上，ghost 环对应无限 2-adic 串，不在定义域内。所以这个方法**不会被 ghost 环形式地挡住**，与 Q2 的 Cobham 型方法不同。
  - $3x-1$ 和 $5x+1$ 的对应重写系统规则不同，并且不终止，所以缩放和乘数过滤器不构成形式障碍。
  - 但 $3x+1$ 系统本身有平凡环 $1\to4\to2\to1$，系统 $\mathcal T$ 是靠终止符号设计绕开的。有限维解释能否"看见" $D\mid C$ 的算术完全未知。Yolcu 等人对一元编码的负面结果属于增长率层面（Berstel），与 $D\mid C$ 无关。
  - 结论：终止性证明器碰到的是**另一类障碍**（有限维证书是否存在），目前既没有被证明等价于 $D\mid C$，也没有被证明独立于它。
- **[推断]** Yolcu 等人的 4.9/4.10 类结论是关于"无穷轨道不能回避某些剩余类"的。对环，它们给出的约束是：环中必须出现这些剩余类。这只是有界段落（模 $2^3$）的性质，按闭包过滤器不可能单独排除环。

### Gaps
- Conway 1972 与 Kurtz–Simon 的结果是否也覆盖"广义 Collatz 映射**环存在性**"的不可判定性：没有核实到原文陈述。
- Margenstern 与 Michel 关于小机器模拟 Collatz 的具体定理没有取得全文。
- 是否有人证明过混合基系统 $\mathcal T$ 不存在 arctic/natural 矩阵解释：没有找到（截至检索，作者称这是开放问题）。

---

## Q4. 奇偶序列与共轭映射的自动序列视角（Bernstein–Lagarias）：非平凡环的奇偶字是否被迫"非自动"？

### Takeaway
不可能有这样的定理：环的奇偶序列是周期序列，周期序列对所有 $k$ 都是 $k$-自动的。自动性在这里只对**发散**轨道（无理 2-adic 点）有意义，相关内容是 Lagarias 的周期性猜想。环问题在共轭映射视角下就是"$\Phi^{-1}$ 把哪些周期序列映到 $\mathbb Z$"，等价于 $D\mid C$。

### Cited Findings
- **[文献]** Bernstein–Lagarias《The 3x+1 conjugacy map》（Canad. J. Math. 1996）：共轭映射 $\Phi$ 在 2-adic 整数上把移位共轭到 3x+1 映射；$\Phi\bmod 2^n$ 是 $\mathbb Z/2^n$ 上的置换，其阶为 $2^{n-4}$（$n\ge 6$）；周期性猜想（$\Phi(\mathbb Q\cap\mathbb Z_2)=\mathbb Q\cap\mathbb Z_2$）可以推出整数上没有发散轨道；还猜想 $\Phi$ 恰有两个奇不动点 — [Lagarias 主页 PDF](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf); [Cambridge PDF](https://core-prod.cambridgecore.org/core/services/aop-cambridge-core/content/view/6975BB4A8C46CF6842217043AAF9EC13/S0008414X0004606Xa.pdf/3x_1_conjugacy_map.pdf)；推广与后续工作见 [Edgington arXiv:1206.0553](https://arxiv.org/pdf/1206.0553)、[Rozier/欧氏嵌入 arXiv:1805.00133](https://arxiv.org/pdf/1805.00133)、[arXiv:1102.5547](https://arxiv.org/pdf/1102.5547)。
- **[文献/背景]** Sturmian 词具有无理字母频率，而自动序列的字母频率（若存在）是有理的，因此 Sturmian 词不是自动序列。这一点在检索结果中只得到间接支持（[Wikipedia: Automatic sequence](https://en.wikipedia.org/wiki/Automatic_sequence)），标准出处是 Allouche–Shallit (2003)。
- **[证明]** 环的奇偶序列是周期的，所以对每个 $k$ 都是 $k$-自动的。"非平凡环的奇偶字必须非自动"不可能成立。项目记忆中"$D$ 最小的字是 Christoffel 字"在这里的含义是：它们是 Sturmian 词的有限截段，每个有限截段仍然是周期字的一个周期，所以没有自动性障碍。

### Inferences
- **[推断]** 正性约束（Q1 中的障碍②）可以用 Sturmian 语言表述：$D>0$ 的边界由斜率 $\log_3 2$ 的 Sturmian/Christoffel 结构控制。它不自动、不上下文无关，但只约束 $(S,K)$，不约束整除性。
- **[推断]** 共轭映射视角把环问题改写为"有理 2-adic 点中哪些是整数"，即有理数 $C/D$ 的约分问题，本质就是 $D\mid C$。

### Gaps
- 没有找到任何关于"非平凡环奇偶字的自动性/复杂度"的已知定理。考虑到上面的证明（周期必自动），这类定理不可能存在。

---

## Q5. 截至 2026 年 12 月的自动机/自动化方面的新结果

### Takeaway
没有找到用自动机或自动推理排除 3x+1 环的新的实质结果。2026 年相关的主要是 Dhiman–Pandey 的不可定义性（负面）结果；其余是未评审、只在模型内部成立的预印本。

### Cited Findings
- Dhiman–Pandey arXiv:2601.12772（v2 2026-06）：$\mathrm{BA}_2$ 不可定义 + ghost cycles + 非半线性 — [arXiv](https://arxiv.org/abs/2601.12772)。
- Brauer arXiv:2506.21728（2025）：60 状态的十进制符号自动机。它的"无其他符号环"只是对模型本身的陈述，不是关于整数映射的定理 — [arXiv](https://arxiv.org/abs/2506.21728)。
- Pratiher arXiv:1608.03600 v7（2026-03 修订）：有限状态机语言描述 + 猜想 — [arXiv](https://arxiv.org/html/1608.03600v7)；Santana arXiv:2601.03297（声称有限性，未经核实）— [arXiv](https://arxiv.org/html/2601.03297v4)；Cambridge Open Engage 上一篇 2026 年 1 月的"否证非平凡环"预印本已**撤回** — [链接](https://www.cambridge.org/engage/coe/article-details/696555ed5c91413e6e9278cb)。
- Yolcu–Aaronson–Heule 的悬赏猜想（4.11/4.12）：检索中没有发现已被解决的报告 — [arXiv](https://arxiv.org/abs/2105.14697)。

### Inferences
- **[推断]** 自动机方向的最新进展都是"不可能性"性质的结果（不可定义、非半线性），与本项目"七种方法二分"的结论一致：方法要么对 $c$ 和符号盲目，要么 $\equiv D\mid C$。自动机方法额外给出了一个**精确刻画**：盲目的那一侧 = 有界步数（$\mathrm{BA}_2$ 可定义）；$\equiv D\mid C$ 的那一侧 = "有理 2-adic 点的展开周期是否平凡"。另外还出现一道独立的大小障碍 $D>0$（非上下文无关）。唯一形式上不落入这个二分的是**有限维终止性证书**（矩阵解释），但它的存在性完全开放。

### Gaps
- 只做了一般检索，没有系统查 2026 年下半年的 CADE、IJCAR、DLT 会议论文集，可能有遗漏。
