# 用 SAT/SMT 自动搜索终止性证书（矩阵解释及相关序），应用于 Collatz 字符串重写系统 𝒯

约定：𝒯 = {ad→d, bd→gd, ae→ea, af→eb, ag→fa, be→fb, bf→ga, bg→gb, ce→cb, cf→caa, cg→cab}（ASCII 记法：a,b = 二进制 0,1，即 f,t；e,f,g = 三进制 0,1,2；c = ◁；d = ⊿）。𝒯′ 为 3x−1 版本，只把 bd→gd 换成 bd→fd。T-0i 指 YAH 仓库 `relative/collatz-T-0i.srs`，即删去第 i 条规则后的相对 top 终止问题。在这些文件里，c 开头的三条规则是严格的 top 规则（`|->`），其余都是弱规则（`->=`）。所以 bd→gd 在 T-0i 中**始终是弱规则，不会被删掉**。T-02 删的正是 bd→gd，因此 T-02′ = T-02。本地实验脚本都在 `research_notes/考拉兹终止性五个证书方向/scripts/`。

## Q1：今天可扩展性最好的矩阵解释编码是什么？可行规模多大？YAH 的编码细节和瓶颈在哪里？

### Takeaway
在小系数的矩阵解释和 arctic 解释上，目前最好的做法仍然是 **unary/order encoding 的 eager bit-blasting 加 CDCL**。YAH、AProVE 和 Codish–Fekete–Fuhs–Giesl–Waldmann 的结果都指向这一点。YAH 能做到的规模是：维数 ≤ 5（自然数）或 ≤ 5（arctic），每个系数至多取 8 到 12 个不同的值，公式在 10^4 到 10^5 个变量、10^5 到 10^6 条子句的量级。完整 𝒯、S1、S2 在“最多 7 维、系数最多 8 个值”的范围内没有找到证书，S1 和 S2 上投入了数千 CPU 小时。瓶颈不在公式大小。**第一步（从完整系统里删掉一条规则）**才是难点，删掉一条之后剩下的步骤都容易。

### Cited Findings
**SAT 编码的谱系**
- 矩阵解释由 Hofbauer–Waldmann（SRS）和 Endrullis–Waldmann–Zantema（TRS，IJCAR 2006 / JAR 40(2–3):195–220, 2008）提出。把维数和系数都设上界后，搜索变成有限问题，再交给 SAT 求解 — [EWZ JAR 2008 记录](https://research.vu.nl/en/publications/matrix-interpretations-for-proving-termination-of-term-rewriting-2/)；[Waldmann IJCAR'06 幻灯片](https://www.imn.htwk-leipzig.de/~waldmann/talk/06/ijcar/main.pdf)
- Matchbox 早期（2006）每个矩阵元只用 1 bit，计算限制在 {0,1} 上 — [Waldmann/Hofbauer RTA'06 幻灯片](https://www.imn.htwk-leipzig.de/~waldmann/talk/06/rta/rta06.pdf)（搜索摘要转述）
- Fuhs、Giesl、Middeldorp、Schneider-Kamp、Thiemann、Zankl 在 SAT 2007（pp. 340–354）上把多项式解释的搜索编码成 SAT，在 AProVE 中实现，报告的加速达到数量级 — [researchr](https://researchr.org/publication/FuhsGMSTZ07)；[dblp](https://dblp.org/rec/conf/sat/FuhsGMSTZ07)
- “Exotic Semi-Ring Constraints”（Codish、Fekete、Fuhs、Giesl、Waldmann，SMT 2012）比较了三种做法：基于 order encoding 的 unary bit-blasting、binary bit-blasting、直接用 SMT（布尔函数加整数线性算术）。结论是 unary **通常优于** binary 和 SMT，适用对象包括 arctic 半环 — [EasyChair](https://easychair.org/publications/open/TXn)；[BGU 记录](https://cris.bgu.ac.il/en/publications/exotic-semi-ring-constraints/)
- termtools 邮件列表的讨论提到两点。AProVE 用的是 Fuhs 报告 §5.3 那种 unary order encoding 的变体。Matchbox 的约束本质上是 QF_NIA（自然数矩阵）和 QF_LRA（arctic），通过 Ersatz 库 eager bit-blast 成 SAT。（原帖页面返回 403，以上来自搜索摘要，属二手信息） — [termtools 线程](https://lists.rwth-aachen.de/archives/list/termtools@lists.rwth-aachen.de/thread/FNDNU5Y7TGXYXX34YWKFO2ICSRT6M3ME)
- Termination Competition 2025 中，SRS 类最强的两个工具是 matchbox 和 MnM。MnM 用的是 “core matrix interpretations”，CeTA 原先不支持这一变体，所以 MnM 证明完全无法认证。FSCD 2026 的论文（Thiemann、Hofbauer、Le Huitouze、Waldmann）在 Isabelle/HOL 中形式化了 core MI，修正了原证明中的一处错误，并把它并入 CeTA。AProVE 的 TRS 证明有 90% 以上可以认证，SRS 上这一比例低 10 个百分点以上 — [FSCD 2026 LIPIcs 32](https://drops.dagstuhl.de/storage/00lipics/lipics-vol378-fscd2026/LIPIcs.FSCD.2026.32/LIPIcs.FSCD.2026.32.pdf)

**YAH 的编码（论文与代码）**
- YAH 用 order encoding：取值于 {0,…,n+1} 的变量 X 用 n+1 个布尔变量 x_i ⇔ X>i 表示，X≤Y 编成 ⋀(¬x_i∨y_i) — [YAH arXiv 2105.14697 §4.6](https://arxiv.org/abs/2105.14697)
- 代码层面（`prover/natural.py`）：`sum` 和 `product` 对每一对 (i,j) 生成子句，所以单个乘法或加法的子句数是 O(w²)，w = resultwidth−1。i+j>w 或 i·j>w 的组合直接被禁止。也就是说，**所有中间量（规则两侧整串的矩阵元）都被强制 ≤ w**，不只是符号系数。`inputwidth` 另外限制符号系数。矩阵乘法逐个元素展开成内积（d 个乘法加一个 d 元和），公共前缀通过 `parts` 复用。相对终止用 `removeany`：每条严格规则配一个辅助变量 v_r，再加子句 ⋁v_r，表示“至少删掉一条” — 本地代码 `C:/Users/gengy/AppData/Local/Temp/claude/s/648587965014/scratchpad/yah/repo/prover/{encoder,natural,main}.py`
- YAH 的 Table 1 列出 11 个删规则子系统各自最小的证书参数（自然数 D/V/时间；arctic D/V/时间），全部在 30 秒内找到。其中 t⊿→2⊿（=T-02）是 1/2/0.27s；f1→0t（=T-04）是 1/3/0.50s；f2→1f（=T-05）是 1/2/0.38s；f⊿→⊿（=T-01）是 3/4；t1→2f 需要自然数 5 维；◁2→◁ft 需要 4/4/7.51s。搜索范围是“最多 7 维，系数最多 8 个不同值” — [YAH §4.3 Table 1](https://arxiv.org/abs/2105.14697)
- 加速系统 S 的 11 个删规则子系统中有 9 个被证出；“Despite devoting thousands of CPU hours” 也没有找到 S1 和 S2 的证书。完整 𝒯 和 S 都 “beyond our reach” — [YAH §4.4](https://arxiv.org/abs/2105.14697)
- 求解器的工程细节：AProVE、Matchbox、TTT2 都用 MiniSat。MiniSat 的优势来自 **negative branching**（先试 false）。原因是在 order encoding 下小数值意味着大部分变量为 false，而矩阵通常稀疏。YAH 并行跑 8 个 CaDiCaL 实例，1 个用原始公式，7 个用随机打乱子句顺序的公式，以利用重尾分布。Table 2 显示两点：并行在所有能解出的情形下都明显更快；negative branching 对 Farkas 系统 F（arctic 5/8）和 C_Even/8 起决定作用（CaDiCaL 并行加 negative 用 9.22s 和 79.05s，其余配置在 240s 超时） — [YAH §4.6 Table 2](https://arxiv.org/abs/2105.14697)
- YAH 还试过其他技术，认为对这类系统矩阵解释最有效。有一个最难的实例，在他们和 AProVE、Matchbox 作者找到的所有证明中都要用 arctic。还有两种矩阵解释变体没有试过 [CGP10, NM11] — [YAH §2.2](https://arxiv.org/abs/2105.14697)
- Heule 2025 年 Marktoberdorf 讲义的要点：“The full system is too hard … The first step is too hard, but all remaining steps are doable”；直接搜循环 “too hard for SAT”；下一步方向是 “order encoding for multiplication is very effective / Reduce the size of the encoding by reusing calculations / Can local search be effective (we only look for solutions)?”。讲义**没有**提到 cube-and-conquer — [Heule, SAT4Math: Beyond NP & Collatz, 2025-08-09](https://www.cs.cmu.edu/~mheule/MSS/04-collatz.pdf)
- Heule 的 cube-and-conquer（look-ahead 切分加 CDCL 求解各个 cube）用在 Boolean Pythagorean Triples 上：800 核跑约两天，DRAT 证明约 200 TB，压缩证书 68 GB。这类问题是 UNSAT 证明，与“找一个解”不同 — [Heule–Kullmann–Marek 2016](https://arxiv.org/abs/1605.00723v1)

**本地测量：完整 𝒯 的 CNF 规模**（`scripts/cnf_size.py`，用 YAH 编码器生成，不求解；rw = resultwidth，系数取值 0..rw−1）

| 解释 | d | rw=4 变量/子句 | rw=8 变量/子句 | rw=12 变量/子句 |
|---|---|---|---|---|
| natural | 3 | 4,421 / 27,148 | 10,301 / 89,832 | 16,181 / 174,692 |
| natural | 5 | 18,791 / 119,162 | 43,831 / 396,366 | 68,871 / 774,770 |
| natural | 7 | 49,697 / 319,616 | 115,945 / 1,065,356 | 182,193 / 2,087,064 |
| arctic | 5 | 15,386 / 67,458 | 35,886 / 237,558 | 56,386 / 495,658 |
| arctic | 7 | 43,082 / 188,266 | 100,510 / 659,646 | 157,938 / 1,372,498 |

— 本地计算 `research_notes/考拉兹终止性五个证书方向/scripts/cnf_size.py`

### Inferences
- 对 YAH 这类问题，“可扩展”的主要瓶颈是**可满足解的稀有程度**，而不是公式大小：d=7、rw=12 也只有约 200 万条子句，现代 CDCL 完全装得下。所以继续加大 d 或 w，收益主要取决于证书是否存在；它更像一个搜索覆盖问题，而不是求解器吞吐问题。
- unary 编码的子句数随宽度二次增长，binary 随位数（即 log 宽度）二次增长。系数只需要 2 到 12 个值时，unary 的传播强度占优；如果需要 2^16 量级的系数（比如证书要编码 |2^L−3^a| 一类的大数），unary 不可行，必须改用 binary、log encoding 或 SMT。YAH 的 rw 是对**所有中间量**的截断，大系数证书即使存在，也会被这个截断排除。
- Cube-and-conquer 主要用于 UNSAT 证明。用在这里，有价值的方向是**负面结论**，比如证明“完整 𝒯 不存在 d≤4、V≤4 的单步 natural 证书”，并输出 DRAT 认证。找正面证书时，YAH 式的并行 portfolio（打乱子句顺序、切换相位）加上局部搜索更对路，Heule 2025 的讲义也这样提议。
- 对称性破缺：自然数矩阵解释在坐标 2..d 的置换（以及更一般的保持“第 1 坐标严格”的单项变换）下不变，可以加 lex-leader 约束，削掉大约 (d−1)! 倍的对称搜索空间。在 SAT（找解）问题上这只能起常数作用；在 UNSAT（证明不存在）问题上作用很大。本条为推断，未找到针对矩阵解释的文献。
- 增量搜索：YAH 每一轮都重新编码（`main.py` 的 while 循环）。用 pysat 增量接口可以跨轮复用学到的子句，也方便枚举模型（本地实验就是这样做的）。

### Gaps
- EWZ 2008 原文中 binary 编码的位宽和公式规模，没有拿到一手数字。
- matchbox 和 MnM 在 termCOMP 2025 中的具体编码（是否仍用 Ersatz、是否 unary），只有二手信息。
- 没有找到任何人用 cube-and-conquer 处理 Collatz 重写系统的报告。没有找到 2023 年以后关于完整 𝒯 或 S1、S2 新尝试的公开记录。没有找到任何关于矩阵解释对称性破缺的文献。

## Q2：SMT（Z3/cvc5/Yices 非线性整数）能否与 bit-blasting 竞争？

### Takeaway
在终止性证书这类**小有界域上找可满足解**的约束里，直接用非线性 SMT（Z3 NLSAT、CVC3 一类）历史上不如 bit-blasting，也不如“把非线性线性化后交给 SMT(LIA)”。唯一稳定地胜过 AProVE SAT 求解器的是 Barcelogic 的 SMT(LIA) 线性化方法，而且只在较大域（[0,15]、有理数）上胜出。在 YAH 用的那种小域（2 到 8 个值）上，unary SAT 仍然是首选。

### Cited Findings
- Borralleras、Lucas、Oliveras、Rodríguez-Carbonell、Rubio 的论文（JAR 2012）用 SMT-LIB QF_NIA 的 `leipzig` 族做比较，这一族就是矩阵解释终止性约束，共 167 个实例，超时 1200s。Barcelogic（LIA 线性化）解出 162 个 sat，CVC3 只有 51 个 sat 加 34 个 unknown。Z3 在 QF_NIA 上 “unstable behavior”，被排除在表外 — [JAR-nia.pdf §6 Table 2](https://www.cs.upc.edu/~oliveras/JAR-nia.pdf)
- 同一论文在 AProVE 内部做了替换实验（TPDB 7.0 的 TRS，每题 60s），比较 SAT、HySAT、SMT(LIA) 三种后端。域 [0,7] 时，YES 分别为 781、776、787，超时分别为 53、186、33。域 [0,15] 时，YES 分别为 770、774、790，超时分别为 171、385、78。作者指出，界从 1 提到 2 时收益明显，到 4 以上就几乎可以忽略；SAT 后端在大域上会丢失正面答案 — [JAR-nia.pdf Table 6](https://www.cs.upc.edu/~oliveras/JAR-nia.pdf)
- minismt 和 minismtbv（Zankl–Middeldorp 的 bit-vector/SAT 型求解器）在 leipzig 族上各解出 158 个 sat，60s 超时 — [JAR-nia.pdf Tables 4–5](https://www.cs.upc.edu/~oliveras/JAR-nia.pdf)
- MU-TERM 5.05 把 Barcelogic 的求解器作为后端，在 termCOMP 2009 的上下文敏感类中与 AProVE 1.8 并列第一 — [JAR-nia.pdf](https://www.cs.upc.edu/~oliveras/JAR-nia.pdf)
- Exotic semiring 论文直接比较过 SMT（布尔加整数线性算术）和 unary SAT，unary 通常更好 — [EasyChair](https://easychair.org/publications/open/TXn)
- NaTT 以 SMT-LIB 2 求解器（默认 Z3）作为后端，搜索的是整数模板代数上的 WPO 权重。它的定位是 TRS 上的 WPO，不是 SRS 上的高维矩阵 — [NaTT arXiv 1404.6626](https://arxiv.org/pdf/1404.6626)；[NaTT 主页](https://www.trs.cm.is.nagoya-u.ac.jp/NaTT/)

### Inferences
- 对 𝒯 而言，SMT 可能有两个用途。(1) 大系数或有理系数的证书：如果 +1 敏感的证书需要较大的常数（比如 2^k 量级），unary 就不可行，可以试 SMT(LIA) 线性化（Barcelogic 式）或 bit-vector SMT。(2) **验证或否证给定形状**：固定矩阵结构，只把常数向量留作变量，问题变成纯线性的 QF_LIA，可以直接用 LP 或 ILP，见 Q3。
- 直接用 Z3/cvc5 的 QF_NIA 求解 d≥3 的矩阵乘积约束（次数等于规则长度，最高 3 次）没有证据表明可行。本地没有做这项对比，2026 年的数据也没有找到。

### Gaps
- 没有找到 2020 年以后 cvc5、Z3（新版 NLSAT/MCSat）、Yices2 MCSat 在 QF_NIA 矩阵解释族上与 unary SAT 的对比数据。
- MaxSAT/ILP：没有找到用 MaxSAT 搜矩阵解释的文献。LP 方面只找到 Podelski–Rybalchenko（VMCAI 2004）：对无嵌套线性循环，线性秩函数的综合可以归约为 LP 并且是完备的 — [Springer](https://link.springer.com/doi/10.1007/978-3-540-24622-0_20)。这个方法与 SRS 的矩阵解释没有直接对应。

## Q3：如何把证书搜索引向“+1 敏感”的证书？判别约束的作用、冗余性与本地实验

### Takeaway
在 YAH 的相对问题里，一条证书链能迁移到 P′，**当且仅当每一轮都满足 [bd] ≥ [fd]**（矩阵和向量逐分量比较）。所以判别约束就是一条“某一轮 [fd] ≰ [bd]”的析取子句，代价可以忽略。**当 P′ 有循环时**（完整 𝒯′、T-05′），判别会被强制满足，加上这条约束是冗余的。**当 P 和 P′ 都终止时**（T-01、T-04、T-09），约束才起作用，但作用很弱：每一轮只要多出一个“垃圾坐标”，就能满足判别，不需要用到算术。本地实验表明，有意义的“+1 敏感”目标应当在**问题层面**挑选（选 P′ 有循环的子问题），而不是在单个证书层面加约束。

### Cited Findings（本地实验，venv：python-sat Cadical153）
- **迁移的刻画（代码论证）**：在 T-0i 中，bd→gd 是弱规则，严格规则只有三条 c 规则。P 与 P′ 的符号解释相同，所以 c 规则在两边是否严格完全一致。一轮证书在 P′ 上失效，唯一可能是 [bd] ≥ [fd] 不成立 — 本地 `scripts/enum_chains.py` 中的 `transfers`；`yah_compare.py` 中的 `relate`
- **单轮证书枚举**（`scripts/enum_certs.py`；投影到单个符号的系数变量上，用阻塞子句穷举）：
  - T-02（natural d=1, rw=2）：4 个首轮证书，全部迁移（这是平凡情形，因为 T-02′ = T-02）。
  - T-04（natural d=1, rw=3）：96 个首轮证书，**全部迁移**。66 个删 ce→cb，30 个删 cf→caa。判别查询（YAH 约束加 [fd] ≰ [bd]）结果为 **UNSAT**。
  - T-05（natural d=1, rw=2）：4 个首轮证书，**全部不能弱定向 bd→fd**。判别查询为 SAT，示例 [f]=x+1，[g]=x，其余为恒等或零。
  — `scripts/out/enum_certs.json`
- **按证明状态枚举**（`scripts/enum_states.py`：遍历所有可达的“剩余规则集”状态，在每个状态上枚举全部证书；因为任何完整证明都是状态图中的一条路径，“全部 (状态, 证书) 对都迁移”就推出“所有证明都迁移”）：

| 问题 | 参数 | 状态数 | 证书总数 | 迁移到 P′ | P′ 状态 |
|---|---|---|---|---|---|
| T-04 | nat d=1 rw=3 | 5 | 577 | 577 | 终止（同参数 QED，3 轮） |
| T-04 | nat d=1 rw=4 | 5 | 4,268 | 4,268 | 终止 |
| T-05 | nat d=1 rw=3 | 2 | 119 | 53（首轮 66 个中 0 个迁移；第二轮 53 个全迁移） | **有循环**，见证 cgad → cabad（严格步） |
| T-05 | nat d=1 rw=4 | 2 | 664 | 310（首轮 354 个中 0 个迁移） | 有循环 |
| T-09 | nat d=2 rw=2 | 3 | 6,144（有截断） | 5,992 | 终止（同参数 QED，2 轮） |
| T-01 | nat d=3 rw=4 | 1 | 3,000（截断） | 0 | 终止：同参数下 UNSAT（nat 2/3、3/3、arctic 3/4 也都 UNSAT），**nat d=4 rw=4 时 QED** |

  — `scripts/out/enum_states.json`；T-0i′ 的循环搜索和可证性来自 `yah_compare.find_loop` 与 `prove`
- 链级枚举（`scripts/enum_chains.py`）：T-05 在 rw=2 时有 12 条完整证明链，rw=3 时有 3,498 条，**全部在 P′ 上失效**。T-04 在 rw=3 时枚举了 20 万条链（达到上限），**全部迁移** — `scripts/out/enum_chains.log`
- **判别查询随参数的变化**（`scripts/disc_query.py`，只做首轮）：T-04 在 nat d=1 下 rw=4 和 rw=8 都是 UNSAT。T-04 在 nat d=2 rw=3、d=2 rw=4、d=3 rw=4，以及 arctic d=2 rw=4 下都是 **SAT**，每次求解不到 0.1s。T-09 在 nat d=2 下 rw=2 和 rw=4 都是 SAT。以 T-04 nat d=2 rw=3 的解为例：[d]=(2,0)ᵀ，[f]=[[1,0],[0,0]]x+(0,2)ᵀ，[b]=[g]=I·x，于是 [fd]=(2,2)，[bd]=[gd]=(2,0)。判别**完全发生在第 2 坐标**：f 在第 2 坐标上带常数 2，而这个坐标不参与严格下降（严格性只看第 1 坐标） — 本地运行输出
- 工程问题：pysat 的 `Cadical153.interrupt` 会抛出 `NotImplementedError('Limited solve is currently unsupported by CaDiCaL.')`，所以 `yah_compare.py` 的 `solve(timeout)` **实际上没有超时**。这一点从 `yah_out/run.log` 中的多个线程异常可以看出。长任务可能无限挂起 — `research_notes/考拉兹终止性构造证书/scripts/yah_out/run.log`

### Inferences
- **完整 𝒯′ 上为什么冗余**：𝒯′ 有字面循环，比如 ◁f1⊿(7) → ◁01⊿(10) → ◁2⊿(5) → ◁f1⊿，见前一份报告。如果 s →⁺ s 并且途中有一步严格，那么任何弱定向 𝒯′ 全部规则的单调解释都会推出 [s] > [s]，矛盾。所以 𝒯 的任何完整的多轮证明，**必然**在某一轮、在循环用到的某条规则上不能弱定向 𝒯′，而唯一不同的规则就是 bd→fd。也就是说，“某一轮 [fd] ≰ [bd]”被每个完整证明自动满足，作为全局约束是冗余的。更强的局部版本也成立：设 P′ 有一个循环用到规则集 U，那么**任何**一轮，只要严格删掉了 U 中的规则并且弱定向 P′ 的其余规则，就必须违反 [bd] ≥ [fd]。T-05 首轮 66/66 和 354/354 全部失效，就是这个机制的实例：T-05′ 的循环 cgad → cabad 用到了被删的 c 规则。
- 但“冗余”只对**完整证明**成立。如果把判别约束钉在**某一指定轮**（比如第 1 轮），那就是真的限制，可能砍掉所有合法证明，因为判别本来可能只出现在后面某一轮。
- **两者都终止时为什么重要**：对 T-04 这类子问题，YAH 的证书（至少 d=1 时**全部**证书）对 +1 是盲的。它们证明的是一个对 3x+1 和 3x−1 同样成立的弱结论，不可能是通向完整 𝒯 的有效“种子”。判别约束是排除这类证书的最廉价过滤器，代价是一条子句加 2·w·(d²+d) 条二元子句。
- **判别约束的根本弱点**：只要 d≥2，求解器就能把违反 [bd] ≥ [fd] 的部分放进一个与严格下降无关的“垃圾坐标”，T-04 在 d=2 时就是这样。所以“单个证书判别”≠“证书用到了 +1”。还要注意一个必要条件：判别证书必须让 f（数字 1）在 d 的像上某个分量**严格大于** g（数字 2），因为 [gd] ≤ [bd] 而 [fd] ≰ [bd]。这样的证书在数值上是“反单调”的，只能利用字符串结构，不能利用数值大小。
- **更强的引导方式**，按推荐顺序：
  1. **问题层面选靶**：对每个候选子问题先在 P′ 上搜循环（`find_loop`，几秒）。P′ 有循环的子问题（T-05、完整 𝒯、很可能还有 S1/S2 和 mod 8 的 1、5、7 类）上，**每一个**证明都被强制 +1 敏感，不需要任何额外约束。它们才是有意义的中间靶标。
  2. **锚定判别坐标**：要求违反发生在第 1 坐标（严格下降坐标），或者在 [fd] 与 [bd] 的向量部分的第 1 分量，即 v_fd[0] > v_bd[0]。这样可以禁止垃圾坐标判别。更一般地，可以要求违反分量落在第 1 坐标的“支撑闭包”里（即在矩阵乘积中能流向第 1 坐标的那些坐标），这可以写成可达性约束。
  3. **问题层面判别（2 层）**：“ρ 在参数 θ 下可从 P 删去，且在 θ 下**不能**从 P′ 删去”。后半句不依赖 P 的证书，只是一次 UNSAT 调用，可以用 cube-and-conquer 并配 DRAT 认证。T-01 就是例子：P 在 d=3 rw=4 下可证，P′ 要到 d=4 rw=4。但要注意，T-01 和 T-01′ 都是因为“没有除 2 规则，奇数段长度受 ν₂(n±1) 控制”而终止，二者在 n ↦ −n 下 2-adic 对称。所以即使通过问题层面判别，也可能只是对**数字模式**敏感，而不是对 +1 的阿基米德含义敏感，这与前一份报告中“2-adic 方法对 c 盲”的结论一致。
  4. **多负对照**：同时要求在 3x+5、3x+7 等 𝒯_d 上失效。但 YAH 的紧凑编码只允许 d∈{−3,−1,1}（见前一份报告），因此负对照实际上只有 𝒯′ 和 3x−3 两个。
  5. **优化目标**（MaxSAT 或词典序）：在判别证书中最大化违反量 v_fd[0] − v_bd[0]，或最小化用到的维数。这一项未做实验。
- 实验给出的分类：T-02 平凡盲；T-04 在 d=1 时完全盲，d≥2 时只能被垃圾坐标判别；T-09 绝大多数盲（5,992/6,144）；T-01 证书全部判别，但这种判别属于数字模式层面；T-05 被强制判别，因为 P′ 有循环。所以 Table 1 中证书维数最小的三个子问题（T-02、T-04、T-05）里，只有 T-05 的结论真正依赖 +1，这与“删 f2→1f 后 3x−1 的 5-循环仍然存在”一致。

### Gaps
- 只做了 d≤3、rw≤8 的小参数。T-03、T-06–T-08、T-10、T-11 和 mod 8 系统没有做逐一的状态枚举，因为预算有限，而且后台 `yah_compare.py` 正在运行。
- “锚定判别坐标”和“问题层面判别”这两种引导没有实现，它们能否在完整 𝒯 或 S1、S2 上改变可解性，没有证据。
- 有一次枚举输出了 CaDiCaL 消息 “c found falsified original clause”，推测出现在阻塞子句导致 UNSAT 的那一步，无害，但没有核实。

## Q4：2023–2026 年 ML/LLM 引导的终止证书搜索进展如何？

### Takeaway
ML/LLM 方法集中在**程序**（C 循环、ACL2s 函数）的秩函数上，采用“生成—验证—修正”模式，已经接近或超过 SV-COMP 的冠军工具。**没有找到**任何把 LLM 或神经网络用于字符串重写或矩阵解释证书搜索的工作，Collatz 系统上更没有。

### Cited Findings
- Giacobbe、Kroening、Parsert，“Neural Termination Analysis”（arXiv 2102.03824）：用单隐层神经网络作为秩函数，再用 SMT 验证，在一个标准基准集上覆盖 75% 以上 — [arXiv](https://arxiv.org/pdf/2102.03824)
- RAINFALL（Li、Hu、Chen、Li、Song、Wu、Yang，arXiv 2610.35523，2026-10-26，v2 2026-11-24）：LLM 填充秩函数，符号验证器检查，失败信息转成自然语言反馈。在 358 个终止的 C 程序中，用 DeepSeek-V4.1-Flash 验证了 333 个（93.02%），比 SV-COMP 2026 终止类冠军 PROTON 2.1 多 22 个；两者组合达到 96.65%（346/358） — [arXiv 2610.35523](https://arxiv.org/abs/2610.35523)
- “LLMs versus the Halting Problem”（arXiv 2601.18987，2026）：LLM 预测是否终止相当准确，但很难给出有效的证据（自动机图形式的见证）。见证由外部验证器检查 — [arXiv 2601.18987](https://arxiv.org/html/2601.18987)
- Medley 与 Manolios（ITP 2026）：LLM 结合 ACL2s 内置的终止分析，解出的问题比单用 LLM 多 39% — [LIPIcs ITP 2026.22](https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/LIPIcs.ITP.2026.22/LIPIcs.ITP.2026.22.pdf)

### Inferences
- 对 𝒯 来说，LLM 最可能的用处不是直接写出矩阵，而是：(a) 提出**系统变换**，比如新的混合进制系统、加速、tiling、选哪些子问题（Heule 的讲义也把 “Which system facilitates efficient reasoning?” 列为开放问题）；(b) 提出**矩阵形状模板**（稀疏模式、哪些坐标承担 +1），由 SAT 填充系数。这正是 RAINFALL 的“填占位符”范式移植到 SRS 上。两条都未经检验。
- 由于验证是精确的（逐元素比较矩阵），LLM 出错的代价很低，瓶颈仍然是证书是否存在。

### Gaps
- 2023–2026 年间是否有把 GNN/LLM 用于 termCOMP 的 SRS 类或用于选择证明策略的工作，没有检索到。“PROTON 2.1 用微调 LLM” 只来自搜索摘要中的引用，没有核实原文。
