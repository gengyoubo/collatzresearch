# 基于解释（interpretation）的终止性证书：理论、表达力极限与考拉兹

记号：T 为（加速）考拉兹映射；奇偶字 w 长 L、含 a 个奇步，循环方程 (2^L − 3^a)x = c(w)，D := 2^L − 3^a。"DC" = derivational complexity（推导复杂度，以初始串长为自变量的最长推导长度）。

---

## Q1. 各类矩阵解释（natural / arctic / rational / real）能证明什么：推导复杂度上界、层级与可判定性

### Takeaway
单步严格相容的自然数矩阵解释推出 DC ≤ 指数，arctic 解释推出 DC 线性，多项式解释推出 DC ≤ 双指数；"多项式有界"的矩阵解释可被完全刻画并可判定（加权自动机的歧义度）。域层级 ℝ ⊋ ℚ ⊋ ℕ 与维数层级都是严格且无穷的，所以不存在"维数够大即可"的统一上界。

### Cited Findings
- **定理（EWZ08，经 Waldmann 转述）**：若一个重写系统有与所有规则严格相容的矩阵解释，则其 DC 至多是指数的；若矩阵为上三角，则 DC 为多项式（Moser–Schnabl–Waldmann 2008）。— [Waldmann, Polynomially Bounded Matrix Interpretations, RTA 2010 预印本](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf)
- **矩阵解释即加权有限（树）自动机**：DC 上界来自自动机所算权函数的增长；对项重写，只需考虑加权*字*自动机（Thm 3.3：若字自动机增长 ≤ g 次多项式，则解释增长 ≤ g+1 次多项式）。— [Waldmann RTA 2010](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf)
- **定理 5.2（增长的完全刻画）**：对修剪过的 ℕ-加权自动机：(1) 若某条回归边（在强连通分量 SCC 内）权 >1，则增长是指数的；(2) 若所有回归边权都为 1，但某个 SCC 是有歧义的自动机，则增长是指数的；(3) 若所有回归边权为 1 且每个 SCC 无歧义，则增长被多项式界住。多项式次数由 Weber 的 IDA_d 条件（SCC 链的高度）控制。该判据可编码成有限域约束，进而编码成与维数呈多项式规模的 SAT 约束。— [Waldmann RTA 2010](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf)
- **严格包含（Thm 6.1）**：S = {Raa→aaR, RX→LX, aaL→Laa, XL→XRa} 有相容的多项式有界矩阵解释，但没有相容的三角解释。— [Waldmann RTA 2010](https://www.imn.htwk-leipzig.de/~waldmann/pub/rta10/poly.pdf)
- **Hofbauer–Lautemann 1989**：若终止性可由多项式解释证明，则 derivation height 被双指数函数界住（且该界是紧的）；相对地，KBO 能证明 DC 不可原始递归的系统终止。— [Hofbauer–Lautemann, RTA 1989](https://link.springer.com/chapter/10.1007/3-540-51081-8_107)
- **arctic（max-plus）**：Koprowski–Waldmann 把 arctic 半环（ℕ∪{−∞}，max，+）上的加权树自动机用作终止证书（"path-separated" 类），并推广到 "below zero"，即系数取 ℤ∪{−∞}，用来处理需要前驱语义的符号；正确性已在 Coq/CoLoR 中验证。— [Koprowski–Waldmann, Acta Cybernetica 19(2) 2009](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- **单步 arctic 证明推出线性 DC**，单步 natural 矩阵证明推出至多指数的 DC（Yolcu–Aaronson–Heule 引用 [KW09]、[EWZ08]）。— [Yolcu–Aaronson–Heule, An Automated Approach to the Collatz Conjecture, JAR 2023 / arXiv:2105.14697](https://arxiv.org/abs/2105.14697)
- **域与维数层级（Neurauter–Middeldorp, LPAR 2012）**：实数矩阵解释严格强于有理数的，有理数的又严格强于自然数的；按维数的层级是无穷的，每一层严格包含前一层。（只核对了摘要和索引信息。）— [Neurauter–Middeldorp, On the Domain and Dimension Hierarchy of Matrix Interpretations](https://unpaywall.org/10.1007%2F978-3-642-28717-6_25)
- **仿射可化为线性（EWZ08 Thm 6）**：d 维仿射解释 Mx+v 可提升为 (d+1) 维纯线性解释 [[M,v],[0,1]]；严格下降表现为右上角元素的严格下降。— [Yolcu et al. Thm 3.7](https://arxiv.org/abs/2105.14697)
- **相对终止与规则删除**：SN(R/S) 可以用扩展单调代数刻画（EWZ08 Thm 2）。若对 R 的某个子集 T 有 SN(T/R)，就可以删掉 T 再继续证明（Zantema 2005, Thm 1）。在相对 *top* 终止（依赖对方法）中，弱单调代数就够用。— [Yolcu et al. §2](https://arxiv.org/abs/2105.14697)

### Inferences
- 只看单步证书，DC 上界给出一个硬筛子：**任何单步 arctic 证书都会推出"n 位数的总停止时间（加上辅助改写步数）为 O(n)"，即 σ∞(x) = O(log x)。** 这本身是一个公开的强定量猜想，所以 arctic 单步证书比证明考拉兹本身还难。单步 natural 矩阵证书则推出"n 位数的总停止时间 ≤ 2^{O(n)} = x^{O(1)}"，这同样是未被证明的定量结论。（推论，非文献定理。）
- 混合二–三进制系统 T 中还有改写"值不变"的辅助规则，用来推动三进制数字（相当于进制转换）。这类改写在一般串上很可能需要超线性步数，所以单步 arctic 证明 SN(T) 大概率在原理上就不可能。实际可行的路线只能是多步规则删除（相对终止）。多步组合后能达到什么 DC，我没有找到刻画（见 Gaps）。
- 域与维数层级严格无穷，说明不存在"维数 d 足够大就完全"的定理。另外，矩阵解释的存在性对固定 d 可判定（实数情形归约到实闭域的判定），对所有 d 只是半可判定（逐个枚举 d）。

### Gaps
- 没找到"能被（多步、相对终止组合的）矩阵解释证明终止的 SRS 类"的精确刻画；已知的只有单步的 DC 上界方向，没有反方向的完全性定理。
- 未能取得 EWZ08 原文核对指数界的精确常数形式；该结论依据的是 Waldmann 2010 与 Yolcu 等人的转述。
- 没找到 Neurauter–Middeldorp 2012 的全文，具体分离例子未核对。

---

## Q2. 已知的"不可证"定理：矩阵解释对考拉兹型重写系统的具体障碍

### Takeaway
已有一个精确定理：对 Zantema 的一进制考拉兹系统 Z，任意维数的 ℕ 矩阵解释都删不掉任何一条规则，配合依赖对也不行。证明的核心是 Berstel–Soittola 定理：ℕ-有理序列在每个剩余类上最终单调。这与"Φ(x)=H(x mod 2^k, log x) 被迫 ΔΦ→0"在结构上是同一个障碍。换成混合二–三进制表示后该论证失效，因为找不到单一的转移矩阵 M^n，但完整系统仍未解决。

### Cited Findings
- **Zantema 的一进制系统 Z**：Z 终止 ⇔ 考拉兹猜想成立（[Zan05, Thm 16]）。系统 W = {h11→1h, 1h⋄→1t⋄, 1t→t111, ⋄t→⋄h} 模拟的是部分映射 W(n)=3n/2（n 偶），n 奇时 ⊥，显然收敛，但"其终止性尚无自动证明"（Waldmann 提供，原出 TPDB z079）。— [Yolcu et al. Ex. 3.3](https://arxiv.org/abs/2105.14697)
- **Thm 3.5（Berstel / Soittola 推论）**：ℕ-有理序列 x_n = vᵀMⁿw 存在 m、p，使每个子序列 {x_{m+kp+j}}_k 的第 n 项等于 (1+o(1))P(n)αⁿ（P 为非零多项式，α>0），因而最终单调非减。**Cor 3.6**：不存在对所有 n 满足 x_{8n+1} > x_{9n+2} 的 ℕ-有理序列。— [Yolcu et al. §3.1.1](https://arxiv.org/abs/2105.14697)
- **Thm 3.8**：在 Σ={1,⋄,h,s,t} 上，不存在任意维数 d 的自然数矩阵解释，使 Z 中至少一条规则严格下降、其余规则弱下降（扩展单调代数）。证明思路：f(k) := e₁ᵀ[⋄h1ᵏ⋄]⁺e_d = vᵀD₁ᵏw 是 ℕ-有理序列。又因三步考拉兹有 8n+1 ↦ 12n+2 ↦ 6n+1 ↦ 9n+2，且该推导要用到 Z 的每一条规则，所以对所有 n 有 f(8n+1) > f(9n+2)，与 Cor 3.6 矛盾。**Thm 3.10** 把同一结论推广到依赖对变换之后（弱单调代数，规则集 I={⋄#s→⋄#h, ⋄#t→⋄#h}）；反向系统 Z^rev 有类似结论；同样的论证也说明 ℕ 矩阵解释证明不了 W 的终止。— [Yolcu et al. Thms 3.8, 3.10](https://arxiv.org/abs/2105.14697)
- **作者明确指出论证失效的原因**：上述证明依赖一进制表示，能把第 n 个元素写成 vᵀMⁿw；混合二–三进制甚至纯二进制表示中提取不出这样的单一矩阵。— [Yolcu et al. §3.1.1 末](https://arxiv.org/abs/2105.14697)
- **混合基系统 T**：T 终止 ⇔ 考拉兹收敛（Thm 3.17）。W 的混合基版本 W′ 不到 1 秒就找到了矩阵解释证明（Thm 4.1）。Farkas 变体 F 有 arctic 证明（Thm 4.2），AProVE、Matchbox 的默认配置证不出来，作者调整策略后才找到。T 去掉任意一条规则后得到的 11 个子系统全部被自动证出终止。因此对 T 的任何一条规则 ℓ→r，只要证出 SN({ℓ→r}/T) 就等价于证明考拉兹猜想。— [Yolcu et al. §4.1–4.3](https://arxiv.org/abs/2105.14697)
- **Syracuse 型加速系统 S**：11 个去一规则子系统中有 9 个已证；S₁ = S∖{ff•→0•} 与 S₂ = S∖{tf•→•} 花了数千 CPU 小时仍未证出。Prop 4.5：SN(S₁) ⇔ 所有不收敛的 S-轨道都含某个 n≡1 (mod 8)；SN(S₂) ⇔ 都含某个 n≡5 (mod 8)。— [Yolcu et al. §4.4](https://arxiv.org/abs/2105.14697)
- **Prop 4.7 的证明方式**（不收敛的 C-轨道必含 n≡6 (mod 8)）：列出 mod 8 转移图中避开 6 的 8 个简单环，每个环的复合映射都是压缩的，例如 (3n+8)/8、n/2、(3n+1)/4、(3n+2)/8 等，故轨道收敛。— [Yolcu et al. §4.5](https://arxiv.org/abs/2105.14697)
- 作者的结论：可能根本不存在能证明 T 终止的矩阵解释（对 Z 已证明 ℕ 矩阵解释不存在），并称"这本身会是一个有趣的结果"。— [Yolcu et al. §6](https://arxiv.org/abs/2105.14697)

### Inferences
- **Thm 3.8 是"ΔΦ→0 障碍"的离散严格版。** 一进制下，ℕ 矩阵解释给出的势函数 Φ(n) = vᵀMⁿw 在模 p 的每个剩余类上都 ~ P(n)αⁿ，即 Φ(x) = G_r(x)，r = x mod p，且 G_r 正则增长。这正是用户的 H(x mod 2^k, log x) 型（k 固定），只是 G_r 取了指数多项式这一具体形式。任何满足 Φ(T³x) < Φ(x) 的势，都会在某条乘子 >1 的同余类子轨道上（8n+1 → 9n+2，乘子 9/8）与最终单调性冲突。这是定理，不是启发式。
- 混合基表示能逃脱该障碍，原因是解释读入全部 ~log x 位数字。它在结构上属于"k 随 x 增长（k ≈ log₂ x）"的 H(x mod 2^k, ·)，而不是固定 k。所以它不受固定 k 的一致连续障碍约束，这是这一框架在原理上值得追求的唯一理由。
- Prop 4.7 一类已被证出的弱化，都属于"有限剩余图上所有允许的环都压缩（D>0）"的情形，其中常数 c 只以阈值 x > c/D（即该环复合映射的不动点）的形式出现。这对应用户二分法中"对 c 盲"的一侧：只要所有环压缩，c 就只影响有限的阈值下检查。完整问题（以及 S₁、S₂）困难，正是因为可用的环不再全部压缩（参见 Q5）。

### Gaps
- 没有已知定理断言混合基 T 不存在 natural 或 arctic 矩阵解释（无论单步还是多步）；这是公开问题。
- 没找到 rational/real 矩阵解释（Gebhardt、Lucas 等）应用到考拉兹系统的文献。

---

## Q3. 线性/仿射循环终止性的可判定性、广义考拉兹的不可判定性，对"统一证书类"的含义

### Takeaway
单路径仿射整数循环的（对所有初值的）终止性可判定（Tiwari 2004 实数、Braverman 有理与齐次整数、Hosseini–Ouaknine–Worrell 2019 一般整数），但对固定初值的终止仍是公开问题。一旦加入模同余分支（广义考拉兹 / FRACTRAN），收敛性就是 Π⁰₂-完全的（Kurtz–Simon 2007）。因此任何可机械检验的证书类都无法对广义考拉兹完全；考拉兹只能靠针对性的证书。

### Cited Findings
- **Tiwari 2004**：单路径线性循环在实数上的终止性可判定；他猜想整数情形也可判定。— [Tiwari, CAV 2004](https://link.springer.com/content/pdf/10.1007/978-3-540-27813-9_6.pdf)
- **Braverman 2006**：确定性线性循环的终止性在整数上（齐次情形）和有理数上（一般情形）都可判定；整数的非齐次情形当时仍公开。— [Braverman, Termination of integer linear programs, CAV 2006](https://mbraverm.princeton.edu/files/terminationCAV.pdf)
- **Ouaknine–Sousa Pinto–Worrell 2015**：可对角化的更新矩阵在整数上可判定。**Hosseini–Ouaknine–Worrell ICALP 2019**：任意更新矩阵的单路径仿射整数循环终止性可判定，证实了 Tiwari 的猜想。论文指出，对单个固定初值的终止性仍是数论中的长期公开问题，判定过程刻意绕开了这一点。— [HOW, ICALP 2019](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2019.118); [OSW 2015, arXiv:1407.1891](https://arxiv.org/pdf/1407.1891)
- **Kurtz–Simon 2007**（TAMC，LNCS 4484, pp. 542–553）："给定广义考拉兹函数，是否所有输入都到达 1"是 Π⁰₂-完全的；该文为会议摘要，未给出详细证明（Lagarias 书目注释）。Kurtz 更早的 Usenet 帖子指出，它与图灵机的完全性（totality）问题等价，并说这对原始 3n+1 问题有多难"几乎没给出信息"。— [researchr: Kurtz–Simon 2007](https://researchr.org/publication/KurtzS07); [Lagarias, 3x+1 Annotated Bibliography II, arXiv:math/0608208](https://arxiv.org/pdf/math/0608208); [Kurtz Usenet 帖](https://utzoo.superglobalmegacorp.com/usenet/b181/comp/theory/1085.txt); [bbchallenge wiki](https://wiki.bbchallenge.org/wiki/Generalized_Collatz_Problem)
- 广义考拉兹函数可直接翻译成混合基重写系统的"动态规则"（如 F 有 5 个分支就对应 5 条规则）。— [Yolcu et al. §4.2](https://arxiv.org/abs/2105.14697)

### Inferences
- **一般性定理（标准递归论论证，非文献原文）**：设证书类 𝒞 满足"给定映射与候选证书，可判定证书是否有效"（矩阵解释在固定维数下由实闭域判定或整数约束检验，满足这一点），则"拥有 𝒞-证书的广义考拉兹映射"构成 Σ⁰₁ 集。而收敛映射是 Π⁰₂-完全的，所以 𝒞 必然漏掉无穷多个收敛映射。也就是说，对所有广义考拉兹映射统一完全的证书类不存在。这一点不排除 3x+1 本身有证书，只说明证书必须利用 3x+1 的特殊算术。
- 可判定的线性循环理论之所以成立，靠的是对单个仿射映射的特征值、不动点作结构分析。若把考拉兹的每个奇偶字 w 视作一个单路径仿射循环 x ↦ (3^a x + c)/2^L，其唯一不动点是 c/D，而"整数循环存在"恰好是"c/D 是正整数"，即 D | c 且 D > 0。因此**逐字的线性循环分析在原理上就塌缩到 D | c**，这与用户已有的二分法一致。
- HOW 2019 明确绕开"固定初值"问题。考拉兹正好是"每个固定初值都终止"，再加上多路径和模同余守卫，处在已知可判定性前沿之外。

### Gaps
- 未取得 Kurtz–Simon 全文，Π⁰₂-完全性所用的确切函数类（模数是否有界、是否要求部分映射）未核对。
- 未检索 Conway 1972 原文；FRACTRAN 的不可判定性只经二手来源确认。

---

## Q4. "非良基"/放宽型解释：ℤ 或 ℝ 值解释、arctic below zero、相对终止、2-adic 共轭

### Takeaway
现有终止理论中的"非良基域"技巧，本质上都是在非良基载体（ℤ∪{−∞}、ℝ、ℚ）上另外施加一个保证良基的条件（arctic below zero 的"绝对正"条件、实数解释的 δ-下降）。真正关键的考拉兹事实是：T 在 ℤ₂ 上拓扑共轭于移位映射（Bernstein–Lagarias），且对奇数 k，3x+k 与 3x+1 共轭。所以任何只依赖 2-adic 连续或拓扑结构的势都无法区分 3x+1、3x+k 与移位，必然无用。

### Cited Findings
- arctic "below zero"（系数取 ℤ∪{−∞}）用来处理需要前驱语义的符号，即允许负权，同时需要额外条件来保证良基。— [Koprowski–Waldmann 2009](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)；Yolcu 等人对 arctic 整数的说明见 [§2.3.2](https://arxiv.org/abs/2105.14697)
- arctic 整数（与 arctic 自然数不同）以及仿射复合在 arctic 向量上仍为仿射，因此可以逐规则比较矩阵和向量，得到相容性的充分条件。— [Yolcu et al. §2.3.2](https://arxiv.org/abs/2105.14697)
- 相对终止 SN(R/S)：即使 S 本身不终止，R 也可以相对于 S 终止（S 的步骤可无限，但 R 的步骤只能有限次）。逐步删规则就是在解一串相对终止问题。— [Yolcu et al. Def 2.4, Thm 2.6](https://arxiv.org/abs/2105.14697)
- **Bernstein–Lagarias 1996**：3x+1 映射 T 在 2-adic 整数上的扩张拓扑共轭于 2-adic 移位 S；在 Φ(0)=0 下共轭映射唯一；Φ 是 solenoidal 双射（对每个 n 诱导 ℤ/2ⁿℤ 上的置换）。Periodicity Conjecture：Φ 把 ℤ₂ 中的有理数映到有理数。乘以奇数 k 给出 3x+1 与 3x+k 映射之间的共轭。该方法可推广到 ab 为奇数的 ax+b 映射，5x+1 同样共轭于移位。— [Bernstein–Lagarias, The 3x+1 conjugacy map](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf); [Yazinski, arXiv:1102.5547](https://arxiv.org/pdf/1102.5547)

### Inferences
- **（简单命题，可严格证明）** 若 Φ: ℤ₂ → ℝ 连续，且在某个不含任何 2-adic 周期点的集合外满足 Φ(Tx) < Φ(x)，矛盾。原因：T 共轭于移位，移位的周期点（即 ℤ₂ ∩ ℚ 中奇偶序列循环的点，例如对每个字 w 的 c(w)/D(w)）在 ℤ₂ 中稠密，严格下降在周期轨道上不可能。所以**有效证书必须在 2-adic 拓扑下不连续，即必须用阿基米德量（大小、符号）**。这是"H(x mod 2^k, log x) 中 H 对 log x 一致连续 ⇒ ΔΦ→0"的拓扑版：对 2-adic 部分一致连续同样不够。
- **整数性与有理点**：对奇数 k，T_k(kx) = k·T₁(x)，所以 3x+k 的整数循环一一对应 3x+1 的分母整除 k 的有理循环。因此 3x+1 的证书必须同时利用：(i) x > 0（排除 −1、−5、−17 循环）；(ii) x ∈ ℤ，而非分母为奇数的有理数（排除 3x+5、3x−1 等的循环，它们在 3x+1 下表现为有理循环）。在 2-adic 语言中，有理数恰为最终周期的二进制展开，正整数恰为有限展开（左侧全 0），负整数为左侧全 1。
- **字符串重写框架天然编码了这两点**：项是*有限*串，带首位标记 ◁（首位数字为 1），所以只能表示正整数。负整数和非整有理数是无限串，根本不是项。由此推出：Zantema / Yolcu 式 SRS 不是"对 c 和符号盲"的框架，因为 3x+5 的系统规则不同（插入的常数位不同），负循环也无法表示。在原理上它通过了用户的筛选测试。但这种敏感性完全集中在"有限性 + 首末标记规则"上：若某个证书在去掉首位标记规则后仍然成立，它就推出了对"左无限串"也终止，因而与 2-adic 周期点矛盾。所以**任何有效证书都必须本质性地用到边界（首位标记）规则**，这可以作为检验候选证书的必要条件。
- "平均下降"或"沿字下降"的秩函数（每步期望 log 下降 log(3/4)/2 等）属于启发式和测度论结论，不是终止证书：它允许测度零的例外集，而 2-adic 周期点和发散点正好落在这样的集合里。若要把它变成证书，需要附加"例外集与正整数不交"的论证，而这又回到了 (i)(ii) 两条阿基米德、整数性信息。

### Gaps
- 没找到把"ℤ 上良基、ℤ₂ 上不良基"显式用作终止证书框架核心的文献；现有工作要么用 2-adic 共轭（结构性结论），要么用重写（证书），两者之间没有显式的连接。
- 未检索 Lagarias 书目中其他与重写、自动机相关的条目（例如 Scollo 2005 的混合基系统，Yolcu 等人提到它"本质上已有"该系统）。

---

## Q5. 哪些解释类对 3x+1 vs 3x+5 / 3x−1 / 负循环天然不变（因而无用），哪些可能区分它们

### Takeaway
天然不变、必然失败的有：固定 k 的模 2^k 剩余类势、2-adic 连续势、一进制 ℕ 矩阵解释（已证不存在）、逐字线性循环分析（塌缩到 D | c）。原理上可能区分的有：读取全部数位的混合基 SRS 上的矩阵 / arctic 解释（k ≈ log x），且其敏感性必须来自边界规则。但任何此类证书一旦存在，就推出"不存在非平凡正整数循环"的全局数论定理，即对所有压缩字 w 都有 c(w)/D(w) 不是正整数。它不需要计算 D | c，但必须蕴含其否定。

### Cited Findings
- 一进制 Z：任意维 ℕ 矩阵解释都删不掉任何规则（Thm 3.8/3.10），对 3x+1、3x+5 同样失败，因为乘子 >1 的同余子轨道论证对 3x+d 同样成立。— [Yolcu et al.](https://arxiv.org/abs/2105.14697)（推广到 3x+d 属推论）
- 有限剩余图的压缩环论证（Prop 4.7）中，常数只通过形如 (3n+8)/8 的复合映射出现。— [Yolcu et al. §4.5](https://arxiv.org/abs/2105.14697)
- 3x+1 与 3x+k（k 奇）在 ℤ₂ 上共轭；T 在 ℤ₂ 上共轭于移位。— [Bernstein–Lagarias](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)

### Inferences
- **分类表（推论，非文献定理）**：

| 证书类 | 对 c 不变？ | 对符号不变？ | 结论 |
|---|---|---|---|
| Φ = H(x mod 2^k, log x)，k 固定，H 对 log x 一致连续 | 是（2-adic 部分只看有限位） | 是 | 已证 ΔΦ→0，无用 |
| 2-adic 连续势 | 是（Bernstein–Lagarias 共轭） | 是 | 与稠密周期点矛盾，无用 |
| 一进制 ℕ 矩阵解释 | — | — | Thm 3.8：不存在 |
| 逐字仿射/线性循环分析（不动点 c/D） | 否 | 否 | 塌缩到 D \| c |
| 有限剩余图 + 全压缩环 | 只经阈值 c/D 依赖 c | 依赖 | 只证弱化，阈值下需有限检查 |
| 混合基 SRS 上的 natural/arctic/实矩阵解释（读全部 ~log x 位，含首位标记规则） | 否（规则依赖 d） | 否（负数不可表示） | 原理上可区分；存在性公开 |

- **"阈值 = 不动点"现象**：对压缩字 w（D>0），复合映射 x ↦ (3^a x + c)/2^L 在 x > c/D 时严格下降，阈值恰为不动点。有限剩余图论证之所以成功，是因为只有有限个环，阈值有界，阈值以下可以有限检查（3x+5 的循环就落在这里，因此有限检查对 3x+5 失败、对 3x+1 成功，c 敏感性被推到有限计算中）。完整考拉兹有无穷多个字，c/D 无界：当 2^L ≈ 3^a 时 D 很小。这就是 D | c 必然出现的地方。所以要避免塌缩到 D | c，证书必须**在无穷多字上一致地处理阈值区 x ≤ c(w)/D(w)**，而不是逐字判断 c/D 是否为整数。这与记忆中"x ≥ X₀ 或 v_p(C) < v_p(D)"的缩放障碍一致。
- 混合基矩阵解释如果存在，是一个有限对象，有限次多项式不等式检验即可验证。它将给出"无非平凡正循环"的有限可检验证明。目前已知的无循环结果（如 Hercher 的 m ≤ 91）依赖 Baker 型线性形式下界与大量计算。因此可以合理推测：这类证书若存在，必须隐式编码某种关于 |2^L − 3^a| 的下界信息，否则无法对 2^L ≈ 3^a 的字一致地严格下降（启发式，未证）。
- 实践上，Yolcu 等人的 11 个去一规则子系统全部可证，S₁、S₂ 不可证，表明障碍集中在"单条规则相对于整个系统"的相对终止 SN({ℓ→r}/T)。这是测试"非 D | c"型新证书思路的最小非平凡靶标，而 S₁、S₂（mod 8 的剩余类陈述）是更小的中间靶标。

### Gaps
- 没有文献给出"混合基 SRS 的矩阵解释必须编码 |2^L − 3^a| 下界"的定理；这是本笔记的启发式推测。
- 没有找到对 3x+5、3x−1 的混合基系统做矩阵解释实验的报告（它们因有循环而不终止，可作为负对照：任何声称的通用证书生成器必须在这两个系统上失败）。
