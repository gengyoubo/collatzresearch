# Arctic（max-plus）与 tropical（min-plus）矩阵解释：能否处理考拉兹系统 𝒯 的分段结构

记号：𝒯 是 YAH 混合二–三进制系统（a,b 为二进制数字 0,1；e,f,g 为三进制数字 0,1,2；c 为左端，即隐含的首位 1；d 为右端）：
ad→d, bd→gd, ae→ea, af→eb, ag→fa, be→fb, bf→ga, bg→gb, ce→cb, cf→caa, cg→cab。
𝒯′（3x−1）把 bd→gd 换成 bd→fd。
"DC" 指推导复杂度（以初始串长 n 为自变量的最长推导长度）。"移位规则"指 6 条 (二进制,三进制)→(三进制,二进制) 规则。
标 **[自推]** 的是本笔记自己的推导或计算，不是文献结论。
脚本：`C:/Users/gengy/Desktop/考拉兹猜想/CollatzLean/research_notes/考拉兹终止性五个证书方向/scripts/arctic_replay.py`（解析 YAH 日志中的 arctic 证书，并在 𝒯′ 上重放）和 `arctic_fullT_probe.py`（检查这些证书在完整 𝒯 / 𝒯′ 上哪些规则不再弱下降）。两者都不做 SAT 求解，不干扰正在运行的 yah_compare.py。

---

## Q1. arctic / tropical 解释能证明什么推导复杂度？"arctic 只给线性 DC，而 𝒯 需要指数"是否成立？

### Takeaway
"线性 DC"只对**单步直接证明**成立。对相对终止，它的含义是：被删掉的规则在任何推导中只用 O(n) 次。规则删除链可以证明 DC 为指数的系统终止（Hofbauer 的例子），所以"arctic 只能证明线性 DC"不能用来排除多步证明。原命题的另一半"𝒯 需要指数 DC"没有文献依据。我能严格证明的只是 DC(𝒯) ≥ n²/4 量级（二次）。在"总停止时间 = O(log x)"之类的未证猜想下，DC(𝒯) = Θ(n²)。尽管如此，二次下界已经足以**无条件**排除"单个 arctic/tropical 解释一次性定向整个 𝒯"，也排除"相对 𝒯 一步删掉 ae→ea、bg→gb 或全部移位规则"。

### Cited Findings
- **arctic 半环与序**：载体 A_N = {−∞}∪ℕ，⊕ = max，⊗ = +。"below zero"版本的载体为 A_Z = {−∞}∪ℤ。严格关系定义为 a ≫ b ⇔ a > b 或 a = b = −∞，因为 max 只是"半严格"的。Lemma 6.5 给出逐元素的充分条件：M_ℓ ≫ M_r 且 v_ℓ ≫ v_r 推出 [ℓ](x) ≫ [r](x)。— [Koprowski–Waldmann, Max/Plus Tree Automata for Termination of Term Rewriting, Acta Cybernetica 19(2), 2009, §4–6](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- **arctic 的增长只能是线性的**：KW09 Remark 9.24 明确说，迭代 x↦2x 会给出指数增长的值，而任意维数的 arctic 矩阵只能给出线性增长，这正是 arctic 无法模拟斜率 >1 的准周期解释的原因。— [KW09 Remark 9.24](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- **多元函数无严格单调的 arctic 线性函数**：KW09 §7 指出，超过一元的 arctic 线性函数不可能严格单调，所以项重写只能走 top 终止 / 依赖对路线。串重写全是一元符号，可以做完全终止，条件是左上角元素有限（Thm 6.7）。— [KW09 §6–7](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- **AMI 的复杂度对**：Zankl–Korp Thm 4.3：只含一元符号和常量的签名（即串重写）上，任意维数 d 的 arctic 矩阵解释给出复杂度对 (≻_A, ≽_A)，且 cp(n, ≻_A) = O(n)，来源为 Koprowski–Waldmann RTA 2008 Lemma 17。Cor 3.3：若 R/S 与该复杂度对相容，则相对复杂度 dc(R/S) 是线性的。— [Zankl–Korp, Modular Complexity Analysis for Term Rewriting, LMCS 10(1:19) 2014, §3, §4.3](https://arxiv.org/abs/1402.0746)
- 同文 §1：match-bound 与 arctic 矩阵解释推出线性上界；三角矩阵解释推出多项式上界，次数等于维数（Moser–Schnabl–Waldmann 2008）。— [Zankl–Korp §1](https://arxiv.org/abs/1402.0746); [Moser–Schnabl–Waldmann, FSTTCS 2008](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2008.1762)
- **规则删除链会丢失复杂度信息（Hofbauer 的例子）**：R₁ = {c(L(x))→R(x)}，R₂ = {R(a(x))→b(b(R(x))), R(x)→L(x), b(L(x))→L(a(x))}。dc(R₁/R₂) 线性，dc(R₂) 线性（match-bound），但 R₁∪R₂ 有 cⁿ(L(a(x))) →* L(a^{2ⁿ}(x)) 这样的指数长推导。因此"每一步复杂度低"推不出"总复杂度低"。Zankl–Korp 还证明 AMI、TMI、match-bound 都不能直接实现他们的"复杂度间隙原理"（Examples 4.10）。— [Zankl–Korp Ex. 4.5, Thm 4.6, Ex. 4.10](https://arxiv.org/abs/1402.0746)
- **模块化的正确组合方式**：dh(t, (R₁∪R₂)/S) ≤ dh(t, R₁/(R₂∪S)) + dh(t, R₂/(R₁∪S))（Lemma 3.4，Thm 3.6 给出 Θ 等价）。要求的是每一块都**相对其余全部规则**有界，而不是像规则删除链那样相对剩余规则有界。— [Zankl–Korp Lemma 3.4, Thm 3.6](https://arxiv.org/abs/1402.0746)
- **多项式有界的非三角矩阵解释**：Neurauter–Zankl–Middeldorp（LPAR-17, 2010, LNCS 6397, pp. 550–564）用线性代数把多项式 DC 判据推广到非三角但多项式有界的矩阵。我只核对了摘要。Waldmann RTA 2010 给出了完整刻画（见 interpretation_limits.md 的 Q1）。— [NZM10 (DOI)](https://www.doi.org/10.1007/978-3-642-16242-8_39); [dblp](https://dblp.org/rec/conf/lpar/NeurauterZM10)
- **YAH 的表述**：单步自然数矩阵证明推出 DC 至多指数 [EWZ08]，单步 arctic 证明推出线性 DC [KW09]。所以 YAH 倾向于选 DC 更小的模拟系统（这也是加速到 𝒯、𝒮 的动机之一）。— [Yolcu–Aaronson–Heule, arXiv:2105.14697, §4 及脚注 10](https://arxiv.org/abs/2105.14697)

### Inferences
- **[自推] DC(𝒯) 的无条件二次下界。** 设 Φ(w) 为 w 中"二进制数字位于三进制数字左侧"的有序对个数（逆序数）。
  - 每条移位规则恰好交换一对相邻的 (二进制,三进制)，所以 Φ 恰好减 1。
  - c 规则删掉的三进制数字左边没有二进制数字，新产生的二进制数字都在所有剩余三进制数字左边，所以 Φ 不减。
  - bd→gd 把末位二进制换成末位三进制，Φ 增加。ad→d 删掉的末位二进制右边没有三进制数字，Φ 不变。
  - 只要 Φ > 0，就存在相邻的 (二进制,三进制) 对，即存在移位 redex。
  
  因此从 c bⁿ gⁿ d（长 2n+2，Φ = n²）出发，任何终止的推导至少含 n² 步移位，DC_𝒯(2n+2) ≥ n²。这对 𝒯′ 同样成立。
- **[自推] 单条移位规则的超线性次数。** 从 c aⁿ eⁿ d 出发，依次把每个 e 向左推过整个 aⁿ 块，只用 ae→ea（e 与 a 都不变），得到一条含 n² 步 ae→ea、没有任何其他规则的推导。同理 c bⁿ gⁿ d 只用 bg→gb。因为 arctic（以及任何线性增长的解释）的相对删除步要求被删规则的次数为 O(n)：
  - **不存在**相对 𝒯（或 𝒯 的任何包含该规则的子系统）一步删掉 ae→ea、bg→gb 或全部移位规则的 arctic/tropical 解释；
  - 更不存在一次严格定向整个 𝒯 的单个 arctic 解释。
  
  这与 YAH 日志一致：所有 arctic 轮次删掉的都是 c 规则（T-0x）或 d 端规则（C-6mod8），从来不是移位规则（见 Q3）。
- **[自推，条件结论] "𝒯 需要指数 DC"不成立（至少无依据）。** 𝒯 中每个串的数值在移位和 c 规则下不变，动态规则按 T 推进，所以推导中出现的数值是轨道的子序列。若总停止时间 σ∞(x) = O(log x) 且轨道最大值 ≤ x^{O(1)}（两者都是公开猜想，未证），则推导中串长保持 O(n)，c 规则与 bd→gd 共 O(n) 次，每次让 Φ 至多增加 O(n)，于是 DC(𝒯) = O(n²)，结合上面的下界得 Θ(n²)。可见 𝒯 的困难不在 DC 量级，而在于证明必须隐含一个**定量**的考拉兹结论。"需要指数"可能混淆了"自然数矩阵单步证明推出 DC ≤ 指数"这一上界。
- **[自推] arctic 一步删规则的定量后果。** YAH 证明了：对 𝒯 的任意一条规则 ℓ→r，SN({ℓ→r}/𝒯) ⇔ 考拉兹猜想（见 interpretation_limits.md Q2）。若第一步就用 arctic 相对**完整 𝒯** 删掉某条 c 规则或 ad→d，则可同时得到考拉兹猜想和"该规则在 n 位输入的任何推导中只用 O(n) 次"。对 ad→d 而言，这就是"偶数步数 = O(log x)"，进而得到 σ∞(x) = O(log x)，这是比考拉兹更强、目前未证的定量命题。若换成自然数矩阵，得到的是 x^{O(1)} 量级的界，同样未证。所以 arctic 的线性界不是 arctic 在原理上不可能的证据，而是说明 arctic 证书一旦存在会更强。
- tropical（min-plus，ℕ∪{+∞}）同理：词的值不超过（最大有限元 × 长度 + 常数），所以 **[自推]** 单步 tropical 证明同样只给线性 DC 或线性相对次数。YAH 的证明器也实现了 tropical（prover/tropical.py，且只允许非负数），但论文的证明里没有用到。

### Gaps
- 没取到 Koprowski–Waldmann RTA 2008（"Arctic termination ... below zero"）原文，Lemma 17 的精确形式只经 Zankl–Korp 转述核对。
- 没取到 NZM10 与 Moser–Schnabl 全文（只核对了摘要和他人转述），所以无法确认它们是否对 arctic 有额外结论。我检索到的二手资料只把它们与三角/非三角**自然数**矩阵联系起来。
- 文献中没有找到"σ∞(x) = O(log x) 未证"的规范引文（在这里属于常识级背景，未单独抓取）。

---

## Q2. 为什么 arctic 能捕捉分段线性行为？它和 2-adic / 3-adic 赋值、T 的分段结构有什么关系？max-plus 下的联合谱半径类比是什么？

### Takeaway
arctic 解释可以看作自然数矩阵解释的"对数极限"（Maslov 去量化）：自然数矩阵能精确算出串所代表的整数 x，arctic 只能算出数字计数的 max-plus 有理函数，也就是 log x 量级的分段线性凸函数。T 在对数尺度下正好是由末位决定的分段平移（−1 或 +log₂(3/2) + o(1)），所以 arctic 天然适合表达"按末位分段的对数尺寸势"。但它在对数尺度下看不到"+1"：3x+1 与 3x−1 的差别只能通过数字模式（局部剩余类信息）进入证书。2-adic 赋值 v₂(x) 在规范二进制串上可由 2 状态 max-plus 自动机精确计算；3-adic 赋值在混合串上不是局部可读的量。max-plus 的"sup 型"联合谱半径就是 ⊕ₐMₐ 的最大环均值，可以多项式时间计算，它给出 arctic 值的增长斜率。"inf 型"（tropical）联合谱半径则不可计算。

### Cited Findings
- **max-plus 自动机与 tropical 矩阵**：Daviaud–Guillon–Merlet 研究 tropical 矩阵集合的联合谱半径与终极秩：二者在 tropical 半环上一般不可计算；联合谱半径对 tropical 矩阵是 NP-难的（计算和近似皆然）；限制到有限有理元素时，计算是 PSPACE-完全的。比较两个 max-plus 自动机所算函数的问题不可判定，且在若干子类中仍不可判定。注意他们用的是 inf 型定义。— [Daviaud–Guillon–Merlet, Comparison of max-plus automata and joint spectral radius of tropical matrices, arXiv:1612.02647](https://arxiv.org/abs/1612.02647)
- **arctic 解释就是 max-plus（路径分离）加权自动机**：KW09 把 arctic 解释正式表述为"path-separated"加权树自动机，并证明它可以模拟斜率为 1 的准周期解释（Zantema–Hofbauer 的 quasi-periodic interpretations）。斜率 >1 的则不行，因为会指数增长。— [KW09 摘要与 §9](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- **"arctic"这个名字**是为了与 min-plus 的"tropical"半环相对照。— [YAH §2.3.2 脚注 4](https://arxiv.org/abs/2105.14697)
- Bernstein–Lagarias：3x+1 与 3x+k（k 奇）在 ℤ₂ 上共轭；T 在 ℤ₂ 上共轭于移位映射。— [Bernstein–Lagarias](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)（详见 interpretation_limits.md Q4）

### Inferences
- **[自推] 自然数矩阵与 arctic 的对偶。** 设 M_a = [[2,0],[0,1]]、M_b = [[2,1],[0,1]]、M_t = [[3,t],[0,1]]（t ∈ {0,1,2}）。这组 2×2 **自然数**矩阵对混合串求值，(1,0)·M_w·(·,1)ᵀ 就是 x 本身。也就是说，自然数矩阵解释可以精确表示数值，因此能表达"x 变小"一类的度量（DC 上界相应为指数）。arctic 是同一形式在 log-sum-exp → max 极限下的版本（Maslov 去量化：ε·log(e^{a/ε}+e^{b/ε}) → max(a,b)，这是标准事实，这里未单独引文），它能表示的只是数字计数的加权最大值，例如"二进制计 1、三进制计 2"，即 log₂x 的上包络。
- **[自推] arctic 值函数的形状。** 对固定的解释，串 w 的值是 max over 自动机路径 of Σ 权重，也就是关于各段字母计数的分段线性凸函数，再对分段方式取 max。T 的分段结构（末位 0：log 减 1；末位 1：log 加 log₂3 − 1 再加一个 O(1/x) 修正）在对数尺度下正是"按局部模式选择线性片"。arctic 能表达这种选择，因为不同路径可以读到不同的局部模式；而单个自然数矩阵乘积只能对所有路径求和。
- **[自推] 2-adic 赋值。** 对规范二进制串 c·bin·d，v₂(x) = 末尾连续 a 的个数。用 2 状态 arctic 自动机就能精确计算：状态 1 读 a 加 1 后停留，读 b 时跳到吸收的"作废"状态（只允许权 0 的路径），右端 d 投影状态 1。所以 v₂ 的局部信息完全在 arctic 的表达力之内。3-adic 赋值则不同：在规范二进制串上看不到；在混合串上，三进制数字的位置和数值都不规范（移位规则会改写它们），没有局部可读的 v₃。arctic 能读到的只是"最近一次奇数步产生了哪个三进制数字"，即模 3 的剩余信息，见 Q3。
- **[自推] "+1"在对数尺度下不可见。** log(3x+1) − log(3x−1) → 0，所以任何"对数尺寸型"势函数在大 x 处无法用大小区分 3x±1。arctic 证书对"+1"的敏感性只能来自数字模式：3x+1 的奇数步在右端产生 g（数字 2），3x−1 产生 f（数字 1）。Q3 的计算表明，YAH 的证书正是通过"用 g 闭合路径段（状态 2→1）权为 0，用 f 闭合权为 1"来区分二者。这和 2-adic 共轭障碍（interpretation_limits.md Q4）是同一个事实的两面：只读有限位局部信息的势函数对 c 是盲的；arctic 之所以有希望，是因为它读的是整个串，包括左端 c（首位 1 / 有限性）。
- **[自推] max-plus 联合谱半径（sup 型）。** 由分配律，max_{|w|=k} (M_w)_{ij} = ((⊕ₐ Mₐ)^{⊗k})_{ij}。所以 sup 型增长率 ρ = lim_k max_{|w|=k} max_{ij}(M_w)_{ij}/k 等于矩阵 ⊕ₐMₐ 的 max-plus 谱半径，即其优先图上的最大环均值，可用 Karp 算法在多项式时间算出。它是 arctic 值的斜率：[w] ≤ ρ|w| + O(1)。例：T-08 第 1 轮的 ⊕ = [[1,1],[1,2]]，ρ = 2，对应"三进制数字计 2"。线性 DC 正是来自 ρ < ∞。困难的 inf 型或比较型问题（Daviaud 等的不可计算性、max-plus 自动机比较的不可判定性）对应的是"对所有上下文 [ℓ·u] ≥ [r·u]"的精确检验。这也解释了为什么证明器只检查逐元素的充分条件（KW09 Lemma 6.5），而不检查真正的函数序。
- **[自推] 用整数斜率逼近 log₂3。** 若把单纯的数字计数 Φ = #二进制 + w·#三进制 当作势，c 规则要求 w ≥ 2（cf→caa 把一个三进制数字换成两个二进制数字），bd→gd 却把一个二进制数字换成一个三进制数字，使 Φ 增加 w − 1 ≥ 1。所以单纯计数必然失败，arctic 必须靠"max over 段"的非加性结构，让段的最后一个数字（即 d 前刚产生的数字）只按"闭合权"计，而不是按内部权 2 计（见 Q3 中 T-08 的例子）。这一机制对 3x+1 与 3x−1 本身相同，区别只在于闭合权：g 为 0，f 为 1。

### Gaps
- 没找到文献直接讨论"arctic 解释 ↔ log 尺度 / Maslov 去量化 ↔ 考拉兹的对数分段结构"的联系；这一节的联系均为自推。
- 没找到 max-plus sup 型联合谱半径等于 ⊕Aᵢ 谱半径的明确引文（推导很直接，见上；检索未命中，Gaubert 的相关文献未核对）。
- 没有文献把 arctic 证书与 2-adic / 3-adic 赋值显式联系起来。

---

## Q3. YAH 的 arctic 证书（T-06/07/08/11、C-6mod8）"测量"了什么？对"+1"（bd→gd vs bd→fd）敏感吗？

### Takeaway
每个 T-0x 子系统的 arctic 证书都是"完整 𝒯 去掉一条规则"的势函数：把它代回完整 𝒯 检查，失败的**恰好**是被删掉的那条规则。所有轮次都只严格删除 top 端规则（T-0x 删 c 规则，C-6mod8 删 d 端规则），移位规则始终只弱定向，这与 Q1 中"移位规则次数是二次"的不可能性一致。T-08 第 1 轮（2 维）可以完全解出：在规范二进制串上，它的值是 max(0, 最后一个 1-bit 的下标 − 2)，即"奇部的位长"减常数；三进制数字计 2（≥ log₂3）；作为段终点的数字本身不计权（b、g 闭合权 0，f 闭合权 1，e 闭合权 1）。把证书重放到 𝒯′ 上，**每个证书都在第 1 轮就因 bd→fd 而失败**，原因是用 f 闭合路径段得权 1，而用 b 或 g 闭合得权 0。所以这些证书确实对"+1"敏感，但敏感方式是读末位三进制数字的数值，不是任何算术意义上的 D|c 信息；何况这些子系统在 3x−1 下本身也可能终止。

### Cited Findings
- **YAH 的子系统与参数**（来自 repo 的 proofs.sh 与 *.log）：
  - T-06 删 be→fb（论文记作 t0→1t），arctic d=3, rw=4；
  - T-07 删 bf→ga（t1→2f），d=4, rw=3；
  - T-08 删 bg→gb（t2→2t），d=2, rw=5；
  - T-11 删 cg→cab（◁2→◁ft），d=4, rw=3；
  - C-6mod8 用 arctic d=3, rw=12，系统先反转；
  - farkas 用 arctic d=5, rw=8。
  
  在依赖对 / top 形式中，c 规则（或反转后的 d 规则）记作 |->（strict, top），其余记作 ->=（weak）。— 本地 repo `scratchpad/yah/repo/proofs.sh` 与 `proofs/collatz-*.log`（YAH 公开仓库）
- **YAH Table 1**：每个去一规则子系统都能**同时**被自然数矩阵和 arctic 证明，只是参数不同：
  - t2→2t：自然数 D4/V4 用 10.00s，arctic D2/V5 用 0.62s；
  - ◁2→◁ft：自然数 4/4 用 7.51s，arctic 4/3 用 4.04s；
  - t0→1t：自然数 4/3，arctic 3/4；
  - t1→2f：自然数 5/2，arctic 4/3。
  
  所以没有哪个 T-子系统"非 arctic 不可"。真正非 arctic 不可的是 Farkas 变体 F：YAH 以及 AProVE、Matchbox 的作者找到的最小证明都要用 arctic。— [YAH §2.3, Table 1, Table 2](https://arxiv.org/abs/2105.14697)
- **YAH 的 arctic 形式**：仿射映射 [σ](x) = M_σ⊗x ⊕ v_σ，定义域 N×A^{d−1}，要求 (M_σ)₁₁ ≥ 0 或 (v_σ)₁ ≥ 0。arctic 整数（含负数）与有限向量只在证明 top 终止时使用；完全终止要求 A_N、v = −∞ 向量且 (M_σ)₁₁ ≥ 0。— [YAH §2.3.2](https://arxiv.org/abs/2105.14697)

### Inferences（[自推] 全部来自 arctic_replay.py / arctic_fullT_probe.py 的输出）
- **证书 = "𝒯 去掉一条规则"的势函数。** 把每一轮的解释代回完整 𝒯，检查所有 11 条规则是否弱下降：

  | 子系统 / 轮次 | 删掉的规则 | 完整 𝒯 上弱定向失败的规则 |
  |---|---|---|
  | T-06 r1/r2/r3 | cf / ce / cg | be→fb（加上之前已删的 c 规则） |
  | T-07 r1/r2 | cg / cf | bf→ga（加上已删规则）；r3 只在已删 c 规则上失败 |
  | T-08 r1 / r3 | ce / cf | bg→gb；r2 只在已删的 ce 上失败 |
  | T-11 r1/r2 | ce / cf | cg→cab（加上已删规则） |

  也就是说，被删的那条规则正是该势函数会增加的唯一地方。证书没有用到任何"动力学"信息，只是证明了"少一种数字交换以后，c 端的数字转换次数有界"。
- **T-08 第 1 轮的闭式（已在 x < 2¹⁴ 上逐一验证，0 个不符）。** 记 a = [[0,0],[−∞,1]]，b = [[0,0],[0,1]]，e = [[1,1],[1,2]]，f = [[0,1],[1,2]]，g = [[0,1],[0,2]]；[c] 取第 1 行，[d] 取第 1 列。值 = 从状态 1 出发、回到状态 1 的最大权路径。
  - 状态 2 中每个二进制数字计 1、三进制数字计 2；
  - 从状态 2 回到 1 的边（"闭合"）：b、g 权 0，e、f 权 1；a 不能闭合。
  
  因此在规范二进制串上（只有 b 能闭合），值 = max(0, idx(最后一个 1-bit) − 2)。三进制数字的边际权确实是 2：c eᵏ d、c fᵏ d 的值依次为 0/1, 2, 4, 6, …。
  
  这个量"测量"的是**最佳闭合段的加权数字长度**（内部二进制计 1、三进制计 2，加上闭合字母的权），即被奇数步截断的 log₂x 上包络。各规则下的行为：
  - c 规则把开头的三进制数字（计 2）换成二进制（计 1），因而下降；
  - 移位规则保持权重；
  - bd→gd：末位 b 与 g 都只能作为闭合字母出现在 d 前，闭合权都是 0，值不变（3x−1 的 bd→fd 闭合权为 1，值加 1，所以失败）；
  - 被删的 bg→gb：在 "bg" 中 g 作为闭合字母只得 0，换成 "gb" 后 g 位于段内部得 2、由 b 闭合，值从 1 升到 2，所以必须删掉这条规则才能让势函数单调。
- **对"+1"的敏感性（𝒯′ 重放）：**
  - T-06 r1–r3、T-07 r1–r2、T-08 r1 与 r3、T-11 r1–r2 在 𝒯′ 上都因 bd→fd 不能弱定向而失败。原因：f 有 2→1 的边（权 1），g 没有，所以 [fd] 的第一列比 [bd] 大 1。
  - T-07 r3 与 T-08 r2 在 𝒯′ 上仍然有效，但它们依赖前面轮次已删的规则，所以整条证书链在第 1 轮就断了。
  - C-6mod8（反转系统，d 端规则为 top）：𝒯′ 中有两条规则改变，为 abad→abd ↦ bbad→bbd，以及 bd→gad ↦ bd→fad。第 1、2 轮在这两条上都失败，第 3、4 轮通过（同样依赖前面的轮次）。
  - 结论：**所有 YAH arctic 证书都不能迁移到 3x−1**，失败点恰好是读出"新产生的三进制数字是 2 还是 1"的那条规则。
- **这种敏感性的意义有限。** 区分来自末位数字的数值（模 3 的局部信息）。它只说明"证书用到了 bd 规则右边的具体数字"。对完整 𝒯 的任何证书来说这是必然的：𝒯 与 𝒯′ 只差这一条规则，而 𝒯′ 有 {5,7,10} 和 17-循环，所以任何 𝒯 证书都必须在 bd→fd 上失败。这本身不是 D|c 类算术信息，也不是越过 D|c 壁垒的证据。
- **比较脚本 yah_compare.py 的当前状态**（只读了 log，没有重启或杀进程）：results.json 目前只有 2 条（都是**自然数**解释的问题）：
  - collatz-T-01（natural d3 rw4）：在 𝒯′ 上第 1 轮因 bd→fd 失败；同参数独立搜索 𝒯′ 子系统为 UNSAT（107.8s）；没找到循环见证。
  - collatz-T-1mod4（natural d2 rw4）：第 2 轮因 dba→dbe 失败；𝒯′ 同参数 UNSAT。
  
  arctic 问题（T-06/07/08/11、C-6mod8）的 SAT 结果**尚未产出**。run.log 中有多条 `NotImplementedError: Limited solve is currently unsupported by CaDiCaL`（来自 pysat 的 interrupt 定时线程）。这说明该脚本的超时中断机制对 CaDiCaL 无效，后续困难实例可能无限期运行。建议协调方留意。

### Gaps
- 没有对 T-06/07/11 的 3–4 维解释做出像 T-08 那样的闭式描述，只做了数值重放和"完整 𝒯 上哪条规则失败"的检查。
- 𝒯′ 的 T-0x 子系统本身是否终止尚不清楚（等 yah_compare 的独立搜索或循环搜索结果）。"证书不迁移"不等于"𝒯′ 子系统没有证书"。
- farkas.log 没有重放，因为 F 是不同的映射，没有现成的 3x−1 类比。

---

## Q4. 结构上 arctic 能否定向完整 𝒯？文献中有没有扩展的 arctic 域（arctic over ℤ / below zero、arctic 与 tropical 组合等）可能做到？

### Takeaway
无条件可证的是：单个 arctic/tropical 解释不能一次定向 𝒯，也不能相对 𝒯 一步删掉任何移位规则（Q1）。可能性只剩一条：第一步用 arctic 相对**完整 𝒯** 删掉某条 c 规则或动力学规则。这样的证书若存在，会同时证明考拉兹猜想和一个比现有结果更强的 O(log x) 定量界。扩展域方面：
- arctic below zero（ℤ∪{−∞}，"绝对正"条件）只是在第一分量上恢复良基，表达力仍是线性增长的 max-plus，没有改变上述障碍；
- Waldmann 的多面体域（RTA 2015）把矩阵解释推广到多面体锥上；
- tropical 已在 YAH 证明器中实现但未用到。

没有找到任何文献声称或尝试用扩展 arctic 域证明完整 𝒯（或任何删一规则相对 𝒯 的问题）。YAH 自己推测 𝒯 可能根本没有矩阵解释证明。

### Cited Findings
- **arctic below zero**：系数取 ℤ∪{−∞}，用来表示前驱语义 x↦x−1（类似带负系数的多项式解释）。良基性的恢复方式是把第一分量限制在 ℕ：载体为 N×A_Z^{d−1}，并要求每个 [f] **绝对正**，即常向量第一分量 c[1] ≥ 0（Def 8.1，Lemma 8.2）。Thm 8.3 是 below-zero 的 top 终止定理。例子是 Beerendonk/2.trs（while x>y do (x,y):=(x−1,y+1)）。— [KW09 §8](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- KW09 的 arctic top 终止定理（Thm 7.1、8.3）已在 Coq/CoLoR 中形式化，Thm 6.7（完全终止）没有。— [KW09 §10](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3772)
- **多面体域**：Waldmann, "Matrix Interpretations on Polyhedral Domains", RTA 2015, LIPIcs 36, pp. 318–333。关键词为矩阵解释、约束编程、线性不等式。我只核对了书目信息，没有核对内容。— [Dagstuhl DROPS](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.RTA.2015.318)
- YAH 提到还有一些矩阵解释变体没有尝试，如 [CGP10]（Courtieu–Gbedo–Pons 的有理/实数版本）与 [NM11]（Neurauter–Middeldorp）；并推测 𝒯 可能没有矩阵解释证明，称这"本身会是有趣的结果"。— [YAH §2.3, §6](https://arxiv.org/abs/2105.14697)
- arctic 与 tropical 在串重写终止中的起源：Waldmann, "Weighted Automata for Proving Termination of String Rewriting", J. Autom. Lang. Comb. 12(4):545–570, 2007。检索结果显示这一线工作把串的矩阵解释看作 tropical / arctic 半环中的解释，但我没有取到原文。— [JALC 2007（unpaywall 记录）](https://unpaywall.org/10.25596%2FJALC-2007-545)

### Inferences
- **[自推] below zero 不能突破线性增长。** 值仍是 max-plus 线性的，|[w]| ≤ ρ|w| + O(1)，ρ 的计算同 Q2。负数只是允许下降更快（前驱），没有给出非线性的度量。因此 Q1 中关于移位规则的不可能性同样适用于 A_Z，对任何"值以 O(|w|) 为界、且每步至少严格下降 1"的解释都成立。
- **[自推] "arctic 与 tropical 组合"。** max 与 min 的交替组合（min-max 函数，即拓扑函数）在形式上能表达更一般的分段线性函数，但增长仍是线性的，同样受 Q1 的二次下界约束。要相对 𝒯 删掉移位规则，必须用增长 ≥ 二次的解释，比如三角自然数矩阵（d ≥ 3 时给出二次以上）。YAH 的 T-子系统证明正是混用了自然数（T-01 到 T-05、T-09、T-10）和 arctic。
- **[自推] 完整 𝒯 的唯一 arctic 入口及其代价。** 第一步删一条 c 规则 / 动力学规则 ℓ→r，相对完整 𝒯：
  1. 由 YAH 的等价，这一步本身就证明了考拉兹猜想；
  2. 由线性相对复杂度，它还给出 #(ℓ→r 的使用次数) = O(n)，即那类奇数步或偶数步的次数 = O(log x)；
  3. 由必要性，它必须在 bd→fd 上失败。
  
  T-0x 证书的结构（Q3）表明，现有证书之所以能工作，是因为删掉一条移位规则会"堵住"某种数字流。在完整 𝒯 中所有数字流都畅通，"最大段加权长度"一类的 arctic 量会随奇数步增长（例如 2ⁿ−1 的前 n 步，log x 增长 n·log₂(3/2)），只能靠 ad→d 的抵消。而抵消只在平均意义下成立，这正是 interpretation_limits.md Q5 所说"阈值区 x ≤ c/D 需要一致处理"的困难。arctic 的 max 结构可以忽略局部的增长，但无法在 2^L ≈ 3^a 的近临界字上提供 |2^L − 3^a| 的下界信息（启发式，未证）。
- **实验上可做的事（建议，非结论）**：
  1. 用 arctic_fullT_probe.py 的思路，对更多维数和宽度搜索"相对完整 𝒯 弱定向全部 10 条规则、严格定向一条 c 规则"的 arctic 解释，作为有界参数下的穷尽负结果；按上面的推论，这类搜索预期 UNSAT，否则会得到一个 O(log x) 定理。
  2. 用 Q1 的 c aⁿ eⁿ d 族自动检验任何声称的线性增长证书。

### Gaps
- 没有核对 Waldmann 2015 多面体域的具体定理，不清楚它是否带来超线性增长或新的 DC 结论。
- 没找到 arctic below zero、min-max 组合或多面体域应用于考拉兹系统的任何文献（我的检索范围内为零）。
- 没找到 Endrullis 博士论文或 Zantema 讲义中关于 arctic 与考拉兹的论述；这一项在预算内未检索到。
- 没有 termCOMP 中 𝒯 或其相对问题（SN({ℓ→r}/𝒯)）被提交并由 arctic 工具尝试的记录。
