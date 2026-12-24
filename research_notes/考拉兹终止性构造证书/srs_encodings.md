# Collatz 的字符串重写（SRS）编码与自动终止性证明（截至 2026-12）

主要一手来源：Yolcu–Aaronson–Heule, *An Automated Approach to the Collatz Conjecture*，CADE 2021；J. Automated Reasoning 67 (2023)；arXiv:2105.14697v3（2022-12-31）。下文称 YAH。我把 v3 PDF 全文转成文本后逐段核对过。另一来源是 Yolcu 2023 年 Dagstuhl 报告的幻灯片。

---

## Q1. YAH 的混合二/三进制编码：规则、等价定理、被证明的弱化版本、工具与维数

### Takeaway
YAH 写出了一个 7 符号、11 条规则的 SRS T，它终止 ⇔ Collatz 猜想成立。T 本身没有被证明。被自动证明的有以下几类：

- Farkas 变体：arctic 矩阵解释，维数 5。
- T 删去任意一条规则后的 11 个子系统：全部证出，自然矩阵维数 ≤5，arctic 维数 ≤4。
- 加速系统 S 的 11 个子系统中证出 9 个。
- “非收敛轨道不能避开 mod 4 的任一类”，以及“不能避开 mod 8 的 2、3、4、6 类”。

mod 8 的 1、5、7 类，以及 {5,7} 的合取版本至今仍是开放问题，作者为此悬赏 \$500。截至本次检索，没有找到任何解决报告。

### Cited Findings
- **编码 T（Theorem 3.17）**。符号的函数视图：f(x)=2x，t(x)=2x+1，0(x)=3x，1(x)=3x+1，2(x)=3x+2，◁(x)=1，⊿(x)=x。字符串从左往右作用，记号是 n_b ↦ bx+n。要模拟的映射是 T(n)=n/2（n 偶）、(3n+1)/2（n 奇）。规则分三组：
  - 动态规则 D_T：`f⊿→⊿`，`t⊿→2⊿`。
  - 辅助规则 A（保值的进制交换）：`f0→0f, f1→0t, f2→1f, t0→1t, t1→2f, t2→2t`。
  - 辅助规则 B：`◁0→◁t, ◁1→◁ff, ◁2→◁ft`。

  定理为“T 终止 ⇔ Collatz 猜想成立”。◁⊿ 是表示 1 的唯一字符串，它是正规形。证明要点：
  - X=A∪B 的每一步都保值，D_T 的每一步都执行一次 T。
  - X 本身终止。逆转后用 [f]=[t]=[◁]=x+1、[0]=[1]=[2]=4x 证明（Lemma 3.15）。
  - 由 type introduction 可以只考虑典范串 ◁(f|t|0|1|2)*⊿（Lemma 3.16）。
  - 来源：[YAH arXiv v3](https://arxiv.org/abs/2105.14697)；[幻灯片](http://emreyolcu.com/talks/encoding-collatz.pdf)
- **混合编码有先例**。YAH 指出 Scollo（Fundamenta Informaticae 2005，“ω-rewriting the Collatz problem”）已有本质相同的混合进制思想，但 Scollo 不讨论终止性证明 — [YAH §5](https://arxiv.org/abs/2105.14697)
- **Luke Schaeffer 的 7 规则混合系统 L**。符号为 i(x)=x+1，f=2x，0=3x，◁=1，⊿=x。规则：
  - 动态规则：`f⊿→⊿`，`fi⊿→0ii⊿`。
  - 辅助规则：`fii→if, i0→0iii, f0→0f, ◁i→◁f, ◁0→◁fi`。

  L 终止 ⇔ Collatz 猜想成立（Theorem 3.19）— [YAH §3.3](https://arxiv.org/abs/2105.14697)
- **证书机制**。证书是自然矩阵解释（N^d，仿射 Mx+v）或 arctic 矩阵解释（max-plus），通过 SAT（CaDiCaL）搜索。每一步都是逐条删除规则：先证 SN(R/S)，再归约到 SN(R∖T)（Zantema 的 rule removal）。对 B 和 D_T 中的规则只需证明 relative top termination（Lemma 3.18 封装了 dependency pairs），因此可以使用 weakly monotone algebra — [YAH §2–3](https://arxiv.org/abs/2105.14697)
- **sanity check：Zantema 挑战函数 W**。W(n)=3n/2（n 偶），n 奇时为 ⊥。混合编码 W′={f⊿→0⊿}∪X 在 1 秒内找到 2 维自然矩阵证明（Theorem 4.1）。对比之下：
  - 一元系统 `h11→1h, 1h⋄→1t⋄, 1t→t111, ⋄t→⋄h`（Zantema/Waldmann）至今没有自动证明。
  - 混合系统 W″（基于 L）也没有找到证明。
  - 来源：[YAH §4.1](https://arxiv.org/abs/2105.14697)
- **Farkas 变体**。F(n) 定义为：n≡1 (mod 3) 时为 (n−1)/3；n≡0,2 (mod 6) 时为 n/2；n≡3,5 (mod 6) 时为 (3n+1)/2。
  - 动态规则：`1⊿→⊿, 0f⊿→0⊿, 1f⊿→1⊿, 1t⊿→12⊿, 2t⊿→22⊿`，再并上 X。
  - 证书：维数 5 的 arctic 解释，证明 SN(D_F^rev top / X^rev)（式 (9) 与附录 B）。
  - AProVE、Matchbox 的默认策略证不出来。作者请两工具的开发者调整策略后，它们也找到了 arctic 证明。
  - 文中的“arctic D=5, V=8”在 phase-saving 设置下单线程超时（240 s）；改用 negative branching 并行后约 5–9 s 找到（Table 2）。
  - 作者提出一个开放问题：自动证明是否在某种意义上“捕获”了人工归纳证明。
  - 来源：[YAH §4.2, Table 2](https://arxiv.org/abs/2105.14697)
- **T 的 11 个单规则删除子系统全部被证明**（Table 1，最小维数 D 与系数取值数 V）。
  - 自然矩阵：f⊿→⊿ 为 D3；t⊿→2⊿ 为 D1；f0→0f 为 D4；f1→0t 为 D1；f2→1f 为 D1；t0→1t 为 D4；t1→2f 为 D5；t2→2t 为 D4；◁0→◁t 为 D2；◁1→◁ff 为 D3；◁2→◁ft 为 D4。
  - Arctic：分别为 3, 1, 3, 1, 1, 3, 4, 2, 2, 3, 4。
  - 每个子系统都在 30 s 内完成。搜索范围是维数 ≤7、系数 ≤8 种取值。
  - 推论：对任意单条规则 ℓ→r，证出 SN({ℓ→r}/T) 就等价于解决 Collatz 猜想。
  - 来源：[YAH §4.3](https://arxiv.org/abs/2105.14697)
- **例 4.3：T∖{f1→0t} 的单步 2 维自然矩阵证明**。被删除的规则得到的解释不递减。作者还说明，该证书沿 3 的轨道给出了严格下降的数值序列 79>78>…>12 — [YAH Ex. 4.3](https://arxiv.org/abs/2105.14697)
- **加速系统 S（针对奇数）**。S(n) 定义为：n≡1 (mod 8) 时为 (3n+1)/4；n≡5 (mod 8) 时为 (n−1)/4；n≡3 (mod 4) 时为 (3n+1)/2。
  - 编码：`ff•→0•, tf•→•, t•→2•`，其中 •(x)=2x+1，再并上 X。
  - S 本身没有证出。11 个单规则删除子系统中证出 9 个。剩下的 S1=S∖{ff•→0•} 和 S2=S∖{tf•→•} 投入数千 CPU 小时仍未证出。
  - SN(S1) ⇔ 所有非收敛 S 轨道都含 n≡1 (mod 8)；SN(S2) ⇔ 所有非收敛 S 轨道都含 n≡5 (mod 8)。
  - 已证：所有非收敛 S 轨道都含 n≡3 (mod 4)（Prop 4.6）。
  - 来源：[YAH §4.4](https://arxiv.org/abs/2105.14697)
- **mod 4 与 mod 8 的剩余类问题**。
  - mod 4 的动态规则：D^{Even/4}_C = {ff⊿→f⊿, tf⊿→t⊿, t⊿→2f⊿}；D^{Odd/4}_T = {f⊿→⊿, ft⊿→1f⊿, tt⊿→2t⊿}。四个“删一条规则”的系统全部证出，得到 Theorem 4.9：非收敛轨道不能避开 mod 4 的任何一类。
  - mod 8 的动态规则：D^{Odd/8}_T = {f⊿→⊿, fft⊿→0tf⊿, ftt⊿→1ft⊿, tft⊿→2ff⊿, ttt⊿→2tt⊿}，Even/8 类似。由此得到 Theorem 4.10：非收敛轨道不能避开 mod 8 的 2、3、4、6 类。
  - 较难的两步：C^{Even/8}∖{ttf⊿→tt⊿} 需要 Natural D3, V11；T^{Odd/8}∖{ftt⊿→1ft⊿} 需要 Arctic D3, V12（Table 2）。
  - 开放猜想 4.11–4.13：非收敛轨道必含 n≡1、5、7 (mod 8) 中的某一类。猜想 4.14：必含 n≡5 或 n≡7 (mod 8)。作者为每一条悬赏 \$500。猜想 4.14 等价于部分广义 Collatz 函数 H 的收敛性：n≡0 (mod 4) 时 H(n)=3n/4，n≡7 (mod 8) 时 H(n)=(9n+1)/8，其余为 ⊥。
  - 来源：[YAH §4.5](https://arxiv.org/abs/2105.14697)
- **SAT 方面的发现**。MiniSat 好用的原因在于 negative branching，phase-saving 有时会拖慢搜索。他们采用 order encoding，同时跑 8 个 CaDiCaL 实例，每个实例的子句顺序随机打乱 — [YAH §4.6](https://arxiv.org/abs/2105.14697)
- **工具仓库**。https://github.com/emreyolcu/rewriting-collatz 提供所有系统、证明与 prover — [YAH §4](https://arxiv.org/abs/2105.14697)
- **2023 年后作者本人的动态**。Yolcu 主页只列出 2023-06 的 Dagstuhl 报告“Encoding Collatz-like problems into termination of string rewriting”。我核对了幻灯片全文，内容是 JAR 论文结果的回顾，没有新定理 — [emreyolcu.com](http://emreyolcu.com/)；[幻灯片](http://emreyolcu.com/talks/encoding-collatz.pdf)

### Inferences
- 目前所有已知的 SRS 证书都只针对“弱化版本”。这些弱化版本要么在数学上很容易（mod 4 的结论，以及 mod 8 的 2、3、4、6 类，作者自己承认“手工也不难”），要么是 Farkas 型变体，后者有人工归纳证明。现在没有任何证据表明这种方法能越过“人工已知”的边界。
- 维数的增长趋势是：单规则删除需要 1–5 维；Farkas 变体需要 5 维；S1、S2 和 mod 8 的 1、5、7 类在数千 CPU 小时内无解。

### Gaps
- 我没有检索到 2023–2026 年间有人解决猜想 4.11–4.14、证出 S1 或 S2，或报告 T 的新子结果的一手文献。仅凭 Web 搜索无法排除未被索引的工作。
- 我没有在 CeTA/IsaFoR 中找到这些 Collatz 证书被认证的记录。CeTA 支持矩阵和 arctic 解释的认证，原则上可行（[IsaFoR/CeTA](https://isafor-ceta.uibk.ac.at/)），但没有找到具体条目。
- 我没有拿到 TPDB 中 Collatz 题目的确切文件名和历年 termCOMP 结果。TPDB 邮件列表只提到“有题目编码了 Collatz”（[TPDB](https://termination-portal.org/wiki/TPDB)）。

---

## Q2. 其他 SRS、项重写、tag system 编码及相关工具

### Takeaway
最早的系统是 Zantema 2005 年的一元 SRS（5 个符号、7 条规则）。其他编码还有 De Mol 的 2-tag system、Kauffman 的 string arithmetic、Kari 的元胞自动机，以及 Scollo 的 ω-rewriting。YAH 附录又把 Mahler 3/2 问题、BB-5 候选机和 Erdős 的 2^n 三进制问题写成了 SRS，这些全部没有被证出。Hofbauer–Waldmann 2023 年关于相对终止基准的论文没有涉及 Collatz。

### Cited Findings
- **Zantema 的一元系统 Z**：`h11→1h, 11h⋄→11s⋄, 1s→s1, ⋄s→⋄h, h1⋄→t11⋄, 1t→t111, ⋄t→⋄h`。h 表示“halve”，s 表示“shift”，t 表示“triple”。Z 终止 ⇔ Collatz 猜想成立（Zantema 2005, JAR 34, Theorem 16）。困难在反方向，因为并非每个字符串都对应合法格局 — [YAH §3.1](https://arxiv.org/abs/2105.14697)
- **TORPA**（Zantema 2005 年的工具，“Termination of string rewriting proved automatically”）。它组合了多项式解释、RPO、match-bounds、dependency pairs 和 semantic labelling，在 2004、2005 年 termCOMP 的 SRS 组获得第一 — [TORPA 页面](https://hzantema.win.tue.nl/torpa.html)
- **De Mol 的 2-tag system**：`1⇀◁⊿, ◁⇀1, ⊿⇀111`。它停机 ⇔ Collatz 猜想成立。更一般地，模 d 的广义 Collatz 函数可以用 d-tag system 模拟（De Mol, TCS 390, 2008）— [YAH §5](https://arxiv.org/abs/2105.14697)
- **Kauffman 的 string arithmetic（1995）**：恒等式 ⊿◁↔ε，11↔◁1⊿，1N↔N1，再加规则 ◁N⊿→N 与 ◁N⊿1→◁N1⊿N。**Kari（DLT 2012）**：用 base-6 元胞自动机实现乘 3 和乘 3/2 — [YAH §5](https://arxiv.org/abs/2105.14697)
- **YAH 附录 C**。
  - Mahler 3/2 问题（Z-numbers 不存在）可以归约为 11 规则系统 M 的终止性：`f⊿→0⊿, ft⊿→10⊿` 加上 X，其中故意不设 tt⊿ 规则。
  - BB-5 候选机模拟的映射为 n≡0 (mod 3) 时 (5n+18)/3，n≡1 (mod 3) 时 (5n+22)/3，n≡2 (mod 3) 时为 ⊥。它有混合 {3,5} 进制系统 BB（8 条动态规则加 20 条辅助规则）和 7 规则 hybrid 系统 BB′，都没有证出。
  - Erdős 的 2^n 三进制问题属于 local termination（Waldmann–de Vrijer–Endrullis 2010），作者没有做实验。
  - 来源：[YAH App. C](https://arxiv.org/abs/2105.14697)
- **混合进制紧凑性的限制条件**。只有当所有映射 an+b↦cn+d 都满足 d<c 时，混合进制方案才能得到紧凑系统。否则要么按模 3^k 继续细分，要么改用带 +1 符号的 hybrid 方案 — [YAH App. C.2](https://arxiv.org/abs/2105.14697)
- **Hofbauer–Waldmann 2023**（arXiv:2307.14149）。这篇论文审查了 TPDB 中的 relative SRS 基准，认为 Waldmann_19 和 ICFP_10_relative 中大多数题目是严格终止的，并枚举了小规模的相对 SRS。论文没有涉及 Collatz — [arXiv:2307.14149](https://arxiv.org/abs/2307.14149v1)
- YAH 也试过 AProVE、Matchbox、TTT2 中的其他技术，结论是对这类系统矩阵解释最有效。他们没有试过 Courtieu 等人 2010 年和 Neurauter–Middeldorp 2011 年的矩阵解释变体 — [YAH §2.2](https://arxiv.org/abs/2105.14697)

### Inferences
- match-bounds（Waldmann 的方法）证出的系统，其导出复杂度是线性的，而且要求“规则使用高度有界”。YAH 的报告中没有任何一个 Collatz 子问题是靠 match-bounds 证出的。这一点只是推断，没有一手实验数据。

### Gaps
- Zantema 2005 年论文正文我没有逐字核对，Z 的规则取自 YAH 的转述。我没有找到 Waldmann 或 Hofbauer 专门讨论 Collatz 的论文。项重写（TRS）版的 Collatz 编码也没有找到，YAH 在结论中把它列为未来工作。

---

## Q3. 负面结果：矩阵解释的不可行性与导出复杂度

### Takeaway
已经严格证明的负面结果只有一条：对 Zantema 的一元系统 Z，任意维数的自然矩阵解释都删不掉其中任何一条规则，配合 dependency pairs 也不行。混合进制系统 T 没有类似的不可能性定理。作者把“T 不存在矩阵或 arctic 证明”列为开放问题，并说明一元情形的论证无法迁移到 T。

### Cited Findings
- **Theorem 3.8**。对 Z，任意维数 d 的 extended monotone 自然矩阵解释，都不可能让某条规则严格下降、同时其余规则弱下降。证明思路如下：
  - 用 f(k)=e_1ᵀ D_{⋄h} D_1^k D_⋄ e_d 定义一个 N-有理序列。
  - Collatz 映射有 8n+1↦12n+2↦6n+1↦9n+2，所以 ⋄h1^{8n+1}⋄ →* ⋄h1^{9n+2}⋄，并且这条推导用到了每一条规则。由此得到 f(8n+1)>f(9n+2) 对所有 n 成立。
  - 按 Berstel 定理，N-有理序列沿某个算术级数最终单调不减，因此不可能满足上式（Cor. 3.6）。
  - 来源：[YAH §3.1.1](https://arxiv.org/abs/2105.14697)
- **Theorem 3.10**。在 DP 变换后（I={⋄#s→⋄#h, ⋄#t→⋄#h}），weakly monotone 自然矩阵也删不掉 I 中的规则。Z^rev 也有类似结论。同样的论证还表明自然矩阵证不出一元的 W — [YAH §3.1.1](https://arxiv.org/abs/2105.14697)
- **一元论证为何不适用于 T**。一元编码中第 n 个数可以写成 vᵀMⁿw。在混合进制或二进制表示下，不存在这样的单一矩阵 — [YAH §3.1.1 末](https://arxiv.org/abs/2105.14697)
- **导出复杂度的界**。单步自然矩阵证明意味着导出复杂度至多是指数级（EWZ08）；单步 arctic 证明意味着线性（KW09）。正因如此，作者才尝试加速系统 S。Syracuse 映射需要无穷多种情形，无法用有限 SRS 表示 — [YAH §4.4](https://arxiv.org/abs/2105.14697)
- **作者结论**。矩阵解释也许根本证不出 T，若能证明这一点本身就有意义 — [YAH §6](https://arxiv.org/abs/2105.14697)

### Inferences
- 下面是我的推断，未见文献明确陈述。T 的典范串长度约为 log n。如果 T 有单步 arctic 证明，导出复杂度就是线性的，那么总停时 σ(n) 必须是 O(log n)（还要算上辅助交换步数）。“σ(n)/log n 有界”本身就是比 Collatz 猜想更强的未解命题。所以 T 若有证书，几乎必然是多步的，或者是自然矩阵（指数界）型的。这类复杂度上界并不构成障碍。
- Theorem 3.8 实际上是一个“增长率”障碍：一元表示下，Collatz 的局部下降 8n+1→9n+2 是数值上升，而有限维非负矩阵沿算术级数只能单调不减，所以证书无法表达这种下降。

### Gaps
- 我没有找到任何文献证明或否定“T（或 S）存在有界维数的矩阵或 arctic 证书”。T 的导出复杂度也没有被定量分析过。

---

## Q4. 2023–2026 年的扩展（新编码、相对终止、局部终止、LLM/SAT、形式化证书）

### Takeaway
检索结果只指向 YAH（JAR 2023）和 2023 年的 Dagstuhl 报告。我没有找到 2023–2026 年在 SRS 或 TRS 编码上取得新的 Collatz 终止性证明的同行评审一手工作，也没有找到 CeTA/IsaFoR 对 Collatz 证书的认证记录。

### Cited Findings
- 多轮检索返回的 Collatz–rewriting 结果都是 YAH 的不同版本，包括 CADE 2021、JAR 2023、arXiv v3、NSF PAR 和 Simons 2021 报告 — [arXiv](https://arxiv.org/abs/2105.14697)；[Simons talk](https://simons.berkeley.edu/talks/automated-approach-collatz-conjecture)
- 有一些 2025–2026 年声称“证明 Collatz”的预印本，但都没有被接受，也没有讨论 mod 8 猜想。这一点来自检索摘要，我未逐篇核对。
- CeTA/IsaFoR 能认证矩阵解释和 arctic 解释（Sternagel–Thiemann RTA 2014，YAH 引为 [ST14]），但只接受已经形式化的技术 — [IsaFoR/CeTA](https://isafor-ceta.uibk.ac.at/)

### Inferences
- 如果要在 Lean 里复现，YAH 的证书有几个有利条件：系数小、维数 ≤5；检查方式是逐元素比较矩阵和向量（式 (2)），可判定；数据都在 GitHub 仓库里。这是把已有子结果移植到 CollatzLean 的低成本路径。但这些子结果在数学上都很弱。

### Gaps
- LLM 辅助搜索解释、Lean 形式化 Collatz SRS 证书的工作，我都没有找到。

---

## Q5. 关键问题：证书能否区分 3x+1 与 3x+d / 3x−1？常数 +1 如何嵌入编码？

### Takeaway
在 T 中，常数 +1 只出现在一条动态规则的右端数字里：`t⊿→2⊿`，其中 2=(3+1)/2。只要把它改成 `t⊿→1⊿`，就得到 3x−1 的编码 T′，它确实有显式循环。我在本地模拟验证了这一点。3x−1 在正整数上的循环与 3x+1 的负循环 −5、−17 通过 n↦−n 一一对应；T 只编码正整数，负循环被定义域本身排除了。3x+5 及更大的 d 无法写成这种紧凑的局部规则（d<c 条件），需要进位符号。因此 T 的任何证书都必须对这一个数字敏感。已证的子结果中，至少“不能避开 3 mod 8”这一条（Arctic D3, V12）对 3x−1 是假的，所以对应的证书确实利用了 +1。

### Cited Findings
- **dynamic rule 的推导方式**。规则通过 Γ_r = T∘Γ_ℓ 推导：T(⊿(t(x))) = T(2x+1) = 3x+2 = ⊿(2(x))，所以有 `t⊿→2⊿` — [YAH Claim 1 / Ex. 3.13](https://arxiv.org/abs/2105.14697)
- **紧凑编码的条件**：所有映射 an+b↦cn+d 都要满足 d<c — [YAH App. C.2](https://arxiv.org/abs/2105.14697)
- **mod 8 的已证结论**。Theorem 4.10 说非收敛轨道不能避开 2、3、4、6 (mod 8)。其中“必含 3 mod 8”对应 T^{Odd/8}∖{ftt⊿→1ft⊿}，用 Arctic D3, V12 证出 — [YAH §4.5, Table 2](https://arxiv.org/abs/2105.14697)

### Inferences
以下是我自己的推导或本地计算，不属于文献中的结论。

1. **3x−1 的 SRS 只差一个字符**。对 T′(n)=(3n−1)/2，有 T′(2x+1)=3x+1=⊿(1(x))，所以 T′ = X ∪ {`f⊿→⊿`, `t⊿→1⊿`}。我用 Python 按“最右可用规则”策略模拟，从 ◁ft⊿（值 5）出发，得到 ◁f1⊿(7) → ◁01⊿(10) → ◁2⊿(5) → ◁f1⊿(7)，**字符串出现精确重复**。这说明 T′ 不终止，并且循环在 SRS 层面就是字面意义上的 loop，对应 3x−1 的 T-循环 5→7→10→5。脚本在 scratchpad 中，未入库。
   - 结论一：T 的任何终止证书都必须用到 `t⊿→2⊿` 右端的“2”，因为把它换成“1”后系统就非终止。
   - 结论二：仅依赖规则“形状”（左右长度、符号计数、进制交换结构）的方法必然失败，因为 T 和 T′ 的形状完全相同。
   - 矩阵或 arctic 解释在原则上对这个数字敏感：符号 2 和符号 1 的解释矩阵可以不同。单规则删除证书之所以能成立，正是因为它们删掉了相关规则。
2. **负循环与 3x−1 的对应**。3x+1 的负循环 −1→−2、−5→−14→−7→−20→−10、−17 循环，在 n↦−n 下恰好对应 3x−1 在正整数上的循环 1→2、5→14→7→20→10、17 循环。T 的字符串只表示正整数（◁ 固定最高位为 1），所以负循环不会以非终止的形式出现在 T 中。这是编码定义域的作用，不是证书本身的作用。不过 T 和 T′ 的辅助规则 X 完全相同，所以“X 部分”的证书不可能区分两者。
3. **哪些已证子结论对 3x−1 不成立**。3x−1 的 5-循环在 C 形式下是 5,14,7,20,10，mod 8 的余数是 {5,6,7,4,2}，避开了 0、1、3。所以 Theorem 4.10 中“必含 3 (mod 8)”的类比命题对 3x−1 不成立。对应系统中，3x+1 用的规则是 `ftt⊿→1ft⊿`，因为 (24x+10)/2=12x+5=t(f(1(x)))；3x−1 用的是 `ftt⊿→1ff⊿`，因为 (24x+8)/2=12x+4，两者同样只差一个字符。因此 YAH 的 Arctic D3, V12 证书是一个真正对 +1 敏感、能区分 3x+1 与 3x−1 的证书，只是它证明的是一个弱命题。
   - 另一方面，mod 4 的四个结论，以及“必含 2、4、6 (mod 8)”这几条，都没有被 5-循环否定。按我的计算，17-循环在 mod 8 下几乎覆盖所有余数，这些结论对 3x−1 也未被否定。所以它们可能是对 c 不敏感的弱结论，不能作为“用到了 +1”的证据。
4. **3x+d（d≥3）超出了紧凑编码的范围**。T_d(2x+1)=3x+(3+d)/2。只有 (3+d)/2 ∈ {0,1,2} 时才是单个三进制数字，即 d ∈ {−3,−1,1}。d=5 时得到 3x+4=3(x+1)+1，需要进位。进位可能沿末尾连续的 1 无界传播，所以有限个“数字局部”的动态规则无法实现，必须引入 i(x)=x+1 一类的进位符号，也就是 Schaeffer 的 hybrid 方案。而 hybrid 方案连 W 都证不出（[YAH §4.1](https://arxiv.org/abs/2105.14697)）。
   - 结论：混合进制编码在语法层面就把 d 限制在 ±1。3x+5、3x+7 等有非平凡循环的系统无法用同一套 X 与同形状的 D 写出，所以“同一证书能否也证明 3x+5”这个问题在 T 的框架里提不出来。真正需要警惕的对照系统是 T′（3x−1），它与 T 只差一个字符。
5. **与 D|c 的关系**。T 中的循环 ⇔ 3x+1 的正循环 ⇔ 存在奇偶字 w，使 (2^L−3^a)x=c(w) 且 x>1 为正整数。YAH 的单规则删除和剩余类结论在数学上对应三类命题：残差类转移图上的简单圈，加上圈映射的收缩因子；或者 3-adic、2-adic 的有限状态限制（见 Prop 4.7 的手工证明，所有圈映射如 (3n+8)/8 都是收缩的）。这些都是有限模信息加线性下降，不涉及 D|c 的算术，所以不会塌缩到 D|c。代价是它们原则上只能排除“局部可见”的轨道模式。
   - 判断标准：任何旨在证明 T 的证书，必须在 T′ 上失败。按上面第 3 点，就是在 3x−1 的 5-循环 (5,7,10) 上失败，同时也要排除 17-循环。可以用这一点快速筛查新的证书构造。

### Gaps
- 文献中没有人明确讨论“T 的证书对 3x−1 的 T′ 必须失败”，也没有做过 T′ 的对照实验。我只找到 App. C.2 关于 d<c 的一般性评论。上面的第 1、3、4 点是我自己的推导，第 1 点有本地模拟支持。
- 我没有逐一检查 Table 1 中 11 个单规则删除结论的 3x−1 类比是否成立。它们对应“避开某个模式”的轨道命题，需要逐条在 T′ 上验证。
