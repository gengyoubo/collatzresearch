# 跨层恒等式文献调研：实数尺度 × 局部数位 × 分母素因子（截至 2026-12）

背景映射（供报告撰写者参考）：Collatz 周期点 x = c(w)/D，D = 2^S − 3^K。
- 实数层：Λ、舍入预测器 ↔ 文献中的锯齿函数 ((x)) = x − ⌊x⌋ − 1/2、分数部分 {x}、地板和 Σ⌊·⌋；
- 局部层：2-/3-进数位、mod 6 奇偶位 ↔ 文献中的 b 进数位、进位（Kummer）、数位和 s_p(n)；
- 分母层：p | D ↔ 文献中的 Dedekind 和 s(h,k) 的模 k、Dirichlet 特征 mod p、类数 h(−p)、Fermat 商 q_p(2)。

## 问题一：Dedekind 和、互反律、连分数与类数（"三层合一"的经典模板）

### Takeaway
Dedekind 和 s(h,k) = Σ((n/k))((hn/k)) 本身就是"锯齿（实数层）× 模 k（分母层）"的对象；互反律把 s(h,k)+s(k,h) 化为纯实数尺度量 (h/k + k/h + 1/(hk))/12 − 1/4，Barkan–Hickerson–Knuth 公式再把它化为连分数部分商的交错和（"数位"层），而 Σχ(n)s(n,p) 给出类数平方——这是最成熟的三层恒等式模板。

### Cited Findings
- 定义：((x)) = x − ⌊x⌋ − 1/2（x 非整数），否则为 0；s(b,c) = Σ_{n=1}^{c−1} ((n/c))((bn/c))；余切形式 s(b,c) = (1/4c) Σ cot(πn/c)cot(πnb/c)。— [Wikipedia: Dedekind sum](https://en.wikipedia.org/wiki/Dedekind_sum)
- 互反律（已证）：gcd(b,c)=1 时 s(b,c)+s(c,b) = (1/12)(b/c + 1/(bc) + c/b) − 1/4；Dedekind 为表达 η 函数的模变换而引入。Rademacher 三项推广：D(a,b;c)+D(b,c;a)+D(c,a;b) = (a²+b²+c²)/(12abc) − 1/4，且当 (a,b,c) 为 Markov 三元组时为 0。标准参考：Rademacher–Grosswald《Dedekind Sums》(1972)，Hirzebruch–Zagier (1974)，Knuth TAOCP 卷2 (1981)，Beck–Robins 第8章。— [Wikipedia: Dedekind sum](https://en.wikipedia.org/wiki/Dedekind_sum)
- Barkan–Hickerson–Knuth 公式（已证，Barkan 1977 C.R. Acad. Sci.；Hickerson 1977 J. Reine Angew. Math.；Knuth 中隐含）：s(h,k) 等于 h/k 连分数部分商的交错和加一个依赖于长度奇偶的修正项 [(s_k+t_{k−1})/t_k − 3 或 (s_k − t_{k−1})/t_k]；不同文献正负号与规范不一致，使用前须核对。Hall–Huxley (Acta Arith. 1993) 给出直接证明并顺带推出互反律。— [Girstmair arXiv:1304.4716](https://ar5iv.arxiv.org/html/1304.4716)；[Hall–Huxley PDF](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hallhuxl.pdf)；[Lägeler arXiv:2203.09834](https://ar5iv.labs.arxiv.org/html/2203.09834)
- Dedekind 和与类数（已证）：虚二次域判别式 −D、奇本原特征 χ_K，有 h_K = (w_K²/4) Σ_{(n,D)=1} χ_K(n) s(n,D)（Berndt–Evans 1977；Goldstein–Razar 1976）；对奇本原 χ mod f，|L(1,χ)|² = (π²/f) Σ χ(n)s(n,f)。— [Louboutin arXiv:2303.14000](https://ar5iv.labs.arxiv.org/html/2303.14000)
- **子群上的 Dedekind 和（与 Collatz 最相关的形式）**：p ≡ 3 (mod 4)，H₂ 为 (Z/p)^× 中指数 2 子群（二次剩余），S(H,p) := Σ_{h∈H} s(h,p)，则 h(−p)² = 2·S(H₂,p)；且 Σ_{c} s(c,p) = 0（对全群求和）。— [Louboutin arXiv:2303.14000](https://ar5iv.labs.arxiv.org/html/2303.14000)
- Louboutin–Munsch：对素导子 p、在奇数阶 d 子群 H 上平凡的奇本原特征 χ，|L(1,χ)|² 的均值 ~ (π²/6)∏_{q|d₀}(1−1/q²)（d ≪ log p / log log p），并由此得到子群 Dedekind 和的新估计与相对类数上界。— [arXiv:2205.01024](https://arxiv.org/abs/2205.01024)
- Hirzebruch / Zagier 连分数类数公式（已证，带假设）：p ≡ 3 (mod 4) 素数且 h(p)=1，√p = [a₀; a₁,…,a_{2t}] 周期，则 Σ(−1)^{n+1}a_n = 3h(−p)；Zagier 负连分数版本 h(−p) = (1/3)Σ(b_i − 3)。一般情形下 h(−p) ≡ h(p)m(p) (mod 16)（解决 Guy 猜想）。— [arXiv:1407.3261](https://ar5iv.labs.arxiv.org/html/1407.3261)；[arXiv:1403.3946](https://arxiv.org/pdf/1403.3946)
- 新进展（2026-12）：Lägeler 证明 Girstmair 猜想——若 12s(d,c) = k/q 既约，则 k 仅受由 q 决定的 mod 3 与 mod 8 同余约束，别无其他限制。— [arXiv:2612.03767](https://arxiv.org/abs/2612.03767)（2026-12-02 提交，尚未经同行评审）
- Girstmair：每个 0 ≤ r < 1 的有理数都是某 Dedekind 和的分数部分。— [arXiv:1310.1253](https://ar5iv.arxiv.org/html/1310.1253)

### Inferences
- 子群求和的一般机制（由标准正交性推得，非引文原文）：对素数 p 与非平凡 χ，B_{1,χ} = Σ_a χ(a)((a/p))，故 ((a/p)) = (1/(p−1)) Σ_{χ 奇} χ̄(a) B_{1,χ}。于是对子群 H ⊂ (Z/p)^×：
  Σ_{h∈H} ((ah/p)) = (|H|/(p−1)) Σ_{χ 奇, χ|_H = 1} χ̄(a) B_{1,χ}。
  若 −1 ∈ H 则恒为 0；若 −1 ∉ H（如 p ≡ 3 mod 4 且 2 为二次剩余），该和是 H 的固定域（虚阿贝尔域）"相对类数分量"的线性组合。这正是"⟨2⟩ 轨道上锯齿和 = 类数型不变量"的精确模板。
- 对 Collatz：p | D 时，周期点 x_t mod p 由仿射映射 x ↦ x/2、x ↦ (3x+1)/2 生成，**不是**纯乘法轨道；要套用上式需先通过"去仿射"（利用 c(w) 的显式和式展开）把每一项写成 Σ 3^i 2^{j}/D 的线性组合，再对每个单项用子群和。单项 3^i2^j/p 的锯齿值之和可以落入 ⟨2,3⟩ ⊂ (Z/p)^× 上的子群和——但 ((·)) 非加性（((x+y)) = ((x))+((y)) − 进位修正），所以跨层恒等式的关键缺口就是这个"进位修正项"，它正是局部数位层的量。
- s(h,k) 的互反律 ↔ 连分数 ↔ 类数 链条，对 D = 2^S − 3^K 的天然对应物是 S/K 的连分数（log₂3 的渐近分数）；可考虑 s(2^S, 3^K) 或 s(3^K, 2^S)（模互素）的互反律：s(2^S,3^K) + s(3^K,2^S) = (2^S/3^K + 3^K/2^S + 2^{−S}3^{−K})/12 − 1/4，其中 2^S/3^K = 1 + D/3^K 恰是"实数尺度 Λ"量。这是一个可直接检验的候选。

### Gaps
- 未找到 Girstmair 专门研究"⟨2⟩ 上 Dedekind 和"的论文；子群和的系统结果主要在 Louboutin(–Munsch) 名下。
- 未取得 Rademacher–Grosswald 原书与 Barkan/Hickerson 原文；BHK 公式的确切符号规范需对照原文。

## 问题二：Legendre、Kummer、Lucas 与"两进制数位 + 大小"定理（Senge–Straus、Stewart、Bugeaud–Kaneko）

### Takeaway
Legendre 公式 v_p(n!) = (n − s_p(n))/(p−1) 是最简单的"素因子 = (大小 − 数位和)/常数"恒等式；Kummer 定理把 v_p(C(n,m)) 等同于 p 进进位数。Stewart (1980) 与 Bugeaud–Kaneko 则给出不等式级别的"数位少 ∧ 素因子小 ⟹ 数小"定理，均依赖 Baker 线性形式（有效但常数巨大）。

### Cited Findings
- Legendre：v_p(n!) = Σ_{i≥1}⌊n/p^i⌋ = (n − s_p(n))/(p−1)，s_p 为 p 进数位和。— [Wikipedia: Legendre's formula](https://en.wikipedia.org/wiki/Legendre%27s_formula)
- Kummer：v_p(C(n,m)) = m 与 n−m 在 p 进制相加时的进位次数。— [Wikipedia: Kummer's theorem](https://en.wikipedia.org/wiki/Kummer%27s_theorem)
- Lucas 型推广：Davis–Webb 的素数幂 Lucas 定理；Hirsh (2025) 用"伪数位"给出另一形式。— [arXiv:2502.19427](https://www.arxiv.org/abs/2502.19427)
- Senge–Straus（1971/1973，*PV-numbers and sets of multiplicity*，Period. Math. Hungar. 3）：a^n 在 b 进制中非零数位个数 → ∞ 当且仅当 log a/log b 无理；等价地，在两个乘法无关底下数位和都有界的整数只有有限多个。不同二手文献给出的年份（1970/1971/1973）不一致。— [arXiv:1605.02839](https://arxiv.org/pdf/1605.02839)；[arXiv:2105.11173](https://arxiv.org/pdf/2105.11173)
- Stewart 1980（*On the representation of an integer in two different bases*, J. Reine Angew. Math. 319, 63–72，已证、有效）：(i) log a/log b 无理时 c_b(a^n) > log n/(log log n + C) − 1（n > 4，C 仅依赖 a,b）；(ii) 对乘法无关的 b, b′，n 充分大时，n 在 b 进与 b′ 进中非零数位个数之和 > (log log n)/(2 log log log n)。证明用 Baker 复对数线性形式。二手文献所引常数（−1 与 −3）不一致，需核对原文。— [arXiv:2105.11173](https://arxiv.org/pdf/2105.11173)；[Bugeaud–Kaneko PDF](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf)
- Bugeaud–Kaneko《On the digital representation of smooth numbers》（已证、有效）：b 进制有 k 个非零数位、不被 b 整除的充分大 n 满足 log log n / k ≤ c + log k + ω(n)(C + log log P[n]) + log log(k log P[n])；即"最大素因子 P[n] 与非零数位个数不能同时小"。证明结合复与 p 进对数线性形式（新意在于对 b 的素因子 p 用 p 进线性形式）。早先 Bugeaud 等用 Schmidt 子空间定理证明 P[u_j^{(k)}] → ∞（无效）。— [Bugeaud–Kaneko PDF](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf)；[arXiv:1704.00432](https://arxiv.org/pdf/1704.00432)
- 2 与 3 进数位和碰撞、3^n 的二进表示等近期工作：— [arXiv:2105.11173](https://arxiv.org/pdf/2105.11173)；[arXiv:2608.23017](https://arxiv.org/pdf/2608.23017)
- S-单位/线性递推的 S-部分（Bugeaud–Evertse 方向；Pethő–Tichy《S-unit equations, linear recurrences and digit expansions》1993）。— [arXiv:2004.06988](https://arxiv.org/pdf/2004.06988)；[Publ. Math. Debrecen](https://publi.math.unideb.hu/load_doc.php?p=70&t=pap)

### Inferences
- c(w) = Σ_{i} 3^{K−1−i}2^{s_i} 恰是 K 个 {2,3}-S-单位之和：在"混合底"意义下只有 K 个非零"数位"。Stewart/Bugeaud–Kaneko 型结果的 Collatz 版本应为："K 项 {2,3}-单位和若被大 D 整除，则……"，但这类 Baker 方法只给出 log log 级界，远不足以排除周期（与已知 Simons–de Weger 方法同级）。
- Legendre 公式的结构 (大小 − 数位和)/(p−1) = 素因子指数，提示一个类比：对 c(w) 的 2 进加法，"进位总数 = (Σ 项的 2 进数位和 − c(w) 的 2 进数位和)"（Kummer 型多项加法进位恒等式：s_2(a)+s_2(b) − s_2(a+b) = 进位数，可推广到多项）。这是把"局部 2 进数位"层与"实数大小"层连接的精确恒等式，可作为跨层恒等式的局部分量。

### Gaps
- 未找到"多项 S-单位和的 Kummer 进位定理"的现成文献；Pethő–Tichy 原文主结果未读到。
- Stewart 关于 P[2^S − 3^K] → ∞ 的有效下界（分母素因子层）本次未取得一手来源，需另查。

## 问题三：⟨b⟩ 上的分数部分、1/p 的数位、类数与 Fermat 商

### Takeaway
"1/p 的 b 进数位 c_j = b{b^{j−1}/p} − {b^j/p}"是把分母 p、局部数位和实数分数部分放进一个公式的最直接模板；Girstmair 系列结果把数位和、交错和、方差分别化为 h(−p)、B_{1,χ}、Dedekind 和。Fermat 商 q_p(2) 侧有 Eisenstein/Lerch/Glaisher 地板和同余。

### Cited Findings
- Dirichlet（已证）：p ≡ 3 (mod 4) 时 Σ_{n<p/2}(n/p) = (2 − (2/p))h(−p)；p ≡ 1 (mod 4) 时为 0。— [arXiv:1911.10634](https://arxiv.org/pdf/1911.10634)；[OEIS A002143](https://oeis.org/A002143)
- Jacobi：p ≡ 3 (mod 4)、p ≠ 3 时 h(−p) = −(1/p)Σ_{j=1}^{p−1} j(j/p)；Dirichlet 一般式 h = −w/(2|d|)Σ j(d/j)。Chamberland–Dilcher (2025) 把 Bouniakowski 地板和 Σ_{j≤n/4}⌊√(jn)⌋ − (n²−1)/12 在 n = p, 2p, 4p 上化为 h(−p)（如 p≡3 mod 4 时 f(p) = (1 − p − 2h(−p))/4）。— [arXiv:2510.04387](https://arxiv.org/html/2510.04387v1)
- Girstmair 1994（Acta Arith. 67, 381–386 等两篇）：p ≡ 3 (mod 4)、p ≥ 7，1/p 的 g 进展开的数位交错和 = (g+1)h(−p)（在 g 为原根等条件下）；Murty–Thangadurai 推广到 ord_p(g) = (p−1)/r，前 (p−1)/r 个数位之和用 B_{1,χ} 表示。— [arXiv:1609.01147](https://arxiv.org/pdf/1609.01147)；[Murty–Thangadurai（原链接已重定向）](https://mast.queensu.ca/~murty/Murty-Thanga-AMS.pdf)
- Girstmair《On the variance of the digits of 1/p》(arXiv 2601.08416，2026)：数位 c_j = θ_b(b^{j−1})，θ_b(k) = (b(k)_p − (bk)_p)/p；q = p−1 时方差 σ² = 2b·s(p,b)/(p−1) + (b−1)(bp − 3b + p + 3)/(12(p−1))（Girstmair 1997）；q = (p−1)/2、p ≡ 3 (mod 4) 时 σ² = T(b,p) − (b−1)²h(−p)²/(p−1)²，均值 m = (b−1)/2 − (b−1)h(−p)/(p−1)；p ≡ 1 (mod 4) 时涉及 B_{χψ}B_{ψ̄} 乘积。注意出现的是 s(p,b)（模 b 而非模 p 的 Dedekind 和）——互反律在此起作用。— [arXiv:2601.08416](https://arxiv.org/html/2601.08416v2)
- Fermat 商：Eisenstein (1850) 2q_p(2) ≡ −s_p(0,2) (mod p)（倒数块和）；Lerch (1905) N·q_p(N) ≡ Σ_{k=1}^{N−1} k·s(k,N)；Skula–Dobson–Ichimura 推广 (N+1)q_p(2) ≡ −Σ_{0≤j<N/2} s_p(2j,2N)；Glaisher q_p(2) ≡ −(1/2)Σ 2^j/j (mod p)。Dilcher–Skula (2011) 有大量同类结果。— [Dobson arXiv:1103.3907](https://ar5iv.arxiv.org/html/1103.3907)；[Wikipedia: Fermat quotient](https://en.wikipedia.org/wiki/Fermat_quotient)
- 已知 Wieferich 素数（底 2）仅 1093、3511（Wikipedia 2023 快照，未复核更新）。— [Wikipedia: Wieferich prime](https://Www.Wikipedia.org/wiki/Wieferich_prime)

### Inferences
- 数位公式 c_j = b{b^{j−1}/p} − {b^j/p} 求和望远镜化为 Σc_j = (b−1)Σ_{x∈⟨b⟩}{x/p}，即"局部数位和 = (b−1)×子群上分数部分之和 = 类数型量"。Collatz 的对应物：周期点 x = c/D 的 2 进展开（D 奇）是纯周期的，其数位由 {2^j c/D} 决定，周期 = ord_D(2) 的因子；而 x 的 **奇偶位 = 2 进最低位**，故"周期点的奇偶序列 w"与"c/D 在 ⟨2⟩ 下分数部分的 floor"之间有 Girstmair 型等式。这可能是"实数尺度 × 局部数位 × p | D"新恒等式的最佳出发点（推论，需验证）。
- 由于 x_t = c_t/D 自身也在周期中，"2 进数位 = 奇偶位"给出 Σ_t ⌊2·{2^{?}c/D}⌋ 型和等于奇步数 K——这一恒等式对整数和有理（3x+d / 负数）周期都成立，故按记忆中的"负周期障碍"它不会单独排除周期，需叠加 p | D 的特征分解（B_{1,χ}）才可能产生新约束。

### Gaps
- Girstmair 1994 原文与 Murty–Thangadurai 全文未能读取（链接重定向），定理确切条件来自二手转述。
- 未找到 Agoh–Dilcher–Skula 三人合著且以 Σ⌊2j/p⌋ 表示 q_p(2) 的精确出处。

## 问题四：Collatz 文献中是否用过 Dedekind 和、类数、Fermat 商或 Stewart 型数位结果

### Takeaway
未发现任何把 Collatz 周期与 Dedekind 和、类数、Fermat 商或 Stewart/Senge–Straus 数位定理联系起来的文献；现有周期文献用的是 Baker 线性形式（Steiner、Rozier、Belaga–Mignotte、Simons–de Weger）和 Lagarias 的有理周期框架。

### Cited Findings
- Lagarias 3x+1 注释书目（第一部分）中相关条目：Steiner (1978) 用 Baker 方法证明唯一的"1-circuit"是 {1,2}，基于 Davison 方程 (2^{k+l} − 3^k)h = 2^l − 1；Rozier (1990) 用 |log3/log2 − p/q| > q^{−15} 简化；Belaga–Mignotte (1999) 用 Baker–Wüstholz 证明 3x+d 中含至多 k 个奇数的周期数 ≤ d·k^c（c 有效）。全文检索 "Dedekind / class number / Fermat quotient / Wieferich / Stewart / Straus / digit sum" 无命中。— [Lagarias arXiv:math/0309224](https://arxiv.org/pdf/math/0309224)
- Lagarias 的有理延拓：周期中的有理元素形如 Σ3^i2^{a_i}/(2^m − 3^l)。— [arXiv:2602.05732](https://arxiv.org/pdf/2602.05732)
- 有理周期 p 进数位模式：广义 3x+1 有理周期项的整线性组合可解释其 p 进表示中的某些数位模式（2023）。— [arXiv:2307.11990](https://arxiv.org/pdf/2307.11990)
- 3n+c 周期与 Collatz 周期的对应。— [arXiv:2101.04067](https://arxiv.org/pdf/2101.04067)
- "2 模 y 的乘法阶决定周期参数"仅见于 Reddit 非正式帖子，非文献。— [Reddit r/Collatz](https://cal1.lr.ggtyler.dev/r/Collatz/comments/1jwwfsl/cycles_through_the_lense_of_the_q_function)

### Inferences
- 用 Dedekind 和/子群类数和研究 2^S − 3^K 周期似乎是空白方向（在检索范围内），既是机会也意味着没有现成引理可用。
- 任何此类恒等式应先在 −5、−17 负周期及 3x+d 周期上测试（同一 D 型分母，均满足所有局部+实数条件），以判断它是否真正"看见" p | D 层。

### Gaps
- Lagarias 书目第二部分（math/0608208）及 2010 后文献未检索；Wirsching、Eliahou、Hercher 等的周期论文中是否用到 ord_D(2) 未核实。
- Stewart (1977/1980) 关于 2^n − 3^m 最大素因子的有效下界未取得一手来源。
