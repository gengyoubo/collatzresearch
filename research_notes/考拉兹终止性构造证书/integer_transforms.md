# 整数结构变换（表示变换 / 共轭）与 3x+1 终止性

记号：T(x)=(3x+1)/2（x 奇），x/2（x 偶）。周期字 w（长 L，含 a 个 1）的循环方程 (2^L−3^a)·x = c(w)，D:=2^L−3^a。
评判每个变换的三条“必须被使用”的特征：(i) 序 / 阿基米德大小；(ii) 具体常数 a=3, c=1；(iii) 正性。
反例集：3x+1 在负整数上有循环 −1, −5, −17；3x+5、3x−1 在正整数上有非平凡循环。

## Q1. 2-adic 共轭 Φ、奇偶向量映射 Q_∞、Bernstein–Lagarias、Monks–Yazinski：它们让什么可见，为何丢失阿基米德信息

### Takeaway
2-adic 共轭把 T 精确变成移位 S，但这一变换对所有 3x+k（k 奇）是**同一个**图像（Q(x)=kx 把 T 共轭为 T_{3,k}），因此它天然对 c 盲；周期轨道在此图像中就是“周期奇偶字的 Φ 值是有理数”，整数性问题恰好就是 D | c。凡是 2-adic 共轭层面的命题（周期性猜想等）至多能处理“无发散轨道”，并且是对全体 k≡±1 (mod 6) 一致地处理，原则上不能区分循环。

### Cited Findings
- 定义：S(x)=(x−1)/2（x 奇）, x/2（x 偶）是 2-adic 移位；存在同胚 Φ: Z_2→Z_2 使 Φ∘S∘Φ^{-1}=T，且 Φ 保 2-adic 测度，因此 T 是 Bernoulli（强混合、遍历）；加条件 Φ(0)=0 后 Φ 唯一（S 的自同构群 ≅ Z/2，非平凡元 V(x)=−1−x）。— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)
- 显式公式：Φ^{-1}(x)=Q_∞(x)=Σ_{i≥0} (T^i(x) mod 2)·2^i（奇偶向量，Lagarias 1985 给出）；Bernstein 公式：若 x=Σ_l 2^{d_l}，0≤d_1<d_2<…，则 Φ(x)= −Σ_l 3^{−l} 2^{d_l}。— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)；同式另见 [Yazinski 2011, arXiv:1102.5547](https://arxiv.org/pdf/1102.5547)
- Φ 是 solenoidal（x≡y mod 2^n ⇒ Φ(x)≡Φ(y) mod 2^n），等价于 2-adic 等距；Φ mod 2^n 诱导置换 Φ_n，其阶为 2^{n−4}（n≥6），含三条长 2^{n−4} 的“长循环”；Φ 与 Φ^{-1} 在 Z_2 上处处不可微。— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)
- 3x+1 猜想的重述：Z^+ ⊂ Φ((1/3)Z)（原文记号）；已证 Φ(Q∩Z_2) ⊂ Q∩Z_2（由 Bernstein 公式易得）。— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)
- 周期性猜想（Lagarias 1985）：Φ(Q∩Z_2)=Q∩Z_2（即 Q_∞ 把 2-adic 有理数映到有理数）。它蕴含 T 在 Z 上无发散轨道；更精确地，它**等价于**：对所有 k≡±1 (mod 6)，3x+k 函数在 Z 上无发散轨道（引自 Lagarias 1990 Cor. 2.1b）。— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)
- 关键的“对 c 盲”事实：对奇数 k，Q(x)=kx 满足 Q∘T∘Q^{-1}=T_{3,k}，故所有 3x+k 的共轭映射 Φ_{3,k} 的 mod 2^n 循环结构完全相同。— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)
- 作者自评：其关于 Φ_n 循环结构的结果“与 3x+1 猜想没有直接联系”，因为 T^k 的共轭只涉及 Φ 而不涉及 Φ^k。— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)
- 不动点猜想：Φ 的奇不动点只有 −1 与 1/3（数据检验到 n≤1000 的 1-循环）；Yazinski 证明若干 farPoint 序列“有限伪周期”，并验证任何其它奇不动点须与 −1 或 1/3 在前 100 位一致；Yazinski 还指出 Φ “似乎继承了 T 的大部分困难”。— [Yazinski 2011](https://arxiv.org/pdf/1102.5547)
- Monks–Yazinski（Discrete Math. 275 (2004) 219–236）：T 的唯一非平凡自共轭 Ω 把 x 送到奇偶向量取补的 2-adic 整数（即 Φ∘V∘Φ^{-1}）；若 Ω 把有理数映到有理数，则正整数无发散 T-轨道；并用 Ω 给出“奇偶中性”的 3x+1 猜想表述。— [Monks 摘要](https://monks.scranton.edu/files/pubs/autoconjabs.txt)；[Bernstein–Lagarias 综述性引用](https://cambridge.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13)
- Rozier：2-adic 整数与其奇偶序列一一对应；Z_2 中有任意周期的循环；奇分母有理数恰有最终周期的 2-adic 展开；最终周期序列密度为零；Z_2 是超度量空间，故另构造平面（欧氏）嵌入并给出逆变换新公式与仿射自相似性。— [Rozier, arXiv:1805.00133 (INTEGERS 19, 2019)](https://arxiv.org/html/1805.00133v6)
- 2025 年 q-类比工作提到存在保奇偶的共轭 h 使 h(1)=−3/7（说明共轭可把正循环搬到负有理数）。— [arXiv:2508.10153（搜索摘要）](https://arxiv.org/pdf/2508.10153)

### Inferences
- 周期字 w^∞ 在 Φ 下的像就是循环方程的唯一 2-adic 解 x = c(w)/D（奇偶序列↔2-adic 整数是双射，周期序列↔有理数），故“2-adic 共轭 + 整数性检验”与 D | c 是**同一个条件**，不是绕过它的途径。这与用户已有结论“方法要么对 c 盲、要么 ≡ D|c”完全吻合，而且这里是最纯粹的形式。
- 三条特征：(i) 丢失——2-adic 拓扑下 Z^+ 与 Z^− 都在 Z_2 中稠密，序不是连续的，Φ 是等距，大小信息（log|x|）不出现；(ii) 部分丢失——a=3 通过 3^{−l} 出现，但 c 被乘法共轭 x↦kx 完全吸收；(iii) 丢失——−1 是 Φ 的不动点，−5、−17 循环与 1→2→1 在 Φ 图像中地位完全对称。
- 周期性猜想 ⇔“全体 3x+k（k≡±1 mod 6）无发散”：这是 2-adic 方法所能达到的天花板形式——它对 k 一致，所以只可能解决“无发散”半个猜想，不可能解决“无非平凡循环”（3x+5 有正循环）。
- Monks–Yazinski 的“奇偶中性”表述同样只给出发散方面的蕴含。

### Gaps
- 未取到 Lagarias 1985 原文（Amer. Math. Monthly 92）和 Lagarias 1990 Cor. 2.1b 的原句；对 Monks–Yazinski 全文只看到摘要。
- “Rozier 平面嵌入能否携带阿基米德信息”未见论文给出与循环相关的定理，只知其目标是欧氏可视化。

## Q2. 混合进制 / 二进-三进表示、有限状态转换器、元胞自动机（Kari、Stérin–Woods、Yolcu–Aaronson–Heule）

### Takeaway
基 6（或二进-三进混合）表示下 ×3 与 ×3/2 是局部的（因 3|6，进位不传播），于是 Collatz 可由可逆元胞自动机 / 准元胞自动机 / 字符串重写系统精确模拟；这些表示**保留**了全部三条特征（有限支撑 = 正性，支撑宽度 ≈ log x = 大小，局部规则写死了 3 和 1），但目前能证明的只有密度/遍历型命题（依赖 log_6 3 无理）和“弱化版本”的终止；一旦推广到 2-adic/6-adic 无限构形，又回到 Q1 的有理点 = D|c 图像。

### Cited Findings
- Kari（DLT 2012，LNCS）：一维可逆元胞自动机在基 6 下乘以 3 和乘以 3/2；乘 3 的自动机稍作修改即可模拟 Collatz 函数；Mahler 的 Z-数问题对 ×3/2 自动机有自然解释。— [Turku 记录](https://research.utu.fi/converis/portal/detail/Publication/21792693?lang=en_US)
- Kari 报告细节：状态集 S={0,…,5}，0 为静止态；有限构形 x 表示数 α(x)=Σ x_i 6^{−i}，F_{×3} 满足 α(F_{×3}(x))=3α(x)；“进位不传播因为 3 整除 6”，规则是分区型的因而平凡可逆，逆为 σ^{-1}∘F_{×2}。已证定理：任意非零有限初始构形在 F_{×3} 下的轨道包含所有有限词（证明用 log_6 3 无理 ⇒ {t log_6 3} 稠密）。F_{×3/2}=σ^{-1}∘F_{×3}∘F_{×3}：有限 x 的轨道在 0 号格起包含每个词 ⇔ {ξ(3/2)^t mod 1} 稠密（ξ=α(x)）；Weyl 1916 给出几乎所有 ξ 稠密；猜想：每个非零有限构形在 F_{×3/2} 下的轨道稠密（开放）。该自动机此前由 Blanchard–Maass 1997、Rudolph 1990（与 Furstenberg ×2×3 猜想相联）、Wolfram 2002 研究过。— [Kari 报告幻灯片](https://www.ci2ma.udec.cl/disco/slides/discoKari.pdf)
- 引用 Kari 的后续论文将其方法概括为：把 Collatz 猜想和 Mahler 3/2 问题都重述为该元胞自动机时空图须满足的约束集合。— [搜索摘要（Kari 相关结果页）](https://research.utu.fi/converis/portal/detail/Publication/21792693?lang=en_US)；另见 [arXiv:2205.12724](https://arxiv.org/pdf/2205.12724v1)、[De Bruijn graphs and powers of 3/2, arXiv:1811.02254](https://arxiv.org/pdf/1811.02254)
- Stérin–Woods（RP 2020；arXiv:2007.06979 v4, 2022）：构造在方格上精确模拟 Collatz 过程的准元胞自动机 CQCA，行是二进制下的相继奇迭代，列是三进制下的迭代；由此 Collatz 过程内嵌一个把任意自然数从三进制转为二进制的算法，用 Θ(log x) 次迭代；CQCA 还计算三进制输入中 1 的个数的奇偶；推论：预测 T^i(x)（i=O(log x)）约一半的比特属于 NC¹ 但不在 AC⁰；在 2-adic 推广下，CQCA 构造 Collatz 循环，并把“循环 Collatz 猜想”编码为自然的可达性问题。— [arXiv:2007.06979](https://arxiv.org/abs/2007.06979v4)
- Yolcu–Aaronson–Heule（J. Automated Reasoning 2023；arXiv:2105.14697）：构造在混合二进-三进表示的字符串上模拟 Collatz 迭代的重写系统，证明其终止 ⇔ Collatz 猜想；先前研究的一元表示系统**不存在**自然矩阵解释（即便用 dependency pairs）的终止证明；他们用自然与 arctic 矩阵解释的极简终止证明器自动证明了猜想的若干“非平凡弱化”；未证明猜想本身。— [arXiv:2105.14697](https://arxiv.org/abs/2105.14697)；[Springer 版本](https://link.springer.com/10.1007/s10817-022-09658-8)
- 一份 2025 独立研究者预印本给出基 10 数字上 60 状态的确定性自动机模型；无同行评审、无收敛证明。— [arXiv:2506.21728](https://arxiv.org/abs/2506.21728)

### Inferences
- 这类表示是目前唯一同时**保留** (i)(ii)(iii) 的“结构变换”家族：正整数 = 左侧全 0 的有限构形；负整数 = 左尾 …555（6-adic 下 −1 的展开）或二进制 …111 尾，因而“有限支撑”在拓扑/语言层面区分了 −5、−17 循环；常数 3 与 +1 写在局部规则里，3x+5 需要不同的转换器。故它们原则上不会自动塌缩为 D|c。
- 但代价是：终止证书必须是这些系统上的良基序（重写系统的单调代数 / 矩阵解释 = 字符串上的“势函数”）。Yolcu–Aaronson–Heule 的负面结果（一元系统无自然矩阵解释证明）提示：线性/矩阵型势函数在“对字符串局部可加”的意义下太弱——这与用户尝试的 Φ(x)=H(x mod 2^k, log x) 这类“剩余类 × 尺度”势函数属同一族，可预期遇到类似的渐近障碍（参见用户粘贴内容自己的担忧）。这是推断，不是文献结论。
- 已证的正面定理（Kari 的“包含所有有限模式”）全部来自阿基米德输入 log_6 3 ∉ Q（Weyl 型稠密性），说明元胞自动机表示的确能把阿基米德信息带进组合框架——这一点正是 2-adic 共轭所缺少的。
- Stérin–Woods 的 2-adic 推广把循环猜想变成可达性问题；由 Q1，2-adic 循环 = 周期字的有理点 c(w)/D，所以该可达性问题在整数层面仍等价于 D | c 的判定（推断）。

### Gaps
- 未取得 Kari 2012 全文中 Collatz 模拟自动机的精确规则与“约束集合”形式；Bruyère、Shallit 的后续工作（自动序列 / 自动机理论下的 Collatz）本次未检索到可靠来源。
- Stérin 博士论文及关于 “1/3^n 的二进制展开 / tile assembly” 的后续文章未检索到。
- Yolcu–Aaronson–Heule 证明的具体“弱化”命题（例如 Farkas 变体、限制规则集合）本次只看到摘要，未核对原文。

## Q3. 逆树 / 前驱集方法（Applegate–Lagarias、Krasikov–Lagarias）与 Tao 2019

### Takeaway
前驱树方法对“1 的逆树”计数，用 mod 3^k 剩余类上的差分不等式给出 π_1(x) ≥ x^{0.84}；Tao 用 Syracuse 映射在 Z/3^nZ 上的分布（Syracuse 随机变量）证明几乎所有轨道（对数密度）降到任意 f(N)→∞ 以下。二者本质上都是**测度/计数**命题：密度零的例外集（包括任何非平凡循环所在的轨道）原则上不可见。

### Cited Findings
- Krasikov–Lagarias（Acta Arith. 109 (2003)；arXiv:math/0205002）：计算机辅助证明 x 以下至少 x^{0.84} 个整数的前向轨道含 1；基于 Krasikov 1989 差分不等式（k=11 的系统）。前人：Krasikov k=2 得 x^{0.43}，Wirsching k=3 得 x^{0.48}，Applegate–Lagarias 用非线性规划得 x^{0.81}。— [arXiv:math/0205002](https://arxiv.org/abs/math/0205002)；[Applegate–Lagarias, Math. Comp. 1995](https://www.ams.org/mcom/1995-64-209/S0025-5718-1995-1270613-2/)
- 一份 2026 年未审稿预印本声称把指数提高到 x^{0.90}，未核实。— [arXiv:2608.27617（搜索列表）](https://arxiv.org/pdf/2608.27617)
- Tao（Forum Math. Pi 10 (2022) e12；arXiv:1909.03562）：对任意 f(N)→∞，对数密度意义下几乎所有 N 满足 Colmin(N) < f(N)；使用每步恰乘一次 3 的 Syracuse 映射；Syr^n(N) mod 3^n 的分布由“Syracuse 随机变量”（由 i.i.d. 几何变量构造）在 Z/3^nZ 上刻画，其在每层并非均匀，但在 3-adic 细尺度上趋于均匀；论证归结为一阶通过随机变量的稳定性，进而归结为 Z/3^nZ 上斜随机游走特征函数的高频估计；Tao 认为“几乎所有 N 的 Colmin(N) 有界”可能几乎和完整猜想一样难。早期：Terras/Everett 证 Colmin(N)<N 几乎处处，Allouche、Korec 改进指数。— [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562)；[Forum Math. Pi 版本](https://cambridge.org/core/services/aop-cambridge-core/content/view/1008CC2DF91AF87F66D190C5E01C907F/S2050508622000087a.pdf/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values.pdf)
- Gonçalves–Greenfeld–Madrid 把 Tao 的结论推广到一类 Collatz 型映射（在 p、q 的适当条件下几乎所有轨道达到几乎有界值）。— [arXiv:2111.06170](https://arxiv.org/abs/2111.06170)

### Inferences
- Tao 的“结构变换”是：正整数 → 3-adic 残差（mod 3^n）+ 几何分布的 2-adic 赋值序列；它保留了大小（通过一阶通过时间和 log 尺度）和 a=3，但只在测度意义下使用；由于有限个循环的轨道集合对数密度为零，这一框架**结构上**无法排除非平凡循环，也无法给出所有轨道。它对 c 的依赖仅通过 mod 3^n 的仿射常数，而 3x+k（3∤k）在 mod 3^n 上同样均匀化——推断其方法对 3x+5 同样成立，而 3x+5 有正循环，所以它必然对“循环”盲（推断，未在原文中核实 Tao 对 3x+k 的明确评述）。
- 前驱树计数只统计 1 所在连通分支；即使下界达到 x^{1−ε} 也不能排除另一分支（另一循环或发散轨道）的存在。差分不等式的系数由 mod 3 结构决定，对 3x+k 的 1 的分支同样可写（推断）。

### Gaps
- 未核实 Tao 原文是否明确讨论 3x+k 推广或负整数；Gonçalves–Greenfeld–Madrid 的精确条件未取全文。

## Q4. Mahler Z-数、(3/2)^n mod 1（Flatto、Dubickas）与 Collatz 的联系

### Takeaway
联系主要是“同一个乘以 3/2 的动力系统”：Kari 证明 ×3/2 元胞自动机的轨道稠密性 ⇔ {ξ(3/2)^t} 稠密；Collatz 每步就是 ×3/2（加小扰动）或 ÷2。Flatto–Lagarias–Pollington 给出 (3/2)^n 小数部分聚点不能集中在长度 <1/3 的区间。这些是阿基米德/丢番图信息的典型来源，但目前没有把它们转化为 Collatz 结论的定理。

### Cited Findings
- Flatto–Lagarias–Pollington（Acta Arith. 70 (1995) 125–147）：任何包含 frac((3/2)^n) 的除有限个外所有聚点的 [0,1] 子区间长度 ≥ 1/3。— [MathWorld: Power Fractional Parts](https://mathworld.wolfram.com/PowerFractionalParts.html)；[Wikipedia: Mahler's 3/2 problem](https://Www.wikipedia.org/wiki/Mahler%27s_3/2_problem)
- (3/2)^n mod 1 是否等分布仍开放；2018 年数值研究支持等分布。— [arXiv:1806.03559](https://www.arxiv.org/pdf/1806.03559)
- Kari：×3/2 自动机时空图与 Z-数问题的等价（见 Q2）。— [Kari 幻灯片](https://www.ci2ma.udec.cl/disco/slides/discoKari.pdf)
- 有工作研究“有理数幂的扰动序列收敛及其在 Syracuse 问题中的应用”。— [arXiv:2205.12724](https://arxiv.org/pdf/2205.12724)

### Inferences
- 在用户的循环方程里，|D| = |2^L − 3^a| 的下界（Baker 型线性形式下界）正是这里的阿基米德/丢番图输入；Z-数和 (3/2)^n 分布属于同一类型的“2 与 3 的乘法独立性”，因此若要构造真正使用 (i) 的证书，应在这一层面引入信息，而非 2-adic 层面。

### Gaps
- 未找到可靠来源给出 Dubickas 关于 (3/2)^n 或 Z-数与 Collatz 直接联系的具体定理；FLP 原文未取得。

## Q5. Conway 推广、不可判定性（Kurtz–Simon）及其对“一致”结构变换方法的含义

### Takeaway
广义 Collatz 映射（分段仿射、模 m）可模拟任意计算（Conway 1972 / FRACTRAN），其全局收敛问题是 Π_2^0-完全的（Kurtz–Simon 2007）。因此任何对全体广义 Collatz 映射一致有效且可机械检验的证书方法都不可能完备；成功的方法必须使用 3x+1 的特定性质。

### Cited Findings
- Conway：不存在算法，对给定广义 Collatz 函数 g(n)=a_i n+b_i（n≡i mod m）判定相应问题；FRACTRAN 是 Turing 完备的，其动机就是证明广义 Collatz 问题不可判定。— [Undecidable problems: a sampler, arXiv:1204.0299](https://arxiv.org/pdf/1204.0299)；[OSU FRACTRAN 讲稿](https://math.osu.edu/sites/math.osu.edu/files/What_is_2018_FRACTRAN.pdf)
- Kurtz–Simon “The Undecidability of the Generalized Collatz Problem”（TAMC 2007）；广义 Collatz 问题（对所有 x>0 是否存在 i 使迭代到达指定条件）为 Π_2^0-完全；FRACTRAN 程序是 Collatz 函数的真子类。— [researchr: KurtzS07](https://researchr.org/publication/KurtzS07)；[Complexity of Fractran and Productivity, arXiv:0903.4366](https://arxiv.org/pdf/0903.4366)
- 3n+1 是固定实例，Conway 结果不直接蕴含 Collatz 猜想不可判定。— [arXiv:1204.0299](https://arxiv.org/pdf/1204.0299)
- 2026 年 ICALP 论文：一元线性约束循环终止在多项式时间可判定，前提是一个关于广义 Collatz 序列的长期猜想成立。— [Carelli, arXiv:2605.15094](https://arxiv.org/abs/2605.15094)；[CISPA 记录](https://cispa.de/en/research/publications/213259-loop-termination-and-generalized-collatz-sequences)

### Inferences
- 对用户路线的含义：形如“对每个剩余类 r mod 2^k 选一个尺度函数 G_r(log x)，再检查有限个不等式”的证书若对所有仿射分段映射一致适用且可判定，就不可能对所有收敛映射都存在（否则 Π_2^0-完全问题变为 Σ_1 可半判定）。这不否定 3x+1 的特定证书存在，但说明证书**存在性**本身必须依赖 3 与 1 的特殊算术（例如 c=1 带来的正循环缺失），而不是仅依赖表示的形状。
- 结合 Q1：“一致”方法的最自然候选——2-adic 共轭——对 k 一致，正好落入这种无法区分的情形。

### Gaps
- Kurtz–Simon 原文定理措辞未直接取得，Π_2^0-完全的归属来自二手引用。

## Q6. 2024–2026 新进展（新共轭/表示、证书化重述、Lean/Coq 形式化）

### Takeaway
未发现经同行评审、给出新共轭或新证书框架并实质推进终止性的 2024–2026 工作；同期大量 Lean “形式化证明”为自出版且存在公理或错误。可靠的近期相关工作是 Collatz 与循环终止判定的联系（ICALP 2026）以及 Rozier 2025 年修订。

### Cited Findings
- Laurore 声称“无非平凡循环”（Adv. Pure Math. 2025），Kevin Buzzard 在 Lean Zulip 指出其中有错误。— [Lean Zulip 存档](https://leanprover-community.github.io/archive/stream/113489-new-members/topic/No.20non-trivial.20cycles.20exist.20in.20the.20Collatz.20conjecture.html)
- Zenodo 上的 Lean 4 “Collatz 形式化”（2636 行，215 定理，2 条公理，0 sorry）仍依赖两条公理；另一个 exit-layer 形式化的作者自承 “m_p 在 2p+1 步到 1” 并非新数学。— [Zenodo 18764730](https://zenodo.org/records/18764730)；[DEV 文章](https://dev.to/fc0web/paper-158-v02-the-collatz-exit-layer-zero-sorry-lean-4-formalization-of-mp-4p-13-and-an-77m)
- arXiv:2611.11641 报告广义 Syracuse 动力学全纯扩张的 20 条 Lean 4 形式化定理（解析重述，非终止证明）。— [arXiv:2611.11641](https://arxiv.org/pdf/2611.11641)
- 2026 年 “Up or down at every integer: Collatz-type maps of arbitrary sets and the up-down graph” 出现在检索中（内容未核实）。— [arXiv:2611.20344](https://arxiv.org/pdf/2611.20344)
- 2026 年人机协作探索 Collatz 动力学的预印本。— [arXiv:2603.11066](https://arxiv.org/pdf/2603.11066)
- Rozier 的奇偶序列论文 v6（2025 年 2 月）。— [arXiv:1805.00133v6](https://arxiv.org/html/1805.00133v6)

### Inferences
- 截至本次检索，“证书导向”的严肃路线仍是 Yolcu–Aaronson–Heule 的重写终止框架（2021–2023）；它是唯一把终止性直接等价于可机械搜索证书（单调代数/矩阵解释）的形式，并保留了 (i)(ii)(iii)。

### Gaps
- 未系统检索 arXiv cs.FL / cs.LO 2024–2026 中“Collatz transducer”关键词；Coq/Isabelle 形式化未检索。
- 用户记忆提到“2026 年末 RH/ERH/abc 有 Lean 证明”，本次未检索与 Collatz 相关的同类声明。

## Q7. 汇总：各变换是否保留 (i) 序/大小，(ii) 常数 a=3、c=1，(iii) 正性

### Takeaway
只有“有限数字串”类表示（基 6 元胞自动机、二进-三进重写系统、CQCA 在 N 上）同时保留三者；2-adic 共轭、奇偶向量、自共轭 Ω 丢失 (i)(iii) 且通过 x↦kx 丢失 c；Tao/前驱树保留 (i)(ii) 但只在密度意义下，因此对循环盲；不可判定性说明证书必须利用实例特定的算术。

### Cited Findings
- x↦kx 共轭 T 与 T_{3,k}（c 的丢失）— [Bernstein–Lagarias 1996](https://websites.umich.edu/~lagarias//doc/bernstein.pdf)
- 基 6 中 ×3 局部、有限构形对应基 6 有限展开的数（正性 = 有限支撑）— [Kari 幻灯片](https://www.ci2ma.udec.cl/disco/slides/discoKari.pdf)
- 重写系统终止 ⇔ Collatz（只编码正整数）— [arXiv:2105.14697](https://arxiv.org/abs/2105.14697)
- Tao 结论是对数密度意义下 — [arXiv:1909.03562](https://arxiv.org/pdf/1909.03562)

### Inferences
| 变换 | (i) 序/大小 | (ii) a=3 | (ii) c=1 | (iii) 正性 | 已知成果 | 与 D\|c 的关系 |
|---|---|---|---|---|---|---|
| 2-adic 共轭 Φ / Q_∞ | 丢失（等距，Z^± 稠密） | 保留（3^{−l}） | 丢失（x↦kx 共轭） | 丢失（−1 为不动点） | Bernoulli、Φ_n 阶 2^{n−4}、周期性猜想⇔全体 3x+k 无发散 | 周期点 = c(w)/D，整数性即 D\|c |
| 自共轭 Ω（取补） | 丢失 | 保留 | 丢失 | 丢失 | Ω(Q)⊂Q ⇒ 无发散 | 同上 |
| Rozier 平面嵌入 | 试图恢复欧氏结构 | 保留 | 未知 | 未知 | 逆变换公式、仿射自相似 | 未知 |
| 基 6 可逆 CA（Kari） | 保留（支撑宽度 ~ log_6 x，log_6 3 无理） | 保留 | 保留（局部规则） | 保留（有限支撑 vs …555 尾） | 任意有限模式出现；×3/2 稠密 ⇔ Z-数型问题 | 有限构形层面不塌缩；推广到无限构形即回 2/6-adic |
| CQCA（Stérin–Woods） | 保留 | 保留 | 保留 | 保留（N 上） | 三进→二进转换 Θ(log x)、NC¹∖AC⁰ | 2-adic 推广把循环猜想变可达性，即 D\|c |
| 二进-三进重写（YAH） | 保留 | 保留 | 保留 | 保留（只编码正数） | 终止⇔Collatz；弱化版自动证明；一元系统无自然矩阵解释 | 不塌缩，但证书 = 良基单调代数，难度全部转移到证书搜索 |
| 前驱树 / 差分不等式 | 计数意义保留 | 保留（mod 3 结构） | 仅通过剩余类 | 正整数上 | π_1(x) ≥ x^{0.84} | 只看 1 的分支，看不到其它循环 |
| Tao：Syracuse 随机变量 / 3-adic | 保留（测度意义） | 保留 | 推测对 3∤k 一致 | 正整数上 | 几乎所有轨道 Colmin<f(N) | 密度零例外不可见，对循环盲 |
| Conway/FRACTRAN 一致框架 | — | — | — | — | Π_2^0-完全 | 一致证书方法不可能完备 |

- 对用户 G 系列势函数 Φ(x)=H(x mod 2^k, log x) 的启示：该形式在结构上是“2-adic 有限精度 × 阿基米德尺度”的乘积型势函数。它的 x mod 2^k 部分恰是 solenoidal 的 Φ_k 所在层（对 c 盲），log x 部分提供 (i)；但正性 (iii) 与 c 只能通过 G_r 的具体选取间接进入。由于 −5、−17 循环在 |x| 尺度上同样有界、mod 2^k 同样周期，任何仅依赖 (|x| 的对数, x mod 2^k) 且在 Z∖{0} 上对称定义的势函数都无法排除负循环；必须显式使用 sign(x) 或 c 的数值。这是推断。

### Gaps
- 没有找到文献系统地讨论“哪些表示保留正性/c”这一分类；上表的分类是基于各原始定义的推断。
