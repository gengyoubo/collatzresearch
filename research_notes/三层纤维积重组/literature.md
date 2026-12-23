# 纤维积 / 拉回与局部—整体粘合：为 Collatz 循环"三层纤维积"方案准备的文献背景

（检索日期 2026-12-23。所有"已证明"条目附原始来源；标"推断"的是本笔记作者的推理，未见文献直接陈述。）

方案背景（来自协调者的任务描述）：把整数循环问题拆成三层，分别是乘子层（模/指数，即 2^K 与 3^m）、符号层（正性/序）和数值层（GCD/整除性）。三层分别处理，再在共同的奇偶字 w 上重新组合，并保留层间的精确关系。

---

## 问题 1：算术中的拉回（Z = Q ∩ Ẑ、强逼近、Beauville–Laszlo、Milnor 方块、CRT）

### Takeaway
"整数 = 有理数 ∩ 处处局部整"是严格的纤维积/拉回陈述：Q ∩ (R × Ẑ) = Z 在 A_Q 内成立，且 Q 在 A_Q 中离散。离散性的证明本身就用乘积公式。Milnor 方块与 Beauville–Laszlo 粘合给出更一般的原则：在满足某个满射或平坦性条件时，可以分别处理两个角上的对象，再用基上的同构把它们粘回。这正是"分别处理、回来时保留信息"的精确数学模板，但每个模板都有适用条件。

### Cited Findings
- 在有限阿代尔环中 Q ∩ Ẑ = Z，并由此推出 Z 在 Ẑ 中稠密（CRT 型结论）。还有 A_f = Q + Ẑ，这一条由强逼近与 Ẑ 是开集推出。 — [EPFL TNT 2013 Chap.3](https://wiki.epfl.ch/tan-tnt/documents/TNT%202013-2014/TNT2013_Chap3.pdf)；同一恒等式 Ẑ ∩ Q = Z 亦见 [arXiv 0911.1296](https://arxiv.org/pdf/0911.1296)
- 在 Dedekind 整环层面，同一恒等式写作 Z(D) = Z(D̂) ∩ Z(F)，用来从阿代尔形式的强逼近推出整形式。 — [arXiv 2009.04229](https://arxiv.org/pdf/2009.04229)
- MIT 18.785（2025 秋）第 25 讲有三条相关结论。
  - Theorem 25.12：对任意整体域 L，主阿代尔 L ⊆ A_L 是离散的余紧子群。证明中取开集 U = {‖a‖_∞ < 1, ‖a‖_v ≤ 1}，再由乘积公式（Theorem 13.21）得 U ∩ K = {0}。
  - Theorem 25.16（强逼近）：把位集划分为 M_K = S ⊔ T ⊔ {w}，S 有限。对给定的 a_v 和 ε_v，存在 x ∈ K 使 v ∈ S 时 ‖x − a_v‖_v ≤ ε_v，v ∈ T 时 ‖x‖_v ≤ 1，对 w 处不加约束。
  - Corollary 25.17：K 在去掉一个位 w 的限制积中稠密。
  - 以上均引自 [MIT 18.785 Lecture 25](https://math.mit.edu/classes/18.785/2025/LectureNotes25.pdf)。
- Ẑ = lim Z/nZ ≅ ∏_p Z_p，且 Z ↪ Ẑ 是把 Z 嵌入其全部非阿基米德完备化之积。 — [MIT 18.785 Lecture 25](https://math.mit.edu/classes/18.785/2025/LectureNotes25.pdf)
- Milnor 方块指一个环的拉回方块，其中一条边是满射。Milnor 证明了这种方块对有限生成射影模有 patching 性质：两个角上的射影模加上它们在底环上的同构，可以粘出拉回环上的射影模。 — [arXiv 2306.13180 (Grebennikov, Non-surjective Milnor patching diagrams)](https://arxiv.org/pdf/2306.13180)；另有导出版本，见 [Regensburg: excision in algebraic K-theory revisited](https://epub.uni-regensburg.de/41075/1/excision_in_algebraic_k_theory_revisited.pdf)
- 方块成为 Milnor patching diagram 的充要条件由 Milnor、Beauville–Laszlo、Landsburg 研究过。Grebennikov（2023）构造了不满足满射条件的 patching 方块，解决了 Landsburg 的问题。 — [arXiv 2306.13180](https://arxiv.org/abs/2306.13180v1)
- Beauville–Laszlo 形式粘合与 Milnor 切除的对照讲义，自述无原创结果。 — [Goldfarb notes](https://math.berkeley.edu/~goldfarb/Papers/Milnor%20Excision%20and%20Beauville-Laszlo%20Formal%20Gluing.pdf)

### Inferences
- 推断：对奇偶字 w（长度 K，奇步数 m），记 D = 2^K − 3^m，则循环起点 n = c(w)/D ∈ Q 总存在。分母 D 是奇数且与 3 互素，所以 n 自动落在 Z_2 和 Z_3 中。于是"w 实现为正整数循环"恰好等于下面三条同时成立：
  - (a) n ∈ Z_p 对每个 p | D 成立，即 D | c(w)，这是数值层；
  - (b) n > 0，这是 R 分量，也就是符号层；
  - (c) 乘子层的 2^K > 3^m（这正是 D > 0，也是 R 分量）。
  因此该方案在 Z = Q ∩ (R_{>0} × Ẑ) 这个经典纤维积里有精确对应：乘子层与符号层都是阿基米德分量上的条件，数值层是 Ẑ 分量上的条件，而"共同的 w"就是 Q 这一点本身。
- 推断：Milnor patching 的教训是，粘合要成功，必须保留粘合同构 h（层间的精确关系），而不只是各角的同构类。若只保留"每层各自可解"这个布尔信息，就丢了 h，粘合可能失败或不唯一。这和方案里"回来时保留处理前的信息"的要求一致。
- 推断：CRT（Z/ab = Z/a ×_{Z/gcd} Z/b 的形式）是最简单的有限纤维积。Ẑ 是它的逆极限。

### Gaps
- 没有找到 Beauville–Laszlo 原文（1995 C. R. Acad. Sci.）的在线精确表述，只有二手讲义。
- 没有找到 Milnor《Introduction to Algebraic K-theory》§2 原书的免费在线版本，patching 定理的表述引自后来的论文。

---

## 问题 2：局部—整体原则及其失败（Hasse–Minkowski、Brauer–Manin、互反律、下降、Poonen）；乘积公式作为最简单的粘合约束

### Takeaway
"逐位分别处理"会丢失信息，丢失的那部分恰好可以用整体互反律（Σ_v inv_v = 0）来检测。Brauer–Manin 集 X(A_k)^Br 就是"保留层间关系后"重新粘合得到的子集。但这仍然不够：Skorobogatov（1999）和 Poonen（2010，Annals）给出了更精细的障碍也无法解释的反例。乘积公式 Π_v |x|_v = 1 是最原始的整体约束，它直接导致 Q 在 A_Q 中离散。Liouville、Northcott 等丢番图不等式都靠它。

### Cited Findings
- Selmer 立方曲线 3x³ + 4y³ + 5z³ = 0 对每个 v 都有 Q_v 点，却没有有理点，违反 Hasse 原则。 — [Keith Conrad, Selmer example](https://kconrad.math.uconn.edu/blurbs/gradnumthy/selmerexample.pdf)；年份有分歧（1951 或 1957），见 [arXiv 1402.1131 (Bhargava)](https://arxiv.org/pdf/1402.1131)
- 由于该曲线 Jacobian E 的 Ш 有限，必然存在一个"局部常值"的 Brauer–Manin 障碍来解释无有理点。 — [arXiv 0708.2752](https://arxiv.org/pdf/0708.2752)
- 数域上有 Hasse 互反正合列 0 → Br(k) → ⊕_v Br(k_v) → Q/Z → 0，最后一个映射是局部不变量之和。由此 X(k) ⊆ X(A_k)^{Br(X)} ⊆ X(A_k)。若 X(A_k) ≠ ∅ 而 X(A_k)^{Br} = ∅，就称存在 Brauer–Manin 障碍。 — [Colliot-Thélène, Simons Symposium slides](https://www.imo.universite-paris-saclay.fr/~colliot/SimonsSymposium.pdf)；[Bright/Siksek Warwick notes](https://www.maths.warwick.ac.uk/~siksek/arith/notes/brauermanin.pdf)
- 来自 Br(k) 的常值类由互反律给出零和，单独不能产生障碍。产生障碍需要非常值类，例如 Bright 例子中，某个 del Pezzo 曲面上四元数代数的不变量之和在所有阿代尔点上恒为 1/2。 — [Warwick notes](https://www.maths.warwick.ac.uk/~siksek/arith/notes/brauermanin.pdf)
- Manin 的奠基工作（文献中记为 [Man71]，即 1970 年 ICM 报告）引入了用 Brauer 群与整体类域论处理有理点的方法。 — [arXiv 0910.5009](https://arxiv.org/pdf/0910.5009)；我未能从检索结果独立确认"1970 ICM"这一日期。
- Skorobogatov《Torsors and Rational Points》（Cambridge Tracts 144, 2001）处理了下降与 Manin 障碍的关系。对阿贝尔群，下降障碍等价于 Manin 障碍的代数部分（Harari–Skorobogatov）。非阿贝尔下降可以比 Manin 障碍更强，例子是双椭圆曲面（第 8 章）。 — [BLMS 书评](https://cambridge.org/core/journals/bulletin-of-the-london-mathematical-society/article/torsors-and-rational-points-cambridge-tracts-in-mathematics-144-by-alexei-skorobogatov-187-pp-3500-isbn-0521802377-cambridge-university-press-2001/39953965D85B5601D9B1790EE28A2100)；[Cambridge Core](https://resolve.cambridge.org/core/books/torsors-and-rational-points/76C9B8890C39601665082CFA8258E20E)
- Poonen（Annals 171 (2010) 2157–2169，arXiv 0806.1312）构造了 X 使 X(k) = ∅，但应用于有限平展覆盖的 Brauer–Manin 障碍仍无法解释这一点。构造是曲线 C 上的 Châtelet 曲面丛，也就是 C × P¹ 上的二次曲线丛。 — [Annals](https://annals.math.princeton.edu/2010/171-3/p17)；[arXiv 0806.1312](https://arxiv.org/abs/0806.1312v1)
- 后续进展：Schlank 的分歧覆盖障碍在全虚域情形可以解释 Poonen 的例子，见 [arXiv 0911.5728](https://arxiv.org/pdf/0911.5728)。Corwin–Schlank（2020）研究了平展同伦障碍，见 [arXiv 2006.11699](https://arxiv.org/abs/2006.11699)。另有平展同伦型框架，见 [arXiv 1002.1423](https://arxiv.org/pdf/1002.1423)。
- 乘积公式（MIT 18.785 Theorem 13.21）给出：对 a ∈ K^×，‖a‖ = Π_v ‖a‖_v = 1。这是 K 在 A_K 中离散这一证明的核心步骤。 — [MIT 18.785 Lecture 25](https://math.mit.edu/classes/18.785/2025/LectureNotes25.pdf)

### Inferences
- 推断（方法论对应）：
  - "分别处理"对应投影 X(k) → ∏_v X(k_v)。
  - "回来时保留信息"对应保留一族整体类 α ∈ Br X，或更一般的扭子/覆盖，并在每个局部点上记录 inv_v(α(x_v))，再要求它们满足整体关系 Σ = 0。
  - 所以"纤维积"方案的关键不在于各层可解，而在于找到一个能跨层计算的整体不变量。它在每一层上都有可计算的局部值，并且对真实整数循环满足守恒律。
  - Brauer 类是这种跨层不变量的原型。Poonen 的反例说明，即使逐层追加更多这样的不变量，也可能永远不够。
- 推断（对 Collatz 最直接的类比）：对正整数 n = c/D，有 Π_p |n|_p · |n|_∞ = 1。数值层要求 |n|_p ≤ 1 对所有 p 成立，于是 |n|_∞ ≥ 1。符号层与乘子层给出 n 的阿基米德上界，大约是 c(w)/D 的显式估计。两者相遇就是"高度"型矛盾的来源。这正是 Liouville 原理：非零整数的阿基米德绝对值 ≥ 1。已知的 Collatz 循环长度下界（Steiner、Simons–de Weger、Hercher 等）本质上就是这个原理，再加上 Baker 型的 |2^K − 3^m| 下界。
- 推断：乘积公式在这里是唯一可用的、免费的跨层约束。超出它的东西，例如需要 D | c(w) 的具体整除结构，就需要额外的"Brauer 类"式不变量，目前没有文献给出。

### Gaps
- Liouville、Northcott、Weil 高度机器：我没有专门检索一手来源（例如 Bombieri–Gubler《Heights in Diophantine Geometry》2006），上面的陈述来自标准知识，未附 URL，写报告时应作为背景而非引文。
- Manin 1970 ICM 报告原文未检索到。

---

## 问题 3：Collatz 专门文献中的 2-adic、p-adic 粘合与局部—整体处理

### Takeaway
Collatz 方面已有完整的 2-adic 理论：T 在 Z_2 上与移位映射拓扑共轭（Lagarias 1985；Bernstein–Lagarias 1996），奇偶字 ↔ 2-adic 整数是双射。有理循环理论（Lagarias 1990）表明每个奇偶字都给出一个有理循环。Siegel 的 (p,q)-adic "numen" 把"整数 n 是周期点"写成"某个有理 p-adic 整数被映到 n"，这是最接近"2-adic 层与 q-adic 层粘合"的现有工作。但没有找到任何把 Collatz 循环问题明确表述为 Hasse 原则、Brauer–Manin 或纤维积的文献。

### Cited Findings
- Lagarias 的注释书目：第一部分（1963–1999）为 [arXiv math/0309224](https://arxiv.org/abs/math/0309224)，第二部分（2000–2009）为 [arXiv math/0608208](https://arxiv.org/pdf/math/0608208)。两部分都声明猜想仍未解决，也都指出 Yamada、Cadogan、Bruckman 的"证明"不完整。
- 2-adic 共轭 Q_3 : Z_2 → Z_2 满足 Q_3 ∘ T = S ∘ Q_3。它等于 Lagarias（1985）中的 Q_∞，也是 Bernstein（1994）中 Φ 的逆。 — [arXiv math/0608208](https://arxiv.org/pdf/math/0608208)
- Bernstein–Lagarias（Canad. J. Math. 1996）"The 3x+1 conjugacy map"的主要结论如下。
  - 共轭映射在 Φ(0) = 0 的条件下唯一。
  - 它是 solenoidal 双射，即在每个 Z/2^n 上诱导置换，并且 solenoidal 双射等价于 2-adic 等距。
  - 他们猜测其奇不动点只有 −1 和 1/3，这一点仍未解决。
  - 来源：[Lagarias 主页 PDF](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf)；[Cambridge](https://core-prod.cambridgecore.org/core/journals/canadian-journal-of-mathematics/article/3x-1-conjugacy-map/6975BB4A8C46CF6842217043AAF9EC13)；伪周期性推广见 [arXiv 1102.5547](https://arxiv.org/pdf/1102.5547)
- Akin（2004）"Why is the 3x+1 Problem Hard?"把 T 看作 Z_2 上的映射，它与 2-adic 移位拓扑共轭。 — [arXiv math/0608208 条目](https://arxiv.org/pdf/math/0608208)
- Lagarias, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56 (1990) 33–53。引用它的后续文献指出：3x ± k 映射在 gcd(n,k) = 1 的整数上的周期轨道，对应于 3x+1 问题中各成员分母为 k 的有理循环。 — [EuDML](https://eudml.org/doc/206298)；[IMPAN](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)；[arXiv math/0204170](https://arxiv.org/pdf/math/0204170)
- Halbeisen–Hungerbühler（Acta Arith. 78 (1997) 227–239）发展了分析有理和整数 Collatz 循环的技术，给出正循环长度关于其最小元的最优估计，并改进了 Eliahou 判据。 — [EuDML](https://eudml.org/doc/206944)；[作者 PDF](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- Belaga–Mignotte 研究了 3x+d（d 与 6 互素）。Belaga 证明 (3x+d) 循环的最小元以奇长度 k 的多项式为界：a_min < |d|·k^C，C 是可有效计算的常数（Kaneda 有短证明）。另一方面，"(3x+d) 循环个数有限"仍是猜想。 — [Exp. Math. 7 (1998)](https://eudml.org/doc/232941)；[Acta Arith. 106 (2003)](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/106/2/82606/effective-polynomial-upper-bounds-to-perigees-and-numbers-of-3x-d-cycles-of-a-given-oddlength)；[DMTCS](https://dmtcs.episciences.org/3512/pdf)；[Kaneda, Fibonacci Q.](https://www.mathstat.dal.ca/FQ/Abstracts/53-2/kaneda.pdf)
- 循环方程写作 n_0(2^x − 3^y) = C(y, σ)。在 Z_2 中有解但未必是整数的解称为 "ghost cycles"，整除条件把它们与真循环分开。 — [arXiv 2101.04067 (Cox–Ghosh–Sultanow)](https://arxiv.org/pdf/2101.04067)
- arXiv 1010.6206 的 Conjecture 3.2 是关于 2^n − 3^k 何时整除相应和式 A_k 的猜想，文中称它等价于 Collatz 循环猜想。这是猜想，不是结果。 — [arXiv 1010.6206](https://arxiv.org/pdf/1010.6206)
- Siegel 的系列工作分以下几篇。
  - (i) arXiv 2007.15936（2020–2023）"The Collatz Conjecture & Non-Archimedean Spectral Theory, Part I"：对每个奇素数 q，为 T_q 构造从 2-adic 到 q-adic 的函数（numen）。见 [arXiv 2007.15936](https://arxiv.org/pdf/2007.15936)。
  - (ii) arXiv 2111.07883（Part I.5）：把弱 Collatz 猜想改写为围道积分。见 [arXiv 2111.07883](https://arxiv.org/pdf/2111.07883v2)。
  - (iii) arXiv 2412.02902（2024-12，467 页博士论文）"(p,q)-adic Analysis and the Collatz Conjecture"：对 Collatz 型映射 H 构造 Z_p → Z_q 的函数，使非零整数是 H 的周期点当且仅当它是某个有理 p-adic 整数的像。论文还证明了 (p,q)-adic Wiener Tauberian 定理，把周期性改写为非阿基米德函数空间中 Fourier 变换平移的稠密性问题。作者把它定位为改写，而不是解决。见 [arXiv 2412.02902](https://arxiv.org/abs/2412.02902)。
  - (iv) arXiv 2601.17030 "The Hydra Map and Numen Formalisms for Collatz-Type Problems"：把形式体系推广到整体域整数环上的 Hydra 映射，自称"技术手册"。v1 发表于 2026-01-19，v5 发表于 2026-11-29。见 [arXiv 2601.17030](https://arxiv.org/abs/2601.17030)。
  - 检索结果未显示这些工作经过同行评审，2412.02902 的分类是 math.GM。
- Tao（Forum Math. Pi 10 (2022) e12，arXiv 1909.03562）证明：对任意 f(N) → ∞，按对数密度几乎所有 N 满足 Col_min(N) < f(N)。证明核心是 Z/3^n Z 上随机变量的分析，以及 3-adic 整数上某个复值函数（特征函数）衰减的估计。Tao 指出，把界改为常数大约与完整猜想一样难。 — [arXiv 1909.03562](https://arxiv.org/pdf/1909.03562)；推广见 [arXiv 2111.06170](https://arxiv.org/pdf/2111.06170)

### Inferences
- 推断：所谓 "Belaga–Mignotte 实现"在文献中的准确形态，是 Lagarias 1990 的有理循环对应（见上）。
  - 每个奇偶字 w 都给出有理循环 n = c(w)/D。乘以 D，得到 3x+D 的整数循环，也就是分母为 D 的有理循环。
  - 所以"Q 层 + 2-adic 层 + 乘子层 + 符号层（D > 0 时 c > 0，自动正）"对每个 w 都可满足，失败只发生在 Ẑ 中 p | D 的那些分量上。这是一个真正的"局部—整体失败"：局部上在 2、3、∞ 处总可解，整体上不可解。
  - 失败的信息完全集中在数值层（D | c(w)）。因此任何只用乘子层和符号层的判据，必然被 3x+D 循环通过。这与用户记忆中的结论"b-level 条件对 D_u 盲"一致。
- 推断：Siegel 的"周期点 ⇔ 有理 p-adic 整数的像"本质上是把 Q ∩ Z_2 这一纤维积写成解析对象（Z_2 → Z_q 的函数），然后用调和分析检测像是否落在 Z。它是目前最接近"保留跨层信息的纤维积"的 Collatz 专门框架。
- 推断：Tao 的方法使用 3-adic 层（Syracuse 随机变量 mod 3^n），对"几乎所有"轨道有效。它没有触及单个循环必需的 Ẑ 中 p | D 那些分量。

### Gaps
- 没有找到任何 2023–2026 年把 Collatz 循环明确表述为 "local–global principle" 或 "Brauer–Manin type obstruction" 的论文。检索 "Collatz cycles local-global obstruction modulo every prime" 无直接命中。这个空白本身是一个有用信号。
- 没有核实 Monks 的 "3x+1 minus the plus" 或 Wirsching 专著（LNM 1681, 1998）的具体内容，未检索。
- 没有找到"给定任意模数与剩余类，总有实现它的字 w"这类陈述的明确文献。Bernstein–Lagarias 的 solenoidal 性质（在每个 Z/2^n 上诱导置换）只覆盖 2-power 模数。
- arXiv 2601.12772（"2-Adic Obstructions to Presburger-Definable..."）和 2607.24844（"Christoffel words as extremal structures in Collatz dynamics"）出现在检索结果中，但未打开核实。

---

## 问题 4：分层（阿基米德 / 乘法指数 / 整除）再粘合的方法论先例

### Takeaway
有成熟先例。S-单位方程的标准解法把问题分别送到阿基米德位（Baker/Matveev 复对数线性型）和各 p-adic 位（Yu 的 p-adic 对数线性型），得到大的有效上界，再用 Baker–Davenport / de Weger 的 LLL 约化逐位压缩，最后在剩余范围内穷举。这正是"多位分别处理、以指数向量为公共坐标粘合"。Catalan 猜想有两种证明：Tijdeman 的有效界属于 Baker 型，Mihăilescu 的证明属于分圆域 / Galois 模型，代表"代数层"的完全不同的路线。

### Cited Findings
- 求解 S-单位方程的标准流水线分四步。
  - 第一步，Baker（1967）多对数线性型给出复（阿基米德）情形，Brumer 首先给出 p-adic 类比，Yu 加以改进。
  - 第二步，Baker–Davenport 约化。
  - 第三步，de Weger（1989 博士论文）基于 LLL 的一般格约化。它的有效性在实践中观察到，但没有一般性证明。
  - 第四步，穷举。
  - 来源：[arXiv 1903.00977 (robust S-unit solver)](https://arxiv.org/pdf/1903.00977)；[arXiv 2003.11289](https://arxiv.org/pdf/2003.11289)
- 初始界的复情形用 Matveev 的定理，p-adic 情形用 Yu 的定理。Hajdu 指出 LLL 步骤中的一个参数选择能显著改善约化后的界。 — [arXiv 0905.0745](https://ar5iv.arxiv.org/html/0905.0745)
- Thue–Mahler 方程的 Tzanakis–de Weger 算法采用同样的三步，也有避免 p-adic 域计算的变体。 — [arXiv 2207.14492](https://arxiv.org/pdf/2207.14492v1)
- Mihăilescu 对 Catalan 猜想的证明大量使用分圆域与 Galois 模理论。Bilu 的 Bourbaki 报告（exposé 909, 2002–2003, Astérisque 294）给出了相当自足的证明，Bilu–Bugeaud–Mignotte 与 Schoof 的书也有系统叙述。发表年份有 2002 和 2004（Crelle）两种说法。 — [Wikipedia](https://en.wikipedia.org/wiki/Catalan%27s_conjecture)；[SMF Astérisque 294 sample](https://smf.emath.fr/sites/default/files/2023-05/smf_ast_294_1-26__sample.pdf)；[Schoof, Springer](https://www.springer.com/gp/book/9783319100937)

### Inferences
- 推断：Collatz 循环的乘子层 |2^K − 3^m| 是二项 S-单位（S = {2, 3}）的阿基米德量。它的下界正是 Baker/Rhin 型线性型 |K log 2 − m log 3| 的下界。已有循环长度下界的工作（Simons–de Weger 等）就是"阿基米德层的 Baker + 连分数（Davenport 约化的类比）"。
  - 方案中的乘子层与符号层，因此完全落在 S-单位方程处理的范围内，有现成工具。
  - 数值层 D | c(w) 不同。c(w) 是 2m 个单项式的和，不是 S-单位。所以 S-单位流水线不能直接覆盖数值层，这是方案最需要新思想的地方。
- 推断：Mihăilescu 路线表明，"代数层"（分圆整数、Galois 作用、类群消灭子）能够提供 Baker 型分析给不出的刚性。若 D = 2^K − 3^m 的素因子在 Z[ζ] 或 Z[2^{1/K}] 等环中有可利用的结构，例如分圆或 Aurifeuille 分解，这可能是数值层的类比方向。但用户记忆提示，GCD 猜想的朴素形式正是被分圆 / Aurifeuille 因子打破的，需谨慎。
- 推断：S-单位粘合之所以成功，是因为所有层共享同一个有限维坐标（指数向量），粘合是在 Z^r 中求交。Collatz 的"共同字 w"是长度 K 的二进制串，维度随 K 增长。这是把 S-单位技术直接搬过来时的结构性障碍。

### Gaps
- Tijdeman 1976 原文（Acta Arith. 29）的具体论证未检索。
- 没有找到"符号层 / 乘法层 / 整除层"三分法作为明确方法论被提出的文献。这种划分是本方案独有的说法，可类比的是"阿基米德位 / S 中的有限位 / S 外的有限位"这一标准三分。
