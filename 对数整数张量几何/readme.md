对数整数张量几何 — 从 3n+1 动力学出发的正确构造顺序
研究框架，不是完成的理论。核心主张：此前的方法之所以全部塌缩（report.md），根源是构造顺序颠倒——先选一个层（对数或整数），再试图引入另一个层。正确的顺序是从动力学出发、先建张量空间、再分层。

参照：本文件同目录 report.md（ADT 第一阶段）、forcing_single.md（单一问题）、preprojection.md（投影前对象）、rotation_rigidity.md（刚性）、entropy_and_integers.md（三通道）。

0. 为什么顺序决定成败
   路径 A（先整数后对数）：从 D|c 出发，S-单位方程，项数 2rho+2，有界项数等价于有界 S（S le 2.7 rho_0），渐近覆盖为空。

路径 B（先对数后整数）：从熵/尺寸出发，秩置换模型共享全部熵统计量且有循环，纯熵不可能排除循环。

路径 C（先动力学再分层）：保留旋转律 2c(sigma w) = 3^{w_0} c(w) + w_0 D 的全部信息，在此之上构建张量空间，然后投影到对数层和整数层——两层的耦合不是事后拼接，而是张量空间自身的结构。

示意图：

原始动力学 (w, D, xi)
xi_i = c(sigma^i w)/D,  旋转律 2 xi_{i+1} = 3^{w_i} xi_i + w_i
|
v
动力学张量空间 T_S
T = Q^S,  T^{otimes k} = Q^{S^k}
旋转律在每个张量幂上的诱导映射
|
+----+----+
v         v
对数几何     整数几何
(实纤维)     (有限纤维)
h_inf, Lambda, 体积  v_p, SNF, 格
关键区别：路径 A/B 先投影再构建（失去耦合），路径 C 先构建再投影（保留耦合）。两层的统计独立性（preprojection.md 的 corr 约 0）是投影后的性质，不是投影前的性质。

1. 第零层：原始动力学
   1.1 仿射映射
   对奇偶串 w in {0,1}^S，R = sum w_i，D = 2^S - 3^R，进位多项式 c(w)。

Collatz 循环 iff 仿射映射 A_w : x -> (3^R/2^S)x + c(w)/2^S 的不动点 xi_w = c(w)/D in Z_{>0}。

旋转律（不可约内核）： 2 xi_{i+1} = 3^{w_i} xi_i + w_i, 其中 xi_i = c(sigma^i w)/D。

它同时是组合的（sigma 移位 w）和算术的（涉及 2、3、D），秩置换模型恰好破坏的就是它（forcing_single.md），所以它是不可约的。

1.2 Adele 视角
xi_w 在 A_Q 中的嵌入：

inf 处：|lambda - 1|_inf = |D|/2^S approx epsilon ln 2（lambda = 3^R/2^S 近似恒等映射）
p | D 处：lambda equiv 1 mod p（映射退化为纯平移 x -> x + c/2^S）
p nmid D 处：xi_w 自动 p-整
D 的双重角色：它既是 inf 处的亏损（使 lambda ne 1），又是有限位的模数（使 lambda equiv 1）。这个双重角色就是投影前对象的本质。

2. 第一层：动力学张量空间 T_S
   2.1 定义
   对固定的 w（与 D = D(S,R)），轨道向量为： xi(w) = (xi_0, ..., xi_{S-1}) in Q^S, 其中 xi_i = c(sigma^i w)/D。

张量幂：

T^{otimes 1} = Q^S，元素 (xi_i)
T^{otimes 2} = Q^{S^2}，元素 (xi_i xi_j)
T^{otimes k} = Q^{S^k}，元素 (xi_{i_1}...xi_{i_k})
旋转律在张量幂上的诱导：

k = 1（原始）： 2 xi_{i+1} = 3^{w_i} xi_i + w_i

k = 2（张量平方）： 4 xi_{i+1} xi_{j+1} = 3^{w_i+w_j} xi_i xi_j + 3^{w_i} w_j xi_i + w_i 3^{w_j} xi_j + w_i w_j

k 阶一般形式： 2^k xi_{I+1} = sum_{S subset [k]} (prod_{j in S} 3^{w_{i_j}} xi_{i_j}) (prod_{j notin S} w_{i_j})

其中 I = (i_1,...,i_k)，I+1 = (i_1+1,...,i_k+1)。

2.2 张量空间的结构
观察 2.1（交叉项的涌现）：k = 1 时，旋转律只有两项 3^{w_i} xi_i 和 w_i，分别是"乘法跳跃"和"加法常数"。在 k ge 2 时，出现 2^k - 2 个交叉项，每项混合了不同位置的轨道值与奇偶位。

例如 k = 2 的交叉项 3^{w_i} w_j xi_i：

对数含量：它包含 xi_i 的大小信息（通过 |xi_i|_inf）
整数含量：它包含 w_j 在位置 j 的奇偶信息（决定 v_p(xi_j)）
耦合含量：它把位置 i 的轨道值和位置 j 的组合数据绑在一起
这些交叉项在投影到任何单一层时都会丢失：

投影到对数层：只看 |xi_i|，丢失了 w_j 的精确位置
投影到整数层：只看 xi_i mod p，丢失了 |xi_i| 的尺寸
交叉项正是此前所有方法丢失的信息。

2.3 秩一约束
轨道张量 xi^{otimes k} 是秩一的：它由向量 xi in Q^S 完全决定。

Q^{S^k} 中的秩一张量构成一个 (S-1)-维的 Segre 簇。对 k ge 2，Segre 簇在 S^k 维环境空间中是高余维的。

循环条件在张量空间中的表述： xi^{otimes k} in Seg(S,k) cap Z^{S^k}_{>0}

其中 Seg(S,k) 是 Segre 簇（秩一张量），Z^{S^k}_{>0} 是正整数张量。

3. 第二层 alpha：对数几何（实纤维）
   3.1 高度向量
   阿基米德高度： h_inf(xi) = (log|xi_i|)_{i=0}^{S-1} in R^S

旋转律在对数坐标中： h_inf(xi_{i+1}) = log|3^{w_i} xi_i + w_i| - log 2

两种极限：

|xi_i| >> 1：h_inf(xi_{i+1}) approx h_inf(xi_i) + w_i log 3 - log 2（线性近似 = 随机游走）
|xi_i| approx 1：非线性修正项 log(1 + w_i/(3^{w_i} xi_i)) 变大
这个非线性修正项就是对数层到整数层的通道：它依赖于 xi_i 的精确值，不仅仅是量级。

3.2 投影到对数层时丢失了什么
从高度向量 h_inf(xi) 中可以恢复的信息：

Lambda(w) = sum_i 2^{delta_i - delta_max}，即对数离差统计量
max h（即 log x_max）和 min h（即 log x_min）
熵相关的统计量（游程分布、块结构等）
丢失的信息：

xi_i 的精确有理值（从对数无法恢复有理数）
相邻位置之间的算术关系（v_p(xi_i - xi_j)、gcd 关系等）
w 在每个位置的精确值（高度向量对 w 是对称的，但旋转律不是）
3.3 刚性
从 rotation_rigidity.md：M_w 的特征多项式 (lambda+1)^{S-R}(lambda+3)^R - 2^S 与 w 无关。这说明对数层的全局量（谱、体积 det = pm D）是刚性的。

4. 第二层 beta：整数几何（有限纤维）
   4.1 赋值向量
   p-adic 赋值（p | D）： v_p(xi) = (v_p(xi_i))_{i=0}^{S-1} in Z^S

旋转律在赋值坐标中： v_p(xi_{i+1}) = v_p(3^{w_i} xi_i + w_i) - 1

关键：当 3^{w_i} xi_i equiv -w_i (mod p^e) 时发生进位消去，赋值跳跃。消去何时发生，取决于 xi_i 在 Z_p 中的精确位置——这是整数层到对数层的通道（消去使得 xi_{i+1} 变小，影响对数层）。

4.2 投影到整数层时丢失了什么
从赋值向量 v_p(xi) 中可以恢复的信息：

D | c iff v_p(xi_i) ge 0 对一切 p | D、一切 i 成立
2-adic 距离律 v_2(xi_i - xi_j) = LCP(w 的相关段)
格结构：Z^S / M_w Z^S cong Z/D（循环群，SNF (R3)）
丢失的信息：

xi_i 的阿基米德大小（同一个 D|c 条件对 x_min = 5 和 x_min = 2^{68} 一视同仁）
乘积公式 prod(1 + 1/(3x_i)) = 2^S/3^R 的精确值
进位消去的频率（由 xi_i 的大小决定，不仅仅是 mod p 的值）
4.3 刚性
Smith 标准型 (1,...,1,|D|) 对一切 w 相同，D|c 不能分裂成更细的独立同余。

5. 耦合定理：为什么张量空间不可分
   定理 5.1（乘积公式耦合）：对每个轨道元素 xi_i = c(sigma^i w)/D in Q，

log|xi_i| = -sum_{p | denom(xi_i)} v_p(xi_i) log p

换言之，对数层的精确值由整数层的全体赋值决定（且反之亦然）。

这个耦合存在于每个 xi_i 中，但在统计层面上消失：当 w 在 W_{S,R} 上随机时，delta(w) 和 a(w) 的相关系数约 0（preprojection.md）。统计独立 ne 逐点独立。

定理 5.2（旋转律耦合——交叉项通道）：设 xi_i = c(sigma^i w)/D 是轨道。在 k 阶张量中，旋转律产生的交叉项形如

sum_{emptyset ne S subsetneq [k]} (prod_{j in S} 3^{w_{i_j}} xi_{i_j}) (prod_{j notin S} w_{i_j})

每个交叉项同时依赖于：

子集 S 中位置处的轨道值 xi_{i_j}（对数信息）
子集 [k] setminus S 中位置处的奇偶位 w_{i_j}（整数/组合信息）
两组位置之间的相对位移（动力学信息）
推论 5.3：如果某个不变量 I 能从 k 阶张量旋转律的交叉项中读出信息，那么 I 不属于任何单层的投影——它同时携带对数数据和整数数据，且两者通过动力学绑定。

定理 5.4（秩一约束的信息增益）：在 T^{otimes 1} 中，轨道 xi 是 Q^S 中的一般点。在 T^{otimes k} 中，轨道 xi^{otimes k} 被限制在 Segre 簇 Seg_k(S) 上，该簇的维数恒为 S - 1，而环境空间维数 S^k 以 S 的指数增长。

整数层面：Z^{S^k} 中满足秩一条件的整数点越来越稀疏。 对数层面：Segre 簇上的高度函数受限，高度增长被 h_1(xi) 完全控制。

两个约束的交叉：在 k 阶张量中，同时要求秩一（对数约束）和整性（整数约束）的点数，受到来自两个方向的夹击：Segre 簇的高余维性限制了实点的分布，而整性条件筛去了绝大部分实点。

6. 高熵串为什么属于对数层、整数环为什么属于整数层
   高熵串的对数本质： w 的熵（Shannon、LZ、块结构）决定的是 c(w) 的尺寸分布：

高熵 w -> c(w)/D 在 Q 上的高度 h approx S log 2 -> 对数层中"居中"，远离整数层的障碍
低熵 w -> c(w)/D 的高度偏大或偏小（Christoffel 字、周期字）-> 对数层中"极端"
熵只看到 c 的量级，不看到 c mod D 的精确值。所以高熵是对数层的性质。

整数环的整数本质： D | c 完全是关于 xi = c/D 在有限位上的整性，与 |xi|_inf 无关。

SNF 刚性（R3）说明 D | c 不可细分
局部-整体定理（report.md 第 2 节）说明一切代数条件都由 D | c 推出
所以 D | c 是整数层的性质。

为什么会卡住： 高熵 in 对数层 -> 能控制 Lambda(w)，但无法触及 c mod D 整数环 in 整数层 -> 能判断 D | c，但无法利用 w 的熵 两层在统计上独立（delta perp a）-> 交叉信息为零

出路：在分层之前的张量空间中工作。交叉项（第 5.2 节）同时携带两层信息，且不被统计独立性清除（因为交叉项不是 delta 和 a 的函数——它们是逐位耦合的，不是全局统计量的函数）。

7. 具体候选：Arakelov 轨道乘积
   7.1 定义
   在已有的轨道乘积 P_L (orbit_product.md) 基础上，定义其 Arakelov 增强版：

对 xi in Q^S，定义 Arakelov 轨道乘积

Phi_L(w) = prod_{i=0}^{S-1} f_L(xi_i) prod_{p|D} prod_{i=0}^{S-1} g_p(xi_i)

其中：

f_L(x) = (sin(L pi x)/sin(pi x))^2/L^2 是归一化 Fejer 核（对数层的贡献）
f_L(n) = 1 iff n in Z（循环条件）
f_L 的值编码 xi_i 离最近整数的距离
g_p(x) = min(1, |x|_p) 是 p-adic 整性指标（整数层的贡献）
g_p(x) = 1 iff x in Z_p
g_p < 1 精确编码整性亏损
7.2 性质
Phi_L(w) = 1 iff xi(w) in Z^S，即 D | c(w)（循环的充要条件）
Phi_L 同时使用两层：f_L 看 xi_i 离整数的实距离，g_p 看 xi_i 的 p-adic 整性
乘积公式提供的关系：log|xi_i| = -sum_p v_p(xi_i) log p 把 f_L 的输入（实数值）和 g_p 的输入（p-adic 赋值）联系起来——这不是事后拼接，而是乘积公式自身的结构
7.3 检验
T1 有理循环：有理点 P_w = (c(sigma^i w)/D) 上 f_L = 1 和 g_p = 1 同时成立 iff D | c。对 D nmid c 的 w，f_L < 1 且 g_p < 1。需要验证：Phi_L(w) 在某个有理点上是否小于 1。
T2 缩放：3x+d 的整数循环上 Phi_L = 1（同 P_L），所以 Phi_L 通不过 T2——除非 g_p 项被修改为只在 d = 1 时活跃（例如用 xi_i 本身而非 xi_i/d）。
T3 3x-1：对 -5 和 -17 循环验证。
T4 局部性：f_L 是全局的（依赖全部 xi_i），g_p 也是全局的。
T5 秩置换：P_L 通过 T5，g_p 也通过（秩置换改变 c mod p 的值）。
7.4 与纯 P_L 的关系
纯 P_L 只用对数层（f_L 检测 xi_i 离 D 的整数倍的实距离），其障碍是 Fourier 展开的非对角相消（需 N 倍而非 sqrt N 倍）。增加 g_p 因子后：

对 Fourier 分析：Phi_L(w) = sum_{t_1,...,t_S} sum_{s_1,...,s_S} (hat coefficients) e_D(sum t_i c(sigma^i w)) (p-adic characters)
p-adic 和阿基米德的字符是不同群上的——它们的张量积给出了双重 Fourier 分析
双重分析中的相消可能比单层分析更强：对角项不变，但非对角项要在两个方向上同时对齐才能贡献——这额外筛去了一批
这是张量空间耦合的具体实现：乘积公式把实 Fourier 和 p-adic Fourier 绑定成一个对象。

8. 更深层的候选：Bombieri-Pila 路线
   8.1 思路
   在 T^{otimes 2} = Q^{S^2} 中，轨道张量 (xi_i xi_j) 被限制在 Segre 簇上。Bombieri-Pila 定理说：

一条不可约代数曲线 C subset R^n 上高度 le H 的整数点的个数为 O_{d,eps}(H^{1/d+eps})，其中 d = deg C。

Segre 簇 Seg_2(S) subset Q^{S^2} 的次数是 S。如果轨道的高度 H ~ 2^{S} 量级（典型值），那么整数点的个数 le H^{1/S+eps} = 2^{1+eps}。

8.2 困难
Bombieri-Pila 对一条固定曲线有效，但这里 Segre 簇随 w 变化（准确说，轨道 xi(w) 是 Segre 簇上的一个特定点，而非遍历整个簇）。需要的是：

跨越不同 w 的全局计数：在全体 (S,R) 对应的 C(S,R) 个轨道张量中，有多少落在 Z^{S^2} 上。

这等价于：有多少 w 使得 xi_i xi_j in Z 对一切 i,j 成立——而 xi_i xi_j in Z 由 xi_i in Z（即 D | c(sigma^i w)）推出，所以这又等价于 D | c(w)。

但在更高的张量幂中，整性条件可能更强。例如在 Sym^2(Q^S) 中，考虑动力学诱导的恒等式 4 xi_{i+1} xi_{j+1} = ... 给出了张量层面的整性限制：即使每个 xi_i 单独不是整数，某些乘积组合可能是整数——但旋转律禁止这种部分整性。

8.3 张量恒等式
从 k = 2 的旋转律： 4 xi_{i+1} xi_{j+1} = 9^{w_i w_j} xi_i xi_j + 3^{w_i} w_j xi_i + 3^{w_j} w_i xi_j + w_i w_j

如果 i = j（对角项）： 4 xi_{i+1}^2 = 9^{w_i} xi_i^2 + 2 * 3^{w_i} w_i xi_i + w_i

这个恒等式同时涉及 xi^2 和 xi——它在 Sym^2 中不是秩一的！

推论：张量空间中的旋转律引入了额外的代数关系，这些关系不是逐分量的 D|c 所能概括的。这些关系在二次层面混合了对数信息（xi 的大小决定 xi^2 的大小）和整数信息（xi mod p 决定 xi^2 mod p^2）。

9. 与已知方法的映射
   方法	在本框架中的位置	为什么卡住
   Steiner/Simons-de Weger	对数层 (h_inf) + 外部计算验证 (X_0)	只用对数层，没有整数反馈
   Hercher (m le 91)	整数层（固定 rho -> 有界 S-单位方程）	只覆盖低熵串
   相位对齐 A(w)	对数层（Fourier 分析 of c mod D）	矩阶差 log_2 S（纯对数障碍）
   轨道乘积 P_L	对数层（Fejer 核，更好的 Fourier）	非对角需 N 倍相消（纯对数障碍）
   abc/Vojta	两层同时，但需有界项数	项数 = 2 rho+2 ~ S（刚性守恒）
   Arakelov 轨道乘积 Phi_L	张量空间（双重 Fourier）	待验证
10. 后续研究计划
    按优先级排列。核心问题优先于高优先级，高优先级优先于计算验证。

10.0 核心：跨赋值非零性定理
优先级：核心。 决定整个框架能否产生矛盾。

目标：证明（或否证）存在某个张量不变量 I，使得对一切非循环 w： I 在至少一个赋值 v 上非零 ⟹ I 在全体赋值的"乘积"意义下非零。

这是框架的命门。乘积公式 sum_v log|xi_i|_v = 0 保证了各赋值之间存在刚性关系，但是否能从中提取出"某处的非整性必然在别处留下可检测的痕迹"，需要严格论证。

具体方案：

对 p | D，如果 v_p(xi_i) < 0（整性亏损），乘积公式迫使 |xi_i|inf = prod{q ne p} |xi_i|_q^{-1} ge p^{-v_p(xi_i)}。这把 p-adic 亏损翻译为阿基米德下界。
问题：这个下界能否与旋转律结合，产生对全轨道的矛盾？即：如果 xi_0 在 p 处有亏损 -e，乘积公式迫使 |xi_0| ge p^e，然后旋转律把这个大值传播到 xi_1, xi_2, ...——传播是否放大到不可控？
检验方式：对 S le 22 的非循环 w，计算 max_i |xi_i| 与 max_i max_{p|D} (-v_p(xi_i)) 之间的关系，看乘积公式提供的下界是否被饱和（tight）还是有大量余量。
10.1 高优先级
A. Veronese 整性刚性

优先级：高。 可以正式建立张量提升的局限定理。

旋转律在 T^{otimes k} 中的像落在 Veronese 簇（秩一张量的像）上。问题是 Veronese 嵌入 v_k : Q^S -> Q^{S^k} 是否保持还是破坏整性刚性。

已知 SNF(M_w) = (1,...,1,|D|) 对 T^{otimes 1}。计算 SNF(M_w^{otimes k}) 或更准确地说，Veronese 像上的整性条件与 T^{otimes 1} 上的 D|c 之间的关系：

如果 Veronese 像的整性等价于 D|c（即张量提升不产生新的整性条件），则张量路线在代数层面封闭，只能指望度量层面的增益。
如果 Veronese 像的整性严格强于 D|c（例如要求 D^2 | 某个量），则张量提升本身产生了新的算术约束。
这是对第 8.3 节观察的精确化。需要代数计算而非数值实验。

B. 动力学外幂与收缩

优先级：高。 有机会构造新的辅助量。

除了对称张量幂 Sym^k，还有外幂 Lambda^k(Q^S)。旋转律在 Lambda^k 上的诱导映射是 Lambda^k(M_w)，其行列式性质可能不同于 M_w 本身。

具体地：

Lambda^2(M_w) 作用在 Q^{C(S,2)} 上，det Lambda^2(M_w) = (det M_w)^{S-1} = (pm D)^{S-1}。
Lambda^k(M_w) 的 SNF 不再由 M_w 的 SNF 简单决定——外幂可能打破齐次刚性。
外幂与对数层的联系：Lambda^k 的特征值是 M_w 的特征值的 k-子集乘积，它们的分布携带了比单个特征值更多的度量信息。
收缩（trace-like operations）在张量空间上产生新的标量不变量。旋转律的收缩不变量是否避开了 report.md 第 3 节的五类候选？（提示：收缩混合了不同的张量阶，可能不在局部-整体定理的范围内。）

C. 带度量的动力学整数格

优先级：高。 SNF 不保留全部几何结构。

SNF(M_w) = (1,...,1,|D|) 只编码了 Z^S/M_wZ^S 的群结构。但格 M_wZ^S subset Z^S 还有几何信息：

格的逐次最小值 lambda_1, ..., lambda_S（Minkowski 意义）
格的覆盖半径 mu(M_wZ^S)
格的 theta 函数 Theta_{M_w}(q) = sum_{x in Z^S} q^{|M_w x|^2}
这些度量量依赖于 w（不像 SNF 那样刚性），并且同时携带对数信息（通过 |M_w x|^2 的阿基米德度量）和整数信息（通过 x in Z^S 的格点条件）。

特别地：格的逐次最小值 lambda_1(M_wZ^S) 给出了"最短的使 M_w x 为整向量的 x" 的长度。循环条件 w in M_wZ^S 等价于 w 属于该格。比较 |w| = sqrt(R) 与 lambda_1 的大小，可能给出排除条件。

10.2 计算验证（优先级调整后）
D. cross_terms.py（修改）

优先级：修改。 原始交叉项 3^{w_i} w_j xi_i 恒 ge 0（因为 xi_i > 0 对 D > 0 成立，w_j in {0,1}）。所以交叉项不会产生负贡献来帮助相消。

修改方向：研究带符号的交叉运算：

交叉差分：Delta_{ij} = 3^{w_i} w_j xi_i - 3^{w_j} w_i xi_j（反对称，可正可负）
交叉相位：e_D(3^{w_i} w_j c(sigma^i w)) 的符号由 c mod D 决定，可以产生相消
外幂形式：xi_i wedge xi_j 在 Lambda^2 中的旋转律，自然带符号
脚本应计算这些带符号量的统计（均值、方差、与 N_0 的相关性），验证它们是否通过 T1-T5。

E. arakelov_product.py

优先级：低。 Arakelov 轨道乘积 Phi_L 的衰减效果已有精确的解析公式：乘积公式把 g_p 项完全翻译成 f_L 的输入修正（|xi_i|_inf 变化），所以 Phi_L 和 P_L 的 sum_w 之间的差可以直接用乘积公式计算，不需要逐 w 枚举。如果解析计算确认差值为零或可忽略，则 Arakelov 增强在当前形式下不提供额外信息。

F. tensor_identity.py

优先级：低。 第 8.3 节的恒等式 4 xi^2 = 9^w xi^2 + 2 * 3^w w xi + w 可以直接代数证明（从旋转律平方即得），不需要数值验证。它的价值在于指出 Sym^2 中旋转律不再是秩一的——这一点已在理论层面确立。需要的不是验证恒等式，而是分析它在 Veronese 整性刚性（上面 A）中的角色。

11. 此框架要克服的核心障碍
    （来自已有结论的诚实评估，按照修改后的优先级重排）

跨赋值传播是否放大（核心，对应 10.0）：乘积公式 + 旋转律能否把局部的整性亏损放大为全局矛盾？如果传播是有界的（如 dwell lemma 中 k le 1 + log_2(theta|D|)），则框架的矛盾来源有限。

Veronese 刚性是否封闭代数层面（高，对应 10.1A）：如果 SNF(M_w^{otimes k}) 的不变量都由 SNF(M_w) 决定，则张量提升在代数层面没有新信息——只能指望度量层面。

刚性守恒（rotation_rigidity.md）：在 S-单位坐标下障碍是"项数随 S 增长"，在数域坐标下障碍是"次数随 S 增长"。外幂坐标下是否有守恒律？——如果 Lambda^k 的某个等价量也随 S 增长，则外幂路线同样封闭。

带度量的格信息是否逃逸刚性（高，对应 10.1C）：SNF 是刚性的，但逐次最小值 lambda_i 不是（它依赖于 w）。问题是 lambda_1(M_wZ^S) 的值域是否足够大，使得排除 w in M_wZ^S 在度量上可行。

交叉项符号化后是否被平均掉（修改，对应 10.2D）：带符号的交叉差分 Delta_{ij} 在求和 sum_w 时可能正负抵消——需要实测。

附注：为什么不能跳过张量空间直接做"双层证明"
一个自然的想法是：不建张量空间，直接在证明中同时使用 h_inf 和 v_p。但这正是 Steiner-Simons-de Weger 做的事情：他们用 h_inf（乘积公式给出 epsilon 的上界）配合计算验证（给出 x_min 的下界）。障碍是两个界来自不同的来源（Diophantine vs 验证），没有内在的张量结构把它们联系起来。

张量空间的作用不是"让你能同时使用两层"——那总是可以的。它的作用是提供一个几何结构，使得两层的交互产生新的约束。交叉项（第 5.2 节）就是这种新约束：它们不存在于任何单层中，只存在于张量空间中。

脚本（待编写，按修改后优先级）
scripts/cross_valuation.py：核心——跨赋值传播实测（10.0）
scripts/veronese_snf.py：高——Veronese 整性刚性计算（10.1A）
scripts/exterior_power.py：高——外幂 Lambda^k(M_w) 的 SNF 和谱（10.1B）
scripts/lattice_geometry.py：高——M_wZ^S 的逐次最小值和覆盖半径（10.1C）
scripts/signed_cross_terms.py：修改——带符号交叉差分统计（10.2D）
scripts/arakelov_product.py：低——Phi_L 解析衰减验证（10.2E）
scripts/tensor_identity.py：低——张量恒等式已可代数证明（10.2F）
