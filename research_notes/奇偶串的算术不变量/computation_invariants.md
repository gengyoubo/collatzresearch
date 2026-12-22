# 奇偶串在拼接、旋转、局部交换下的算术不变量：推导与计算

记号：串 $w\in\{0,1\}^S$，$R$ 个 1 位于 $s_0<\dots<s_{R-1}$；$D=2^S-3^R>0$；$c(w)=\sum_j2^{s_j}3^{R-1-j}$；$G=\gcd(c,D)$；$q=D/G$。按 Terras 约定，位 $b$ 的作用是 $x\mapsto(3^bx+b)/2$。于是 $x=c/D$ 是 $w$ 的有理循环点，$y=c/G$ 是 $3x+q$ 的整数循环。$q=1\iff D\mid c$。有理循环与 Böhm–Sontacchi 公式见 [Konstadinidis, The Real 3x+1 Problem](https://arxiv.org/pdf/math/0410481)。Lagarias 1990 的有理循环理论见 [3x+1 dynamics on rationals with fixed denominator](https://arxiv.org/pdf/math/0204170) 中的讨论。

所有脚本都在临时目录 `C:\Users\gengy\AppData\Local\Temp\claude\s\130423638143\scratchpad\`，计算全部使用精确整数。该目录可能被系统清理，需要保留的话请复制出来。下文引用的"来源"都是这些脚本：

- [inv1_identities.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv1_identities.py)：旋转、拼接、幂、交换和 θ 恒等式。
- [inv2_classes.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv2_classes.py) 与 [inv2b.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv2b.py)：按 $(S,R)$ 类统计 $c\bmod D$ 和 $q$。
- [inv4_rho.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv4_rho.py) 与 [inv6_rho_sample.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv6_rho_sample.py)：两弧行列式证书。
- [inv5_cosets.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv5_cosets.py)：逐素数陪集类。
- [inv7_swap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv7_swap.py)：交换互素律、平衡度和到 Christoffel 串的距离。
- [inv8_concat.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv8_concat.py)：拼接的 gcd 公式。
- [inv9_norm.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv9_norm.py)：$\mathbb Z[2^{1/R}]$ 中的范数。

## 问题 1：旋转

### Takeaway
旋转就是仿射群 $\mathrm{Aff}(\mathbb Z[1/6])$ 中的共轭。在 $\mathbb Z/D$ 上，$c$ 每次乘以 $2^{-1}3^{b}$。因此完全的算术旋转不变量是 $c\bmod D$ 在乘法子群 $\langle2,3\rangle$ 作用下的轨道。这条轨道等价于两项数据：$G$，以及 $c/G$ 在 $(\mathbb Z/q)^\times/\langle2,3\rangle$ 中的陪集。"$D\mid c$"恰好是"轨道为 $\{0\}$"，所以它自动是旋转不变量。

### Cited Findings
- **精确公式（左旋一位，首位为 $b$）：** $2\,c(\sigma w)=3^{b}c(w)+bD$。由此 $c_i\equiv c\cdot2^{-i}3^{n_i}\pmod D$，其中 $n_i$ 是前 $i$ 位中 1 的个数。整圈回到 $c$，因为 $2^S\equiv3^R\pmod D$。已对 $S\le16$ 中全部 $D>0$ 的串（112,908 个）逐个验证，同时验证了全部 $S$ 个旋转上的同余式。见 [inv1_identities.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv1_identities.py)。
- **$\gcd(c(\sigma w),D)=\gcd(c(w),D)$**，因此 $q$ 是旋转不变量。若 $D\mid c$，则所有旋转都满足 $D\mid c_i$，即循环的每个点都是整数。$D$ 是奇数，从 $2c_{i+1}=3^bc_i+bD$ 直接可得。在相同范围内已验证。见 [inv1_identities.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv1_identities.py)。
- **共轭解释：** 记 $M(w)=\begin{pmatrix}3^R&c\\0&2^S\end{pmatrix}$，表示仿射映射 $x\mapsto(3^Rx+c)/2^S$。有 $M(\sigma w)=M(b)M(w)M(b)^{-1}$。在 $\mathrm{Aff}(\mathbb Z[1/6])$ 中，线性部分为 $a\ne1$ 的元素的共轭类由平移部分模 $(a-1)\mathbb Z[1/6]$ 决定，并允许乘以单位 $\pm2^i3^j$。这里 $a-1=-D/2^S$，所以完全的共轭不变量是 $c\bmod D$ 的 $\langle\pm2,3\rangle$ 轨道。迹 $2^S+3^R$ 只依赖于 $(S,R)$。（推导；旋转部分已验证，见上。）
- **逐素数分解：** 对每个 $p\mid D$，$c\bmod p$ 在 $\mathbb F_p/\langle2,3\rangle$ 中的类（$\{0\}$ 或某个陪集）是旋转不变量。指数 $[\mathbb F_p^\times:\langle2,3\rangle]>1$ 并不少见：在 $S\le60$、$D\le10^{30}$ 的 $D$ 的 3,397 个素因子中有 1,314 个（约 39%）。例子有 $(5,2,p{=}23,\text{指数 }2)$、$(9,4,431,10)$、$(16,3,601,8)$。在词数远大于 $p$ 的类里，各陪集计数接近均匀，例如 $(17,8,p{=}1399)$ 的归一化计数是 $0.999,0.968,1.033$。见 [inv5_cosets.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv5_cosets.py)。
- **精确的乘法恒等式：** 对任意串都有 $\prod_{b_i=1}(3+D/c_i)=2^S$，即 $3x+q$ 循环上的 $\prod(3+q/y_i)=2^S$。由 $\prod c_{i+1}/c_i=1$ 推出。这个恒等式对所有 $q$ 都成立，因此对判断 $D\mid c$ 没有信息。（推导。）
- **$\mathbb Z[2^{1/R}]$ 中的理想形式（$\gcd(S,R)=1$）：** 令 $\alpha=2^{1/R}$，$B(w)=\sum_j\alpha^{e_j}$，$e_j=Rs_j+S(R-1-j)$，$\pi=\alpha^S-3$。有 $N(\pi)=\pm D$ 和 $\mathbb Z[\alpha]/(\alpha^S-3,\ \cdot)\cong\mathbb Z/D$，并且 $c\equiv B(w)\pmod\pi$。已验证旋转把指数集合**精确平移** $bS-R$，所以 $B(\sigma w)=\alpha^{bS-R}B(w)$。由此主理想 $(B(w))\subset\mathbb Z[\alpha,1/2]$ 是精确的旋转不变量，$D\mid c\iff\pi\mid B(w)$，并且 $G\mid N(B(w))$。平移规律已对 3,764 个串验证（$S\le12$），$G\mid N(B)$ 已对 2,168 个串验证（$S\le11$）。见 [inv9_norm.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv9_norm.py)。

### Inferences
- 旋转不变量很丰富，包括 $G$、陪集类、理想 $(B)$ 以及 $N(B)$ 的奇部分。但它们都只是 $c\bmod D$ 这条轨道的函数，或者比它更细。它们不提供独立于 $c$ 的计算途径，也没有绕开"算出 $c\bmod D$ 本身"这一步。
- 用 $N(B)$ 作大小证书行不通：$\log|N(B)|/\log D$ 的中位数是 4.29，最大值 12.5（$S\le11$）。$N(B)$ 通常远大于 $D$，所以 $G\mid N(B)$ 推不出 $G<D$。
- 局部—整体的看法：$2$ 进位与实位上没有阻碍，因为 $x=c/D\in\mathbb Z_{(2)}$ 且 $x>0$。对素数 $p\nmid D$，模 $p$ 的周期解总存在。对 $p\mid D$，局部条件就是 $p^{v_p(D)}\mid c$ 本身。所以模 $m$ 的阻碍只能是"$\gcd(m,D)\nmid c$"，不存在另外的局部不变量。（推导。）
- 相对化：若 $q\equiv1\pmod m$，则 $3x+q$ 循环模 $m$ 就是 $3x+1$ 的周期轨道。而字 $10^{n-1}$ 给出 $3x+(2^n-3)$ 的循环 $1\to2^{n-1}\to\dots\to1$。取 $n\equiv2\pmod{\mathrm{ord}_m2}$，即得 $q\equiv1\pmod m$ 且 $q>1$ 的真实循环。因此任何固定模数的论证都不能单独排除 $q=1$。（推导；该族字的循环性显然成立。）

### Gaps
- $q$ 较大时，陪集类在 $3x+q$ 循环之间如何分布，没有系统统计，只做了素数 $p\mid D$ 层面的均匀性检验。
- 理想 $(B(w))$ 的理想类（在 $\mathbb Q(2^{1/R})$ 类群中的像）是否携带额外信息，没有计算。

## 问题 2：拼接

### Takeaway
拼接给出精确的线性规律 $(c,D)(uv)=3^{R_v}(c,D)(u)+2^{S_u}(c,D)(v)$。循环点 $x(uv)$ 是 $x(u),x(v)$ 的加权平均。$G(uv)$ 由交叉行列式 $\Delta(u,v)=c_uD_v-c_vD_u$ 精确控制。整除性不能复合，除非两段有相同的不动点（$u,v$ 是同一字的幂）。

### Cited Findings
- **公式：** $c(uv)=3^{R_v}c(u)+2^{S_u}c(v)$，$D(uv)=3^{R_v}D(u)+2^{S_u}D(v)$，即 $M(uv)=M(v)M(u)$。已在 $S_u,S_v\le8$、$S_u+S_v\le14$ 的 129,028 对上验证。见 [inv1_identities.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv1_identities.py)。
- **加权平均：** $x(uv)=\dfrac{3^{R_v}D_u\,x(u)+2^{S_u}D_v\,x(v)}{D_{uv}}$。$D_u,D_v,D_{uv}>0$ 时这是凸组合。在同一范围验证。见 [inv1_identities.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv1_identities.py)。
- **行列式恒等式：** $c_{uv}D_u-c_uD_{uv}=-2^{S_u}\Delta$，$c_{uv}D_v-c_vD_{uv}=3^{R_v}\Delta$，其中 $\Delta=D_uD_v(x_u-x_v)$。由此 $G(uv)\mid\Delta(u,v)$ 且 $\gcd(G_u,G_v)\mid G(uv)$，已在 104,032 对上验证。若 $\gcd(D_u,D_v)=1$（等价于 $\gcd(D_u,D_{uv})=1$），则**精确地** $G(uv)=\gcd(\Delta(u,v),D(uv))$，已在 136,236 对上验证（$S\le15$）。见 [inv8_concat.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv8_concat.py)。
- **幂：** $c(u^k)=c(u)\dfrac{2^{kS}-3^{kR}}{2^S-3^R}$，所以 $x$ 不变，$q(u^k)=q(u)$。已在 $S\le9$、$k\le4$ 的 2,334 个例子上验证。见 [inv8_concat.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv8_concat.py)。
- **复合失败的例子：** $u=10$（$x=1$）与 $v=01$（$x=2$）都是 $3x+1$ 循环字，但 $uv=1001$ 的 $c=11$、$D=7$，$|\Delta|=1<D$，所以不是循环。（直接计算。）
- **两弧证书：** 把本原圆字 $w$ 在两点切成互补弧 $u,v$。若 $D\mid c$，则对每一种切法 $D\mid\Delta(u,v)$，而且 $\Delta\neq0$，所以 $|\Delta|\ge D$。定义 $\rho(w)=\min_{\text{切法}}|\Delta|/D$。$\rho<1$ 能排除 $D\mid c$，一般地有 $q\ge1/\rho$。全枚举结果：$S\le20$ 的本原项链中，$\rho\ge1$ 只出现在 $D$ 很小的类里，即 $(5,3)$（$D=5$）、$(8,5)$（$D=13$）、$(16,10)$（$D=6487$，134 条项链）。这些例子全部是 $G=1$。见 [inv4_rho.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv4_rho.py)。
- **抽样结果（每类 1,000 个随机字）：** $\rho\ge1$ 的比例依次为 $(21,13)$：0；$(24,15)$：0.265；$(27,17)$（$D/2^S=0.038$）：**1.000**；$(35,22)$：0.309；$(46,29)$（$D/2^S=0.025$）：**1.000**；$(30,15),(40,20)$：0。见 [inv6_rho_sample.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv6_rho_sample.py)。

### Inferences
- 拼接能保持的群值不变量，都是单幺半群同态 $w\mapsto M(w)\in\mathrm{Aff}(\mathbb Z[1/6])$ 的函数。这个表示是忠实的：$c$ 在每个 $(S,R)$ 类上是单射，已对 $S\le22$ 全类验证（[inv2_classes.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv2_classes.py)），所以它本身就是"万有"的拼接不变量。"$D\mid c$"是"$M(w)$ 有整数不动点"。这个性质在拼接下不封闭，因为不动点按加权平均移动。
- 对固定模数 $m$，$K_m=\{w: M(w)\equiv\mathrm{id}\ \mathrm{on}\ \mathbb Z/m\}$ 在拼接和旋转下都封闭（有限群的核，是正则语言）。但 $q=1$ 要求的是 $w\in K_{D(w)}$，模数随字变化，所以这种封闭性用不上。（推导。）
- 两弧证书 $\rho<1$ 在相对化意义下是"对 $q$ 敏感"的：$q$ 循环只需 $\rho\ge1/q$。它属于 G2-relativize 第 4–7 节所说的"在 $(c,D)$ 中找小于 $D$ 的非零元"一类。但在接近 $\log_23$ 收敛分数的类上它系统性失效，而那正是最需要排除的类。这与 G2-cut-test 中三块切法的反例模式一致。它可能与 G7-resultant 第 2 节的两块消元证书等价或相近，未核对。

### Gaps
- 没有对 $\rho(w)$ 给出理论上界，也没有刻画 $\rho\ge1$ 的精确条件。目前只看到它与 $D/2^S$ 小相关。
- $\gcd(D_u,D_v)>1$ 时 $G(uv)$ 的精确公式没有写出，只验证了整除关系。

## 问题 3：局部交换

### Takeaway
把第 $j$ 个 1 从 $s$ 移到 $s+1$，$c$ 恰好增加单位 $2^s3^{R-1-j}$。交换图是 Young 格 $L(R,S-R)$ 的 Hasse 图，连通，$c$ 沿覆盖关系严格递增。任何交换不变量都只是 $(S,R)$ 的函数。但存在一条精确的"排斥律"：交换相邻的两个字，$G$ 互素。

### Cited Findings
- **交换公式：** $c(w')-c(w)=2^s3^{R-1-j}$，已在 404,360 次线性交换上验证（$S\le16$）。跨首尾的循环交换（末位的 1 移到第 0 位）满足 $3c'-c=3^R-2^{S-1}\equiv2^{S-1}\pmod D$，已在 28,784 次上验证。见 [inv7_swap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv7_swap.py)。
- **范围：** $c_{\min}=3^R-2^R$（$1^R0^{S-R}$），$c_{\max}=2^{S-R}(3^R-2^R)$（$0^{S-R}1^R$）。已在 $S\le16$ 全部验证（[inv1_identities.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv1_identities.py)）。$c$ 在每类上是单射（$S\le22$）。
- **交换排斥律：** 若 $w,w'$ 相差一次（线性或循环）交换，则 $\gcd(G,G')=1$，并且 $GG'\mid D$。原因是差值是与 $D$ 互素的单位。推论：若某字满足 $D\mid c$，它的所有交换邻居都满足 $G=1$，即 $q=D$。已在上述全部交换上验证。见 [inv7_swap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv7_swap.py)。
- **$c\bmod D$ 的分布（$N=\binom SR\ge D$ 的类）：** $\chi^2/\mathrm{dof}$ 依次为 $(13,8)$：0.86；$(16,10)$：1.02；$(21,13)$：0.94；$(24,15)$：0.97；$(27,17)$：0.94。空剩余数与 Poisson 预测接近，例如 $(27,17)$ 为 913,567 对 964,013，空剩余略少，说明比随机略更均匀。剩余 0 在所有类中都为空，只有平凡字除外。见 [inv2b.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv2b.py)。
- **均匀模型下的计数：** $S\le24$ 时，非平凡 $D\mid c$ 的期望项链数为 3.18，观测为 0。注意 0 剩余必然整条项链（$S$ 个字）一起出现，所以应按项链计数。$q\le13$ 的期望为 21.0、观测 28.7，多出的部分主要来自 $S=16,24$ 上 $S=8$ 字的幂，因为 $q(u^k)=q(u)$。见 [inv2b.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv2b.py)。
- **到机械字的距离：** $D\mid c$ 的唯一实例是 $(10)^k$，它本身就是机械字的幂，距离为 0。对 $q\le100$、$q<D$ 的 30 条本原项链（$S\le20$），平衡跨度的平均中位秩为 0.559，到 Christoffel 字的交换距离平均中位秩为 0.490（$n=10$）。零假设为 0.5，即小 $q$ 的字并不比典型字更平衡。见 [inv7_swap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv7_swap.py)。

### Inferences
- 交换图连通，所以交换不变的函数只能依赖 $(S,R)$。从同态角度看：$\langle x/2,(3x+1)/2\rangle$ 的平移子群在共轭下是 $\mathbb Z[1/6]$ 模，乘子 $1/2$ 使 $a-1$ 为单位，所以平移子群就是交换子群，交换化只剩 $\mathbb Z^2=(S,R)$。（推导。）
- "可预测的变化"有两层：$c$ 加上已知单位；$G$ 与邻居的 $G'$ 互素。后者说明大 $G$ 的字（小 $q$）在交换图中是孤立的。但这个规律对所有 $q$ 同样成立，过不了相对化检验。
- 用 θ 表示：$c(w)=\sum_j2^{k_j}t_j$，其中 $k_j=s_j-s_j^{\rm Chr}$ 是相对机械字的位移，$t_j$ 是机械字的各项。模 $D$ 时，$t_j$ 构成 θ 的几何级数，所以 $D\mid c\iff\sum_i2^{\kappa_i}\theta^i\equiv0\pmod D$。机械字对应 $\kappa\equiv0$，此时 $(\theta-1)c\equiv$ 单位，所以 $G=1$，与项目中 `MechanicalWord.lean` 和 Knight 的结果一致。交换就是把某个系数乘以 $2^{\pm1}$。（推导，基于已验证的 θ 恒等式：27,597 个 $\gcd(S,R)=1$ 的字，$S\le15$。）

### Gaps
- 没有计算 Young 格中"距离为 2"的两个字的 $\gcd(G,G')$ 分布。两个单位之和可以与 $D$ 有公因子。
- 小 $q$ 样本较少（30 条），平衡性结论的统计功效有限。

## 问题 4：候选不变量的检验与相对化

### Takeaway
没有找到在小 $q$ 字上表现异常的候选不变量。所有对 $q$ 不敏感的不变量都过不了相对化检验，包括平衡度、模 3、2 进性质和乘法恒等式。唯一对 $q$ 敏感的结构是"$(c,D)$ 理想中的小元素"，例如两弧行列式。它在一般类上能排除，但在近收敛分数类上失效。

### Cited Findings
- **$c\bmod3$：** $c\equiv2^{s_{R-1}}\pmod3$，只依赖最后一个 1 的位置奇偶，不是旋转不变量。循环点在奇步后 $\equiv-q\pmod3$。$q=7,13$ 与 $q=1$ 同余，所以过不了相对化检验。（推导。）
- **$c\bmod2^k$：** $v_2(c)=s_0$，不是旋转不变量。2 进地看，$x=c/D\in\mathbb Z_2$ 对每个字都成立，乘以 2 进单位 $q$ 就把 $3x+1$ 共轭到 $3x+q$，所以 2 进不变量对 $q$ 盲。（推导。）
- **Jacobi 符号 $(c/D)$：** 小 $q$ 时 $G>1$，符号为 0，只是 $G>1$ 的重述。旋转不变的版本是逐素数的陪集类（问题 1）。
- **平衡度和到机械字的交换距离：** 小 $q$ 字与典型字没有区别（中位秩 0.559 和 0.490）。见 [inv7_swap.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv7_swap.py)。
- **θ 幂和直方图：** 指数集 $\{e_j\}$ 在旋转下只整体平移，所以平移意义下的直方图等价于项链本身，信息已完全，但没有更简单的形式。见 [inv9_norm.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv9_norm.py)。
- **两弧行列式 $\rho(w)$：** 满足 $q\ge1/\rho$，对 $q$ 敏感。$S\le20$ 时只在 $D$ 很小的类失效；在 $(27,17)$ 与 $(46,29)$ 上 100% 失效。见 [inv4_rho.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv4_rho.py) 与 [inv6_rho_sample.py](file:///C:/Users/gengy/AppData/Local/Temp/claude/s/130423638143/scratchpad/inv6_rho_sample.py)。

### Inferences
- 相对化检验把候选分成两类。第一类对一切 $q$ 都成立，如乘法恒等式、2 进性质、模 $m$ 局部性质和交换排斥律，它们不可能证明 G2。第二类是阿基米德型的大小论证，如 $\rho$、$N(B)$，它们对 $q$ 敏感，但目前的大小估计在 $\delta=S-R\log_23$ 小时失效。

### Gaps
- 没有试验组合多种切法、或把 $\Delta$ 与 $N(B)$ 结合的证书。
- 小 $q$ 的已知循环只取到 $S\le20$ 的全枚举，没有利用更长的 $3x+q$ 循环表。

## 问题 5：结论

### Takeaway
三种运算能支持的不变量类型不同：拼接对应仿射群中的同态，旋转对应共轭类函数，交换只剩 $(S,R)$。没有一种不变量在不实际计算 $c\bmod D$ 的前提下携带"$D\mid c$"的信息。

### Cited Findings
- 拼接：万有不变量是忠实表示 $w\mapsto M(w)$；$G(uv)$ 由 $\Delta(u,v)$ 精确控制（问题 2 的脚本）。
- 旋转：完全不变量是 $c\bmod D$ 的 $\langle2,3\rangle$ 轨道，等价于 $G$ 加上 $(\mathbb Z/q)^\times/\langle2,3\rangle$ 中的陪集，或理想 $(B(w))$（问题 1 的脚本）。
- 交换：只有 $(S,R)$；可预测的变化是 $c$ 加单位，以及 $\gcd(G,G')=1$（问题 3 的脚本）。

### Inferences
- "$D\mid c$"本身就是旋转不变量，并且是共轭类函数，但这一事实不能直接用来证明 G2。
- 有希望的方向只剩对 $q$ 敏感的大小估计，即在理想 $(c,D)$ 中找一个可证非零且小于 $D$ 的元素。两弧行列式是一个现成的候选，它的瓶颈与已有笔记一致，在近收敛分数类上失效。

### Gaps
- 未证明在近收敛分数类上存在任何对 $q$ 敏感、且不失效的证书。
