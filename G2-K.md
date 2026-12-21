# G2 中的可变常数 $K_{\varepsilon,R}$

> **后续更新**　下文保留最初未加计数因子的讨论。现已明确采用整数块分子的公因式 $A^*$ 并另乘计数因子 $N_\tau$。第 3.3 节的两条串按新定义均有 $A^*=J=G$。针对新定义的反例、固定常数的限制及类型计数见 [G2-Levin](G2-Levin.md)。

要研究的猜想是
$$
\gcd(a,b)\le K_{\varepsilon,R}\,A^* |a|^\varepsilon,\qquad 0<\varepsilon<1,\quad A^*>0. \tag{1}
$$
这里不预设 (1) 成立。题中没有指定 $A^*$，也没有规定允许 $(a,b)$ 取哪些值。下文先给出不依赖 $A^*$ 定义的判别式，再对项目里的几种具体量给出证明。取 $a=D,\ b=c$，$R$ 表示奇数步数。若原设想中 $|a|$ 取 $c$，第 1 节只需把 $D^\varepsilon$ 换成 $c^\varepsilon$，后面标有 $D^\varepsilon$ 的具体增长率则需另核。

**结论概览**

* 换元可以把 G2 精确写成固定比例 $5G\le D$（只需检查 $c\ge3D$）。这给出了能成功的目标值，尚缺一般上界。
* 真正能压低公因数的换元见第 2 节。在每块长、重相同且块分子满足 (5) 的周期关系时，先按块约分，可以证明 $\gcd(M,T)<\sqrt M$。回到原变量，若用已知公共因子 $J$ 的纯幂做权重，要在这个族的长串上兼顾统一常数和严格排除，幂指数必须取 $1-\varepsilon$。
* 第 3 节给出两条长度、重量、整数公因数全部相同的本原串。若 $A^*$ 取原始多项式公因子在 2 处的绝对值，两条串不能共用一个既满足 (1) 又能逐串排除整除的 $K$，即使允许 $K$ 再依赖 $S$。第 4 节给出增长率与另外两种上界。

## 1　不指定 $A^*$ 时能确定什么

用 [GcdBound.lean](CollatzLean/GcdBound.lean) 的记号。奇偶串 $w$ 长 $S\ge1$，共有 $R\ge1$ 个 1，位置 $0\le s_0<\dots<s_{R-1}<S$。令
$$
D=2^S-3^R>0,\quad c=\sum_{j=0}^{R-1}2^{s_j}3^{R-1-j},
\quad G=\gcd(c,D),\quad q=D/G .
$$
$D$ 与 6 互素，因而 $q=1$ 或 $q\ge5$。于是
$$
\boxed{D\nmid c\ \Longleftrightarrow\ 5G\le D.} \tag{2}
$$
在 $D\mid c$ 时，$c/D>2$ 恰是 $c\ge3D$。所以原始 G2 等价于对一切 $D>0,\ c\ge3D$ 的串证明 (2) 右边。$R=0$ 时 $c=0$，自动略去。无需先排除重复串。常数 5 不能增大，串 $11100$ 给出 $(D,c,G)=(5,19,1)$。这也说明只需把 $G/D$ 从 1 严格压低一点，便能自动降到 $1/5$。

### 1.1　用最小可行常数消除任意性

不等式只给 $K$ 下限，任何更大的 $K$ 仍满足它。下标只说明希望固定哪些参数，不能推出单调性或增长速度。固定一族待检样本 $\mathcal F_R$，写
$$
F(w)=A^*(w)D(w)^\varepsilon,\qquad
T_\varepsilon(w)=D(w)/F(w).
$$
对非空有限族，(1) 的最小可行常数和直接排除所有样本的范围恰为
$$
\boxed{
 K^{\min}_{\varepsilon,R}=\max_{w\in\mathcal F_R}\frac{T_\varepsilon(w)}{q(w)},\qquad
 K^{\min}_{\varepsilon,R}\le K_{\varepsilon,R}<\min_{w\in\mathcal F_R}T_\varepsilon(w).
} \tag{3}
$$
左端来自 (1)，右端来自要求每个样本的右边严格小于 $D$。只有左端是猜想本身的要求。区间为空时，能下的结论是这套统一估计无法直接排除全族。无限族用上确界代替最大值，右端逐点要求 $K<T_\varepsilon(w)$，下确界不取到时允许等于下确界。

例如取本原串（不是更短串的幂）、$R>1$、$D>0$、$S<2R$ 为 $\mathcal F_R$。这个范围包含每个非平凡正整数循环的最小周期串。事实上循环的每个奇数点 $x_i$ 都大于 1，故 $2^S=\prod_{i=1}^R(3+1/x_i)<4^R$。固定 $R$ 后只剩有限多个串，所以仅说“存在某个有限 $K_{\varepsilon,R}$”没有排除力。

若 $\varepsilon$ 增加 $u>0$，记族中的极值为 $D_{\min},D_{\max}$，则
$$
D_{\max}^{-u}K^{\min}_{\varepsilon,R}\le K^{\min}_{\varepsilon+u,R}
\le D_{\min}^{-u}K^{\min}_{\varepsilon,R}.
$$
这里假定 $A^*$ 与样本集不变。特别地，固定 $S,R$ 时，调整 $\varepsilon$ 会让区间的两端乘以完全相同的因子。

### 1.2　用另一个变量固定比例

取 $\kappa(w)=G/D=1/q$，或等价地把逐点所需常数 $G/F$ 除以 $T_\varepsilon$。对 $c\ge3D$，要证明的固定上界恰是 $\kappa\le1/5$。这样做保留整除问题的全部难度。

还有一种适合做统一估计的分组。令 $j=\lfloor\log_2 T_\varepsilon\rfloor$，在 $2^j\le T_\varepsilon<2^{j+1}$ 的组内要求
$$
G\le \tfrac25\,2^j F. \tag{4}
$$
若 $q\ge5$，由 $G/F=T_\varepsilon/q$ 即得 (4)。反向由右边 $\le 2D/5<D$ 也得到 $q\ge5$。这把组内系数固定为 $2/5$，所有尺度变化显式落在 $2^j$ 上。它避免不同尺度的样本互相妨碍，但不构成 (4) 的独立证明。

## 2　能实际固定 $K$ 的换元

### 2.1　从逐位变量改为块变量

令 $d\ge2$，$p_0,\ldots,p_{d-1}\ge2$ 两两互素，$N=\prod_jp_j$。把串分为 $N$ 个块，每块长 $L$、重 $r$。写
$$
a_0=2^L,\quad b_0=3^r,\quad \delta=a_0-b_0>0,\quad
S=NL,\quad R=Nr.
$$
采用可以直接检查的条件。设第 $i$ 块分子为
$$
C_i=C+\sum_{j=0}^{d-1}u_j[p_j\mid i],\quad 0\le i<N,\qquad
C,u_j\in\mathbb Z,\quad |u_j|=2^{e_j}3^{f_j},\quad e_j,f_j\ge 0\text{ 为整数}. \tag{5}
$$
方括号是指示函数。第 3 节构造两种满足 (5) 的实际本原串。该条件在计算整圈 gcd 之前便可验证。

由仿射拼接公式 $c=\sum_i C_i a_0^i b_0^{N-1-i}$。分开求几何和得到
$$
\frac cD=\frac C\delta+\sum_j\frac{u_j b_0^{p_j-1}}{a_0^{p_j}-b_0^{p_j}}.
$$
令
$$
B_j=\frac{a_0^{p_j}-b_0^{p_j}}\delta,\quad
P=\prod_j B_j,\quad M=\delta P,\quad J=D/M,\qquad
T=CP+\sum_j u_j b_0^{p_j-1}\frac{P}{B_j}.
$$
因为 $\gcd(a_0,b_0)=1$，指数上的欧几里得算法给出
$\gcd(a_0^{p_i}-b_0^{p_i},a_0^{p_j}-b_0^{p_j})=\delta$（$i\ne j$）。所以 $B_j$ 两两互素，各自又整除 $D/\delta$，从而 $J$ 是正整数。现有 $D=JM,c=JT$。

每个 $B_j$ 与 6 互素。把 $T$ 模 $B_j$，只剩 $u_j b_0^{p_j-1}P/B_j$，它与 $B_j$ 互素。因此
$$
\boxed{\gcd(T,P)=1,\qquad G=J\gcd(T,\delta)\le J\delta,\qquad P\mid q\mid M.} \tag{6}
$$
甚至可以只算一个较小的模数。因 $B_j\equiv p_j b_0^{p_j-1}\pmod\delta$，且 $b_0$ 与 $\delta$ 互素，
$$
G=J\gcd\left(\delta,\,CN+\sum_j u_j N/p_j\right). \tag{7}
$$

### 2.2　新变量给出的绝对常数

记 $H=\sum_j(p_j-1)\ge3$。有 $P\ge a_0^H$，$\delta<a_0$。换为 $(a',b')=(M,T)$，则
$$
\boxed{\gcd(M,T)\le\delta<M^{1/H}\le M^{1/3}<\sqrt M<M.} \tag{8}
$$
所以在这个族上，新变量可以直接取 $K=1,A^*_{\rm new}=1,\varepsilon=1/2$。更一般地，$\varepsilon H\ge1$ 就够。即便 $\varepsilon H<1$，(6) 仍已排除整除。这里去掉的是用块结构预先算出的 $J$，并没有先求 $G$ 再把它约去。只要 $\gcd(M,T)<M$，就能推出 $G<D$。

**为何要连底数一起换。** 原式取 $A^*=J$ 而仍保留 $D^\varepsilon$，排除需要 $K D^\varepsilon<M$。若 $M$ 相对 $D$ 很小，$K=1$ 也可能过大。换元后，比较的是 $M^\varepsilon$ 和 $M$，避免了这项损失。这一计算把 [G7-dual 第 4 节](G7-dual.md) 的两个周期推广到任意多个互素周期。

### 2.3　什么样的换元能让原系数固定

对任何预先找出的正整数公共因子 $J$，写 $D=JM,c=JT$。精确地有
$$
\boxed{\frac{G}{A^*D^\varepsilon}=
\frac{J^{1-\varepsilon}}{A^*}\cdot
\frac{\gcd(M,T)}{M^\varepsilon}.}
$$
特别地，原式用 $A^*=J^{1-\varepsilon}$，就与约分后用 $A^*_{\rm new}=1$ 共用**完全相同**的 $K$。如果希望权重本身不含 $\varepsilon$，可以直接保留变量 $M=D/J$，把右端写成 $KJ M^\varepsilon$。

在 (5) 族上，固定 $\varepsilon$，限制 $\varepsilon H\ge1$。若只考虑 $A^*=J^\beta$，哪种指数能让某个固定 $K>0$ 同时满足 (1) 并严格排除整除？答案是唯一的 $\beta=1-\varepsilon$。

* 取等时，由 (8) 可用 $K=1$。
* 对第 4.1 节的序列，$H\to\infty$，$\log M=o(\log J)$，$J\to\infty$。若 $\beta<1-\varepsilon$，则 (1) 要求 $K\ge J^{1-\varepsilon-\beta}/M^\varepsilon\to\infty$。
* 若 $\beta>1-\varepsilon$，要直接排除整除则需 $K<J^{1-\varepsilon-\beta}M^{1-\varepsilon}\to0$，同样不可能有固定正数适用。

这个唯一性只针对上述纯幂选择和双重要求。若只求 (1)，增大正权重永远不会使它更难成立。

## 3　为什么按原变量取公共因子可能不够

这节只检验一种具体定义。令
$$
P_w(X)=\sum_{j=0}^{R-1}3^{R-1-j}X^{s_j},\quad E(X)=X^S-3^R,\quad
J_X=\left|\gcd_{\mathbb Q[X]}(P_w,E)(2)\right|
$$
（取首一公因式）。这是 [G7-dual 第 3 节](G7-dual.md) 的原始多项式公因子。非零整数 $J_X$ 整除 $G$。下面构造 $J_X=1$ 与 $J_X=J$ 的两类串，它们都能用第 2 节的块换元。除前述条件外，要求
$$
\gcd(L,r)=1,\quad r\ge 2d+1,\quad L-r\ge 2d+2,\quad L<2r.
$$

### 3.1　第一类串在 $X=2$ 才发生抵消

第 $i$ 块内，取 $\eta_j=[p_j\mid i]$，置 $t_0=1$，$t_{j+1}=t_j \eta_j$。按表从左至右写 $d$ 个四位串。

| $(t_j,\eta_j)$ | 四位串 | 分子 |
|---|---|---:|
| $(0,0)$ | 1001 | 11 |
| $(1,0)$ | 0011 | 20 |
| $(0,1)$ | 0101 | 14 |
| $(1,1)$ | 1010 | 7 |

若 $t_d=0$，再写 100，否则写 001。最后统一接长度为 $L-4d-3$、重 $h=r-2d-1$ 的同一个尾串。四位串的分子等于
$11+3\eta_j+9t_j-16t_{j+1}$，三位串的分子等于 $1+3t_d$。拼接时前者乘 $3\cdot16^j9^{d-1-j}$，后者乘 $16^d$，再整体乘 $3^h$ 并加上固定的尾部贡献。因为
$$
\sum_{j=0}^{d-1}16^j9^{d-1-j}(9t_j-16t_{j+1})=9^d-16^d t_d,
$$
所有可变状态项抵消，得到 (5)，其中 $u_j=3^h16^j9^{d-j}$。

**本原性。** 把 $N$ 个块排成行。由中国剩余定理，各种指示向量都出现。模 $L$ 非恒定的列（从 0 起）恰为
$\{0\}\cup[3,4d]\cup\{4d+2\}$。其中只有一个最长连续区间。保持整串的位移也要保持这个列集，故只能平移整块。由每个四位串可恢复 $\eta_j$，故块位移要被全部 $p_j$ 整除，最小正周期就是 $S$。

**证明 $J_X=1$。** 任取 $E$ 的根 $\xi$，令 $z=\xi^L/b_0$，有 $z^N=1$。若 $e=[\mathbb Q(\xi):\mathbb Q]$，对 $\xi^S=3^R$ 取域范数再取 3 的赋值，得到 $S\mid Re$，所以 $L\mid e$。记 $P_i(X)$ 为第 $i$ 块的分子多项式，则
$$
P_w(\xi)=b_0^{N-1}Q_z(\xi),\qquad Q_z(X)=\sum_{i=0}^{N-1} z^i P_i(X).
$$
这里 $Q_z$ 实际是整系数多项式。每列系数都是 $d$ 个布尔量的整数值函数，用容斥可写成指示量乘积的整线性组合。对任意子集，乘积即 $[p\mid i]$，其中 $p$ 是所选周期的乘积，空集取 1。$\sum_{p\mid i,\ 0\le i<N} z^i$ 只可能为 0 或 $N/p$。

列 $4d+2$ 恰在所有周期同时命中时为 1，即仅在第 0 块为 1。因此 $Q_z$ 的这一项系数恒为 $3^h$。它非零且次数小于 $L\le e$，不可能在 $\xi$ 处为零。于是 $P_w,E$ 没有公共根。

### 3.2　第二类串在多项式层面就能约分

同一组 $p_j,L,r$，每块依次写 $d$ 对相邻位。若 $\eta_j=0$ 写 10，否则写 01。统一接长 $L-2d$、重 $r-d$ 的尾串。非恒定列是一个真连续区间，按上面的周期论证整串本原。此时满足 (5)，其中 $u_j=2^{2j}3^{r-1-j}$。在多项式层面各项增量是 $X^{2j}(X-1)3^{r-1-j}$。

令 $E_k(Z)=1+Z+\cdots+Z^{k-1}$。在 $z=1$ 时，$Q_z$ 是非零的非负系数多项式，次数小于 $L$，不能在 $\xi$ 处为零。在 $z\ne1$ 时，若 $z^{p_j}=1$，这样的 $j$ 至多一个，留下该增量的 $N/p_j$ 倍，在 $\xi$ 处不为零。其余 $z$ 上各几何和全为零。因分母无重根，首一公共因式恰为
$$
b_0^{\deg H_0}H_0(X^L/b_0),\qquad
H_0(Z)=\frac{E_N(Z)}{\prod_j E_{p_j}(Z)}.
$$
代入 2 即得 $J_X=J$。对第 3.1 节的第一类串，若先求出整数块分子 $C_i$，再研究 $\sum_i C_i Z^i$ 与 $Z^N-1$，也得到同一个 $H_0$。这解释了两种换元的区别。

### 3.3　同一长度和重量下，共用 $K$ 的区间可以为空

取 $p_0=5,p_1=6,L=65,r=41$。第一类尾串用 $1^{35}\,01\,0^{17}$，第二类尾串用 $1^{39}0^{22}$。两者都满足 $3D\le c$，并且
$$
R=1230,\qquad S=1950=\lceil R\log_2 3\rceil .
$$
由 (7) 或直接求整圈整数 gcd 得到下表。所有对数列均向下取整。

| 串 | $J_X$ | $G$ | $q$ | $\lfloor\log_2 D\rfloor$ | $\lfloor\log_2 G\rfloor$ | $\lfloor\log_2 q\rfloor$ |
|---|---:|---:|---:|---:|---:|---:|
| 第一类 | 1 | $J$ | $M$ | 1948 | 1299 | 648 |
| 第二类 | $J$ | $J$ | $M$ | 1948 | 1299 | 648 |

若取 $A^*=J_X$，为覆盖第一条串，必须 $K\ge J/D^\varepsilon$。用同一估计排除第二条串，必须 $K<D^{1-\varepsilon}/J=M/D^\varepsilon$。两端之比是
$$
\boxed{\frac{J}{M}>2^{651}.}
$$
该比值与 $\varepsilon$ 无关。即使按第 2.3 节修正指数，若仍用原始的 $J_X$，取 $A^*=J_X^{1-\varepsilon}$，当 $\varepsilon=1/2$ 时下限与上门槛之比为 $\sqrt J/M>1$，因为该例中 $J>M^2$。更一般地，若两条串的权重分别为 $A^*_1,A^*_2$，共用常数要有排除力就必须 $A^*_2/A^*_1<M$。两条串本身都已由 (6) 排除，矛盾只针对所选的统一估计。

## 4　直接研究 $K$ 的范围

### 4.1　接近最坏情况的增长率

仍取第 1.1 节的有限族。若 $A^*\ge1$，则平凡上界是 $K^{\min}_{\varepsilon,R}\le D_{\max}^{1-\varepsilon}<2^{2(1-\varepsilon)R}$。对 $A^*=1$ 或 $J_X$，这个指数不能统一减小。事实上第 3.1 节的串满足
$$
a_0^{N-1}\le D<a_0^N,\qquad
a_0^{\sum_j(p_j-1)}\le q\le M<a_0^{\sum_jp_j}.
$$
最后一个严格不等式来自 $M=\prod_j(a_0^{p_j}-b_0^{p_j})/\delta^{d-1}$。因此
$$
\log_2 K^{\min}_{\varepsilon,R}
\ge (1-\varepsilon)(N-1)L-L\sum_j p_j-\log_2 A^*(w). \tag{9}
$$
取 $d$ 递增，$p_j$ 为前 $d$ 个素数，$\sum p_j/N\le d/2^{d-1}\to0$。取 $r=2d+5,\ L=4d+9=2r-1$，第 3.1 节的尾串取 001111。结合上下界，
$$
\boxed{\limsup_{R\to\infty}\frac{\log_2 K^{\min}_{\varepsilon,R}}R=2(1-\varepsilon).} \tag{10}
$$
同样适用于处处 $A^*\ge1$ 且在这族串上 $\log_2 A^*=o(S)$ 的模型。因 $\log_2 M<L\sum_j p_j=o(S)$ 而 $\log_2 D\sim S$，这些样本也满足第 2.3 节所用的 $\log M=o(\log J)$。这里是上极限，不声称每个 $R$ 都达到。猜想若只要求 $K$ 能随 $R$ 任意增长，(10) 并不否定它。它排除了某些希望额外施加的增长限制。

**只保留临界长度。** 若每个 $R$ 仅取 $S=\lceil R\log_2 3\rceil$，上述上极限精确变为 $(1-\varepsilon)\log_2 3$（仍取 $A^*=1$ 或 $J_X$）。证明只需对每个 $N$ 取足够大的互素 $L,r$ 使 $0<L-r\log_2 3<1/N$。例如取 $\log_2 3$ 上方的连分数渐近分数，分母 $r>N$ 时误差 $<1/r$。上下界再用 (9) 即得。临界族的公共尾串也可令最后四位都是 1。因为连续四步 1 把正起点 $x$ 送到 $(3/2)^4(x+1)-1>3$，所以这两种增长率在另外限制 $c\ge3D$ 时也成立。这个构造没有保证 $R(S-R\log_2 3)<3$，也不覆盖仅限 $\gcd(S,R)=1$ 的猜想。

**同一 $R$ 跨长度使用的代价。** 取 $p_0=25,p_1=26,L=19,r=10$，第 3.1 节默认尾串先写所有 0 再写所有 1。则 $S=12350,R=6500,\lfloor\log_2G\rfloor=11399$。即使大长度样本的 $A^*$ 放宽至 $3^{19}$，$\varepsilon=1/2$ 时也有
$$
G^2>D\,(2^{10303}-3^{6500})\,3^{38}.
$$
因此按 $R=6500$ 共用的常数已经超过临界长度 $10303$ 上任意 $A^*\ge1$ 的排除门槛。这是先按长度分组的理由。

### 4.2　适用于任意 $A^*$ 的逐串上界

有一个不先计算 $G$ 的界，可以利用循环奇数段数。记 $\lambda=\log_2 3$，$\Delta=S\ln2-R\ln3>0$，$m$ 为循环串中连续 1 段的段数。令
$$
B=1+\frac{1}{3(e^{\Delta/R}-1)},\qquad
U_m=\frac{\lambda^m-1}{\lambda-1}.
$$
则所需的逐点系数 $K_{\rm req}=G/(A^*D^\varepsilon)$ 满足
$$
\boxed{
K_{\rm req}\le T_\varepsilon\min\{1,\ B\,2^{-R/U_m}\}.
} \tag{11}
$$
这个上界在 $R>U_m\log_2 B$ 时严格低于该串的排除门槛。对一组串取右边的最大值，就有 $K^{\min}_{\varepsilon,R}$ 的上界，再与 (3) 的最小门槛比较。若 $m$ 很大，(11) 可以退回平凡界。

**证明。** 取各旋转的分子 $c_i$，令 $n_i=c_i/G$。由 [旋转不变性](CollatzLean/GcdBound.lean)，各 $n_i$ 是正整数，且
$$
2n_{i+1}=3^{w_i}n_i+q w_i.
$$
从最小元 $n_0$ 起算，它必是某个连续 1 段的入口。乘遍一圈，
$$
\Delta=\sum_{w_i=1}\ln(1+q/(3n_i))
\le R\ln(1+q/(3n_0)),\qquad n_0+q\le qB.
$$
若一段 1 的长度为 $a$、入口为 $n$，则 $2^a(n_{\rm end}+q)=3^a(n+q)$，所以 $a\le\log_2(n+q)$。每一步 1 把 $n+q$ 乘以 $3/2$，0 步只会减小它。若 $L_i$ 是第 $i$ 段入口 $\log_2(n+q)$，便有 $L_{i+1}\le L_i+(\lambda-1)a_i\le\lambda L_i$。故
$$
R=\sum_{i=0}^{m-1} a_i\le U_m\log_2(qB).
$$
移项给出 $q\ge2^{R/U_m}/B$，再用 $K_{\rm req}=T_\varepsilon/q$ 即得 (11)。未用 $q=1$，对有理循环同样有效。

### 4.3　如果 $A^*$ 取 2 的指数跨度所给的因子

[G7-three-cuts 第 2 节](G7-three-cuts.md) 中的 $W_2$ 提示另一个具体选择。对原始 $c$ 取 $W=s_{R-1}-s_0$，令 $A^*=2^W$。在这个定义下可无条件证明
$$
\boxed{\varepsilon\ge\varepsilon_0:=1-\log_3 2=0.36907\ldots
\quad\Longrightarrow\quad G\le 2^W D^\varepsilon.} \tag{12}
$$
这里 $K=1$，包含平凡串时 $10$ 取等。没有证明 $\varepsilon_0$ 是最小可用指数。即使 (12) 成立，也只有 $W<(1-\varepsilon)\log_2 D$ 时能直接排除。大跨度串仍是问题。

**证明。** 令 $\tau=\log_3 2$，$F=c/2^{s_0}$。$F$ 为奇数，且 $\gcd(F,D)=G$。写 $F=Gp,D=Gq$。由于 $s_j-s_0\le W-(R-1-j)$，
$$
F\le2^{W-R+1}(3^R-2^R),\qquad
\frac{G}{2^W D^{\varepsilon_0}}
=\frac{F^\tau}{2^W p^\tau q^{1-\tau}}
<\frac{2^{1-(1-\tau)(W-R+1)}}{p^\tau q^{1-\tau}}
\le \frac{2}{p^\tau q^{1-\tau}} .
$$
$p$ 为奇数，$p\ge3$ 时 $p^\tau\ge2$。若 $q\ge7$，因 $3^7>2^{11}$ 和 $7^4>2^{11}$，有 $1-\tau>4/11$，$q^{1-\tau}>2$。还剩 $p=1,\ q=1$ 或 $5$。

将首部的 0 移到末尾，分子变为 $F$，起点为 $1/q$。提升为整数后从 1 出发，$2n'=3^{w_i}n+qw_i$，奇偶性唯一确定每一位。$q=1$ 时依次经过 $1,2,1$，故串为 $(10)^R$，$W=2R-2$。$R=1$ 直接取等，$R=2$ 时 $7^\tau<4$，$R\ge3$ 时 $D^\tau<2^{2R\tau}\le2^{2R-2}$，这里 $\tau<2/3$。$q=5$ 时依次经过 $1,4,2,1$，串为 $(100)^R$，$W=3R-3$，于是 $D^\tau/(5\cdot2^W)<(8/5)2^{-3(1-\tau)R}<1$。这证明了 (12)。

低于该指数时仍有直接的有限上界。由 $G\le F$ 及 $G\le D$ 相乘加权，得
$$
K^{\min}_{\varepsilon,R}
\le 2^{1-R}(3^R-2^R)^{1-\varepsilon}
<2\left(3^{1-\varepsilon}/2\right)^R .
$$
这条界没有声称最优。它说明 $A^*$ 的定义会实质改变答案。

## 5　复核范围与剩余问题

* [G2Constant.lean](CollatzLean/G2Constant.lean) 中的 `five_gcd_iff_not_dvd`、`G2_iff_five_gcd`、`five_gcd_sharp` 验证固定比例等价式和取等例。`shared_K_obstruction` 验证两个样本不能共用常数的交叉判据，`block_gcd_bound` 验证给定互素条件后的分块上界。`block_K_one` 在这些条件和 $\delta^{k+1}<M$ 下证明 $G^{k+1}<J^k D$，对应 $\varepsilon=1/(k+1)$ 的固定常数结论。`lake build CollatzLean.G2Constant` 通过，以上定理只使用 Lean 的标准公理。构造、本原性、增长率和其余不等式为纸笔证明。
* [g2_k_family.py](g2_k_family.py) 用 `python -B g2_k_family.py` 复核 10 个整圈样本，最大 $S=84210$。直接按奇偶位重建 $c$，检验本原性、(5) 至 (7)、分母上下界和第 3.3 节的交叉判据。两条长度 1950 的串还在 $\mathbb F_{1009}$ 上独立算得多项式公因式次数 0 和 1300。另枚举 $S\le14,R>0,D>0$ 的 26419 个串，核对 (2) 与 (12) 在 $\varepsilon=3/8$ 的整数形式。其中 $c\ge3D$ 的 6602 个串有 20 个满足 $5G=D$。
* 对一般串，尚未找到保证 (5) 或能取代它的结构定理。尤其是 $\gcd(S,R)=1$ 时，没有多于一块的等长等重分法。式 (3) 给出应检验的区间，不保证该区间非空。**一般 G2 仍未证明。**
