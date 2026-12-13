# G8 接合矩阵的四块分解

记 $A=(A_0,\dots,A_R)$ 为 $F(-2+Z)$ 的系数，$B=B_{R+1}$ 为 [G8.lean](CollatzLean/G8.lean) 的接合矩阵。按位置拆成四块：

$$B=N+H+P+I_*,$$

| 块 | 内容 | 代数性质 |
|---|---|---|
| $N$ | 次对角线 $-5$ | $N^{R+1}=0$ |
| $H$ | 第 0 行前 $R$ 个元素 $A_0,\dots,A_{R-1}$ | 秩 $\le 1$ |
| $P$ | 右上角 $A_R$ | $P^2=0$ |
| $I_*$ | 去掉第 0 行的单位阵 | $I_*^2=I_*$ |

行列式只是 $c-aD$（Smith 标准形为 $\mathrm{diag}(1,\dots,1,c-aD)$），这一点分解后不变。分解带来的是：第 0 行在消元后保留了 $R$ 个整数，它们由有理循环的下取整和进位决定；进位的奇偶恰好就是 `odd_rotation_iff` 的判据。

Lean：[G8Split.lean](CollatzLean/G8Split.lean)（待 CI 编译）。数值：`g8_split.py`。

## 1. N：截断多项式环里的乘法

把列向量 $v$ 看成 $V(Z)=\sum v_kZ^k\in\mathbb Z[Z]/(Z^{R+1})$，则 $I+N$ 就是乘以 $1-5Z$，$N^{R+1}=0$ 就是 $Z^{R+1}=0$。逆矩阵

$$L=(I+N)^{-1}=\sum_{k\le R}(5Z)^k,\qquad L_{ij}=5^{i-j}\ (j\le i)$$

正是 `det_B` 证明中右乘的矩阵。所以 $N$ 是对偶数 $\varepsilon^2=0$ 的 $R+1$ 阶版本，$5=3-(-2)$ 是展开点到求值点的平移量。

## 2. I₊ 与 N 合成 J：核与 5 的幂

$J=N+I_*=I_*(I+N)$。第 0 行为零，所以 $e_0^{\mathsf T}J=0$；右核只有一个方向

$$\kappa=(1,5,5^2,\dots,5^R),\qquad J\kappa=0$$

（`J_mulVec_kappa`）。它与串 $w$ 无关，对应「在 $Z=5$，即 $Y=3$ 处求值」。

## 3. H + P：秩一扰动与矩阵行列式引理

$H+P=e_0A^{\mathsf T}$，所以 $B=J+e_0A^{\mathsf T}$（`B_eq`）。$J$ 奇异，$\operatorname{adj}J=\kappa e_0^{\mathsf T}$，由行列式引理

$$\det B=\det J+A^{\mathsf T}\operatorname{adj}(J)\,e_0=\langle A,\kappa\rangle=\sum_j5^jA_j=F(3).$$

$P$ 单独拿出来：$A_R$ 是 $F$ 的首项系数，平移后不变，所以 $A_R=a$ 就是候选整数。$P^2=0$ 是因为 $e_R^{\mathsf T}e_0=0$。注意 $a$ 也出现在 $H$ 里（$A_0$ 含 $a((-2)^R-2^S)$），所以 $B(a)$ 是关于 $a$ 的仿射矩阵束，$\det B(a)=c-aD$，唯一的根是有理循环起点 $c/D$。首项系数是 $D$ 而不是 1，这就是「代数整数的有理数必为整数」这一招用不上的原因。

## 4. 合起来：B = U(I+N)，第一行是综合除法

$$BL=I_*+e_0u^{\mathsf T},\qquad u=L^{\mathsf T}A,\quad u_j=\sum_{i\ge j}5^{i-j}A_i .$$

这是 $\tilde F(Z)=F(-2+Z)$ 除以 $Z-5$ 的 Horner 过程：$u_0=\tilde F(5)=F(3)$ 是余数，$u_1,\dots,u_R$ 是商式 $\tilde Q(Z)=Q(-2+Z)$ 的系数，其中

$$F(Y)=(Y-3)Q(Y)+F(3),\qquad Q(Y)=\sum_{j<R}h_jY^{R-1-j},$$

$$h_0=a,\qquad h_{j+1}=3h_j+2^{s_j}.$$

$s_j$ 是第 $j$ 个奇数步的位置。$h_j=2^{s_j}y_j$，$y_j$ 是从 $a$ 出发、强制按 $w$ 走到第 $j$ 个奇数步时的（有理）点。`det_B` 只用了 $BL$ 的对角线，第一行其余 $R$ 个整数被丢掉了。

## 5. 第一行的 R 个整数：下取整与进位

取 $a=q_0=\lfloor c/D\rfloor$。记第 $t$ 个旋转的分子为 $c_t$，有理循环点为 $x_t=c_t/D$，写

$$c_t=q_tD+r_t,\qquad q_t=\lfloor x_t\rfloor,\quad 0\le r_t<D .$$

旋转递推 $2c_{t+1}=3^{b_t}c_t+b_tD$（`odd_rotation_iff` 证明内部所用）给出**下取整进位**

$$\kappa_t=2q_{t+1}-3^{b_t}q_t-b_t,\qquad \kappa_tD=3^{b_t}r_t-2r_{t+1}$$

（`carry_step`）。它是 README「G2 的局部进位形式」在窗口长度 $L=0$、$\kappa=1$ 时的特例。

**(a) 范围**（`carry_bounds`）：$b_t=0$ 时 $\kappa_t\in\{-1,0\}$，$b_t=1$ 时 $\kappa_t\in\{-1,0,1,2\}$。

**(b) 进位加权分子**（`carryNum_mul`，`carryNum_cycle`）。令 $E_0=0$，$E_{t+1}=3^{b_t}E_t+2^t\kappa_t$，这与 $c=\texttt{wRem}$ 的递推相同，只是权重由 $b_t$ 换成 $\kappa_t$。则

$$E_tD=3^{o_t}r_0-2^tr_t,\qquad E_S=-r_0 .$$

也就是说，$c\bmod D$ 等于进位串的「分子」取负。整数循环 ⇔ 所有 $\kappa_t=0$（`carry_zero_of_rem_zero`，`rem_zero_of_carry_zero`）。

**(c) 第一行的 $h_j$**。代入 $a=q_0$：

$$h_j=2^{s_j}q_{s_j}-E_{s_j}.$$

所以 $B$ 消元后第一行（换回 $Y$ 坐标）是

$$\bigl[\;r_0\;\big|\;2^{s_j}\lfloor x_{s_j}\rfloor-E_{s_j}\;(j<R)\;\bigr],$$

即「余数 | 下取整轨道减去累计进位」。$r_0=0$ 时 $E\equiv0$，第一行就是整数轨道本身。

## 6. 与 odd_rotation_iff 的联系：奇偶失配

$D$ 为奇数，$3^{b}$ 为奇数，所以（`rem_parity`，`carry_parity`）

$$r_t\equiv q_t+b_t\pmod 2,\qquad \kappa_t\equiv r_t\pmod 2 .$$

因此 `odd_rotation_iff` 可以改写为：

> **满秩 ⇔ 存在 $t$，使 $\lfloor x_t\rfloor$ 的奇偶与串的第 $t$ 位不符 ⇔ 存在奇数进位。**

整数循环的每个点都按自己的奇偶走；非整数的有理循环，它的下取整轨道至少在一处「走错」奇偶。这把 G8 变成一个关于 $\lfloor x_t\rfloor \bmod 2$ 的问题，不再需要余数的具体值。

## 7. 数值

`g8_split.py` 对 $S\le 11$ 的全部串、候选 $a\in[0,\lfloor c/D\rfloor+2]$ 核对了第 1–4 节（16812 例），对 $S\le 14$ 的全部串核对了第 5–6 节的每条恒等式。

失配位置的占比（非整数串）：平均约 0.49，与「下取整奇偶是随机的」一致；但最小值可以小到只有 **1 处**。在 G8 关心的范围（$R\ge3$，$S<2R$，以奇数步开头的代表）中（`python -B g8_split.py --min 18`）：

| S | 最少失配数 | 例（R，串） |
|---|---|---|
| 13 | 2 | 7, `1110100101010` |
| 15 | **1** | 9, `111101110100100` |
| 16 | 2 | 9, `1111101100001010` |
| 17 | **1** | 10, `11111011101001000` |
| 18 | 2 | 10, `111110110000101010` |

所以不能指望「失配数随 S 增长」这样的下界；G8 的困难集中在只有一两处失配的串上，这些串的有理循环非常接近整数循环。

## 8. 还可以往下做的

1. **单失配串的结构。** 只有一处失配时，进位串几乎全为偶数（多数为 0），由 (b)，$r_0=-E_S$ 由极少几项决定。刻画这类串（是否总有很小的 $q$ 或特殊的块结构）可能给出 G8 的一个可证子族。
2. **进位的 2 进结构。** $r_0=-\sum_u 3^{R-o_{u+1}}2^u\kappa_u$ 把 $r_0$ 写成以 $2^u$ 为权的进位展开，可与 G7-polynomial §5 的 2 进赋值公式对照。
3. **把 `odd_rotation_iff` 证明内部的旋转递推提成公开引理**，再把第 5–6 节在 Lean 中直接实例化到 `wRem (rotN w S t) S`。目前 G8Split.lean 只证明了抽象序列版本。
