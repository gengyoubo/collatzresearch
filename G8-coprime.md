# 旧版 G8　互质窗口的接合矩阵满秩猜想

本文保留旧版的窗口条件与接合差 $d$。面向最小周期上界的新版见[命题 G8](G8.md)。

**状态　待证。** 满秩与 $d\ne0$ 的等价关系是恒等式的推论。G8Coprime 要求对下面的全部奇偶串和共同候选证明满秩。

## 1. 命题

设 $S,R$ 为整数，满足
$$
 3\le R<S<2R,\qquad \gcd(S,R)=1,\qquad D=2^S-3^R>0.
$$
令 $w$ 为长 $S$、含 $R$ 个 1 的循环奇偶串，从前缀高度最高点起算。即若前 $i$ 位有 $r_i$ 个 1，则 $Ri-Sr_i\le0$ 对所有 $0\le i\le S$ 成立。将 1 的位置从 0 起编号为 $s_0<\cdots<s_{R-1}$，令
$$
 c(w)=\sum_{j=0}^{R-1}2^{s_j}3^{R-1-j}.
$$

取 $N=\lfloor S/2\rfloor$。对任意 $k,\ell\ge0$ 且 $k+\ell=N$，固定 $w$ 的首 $k$ 位和末 $\ell$ 位。令 $I_{k,\ell}$ 为满足同样的 $S,R$、最高点条件和这两个窗口的所有串的分子从最小到最大的闭区间。令 $b_\ell$ 为末 $\ell$ 位中的 1 的个数。称 $a\in\mathbb N_0$ 为**共同候选整数**，若对每个这样的窗口都有
$$
 aD\in I_{k,\ell},\qquad aD\equiv c(w)\pmod{2^k3^{b_\ell}} .
$$

定义
$$
 F_{w,a}(Y)=a(Y^R-2^S)+\sum_{j=0}^{R-1}2^{s_j}Y^{R-1-j},
 \qquad F_{w,a}(-2+Z)=\sum_{j=0}^R A_j Z^j.
$$
由整数系数 $A_j$ 构造 $(R+1)\times(R+1)$ 矩阵
$$
 B_{R+1}(w,a)=
 \begin{pmatrix}
 A_0&A_1&A_2&\cdots&A_R\\
 -5&1&0&\cdots&0\\
 0&-5&1&\cdots&0\\
 \vdots&&\ddots&\ddots&\vdots\\
 0&\cdots&0&-5&1
 \end{pmatrix}.
$$

**G8Coprime 猜想**　对每个满足上述条件的 $S,R,w$ 及其每个共同候选整数 $a$，都有
$$
 \boxed{\operatorname{rank}_{\mathbb Q} B_{R+1}(w,a)=R+1.}
$$
没有共同候选的串自动满足该命题。满秩取在有理数域上，等价于整数行列式非零。

## 2. 已证的等价关系

将第一行展开，其代数余子式依次为 $1,5,\ldots,5^R$，故
$$
 \det B_{R+1}=\sum_{j=0}^R 5^j A_j=F_{w,a}(3)=c(w)-aD.
$$
也可以直接看核。后 $R$ 行强迫 $v_{j+1}=5v_j$，故唯一可能的非零核方向为 $(1,5,\ldots,5^R)^{\mathsf T}$。若不满秩，秩恰为 $R$。

取 $w=UEW$，其中 $|U|=|W|=N$，$|E|\in\{0,1\}$，分别含 $u,e,b$ 个 1。各段的 $c$ 按本段内的位置计算，空串的 $c$ 为 0。两端窗口同余保证下列 $P,B'$ 为整数。令
$$
 P=\frac{3^u a+c(U)}{2^N},\quad
 B'=\frac{2^N a-c(W)}{3^b},\quad
 d=3^eP+c(E)-2^{|E|}B'.
$$
由[接合恒等式](G7.1-counterexample.md)得
$$
 \det B_{R+1}=2^N3^b d,\qquad
 \boxed{d\ne0\iff \operatorname{rank}_{\mathbb Q}B_{R+1}=R+1.}
$$

## 3. 与原问题的关系

在本命题的互质参数范围内，
$$
 \boxed{\mathrm{G8Coprime}\iff \text{对所有合格的 }w,\ D\nmid c(w)
 \iff \text{对所有合格的 }w,\ H<D.}
$$
若 $D\mid c(w)$，则 $a=c(w)/D$ 本身就是每个窗口的共同候选，因为原串 $w$ 是每个窗口的一种合法补全。此时矩阵奇异。反过来，任何奇异的候选矩阵都给出 $c(w)=aD$。这个归约不依赖相邻窗口的相容性估计。

最后一个等价使用[三切口定理](G7-three-cuts.md)。由 $Sr_2\ge 2R>S$ 得 $r_2=2$，故当前起点恰好满足前两步为奇数步的要求。取该起点的三切口公因子 $H$，则 $H<D\iff D/\gcd(c(w),D)>1$。这里的 G8Coprime 没有覆盖 $\gcd(S,R)>1$ 的情形。

[G7.1 的反例](G7.1-counterexample.md)说明共同候选可能存在。取其中 $(S,R,a)=(27,17,47)$，有 $d=5$，故 $\det B_{18}=29859840$，秩为 18。该例也说明在模 5 下奇异仍可能在有理数域上满秩。

[接合差笔记](G7-defect.md)记录了 $S\le10000$ 的计算检验。其 15 对共同候选均有 $d\ne0$。有限验证不构成 G8Coprime 的一般证明。

## 4. Lean 验证范围

[G8.lean](CollatzLean/G8.lean) 中的 `Collatz.G8Coprime` 是命题定义。运行 `lake build CollatzLean.G8` 可复核以下结果。

* `Collatz.G8.det_B` 证明对任意次数不超过 $R$ 的整系数多项式都有 $\det B_{R+1}=F(3)$。
* `Collatz.G8.rank_iff_defect` 在给定 $c(w)-aD=Md$ 和 $M\ne0$ 时证明第 2 节的满秩判据。接合恒等式的代数部分见 [G7Defect.lean](CollatzLean/G7Defect.lean)。
* `Collatz.G8Coprime_iff_not_dvd` 证明 G8Coprime 等价于该参数范围内所有最高点起算的串都满足 $D\nmid c(w)$。与 $H<D$ 的联系在第 3 节用纸笔推导。
