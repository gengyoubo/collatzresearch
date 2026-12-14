# G9 的非整除一侧：非整数部分的等比结构

接续 [G9](G9.md)。设 $\gcd(S,R)=1$，$D=2^S-3^R>0$，$w$ 为本原串。$x_i=c_i/D$ 为合并映射有理循环的 $R$ 个奇数点，满足 $2^{a_i}x_{i+1}=3x_i+1$。记 $G=\gcd(D,c(w))$，$q=D/G$。复核脚本为 [g9_progression_check.py](g9_progression_check.py)。

## 1. 用户推导的精确形式

**高度。** 令 $m_0=0$，$m_{i+1}=m_i+Ra_i-S$，再整体平移使 $\min m_i=0$。由 $\sum a_i=S$，这组高度闭合。它们就是奇数步起点在[互质步数笔记](G7-coprime.md)第 1 节中的高度，所以
$$
U(X):=\sum_iX^{m_i}=[R]\,F(X),
$$
其中 $F$ 是高度多项式。又 $m_{i+1}-m_i\equiv-S\pmod R$，所以 $m_i\bmod R$ 两两不同。

**引理 1.1。** 在 $K=\mathbb Q(\alpha)$（$\alpha^R=2$）中，
$$
Q:=\sum_ix_i\alpha^{m_i}\quad\text{是}\quad(\alpha^S-3)Q=U(\alpha)\ \text{的唯一解}.
$$
证明：把 $3x_i=2^{a_i}x_{i+1}-1$ 代入 $3Q$，再用 $\alpha^{m_i+Ra_i}=2^{a_i}\alpha^{m_i}$ 和 $m_{i+1}+S=m_i+Ra_i$，$x$ 的各项两两抵消，只剩 $\sum_i\alpha^{m_i}$。唯一性来自 $\alpha^S\ne3$。

因此 $Q=\sum_ja_j\alpha^j$ 的系数为 $a_{m_i\bmod R}=2^{\lfloor m_i/R\rfloor}x_i$，这就是“$a_{j_i}=2^{k_i}x_i$”。

**公分母。** 一个有理循环的各个奇数点有相同的既约分母 $q=D/G$。所以 $t_j=qa_j$ 是整数，$t_{j_i}=2^{k_i}y_i$，其中 $y_i=qx_i=c_i/G$。由 $\gcd(c/G,D/G)=1$ 得 $\gcd(t_j,q)=1$。

**关键一步的成立条件。** 推出 $\alpha\cdot qQ\equiv\theta\cdot qQ\pmod q$ 需要两点：

1. $q\mid D$；
2. $\gcd(S,R)=1$。

在这两个条件下，[代数桥梁](CollatzLean/AlgebraBridge.lean)在 $\mathbb Z/q$ 上成立，即 $(\mathbb Z/q)[X]/(X^R-2,X^S-3)\simeq\mathbb Z/q$，$X\mapsto\theta$。所以在 $A_q=(\mathbb Z/q)[X]/(X^R-2)$ 中 $\alpha-\theta\in(\alpha^S-3)A_q$。又 $(\alpha^S-3)\,qQ=qU(\alpha)\equiv0$，所以 $(\alpha-\theta)\,qQ\equiv0$。

比较基 $\alpha^j$ 的系数：$j\ge1$ 时 $t_{j-1}\equiv\theta t_j$；常数项给出 $2t_{R-1}\equiv\theta t_0$，与前者相容。于是
$$
\boxed{t_j\equiv t_0\,\theta^{-j}\pmod q.}
$$

**等价的一行证明。** 由 $2^{a_i}y_{i+1}=3y_i+q\equiv3y_i$ 得 $y_{i+1}\equiv3\cdot2^{-a_i}y_i=\theta^{S-Ra_i}y_i$，所以
$$
\boxed{y_i\equiv y_*\,\theta^{-m_i}\pmod q,}
$$
其中 $y_*$ 是高度为 0 的那个奇数点的分子。用户的结论就是这个式子在基 $\alpha^j$ 下的写法。它是旋转递推在剩余类层面的投影。

## 2. 非整除时得到的条件（$q>1$）

**(N1) 全有或全无。** 所有奇数点的分子 $y_i$ 都与 $q$ 互质。只要一个奇数点不是整数，所有奇数点都不是，而且分母都恰为 $q$。

**(N2) 非整数部分只有一个自由度。** 在 $A_q$ 中，$\operatorname{Ann}(\alpha-\theta)$ 是由 $e_\theta=\sum_j\theta^{-j}\alpha^j$ 生成的秩 1 模，因为 $(\alpha-\theta)e_\theta=2\theta^{1-R}-\theta=0$。所以
$$
Q\equiv\frac{t_0}{q}\,e_\theta\pmod{\mathbb Z[\alpha]},
$$
整个“非整数部分”由一个单位 $t_0\bmod q$ 决定。

**(N3) 分数部分两两不同。** 若 $\operatorname{ord}_q\theta>\max m_i$，则 $R$ 个分数部分 $\{x_i\}=(y_i\bmod q)/q$ 两两不同。注意 $x_i$ 互不相同并不能推出这一点。由 G7-coprime 第 3.1 节的格点估计，$\operatorname{ord}_q\theta\ge0.985(\ln q)^2$，而 $\max m_i<Rb$，所以 $\ln q>0.49S$ 时条件自动成立。典型情形下 $q$ 接近 $D$，满足这个条件。

**(N4) 奇数点之和（新）。** 对 (N1) 的数列求和，并用 $[R](\theta^{-1})=\theta/(2(\theta-1))$（这是单位）：
$$
\sum_iy_i\equiv y_*\,U(\theta^{-1})=y_*\,\frac{\theta}{2(\theta-1)}\,F(\theta^{-1})\pmod q .
$$
因此
$$
\boxed{\sum_ix_i\ \text{的既约分母}=\frac{q}{\gcd\big(q,\ F(\theta^{-1})\big)}.}
$$
$F(\theta)$ 决定 $q$，即 $G=\gcd(D,F(\theta))$；$F(\theta^{-1})$ 决定奇数点之和还剩多少分母。特别地，$\sum_ix_i\in\mathbb Z$ 当且仅当 $q\mid F(\theta^{-1})$。

**(N5) 对 G9 的重述。** 由 (N1)，$D\mid c(w)$ 当且仅当 $Q\in\mathbb Z[\alpha]$，当且仅当常数项 $a_0=\frac1R\operatorname{Tr}_{K/\mathbb Q}Q$ 是整数（$0<j<R$ 时 $\operatorname{Tr}\alpha^j=0$）。所以 G9 也可以写成：对充分长的本原串，
$$
\frac1R\sum_{\zeta^R=1}\frac{U(\zeta\alpha)}{\zeta^S\alpha^S-3}\notin\mathbb Z .
$$
这是 $x=c/D$ 的预解式写法。$\zeta=1$ 一项的分母 $\alpha^S-3\approx3\Delta/R$ 很小，是主项。

## 3. 能力与边界

* 第 1、2 节的结论对每个有理循环都成立，也就是对每个 $3x+q$ 循环（取 $q=D/G$）都成立。它们描述的是 $q>1$ 时非整数部分的形状，本身不能用来证明 $q>1$。由 [G3.2-negation](G3.2-negation.md) 第 4 节，任何对所有 $3x+q$ 循环成立的性质，都无法单独排除 $q=1$。
* 它们的用处是给出非整除一侧的标准形式：
  - 非整数部分是一个 $\theta$ 等比数列，自由度为一个单位；
  - $q$ 由 $F(\theta)$ 决定，奇数点之和的分母由 $F(\theta^{-1})$ 决定；
  - 对每个 $p\mid q$，所有分子都是模 $p$ 的单位，并沿高度按 $\theta_p^{-1}$ 等比变化。

  若要证明某个 $p\mid D$ 是见证素数（$p\nmid G$），可以检验这些性质能否与 $p\mid G$ 共存。
* 下一步可做：把 (N4) 推广到 $\sum_iy_i\theta^{km_i}\equiv y_*U(\theta^{k-1})$，即一族由 $F(\theta^{k})$ 控制的分母；再看 $F(\theta)$ 与 $F(\theta^{-1})$ 能否同时为零，即 $q$ 与奇数点之和的分母之间的关系。

## 4. 数值核对

对 $5\le S\le17$、$\gcd(S,R)=1$ 的全部 4085 个旋转类（均有 $q>1$），逐类检验：

1. $Q$ 的系数公式与 $(\alpha^S-3)Q=U(\alpha)$，用精确有理运算；
2. 公分母等于 $D/G$，且 $\gcd(t_j,q)=1$；
3. 等比关系 $t_j\equiv t_0\theta^{-j}$ 与 $y_i\equiv y_*\theta^{-m_i}$；
4. $\sum y_i\equiv y_*U(\theta^{-1})$；
5. $\operatorname{ord}_q\theta>\max m$ 时分数部分两两不同；
6. $\sum x_i$ 的既约分母等于 $q/\gcd(q,F(\theta^{-1}))$。

六项全部通过。运行 `python -B g9_progression_check.py`，约 1 分钟。

## 5. 按 q 划分，以及 p | G 的来源

[g9_dichotomy.py](g9_dichotomy.py) 补充了非整除一侧的整体图像。

**按 q 划分。** 对本原串，$q=D/G$ 与“一个元素与 $q$ 互质的本原 $3x+q$ 整数循环”一一对应。

证明：由 $qc=Dx$ 得 $D/G\mid q$。又 $\gcd(x,q)=1$，所以 $q/(D/G)=1$。

G9 就是 $q=1$ 这一类只有有限个。由于 $q$ 是 $D$ 的大于 1 的因子，$q\ge p_{\min}(D)$。特别地，$D$ 为素数时，非整除必然给出 $G=1$。

**p | G 的两种来源。** 设 $p\mid D$，$n=\operatorname{ord}_p\theta$。

* **代数来源：** 若 $\Phi_n\mid F$，则所有满足 $\operatorname{ord}_p\theta=n$ 的 $p\mid D$ 同时整除 $G$。
* **偶然来源：** 否则 $F(\zeta_n)\ne0$，且 $p\mid G$ 当且仅当次数为 1 的素理想 $(p,\zeta_n-\theta_p)$ 整除 $F(\zeta_n)$。

由 $F(1)=1$ 和 $\Phi_{\ell^k}(1)=\ell$，$\Phi_{\ell^k}$ 永远不整除 $F$，所以代数来源只出现在 $n$ 不是素数幂的情形。在 $S\le18$ 的 5851 个类上，对 $\ell\le11$、$k\le3$ 逐一检验，确实一次也没有出现。

**数值（$8\le S\le24$，$\gcd(S,R)=1$，全部旋转类）。**

* $G=1$ 的类数与 $N\prod_{p\mid D}(1-1/p)$ 高度一致，例如：
  - $(24,13)$：94379 对 94380；
  - $(23,13)$：40073 对 39794。
* $p\mid G$ 事件中，代数来源 536 次，偶然来源 26101 次。
* 最小的 $q$ 有时就是 $D$ 的最小素因子，例如 $(23,12)$ 的 31；有时更大，例如 $(17,9)$ 为 29，而 $p_{\min}=23$。

**最接近整除的例子。** $3x+q$ 循环给出 $G\ge D/q$。$q<400$ 时，$\ln q/\ln D$ 最小的几例是：

| $q$ | $S$ | $R$ | $\ln q/\ln D$ |
|---|---|---|---|
| 371 | 222 | 114 | 0.038 |
| 313 | 200 | 115 | 0.042 |
| 253 | 162 | 89 | 0.049 |
| 143 | 140 | 80 | 0.051 |

所以在可观测范围内，非整除一侧没有形如 $q\ge D^\delta$ 的统一余量。G9 必须区分 $q=1$ 和 $q=371$ 这样的小 $q$。

复核：`python -B g9_dichotomy.py`，约 15 分钟。
