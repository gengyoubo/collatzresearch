# G9　下降次数与多项 abc

缘起：“对任意常数 $c$，满足 $d(C)\le c\log|C|$ 的循环只有有限个”在形式上像 abc 猜想（“对任意 $\varepsilon$，质量超过 $1+\varepsilon$ 的三元组只有有限个”）。本文说明这个相似不是巧合：下降次数恰好是一个 S-单位方程的项数。复核脚本为 [g9_nterm_check.py](g9_nterm_check.py)。

## 1. 循环方程是 $2d+1$ 项的 S-单位方程

取 $3x+q$ 循环（$q=1$ 即 Collatz），从最小元 $x$ 起算。最小元必是奇数，且由一个偶数步到达，所以它是某个奇数段的起点，奇偶串满足 $w_0=1$、$w_{S-1}=0$。设共有 $d$ 个奇数段，第 $r$ 段起点 $\sigma_r$、长度 $k_r$、此前 1 的个数 $J_r$，记 $\tau_r=\sigma_r+k_r$。

一段连续奇数步对 $c(w)$ 的贡献可以缩成两项：
$$
\sum_{i<k}2^{\sigma+i}3^{R-1-J-i}=2^{\sigma}3^{R-J}-2^{\sigma+k}3^{R-J-k}.
$$
代入 $xD=q\,c(w)$，并把 $r=0$ 的一项 $q3^R$ 并入 $x3^R$，得
$$
\boxed{x\,2^S-(x+q)\,3^R-q\sum_{r\ge1}2^{\sigma_r}3^{R-J_r}+q\sum_{r=0}^{d-1}2^{\tau_r}3^{R-J_{r+1}}=0 .}\tag{1}
$$
这是 $n=2d+1$ 项的和。其中只有两项的系数 $x$、$x+q$ 不是 $\{2,3\}\cup\{p\mid q\}$-单位，其余 $2d-1$ 项都是 S-单位。

$q=1$ 时，所有项都被 $2^{k_0}$ 整除，因为 $2^{k_0}\mid x+1$。除去它后公因子为 1。

**对照表。**

| abc（三项） | 循环方程 (1) |
|---|---|
| 项数 3 | 项数 $n=2d+1$，$d$ 为下降次数 |
| $\operatorname{rad}(abc)$ | $\operatorname{rad}\prod a_i\mid 6x(x+1)$ |
| 质量 $\log c/\log\operatorname{rad}$ | $\lambda\approx S\ln2/(2\ln x)$ |
| 质量 $>1+\varepsilon$ 的只有有限个 | $d\le c\log R$ 的只有有限个 |

由 [G9-inequality](G9-inequality.md) 的 (1)，再加 Simons–de Weger 的 $\Delta$ 下界，有 $x<162R^{14.3}$，所以 $\lambda\gtrsim R/(26\ln R)$。假想的 Collatz 循环是一个项数为 $2d+1$、质量约为 $R/\ln R$ 的“多项 abc 例子”。

## 2. 由此得到的阶梯

1. **三项（$d=1$）。** 方程化为 $x2^B-\frac{x+1}{2^R}3^R+1=0$，abc 直接排除大的 1-循环。初等的 $x\ge2^R-1$ 已经足够，所以这一级不新，相当于 Steiner 的结果。
2. **固定项数，无条件但不有效。** 除 $x,x+1$ 两项外都是 S-单位。对这类和，abc 型不等式是定理而不是猜想：按 Evertse 1984 关于 S-单位和的定理，对固定 $n$、固定 $S$，非退化且公因子为 1 的和满足
   $$\prod_i\Big(|a_i|\prod_{p\in S}|a_i|_p\Big)\ \ge\ C(n,\varepsilon,S)\,\max|a_i|^{1-\varepsilon}.$$
   这一形式是凭记忆写的，原文见 Numdam，确切假设还要核对。用于 (1)：左边即两项的 $S'$ 部分之积，至多 $x(x+1)$，于是 $S\ln2\le(1+O(\varepsilon))\ln x+O_{n,\varepsilon}(1)$。所以每个固定的 $d$ 只有有限个循环，这就是 Brox 推论的无条件版本。
3. **项数随 $R$ 缓慢增长：$d/\ln R\to\infty$。** 常数 $C(n,\varepsilon)$ 不有效、对 $n$ 的依赖未知，不能直接取 $n\sim c\log R$。[G9-width](G9-width.md) 第 4、5 节的做法是把弧切成每组 $K$ 段，只对固定项数使用子空间定理，再迭代。“对任意 $c$ 有限”的形状正是从这里来的：它对应 abc 的“对任意 $\varepsilon$ 有限”。
4. **条件结论：一致的多项 abc 给出 $d\gg R/\ln R$。** Browkin–Brzeziński 的 $n$ 项猜想说：非退化、公因子为 1 的 $n$ 项零和满足 $\max|a_i|\le C(n,\varepsilon)\operatorname{rad}(\prod a_i)^{2n-5+\varepsilon}$。若常数满足 $\ln C(n,\varepsilon)=o(R)$（$n\le R$），用于 (1) 得
   $$(S-1)\ln2\le(4d-3+\varepsilon)\ln(3x(x+1))+o(R)\quad\Longrightarrow\quad d\ \ge\ \frac{R}{104\ln R}(1-o(1)).$$
   注意两点：猜想本身只对固定 $n$ 陈述，这里要的是对 $n$ 一致的版本；若出现消失的子和，需要分拆后单独处理，这里没有展开。

## 3. 到线性需要什么，以及它为什么不能只靠 abc

令
$$\kappa=\frac{\ln\max|a_i|-\ln\prod_i(a_i\ \text{的}\ S'\ \text{部分})}{n}.$$
它衡量的是：每多一项，S-单位和能“节省”多少对数。

**Collatz 一侧。** 对 $q=1$ 的循环，$\kappa n\ge S\ln2-\ln(x+1)$。又因为 $d\le B=S-R$，有 $n\le2B+1$，所以
$$\kappa\ \ge\ \frac{\ln3}{2\log_2(3/2)}-o(1)=0.9390\ldots$$
因此，若对 $S=\{2,3\}$ 的这一形状的和，能证明一致不等式 $\kappa\le\kappa_0+o(1)$、且 $\kappa_0<0.939$，就排除了所有大的 Collatz 循环。这是 G9 的一个充分条件。

**一般的 S-单位和做不到这一点。** 把 $3^R$ 写成非相邻形式（NAF，二进制数字取 $0,\pm1$）：
$$3^R-\sum_i\epsilon_i2^{e_i}=0 .$$
所有项都是 $\{2,3\}$-单位，公因子为 1，没有消失的子和（$\pm2^{e}$ 两两不同的和不能为零）。项数约为 $R\log_23/3$，所以
$$\kappa\to3\ln2=2.079\ldots$$

| $R$ | 项数 $n$ | $\kappa$ |
|---|---|---|
| 20 | 12 | 1.848 |
| 100 | 59 | 1.868 |
| 1000 | 538 | 2.042 |
| 10000 | 5318 | 2.066 |

因此，任何只依赖“项是 $\{2,3\}$-单位”的一致不等式，$\kappa_0$ 都不小于 $3\ln2$，远高于需要的 0.939。要走到线性，必须用到 (1) 的具体结构：项成对出现，且指数 $(\sigma,R-J)$ 沿阶梯单调。这正是 [G9-ABC](G9-ABC.md) 第 0 节中的阶梯（滤子）结构。

## 4. 数值（[g9_nterm_check.py](g9_nterm_check.py)）

* 恒等式 (1) 在 990 个随机提升的有理循环上全部成立。
* $3x+q$ 循环，$q\le2000$，最小元 $\le3000$：
  - $\lambda/(2n-5)$ 最大为 0.21，Browkin–Brzeziński 指数远不紧。
  - $n=3$ 的 1323 个，三项 abc 质量最大 0.98。
  - $\kappa$ 最大 2.20（$q=1007$，$S=16$，$R=4$，$d=1$）；$R\ge30$ 的 1142 个，$\kappa$ 均值 1.25。
  - $R\ge10$ 时 $d/R$ 最小 0.18；$R\ge30$ 时 $d/R$ 均值 0.49。
* 这里 $S$ 包含 $q$ 的素因子，所以这些 $\kappa$ 是“多一个素数”时的值。它们都超过 0.939，与第 3 节一致：一般的 S-单位和的节省量太大。

## 5. 判断

* **对应是精确的。** 下降次数是项数，“对任意 $c$，$d\le c\log R$ 有限”就是固定项数 S-单位和的有限性。项多数是 S-单位，所以这一层的 abc 是定理（Evertse、子空间定理），这解释了它为什么能无条件证明，也解释了它为什么不有效。
* **能推到多远。**

  | 前提 | 结论 |
  |---|---|
  | 无条件、有效（Brox） | $d\ge2\log R$ |
  | 无条件、不有效（Evertse / G9-width） | $d/\ln R\to\infty$ |
  | 一致的 $n$ 项 abc 猜想 | $d\gg R/\ln R$ |
  | 对 (1) 这一形状的一致 $\kappa_0<0.939$ | G9 |

* **最后一级不能只靠 abc。** NAF 例子说明，对一般 $\{2,3\}$-单位和，$\kappa$ 可达 $3\ln2$。所以最后一级必须用到循环的阶梯结构，不能从任何只看“项是 S-单位”的 abc 型命题得到。
* **可做的下一步。**
  - 在阶梯约束下求 $\kappa$ 的上确界。把 NAF 换成“成对、指数单调”的表示，看最大节省能否压到 0.939 以下。这是一个纯组合问题，可以先做数值。
  - 核对 Evertse 定理的确切形式。

## 来源

* Evertse, [On sums of S-units and linear recurrences](https://www.numdam.org/item/CM_1984__53_2_225_0)，Compositio Math. 53 (1984)
* [n-conjecture（Browkin–Brzeziński）](https://Www.Wikipedia.org/wiki/N_conjecture)；[Improved lower bounds for strong n-conjectures](https://arxiv.org/pdf/2409.13439)
* Brox 与 Simons–de Weger 见 [G9-width-literature.md](G9-width-literature.md)
