# G9　从精确整除推出相反的大小要求

**结论。** 假设一个本原串满足 $D\mid c(w)$，其周期点必须既足够分散，又服从由奇偶串高度给出的上界。由此得到三个排除判据。特别地，$R\ge10^6$ 时，与任一同参数机械词相差至多 $\sqrt R$ 个位置的本原串不能整除。此结论不要求 $\gcd(S,R)=1$。一般的 [G9](G9.md) 仍待证。

## 1　唯一的起始反设

取长 $S$、含 $R\ge2$ 个 1 的本原串，1 的位置为 $s_0<\cdots<s_{R-1}$，延拓 $s_{i+R}=s_i+S$。假设
$$
D=2^S-3^R>0,\qquad D\mid c(w),\qquad
c(w)=\sum_{i=0}^{R-1}2^{s_i}3^{R-1-i}.
$$
由 $2c_{t+1}=3^{w_t}c_t+w_tD$ 和 $D$ 为奇数，所有旋转商 $n_t=c_t/D$ 都是正整数。模 2 给出 $n_t\bmod2=w_t$，于是 $n_{t+1}=T(n_t)$。本原性保证 $n_0,\ldots,n_{S-1}$ 互异，且不含 1 和 2。令 $x_i=n_{s_i}$，$a_i=s_{i+1}-s_i$，则
$$
2^{a_i}x_{i+1}=3x_i+1,\qquad
\Delta=S\ln2-R\ln3=\sum_i\ln(1+1/(3x_i)),\qquad
\eta=1-e^{-\Delta}=D/2^S.
$$
由 $3<3+1/x_i<4$ 得 $3R/2<S<2R$。下文所有矛盾均从本节假设出发，不预设 G9 或任何四次节省上界。

## 2　第一侧。奇偶串控制点的大小

定义奇数切口高度、跨度和权重
$$
m_i=Rs_i-Si,\qquad W=\frac{\max_i m_i-\min_i m_i}{R},\qquad
\pi_i=\frac{2^{m_i/R}}{\sum_j2^{m_j/R}} .
$$
从第 $i$ 个奇数点写整圈分子，使用
$s_{i+j}-s_i=jS/R+(m_{i+j}-m_i)/R$，得到
$$
x_i=\frac{\sum_{j=0}^{R-1}2^{(m_{i+j}-m_i)/R}e^{j\Delta/R}}{3(e^\Delta-1)} .
$$
由 $1\le e^{j\Delta/R}< e^\Delta$ 得
$$
\frac1{3(e^\Delta-1)\pi_i}\le x_i<
\frac1{3\eta\pi_i}\le\frac{R2^W}{3\eta}.
$$
最大点一定紧跟在奇数步后，否则其前驱更大。因此
$$
\boxed{X:=\max_t n_t=\frac{3\max_i x_i+1}{2}
<\frac{R2^W/\eta+1}{2}.}\tag{1}
$$
这部分的仿射公式甚至适用于有理循环。下面使用整数性。

## 3　第二侧。小区间容不下足够多的奇偶前缀

令 $U(k,j)$ 为所有长 $k$ 的二进制串中，最大的 $j$ 个 1 的个数之和。即按 $r=k,k-1,\ldots,0$ 依次取至多 $\binom kr$ 份 $r$，共取 $j$ 份。

若 $X<2^k$，各起点长 $k$ 的奇偶前缀两两不同。因为相同前缀给出
$2^k(T^k n-T^k n')=3^r(n-n')$，所以 $2^k\mid n-n'$，与两点不同且均在该区间内矛盾。每个 1 恰被 $k$ 个环形窗口计入，于是
$$
\boxed{X<2^k\quad\Longrightarrow\quad S\le2^k,\quad kR\le U(k,S).}\tag{2}
$$
故只要 (1) 迫使 $X<2^k$，但 $S>2^k$ 或 $U(k,S)<kR$，就证明 $D\nmid c(w)$。

### 不用逐串枚举的例子

取 $S=142,R=89,W\le4/3$。由 $2^{4/3}<8/3$，(1) 给出 $X\le248<256$。取 $k=8$，
$$
U(8,142)=8+8\cdot7+28\cdot6+56\cdot5+49\cdot4=708
<712=8\cdot89 .
$$
故这整类串均不整除。比如从 $s_i=\lfloor142i/89\rfloor$ 出发，将 $s_3$ 加 1，得到 $W=107/89$，属于被排除的非机械串。

进一步利用经过奇数步后不再被 3 整除，可将这个例子的范围扩大到 $W\le2$。(1) 此时给出 $X\le372$。在 $3\le n\le372,\ 3\nmid n$ 上直接计算每个起点前 9 步的奇数步数，最大的 142 项之和为 770，小于 $9R=801$。这一加强由[精确脚本](g9_inequality_check.py)核对。

### 长度无界时的初等判据

设 $p=\ln2/\ln3$，$h=-p\log_2p-(1-p)\log_2(1-p)=0.9499555\ldots$。对 $k=\lfloor\log_2 X\rfloor+1$，令 $r_t$ 为起点 $n_t$ 的 $k$ 位前缀重量。对 $u=p/(1-p)>1$，由算术几何平均和前缀互异，
$$
S u^{kR/S}\le\sum_tu^{r_t}\le(1+u)^k .
$$
这里 $R/S<p$，不能直接把左侧指数换成 $kp$。利用 $p-R/S=\Delta/(S\ln3)$，正确形式为
$$
S\le 2^{hk}\,u^{k\Delta/(S\ln3)}.
$$
由奇数点互异，$\Delta\le(1+\ln R)/3$。若 $X\ge S^2$，已有足够大的下界。否则 $k=O(\ln S)$，上式的额外因子为 $1+o(1)$，故 $X\gg S^{1/h}$。与 (1) 对照可知 $2^W/\eta\gg R^{1/h-1}$。下一节给出更强的形式。

## 4　最小的 j 个点给出局部不等式

将全圈各点排序为 $n_{(1)}<\cdots<n_{(S)}$，取最小的 $j$ 个点组成 $B$，令 $k=\lfloor\log_2 n_{(j)}\rfloor+1$。对任意 $t$，$T^t$ 是圈上的置换。特别地，
$$
\prod_{n\in B}T^k(n)\ge\prod_{n\in B}n .
$$
对 $B$ 上所有 $k$ 步轨道的乘法公式取对数相加。每个时间层的正修正项之和至多为整圈的 $\Delta$，也至多为 $(1+\ln j)/3$，因为这一层的 $j$ 个点互异。令 $r(n)$ 为 $k$ 步内的奇数步数，得
$$
jk\ln2\le(\ln3)\sum_{n\in B}r(n)+k\min\{\Delta,(1+\ln j)/3\}.
$$
由 $B$ 的前缀互异得到一个纯整数必要条件
$$
\boxed{3^{kR}\le 3^{U(k,j)}2^{k(S-j)}.}\tag{3}
$$
给定至少 $j$ 个点小于 $2^k$，也可直接取此 $k$。

**加强的排序下界。** 记 $\beta=1/h$。则存在绝对常数 $c>0$ 使
$$
\boxed{n_{(j)}\ge c\,j^\beta(\ln(2+j))^{\beta/2}.}\tag{4}
$$
只需证明 $j$ 充分大时的结论。若 $n_{(j)}\ge j^2$ 则显然。否则 $k=O(\ln j)$，上面的平均重量至少为 $pk-O(k\ln j/j)\ge pk-1$。因此
$$
j\le\sum_{n\in B}(r(n)-pk+2)
\le\sum_{r>pk-2}(r-pk+2)\binom kr
\ll 2^{hk}/\sqrt k .
$$
最后一步中首项附近的二项式系数由 Stirling 公式至多为 $O(2^{hk}/\sqrt k)$，向右各项系数之比最终统一小于某个 $q<1$，而 $\sum_{\ell\ge0}(\ell+1)q^\ell$ 收敛。利用 $k\ge\log_2 j$ 和 $2^k\le2n_{(j)}$ 即得 (4)。

令 $\pi_{[j]}$ 为第 $j$ 大的权重。至少有 $j$ 个奇数点不超过 $1/(3\eta\pi_{[j]})$，所以整除要求
$$
\boxed{\eta\,\pi_{[j]}j^\beta(\ln(2+j))^{\beta/2}\ll1\quad(1\le j\le R).}\tag{5}
$$
它只涉及给定的奇偶串，允许个别位置高度极端。特别地，由 $\pi_{[R]}\ge2^{-W}/R$ 得
$$
\boxed{\frac{2^W}{\eta}\gg R^{0.05268085\ldots}(\ln R)^{0.52634042\ldots}.}\tag{6}
$$
这里精确指数分别为 $\beta-1,\beta/2$。因此满足 $2^W/\eta=O(R^{\beta-1})$ 的任意一族本原串最终全被排除。若有固定正比例的 $\pi_i\ge c_0/R$，则 (5) 还要求 $\eta\ll R^{1-\beta}(\ln R)^{-\beta/2}$，无需假定 $W$ 有界。

## 5　不怕 $\Delta$ 很小的一类排除

**后续加强。** [G9 内积的分段估计](G9-inner.md) 将下文的 $\sqrt R$ 在 $R\ge10^6$ 时提高到 $1.61\sqrt R$，并把渐近下界常数从 $\sqrt2$ 提高到 $2$。下文保留统一窗口的短证明。

对于跨度很大的另一端，见[高度跨度与极小间隙](G9-width.md)。其中直接控制从高度最高切口到最低切口之间的奇数步数。

**定理。** 若 $R\ge10^6$，$w$ 为满足 $D>0$ 的本原串，且它与某个同长度、同重量的机械词在至多 $\sqrt R$ 个位置不同，则 $D\nmid c(w)$。这里计数的是不同位置数，允许这些位置相距很远。

用下机械词 $v_t=\lfloor(t+1)R/S+\rho\rfloor-\lfloor tR/S+\rho\rfloor$，允许任意实数相位。记 $d=\#\{0\le t<S:w_t\ne v_t\}$。由于重量相同，两种改动各有 $d/2$ 处。对任意循环区间，机械词的 1 的个数与区间长乘 $R/S$ 的误差小于 1。改动后误差小于等于 $1+d/2$。在 $[s_i,s_j)$ 上使用这一界得到
$$
W\le (S/R)(1+d/2)<2+d.
$$

记 $P_w(k)$ 为从整圈 $S$ 个切口得到的不同长 $k$ 前缀的个数。机械词至多有 $k+1$ 个，因为前缀由相位在单位区间内相对于 $\{-jR/S\},\,1\le j\le k$ 的位置决定。一个改动至多影响 $k$ 个起点，故
$$
P_w(k)\le k+1+dk .
$$
而整数整除结合 $2^k>X$ 要求 $P_w(k)=S$。

为选 $k$，使用 [Lagarias，《Ternary expansions of powers of 2》，引理 2.2 证明第 11 页](https://arxiv.org/pdf/math/0512006#page=11) 所引的 Simons–de Weger 对数线性形式下界，取其中 $k=R,l=S-R$，得到 $\Delta>R^{-13.3}/484$。由 $e^\Delta\ge1+\Delta$，
$$
1/\eta\le 1+1/\Delta<485R^{13.3}.
$$
结合 (1)，取 $k=\lceil W+14.3\log_2 R+10\rceil$，必有 $2^k>X$。于是整除强制
$$
\boxed{S\le 1+(d+1)k,\qquad k\le d+14.3\log_2 R+13.}\tag{7}
$$
若 $R\ge10^6$，则 $14.3\log_2 R+13\le0.3\sqrt R$，在端点成立且左边与 $\sqrt R$ 的比值递减。若 $d\le\sqrt R$，便有
$$
S\le1+1.3\sqrt R(\sqrt R+1)<1.5R<S .
$$
矛盾。这一分支完全没有使用 G9 或待证的四次节省。进一步在 (7) 中保留 $S/R$ 的系数，得任何 $R\to\infty$ 的整除族都必须满足 $\liminf d/\sqrt R\ge\sqrt2$。确实，在比值有界的子列上，两边除以 $S$ 得 $1\le d^2/(2R)+o(1)$。

## 6　与截图中的四次不等式如何接合

两张截图给出 $\mathcal V=\Omega(R^4)$ 和 $\mathcal V\le CR^{4-\varepsilon}$，未给出 $\mathcal V$ 的定义。以下区分一般逻辑与一个具体可检验的量。

**一般逻辑。** 若对所有 $R>N$ 的非平凡正整数最小循环有 $aR^4\le\mathcal V$，$a>0$ 为统一常数，再独立证明 $\mathcal V\le CR^{4-\varepsilon}$，则 $R\le\max(N,(C/a)^{1/\varepsilon})$。反向若 G9 成立，则 $R$ 有界，$S<2R$，周期点也有界（例如 $n\le3^S$），故任意固定的实值统计量都在这些循环上有界。这个方向不能当作独立上界。[Lean 证明](CollatzLean/G9.lean)将 $\mathcal V$ 保留为任意由起点和周期决定的实值函数。

**具体例子。** 另定义 $V_x=\sum_{i<j}(x_i-x_j)^2$，不假定它就是截图的量。令 $\bar x$ 为奇数点平均值。若 $a_i=1$，$x_{i+1}\ge3x_i/2$。若 $a_i\ge2$，由 $x_i\ge3$ 得 $x_{i+1}\le5x_i/6$。因此
$$
\frac1{36}\sum_i x_i^2
\le\sum_i(x_{i+1}-x_i)^2
\le4\sum_i(x_i-\bar x)^2
=\frac4R V_x .
$$
至少一半奇数点不小于全圈第 $\lfloor R/2\rfloor$ 小的点。用 (4) 得
$$
\boxed{V_x\gg R^{2+2\beta}(\ln R)^\beta,\qquad
2+2\beta=4.105361717\ldots.}
$$
旋转公式同时给出
$$
V_x\le R\sum_i x_i^2
\le \frac{R}{9\eta^2}\sum_i\pi_i^{-2}
\le\frac{R^4\,4^W}{9\eta^2}.
$$
当 $2^W/\eta=O(R^{\beta-1})$ 时，上界缺少下界所需的对数因子，得到矛盾。这里没有强求上界降到 $4-\varepsilon$ 次，改为同时推高下界。若 $W$ 大且 $\eta$ 极小，两侧可以相容。要证明一般 G9，还需排除那些同时通过 (3)、(5)、(7) 的串。仅从 $aR^4\le\mathcal V$ 无法推得一个更低的上界。

## 7　复核范围

* [Lean 定义和检验入口](CheckG9.lean)核对 G9 ⇔ G8 ⇔ G3，以及一般四次下界给定时的上界等价关系。第 2–5 节、$V_x$ 的具体上下界均为纸笔证明。
* [整数复核脚本](g9_inequality_check.py)计算两个有限排除例子，核对 $k\le11$ 的奇偶前缀重量分布，并检查 $S\le15$、$R>0,D>0$ 的 54,242 个带起点串的旋转和高度界，包含有理循环与重复串。有限检查不证明全称命题。
