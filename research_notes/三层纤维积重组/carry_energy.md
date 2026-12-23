# 精确进位、相位变化与缺陷能量

2026-12-23。承接 [theory.md](theory.md)、[computation.md](computation.md) 与 [phase_gluing.md](phase_gluing.md)。固定加数为 1，$D=2^S-3^K>0$，$K>0$。称“项目条件”为
$$
(S,K)=3(a,b),\quad (a,b)=(114208327604,72057431991),\qquad W\le2.
$$
除特别说明外，$n_t$ 是前篇对预测值 $L_t$ 作模 6 最近点舍入的结果。所有指标按周期解释。

**逻辑起点。** 项目条件下，前篇已经给出 $\mathcal H\ge2\Rightarrow G<D$，甚至 $\mathcal H>0$ 就足够。困难在于从非平凡本原字独立推出正能量。下文得到三条进一步限制。§2 从相位变化直接估计能量，§3 由缺陷间距控制分母，§4 将最低非零能量的可能位置及 $G$ 分类。后两条都不能单独排除零能量。

## 1. 三层与精确整数递推

乘数为 $a_t=3^{w_t}$。符号层用 $h_t=\sum_{0\le i<t}w_i-tK/S$、$\Lambda=S\log2-K\log3$。数值层用旋转分子 $C_t$，令
$$
x_t=C_t/D,\quad 2C_{t+1}=a_t C_t+w_tD,\quad
C_t=Dk_t+\rho_t,\quad 0\le\rho_t<D,
\qquad \kappa_t=(a_t\rho_t-2\rho_{t+1})/D.
$$
$G=\gcd(D,C_t)$ 与 $t$ 无关，因为 $D$ 与 6 互素。写 $Q=D/G$。代入可得 $2k_{t+1}=a_t k_t+w_t+\kappa_t$。令 $\ell_t=n_t-k_t$，则提问中的符号恰好成立：
$$
\boxed{6e_t=a_t n_t+w_t-2n_{t+1}=a_t\ell_t-2\ell_{t+1}-\kappa_t.}
$$

再令
$$
U_t=\frac{Q(n_t-x_t)}6=\frac{Q\ell_t-\rho_t/G}6.
$$
这是整数。事实上 $Q$ 与 6 互素，有理解可以在模 6 下约分。递推模 2 给出 $x_t\equiv w_t$，从最近奇步向后迭代模 3 给出 $2^{j_t}x_t\equiv1$。二者正是 $n_t$ 的局部类。因此
$$
\boxed{2U_{t+1}=a_tU_t-Qe_t,\qquad \gcd(U_t,Q)=1.}
$$
互素性由 $6U_t=Qn_t-C_t/G$ 直接得到。以上对任何满足局部类的整数提升均成立。

若 $\mathcal H=\sum e_t^2=0$，沿周期得 $DU_0=0$，故 $U=0,Q=1$。反向需保证取对整数提升。前篇项目误差小于 $0.484<3$，故 $Q=1$ 时 $n=x$。前篇带符号守恒式还排除了孤立单缺陷和同号非零缺陷。于是项目条件下
$$
G<D\iff Q>1\iff\mathcal H\ge2.
$$
若去掉误差约束，随意将一个正确的整数提升加 6 就能制造非零能量，不能把反向推断推广到任意提升。

## 2. 不用 $G$ 或精确进位的相位能量不等式

将高度平移使 $\min h=0$。写 $H_t=3^{h_t}\in[1,9]$，$m_t=w_t/H_t$，$A=\sum m_t\le K$，$M_t=\sum_{j=0}^{S-1}j m_{t+j}$。设 $r=e^{-\Lambda/S}$，$z=\Lambda/2$，$\gamma=\Lambda/(6\sinh z)$。前篇预测为
$$
\frac{L_t}{H_t}=\frac{(1+z^2/4)A+\Lambda(M_t/S-A/2)}{6\sinh z}.
$$
重设高度原点不会改变 $L_t$。只用近似相位与局部模 6 数据计算
$$
p_t=\frac{n_t-L_t}{H_t},\qquad
\mathcal V=\sum_t(p_{t+1}-p_t)^2.
$$

**定理。** 项目条件下有
$$
\boxed{\frac{\sqrt{\mathcal H}}3-\eta\le\sqrt{\mathcal V}
\le3\sqrt{\mathcal H}+\eta,\qquad \eta=2.35\times10^{-6}.}
$$
从而 $\sqrt{\mathcal V}\le\eta$ 或 $\sqrt{\mathcal V}>0.4714$，中间整段禁入。独立证得 $\sqrt{\mathcal V}>\eta$ 就足以排除整数循环。该结论依赖相位的高精度计算，直接用低精度浮点数相减会淹没小量。

**证明。** 由 $M_{t+1}-M_t=Sm_t-A$ 和整数提升的递推，
$$
p_{t+1}-p_t=-3e_t/H_{t+1}+b_t,\quad
b_t=(r-1)n_t/H_t+\gamma A/S+(r/3-\gamma)m_t.
$$
关键抵消来自把 $n_t/H_t$ 的主项写成 $A/(3\Lambda)$。前篇的精确周期公式给出
$$
\frac{A}{3(e^\Lambda-1)}\le x_t/H_t\le\frac{A}{3(1-e^{-\Lambda})}.
$$
由 $1-e^{-x}\le x$ 和 $e^x-1\ge x$，上下两端距主项均不超过 $A/3$。又 $|n_t-x_t|<3.484$。取 $u=\Lambda/S$，利用 $0\le1-(1-e^{-u})/u\le u/2$ 以及 $0\le1/3-\gamma\le\Lambda^2/3$（由 $\sinh z/z\le1/(1-z^2)$），得到
$$
|b_t|\le u(K/3+3.484)+(2\Lambda^2+2u)/3<4\times10^{-12}.
$$
故 $\|b\|_2<\eta$。由 $1\le H_t\le9$ 及三角不等式即得。事实上还可逐位恢复
$$
e_t=\operatorname{round}\left(-\frac{H_{t+1}}3(p_{t+1}-p_t)\right).
$$
这是同一份相位数据的定量描述。不能把由 $e$ 算出的 $\mathcal V$ 再当作独立正下界。

**区段版。** 对任意不重叠的边区段 $[i,j)$，若 $|p_j-p_i|>4\cdot10^{-12}(j-i)$，则该段至少含一项非零缺陷。这样的区段数是 $\mathcal H$ 的下界。用固定两端作证时，无需逐点差分，但仍需端点相位的可靠误差界。

## 3. 一段无缺陷会迫使分母多大

假设 $\mathcal H>0$ 且 $Q>1$。记 $B=\max |U_t|$。若连续 $l$ 条边的缺陷都为零，其中有 $m$ 个奇步，则
$$
2^l U_{t+l}=3^m U_t.
$$
$U_t$ 不为零，故 $2^l\mid U_t,3^m\mid U_{t+l}$，特别有 $\max(2^l,3^m)\le B$。项目条件下 $B<3.484Q/6$。若有 $J$ 条缺陷边，则其间的 $J$ 个无缺陷段长度和为 $S-J$，奇步总数至少为 $K-J$。从而
$$
\boxed{\mathcal H\ge J\ge\max\left\{
\left\lceil\frac{S}{1+\lfloor\log_2 B\rfloor}\right\rceil,
\left\lceil\frac{K}{1+\lfloor\log_3 B\rfloor}\right\rceil
\right\}.}
$$
可以将 $B$ 换成较大的 $3.484Q/6$。反过来，两条相邻缺陷边的间距为 $k$ 时，$Q>6\cdot2^{k-1}/3.484$。这个方向可以从检出的长空段得到 $G$ 的定量上界，但必须先排除全零情形。

## 4. 最低非零能量 $\mathcal H=2$ 的分类

**定理。** 项目条件下若 $\mathcal H=2$，两个缺陷符号相反，较短弧的长度 $k$ 和奇步数 $m$ 只能为下表三组。弧从第一条缺陷边的终点出发，到第二条缺陷边的终点为止。

| $k$ | $m$ | $am-bk$ | $G$ |
|---:|---:|---:|---|
|10439860591|6586818670|−1|1|
|124648188195|78644250661|−1|1|
|114208327604|72057431991|0|$2^a-3^b$|

这是必要条件，未断言三组都有实现。第一组正好是项目的伙伴窗口，第二组为伙伴加上 $(a,b)$。

**证明。** 旋转到 $e_{S-1}=\sigma,e_{k-1}=-\sigma$，$\sigma=\pm1$，$1\le k\le S/2$。写 $d_t=n_t-x_t$，$u=3^m/2^k$，$v=3^{K-m}/2^{S-k}$。两弧给出
$$
d_k=u d_0+3\sigma,\qquad d_0=v d_k-3\sigma.
$$
于是
$$
d_k=3\sigma\frac{1-u}{1-e^{-\Lambda}},\qquad
d_0=3\sigma\frac{v-1}{1-e^{-\Lambda}}.
$$
两端绝对值均小于 3.484，故 $|1-u|,|1-v|<(3.484/3)\Lambda$。由 $|\log(1+x)|\le |x|/(1-|x|)$，对 $f=(k\log2-m\log3)/\Lambda$ 得
$$
|f|,|1-f|<1.162,\qquad -0.162<f<1.162.
$$
令 $j=am-bk$，则 $f=k/S-j\log3/(a\Lambda)$，故 $|j|<3$。对 $j=-2,\ldots,2$ 解 $k\equiv-jb^{-1}\pmod a$，仅保留 $1\le k\le S/2$，用有理区间检验 $f$ 即剩表中三行。

最后，由 $d_k=3\sigma 2^{S-k}(2^k-3^m)/D$ 及 $d_k=n_k-C_k/D$ 可知
$$
\boxed{G=\gcd(D,2^k-3^m).}
$$
若 $j=-1$，模 $G$ 有 $2^S=3^K$ 和 $2^k=3^m$，消元使 $2^3=3^3=1$（因为 $|Sm-Kk|=3$），故 $G\mid\gcd(7,26)=1$。若 $j=0$ 则 $(k,m)=(a,b)$，直接用立方差分解。证毕。

**推论。** 若 $1<G<D$ 且 $G\ne 2^a-3^b$，必有 $\mathcal H\ge3$。这比单独区分 $G=D$ 与 $G<D$ 更细，但没有排除 $G=D$。

## 5. 复核与待证命题

运行 python -I -B scripts_comp/carry_energy.py。[脚本](scripts_comp/carry_energy.py) 复用前篇对数有理区间，核验漂移常数和三组缺陷位置。另在长度 2 至 14、含 1、$D>0$ 的所有 26419 个字上，含旋转和重复，核对精确进位、$U$、间距整除和双缺陷 GCD 公式。此项单测使用离真实 $x$ 最近的模 6 提升，专门检验与提升选法无关的算术恒等式。其中 102 个字有一对异号单位缺陷，14 个字零缺陷。这些小字不用于推断项目参数的三行分类。

当前缺口是仅由非平凡本原字的结构，证明 §2 的归一化相位不能沿整圈保持如此小的变化。一个具体充分目标是找 $i<j\le i+S$ 使 $|p_j-p_i|>4\cdot10^{-12}(j-i)$。只知道全局周期性、$\sum\kappa_t$ 的约束或有符号缺陷的抵消都允许全零路径。本文未完成该步，也未作 Lean 形式化。
