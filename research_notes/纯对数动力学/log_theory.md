# 纯对数动力学 II · 振幅、极值、熵与局部差分

本文接续[第一篇](log_constraints.md)。始终把奇偶分支当作给定的符号，轨道取正实数。除了字长、间距和窗口计数，不需要任何整数轨道条件。下文的证明针对指定返回长度，允许重复周期。

## 结论索引

| 问题 | 结论 | 位置 |
|---|---|---|
| 只看字能否估计振幅？ | $\lvert W-B\ln2\rvert\le\lambda\tanh(W/4)$，并有更强的逐窗口版本 | §1 |
| 固定计数，谁达到两端极值？ | 平衡排列给出最小振幅，奇步连成一段给出最大振幅。两端各自唯一到旋转 | §2 |
| 校正能多集中？ | 连段排列同时最大化前 $k$ 大校正之和，对每个 $k$ 成立，因而使校正熵最小 | §2 |
| 校正能多均匀？ | 近临界时最大校正熵为 $\ln R-0.0197814405\ldots+o(1)$，平衡排列渐近达到 | §3 |
| 振幅门槛能筛去多少字？ | 一定条件下用有限矩阵精确计数，一般情形给出上下界 | §4 |
| 局部差分有何限制？ | 任意时滞满足收缩递推、能量恒等式与符号限制。移动一步会使两段高度沿相反方向变化 | §5 |

**两个熵要分开。** 一条轨道内部的校正熵是 $R$ 个校正份额的 Shannon 熵。一个候选集合的计数熵是集合大小的自然对数。这里不把二者解释为周期轨道的测度熵。全文自然对数，熵单位为 nat。

### 记号和两个起点

取 $R\ge1$ 个奇步、共 $S$ 步，$\lambda=S\ln2-R\ln3>0$。$a_j$ 是从第 $j$ 个奇步起，直到下一奇步前的步数，含起始奇步。$a_j\ge1,\sum_j a_j=S$。下标按 $R$ 循环。令

$$
L=\ln2,\qquad \alpha=S/R=u/q\quad\text{（最简分数）},\qquad
d=R/q,\qquad \delta=\lambda/R.
$$

奇步前取 $x_j=e^{y_j}$。用 $m,M$ 表示这些 $x_j$ 的最小值和最大值。记 $\operatorname{osc}v=\max v-\min v$。则

$$
x_{j+1}=\frac{3x_j+1}{2^{a_j}},\quad
y_{j+1}=F(y_j)-La_j,\quad F(y)=\ln(3e^y+1),\quad
W=\operatorname{osc} y=\ln(M/m).
$$

奇步单次上升、偶步单次下降，所以全轨道两端为 $m,(3M+1)/2$。以下 $W$ 都是**奇步前**的振幅。校正及其份额为

$$
\varepsilon_j=\ln(1+e^{-y_j}/3),\quad
\sum_j\varepsilon_j=\lambda,\quad p_j=\varepsilon_j/\lambda.
$$

令 $b_0=0,\ b_{j+1}=b_j+a_j-\alpha$，$B=\operatorname{osc}b$，$A_j(k)=\sum_{i=0}^{k-1}a_{j+i}$。第一篇中两个公式可直接由对数递推求和及仿射递推反代得到：

$$
z_j:=y_j+Lb_j,\qquad z_{j+1}-z_j=\varepsilon_j-\delta, \tag{1}
$$

$$
3(e^\lambda-1)x_j=\sum_{k=0}^{R-1}2^{A_j(k)}3^{-k}. \tag{2}
$$

## 1. 振幅理论 · 用实际校正的偏差代替总预算

### 1.1 全部窗口共用一个误差

设 $U$ 是 $R$ 点均匀分布，$T=\tfrac12\sum_j|p_j-1/R|$。用 $I$ 表示循环连续窗口，允许空窗和整圈。定义 $C=\operatorname{osc}z$。由 (1) 及取补窗，

$$
C=\lambda\max_I\left|\sum_{j\in I}p_j-\frac{|I|}{R}\right|
\le\lambda T.
$$

因此对每对相位都成立

$$
|y_{j+k}-y_j+L(A_j(k)-k\alpha)|\le C,\qquad
|W-LB|\le C. \tag{3}
$$

这里 $C$ 就是使第一个不等式对所有窗口成立的最小常数。若 $L(b_i-b_j)>C$，必有 $y_i<y_j$。极小高度只能落在 $b_j\ge\max b-C/L$ 的位置，极大高度只能落在 $b_j\le\min b+C/L$ 的位置。

**比值引理。** 若两个正概率分布 $P,Q$ 满足 $\operatorname{osc}\ln(P/Q)\le h$，则其总变差至多 $\tanh(h/4)$。事实上令似然比的两端为 $a\le1\le b$。由 $(t-1)_+$ 的端点弦线及似然比在 $Q$ 下均值为 1，总变差至多 $(1-a)(b-1)/(b-a)$。固定 $b/a$，在 $ab=1$ 时最大，即 $(\sqrt{b/a}-1)/(\sqrt{b/a}+1)$。常数情形直接取零。

令 $\varphi(y)=\ln(1+e^{-y}/3)$。因 $|(\ln\varphi)'|=(1-e^{-\varphi})/\varphi<1$，得到

$$
\boxed{|W-LB|\le C\le\lambda T\le\lambda\tanh(W/4).} \tag{4}
$$

当 $W>0$ 时最后一步严格。又 $T\le1-1/R$，所以保留了第一篇的界。小振幅下误差还随 $W$ 缩小。特别地 $\lambda<4$ 时，

$$
\frac{LB}{1+\lambda/4}\le W\le\frac{LB}{1-\lambda/4}.
$$

### 1.2 从振幅恢复窗口、排序与整数倍阈值

记 $C_0=\lambda\tanh(W/4)$。每个长度 $k$ 的窗口必须满足

$$
\left\lceil k\alpha-\frac{W+C_0}{L}\right\rceil\le A_j(k)\le
\left\lfloor k\alpha+\frac{W+C_0}{L}\right\rfloor.
$$

当 $q=R$ 时，$b_j$ 模 1 两两不同，间隔至少 $1/q$。若 $q\lambda<L$，则 $C<L/q$，故**全部高度的排序恰是 $b$ 的反序**。此时 $R>1$ 下 $B$ 不是整数，距任一整数至少 $1/q$。对每个正整数 $n$，

$$
\boxed{M/m<2^n\iff B<n,\qquad M/m=2^n\ \text{不可能}.} \tag{5}
$$

$R=1$ 可直接检验。若只问单个阈值 $n$，可将条件减弱成 $q\lambda\tanh(nL/4)<L$，仍要求 $q=R$。证明见 §4 的双边计数夹逼。第一篇对 $n=1$ 的结论更强，无需这两个附加条件。

## 2. 极值理论 · 高度端点与全部校正部分和

### 2.1 两个极端排列

定义平衡间距 $a_j^*=\lfloor(j+1)\alpha\rfloor-\lfloor j\alpha\rfloor$，以及奇步全连在一起的间距 $a^\circ=(1,\ldots,1,S-R+1)$。不同起点只作循环移位。令 $K=3(e^\lambda-1)$，

$$
\ell=\frac1K\sum_{k=0}^{R-1}2^{\lfloor k\alpha\rfloor}3^{-k},\qquad
v=\frac1K\sum_{k=0}^{R-1}2^{\lceil k\alpha\rceil}3^{-k}.
$$

则两端的完整界是

$$
\boxed{m_\circ=\frac{1-(2/3)^R}{e^\lambda-1}\le m\le\ell,\qquad
v\le M\le M_\circ=(3/2)^{R-1}(m_\circ+1)-1.} \tag{6}
$$

从 $b$ 的最高点和最低点出发，(2) 的窗口和分别不超过下整、不小于上整，得到内侧两界。取等迫使所有这些前缀取整界，恰好给出平衡排列。另一方面 $k\le A_j(k)\le S-R+k$ 对 $1\le k<R$ 恒成立。将相应下界或上界逐项代入 (2)，取等要求 $R-1$ 个间距连续为 1。此时从最低点连续执行 $x\mapsto(3x+1)/2$ 共 $R-1$ 次到达最高奇步输入，给出外侧两界。

于是 $\ln(v/\ell)\le W\le\ln(M_\circ/m_\circ)$，两端均达到，极值排列分别唯一到旋转。全轨道振幅的最优界只需将两个比值中的分子 $t$ 换成 $(3t+1)/2$。$R=1$ 时两种排列相同。

### 2.2 排序后每一对相邻值都受限

令 $X_1\le\cdots\le X_R$ 为 $x$ 的升序排列，$e_i=\varphi(\ln X_i)$ 为校正的降序排列。对任意 $k<R$，

$$
X_{k+1}\le(3X_k+1)/2,\qquad
e_{k+1}\ge G(e_k),\quad
G(t)=\ln\left(1+\tfrac23(1-e^{-t})\right). \tag{7}
$$

证明只需观察，选出最小的 $k$ 个相位后，至少有一个相位的后继离开该集合，否则整圈都在集合内。后继不超过 $(3X_k+1)/2$。代入 $\varphi$ 即得第二式。即使相同数值重复，按相位选取仍然有效。

反复使用 (7) 给出 $X_{k+t}+1\le(3/2)^t(X_k+1)$。所以要从最小值升到阈值 $H\in(m,M]$，严格小于 $H$ 的相位至少有 $\lceil\ln((H+1)/(m+1))/\ln(3/2)\rceil$ 个。

### 2.3 连段排列在所有集中度指标上同时达到一端

记连段排列降序校正为 $e_i^\circ$。它在 (7) 每一步取等。因 $G$ 严格递增，一旦 $e_i\ge e_i^\circ$，之后所有项都不小于相应连段项。所以差序列只能从非正变到非负。两边总和同为 $\lambda$，得到

$$
\boxed{\sum_{i=1}^k e_i\le\sum_{i=1}^k e_i^\circ\quad(1\le k\le R).} \tag{8}
$$

这就是连段校正向量主序支配任意排列。因而对任意凸函数 $\Psi$，$\sum\Psi(p_j)\le\sum\Psi(p_j^\circ)$。可直接把分段线性凸函数写成仿射项加非负组合的 $(t-c)_+$，后者的和等于 $\max_k(\sum_{i\le k}p_{(i)}-kc)$，再通过逼近得到一般情形。

特别地，连段排列同时最大化最大份额及平方和，最小化 Shannon 熵 $H(p)=-\sum_jp_j\ln p_j$。严格凸或严格凹指标取等时排序向量相同，由 (6) 仍只能是连段排列。


## 3. 熵约束 · 接近均匀分布有多难

用熵亏损 $D(p)=\ln R-H(p)=\sum_jp_j\ln(Rp_j)$ 衡量不均匀程度。$D(p)\ge0$，由对数凹性可证，等号要求全部 $p_j$ 相等，等价于所有 $a_j$ 相等。式 (8) 已给出 $D$ 的精确最大值，下面估计最小值。

### 3.1 只需端点的有限长度界

$R\ge2$ 时设 $\kappa=\varphi(\ln\ell)/\varphi(\ln v)\ge1$。由 (6)，$p_{\max}\ge\kappa p_{\min}$，故

$$
H(p)\le \ln\!\left(R-2+(1+\kappa)\kappa^{-\kappa/(1+\kappa)}\right). \tag{9}
$$

证明：令向量 $f$ 在最大和最小份额处分别取 $t,-\kappa t$，其余取 0，$t=\ln\kappa/(1+\kappa)$。由 $p$ 相对于归一化 $e^f$ 的相对熵非负，$H(p)\le\ln\sum e^{f_j}-\sum p_j f_j\le\ln\sum e^{f_j}$。代入即得。$q>1$ 时严格小于 $\ln R$。

### 3.2 只用字构造近似校正分布

定义 $r_j=2^{b_j}/\sum_i2^{b_i}$。它不需先求出实轨道。下式给出逐点比值控制：

$$
\boxed{\operatorname{osc}\ln(p/r)\le C,\qquad
\tfrac12\sum|p_j-r_j|\le\tanh(C/4).} \tag{10}
$$

证明：令 $\tau(t)=\ln((e^t-1)/t)$。由 $e^t>1+t$ 和 $1-e^{-t}<t$ 得 $0<\tau'(t)<1$。由 $e^{\varepsilon_j}-1=e^{-y_j}/3$，

$$
\ln(p_j/r_j)=\text{常数}-z_j-\tau(\varepsilon_j).
$$

由中值定理，$z_j+\tau(\varepsilon_j)-\tau(\delta)$ 是 $z_j$ 与 $z_{j+1}$ 的凸组合，故其极差至多 $C$。再用比值引理。特别地，每个 $p_j/r_j$ 在 $[e^{-C},e^C]$ 内。

还有直接的熵误差界

$$
|D(p)-D(r)|\le\tfrac14 C\max(W,LB). \tag{11}
$$

令 $P_t$ 正比于 $r^{1-t}p^t$。对 $D(P_t)$ 求导得 $\operatorname{Cov}_{P_t}(\ln P_t,\ln(p/r))$。两个变量的极差至多为 $\max(W,LB)$ 和 $C$，用方差不超过极差平方的四分之一及 Cauchy 不等式后积分即可。

### 3.3 不依赖振幅大小的熵上界

在 $q$ 个点上定义几何分布

$$
g_i=\frac{2^{i/q}}{\sum_{t=0}^{q-1}2^{t/q}},\quad 0\le i<q,\qquad
D_q=\sum_i g_i\ln(qg_i).
$$

则对所有字都有

$$
\boxed{D(p)\ge D_q-L(1-1/q)\tanh(C/4)
\ge D_q-L(1-1/q)\tanh(\lambda/4).} \tag{12}
$$

**证明。** 把相位按时间顺序分成 $d$ 组，每组连续 $q$ 个。每组 $b$ 的小数部分恰好遍历 $0,1/q,\ldots,(q-1)/q$。将组内 $b$ 升序排列，相邻差至少 $1/q$。于是该组内归一化的 $r$ 与 $g$ 的逐项比值非递减，二者之差至多由负变正一次。因此对任意递增函数，组内 $r$ 的期望不低于 $g$ 的期望。

令每个相位的 $f_j$ 等于其组内升序秩 $i$ 对应的 $\ln(qg_i)$。则 $\sum r_j f_j\ge D_q$，而 $\frac1R\sum e^{f_j}=1$。相对熵非负给出 $D(p)\ge\sum p_j f_j$。用 (10) 控制从 $r$ 到 $p$ 的期望变化，并注意 $\operatorname{osc}f=L(1-1/q)$，即得 (12)。同一论证给出 $D(r)\ge D_q$。

平衡字的 $b_j=-\{j\alpha\}$，所以 $D(r^*)=D_q$，且 $W^*<L$。由 (4) 和 (11)，

$$
D_q-L(1-1/q)\tanh(\lambda/4)
\le \min_a D(p)\le D(p^*)\le D_q+\tfrac14L\lambda\tanh(L/4).
$$

这把平衡字与真正熵最大值的差距压到了 $O(\lambda)$，常数不依赖 $R$。当 $\lambda\to0^+$ 且 $q\to\infty$，用 Riemann 和得

$$
D_q\to\int_0^1 L2^t\ln(L2^t)\,dt
=2\ln2-1+\ln(\ln2)=0.019781440538\ldots
$$

所以最大校正熵与 $\ln R$ 之间仍有一个**非零的渐近差值**。此结论取所有排列中的最大熵，不能推成每一种排列都趋于此值。

| $(S,R)$ | (12) 的粗下界 | 平衡 $D(p^*)$ | $D_q$ | 连段 $D(p^\circ)$ |
|---|---:|---:|---:|---:|
| $(8,5)$ | 0.011757 | 0.018978 | 0.018981 | 0.155931 |
| $(27,17)$ | 0.013423 | 0.019712 | 0.019712 | 0.940971 |
| $(65,41)$ | 0.017832 | 0.019769 | 0.019770 | 1.806821 |
| $(485,306)$ | 0.019605 | 0.019781 | 0.019781 | 3.814291 |

### 3.4 有限长度的待证命题

**猜想。** 以降序排列，任意字的前 $k$ 大校正之和均不小于平衡字的前 $k$ 大校正之和。若成立，可与 (8) 组成完整的双边主序定理，并推出每个固定 $S,R$ 的最大熵恰由平衡字达到。

第一篇的端点界已证明 $k=1,R-1$，总量处理 $k=R$。中间秩仍待证。式 (10) 控制误差但不给出误差符号，不能把关于 $r$ 的排序论证直接套到 $p$ 上。

## 4. 计数熵 · 振幅受限时有多少种间距字

计数对象是带起始奇步的有序正整数组 $(a_0,\ldots,a_{R-1})$，不同的元组计一次。未经筛选共有 $\binom{S-1}{R-1}$ 个。若只按循环移位分类，每类大小等于自身最小返回长度，不能一律除以 $R$。

### 4.1 一个有限矩阵精确计算偏差带内的字数

记 $N(h)=\#\{a:qB\le h\}$，$h$ 为整数，负数时记 0。在状态 $0,\ldots,h$ 上定义

$$
(T_h)_{ij}=\mathbf1\{j-i=qa-u,\ a\in\mathbb Z_{\ge1}\}.
$$

则

$$
\boxed{N(h)=\operatorname{tr}(T_h^R)-\operatorname{tr}(T_{h-1}^R).} \tag{13}
$$

负下标的迹记零。因为一条闭路自动满足 $\sum a_j=Ru/q=S$。给定有序字，状态沿 $qb_j$ 变化，允许的初始平移数为 $(h-qB+1)_+$。两次迹相减恰好让每个合格的字只计一次。计数熵为 $\ln N(h)$，空集约定为 $-\infty$。

### 4.2 从偏差带返回真实振幅

设 $N_W(w)$ 为 $W\le w$ 的字数，$w>0$。取 $h_\pm=\lfloor q(w\pm\lambda\tanh(w/4))/L\rfloor$，则

$$
N(h_-)\le N_W(w)\le N(h_+). \tag{14}
$$

上界直接用 (4) 和单调性。下界令 $f(t)=t-\lambda\tanh(t/4)$。若 $f(w)<0$，下界为空。否则 $f$ 在 $[0,\infty)$ 上凸，$f(0)=0$，且在 $w$ 之后严格递增。若 $W>w$，由 (4) 得 $LB\ge f(W)>f(w)$，与 $qB\le h_-$ 矛盾。

当 $q=R>1$ 且 $q\lambda\tanh(nL/4)<L$ 时，取 $w=nL$。两带之间唯一可能的网格点为 $qB=nq$，但不同相位的 $b$ 不可能相差整数。由 (4) 同样排除 $W=nL$，于是 $N_W(nL)=N(nq-1)$，即 (5) 的单阈值推广。

下表两组都满足 $q=R,\ q\lambda<L$。数值由整数矩阵递推得到，无需逐个求周期。

| $(S,R)$ | 全部有序间距字 | $M/m<2$ | $M/m<4$ | $M/m<8$ |
|---|---:|---:|---:|---:|
| $(27,17)$ | 5,311,735 | 17 | 99,144 | 1,270,053 |
| $(65,41)$ | 250,649,105,469,666,120 | 41 | 225,909,191,808 | 379,032,978,856,293 |

第二行 $M/m<4$ 的比例约 $9.013\times10^{-7}$。这是组合计数比例，不代表整数周期出现的概率。


## 5. 局部差分理论 · 同一条轨道的两段比较

### 5.1 一步与二阶差分

令 $\nabla y_j=y_{j+1}-y_j$。从递推可直接读出

$$
\nabla y_j=\ln3-La_j+\varepsilon_j,\qquad
\nabla^2 y_j=-L(a_{j+1}-a_j)+\varepsilon_{j+1}-\varepsilon_j.
$$

$a_j=1$ 必严格上升。$a_j\ge2$ 时，上升、持平、下降分别对应 $x_j$ 小于、等于、大于 $1/(2^{a_j}-3)$。因此 $m>1$ 时，奇步截面上的上升恰对应 $a_j=1$，严格谷底恰在 $a_{j-1}\ge2,a_j=1$ 的交界。若两个相邻间距相同，二阶差分与一步差分符号相反，除非二者都为零。

若从 $j$ 开始连续 $n$ 个间距均为 $a$，写 $\rho=3/2^a$，则

$$
x_{j+n}=\rho^n x_j+\frac{1-\rho^n}{2^a-3}.
$$

例如 $a=1$ 的连续长度至多 $\lfloor\ln((M+1)/(m+1))/\ln(3/2)\rfloor$。当 $a\ge2,\ m>c_a=1/(2^a-3)$ 时，长度至多 $\lfloor\ln((M-c_a)/(m-c_a))/\ln(2^a/3)\rfloor$。

### 5.2 任意时滞的精确递推

固定 $1\le k<R$。设 $D_j=y_{j+k}-y_j$，$J_j=a_{j+k}-a_j$，并记

$$
c_j=\int_0^1 F'(y_j+tD_j)\,dt,\qquad
F'(y)=\frac{3e^y}{3e^y+1}=e^{-\varphi(y)}.
$$

此处 $D_j$ 为高度差，与上文熵亏损 $D(p)$ 区分。则

$$
\boxed{D_{j+1}=c_jD_j-LJ_j,\qquad
(1-c_j)D_j=\varepsilon_j-\varepsilon_{j+k}.} \tag{15}
$$

$0<c_j<1$。若两个位置之后连续 $n$ 个间距相同，差值保持符号，绝对值至多为初值的 $e^{-n\varphi(\ln M)}$ 倍。更精确地，求这两段各自的校正和 $E_1,E_2$，收缩因子处于 $[e^{-\max(E_1,E_2)},e^{-\min(E_1,E_2)}]$。这是因为共同复合映射递增且凸，端点导数正是 $e^{-E_1},e^{-E_2}$。

单次错位也受到限制。以 $\Delta_\varepsilon=\max\varepsilon-\min\varepsilon$ 表示校正极差，则

$$
L|J_j|\le W+\operatorname{osc}F(y)=2W-\Delta_\varepsilon.
$$

若 $J_j\ne0$ 且下一时刻差值未与 $J_j$ 反号，即 $J_jD_{j+1}\ge0$，必须有 $|D_j|>L|J_j|$。因此窄振幅下间距差只能交替出现，这也是第一篇两倍判据的局部来源。

### 5.3 一整圈的乘积、差分解与能量

令 $Q_k=\prod_{j=0}^{R-1}c_j$。由 $\ln F'=-\varphi$ 严格凹以及对数的 Jensen 不等式，

$$
\ln c_j\ge\int_0^1\ln F'(y_j+tD_j)\,dt
\ge-\tfrac12(\varepsilon_j+\varepsilon_{j+k}).
$$

故

$$
\boxed{e^{-\lambda}\le Q_k\le e^{-R\varphi(\ln M)}<1.} \tag{16}
$$

左侧等号恰当每个 $D_j=0$，等价于间距字在移位 $k$ 后不变。逆向等价可由指定字的实不动点唯一性得到。实际轨道导数的一圈乘子是 $e^{-\lambda}$，两条移位轨道之间的割线乘积一般更大。

将 (15) 回代一圈，空积取 1，得到

$$
D_j=-\frac{L}{1-Q_k}\sum_{t=1}^R J_{j-t}
\prod_{s=1}^{t-1}c_{j-s}.
$$

这里的 $c_j$ 依赖实际高度。这是精确恒等式，不是只输入间距就已知系数的线性公式。

将 $c_jD_j=D_{j+1}+LJ_j$ 平方后循环求和得

$$
\boxed{-2L\sum_j J_jD_{j+1}
=L^2\sum_j J_j^2+\sum_j(1-c_j^2)D_j^2.} \tag{17}
$$

所以任意非常值错位 $J\not\equiv0$ 都迫使 $\sum J_jD_{j+1}<-\frac L2\sum J_j^2$。再用 Cauchy 不等式，$\|D\|_2>\tfrac L2\|J\|_2$。从 (15) 直接用三角不等式还能加强为

$$
\frac{L\|J\|_2}{1+c_{\max}}\le\|D\|_2
\le\frac{L\|J\|_2}{1-c_{\max}},\qquad c_{\max}=\frac{3M}{3M+1}.
$$

这里 $c_{\max}$ 是统一上界。$k=1$ 时左侧给出相邻间距变化对高度起伏的硬下界。将平方下界在所有 $k$ 上相加，用 $\sum_{j,k}(v_{j+k}-v_j)^2=2R^2\operatorname{Var}(v)$，得到

$$
\boxed{\operatorname{Var}(y)\ge
\frac{L^2}{(1+c_{\max})^2}\operatorname{Var}(a),\qquad
W\ge\frac{2L}{1+c_{\max}}\sqrt{\operatorname{Var}(a)}.} \tag{18}
$$

方差均按等权 $1/R$ 计算。另由 $|\varphi'|\ge 1/(3M+1)$ 得 $\operatorname{Var}(\varepsilon)\ge\operatorname{Var}(y)/(3M+1)^2$。函数 $t\ln t$ 在校正取值区间上二阶导数至少为 $1/\varepsilon_{\max}$。对 $\delta$ 作二阶下界，除以 $\delta$ 并取平均，得到从局部间距直接通往熵亏损的界

$$
\boxed{D(p)\ge\frac{\operatorname{Var}(\varepsilon)}{2\delta\varepsilon_{\max}}
\ge\frac{L^2\operatorname{Var}(a)}{2\delta\varepsilon_{\max}(6M+1)^2}.} \tag{19}
$$

式 (19) 对固定字有效，未知轨道时还可以用 (6) 将 $M$ 换成 $M_\circ$，将 $\varepsilon_{\max}$ 换成 $\varphi(\ln m_\circ)$。长连段时后一个估计可能很松。

### 5.4 局部改字对整圈高度的影响

现在比较相同 $S,R$ 的两条字。取 $P_0=0,\ P_{j+1}-P_j=a'_j-a_j$。在 (2) 的第 $j$ 行，以原来的 $R$ 个正项除以行和得到权重 $\omega_{jk}$。于是

$$
y'_j-y_j=\ln\sum_{k=0}^{R-1}\omega_{jk}2^{P_{j+k}-P_j},
$$

$$
L(\min P-P_j)\le y'_j-y_j\le L(\max P-P_j). \tag{20}
$$

只要 $P$ 非常数，两侧均严格。因为所有行都包含全部相位且权重为正。

例如将一个偶步从间距 $a_i\ge2$ 移到另一间距 $a_t$，即 $a'_i=a_i-1,\ a'_t=a_t+1$。取 $P$ 在正向循环弧 $(i,t]$ 上为 $-1$，其余为 0，整体常数不影响 (20)。于是该弧上每个 $x_j$ 严格上升且不到原来的两倍，补弧上严格下降且超过原来的一半。由于 $\varphi$ 递减，校正份额的变化方向恰好相反，两弧转移的总校正量相等。

这也给出一般稳定性：对相同计数，$\max_j|y'_j-y_j|\le L\operatorname{osc}P$，不需要乘以 $1/\lambda$。若只比较两个轨道的最低点或最高点，对数变化也受同一个界控制。


## 6. 复核、适用范围与下一步

运行同目录的 [verify_log_theory.py](verify_log_theory.py)，依赖第一篇的 [verify_log_constraints.py](verify_log_constraints.py) 和 Python 标准库。默认上限为 20，快速复核可将上限调到 14。

~~~powershell
python -B .\verify_log_theory.py --limit 20
~~~

- **精确部分**。枚举 $S\le20,\ R>0,\ 3^R<2^S$ 的 122 组计数、95,125 个循环字类。按旋转去重，允许短字重复。用共同分母恢复奇步输入，精确比较端点、秩界、满足条件时的高度排序和二进制阈值、一个基本步数转移的方向及倍数界。偏差带计数与枚举共比较 366 组。
- **主序检验**。若 $x_j=N_j/D_0$，则 $e^{\varepsilon_j}=(3N_j+D_0)/(3N_j)$。按 $N_j$ 升序取前 $k$ 项的乘积，用整数交叉相乘即可比较降序校正部分和，无须比较浮点对数。式 (8) 全部通过，§3.4 的猜想在上述范围内没有反例。
- **数值部分**。振幅误差、熵界、差分能量及方差界用双精度检查。式 (15) 第一式的最大绝对残差约 $3.55\times10^{-15}$。割线在非常靠近零差处使用端点导数的几何均值近似，仅用于 (16) 的数值复核。数值检验与有限枚举均不替代证明。

**本篇仍未解决的核心问题是 §3.4 的有限长度主序猜想。** 式 (20) 给出移动一步后整段校正的变化方向，但该段未必恰是前 $k$ 大校正集合，不能据此断言每次均衡化都增加熵。本文也未从实数层的振幅或计数比例推出整数周期不存在。
