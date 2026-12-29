# 纯对数动力学 XXIII · 高熵、低点回访与整数循环的总校正

承接[第二十二篇](g2_low_history.md)。这里有两种独立的限制。近最大块熵限制一圈能有多少次低处回访。整数闭合进一步限制低处可以容纳多少个不同的未来。两者都可以转成对同一笔校正的限制。

* 在 $R\delta\ge3$ 内，高熵要求锚点 $n=o(R^2)$，定量形式见 (5)。这一结论对正有理闭合也成立。
* 正整数闭合给出近最小元处比[原排序界](../../G2F-transfer.md)多一个对数因子的计数上界，见 (8)。以 $2^{71}$ 为最小元下界时，所有相异本原循环的 $\delta$ 之和小于 $0.192$，见 §5 和[精确算术复核](verify_entropy_pressure.py)。
* 这排除了[第四阶段](../../G2-stage4.md)的整族 $1/5<\delta\le2/5$ 幸存参数。仍未排除 $\delta\asymp1/R$、锚点远低于 $R^2$ 的高熵候选。

## 1. 一次回访在多少个窗口中留下记录

$\log=\log_2$，$\theta=\log 3$，$p_*=1/\theta$，$h_*=h_2(p_*)$。字长 $S$，1 数 $R$，$p=R/S$，$\delta=S-\theta R>0$。假设 $1/2\le p\le p_*$，正整数闭合自动满足，因为每个奇步的乘数不超过 2。$a_i$ 为第 $i$ 位前的 1 数，令
$$
z_i=a_i/p-i,\qquad \rho_i=3^{a_i}2^{-i}=2^{z_i-\delta a_i/R}.
$$
从 $z$ 的最小相位切开，$z_0=0$，$z_i\ge0$，周期延拓 $z$。锚点绝对高度 $n=x_0$ 可以不同于整圈最小元 $m$。真实闭合时
$$
u_i=x_i/\rho_i,\quad u_{i+1}-u_i=w_i/(3\rho_i),\quad n\le u_i\le 2^\delta n.
$$
因此
$$
\boxed{
3n(1-2^{-\delta})=\sum_{i:w_i=1}2^{-z_i-\delta(1-a_i/R)},\qquad
n2^{z_i-\delta}\le x_i\le n2^{z_i+\delta}.} \tag{1}
$$
左式是除过 $2^\delta$ 的共同预算。右式特别给出 $n2^{-\delta}\le m\le n$。

记 $P_L$ 为均匀抽相位得到的循环 $L$ 位块律，$Q_L$ 为参数 $p$ 的独立位分布，$1\le L\le S$。直接展开有
$D_2(P_L\Vert Q_L)=Lh_2(p)-H_L=:\Delta_L$（散度单位为 bit）。
对一个块 $v$ 写
$$
Z_t=\sum_{j<t}v_j/p-t,\quad M=\min_{0\le t\le L}Z_t,\quad
N_d=\#\{0\le t<L: Z_t-M\le d\},\quad
F=\sum_{t<L}v_t2^{M-Z_t}.
$$
在每个包含相位 $i$ 的窗口内，$Z_t-M\le z_i$。每一相位恰被算 $L$ 次，故
$$
\frac L S\#\{i:z_i\le d\}\le E_{P_L}N_d,\qquad
\frac{3Ln(1-2^{-\delta})}S\le E_{P_L} F .
$$
把 $Q_L$ 以 $2^{\lambda F}$ 加权并归一化，对新分布用相对熵非负，得到可直接计算的有限判据
$$
\boxed{\Delta_L\ \ge\ \frac{3\lambda L n(1-2^{-\delta})}{S}
-\log E_{Q_L}2^{\lambda F},\qquad \lambda>0.} \tag{2}
$$
这里的独立位只用于给全部块定权。没有假设实际轨道各位独立。

## 2. 块最低点附近停留次数的指数矩

**引理。** 存在绝对常数 $c>0$，对所有 $L,d\ge0$（$L$ 为整数）和上述 $p$，
$$
E_{Q_L}\exp\{c N_d/(1+d)^2\}\le2. \tag{3}
$$

**证明。** 独立步长 $v_j/p-1$ 中心化、绝对值至多 1，方差 $(1-p)/p$ 一致正。正向、变号后的随机游走都有
$$
\Pr(\min_{0\le j\le l} Z_j\ge-d)\ll (1+d)/\sqrt{l+1}.
$$
事实上取 $l\ge1$，在首次低于 $-d$ 或达到 $H=\sqrt l$ 时停止，最晚停在 $l$，记停时为 $\tau$。记 $D=1+d$。停止值落在 $[-D,H+1]$，均值零，故先从上方退出的概率至多 $D/(D+H)$。由 $(Z_\tau+D)(H+1-Z_\tau)\ge0$ 与二次鞅得 $\operatorname{Var}(Z_1)E\tau=E Z_\tau^2\le D(H+1)$。未退出概率至多 $E\tau/l$，相加即得。另由二项分布最大点概率 $O((l+1)^{-1/2})$（在众数处用 Stirling 估计），末值落在任意长 $2d$ 区间的概率也 $\ll D/\sqrt{l+1}$。

指定 $j\ge1$ 个标记时刻 $t_1<\cdots<t_j<L$，要求它们都在块最低点上方 $d$ 以内。首段从 $t_1$ 向过去看，尾段从 $t_j$ 向未来看，各需满足上述存活条件。相邻标记间若长 $l$，两端各自向内看 $\lfloor l/3\rfloor$ 步都要存活。固定这两段后，中段还必须使两端高度差在 $[-d,d]$。三个互不相交的增量段独立，故每段标记间隔的概率代价至多
$$
g(l)=\min(1,C D^3/(l+1)^{3/2}),\qquad \sum_{l\ge1}g(l)\ll D^2.
$$
最后一个求和在 $l=D^2$ 附近分开。这里只对各段使用必要条件，未把共享块最低点的事件当作独立事件。

固定所有内部间隔，余下长度 $r$ 分给首尾。由于
$\sum_{s=0}^r((s+1)(r-s+1))^{-1/2}\le4$，首尾代价求和为 $O(D^2)$。再求和内部间隔，得到
$E\binom{N_d}{j}\le(KD^2)^j$，其中可取统一 $K\ge1$。展开 $E(1+1/(2KD^2))^{N_d}\le2$，即得 (3)。证毕。

对 (3) 使用与 (2) 相同的散度不等式，则
$$
\boxed{\#\{i:z_i\le d\}\ll S(1+d)^2(1+\Delta_L)/L.} \tag{4}
$$
在 $r\le z_i<r+1$ 上用 $2^{-z_i}\le 2^{-r}$，再求和 $\sum_{r\ge0}2^{-r}(2+r)^2<\infty$，由 (1) 得
$$
\boxed{
n(1-2^{-\delta})\ll S\frac{1+\Delta_L}{L},\qquad
R\delta\ge3\ \Longrightarrow\
\frac n{R^2}\ll\frac{1+\Delta_L}{L}.} \tag{5}
$$
第二式用 $1-2^{-3/R}\gg1/R$ 及 $S\le2R$。在 $L\to\infty,\ \Delta_L=o(L)$ 下，任何 $n\ge c_0 R^2$（固定 $c_0>0$）的 G2.2′ 序列都被排除。若 $\Delta_L=O(1)$，则节省整个 $L$ 因子。此处得到的是高熵下可提供的普通校正不足，未证明额外舍入超支。

## 3. 整数闭合给出的第二种限制

取任意有限个不同本原正整数循环的并集 $E$，各点只取一次。$T$ 在其上为置换。设 $1\le m\le\min E$，$X\ge m$，$A=\{x\in E:x\le X\}$，$N(X)=|A|$，$k=\lceil\log(X+1)\rceil$。对 $x\in A$ 记其前 $j$ 步奇步数为 $a_j(x)$，本节用固定斜率 $Z_j=\theta a_j-j$。由精确递推，
$$
\log(T^j x/x)=Z_j+\epsilon_j(x),\quad
0\le\epsilon_j(x)\le\frac{1}{3\ln2}\sum_{t<j}\frac1{T^t x}.
$$
于是所有前缀满足
$$
Z_j\ge-D,\qquad D=\log(X/m)+k/(3m\ln2)\ll 1+\log(X/m). \tag{6}
$$
另外 $A$ 是最小的 $N(X)$ 个点，而 $T^k A$ 仍有这么多个点，所以 $\sum_A\log(T^k x/x)\ge0$。每个 $t$ 的像互异，倒数和至多第 $N(X)$ 个调和数。故
$\sum_A Z_k\ge-O(k^2)$。相同的 $k$ 位未来使 $2^k\mid(x-x')$，在这个区间只能是同一点。综上
$$
N(X)\le O(k^2)+
\sum_{v\in\{0,1\}^k:\min Z_j\ge-D}(1+Z_k)_+. \tag{7}
$$
这一步同时使用前缀互异和整圈置换。没有要求每个 $x$ 都满足 $T^k x\ge x$。

在参数 $p_*$ 的独立位律下 $Z_j$ 中心化。末值在 $[r,r+1)$ 且满足 (6) 的概率至多
$$
C\frac{(1+D)(2+D+r)}{(k+1)^{3/2}},\qquad r=-1,0,1,\ldots
$$
这是 §2 的三段证明。前段向前看，末段倒看可下降至 $-(D+r+1)$，中段需击中长度 1 的区间。单字概率恰为 $2^{-kh_*+\lambda Z_k}$，$\lambda=\theta^{-1}\log(p_* /(1-p_*))>0$。各箱乘 $2^{kh_*-\lambda r}(2+r)$ 后求和，吸收 $O(k^2)$ 即得
$$
\boxed{N(X)\ll
\frac{X^{h_*}(1+\log(X/m))^2}{(1+\log X)^{3/2}}.} \tag{8}
$$
在 $X/m$ 有界的低区，比 $X^{h_*}/\sqrt{\log X}$ 多省一个对数因子。远离低区时可以取两界中较小者。按 $[2^jm,2^{j+1}m)$ 求和，因为 $h_*<1$，
$$
\boxed{\sum_{\Gamma\subset E}\delta_\Gamma
\le \frac1{3\ln2}\sum_{x\in E,\ x\ {\rm odd}}\frac1x
\ll \frac{m^{h_*-1}}{(1+\log m)^{3/2}}.} \tag{9}
$$
常数与循环个数无关，可取所有有限子族的上确界。

## 4. 使用共同的绝对高度区间

对单圈取 $m=\min E$，$\delta\le1$。由 (1)，$z_i\le d$ 时 $x_i\le 2^{d+2}m$。把 (4)、(8) 用在同一层，得
$$
\#\{i:z_i\le d\}\ll (1+d)^2
\min\left\{\frac{S(1+\Delta_L)}L,\,
\frac{2^{dh_*}m^{h_*}}{(1+\log m)^{3/2}}\right\}.
$$
分层乘 $2^{-d}$ 再求和得
$$
\boxed{m\delta\ll
\min\left\{\frac{S(1+\Delta_L)}L,\,
\frac{m^{h_*}}{(1+\log m)^{3/2}}\right\}.} \tag{10}
$$
这两个上界不能直接相乘。整圈块律接近独立，不保证低点条件律也接近独立。当 $m\asymp R^{1.4}$、$\delta\asymp1/R$、$L\asymp\log R$ 时，左侧只需约 $R^{0.4}$，右侧两项都可大得多。这解释了 (10) 没有排除[第二十二篇](g2_low_history.md)所指向的尺度。

## 5. 把总校正界算成显式常数

以下只假定 $E$ 的点均不小于 $M=2^{71}$。把它应用到全部非平凡正循环时，采用[Bařina 的收敛验证](https://link.springer.com/article/10.1007/s11227-025-07337-0)，这里未重新运行该验证。本节独立于前面的渐近隐常数，也不要求高熵。

令 $A=630929,\ B=10^6,\ \alpha=A/B$，则
$$
0.63<\alpha<1/\log(3+1/M).
$$
右式由 $3^A(3M)<2^B(3M-A)$ 和 $(1+t)^A\le1/(1-At)$（$0\le At<1$）精确核对。

对 $X=d\,2^k>M,\ d\in\{1,3\}$，记 $N_<(X)=\#\{x\in E:x<X\}$。从这样的 $x$ 出发
$$
M\le T^j x\le x(3+1/M)^{a_j}2^{-j},\qquad
B(a_j+\mathbf1_{d=3})\ge A(j+71-k),\quad 1\le j\le k. \tag{11}
$$
第二式用 $d\le(3+1/M)^{\mathbf1_{d=3}}$。右边非正时自动满足。又由最低一组在 $T^k$ 下的乘积不减，
$$
\sum_{x<X,\ x\in E}(Ba_k(x)-Ak)\ge0. \tag{12}
$$
设 $c_e$ 为满足 (11)、恰含 $e$ 个 1 的 $k$ 位字数。从 $c_0=1$ 起每轮作 Pascal 递推，并将未达当轮阈值的项清零。当 $d=1$ 时每字至多对应 1 个起点。当 $d=3$ 时每字至多对应 2 个起点，因为一个模 $2^k$ 类在 $[0,3\cdot2^k)$ 的三个代表恰有一个被 3 整除，而循环点不可能被 3 整除。确实，每圈必有奇步，奇步输出是模 3 的单位，此性质一直保持。

令 $b_e=(1+\mathbf1_{d=3})c_e$，$w_e=Be-Ak$。从大到小取权重，重数至多 $b_e$，保持总权重非负，就得到 (12) 允许的最大个数 $C(k,d)$。等价的上界对任意正整数 $q$ 都成立，
$$
N_<(X)\le\left\lfloor\frac{\sum_e b_e(q+w_e)_+}q\right\rfloor.
$$
取第一个不能全选的权重的相反数为 $q$，正好复得贪心值。全选时取足够大的 $q$。脚本也从末端收益 $(q+w_e)_+$ 出发，以反向递推独立复核各个上界。

令 $T_0=\sum_{x\in E}1/x=\int_M^\infty N_<(t)\,dt/t^2$。从 $X_0=M$ 起，对 $j=72,\dots,342$ 顺次取 $3\cdot2^{j-2},2^j$ 为右端点 $X_i$。每段用右端计数上界，
$$
\sum_{i=1}^{542} C(k_i,d_i)(1/X_{i-1}-1/X_i)<0.529142. \tag{13}
$$

对剩余的 $k>342$，在 $x<2^k$ 的点上均匀抽样，未来 $k$ 位互异且平均 1 比例 $\bar p\ge\alpha$。若非空，熵次可加性及凹性给出
$$
\log N_<(2^k)\le k h_2(\bar p)\le k h_2(0.63)<0.951k.
$$
这里 $1000^{1000}<2^{951}630^{630}370^{370}$。因此积分尾项至多 $\sum_{k>342}2^{-0.049k}<32\cdot2^{-16}=1/2048$，用 $32^{1000}<31^{1000}2^{49}$ 核对公比。合并得 $T_0<0.53$。

最后令 $O=\sum_{x\in E,\ x\ {\rm odd}}1/x$。由置换性
$$
T_0=\sum_{x\ {\rm odd}}\frac2{3x+1}+2(T_0-O)\le\frac23 O+2(T_0-O),
$$
故 $O\le3T_0/4$。这就证明
$$
\boxed{\sum_{x\ {\rm odd}}\frac1{3x}<0.1325,\qquad
\sum_{\Gamma\subset E}\delta_\Gamma<\frac{0.1325}{0.693}<0.192.} \tag{14}
$$
此处 $\ln2>0.693$ 由 $2\operatorname{atanh}(1/3)$ 的前三项得到。任意有限个合格奇点可补成有限个完整循环，故第一式也给出 [GapSumCertificate](../../CollatzLean/BarinaGap.lean) 所需类型的数学界。对全部循环取上确界时，(13) 加尾项严格小于 $0.53$，故 (14) 仍有严格余量。

**复核范围。** 在本目录运行 `python -B verify_entropy_pressure.py`。小规模枚举到 $k=10$，对 542 个端点比较正反两套递推，有限和、尾项与阈值全部用整数或有理数比较。显示的小数不参与断言。未将本篇形式化到 Lean。
