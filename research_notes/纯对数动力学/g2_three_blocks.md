# 纯对数动力学 XXXVII · 三段余数、整数区间容量与周期点计数的幂次节省

接续[第二十三篇 §3](g2_entropy_pressure.md)、[第三十五篇 §4](g2_sumset_pressure.md)和[第三十六篇](g22_candidate_strip.md)。[Lean 代数引理](G22ThreeBlocks.lean) · [整数复核](verify_three_blocks.py)。

下文 $\log=\log_2,\ \theta=\log 3,\ p=1/\theta,\ h=h_2(p),\ \ell=\log(p/(1-p)),\ \kappa=(2p-1)^2$。$T$ 为奇步 $(3x+1)/2$、偶步 $x/2$。

**结果 A（区间）。** 设一列正整数循环的奇位比例趋于 $p$，$L\to\infty$，循环块熵 $H_L=hL-o(L)$。对固定
$$
 c<1+\tfrac12(1-\kappa)(1-h)=1.02330645\ldots
$$
任何长至多 $2^{cL}$ 的整数区间，乃至 $2^{o(L)}$ 个这种区间的并，至多命中 $o(1)$ 比例的相位。区间可以按整圈选定，无须从零开始。第三十五篇只得到 $c<1$。

**结果 B（闭合计数）。** 不对任何字预设熵下界。令 $N(X)$ 为 $[1,X]$ 内处于任意正整数循环的不同整数个数，包含平凡循环。则
$$
 \boxed{\quad N(X)\ll X^{h-0.0002}.\quad} \tag{B}
$$
证明先假设有足够多的低点，利用全圈置换性导出重叠的两个高熵窗口。对于同一个投影 $Y$，二进未来给出的熵下界比三进历史与整数高度给出的上界高出线性量。这给第二十三篇的指数 $h$ 一个严格节省。使用子空间定理，未给出有效的起始阈值。

**范围。** A 约束分布在整圈中的一批相位，B 约束全体周期整数的计数。尚未证明高熵闭合会有正比例相位落入 A 的区间，也未证明所需低点数一定超过 B。特别是不能把 A 和 B 合并成所有高熵闭合都不可能的结论。

## 1. 三段分解与同一个高位块

令 $U,V,W$ 为连续的三段，每段 $b$ 位。$x$ 为读完 $U$ 时的整数，$y$ 为读完 $V$ 时的整数。$u,v$ 是 $U,V$ 的重量。本节到第 3 节允许在任意有限批实际轨道段上按任意概率抽样，第 4 节对循环相位均匀抽样，第 5 节对全体周期低点均匀抽样。令
$$
 N=2^b,\quad M=N^2,\quad q=3^u,\quad P=3^v,\quad A=u+v.
$$
用 $C_J$ 表示段 $J$ 的仿射常数，$N x_{\rm out}=3^{|J|_1}x_{\rm in}+C_J$。令 $[\,]_r$ 为模 $r$ 最小非负代表，模 1 取零。取
$$
 H=[N^{-3} C_U]_q,\quad R=[-3^{-|W|_1}C_W]_N,\quad
 m=[3^{-A}]_M.
$$
由历史及未来，
$$
 x=q d+M H,\quad y=R+Nt,\qquad P x+C_V=N y
$$
对某些整数 $d,t$ 成立。这里 $H$ 使用 $N^{-3}$，因为 $x\equiv N^{-1}C_U\bmod q$，还需再除以 $M$。若 $m qP=1+Mk$，直接消元得
$$
 d=-m C_V+NmR+M\big(m(t-PH)-kd\big).
$$
于是同一个量有两种读法
$$
 \boxed{
 Y=\left[\left\lfloor\frac{x-MH}{qN}\right\rfloor\right]_N
   =[B+J]_N,\quad
 B=\left[\left\lfloor\frac{-m C_V}{N}\right\rfloor\right]_N,\quad
 J=[mR]_N.} \tag{1}
$$
向下取整适用于负数。$J$ 来自最右段奇偶字的二进余数，$B$ 来自中段常数乘奇数逆元后的高 $b$ 位。它们可能相关，后面的估计会扣除相关性的代价。

公开标签 $G$ 至少含 $u,v$ 及 $s=\lceil\log(1+C_V)\rceil$。三者共 $O(\log b)$ 比特。给定 $G,U$，若 $x$ 在一个已知长度 $X_G$ 的区间，则 (1) 第一式至多取 $2+X_G/(Nq)$ 个值，故
$$
 H(Y\mid G)\le hb-\ell\,\mathbb E(u-pb)
     +\mathbb E\log(2+X_G/(Nq)). \tag{2}
$$
这里 $H(U\mid G)\le H(U)\le hb-\ell\,\mathbb E(u-pb)$ 来自与独立 Bernoulli$(p)$ 的交叉熵。若没有统一的区间，可公布 $j=\lceil\log^+(x/M)\rceil$，取 $X_G=M2^j$。相应的高度项只付一次 $j$，外加 $H(j)$ 计入标签成本。

## 2. 中段投影为什么不丢掉线性数量的比特

固定 $G$。令 $\mu_G$ 为一个 $B$ 值最多能容纳多少个不同的中段 $V$。固定重量 $v$ 时，$C_V$ 决定 $V$，因为 $[-3^{-v}C_V]_N$ 决定完整的前 $b$ 位。下文证明一致估计
$$
 \log\mu_G\le \max(0,s-b,s-\theta A)+o(b). \tag{3}
$$

**短向量排除。** 固定 $\varepsilon>0$。当 $b$ 充分大，$0\le A\le2b$ 时，不存在非零整数 $t,c$ 满足
$$
 |t|<2^b,\quad 0<|c|\le 2^{\min(b,\theta A)-\varepsilon b},
 \qquad 3^A t\equiv c\pmod{2^{2b}}. \tag{4}
$$
置 $X=3^A t,\ Y'=X-c$，两坐标均非零。对 $(X,Y')$ 在实处取线性型 $X,X-Y'$，在 2、3 处均取 $X,Y'$。各处线性独立，归一化 $|p|_p=1/p$。乘积满足
$$
 |X||X-Y'|\cdot |XY'|_2 |XY'|_3
 \le 3^A |t c|\,2^{-2b}3^{-A}\le2^{-\varepsilon b}.
$$
坐标最大值至多 $2^{6b}$。除去两坐标的最大公因数 $d$ 时，乘积乘上 $(d/2^{v_2(d)}3^{v_3(d)})^{-2}\le1$。因此本原化后也满足以本原高度的 $-\varepsilon/6$ 次幂为上界的乘积不等式。由 [Schlickewei 的 $p$ 进子空间定理，Evertse 讲义定理 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1)，取 $r=n=2$，所有这些向量落在有限条固定有理直线上。但 $|1-Y'/X|\le 2^{-\varepsilon b}$，且 $X\ne Y'$。有限条直线不可能沿无穷子列满足这个条件。这证明了 (4)，不要求 $A/b$ 有特定极限。

**装箱。** 同一 $B$ 内，$[-m C_V]_M$ 落在同一长 $N$ 的整数段中。两个不同常数的代表之差 $t$ 满足 $|t|<N$，且 $3^At$ 模 $M$ 等于两个常数之差 $c$（按相反顺序）。若 $0<|c|<M$，则 $t\ne0$。由 (4)，常数之间必须隔开至少 $2^{\min(b,\theta A)-\varepsilon b}$。在 $[0,2^s)$ 装箱，得 (3)，其中 $\varepsilon$ 可任意小。有限 $b$ 也可直接求
$$
 d_{b,A}=\min_{1\le t<N}\min([3^A t]_M,[-3^A t]_M).
$$
间距至少为 $d_{b,A}$，包括代表相同但常数相差 $M$ 倍数的情形。

令 $F_V$ 是中段所有后缀上“重量减去 $p$ 乘长度”的最大绝对值。按奇位求和，每个 $2^i3^{|V[i+1:]|_1}$ 至多 $2^{b+\theta F_V}$。所以
$$
 \mathbb E\log\mu_G
 \le\theta\big(\mathbb E F_V+\mathbb E|u-pb|\big)+o(b). \tag{5}
$$
这里对 $s-\theta A$ 还用了 $C_V/3^v<2^b$，故 $s-\theta A\le b-\theta u+O(1)$。这样无需额外估计 $v$ 偏差对 (3) 的影响。

## 3. 二进逐位熵下界

令 $Q_j$ 为 $j$ 个独立 Bernoulli$(p)$ 的分布，所有相对熵都用比特。记
$$
 D_1=D(\mathcal L(VW)\Vert Q_{2b}),\quad d=D_1+H(G),
 \qquad E_d=d+\ell\sqrt{(\ln2)b d/2}.
$$
则有有限下界
$$
 \boxed{H(Y\mid G)\ge [1-\kappa(1-h)]b-(1+\kappa)E_d
                       -\kappa\mathbb E\log\mu_G.} \tag{6}
$$

**第一步。** 由条件相对熵的链式法则，给定 $W,G$ 后 $V$ 对参考律的期望散度至多 $d$，且 $|\mathbb E(v-pb)|\le\sqrt{(\ln2)b d/2}$。后者可按位用 Pinsker 再用 Cauchy。由 (3) 中的纤维定义，
$$
 H(B\mid W,G)\ge H(V\mid W,G)-\mathbb E\log\mu_G
                 \ge hb-E_d-\mathbb E\log\mu_G. \tag{7}
$$

**第二步。** 从低位到高位读 $Y$。第 $i$ 位额外给出 $G,W[:i],B_{<i}$，记为 $\mathcal F_i$。它们已确定全部较低输出位和当前进位。因为 $m$ 为奇数，$J$ 的第 $i$ 位是 $W_i$ 或其翻转，翻转由 $G,W[:i]$ 决定。事实上入口余数同模 $2^i$ 且相差 $2^i\bmod 2^{i+1}$，经过相同前缀后第 $i$ 步的输入相差奇数。

令 $a_i=\Pr(B_i=1\mid\mathcal F_i)$。保留 $B_i$ 的条件律，将 $W_i$ 替换为独立 Bernoulli$(p)$。此时输出位的参数为 $p*(a_i)=p(1-a_i)+(1-p)a_i$ 或其补。对任意 $a\in[0,1]$，
$$
 h_2(p*a)\ge1-\kappa(1-h_2(a)).
$$
理由是 $1-h_2((1-z)/2)=\sum_{j\ge1}z^{2j}/((2j)(2j-1)\ln2)$，把 $z$ 换为 $(1-2p)z$ 后每项至多乘 $\kappa$。

**第三步。** 实际条件输出律与替换后输出律的逐位相对熵之和（先取期望）至多 $d$。对第 $i$ 位用数据处理，上界是 $W_i$ 给定 $\mathcal F_i,B_i$ 对 Bernoulli$(p)$ 的散度，再给出整个 $V$ 只会增大期望散度。逐位相加后即受 $D_1+I(VW;G)$ 控制。对实际参数 $r$ 和理想参数 $s'\in[1-p,p]$，
$$
 h_2(r)\ge h_2(s')-\ell|r-s'|-D_2(r\Vert s').
$$
故替换的总损失至多 $E_d$。最后 $\sum_i H(B_i\mid\mathcal F_i)\ge H(B\mid W,G)$，代入 (7) 得到 (6)。这里没有将同一条字的中段与右段当作独立样本。

## 4. 结果 A 的证明

取 $b=\lfloor L/2\rfloor$。由平稳抽样，$UV,VW$ 都是长 $2b$ 的块，二者的参考散度都是 $o(b)$。若某个区间并命中概率沿子列至少为 $\zeta>0$，在命中事件上重新抽样。两散度仍为 $o(b)$，因为加入事件指示只增加至多 1 比特，条件化只需再除以 $\zeta$。把命中的区间编号放进 $G$，标签熵仍为 $o(b)$。

下文用一个统一的偏差估计。若 $D(\mathcal L(J)\Vert Q_b)\le D'$，则对各后缀的最大绝对重量偏差 $F_J$ 有
$$
 \mathbb E F_J\le\sqrt{\tfrac b2\big((\ln2)D'+\ln(2b+2)\big)}. \tag{8}
$$
对每个带符号的后缀偏差 $Z$，参考律下 $\mathbb E e^{tZ}\le e^{bt^2/8}$。单步对数矩母函数在零的一阶导数为零，二阶导数为倾斜后二点律的方差，至多 $1/4$。将至多 $2b+2$ 项求和，再用指数倾斜的相对熵不等式并优化 $t>0$ 即得 (8)。

所以 $\mathbb E F_V,\mathbb E|u-pb|=o(b)$。式 (6) 下界为 $[h+(1-\kappa)(1-h)]b-o(b)$。而 (2) 上界为 $hb+2(c-1)_+ b+o(b)$，出现严格矛盾。这就证明了 A。还有一个不依赖单一区间的版本。只要对每个 $G,U$，数
$$
 \left[\left\lfloor (x-MH)/(qN)\right\rfloor\right]_N
$$
只取至多 $2^{\alpha b}$ 个值，$\alpha<(1-\kappa)(1-h)$，且 $H(G)=o(b)$，亦可排除正比例命中。因为给出 $U$ 的代价至多 $hb+o(b)$。这一形式允许任意大的高度和极分散的区间。

## 5. 从全圈置换性导出结果 B

令 $\mathcal P$ 为所有正整数周期点的集合，$T$ 在上面是置换。不需要假设周期个数有限。

### 5.1 起始上界

取 $X\ge2$，$k=\lceil\log X\rceil$，在 $\mathcal P\cap[1,X]$ 上均匀抽点 $z$，点数 $n_0=N(X)$。精确递推给出
$$
 \log(T^k z/z)=\theta a_k-k+e_k,\qquad
 0\le\mathbb E e_k\le \frac{k(1+\ln n_0)}{3(\ln2)n_0}. \tag{9}
$$
因为每个时刻的像互异，倒数和至多调和数。$T^k$ 将最低的 $n_0$ 个点送至 $n_0$ 个不同的周期点，所以左边期望非负。又 $k$ 位未来确定 $z\bmod2^k$，在当前区间唯一。因此
$$
 \log n_0\le hk-\ell\,\mathbb E(a_k-pk)
            \le hk+(\ell/\theta)\mathbb E e_k.
$$
若 $n_0<X^{h/2}$ 已够用，否则误差趋零。于是 $N(X)\ll X^h$，后面只用此初步界。

### 5.2 整段移位后的高度越界代价

先只取 $X=M=2^{2b}$。反设对无穷多个 $b$ 有
$$
 \log n_0\ge (2h-\epsilon)b,\qquad \epsilon=0.0004. \tag{10}
$$
从 $z$ 连续读四个长 $b$ 的段 $D_0,U,V,W$。令 $x=T^{2b}z$，即 (1) 中的 $x$。前两个段的联合熵正是 $\log n_0$。置 $a=|D_0 U|_1$。由 (9) 及交叉熵，$-o(1)\le\mathbb E(a-2pb)\le\epsilon b/\ell$。取子列使
$$
 \ell\,\mathbb E(a-2pb)/b\ \to g\epsilon,\qquad 0\le g\le1.
$$
于是
$$
 D(\mathcal L(D_0 U)\Vert Q_{2b})\le(1-g)\epsilon b+o(b),\qquad
 0\le\mathbb E\log(x/z)\le(\theta/\ell)g\epsilon b+o(b).
$$
即使少量点非常高，也有
$$
 \Pr(x\le M2^{-t})\le \min(1,C\,2^{\epsilon b-ht}).
$$
这里用的是 $x$ 取不同周期整数及 §5.1 的上界。积分得 $\mathbb E\log^+(M/x)\le\epsilon b/h+O(1)$。公布 $j=\lceil\log^+(x/M)\rceil$，由 $z\le M$，
$$
 \boxed{\mathbb E j\le(\theta g/\ell+1/h)\epsilon b+o(b)
    \le(2.1g+1.1)\epsilon b+o(b).} \tag{11}
$$
$T(y)\le2y$ 保证 $0\le j\le2b$，标签只有 $O(\log b)$ 比特。完整 $2b$ 步移位使平均越界位数正比于 $\epsilon b$。

还要估计单段重量。由 $\theta(a-2pb)=\log(x/z)-e_{2b}$，
$$
 \mathbb E(2pb-a)_+\le(\mathbb E\log^+(M/x)+\mathbb E e_{2b})/\theta.
$$
所以 $\mathbb E|a-2pb|/2\le(1/(2\ell)+1/(h\theta))\epsilon b+o(b)\le1.4\epsilon b+o(b)$。令 $u_0=|D_0|_1$。在参考律下 $u-u_0$ 为 $2b$ 个带符号的中心化增量之和。与 (8) 同理，用两个符号的指数矩得
$\mathbb E|u-u_0|\le\sqrt{b((\ln 2)D(\mathcal L(D_0U)\Vert Q_{2b})+\ln2)}$。因 $2(u-pb)=(u-u_0)+(a-2pb)$，
$$
 \frac{\mathbb E|u-pb|}{b}\le u_*+o(1),\qquad
 u_*=0.42\sqrt{(1-g)\epsilon}+1.4\epsilon. \tag{12}
$$

### 5.3 右侧两段也必须接近最大熵

给出 $VW,j$ 后，$x$ 位于 $[1,2^jM]$ 且其模 $M$ 类确定，故至多 $2^j$ 种。由于 $x$ 与 $z$ 在所取点上互相唯一确定，
$$
 H(VW)\ge\log n_0-\mathbb E j-O(\log b).
$$
再对 $T^{4b}z$ 使用最低点排序，得
$$
 \mathbb E\log(T^{4b}z/x)\ge-\mathbb E\log(x/z)
 \ge-(\theta/\ell)g\epsilon b-o(b).
$$
对从 $x$ 起算的 $2b$ 步，(9) 中的校正上界仍成立，故 $-\ell\,\mathbb E(|VW|_1-2pb)\le g\epsilon b+o(b)$。合并得
$$
 D_1/b\le(2.1+3.1g)\epsilon+o(1).
$$
标签 $G=(u,v,s,j)$ 只用 $O(\log b)$ 位。令
$$
 d_*=(2.1+3.1g)\epsilon,\quad f_*=0.6\sqrt{d_*}.
$$
由 (8)，$\mathbb E F_V/b\le f_*+o(1)$。由 (5)，$\mathbb E\log\mu_G/b\le1.6(u_*+f_*)+o(1)$，且 $E_d/b\le d_*+0.8 f_*+o(1)$。

### 5.4 对同一量的严格冲突

由 $X_G=2^jM$，(2) 中的高度项至多 $\mathbb E j+\theta\mathbb E(pb-u)_++O(1)$。若 $u<pb$，历史编码和高度两项损失同号，所以合计系数取 $\theta+\ell<2.4$。于是
$$
 H(Y\mid G)/b\le h+2.4u_*+3.2\epsilon+o(1).
$$
另一方面 (6) 给出
$$
 H(Y\mid G)/b\ge h+0.046-1.07(d_*+0.8f_*)-0.112(u_*+f_*)-o(1).
$$
这里 $\kappa<0.07$，$(1-\kappa)(1-h)>0.0466$。两界相容要求
$$
 0.046\le 2.512u_*+0.968 f_*+3.2\epsilon+1.07d_*+o(1).
$$
注意 $g$ 增大时两段所用的散度预算一减一增。对两个根号一起用 Cauchy，因 $3.1(1-g)+(2.1+3.1g)=5.2$，
$$
 \begin{aligned}
 2.512u_*+0.968 f_*+3.2\epsilon+1.07d_*
 &\le \sqrt{\epsilon}\sqrt{5.2\left(
 \frac{(2.512\cdot0.42)^2}{3.1}+(0.968\cdot0.6)^2\right)}
  +(2.512\cdot1.4+3.2+1.07\cdot5.2)\epsilon\\
 &<1.91\cdot0.02+12.3\cdot0.0004=0.04312.
 \end{aligned}
$$
矛盾。故最终 $\log N(2^{2b})<(2h-\epsilon)b$。把任意 $X$ 向上取到最邻近的 4 的幂，至多增大 4 倍，得到 (B)。

## 6. 代回全圈闭合

写 $\sigma=h-0.0002$。对全体最小元至少为 $m$ 的不同本原正整数循环，按二倍区间求和，用 (B) 有
$$
 \sum_{\min\Gamma\ge m}\delta_\Gamma
 \le\frac{1}{3\ln2}\sum_{\substack{x\in\mathcal P\\x\ge m}}\frac1x
 \ll m^{\sigma-1}.
$$
单圈因而满足 $m\delta\ll m^\sigma$。这在充分大的 $m$ 上改进了第二十三篇的渐近幂次，但由于常数无效，不能代替已有显式的有限验证。若一圈有正比例的点不超过 $X$，则 $X\gg S^{1/\sigma}$。如果还满足 A 的高熵条件，这些点也不能集中于宽度 $2^{cL}$ 的次指数多个区间。

**仍然可能的尺度。** 当 $\delta\asymp1/R,\ m\asymp R^{1.4}$ 时，单圈需要的 $m\delta$ 只有 $R^{0.4}$ 量级，幂次计数上界仍大得多。全圈高熵也不自动给出 $L\sim\log m$ 上的低区条件高熵。要沿这个方向继续，(1) 左侧的带符号高位比整个高度更适合作为目标。只需压低它在给出历史后的条件容量，无须把所有巨大的整数压进同一个实区间。

## 7. 复核

在 CollatzLean 目录运行

~~~powershell
lake env lean research_notes/纯对数动力学/G22ThreeBlocks.lean
python -B research_notes/纯对数动力学/verify_three_blocks.py
~~~

Lean 的 split、digit、collision 分别核对 (1) 的整数分解、欧几里得商的两侧界及同箱差关系，slack 核对 §5.4 中 Cauchy 步骤与常数冲突。Python 穷举 $1\le b\le6$ 下所有 299592 个三段字，检验有符号的 (1)，另对若干 $b,u$ 和全部中段字核验有限装箱，并用有理区间核对数值常数。一般熵、计数及子空间定理的应用均为书面推导，未形式化。
