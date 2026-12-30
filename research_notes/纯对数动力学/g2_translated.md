# 纯对数动力学 XXXVIII · 任意平移区间的闭合容量与有限时间汇合

接续[三段余数法](g2_three_blocks.md)。[Lean 代数与常数引理](G22Translated.lean) · [精确复核](verify_translated.py)。

## 1. 结论

用 $T(x)=x/2$（偶），$T(x)=(3x+1)/2$（奇），对数以 2 为底。固定
$$
 \theta=\log 3,\quad p=1/\theta,\quad h=h_2(p),\quad
 \ell=\log(p/(1-p)),\quad\kappa=(2p-1)^2,\quad
 \sigma=h-0.0005=0.949455527\ldots
$$
令 $\mathcal P$ 为全部处在正整数循环中的整数。对**任意**含 $X\ge1$ 个连续正整数的区间 $I$，
$$
 \boxed{\quad |\mathcal P\cap I|\le C X^\sigma.\quad} \tag{1}
$$
常数不依赖区间起点。这把上一章从 1 起计数的幂次节省 $0.0002$ 增至 $0.0005$，并允许共同平移任意大。

更一般地，记 $b=\lceil(\log X)/2\rceil$。当 $n\ge300000b$ 时，
$$
 \boxed{\quad |T^n(I)|\le C X^\sigma.\quad} \tag{2}
$$
这里每个点恰好走相同的 $n$ 步。任何有限个本原循环的并上 $T$ 都是置换，(2) 立即推出 (1)。时间系数是为递推留余量选择的，无最优性主张。常数 $C$ 非有效，因为下文引用了[第三十七篇 §2](g2_three_blocks.md) 中依赖子空间定理的装箱引理。

**与高容量下界的交点。** 若 $Z$ 是任意有限支撑随机正整数，给定标签 $J$ 后落在某个含 $X_J$ 个整数的已知区间，$n\ge300000\max_J\lceil(\log X_J)/2\rceil$，则
$$
 \boxed{H(Z\mid T^n Z,J)\ge H(Z\mid J)-\sigma\,\mathbb E\log X_J-\log C.} \tag{3}
$$
只需按标签对输出应用 (2)，再用确定性。若右边为正，某个组内发生真实汇合。闭合时左边为零，即使标签依赖于整条轨道也成立。这直接给出同一条件格上的算术上界，适用于绝对高度非常大但允许值集中在窄区间的情形。

## 2. 首次下降的区间收缩

对从 $z$ 起步的轨道令 $a_t$ 为前 $t$ 步奇位数，
$$
 D_t=\theta a_t-t,\qquad
 T^t z=2^{D_t}(z+\tau_t),\qquad
 \tau_t=\tfrac13\sum_{i<t,\ w_i=1}2^{-D_i}.
$$
本篇 $D_t$ 是对数倍率。令 $M=2^{2b}$，起点位于 $[m,m+M)$，$m$ 无大小限制。固定
$$
 r=0.00005,\qquad K=300000,\qquad \varepsilon=0.001.
$$
若 $t\le4b$ 是首次 $D_t\le-rb$ 的时刻，则 $D_i>D_t$ 对 $i<t$ 成立，故 $2^{D_t}\tau_t\le a_t/3$。更重要的是，**固定首次下降时刻 $t$ 就固定了 $a_t$**。因为 $D_{t-1}>-rb$，最后只能走偶步，$-rb-1<D_t\le-rb$。区间长 1 而 $a_t$ 的格距为 $\theta>1$。因此同一时刻的全部像都在同一个区间
$$
 [2^{D_t}m,\ 2^{D_t}(m+M)+t/3).
$$
其长度至多 $2^{2b-rb}+4b/3$。完全未用 $m$ 的位数。

若至 $4b$ 都没有下降至该阈值，则对 $t\le4b$ 有 $\tau_t\le(4b/3)2^{rb}$。尤其令 $x=T^{2b}z$，给出 $a_{2b}$ 后，全部 $x$ 位于一个已知的实区间，长度至多
$$
 2^{D_{2b}}\left(M+(4b/3)2^{rb}\right)=2^{2b+D_{2b}+o(1)}. \tag{4}
$$
区间位置可以随 $a_{2b}$ 变化。把它视作标签的一部分只用 $O(\log b)$ 比特。

## 3. 从反例取出必须有高容量的一组

令 $F(b)$ 为遍历所有起点 $m\ge1$ 时 $|T^{Kb}([m,m+4^b)\cap\mathbb Z)|$ 的最大值。这个最大值存在，因为大小为 $1,\ldots,4^b$ 中的整数。若 $F(b)/4^{\sigma b}$ 无界，可取趋于无穷的纪录尺度 $b$，使该比值至少为 1 且不小于一切更小尺度上的比值。取达到最大值的区间，每个不同的末端像只留一个起点。得到 $F(b)$ 个点，直到 $Kb$ 步的每个共同时间它们都互异。

置 $b'=b-\lfloor b/60000\rfloor$。充分大时
$$
 2^{2b-rb}+4b/3+1\le4^{b'},\qquad t+Kb'\le Kb\quad(t\le4b).
$$
前者由 $2/60000<r$，后者由 $K/60000=5$ 得到，取整的损失由 $b\ge300000$ 吸收。于是固定首次下降时刻的点至多 $F(b')$ 个。所有发生首次下降的点所占比例不超过
$$
 4b\,F(b')/F(b)\le4b\,4^{-\sigma\lfloor b/60000\rfloor}=o(1).
$$
对剩下的起点均匀抽样，记为 $z$。可得
$$
 H(z)\ge (2h-\varepsilon)b-o(1),\qquad
 D_t>-rb\ (0\le t\le4b),\qquad
 H(x)=H(z). \tag{5}
$$
最后的等号来自未汇合。没有使用任何关于原字高熵或返回频率的假设。

## 4. 共享同一次漂移的两个窗口

连续读四个长度 $b$ 的字 $D_0',U,V,W$，重量分别为 $u_0,u,v,w$。为避免混淆，$D_0'$ 只表示第一段字，$D_t$ 仍是对数倍率。设 $a=u_0+u$，$Q_j$ 为独立 Bernoulli$(p)$ 参考律，$D_{\rm KL}$ 用比特。前两段确定 $z\bmod M$，加上已知区间 $[m,m+M)$ 即唯一确定 $z$。故
$$
 D_{\rm KL}(D_0'U\Vert Q_{2b})=2hb-\ell\,\mathbb E(a-2pb)-H(z).
$$
沿子列令 $\ell\,\mathbb E(a-2pb)/b\to g_0$，$g=\max(0,g_0)$。由 (5)，$-r\le g_0\le\varepsilon$，从而
$$
 0\le g\le\varepsilon,\qquad
 D_{\rm KL}(D_0'U\Vert Q_{2b})/b\le\varepsilon+r-g+o(1).
$$

**前半段和后半段的重量差。** 对 $u-u_0$ 用两种符号的指数矩，参考律下矩母函数至多 $\exp(2bt^2/8)$。同[第三十七篇 (8)](g2_three_blocks.md)，偏差均值至多 $\sqrt{b((\ln2)D_{\rm KL}+\ln2)}$。设
$$
 a_*=0.42\sqrt{\varepsilon+r-g}.
$$
于是 $\mathbb E|u-u_0|/(2b)\le a_*+o(1)$。由 $a-2pb\ge-rb/\theta$ 和 $2(u-pb)=(u-u_0)+(a-2pb)$，
$$
 \mathbb E|u-pb|/b\le a_*+0.65g+r+o(1). \tag{6}
$$

**右半部的散度。** 标签 $G$ 含 $a,u,v$ 及 $\lceil\log(1+C_V)\rceil$，共 $O(\log b)$ 位。已知 $VW$，$x\bmod M$ 确定，在 (4) 中至多有 $1+2^{D_{2b}+o(1)}$ 个提升。因此
$$
 H(VW)\ge H(x)-\mathbb E(D_{2b})_+-O(\log b),\qquad
 \mathbb E(D_{2b})_+/b\le2.1g+r+o(1).
$$
又 $D_{4b}-D_{2b}=\theta(|VW|_1-2pb)$，故 $-\ell\,\mathbb E(|VW|_1-2pb)/b\le g+r+o(1)$。记
$$
 d=D_{\rm KL}(VW\Vert Q_{2b})+H(G),\quad
 d_*=\varepsilon+2r+3.1g=0.0011+3.1g,\qquad f_*=0.6\sqrt{d_*}.
$$
于是 $d/b\le d_*+o(1)$。中段 $V$ 所有后缀的最大绝对重量偏差 $F_V$ 满足 $\mathbb E F_V/b\le f_*+o(1)$，仍由指数矩界。这里 $g$ 越大，给前两段的散度预算就越小，不能对两边分别取最坏的 $g$。

## 5. 同一投影上的上下界

用[第三十七篇 (1)](g2_three_blocks.md) 的量，$N=2^b,\ q=3^u,\ m'=[3^{-(u+v)}]_M$，$R$ 为 $W$ 的二进入口余数，$H=[N^{-3}C_U]_q$。写
$$
 B=\left[\left\lfloor-m'C_V/N\right\rfloor\right]_N,\quad
 Y=[B+m'R]_N=
 \left[\left\lfloor (x-MH)/(Nq)\right\rfloor\right]_N .
$$

### 5.1 来自整数高度的上界

给定 $G,U$ 后，(4) 的区间除以 $Nq$，长度指数为
$$
 2b+D_{2b}-b-\theta u=\theta u_0-b=D_b.
$$
这是把同一批点的真实倍率与历史模数配在一起的抵消，区间起点没有任何影响。故
$$
 \begin{aligned}
 H(Y\mid G)&\le hb-\ell\,\mathbb E(u-pb)+\mathbb E(D_b)_++O(1)\\
 &\le hb+\frac{\theta-\ell}{2}\mathbb E(a-2pb)
       +\frac{\theta+\ell}{2}\mathbb E(u_0-u)+rb+O(1).
 \end{aligned}
$$
第二行用了 $D_b>-rb$。用 $(\theta-\ell)/(2\ell)<0.55,\ \theta+\ell<2.4$ 得
$$
 \boxed{H(Y\mid G)/b\le h+2.4a_*+0.55g+r+o(1).} \tag{7}
$$

### 5.2 保留中段位偏差的熵下界

定义
$$
 B_* = 0.0501+2.4f_*+d_*+1.6(a_*+0.65g+r).
$$
由第三十七篇的装箱界 (5) 和条件熵界 (7)，
$$
 b-H(B\mid W,G)\le b B_*+o(b).
$$
具体地，$1-h<0.0501$，中段编码损失至多 $d+\ell f_* b+o(b)$，同箱多重性平均对数由 (6) 至多 $1.6(f_*+a_*+0.65g+r)b+o(b)$。这里的小量对 $0\le u,v\le b$ 一致，使用上一章的 $p$ 进子空间定理。

为收紧误差，重述逐位比较。按低位顺序，给定 $\mathcal F_i=(G,W[:i],B_{<i})$，令 $t_i=\Pr(B_i=1\mid\mathcal F_i)$。把 $W_i$ 替换为独立 Bernoulli$(p)$，输出位参数为 $s_i=p(1-t_i)+(1-p)t_i$ 或其补；实际参数记为 $r_i$。因前缀确定较低输出位且乘数为奇数，给定 $\mathcal F_i$ 时当前输出是 $B_i$ 与 $W_i$ 的异或或其翻转。数据处理和链式法则给
$$
 \sum_i \mathbb E D_2(r_i\Vert s_i)\le d,\qquad
 \sum_i \mathbb E(1-h_2(t_i))\le b-H(B\mid W,G).
$$
第一式先条件化 $B_i$，再补给整个 $V$，于是只用到 $W$ 给定 $G,V$ 的条件散度。第二式给出整个 $W$ 再逐位求和。

有 $1-h_2(s_i)\le\kappa(1-h_2(t_i))$，由二元熵的偶次幂展开。进一步，
$$
 \left|\log\frac{s_i}{1-s_i}\right|\le\ell\,|1-2t_i|.
$$
因为左侧为 $2\operatorname{arctanh}(|2p-1|\cdot|1-2t_i|)/\ln2$，用凸性取两端连线。由 Pinsker，
$$
 \sum_i\mathbb E (1-2t_i)^2\le2\ln2\,[b-H(B\mid W,G)],\qquad
 \sum_i\mathbb E (r_i-s_i)^2\le(\ln2)d/2.
$$
展开 $h_2(r_i)$ 在 $s_i$ 的切线减去相对熵，线性项用 Cauchy。设 $E_B=b-H(B\mid W,G)$，便有有限形式
$$
 b-H(Y\mid G)\le \kappa E_B+\ell(\ln2)\sqrt{E_B d}+d.
$$
因为 $\kappa<0.07,\ \ell\ln2<0.56$，可得
$$
 \boxed{H(Y\mid G)/b\ge1-0.07B_*-0.56\sqrt{B_*d_*}-d_*-o(1).} \tag{8}
$$

### 5.3 严格冲突

(7) 与 (8) 要求
$$
 0.05<1-h\le
 0.07B_*+0.56\sqrt{B_*d_*}+d_*+2.4a_*+0.55g+0.00005+o(1).
$$
去掉 $o(1)$ 后右边严格小于 $0.049$。一个全有理数核验是依次使用
$$
 2\cdot0.11\sqrt{B_*d_*}\le0.11^2B_*+d_*,
 \quad 0.06 a_*\le0.42(0.00105-g+0.03^2),
 \quad 0.076 f_*\le0.6(d_*+0.038^2).
$$
替换后为关于 $g$ 的仿射函数，$g=0,0.001$ 时分别小于 $0.04893927,0.04888921$。故无穷多个纪录尺度不可能存在。得 $F(b)\ll4^{\sigma b}$。任意长度 $X$ 向上取到最近的 4 的幂至多损失常数因子，增加迭代次数不会增加像集大小。这证明了 (2)。

## 6. 对闭合路径图的直接用法

设 $A$ 是本原整数循环上选择的相位集，路径图的允许高度能用任意一批整数区间 $I_j$ 覆盖，宽度按包含的整数个数 $X_j$ 计算。相位必须互异，故
$$
 |A|\le C\sum_j X_j^\sigma. \tag{9}
$$
区间允许相交、长度不一和位置依赖全圈。若先知道高度允许区间由锚点预测中心 $P$ 加上一段 $[0,V]$ 组成，可对任意 $W\ge1$ 覆盖 $P$。写 $N(P,W)$ 为所需长 $W$ 的区间数，按整数中心计，则
$$
 |A|\le C\inf_{W\in\mathbb N,\ W\ge1} N(P,W)(W+\lfloor V\rfloor)^\sigma .
$$
这给出共同中心族的多尺度必要条件。若使用取模后的中心集合，必须先补回允许的整数提升，不能把一个模区间当成一个实区间。

还有一个与真实高度无关的推论。取任意位于远处的长度 $X$ 的区间，并在其中均匀抽取一个正整数。经过 (2) 的步数，信息损失至少为 $(1-\sigma)\log X-O(1)$。在一个假定闭合的候选子集上使用它时，必须对**该子集**计算初始熵。若候选非常稀疏，全区间的汇合不能替代候选之间的汇合。

**仍缺什么。** 高熵窗口的实际高度可能散布在指数多个互相远离的窄区间中。全圈闭合使每个区间的允许容量降至 $O(X^\sigma)$，但还没有给出一个对所有高熵闭合都足够小的 $\sum_j X_j^\sigma$。在 $\delta\asymp1/R$、最小元 $m\asymp R^{1.4}$ 的例示尺度，$m\delta$ 仍远低于 $m^\sigma$。本篇没有排除此区间，也没有证明完整 G2.2′。

## 7. 不限制标签总熵时，同一高位必须预测哪些窗口

对一列循环，假设 $R/S\to p$ 且 $H_L=hL-o(L)$。从均匀循环相位 $i$ 取一个标签 $J_i$。给定 $J_i$ 后，$x_i$ 落在一个宽度至多 $2^{cL}$ 的已知实区间，$c\ge0$ 固定。标签可非常复杂，比如 $J_i=\lfloor x_i/2^L\rfloor$，此时 $c=1$。对每个固定 $K_0>0$，**同一个标签**满足
$$
 \inf_{|t|\le K_0L}\ \frac1L I(J_i; w[i+t:i+t+L])
 \ \ge\ \max\{0,\ h-\sigma c,\ (1-\kappa)(1-h)/2-(c-1)_+\}-o(1).
 \tag{10}
$$
$t$ 是整数且取确定偏移，不按样本选择。特别地 $c=1$ 时，右边至少为 $0.02330645\ldots-o(1)$。这直接约束高位中的预测信息，允许标签本身有远超 $L$ 的熵。

**将区间传送到邻近窗口。** 任取上述 $t$。从较早点开始，令 $F$ 为至较晚点的各前缀 $|D_j|$ 的最大值。将这段分成长度至多 $L$ 的至多 $\lceil K_0\rceil+1$ 段。每段由平稳性、长度 $L$ 的相对熵为 $o(L)$ 及第三十七篇 (8) 所用的指数矩法得到最大前缀偏差的期望为 $o(L)$，故 $\mathbb EF=o(L)$，一致于 $t$。这里指数矩公式见[第三十七篇 (8)](g2_three_blocks.md)。加报弧内奇位数和 $\lceil F\rceil$ 只占 $O(\log L)$ 比特。于是精确倍率 $2^{D_{|t|}}$ 已知，$\tau_{|t|}\le |t|2^F/3$。正向用 $x_{\rm late}=2^{D_{|t|}}(x_{\rm early}+\tau_{|t|})$，反向用 $x_{\rm early}=2^{-D_{|t|}}x_{\rm late}-\tau_{|t|}$，两种方向所得区间的整数长度至多 $2^{cL+2\lceil F\rceil+O(\log L)}$。位置可以任意大。

**第一项信息差。** 由 (1)，给出扩充标签后该窗口入口的熵至多 $\sigma cL+o(L)$，因而它产生的未来字条件熵也至多如此。扣除附加标签后得到 $h-\sigma c$。

**第二项信息差。** 写 $b=\lfloor L/2\rfloor$，以 $i+t$ 为 $V$ 的起点，取前一段 $U$ 和连续未来 $VW$。令 $G_0$ 只含 $u,v$ 和中段常数位长。此处最重要的是，(8) 的下界**不先给出** $J_i$。无条件的 $VW$ 散度为 $o(b)$，$\mathbb E|u-pb|=o(b)$，同箱损失为 $o(b)$，所以
$$
 H(Y\mid G_0)\ge [1-\kappa(1-h)]b-o(b).
$$
把 $J_i$ 和传送所需的额外标签记为 $\Pi$。用第三十七篇 (1) 的数位分解给出的算术上界，
$$
 H(Y\mid G_0,\Pi)\le H(U\mid G_0,\Pi)+(c-1)_+L+o(L).
$$
因为 $Y$ 由 $G_0,VW$ 确定，而 $H(G_0)=O(\log L)$，数据处理给出更精确的形式
$$
 I(VW;J_i)\ge I(U;J_i)+(1-\kappa)(1-h)b-(c-1)_+L-o(L).
 \tag{11}
$$
这里 $H(U)=hb+o(b)$ 由前缀相对熵得到。(10) 随即成立。式 (11) 的 $I(U;J_i)$ 项很重要，已经用于预报历史的那部分信息不能抵扣新窗口要求的增量。

例如，若预测标签只取自目标窗口紧邻的过去 $s=O(L)$ 位，且 $H_{L+s}=h(L+s)-o(L)$，则标签与未来的互信息至多 $H_s+H_L-H_{L+s}=o(L)$，与 $c=1$ 冲突。若标签包含全局相位或由大整数高位生成，则没有这个上界。不同 $t$ 的信息下界不能直接相加，(10) 不假定这些预测消耗独立信息。

## 8. 复核

在 CollatzLean 目录执行

~~~powershell
lake env lean research_notes/纯对数动力学/G22Translated.lean
python -B research_notes/纯对数动力学/verify_translated.py
~~~

Lean 形式化 first_minimum、image_strip、survives_earlier、time_left 和 strict_gap，即首次下降常数界、任意平移后的像区间、早期注入性、剩余时间及误差常数比较。Python 使用有理数核验常数，并在 75 组设置下测试 35958 个代表样本（各设置独立计数），其中 16817 个有首次下降，19141 个留在另一支。最大测试起点超过 1200 个二进位。短字测试特意采用较大的下降幅度和较短的迭代时间检验分支逻辑，不承担渐近证明。一般熵不等式、子空间定理和纪录尺度递推未在 Lean 中形式化。
