# 命题 A 的推广：局部特征 + 任意尺寸特征

记号同 computation.md：$T$ 为 3x+1 的 $(3x+1)/2$ 形式，$\Phi(x)=F(x\bmod 2^k)+G(\log x)$，$\Delta\Phi(x)=\Phi(Tx)-\Phi(x)$。

## 1. 局部增量为零的点只有两类【证，算】

对**任意** $F$，$\Delta F(x)=0$ 恒成立当且仅当 $Tx\equiv x\pmod{2^k}$。
- 偶数 $x=2y$：$y\equiv2y$，即 $x\equiv0\pmod{2^{k+1}}$；
- 奇数：$3x+1\equiv2x\pmod{2^{k+1}}$，即 $x\equiv-1\pmod{2^{k+1}}$。

所以只有 $P_0$ 和 $P_{-1}$ 两类（`propB.py` 对 $k=3,6,10$ 逐个剩余类核对）。它们正是 2-adic 不动点 $0$ 和 $-1$ 的整数逼近。在这两类点上，局部部分自动消失，问题只剩全局特征 $h_1,\dots,h_m$：
$$0\in\operatorname{conv}\{(\Delta h_1(x),\dots,\Delta h_m(x)) : x\in P_0\cup P_{-1}\},\ \text{且某个支撑点在 } S\text{ 中}\ \Longrightarrow\ \varepsilon^*\le0 .$$
若原点在凸包中，Carathéodory 定理保证存在至多 $m+1$ 个点的证书。

## 2. 有限 N 的计算（方向一、方向二）【算】

`scripts/propB.py` 只用 $P_0\cup P_{-1}$ 中的点求 $y\ge0$，要求 $\sum y\,\Delta h=0$ 且 $S=$ odd 上的权重为 1。结果：

| 全局特征 | $m$ | 证书支撑点数 | 最小测试规模 |
|---|---|---|---|
| $\log x$ | 1 | 2（$2^{k+1}-1,\ 2^{k+1}$，即命题 A） | $N=2^{k+3}$ |
| $\log x,\ \log\log(x+2)$ | 2 | 3 | $N=2^{k+3}$ |
| 再加 $\sqrt{\log x}$ | 3 | 4 | $N=2^{k+3}$ |
| 再加 $1/x$ | 4 | 5 | $N=2^{k+3}$ |
| $\log x,\ \sin\log\log(x+2)$ | 2 | 3 | $N=2^{k+3}$ |

$k=3,8$，$N=2^{k+3},2^{k+6},2^{k+10}$ 全部找到证书，支撑点数恰为 $m+1$，并且总有一个奇数点（在 $S=$ odd 中）。

## 3. 无限区间定理（方向三）【证】

**定理 B.** 设 $k\ge0$，$F:\mathbb Z/2^k\to\mathbb R$ 任意，$G$ 在 $[t_0,\infty)$ 上一致连续（连续模 $\omega$，$\omega(\delta)\to0$），$\Phi(x)=F(x\bmod2^k)+G(\log x)$。若 $\Delta\Phi(x)\ge0$ 对一切 $x\ge X_0$ 成立，则
1. $F$ 在剩余类图上为常数，即 $F(Tx\bmod2^k)=F(x\bmod2^k)$ 对一切 $x$ 成立；
2. $\Delta\Phi(x)=\Delta G(x)\to0$（$x\to\infty$）。

因此不存在无限集 $S$ 与 $\varepsilon>0$ 使 $\Delta\Phi\ge\varepsilon$ 在 $S$ 上成立。

下面记 $\lambda=\log\tfrac32$，$\mu=\log2$，$\alpha=\lambda/\mu=\log_2\tfrac32$。

### 3.1 步骤 (a)：两个单步不等式

**引理 B1.** 令 $\eta(t)=2\,\omega(2^{k+3}e^{-t})$，它单调不增且趋于 0。对 $t\ge t_1:=\max\bigl(t_0+\mu,\ \log(X_0+2^{k+1})+\mu,\ (k+3)\log2\bigr)$，
$$G(t)\le G(t+\lambda)+\eta(t),\qquad G(t)\le G(t-\mu)+\eta(t).$$

*证明.* $t\ge(k+3)\log2$ 保证 $e^t\ge2^{k+3}$。取 $x\in P_{-1}$ 使 $e^t-2^{k+1}<x\le e^t$（$P_{-1}$ 的公差为 $2^{k+1}$，故存在）。
- *$x$ 在假设范围内.* 由 $t\ge\log(X_0+2^{k+1})$ 直接得 $x>e^t-2^{k+1}\ge X_0$。（原稿只写 $t\ge\log X_0+\mu$；它与 $e^t\ge2^{k+3}$ 合起来其实也够：$x>e^t-\tfrac14e^t\ge\tfrac32X_0$。但单独看不够，现改为显式条件。）
- *位置误差.* $u:=2^{k+1}e^{-t}\le\tfrac14$，由 $\log(1-u)\ge-2u$（$0\le u\le\tfrac12$）得 $|\log x-t|\le2^{k+2}e^{-t}$。
- *余项.* $x>\tfrac34e^t$，故 $\tfrac1{3x}<\tfrac4{9}e^{-t}\le2^{k+2}e^{-t}$。

$x$ 处局部增量为零，所以假设给出 $G(\log x)\le G(\log Tx)$。又
$$\log Tx=\log x+\lambda+\log\!\left(1+\tfrac1{3x}\right),\qquad 0<\log\!\left(1+\tfrac1{3x}\right)\le\tfrac1{3x}\le2^{k+2}e^{-t},$$
故 $|\log Tx-(t+\lambda)|\le2^{k+3}e^{-t}$。于是 $G(t)\le G(\log x)+\omega(2^{k+2}e^{-t})\le G(\log Tx)+\omega(2^{k+2}e^{-t})\le G(t+\lambda)+\eta(t)$。对 $P_0$ 取 $x\in P_0$，$e^t-2^{k+1}<x\le e^t$，$\log Tx=\log x-\mu$ 精确成立，同理得第二式。$\square$

### 3.2 步骤 (b)：定量稠密性引理

**引理 B2（定量稠密性）.** 对任意 $L>0$，$0<\delta<\mu$，存在显式的 $A=A(L,\delta)$，使每个 $s\in[-L,L]$ 都满足：存在整数 $0\le a,b\le A$ 使
$$|a\lambda-b\mu-s|\le\delta .$$

*证明.* 令 $\delta'=\delta/\mu$，$L'=L/\mu$，$u=s/\mu\in[-L',L']$。目标等价于 $|a\alpha-b-u|\le\delta'$。

1. *$\alpha$ 的一个好倍数。* 由 Dirichlet 逼近定理，存在 $1\le q\le\lceil1/\delta'\rceil$ 使 $\theta:=\|q\alpha\|<\delta'$（$\|\cdot\|$ 为到最近整数的距离）。$\alpha$ 是无理数（$3^q=2^p$ 无正整数解），所以 $\theta>0$。
2. *步进覆盖.* 记 $q\alpha=p+\sigma\theta$，$\sigma\in\{\pm1\}$，于是 $jq\alpha\equiv\sigma j\theta\pmod1$。取 $J=\lceil1/\theta\rceil$。
   **断言：** 对任意 $v\in\mathbb R$，存在 $0\le j\le J$ 使 $jq\alpha$ 与 $v$ 的圆周距离 $\le\theta/2$。
   *证明.* 设 $\sigma=+1$。取 $v$ 的代表元 $v_0\in[0,1)$。实数 $0,\theta,2\theta,\dots,J\theta$ 单调递增，首项为 0，末项 $J\theta\ge1>v_0$。所以存在 $j<J$ 使 $j\theta\le v_0<(j+1)\theta$，于是 $v_0$ 到 $j\theta$ 或 $(j+1)\theta$ 的实数距离 $\le\theta/2$。这两个下标都 $\le J$，且圆周距离不超过实数距离。$\sigma=-1$ 时对 $-v$ 做同样论证。$\square$
   注意：这里**不**声称约化后的点相邻间距都等于 $\theta$。例如 $\theta=0.3$、$J=4$ 时，点为 $0,0.3,0.6,0.9,0.2$，排序后间距为 $0.2,0.1,0.3,0.3,0.1$，并不相等。论证只需要上面的覆盖断言，它蕴含最大圆周间距 $\le\theta$。
3. *平移以保证 $b\ge0$.* 令 $a_0=\lceil(L'+2)/\alpha\rceil$，对 $v=u-a_0\alpha$ 应用第 2 步，得 $0\le j\le J$ 使 $jq\alpha$ 与 $u-a_0\alpha$ 的圆周距离 $\le\theta/2$。令 $a=a_0+jq$，则 $a\alpha-u$ 与某个整数 $b$ 相距 $\le\theta/2<\delta'$。此时 $b>a\alpha-u-\delta'\ge(L'+2)-L'-1>0$。
4. *界.* $a\le A_a:=a_0+q\lceil1/\theta\rceil$，$b\le a\alpha+L'+1$。取 $A=\max(A_a,\ \lceil A_a\alpha+L'+1\rceil)$。$\square$

**数值注记【算】。** $\alpha=0.584962500721\ldots$ 的连分数为 $[0;1,1,2,2,3,1,5,2,23,2,2,1,1,\dots]$，渐近分母为 $1,1,2,5,12,41,53,306,665,15601,\dots$。由三距离定理可以把 $q\lceil1/\theta\rceil$ 换成更小的 $M=q_n+q_{n-1}$（取 $q_n>2/\delta'$），此时 $\{j\alpha\}_{j\le M}$ 的最大间距 $<2/q_n$。`scripts/thmB_check.py` 对 $n=2,\dots,8$ 核对了这个间距界。证明本身只用到上面的 Dirichlet 版本。

**引理 B3（窗口振幅趋零）.** 对每个 $L>0$，$\displaystyle\lim_{t\to\infty}\ \sup_{|s-t|\le L}|G(t)-G(s)|=0$。

*证明.* 给定 $\varepsilon>0$，取 $\delta$ 使 $\omega(\delta)<\varepsilon/2$，再取引理 B2 的 $A=A(L,\delta)$。设 $t\ge t_1+A\mu$，$|s-t|\le L$，并取 $a,b\le A$ 使 $|a\lambda-b\mu-(s-t)|\le\delta$。先走 $a$ 步 $+\lambda$，再走 $b$ 步 $-\mu$：所有中间高度都 $\ge t-b\mu\ge t-A\mu\ge t_1$，引理 B1 都可用，且每步误差 $\le\eta(t-A\mu)$。于是
$$G(t)\le G(t+a\lambda-b\mu)+2A\,\eta(t-A\mu)\le G(s)+\omega(\delta)+2A\,\eta(t-A\mu).$$
$t$ 充分大时右端误差 $<\varepsilon$。交换 $s,t$ 的角色（$|t-s|\le L$，且 $s\ge t-L$ 也充分大），得到反向不等式。$\square$

由引理 B3（取 $L=\mu$）与 $|\log Tx-\log x|\le\mu$（奇数时 $\log\frac{3x+1}{2x}\le\log2$），得 $\Delta G(x)\to0$。

### 3.3 步骤 (c)：剩余类图与 de Bruijn 图的同构

**定义.**
- 剩余类图 $\Gamma_k$：顶点集为 $\mathbb Z/2^k$，边集为 $\mathbb Z/2^{k+1}$，边 $r$ 的起点是 $r\bmod2^k$，终点是 $T(r)\bmod2^k$。
- de Bruijn 图 $B(2,k)$：顶点集为 $\{0,1\}^k$，边集为 $\{0,1\}^{k+1}$，边 $(w_0,\dots,w_k)$ 从 $(w_0,\dots,w_{k-1})$ 指向 $(w_1,\dots,w_k)$。

**引理 B4（Terras）.** 令 $\pi_n(x)=(x,\ Tx,\ \dots,\ T^{n-1}x)\bmod2$，即奇偶向量。
1. $\pi_n(x)$ 只依赖 $x\bmod2^n$；
2. $\pi_n:\mathbb Z/2^n\to\{0,1\}^n$ 是双射；
3. $T(x)\bmod2^{n-1}$ 只依赖 $x\bmod2^n$。

*证明.* 对 $j\le n$ 归纳证明 $T^j(x+2^nm)=T^j(x)+3^{c_j}2^{n-j}m$，其中 $c_j$ 是 $x$ 前 $j$ 步中的奇数步数。$j=0$ 平凡。设 $j<n$ 时成立，则 $2^{n-j}m$ 是偶数，$T^j(x+2^nm)$ 与 $T^jx$ 同奇偶。偶数步两边同除以 2；奇数步得 $\frac{3(T^jx+3^{c_j}2^{n-j}m)+1}2=T^{j+1}x+3^{c_j+1}2^{n-j-1}m$。由此推出 (1)：$j<n$ 时奇偶性不变。由此也推出 (3)：取 $j=1$ 得 $T(x+2^nm)\equiv T(x)\pmod{2^{n-1}}$。

单射：设 $\pi_n(x)=\pi_n(y)$。对 $j$ 归纳证明 $x\equiv y\pmod{2^j}$。若 $y=x+2^jm$（$j<n$），由同一公式（$n$ 换成 $j$）得 $T^jy=T^jx+3^{c_j}m$。两者奇偶相同，所以 $m$ 为偶数，$x\equiv y\pmod{2^{j+1}}$。两边集合基数都是 $2^n$，故为双射。$\square$

**命题 B5.** $(\pi_k,\pi_{k+1})$ 是图同构 $\Gamma_k\to B(2,k)$。

*证明.* 由引理 B4，$\pi_k$ 与 $\pi_{k+1}$ 分别是顶点集与边集上的双射。由 B4(3)，$\Gamma_k$ 的终点映射良定义。只需验证关联关系：设 $\pi_{k+1}(r)=(v_0,\dots,v_k)$。
- 起点：$\pi_k(r\bmod2^k)=(v_0,\dots,v_{k-1})$，因为前 $k$ 个奇偶只依赖 $r\bmod2^k$。
- 终点：$\pi_k(Tr\bmod2^k)$ 的第 $j$ 个分量是 $T^j(Tr)\bmod2=T^{j+1}r\bmod2=v_{j+1}$，所以等于 $(v_1,\dots,v_k)$。

这正是 $B(2,k)$ 中边 $(v_0,\dots,v_k)$ 的起点和终点。$\square$

【算】`scripts/thmB_check.py` 对 $k=0,\dots,12$ 逐边核对了这个同构，包括终点在提升 $r+2^{k+1}m$ 下不变。

**$B(2,k)$ 的两个性质。**
- 强连通：从 $u$ 到 $w$ 沿字 $uw$ 走 $k$ 条边即可。
- 每条边都在某个圈上：边 $u\to v$ 后接一条 $v\to u$ 的路径。

（$k=0$ 时只有一个顶点和两个自环。）

### 3.4 完成证明

对每条边 $r\in\mathbb Z/2^{k+1}$，剩余类 $r$ 含任意大的 $x$，且 $\Delta\Phi(x)=\Delta F(r)+\Delta G(x)\ge0$，其中 $\Delta F(r)=F(Tr\bmod2^k)-F(r\bmod2^k)$。由 3.2 节 $\Delta G(x)\to0$，得 $\Delta F(r)\ge0$。沿 $\Gamma_k$ 的任一圈，$\Delta F$ 的和伸缩为 0。由命题 B5，每条边都在某个圈上，所以每条边 $\Delta F(r)=0$。$\Gamma_k$ 连通，故 $F$ 为常数，且 $\Delta\Phi=\Delta G\to0$。$\square$

**覆盖范围.** $G(t)=at$（对应 $\log x$）、$\log\log$、$\sqrt t$、$e^{-t}$（对应 $1/x$）、$\sin\log t$ 及其任意有限线性组合都一致连续，所以方向一、方向二中任意有限个这类尺寸特征都被定理 B 覆盖。比特长度 $\lfloor\log_2x\rfloor$ 不连续，需另用 theory.md 定理 3 的 $O(1)$ 版本。

## 4. 定理 B 没有排除的东西【推断】

排除循环其实不需要一致的 $\varepsilon$：只需 $\Delta\Phi\ge0$ 处处成立，且在每个非平凡环上至少一点 $>0$。定理 B 只说 $\Delta\Phi\to0$，没有说 $\Delta\Phi\equiv0$。所以"严格性随 $x$ 衰减"的势（例如 $\Delta\Phi(x)\asymp1/\log x$ 且处处为正）不被定理 B 排除。LP 框架的统一 $\varepsilon$ 要求比排除循环本身更强；要排除衰减型的势，需要在 (a) 中把 $o(1)$ 换成精确不等式，这依赖 $G$ 的解析性质，而不只是一致连续。
