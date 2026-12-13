# 商环里的稀疏表示与切口组合

后续见[归一化证书与双向窗口](G7-normalized.md)，其中用首尾共 19 位处理第 3.1 节的例子及具有相同窗口的整类串。

接续[互质步数笔记](G7-coprime.md)。假设 $3\le R<S<2R$，$\gcd(S,R)=1$，$D=2^S-3^R>0$。记 $b=S-R$，$G=\gcd(D,c)$，$q=D/G$。按[三切口定理](G7-three-cuts.md)，$H<D\iff G<D$。下文的圆周切口是选择指数代表的位置，与定义 $H$ 的三个行列式切口分开使用。

**结果。** 两条幂关系确实能绕过负实根的限制。第 1 节构造了单项表示，可以在负实根数和 $G$ 都无界的族中做到系数对数高度为 $o(S)$。第 2 节允许项数增长，证明上篇第 5 节整个构造在充分长时满足 $H<D$。第 3 节将一类商环计算化为两个旋转分子的差，并给出需要合并两份证书的例子。一般互质串仍未解决。

沿用上篇的高度多项式。记 $\mathcal E=\mathbb N_0\setminus\Gamma$ 为缺口集，
$$
 F(X)=1+(X-1)\sum_{i\in\mathcal E}X^i,\qquad d=\deg F.
$$
由[代数桥梁](CollatzLean/AlgebraBridge.lean)及上篇第 2 节，
$$
 \mathcal A=\mathbb Z[X]/(X^R-2,X^S-3)\simeq\mathbb Z/D,\quad
 X\mapsto\theta,\quad G=\gcd(D,F(\theta)).
$$
商环内 2、3、$\theta$ 均可逆。一个整数 $Z$ 的像落在理想 $(F)$ 中，当且仅当 $G\mid Z$。这解释了直接把 $F$ 换成最小正整数代表的困难，理想的最小正整数原像就是 $G$ 本身。下面的构造只从指数和系数给出证书，不需要先知道 $G$。

## 1. 直接降到常数，且保证为正

若 $uR-vS=1$ 且 $u,v\ge0$，则 $3^vX=2^u$ 在 $\mathcal A$ 中成立。事实上
$$
 3^vX-2^u=X(3^v-X^{vS})+(X^{uR}-2^u).
$$
两项分别属于 $(X^S-3)$ 和 $(X^R-2)$。此时取 $A=2^u,B=3^v$。若 $vS-uR=1$，取 $A=3^v,B=2^u$。两种情形均有 $BX=A$。

令
$$
 Z=B^d+(A-B)\sum_{i\in\mathcal E}A^i B^{d-1-i}.
$$
空缺口集按 $d=0,Z=1$ 处理。其他情形有
$$
 \boxed{Z=B^dF(X)\text{ 在 }\mathcal A\text{ 中成立},\quad
 \gcd(Z,D)=G,\quad
 0<\min(A,B)^d\le Z\le\max(A,B)^d.}
$$
大小界来自把缺口集分别换成空集和 $\{0,\dots,d-1\}$，完整和望远镜消去后为 $A^d$。所以只要 $\max(A,B)^d<D$ 即得 $H<D$。直接计算 $Z<D$ 也足够。实际只需要比较两组最小非负解，其他同号解的 $u,v$ 同时增加。

这个等式允许 $Z$ 在任何负实数处均不为零。之前的实根下界只约束 $\mathbb R[X]$ 中 $F$ 的精确倍式。这里的整数代表通过两条幂关系产生，无须保留原来的根。一般串的困难转移到了 $d\log\max(A,B)$ 的大小上。

### 1.1 负实根数与 G 同时无界的单项例子

沿用上篇第 5 节的构造。给定 $k$ 个交替区间以及 $M=2^j-3$（$j\ge3$），设 $p=\operatorname{ord}_M(2)$。得到一个有限缺口集，$F$ 至少有 $k$ 个不同负实根，$M\mid F(2)$。一旦 $R>b>\max\mathcal E$ 且 $(S,R)\equiv(j,1)\bmod p$，它就给出实际奇偶串，且 $M\mid G$。

还可以让 $u,v$ 相对于 $S$ 足够小。记 $\lambda=\log_2 3$。由上篇第 5.3 节的相邻收敛分数构造，将目标剩余类改成 $(1,0)\bmod p$，取互质 $(u,v)$，使
$$
 (u,v)\equiv(1,0)\pmod p,\qquad e=u-\lambda v>0,\qquad e\to0.
$$
原证明仍适用，因为目标向量的两坐标与 $p$ 没有共同素因子。取 $1\le R_0\le v$ 满足 $uR_0\equiv1\bmod v$，令 $S_0=(uR_0-1)/v$。置
$$
 R=R_0+nv,\qquad S=S_0+nu.
$$
恒有 $uR-vS=1$，从而 $\gcd(S,R)=1$ 且 $R\equiv1\bmod p$。因 $u\equiv1\bmod p$，可以选 $|n-1/(2e)|\le p$ 使 $S\equiv j\bmod p$。固定 $k,j$ 后令 $v$ 足够大，有
$$
 S-\lambda R=ne+(eR_0-1)/v\longrightarrow 1/2,\qquad
 \frac{ud}{S}\le\frac{d}{n}\longrightarrow0.
$$
故可取 $S=\lceil\lambda R\rceil$，$R>b>\max\mathcal E$。逐次令 $k,j$ 增大，每次都取到 $ud/S<1/k$ 且 $1/3<S-\lambda R<2/3$。由于 $2^u>3^v$，得到
$$
 M\mid G,\quad 0<Z\le 2^{ud}=2^{o(S)},\quad
 \log_2 q\ge S-o(S).
$$
这给出一族非零单项证书，其展开前的 $F$ 在普通多项式环中没有统一项数的非零倍式。单项指的是商环中的常数代表，计算这个系数仍需读取缺口集。

小例子取 $k=1,j=3$，$d=137$，$(u,v)=(2593,1636)$，$(S,R)=(532619,336045)$。算得 $Z$ 有 355241 个二进制位，$D$ 有 532617 位，$G=5$。

## 2. 允许项数增长的圆周空隙判据

设 $P(X)=\sum_{e\in E}a_eX^e$，$E$ 是非空支撑，系数为非零整数，$P$ 在 $\mathcal A$ 中属于 $(F)$。记 $m=|E|$，$K=\sum |a_e|$，$L=\max E-\min E$。把 $eR^{-1}\bmod S$ 标在圆周上，最大间隔为 $B$，单点时间隔为 $S$。从最大间隔之后切开，取切口指数 $e_*$，令
$$
 u_e=(e-e_*)R^{-1}\bmod S,\quad v_e=(e-e_*-Ru_e)/S,\quad v_0=\min_e v_e.
$$
这里选 $0\le u_e<S$，于是 $0\le u_e\le S-B$，$B\ge S/m$。在商环中用两条幂关系得
$$
 Z=\sum_e a_e 2^{u_e}3^{v_e-v_0}
 \equiv \theta^{-e_*-S v_0}P(\theta)\pmod D,\qquad G\mid Z.
$$
非零性有两种直接保证。

* $L<S$ 且各系数为奇数。此时所有 $u_e$ 互异，恰有一项为奇数。
* $L<R$ 且各系数均不被 3 整除。此时 $u_e$ 严格增大时 $v_e$ 严格减小，故恰有一项模 3 非零。

若 $f$ 取得最小 $v_f=v_0$，则
$$
 \log_2(2^{u_e}3^{v_e-v_0})
 =(1-\lambda R/S)u_e+(\lambda R/S)u_f+\lambda(e-f)/S
 \le S-B+\lambda L/S.
$$
这里 $0<\lambda R/S<1$。令 $\Delta=S-\log_2 D$，只要 $Z\ne0$ 就有
$$
 \boxed{\log_2 q\ge B-\lambda L/S-\log_2 K-\Delta.}
$$
右端为正即可推出 $H<D$。对有限参数可以用严格的整数比较 $(K2^{S-B})^S3^L<D^S$。即使绝对值上界失败，也可直接检查 $0<|Z|<D$。

对渐近族，固定底数 2、3 的 [Baker–Wüstholz 对数线性型下界，定理 5.2.3](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2) 给出 $S\ln2-R\ln3\gg S^{-C}$，于是 $\Delta=O(\log S)$。所以当 $L=O(S)$、$K$ 至多按 $S$ 的某个固定幂增长，且 $m=o(S/\log S)$ 时，上述任一非零条件足以保证充分长时 $H<D$。这里允许项数增长，代价是限制了原始指数的跨度 $L$。

### 2.1 上篇负实根构造的全部参数

上篇第 5 节最终采用的缺口是 1、$k$ 段步长 2 的等差数列以及最后一段步长 $p$ 的等差数列。最后一段有 $a$ 项，允许为空。这里仅要求 $b$ 大于所有缺口且 $S=\lceil\lambda R\rceil$，无需选择特殊的 Bézout 系数。取
$$
 P=\begin{cases}
 (1+X)F,&a\le3,\\
 (1-X^p)(1+X)F,&a\ge4.
 \end{cases}
$$
因为 $(1+X)F=1+X+(X^2-1)\sum_{i\in\mathcal E}X^i$，步长 2 的每段只留下两个端点。若 $a\ge4$，再乘 $1-X^p$ 使最后一段也只剩端点。因此 $K\le4k+8$。而 $(1+X)F$ 的系数是 $\mathbf1_\Gamma(n)-\mathbf1_\Gamma(n-2)$，故 $P$ 的非零系数绝对值至多 2。

$P$ 有常数项 1。若 $a\le3$，$\deg P\le b+1$。若 $a\ge4$，有 $3p<b$，从而 $\deg P\le b+1+p<4b/3+1$。由 $b/R\to\lambda-1<3/4$ 知充分长时 $L<R$，满足模 3 非零条件。又 $k=O(\log S)$，故
$$
 \log_2 q\ \ge\ \frac{S}{4k+8}-O(\log S)\ \gg\ \frac{S}{\log S}.
$$
这覆盖了上次用来否定固定项数精确倍式的构造，包括末段修正项数增长的情形。对上篇两例，直接以 $3K2^{S-B}$ 作为上界得到以下有限结论，不用渐近估计。

| $S$ | $R$ | $G$ | 项数 | $B$ | 保证的 $\log_2 q$ 下界 |
|---:|---:|---:|---:|---:|---:|
| 25121 | 15849 | 29 | 16 | 5360 | 5353 |
| 23586 | 14881 | 61 | 16 | 5148 | 5139 |

### 2.2 同一对 S、R 下，允许任意多的缺口

还可以直接指定一段空隙。任取 $\mathcal E\subseteq\{1,\ldots,b-1\}$，则 $\Gamma=\mathbb N_0\setminus\mathcal E$ 自动对加 $R,b$ 封闭，故上篇的双射给出不同旋转类。取 $P=F$，$L\le b$，$K\le b+1$，非零系数都是奇数。

选择正整数 $B_0<S$，满足 $B_0>\Delta+\log_2(b+1)+\lambda b/S$。对 $1\le i<B_0$，令 $n=(-iR)\bmod S$。禁止 $n,n-1$ 出现在缺口集中，每一步至多禁止两个位置。于是 $X^n$ 在 $F$ 中系数为 0，常数项前的空隙至少为 $B_0$。故至少
$$
 2^{b-1-2(B_0-1)}
$$
个旋转类满足 $H<D$。可取 $B_0=O(\log S)$，得到 $2^{b-O(\log S)}$ 的下界。它只计及这部分旋转类，并不能推出所有串都存在大空隙。

## 3. 每个几何和切口恰好对应两个旋转分子

令 $[t]=1+X+\cdots+X^{t-1}$。考虑 $P=[t]F$ 在任意切口的整数表示。令 $r_i$ 为位置 $i$ 前的奇数步数，按 $r_{i+S}=r_i+R$ 延拓到所有整数。置 $h_i=Ri-Sr_i$，$c_i$ 为从 $i$ 开始的整圈分子，$Y_i=D+4c_i$。不要求起点为最低点。

给定 $t\ge1$ 与切口 $j$，取
$$
 i\equiv j-tR^{-1}\pmod S,\qquad
 \delta=(t+h_i-h_j)/S\in\mathbb Z.
$$
定义 $\operatorname{strip}(z)$ 为 $|z|$ 除掉全部 2、3 因子，约定 $\operatorname{strip}(0)=0$。第 2 节在相应切口得到的整数去掉 2、3 因子后恰为
$$
 \boxed{Z_{t,j}=\operatorname{strip}
 \left(3^{\max(\delta,0)}Y_i-3^{\max(-\delta,0)}Y_j\right).}
$$
显然 $G\mid Z_{t,j}$。更具体地，商环里 $c_i=\theta^{-h_i}c_0$，故括号中整数的像为
$4\cdot3^{\max(-\delta,0)}\theta^{-h_j}(\theta^t-1)c_0$。这是二项式乘子。合并两张证书后，乘在 $c_0$ 上的至多是四项式，约去 2、3 只改变单位幂。这个项数是乘子的项数，不能据此声称已经把一般 $F$ 的展开压成四项。

**推导精确的整数公式。** 定义 Laurent 多项式上的线性映射
$$
 \mathcal L_j(X^e)=2^{u-j}3^v,\qquad
 e=Ru+Sv,\quad j\le u<j+S.
$$
这是第 2 节的切口表示，暂时允许 3 的负指数。它满足 $\mathcal L_j(X^SQ)=3\mathcal L_j(Q)$。若 $t=Ra+Sl$，则 $\mathcal L_j(X^tQ)=3^l\mathcal L_{j-a}(Q)$。令 $W_0=\sum_{i=0}^{S-1}X^{h_i}=X^{h_{\min}}[S]F$。对 $p_k=2^k3^{-(r_{j+k}-r_j)}$ 有
$$
 p_{k+1}-p_k=p_k-\tfrac43w_{j+k}p_k,\qquad
 \mathcal L_j(W_0)=3^{-r_j}\sum_{k=0}^{S-1}p_k
 =3^{-r_j-R}(D+4c_j).
$$
最后一步用 $p_S-1=D/3^R$ 以及奇数步权重和等于 $3c_j/3^R$。将 $\mathcal L_j$ 作用到
$$
 (X^S-1)X^{h_{\min}}[t]F=(X^t-1)W_0
$$
便得 $2\mathcal L_j(X^{h_{\min}}[t]F)=3^{-r_j-R}(3^\delta Y_i-Y_j)$，这里可取 $i=j-a$。平移 $h_{\min}$ 仅重排切口及改变 3 的幂。清分母、剥去 2 和 3 后得到所述公式。

### 3.1 一个单切口全部失效、两份相减成功的例子

[检验程序](g7_sparse_cuts.py) 给出完整的 485 位奇偶串，按最高位在前读入。$(S,R)=(485,306)$，$b=179$。对 $1\le t\le b$ 和所有 $0\le j<S$，共 86815 个 $Z_{t,j}$ 全部大于 $D$。其中最小的两个是
$$
 A=Z_{17,68}=\frac{3^4Y_{41}-Y_{68}}{2^2 3^{10}},\qquad
 B=Z_{86,54}=\frac{3^2Y_3-Y_{54}}{2^7 3^7}.
$$
用整数除法得到
$$
 \lfloor1000A/D\rfloor=1808,\qquad
 \lfloor1000B/D\rfloor=2306,\qquad
 \lfloor1000(B-A)/D\rfloor=498.
$$
因而 $0<B-A<D$ 且 $G\mid B-A$，故 $H<D$。这只证明指定范围的一张证书不够，未排除其他乘子或更大的 $t$。

一般地，只要有两个不同的证书落在同一个区间 $[nD,(n+1)D)$，其差便有效。重复的数值必须去重。现在尚无证明保证对所有串都能找到这样的两个数，或单独找到 $0<Z_{t,j}<D$。如允许任意多次相减，问题会退化为控制这些整数的最大公因数。

## 4. 复核

对 $S\le18$、$R\ge3$、$S<2R$、$D>0$、$\gcd(S,R)=1$ 的全部 5853 个旋转类，使用原三张行列式计算 $H$ 交叉检验。以下各行有重叠。

| 方法 | 通过的旋转类数 |
|---|---:|
| 第 1 节的 $\max(A,B)^d<D$ | 266 |
| 第 1 节的实际 $Z<D$ | 267 |
| 在 $1\le t\le b$ 中选 $[t]F$，用最大空隙、系数上界与第 2 节非零条件 | 1843 |
| 同一组 $t$，直接比较最大空隙切口的 $0<\lvert Z\rvert<D$ | 5851 |
| 同一组 $t$，允许全部切口并剥去 2、3 因子 | 5853 |

* [g7_sparse.py](g7_sparse.py) 检验前四行、单项例子及两组负实根构造。最大间隔并列时选后端指数最大的一个。直接比较尚未去掉 2、3 因子。
* [g7_sparse_cuts.py](g7_sparse_cuts.py) 检验最后一行和长度 485 的例子。对 $S\le13$ 的全部切口还从原多项式独立展开，与第 3 节公式逐项比对。运行两个脚本均使用 Python 的任意精度整数。
* [G7Sparse.lean](CollatzLean/G7Sparse.lean) 验证了两种直线关系、缺口和的齐次化与上下界、排除零值的判据、折叠等式、权重求和及两份证书相减的推论。执行 `lake build CollatzLean.G7Sparse` 已通过，所检定理仅依赖标准公理。族的构造、渐近界、切口与旋转的完整对应仍是纸笔证明。
