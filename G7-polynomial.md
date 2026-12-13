# 从 $A+B=C$ 研究 G7

后续研究见 [分块消元与三切口定理](G7-resultant.md)，其中给出了只依赖奇偶串的消元判据和一类无界长度的排除结果。

**结论**　这条路线恰好恢复了 G7 的算子。能证明 $A$ 无重根，还能精确计算两项 Padé 辅助多项式的最大消失阶。这两种重数估计都没有推出 G7。第 5 节给出一个保留整数性的多项式版本，第 6 节用一族无界的有理循环检验方法的边界。

## 1. 三项恒等式与消元

取正整数循环的最小周期 $S$，依次记奇数点为 $x_0,\ldots,x_{R-1}$。下标循环取值。写成
$$
 3x_i+1=2^{a_i}x_{i+1},\qquad a_i\ge1,\qquad\sum_i a_i=S,\qquad P=\prod_i x_i .
$$
把等式相乘得到 $\prod_i(3x_i+1)=2^SP$，特别是 $S>R$。保留项目里的 $B$，取
$$
 \boxed{A(t)+B(t)=C(t)},\qquad
 B(t)=\prod_i(1+x_it),\quad C(t)=P(t-1)^S,\quad A(t)=C(t)-B(t).
$$
定义保证三项恒等式成立。循环给出的额外信息是 $A(3)=0$。因为 $B(1)>0$，三者两两互素。

借鉴 [Snyder 的短证](https://ems.press/journals/em/articles/609)中求导消元的做法，直接计算
$$
 A'B-AB'=C'B-CB'=P(t-1)^{S-1}\underbrace{[SB-(t-1)B']}_{J_1}.
$$
等价地，令 $L=S-(t-1)\partial_t$，则 $LC=0$，对所有 $p\ge1$ 有
$$
 L^pA=-J_p,\qquad J_p=L^pB,\qquad
 \boxed{2A'(3)=J_1(3)}.
$$
由此，G7 的一阶估计就是控制相对斜率 $2A'(3)/B(3)$。普通高阶导数与 $J_p$ 不可直接等同，例如
$J_2(3)=2(2S-1)A'(3)-4A''(3)$。

## 2. 所有阶都保留线性主项的幂

作局部坐标变换 $z=(3-t)/(t-1)$，即 $t=1+2/(1+z)$。记
$$
 H(z)=\frac{B(t)}{C(t)}
 =(1+z)^{S-R}\prod_i(1+\beta_i z),\qquad
 \beta_i=\frac{1+x_i}{1+3x_i}\in(1/3,1).
$$
这里用到 $B(3)=C(3)$。因为 $(L f)/C=(1+z)\partial_z(f/C)$，
$$
 \rho_p=\frac{J_p(3)}{B(3)}
 =\left.[(1+z)\partial_z]^p H(z)\right|_{z=0}.
$$
写 $H(y-1)=\sum_k w_k y^k$。由因式分解，$w_k\ge0$，$\sum w_k=1$，$\rho_p=\sum w_k k^p$。特别地
$$
 \rho_1=H'(0)=S-\frac23R+\frac23\sum_i\frac1{1+3x_i}.
$$
故由凸性和 $S>R\log_2 3$，对每个整数 $p\ge1$，
$$
 \boxed{\rho_p\ge\rho_1^p>
 [(\log_2 3-2/3)R]^p.}
$$
这把原下界中的系数从约 $0.5850$ 提到约 $0.9183$。同时
$\rho_2-\rho_1^2=\sum_i\beta_i(1-\beta_i)\le R/4$。
减去主项可以降阶，但 G7 要估计的是原始矩。

还有一个定量推论。令 $\Lambda=S\log2-R\log3=\sum_i\log(1+1/(3x_i))$。由
$u/(1+u)\le\log(1+u)$ 得
$$
 0<\rho_1-(\log_2 3-2/3)R
 \le(1/\log2+2/3)\Lambda.
$$
因此把对数误差压小只会让一阶比值接近这个线性主项。

**对整数最小循环的统一估计。** 记 $\alpha=\log_2 3-2/3$。对每个固定 $p\ge1$，
$$
 0<\rho_p-(\alpha R)^p=O_p(R^{p-1}\log(2R)).
$$
事实上，将互异正整数 $x_i$ 从小到大排，第 $j$ 个至少是 $j$。故
$\Lambda\le\sum_i1/(3x_i)\le(1+\log R)/3$，且由乘积式 $S\le2R$。
对 $p\ge2$，在 $[0,S]$ 对 $y^p$ 于 $\rho_1$ 作一阶展开，以 $w_k$ 加权相加，一次项消失。用方差界得到
$$
 0\le \rho_p-\rho_1^p\le \frac{p(p-1)}8 S^{p-2}R .
$$
再用 $\rho_1^p-(\alpha R)^p\le p S^{p-1}(\rho_1-\alpha R)$ 即得。$p=1$ 直接用上式中的对数误差界。这个估计不假设存在无穷多个循环。

## 3. 重根究竟有多少

**命题**　只要 $x_i\ge1$ 互异且 $S>R$，$A$ 的 $S$ 个复根全部为单根。此处不需要循环条件。

令 $u=t-1,\ c_i=1+1/x_i\in(1,2]$，写 $b(u)=B(1+u)=P\prod_i(u+c_i)$，
$j(u)=Sb(u)-ub'(u)$。把 $b$ 的根排成 $r_1<\cdots<r_R<-1$。
$j(r_i)=-r_i b'(r_i)$ 符号交替。又 $j$ 的首项为 $(S-R)Pu^R$，在负无穷处与 $j(r_1)$ 异号。
因此 $j$ 恰有 $R$ 个单根，分别在 $(-\infty,r_1)$ 和各相邻根的间隙里。

若 $A(1+u)$ 有重根，则 $u\ne0$，消元式迫使 $j(u)=0$，故 $u=-v,\ v>1$。可是
$$
 |b(-v)|=P\prod_i |c_i-v|<Pv^R<Pv^S=|C(1-v)|,
$$
矛盾。最小周期的整数循环满足互异性。于是 Wronskian 的 $S+R-1$ 次已经完全分配给 $t=1$ 的 $S-1$ 重零点和 $J_1$ 的 $R$ 个单根。没有来自 $A$ 的额外重根。

## 4. 允许低次多项式作乘子，能多消掉几项吗

**精确消失阶定理。** 若 $m\ge0,\ 0\le n<S$，则
$$
 \max_{\deg U\le m,\ \deg V\le n,\ (U,V)\ne(0,0)}
 \operatorname{ord}_{z=0}(U H-V)=m+n+1 .
$$
特别地，当 $0\le d<S$ 时，在原坐标中
$$
 \boxed{\max_{\deg F,\deg G\le d,\ (F,G)\ne(0,0)}
 \operatorname{ord}_{t=3}(F A+G B)=2d+1.}
$$
所以在这个范围内，循环条件连一个超出线性代数预期的零点重数也没有提供。

**证明。** $m+n+2$ 个未知系数能消掉最初 $m+n+1$ 项。反过来，记 $h_j=[z^j]H$，越界取零。若还能多消一项，从 $n+1$ 到 $n+m+1$ 次的系数方程给出
$$
 (h_{n+1+i-j})_{0\le i,j\le m}\,(U_0,\dots,U_m)^T=0 .
$$
说明该方阵行列式严格为正即可。写 $H=\prod_{k=1}^S(1+b_k z)$，每个 $b_k>0$。取大小 $m+n+2$ 的下移矩阵 $N$，行列从 0 编号，
$(h_{i-j})=\prod_k(I+b_kN)$。每个下双对角矩阵的所有子式都非负，因为非零排列只能保持次序。由 Cauchy–Binet 公式，目标子式是非负项之和。从列集 $0,\ldots,m$ 出发，在任选的 $n+1$ 层让全体指标同时增加 1，其余层原地不动，就到达行集 $n+1,\ldots,n+m+1$。这项贡献为所选各层的 $b_k^{m+1}$ 之积，严格为正。于是 $U=0$，再得 $V=0$，矛盾。这个证明只用双对角分解，相关背景可参见 [实根与全非负 Toeplitz 矩阵](https://math.mit.edu/~rstan/pubs/pubfiles/116.pdf)。

最后 $(FA+GB)/C=F+(G-F)H$。代入 $t=(z+3)/(z+1)$ 再乘 $(1+z)^d$，次数至多 $d$ 的乘子空间被可逆地映到自身，消失阶保持不变。取 $m=n=d$ 即得第二式。限制 $d<S$ 必要，$d=S$ 时已有 $BA-AB=0$。

此定理只处理两项多项式线性组合。它没有排除多点插值、非线性组合或带整数高度限制的办法。

## 5. 从原始多项式读出整数性

现在允许奇分母的正有理循环。将各奇数点约成 $x_i=n_i/q$，其中 $q,n_i$ 均为正奇数。分母相同是因为
$3n_i+q=2^{a_i}n_{i+1}$，且 $q\mid D=2^S-3^R$，所以 $\gcd(q,6)=1$，每次迭代都保持既约分母。记 $N=\prod_i n_i$，定义
$$
 \Phi(z)=\prod_i\left(\frac{3n_i+q}{2}+\frac{n_i+q}{2}z\right).
$$
每个因子两系数的差是 $n_i$，公因子还必须整除 $q$，故由 Gauss 引理 $\Phi$ 是本原整系数多项式。直接代入得
$$
 H(z)=(1+z)^{S-R}\frac{\Phi(z)}{\Phi(0)},\qquad
 \Phi(0)=2^{S-R}N,\quad \Phi(-1)=N,\quad
 \boxed{\Phi(-3)=(-q)^R}.
$$
因而可只由 $H/(1+z)^{S-R}$ 清分母、去内容、取常数项为正来恢复 $\Phi$。在原坐标中，$z=-3$ 对应 $t=0$。归一化为本原多项式这一步至关重要。

**两个不同的模素数现象。**

* 令 $r=\#\{i:a_i\ge2\}$。若 $a_i=1$，该因子模 2 为 1，若 $a_i\ge2$，该因子模 2 为 $z$。故 $\Phi(z)\equiv z^r\bmod 2$。又 $N$ 为奇数，所以 $2^{S-R}H(z)\equiv z^r(1+z)^{S-R}\bmod2$，此处可对奇分母有理数取模。第 4 节中取 $n+1=r$，把矩阵乘 $2^{S-R}$ 后模 2 为单位下三角型。因此对一切 $m\ge0$ 有精确赋值
$$
 v_2\!\left(\det(h_{r+i-j})_{0\le i,j\le m}\right)=-(m+1)(S-R).
$$
这也是整数循环与奇分母有理循环共有的约束。

* 对任意奇素数 $\ell$，有
$$
 \ell\mid q\quad\Longleftrightarrow\quad
 \Phi(z)\equiv c(z+3)^R\pmod\ell\quad(c\ne0).
$$
正向逐因子取模，反向代入 $-3$。甚至对每个 $e\ge1$，
$\ell^e\mid q$ 当且仅当平移后的每个系数满足
$\ell^{e(R-j)}\mid [v^j]\Phi(v-3)$（$0\le j<R$）。正向用
$\Phi(v-3)=\prod_i(-q+(n_i+q)v/2)$，反向只取常数项。

所以一条足以证明 G7 的路线是：对每个充分大的本原正循环奇偶串，证明存在某个奇素数使 $\Phi$ 模该素数在 $-3$ 处有 $R$ 重根。**这一步尚未证明。** 对应原来的整除式，若 $x_0=c/D$，那么 $q=D/\gcd(D,c)$。找出这样的素数与证明 $D\nmid c$ 等价。仅仅把重根移到有限域并没有降低难度。若素数可能不超过 $R$，必须用平移系数或 Hasse 导数判重。

## 6. 为什么需要能区分分母的条件

有理循环与奇偶串的对应可参考 [Lagarias, The set of rational cycles for the 3x+1 problem](https://matwbn.icm.edu.pl/ksiazki/aa/aa56/aa5614.pdf)。这里直接构造一族例子。

令 $R\ge7$ 为素数，$S=\lceil R\log_2 3\rceil$，则 $R<S<2R$，$\gcd(R,S)=1$。取
$s_i=\lfloor iS/R\rfloor,\ a_i=s_{i+1}-s_i$ 并周期延拓。解循环线性方程得
$$
 x_j=\frac{c_j}{D},\qquad
 c_j=\sum_{i=0}^{R-1} 3^{R-1-i}2^{s_{j+i}-s_j},\qquad D=2^S-3^R .
$$
直接移项可验 $3c_j+D=2^{a_j}c_{j+1}$，且 $c_j$ 为奇数。这些 $a_i$ 的和为 $S$，互素性排除了重复周期。因此点互异。又 $D<3^R$，
$2^{s_{j+i}-s_j}\ge 2^{iS/R-1}\ge3^i/2$，从而 $x_j>R/6>1$。

取 $jS\equiv-1\bmod R$。此时 $1\le i<R$ 的指数均比 $j=0$ 时多 1，所以 $c_j=2c_0-3^{R-1}$。所有 $c_i$ 与 $D$ 的最大公因子相同，该公因子又整除 $3^{R-1}$，只能为 1。因 $D\equiv5\bmod8$，故 $q=D>1$。这与项目中机械词的互素结论一致。

这族循环满足前四节的全部结构条件，$R$ 可任意大，且 $\rho_1/R\to\log_2 3-2/3$。因此若不加入能排除这些有理循环的条件，单凭这些结构不可能证明 G7 所需的统一幂次节省。它们不是整数版 G7 的反例。

## 7. 验证范围

* Lean 文件 [G7Wronskian.lean](CollatzLean/G7Wronskian.lean) 证明三项恒等式、轨道乘积、$A(3)=0$、Wronskian、$2A'(3)=J_1(3)>0$、高阶消元及 $\rho_p\ge \rho_1^p\ge[(\log_2 3-2/3)R]^p$。原有 [G7.lean](CollatzLean/G7.lean) 给出 G7 与 G3 等价。
* 第 2 节的严格不等式、方差、误差与统一估计，第 3 至 6 节为纸笔推导。数值复核见 [g7_check.py](g7_check.py)，只用 Python 标准库做精确运算。
* 在本目录运行 `lake build CollatzLean.G7Wronskian` 和 `python g7_check.py`。已复核 $S\le12$ 的 608 个正有理循环间距串旋转类（包含重复串），另验第 6 节的 8 个素数参数。每例检验第 4 节所有位移、矩阵大小 1 到 4 的行列式及第 5 节的模 2 结论。
