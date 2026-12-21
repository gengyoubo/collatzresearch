# G9.A–C　大素数、折叠同余与非互质桥梁

接续 [G9](G9.md)，沿用其记号。复核脚本为 [g9abc_check.py](g9abc_check.py)。先给出三部分共用的一个新等价形式。

G9.A 的三步（构造公共根、非零性、上界）已单独立为[命题 G11](G11.md)，那里把命题 A.1 加强为 $G\mid\operatorname{Res}$（不只 $\operatorname{rad}(G)$，从而不再需要 abc），把命题 A.2 的项数界换成 Mahler 测度界，并说明靠估计判定的证书必然失败（$G<D$ 时 $G\le D/5$，估计的损耗必须小于 $\ln5$），上界一步只能靠精确求值。

## 0. 滤子子集和（$\gcd(S,R)=1$，新）

记 $\langle R,b\rangle$ 的缺口集为 $\mathrm{Gap}$，共 $(R-1)(b-1)/2$ 个。在其上取偏序 $j\preceq j'\iff j'-j\in\langle R,b\rangle$。

**引理 0.1。** 归一化半模恰好是 $\Gamma=\langle R,b\rangle\sqcup U$，其中 $U$ 是 $(\mathrm{Gap},\preceq)$ 的上集。

证明：$0\in\Gamma$ 且 $\Gamma+R,\Gamma+b\subseteq\Gamma$，等价于 $\Gamma\supseteq\langle R,b\rangle$ 且 $\Gamma+\langle R,b\rangle\subseteq\Gamma$，即 $\Gamma\cap\mathrm{Gap}$ 是上集。

坐标化：每个缺口唯一写成 $j=xR-yb$，$0\le x<b$，$1\le y<R$。此时 $\preceq$ 就是 $x$ 增、$y$ 减的乘积序。所以 $U$ 是 $b\times R$ 矩形对角线下方一个单调阶梯所围的区域，与旋转类的 Dyck 路一一对应。

**定理 0.2。** 设 $\theta$ 是 $\mathbb Z/D$ 中满足 $\theta^R=2$、$\theta^S=3$ 的元素。则
$$
F(\theta)=(\theta-1)\Big(2(2^b-1)-\sum_{j\in U}\theta^j\Big),
\qquad
\boxed{G=\gcd\Big(D,\ (2^{b+1}-2)3^{R-1}-\sum_{(x,y)\in U}2^{x+y}3^{R-1-y}\Big).}
$$

证明：$F=(1-X)\sum_{n\in\Gamma}X^n=F_0+(1-X)\sum_UX^j$，其中半群多项式满足 $F_0(1-X^R)(1-X^b)=(1-X)(1-X^{Rb})$。代入 $\theta^R=2$、$\theta^b=3/2$、$\theta^{Rb}=2^b$，得 $F_0(\theta)=2(\theta-1)(2^b-1)$。再用 $\theta^{xR-yb}=2^{x+y}3^{-y}$，并乘以单位 $3^{R-1}$。

所以
$$
\boxed{D\mid c(w)\iff\sum_{(x,y)\in U}2^{x+y}3^{R-1-y}\equiv(2^{b+1}-2)\,3^{R-1}\pmod D.}
$$
整数循环等价于：阶梯区域上格点权的子集和等于一个固定值。$U=\varnothing$ 时 $G=\gcd(D,2^b-1)$，与 G7-coprime 第 3.3 节一致。增删一个角格只改变一个权，而每个权都是模 $D$ 的单位。

核对：$S\le18$ 的全部 5851 个旋转类，$\theta$ 形式与整数形式给出的 $G$ 都与直接计算一致。

## G9.A　大素数：非零性与范数上界

**命题 A.1（非零性）。** 对每个归一化半模，
$$
N_w:=\operatorname{Res}(F,\ 2X^b-3)\ne0,\qquad \operatorname{rad}(G)\mid N_w .
$$
证明：$2X^b-3$ 在 3 处满足 Eisenstein 判别法，是不可约多项式。若它整除 $F$，则 $F(0)\in3\mathbb Z$，与 $F(0)=1$ 矛盾，故结式非零。若 $p\mid G$，则 $\theta_p$ 是 $F$ 与 $2X^b-3$ 模 $p$ 的公共根（$\theta^b=3/2$），所以 $p\mid N_w$。

**命题 A.2（范数上界）。** 设 $d=\deg F$，$T$ 为 $F$ 的非零项数。则
$$
\ln|N_w|\le d\ln3+b\ln T .
$$
证明：$|N_w|=2^d\prod_i|F(\beta_i)|$，其中 $\beta_i^b=3/2$，于是 $|F(\beta_i)|\le T(3/2)^{d/b}$。

注：$\gcd(S,R)=1$ 时这两条都可以加强，见[命题 G11](G11.md) 的命题 1（$G\mid\operatorname{Res}$）与命题 2（$\ln|\operatorname{Res}|\le d\ln5+b\ln M(F)$，$M$ 为 Mahler 测度）。

**推论 A.3（大素数证书）。** 若 $D$ 有大素数 $P$，即 $\ln P>0.504S$，且 $d\ln3+b\ln T<\ln P$，则 $P\nmid G$，所以 $G<D$。若是整数循环，则 $\operatorname{rad}D\le3^dT^b$。在论文定理 A 下 $\operatorname{rad}D=D^{1-o(1)}$，于是 $d\ln3+b\ln T\ge(1-o(1))S\ln2$。

**评估。**

* 三个可用的模多项式 $X^R-2$、$X^S-3$、$2X^b-3$ 中，后者次数 $b\approx0.37S$ 最低，所以给出最好的范数。即便如此，单是 $b\ln3\approx0.405S$ 已占到门槛 $0.504S$ 的约 80%，只有 $T$ 很小且 $d<0.09S$ 时证书才有效。在 $S\le18$ 的 5851 个类中，只有 32 个满足 $d\ln3+b\ln T<S\ln2$。
* 大素数并不罕见。取 $R=\lfloor S/\log_23\rfloor$、$12\le S\le110$，99 组参数中 26 组的 $D$ 有大素数，与 Dickman 型预测的约 0.32 接近。
* 要在一般情形下用上大素数，需要一个次数远低于 $b$、或高度远低于 $3^d$ 的模型。由定理 0.2，$F(\theta_P)$ 是互不相同的 $\theta_P$ 幂的子集和。结式只用到“非零”，没有用到子集结构。下一步可以对阶梯区域分块做商，降低次数。

## G9.B　折叠计数同余是否相容

**命题 B.1（化归）。** 对互不相同的 $p_1,\dots,p_m\mid D$，联立的折叠同余等价于单个同余
$$
\sum_{(x,y)\in U}2^{x+y}3^{R-1-y}\equiv(2^{b+1}-2)3^{R-1}\pmod{p_1\cdots p_m}.
$$
这是中国剩余定理。各素数之间没有额外的代数约束，阻碍只可能来自总模数的大小，或来自阶梯区域的组合结构。

**命题 B.2（局部移动）。** 上集构成分配格。覆盖关系是增删一个角格，每次使子集和改变一个单位 $2^{x+y}3^{R-1-y}$。最小元 $U=\varnothing$ 与最大元 $U=\mathrm{Gap}$ 之间的每条极大链长 $(R-1)(b-1)/2$。

**计数。** 上集共 $\binom SR/S\approx2^{0.95S}$ 个。若 $D$ 有大素数 $P$，则其余素因子之积 $\le e^{0.19S}\approx2^{0.27S}$。按等分布，满足全部小素数同余的类约有 $2^{0.68S}$ 个，所以小素数部分单独无法给出矛盾。矛盾必须用到 $P$，或者用到 $D$ 没有大素数时的总量。

**数值。** $S\le23$ 中 $D$ 至少有两个小于 $10^4$ 的素因子的参数，同时整除的类数与 $N/(p_1p_2)$ 一致：

| $(S,R)$ | $p_1,p_2$ | 类数 | $p_1\mid G$ | $p_2\mid G$ | 同时 | 期望 |
|---|---|---|---|---|---|---|
| (17,9) | 23, 29 | 1430 | 67 | 47 | 2 | 2.1 |
| (17,9) | 23, 167 | 1430 | 67 | 11 | 1 | 0.4 |
| (23,12) | 31, 191 | 58786 | 1880 | 284 | 7 | 9.9 |
| (23,12) | 191, 1327 | 58786 | 284 | 45 | 1 | 0.2 |

看不出素数之间有相关性。G9.B 的回答是：折叠同余在可观测范围内互相独立，因而相容。它们本身不是阻碍。

## G9.C　非互质参数：两变量桥梁

设 $g=\gcd(S,R)>1$，$S=gs$，$R=gr$，$\gcd(s,r)=1$。这时模 $D$ 一般不存在同时满足 $\theta^R=2$、$\theta^S=3$ 的 $\theta$。若存在，$\theta^g$ 会满足 $(\theta^g)^r=2$、$(\theta^g)^s=3$，从而 $D\mid2^s-3^r=D_1$，而 $D_1$ 是 $D$ 的真因子。

**定理 C.1（扭曲桥）。** 在 $\mathbb Z/D$ 中令 $\zeta=2^s3^{-r}$，则 $\zeta^g=1$。取整数 $a,b_0$ 使 $as-b_0r=-1$，再取 $u'r+v's=1$，令 $t=(2\zeta^a)^{u'}(3\zeta^{b_0})^{v'}$。则
$$
t^r=2\zeta^a,\qquad t^s=3\zeta^{b_0},
$$
并且
$$
\mathbb Z[T,Z]/(T^r-2Z^a,\ T^s-3Z^{b_0},\ Z^g-1)\ \simeq\ \mathbb Z/D,\qquad T\mapsto t,\ Z\mapsto\zeta .
$$
证明：在左边的环中，$(2Z^a)^s=T^{rs}=(3Z^{b_0})^r$ 给出 $2^s=3^rZ$，故 $2^S=(3^rZ)^g=3^RZ^g$，即 $D=3^R(Z^g-1)=0$。又 $\gcd(D,6)=1$，所以 2 和 3 可逆，$Z=2^s3^{-r}$，$T$ 也由 $2,3,Z$ 表出。于是左边是 $\mathbb Z/D$ 的商，而右边的赋值给出反向的满射。其余与[代数桥梁](CollatzLean/AlgebraBridge.lean)相同。

**推论 C.2（扭曲高度和）。** 记第 $j$ 个 1 的位置为 $s_j$，$h'_j=rs_j-sj$，$\varepsilon_j\equiv-(as_j+b_0(R-1-j))\pmod g$。则
$$
c(w)\equiv t^{s(R-1)}\sum_{j<R}\zeta^{\varepsilon_j}t^{h'_j}\pmod D .
$$
$(s_j,j)\mapsto(h'_j,\varepsilon_j)$ 的系数行列式是 $rb_0-sa=1$，是幺模变换。所以高度 $h'$ 加上模 $g$ 的扭曲 $\varepsilon$，就记录了路径在 $g$ 重覆盖上的位置。

**分解。** $Z^g-1=\prod_{k\mid g}\Phi_k(Z)$ 对应 $D=\prod_{k\mid g}D_k$，其中 $D_k=3^{r\varphi(k)}\Phi_k(2^s/3^r)$。
* 在 $D_1=2^s-3^r$ 上 $\zeta\equiv1$，条件退化为互质参数 $(s,r)$ 的无扭曲高度和。因此 $D_1\mid c(w)$ 是必要条件，相当于“绕 $g$ 圈的 $(s,r)$ 路径”的整除条件。
* 其余 $D_k$ 带 $k$ 次单位根扭曲。

**数值。** $S\le22$ 的全部 8 组非互质参数，共 1126530 个串：扭曲公式全部成立；$D_1\mid c$ 的频率接近 $1/D_1$；没有 $D\mid c$ 的串。

## 总结与下一步

* 定理 0.2 把 G9 化成阶梯区域的子集和问题。三个方向都用这个形式。
* **G9.A：** 非零性与范数界已证。在一般情形，结式的次数 $b$ 太高，大素数证书只对小 $d$、小 $T$ 有效。需要降次的模型。
* **G9.B：** 折叠同余由中国剩余定理化为一个同余，数值上互相独立，不构成阻碍。
* **G9.C：** 两变量扭曲桥已建立，并核对过。下一步是给 $g>1$ 写出对应的半模（$g$ 重覆盖上的 Dyck 路），以及 $F$ 的类比。
* 最值得做的是定理 0.2 的 Lean 形式化，以及把阶梯子集和与 G7-sparse 的单项代表结合起来研究 G9.A。

本地未编译任何新的 Lean。复核：`python -B g9abc_check.py`，约 5 分钟。
