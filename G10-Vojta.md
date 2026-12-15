# G10 与截断 Vojta 高度不等式

[原文](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex)《The abc conjecture》，2026 年 12 月 11 日版。第 1 页把有效 abc 的具体阈值归于伴随论文 [35] 的三标记直线特例。第 2 页定理 B 允许二元式随点移动，第 4 页说明定理 B、C 的误差常数未声称有效。以下把定理 B 作为条件输入。这里的 Vojta 不等式与 [G10-V](G10-V.md) 中自行定义的窗口平方和是两个不同的工具。

## 1. 反证需要造出什么

若 [G10](G10.md) 失败，可固定 $B>0$，取一列最小周期循环，$R\to\infty$ 且 $m\le R^B$。由每个正整数至多确定一个最小周期，必有 $m\to\infty$。

在 $\mathbb Q$ 上取本原整系数、无重因子的齐次二元式 $F$，次数 $r\ge3$ 固定，$F(m,1)\ne0$。第 2 页定理 B 给
$$
\mathcal D_F(m):=(r-2)\ln m-\ln\operatorname{rad}|F(m,1)|
\le \eta\ln m+C_{r,\eta}(1+h(F)). \tag{1}
$$
这里 $h(F)$ 为系数向量的对数射影高度，$\operatorname{rad}$ 把每个素因子只计一次。因此只要在上述反例列的子列上造出
$$
h(F)=o(\ln m),\qquad \mathcal D_F(m)\ge\delta\ln m
$$
且 $\delta>0$ 固定，就可取 $\eta=\delta/2$ 导出矛盾。取 $r=R$ 或将 $\eta$ 随循环缩小，都需要额外控制 $C_{r,\eta}$。

## 2. 最小元前后稀疏选点的误差界

取 $n_0=m$，按最小周期双向延拓，$b_j=n_j\bmod2$，$z_j=n_j+1-b_j$。沿用 [G8-abc](G8-abc.md) §5 的奇数标记。直接计算
$$
2z_{j+1}=3^{b_j}z_j+e_j,\qquad e_j=1+2b_j-2b_{j+1}\in\{-1,1,3\}.
$$
固定 $q\ge2$，允许看完整条轨道后在 $[-L,L]$ 中任选 $q$ 个不同下标 $J$，$2L<S$。则
$$
\boxed{
E\left(\prod_{j\in J}z_j\right)
\le(1+\eta)\ln m+O_{q,\eta}(1+L),\qquad
E(N)=\ln\frac N{\operatorname{rad}N}.
} \tag{2}
$$

**证明。** 从 $-L$ 开始，把 $2^u z_{-L+u}=A_u z_{-L}+C_u$ 展开，$A_0=1,C_0=0$，
$$
A_{u+1}=3^{b_{-L+u}}A_u,\qquad
C_{u+1}=3^{b_{-L+u}}C_u+2^u e_{-L+u}.
$$
系数绝对值至多 $\exp(O(1+L))$。对 $u<v$，$v_2(A_uC_v-A_v C_u)=u$，因为第一步的行列式为 $2^u A_u e_{-L+u}$，以后每步乘奇数并加 $2^{u+1}$ 的倍数。于是任何两个因子都不成比例。

取 $u=j+L$，用 $z_0=m$ 消掉 $z_{-L}$。令
$$
G_j(X,Y)=2^L A_u X+(A_L C_u-A_u C_L)Y,\qquad
G_j(m,1)=2^u A_L z_j .
$$
这是对全部线性式作同一个可逆有理换元。故 $F=Y\prod_{j\in J}G_j$ 无重因子，次数 $q+1$，$h(F)=O_q(1+L)$。除去系数公因子只会降低代入值的根基，原代入值多出的素数至多为 2、3。由 (1) 得
$$
(q-1-\eta)\ln m\le\ln\operatorname{rad}\left(\prod_{j\in J}z_j\right)+O_{q,\eta}(1+L).
$$
正向每步至多翻倍，逆向也至多翻倍，故 $m\le z_j\le 2^L m+1$。相减即得 (2)。

## 3. 可以检验的矛盾条件

对 $L=o(\ln m)$，先固定 $q,\eta$ 取极限，再让 $\eta\downarrow0$。式 (2) 给出
$$
\limsup\max_{|J|=q}\frac{E(\prod_{j\in J} z_j)}{\ln m}\le1 .
$$
例如任取两个标记 $u,v$，精确有
$$
E(uv)=E(u)+E(v)+\ln\operatorname{rad}(\gcd(u,v)).
$$
若能强制两个标记都满足 $\operatorname{rad}(z_j)\le z_j^{1/2-\varepsilon}$，就会超出 (2) 的允许量。更一般地，对任意固定 $0<\delta<1$，取 $q=\lfloor1/\delta\rfloor+1$，先选 $0<\eta<q\delta-1$，再取足够小的固定 $c_\delta>0$。在 $|j|\le c_\delta\ln m$ 内，满足
$$
\operatorname{rad}(z_j)\le z_j^{1-\delta}
$$
的下标至多 $\lfloor1/\delta\rfloor$ 个，否则 (2) 左边至少 $q\delta\ln m$。常数 $c_\delta$ 依赖定理 B 的误差常数。

**为什么共享素数这一项不够。** 对 $u<v$ 的切口，直接从 $u$ 展开至 $v$，$\gcd(z_u,z_v)$ 整除该段的平移项。平移项为奇数，绝对值至多 $\exp(O(v-u))$。所以固定个数的标记在 $L=o(\ln m)$ 内，跨标记的重复素因子总贡献至多 $O_q(L)=o(\ln m)$。要越过门槛，仍需单个标记内部的高重素因子。

**尚未闭合。** 上述必要条件适用于任意 $m\to\infty$ 的循环列，尚未使用 $m\le R^B$ 强迫超额。尤其不能把 $L=o(\ln R)$ 自动换成 $L=o(\ln m)$。若强行把整圈写进 $F$，次数或系数高度的代价会失控。下一步需要把远端闭合压缩进固定个数、低高度的标记，或另找能迫使左侧超额的算术机制。

## 4. 从 G9 的向量重新检查选点

[G9-wedge](G9-wedge.md) §§1–2 从单个串计算
$$
f=\frac{D}{\gcd(c,D)},\qquad M\vec x=\mathbf1,\qquad
\mathbf c_{\rm rot}=D\vec x,\qquad D=2^S-3^R.
$$
有理解一直存在。整数解的条件为 $f=1$。反设 G10 失败时，可以在假想的循环上使用这些式子。[G9](G9.md) 的结论则是充分长本原串的 $f>1$，不能预先使用。§6 的正权重估计配合常数验证界只限制短周期；要沿该估计排除任意长周期，又回到最小元下界问题。在 [G10.lean](CollatzLean/G10.lean) 的 Rhin 假设下，只需一个指数 $B>1+\mu$ 即可，而无需先证全部指数。

**固定比例 $k=m$。** 从最小元起算，按 G9-wedge §1.1 取 $2^L>R^B$。在反设下窗口解码值 $a_L=m$，所以
$$
\vec c_L=(c,a_L)=m(D,1)=m\vec D.
$$
比例是同一个整数 $m$。若直接把这两个向量当作射影点，则 $[c:a_L]=[D:1]$。要在 Vojta 不等式中保留 $m$ 的信息，还须使用窗口给出的整数代表或其他算术关系。

**各旋转共享 $D$。** 在整数循环上，$M\vec x=\mathbf1$ 迫使 $\gcd_i x_i=1$，故 $\gcd_i c_i=D$。但 $[c_i:D]=[x_i:1]$，用本原射影坐标时公共倍数被消去。若转而用向量挑出若干 $c_i$，希望它们在同一个本原点上成为不同的低高度线性式的值，下面的行列式给出限制。

**上次提出的四次式。** 取 $P=(A:B')=(2^S:3^R)$，$H=\ln A$，$F=XY(X-Y)(3mX-(3m+1)Y)$。从最小元起算，$c=mD$。最后一个因子的值为
$$
Z=3mD-B'=3c-3^R,\qquad \gcd(Z,D)=\gcd(B',D)=1 .
$$
若把整串写成 $1v$，则 $c=3^{R-1}+2c(v)$，故 $Z=6c(v)$。这一步精确地把整圈分子换成了后缀分子，丢掉了共同的 $D$。甚至对任意齐次整式 $G$ 都有
$$
\gcd(D,G(A,B'))=\gcd(D,G(1,1)).
$$
因为 $A\equiv B'\pmod D$ 且 $B'$ 为单位。若 $G$ 为本原、次数固定、$h(G)=o(H)$，且 $X-Y\nmid G$，则 $0<|G(1,1)|\le(\deg G+1)e^{h(G)}$。所以 $F$ 无重因子时，除了 $X-Y$ 本身，其余部分从 $D$ 共享到的对数至多为 $o(H)$。

**更一般的限制（无条件）。** 对任意本原整数坐标 $P=(U:V)$ 及互不成比例的整线性式 $L_i=a_iX+b_iY$，有
$$
\gcd(L_i(P),L_j(P))\mid a_i b_j-a_j b_i .
$$
消元得到公因数同时整除行列式乘 $U$ 和乘 $V$，再用 $\gcd(U,V)=1$。故若两个值都被 $D$ 整除，至少有一个本原线性式高度 $\ge(\ln D-\ln2)/2$（这里要求两个线性式在去掉内容后仍给出该整除）。而反设 $m\le R^B$ 下，$\Delta\ge\ln(1+1/(3m))$ 给 $D/A\ge1/(3m+1)$，故 $\ln D=H-O(\ln R)$。这与两个高度都是 $o(H)$ 冲突。允许重合的线性式则违反无重因子条件。

**在 abc 假设下还能看出什么。** 取固定个数 $t$ 的本原整线性式 $L_i$，两两不成比例，$a_i b_i\ne0$，$h(L_i)=o(H)$。记 $N_i=L_i(A,B')\ne0$。在 $a_i A+b_i B'=N_i$ 中，前两项的公因数整除 $|a_i b_i|$，除去后再按符号重排，最大项至少 $A/|a_i b_i|$，根基至多 $6|a_i b_i|\operatorname{rad}|N_i|$。由项目中的 [ABC 假设](CollatzLean/G4ABC.lean) 先固定 $\varepsilon$ 再取极限，得 $\ln\operatorname{rad}|N_i|=H+o(H)$。行列式又把两两共享的对数限制在 $o(H)$。于是
$$
\ln\operatorname{rad}\left|AB'\prod_{i=1}^t N_i\right|=tH+o(H).
$$
对应次数 $t+2$，恰好是 Vojta 主项。此计算不依赖循环结构。若要用这类 $F$ 反证，必须另外从循环推出某个单因子自身的根基有比例损失。此时直接对该因子使用三项 abc 即可。向量中共同的 $D$ 不能提供这项损失。

**决策。** 不再沿“把各旋转的 $D$ 重复计入不同低高度因子”尝试。仍可用 G9 的向量检查约去公共因子后的算术信息，例如 $2^{a_i}x_{i+1}-3x_i=1$ 中单个商的高阶素因子。以上限制没有排除所有可能的 $F$，也未证明 G10。
