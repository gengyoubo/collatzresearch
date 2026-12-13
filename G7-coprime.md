# 互质步数下的 G7　高度多项式、乘法阶和稀疏倍式

后续见[商环里的稀疏表示与切口组合](G7-sparse.md)。其中利用两条幂关系处理了第 5 节的负实根构造。

取长度为 $S$、含 $R$ 个 1 的循环奇偶串，1 表示奇数步。记
$$
 b=S-R,\quad D=2^S-3^R>0,\quad
 c=\sum_{j=0}^{R-1}2^{s_j}3^{R-1-j},\quad G=\gcd(c,D),\quad q=D/G,
$$
其中 $s_j$ 是第 $j+1$ 个 1 的位置，从位置 0 起算。假定 $0<R<S$ 且 $\gcd(S,R)=1$。涉及三切口时取 $R\ge3,\ S<2R$，故一定能旋转到以 11 开头。按[三切口定理](G7-three-cuts.md)，$G\mid H\mid5G$，$H<D\iff G<D$。$G$ 旋转不变。

**结论。** 每个旋转类恰对应一个归一化半模，因而有一个系数交替的多项式 $F$。模 $D$ 时，$F$ 完整保留 $G$。若 $F$ 整除某个 $X^m-1$，$1\le m\le Rb$，则 $H<D$。互质本身不能保证固定项数的非零倍式，即便 $S=\lceil R\log_2 3\rceil$ 且 $G$ 任意大。本文没有证明一般互质情形的 $H<D$。

## 1. 一个旋转类对应一个多项式

令 $r_i$ 是位置 $i$ 之前 1 的个数，
$$
 h_i=Ri-Sr_i,\qquad d_i=h_i-h_{\min},\qquad h_{\min}=\min_{0\le i<S}h_i.
$$
于是 $h_S=h_0=0$，每个 0 上升 $R$，每个 1 下降 $b$。由于 $h_i\equiv Ri\bmod S$，前 $S$ 个顶点模 $S$ 恰为全体剩余类。故最低点唯一，沿圆周从最低点到最高点的总上升量至多 $Rb$，所以 $0\le d_i\le Rb$。从最低点出发得到唯一不下穿 0 的代表。重复 $k>1$ 次会导致 $k\mid S,R$，因此每个轨道长 $S$，共 $\binom SR/S$ 个。

记 $[n]=(X^n-1)/(X-1)$。把下降步的终点、上升步的起点、全部顶点分别写成
$$
 U=\sum_{w_i=1}X^{d_{i+1}},\quad V=\sum_{w_i=0}X^{d_i},\quad
 W=\sum_{i=0}^{S-1}X^{d_i}.
$$
这些多项式的系数只有 0 和 1。对 $X^{d_{i+1}}-X^{d_i}$ 求和得
$$
 (X^R-1)V=(X^b-1)U.
$$
$[R],[b]$ 没有共同复根，因为 $\gcd(R,b)=1$。由首一性及 $W=V+X^bU$ 得到唯一的 $F\in\mathbb Z[X]$ 使
$$
 \boxed{U=[R]F,\qquad V=[b]F,\qquad W=[S]F.}
$$

### 1.1 从串到半模，再从半模返回串

把所有下降步终点记为 $e_j$，令 $\mathbb N_0=\{0,1,\ldots\}$，并置
$$
 \Gamma=\bigcup_j (e_j+R\mathbb N_0).
$$
相邻下降步的终点之差模 $R$ 为 $-b$，所以这些等差数列恰好各占一个剩余类。最低点是下降步终点，故 $0\in\Gamma$。每个 $e_j+b$ 等于前一个下降步终点加若干个 $R$，于是
$$
 \Gamma+R\subseteq\Gamma,\qquad \Gamma+b\subseteq\Gamma.
$$
这正是 $\langle R,b\rangle$ 的归一化半模条件，术语见 [Gorsky–Mazin，定义 1.1](https://arxiv.org/pdf/1105.1151#page=2)。一般不能假设 $\Gamma$ 对自身加法封闭。

反过来，任取满足这两个包含式且含 0 的非负整数集。它包含 $\langle R,b\rangle$，每个模 $R$ 剩余类都有最小元。从 $e=0$ 开始，取 $e'$ 为 $e-b$ 所在剩余类的最小元。因 $e'+b\in\Gamma$，有 $e'+b\ge e$。先走 $(e'+b-e)/R$ 个 0，再走一个 1，就到达 $e'$。迭代 $R$ 次恰好遍历各类并回到 0，望远镜求和给出总共 $b$ 个 0。这个过程唯一恢复最低点起算的串。

用形式幂级数写上述不交并，得
$$
 \boxed{F=(1-X)\sum_{n\in\Gamma}X^n
        =1+(X-1)\sum_{n\notin\Gamma}X^n.}
$$
因此 $F$ 也唯一恢复 $\Gamma$。它的系数是相邻指示函数之差，非零系数从 $+1$ 开始正负交替。又有
$$
 F(0)=F(1)=1,\quad F'(1)=\#(\mathbb N_0\setminus\Gamma),\quad
 \deg F\le(R-1)(b-1).
$$
最后一式来自 $\deg U\le Rb-b$。特别地，$F=1$ 当且仅当 $\Gamma=\mathbb N_0$，此时顶点恰为 $0,\ldots,S-1$。

## 2. 模 D 下只需考察 F

取 $uR+vS=1$，在模 $D$ 下令 $\theta=2^u3^v$。因 $2,3$ 可逆且 $2^S=3^R$，有 $\theta^R=2,\theta^S=3$，且这样的 $\theta$ 唯一。详见 [AlgebraBridge.lean](CollatzLean/AlgebraBridge.lean)。若 $D=1$，则 $G=1$ 直接成立。

第 $j+1$ 个奇数步的指数是
$$
 Rs_j+S(R-1-j)=S(R-1)+h_{s_j}=SR-R+h_{\min}+d_{s_j+1}.
$$
又 $(\theta-1)[R](\theta)=1$，所以
$$
 \boxed{(\theta-1)c\equiv\theta^{SR-R+h_{\min}}F(\theta)\pmod D,
 \qquad G=\gcd(D,F(\theta)).}
$$
取任一整数代表计算右边即可。两个乘子都是单位，连素数幂的整除信息也保留。

**与对偶数的关系。** 在模任一 $\ell\mid D$ 的环中固定两个幂的右端。若 $\theta+\varepsilon z$ 也满足两式且 $\varepsilon^2=0$，比较对偶数的一阶系数，消去 $\theta$ 的单位幂，就有 $Rz=Sz=0$。由 Bézout 得 $z=0$。这里固定的是 2 和 3。[三切口的平方零现象](G7-dual.md) 涉及另外的变量，仍可能发生。取奇数步间距为 20 个 1 后接 $2,12,3$，则
$$
 (S,R)=(37,23),\quad D=43295774645,\quad c=111316756555,\quad G=5,\ H=25.
$$
此时 $c\equiv5\pmod{25}$，$c^2\equiv0\pmod{25}$，且 $S=\lceil R\log_2 3\rceil$。

## 3. 乘法阶判据

**定理。** 在上述三切口范围内，若存在 $1\le m\le Rb$ 使 $\theta^m\equiv1\bmod G$，则 $H<D$。特别地，以下任一多项式条件都充分。

* $F\mid X^m-1$，其中 $1\le m\le Rb$。
* $F\mid X^a-2^i3^j$，其中 $a,i,j\ge0$ 且 $1\le|a-iR-jS|\le Rb$。

这两条直接由第 2 节代入，再消去单位得到。若指数差是 0，第二条没有提供新关系。

### 3.1 一个二维格点估计

任取 $M>1,\ M\mid D$，记 $n=\operatorname{ord}_M(\theta)$。同态
$$
 \mathbb Z^2\longrightarrow(\mathbb Z/M)^\times,\qquad(i,j)\mapsto2^i3^j
$$
的像恰为 $\langle\theta\rangle$，因为两个方向都可用幂表示。其核格 $\Lambda$ 指数为 $n$，基本平行四边形面积为 $n$。置
$$
 \rho(i,j)=\max\{|i|\ln2,\ |j|\ln3,\ |i\ln2+j\ln3|\}.
$$
若 $(i,j)\in\Lambda$ 非零，则 $2^{i_+}3^{j_+}$ 和 $2^{i_-}3^{j_-}$ 模 $M$ 相同，其中 $i_\pm=\max(\pm i,0)$。两整数由唯一分解知不同，且均不超过 $\exp\rho(i,j)$。因此 $M$ 至多为两者差的绝对值，必有 $\rho(i,j)>\ln M$。

六边形 $\rho\le T$ 在坐标 $(i\ln2,j\ln3)$ 下是边长 $2T$ 的正方形切去两块面积各为 $T^2/2$ 的三角形，原面积为 $3T^2/(\ln2\ln3)$。取 $T=\ln M$，把六边形按中心缩小一半。其任意两点之差均在原六边形内，故将它按格平移折回基本平行四边形时不会重叠。比较面积得
$$
 \boxed{n\ \ge\ \frac{3(\ln M)^2}{4\ln2\ln3}.}
$$
这一步不要求 $M$ 是素数。

### 3.2 与 D 比较

$G>1$ 时取 $M=G$，有 $n\mid m$。于是
$$
 \ln G\le\sqrt{\frac{4m\ln2\ln3}{3}}
 \le S\sqrt{\frac{\ln2\ln3}{3}}
 < S\frac{\ln3}{2}.
$$
这里用了 $4Rb\le S^2$ 和 $2^4<3^3$。$G=1$ 时同一上界显然成立。由项目中已证的 [main_ineq](CollatzLean/DoubleSwapFinal.lean#L327)，$S\ge5$ 时除 $(5,3),(8,5),(16,10)$ 外均有 $D^2>3^S$。第三组不互质，前两组分别只有 2 和 7 个旋转类，逐个计算均为 $G=1$。因此 $G<D$，即 $H<D$。

除这两组小参数，判据还给出
$$
 \ln q>S\left(\frac{\ln3}{2}-\sqrt{\frac{\ln2\ln3}{3}}\right)>0.045\,S.
$$
相同估计用于 $M=D$ 给出 $\operatorname{ord}_D(\theta)>Rb$。因此不同高度 $d_i$ 的幂模 $D$ 两两不同。排除整个和为零还需要额外信息。

### 3.3 可直接判定的族

若 $\Gamma=\langle p,l\rangle$ 为两个互质正整数生成的数值半群，按模 $p$ 的最小代表 $0,l,\ldots,(p-1)l$ 求和，有
$$
 F[p][l]=[pl].
$$
这种半群多项式也见 [Moree 的论文](https://arxiv.org/abs/1308.3972)。若 $1<p\le l$，由 $b,R\in\Gamma$ 和 $b<R$ 得 $p\le b$ 且 $l\le R$，否则 $R,b$ 都是 $p$ 的倍数。故 $F\mid X^{pl}-1$，$pl\le Rb$。若 $p=1$，则 $F=1$。特别地，$\Gamma=\langle R,b\rangle$ 时还有 $G\mid2^b-1$。

若 $\Gamma+2\subseteq\Gamma$，令 $v$ 为其中最小奇数，则 $\Gamma=2\mathbb N_0\cup(v+2\mathbb N_0)=\langle2,v\rangle$。这也给出直接的两项式 $(1+X)F=1+X^v$。例如 $0101011011011$ 对应 $(S,R)=(13,8)$，$F=1-X+X^2$，$m=6$，$G=H=7<D=1631$。

## 4. 固定项数压缩何时可行

对正整数 $t$，有精确等价
$$
 [t]F\text{ 的系数均非负}\quad\Longleftrightarrow\quad \Gamma+t\subseteq\Gamma.
$$
因为左边的系数是 $\mathbf1_\Gamma(n)-\mathbf1_\Gamma(n-t)$。成立时
$$
 [t]F=\sum_{a\in\Gamma\setminus(t+\Gamma)}X^a
$$
恰有 $t$ 项，各取一个模 $t$ 的最小元。这样的 $t$ 至少有 $b,R,S$，最小的 $t$ 可以随串增长。

若某个 $t$ 有统一常数上界，则可实现此前要求的压缩。对每个 $a$ 写 $a=u_aR+v_aS$。先把 $u_a$ 放在模 $S$ 的圆周上，沿最大空隙切开，得到
$$
 0\le u_a<2S,\qquad \max u_a-\min u_a\le(1-1/t)S.
$$
这是因为 $t$ 个圆周间隔之和为 $S$。由 $a\le(R-1)(b-1)+t-1$ 得 $|v_a|=O(S)$。统一减去各自最小指数，得到正整数
$$
 P=\sum_a 2^{u_a-\min u}3^{v_a-\min v},\qquad G\mid P.
$$
它有 $t$ 项，系数均为 1，且保证非零。由[三切口笔记定理 B 及其推论](G7-three-cuts.md)，对于固定 $t$，有 $\log_2 q\ge S/t-o(S)$，充分长时 $H<D$。这个渐近推论依赖前篇引用的外部定理，第 3 节的有效判据独立于此。

## 5. 互质情形也不能统一压缩为固定项数的非零倍式

**定理。** 给定 $k\ge1$ 和任意下界 $B$，存在 $\gcd(S,R)=1$、$S=\lceil R\log_2 3\rceil$、$S<2R$ 且 $G>B$ 的串，使 $F$ 在 $(-1,0)$ 至少有 $k$ 个不同实根。因此任何非零实系数多项式 $P$ 若满足 $F\mid P$，至少有 $k+1$ 个非零项。这个限制不依赖系数高度或指数跨度。

### 5.1 让 F 在负半轴反复变号

先选集合 $\Gamma$。令 $0\in\Gamma,\ 1\notin\Gamma$。依次取 $L=2,2\cdot64,\ldots,2\cdot64^{k-1}$。在每个整数区间 $[L,64L)$ 内只收一种奇偶性的数，第一段取奇数，第二段取偶数，如此交替。最后一段之后容许任意有限个缺口，其余数全收。

取 $x_L=2^{-1/(8L)}$。在
$$
 \frac{F(-x_L)}{1+x_L}=\sum_{n\in\Gamma}(-x_L)^n
$$
中，本段各项同号，仅 $[L,8L)$ 就有 $7L/2$ 项，每项绝对值至少 $1/2$。前面各段总贡献的绝对值至多 $L$，而尾部至多
$$
 \frac{x_L^{64L}}{1-x_L}\le\frac{16L}{256}=\frac{L}{16},
$$
因为 $x_L^{8L}=1/2$。于是本段的 $7L/4$ 严格占优。$F(0)=1$，随后 $F(-x_L)$ 依次为负、正、负……，得到 $k$ 个互不相交的变号区间。

若 $P$ 有 $t$ 项，则 $P(-X)$ 在正半轴至多有 $t-1$ 个不同零点。可直接归纳证明，先除掉最低次幂，再求导，导数至多 $t-1$ 项，应用 Rolle 定理。这就证明了项数下界。即使先约掉任意单位根因子，区间 $(-1,0)$ 中的根仍然保留。

### 5.2 保证 G 足够大

取 $j\ge3$ 使 $M=2^j-3>B$，令 $p=\operatorname{ord}_M(2)$。要求
$$
 (S,R)\equiv(j,1)\pmod p.
$$
这样 $2^R\equiv2,\ 2^S\equiv3\bmod M$，故 $M\mid D$，由唯一性 $\theta\equiv2\bmod M$。先把末段以后的数全部收入，所得多项式记作 $F_0$。在末段之后取 $a$ 个不同的 $p$ 的倍数作为新缺口，其中 $0\le a<M$ 且 $a\equiv-F_0(2)\bmod M$。每个缺口在 $F(2)$ 上贡献 $2^n\equiv1\bmod M$，故
$$
 F(\theta)\equiv F(2)\equiv0\pmod M.
$$
只要 $b$ 大于全部缺口且 $R>b$，就自动有 $\Gamma+R,\Gamma+b\subseteq\Gamma$。第 1 节的逆构造给出真实奇偶串，第 2 节给出 $M\mid G$。

### 5.3 同时实现互质、同余和最小 S

记 $\alpha=\log_2 3$，由唯一分解知其无理。取相邻的两个连分数收敛向量 $U=(s_1,r_1)$、$V=(s_2,r_2)$，前者在上，后者是紧接的下收敛分数。它们的行列式为 $\pm1$，且
$$
 0<e_U=s_1-\alpha r_1\to0,\qquad -e_U<e_V=s_2-\alpha r_2<0.
$$
这些性质也可由[连分数的矩阵递推](https://crypto.stanford.edu/pbc/notes/contfrac/matrix.html)直接看出。相邻误差异号，而再下一项的误差 $e_U+a_{\rm next}e_V$ 与 $e_U$ 同号，所以 $|e_V|<e_U$。

解 $A U+C V\equiv(j,1)\bmod p$。矩阵可逆，解的两个分量与 $p$ 没有三者共同的素因子。取代表 $1\le C\le p$。对每个整除 $C$ 而不整除 $p$ 的素数 $\ell$，另要求 $A\equiv1\bmod\ell$。中国剩余定理允许选 $A>C$ 且 $\gcd(A,C)=1$。每对模 $p$ 剩余类固定一种选择，故 $A,C$ 的上界只依赖于 $p$。

令 $(S,R)=AU+CV$。行列式为单位保证 $\gcd(S,R)=\gcd(A,C)=1$，同时
$$
 0<(A-C)e_U<S-\alpha R<A e_U\to0.
$$
所以充分靠后的选择均有 $S=\lceil\alpha R\rceil$，且 $R>b\to\infty$。这就满足了前两步的全部条件。

**结论的边界。** 这个反例适用于一元多项式的精确倍式，也适用于把二元式 $P(Y,Z)$ 代入 $(X^R,X^S)$ 后仍非零且被 $F$ 整除的情况。它不能排除仅有 $G\mid P(2,3)$ 的压缩。尤其在
$$
 \mathbb Z[X]/(X^R-2,\ X^S-3)
$$
中可以加入两条关系的倍式，负实根无需保留。下一步要控制的是这种允许改变实根的组合。

## 6. 验证及未覆盖的例子

运行 [python -B g7_coprime.py](g7_coprime.py)。在 $5\le S\le18$、$R\ge3$、$D>0$、$S<2R$、$\gcd(S,R)=1$ 下按旋转去重，用 $\binom SR/S$ 核对每组数量。每个串直接计算三张行列式证书，检验多项式恒等式、模 $D$ 公式及 $H<D$。

| 条件 | 旋转类数 |
|---|---:|
| 全部 | 5853 |
| $G>1$ | 499 |
| $F\mid X^m-1$ 对某个 $1\le m\le Rb$ 成立 | 103 |
| 上一行中 $G>1$ | 6 |
| $G>1$ 且 $\operatorname{ord}_G(\theta)>Rb$ | 14 |

例如 $001001110011011$ 有 $(S,R)=(15,8)$，$D=26207$，$G=H=359$。这里 $F=1-X+X^4-X^5+X^6-X^{10}+X^{11}$，模 $G$ 的乘法阶超过 $56$。所以第 3 节的充分条件没有覆盖所有互质串。用已知的 $G$ 检查阶只为了解条件的覆盖范围。要独立推出 $G<D$，应从串的结构证明短关系。

程序还从第 5 节的两段集合反向重建串。$j=5$ 时得到 $(S,R,G)=(25121,15849,29)$，$j=6$ 时为 $(23586,14881,61)$。均直接对原始整数 $c,D$ 求最大公因数。

[Lean 文件](CollatzLean/G7Coprime.lean) 验证了闭路求和、几何和的消去、固定两幂的切向方程、倍式推出幂关系和对数界的最后比较。执行 `lake build CollatzLean.G7Coprime` 通过，所检定理仅依赖标准公理。半模双射、面积估计、变号构造及渐近部分是纸笔证明。
