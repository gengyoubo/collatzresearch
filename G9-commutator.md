# G9　奇偶块的非交换性：外积与内积

接续 [G9-wedge](G9-wedge.md)、[G9-inner](G9-inner.md)。复核脚本为 [g9_commutator_check.py](g9_commutator_check.py)，全部计算用精确整数和分数。

## 0. 记号

对一个奇偶块 $X$（长 $\ell_X$，含 $r_X$ 个 1），转移矩阵为
$$
A_X=\begin{pmatrix}3^{r_X}&c_X\\0&2^{\ell_X}\end{pmatrix},\qquad A_{XY}=A_YA_X .
$$
它对应仿射映射 $x\mapsto(3^{r_X}x+c_X)/2^{\ell_X}$，其中 $c_{XY}=3^{r_Y}c_X+2^{\ell_X}c_Y$。再记
$$
D_X=2^{\ell_X}-3^{r_X},\quad s_X=2^{\ell_X}+3^{r_X},\quad v_X=(c_X,D_X),\quad
\lambda_X=3^{r_X}/2^{\ell_X},\quad \xi_X=c_X/D_X ,
$$
其中 $\xi_X$ 是块 $X$ 自身的不动点，$v_X$ 是 $A_X$ 关于特征值 $2^{\ell_X}$ 的特征向量。

## 1. 交换子恒等式

$$
\boxed{\ [A_X,A_Y]=(v_X\wedge v_Y)\,E_{12},\qquad v_X\wedge v_Y=c_XD_Y-c_YD_X .\ }
$$
证明：两个乘积的对角线相同；右上角分别是 $c_{YX}=3^{r_X}c_Y+2^{\ell_Y}c_X$ 和 $c_{XY}$，相减即得。

**含义。**
* 当 $D_X,D_Y\ne0$ 时，$v_X\wedge v_Y=D_XD_Y(\xi_X-\xi_Y)$。所以两块可交换当且仅当它们的不动点相同。
* 两种单步 $x\mapsto x/2$ 与 $x\mapsto(3x+1)/2$ 生成的群在上三角 Borel 子群里，是**亚交换群**：所有交换子都是平移，只由一个数刻画。这就是外积能“直接测量”非交换性的原因。
* 再取一次交换子，$[[A_X,A_Y],A_Z]=D_Z\,(v_X\wedge v_Y)\,E_{12}$。也就是说，$\mathrm{ad}_{A_Z}$ 在交换子方向 $E_{12}$ 上的特征值正是 $D_Z$。这个群不是幂零的：嵌套交换子不消失，每层乘一个块的 $D$。

## 2. 在循环上读出：切口差就是外积

取整圈串 $w$ 的两个切口 $t,u$，把整圈分成互补的两段弧：$X=w[t:u]$，$Y$ 为其余部分。则从 $t$ 读出的是 $XY$，从 $u$ 读出的是 $YX$，它们互为旋转。由第 1 节，
$$
\boxed{\ n_t-n_u=\frac{c_{XY}-c_{YX}}{D_w}=\frac{v_Y\wedge v_X}{D_w}=-\frac{[A_X,A_Y]_{12}}{D_w}.\ }
$$
在 $3x+q$ 中，右边再乘 $q$。由此可得：

* **整数性。** $D_w\mid v_X\wedge v_Y$ 对所有 $\binom S2$ 对互补弧成立。这等价于 $D\mid c$，因为所有 $c_t$ 模 $D$ 同余等价于 $D\mid c$（见 [G9-wedge](G9-wedge.md) 第 5.2 节）。用 ad 的语言说：每个交换子 $[A_X,A_Y]$ 都落在 $\mathrm{ad}_{A_w}(\mathbb Z E_{12})=D_w\mathbb ZE_{12}$ 中。
* **任何两段互补弧都不可交换。** 循环点互不相同，所以 $v_X\wedge v_Y\ne0$。
* **G9-inner 的整除，用外积写出来。** 两切口向前共享长 $\ell$ 的前缀时，$2^\ell D_w\mid v_X\wedge v_Y$；向后共享含 $v$ 个 1 的一段时，$3^v D_w\mid v_X\wedge v_Y$。[G9-inner](G9-inner.md) 第 2 节的带符号测试向量 $e_t-e_u$，正是这里的外积。

## 3. 内积

1. **旋转 90° 的内积就是外积。** $\langle v_X,Jv_Y\rangle=\pm\,v_X\wedge v_Y$，信息相同。
2. **普通欧氏内积没有动力学意义。** $c_Xc_Y+D_XD_Y$ 不出现在矩阵代数中。它只给出夹角：因为 $v\propto D(\xi,1)$，两向量的夹角就是 $\arctan\xi_X-\arctan\xi_Y$。
3. **自然的对称配对来自反交换子：**
$$
\{A_X,A_Y\}_{12}=c_{XY}+c_{YX}=c_Xs_Y+c_Ys_X,\qquad
n_t+n_u=\frac{c_Xs_Y+c_Ys_X}{D_w}.
$$
这是光锥坐标 $(a,b)=(2^\ell,3^r)$ 下的双曲配对：外积用 $D=a-b$，配对用 $s=a+b$。**外积给出两个切口值之差，双曲内积给出两者之和**，合起来恰好确定这两个循环点。

## 4. 大小：差被 $1/\Delta$ 放大

当 $D_X,D_Y\ne0$ 时，
$$
n_t-n_u=\frac{(1-\lambda_X)(1-\lambda_Y)}{1-\lambda_X\lambda_Y}\,(\xi_Y-\xi_X),\qquad
1-\lambda_X\lambda_Y=\eta_w=D_w/2^S\approx\Delta .
$$
所以循环点之差等于两段弧各自不动点之差，再乘以 $1/\Delta$ 量级的因子。这是 [G10](G10.md) 第 1 节 $m\asymp1/(3\Delta\pi_{\max})$ 的多点版本。整数性要求这个量对每一对弧都是整数。

## 5. 数值核对

* 2000 组随机块 $X,Y,Z$（每块长 1 到 18）：$[A_X,A_Y]=(v_X\wedge v_Y)E_{12}$ 与 $[[A_X,A_Y],A_Z]=D_Z(v_X\wedge v_Y)E_{12}$ 全部成立。
* $q\le201$、$S\le70$ 的 $3x+q$ 循环，全部 61 422 对切口，下列各项全部精确成立：
  - 差 $=q\cdot$外积$/D_w$；
  - 外积 $\ne0$；
  - 和 $=q\cdot$双曲配对$/D_w$；
  - 第 4 节的凸组合公式；
  - 共享前缀的 $2^\ell$ 整除（30 538 对，最长 $\ell=12$）。
* 这些对中，两段弧 $D$ 异号（一段收缩、一段扩张）的占 49.3%。$3x+q$ 中 $\Delta$ 不小，所以没有出现“必异号”。对 Collatz 的长循环，$\lambda_X\lambda_Y=e^{-\Delta}\approx1$，两段弧通常一段收缩、一段扩张。

## 6. 判断

* **截图的恒等式是对的，而且是精确的。** 外积等于交换子的唯一非零元。它能测量非交换性，是因为步进群是亚交换的：所有交换子都落在一维平移方向上。
* **它本身不是新约束。** “所有互补弧对的外积被 $D_w$ 整除”等价于 $D\mid c$。它的价值在于语言：
  - 切口差 = 外积 / $D$；切口和 = 双曲内积 / $D$；
  - G9-inner 的杠杆（共享前缀与过去给出的 $2^\ell$、$3^v$ 整除）是外积的 2 进、3 进赋值；
  - 嵌套交换子按块的 $D$ 缩放，给出一个 ad 结构。
* **值得继续的方向**（两条都在第 8、9 节做了，结论是否定的，但很明确）：
  1. 研究外积的 2 进、3 进赋值在整个切口对矩阵 $(v_X\wedge v_Y)_{t,u}$ 上的分布。按定义，这个矩阵等于 $D_w(n_t-n_u)$，是秩 2 的反对称矩阵。G9-inner 只用到单对；联合使用多对，是第 5 节高熵障碍需要的“不同于单对重合的算术信息”的一个候选。
  2. 研究 ad 结构：$\mathrm{ad}_{A_w}$ 在 $E_{12}$ 上的特征值是 $D_w$，而交换子由块的 $D$ 逐层缩放。可以看它能否把对 $D_w$ 的整除拆分到块的 $D_X$ 上，与 [G9-witness](G9-witness.md) 的局部见证对接。

复核：`python -B g9_commutator_check.py`，约 1 分钟。

## 7. 总外积能量与柯西–施瓦茨

复核脚本为 [g9_energy_check.py](g9_energy_check.py)，全部用精确整数和分数。对任意一族块 $X_1,\dots,X_p$，记 $c=(c_i)$、$D=(D_i)$，定义
$$
\mathcal E=\sum_{i<j}(c_iD_j-c_jD_i)^2=|c|^2|D|^2-\langle c,D\rangle^2 .
$$
这是 $2\times p$ 矩阵的 Cauchy–Binet（Lagrange 恒等式），柯西–施瓦茨不等式就是 $\mathcal E\ge0$。

### 7.1 等价形式

$$
\mathcal E=|D|^2\min_{\tau}|c-\tau D|^2
=|D|^2\sum_iD_i^2(\xi_i-\bar\xi)^2,\qquad \bar\xi=\frac{\langle c,D\rangle}{|D|^2}.
$$
所以 $\mathcal E$ 有两种读法：
* $c$ 到直线 $\mathbb RD$ 的距离平方，乘以 $|D|^2$；
* 各块不动点 $\xi_i$ 的 $D^2$ 加权方差，最优的 $\tau$ 就是加权平均不动点 $\bar\xi$。

**柯西–施瓦茨取等**当且仅当 $c\parallel D$，即所有块不动点相同，等价于所有块两两可交换（第 1 节）。

### 7.2 三种向量族

1. **同一循环的各切口**，即 $c_i=c_t$（$t$ 遍历旋转），$D_i=D_w$。此时 $\mathcal E=D_w^4\sum_{t<u}(n_t-n_u)^2=D_w^4\,S\sum_t(n_t-\bar n)^2$，就是循环点的方差。
2. **把循环切成 $p\ge2$ 段连续的块。** 若 $\mathcal E=0$，则各段共享不动点 $\xi$。各段依次把 $\xi$ 映到自身，于是各切口处的循环点都等于 $\xi$，与循环点互异矛盾。所以在真实循环和有理循环上都有 $\mathcal E>0$。
3. **互补弧对**（第 2 节）：每一项正是 $D_w^2(n_t-n_u)^2$。

三种情况下，柯西–施瓦茨的严格性都等价于“循环点互不相同”，并不比它多。

### 7.3 能否把单对整除聚合成更强的界

$\mathcal E$ 的每一项都是整数差的平方，可以逐项代入 [G9-inner](G9-inner.md) 的整除下界。两切口共享长 $\ell$ 的前缀、共享含 $v$ 个 1 的过去时，$|n_t-n_u|\ge2^\ell3^v$。于是
$$
Q(w):=\sum_{t<u}4^{\ell_{tu}}9^{v_{tu}}\ \le\ \sum_{t<u}(n_t-n_u)^2\ \le\ \frac{S^2(X-m)^2}{4},
$$
最后一步是 Popoviciu 方差不等式，$X$、$m$ 分别为最大点和最小点。这给出跨度的 $L^2$ 下界 $X-m\ge2\sqrt Q/S$。拿它与单对的 $L^\infty$ 界 $\max_{t,u}2^{\ell}3^{v}$ 比较：

| 族 | $(2\sqrt Q/S)\,/\,\max 2^\ell3^v$ |
|---|---|
| $3x+q$ 循环（290 个，$q\le201$） | 最大 0.816，中位数 0.353 |
| 随机串，$S=40/80/160$ | 最大 0.171 / 0.080 / 0.038 |
| 机械串，$S=40/80/160$ | 0.298 / 0.316 / 0.325 |

**$L^2$ 聚合从未超过单对界。** 原因如下：
* $Q\le\binom S2\max^2$，所以 $2\sqrt Q/S\le\sqrt2\max$，最多只能好一个常数倍。
* 对高熵串，长重合很稀少，$Q$ 由最大一项主导，$Q\approx\max^2$。比值约为 $2/S\to0$，表中的随机串符合这一点。
* 对低复杂度串，长重合成片出现，比值停在常数（约 0.3），但仍小于 1。

### 7.4 判断

* **柯西–施瓦茨不等式在这里是“非交换性的非负性”。** 取等号就是全体块共享不动点；在循环上，严格性只等价于点互异。
* **它是一个方差恒等式，不是新的算术输入。** 平方求和只是把单对整除下界加起来，再用 Popoviciu 换回跨度，会损失至少 $\sqrt2$ 倍，对高熵串还要损失 $S$ 倍。所以它**不是** G9-inner 第 5 节高熵障碍需要的“多对联合”信息。
* **能量对 $q$ 齐次**（$\mathcal E\propto q^2$）。它要有用，必须配合整数性，也就是第 7.3 节那一步。
* **真正的多对联合信息，必须利用切口差之间的线性关系**，而不是平方和。$n_t-n_u$ 满足 $(n_t-n_u)+(n_u-n_s)=n_t-n_s$，并且反对称矩阵 $(n_t-n_u)$ 的秩为 2。若干对的 2 进、3 进同余在这种加法关系下的相容性（例如中国剩余定理式的拼接），才可能比单对更强。这对应第 6 节方向 1。

复核：`python -B g9_energy_check.py`，约半分钟。

## 8. 切口差矩阵的赋值结构

复核脚本为 [g9_valuation_check.py](g9_valuation_check.py)。对**任意**本原串 $w$（不要求是循环），令 $x_t=c_t/D$ 为它的有理循环，其中 $c_{t+1}=(3^{b_t}c_t+b_tD)/2$。整数循环就是 $D\mid c$ 的特例，此时 $x_t=n_t$。下面考察矩阵 $(x_t-x_u)$ 在每个素数处的赋值。

**定理 8.1（逐素数）。**
1. **$p=2$：** $v_2(x_t-x_u)=\ell_{tu}$，即两个旋转的最长公共前缀长度，恰好相等。原因是 $T$ 在 $\mathbb Z_2$ 上共轭于移位，前 $k$ 个奇偶位恰好决定 $x\bmod2^k$。
2. **$p=3$：** $v_3(x_t-x_u)\ge v_{tu}$，即向后共享段中 1 的个数。超出量近似服从几何分布，数据中为 0.706、0.227、0.047、…。
3. **$p^e\,\|\,D$：** 由 $c_{t+1}\equiv3^{b_t}2^{-1}c_t\pmod D$ 得 $c_t\equiv Q_tc_0$，其中 $Q_t=2^{-t}3^{r_t}$。因此
$$
\min\bigl(v_p(c_t-c_u),e\bigr)=\min\bigl(v_p(c_0)+v_p(Q_t-Q_u),\,e\bigr).
$$
4. **其他素数：** $v_p(x_t-x_u)=v_p(c_t-c_u)$，与 $D\mid c$ 无关。

**推论 8.2（多对联合不增加算术信息）。**
* **在 $2$、$3$ 以及与 $6D$ 互素的素数处**，赋值矩阵只依赖串本身，有理循环与整数循环完全相同，过不了 $3x+q$ 筛子。
* **在 $D$ 的素因子处**，所有切口对共用同一个数 $v_p(c_0)$。$v_p(Q_t-Q_u)$ 只依赖串，取正值当且仅当这段弧的 $(\ell,r)$ 落在格 $\Lambda_p$ 中（见第 9.2 节）。所以只要一对 $Q_t\not\equiv Q_u$ 的切口，就已等价于 $p^e\mid c$；其余各对不提供更多信息。
* **全部切口对、全部素数的赋值信息合起来，恰好是“串本身”加上 $\gcd(c,D)$**，也就是 [G9-wedge](G9-wedge.md) 的导子 $f(w)$。

核对：400 个随机本原串的全部切口对，第 1 条恰好相等，第 3 条在 248 078 个（对，$p$）上全部成立。

**8.3 剩下的联合信息是阿基米德的。** 记 $\rho_t(K)=x_t\bmod 2^K$。它由 $w$ 的周期延拓决定；当 $K\le S$ 时，$\rho_t(K)=-c_t3^{-R}\bmod2^K$。
* **整数循环。** $\rho_t(K)\le n_t$，且当 $2^K>X$ 时取等，所以
$$
m=\lim_{K\to\infty}\min_t\rho_t(K)=\sup_K\min_t\rho_t(K).
$$
* **非循环串。** 每个 $\rho_t(K)\to\infty$，所以上式为 $\infty$。

因此，“2 进数据加上非零整数的大小”所能给出的最小元下界，就是有限深度的 $\min_t\rho_t(K)$。要排除 $m\le CR^{14.3}$（Rhin 的上界），就要排除“某个旋转的前 $K$ 位奇偶性等于某个整数 $y\le CR^{14.3}$ 的奇偶向量”。由 Terras 双射，这样的串一定存在（取小整数轨道的奇偶向量即可），只能逐个检验 $T^S(y)=y$，这就是 Barina 式的有限搜索。G9-inner 第 5 节的高熵障碍正落在这里：单靠赋值与大小，最终只能化为有限搜索。

## 9. 把对 $D_w$ 的整除拆到块上

### 9.1 块的 Euclid

$$
\gcd(D_{XY},D_X)=\gcd(D_X,D_Y).
$$
证明：模 $D_X$ 有 $2^{\ell_X}\equiv3^{r_X}$，所以 $D_{XY}\equiv3^{r_X}D_Y$；又 $\gcd(D_X,3)=1$。因此整串的 $D_w$ 与子块的 $D_X$ 共有的素因子，恰好是 $D_X$ 与互补块 $D_Y$ 共有的素因子。一般情形下这两者互素，所以不能直接把 $D_w$ 拆成各块的 $D_X$。（3000 对随机块，全部成立。）

### 9.2 格 $\Lambda_p$ 与可交换块

对 $p\mid D_w$，令 $H_p=\langle2,3\rangle\le\mathbb F_p^*$，再令
$$
\Lambda_p=\{(\ell,r):2^\ell\equiv3^r\bmod p\},
$$
它是 $\mathbb Z^2$ 中指数为 $|H_p|$ 的子格。块 $X$ 满足 $(\ell_X,r_X)\in\Lambda_p$，当且仅当 $p\mid D_X$，也就是 $\mathrm{ad}_{A_X}$ 在 $E_{12}$ 上的特征值模 $p$ 为 0。这样的块模 $p$ 是“标量×幺幂”，相互交换（$v_X\wedge v_Y=c_XD_Y-c_YD_X\equiv0$），平移部分**相加**。若 $w=X_1\cdots X_k$ 且每块都在 $\Lambda_p$ 中，则
$$
c_w3^{-R}\equiv\sum_i c_{X_i}3^{-r_{X_i}}\pmod p .
$$

### 9.3 闭游走的零和

更直接地，有整数恒等式（对任意串成立）
$$
\boxed{\ \sum_{t=0}^{S-1}2^t3^{R-r_t}=D+4c\ }
$$
其中 $r_t$ 是前 $t$ 位中 1 的个数。证明：对 $P_t=2^t3^{-r_t}$，有 $P_{t+1}=2P_t$（偶步）或 $\tfrac23P_t$（奇步），对 $\sum_t(2P_t-P_{t+1})$ 作望远镜求和即得。

由此，$D\mid c$ 当且仅当对每个 $p^e\,\|\,D$，
$$
\sum_{h\in H_{p^e}}N_h\,h\equiv0\pmod{p^e},
$$
其中 $N_h$ 是闭游走 $P_t$ 在有限群 $H_{p^e}$ 中访问 $h$ 的次数。游走从 1 出发，步长为 $\times2$ 或 $\times\tfrac23$，并且因为 $p\mid D$ 而回到 1。这就是 ad 意义下的拆分：局部条件只依赖访问次数，是访问向量上的**一条**线性同余。

### 9.4 数据与判断

对 $S\le80$、$R=\lfloor S/\log_23\rfloor$ 或少 1 的 $D$，共 239 个素因子：
* 121 个满足 $H_p=\mathbb F_p^*$，62 个的指数为 2；
* $|H_p|\le40$ 的只有 5、7、11、13、17、19、23、29、31、37、41、47、71、73 这些小素数。它们整除 $D$，当且仅当 $(S,R)$ 落在 $\Lambda_p$ 中，这是一个同余条件。

每个素数只给访问向量一条模 $p$ 的线性方程，约有 $1/p$ 的串满足它，所以单个素数不会成为长串的普遍见证。这与 [G9-witness](G9-witness.md) 中普遍见证只出现在约 5% 长度上的结果一致。把所有 $p\mid D$ 用中国剩余定理拼起来，又回到全局条件 $D\mid\sum_t2^t3^{R-r_t}$。

## 10. 两个方向的结论

* **赋值矩阵（第 8 节）。** 多对联合在每个素数处都是“秩一”的：在 $D$ 的素因子处所有对共用 $v_p(c)$；在 2、3 处是串的函数，有理循环与整数循环相同。剩下的联合信息只能是阿基米德的，而它归结为小整数奇偶向量的有限搜索。所以，**任何只用切口差的 $p$ 进赋值，再加上“非零整数 $\ge\prod p^{v_p}$”的论证，都越不过 G9-inner 第 5 节的高熵障碍。** 需要额外的阿基米德结构，例如轨道高度的乘性动力学，或者 $-c_t3^{-R}\bmod2^K$ 的分布。
* **ad 拆分（第 9 节）。** 拆分是精确的：块的 Euclid、$\Lambda_p$ 块之间的可交换与平移相加、闭游走零和。它把 G9-witness 的局部条件改写成有限群 $H_p$ 上访问次数的一条线性同余，但不产生新的障碍。

复核：`python -B g9_valuation_check.py`，约 1 分钟。

## 11. Vandermonde：用乘积联合所有切口差

复核脚本为 [g9_vandermonde_check.py](g9_vandermonde_check.py)。取全部 $k=S$ 个循环点，令
$$
V=\prod_{t<u}(n_t-n_u)=\pm\det\bigl(n_t^{\,j}\bigr),\qquad V^2=\operatorname{Disc}(F),\quad F(x)=\prod_t(x-n_t).
$$

### 11.1 两侧估计

* **下界（积公式）。** $V$ 是非零整数，所以 $|V|\ge\prod_p p^{v_p(V)}$。其中：
  - $v_2(V)=\sum_{t<u}\ell_{tu}$，这是恰好相等（第 8.1 节）；
  - $v_3(V)\ge\sum v_{tu}$；
  - 对 $p\ge5$，由 Bhargava（$V/\prod_{i<j}(j-i)\in\mathbb Z$），$v_p(V)\ge v_p(\mathrm{sf}(k))$，其中 $\mathrm{sf}(k)=\prod_{j<k}j!$。
  
  合起来得
$$
|V|\ \ge\ 2^{\sum\ell}\,3^{\sum v}\prod_{p\ge5}p^{v_p(\mathrm{sf}(k))}.
$$
  最后一个因子就是“互异整数必须拉开间距”，对应 [G9-inner](G9-inner.md) 的式 (2)。
* **上界（Fekete）。** $k$ 个点落在长 $L=X-m$ 的区间里时，$|V|\le(L/2)^{\binom k2}M_k$，其中 $M_k$ 是 $[-1,1]$ 上的最大值，在 Gauss–Lobatto 点取到。区间的超限直径是 $L/4$，所以渐近地
$$
L\ \gtrsim\ k\cdot2^{\overline{\ell}}\,3^{\overline{v}},\qquad \overline\ell,\ \overline v\ \text{为全体切口对上的平均值}.
$$

### 11.2 这是几何平均

取对数后，$\log|V|$ 是各对下界的**和**，除以 $\binom k2$ 就是几何平均。三种联合方式是同一组单对下界的三种幂平均：

| 联合方式 | 平均 | 对应 |
|---|---|---|
| Vandermonde 乘积 | $L^0$（几何平均） | 本节 |
| 柯西–施瓦茨平方和 | $L^2$ | 第 7.3 节 |
| 单对 | $L^\infty$（最大值） | G9-inner 第 2 节 |

幂平均单调，所以乘积联合**不会强于**单对界。原因是一对很长的重合只占 $\binom k2$ 个因子中的一个，开 $\binom k2$ 次方后就被冲淡了。

**数据。**
* $3x+q$ 循环（290 个）：$v_2(V)=\sum\ell$ 恰好成立，$L_V\le X-m$ 全部成立。$L_V$ 与实际跨度之比的中位数为 0.018，与单对界之比的中位数为 0.28（最大 1.00），与分组计数界之比的中位数为 0.50。
* 只看串：

| $S$ | 随机串 $\overline\ell$ | 随机串 $L_V$ | 机械串 $\overline\ell$ | 机械串 $L_V$ | 机械串分组计数界 |
|---|---|---|---|---|---|
| 50 | 1.03 | 68 | 2.89 | 874 | $2^{48}$ |
| 100 | 1.16 | 165 | 3.72 | 5 439 | $\approx2^{98}$ |
| 200 | 1.11 | 288 | 4.71 | 40 889 | $\approx2^{198}$ |
| 400 | 1.14 | 592 | 6.70 | $1.3\times10^6$ | $\approx2^{398}$ |

  随机串上 $L_V\approx S^{1.1}$，只比“$k$ 个互异整数”的平凡界多一点。机械串的反差最明显：有 $S$ 对旋转共享长 $S-2$ 的前缀，单对（分组）界直接给出 $2^{S-2}$ 的跨度，G9-inner 正是用它排除机械族；而 Vandermonde 只给出 $S^{2.3}$。

### 11.3 子集与代数结构

* **取子集可以补救，但只是回到分组计数。** 对任意子集 $T$ 都可以做 Vandermonde。取 $T$ 为共享长 $\ell$ 前缀的一组点，就得到 $L\gtrsim|T|\,2^\ell$，即 G9-inner 的式 (3)；取两点则是单对界。最优子集的 Vandermonde 就等于分组计数，全集反而最差。
* **$F$ 的根集在 $T$ 下不变**，因此有矩恒等式，在 $3x+q$ 循环上全部精确成立：
$$
\textstyle\sum_{\text{偶}}n=\sum_{\text{奇}}n+qR,\qquad 3\sum_{\text{偶}}n^2=5\sum_{\text{奇}}n^2+6q\sum_{\text{奇}}n+q^2R .
$$
  把 $x=n/q$ 代入后，它们对有理循环同样成立，所以过不了 $3x+q$ 筛子，单独用不能导出矛盾。

### 11.4 判断

Vandermonde 把切口差用乘积联合起来，本质上是单对下界的几何平均，严格弱于单对或分组计数。它真正带来的新东西只有两样：
* Bhargava 因子，也就是互异整数的间距；
* Fekete 常数，也就是超限直径 $L/4$。

两者都只贡献多项式量级。和第 7、8 节合起来看，**对同一组单对下界取任何平均（$L^0$、$L^2$），都不会超过最好的一组**。要越过高熵障碍，所需的信息不能是“单对下界的函数”。

复核：`python -B g9_vandermonde_check.py`，约 1 分钟。

## 12. 矩阵形式 $M\mathbf n=\mathbf b$

复核脚本为 [g9_matrix_check.py](g9_matrix_check.py)。令 $(P\mathbf n)_i=n_{i+1}$，$H=\operatorname{diag}(b_i)$。由于 $3^{b}=1+2b$，循环条件就是
$$
M\mathbf n=\mathbf b,\qquad M=2P-I-2H=2P-\Lambda,\quad \Lambda=\operatorname{diag}(3^{b_i}).
$$
这个方程有三层：线性层、算术层和非线性层。

### 12.1 线性层（对 $q$ 齐次）

* **行列式。** $|\det M|=|D|$。因为 $\det(\Lambda-xP)=\prod\lambda_i-x^S$，代入 $x=2$ 即得。
* **伴随矩阵就是闭游走。** 整数行向量 $\tilde y_j=2^j3^{R-b_0-r'_j}$（$r'_j$ 为 $b_1,\dots,b_j$ 中 1 的个数）满足 $\tilde yM=\pm D\,e_0$，所以它是 $\operatorname{adj}M$ 的第 0 行。由此 $n_0=\langle\tilde y,\mathbf b\rangle/D=c/D$，这就是 Cramer 法则，也是 [G9-wedge](G9-wedge.md) 的 $R$ 维形式在 $S$ 维的版本（消去偶位置即回到 $R$ 维）。
* **规范变换与谱。** 令 $g_t=3^{\,r_t-Rt/S}$，$G=\operatorname{diag}(g_t)$，$\mu=2\cdot3^{-R/S}=e^{\Delta/S}$。则
$$
G^{-1}(\Lambda^{-1}2P)\,G=\mu P ,
$$
  所以在规范 $\tilde{\mathbf n}=G^{-1}\mathbf n$ 下，方程变成**循环矩阵**方程 $(\mu P-I)\tilde{\mathbf n}=\beta$，其中 $\beta_t=b_t/(3g_t)$。它的特征值是 $\mu\omega^k-1$：
  - $k=0$ 的模态被放大 $1/(\mu-1)\approx S/\Delta$ 倍；
  - 其余模态只被放大约 $S/(2\pi|k|)$ 倍。
  
  这就是 [G10](G10.md) 第 1 节两侧公式的来源。
* **刚性（新的精确形式）。** 由 $(\mu P-I)^{-1}=\sum_{k<S}\mu^kP^k/(e^\Delta-1)$，且 $1\le\mu^k\le e^\Delta$，得
$$
\boxed{\ A\ \le\ \frac{n_t}{g_t}\ \le\ A\,e^\Delta,\qquad A=\frac{1}{e^\Delta-1}\sum_t\frac{b_t}{3g_t}.\ }
$$
  也就是说，循环点在因子 $e^\Delta$ 以内与规范 $g_t=2^{(\log_23)(r_t-Rt/S)}$ 成正比。这是 [G9-inner](G9-inner.md) 式 (1) 的两侧精确版。

### 12.2 算术层

* **Smith 标准形**为 $\operatorname{diag}(1,\dots,1,|D|)$。删去第 0 列和最后一行的子式是 $2^{S-1}$，删去最后一行和最后一列的子式是 $\pm3^{r}$，两者互素。所以 $\operatorname{coker}M\cong\mathbb Z/D$，它由闭游走函数 $\varphi(\mathbf v)=\langle\tilde y,\mathbf v\rangle\bmod D$ 实现，即第 9.3 节的游走。
* **整数循环** $\Leftrightarrow\mathbf b\in M\mathbb Z^S\Leftrightarrow\varphi(\mathbf b)=0\Leftrightarrow D\mid c$。
* **奇数形式。** 由 $M\mathbf 1=\mathbf 1-2\mathbf b$，向量 $\mathbf u=2\mathbf n+\mathbf 1$ 满足 $M\mathbf u=\mathbf 1$，即 $2u_{i+1}=3^{b_i}u_i+1$。所以 $D\mid c\Leftrightarrow\mathbf 1\in M\mathbb Z^S$。这时条件只剩“全 1 向量落在像格里”，而矩阵 $M$ 由串决定。

### 12.3 非线性层

$M$ 依赖于 $\mathbf b$，而 $\mathbf b=\mathbf n\bmod2$。所以循环就是不动点方程 $\mathbf n=M(\mathbf n\bmod2)^{-1}(\mathbf n\bmod2)$。这一层是 2 进自洽性。对有理循环 $x=n/q$（$q$ 为奇数），$\mathbf b\equiv\mathbf x\bmod2$ 在 $\mathbb Z_{(2)}$ 中照样成立，所以它也过不了 $3x+q$ 筛子（$3x+q$ 时为 $M\mathbf n=q\mathbf b$、$M(2\mathbf n+q\mathbf 1)=q\mathbf 1$）。

### 12.4 数据

* 300 个随机串（$S\le28$，其中 $S\le14$ 的另算 Smith 标准形），以及 344 个 $3x+q$ 循环（$q\le201$，$S\le60$）。以下各项全部精确成立：$|\det M|=|D|$、Smith 标准形、$\tilde yM=\pm De_0$、$M\mathbf n=\mathbf b$、$M\mathbf u=\mathbf 1$、刚性区间（60 位精度）。
* 刚性的紧度：$\log(\max_t/\min_t\,n_t/g_t)\,/\,\Delta$ 的中位数为 0.43，最大 0.86。区间 $[A,Ae^\Delta]$ 没有浪费太多。

### 12.5 判断

$M\mathbf n=\mathbf b$ 把前面各节统一了起来：
* 行列式、伴随矩阵就是 $D$ 和 Cramer 法则（G9-wedge）；
* 余核 $\mathbb Z/D$ 与闭游走就是第 9 节；
* 规范变换下的循环矩阵谱就是 G10 的公式，而刚性区间是 G9-inner 式 (1) 的精确版。

三层中，线性层对 $q$ 齐次，非线性层是 2 进的，两者都过不了 $3x+q$ 筛子。能区分整数循环的只有算术层 $\mathbf 1\in M\mathbb Z^S$，它就是 $D\mid c$。所以这个形式本身不产生新约束。

规范循环矩阵这个视角的作用是把 G10 的公式和 G9-inner 的式 (1) 做成精确的两侧版本。要注意，刚性条件“$n_t/n_u$ 在 $e^{\pm\Delta}$ 以内等于 $3^{a}/2^{k}$”（$a$、$k$ 为两切口间的 1 的个数与步数）只是说 $+1$ 项累计的贡献不超过 $e^\Delta$ 倍。它与动力学 $n_{u+k}=(3^an_u+c')/2^k$ 等价，**不是**新的丢番图信息。

复核：`python -B g9_matrix_check.py`，约 1 分钟。

## 13. 谱理论与整数格的结合

复核脚本为 [g9_spectral_lattice_check.py](g9_spectral_lattice_check.py)。沿用第 12 节的记号：$M=2P-\Lambda$，规范 $g_t=3^{r_t-Rt/S}$，$\mu=e^{\Delta/S}$，$Q_t=2^{-t}3^{r_t}$。

### 13.1 两个规范：实的近零向量与 $D$ 进的零向量

在不同的位上看 $M$：

| 位 | 右（近）零向量 | 左（近）零向量 | “特征值” |
|---|---|---|---|
| $\mathbb R$ | $g_t=Q_t\,\mu^t$（把 $Q_t$ 看成实数 $3^{r_t}/2^t$） | $1/(\lambda_tg_t)$ | $M g=(\mu-1)\Lambda g$，$\mu-1\approx\Delta/S$ |
| $\mathbb Q_p$，$p^e\,\|\,D$ | $Q_t\bmod p^e$ | 闭游走 $\tilde y$ | $MQ\equiv0$，$\tilde yM\equiv0$，恰好为 0 |
| $\mathbb Q_2$，$\mathbb Q_3$ | 无 | 无 | $\det M=\pm D$ 与 6 互素，$M$ 在这两处可逆 |

两者是同一个向量的两种实现：在 $\mathbb Z/D$ 中有 $2^S\equiv3^R$，所以 $Q$ 恰好闭合；在 $\mathbb R$ 中闭合差一个因子 $e^\Delta$，于是每步用 $\mu=e^{\Delta/S}$ 补偿，得到 $g$。**实的“小特征值” $\mu-1$ 和 $D$ 进的“零特征值”来自同一个多项式 $\mu^S=2^S3^{-R}$。**

### 13.2 一维坍缩：Smith 形与谱对齐

* **格的一侧：** Smith 形为 $\operatorname{diag}(1,\dots,1,|D|)$，余核是循环群 $\mathbb Z/D$。
* **谱的一侧：** 只有一个模态是小的（$\mu-1$），其余 $S-1$ 个模态 $\mu\omega^k-1$ 都是非退化的。

两侧对齐，并由同一个左向量 $\tilde y$ 配对。精确地说，对固定串的 $M$ 与**任意**整数向量 $v$，
$$
\boxed{\ M^{-1}v\equiv\langle\tilde y,v\rangle\cdot\xi\pmod{\mathbb Z^S},\qquad D\xi_t\equiv Q_t\cdot D\xi_0\pmod D .\ }
$$
也就是说，$M^{-1}v$ 的分数部分只取决于一个数 $\langle\tilde y,v\rangle\bmod D$，方向总是 $D$ 进零向量 $Q$。取 $v=\mathbf b$ 时，这个数就是 $c$（差一个单位），所以：
* **实的一侧：** $c$ 决定大小，$n_t\in[Ag_t,Ag_te^\Delta]$；
* **格的一侧：** $c$ 决定整数性，$D\mid c$。

其余 $S-1$ 维既不放大也不带算术条件。**谱与格结合后，整个问题坍缩为一个整数 $c(\mathbf b)$：它的实大小由近零模态给出，它模 $D$ 的余数由同一个模态的 $D$ 进版本给出。**（200 个随机串，每个 5 个随机 $v$，全部成立。）

### 13.3 非正规性：真正的放大由跨度 $W$ 控制

$M$ 不是正规矩阵，因为 $M=\Lambda G(\mu P-I)G^{-1}$，而 $G$ 的条件数是 $g_{\max}/g_{\min}=3^{W}$（$W$ 为深度 $r_t-Rt/S$ 的跨度）。所以最小奇异值远小于特征值给出的值：

| $S$ | 串 | $\sigma_{\min}/[(\mu-1)\lvert\Lambda g\rvert/\lvert g\rvert]$ | $\sigma_2\cdot S$ |
|---|---|---|---|
| 100 | 随机 | 0.066 | 3.4 |
| 400 | 随机 | $1.4\times10^{-4}$ | 0.97 |
| 100–400 | 机械 | 0.824（恒定） | 约 10 |

拟合 60 个随机串得 $\log\bigl(\sigma_{\min}/(\mu-1)\bigr)\approx-0.80\,W\ln3+2.5$。机械串的 $W$ 有界，所以 $M$ 近乎正规，谱隙约为 $2\pi/S$ 量级。这说明 [G10](G10.md) 中 $\pi_{\max}$（即 $W$）的作用就是 $M$ 的非正规性。需要注意：对串自身的 $\mathbf b$，各分量是相干的，第 12.1 节的刚性区间 $[A,Ae^\Delta]$ 仍然精确成立；伪谱的放大只出现在“最坏的右端项”上。

### 13.4 余核的特征：Fourier 与计数

余核 $\mathbb Z/D$ 的特征给出精确的计数公式：
$$
N_0(S,R)=\#\{\mathbf b:D\mid c\}=\frac1D\sum_{k\bmod D}T_k,\qquad T_k=\sum_{\mathbf b}e\!\left(\frac{k\,c(\mathbf b)}{D}\right).
$$
其中 $T_0=\binom SR$ 就是启发式的主项 $\binom SR/D$。$T_k$ 是 $(t,r)$ 格点游走上的转移算子乘积，所以这里又是谱理论，只不过是特征扭曲的转移算子的谱。

$S\le20$、$S/R$ 接近 $\log_23$ 的 12 组数据：

| 量 | 结果 |
|---|---|
| Parseval 与反演公式 | 全部精确成立，且 $N_0=0$ |
| $\max_{k\ne0}\lvert T_k\rvert/\binom SR$ | 0.17–0.41，没有偏大的特征 |
| $\mathrm{rms}_{k\ne0}\lvert T_k\rvert/\sqrt{\binom SR}$ | 0.85–1.00，正好是平方根抵消，与随机一致 |

**局限。** 要证明 $N_0=0$，需要 $\sum_{k\ne0}T_k=-\binom SR$ **精确**成立：这是 $D-1$ 个大小约 $\sqrt{\binom SR}$ 的项相消到小于 $D$ 的精度。任何绝对值上界（大筛法、Parseval）最多给出 $N_0\le\binom SR/D+O\bigl(\sqrt{\binom SR}\bigr)$，而 $\sqrt{\binom SR}\gg1$，所以不能把计数压到 0。特征和路线因此只能证明“很少”，不能证明“没有”。这与 [G9-witness](G9-witness.md) 中普遍见证稀少的结论是同一件事。

### 13.5 判断

* **结合是精确的。** 实的近零向量与 $D$ 进的零向量是同一个 $Q$，Smith 形与谱都坍缩到一维，并由同一个 $\tilde y$ 配对。整个问题就是“一个整数 $c$ 的大小与它模 $D$ 的余数”。
* **非正规性是新看到的现象。** 真实的放大是 $(\mu-1)^{-1}3^{0.8W}$，而不是 $S/\Delta$；跨度 $W$ 正是 G10 中 $\pi_{\max}$ 的来源。
* **特征和给出精确的计数公式，但只能证明“稀少”。** 对 G9 本身（$N_0=0$），需要精确相消，任何谱半径或大筛估计都做不到。
* 所以，“谱 + 格”能把问题压缩到一维，并解释 $\Delta$、$W$、$D$ 各自的角色，但**不能单独越过**第 10 节所说的障碍。唯一剩下的自由度是 $c(\mathbf b)\bmod D$ 在串族上的分布，而它在数据上与随机无法区分。

复核：`python -B g9_spectral_lattice_check.py`，约 1 分钟。
