# 用对数逼近构造二阶差：全周期抵消与窄带定理

沿用 [E₂ 笔记](e2_theory.md) 的 $x_t,c_t,D,F$ 及窗口记号。以下给出纸笔推导，有限表和数值不等式由 [verify_log_e2.py](verify_log_e2.py) 用有理数核对。对数均为自然对数。

## 结论

后续见[允许变号时的二阶差下界](signed_lower.md)，其中给出两层条件下的绝对值和下界及零点与负段的联合约束。

**Lean 入口。** [G2LogE2Cycle.lean](../../CollatzLean/G2LogE2Cycle.lean) 的 `Collatz.G2LogE2.no_narrow_cycle` 直接使用项目的 `T` 和 `oddCount`。在项目根目录运行 `lake build CollatzLean.G2LogE2Cycle`。形式化的具体参数结论只需检查 $0\le t<S$ 的带宽，无须假设最小周期。一般定理仍需短移位改变奇偶串。

取含 0、1 的本原循环字，$\beta=R/S\in(1/2,2/3)$，$\Lambda=S\log2-R\log3>0$。定义
$$h_t=\sum_{j=0}^{t-1}w_j-\beta t,\qquad W=\max h_t-\min h_t.$$
$W$ 是全宽。取 $1\le p<S,\ q'\ge0$，令
$$\ell=q'\log3-p\log2,\qquad \eta=q'-p\beta,\qquad U=\max(|\ell|,|\ell+\Lambda|).$$

**窄带定理。** 如果
$$\boxed{W+2|\eta|<1+\beta,\qquad
\frac{S(e^U-1)^2}{4\Lambda}<\frac{15}{23}e^{-\Lambda-2|\ell|},}$$
则这个单独的窗口已有某处 $0<F(\widetilde D_2(t))<1$。于是包含它的窗口族满足 $E_2<D$，排除整数循环。

**项目中的具体应用。** 取项目称为“首个幸存类”的参数
$$(S,R)=3(114208327604,72057431991)=3(a,b),$$
选短补伙伴 $(p,q')=(10439860591,6586818670)$。它满足 $aq'-bp=-1$，属于 mc，也属于 all。此时

| 量 | 近似值 |
|---|---:|
| $\Lambda$ | $1.65326703\cdot10^{-11}$ |
| $\ell$ | $-1.01231253\cdot10^{-11}$ |
| 数值条件左边 | $0.530940$ |
| 数值条件右边 | $0.652174$ |

脚本以严格有理界验证左边小于 $0.54$，右边大于 $0.65$。因此该类若有本原整数循环，必有
$$\boxed{W\ge 1+(b-2)/a=1.6309297535539455\ldots}$$
特别地，所有能平移到 $|h_t|\le0.8$ 的字均被排除。这里只要求高度带宽，不需要对 $x_{\min}$ 另加假设。反过来，单有 $x_{\min}$ 的下界尚未推出所需带宽。

## 1. 为什么对数逼近能反过来用

设 $z_t=\widetilde D_2(t)$，令
$$u_t=\log(1+w_t/(3x_t)),\qquad A_t=\sum_{j=0}^{p-1}u_{t+j}.$$
单步取对数并绕圈求和给出 $\sum_t u_t=\Lambda$，所以 $0\le A_t\le\Lambda$。令
$$a_t=3^{q'-N_t(p)}x_{t+p}/x_t=e^{\ell+A_t}.$$
于是 $z_t/x_t=1-2a_t+a_ta_{t+p}$。逐点有一阶波动 $a_{t+p}-a_t$，沿整圈求和它恰好消失：
$$\boxed{\sum_t\frac{z_t}{x_t}=\sum_t(a_t-1)(a_{t+p}-1).}$$
右边绝对值至多 $S(e^U-1)^2$。这一步对任何字成立，无须随机性或独立性。选窗口的依据是
$$\ell=\eta\log3-(p/S)\Lambda.$$
短补伙伴同时让 $\eta$ 和 $\ell$ 很小。直接取整个周期会退化成零差，取非平行的伙伴则保留检验能力。

另有一个合适的比较尺度。单步递推给出
$$\sum_t\frac1{x_t}=\sum_t\left(\frac2{x_t}-\frac1{x_{t+1}}\right)
=\sum_{w_t=1}\frac{4x_t+2}{x_t(3x_t+1)}
>4\sum_{w_t=1}\log(1+1/(3x_t))=4\Lambda.$$
最后用 $(4x+2)/(3x+1)>4/3$ 和 $\log(1+y)<y$。剩下的任务是防止左边的有符号二阶差彼此抵消。

## 2. 窄带把临界间距压到三步以内

称 $t$ 临界当且仅当 $N_t(p)=N_{t+p}(p)=q'$。观察
$$h_t,\quad h_{t+p}-\eta,\quad h_{t+2p}-2\eta.$$
三数两两相差整数，全相等恰好对应临界。所有这样的数都在同一个长度 $W+2|\eta|$ 的区间内。非临界时，区间内至少有两个不同的同余点，因此其公共小数部分落在圆周上一段长度小于 $\beta$ 的固定弧内（区间长度小于 1 时没有非临界点）。

连续三个时刻的小数部分是 $0,-\beta,-2\beta$ 的平移。三段圆周间隔为 $1-\beta,1-\beta,2\beta-1$，最大为 $1-\beta$。覆盖三点的弧至少长 $\beta$，所以每三个时刻至少有一个临界点。

设相邻临界点相距 $m$，从 $t,t+p,t+2p$ 读出的三个长度 $m$ 的块为 $U_0,U_1,U_2$。它们含相同个数 $v$ 的 1，且没有长度介于 1 与 $m-1$ 的前缀使三者计数相同。故只需考虑
$$(m,v)=(1,0),(1,1),(2,1),(3,2).$$
这里排除了 $(3,1)$，因为它必须同时含块 100 和 001，才能在第一、二步均非临界。三条调整后高度从同一值起步，100 第一步升到相对高度 $1-\beta$，001 第二步降到 $-2\beta$，所需全宽至少 $1+\beta$。

## 3. 假设没有捕获，证明临界值全同号且非零

临界位置的 $z_t=x_t-2x_{t+p}+x_{t+2p}$ 分母与 6 互素。假设整个窗口未捕获，则非零临界值满足 $|z_t|\ge1$。若两端位 $w_t=w_{t+2p}$，由 $x_t\equiv w_t\bmod2$ 进一步有 $|z_t|\ge2$。

记 $\Delta f=f_0-2f_1+f_2$，块常数 $c(U)$ 由 $2^m x_{\rm end}=3^v x_{\rm start}+c(U)$ 定义。于是
$$2^m z_{t+m}=3^v z_t+\Delta c.$$

- $m=1$ 时 $\Delta c=0$。$m=2$ 时块常数为 $1,2$，故 $|\Delta c|\le2$。$m=3,v=2$ 时块常数为 $5,7,10$，故 $|\Delta c|\le10$。三种情况均有 $|\Delta c|<2^m+3^v$，排除非零异号。
- 从非零进入零要求 $|\Delta c|\ge3^v$ 且 $3^v\mid\Delta c$，因为 $z_t$ 分母与 3 互素。唯一需要检查的是 $m=3$ 时的 $\pm9$，从 $5,7,10$ 取二阶差得不到这两个数。
- 若所有临界值为零，则每段 $\Delta c=0$。上述各常数集均无非平凡三项等差数列，且同一组内块常数互异，故每段三个块相同，推出 $w_t=w_{t+p}$ 处处成立，违反本原性。

绕圈可知所有临界值非零且有相同符号 $\sigma$。这一论证不预设 $G=D$。

## 4. 将临界点的下界推广到整段

对 $0\le j\le m$，令 $n_i(j)$ 为块 $U_i$ 前 $j$ 位的 1 数，定义
$$d_i(j)=2^j3^{-n_i(j)},\quad B_i(j)=\frac13\sum_{s<j}d_i(s)U_i[s],\quad
\bar d(j)=\frac13\sum_i d_i(j).$$
写 $X_i=x_{t+ip}$。直接迭代得 $x_{t+ip+j}=(X_i+B_i(j))/d_i(j)$。从临界点起步，窗口修正因子正好消去三条轨道不同的乘数，故
$$\frac{\sigma z_{t+j}}{x_{t+j}}
=\frac{k+\sigma\Delta B(j)}{X_0+B_0(j)},\qquad k=|z_t|.$$
由两端的下界，
$$k\ge k_*=\max\left(1+[U_0[0]=U_2[0]],\ \bar d(m)-\sigma\Delta B(m)\right).$$
对每个允许的有序三元组代入 $k_*$，得到 $k_*+\sigma\Delta B(j)>0$，且下表给出
$$\frac{\sum_{0\le j<m}(k_*+\sigma\Delta B(j))}{\sum_{0\le j<m}\bar d(j)}$$
的最小值。分子随 $k$ 增大，故仍可用于实际的 $k$。

| $(m,v)$ | 三元组数 | $\sigma=+1$ | $\sigma=-1$ |
|---|---:|---:|---:|
| $(1,0)$ | 1 | 2 | 2 |
| $(1,1)$ | 1 | 2 | 2 |
| $(2,1)$ | 6 | $15/19$ | $15/23$ |
| $(3,2)$ | 12 | $69/85$ | $75/97$ |

例如 $(01,01,10)$ 取负号，$\Delta B(1)=1/3,\Delta B(2)=-1/3$，$k_*=1$，比值为 $(1+2/3)/(1+14/9)=15/23$。完整枚举见脚本的 verify_blocks。

由 $X_0+B_0(j)=X_0\exp(\sum_{s<j}u_{t+s})\le X_0 e^\Lambda$，以及临界性给出的 $X_i\ge X_0e^{-2|\ell|}$，有
$$\sum_{j<m}\frac{\sigma z_{t+j}}{x_{t+j}}
\ge\frac{15e^{-\Lambda}}{23X_0}\sum_{j<m}\bar d(j),\qquad
\sum_{j<m}\frac13\sum_{i=0}^2\frac1{x_{t+ip+j}}
\le\frac{e^{2|\ell|}}{X_0}\sum_{j<m}\bar d(j).$$
对全部临界间隔求和，右侧比较用的三条移位各自覆盖全圈一次。因此
$$\left|\sum_t z_t/x_t\right|\ge\frac{15}{23}e^{-\Lambda-2|\ell|}\sum_t1/x_t
>4\Lambda\frac{15}{23}e^{-\Lambda-2|\ell|}.$$
与第 1 节上界矛盾。证毕。

## 5. 复核与边界

### Lean 证明对应关系

以下定理除最终轨道入口外均在 `Collatz.G2LogE2.Orbit` 下。

| 证明内容 | 文件和定理 |
|---|---|
| 归一化二阶差、周期抵消、平方上界、倒数和 | [G2LogE2](../../CollatzLean/G2LogE2.lean) 的 `sum_identity`、`sum_upper`、`reciprocal` |
| 短补伙伴的有理数区间证书 | [G2LogE2Cert](../../CollatzLean/G2LogE2Cert.lean) 的 `short_cert` |
| 三步内遇到临界点、全周期串接 | [G2LogE2Band](../../CollatzLean/G2LogE2Band.lean) 的 `three` 和 [G2LogE2Chain](../../CollatzLean/G2LogE2Chain.lean) 的 `no_chain` |
| 仿射坐标与局部下界 | [G2LogE2Affine](../../CollatzLean/G2LogE2Affine.lean) 的 `z_slide`、`table_cost` |
| 短块分类与有限表 | [G2LogE2Rows](../../CollatzLean/G2LogE2Rows.lean) 的 `three_count` 和 [G2LogE2Table](../../CollatzLean/G2LogE2Table.lean) 的 `checks` |
| 零点、符号与一般排除 | [G2LogE2Narrow](../../CollatzLean/G2LogE2Narrow.lean) 的 `transfer`、`nonzero`、`narrow_capture` |
| 指定参数的捕获证书 | [G2LogE2Hit](../../CollatzLean/G2LogE2Hit.lean) 的 `short_hit`、`short_not_integer` |

Lean 直接证明存在临界点，其非零整数 $z=d\widetilde D_2$ 的每个与 6 互素的正因子均小于 $d$。取公共分母 $d=D$，即得到 $F(Z_2)<D$ 的见证。取 $d=1$，因子 1 立即给出矛盾。有限表采用更简单的下界 $1+[U_0[0]=U_2[0]]$，直接核验统一常数 $15/23$，不依赖 Python 输出。数值部分证明 $S(e^U-1)^2<0.65\cdot4\Lambda$ 和 $0.65\le(15/23)e^{-\Lambda-2|\ell|}$，已足够推出结论。

### Python 独立复核

在本目录运行 `python -B verify_log_e2.py`。对数由 $\log x=2\operatorname{atanh}((x-1)/(x+1))$ 的前 60 项和几何尾界夹住，指数用 $e^U\le1/(1-U)$ 与 $e^{-x}\ge1-x$。浮点数只用于展示。脚本核验有限表及数值条件，没有枚举巨大候选类。

**仍待解决。** 数值条件与带宽条件各有作用。对数逼近只控制有符号和，带宽控制符号。宽度达到 $1+\beta-2|\eta|$ 后，三步单 1 块、四步及更长间隔需要重新处理。尤其 $(100,001,100)$ 给出 $\Delta c=-6$，允许 $z_t=2$ 进入零，故不能直接延用第 3 节。该局部例子本身不证明存在全局循环。
