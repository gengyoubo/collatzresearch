# 实数尺度、局部数位与分母素因子的跨层恒等式（理论篇）

2026-12-24。记号沿用 [carry_energy.md](../三层纤维积重组/carry_energy.md) 与 [局部相位变化率下界/theory.md](../局部相位变化率下界/theory.md)：字 $w$ 长 $S$、含 $K$ 个 1，$N_t=\sum_{i<t}w_i$，$D=2^S-3^K$，$c=c(w)=\sum_{w_t=1}2^t3^{K-1-N_t}$，$x_t=c_t/D$，$G=\gcd(D,c)$，$Q=D/G$；$n_t=r_t+6k_t$ 为局部类提升，$6e_t=a_tn_t+w_t-2n_{t+1}$，$U_t=Q(n_t-x_t)/6$。非互素类写 $(S,K)=m(a,b)$，$\gcd(a,b)=1$，$P=\Phi_1=2^a-3^b$，$D=\prod_{d\mid m}\Phi_d(2^a,3^b)$（$m=3$ 时 $D=P\cdot Q_3$）。取 $u,v$ 使 $ub-va=1$。

脚本在 `C:\Users\gengy\AppData\Local\Temp\claude\s\282334157074\scratchpad\crosslayer_theory\`（t1.py、t2.py、t3.py），未改动用户其他文件。本轮没有做联网检索，也没有 Lean 形式化。标签：【证】纸笔证明，【算】精确整数计算，【启】启发，【猜】猜想。

**总结论（先说）。**
1. 【证】存在一条真正同时含三层的恒等式，即"高度多项式在两个位上取值"。它可以推广到非互素类，并按窗口做离散 Fourier 分解。结论是：**$c\bmod P$ 只依赖奇步高度的多重集**（零频分量），$c\bmod\Phi_{d>1}$ 依赖按窗口指标扭转的 $d$ 次单位根分量。$\Phi_1$ 盲性因此有了一个结构上的解释：窗口间比较、循环平均都只是非零频分量，$P$ 部分是零频分量，而实数预测量 $A$ 恰好是同一个零频多项式的阿基米德取值。互素情形的"同一多项式"形式项目里已有（README 中 `AlgebraBridge`/`BlockSum` 的归一化形式），新内容是非互素的 CRT 分解和由它推出的不变性。
2. 【证】$G=\gcd\big(D,\ \sum_te_t2^t3^{K-N_{t+1}}\big)$。$G$ 完全由缺陷序列决定，而缺陷来自实数舍入与奇偶位。$P$ 部分就是缺陷序列的不扭转 $\lambda_P$ 变换，这推广了 carry_energy §4 中 $\mathcal H=2$ 的公式。另有奇偶恒等式 $U_t\equiv e_t\equiv k_t+g_t\pmod2$。
3. 【证】三位刻画：当 $x_0<\min(2^S,3^K)$ 时，整数循环 $\iff$ 2 进最小剩余 $R_2$ 与 3 进最小剩余 $R_3$ 作为整数相等。一般地有 $D(R_2-R_3)=G(2^Sm_2-3^Km_3)$。
4. 【证】否定结果：乘积公式中 $p\mid D$ 的贡献逐项或伸缩为 0；Legendre/Kummer 型数位和恒等式是上边缘（伸缩和）；迹恒等式 $6E=c-Dn_0$ 只是改写；$\mathbb Q(3^{1/a})$ 中的 Liouville/Mahler 不等式因 $P^{1/a}\to2$ 而只给出 $\|F\|_2\gtrsim2$ 这样的平凡条件；Dedekind 和只在 Christoffel 字的实数层出现，它的互反律交换的是 2 进坐标 $t$ 与 3 进坐标 $N$，不触及 $P$。
5. 以上恒等式对一切字成立，因此本身不含循环信息。它们的价值在于给出"谁看见什么"的精确字典，并指出打破 $\Phi_1$ 盲性**必须**使用零频量 $H_w(\lambda_P)$，也就是不经窗口差分的整周期、带 $P$ 算术的量。

---

## 问题 1：迹恒等式与 $U$ 递推的加权和是三层恒等式还是改写？

### Takeaway
【证】主恒等式 $6\sum_te_t2^t3^{K-N_{t+1}}=c-Dn_0$ 对任意整数序列 $n_t$ 成立（伸缩和），所以它只是 $c=Dx_0$ 的改写。但它推出两个有用推论：$G=\gcd(D,E)$，以及 $U_t\equiv e_t\pmod2$。

### Cited Findings
- $2U_{t+1}=a_tU_t-Qe_t$，$\gcd(U_t,Q)=1$；$\mathcal H=2$ 时 $G=\gcd(D,2^k-3^m)$ — [carry_energy.md §1、§4](../三层纤维积重组/carry_energy.md)
- 奇偶恒等式 $e_t\equiv k_t+g_t\pmod2$ — [局部相位变化率下界/theory.md 问题 3](../局部相位变化率下界/theory.md)

### Inferences
- 【证】**主恒等式。** 用 $2^t3^{K-N_{t+1}}$ 乘 $6e_t=a_tn_t+w_t-2n_{t+1}$。由于 $a_t3^{K-N_{t+1}}=3^{K-N_t}$，各项伸缩，得
  $$6E:=6\sum_{t}e_t\,2^t3^{K-N_{t+1}}=c-Dn_0 .$$
  它对任何整数提升都成立，所以是改写。代入 $c=Dx_0$ 得 $E=-GU_0$。
- 【证】**$G$ 由缺陷决定。** 因 $\gcd(U_0,Q)=1$，有 $\gcd(D,E)=G\gcd(Q,U_0)=G$，即
  $$\boxed{G=\gcd\Big(D,\ \sum_te_t2^t3^{K-N_{t+1}}\Big).}$$
  缺陷 $e_t$ 由实数舍入（$L_t$ 的最近点）和局部奇偶位决定，分母信息由 $D$ 的素因子读出，所以这是三层同时出现的恒等式。$\mathcal H=2$（两处 $\pm1$）时它退化为 carry_energy §4 的 $G=\gcd(D,2^k-3^m)$。【算】在 $S\le14$、$D>0$ 的全部 26419 个字上（使用离真实 $x_t$ 最近的局部提升）失败 0 次。
- 【证】**奇偶恒等式。** $a_tU_t-Qe_t$ 是偶数，而 $a_t$、$Q$ 都是奇数，故 $U_t\equiv e_t\pmod2$。结合前篇，
  $$U_t\equiv e_t\equiv k_t+g_t\pmod 2 .$$
  左边 $U_t=Q(n_t-x_t)/6$ 是"分母×实数距离"，右边是局部奇偶位。【算】26419 个字失败 0 次。整数循环上 $U\equiv0$、$e\equiv0$，两边都为 0，所以它不含循环信息。
- 【证】**按位读取。** $E\bmod2^j$ 只依赖 $e_0,\dots,e_{j-1}$，这就是 2 进数位的陈述，没有新内容。

### Gaps
- 未研究 $E$ 的 3 进展开（权 $3^{K-N_{t+1}}$）能否给出关于 $e$ 的独立约束。按对称性推测它同样只是改写。

---

## 问题 2：高度多项式在两个位上取值；窗口 DFT 与 $\Phi_1$ 盲性（核心）

### Takeaway
【证】设 $\varphi_t=bt-aN_t$（缩放整数高度，$h_t=-\varphi_t/a$），$\chi(s,k)=2^s3^{-k}$。每个点都可唯一写成 $(t,N)=\varphi(u,v)+\psi(a,b)$，其中 $\psi_t=(t-u\varphi_t)/a\in\mathbb Z$。于是对任意与 6 互素的模 $M\mid D$，
$$c\equiv3^{K-1}\sum_{w_t=1}\lambda^{\varphi_t}\zeta^{\psi_t}\pmod M,\qquad\lambda=2^u3^{-v},\ \zeta=2^a3^{-b}.$$
模 $P$ 时 $\zeta\equiv1$，因此
$$\boxed{c\equiv3^{K-1}H_w(\lambda_P)\pmod P,\qquad H_w(z)=\sum_{w_t=1}z^{\varphi_t},\qquad \lambda_P^a\equiv3,\ \lambda_P^b\equiv2 .}$$
实数位上则有精确等式 $A=\sum_{w_t=1}3^{-h_t}=H_w(3^{1/a})$。**$P$ 部分与实数预测量的主项是同一个整系数多项式在两个"$a$ 次根号 3"上的取值**：一个是实根 $3^{1/a}$，一个是 $\mathbb Z/P$ 中的 $\lambda_P$。模 $\Phi_d$（$d>1$）时 $\zeta$ 是 $d$ 次本原单位根，看见的是窗口指标 $\psi$ 的 $d$ 阶 Fourier 分量。

### Cited Findings
- 互素情形已有：$\mathbb Z[X]/(X^R-2,X^S-3)\cong\mathbb Z/D$；实数里 $N_w=3^R\sum\rho^j\theta^{e_j}$，模 $D$ 时 $\rho\equiv1$，$e_j$ 为闭合游走 — [README 代数桥梁、BlockSum 条目](../../README.md)
- 机械字闭式 $c(x-1)=x^{\cdots}$，从而 $\gcd(c,D)=1$（CI 已通过） — [README，`ChristoffelClosedForm.lean`](../../README.md)
- $\Phi_1$ 盲性定理：循环平均强迫变号的线性比较必有 $\Phi_1\mid M_L$；分母规则 — [格距联合不等式.md](../../../reports/格距联合不等式.md)
- 3x+13 循环：$S=24,K=15$，$D=13\cdot186793$，$Q_3\mid c$、$13\nmid c$ — [保留加一信息的 GCD 运算.md](../../../reports/保留加一信息的%20GCD%20运算.md)
- $L_t/H_t$ 的公式只含 $A$ 与一阶矩 $M_t$ — [carry_energy.md §2](../三层纤维积重组/carry_energy.md)

### Inferences
- 【证】**分解。** $\varphi(s,k)=sb-ka$ 与 $\psi(s,k)=uk-vs$ 是 $\mathbb Z^2$ 关于基 $(u,v),(a,b)$ 的坐标（行列式 $ub-va=1$），所以 $\chi(t,N)=\chi(u,v)^{\varphi}\chi(a,b)^{\psi}=\lambda^{\varphi}\zeta^{\psi}$ 在任何使 2、3 可逆的环中恒成立。$\zeta^m=\chi(S,K)=2^S3^{-K}\equiv1\pmod D$，且 $\zeta\equiv1\pmod P$。在 $\mathbb Z/P$ 中，$\lambda^a=2^{ua}3^{-va}\equiv3^{ub-va}=3$，$\lambda^b\equiv2$。
- 【算】t1.py：$(a,b)\in\{(5,3),(8,5),(7,4),(12,7),(13,8),(11,7)\}$，$m=1,2,3$，每组 300 个随机字，全模 $D$ 的扭转公式与模 $P$ 的不扭转公式**失败均为 0**；$D<0$ 的 $(11,7)$ 也成立。
- 【证】**零频不变性（新）。** 由上式，**$c\bmod P$ 只依赖奇步高度多重集 $\{\varphi_t:w_t=1\}$**；凡保持该多重集的重排（例如每窗恰含 $b$ 个 1 时任意置换窗口）都不改变 $c\bmod P$。进一步用 $\lambda^a\equiv3$ 折叠，$c\equiv3^{K-1}F(\lambda_P)$，其中 $F(z)=\sum_{r<a}f_rz^r$，$f_r=\sum_{w_t=1,\ \varphi_t\equiv r\ (a)}3^{(\varphi_t-r)/a}$。$W\le2$ 时 $f_r\in[0,27]$。于是 $P\mid c$ 等价于"系数在 $[0,27]$ 内的向量 $f$ 落在 $\mathbb Z^a$ 中一个指数为 $P$ 的格里"。
- 【算】t3.py 穷举验证不变性：$(8,5,2)$ 的 8008 个字分成 5096 个高度多重集类，$(5,3,3)$ 的 5005 个字分成 2000 类，$(7,4,2)$ 的 3003 个字分成 1960 类，$(8,5,3)$ 取前 400000 个字分成 170682 类。**每类内 $c\bmod P$ 都取同一个值，违例 0。** $P\mid c$ 的频率分别为 0.082、0.168、0.019、0.0771，对应 $1/P=$ 0.077、0.2、0.021、0.0769。
- 【证】**$\Phi_1$ 盲性的结构解释。** 若 $(s',r')=j(a,b)$，平移比较 $x_{t+s'}-\chi(\cdot)x_t$ 只改变 $\psi$（加 $j$），不改变 $\varphi$。窗口间差分把 $\zeta^\psi$ 换成 $\zeta^\psi(\zeta^j-1)$，而在 $P$ 处 $\zeta^j-1\equiv0$。所以一切窗口差分或循环平均型比较都只落在非零频分量上，这正是格距联合不等式中 $\Phi_1\mid M_L$ 的来源。反过来，看见 $P$ 的唯一途径是零频量 $H_w(\lambda_P)$（或下面问题 3 中缺陷的不扭转变换）。
- 【证】**与实数层同构。** $3^{-h_t}=3^{\varphi_t/a}$，所以 $A=H_w(\theta)$，$\theta=3^{1/a}$，并且精确地有
  $$c=3^{K-1}\sum_{w_t=1}\theta^{\varphi_t}\nu^t,\qquad\nu=2\theta^{-b}=e^{\Lambda/S}.$$
  阿基米德位上的"扭转" $\nu^t$ 是一个接近平凡的特征（偏差为 $\Lambda$），$P$ 位上的扭转是平凡的，$Q_3$ 位上的扭转是三次特征。也就是说，实数预测量的主项 $A$ 与 $P$ 部分是**同一个零频对象**；$A$ 对 $\Lambda$ 的一阶修正 $M_t$ 对应 $\nu^t$ 的一阶展开。
- 【证】**同一 Taylor 展开在 ∞ 与 $\mathfrak p\mid P$ 两处收敛。** 在 $\mathbb Z[\theta,1/6]\subset\mathbb Q(3^{1/a})$ 中令 $\pi=\theta^b-2$。$x^a-3$ 是 Eisenstein 多项式，$N(\pi)=\pm P$，且 $\mathbb Z[\theta,1/6]/(\pi)\cong\mathbb Z/P$（$\theta\mapsto\lambda_P$）。于是 $P\mid c\iff\pi\mid H_w(\theta)$。把 $c=Dx_0$ 写成 $\sum_{w_t=1}\theta^{\varphi_t}(1-\pi\theta^{-b})^t=3x_0\big((1-\pi\theta^{-b})^S-1\big)$，再对 $\pi$ 展开：
  $$\sum_{k\ge0}(-\theta^{-b}\pi)^k\Big[H^{(k)}_w(\theta)-3x_0\tbinom Sk[k\ge1]\Big]=0,\qquad H^{(k)}_w(z)=\sum_{w_t=1}\tbinom tk z^{\varphi_t}.$$
  实数位 $|\pi|_\infty\approx2\Lambda/S$ 极小，截断后就是 $x_0\approx A/(3\Lambda)$ 及其 $M$ 修正。在 $\pi$ 位，零阶项就是整性条件 $H_w(\lambda_P)\equiv0$，一阶项用 $H^{(1)}=M_w$ 与 $H_w(\theta)/\pi$ 的下一位确定 $x_0\bmod P$。这是一个精确的"实数预测量 ↔ $P$ 进整性"对应，但仍然是 $c=Dx_0$ 的改写。
- 【证】**Christoffel 复核。** 对机械字，奇步的 $\varphi$ 取 $b$ 个连续整数，$H(z)(z-1)=z^e(z^b-1)$，模 $P$ 得 $H(\lambda)(\lambda-1)\equiv\lambda^e(2-1)$，是单位。这就是项目中已有的 `ChristoffelClosedForm`，这里作为字典的一致性检查。
- 【算】**障碍族。** 3x+13 最小元 131 的字 `111100111111011011010000`：$c\bmod13=9\ne0$，$c\bmod186793=0$，也就是零频分量非零、三次分量为零。字典准确指出它为什么能通过所有窗口比较判据。−17 循环字 `00011110111`（$D=-139$，互素）满足 $c\equiv0\pmod{139}$，恒等式在 $D<0$ 侧照常成立。5x+1 循环 $\{1,3,8,4,2\}$ 把 3 换成 5 即可（$S=5,K=2,D=7$，$\lambda^5\equiv5$、$\lambda^2\equiv2\pmod7$），本轮未单独跑脚本。

### Gaps
- 零频条件 $f\in\Lambda_P$（指数 $P$ 的格）对 $f\in[0,27]^a$ 而言是概率约 $1/P$ 的事件。字典本身不给出矛盾，需要配合 $Q_3$ 分量与实数尺寸。这三者的联合约束本轮没有推出任何排除。
- 文献上"按窗口的 DFT 把 $\Phi_1$ 与 $\Phi_{d>1}$ 分开"是否已有人写出，本轮未检索。

---

## 问题 3：乘积公式、高度分解与 Mahler 测度

### Takeaway
【证】乘积公式对 $p\mid D$ 完全盲，因为这些位的贡献伸缩为 0。$\mathbb Q(3^{1/a})$ 中的 Liouville/Mahler 不等式是唯一真正把 $P$ 位与阿基米德位连在一起的不等式，但因 $\log P/a\to\log2$，它只要求折叠缺陷向量满足 $\|F\|_2\gtrsim2$，没有新的排除力。

### Cited Findings
- $\Lambda=\sum_{\text{奇}}\log(1+1/(3x_t))$；乘积恒等式 — [README BlockSum 条目](../../README.md)
- $|b_t|<4\times10^{-12}$，即 $\Lambda/S$ 量级极小 — [carry_energy.md §2](../三层纤维积重组/carry_energy.md)

### Inferences
- 【证】**乘积公式盲性。** 由 $3x_t+1=2x_{t+1}$ 且偶步不改变奇素数赋值，对每个 $p\ge5$ 有 $\sum_{w_t=1}[v_p(3x_t+1)-v_p(x_t)]=0$（伸缩）。若 $p\mid Q$，各项本身就是 $0$（$v_p(x_t)\equiv-v_p(Q)$）。因此 $\Lambda=S\log2-K\log3$ 这个"∞ 与 2、3 位"的恒等式中，$p\mid D$ 的位不出现。"$\log$ 高度分解"不含分母信息。
- 【证】**Liouville/Mahler。** 若 $P\mid G$ 而 $Q>1$，则由问题 1、2，折叠缺陷多项式 $F_e$ 满足 $\pi\mid F_e(\theta)$，且实嵌入 $|F_e(\theta)|=O(\Lambda\mathcal H)$ 极小。若 $F_e\ne0$，则 $|N(F_e(\theta))|\ge P\approx2^a\Lambda/3$。对 $j\ne0$ 的共轭用 AM–GM 与 Parseval（次数 $<a$）得
  $$\sum_r F_r^2\,3^{2r/a}\ \ge\ \tfrac{a-1}{a}\Big(\tfrac{P}{|F_e(\theta)|}\Big)^{2/(a-1)}\approx4 .$$
  单个缺陷就可以使左边达到 $9$ 的量级，所以连 $\mathcal H=2$ 也排除不了。【启】原因是 $P$ 部分每个共轭只携带约 1 比特（$P^{1/a}\to2$），与奇偶位的信息量相同。对缺陷序列做阿基米德尺寸论证，至多能得到"约有一个比特不为零"。
- 【证】Cycle 多项式的 Mahler 测度同理：$H_w$ 的系数非负，$|H_w(\zeta^j\theta)|\le A$，范数下界 $P$ 远小于 $A^a$，没有约束。

### Gaps
- 未检验离散几何平均与连续 Mahler 测度之差在 $\theta=3^{1/a}$（非单位圆）上的精确误差；对结论无影响。

---

## 问题 4：Dedekind 和与互反律

### Takeaway
【证/启】Dedekind 和确实是经典的"实数尺度 + 数位 + 分母"三层恒等式，但在本框架里只出现在实数层。对 Christoffel 字，$\sum_tt\varphi_t=a^2\big(s(b,a)+\tfrac{a-1}4\big)$，互反律 $s(b,a)+s(a,b)$ 交换的是时间坐标 $t$（2 进层）与奇步坐标 $N$（3 进层），与 $P$ 无关。舍入残差 $\psi(\theta_t)=U_t/Q$ 沿 $(\mathbb Z/Q)^*$ 中一条长 $S$ 的乘法轨道取锯齿值，并非遍历全部剩余类，因此不构成 $s(h,Q)$，也没有互反律可用。

### Cited Findings
- 前一轮已把 Dedekind 和列为"带符号 gcd"候选，但未找到 Collatz 文献；它沿 Euclid 链计算并对 $h\to-h$ 变号 — [保留加一信息的 GCD 运算.md 文献节](../../../reports/保留加一信息的%20GCD%20运算.md)（转引 [Hall & Huxley 1993](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hallhuxl.pdf)、[arXiv:2206.03214](https://arxiv.org/abs/2206.03214)）
- 零能量支的自相似：$k$ 沿加数为 $g_t$ 的同型映射演化 — [局部相位变化率下界/theory.md](../局部相位变化率下界/theory.md)

### Inferences
- 【证】下 Christoffel 字中 $\varphi_t=bt\bmod a$。由 $s(b,a)=\sum((t/a))((bt/a))$ 以及 $\sum(bt\bmod a)=\sum t$，得 $\sum_{t<a}t\varphi_t=a^2(s(b,a)+(a-1)/4)$。实数预测量中的 $M$ 是指数权版本 $\sum t\,3^{\varphi_t/a}$，属于 Fourier–Dedekind（余切和）型，也有互反律，但同样只在实数层。由于机械字已知 $G=1$，这条线没有新增排除。
- 【证】**能量恒等式是 Dedekind 和推导的类比。** 把 $a_tU_t=2U_{t+1}+Qe_t$ 平方后求和：
  $$\sum_t(a_t^2-4)\psi_t^2=\mathcal H\cdot1+4\sum_te_t\psi_{t+1},\qquad\psi_t=U_t/Q .$$
  这对应经典的 $\sum((r/k))\lfloor hr/k\rfloor\leftrightarrow s(h,k)$。但这里只对轨道求和，不是对全部剩余类求和，所以没有互反律。整数循环上 $\psi\equiv0$，两边都为 0。
- 【启】要得到真正的互反律，需要对 $\mathbb Z/Q$（或 $\mathbb Z/P$）的整个陪集求和，例如对所有同一高度多重集的字求和。这会离开单个循环。

### Gaps
- 未检索 Fourier–Dedekind 和互反律（Beck–Robins、Rademacher）的原文，以上经典事实依记忆写出。
- 未尝试"对字族平均后用互反律"的思路。

---

## 问题 5：数位与进位恒等式（Legendre/Kummer 型）；三位刻画 $R_2=R_3$

### Takeaway
【证】数位和恒等式 $\sum_{w_t=1}[s_2(3x_t)-s_2(x_t)]=S-K$ 对整数循环成立，但它是上边缘，Legendre 式中的实数部分（$3x=x+2x$）恰好抵消，与 $D$ 无关。更有用的是三位刻画：整数循环 $\iff R_2=R_3$，其中 $R_2=(-c3^{-K}\bmod2^S)$、$R_3=(c2^{-S}\bmod3^K)$，前提是 $x_0<\min(2^S,3^K)$。

### Cited Findings
- 2 进一致性：$N_w\equiv3^R\pmod{2^{g_0+1}}$，$D\equiv-3^R\pmod{2^S}$；3 进：$3^{g_{k-1}}\mid N_w$ — [README BlockSum 条目](../../README.md)
- 进位 $\kappa_t$ 保留 +1 的信息；Euclid 第一步丢失 +1 — [保留加一信息的 GCD 运算.md](../../../reports/保留加一信息的%20GCD%20运算.md)

### Inferences
- 【证】**Kummer 型。** 奇步上 $s_2(x_{t+1})=s_2(3x_t+1)=s_2(3x_t)+1-v_2(3x_t+1)$，偶步不改变 $s_2$。沿循环求和并用 $\sum v_2=S$，得 $\sum_{w_t=1}[s_2(3x_t)-s_2(x_t)]=S-K$，而 $s_2(3x)-s_2(x)=s_2(x)-v_2\binom{3x}{x}$。它是 $s_2$ 这一函数沿轨道的伸缩和，对 3x+$q$ 的整数循环有相应的 $q$ 版本，不含 $D$ 的信息。【启】随机模型下每项平均约 $\tfrac12\log_23\approx0.79$，循环要求 $(S-K)/K\approx0.585$。这个偏差正是 $v_2$ 的平均值由 2 降到 $\log_23$，属于已知现象。
- 【证】**三位刻画。** 一般地，写 $x_0=n/Q$，则 $QR_2=n+2^Sm_2$、$QR_3=n+3^Km_3$，且
  $$D(R_2-R_3)=G\,(2^Sm_2-3^Km_3),\qquad m_i\in(-Qx_0/2^S,\ Q).$$
  整数循环 $\iff Q=1\iff m_2=m_3=0\iff R_2=R_3$。这里 2 进数位（Lagarias 奇偶向量对应的 $R_2$）、3 进数位（$R_3$）与实数比较（作为整数相等、$m_i$ 的范围）三者都出现，而 $D$ 的素因子被 CRT 消去了。【算】t2.py 在 26419 个字上，"$R_2=R_3\iff D\mid c$"失败 0 次。$m_i$ 的范围我最初写成 $[0,Q)$，有 10 个字违反（都是 $x_0$ 较大的情形，且 $m_2=m_3=-1,-2$），修正为 $(-Qx_0/2^S,Q)$ 后与推导一致。
- 【启】这条刻画只用 $\{2,3,\infty\}$ 三个位，但它与"$x_0$ 是整数"逐字等价，所以对 3x+$P$ 型障碍只是把困难搬了位置：$R_2$、$R_3$ 都是 $10^{11}$ 位量级的数，比较它们就等于判定整除。

### Gaps
- 未研究 $m_2=m_3$ 在非整数字上是否经常成立（反例数据里两者相等），以及 $R_2-R_3=Gm$ 的意义。
- 未做 $v_p(c)$ 的 base-$p$ 进位（Kummer）分析：Kummer 定理给出的是二项式或多项式系数的赋值，不是和的赋值，对 $c=\sum$ 不直接适用。

---

## 问题 6：总评——哪些恒等式对 $P$ 不盲，如何检验

### Takeaway
【证】本轮所有恒等式都对一切字成立，−5/−17、5x+1、3x+13 等障碍族都自动满足。对 $P$ 不盲的只有零频量：$H_w(\lambda_P)$、缺陷的不扭转变换 $\sum e_t\lambda_P^{\varphi(t,N_{t+1})}$，以及它们在 $\mathbb Q(3^{1/a})$ 中的 $\pi$ 整除形式。任何判据只要经过窗口差分或循环平均，就落在非零频分量里。【猜】可行的方向应当是"零频量 + 实数层"的非线性组合：$P$ 位与 ∞ 位读的是同一个 $H_w$（问题 2）。但 Liouville 型尺寸论证因 $P^{1/a}\to2$ 而失效（问题 3），所以还需要 $\lambda_P$ 在 $\mathbb F_p^*$ 中阶的算术，即 $\operatorname{ord}_p$ 与高度范围 $\le Wa$ 的比较。

### Cited Findings
- 每个新判据须先算 $M_L$，若 $\Phi_1\mid M_L$ 即拒绝 — [格距联合不等式.md](../../../reports/格距联合不等式.md)
- 负循环障碍：局部、自动机、多尺度判据都被 −5/−17 通过 — 项目记忆 negative-cycle-obstruction

### Inferences
- 【证】**新过滤器（可机械执行）。** 对判据涉及的整数量 $Z(w)$ 计算其 $\lambda$ 变换的零频部分。若 $Z\bmod P$ 不依赖奇步高度多重集之外的信息，或在窗口置换下不变，它可能看见 $P$；若它在 $\zeta\mapsto1$ 时消失，它就对 $P$ 盲。这与 $\Phi_1\mid M_L$ 测试等价，但可以直接在字上检验：置换平衡窗口，看 $Z\bmod P$ 是否改变。
- 【启】**具体候选（未完成）。** 对 $p\mid P$，若 $\operatorname{ord}_p(\lambda_P)>Wa$，则 $H_w(\lambda_P)\equiv0$ 意味着高度直方图多项式在 $\mathbb F_p$ 中有一个高阶单位根作为根，这是一个"$\mathbb F_p$ 上的稀疏消没和"问题。实数层的 $W\le2$ 限制了次数，局部奇偶位限制了缺陷的奇偶。三者能否拼出矛盾，取决于 $P$ 的素因子分解与阶，而项目的 $P=2^a-3^b$（$a\approx1.14\times10^{11}$）的分解未知。
- 【算】障碍族逐一核对：3x+13（零频 $\ne0$，三次分量 $=0$），−17（互素，$c\equiv0\bmod139$），t1 中 $D<0$ 的 $(11,7)$ 各 $m$ 也都成立。所有恒等式在这些族上都成立，符合"恒等式不含循环信息"的预期。

### Gaps
- 没有得到任何新的排除定理。本轮的贡献是字典（零频 ↔ $P$、扭转 ↔ $\Phi_{d>1}$、实数主项 ↔ 零频的阿基米德值）、$G=\gcd(D,E)$、奇偶恒等式和三位刻画。
- 适合 Lean 化的短代数：$\chi=\lambda^\varphi\zeta^\psi$ 分解、模 $P$ 的零频公式、$G=\gcd(D,E)$、$U_t\equiv e_t$。均未形式化。
