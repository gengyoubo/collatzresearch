# 提交 de6c3da 的三层框架、G/D/𝓗 与循环论证问题（仓库记号整理）

来源缩写（下文引用时用全链接）：
- 提交本体：[commit de6c3da](https://github.com/gengyoubo/collatzresearch/commit/de6c3da483ee7eae08585554fe6470bbf0295932)。提交信息只有 "Update"；新增 26 个文件，全部位于 `research_notes/跨层恒等式/`：`theory.md`（160 行）、`computation.md`（196 行）、`literature.md`（97 行）以及 `scripts_comp/`、`scripts_theory/` 下的脚本和输出。没有修改其他文件。
- 提交内理论篇：[跨层恒等式/theory.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 提交内计算篇：[跨层恒等式/computation.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 提交引用的前篇（同一仓库、同一快照）：[三层纤维积重组/carry_energy.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- 本地报告：[三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)、[跨层恒等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/跨层恒等式.md)、[格距联合不等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/格距联合不等式.md)、[多尺度二阶差全局不等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/多尺度二阶差全局不等式.md)、[变号与相邻层整数约束耦合.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/变号与相邻层整数约束耦合.md)、[零点刚性与多窗口排除.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/零点刚性与多窗口排除.md)；证明框架文本 [考拉兹猜想_证明框架.docx.txt](file:///C:/Users/gengy/Desktop/考拉兹猜想/考拉兹猜想_证明框架.docx.txt)

标签沿用仓库：【证】纸笔证明，【算】精确计算，【启】启发，【猜】猜想。标【推断】的内容是本笔记作者的推断，仓库里没有原文。

---

## 问题 1：三个层次、"广义循环"、$a=3,\ b=+1,\ c=1$ 以及 $G$、$D$、$\mathcal H$ 的精确定义

### Takeaway
"三个层次"与参数 $a,b,c$ 不在提交 de6c3da 中出现，它们来自前一轮的"三层纤维积重组"。a 层是乘数与 2、3 进位，b 层是实位置（符号与大小），c 层是 $p\mid D$ 的有限位置（GCD 与整性）。用户说的 $a=3,\ b=+1,\ c=1$ 对应仓库中的 $(m,\sigma,b_w)=(3,+,1)$，即 $(m,q_s)=(3,+1)$。$D=2^S-3^K$，$G=\gcd(D,c)$。$\mathcal H=\sum_te_t^2$ 是"缺陷能量"，由实数预测值舍入得到的整数提升 $n_t$ 的缺陷 $e_t$ 定义。

### Cited Findings
**三个层次（a/b/c）。**
- 每个奇偶串 $w$ 确定一个有理点 $x_0(w)=c(w)/D$，$D=2^S-3^K$。三层就是把这个点送到不同位置（place）再取商。原文："a 层（乘数、模运算、指数）对应 2 进和 3 进位置以及乘数参数 $m$；b 层（正负、次序、大小）对应实位置 $\mathbb R$；c 层（GCD、整性、格距）对应 $p\mid D$ 的有限位置。" — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 该报告的通用记号：本原串 $w$ 长 $S$、含 $K$ 个 1；$c(w)=\sum_j3^{K-1-j}2^{s_j}$；$A_w(x)=(3^Kx+c)/2^S$；$G=\gcd(c,|D|)$；格距 $b_w=|D|/G$；带符号 $q_s=D/G$；$\sigma=\operatorname{sign}D$；$\Lambda=S\log2-K\log3$；三倍类 $(S,K)=k(a,b)$，$P=\Phi_1=2^a-3^b$。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 用户的重组对象 $F(a,b,c;w)$ 的精确定义（$m=3$、本原串 $w$）：
  $$F(a,b,c;w)=\big(\underbrace{A_w=(\lambda_w,\,c/2^S)}_{a},\ \underbrace{(\sigma,r)=(\operatorname{sign}D,\,c/D)}_{b},\ \underbrace{\tau=c\,2^{-S}\bmod|D|}_{c}\big),$$
  其中 $\lambda_w=3^K/2^S$。另有五条相容映射，公共载体是进位 $\kappa(w)$，满足 $\kappa\equiv0\iff\tau=0$。 — [三层纤维积重组.md「交付的重组对象与重组定理」](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 各层"分离"的定义是：违反目标在该层必然满足的性质。a 层：$m=3$ 且 $w\ne$`01`；b 层：$D>0$；c 层：$b_w=1$。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- **$(m,q_s)$ 是最紧凑的粘合量。** 目标等价于 $(m,q_s)=(3,+1)$ 且 $w\ne$`01`。在 9,740 个对象中只有平凡循环满足 $(m,q_s)=(3,+1)$；负循环为 $(3,-1)$；其他乘数循环为 $(5,1)$、$(7,1)$、$(181,1)$；其余对象都有 $|q_s|\ge5$。"每个纯障碍族恰好偏离这个二元组的一个分量"。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)

**"广义循环"的对象族（仓库中的写法）。**
- 一般映射写为 $x\mapsto(m^{w}x+dw)/2$。$C_t$ 为 $d=1$ 时的旋转分子，$X_t=dC_t$，$x_t=X_t/D$，$G=\gcd(|D|,X_t)$，$Q=|D|/G$，$\rho_t=X_t\bmod|D|$。 — [跨层恒等式/computation.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 提交中的障碍族共 34 个循环：$3x+1$ 的负循环 $-1,-5,-17$（$D<0$）；$3x+5$ 的 1、19、23、187、347（后两条 $S=27$）；$3x+7$ 的 5；$3x+13$ 的 1、131（$S=24,K=15$）以及七条 $S=8$ 循环；$5x+1$ 的 $\{1,3,8,4,2\}$、13、17；还有各族负侧的倍数循环。另有 $S\le18$、$D>0$ 的全部 26788 个 Lyndon 字，其中只有 `01` 的 $Q=1$。 — [跨层恒等式/computation.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 前一轮的 9,740 个障碍对象包括：平凡循环；3x+1 的三个负循环；562 个 3x+q 本原正循环（其中 46 个为 3x+P 型，包括 3x+13 的三倍类循环，min 131）；73 个 3x−q 正循环；$S\le16$ 的全部 Lyndon 字有理循环（$D>0$ 的 7,550 个，$D<0$ 的 1,245 个）；5x+1、7x+1、181x+1 的 6 个循环；300 个 Belaga–Mignotte 型实现。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 每个串都在 $3x+D$ 中实现为整数循环（Belaga–Mignotte），所以在 2、3、∞ 处总可解，只在 $p\mid D$ 处失败。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 早期框架：命题 8.1，每个串对应唯一的有理数循环 $x_w=c/D$，整数循环 $\iff D\mid c$；命题 8.2，$G(w)=\gcd(c_0,D)$ 在旋转下不变，整数循环 $\iff G(w)=D$；命题 9.5，分母 $q=D/G(w)$ 的有理循环"恰是 3n+q 映射的循环"。 — [考拉兹猜想_证明框架.docx.txt §8–9](file:///C:/Users/gengy/Desktop/考拉兹猜想/考拉兹猜想_证明框架.docx.txt)

**$D$、$G$、$Q$ 与提升、缺陷、$\mathcal H$（提交及其前篇 carry_energy.md）。**
- 字 $w$ 长 $S$、含 $K$ 个 1，$N_t=\sum_{i<t}w_i$，$D=2^S-3^K$，$c=c(w)=\sum_{w_t=1}2^t3^{K-1-N_t}$，$x_t=c_t/D$，$G=\gcd(D,c)$，$Q=D/G$；$n_t=r_t+6k_t$ 为局部类提升，$6e_t=a_tn_t+w_t-2n_{t+1}$，$U_t=Q(n_t-x_t)/6$。非互素类写 $(S,K)=m(a,b)$，$\gcd(a,b)=1$，$P=\Phi_1=2^a-3^b$，$D=\prod_{d\mid m}\Phi_d(2^a,3^b)$（$m=3$ 时 $D=P\cdot Q_3$）。注意这里的 $m$ 是重复次数，与 a 层的乘数 $m$ 不是同一个符号。 — [跨层恒等式/theory.md 开头](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- carry_energy.md 固定加数为 1，$D>0$，$K>0$。"项目条件"为 $(S,K)=3(a,b)$，$(a,b)=(114208327604,72057431991)$，$W\le2$；$n_t$ 是对预测值 $L_t$ 作模 6 最近点舍入的结果。乘数 $a_t=3^{w_t}$。符号层用 $h_t=\sum_{i<t}w_i-tK/S$ 与 $\Lambda$。数值层：$2C_{t+1}=a_tC_t+w_tD$，$C_t=Dk_t+\rho_t$，$\kappa_t=(a_t\rho_t-2\rho_{t+1})/D$，$\ell_t=n_t-k_t$，且
  $$6e_t=a_tn_t+w_t-2n_{t+1}=a_t\ell_t-2\ell_{t+1}-\kappa_t,\qquad 2U_{t+1}=a_tU_t-Qe_t,\quad \gcd(U_t,Q)=1.$$
  — [carry_energy.md §1](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- **$\mathcal H$ 的定义：** $\mathcal H=\sum_te_t^2$。$\mathcal H=0$ 时沿周期得 $DU_0=0$，故 $U=0$、$Q=1$。 — [carry_energy.md §1](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- 实数预测量：$H_t=3^{h_t}\in[1,9]$，$m_t=w_t/H_t$，$A=\sum m_t$，$M_t=\sum_j j\,m_{t+j}$，并且
  $$\frac{L_t}{H_t}=\frac{(1+z^2/4)A+\Lambda(M_t/S-A/2)}{6\sinh z},\quad z=\Lambda/2.$$
  — [carry_energy.md §2](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- 提交中的"跨层"三层是另一种切分："实数尺度、局部数位、分母素因子"（标题）。(I1) 涉及的三层分别是：局部数位层 $e_t$（2–3 进加权缺陷数字），分母素因子层 $\gcd=G$，实数尺度层 $|\mathcal E_t|=D|x_t-n_t|/(2m)$。 — [跨层恒等式/computation.md 问题 3](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)

### Inferences
- 【推断】用户的"$a=3,\ b=+1,\ c=1$"按仓库记号应读作：a 层乘数 $m=3$，b 层符号 $\sigma=\operatorname{sign}D=+1$，c 层格距 $b_w=|D|/G=1$（等价于 $G=|D|$，即 $D\mid c$）。合起来就是 $(m,q_s)=(3,+1)$，或 $F(a,b,c;w)$ 中 $\lambda_w$ 的底为 3、$\sigma=+$、$\tau=0$。
- 【推断】"广义循环"在仓库里的含义是：固定字 $w$（公共坐标，即底空间）和映射形状 $x\mapsto(m^wx+dw)/2$，让 a 层的 $m$、b 层的 $\sigma$（$D$ 的符号或 $d$ 的符号）、c 层的 $|q_s|$（等价地 $d$ 或 $Q$）变化。每个字自动给出一个有理循环 $x_0=c/D$，它是 $3x+q_s$ 的整数循环。
- 【推断】两种"三层"切分并不相同。前一轮的 a/b/c 是 {2,3 进与 $m$} / {实位置} / {$p\mid D$}；本提交的是 {实数尺度 $L_t,\Lambda,A$} / {局部数位 $e_t,r_t,k_t,g_t$} / {分母素因子 $G,Q,P,Q_3$}。本提交的"局部数位层"大致对应 a 层中的 2、3 进有限精度部分，"实数尺度层"对应 b 层。
- 【推断】$\mathcal H$ 依赖提升 $n_t$ 的选取。carry_energy.md 明说，如果去掉误差约束，把正确提升加 6 就能制造非零能量。所以 $\mathcal H$ 只有在"项目条件 + 最近点舍入"下才是有意义的不变量。

### Gaps
- 提交本身没有出现"三个层次""广义循环""$a=3,b=+1,c=1$"这些字样。这里的对应关系由本地报告 三层纤维积重组.md 推出，未经用户确认。
- "$W$"在提交与 carry_energy.md 中没有重新定义。由 $H_t=3^{h_t}\in[1,9]$ 推断，它是高度 $h_t$ 的极差上界。

---

## 问题 2：提交证明了什么、猜想了什么、循环论证具体在哪一步

### Takeaway
提交证明的都是**对一切字成立的恒等式**：(I1) $G=\gcd(D,\mathcal E)$、奇偶恒等式、零频公式 $c\equiv3^{K-1}H_w(\lambda_P)\pmod P$、三位刻画 $R_2=R_3$。它们对所有障碍族同样成立，所以不能排除任何循环。循环论证出在两处等价链上。第一处：项目条件下 $G<D\iff Q>1\iff\mathcal H\ge2$（carry_energy §1）。第二处：(I1) 给出 $\mathcal E\ne0\iff Q>1\iff\mathcal H>0$。于是"证明 $G<D$"与"证明 $\mathcal H>0$"都逐字等于"项目类中没有非平凡整数循环"。carry_energy §2–§4 的能量不等式、间距界和 $\mathcal H=2$ 分类都以 $\mathcal H>0$ 为前提，只能细化，不能闭合论证。

### Cited Findings
**提交证明的内容（全部是恒等式）。**
- (I1) 缺陷 2–3 进加权和恒等式：
  $$\mathcal E_t:=\sum_{j=0}^{S-1}e_{t+j}\,m^{K-N_{t,j+1}}\,2^{j}=\frac{X_t-D\,n_t}{2m}=-G\,U_t,\qquad\gcd(\mathcal E_t,|D|)=G.$$
  $\mathcal E_t=0\iff$ 全部缺陷为零 $\iff$ 整数循环。证明：令 $V_t=2^tU_t/\prod_{i<t}a_i$，绕一圈得 $DU_0=-Q\mathcal E_0$。 — [跨层恒等式/computation.md 问题 3](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 主（迹）恒等式 $6E:=6\sum_te_t2^t3^{K-N_{t+1}}=c-Dn_0$ 对任何整数提升都成立，"是改写"；由它得到 $G=\gcd(D,\sum_te_t2^t3^{K-N_{t+1}})$，以及奇偶恒等式 $U_t\equiv e_t\equiv k_t+g_t\pmod2$。【算】在 26419 个字上零失败。 — [跨层恒等式/theory.md 问题 1](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 零频公式：$\varphi_t=bt-aN_t$，$\psi_t=(t-u\varphi_t)/a$（$ub-va=1$），$\lambda=2^u3^{-v}$，$\zeta=2^a3^{-b}$。对任意与 6 互素的 $M\mid D$，有 $c\equiv3^{K-1}\sum_{w_t=1}\lambda^{\varphi_t}\zeta^{\psi_t}\pmod M$；模 $P$ 时
  $$c\equiv3^{K-1}H_w(\lambda_P)\pmod P,\quad H_w(z)=\sum_{w_t=1}z^{\varphi_t},\quad\lambda_P^a\equiv3,\ \lambda_P^b\equiv2,$$
  而实数侧有 $A=H_w(3^{1/a})$。推论：$c\bmod P$ 只依赖奇步高度多重集。【算】t1.py、t3.py 零违例。 — [跨层恒等式/theory.md 问题 2](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- $\pi$ 进 Taylor 展开：在 $\mathbb Z[\theta,1/6]$（$\theta=3^{1/a}$）中令 $\pi=\theta^b-2$，则 $N(\pi)=\pm P$，$P\mid c\iff\pi\mid H_w(\theta)$，并且
  $$\sum_{k\ge0}(-\theta^{-b}\pi)^k\Big[H^{(k)}_w(\theta)-3x_0\tbinom Sk[k\ge1]\Big]=0.$$
  原文称它"仍然是 $c=Dx_0$ 的改写"。 — [跨层恒等式/theory.md 问题 2](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 三位刻画：$R_2=(-c3^{-K}\bmod2^S)$，$R_3=(c2^{-S}\bmod3^K)$；当 $x_0<\min(2^S,3^K)$ 时整数循环 $\iff R_2=R_3$；一般地 $D(R_2-R_3)=G(2^Sm_2-3^Km_3)$，$m_i\in(-Qx_0/2^S,Q)$。原文称它"与 $x_0$ 是整数逐字等价"。 — [跨层恒等式/theory.md 问题 5](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 否定结果：乘积公式中 $p\mid D$ 的贡献伸缩为 0；Legendre/Kummer 型数位和是伸缩和；Liouville/Mahler 只给出 $\sum_rF_r^2\,3^{2r/a}\gtrsim4$，连 $\mathcal H=2$ 也排除不了；Dedekind 和只出现在实数层。 — [跨层恒等式/theory.md 总结论 4、问题 3–4](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 原文总评："以上恒等式对一切字成立，因此本身不含循环信息"；"没有得到任何新的排除定理"。 — [跨层恒等式/theory.md 总结论 5、问题 6](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)

**提交中的猜想或待办。**
- 【猜】可行的方向是"零频量 + 实数层"的非线性组合，并且还需要 $\lambda_P$ 在 $\mathbb F_p^*$ 中阶的算术，即比较 $\operatorname{ord}_p$ 与高度范围 $\le Wa$。 — [跨层恒等式/theory.md 问题 6](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 【启】具体候选（未完成）：对 $p\mid P$，若 $\operatorname{ord}_p(\lambda_P)>Wa$，则 $H_w(\lambda_P)\equiv0$ 是一个"$\mathbb F_p$ 上的稀疏消没和"问题。$P=2^a-3^b$（$a\approx1.14\times10^{11}$）的分解未知。 — 同上

**循环论证的确切位置。**
- carry_energy.md 开篇："项目条件下，前篇已经给出 $\mathcal H\ge2\Rightarrow G<D$，甚至 $\mathcal H>0$ 就足够。困难在于从非平凡本原字独立推出正能量。" — [carry_energy.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- 等价链（项目条件下）：$\mathcal H=0\Rightarrow DU_0=0\Rightarrow Q=1$；反向用项目误差 $<0.484<3$ 得 $Q=1$ 时 $n=x$。带符号守恒式又排除了孤立单缺陷和同号非零缺陷。于是
  $$G<D\iff Q>1\iff\mathcal H\ge2.$$
  — [carry_energy.md §1](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- 提交对 (I1) 的诚实评估："它把 '$G<D$' 改写为 '$\mathcal E\ne0$'，与 $\mathcal H>0$ 等价（前篇已证），没有提供 $\mathcal E\ne0$ 的独立理由。" — [跨层恒等式/computation.md 问题 3](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)；本地报告也写道："诚实的评估是：$\mathcal E\ne0\iff Q>1\iff\mathcal H>0$" — [跨层恒等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/跨层恒等式.md)
- 相位能量不等式 $\frac{\sqrt{\mathcal H}}3-\eta\le\sqrt{\mathcal V}\le3\sqrt{\mathcal H}+\eta$（$\eta=2.35\times10^{-6}$，$\mathcal V=\sum_t(p_{t+1}-p_t)^2$，$p_t=(n_t-L_t)/H_t$）。"独立证得 $\sqrt{\mathcal V}>\eta$ 就足以排除整数循环"。但原文警告："不能把由 $e$ 算出的 $\mathcal V$ 再当作独立正下界。"缺口是"仅由非平凡本原字的结构，证明 §2 的归一化相位不能沿整圈保持如此小的变化"，具体充分目标是找到 $i<j\le i+S$ 使 $|p_j-p_i|>4\cdot10^{-12}(j-i)$。 — [carry_energy.md §2、§5](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- §3 间距界以"假设 $\mathcal H>0$ 且 $Q>1$"开头：$\mathcal H\ge J\ge\max\{\lceil S/(1+\lfloor\log_2B\rfloor)\rceil,\lceil K/(1+\lfloor\log_3B\rfloor)\rceil\}$，$B=\max|U_t|<3.484Q/6$，"但必须先排除全零情形"。§4：若 $\mathcal H=2$，则 $G=\gcd(D,2^k-3^m)$，且 $(k,m)$ 只有三组可能；推论"若 $1<G<D$ 且 $G\ne2^a-3^b$，必有 $\mathcal H\ge3$"，"但没有排除 $G=D$"。 — [carry_energy.md §3–§4](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E4%B8%89%E5%B1%82%E7%BA%A4%E7%BB%B4%E7%A7%AF%E9%87%8D%E7%BB%84/carry_energy.md)
- 同一种循环结构在别处也出现过：(N)"$c(\kappa)\ne0$"本身就等价于猜想 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)；方案 C/D 在两层条件下"逻辑等价"于项目类中不存在整数循环 — [零点刚性与多窗口排除.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/零点刚性与多窗口排除.md)；"$D_2$ 钉扎失配"猜想等价于"这些类中没有整数循环" — [变号与相邻层整数约束耦合.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/变号与相邻层整数约束耦合.md)

### Inferences
- 【推断】循环论证的确切形状如下。凡是从 (I1)、$U$ 递推或 $\mathcal V$–$\mathcal H$ 夹逼出发的论证，下界方向都需要输入"$\mathcal H>0$"或"$\mathcal E\ne0$"，而这正是 $G<D$，也就是要证的结论（G2 限于项目类）。carry_energy §3、§4 的结论都写成"若 $\mathcal H>0$ 则……"，只细化非零能量的结构，从不推出 $\mathcal H>0$。
- 【推断】唯一被明确指出、可以绕开循环的目标是 carry_energy §5 的"相位输入"。它要求只用实数预测 $L_t$ 和局部模 6 数据（不经过 $e_t$ 与 $G$）证明某个区段上 $|p_j-p_i|>4\cdot10^{-12}(j-i)$。由于 $e_t=\operatorname{round}(-\tfrac{H_{t+1}}3(p_{t+1}-p_t))$，这个目标与 $\mathcal H>0$ 在信息上等价；它只是换了证明所需的输入，难度没有降低。

### Gaps
- 未在 carry_energy 的"前篇"（`三层纤维积重组/theory.md`、`phase_gluing.md`）中核对"带符号守恒式排除孤立单缺陷和同号非零缺陷"的原始证明，这里只转述了 carry_energy 的引用。

---

## 问题 3：已有的跨层恒等式与整数性等价刻画，以及它们被哪些广义循环满足

### Takeaway
仓库已有的跨层关系分成两类。第一类是**对一切字成立的恒等式**（I1、迹恒等式、零频公式、乘积公式、Kummer 数位和、$v_p$ 规律、能量恒等式），所有障碍族都自动满足。第二类是**与整数性逐字等价的刻画**（重组定理六条、$R_2=R_3$、$\kappa\equiv0$、2 进尾部 $0^\infty$、$\mathcal E=0$、$\Delta_S=0$），它们在 $(m,\sigma)$ 换掉后被 5x+1 与负循环满足。三族纯障碍各偏离 $(3,+,1)$ 的一个分量；任何两层投影都有反例族；能同时通过三层的对象为 0（平凡循环除外）。

### Cited Findings
**A. 对一切字成立的恒等式（不含循环信息）。**
- (I1) $\gcd(\mathcal E_t,|D|)=G$：在 26788 个 3x+1 字与 34 个障碍循环上，对每个旋转起点零违例；把 $n_t$ 随机加 $6\cdot[-5,5]$ 后在 3000/3000 个字上仍成立（与提升选法无关）。障碍族在自身映射下 $\mathcal E=0$。按 $d=1$ 解读时：3x+5 的 187、347 循环 $G=1015513$、$Q=5$、$\mathcal H=58,61$、$\mathcal E=2G$；3x+13 的 131 循环 $G=186793$、$Q=13$、$\mathcal H=22$、$\mathcal E=-6G$；−17 循环 $G=139$、$\mathcal E=0$；5x+1（`00011`，$D=7$）$G=7$、$\mathcal E=0$。 — [跨层恒等式/computation.md 问题 3–4](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 零频字典的障碍族诊断：3x+13 最小元 131 的字 `111100111111011011010000` 满足 $c\bmod13=9\ne0$、$c\bmod186793=0$，即零频分量非零、三次分量为零；−17 循环字 `00011110111`（$D=-139$）满足 $c\equiv0\pmod{139}$；5x+1 循环把 3 换成 5 后同样成立（$S=5,K=2,D=7$），但"本轮未单独跑脚本"。 — [跨层恒等式/theory.md 问题 2](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 和式闭式（递推沿圈求和）：$\sum_t(2-a_t)X_t=dKD$，$\sum_t\kappa_t=\sum_t(a_t-2)\{x_t\}$，$2m\sum_te_t=\sum_t(a_t-2)(n_t-x_t)$。$v_p$ 规律：$\min(v_p(X_t),v_p(D))=v_p(G)$。纯字赋值：$v_2(C_t)=$ 0 游程长，$v_3(C_t)=0$，$\sum_{\rm odd}v_2(mX_t+dD)=S$，$\prod_{\rm odd}(m+d/x_t)=2^S$。这些在全部 34 个障碍循环上都成立。 — [跨层恒等式/computation.md 问题 2–3](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 能量恒等式 $\sum_t(a_t^2-4)\psi_t^2=\mathcal H+4\sum_te_t\psi_{t+1}$（$\psi_t=U_t/Q$），"整数循环上 $\psi\equiv0$，两边都为 0"。Kummer 型：$\sum_{w_t=1}[s_2(3x_t)-s_2(x_t)]=S-K$，对 3x+$q$ 有相应版本。 — [跨层恒等式/theory.md 问题 4–5](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 分界原则："经过 $X_t\bmod D$ 的量"（$G$、$\mathcal E$、$\mathcal H$、$\sum((x_t))$）随 $d$ 改变，但都与 $Q>1$ 或 $\mathcal H>0$ 互相等价；"不经过的量"（以 $d=1$ 计的 Dedekind 和、2 进与 3 进赋值、数位和）对 $d$ 盲。 — [跨层恒等式/computation.md 问题 4](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 乘积公式：在有限位置 $p\ge5$ 上化为伸缩求和，"只有无穷位置给出含信息的等式"$\Lambda=\sum_{\rm odd}\log(1+1/3x_t)$；它对符号盲，因为 $|-x|_v=|x|_v$。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)

**B. 整数性等价刻画（整数性 ⟺ 某条件）。**
- 重组定理：对本原串 $w\ne$`01`，下列各条等价：$w$ 是 3x+1 正整数循环的奇偶串；$\sigma=+$ 且 $\tau(w)=0$；$q_s(w)=+1$；$\sigma=+$ 且 $\kappa(w)\equiv0$；$x^*_w$ 的 2 进尾部为 $0^\infty$；当 $K/(3\Lambda)<2^S$ 时最小旋转上 $\Delta_S=0$。原文："这次重述没有带来新的约束。" — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 进位递推 $2k_{t+1}=m^{w_t}k_t+w_t\sigma+\kappa_t$：a 层给出字母表 $\{-1,0,1,2\}$，b 层给出 $|c(\kappa)|<D$，c 层给出 $\kappa\equiv0\iff b_w=1$。−17 循环的 $\kappa$ 全为 0，商序列是 3x−1 的轨道；5x+1 的 $\kappa$ 全为 0，但乘数是 5；3x+13 的 131 循环取模 $G=|D|/13$ 时 $\kappa$ 全为 0，递推常数变成 13。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 早期框架：命题 8.2 $G(w)=D$；8.6 上同调类 $c\cdot2^{-S}\bmod D=0$；8.7 profinite 斜积不动点。原文："本节各条要么与 '$D$ 整除 $c$' 等价，要么是有理数循环也满足的恒等式。" — [考拉兹猜想_证明框架.docx.txt §8](file:///C:/Users/gengy/Desktop/考拉兹猜想/考拉兹猜想_证明框架.docx.txt)
- 一般可见性引理：一组形式的联合整数性恰好等价于"$q$ 整除某个 gcd"，所以纯同余耦合"只是给 $D\mid c(w)$ 换一套坐标"。$b+1$ 层普通整差在首个幸存类中单独推出 $q=1$（$g_{+1}=1$）。 — [变号与相邻层整数约束耦合.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/变号与相邻层整数约束耦合.md)

**C. 障碍族分离表（9,740 个对象）。**
- 平凡循环只被 a 层分离（仅因 $w=$`01`）；3x+1 负循环 −1、−5、−17 只被 b 层分离；562 个 3x+q 正循环、7,550 个 $D>0$ 有理循环、148 个 BM 实现只被 c 层分离；5x+1、7x+1、181x+1 只被 a 层分离；73 个 3x−q 正循环与 1,397 个 $D<0$ 有理/BM 对象被 b、c 两层分离。两层投影：能通过 $\{a,b\}$ 的有 3x+q、有理 $D>0$、BM $D>0$；能通过 $\{a,c\}$ 的有三个负循环；能通过 $\{b,c\}$ 的有平凡循环和 6 个其他乘数循环；能通过 $\{a,b,c\}$ 的为 0 个。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 在 $m=3$ 内部，"a 层的有限精度数据什么也分不开"；3x+q 中 332/562 个循环的 mod 9 出现集合与其他 $m=3$ 族高度重叠。合格判据必须同时做到三件事："对 3x−1 镜像不对称（用到 $\sigma=+$）、看见 $P$ 部分、依赖 $m=3$"。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- "三层缺一不可"只在尺度不变意义下成立：若 b 层允许使用 $x_{\min}\ge2^{71}$（Barina），b 层单独就能排除测试集全部对象。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)

### Inferences
- 【推断】A 类恒等式在 $(m,\sigma,d)$ 上齐次或协变（computation.md 问题 4 原话是"对任意 $(m,d,\mathrm{sign}D)$ 都成立"），所以每个广义循环都满足它们。B 类刻画在固定 $m=3$、$\sigma=+$ 时与 $b_w=1$ 等价；放开 $m$ 或 $\sigma$ 后，5x+1 或负循环就满足同一条刻画的对应版本（例如 $\kappa\equiv0$、$\mathcal E=0$）。
- 【推断】所以对用户问题，"联合"必须是 $(m,\sigma,b_w)$ 三个分量同时进入的关系，而且不能只是 B 类刻画（B 类刻画本身就是目标的改写）。

### Gaps
- 5x+1 的零频公式只在理论上说明成立，没有脚本数据。
- 障碍族只覆盖 $S\le27$（迭代搜索起点 $\le3000$），没有系统列举更大 $q$ 的 3x+q 长循环；也没有在项目参数 $(S,K)=3(a,b)$ 上做任何计算。 — [跨层恒等式/computation.md 问题 4 Gaps](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)

---

## 问题 4：哪些层间不等式算"新的"，以及已失败的尝试与失败原因

### Takeaway
仓库对"新不等式"的标准是：它必须是**不等式而非恒等式**，对一切 $K$ 统一成立，**看见 $P=\Phi_1$（即 $D_u$）部分**，**用到 $m=3$**，并且**对 $\sigma$ 不对称**（否则 3x−1 的 −5/−17 会通过）。已知的唯一成功的三层粘合不等式是 Steiner/Simons–de Weger 链：Baker 下界、$\Lambda$ 恒等式与 $x\ge1$ 联用。它只在块数 $m\le91$ 时有效。其余候选（格距、多尺度、相邻层、零点刚性、Liouville/Mahler、相位能量）要么 $\Phi_1$ 盲，要么被负循环通过，要么等价于原猜想。

### Cited Findings
**仓库已有的层间不等式。**
- 格引理：$|L|\ge\gcd(b_w,M_L)/b_w$，分母规则 $\mathrm{denom}(L)=b_w/\gcd(b_w,M_L)$。联合不等式 $\gcd(q,b_w)F(w)\ge1$ 等价于纯字层面的 (A) $b_wF(w)\ge1$，对 $F=|L|$ 自动成立；困难全部落在 (N) 统一证明 $L\ne0$ 与 (B) 证明 $|L|<1$。**$\Phi_1$ 盲性定理**：靠循环平均强迫变号的线性比较必有 $\Phi_1\mid M_L$，因此 3x+P 循环必然通过。 — [格距联合不等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/格距联合不等式.md)
- 窗口 DFT 给出 $\Phi_1$ 盲性的结构原因：窗口差分把 $\zeta^{\psi}$ 换成 $\zeta^{\psi}(\zeta^j-1)$，而在 $P$ 处 $\zeta^j-1\equiv0$；"看见 $P$ 的唯一途径是零频量 $H_w(\lambda_P)$"，或缺陷的不扭转变换 $\sum_te_t\lambda_P^{\varphi(t,N_{t+1})}$。可机械执行的过滤器：在"每窗恰含 $b$ 个 1"的字族中置换窗口，看 $Z\bmod P$ 是否改变。 — [跨层恒等式/theory.md 问题 2、6](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- Liouville/Mahler（唯一真正连接 $P$ 位与阿基米德位的不等式）：$\sum_rF_r^2\,3^{2r/a}\ge\tfrac{a-1}{a}\big(\tfrac{P}{|F_e(\theta)|}\big)^{2/(a-1)}\approx4$。单个缺陷就能达到 9 的量级，原因是 $P^{1/a}\to2$。 — [跨层恒等式/theory.md 问题 3](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/theory.md)
- 实数尺度界：$|\mathcal E_t|<0.581D$（来自 $|x_t-n_t|<3.484$）；$|\mathcal E_t|\ge G$ 只是"$x_t$ 的分母为 $Q$"的重述。 — [跨层恒等式/computation.md 问题 3](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 模 6 相位粘合：整数循环 $\Delta<0.484$，非整数有理循环 $\Delta>0.716$（项目三倍类、$W\le2$）。但要证的"每个非平凡串至少有一处模 6 距离超过 0.6"仍是 (N) 型非零性，而且在 585 条小项链中只有 143 条落在误差界覆盖范围内。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 乘积公式不等式 $\log x_{\min}+\log b_w\ge0$ 在全体对象上成立；整数循环给出 $|L|\ge1$，3x+q 只给出 $|x|\ge1/q$。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- 已发表的三层粘合：a 层贡献 Baker/Rhin 下界 $|\Lambda|\ge e^{-C\log K}$，b 层贡献 $\Lambda$ 恒等式，c 层经乘积公式贡献 $x\ge1$。它在块数 $m$ 无界时失效，"因为 c→b 方向的粘合只给出 $x\ge1$，而矛盾需要 $x\ge2^{cK}$"；Hercher 推到 91。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- b 层尺寸：$x_{\min}\le K/(3\Lambda)$；乘积公式给出奇步循环点调和平均上界 $R/(3\Lambda)=2^{71.88}$。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)；[变号与相邻层整数约束耦合.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/变号与相邻层整数约束耦合.md)

**已失败的尝试与失败原因。**
- 多尺度二阶差：整数层恒等式 $z^{(2p)}_t=z^{(p)}_t+2r_tz^{(p)}_{t+p}+r_tr_{t+p}z^{(p)}_{t+2p}$ 精确，但它们都是对任何字成立的多项式恒等式；−5、−17 以及带宏观起伏的有理循环满足所有由"字层恒等式 + 整数量子化 + 窗口耦合"推出的不等式（−17 在尺度 $2p$ 上整圈全负）。压低宏观模态最多到约 0.33，而闭合需要约 $10^{-9}$。 — [多尺度二阶差全局不等式.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/多尺度二阶差全局不等式.md)
- 相邻层耦合：$g_h=\gcd(D,2^a-3^{b+h})\mid3^{k|h|}-1$；分解 $d^{(b+j)}_s=(3^j-1)x_s+z_s$ 中 $z_s$ 很小且对 $D_u$ 全盲（$D_u=2^a-3^b$，即 $P$）。纯同余耦合只是 $D\mid c$ 换坐标；不等式一侧，17 个已知 $T_{D_u}$ 字中有 6 个通过全部非 $b$ 层检验。正面结果是：$D_2(t)=x_{t+2p}-2x_{t+p}+x_t$ 一阶相消却看得见 $D_u$，但"$D_2$ 钉扎失配"猜想等价于原问题。 — [变号与相邻层整数约束耦合.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/变号与相邻层整数约束耦合.md)
- 零点刚性与多窗口：两层条件下两者都逻辑等价于"项目类中不存在整数循环"。5x+1 $\{1,3,8,4,2\}$ 满足二择定理的全部尺度不变假设并在伙伴窗口有零点，所以必须用到绝对尺寸或乘数 3；−17 在两个独立互补类上于同一点 $x=-61$ 同时为零，所以必须用到正性。 — [零点刚性与多窗口排除.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/零点刚性与多窗口排除.md)
- 本提交：Dedekind 和、类数、PSLQ、陪集测试全部为空结果；"所有精确恒等式都是代数恒等式，对任意 $(m,d,\mathrm{sign}D)$ 都成立"。 — [跨层恒等式/computation.md](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/computation.md)
- 文献：没有发现把 Collatz 周期与 Dedekind 和、类数、Fermat 商或 Stewart/Senge–Straus 数位定理联系起来的文献。 — [跨层恒等式/literature.md 问题四](https://github.com/gengyoubo/collatzresearch/blob/de6c3da483ee7eae08585554fe6470bbf0295932/research_notes/%E8%B7%A8%E5%B1%82%E6%81%92%E7%AD%89%E5%BC%8F/literature.md)

**仓库给出的"新不等式"规格。**
- "需要一条从乘数层到数值层的**不等式**（而不是等式），它必须对一切 $K$ 统一成立、看见 $P$ 部分并用到 $m=3$"。具体候选是把两个非成比例窗口的平移量 $\tau,\tau'$ 在 $\mathbb Z/\gcd(D,D')$ 上联系起来，再与 b 层尺寸界 $X(\Lambda')^2<1$ 配成 S-单位型乘积不等式（Corvaja–Zannier 型，但其 gcd 界是无效的）。"本轮也没有构造出这样的不等式"。 — [三层纤维积重组.md 结论](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)
- "下一步不该再找'新恒等式'，而应该找**零频量上的不等式或算术约束**"，剩下的输入只能是 $P$ 的算术本身，例如 $\lambda_P$ 的阶与高度范围的比较。 — [跨层恒等式.md Conclusion](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/跨层恒等式.md)
- 新判据纪律：声明用了哪几层、每层取了什么商，并先用 5x+1 $\{1,3,8,4,2\}$、−17 循环、3x+13 的 min 131 循环三个代表测试。 — [三层纤维积重组.md](file:///C:/Users/gengy/Desktop/考拉兹猜想/reports/三层纤维积重组.md)

### Inferences
- 【推断】用户问题在仓库记号下可以精确表述为：固定 $(m,\sigma,b_w)=(3,+,1)$，寻找关于 $F(a,b,c;w)$ 三个分量（或 $L_t,\Lambda,A$ / $e_t,\kappa_t$ / $G,\tau,H_w(\lambda_P)$）的**不等式** $\mathcal J(w)$，满足四条要求：
  (i) 对每个满足 $(m,q_s)=(3,+1)$、$w\ne$`01` 的字成立，且证明中**不使用** $G<D$、$Q>1$、$\mathcal E\ne0$、$\mathcal H>0$ 及其等价物（$\kappa\not\equiv0$、$\Delta_S\ne0$、$R_2\ne R_3$、$\sqrt{\mathcal V}>\eta$ 等）；
  (ii) 对 5x+1（$m\ne3$）、−5/−17（$\sigma=-$）、3x+q 与 3x+P（$|q_s|>1$，尤其是 $P\mid q_s$ 而 $Q_3\mid c$ 的 131 型）各至少一族**不成立**；
  (iii) 不能是 B 类整数性刻画的改写，否则 (i) 的证明本身就需要 $b_w=1$ 的全部内容；
  (iv) 要通过窗口置换 $P$ 盲性过滤器，即 $\Phi_1\nmid M_L$。
  真正产生矛盾还需要另一半：证明非平凡字违反 $\mathcal J$。如果"违反"也只是对 $b_w=1$ 的改写，就回到循环。
- 【推断】(ii) 中"其他广义循环都不能同时满足"只是必要条件，不是充分条件。按 C 类分离表，任何三层合取（例如 $m=3\wedge D>0\wedge\kappa\equiv0$）都已经只被平凡循环满足，但那是 B 类刻画。所以用户问题的实质不在"联合"，而在"不等式 + 不依赖 $\mathcal H>0$ 的证明"。
- 【推断】Steiner/Simons–de Weger 链是仓库中唯一满足 (i)–(iii)、真正完成排除的三层不等式。它的 b、c 两部分（$x_{\min}\le K/(3\Lambda)$ 与 $x\ge1$）对 $\sigma$ 不对称，a 部分（Baker 下界）用到 $m=3$。失败只在于它没有看见 $P$，粘合量 $x\ge1$ 太弱。
- 【推断】按提交的字典，满足 (iv) 的量只能来自零频分量：$H_w(\lambda_P)$、$\sum e_t\lambda_P^{\varphi}$，或它们在 $\mathbb Q(3^{1/a})$ 中的 $\pi$ 形式。而实数层与 $P$ 层读的是同一个 $H_w$（分别在 $3^{1/a}$ 与 $\lambda_P$ 处取值）。所以候选的联合不等式形如"$|H_w(3^{1/a})|$（b 层尺寸）与 $H_w(\lambda_P)\equiv0$（c 层）以及 $W\le2$、$m=3$ 的系数界（a 层）不相容"。仓库已证明它的 Liouville 版本过弱（约 1 比特），唯一未试的是 $\operatorname{ord}_p(\lambda_P)$ 型算术。

### Gaps
- 仓库中没有任何已证明的、满足上述 (i)–(iv) 的不等式；对 "$\operatorname{ord}_p(\lambda_P)>Wa$" 候选也没有数据，因为 $P$ 的素因子分解未知。
- 没有核对 Steiner/Simons–de Weger/Hercher 原文，相关陈述转引自 三层纤维积重组.md。
- 本笔记没有联网检索"按窗口 DFT 分离 $\Phi_1$ 与 $\Phi_{d>1}$"是否已有文献；提交本身也列为未检索。
