# 跨层恒等式：实数尺度、局部数位与分母素因子的计算搜索

2026-12-23。记号沿用 [carry_energy.md](../三层纤维积重组/carry_energy.md)、[局部相位变化率下界/theory.md](../局部相位变化率下界/theory.md) 与 [computation.md](../局部相位变化率下界/computation.md)。一般映射写为 $x\mapsto(m^{w}x+dw)/2$。$C_t$ 为 $d=1$ 的旋转分子，$X_t=dC_t$，$x_t=X_t/D$，$G=\gcd(|D|,X_t)$，$Q=|D|/G$，$\rho_t=X_t\bmod|D|$，$k^{\rm f}_t=\lfloor x_t\rfloor$，$\kappa_t=a_t\{x_t\}-2\{x_{t+1}\}$。模 $2m$ 舍入写作 $n_t=r_t+2m\,k_t$，并令 $m^{w_t}r_t+dw_t-2r_{t+1}=2m\,g_t$，$e_t=(a_tn_t+dw_t-2n_{t+1})/(2m)$，$U_t=Q(n_t-x_t)/(2m)$。$\psi(\theta_t)=(n_t-L_t)/(2m)$，$s(h,k)$ 为经典 Dedekind 和。

**测试对象。**
- $S\le18$、$D>0$、$K\ge1$ 的全部 26788 个 Lyndon 字，其中 $Q>1$ 的有 26787 个，唯一例外是 `01`。
- 障碍族共 34 个循环，用迭代搜索得到，见 [fam_list.py](scripts_comp/fam_list.py)：
  - $3x+1$ 的负循环 $-1,-5,-17$（$D<0$）；
  - $3x+5$ 的 1、19、23、187、347 两条 $S=27$ 循环；
  - $3x+7$ 的 5；
  - $3x+13$ 的 1、131（$S=24,K=15$）以及七条 $S=8$ 循环；
  - $5x+1$ 的 $\{1,3,8,4,2\}$、13、17；
  - 以及各族负侧的倍数循环。

所有比较都用 Fraction 或整数精确算术。舍入层来自 `phase_core.py`：若舍入裕量小于 $10^{-8}$ 或 $\mathcal H=0$，改用 mpmath 60 位重算。脚本和输出在 [scripts_comp/](scripts_comp/)，运行方式为 `python -I -B`，每个脚本不超过 65 秒。

**总结论。** 唯一同时涉及三层的非平凡精确恒等式是下面的 (I1)：
$$
\gcd\Big(|D|,\ \sum_t e_t\,m^{K-N_{t+1}}2^t\Big)=G .
$$
它对任意满足局部类的整数提升都成立，与舍入方式无关，所以实数尺度只通过“选了哪个提升”进入。它在全部障碍族上同样成立，不区分 $3x+1$ 与 $3x+q$。

Dedekind 和与锯齿和之间没有找到任何关系。精确线性代数在常系数和按类系数两种设定下都未找到，per-word PSLQ 也未找到。陪集与类数型关系在 $S\le18$ 上是空命题。数位和与 Kummer 进位只给出平凡的重排恒等式。其余“和式恒等式”都是递推求和或局部类的直接推论。

---

## 问题 1：Σ((x_t)) 与 Dedekind 和、类数型量、互反律之间有无精确关系？

### Takeaway
没有。在 26787 个 $Q>1$ 的字上，$\sum_t((x_t))=\sum_t((\rho_t/D))$ 与下列量都线性无关：
- $s(\rho_0,D)$（即约化分数 $x_0$ 的 Dedekind 和）；
- $\sum_t s(\rho_t,D)$，$s(X_0 2^{-S},D)$；
- 轨道相关和 $\sum((\rho_t/D))((\rho_{t+1}/D))$；
- $s(2,D),s(3,D),s(3^K,D),s(2,Q),s(3,Q)$；
- $G,Q,1/Q$ 以及 $S,K$ 的二次多项式。

无论系数取全局常数还是允许随 $(S,K)$ 变化，结论都一样。机器只找回了经典闭式和定义恒等式。$\rho$ 轨道从不覆盖 $\langle2,3\rangle$ 的整个陪集，所以类数型（$B_{1,\chi}$）关系在可算范围内没有适用对象。

### Cited Findings
- **方法。** 按顺序逐个加入特征，每加一个就在随机 160 行（按类时为 70 行）上精确求有理零空间。若新特征落在前面特征的张成中，就输出关系并在全部字上逐一核验。— [t_dedekind.py](scripts_comp/t_dedekind.py)
- **全局常系数搜索。** 40 个特征中 29 个独立。找到的关系全部在 26787 个字上零违例，逐条列出：— [t_dedekind_out.txt](scripts_comp/t_dedekind_out.txt)
  - 经典闭式，用作机器自检：
    - $s(2,D)=\tfrac{D}{24}-\tfrac14+\tfrac{5}{24D}$；
    - $s(3,D)=\tfrac{D}{36}-\tfrac{11}{36}+\tfrac19[S\text{ 奇}]+\tfrac{5}{18D}$，按 $D\equiv(-1)^S\pmod3$ 恰为两条经典公式；
    - $s(3\cdot2^{-1},D)=\tfrac{D}{72}-\tfrac7{36}-\tfrac19[S\text{ 奇}]+\tfrac{13}{72D}$；
    - $s(2,Q)$ 同 $s(2,D)$ 的形式。
  - 定义恒等式：
    - $\sum((x_t))=\sum\{x_t\}-S/2$；
    - $\sum x_t=\sum\{x_t\}+\sum k^{\rm f}_t$；
    - $\sum_{w_t=1}\{x_t\}=\tfrac12(\sum\{x_t\}+\sum\kappa_t)$；
    - $\sum((\rho_t/2D))=\tfrac12\sum\{x_t\}-S/2$。
  - 局部类恒等式：$\sum n_t=8S-13K+6\sum k_t+10\sum g_t$，即 $\sum r_t=8S-13K+10\sum g_t$。原因是奇步 $r_t\in\{1,5\}$、偶步 $r_t\in\{2,4\}$，各由 $j_t$ 的奇偶决定。
  - $\sum U_t/Q$ 是上面各量的组合，由 $U_t=Q(n_t-x_t)/6$ 直接得到。
- **未进入任何关系的特征：** $s(\rho_0,D)$、$\sum_t s(\rho_t,D)$、$s(X_02^{-S},D)$、轨道和 $O$、$\sum((x_t))^2$、$\sum((2x_t))$、$\sum((3x_t))$、$s(3^K,D)$、$s(3,Q)$、$\sum e_t$、$\sum e_t^2$、奇偶位之和 $\sum[k_t\not\equiv g_t]$。— [t_dedekind_out.txt](scripts_comp/t_dedekind_out.txt)
- **按 $(S,K)$ 类搜索。** 共 40 个类，每类至少 60 个字。没有任何 Dedekind 和进入关系。额外出现的只有：
  - 低 $K$ 类（$K=4$，$S=14\ldots18$）上的 $\sum e=c_{S}-\sum k-3\sum g$ 与 “奇偶位数 $=\sum e^2$”。后者在 $|e_t|\le1$ 时是平凡的，因为 $e_t\equiv k_t+g_t\pmod 2$。
  - $K=5$ 类上几条在全集上有 1–3 个违例的样本伪关系。
  - 以及 $G$ 在类内只取少数几个值造成的 $G,Q$ 伪关系。

  — [t_dedekind_out.txt](scripts_comp/t_dedekind_out.txt)
- **Per-word PSLQ。** 随机 300 个字，mpmath 40 位，系数上限 $10^4$。目标量 $\Psi=\sum\psi(\theta_t)$ 或 $P=\sum p_t$，候选集为 $\{\sum((x_t)),\ s(\rho_0,D),\ O,\ \sum\kappa,\ \Lambda,\ \log2,\ \log3,\ 1\}$。两者都未找到含目标的整数关系，计数为 0。— [t_pslq_out.txt](scripts_comp/t_pslq_out.txt)
- **陪集与类数测试。** $y_t=\rho_t/G\bmod Q$ 满足 $y_{t+1}=2^{-1}3^{w_t}y_t$，所以轨道落在陪集 $y_0\langle2,3\rangle$ 内。
  - 26787 个字中有 26744 个的 $|\langle2,3\rangle|>4S$；
  - 其余 43 个字的轨道也都没有均匀覆盖陪集，覆盖数为 0。
  - 因此 “$\sum((y_t/Q))=\mu\cdot$陪集和（即 $B_{1,\chi}$ 组合）” 这类关系在 $S\le18$ 上没有实例。— [t_coset_out.txt](scripts_comp/t_coset_out.txt)
- **$\sum((x_t))$ 的分布。** 恰为 0 的字数为 0。
  - $S$ 为奇数时这是平凡的：$2\sum\rho_t$ 为偶数，而 $SD$ 为奇数。
  - 标准差约为 $0.44\sqrt S$，独立均匀模型的值是 $0.289\sqrt S$。
  - 总均值约为 $-0.53$，但按类看，平均值在 $K/S$ 小时显著为负（如 $(18,4)$ 为 $-4.40$），在 $\Lambda$ 小时接近 0（如 $(18,9),(18,10),(18,11)$ 分别为 $+0.05,+0.03,+0.00$）。
  - Pearson$(|\sum((x_t))|,\log Q)=0.07$；$G=1$ 与 $G>1$ 两组的 $|\sum((x_t))|$ 均值分别为 1.48 与 1.51。

  — [t_families_out.txt](scripts_comp/t_families_out.txt), [t_mean_out.txt](scripts_comp/t_mean_out.txt)

### Inferences
- **“$-1/2$ 均值”不是恒等式，是实数尺度效应。** $\Lambda$ 大（$K/S$ 小）时 $x_t\approx A H_t/(3\Lambda)$ 偏小，多数 $\{x_t\}=x_t<1/2$；$\Lambda$ 小时 $x_t$ 大，小数部分近似等分布，均值回到 0。这是锯齿和“看见实数尺度”的唯一经验迹象，但它是统计趋势，不是等式。锯齿和对 $G$ 不敏感，这与前篇“$\mathcal H$ 是长度量而非算术量”一致。
- **互反律只能给出平凡关系。** 对任意互素对，$s(h,k)+s(k,h)=\tfrac1{12}(h/k+k/h+1/(hk))-\tfrac14$ 都成立。$(3^K,D)$ 这一对只依赖 $(S,K)$。$(\rho_0/G,Q)$ 与 $(G,Q)$ 两对在 $\gcd=1$ 时也自动满足它，不包含循环信息。数据中也没有任何 per-word Dedekind 和与 $\sum((x_t))$、$\kappa$、$e$ 线性相关。
- **为何 Dedekind 和不可能直接起作用。** 经典 Dedekind 和是对整个 $\mathbb Z/k$（或整个子群）求和，而循环只给出轨道上的 $S$ 个点。这 $S$ 个点相对 $|\langle2,3\rangle|$ 测度极小，覆盖率为 0/26787。要建立联系，必须有一个“短轨道和 ↔ 全群和”的等分布结果，而这正是缺失的输入。

### Gaps
- 未测试广义 Dedekind 和 $s(h,k;x,y)$、Dedekind–Rademacher 和，也未测试以 $\kappa_t$ 或 $e_t$ 加权的锯齿和（如 $\sum e_t((x_t))$）。数据库已备好，可直接加入。
- 未在 $S>18$ 或项目尺度上测试。项目尺度下 $|\langle2,3\rangle|$ 相对 $S$ 只会更大，陪集覆盖更不可能。

---

## 问题 2：Legendre/Kummer 型：p | D 的赋值、二进与三进数位和

### Takeaway
赋值层的规律是精确的。对每个 $p\mid D$，$\min(v_p(X_t),v_p(D))=v_p(G)$；当 $p\mid Q$ 时 $v_p(X_t)$ 沿圈恒定，只有 $p\nmid Q$（$v_p(G)=v_p(D)$）时才可能变化。2 进与 3 进赋值完全由字决定：
- $v_2(C_t)$ 等于从 $t$ 起的 0 游程长度；
- $v_3(C_t)=0$；
- $\sum_{w_t=1}v_2(3C_t+D)=S$。

在 30 个数位、进位、赋值特征中，只找到两条平凡重排恒等式，没有 “大小 − 数位和 = 赋值 × 常数” 型的新关系。

### Cited Findings
- **$p$-赋值。** 在全部 26788 个字的 60917 个 $(w,p\mid D)$ 对上，$\min(v_p(X_t),v_p(D))=v_p(G)$ 零违例。
  - $v_p(X_t)$ 恒定的有 59326 对，不恒定的 1591 对，其中 $p\mid Q$ 的为 0。
  - 例：`0001101111`，$p=5$，$v_5(D)=v_5(G)=1$，$v_5(C_t)$ 依次为 $[2,2,2,2,1,2,2,1,5,1]$。
  - 障碍族上同样成立：3x+5 有 1 对不恒定，5x+1 有 2 对不恒定，均满足 $p\nmid Q$。

  — [t_exact_out.txt](scripts_comp/t_exact_out.txt)
- **纯字赋值。** 三条结论在 26788/26788 个字上全部成立：$v_2(C_t)$ 等于 0 游程长度，$v_3(C_t)=0$，$\sum_{\rm odd}v_2(3C_t+D)=S$。在全部 34 个障碍循环上：
  - 推广形式 $\sum_{\rm odd}v_2(mX_t+dD)=S$ 成立；
  - 乘积恒等式 $\prod_{w_t=1}(mX_t+dD)=2^S\prod_{w_t=1}X_t$ 成立，即 $\prod_{\rm odd}(m+d/x_t)=2^S$。

  — [t_digits_out.txt](scripts_comp/t_digits_out.txt)
- **数位特征搜索。** 特征包括：
  - $\sum s_2(C_t)$、$\sum s_3(C_t)$、$\sum_{\rm odd}s_2(3C_t)$、$\sum_{\rm odd}s_2(C_{t+1})$；
  - 二进进位数 $\sum_{\rm odd}[s_2(3C_t)+s_2(D)-s_2(C_{t+1})]$ 与三进进位数；
  - $\sum s_2(k^{\rm f}_t)$、$\sum s_3(k^{\rm f}_t)$、$\sum s_2(\rho_t)$、$\sum s_2(k_t)$、$\sum s_2(U_t)$、$\sum s_3(U_t)$、$\sum k^{\rm f}_t\bmod2$；
  - 比特长度、$s_2(D)$、$s_3(D)$、$G$、$\sum\kappa$，以及 $S,K$ 的多项式。

  结果为 28/30 独立，唯一的两条关系是：
  - $\sum_{\rm odd}s_2(C_{t+1})=\sum_{\rm odd}s_2(C_t)$，因为偶步有 $C_{t+1}=C_t/2$；
  - $\sum_t v_2(C_t)=\sum_t(\text{从 }t\text{ 起的 0 游程长})$。

  — [t_digits_out.txt](scripts_comp/t_digits_out.txt)

### Inferences
- 赋值层规律的证明只有一行。$D$ 与 6 互素，$2X_{t+1}=a_tX_t+w_tdD$，所以 $v_p(X_{t+1})\ge\min(v_p(X_t),v_p(D))$，且当 $v_p(X_t)<v_p(D)$ 时取等号；沿圈闭合即得。这条规律只说 $G$ 是常数，不连接实数尺度。
- 二进、三进数位和的 Kummer 进位数满足 $\text{carries}_2=\sum_{\rm odd}(s_2(3C_t)-s_2(C_t))+K\,s_2(D)$，这是 Kummer 定理的逐项求和。它不是单一特征之间的线性关系，搜索中因此未出现。它不含 $G$ 或实数尺度信息。
- 2 进与 3 进局部数位（$v_2,v_3$ 和奇偶类）是纯字量，对 $p\mid D$ 处的信息完全盲。这再次说明 $\{\infty,2,3\}$ 局部数据与分母素因子之间没有直接的“数位和公式”。

### Gaps
- 未测试平衡三进制、NAF 等其他数位系统，也未测试 $C_t$ 在 $p\mid D$ 进制下的数位和（即 $p$-进 Legendre 式 $(C_t-s_p(C_t))/(p-1)$）。该式按定义只是 $v_p(C_t!)$，不预期给出新信息。

---

## 问题 3：Σκ、Σk、Σρ、ΣC 的闭式；Σρ_t/D 与 S/2、G 的关系；跨三层的恒等式

### Takeaway
各“和式闭式”都是递推沿圈求和的直接推论：
$$\sum_t(2-a_t)X_t=dKD,\qquad\sum_t\kappa_t=\sum_t(a_t-2)\{x_t\},\qquad 2m\sum_te_t=\sum_t(a_t-2)(n_t-x_t).$$
$\sum\rho_t/D=S/2+\sum((x_t))$ 没有闭式，也与 $G$ 无关；$\{\rho_t\}$ 从不是 $G$ 的倍数的全集或陪集。唯一真正同时联系 $n_t$（实数尺度选出的提升）、$e_t$（局部数位）与 $G$（分母素因子）的是：

**(I1) 缺陷 2–3 进加权和恒等式。** 对每个旋转起点 $t$，记 $N_{t,j}$ 为 $w_t,\dots,w_{t+j-1}$ 中奇步的个数，则
$$
\mathcal E_t:=\sum_{j=0}^{S-1}e_{t+j}\,m^{K-N_{t,j+1}}\,2^{j}=\frac{X_t-D\,n_t}{2m}=-G\,U_t,\qquad
\boxed{\gcd(\mathcal E_t,|D|)=G.}
$$
从而 $\mathcal E_t/D=-U_t/Q=(x_t-n_t)/(2m)$。$\mathcal E_t=0\iff$ 全部缺陷为零 $\iff$ 整数循环。

### Cited Findings
- **(I1) 的核验。** 在全部 26788 个 3x+1 字与 34 个障碍循环上，对每个旋转起点逐一核验三项：$\mathcal E_t=(X_t-Dn_t)/(2m)$、$\mathcal E_t=-GU_t$、$\gcd(\mathcal E_t,|D|)=G$。零违例。
  - 障碍族在自身映射下 $\mathcal E=0$，$\gcd(0,|D|)=|D|=G$，同样成立。
  - 三条和式恒等式在全部对象上也零违例。

  — [t_exact.py](scripts_comp/t_exact.py), [t_exact_out.txt](scripts_comp/t_exact_out.txt)
- **(I1) 与提升选法无关。** 随机抽 3000 个字，把每个 $n_t$ 加上 $6\cdot\mathrm{rand}[-5,5]$，得到仍满足局部类的提升。(I1) 及 $\gcd=G$ 在 3000/3000 个字上成立。— [t_anylift_out.txt](scripts_comp/t_anylift_out.txt)
- 前篇已有 $2U_{t+1}=a_tU_t-Qe_t$、$\gcd(U_t,Q)=1$ 以及 $\mathcal H=0\Rightarrow DU_0=0$。(I1) 是它们的显式积分形式。— [carry_energy.md §1](../三层纤维积重组/carry_energy.md)

### Inferences
- **(I1) 的证明。** 令 $V_t=2^tU_t/\prod_{i<t}a_i$，则 $V_{t+1}=V_t-Qe_t2^t/\prod_{i\le t}a_i$。绕一圈得 $2^SU_0=m^KU_0-Q\,\mathcal E_0$，即 $DU_0=-Q\mathcal E_0$，所以 $\mathcal E_0=-GU_0$。再由 $\gcd(U_0,Q)=1$ 得 $\gcd(\mathcal E_0,D)=G\gcd(U_0,Q)=G$。$\gcd(U_0,Q)=1$ 来自 $2mU_0=Qn_0-X_0/G$ 与 $\gcd(X_0/G,Q)=1$。
- **(I1) 涉及的三层。**
  - 局部数位层：$e_t$，即 2–3 进加权的缺陷数字。
  - 分母素因子层：$\gcd$ 等于 $G$；对每个 $p\mid Q$ 有 $v_p(\mathcal E)=v_p(G)$ 精确成立，对 $p\nmid Q$ 有 $v_p(\mathcal E)\ge v_p(D)$。这是一个 “Kummer 型” 精确赋值公式。
  - 实数尺度层：$|\mathcal E_t|=D|x_t-n_t|/(2m)$。项目条件下 $|x_t-n_t|<3.484$，故 $|\mathcal E_t|<0.581D$。
- **定量推论。** $G\mid\mathcal E_t$ 且 $\mathcal E_t\ne0$ 时 $|\mathcal E_t|\ge G$，即 $|x_t-n_t|\ge2m/Q$。这只是“$x_t$ 的分母为 $Q$”的重述，不给新下界。
- **诚实评估。** (I1) 对任意满足局部类的提升都成立，舍入的实数尺度只决定 $\mathcal E_t$ 的大小，不参与恒等式本身。它把 “$G<D$” 改写为 “$\mathcal E\ne0$”，与 $\mathcal H>0$ 等价（前篇已证），没有提供 $\mathcal E\ne0$ 的独立理由。它的价值在于给出一个可计算的整数证书：$G$ 可直接从缺陷序列读出，无需分解 $D$；而且 $G$ 与 $(x-n)$ 的关系是精确的赋值等式，不是不等式。
- **局部类恒等式。** $\sum r_t=8S-13K+10\sum g_t$ 来自 $r_t$ 只取 $\{1,5\}$（奇步）和 $\{2,4\}$（偶步）。它是纯局部量，不跨层。

### Gaps
- 未找到 $\sum_t C_t$、$\sum_t k^{\rm f}_t$ 或 $\sum\rho_t/D$ 的任何闭式。按问题 1 的数据，它们与全部候选量线性无关，可以认为没有低复杂度的闭式。这是负结论，不是证明。

---

## 问题 4：在障碍族上的表现——P-盲性与区分能力

### Takeaway
所有找到的精确恒等式都在全部障碍族上成立。(I1) 在各族的整数循环上退化为 $0=0$，$\gcd=|D|$。因此它们不区分 $3x+1$ 与 $3x+q$、$5x+1$ 或 $D<0$ 的情形，本身不是障碍判据。

同一个字按 $d=1$ 与 $d=q$ 计算时，只有用到 $X=dC$ 的量（$G_d$、$\mathcal E$、$\mathcal H$、$\sum((x_t))$）随 $d$ 改变；只依赖 $(w,C,D)$ 的量（$s(\rho_0,D)$ 以 $d=1$ 计、轨道和 $O$、赋值规律、数位和）在两种解读下相同，因而是 P-盲的。

### Cited Findings
- **逐对象对照表。** 表中每个障碍循环字给出两组数据：在自身映射下（$d=q$）与在同一字上取 $d=1$。整理如下：— [t_families_out.txt](scripts_comp/t_families_out.txt)
  - **$3x+5$**（$d=5$）：
    - 自身映射：$G=|D|$，$Q=1$，$\mathcal H=0$，$\sum((x))=0$，$\mathcal E=0$。
    - `00111`（19）取 $d=1$：$G=1$，$Q=5$，$\mathcal H=4$，$\sum((x))=1/10$，$\mathcal E=1$，$\gcd=1$。
    - 187、347 两条 $S=27$ 循环取 $d=1$：$G=1015513$，$Q=5$，$\mathcal H=58,61$，$\sum((x))=\mp3/10$，$\mathcal E=2031026=2G$，$\gcd(\mathcal E,D)=G$。
  - **$3x+13$**：
    - 131 循环取 $d=1$：$G=186793$，$Q=13$，$\mathcal H=22$，$\sum((x))=-17/13$，$\mathcal E=-1120758=-6G$，$\gcd=G$。
    - 七条 $S=8$ 循环取 $d=1$：$Q=13$，$\mathcal H=5\sim13$，$s(\rho_0,13)$ 各异。
  - **$-17$ 循环**：$d=1$ 本身即整数，$G=139$，$\mathcal E=0$。
  - **$5x+1$**（`00011`，$D=7$）：$G=7$，$\mathcal E=0$。
- 在全部 34 个障碍循环上，$v_p$ 规律、乘积恒等式与 $\sum_{\rm odd}v_2=S$ 均成立。— [t_exact_out.txt](scripts_comp/t_exact_out.txt), [t_digits_out.txt](scripts_comp/t_digits_out.txt)

### Inferences
- **(I1) 的 $d$ 依赖。** (I1) 对 $d$ 是 “协变” 的：$G_d=\gcd(D,dC)$，$\mathcal E^{(d)}=(dC_0-Dn^{(d)}_0)/(2m)$。当 $Q_1\mid d$ 时，$\mathcal E^{(d)}=0$。上面 187、347、131 的数据显示 $d=1$ 时 $\mathcal E/G=U$ 很小（$\pm2,\ -6$），这对应 $Q_1$ 很小（5、13），而这正是“$3x+q$ 整数循环 $\Leftrightarrow Q_1\mid q$”的体现。因此 (I1) 能“看见” $Q$，但只是因为 $\mathcal E$ 的定义里已经包含了 $C_0\bmod D$。
- **对障碍族的区分能力。** 没有任何新恒等式能区分障碍族。所有精确恒等式都是代数恒等式，对任意 $(m,d,\mathrm{sign}D)$ 都成立。按前篇的障碍分析，能排除障碍族的判据必须使用 $d=1$ 的实数尺度、$m=3$ 与 $\Lambda>0$，而这里找到的恒等式都对这三者齐次或协变。
- **P-盲量与依赖 $d$ 的量的分界。** 分界线就是 “是否经过 $X_t\bmod D$”：
  - 经过的量（$G$、$\mathcal E$、$\sum((x_t))$）看见 $d$，但都与 $\mathcal H>0$ 或 $Q>1$ 互相等价或互相改写；
  - 不经过的量（Dedekind 和以 $d=1$ 计、2 进与 3 进赋值、数位和）对 $d$ 盲，因而不可能单独成为下界。

### Gaps
- 障碍族只覆盖 $S\le27$ 的已知循环（迭代搜索起点 $\le3000$）。未系统列举 $3x+q$（$q$ 更大）的长循环。
- 未在项目参数 $(S,K)=3(a,b)$ 上做任何计算。那里 $D$ 不可分解，(I1) 的 $\gcd$ 也无法直接计算，只能在给定候选字时作为证书使用。
