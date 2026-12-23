# 局部相位变化率（相位能量 𝒱）的独立正下界：零能量支的直接攻击

2026-12-23。承接 [carry_energy.md](../三层纤维积重组/carry_energy.md)（提交 86725b5、9e6cf92）、[phase_gluing.md](../三层纤维积重组/phase_gluing.md)。记号全部沿用：$d$ 为 $3x+d$ 的加数（项目 $d=1$），$r_t$ 为模 6 局部类，$n_t=r_t+6k_t$ 为 $L_t$ 在该类中的最近点，$\delta_t=n_t-L_t\in[-3,3)$，$p_t=\delta_t/H_t$，$e_t=(a_tn_t+dw_t-2n_{t+1})/6$，$\mathcal H=\sum e_t^2$，$\mathcal V=\sum(p_{t+1}-p_t)^2$。数值脚本在 `C:\Users\gengy\AppData\Local\Temp\claude\s\282334157074\scratchpad\phaserate_theory\`（zero.py、run2.py、c13.py），未改动用户文件。本篇为纸笔推导加小样本计算，无 Lean 形式化，无网络检索。

**总结论（先说）。** 【证】在项目条件下，"$\sqrt{\mathcal V}>\eta$" 与 "$\mathcal H>0$" 与 "该字不给整数循环（$Q>1$）" 三者**逐字等价**。$\mathcal V$ 本身已经是纯字量（只用 $h_t,A,M_t,r_t$），所以"独立下界"在逻辑上没有比"无循环"更弱的版本。精确拆解后，$p_t$ 是一个**阶梯函数**：在"奇偶位检验"通过的弧上它恒定（只有 $<4\times10^{-12}$ 的漂移），在检验失败处跳 $\pm3/H_{t+1}$。所谓"相位旋转"（$h_t$ 的 $K/S$ 旋转）已被 $H_t$ 归一化吸收，剩下的跳跃完全由 2-adic 数位决定。因此零能量支是与原问题同分母 $D$ 的同型循环问题（重整化不动点），比分类 $\mathcal H\ge2$ 并不更容易。

---

## 问题 1：逻辑地位——"独立的 √𝒱>η"是否等价于无循环？什么算"独立"？

### Takeaway
【证】等价，且没有更弱的中间形态：$\mathcal V$ 已是只依赖字 $w$ 的量；$\sqrt{\mathcal V}\le\eta\iff\mathcal H=0\iff x_t\in\mathbb Z$。"独立"只能指"不经由 $c(w)\bmod D$ 的证明"，而任何正确证明必须在某处用到 $D$ 的素因子（Φ₁ 盲性的又一实例）。

### Cited Findings
- 夹逼定理 $\sqrt{\mathcal H}/3-\eta\le\sqrt{\mathcal V}\le3\sqrt{\mathcal H}+\eta$，$\eta=2.35\times10^{-6}$；以及 $e_t=\mathrm{round}(-H_{t+1}(p_{t+1}-p_t)/3)$ 可逐位恢复 — [carry_energy.md §2](../三层纤维积重组/carry_energy.md)
- 项目条件下 $Q>1\iff\mathcal H\ge2$，$\mathcal H=0\Rightarrow Q=1$ 且（误差 $<0.484<3$）$n=x$ — [carry_energy.md §1](../三层纤维积重组/carry_energy.md)
- 整数循环 $\Delta<0.484$，非整数有理循环 $\Delta>0.716$ — [phase_gluing.md 主结论、§3](../三层纤维积重组/phase_gluing.md)
- 前一轮"零点支"同样化为纯字命题，且报告结论是"C 不是更弱的目标，只可能在技术上更方便……这个抓手不存在" — [零点刚性与多窗口排除.md](../../../reports/零点刚性与多窗口排除.md)

### Inferences
- 【证】**等价链。** 若 $\sqrt{\mathcal V}\le\eta$，则 $\sqrt{\mathcal H}\le3(\sqrt{\mathcal V}+\eta)\le6\eta<1$，故 $\mathcal H=0$，于是整数循环。反之整数循环 $\Rightarrow n_t=x_t$ （$\Delta<0.484$ 时最近点就是 $x_t$）$\Rightarrow e\equiv0\Rightarrow p_{t+1}-p_t=b_t\Rightarrow\sqrt{\mathcal V}=\|b\|_2<\eta$。所以
  $$\sqrt{\mathcal V(w)}>\eta\ \ \forall w\in\text{项目类}\quad\Longleftrightarrow\quad\text{项目类无整数循环}.$$
  两个方向都只用已有定理，不依赖任何新输入。
- 【证】**𝒱 是纯字量。** $L_t$ 只依赖 $(A,M_t,h_t,\Lambda)$；$r_t$ 只依赖 $(w_t,j_t,d\bmod3)$；$n_t=r_t+6\,\mathrm{round}((L_t-r_t)/6)$。因此 $p_t=6\psi(\theta_t)/H_t$，其中
  $$\theta_t:=\frac{L_t-r_t}{6},\qquad \psi(\theta)=\mathrm{round}(\theta)-\theta\in[-\tfrac12,\tfrac12).$$
  提问里设想的"只从字算出的下界"已经就是 $\mathcal V$ 本身。问题不是"能否从字算"，而是"能否不实际算出 $L_t$ 的 ~70 位整数部分而证明它为正"。
- 【证】**"由 e 算 𝒱"的循环性。** $\mathcal V$ 与 $\mathcal H$ 是同一数据的两种读法（$e$ 可从 $p$ 恢复）。所以"独立"应定义为：**一个不经由判定 $D\mid c(w)$ 的论证**，例如组合/等分布/旋转差异论证。下面问题 2、3 说明这类论证必须用到 $d=1$ 这个具体大小，不能对 $d$ 齐次。
- 【启】**可形式化的"纯字组合命题"。** 定义 $\theta_t(w)$ 如上，问题等价于：对项目类每个非平凡本原字，存在 $t$ 使 $|\psi(\theta_t)|>0.484/6$（或问题 3 中更锐的奇偶形式：存在 $t$ 使 $\mathrm{round}(\theta_t)\not\equiv g_t\pmod 2$）。这是一个关于一族显式实数的**舍入**命题，不是等分布命题：它要求在 $S\approx3.4\times10^{11}$ 个位置中**至少一处**失败；而等分布定理只能给"大多数位置"的结论，且对 $|\theta_t|\sim10^{20}$ 量级、按 $(3/2)$ 型乘法演化的序列，目前没有任何等分布定理可用（见问题 2）。

### Gaps
- 未找到任何"不经过 $D$"的论证能区分 $d=1$ 与 $d'=Q$ 的情形（问题 2 给出该障碍的显式例子）。

---

## 问题 2：Δp_t 的精确形式；"相位旋转"在哪里；整数循环处下界如何失效；什么尺寸假设能挽救

### Takeaway
【证】$\Delta p_t=(r-1)p_t+\varepsilon_t/H_{t+1}-3e_t/H_{t+1}$，其中 $\varepsilon_t$ 是纯字小量。$K/S$ 旋转只出现在 $H_t$ 里并被归一化吸收；真正决定 $\mathcal V$ 的是 $\theta_t$ 的整数部分的奇偶，即 2-adic 数位，而非任何加法旋转。对 $d$ 齐次的下界必然失效：【算】3x+13 的最小元 131 循环字（$S=24,K=15$）在 $d=13$ 时 $\mathcal H=0$，在 $d=1$ 时 $\mathcal H=22$，局部类完全相同。唯一的"挽救"是 $d\cdot E_1<0.484$ 这一绝对尺寸条件，但它只保证等价，不提供下界。

### Cited Findings
- $b_t=(r-1)n_t/H_t+\gamma A/S+(r/3-\gamma)m_t$，$|b_t|<4\times10^{-12}$；$M_{t+1}-M_t=Sm_t-A$ — [carry_energy.md §2](../三层纤维积重组/carry_energy.md)
- $L_t$ 的显式公式与误差 $E\le H_{\max}A\Lambda/48\,(1+\cdots)<0.484$（$d=1$），且 $E$ 对 $d$ 线性 — [phase_gluing.md §2](../三层纤维积重组/phase_gluing.md)
- $w=100$：$d=1$ 时 $\mathcal H=2$，$d=5$ 时 $\mathcal H=0$，"检验确实区分加数" — [phase_gluing.md §6](../三层纤维积重组/phase_gluing.md)
- 判据须先对 5x+1 循环 $\{1,3,8,4,2\}$、3x−1 的 −17 循环、3x+13 最小元 131 循环检验 — [三层纤维积重组.md](../../../reports/三层纤维积重组.md)、[零点刚性与多窗口排除.md](../../../reports/零点刚性与多窗口排除.md)
- 文献背景（未联网核对，依记忆）：Mahler 的 Z-数问题问是否存在 $\xi>0$ 使 $\{\xi(3/2)^n\}\in[0,1/2)$ 对所有 $n$ 成立，至今未解；Flatto–Lagarias–Pollington（Acta Arith. 70, 1995）证明 $\{\xi(p/q)^n\}$ 的极差 $\ge1/p$；Lagarias（Amer. Math. Monthly 92, 1985）的奇偶向量 ↔ 2-adic 整数对应 — 见 Gaps，未附链接

### Inferences
- 【证】**精确增量。** 令纯字量
  $$\varepsilon_t:=\frac{a_tL_t+dw_t}{2}-L_{t+1}.$$
  由 $6e_t=a_tn_t+dw_t-2n_{t+1}$ 得 $\delta_{t+1}=\tfrac{a_t}{2}\delta_t+\varepsilon_t-3e_t$。再用 $a_t/(2H_{t+1})=r/H_t$（$r=e^{-\Lambda/S}$）：
  $$\boxed{p_{t+1}-p_t=(r-1)p_t+\frac{\varepsilon_t}{H_{t+1}}-\frac{3e_t}{H_{t+1}}},\qquad \frac{\varepsilon_t}{H_{t+1}}=(r-1)\frac{L_t}{H_t}+\Big(\frac r3-\gamma\Big)m_t+\gamma\frac AS .$$
  前两项之和正是 carry_energy 的 $b_t$（核对一致）。**结构：** 增量 = 纯字漂移（$<4\times10^{-12}$）+ 量子化跳跃 $-3e_t/H_{t+1}\in\{0,\pm\tfrac13..\pm3,\dots\}$。没有中间尺度。
- 【证】**θ 的精确递推（"类变化与 L 同步"）。** 由局部类相容性 $3^{w_t}r_t+dw_t-2r_{t+1}=6g_t$（$g_t\in\mathbb Z$ 纯字局部量）得
  $$\boxed{\theta_{t+1}=\frac{a_t\theta_t+g_t}{2}-\frac{\varepsilon_t}{6}.}$$
  所以模 6 类的变化与 $L_t$ 的仿射演化**恒等地同步**，同步误差只有 $\varepsilon_t/6$。$\theta$ 自己就沿一条"加数为 $g_t$ 的非自治 3x+g 映射"演化。
- 【证】**相位旋转在哪里。** $h_t=N_t-tK/S$ 的小数部分是旋转 $-K/S$，进入 $H_t=3^{h_t}$。在 $p_t=6\psi(\theta_t)/H_t$ 中，若沿一段弧 $e=0$，则 $\psi(\theta_{t+1})=\tfrac{a_t}{2}\psi(\theta_t)+\varepsilon_t/6$，于是 $\psi(\theta_t)\propto H_t$（乘子乘积就是 $H_{t+1}/H_t\cdot r$），$p_t$ 恒定。旋转被归一化完全消去。加法旋转 $\{\alpha t+\beta\}$ 的"平方增量不可能全小"之类的不等式（其增量恒为 $\alpha$ 或 $\alpha-1$）在这里没有对应物：$p$ 没有旋转分量，只有阶梯。
- 【启】**真正的"相位"是乘法型。** $|\theta_t|\approx H_tA/(18\Lambda)\sim10^{20}$，而 $\mathrm{round}(\theta_t)$ 的奇偶取决于 $\theta_t$ 的个位，等价于 $3^{h_t}\cdot Y$（$Y\sim10^{20}$）在 70 位精度上的数位。这与 Mahler Z-数问题 $\{\xi(3/2)^n\}$ 同型。该领域唯一的无条件下界（FLP 极差 $\ge1/p$）只针对**非整数**轨道的小数部分；整数循环正好使所有小数部分为 0，FLP 型论证在这里不起作用。
- 【证】**对 d 齐次的判据必然失效（障碍族）。** 设项目类字 $w$ 有 $Q=D/\gcd(D,c(w))>1$。取 $d'\in\{Q,5Q\}$ 中 $\equiv1\pmod6$ 的那个（$Q$ 与 6 互素）。则 $3x+d'$ 在同一字上有整数循环；$h_t,A,M_t,r_t,g_t$ 全部不变（$r_t$ 只依赖 $d\bmod3$ 与奇偶），$L_t,\theta_t$ 线性缩放 $d'$ 倍，故 $\mathcal H_{d'}=0$ 只要 $d'E_1<0.484$——一般不成立。由此任何只依赖"$\theta_t$ 的相对形状"或对 $d$ 齐次的下界都会被 $d'$ 推翻；正确的论证必须使用 $d=1$ 时 $E_1<0.484$ 与 $Q$ 的大小比较，即本质上判定 $Q\nmid1$。
- 【算】**具体例子。** 3x+13 最小元 131 循环：$S=24,K=15$，$D=2428309=13\cdot186793$，$W=2.75$，$\Lambda=0.156$。$d=13$：$E=2.92>0.484$，但最近点舍入仍恰好给出 $\mathcal H=0$（$\Delta=2.919<3$）。同一字 $d=1$：$E=0.225<0.484$，$\mathcal H=22$，非整数。$13\equiv1\pmod6$，两者局部类相同——这正是上述障碍的实例。（c13.py）
- 【算】**小字普查（S≤13，含 1，D>0，本原，共 1131 个字）。** $d=1$：$E<0.484$ 的 877 个字中唯一 $\mathcal H=0$ 的是平凡循环 `01`（$x=2$，$E=0.010$）；$d=5,7,13$ 的各条整数循环都 $\mathcal H=0$（如 $d=13$ 的 `00011111`，$x_0=1688$）；$d=-1,-5$ 与 $d=1,5$ 结果逐一镜像（$x\to-x$，$r\to-r$）。（run2.py）
- 【证】**平凡循环处的失效机制。** `01` 有 $\mathcal H=0$，但 $\Lambda=2\log2-\log3=0.288$，$|b_t|\sim\Lambda\cdot x/H$ 不小，夹逼定理的 $\eta(w)$ 与 $1/3$ 同量级，间隙消失。所以任何形如"$\sqrt{\mathcal V}>\eta(w)$"的普适字命题必须排除 `01`；项目的 $(S,K)=3(a,b)$、$W\le2$ 正是做这件事的尺寸假设（使 $\eta\approx2.35\times10^{-6}$）。−17 循环（3x+1 的负循环，$S=11,K=7$）与 −5 循环 $D<0$，被 $D>0$ 排除；在 $D>0$ 内 $\mathcal V$ 对 $d\to-d$ 对称，故符号信息只能来自 $D>0$ 这一条。5x+1 换了乘数，模 6 类结构本身不同，不属于本框架的直接检验对象，但它在乘数层通过所有尺度不变假设的教训同样适用。
- 【启】**尺寸假设的作用。** $E_1<0.484$ 挽救的是**等价性**（$\mathcal H=0\iff Q=1$），不是**下界**。没有任何尺寸假设能把"$Q\ne1$"变成可从 $\{\infty,2,3\}$ 局部数据推出的结论，因为 $c(w)/D\in\mathbb Z_2\cap\mathbb Z_3$ 恒成立（$D$ 与 6 互素），实数近似又精确到 0.484，整数性只剩 $p\mid D$ 处的信息。

### Gaps
- Mahler、FLP、Lagarias 文献信息依记忆写出，本轮未联网核对卷期页码，也未附 URL；报告撰写者若需引用应先核对。
- 未在 5x+1 框架下重做模 $2\cdot5$ 类的数值检验。

---

## 问题 3：区段/块版本；模 6 类变化是否强迫跳跃（关键）

### Takeaway
【证】是的，强迫跳跃，且精确刻画为一个**奇偶位检验**：恒有 $e_t\equiv k_t+g_t\pmod2$。若 $k_t\not\equiv g_t$（$k_t=\mathrm{round}\,\theta_t$），则 $e_t$ 为奇数，$p$ 在 $t$ 处跳 $\ge3/9$。但 $L_t$ 是否"同步跳"并不是问题——$\theta$ 的演化与类变化恒同步；能否通过检验只取决于 $\theta_t$ 的整数部分奇偶，即 2-adic 数位。因此块版本 §5 目标 $\iff\mathcal H>0$，不存在只靠 $W\le2$、闭合、模 6 结构的块下界。

### Cited Findings
- 区段版：$|p_j-p_i|>4\cdot10^{-12}(j-i)$ 则区段含缺陷；§5 待证目标 — [carry_energy.md §2、§5](../三层纤维积重组/carry_energy.md)
- 局部类定义 $r_t\equiv w_t\ (2)$，$2^{j_t}r_t\equiv d\ (3)$，及相容性 $3^{w_t}r_t+dw_t-2r_{t+1}\equiv0\ (6)$ — [phase_gluing.md §1、§3](../三层纤维积重组/phase_gluing.md)
- 无缺陷段 $2^lU_{t+l}=3^mU_t$ 给出的间距—分母关系 — [carry_energy.md §3](../三层纤维积重组/carry_energy.md)
- 模 $2^{21}3^{13}$ 的加长局部字方案 — [phase_gluing.md §5](../三层纤维积重组/phase_gluing.md)

### Inferences
- 【证】**奇偶恒等式。** 代入 $n_t=r_t+6k_t$：
  $$\boxed{e_t=g_t+a_tk_t-2k_{t+1},\qquad e_t\equiv k_t+g_t\pmod 2.}$$
  **命题 A。** (i) 若某 $t$ 有 $k_t\not\equiv g_t\pmod2$，则 $e_t$ 奇，$\mathcal H\ge1$，由带符号守恒得 $\mathcal H\ge2$，$\sqrt{\mathcal V}\ge\sqrt2/3-\eta>0.4714$。(ii) 由 $6e_t=a_t\delta_t-2\delta_{t+1}+2\varepsilon_t$，若 $|\delta_t|,|\delta_{t+1}|<2.4$ 则 $|e_t|\le1$，此时 $e_t\ne0\iff k_t\not\equiv g_t$。(iii) 因而项目条件下
  $$\mathcal H=0\iff\big(\forall t:\ k_t\equiv g_t\ (\mathrm{mod}\ 2)\big)\ \wedge\ \max_t|\delta_t|<2.4 .$$
  【算】小样本中"奇偶失败位置 ⊆ 缺陷位置"对全部字成立（断言通过）；存在 $e_t=\pm2$ 的偶缺陷（$d=1$ 的 877 个好字里 351 个出现过），恰好都在 $|\delta|\ge2.4$ 处，与 (ii) 一致。
- 【证】**跳跃机制（回答"类变化是否强迫 $n_t-L_t$ 跳 $\ge cH_t$"）。** 用 $\theta$ 递推：若 $k_t\equiv g_t$，$(a_tk_t+g_t)/2\in\mathbb Z$，$\psi(\theta_{t+1})=\tfrac{a_t}2\psi(\theta_t)+\varepsilon_t/6$（无重舍入时），残差连续传递；若 $k_t\not\equiv g_t$，$(a_tk_t+g_t)/2$ 是半整数，$\psi(\theta_{t+1})=\tfrac{a_t}{2}\psi(\theta_t)\pm\tfrac12+O(\varepsilon)$，即 $\delta$ 跳 $\pm3$，$p$ 跳 $\pm3/H_{t+1}\ge1/3$。所以**跳跃 ⇔ 奇偶失败**，而"$L_t$ 同步跳"永远不会发生（$L$ 的演化光滑，$\varepsilon_t$ 极小）。零能量的唯一途径是**每一步奇偶都恰好对上**，没有"类变化与 $L$ 增量合谋抵消"的第三种情形。
- 【证】**奇偶位是 2-adic 数位。** $k_t\equiv g_t\pmod2$ 等价于"$L_t$ 的最近整数点落在由 $(w_t,w_{t+1},j_t)$ 决定的模 12 类 $r_t+6g_t$ 中"，即把 phase_gluing 的模数从 6 换成 12。逐层推进得到模 $6\cdot2^s$ 的类，极限是 2-adic 整数 $c(w)/D$ 的数位（Lagarias 奇偶向量对应）。由于 $D$ 为奇数，这一 2-adic 数总存在，局部检验本身不能自相矛盾，失败只能来自实数近似与 2-adic 数位的**全局不一致**。
- 【证】**重整化不动点（自相似）。** 若全部奇偶通过且 $\mathcal H=0$，则 $k_{t+1}=(a_tk_t+g_t)/2$ 精确成立，$k$ 是同一个字、加数换成局部向量 $g$ 的周期整数轨道，闭合一圈得 $Dk_0=\sum_t(\cdots)g_t$，分母仍是 $D$。所以"$\mathcal V$ 的零支"在下一层就是原问题本身（$k_t=(x_t-r_t)/6$）。每下一层只多看一位 2-adic 信息，永远不触及 $p\mid D$。
- 【证】**块版本的现状。** 单个缺陷边 $[t,t+1)$ 已给出 $|p_{t+1}-p_t|\ge1/3-4\times10^{-12}$；因此 §5 目标"存在 $i<j\le i+S$ 使 $|p_j-p_i|>4\cdot10^{-12}(j-i)$" $\iff\mathcal H>0$。下列约束全部被零路径满足，不能单独给出块下界：周期闭合（零路径自动闭合）、$W\le2$（只限制游程：$0$ 的游程 $\le3$，$1$ 的游程 $\le5$）、$n_t\equiv w_t\ (2)$ 与 $2^{j_t}n_t\equiv1\ (3)$（$x_t$ 本身满足）。
- 【证】**块证书（可计算的局部判定）。** 对任意弧 $[i,i+l)$（$m$ 个奇步），若该弧无缺陷则 $2^lk_{i+l}=3^mk_i+G_{i,l}$，$G_{i,l}$ 是 $g$ 的显式整系数和。只需在两端各算一次 $L$（精度好于到舍入边界的距离），用整数算术核对；不等式失败即该弧含缺陷，从而 $\sqrt{\mathcal V}>0.4714$。这与 carry_energy 区段版一致，但把"端点相位误差"换成了"端点舍入是否稳定"，判定更干净。它是逐字证书，不是统一下界。

### Gaps
- 未找到任何能对**所有**项目字预先指出失败位置的结构论证。奇偶序列 $k_t\bmod2$ 由 $\theta_t$ 的第 ~68 位二进制数位决定，目前没有工具控制它。

---

## 问题 4：与以往零点支（$z_t=0$、二择定理）比较；ℋ=0 是否就是"x_t 为整数"；这个方向是否更容易

### Takeaway
【证】$\mathcal H=0$ 与"$x_t$ 全为整数"在项目条件下完全相同（$\Leftrightarrow Q=1$），比以往 $z_t=0$ 支更直接：$z_t=0$ 只是整数循环的必要条件（经二择定理），而 $\mathcal H=0$ 是充要条件。【启】正因为充要，它不可能比原问题容易；与分类 $\mathcal H\ge2$ 相比，后者只给 $G$ 的细信息，从未触及零支。两条路都需要一个从字结构推出非零缺陷的新算术输入。

### Cited Findings
- 二择定理：项目类字若满足 $x_{\min}\ge2^{71}$ 与两层条件，则要么某处 $z_t=0$，要么某处 $0<|I_t|<1$；$z_t=0$ 加分母分析得 $q=1$，化为纯字命题 — [零点刚性与多窗口排除.md](../../../reports/零点刚性与多窗口排除.md)
- 5x+1 循环通过了二择定理的全部尺度不变假设；三层投影的反例矩阵 — [三层纤维积重组.md](../../../reports/三层纤维积重组.md)
- $\mathcal H=2$ 只剩三组 $(k,m)$，且 $G=\gcd(D,2^k-3^m)$；推论只区分 $1<G<D$ 的情形，没有排除 $G=D$ — [carry_energy.md §4](../三层纤维积重组/carry_energy.md)

### Inferences
- 【证】$\mathcal H=0\Rightarrow DU_0=0\Rightarrow Q=1$；$Q=1$ 且误差 $<3\Rightarrow n=x$。反之亦然。所以 $\mathcal H=0$ 就是"$x_t\in\mathbb Z$"，不是它的某个投影。
- 【启】对比：$z_t=0$ 是一个"在某处的精确等式"，曾被希望当作抓手，报告结论是抓手不存在。$\mathcal H=0$ 是"在所有位置的精确等式"，信息更多但也正好等于原命题。问题 3 的自相似性说明从 $\mathcal H=0$ 出发每一步只能多推出一位 2-adic 信息，这与以往零点支"只见 $E$ 不见 $D_u$"（Φ₁ 盲性）是同一现象。
- 【启】**哪个方向更容易？** 直接攻零支 = 证明 $\exists t$ 奇偶失败，需控制一个 $10^{20}$ 量级乘法序列的个位奇偶，属于 Mahler 型问题，目前无工具。分类 $\mathcal H\ge2$ 的路线虽然不触及零支，但每一步都是有限的丢番图分类（如 §4 的 $|am-bk|<3$），可以严格完成。诚实的判断：零支方向**不比**分类方向容易，只是把同一困难换了坐标。它的价值在于给出干净的**逐字证书**（命题 A），可在具体候选字上做计算排除。

### Gaps
- 未能给出把二择定理的 $z_t$ 与本文奇偶位 $k_t-g_t$ 直接联系的恒等式；两者都在伙伴窗口/单步上测试 2-adic 数位，猜测存在这样的翻译，但未推导。

---

## 问题 5：可证明的部分结果

### Takeaway
【证】得到四条严格结论：(A) 奇偶恒等式与单点证书；(B) $\mathcal H=0$ 的精确奇偶刻画；(C) $p$ 的阶梯结构，$\mathcal V=\sum_{\text{跳}}(3e_t/H_{t+1})^2+O(\eta)$；(D) 把 $\sqrt{\mathcal V}>\eta$ 归约为"某个位置上一个显式线性型的舍入奇偶失配"。没有得到对全部非平凡字的统一下界。【猜】在随机模型下奇偶检验各以约 1/2 失败，$\mathcal H=0$ 的启发式概率约 $2^{-S}$ 量级。

### Cited Findings
- $L_t=\dfrac{dH_t}{6\sinh z}\big[(1+z^2/4)A+\Lambda(M_t/S-A/2)\big]$，$M_{t+1}=M_t+Sm_t-A$ — [phase_gluing.md §2](../三层纤维积重组/phase_gluing.md)
- 缺陷计数下界 $\mathcal H\ge J\ge\max\{\lceil S/(1+\lfloor\log_2B\rfloor)\rceil,\lceil K/(1+\lfloor\log_3B\rfloor)\rceil\}$，$B<3.484Q/6$ — [carry_energy.md §3](../三层纤维积重组/carry_energy.md)

### Inferences
- 【证】**(D) 归约到显式线性型的舍入。** 项目条件下，
  $$\sqrt{\mathcal V}>\eta\iff\exists t:\ \Big\lfloor\frac{L_t-r_t}6+\frac12\Big\rfloor\not\equiv g_t\ (\mathrm{mod}\ 2)\ \ \text{或}\ \ \Big|\psi\Big(\frac{L_t-r_t}6\Big)\Big|\ge0.4 .$$
  其中 $L_t$ 是 $(A,M_t)$ 的显式线性型，系数为 $H_t(1+z^2/4-\Lambda/2)/(6\sinh z)$ 与 $H_t\Lambda/(6S\sinh z)$；$r_t,g_t$ 只依赖 $(w_{t-j_t..t+1})$。证明：右边第一种情形由命题 A(i)，第二种情形 $|\delta_t|\ge2.4>0.484$，不是整数循环；左边否定 $\Rightarrow$ 整数循环 $\Rightarrow$ 所有 $|\delta_t|<0.484$ 且 $e=0$。
- 【证】**(C) 阶梯结构与定量能量。** 由问题 2 的增量公式，$\mathcal V=\sum_t\big(b_t-3e_t/H_{t+1}\big)^2$，于是 $\big|\sqrt{\mathcal V}-\|3e/H_{\cdot+1}\|_2\big|\le\eta$，比夹逼定理的常数 3、1/3 更紧：$\sqrt{\mathcal V}$ 就是加权缺陷范数 $\big(\sum 9e_t^2/H_{t+1}^2\big)^{1/2}$，误差 $\eta$。
- 【证】**结合 §3 的分母下界。** 若 $\mathcal H>0$，则 $\sqrt{\mathcal V}\ge\tfrac13\sqrt{J}-\eta$，$J\ge\lceil S/(1+\lfloor\log_2(0.581Q)\rfloor)\rceil$。所以 $\mathcal V$ 小 $\Rightarrow$ $Q$ 大或 $Q=1$。这给出"相位能量 vs. 约化分母"的定量二选一，但对 $Q=1$ 无约束。
- 【证】**结构违例时的下界——否定结论。** 对项目类，长游程不存在（$W\le2$ 迫使 0-游程 $\le3$、1-游程 $\le5$），所以"含长游程的字有正能量"这一类部分结果在项目类上是空命题。
- 【算】小字统计（$d=1$，$S\le13$，$E<0.484$ 的 876 个非整数字）：缺陷密度 $\#\{e_t\ne0\}/S$ 平均 0.571，最小 0.083；即非整数字通常在一半以上位置跳跃，最稀疏的也有 $\mathcal H\ge2$。
- 【猜】**随机模型。** 若把各位置的奇偶 $k_t\bmod2$ 视为独立公平硬币，单字 $\mathcal H=0$ 的概率约 $2^{-S}$（与 $1/Q$ 的常见启发式 $\approx1/D\approx2^{-S}/\Lambda$ 同阶），项目类 $W\le2$ 字的个数为 $2^{hS}$，熵 $h<1$，期望整数循环数趋于 0。这只是启发式；奇偶序列由 $\theta_0$ 确定性生成，独立性无从证明。

### Gaps
- 没有对全部非平凡本原字成立的统一正下界；按问题 1 的等价，这样的下界就是项目类的无循环定理。
- 命题 A(iii) 中阈值 2.4 是否可在项目条件下改成 0.6（即排除"奇偶全通过但某处 $|\delta|\in[0.6,2.4)$"）未研究；若可以，$\mathcal H=0$ 就纯粹等价于 $S$ 个奇偶检验全部通过。
- 未做 Lean 形式化；命题 A、增量公式、$\theta$ 递推都是短代数，适合形式化。
