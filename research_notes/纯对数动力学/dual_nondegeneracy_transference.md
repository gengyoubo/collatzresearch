# 纯对数动力学 VIII · 对偶证书的非退化性、Banaszczyk 转移与整数理想升模

接续[第七篇](common_height_intervals.md)。第七篇的式 (14) 用 Minkowski $\ell_1$ 定理保证了短对偶向量（$\operatorname{len}(I_c)<1$）的存在性，但留下了核心缺口：**如何保证非齐次平移项不发生退化，从而使 $I_c\cap\mathbb{Z}=\emptyset$？**

本文将这一问题彻底拆解为实格几何与整数理想两条主线，并给出两者在同一组幺模基上咬合的精确代数桥梁，最终将翻倍次数上限从 $O(\log_2 Q)$ 降到**与 $Q$ 无关的 $O(\ln R)$**。

| 问题 | 本篇结论 | 位置 |
|---|---|---|
| 单条对偶向量何时退化、何时必排除？ | 精确二分：$Q\mid S_c$ 时对一切 $M=2^f3^h$ 均退化；$Q\nmid S_c$ 且 $L_c/M_0<1/3$ 时，至多 $v_2(\tilde{u})+1$ 次 2-进翻倍必触发 $I_c\cap\mathbb{Z}=\emptyset$。 | §1 |
| LLL 对偶基能否全员代数退化？ | 不能。由 $|\det U_s|=1$，对任意 $Q>1$ 必至少有一行满足 $Q\nmid S_c$，且整组理想 $(I_{\tilde{u}}, Q)=\mathbb{Z}$。 | §2 |
| 如何保证对偶格全部 $n$ 行同时足够短？ | 由 **Banaszczyk 第一转移定理** $\lambda_n(\Lambda^*)\le n/\lambda_1(\Lambda)$，等价于原格最短向量 $\lambda_1(\Lambda)$ 足够大，即 $(\rho_1,\dots,\rho_d)$ 无过小齐次同时逼近分母。 | §3 |
| 如何不依赖 $Q$ 控制整除性 $2^T 3^H\mid g_{\tilde{u}}$？ | 精确恒等式 $\mathbf{N}-Q\mathbf{x}^*=M_0 U_s^{-1}\tilde{\mathbf{u}}$ 配合 Babai 舍入尺度抵消，将 $D\mid g_{\tilde{u}}$ 规约为 $DM_0=O(2^n\ell)$ 处局部余数 $\tilde{\mathbf{r}}(DM_0)$ 直接落盒，只需 $T+H=O(\ln R)$。 | §4–§5 |

## 1. 精确有理轨道恒等式与单向量二分定理

沿用第七篇记号：设字 $g$ 的唯一有理闭轨道为 $x_j^{\mathrm{true}} = N_j/Q$（最简分数，$\gcd(N_j,Q)=1$，$\gcd(Q,6)=1$，且每个 $N_j$ 为奇数）。选定参考相位 $0$ 与 $d$ 个相位 $j_1,\dots,j_d$，记维数 $n=d+1$。所有相位取**同一模数** $M=2^f 3^h$ 时：

1. **对偶格基与 $M$ 无关**：此时 $\alpha_r=\rho_r=3^{k_{j_r}}/2^{G_{j_r}}$ 与 $M$ 无关，$B_0,\epsilon_r\propto 1/M$，故对偶格矩阵 $D(M)=\frac{1}{M}D(1)$。LLL 归约给出的幺模基 $U\in GL_n(\mathbb{Z})$ **完全不依赖 $M$**。
2. **真实对偶值的同余表达式**：在 $\mathbb{Z}_{(6)}$ 中写 $x_j^{\mathrm{true}} = r_j(M) + M\frac{A_j}{Q}$（$A_j\in\mathbb{Z}$），则 $MA_j = N_j - Qr_j(M)\equiv N_j\pmod Q$，故 $A_j\equiv M^{-1}N_j\pmod Q$。对任意整数向量 $c=(c_0,c_1,\dots,c_d)\in\mathbb{Z}^n$，定义与 $M$ 无关的整数不变量

$$
S_c := \sum_{r=1}^d c_r N_{j_r} - c_0 N_0 \in \mathbb{Z}, \qquad
L_c := (x_0^+ - x_0^-)|\delta_c| + (e^\lambda-1)x_0^+\sum_{r=1}^d |c_r|\rho_r. \tag{1}
$$

由于真实轨道满足第七篇式 (11) 的全部实不等式，真实对偶值 $N_c^{\mathrm{true}}(M) := \frac{1}{Q}\left(\sum_{r=1}^d c_r A_{j_r} - c_0 A_0\right)$ 恒满足

$$
\boxed{N_c^{\mathrm{true}}(M) \in I_c(M), \qquad
N_c^{\mathrm{true}}(M) \equiv \frac{M^{-1} S_c}{Q} \pmod 1, \qquad
\operatorname{len}(I_c(M)) = \frac{L_c}{M}.} \tag{2}
$$

**定理 1（单向量精确二分）。** 设 $Q>1$，起始模数 $M_0=2^{f_0}3^{h_0}$ 满足 $L_c/M_0 < 1/3$。则向量 $c$ 严格落入以下两类之一：
1. **精确代数退化（$Q\mid S_c$）**：等价于 $\sum_{r=1}^d c_r x_{j_r}^{\mathrm{true}} - c_0 x_0^{\mathrm{true}} = S_c/Q \in \mathbb{Z}$。此时对一切 $M=2^f3^h$ 均有 $N_c^{\mathrm{true}}(M)\in\mathbb{Z}$，故 $I_c(M)\cap\mathbb{Z}\neq\emptyset$ 恒成立。相邻相位的局部递推 $2^{g_j}x_{j+1}-3x_j=1$（即 $2^{g_j}N_{j+1}-3N_j=Q$）即属此类。
2. **非退化（$Q\nmid S_c$，含近退化）**：令 $\tilde{u}\in(-Q/2,Q/2)\setminus\{0\}$ 为 $M_0^{-1}S_c\pmod Q$ 的最小绝对值代表，记 $a=v_2(\tilde{u})$（$\tilde{u}=2^a u_{\mathrm{odd}}$）。将模数翻倍 $t$ 次至 $2^t M_0$，则 $t\in\{a,a+1\}$ 中必有一处满足
   $$
   \left\|N_c^{\mathrm{true}}(2^t M_0)\right\|_{\mathbb{Z}} \ge \frac{1}{3} > \frac{L_c}{2^t M_0} = \operatorname{len}\!\left(I_c(2^t M_0)\right)
   \implies I_c(2^t M_0)\cap\mathbb{Z}=\emptyset. \tag{3}
   $$

**证明。** 翻倍 $a$ 次后 $2^{-a}\tilde{u}\equiv u_{\mathrm{odd}}\pmod Q$。若 $|u_{\mathrm{odd}}|/Q\ge 1/3$，取 $t=a$ 即证；若 $|u_{\mathrm{odd}}|/Q<1/3$，再翻倍一次得 $2^{-1}u_{\mathrm{odd}}\equiv (u_{\mathrm{odd}}\pm Q)/2\pmod Q$，其到整数距离为 $\frac{1}{2}-\frac{|u_{\mathrm{odd}}|}{2Q}>\frac{1}{3}$，取 $t=a+1$ 即证。$\square$

## 2. 幺模完备性与理想 $I_{\tilde{u}}$ 的 GCD 不变性

记带符号的 LLL 幺模对偶基为 $U_s\in GL_n(\mathbb{Z})$（将第 0 列取负，使 $(U_s\mathbf{A})_i = B_i = \sum_r c_r^{(i)}A_{j_r}-c_0^{(i)}A_0$），并定义中心余数向量与整数理想：

$$
\tilde{\mathbf{u}} := U_s\mathbf{A} - Q\mathbf{q} \in \mathbb{Z}^n \quad \bigl(q_i = \operatorname{round}(B_i/Q)\bigr), \qquad
I_{\tilde{u}} := (\tilde{u}_1,\dots,\tilde{u}_n) = g_{\tilde{u}}\mathbb{Z}. \tag{4}
$$

**命题 1（幺模完备性与互素理想）。** 对任意 $U_s\in GL_n(\mathbb{Z})$，有

$$
\boxed{\gcd(\tilde{u}_1,\dots,\tilde{u}_n, Q) = \gcd(N_0, N_{j_1},\dots,N_{j_d}, Q) = 1,} \tag{5}
$$

即 $(I_{\tilde{u}}, Q) = \mathbb{Z}$。特别地，当 $Q>1$ 时 $\tilde{\mathbf{u}}\neq\mathbf{0}$，因而 $U_s$ 中**至少存在一条基向量严格非退化（$Q\nmid S_{u^{(i)}}$）**。

**证明。** 由 $\tilde{\mathbf{u}} = U_s\mathbf{A}-Q\mathbf{q}$ 及 $U_s\in GL_n(\mathbb{Z})$ 的 GCD 不变性，得 $\gcd(\tilde{\mathbf{u}}, Q)=\gcd(U_s\mathbf{A}, Q)=\gcd(\mathbf{A}, Q)$。又 $A_j\equiv M_0^{-1}N_j\pmod Q$ 且 $\gcd(M_0,Q)=1$，故 $\gcd(\mathbf{A}, Q)=\gcd(\mathbf{N}, Q)=1$。$\square$

**精细边界。** 虽然 $\gcd(U_s\mathbf{N})=\gcd(\mathbf{N})$ 恒为奇数（每个 $N_j$ 均为奇数），但 $\tilde{\mathbf{u}}=U_s\mathbf{A}-Q\mathbf{q}$ 减去了奇数倍的 $Q\mathbf{q}$，可能把奇偶不一的分量凑成全偶。故仅靠幺模不变性不能断言 $v_2(g_{\tilde{u}})=0$（§6 实测中 300 样本有 4 例出现 $g_{\tilde{u}}=2$）。

## 3. 理论一：实格几何（Banaszczyk 转移与 Babai 舍入）

将第七篇的原格 $\Lambda=L\mathbb{Z}^n$ 与其精确对偶格 $\Lambda^*=(L^{-1})^\mathsf{T}\mathbb{Z}^n$ 写出：

$$
L = \operatorname{diag}\!\left(\frac{1}{B_0},\frac{2}{\epsilon_1},\dots,\frac{2}{\epsilon_d}\right)
\begin{pmatrix} 1 & 0 \\ -\boldsymbol{\alpha} & I_d \end{pmatrix}, \qquad
L^* = (L^{-1})^\mathsf{T} = \frac{1}{2}\begin{pmatrix} 2B_0 & 2B_0\boldsymbol{\alpha}^\mathsf{T} \\ 0 & \operatorname{diag}(\epsilon_1,\dots,\epsilon_d) \end{pmatrix}. \tag{6}
$$

于是 $\|L^* c\|_1 = \frac{1}{2}\operatorname{len}(I_c)$。

### 3.1 Banaszczyk 第一转移定理：用 $\lambda_1(\Lambda)$ 控制全部 $n$ 个对偶极小
由 Banaszczyk 转移定理（1993），$1 \le \lambda_1(\Lambda)\cdot\lambda_n(\Lambda^*) \le n$，故

$$
\boxed{\lambda_n(\Lambda^*) \le \frac{n}{\lambda_1(\Lambda)}.} \tag{7}
$$

因此，要使对偶格的**全部 $n$ 个逐次极小**同时满足 $\operatorname{len}(I_{u^{(i)}}(M_0))<1/3$（以防前排少数短向量退化而末排过长），只需原格最短向量 $\lambda_1(\Lambda)$ 足够大。展开原格向量的 $\ell_\infty$ 范数，这直接等价于**$\{2,3\}$-斜率 $(\rho_1,\dots,\rho_d)$ 的齐次同时丢番图逼近下界**：

$$
\lambda_1^{(\infty)}(\Lambda) > C \iff
\text{不存在非零整数 } k_0\in[-CB_0,\; CB_0] \text{ 使得 } \max_{1\le r\le d}\frac{\|\rho_r k_0\|_{\mathbb{Z}}}{\epsilon_r} \le \frac{C}{2}. \tag{8}
$$

若 $d$ 个相位挤在短连续块内，取 $k_0=2^{G_{d-1}}$ 使全部 $k_0\rho_r\in\mathbb{Z}$，迫使 $\lambda_1(\Lambda)\le 2^{G_{d-1}}/B_0$ 极小、对偶格严重偏斜；若 $d$ 个相位充分分离，则 $\lambda_1(\Lambda)$ 自动很大，(7) 保证全部 $n$ 行同步收缩。

### 3.2 Babai 舍入与尺度抵消
定义原空间的 Babai 整数舍入点：

$$
\mathbf{m}^* := U_s^{-1}\mathbf{q} \in \mathbb{Z}^n, \qquad
\mathbf{x}^* := \mathbf{r}(M_0) + M_0\mathbf{m}^* \in \mathbb{Z}^n. \tag{9}
$$

在原格缩放坐标中，$L(\mathbf{m}^{\mathrm{true}}-\mathbf{m}^*) = (L U_s^{-1})(\tilde{\mathbf{u}}/Q)$。设 LLL 对偶基行向量为 $v_1^*,\dots,v_n^*$，则 $L U_s^{-1}$ 的各列是其双正交基 $b_1,\dots,b_n$，由 LLL 正交缺陷界有 $\|b_i\|_2 \lesssim 2^{n/2}/\|v_i^*\|_2$。

当字在 $M_0$ 处**存活于全部 $n$ 行**时，必有 $|\tilde{u}_i/Q| \le \operatorname{len}(I_{u^{(i)}}(M_0)) = 2\|v_i^*\|_1 \le 2\sqrt{n}\|v_i^*\|_2$。相乘时 $\|v_i^*\|_2$ **精确抵消**：

$$
\|b_i\|_2\cdot\left|\frac{\tilde{u}_i}{Q}\right| \lesssim 2\sqrt{n}\cdot 2^{n/2}
\implies \Delta_r := |x_{j_r}^{\mathrm{true}} - x_{j_r}^*| \le C_n\rho_r\ell, \tag{10}
$$

其中 $C_n$ 仅依赖维数 $n$ 与基的正交缺陷，**完全不依赖 $M_0$ 与 $Q$**。

## 4. 理论二：整数理想对偶恒等式与去 $Q$ 的短窗口规约

将 $\tilde{\mathbf{u}}=U_s\mathbf{A}-Q\mathbf{q}$ 左乘 $U_s^{-1}$ 并代入 $\mathbf{N}=Q\mathbf{r}(M_0)+M_0\mathbf{A}$，无需任何近似即得连接实格几何与整数环的**精确对偶恒等式**：

$$
\boxed{\mathbf{N} - Q\mathbf{x}^* = M_0\left(U_s^{-1}\tilde{\mathbf{u}}\right), \qquad
\mathbf{x}^{\mathrm{true}} - \mathbf{x}^* = M_0\,U_s^{-1}\!\left(\frac{\tilde{\mathbf{u}}}{Q}\right).} \tag{11}
$$

由此立刻推出**理想整除 $\Rightarrow$ 同步升模同余**：对任意整除理想生成元 $g_{\tilde{u}}$ 的正整数 $D = 2^T 3^H \mid g_{\tilde{u}}$（即 $I_{\tilde{u}}\subseteq D\mathbb{Z}$），有 $U_s^{-1}\tilde{\mathbf{u}}\in D\mathbb{Z}^n$，故

$$
\mathbf{N} \equiv Q\mathbf{x}^* \pmod{DM_0} \iff \mathbf{x}^* \equiv \mathbf{r}(DM_0) \pmod{DM_0} \quad (\text{全部 } n \text{ 个相位同时成立}). \tag{12}
$$

## 5. 耦合规约定理（两套理论在同一组基上咬合）

合并定理 1、(7)、(10) 与 (11)–(12)，得到不依赖 $Q$ 的短窗口规约定理：

**定理 2（转移-理想耦合规约）。** 设 $Q>1$，选定 $d$ 个分离低点（$n=d+1$）及起始模数 $M_0=2^{f_0}3^{h_0}$。假设：
1. **实格几何条件**：原格满足 $\lambda_1(\Lambda(M_0))$ 足够大，使 LLL 对偶基 $U_s$ 的全部 $n$ 行均满足 $\operatorname{len}(I_{u^{(i)}}(M_0))<1/3$（例如满足 (7) 所控的 Banaszczyk 门槛）。
2. **多尺度存活假设**：该字在 $U_s$ 的全部 $n$ 行上，同时熬过全部模数 $2^t 3^s M_0$（$0\le t\le T,\ 0\le s\le H$）。

则必有 $D:=2^T 3^H \mid g_{\tilde{u}}$，从而 Babai 整数点 $\mathbf{x}^*$ 同时满足 $\mathbf{x}^*\equiv \mathbf{r}(DM_0)\pmod{DM_0}$ 与 $|x_{j_r}^* - x_{j_r}^{\mathrm{true}}|\le \Delta_r \le C_n\rho_r\ell$。特别地，一旦取

$$
DM_0 > \max_{0\le r\le d}(2\Delta_r + \rho_r\ell)
\quad \Longleftarrow \quad T+H = O\!\left(n + \ln\frac{\ell}{M_0}\right) = O(\ln R), \tag{13}
$$

（**彻底消去对 $\log_2 Q = O(S)$ 的依赖**），则 $\mathbf{x}^*$ 被唯一钉死为局部余数 $\mathbf{r}(DM_0)$ 的最小绝对值代表 $\tilde{\mathbf{r}}(DM_0)$，迫使 $\tilde{\mathbf{r}}(DM_0)$ 在全部 $n$ 个分离相位上同时落入 $\mathbf{x}^{\mathrm{true}}$ 周围的实数盒内。$\square$

## 6. 在 $(65,41)$ 基准上的实测验证

沿用第七篇 $(S,R)=(65,41)$、种子 `2765` 的随机样本（$d=6,\ n=7$）。

### 6.1 精确二分、理想生成元 $g_{\tilde{u}}$ 与 2-进翻倍（300 样本，$M_0=432$）
全部 4,200 条向量的同余式 (2) 与全部 300 样本的 (5)、(11) 均 100% 精确成立：

| 最小间隔 | 精确代数退化 $Q\mid S_c$（`row0` / 全基 2100 行） | `row0` 近退化数 | 清除 `row0` 所需 2-进翻倍 $t$ 分布 |
|---|---|---:|---|
| $\text{sep}\ge 1$ | 141 / 300，267 / 2100 | 18 / 300 | $t=1$: 7，$t=2$: 6，$t=3$: 2，$t=4$: 2，$t=7$: 1 |
| $\text{sep}\ge 3$ | **0 / 300，0 / 2100** | 50 / 300 | $t=1$: 23，$t=2$: 15，$t=3$: 5，$t=4$: 5，$t=5$: 1，$t=6$: 1 |

在 $\text{sep}\ge 3$ 的 300 条样本中，理想生成元 $g_{\tilde{u}}=\gcd(\tilde{u}_1,\dots,\tilde{u}_7)$ 的分布为：
- $g_{\tilde{u}}=1$（$v_2=0, v_3=0$）：**296 / 300**；
- $g_{\tilde{u}}=2$（$v_2=1, v_3=0$）：**4 / 300**；
- $v_2\ge 2$ 或 $v_3\ge 1$：**0 / 300**。

### 6.2 Banaszczyk 转移乘积与全基同时短化（100 样本，$\text{sep}\ge 3$）

| 模数 $M$ | $\lambda_1(\Lambda)$ 中位数 | $\lambda_1(\Lambda^*)$ 中位数 | $\lambda_7(\Lambda^*)$ 中位数 | $\lambda_1(\Lambda)\lambda_7(\Lambda^*)$（中位 / 最大） | 全部 7 行同时 $\operatorname{len}(I_c)<1/3$ |
|---|---:|---:|---:|---|---:|
| $432\ (4,3)$ | 10.373 | 0.0473 | 0.1082 | 1.068 / 1.334（理论 $\le 7$） | 47 / 100 |
| $5184\ (6,4)$ | 124.473 | 0.0039 | 0.0090 | 1.068 / 1.334（关于 $M$ 严格不变） | **99 / 100** |

## 7. 最终收束的两个标准开放问题

经过本篇的转移-理想规约，式 (13) 排除证书的全局完备性收束为两个可以独立对接成熟理论的精确命题：

1. **齐次同时逼近下界（驱动 §3）**：对非平衡字的分离低点组，何时能保证 $(\rho_1,\dots,\rho_d)=(3^{k_r}/2^{G_r})$ 在 $B_0$ 尺度内不存在过小齐次同时逼近分母 $k_0$，即 $\lambda_1(\Lambda(M_0))\gg n^{3/2}$。
2. **分离相位的短窗口余数不能同时落盒（驱动 §5）**：在 $DM_0=O(2^n\ell)$（仅 $O(\ln R)$ 步）尺度下，证明非平凡字的最小绝对值局部余数代表 $\tilde{r}_0(DM_0),\dots,\tilde{r}_d(DM_0)$ 不能同时落进真实轨道 $\mathbf{x}^{\mathrm{true}}$ 周围的实数盒内。与第六篇连续短块反例不同，这里的 $d+1$ 个相位在周期中彼此分离，无法共用同一条短局部整数轨道来伪造余数。
