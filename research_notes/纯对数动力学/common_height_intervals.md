# 纯对数动力学 VII · 共同高度参数、绝对高度区间与非齐次整数格

接续[第五篇](log_tensor_geometry.md)和[第六篇](multiscale_descents.md)。第六篇的反例表明，仅靠按高度排序后的有向余数下降次数 $D_M$，无法仅凭近临界性、高块熵和校正集中排除整片大尺度窗口上的零下降字。本文切换视角：**不再孤立统计余数下降次数，而是保留所有相位共享同一个实数高度参数 $x_0$ 及其绝对高度区间 $[x_0^-, x_0^+]$**，将局部 $2$-进/$3$-进同余条件转化为单参数区间交集、非齐次整数格（几何数论）与 $\{2,3\}$-丢番图逼近问题。

| 问题 | 本篇结论 | 位置 |
|---|---|---|
| 共同高度参数如何绕开 $\lambda\to 0^+$ 导致的区间膨胀？ | 虽然 $x_0\in[m_\circ,\ell]$ 宽度为 $O(R/\lambda)$，但给定 $x_0$ 后任意相位相对区间宽度至多 $(e^\lambda-1)\rho_j\ell \approx \rho_j R/(6L)$，**$\lambda$ 完全抵消**。低点只需 $M=O(R)$（窗口长度 $O(\ln R)$）即可使占空比小于 $1$。 | §1 |
| 能否直接排除第六篇的零下降反例？ | 能。连续核心 $A$ 的同步同余合并为单一有效模数 $M_{\mathrm{eff}}=2^{G_{k-1}+f}3^h$，局部整数代表 $n_0$ 与下一格点 $n_0+M_{\mathrm{eff}}$ 均落在 $[m_\circ,\ell]$ 之外，即使 $D_M=0$ 也直接排除。 | §2 |
| 多相位耦合如何接入区间交集与整数格？ | 可写为单变量梳状区间集交集 + 累积校正单调链，等价于 $(d+1)$ 维非齐次格 $\Lambda$ 的单位 $\ell_\infty$ 盒交集 $\|Lm-t\|_\infty\le 1$；结合 Rhin 下界，仅需 $d\gtrsim 14.3\log_2 R$ 个分离低点即可使盒体积/余体积比跌破 $1$。 | §3–§4 |
| 在第五篇同一基准上的筛选力如何？ | 在 $(S,R)=(65,41)$ 的 300 条样本上，$M=144$ 时仅用前 10 低点即排除 300/300（第五篇需至 $M=10368$ 才达 300/300，且在 $M=144$ 为 0/300）。 | §5 |
| 是否已推出非平凡整数周期不存在？ | 尚未。体积比 $<1$ 不自动推出盒内无格点，且需建立低点“聚集 vs. 分散”的统一二分定理与对偶短向量确定性排除条件。 | §6 |

## 1. 统一记号与 $\lambda$ 抵消引理

沿用第五、六篇记号：$g_j\ge 1$ 为奇步间距，$\sum_{j=0}^{R-1} g_j=S$，$L=\ln 2$，$N=\ln 3$，$\theta=\log_2 3$，$\lambda=SL-RN>0$。奇步前正实数满足 $2^{g_j}x_{j+1}=3x_j+1$，$y_j=\ln x_j$，$\varepsilon_j=\ln(1+1/(3x_j))$，$\sum_j \varepsilon_j=\lambda$。在整数假设 $Q=1$ 下，对任意选定窗口 $(f_j,h_j)$ 与模数 $M_j=2^{f_j}3^{h_j}$，第五篇式 (4) 给出唯一局部剩余类 $r_j\in[0,M_j)$ 使 $x_j\equiv r_j\pmod{M_j}$。

选定参考相位 $0$（下文常取全局最低点，即 $x_0=m$）。对任意相位 $j$，设从 $0$ 正向循环到 $j$ 经过 $k_j\in\{0,\ldots,R-1\}$ 个奇步、总计 $G_j=\sum_{t=0}^{k_j-1}g_t$ 步，定义纯由字决定的有理倍率与累积校正：

$$
\rho_j := \frac{3^{k_j}}{2^{G_j}}, \qquad E_j := \sum_{t=0}^{k_j-1}\varepsilon_t \in [0,\lambda]. \tag{1}
$$

对对数递推 $y_{t+1}-y_t=\ln 3-Lg_t+\varepsilon_t$ 求和并取指数，得所有相位与**共同高度参数** $x_0$ 的精确耦合：

$$
\boxed{x_j = \rho_j e^{E_j} x_0 \in \left[\rho_j x_0,\; e^\lambda \rho_j x_0\right].} \tag{2}
$$

由[第一篇](log_constraints.md)与[第二篇](log_theory.md)式 (6)，参考最低点 $x_0=m$ 落在通用绝对高度区间内：

$$
x_0 \in [m_\circ,\;\ell(S/R)], \qquad m_\circ=\frac{1-(2/3)^R}{e^\lambda-1}. \tag{3}
$$

由[第三篇](baker_diophantine.md)式 (12)，对最简分数 $S/R$ 有 $\ell(S/R)\le\frac{(1+\lambda)(1+L/R)R}{6L\lambda}$。代入 (2) 即得关键的 **$\lambda$ 抵消界**：

$$
\boxed{\Delta_j(x_0) := (e^\lambda-1)\rho_j x_0 \le (e^\lambda-1)\rho_j \ell(S/R)
\le \frac{e^\lambda-1}{\lambda}\cdot\frac{(1+\lambda)(1+L/R)}{6L}\,\rho_j R
\approx \frac{\rho_j R}{6L}.} \tag{4}
$$

**尺度分离的含义。**
1. 单个参考点 $x_0$ 自身的绝对不确定宽度 $\ell-m_\circ \asymp R/\lambda$ 随 $1/\lambda$ 增长，由第三篇 Rhin 界控制为 $O(R^{14.3})$。
2. 但一旦把 $x_0$ 视为共同参数，其余任意相位 $x_j$ 的条件区间宽度 $\Delta_j(x_0)$ 中 **$\lambda$ 完全抵消**，仅与 $\rho_j R$ 成正比（约 $0.2404\,\rho_j R$）。对低点（$\rho_j=O(1)$），只需 $M_j = O(R)$（即 $f_j+h_j=O(\ln R)$ 的短窗口，而不必追踪到 $O(\ln(1/\lambda))$），就能保证 $\Delta_j(x_0) < M_j$，从而每个给定 $x_0$ 至多命中一个同余格点。

## 2. 直接排除第六篇的零下降反例

在[第六篇](multiscale_descents.md)§3 的反例中，最低的 $k$ 个相位组成连续片段 $A$，前后由保护段 $B$ 和 $1^F$ 夹住，并构造了一段局部正整数轨道 $n_0,\ldots,n_{k-1}$ 满足同一局部字。由于连续片段上真实闭轨道与局部整数轨道满足完全相同的仿射递推 $x_j=\rho_j x_0+c_j$ 与 $n_j=\rho_j n_0+c_j$，相减即得精确关系：

$$
x_j - n_j = \rho_j(x_0 - n_0) = \frac{3^j}{2^{G_j}}(x_0 - n_0) \qquad (0\le j < k).
$$

若 $x_0$ 与 $x_j$ 同时满足模 $M=2^f3^h$ 的同余条件 $x_j\equiv n_j\pmod{2^f3^h}$（取 $f\ge G_j$），则要求 $2^{G_j}\mid (x_0-n_0)/M$，故整段连续核心 $A$ 的同余约束自动合并为 $x_0$ 上的单一有效模数：

$$
\boxed{x_0 \equiv n_0 \pmod{M_{\mathrm{eff}}}, \qquad M_{\mathrm{eff}} = 2^{G_{k-1}+f}3^h.} \tag{5}
$$

将 (5) 与绝对高度区间 (3) 直接求交 $[m_\circ,\ell]\cap(n_0+M_{\mathrm{eff}}\mathbb{Z})$：

- **渐近情形**（第六篇定理取 $k=\lfloor\ln R/(4\ln 3)\rfloor \Rightarrow R\approx 81^k$，沿主收敛分数 $\lambda\asymp 1/R$）：有 $m_\circ\asymp R\approx 81^k$、$\ell\asymp R^2\approx 6561^k$。但反例的局部代表满足 $n_0 < 8\cdot 48^k < m_\circ$（严格偏小）；而取矩形上角 $f=4k, h=5k$ 时，$M_{\mathrm{eff}}\approx 2^{(4+\theta)k}3^{5k}\approx 11664^k > \ell$（下一格点严格偏大）。
- **有限验证样本**（第六篇 §5 表中三组具体字）：局部整数代表 $n_0\ge 2^{4k}$ 本身已远超 $\ell(S/R)$，同样落空：

| $(S,R)$ | $k$ | $\log_{10} m_\circ$ | $\log_{10}\ell$ | $\log_{10}(8\cdot 48^k)$ | $\log_{10} M_{\mathrm{eff}}$ ($f=4k,h=5k$) |
|---|---:|---:|---:|---:|---:|
| $(485,306)$ | 8 | 2.99 | 4.86 | 14.35 | 32.53 |
| $(24727,15601)$ | 48 | 4.74 | 8.31 | 81.60 | 195.21 |
| $(301994,190537)$ | 72 | 7.19 | 11.85 | 121.95 | 292.81 |

因此，无论在渐近尺度还是有限样本中，均有 $[m_\circ,\ell]\cap(n_0+M_{\mathrm{eff}}\mathbb{Z})=\emptyset$。**即使整片大模数矩形上零下降（$D_M=0$），绝对高度区间依然能直接排除该反例。**

## 3. 区间交集理论：梳状集、单调链与局部主序收紧

对任意选定的 $d$ 个相位 $j_1,\ldots,j_d$（允许在周期中彼此远离），写入 $x_{j_r}=r_r+m_r M_r$（$m_r\in\mathbb{Z}_{\ge 0}$）。将 (2) 拉回共同高度参数 $x_0$，每个相位定义一个**周期梳状区间集**：

$$
\mathcal{I}_r := \bigcup_{m_r\in\mathbb{Z}_{\ge 0}}
\left[e^{-\lambda}\frac{r_r + m_r M_r}{\rho_r},\; \frac{r_r + m_r M_r}{\rho_r}\right]. \tag{6}
$$

$\mathcal{I}_r$ 的周期为 $M_r/\rho_r$，在高度 $x_0$ 处的区间宽度为 $(1-e^{-\lambda})x_0$，**占空比**为

$$
\eta_r(x_0) = (1-e^{-\lambda})\frac{\rho_r x_0}{M_r} \lesssim \frac{\rho_r R}{6L M_r}.
$$

全部相位同时落在各自同余格中的必要条件是单变量交集非空：

$$
\boxed{[x_0^-,x_0^+] \;\cap\; (r_0+M_0\mathbb{Z}) \;\cap\; \bigcap_{r=1}^d \mathcal{I}_r \neq \emptyset.} \tag{7}
$$

### 3.1 累积校正单调链
若将选定相位按从 $0$ 出发的正向循环时间排序为 $0 < k_{j_1} < k_{j_2} < \cdots < k_{j_d} < R$，则 $0 \le E_{j_1} \le E_{j_2} \le \cdots \le E_{j_d} \le \lambda$。令归一化高度 $u_r := x_{j_r}/\rho_r = e^{E_{j_r}}x_0$，则 (7) 可严格加强为**单调链约束**：

$$
\boxed{x_0 \le \frac{r_1+m_1 M_1}{\rho_1} \le \frac{r_2+m_2 M_2}{\rho_2} \le \cdots \le \frac{r_d+m_d M_d}{\rho_d} \le e^\lambda x_0.} \tag{8}
$$

在逐个扫描候选 $x_0$ 时，每经过一个相位即可将下一步的下界从 $x_0$ 抬高到当前最小可行 $u_r$，显著压缩后续窗口宽度。

### 3.2 结合第四篇有限主序压缩先验区间 $[x_0^-,x_0^+]$
通用区间 $[m_\circ,\ell]$ 在高振幅集中字上可能很宽。若已知包含最低 $k$ 个相位的子集 $J$ 及它们的相对倍率 $\rho_j$，且参数满足[第四篇](log_theory_iv.md)定理 1（平衡部分和 $P_k^*$ 为真下界），则由 $\lambda P_k^* \le \sum_{j\in J}\varepsilon_j \le \lambda$ 与 (2) 得：

$$
\sum_{j\in J}\ln\!\left(1+\frac{1}{3e^\lambda\rho_j x_0}\right) \le \lambda,
\qquad
\lambda P_k^* \le \sum_{j\in J}\ln\!\left(1+\frac{1}{3\rho_j x_0}\right). \tag{9}
$$

两式左/右端均关于 $x_0$ 严格递减，可直接反解出仅依赖子集 $J$ 的局部绝对高度区间 $[x_0^-(J), x_0^+(J)]$，其两端比值约为 $e^\lambda / P_k^*$，不再依赖整个周期的未知中段。

## 4. 非齐次整数格与 $\{2,3\}$-丢番图逼近

将 $x_0=r_0+m_0 M_0$ 与 $x_{j_r}=r_r+m_r M_r$ 代入 (2)，除以 $M_r$，记

$$
\alpha_r := \frac{\rho_r M_0}{M_r} = \frac{3^{k_{j_r}+h_0-h_r}}{2^{G_{j_r}+f_r-f_0}}, \qquad
\gamma_r := \frac{\rho_r r_0 - r_r}{M_r}, \qquad
\epsilon_r := (e^\lambda-1)\frac{\rho_r x_0^+}{M_r}. \tag{10}
$$

则 $m_0,\ldots,m_d\in\mathbb{Z}$ 必须满足同时非齐次丢番图不等式：

$$
\boxed{|m_0 - \bar{m}_0| \le B_0, \qquad
0 \le m_r - \alpha_r m_0 - \gamma_r \le \epsilon_r \quad (r=1,\ldots,d),} \tag{11}
$$

其中 $\bar{m}_0 = \frac{x_0^+ + x_0^- - 2r_0}{2M_0}$，$B_0 = \frac{x_0^+ - x_0^-}{2M_0}$。

### 4.1 格体积与余体积比
定义 $(d+1)$ 维整数格 $\Lambda = L\mathbb{Z}^{d+1}$ 与目标向量 $t\in\mathbb{R}^{d+1}$：

$$
L = \operatorname{diag}\!\left(\frac{1}{B_0},\frac{2}{\epsilon_1},\ldots,\frac{2}{\epsilon_d}\right)
\begin{pmatrix} 1 & 0 \\ -\boldsymbol{\alpha} & I_d \end{pmatrix}, \qquad
t = \left(\frac{\bar{m}_0}{B_0},\; \frac{2\gamma_1+\epsilon_1}{\epsilon_1},\;\ldots,\;\frac{2\gamma_d+\epsilon_d}{\epsilon_d}\right)^\mathsf{T}.
$$

则 (11) 等价于非齐次最近向量盒问题 $\|Lm - t\|_\infty \le 1$。单位 $\ell_\infty$ 盒体积与格余体积之比为：

$$
\boxed{\frac{\operatorname{Vol}([-1,1]^{d+1})}{\det\Lambda}
= \frac{x_0^+ - x_0^-}{M_0}\prod_{r=1}^d \epsilon_r
\lesssim \frac{R}{6L\lambda M_0}\prod_{r=1}^d\left(\frac{\rho_r R}{6L M_r}\right).} \tag{12}
$$

由第三篇 Rhin 界 $\lambda > 1/(484 R^{13.3})$，前置因子至多为 $O(R^{14.3}/M_0)$。因此只要取 $d \gtrsim 14.3\log_2 R$ 个低点并选 $M_r \ge 0.5\rho_r R$（使每个 $\epsilon_r\le 1/2$），盒体积与余体积之比就会指数级跌破 $1$。

### 4.2 对偶格短向量的一行确定性证书与 Minkowski $\ell_1$ 存在性

不依赖枚举 $m_0$，也可通过对偶格 $\Lambda^*$ 构造确定性反证。任取整数向量 $c=(c_1,\ldots,c_d)\in\mathbb{Z}^d$ 与 $c_0\in\mathbb{Z}$（通常取 $c_0=\operatorname{round}\!\left(\sum_{r=1}^d c_r\alpha_r\right)$），残差 $\delta_c := \sum_{r=1}^d c_r\alpha_r - c_0$。对 (11) 做线性组合 $\sum_{r=1}^d c_r m_r - c_0 m_0 \in \mathbb{Z}$，立得它必须落入区间

$$
I_c := \left[\sum_{c_r<0} c_r\epsilon_r,\; \sum_{c_r>0} c_r\epsilon_r\right]
+ \sum_{r=1}^d c_r\gamma_r
+ \delta_c \left[\bar{m}_0 - B_0,\; \bar{m}_0 + B_0\right]. \tag{13}
$$

**若 $I_c \cap \mathbb{Z} = \emptyset$，则该字不可能支撑 $Q=1$ 的整数周期。** 这把高维盒交集压缩成了一条可精确有理数核验的单维整数空集证书。

**短向量的确定性存在定理（Minkowski $\ell_1$ 界）。** 区间 $I_c$ 的长度为
$$\operatorname{len}(I_c) = 2B_0\left|\sum_{r=1}^d c_r\alpha_r - c_0\right| + \sum_{r=1}^d |c_r|\epsilon_r,$$
恰好是 $(d+1)$ 维对偶格向量 $v(c_0,c)=\bigl(2B_0\delta_c,\ \epsilon_1 c_1,\ \ldots,\ \epsilon_d c_d\bigr)^\mathsf{T}$ 的 $\ell_1$ 范数，其格行列式为 $|\det D| = 2B_0\prod_{r=1}^d\epsilon_r$。由于 $(d+1)$ 维单位 $\ell_1$ 交叉多胞体体积为 $2^{d+1}/(d+1)!$，Minkowski 凸体定理保证：只要

$$
\boxed{2B_0\prod_{r=1}^d \epsilon_r < \frac{1}{(d+1)!},} \tag{14}
$$

就**必定存在**非零整数向量 $(c_0,c)$ 使 $\operatorname{len}(I_c)<1$。设 $\epsilon_r\le\epsilon\approx \rho_r R/(6LM)$，将 $(d+1)!\,\epsilon^d$ 关于 $d$ 取极小（在 $d\approx 1/\epsilon$ 处达 $\sim e^{-1/\epsilon}$），可见只需 $1/\epsilon \gtrsim \ln(2B_0)$，即

$$
M \gtrsim R\ln(R/\lambda) = O(R\ln R)
$$

（结合 Rhin 下界，窗口总长度仍仅为 $O(\ln R)$），即可确定性保证宽度小于 $1$ 的对偶向量存在。

**实操中的两个细节。**
1. **相邻相位的平凡递推陷阱**：若所选相位包含相邻对 $j,j+1$（或短连续块），则 $\alpha_{j+1}/\alpha_j = 3/2^{g_j}$，向量 $2^{g_j}e_{j+1}-3e_j$ 满足 $\delta_c=0$，极易占据 LLL 归约基的前排；但它对应的是必然成立的局部方程 $2^{g_j}x_{j+1}-3x_j=1$，$I_c$ 必然包含精确整数、无法排除。因此构造对偶格时应对选定相位施加最小循环间隔，或在检查中跳过平凡局部递推向量。
2. **仿射端点收紧**：式 (11) 中真实误差 $\epsilon_r(x_0)=(e^\lambda-1)\frac{\rho_r}{M_r}(r_0+m_0 M_0)$ 是 $m_0$ 的仿射函数，而非固定取 $x_0^+$。将 $N_c$ 的上下界写成 $m_0$ 的仿射函数后取两端点 $m_0^-, m_0^+$ 的凸包，可在 $m_0^-\ll m_0^+$ 时进一步压窄 $I_c$。

### 4.3 $\{2,3\}$-斜率在聚集与分散情形下的行为差异
斜率 $\alpha_r = 3^{k_{j_r}+h_0-h_r}/2^{G_{j_r}+f_r-f_0}$ 是 $\{2,3\}$-有理数：
- **低点聚集**（$k_{j_r}, G_{j_r}$ 很小）：$\alpha_r$ 分母小，高维格退化为 §2 的一维合并模数 $M_{\mathrm{eff}}$。
- **低点分散**（$k_{j_r}, G_{j_r}\gg f_r, h_r$）：$\alpha_r$ 具有巨大的互素分子与分母，在 $m_0 \le B_0 \ll 2^{G_{j_r}}$ 尺度内表现为真正的丢番图无理数，且 Baker 型线性型下界直接限制 $\rho_r = 3^{k_{j_r}}2^{-G_{j_r}}$ 贴近 $1$ 或小有理数的程度，防止多个分离相位退化到同一低维子格。

## 5. 对照验证与 LLL 对偶证书实测

### 5.1 共同高度参数区间交集：与第五篇同一基准对照
在[第五篇](log_tensor_geometry.md)§6 的同一基准——$(S,R)=(65,41)$、随机种子 `2765` 的 300 条有序间距样本上测试式 (7) 与 (8)（仅使用通用区间 $[m_\circ,\ell]$、字步数 $G_j$ 和局部余数 $r_j\bmod M$，不求周期精确分子）。此处 $\ell\approx 867.140$，临界相对宽度 $(e^\lambda-1)\ell \approx 9.997 \approx R/(6L)=9.858$。

| 窗口 $(f,h)$ 与模数 $M$ | 第五篇（有向差 + 全部主序前缀） | 共同高度参数（前 5 低点） | 前 5 低点 + 单调链 (8) | 共同高度参数（前 10 低点） | 共同高度参数（全部相位） |
|---|---:|---:|---:|---:|---:|
| $(2,1),\ M=12$ | 未列（$<144$ 为 0） | 0 / 300 | 10 / 300 | 0 / 300 | 0 / 300 |
| $(2,2),\ M=36$ | 0 / 300 | 145 / 300 | 191 / 300 | 219 / 300 | 220 / 300 |
| $(3,2),\ M=72$ | 0 / 300 | 268 / 300 | 268 / 300 | 296 / 300 | 296 / 300 |
| $(4,2),\ M=144$ | 0 / 300 | 286 / 300 | 286 / 300 | **300 / 300** | **300 / 300** |

在第五篇中，这 300 个样本到 $M=432$ 才开始有排除（254/300），直到 $M=10368$ 才达 300/300；而引入共同高度参数后，在模数缩小 72 倍的 $M=144$ 处、仅取前 10 个低点就已经全部排除。在刚刚跨过临界宽度 $9.997$ 的 $M=12$ 处，单调链 (8) 已能产生首批排除。

### 5.2 式 (13) LLL 对偶格证书实测（全程零枚举 $m_0$）
在 $(65,41)$（300 条样本）与更大周期 $(485,306)$（$\ell\approx 72058$，100 条样本）上直接运行 LLL 归约对偶基，并用精确有理数 `Fraction` 核验式 (13)：

| $(S,R)$、样本数 | 窗口 $(f,h)$ 与模数 $M$ | 相位配置 $(d,\ \text{最小间隔})$ | 式 (13) 排除数 | 证书中位宽度 $\operatorname{len}(I_c)$ |
|---|---|---|---:|---:|
| $(65,41)$，300 | $(4,2),\ M=144$ | $d=10,\ \text{sep}\ge 2$ | 285 / 300 | 0.4244 |
| $(65,41)$，300 | $(4,3),\ M=432$ | $d=6,\ \text{sep}\ge 1$ | 297 / 300 | 0.1216 |
| $(65,41)$，300 | $(4,3),\ M=432$ | $d=6,\ \text{sep}\ge 3$ | **300 / 300** | 0.1490 |
| $(65,41)$，300 | $(5,3),\ M=864$ | $d=6,\ \text{sep}\ge 1$ | 298 / 300 | 0.0628 |
| $(65,41)$，300 | $(5,3),\ M=864$ | $d=6,\ \text{sep}\ge 3$ | **300 / 300** | 0.0745 |
| $(485,306)$，100 | $(6,4),\ M=5184$ | $d=8,\ \text{sep}\ge 5$ | 98 / 100 | 0.1704 |
| $(485,306)$，100 | $(7,4),\ M=10368$ | $d=8,\ \text{sep}\ge 5$ | **100 / 100** | 0.0852 |
| $(485,306)$，100 | $(7,5),\ M=31104$ | $d=8,\ \text{sep}\ge 5$ | **100 / 100** | 0.0283 |

表中清楚印证了 §4.2 的相邻递推陷阱：在 $(65,41)$ 的 $M=432$ 与 $M=864$ 上，`sep>=1` 各有 2–3 条样本漏网；强制 `sep>=3` 后仅用 $d=6$ 个低点即全部排除。以 $(65,41),\ M=432$ 的第 1 条样本为例，选定 6 个分离低相位 $(6,9,12,26,30,15)$，LLL 给出的排除向量仅为
$$(c_0;\ c_1,\ldots,c_6) = (6;\ -1,\ 1,\ 1,\ 0,\ 0,\ 0),$$
仅用 3 个非零系数即得 $\delta_c = -0.034423828125$，$I_c \approx [2.2044,\; 2.4827]$（宽度 $0.2783$），严格避开整数 $2$ 与 $3$。

**复核脚本。** 在本目录运行仅依赖 Python 标准库的 [verify_common_height.py](verify_common_height.py)：

~~~powershell
python -B .\verify_common_height.py
~~~

## 6. 理论边界与下一步问题

本篇给出了方法框架与显著的有限尺度增益，但距离建立针对一般非平凡整数周期的全局排除定理仍有三个核心缺口：

1. **短向量存在（$\operatorname{len}(I_c)<1$）不自动等价于 $I_c\cap\mathbb{Z}=\emptyset$。** 式 (14) 已将短对偶向量的存在性做成确定性命题，但要保证区间避开整数，仍需控制非齐次平移项 $\sum c_r\gamma_r + \delta_c\bar{m}_0 \pmod 1$ 的非退化性——特别是证明对非平凡字，不可能在 Minkowski 第二定理给出的多条线性无关逐次极小短向量 $c^{(1)},\ldots,c^{(k)}$ 上**同时**落入 $0\pmod 1$ 的窄邻域（正如平凡周期 $1\to 2\to 1$ 必然命中）。
2. **低点“聚集 vs. 分散”的统一二分定理。** 低点挤在连续短块内时退化为 §2 的一维合并模数（需 $M_{\mathrm{eff}} > x_0^+ - x_0^-$，即窗口跨度达 $\ln(R/\lambda)$ 量级）；低点充分分散时才由 §4 的高维格与 $O(\ln R)$ 窗口起效。需要按低点集的时间跨度或分离度给出覆盖全部字的二分框架。
3. **高振幅/强集中字的自适应模数选取。** 当振幅 $W$ 很大时，多数相位 $\rho_j\gg 1$，固定小模数 $M$ 下只有极少数点满足 $\eta_j<1$。需要把“按相位自适应取 $M_j\asymp \rho_j R$”与 §3.2 的局部主序区间 $[x_0^-(J), x_0^+(J)]$ 联合分析。
