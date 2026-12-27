# 纯对数动力学：周期映射的凹性结构

## 系统定义

去掉全部整数对象 D|c, gcd, v₂, v₃, Mᵢ, C₂₃。只保留原始动力学的实数形式：

$$h_{i+1} = h_i + w_i \ln 3 - \ln 2 + \varepsilon_i$$

其中 $\varepsilon_i = w_i \varphi(h_i)$，校正场 $\varphi(h) = \ln(1 + e^{-h}/3)$。

等价地，系统是由两个映射组成的迭代函数系统 (IFS)：
- **偶步** $f_0(h) = h - \ln 2$（平移）
- **奇步** $f_1(h) = h + \ln(3 + e^{-h}) - \ln 2$

给定周期 $S$ 的字 $w = (w_0, \dots, w_{S-1}) \in \{0,1\}^S$（奇步数 $R = \sum w_i$），周期映射为：
$$T_w = f_{w_{S-1}} \circ \cdots \circ f_{w_0} : \mathbb{R} \to \mathbb{R}$$

## 校正场 φ 的解析性质

$\varphi(h) = \ln(1 + e^{-h}/3)$ 的全部解析性质如下：

| 性质 | 表达式 | 范围 |
|------|--------|------|
| 正性 | $\varphi(h) > 0$ | 全 $\mathbb{R}$ |
| 单调性 | $\varphi'(h) = -e^{-h}/(3+e^{-h}) < 0$ | 严格递减 |
| 凸性 | $\varphi''(h) = 3e^{-h}/(3+e^{-h})^2 > 0$ | 严格凸 |
| Lipschitz | $|\varphi'(h)| < 1/3$ | 对 $h > 0$ |
| 衰减 | $\varphi(h) \sim e^{-h}/3$ | $h \to +\infty$ |
| 极大值 | $\varphi(0) = \ln(4/3) \approx 0.288$ | $h = 0$ |
| 显式反函数 | $\varphi^{-1}(y) = -\ln(3(e^y - 1))$ | $y > 0$ |

**物理含义**：$\varphi(h)$ 是 $3n+1$ 中 "+1" 的对数效应。对大 $n$（大 $h$），"+1" 相对于 $3n$ 可忽略，校正指数衰减。对小 $n$（小 $h$），"+1" 与 $3n$ 同阶，校正显著。

## 核心定理：周期映射的严格凹性

**定理 1**（凹性）. 若 $R \geq 1$，则 $T_w : \mathbb{R} \to \mathbb{R}$ 是严格凹且严格递增的。

**证明**. 分三步。

**步骤 1**：$f_1$ 的性质。
$$f_1'(h) = \frac{3}{3 + e^{-h}} \in (0, 1), \quad f_1''(h) = -\frac{3e^{-h}}{(3+e^{-h})^2} < 0$$
所以 $f_1$ 严格递增且严格凹。

**步骤 2**：$f_0$ 的性质。
$$f_0'(h) = 1, \quad f_0''(h) = 0$$
所以 $f_0$ 仿射（凹）且严格递增。

**步骤 3**：复合保持严格凹性。
若 $f$ 凹递增、$g$ 严格凹递增，则
$$(f \circ g)''(x) = f''(g(x)) \cdot (g'(x))^2 + f'(g(x)) \cdot g''(x)$$
第一项 $\leq 0$（$f'' \leq 0$, $(g')^2 > 0$），第二项 $< 0$（$f' > 0$, $g'' < 0$）。
总和 $< 0$，故 $f \circ g$ 严格凹。

同理，若 $f$ 严格凹递增、$g$ 凹递增，第一项 $< 0$。

$T_w$ 是 $f_0$（仿射递增）和 $f_1$（严格凹递增）的复合，至少含一个 $f_1$ 因子（$R \geq 1$），故 $T_w$ 严格凹且严格递增。$\square$

## 推论 1：唯一实不动点

**定理 2**（存在唯一性）. 若 $\lambda := S\ln 2 - R\ln 3 > 0$，则 $T_w$ 在 $\mathbb{R}$ 上恰有一个不动点 $h_0^*$。

**证明**. 定义 $g(h) = T_w(h) - h$。由定理 1，$g$ 严格凹。计算边界行为：

**当 $h \to -\infty$**：所有 $\varepsilon_i \to \varphi(-\infty) = +\infty$... 更精确地，取 $h \to -\infty$，每个奇步的增量趋于 $\ln(3 + e^{-h}) - \ln 2 \to +\infty$，所以 $T_w(h) - h \to +\infty$。特别地，$g(h) > 0$ 对充分小的 $h$。

**当 $h \to +\infty$**：所有 $\varepsilon_i \to 0$，所以 $T_w(h) \approx h + R\ln 3 - S\ln 2 = h - \lambda$，因此 $g(h) \to -\lambda < 0$。

由中值定理，$g$ 至少有一个零点。由 $g$ 严格凹，至多两个零点。但 $g(h) \to +\infty$（$h \to -\infty$）和 $g(h) \to -\lambda < 0$（$h \to +\infty$）意味着 $g$ 只从正跨过零到负一次，故恰好一个零点 $h_0^*$。$\square$

**注**：存在唯一性不依赖收缩映射定理。凹性直接给出全局结构：$g$ 有唯一极大值 $h_{\max} < h_0^*$，在 $(-\infty, h_0^*)$ 上 $g > 0$（轨道朝不动点收缩），在 $(h_0^*, +\infty)$ 上 $g < 0$（轨道朝不动点回落）。

## 推论 2：普遍乘子对偶

**定理 3**（对偶）. 在不动点 $h_0^*$ 处：
$$T_w'(h_0^*) = \frac{3^R}{2^S} = e^{-\lambda}$$

且这等于：
$$\lambda = \sum_{i=0}^{S-1} \varepsilon_i = -\ln T_w'(h_0^*)$$

**证明**. 在不动点处，链式法则给出
$$T_w'(h_0^*) = \prod_{i:\, w_i = 1} f_1'(h_i^*) = \prod_{i:\, w_i = 1} \frac{3}{3 + e^{-h_i^*}}$$

取对数：
$$\ln T_w' = R\ln 3 - \sum_{i:\, w_i=1} \ln(3 + e^{-h_i^*})$$

另一方面，周期闭合条件 $h_S = h_0$ 给出（伸缩求和）：
$$0 = R\ln 3 - S\ln 2 + \sum \varepsilon_i$$

且 $\varepsilon_i = w_i[\ln(3 + e^{-h_i}) - \ln 3]$，所以
$$\sum_{w_i=1} \ln(3 + e^{-h_i^*}) = R\ln 3 + \sum \varepsilon_i = R\ln 3 + \lambda$$

代入：
$$\ln T_w' = R\ln 3 - (R\ln 3 + \lambda) = -\lambda$$

故 $T_w' = e^{-\lambda} = 3^R/2^S$。$\square$

**对偶的含义**：$\lambda$ 同时是三个量：

| 角色 | 表达式 | 含义 |
|------|--------|------|
| 数论常数 | $S\ln 2 - R\ln 3$ | 对数线性型（由 $\log_2 3$ 的超越性保证 $>0$）|
| 校正预算 | $\sum \varepsilon_i$ | 全部 "+1" 效应的总量 |
| 稳定性参数 | $-\ln T_w'$ | 乘子的负对数 |

## 推论 3：凹轨道剖面

**定理 4**. 对每个 $i = 0, 1, \dots, S-1$，部分映射 $h_i(h_0) = T_w^{(i)}(h_0)$ 是 $h_0$ 的凹函数。特别地，$h_{\min}(h_0) = \min_i h_i(h_0)$ 也是 $h_0$ 的凹函数。

**证明**. $T_w^{(i)} = f_{w_{i-1}} \circ \cdots \circ f_{w_0}$ 是凹递增函数的复合，故凹。凹函数的逐点极小仍然凹（$\min_i f_i$ 凹当每个 $f_i$ 凹）。$\square$

**含义**：在不动点 $h_0^*$ 处，轨道最小值 $h_{\min}^* = h_{\min}(h_0^*)$ 是由凹函数在特定点的取值。凹性限制了 $h_{\min}$ 能多小（它不能比切线预测的更小）。

## 轨道分解：线性剖面 + 校正阶梯

定义线性前缀和（只依赖字 $w$）：
$$\sigma_i = \sum_{j < i} (w_j \ln 3 - \ln 2)$$

则轨道高度分解为：
$$h_i = h_0 + \sigma_i + \sum_{j < i} \varepsilon_j$$

三个分量：
1. **初始高度** $h_0$：由不动点条件唯一确定
2. **线性锯齿** $\sigma_i$：只依赖字 $w$，奇步升 $\ln 3 - \ln 2 \approx 0.405$，偶步降 $\ln 2 \approx 0.693$
3. **校正阶梯** $\sum_{j<i} \varepsilon_j$：单调递增（$\varepsilon_j \geq 0$），总增量恰为 $\lambda$

线性锯齿 $\sigma_i$ 是字 $w$ 的"骨架"，校正阶梯是 "+1" 效应的累积。轨道最小值近似出现在 $\sigma_i$ 最小的位置——即偶步累积最多而奇步补偿不足的地方。

## 校正集中效应

由 $\varphi$ 严格递减，校正与高度**反序**：高度最小的位置贡献最大的校正。

设奇位置按高度排序为 $h_{(1)} \leq h_{(2)} \leq \cdots \leq h_{(R)}$，对应校正 $\varepsilon_{(1)} \geq \varepsilon_{(2)} \geq \cdots \geq \varepsilon_{(R)}$。

**极端情况**：
- **单点集中**：若 $\varepsilon_{(1)} \approx \lambda$，则 $h_{(1)} \approx \varphi^{-1}(\lambda) \approx \ln(1/(3\lambda))$，其余 $h_{(j)} \gg h_{(1)}$。校正预算几乎全部"花在"轨道最低点。
- **均匀分配**：若各 $\varepsilon_{(j)} \approx \lambda/R$，则 $h_{(j)} \approx \varphi^{-1}(\lambda/R) \approx \ln(3R/\lambda)$。轨道元素高度接近均匀。

由 Jensen 不等式（$\varphi$ 凸）：
$$\frac{\lambda}{R} = \frac{1}{R}\sum \varphi(h_i) \geq \varphi(\bar{h})$$
其中 $\bar{h} = \frac{1}{R}\sum_{w_i=1} h_i$ 是奇位置的平均高度。

这给出 $\bar{h} \geq \varphi^{-1}(\lambda/R) \approx \ln(3R/\lambda)$。对近收敛分数的周期（$\lambda \approx 1/R$），得 $\bar{h} \geq 2\ln R + \ln 3$，即**奇位置元素的几何均值至少为 $3R^2$ 量级**。

## V = e^{-h} 坐标下的 Möbius 结构

变量替换 $V = e^{-h} = 1/x$ 将系统变为 Möbius 变换的 IFS：
- **偶步**：$V \mapsto 2V$（矩阵 $M_0 = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix}$）
- **奇步**：$V \mapsto \frac{2V}{3+V}$（矩阵 $M_1 = \begin{pmatrix} 2 & 0 \\ 1 & 3 \end{pmatrix}$）

两个矩阵都是**上三角**的（$b = 0$），故乘积也是上三角的：
$$M_w = M_{w_{S-1}} \cdots M_{w_0} = \begin{pmatrix} 2^S & 0 \\ c(w) & 3^R \end{pmatrix}$$

其中 $c(w)$ 是 (2,1) 分量——Collatz 旋转常数。

**谱不变性**：$M_w$ 的特征值恒为 $2^S$ 和 $3^R$，与字 $w$ 无关。行列式 $= 2^S \cdot 3^R$，迹 $= 2^S + 3^R$，特征多项式——全部与字无关。唯一依赖 $w$ 的是 $c(w)$，它决定不动点 $V^* = D/c(w)$。

这验证了之前发现的谱刚性——但这里它是**纯实数结构**：Möbius 变换是实解析映射，谱不变性是复合上三角矩阵的直接结果。

## 核心图像：凹曲线与对角线的唯一交点

综合以上结果，纯对数动力学的核心图像是：

**$g(h) = T_w(h) - h$ 是严格凹函数**，从 $+\infty$（$h \to -\infty$）单调递减到 $-\lambda$（$h \to +\infty$），中间恰过零一次。

这个零点 $h_0^*$ 就是系统的唯一实周期轨道的初始高度。整数周期的问题等价于：**$e^{h_0^*}$ 是否为正整数？**

凹性意味着：
1. $g$ 在 $h_0^*$ 左侧递减越来越快（曲率向下）
2. 切线 $g'(h_0^*) = e^{-\lambda} - 1 \approx -\lambda$ 控制局部行为
3. 对 $w$ 的微扰使 $h_0^*$ 移动约 $\Delta h_0^* \sim 1/\lambda$（对近收敛分数，这约为 $R$）

而对数整数格 $\ln\mathbb{Z}^+ = \{0, \ln 2, \ln 3, \ln 4, \dots\}$ 在 $h \approx 2\ln R$ 处的间距约为 $1/R^2$。

**单bit 扰动** $\Delta h_0^* \sim R$ 相当于跨越约 $R^3$ 个格点。这是整数周期稀缺的对数几何原因——凹曲线与对角线的交点对字的变化高度敏感，而整数格的间距太密。
