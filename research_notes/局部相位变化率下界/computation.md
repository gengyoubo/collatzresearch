# 局部相位变化率与相位能量 𝒱 的计算考察

2026-12-23。定义完全沿用 [carry_energy.md](../三层纤维积重组/carry_energy.md) 与 [phase_gluing.md](../三层纤维积重组/phase_gluing.md)：预测 $L_t$、模 6 局部类 $r_t$、最近舍入 $n_t$、缺陷 $6e_t=a_tn_t+w_t-2n_{t+1}$、$H_t=3^{h_t}$（$\min h=0$）、$p_t=(n_t-L_t)/H_t$、$\mathcal V=\sum(p_{t+1}-p_t)^2$、$\Delta p_t=-3e_t/H_{t+1}+b_t$、$\mathcal H=\sum e_t^2$。推广到 $x\mapsto(mx+d)/2$ 时：$L_t=dH_t[(1+z^2/4)A+\Lambda(M_t/S-A/2)]/(2m\sinh z)$，局部类取模 $2m$（$r\equiv w_t\bmod2$，$2^{j_t}r\equiv d\bmod m$），$e_t=(m^{w_t}n_t+dw_t-2n_{t+1})/(2m)$，$b_t=\Delta p_t+me_t/H_{t+1}$。所有“来源”均为本目录 `scripts_comp/` 下的脚本及其输出（`python -I -B`）。

**精度说明。** $x_t,Q=D/\gcd(D,dc_0),U_t$、间距界全部用精确有理数/整数。$S\le20$ 全枚举用 float64，但在舍入裕量 $<10^{-8}$ 或 $\mathcal H=0$ 时改用 mpmath 50 位重算；全体 94912 个字的最小舍入裕量为 $2.0\times10^{-6}$，故 $n_t$、$e_t$、$\mathcal H$ 的判定可靠，$\mathcal V$（量级 $\ge1$）有约 $10^{-13}$ 相对误差。$21\le S\le40$ 抽样全部 mpmath 50 位。$(24,15),(27,17),(32,20)$ 的带宽穷举用 float64（最小裕量依次为 $2.5\times10^{-6},1.2\times10^{-5},2.1\times10^{-7}$），最低能量字再用 mpmath 复核。$\mathcal H=0$ 时 $\mathcal V=\|b\|^2$ 很小，全部用 mpmath 算。**本文所有样本的 $\Lambda/S\ge10^{-3}$，比项目的 $5\times10^{-23}$ 大 20 个数量级**，因此 $b_t$ 不小，项目的二分（$\sqrt{\mathcal V}\le\eta$ 或 $>0.4714$）只以弱化形式出现。

## 1. 小字（$S\le20$ 全部、$S\le40$ 抽样）的 $\mathcal H$、$\mathcal V$、$b_t$ 与局部变化率剖面

### Takeaway
在 $D>0$、$S\le20$ 的 94912 个 Lyndon 字中只有平凡字 `01` 有 $\mathcal H=0$；其余字的缺陷几乎都能由“区段相位变化超过漂移界”逐个检出（平均 95.5%，$S\ge21$ 小 $\Lambda$ 抽样中 100%），但缺陷位置与模 6 类变化位置**没有**相关性，局部类本身不携带缺陷位置信息。项目式假设（$E<0.484$ 且 $W\le2$）在 $S\le20$ 仅 1294 个字成立，在 $\Lambda$ 小的 $(24,15),(27,17)$ 上对所有 $W\le2$ 字成立，在 $(32,20)$ 上对 99.3% 的 $W\le2$ 字成立。

### Cited Findings
- 全枚举规模：$2\le S\le20$、$D>0$、$K\ge1$ 的 Lyndon 字共 94912 个（$S=20$ 有 45487 个），用时 79 秒。 — [enum_words.py / analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- $\mathcal H=0$ 的字只有 `01`（$\mathcal V=\|b\|^2=2.596\times10^{-4}$）；整数循环也只有 `01`。整数性 ⇔ $\mathcal H=0$ 在全部字上成立（$\mathcal H=0\Rightarrow$ 整数是恒成立的定理：全零缺陷的 $n$ 是周期解，由唯一性 $n=x$）。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- 假设覆盖率：理论误差界 $E<0.484$ 的 1750 个，实际误差 $\max|L-x|<0.484$ 的 23984 个，$W\le2$ 的 37761 个，$E<0.484$ 且 $W\le2$ 的 1294 个；$\max|n-x|<3.484$ 的 77521 个。phase_gluing 的分离（$E<0.6$ 时非整数字 $\Delta\ge1.2-E$）无一违反。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- 缺陷大小：$\max|e_t|$ 为 1 的 33341 个、2 的 61533 个、3 的 36 个、4 的 1 个；项目假设子集内 $\max|e_t|\le2$。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt), [analyse2_out.txt](scripts_comp/analyse2_out.txt)
- $b_t$ 大小（$S\le20$）：$\max_t|b_t|$ 最小 $4.05\times10^{-3}$、中位 0.231、最大 0.893，而缺陷项最小为 $3/H_{\max}\ge1/3$。carry_energy §2 的漂移界 $|b_t|\le u(K/3+\max|n-x|)+(2\Lambda^2+2u)/3$（$u=\Lambda/S$）在 $S\le16$、$W\le2$ 的 4740 个字上全部成立，最紧处 $\max|b|/\text{界}=0.519$；$b_t$ 的闭式 $(r-1)n_t/H_t+\gamma A/S+(r/3-\gamma)m_t$ 逐项吻合。 — [bcheck.py](scripts_comp/bcheck.py)
- 逐项恢复 $e_t=\operatorname{round}(-H_{t+1}\Delta p_t/3)$：$S\le20$ 有 5954 个字失败（$b_t$ 太大），项目假设子集 0 个失败；$21\le S\le40$ 的 6000 个抽样 0 个失败。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt), [sample40_out.txt](scripts_comp/sample40_out.txt)
- 能量比较式 $\sqrt{\mathcal H}/3-\|b\|\le\sqrt{\mathcal V}\le3\sqrt{\mathcal H}+\|b\|$ 在全部 37760 个 $W\le2$、$\mathcal H>0$ 字上成立；实际 $\sqrt{\mathcal V/\mathcal H}\in[0.642,2.509]$。 — [analyse2_out.txt](scripts_comp/analyse2_out.txt)
- 局部变化率剖面：取漂移阈值 $\delta=\max_t|b_t|$，贪心找互不重叠、满足 $|p_j-p_i|>\delta(j-i)$ 的区段数 $N_{\rm exc}$。恒有 $N_{\rm exc}\le J$（$J$=非零缺陷边数），$S\le20$ 平均 $N_{\rm exc}/J=0.955$；$21\le S\le40$ 抽样平均 1.00。最大变化率 $R_{\max}=\max|p_j-p_i|/(j-i)$ 的中位数为 $9.18\delta$。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt), [sample40_out.txt](scripts_comp/sample40_out.txt)
- 缺陷位置与类变化位置（$r_{t+1}\ne r_t$）：全体 1010629 条缺陷边有 84.7% 落在类变化边上，基线（类变化边占比）86.2%；$W\le2$ 子集 89.8% 对 90.4%；项目假设子集 76.6% 对 80.5%（略低于基线）。缺陷落在奇步上的比例 53.4%，基线 46.9%（略富集）。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- $\mathcal H=1$（孤立单缺陷）在 $S=12,14,\dots,20$ 各出现一次，都是 $0001(01)^k$；它们 $W\approx1.3$、实际误差 $<0.47$，但理论界 $E=2.96\sim13.0$、$\Lambda\approx2.8\sim4.0$ 很大。项目条件下 carry_energy §1 已排除孤立单缺陷，本数据与之相容。 — [analyse2_out.txt](scripts_comp/analyse2_out.txt)
- $21\le S\le40$ 抽样（每个 $(S,K)$、$K\in\{K_{\max},K_{\max}-1\}$，随机 150 个 $W\le2$ 本原字，mpmath）：所有字 $\mathcal H\ge6$，$\mathcal V\ge9.36$；$\mathcal V/\|b\|^2$ 最小值在 $\Lambda$ 小时很大，例如 $(27,17)$、$\Lambda=0.0386$ 时为 $5.5\times10^5$，$\max\|b\|^2=7.6\times10^{-5}$。 — [sample40_out.txt](scripts_comp/sample40_out.txt)

### Inferences
- “区段版”下界（carry_energy §2 末）在小 $b$ 时几乎精确地等于缺陷数：若能独立证明某一段 $|p_j-p_i|$ 超过漂移，几乎总能从中读出真实缺陷。但这只是同一份相位数据的另一种读法，计算上没有出现任何不经由缺陷的相位跃变。
- 缺陷不偏好类变化位置，说明“模 6 类变化处的局部检查”这一思路缺乏统计依据；缺陷是全局的（由 $L_t$ 的整体相位决定），不是局部类模式触发的。

### Gaps
- $S\le40$ 的 $\Lambda/S$ 仍比项目大约 $10^{20}$ 倍，项目参数下 $b_t$ 的大小只能靠 carry_energy 的解析界，不能直接从这些数据外推。
- $N_{\rm exc}$ 只用从位置 0 起的单一切点贪心，是该圈最大不交区段数的一个下界，未对所有起点取最大。

## 2. $\mathcal H$、$\mathcal V$ 随 $S$ 的分布，与 $Q=D/G$ 的关系

### Takeaway
$W\le2$ 时 $\mathcal H$ 的中位数约为 $0.74S$，在固定 $S$ 下与 $\log_2Q$ 几乎不相关（$r\approx-0.04\sim-0.09$），而与 $K$ 相关（$r\approx0.46$）：能量按长度增长，不按 $\log Q$ 增长。项目式区域内最低非零能量约为 $0.18S\sim0.28S$（$S=24,27,32$ 时 $\min\mathcal H=6,5,9$，三点不足以确认线性趋势），最小非零 $\mathcal V$ 为 $O(1)$（约 3），而非零能量与零能量之间有 $10^3\sim10^5$ 倍的差距；间距界 $J\ge\lceil S/(1+\lfloor\log_2B\rfloor)\rceil$ 正确但松约 9 倍。

### Cited Findings
- $W\le2$、$\mathcal H>0$ 的字按 $S$ 统计：$\mathcal H/S$ 均值从 $S=10$ 起稳定在 0.71–0.75；$\mathcal H$ 中位数 $S=20$ 时 14；$J/S$ 中位数约 0.55–0.6；$\mathcal H/\log_2Q$ 均值约 0.76–0.82。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- $\mathcal H=0$ 比例：94912 个中 1 个（`01`）。$\mathcal H=2$（最低可能的配对缺陷）比例随 $S$ 迅速下降：$S=3$ 为 100%，$S=8$ 为 3.8%，$S=11$ 为 0.7%，$S\ge12$ 为 0。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- 每个 $S$ 的最小非零 $\mathcal H$：$S=8\sim11$ 为 2，$S\ge12$ 偶数为 1（上述 $0001(01)^k$，理论界失效）、奇数为 3；无 $W$ 限制时同样如此。 — [analyse2_out.txt](scripts_comp/analyse2_out.txt)
- 项目式区域全穷举（所有 $W\le2$ 本原字，理论界 $E<0.484$ 对全部成立）：$(24,15)$，$\Lambda=0.156$，11413 个字，$\min\mathcal H=6$（2 个字，$\mathcal H/S=0.25$），中位 $\mathcal H/S=0.875$，最小 $\mathcal V=5.85$；$(27,17)$，$\Lambda=0.0386$，35531 个字，$\min\mathcal H=5$（2 个字，$\mathcal H/S=0.185$，缺陷 $\pm1$ 严格交替），中位 0.889，最小 $\mathcal V=2.97$；$(32,20)$，$\Lambda=0.208$，463908 个字（460512 个满足 $E<0.484$），$\min\mathcal H=9$（2 个字，$\mathcal H/S=0.281$），中位 0.906，最小 $\mathcal V=6.29$。 — [exhaust_out.txt](scripts_comp/exhaust_out.txt)
- 最低能量字的缺陷全为 $\pm1$ 且几乎正负交替（例 $(27,17)$：`001110101101110111010101011`，$e=[1,-1,1,-1,1]$，$Q=D=5077565$；$(32,20)$：`00101010111010101111010011101111`，$e$ 为 9 个严格交替的 $\mp1$）。 — [exhaust_out.txt](scripts_comp/exhaust_out.txt), [exhaust_32_20.txt](scripts_comp/exhaust_32_20.txt)
- 最小非零 $\mathcal V$：$S\le20$ 全体为 1.328（`00010101010101010101`，$\mathcal H=1$，理论界失效）；项目假设子集为 3.318；$\mathcal H>0$ 时 $\mathcal V/\|b\|^2$ 的最小值为 8.68，中位 65.6（$S\le20$），在 $\Lambda$ 小时达到 $10^3\sim10^5$。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt), [analyse2_out.txt](scripts_comp/analyse2_out.txt), [sample40_out.txt](scripts_comp/sample40_out.txt)
- 与 $Q$ 的关系：全体 Spearman$(\mathcal H,\log_2Q)=+0.036$，$(\mathcal V,\log_2Q)=-0.044$；固定 $S=19,20$ 时 Pearson$(\mathcal H,\log_2Q)=-0.044,-0.085$，$(\mathcal H,K)=0.463,0.467$。$S=20$ 中 $G=1$ 与 $G>1$ 两组的 $\mathcal H$ 均值 15.48 与 15.68 几乎相同，尽管 $\log_2Q$ 均值相差 3.5。$Q$ 最小的字（$S=20$，$Q=41$）也有 $\mathcal H=11$。 — [analyse2_out.txt](scripts_comp/analyse2_out.txt)
- 间距界 $J\ge\max\{\lceil S/(1+\lfloor\log_2B\rfloor)\rceil,\lceil K/(1+\lfloor\log_3B\rfloor)\rceil\}$（$B=\max|U_t|$，精确计算）对全部 $\mathcal H>0$ 字成立；$\mathcal H/J_{\rm bound}$ 中位 9.0，最小 1.0。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)

### Inferences
- 在所有可算的范围里，$\mathcal H$ 是“长度量”而非“算术量”：它对 $G=\gcd(D,c)$ 不敏感。所以从 $\mathcal H$ 反推 $G$ 只能经过 §3 的间距界（$\log Q$ 控制无缺陷段长度），反方向（由 $Q$ 大推出 $\mathcal H$ 大）在数据中没有体现。
- 若项目参数下最低非零能量也按 $\mathcal H\gtrsim cS$（$c\approx0.18\sim0.25$）增长，则非零支的 $\mathcal V$ 是巨大的；真正的难点只在“零支”是否为空，这与数据中零支只含真整数循环一致。数据无法说明项目参数下是否存在 $\mathcal H=0$ 的非平凡字（那就是一个整数循环）。

### Gaps
- 项目参数 $S\sim3.4\times10^{11}$ 远超可枚举范围，最低能量的线性趋势只基于 $S\le32$ 的三个 $(S,K)$（$\min\mathcal H/S=0.25,0.185,0.281$，并不单调）。
- 未对 $S>32$ 做最低能量的针对性搜索（随机抽样不寻找极值）。

## 3. 障碍族：能量只测量整数性

### Takeaway
在 $5x+1$、$3x+1$ 的负循环（即 $3x-1$ 循环）、$3x+q$（$q=5,7,13$）中，用同样的预测与模 $2m$ 舍入，$\mathcal H=0$ **恰好**出现在相应映射的整数循环上（全部样本无一例外，且每个整数循环舍入都恢复了真值），零支的 $\mathcal V=\|b\|^2$ 都极小。这些整数循环满足 $W\le2$、$|\Lambda|$ 小、$E$ 小等全部“形状”假设；它们分别只违反 $m=3$、$D>0$、$d=1$。所以 $\mathcal V$ 的独立正下界必须用到 $m=3$、$d=1$（而且不只是 $d\bmod6$）以及 $\Lambda>0$。

### Cited Findings
- $3x+1$，$D<0$（$S\le18$，4253 个字）：$\mathcal H=0$ 恰为 3 个整数循环 `1`（$-1$）、`011`（$-5$）、`00011110111`（$-17$，$S=11,K=7,D=-139$，$\Lambda=-0.0657$，$W=1.909$，$E=0.037$，$\mathcal V=6.08\times10^{-6}$）。 — [families_out.txt](scripts_comp/families_out.txt)
- $5x+1$（模 10 舍入），$D>0$（8405 个字）：$\mathcal H=0$ 恰为 `00011`（含 1,3,8,4,2；$\Lambda=0.247$，$W=1.2$，$E=0.032$，$\mathcal V=4.08\times10^{-5}$）、`0000111`（含 13；$\Lambda=0.0237$，$W=1.714$，$\mathcal V=3.5\times10^{-7}$）、`0010011`（含 17；$W=1.143$，$\mathcal V=2.3\times10^{-7}$）。$D<0$ 只有 `01`（$-1$）。 — [families_out.txt](scripts_comp/families_out.txt)
- $3x+q$（$d=q$，模 6 舍入，局部类 $2^jr\equiv q\bmod3$）：$q=5$，$D>0$ 有 `01`（$5\times$平凡）、`001`（1）、`00111`（19；$\Lambda=0.170$，$W=1.2$，$E=0.144$）、`01011`（23）；$q=7$ 有 `01`、`0011`（5）；$q=13$ 有 `01`、`0001`（1）以及 $S=8,K=5,D=13$ 的七个循环（211、259、287、251、227、283、319；$\Lambda=0.0521$，$W\in[0.875,1.875]$，$E\in[0.145,0.291]$，$\mathcal V\sim3\times10^{-4}\sim9\times10^{-4}$）。$D<0$ 侧都是 $-1,-5,-17$ 循环的 $q$ 倍。 — [families_out.txt](scripts_comp/families_out.txt)
- 所有族中“$\mathcal H=0$ 但非整数”的字数为 0，“整数但 $\mathcal H>0$”为 0；在各自分离阈值 $E<2m/10$ 内，$(\mathcal H=0)\ne(\text{整数})$ 的字数为 0。 — [families_out.txt](scripts_comp/families_out.txt)
- $q=7,13$ 时 $q\equiv1\pmod6$，局部类序列与 $d=1$ **逐位相同**；同一个字（如 `01011011`）在 $d=1$ 下 $\mathcal H=8,\mathcal V=26.98$，在 $d=13$ 下 $\mathcal H=0,\mathcal V=3.5\times10^{-4}$。两者唯一差别是预测的整体比例因子 $d$。 — [cand_27_17.txt](scripts_comp/cand_27_17.txt)

### Inferences
- 零能量 ⇔ $D\mid dc(w)$（在舍入可恢复真值的范围内）。$\mathcal V$ 是整数性的一个“度量化”，不包含整数性之外的信息。
- 各假设的作用：(i) **乘数 3**：5x+1 的三个循环 $D>0$、$W\le2$、$E$ 很小，只违反 $m=3$；(ii) **符号 $D>0$**：$-17$ 循环 $W=1.909\le2$、$|\Lambda|=0.066$、$E=0.037$，只违反 $\Lambda>0$；(iii) **$d=1$**：$3x+13$ 的七个 $S=8$ 循环满足 $m=3$、$D>0$、$W\le2$、$E<0.3$，只违反 $d=1$，且因 $13\equiv1\pmod6$，连模 6 数据都与 $3x+1$ 相同；(iv) **$\Lambda$ 小 / $W\le2$**：没有一个障碍依赖于它们被违反，因此它们不足以排除零支。下界证明必须同时用到 $m=3$、$\Lambda>0$ 以及 $d=1$ 的“实数尺度”（不仅是 $d$ 的同余类）。
- 由于 $\mathcal H=0\iff Q\mid d$，用 $d=1$ 的尺度等价于用“$Q>1$”，即非整数性本身。任何不区分 $d=1$ 与 $d=13$ 的论证都会在 `01011011` 等字上失效。

### Gaps
- 未搜索 $S>18$ 的障碍循环（如 $3x+5$ 的 187、347 循环更长），也未尝试 $3x+q$ 中 $q$ 更大的族；结论只基于 $S\le18$。

## 4. 只由字计算的候选下界

### Takeaway
测试的候选：(a) 舍入残差（$\Delta=\max_t\operatorname{dist}(L_t,r_t+6\mathbb Z)$、平方和、平均余弦相干度），(b) 高度序列的偏差（$W$、$\operatorname{Var}h$），(c) 类变化处预测增量相对容许增量 $(r_{t+1}-r_t)+6\mathbb Z$ 的偏差，(d) 预测自身递推残差（对照）。(a)(c) 在 $d=1$ 上与“非零能量”完美区分（唯一零能字 `01` 的值远低于所有非零能字），但它们本质上就是 $\mathcal H$ 的重写，并对 $d$ 的尺度敏感；(b)(d) 与 $\mathcal V$ 只有弱相关甚至负相关，且 (b) 对 $d$ 完全盲，必然失败。没有一个候选提供“独立于整数性”的下界。

### Cited Findings
- 在零能字 `01` 上：$\Delta=0.0103$、平方和 $1.4\times10^{-4}$、类变化增量和 $5.0\times10^{-4}$；在全部 94911 个非零能字上：$\Delta\ge2.025$、平方和 $\ge8.64$、类变化增量和 $\ge4.92$。即 (a)(c) 在 $S\le20$ 无反例。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- 项目式区域 $(27,17)$ 的 35531 个 $W\le2$ 字：$\Delta\in[2.314,3]$，而整数字须 $\Delta\le E\approx0.05$；平方和 $\in[26.1,131]$。 — [cand_27_17.txt](scripts_comp/cand_27_17.txt)
- Spearman 相关（$S\le20$，$\mathcal H>0$，$n=94911$）与 $\mathcal V$ / $\mathcal H$：$\Delta$ $+0.004/+0.165$；平方和 $+0.225/+0.674$；平均余弦 $-0.239/-0.534$；$W$ $-0.480/+0.200$；$\operatorname{Var}h$ $-0.459/+0.201$；类变化增量 $+0.185/+0.003$；全部增量 $+0.283/+0.297$；递推残差 $-0.488/-0.168$。项目假设子集（$n=1293$）上与 $\mathcal V$：平方和 $+0.482$、余弦 $-0.456$、类变化增量 $+0.378$、$\Delta$ $+0.183$。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- $(27,17)$ 上与 $\mathcal V$ / $\mathcal H$：平方和 $+0.468/+0.713$，余弦 $-0.419/-0.656$，$W$ $-0.233/-0.006$，$\operatorname{Var}h$ $-0.134/-0.001$，类变化增量 $+0.294/+0.246$，$\Delta$ $+0.111/+0.146$。 — [cand_27_17.txt](scripts_comp/cand_27_17.txt)
- “候选很小但 $\mathcal V$ 很大”（候选位于最低 10%、$\mathcal V$ 位于最高 10%）：$S\le20$ 中 $\Delta$ 1140 个、平方和 239 个、类变化增量 653 个、全部增量 462 个（例 `00000001`：$\Delta=2.28$、$\mathcal V=36.5$）；$(27,17)$ 中分别为 178、8、105、144 个。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt), [cand_27_17.txt](scripts_comp/cand_27_17.txt)
- 递推残差 (d) 有 528 个非零能字的值不超过零能字 `01` 的值；它只度量预测误差，与整数性无关。 — [analyse_enum_out.txt](scripts_comp/analyse_enum_out.txt)
- $d$-盲性：`00111`、`01011`、`0011`、`00011111`、`01011011`、`00110111` 在 $d=1$ 下 $\mathcal H=3\sim13$，在对应 $d=q$ 下 $\mathcal H=0$；高度候选 $W$、$\operatorname{Var}h$ 在两种 $d$ 下完全相同（例 `01011011`：$W=0.875$、$\operatorname{Var}h=0.0820$），而 (a)(c) 随 $d$ 从约 2.3–2.8 降到 0.06–0.32。 — [cand_27_17.txt](scripts_comp/cand_27_17.txt)

### Inferences
- (b) 类（只看符号层 $h_t$）不可能是 $\mathcal V$ 的下界：它在 $3x+13$ 的整数循环字上取正值，那里 $\mathcal V$ 属于零支。这是 §3 障碍的直接推论，数据给出了具体反例。
- (a)(c) 之所以有效，是因为 $\Delta<0.6\iff$ 整数循环（phase_gluing 的分离定理）；证明 $\Delta>0.6$ 与证明 $\mathcal H>0$ 等价，不是独立路线。经验上非零能字的 $\Delta$ 远离阈值（$S=27$ 时 $\ge2.31$），说明“几乎整数”的伪循环在这些范围里不存在，但这没有给出可推广的机制。
- 与 $\mathcal V$ 的相关性普遍不强（$|\rho|\le0.5$）：$\mathcal V$ 的大小主要由缺陷数 $J$ 和缺陷处的高度 $H_{t+1}$ 决定，而候选量度量的是平均相位，两者不同阶。

### Gaps
- 未测试真正用到 $d=1$ 实数尺度与 $Q$ 结构的候选（例如结合 $U_t$ 递推 $2U_{t+1}=a_tU_t-Qe_t$ 的 2-adic/3-adic 量）；这正是 §3 推断所要求、但无法“只从字的形状”得到的部分。
- 所有候选的数值结论只在 $S\le32$ 成立，项目尺度不可验证。
