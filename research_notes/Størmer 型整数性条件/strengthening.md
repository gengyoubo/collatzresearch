# Størmer 型整数性条件的加强：从相邻对到更长窗口、加权与 abc

记号：假设存在非平凡正整数 $3x+1$ 循环，奇数元素 $x_0,\dots,x_{K-1}$（下标模 $K$），
$3x_j+1=2^{u_j}x_{j+1}$，所有 $x_j\ge 2^{71}$。由 $2^{u}x_{j+1}\equiv1\pmod 3$ 知 $3\nmid x_j$（对所有 $j$）。
"$P$-光滑"记作 S，否则记作 N。$U_{j,k}=u_j+\dots+u_{j+k-1}$。

标注约定：**[已证]** 有完整证明（或只依赖已发表定理）；**[计算]** 本次数值实验；**[启发式]** 概率模型；**[条件：abc]** 以 abc 为假设。

---

## Q0（基础命题的核对）：相邻两个奇数元素不能同时 97-光滑

### Takeaway
基础命题成立，且余量很大：已证完整的 100-光滑相邻整数对列表中最大一对起点约为 $9.59\times10^{18}\approx2^{63.06}$，而循环中 $3x_j\ge3\cdot2^{71}\approx7.1\times10^{21}$。超过 $P=100$ 的完整列表目前不存在，所以不能把 97 换成更大的素数界。

### Cited Findings
- Conrey–Holmstrom–McLaughlin 说 Luca–Najman 列表是"已补全"的（completed），并把 $\beta=9591468737351909375$ 称为"最大的 Luca–Najman 解"，即一对 79-光滑相邻整数的起点 — [Smooth neighbors, arXiv:1212.5161](https://arxiv.org/pdf/1212.5161)
- 同一文献的 199-光滑搜索给出 346,192 个解，但它承认漏掉了一个 Luca–Najman 解，说明这类启发式搜索方法不保证完整 — [arXiv:1212.5161](https://arxiv.org/pdf/1212.5161)
- 2025 年 Mulder–Sterner–van Woerden 的说法是：完整性"只对 $B\le100$ 可证"，对 $100<B\le113$ 只有启发式结果；他们找到的 196 位、213 位大光滑孪生数也不能保证是最大的 — [Large smooth twins from short lattice vectors, arXiv:2509.17699](https://arxiv.org/abs/2509.17699)

### Inferences
- **[已证]** 若 $x_j,x_{j+1}$ 都 97-光滑，则 $(3x_j,3x_j+1)$ 是一对 97-光滑相邻整数，而且 $3x_j>9.6\times10^{18}$，与完整列表矛盾。因此"$|L|\ge\lceil K/2\rceil$"成立。这个论证实际上只需要 $x_j>3.2\times10^{18}$，不需要用到 $2^{71}$ 这个界。
- 要把 $P$ 提高到 $101,\dots,113$，只能依赖启发式列表，不能算作证明。

### Gaps
- 我没有拿到 Luca–Najman 原文及其勘误的全文，只通过 Conrey 等人的转述确认了最大解和列表已补全。

---

## Q1：长度 3 的窗口（S ? S）能否排除？密度能否超过 1/2？

### Takeaway
**[已证，在 Matveev/Yu 线性形式下界的意义下]** "$x_j$ 与 $x_{j+2}$ 同时 $P$-光滑"只在 $x_j\le X_0(P)$ 时可能，$X_0$ 可以有效计算。但 $\log X_0(97)$ 的量级约为 $10^{62}$，远大于 $2^{71}$，因为循环最小元满足 $m\le K^{O(1)}$，所以只对长度 $K>\exp(10^{61})$ 量级的循环有用。用 LLL 约化压低这个界，按经验只能降到约 $B^{25}$ 量级（远高于 $2^{71}$）。所以按当前技术，**$>1/2$ 的密度界拿不到证明**。启发式和小 $P$ 的数值都显示，S?S 在 $2^{71}$ 以上几乎肯定不出现。

### Cited Findings
- Stewart–Yu 的 abc 型无条件结果靠 $p$-adic 对数线性形式证明，这正是下面第 1 步用到的工具类型 — [Stewart–Yu, Duke 2001](https://projecteuclid.org/journals/duke-mathematical-journal/volume-108/issue-1/On-the-abc-conjecture-II/10.1215/S0012-7094-01-10815-6.full)
- 对超过 100 的光滑界，可证的完整列表目前做不出来（见 Q0）— [arXiv:2509.17699](https://arxiv.org/abs/2509.17699)
- **[计算]** 小 $P$ 的穷举：脚本 `C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/st2/c_windows.py` 枚举所有奇数、不含因子 3 的 $P$-光滑数 $x\le 2^B$，记录 $x$ 与 $x_{+k}$（第 $k$ 个奇后继）都光滑时的最大 $x$：

| $P$ | 搜索上限 | 光滑 $x$ 数 | $\max v_2(3x+1)$ | $k=1$ 最大解 | $k=2$ 最大解 | $k=3$ 最大解 |
|---|---|---|---|---|---|---|
| 7 | $2^{200}$ | 3,147 | 17 | 5 | 245 | 35 |
| 11 | $2^{160}$ | 32,770 | 17 | 7 | 3,125 | 15,125 |
| 13 | $2^{140}$ | 227,571 | 18 | 121 | 15,925 | 15,125 |
| 17 | $2^{120}$ | 843,290 | 23 | 833 | 15,925 | 15,125 |
| 19 | $2^{110}$ | 2,888,822 | 26 | 4,693 | 16,055 | 2,211,125 |
| 23 | $2^{100}$ | 6,846,392 | 29 | 40,817 | 353,717 | 2,211,125 |
| 29 | $2^{90}$ | 11,226,382 | 22 | 414,613 | 905,177 | 23,559,107 |

  每一行的所有解都 $\le 2^{25}$，与搜索上限（$2^{90}$ 到 $2^{200}$）相距极远。光滑 $x$ 上的 $v_2(3x+1)$ 一直很小（$\le29$），与下面第 1 步的 $u_j\ll\log\log x_j$ 一致。

### Inferences
**(a) S-单位方程框架。** 展开得
$$3^k x_j+\sum_{i=0}^{k-1}3^{k-1-i}2^{U_{j,i}}=2^{U_{j,k}}x_{j+k}.$$
若 $x_j,x_{j+k}$ 都 $P$-光滑，取 $S=\{p\le P\}$，这里每一项都是 $S$-单位，所以这是 $k+2$ 项的 $S$-单位方程。$k=2$ 时为
$$9x_j+3+2^{u_j}=2^{U}x_{j+2}.$$
除了一项以外都是正项，所以不存在消失的真子和，方程非退化。由 Evertse–Schlickewei–Schmidt（子空间定理）知解有限，但这一结论**不可有效化**，解数上界约为 $\exp((6n)^{3n}(r+1))$ 量级，实际上无法用（标准结论，本次未取原文）。题目中的"Pillai 型可变常数"也正是这个四项结构。

**(b) $k=2$ 时可以有效化。[已证，依赖 Yu 的 $p$-adic 界与 Matveev 的界]**
- 第 1 步（2-adic）：$x_j$ 光滑且 $3\nmid x_j$，所以 $-3x_j=(-3)\prod_{5\le p\le P}p^{a_p}$ 是 2-adic 单位的乘积。$u_j=v_2\big((-3x_j)-1\big)$ 是一个 2-adic 对数线性形式的赋值，Yu 定理给出 $u_j\le C_1(P)\log\log x_j$。
- 第 2 步（实数）：
$$\Lambda=U\log2+\log x_{j+2}-2\log3-\log x_j=\log\!\Big(1+\tfrac1{3x_j}\Big)+\log\!\Big(1+\tfrac1{3x_{j+1}}\Big)>0,$$
又 $x_{j+1}\ge 3x_j/2^{u_j}$，所以 $\Lambda<2^{u_j}/(2x_j)$。$\Lambda$ 是 $\pi(P)$ 个素数对数的整系数线性形式，系数 $\le B\ll\log x_j$。Matveev 给出 $\log\Lambda>-C_2(P)\log B$。
- 合起来：$\log x_j\le C_1\log 2\,\log\log x_j+C_2\log(2\log x_j)+O(1)$，所以 $x_j\le X_0(P)$。
- 对 $P=97$（$n=25$），Matveev 常数约为 $1.4\cdot30^{28}\cdot25^{4.5}\cdot\prod_{p\le97}\log p\approx10^{60}$，因此 $\log X_0\sim10^{62}$。

**(c) $k\ge3$ 只得到相对界。** 中间的 $u_{j+1},\dots$ 不受控制，只能得到
$$\log\min_{\text{窗口}}x_i\le C(P)\log\log\max_{\text{窗口}}x_i+\log k.$$
经典的整循环线性形式 $S\log2-K\log3$ 只含 2 个对数，已经给出 $m\le K^{O(1)}$（Rhin 型无理性测度，指数约 5，凭记忆，未核对）。所以对真实循环，$k\ge3$ 的条件永远不会触发，是空命题。

**(d) 计数推论。** 若"SS"和"S?S"都被排除，相邻两个 S 之间至少隔两个 N，于是 $|L|\ge\lceil 2K/3\rceil$。一般地，若排除距离 $\le k_0$ 的 S 对，则 $|L|\ge K\cdot k_0/(k_0+1)$。按 (b)，这对 $k_0=2$ 只在 $m>X_0(97)$ 时成立。

**(e) 约化的可行性 [启发式]。** de Weger/LLL 约化处理 25 维格是可行的，但约化后的平台大约在 $x\lesssim B^{25}$，其中 $B\sim\log_2x\sim100$–$200$，对应 $10^{50}$–$10^{57}$，仍远高于 $2^{71}$，剩下的区间无法穷举。另一条路是 Lehmer/Pell 法：$(2^Ux_{j+2}+9x_j)^2-dY^2=c^2$，$c=3+2^{u}$ 是非 1 的常数，Lehmer 的"指数界"引理不能直接用，需要新的方法。

**(f) 启发式期望。** 用 Hildebrand–Tenenbaum 估计（见 Q3），$[2^{71},2^{72}]$ 内奇数、不含 3 的 97-光滑数约 $1.4\times10^9$ 个，局部密度约 $1.8\times10^{-12}$。往上每多 11 位，"光滑数个数 × 命中概率"约缩小 30 倍，所以 $x\ge2^{71}$ 的 S?S 解的期望个数约为 $10^{-2}$。

### Gaps
- 没有找到专门处理 $9x+3+2^u=2^Uy$（或"光滑数差为 $3+2^u$"）的文献。$P=97$ 时把 $X_0$ 降到 $2^{71}$ 以下需要新算法。
- Matveev、Yu、ESS 的常数是凭标准形式估算的，没有重新取原文核对；$10^{60}$ 只是量级。

---

## Q2：加权与根式版本——abc（假设）与无条件 Stewart–Yu 能给出什么

### Takeaway
**[条件：abc]** 每个相邻对满足 $\mathrm{rad}(x_jx_{j+1})\gg_\varepsilon x_j^{1-\varepsilon}$；对整个循环取积，得 $\sum\log\mathrm{rad}(x_j)\ge(\tfrac12-\varepsilon)\sum\log x_j-O_\varepsilon(K)$。这比 Størmer 强得多，但不与循环方程矛盾。**[已证]** 无条件的 Stewart–Yu 只给出 $\mathrm{rad}(x_jx_{j+1})\gg(\log x_j)^3/(\log\log x_j)^9$，常数无显式数值；在 $x\sim2^{71}$ 时（$(\log x)^3\approx1.2\times10^5$）数值上很可能是空的。

### Cited Findings
- Stewart–Yu (2001)：对互素的 $a+b=c$，有 $\log c<\kappa\,G^{1/3}(\log G)^3$，其中 $G=\mathrm{rad}(abc)$，$\kappa$ 可有效计算。这改进了 1991 年的 $G^{2/3+\varepsilon}$ — [Duke Math. J. 108 (2001) 169–181](https://projecteuclid.org/journals/duke-mathematical-journal/volume-108/issue-1/On-the-abc-conjecture-II/10.1215/S0012-7094-01-10815-6.full)；[Waterloo PDF](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0012-7094-01-10815-6.pdf)
- Lagarias–Soundararajan 研究"光滑 abc 解"，用最大素因子 $P^+(abc)$ 而不是根式来衡量，猜测 $\kappa_0=3/2$。他们指出强 abc 只蕴含 $\kappa_0\ge1$ — [arXiv:0911.4147](https://arxiv.org/pdf/0911.4147)
- Shorey–Tijdeman (1976) 研究多项式整点值的最大素因子；把二次情形归功于 Schinzel — [Compositio 33 (1976)](https://www.numdam.org/item/CM_1976__33_2_187_0/)

### Inferences
- **[条件：abc]** 三元组 $(1,\,3x_j,\,2^{u_j}x_{j+1})$ 两两互素。因为 $3\nmid x_j$ 且 $x_j,x_{j+1}$ 都是奇数，有 $\mathrm{rad}=6\,\mathrm{rad}(x_j)\mathrm{rad}(x_{j+1})$。abc 给出
$$3x_j<\kappa_\varepsilon\big(6\,\mathrm{rad}(x_j)\mathrm{rad}(x_{j+1})\big)^{1+\varepsilon}.$$
又 $\gcd(x_j,x_{j+1})=1$，乘遍整个循环得 $\prod_j\mathrm{rad}(x_j)\mathrm{rad}(x_{j+1})=\prod_j\mathrm{rad}(x_j)^2$，所以
$$\sum_j\log\mathrm{rad}(x_j)\ \ge\ \frac{1}{2(1+\varepsilon)}\sum_j\log(3x_j)-\frac K2\Big(\log6+\tfrac{\log\kappa_\varepsilon}{1+\varepsilon}\Big).$$
含义：相邻两元不能都"高度幂满"，平均根式指数至少约 $1/2$。
- **[已证]** 代入 Stewart–Yu：$\log(3x_j+1)<\kappa R^{1/3}(\log R)^3$，$R=6\,\mathrm{rad}(x_j)\mathrm{rad}(x_{j+1})$，所以 $R\gg(\log x_j)^3/(\log\log x_j)^9$。这在形式上强于"$P^+>97$"（后者只给 $R\ge6\cdot101$），但 $\kappa$ 没有显式数值，所以在 $2^{71}$ 量级不能保证非平凡。
- **[已证]** 关于 $P^+$ 的版本：Baker 方法的标准推论是 $\max(P^+(x_j),P^+(x_{j+1}))\gg\log\log x_j$（若 $3x_j(3x_j+1)$ 是 $P$-光滑的，线性形式给出 $\log x_j\le e^{O(P)}$）。由此得 $\sum_j\log P^+(x_j)\ge\lceil K/2\rceil\log\big(c\log\log m\big)$。在实际可验证的范围内，它不比"$>97$"更强。
- 结论：abc 版本把"至少一半元素有大素因子"升级为"每个相邻对的根式接近满"，但这仍是一个**局部且与典型行为一致**的条件（见 Q3 的数值），不会自动和循环条件冲突。这与已知的 Rozier 结论"abc 不直接适用于排除循环"一致。

### Gaps
- 没有找到 Stewart–Yu 常数 $\kappa$ 的显式版本，无法算出 $2^{71}$ 处的具体数值界。
- 没有找到 $P^+(n(n+1))\gg\log\log n$ 的原始出处及其显式常数（搜索结果只指向 Shorey–Tijdeman 和 van der Poorten–Schinzel–Shorey–Tijdeman 的相关工作）。

---

## Q3：数值实验——典型行为离定理有多远

### Takeaway
**[计算]** 在 $2^{40}$ 到 $2^{60}$ 的轨道段中，约 5,000 个奇数元素里 97-光滑的个数为 0。$\log P^+/\log x$ 的均值约为 $0.66$（接近 Golomb–Dickman 常数 $0.624$），相邻对 $\log\mathrm{rad}(x_jx_{j+1})/\log x_j$ 的最小值在 $1.54$ 到 $1.75$ 之间。可见定理 $|L|\ge K/2$ 与典型的 $|L|\approx K$ 差距巨大。$2^{71}$ 附近 97-光滑数的局部密度约为 $1.8\times10^{-12}$。

### Cited Findings
- **[计算]** `a_density.py`（精确计数）与 `d_ht.py`（Hildebrand–Tenenbaum 鞍点估计），两者都在 `C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/st2/`。下表统计奇数、不含因子 3 的 97-光滑数（即 $\{5,\dots,97\}$-光滑数），密度是相对于与 6 互素的整数而言：

| 区间 | 精确个数 | HT 估计 | 密度 | Dickman $\rho(u)$ |
|---|---|---|---|---|
| $[2^{40},2^{41}]$ | 1,936,266 | $1.944\times10^6$ | $5.28\times10^{-6}$ | $\rho(6.06)\approx1.6\times10^{-5}$ |
| $[2^{50},2^{51}]$ | 20,740,621 | $2.082\times10^7$ | $5.53\times10^{-8}$ | $\rho(7.58)\approx1.3\times10^{-7}$ |
| $[2^{60},2^{61}]$ | — | $1.73\times10^8$ | $4.5\times10^{-10}$ | — |
| $[2^{71},2^{72}]$ | — | $1.40\times10^9$ | $\mathbf{1.8\times10^{-12}}$ | $\rho(10.76)\approx2.5\times10^{-12}$ |

  HT 估计与精确计数相差小于 0.5%。$u=71\ln2/\ln97=10.758$。我的数值积分在 $u>9$ 处误差累积，所以 $\rho(10.76)$ 是在表值 $\rho(10)\approx2.77\times10^{-11}$ 与 $\rho(11)\approx1.19\times10^{-12}$ 之间做对数插值得到的；这两个表值凭记忆，未核对。
- **[计算]** `b_orbits.py`：每个尺度取 60 个随机起点，沿轨道取奇数、非 3 倍数的元素，直到值降到 $2^{e-12}$ 以下，然后完全分解：

| 起点尺度 | 元素数 | $\overline{\log P^+/\log x}$ | 97-光滑 | $10^3$-光滑 | $10^4$-光滑 | $10^5$-光滑 | 相邻对 $\min\max(P^+_j,P^+_{j+1})$ | $\min\frac{\log\mathrm{rad}(x_jx_{j+1})}{\log x_j}$ | $\min\frac{\log\mathrm{rad}(x)}{\log x}$ |
|---|---|---|---|---|---|---|---|---|---|
| $2^{40}$ | 1596 | 0.669 | 0 | 12 | 108 | 320 | 2213 | 1.542 | 0.664 |
| $2^{50}$ | 1789 | 0.655 | 0 | 2 | 31 | 105 | 9643 | 1.616 | 0.729 |
| $2^{60}$ | 1776 | 0.657 | 0 | 0 | 3 | 23 | 121711 | 1.746 | 0.793 |

- **[计算]** `b_orbits.py` 还统计了 $3x+d$ 的循环（$d\le2001$，$6\nmid d$，$\gcd(x,d)=1$）（快速重写版为 `e_3xd.py`，同一目录）。结果：起点 $x_0<2d+400$ 范围内找到 2,620 个本原循环，共 87,375 个奇元素，最大元素 $1.06\times10^8$。其中 97-光滑的占 26.1%，相邻两元都光滑的占 8.1%（独立模型预测 $0.261^2\approx6.8\%$）。这些元素很小，光滑很常见；而且对 $d\ne1$，$3x+d=2^uy$ 不是相邻整数，Størmer 障碍不适用。所以 $3x+d$ 的循环**不能**作为 97-光滑条件的有效测试对象（与"负循环/3x+d 循环能通过各类局部判据"的既有经验一致）。

### Inferences
- **[启发式]** 若一个循环有 $K$ 个奇元素且 $K\sim10^{11}$ 量级，97-光滑元素的期望个数约为 $K\cdot1.8\times10^{-12}\approx0.2$；相邻对都光滑的期望约为 $K\cdot(10^{-12})^2$，可以忽略。典型的 $|L|/K$ 几乎等于 1。
- 定理（$\ge1/2$）与典型（$\approx1$）之间的差距来自证明手段，而不是数学事实：光滑性本身就是概率约 $10^{-12}$ 的稀有事件。
- 实测相邻对的 $\log\mathrm{rad}(x_jx_{j+1})/\log x_j\ge1.5$，远高于 abc 预测的下界约 $1$。所以 abc 版本的条件同样远未触及真实数据的边界。

### Gaps
- 我没有拿到 $2^{71}$ 处的精确计数（递归计数太慢，已中止），用的是 HT 估计；HT 在 $2^{40}$、$2^{50}$ 两处与精确值吻合到 0.5%。
- 对循环长度下界 $K\gtrsim10^{11}$ 只给量级，没有重新查文献。

---

## Q4：这些加强能否与循环条件（$D\mid C$、乘积恒等式）相互作用得到矛盾？

### Takeaway
目前看不到矛盾路径。乘积/根式恒等式只是重新编号后的同义反复；光滑性给出的线性形式含有更多对数，常数比整循环的经典形式 $S\log2-K\log3$（只含 2 个对数）差得多。所以这些加强最多给出"多数元素有大素因子 / 相邻对根式近满"，不会推出循环不存在。

### Cited Findings
- 可证完整的光滑列表只覆盖 $P\le100$，这限制了任何把 Størmer 结论推到更强局部条件的计算路径 — [arXiv:2509.17699](https://arxiv.org/abs/2509.17699)
- 就连强 abc 也只蕴含光滑 abc 解的 $\kappa_0\ge1$，而不是 $3/2$；把"无光滑解"类结论推向最优需要比 abc 更强的假设 — [Lagarias–Soundararajan](https://arxiv.org/pdf/0911.4147)

### Inferences
- **乘积恒等式** $\prod_j(1+\tfrac1{3x_j})=2^S/3^K$ 的窗口版本是 $\prod_{i=j}^{j+k-1}(1+\tfrac1{3x_i})=2^{U_{j,k}}x_{j+k}/(3^kx_j)$。光滑性的作用只是让右边成为 $S$-单位，从而能用 Baker 方法（见 Q1 (b)(c)）。对整个循环（$k=K$），右边自动是 $2^S/3^K$，不需要任何光滑性，而且只含 2 个对数，已经给出最优的经典结论 $m\le K^{O(1)}$。光滑性没有提供新的全局信息。
- **根式恒等式**：$\gcd(x_j,3x_j+1)=1$，且 $3x_j+1$ 的奇部分恰为 $x_{j+1}$，所以 $\mathrm{rad}\prod(3x_j+1)=2\,\mathrm{rad}\prod x_j$ 只是对下标重新编号，没有信息。"循环中出现的素数集合 $\mathcal P$ 在 $p\mapsto$'整除某个 $3x+1$'下封闭"也是同义反复。可证的另一个事实是 $3\notin\mathcal P$。
- **与 $D\mid C(w)$ 的关系**：$x_0=C(w)/D$，$D=2^S-3^K$。光滑性和根式条件只约束 $C(w)/D$ 的素因子分布，而 $D$ 的素因子（通常很大）和 $C(w)$ 之间没有可利用的联系。abc 应用在 $2^S=3^K+D$ 上只给出 $D$ 不太小，已被 Baker 方法覆盖。
- **唯一的非空间**：若能证明"在 $x\ge2^{71}$ 时 S?S 不出现"（例如为 $P=97$、差 $c=3+2^u$ 开发 Lehmer/Pell 型完整算法，并结合 $u\le C\log\log x$ 的 2-adic 约化），就能得到 $|L|\ge\lceil2K/3\rceil$。但这仍然只是"多数元素有大素因子"，不会推出矛盾。按用户在会话中的担忧，这条路"最终仍依赖整循环条件"：唯一能排除循环的全局信息仍是 $S\log2-K\log3$ 与 $D\mid C$。

### Gaps
- 未检索到把光滑性或根式条件与 $D\mid C$ 结合的文献。
- 我没有尝试为 $c=3+2^u$ 推广 Lehmer 方法；它是否可行（解类数、Lucas 型序列的本原素因子问题）仍未解决。
