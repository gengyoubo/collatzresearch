# 滑动窗口和 N_i(a)：词组合与偏差理论能给出什么（面向第四阶段 3(a,b) 类）

记号。循环字 $w$，长 $S$，含 $R$ 个 1；$r_t=\sum_{s<t}w_s$，$H_t=Rt-Sr_t$；$N_t(a)=\sum_{s=t}^{t+a-1}w_s$，于是 $S\,N_t(a)=Ra-(H_{t+a}-H_t)$。首个幸存类 $(S,R)=3(a,b)$，$a/b$ 是 $\log_23$ 的收敛分数，此时 $Ra=Sb$，记 $g(t):=N_t(a)-b=-(H_{t+a}-H_t)/S\in\mathbb Z$。证据标签：【证】纸笔证明（本笔记内给出，初等）；【算】数值实验；【启】启发式；【文】文献结论。实验脚本在 `C:\Users\gengy\AppData\Local\Temp\claude\s\130423638143\scratchpad\Ni_comb\`（`band.py`、`breaker.py`、`extrap.py`），可能被系统清理。

## 问题 1：平衡、Sturm 字、交换复杂度，以及水平集 {i : N_i(a)=b}

### Takeaway
文献把"窗口和取几个值"完全刻画为交换（abelian）复杂度：二元字的 $\rho^{ab}(n)=\max_iN_i(n)-\min_iN_i(n)+1$，有界当且仅当 $C$-平衡；非周期且处处 $\rho^{ab}=2$ 当且仅当 Sturm 字。水平集只有在 Sturm/旋转编码情形有精确描述（三间隙定理）。对一般字，文献里没有水平集结果。对 3(a,b) 类，本笔记给出三条初等精确事实：$g$ 的三项和恒为零；高度跨度 $<2S$ 时至少 $a=S/3$ 个位置满足 $N_t=b$；以及 $|\{N_t=b\}|\ge S-2E_v$。

### Cited Findings
- 【文】Coven–Hedlund：二元右无限字 $\omega$ 非周期且平衡（即 Sturm 字），当且仅当对所有 $n\ge1$ 有 $\rho^{ab}_\omega(n)=2$。周期性的判据是 $\omega$ 周期当且仅当存在 $n_0$ 使 $\rho^{ab}_\omega(n_0)=1$（Richomme–Saari–Zamboni 2011 的定理 4.1 与引理 2.3，转述 Coven–Hedlund 1973）— [Richomme, Saari, Zamboni, *Abelian complexity of minimal subshifts*, J. London Math. Soc. 83 (2011) 79–95, arXiv:0911.2914](https://arxiv.org/abs/0911.2914)
- 【文】$C$-平衡的定义：同长因子 $U,V$ 对每个字母都有 $||U|_x-|V|_x|\le C$。$\rho^{ab}$ 有界当且仅当字对某个 $C$ 是 $C$-平衡的；若 $\rho^{ab}\le K$，则字是 $(K-1)$-平衡的（引理 2.2）— [RSZ 2011](https://arxiv.org/abs/0911.2914)
- 【文】Thue–Morse 字：$n$ 为奇数时 $\rho^{ab}(n)=2$，$n\neq0$ 为偶数时 $\rho^{ab}(n)=3$（定理 3.1）。二元非周期字具有这一交换复杂度，当且仅当它是 Thue–Morse 态射 $\mu:0\mapsto01,1\mapsto10$ 的像（至多差一个首字母）（定理 3.3）— [RSZ 2011](https://arxiv.org/abs/0911.2914)
- 【文】有界交换复杂度的极小子移位对每个 $k$ 都含交换 $k$ 次幂（定理 5.1，用 van der Waerden 定理证明）。Sturm 字的每个位置都开始一个交换 $k$ 次幂，交换周期取两个值 $\ell_1,\ell_2$ 之一（定理 6.1）。"每个位置都以固定周期 $m$ 开始交换 $k$ 次幂"的字必然最终周期，所以两个周期是最优的（注 6.2）— [RSZ 2011](https://arxiv.org/abs/0911.2914)
- 【文】Fici 等人给出 Sturm 字在给定位置、给定交换周期下交换幂最大指数的公式。交换临界指数 $\ge\sqrt5$，Fibonacci 字取等；它有限当且仅当斜率 $\alpha$ 的部分商有界，且等于 $\alpha$ 的 Lagrange 常数 — [Fici, Langiu, Lecroq, Lefebvre, Mignosi, Peltomäki, Prieur-Gaston, *Abelian powers and repetitions in Sturmian words*, TCS 2016, arXiv:1506.02797](https://arxiv.org/abs/1506.02797)
- 【文】三距离/三间隙定理（Sós、Świerczkowski、Slater）与 Sturm 字的组合联系，包括由此推出 Morse–Hedlund 的回归函数，见综述 — [Alessandri, Berthé, *Three distance theorems and combinatorics on words*, Enseign. Math. 44 (1998) 103–132](https://www.irif.fr/~berthe/Articles/3d.pdf)
- 【文】多维情形：Berthé–Tijdeman 刻画了 $\mathbb Z^n$ 上的 1-平衡字，并定量描述了二维 Sturm 字的不平衡程度 — [Berthé, Tijdeman, *Balance properties of multi-dimensional words*, TCS 273 (2002) 197–224](https://www.irif.fr/~berthe/Articles/berthe-words.pdf)

### Inferences
- 【证】**Sturm/机械字的水平集。** 斜率 $\alpha$、截距 $\rho$ 的机械字有 $N_i(a)=\lfloor(i+a)\alpha+\rho\rfloor-\lfloor i\alpha+\rho\rfloor\in\{\lfloor a\alpha\rfloor,\lceil a\alpha\rceil\}$，并且 $N_i(a)=\lceil a\alpha\rceil$ 当且仅当 $\{i\alpha+\rho\}\in[1-\{a\alpha\},1)$。所以水平集是旋转对一个长 $\{a\alpha\}$ 区间的编码，密度为 $\{a\alpha\}$。由三间隙定理，相邻元素的间隔至多取三个值。这是标准推导，上面的文献提供了工具。对 3(a,b) 类没有直接用处：斜率 $b/a$ 的机械字以 $a$ 为周期，$w=u^3$ 不本原。本原字必须偏离机械字。
- 【证】**三项和恒为零（只用到 $S=3a$）。** $g(t)+g(t+a)+g(t+2a)=-(H_{t+3a}-H_t)/S=0$，因为 $H$ 以 $S$ 为周期。所以 $\sum_tg(t)=0$；$g$ 每步变化 $w_{t+a}-w_t\in\{-1,0,1\}$；$w$ 不以 $a$ 为周期时 $g\not\equiv0$，因而 $g$ 正负两侧都取到，至少穿越 0 两次，$|\{N_t=b\}|\ge2$。不加其他条件时，这个下界只能到常数：没有平坦性假设，水平集可以只占 $O(1)$ 个位置。
- 【证】**跨度 < 2S 时水平集至少占 1/3。** 若 $\max H-\min H<2S$，则 $|g|\le1$。由三项和为零，每个三元组 $\{t,t+a,t+2a\}$ 的 $g$ 值只能是 $(0,0,0)$ 或 $(1,-1,0)$ 的排列，必含一个 0。所以 $|\{t:N_t(a)=b\}|\ge a=S/3$。【算】在 $(1455,918)$ 上，带宽 $1.99S$ 的均匀带状字 $g\in\{-1,0,1\}$，实测比例 $f\approx0.60$（`band.py`）。
- 【证】**用带外例外数 $E_v$ 表达（接 G9.3-visits.md 式 (2)）。** $H_{t+a}-H_t=S(b-N_t)$ 是 $S$ 的倍数。若 $H_t,H_{t+a}$ 同在一个宽 $S$ 的整数区间 $[v,v+S-1]$ 内，二者必相等，于是 $N_t=b$。因此 $|\{t:N_t=b\}|\ge S-2E_v$。同一个 $E_v$ 已控制机械分段数 $p(w)\le\max(1,2E_v)$ 和到机械字的汉明距离 $d(w)\le2E_v$（[G9.3-visits.md](../../G9.3-visits.md)）。所以"段数少"、"近机械"、"水平集几乎满"都由同一个量控制。
- 【证】**三元组精确计数。** 对每个三元组，$H_t,H_{t+a},H_{t+2a}$ 模 $S$ 同余，写作 $S$ 的整数层 $q_1,q_2,q_3$；该三元组贡献的零点数等于循环相邻层相等的对数，只能是 0、1 或 3。若一个宽 $S$ 的带内含全部位置的比例为 $\varphi$，则 $|\{N_t=b\}|\ge(\varphi S-a)/2=a(3\varphi-1)/2$。
- 【启】平顶条件 $Z(w)=\sum_{\text{奇}}2^{-\text{depth}}\ge zR$ 用 Markov 不等式只给出"距顶 $\le1.585$ 位（一个宽 $S$ 的带）的奇位置 $\ge R(z-1/3)/(2/3)$"。$z=0.54$ 时这约为 $0.31R\approx0.196S$ 个位置，$\varphi<1/3$，不足以用上一条推出正比例的水平集。$Z$ 型平顶本身不能证明 $f>0$；需要更强的集中假设（跨度 $<2S$，或 $\varphi>1/3$）。

### Gaps
- 没有找到关于一般（非 Sturm、非自动）字中窗口和水平集 $\{i:N_i(a)=b\}$ 的密度、间隙或回归时间的文献结果；现有结果都针对 Sturm、旋转编码或特定态射字。
- 没有核实 Morse–Hedlund 1940 与 Coven–Hedlund 1973 的原文，只引用了 RSZ 2011 的转述。

## 问题 2：交换相等（N_i = b）与真正重复（距离 a 处的公共因子）的关系

### Takeaway
对二元字，两者之间有一条精确的桥：$w[i,i+L)=w[i+a,i+a+L)$ 当且仅当 $N_t(a)$ 在 $t\in[i,i+L]$ 上为常数。对 3(a,b) 类，第四阶段需要的"阿基米德近 + 2 进长公共未来"等价于 $g$ 在 0 层上有长平台。所以"水平集大"和"平台长"是同一条游走的两种统计量，前者不推出后者。交换 Fine–Wilf 与交换幂文献都只给出交换层面的结论，不能转成因子相等。

### Cited Findings
- 【文】Constantinescu–Ilie（Bull. EATCS 89, 2006）对两个互素交换周期证明了 Fine–Wilf 型定理，并对非互素情形提出猜想。Blanchet-Sadri、Simmons、Tebbe、Veprauskas 证明该猜想不成立，但给出依赖于两个周期的长度界，长度超过界时结论成立，部分界是最优的 — [Blanchet-Sadri et al., *Abelian periods, partial words, and an extension of a theorem of Fine and Wilf*, RAIRO-ITA 47 (2013) 215–234](https://www.numdam.org/item/ITA_2013__47_3_215_0)
- 【文】交换复杂度与因子复杂度可以完全分离。Champernowne 字在 Thue–Morse 态射下的像有指数级因子复杂度，但 $\rho^{ab}\le3$（即 2-平衡）。反过来，Cassaigne–Ferenczi–Zamboni 构造了因子复杂度为 $2n+1$、但对任何 $C$ 都不 $C$-平衡的字 — [RSZ 2011，引言](https://arxiv.org/abs/0911.2914)
- 【文】普通重复可以几乎完全避免：存在只含 3 个不同平方（$00,11,0101$）的无限二元字，3 是最小值 — [Fraenkel, Simpson, *How many squares must a binary sequence contain?*, Electron. J. Combin. 2 (1995) #R2](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1r2)；有界交换复杂度的字却必含任意次交换幂（[RSZ 2011，定理 5.1](https://arxiv.org/abs/0911.2914)）。

### Inferences
- 【证】**平台恒等式。** $N_{t+1}(a)-N_t(a)=w_{t+a}-w_t$。所以 $w_{t+a}=w_t$ 对所有 $t\in[i,i+L)$ 成立，当且仅当 $N_t(a)$ 在 $[i,i+L]$ 上为常数。全局版本：$N_t(a)$ 对所有 $t$ 为常数，当且仅当 $w$ 以 $a$ 为周期；二元情形下"交换周期 $a$ 处处成立"就等于"周期 $a$"。
- 【证】**第四阶段的危险平移。** 在 3(a,b) 类上，$N_t=b\iff H_{t+a}=H_t$，这正是 $x_t/x_{t+a}=2^{\pm\theta\delta}$、阿基米德意义下近重合的点对（报告 [有限系数集判据](../../../reports/有限系数集判据.md) 中 $L(t)\approx\log_2x+\log_2|r\alpha-t|$ 的那一项）。2 进公共未来长度 $L$ 等价于 $g$ 在 $[t,t+L]$ 上恒为 0；公共过去对应 $g$ 在 $t$ 左侧恒为 0。所以"约 35 位双侧上下文一致"就是：**游走 $g$ 在 0 层上有一个长约 35 的平台**（2 进与 3 进各位按 $1$ 位/位置、$p\log_23\approx1$ 位/位置折算；隐藏的 3 进超额另计）。
- 【证】**平台长度的下界只来自失配数。** 记 $m_a=\#\{t:w_t\neq w_{t+a}\}$，即 $g$ 的非零步数。0 层的每个极大平台都以一个非零步结束，所以最长 0 层平台 $\ge|\{g=0\}|/m_a$。若 $C$ 是任一以 $a$ 为周期的字（例如斜率 $b/a$ 的机械字），则 $m_a\le2\,d_H(w,C)$。结合问题 1 的结论和 $d(w)\le2E_v$，得到：**最长的距离 $a$ 公共因子（位于 $N=b$ 层）$\ge(S-2E_v)/(4E_v)-1$**。要从这里得到 35 个位置，需要 $E_v\lesssim S/144$，即带外位置少于约 0.7%。这是近机械区（G2.1）的结论，不是第四阶段的平顶区。
- 【启】平台恒等式把问题从"交换结构"完全转成"失配序列 $m_t=w_t\oplus w_{t+a}$ 在 $\{g=0\}$ 上的零游程"。交换文献（Fine–Wilf、交换幂）处理的是"某段可以切成交换等价的块"，不控制 $m_t$ 的游程，因此推不出因子相等。分离例子（$\mu$(Champernowne)、只含三个平方的字）说明这一点对一般字确实不能做到。

### Gaps
- 没有核实 Constantinescu–Ilie 与 Blanchet-Sadri 等人的精确长度界；它们针对的是整个因子的交换周期，与本问题中的"局部平台"不是同一个量。
- 没有检索 $k$-交换等价（Karhumäki 等）文献，它是交换相等与因子相等之间的分层；它是否给出 $\{g=0\}$ 上的平台下界，未查。
- "gapped repeats / 固定间隔重复"方面的算法文献未检索。

## 问题 3：避免——很多 N_i = b 的位置，却没有距离 a 处的长重复；计数估计

### Takeaway
可以避免，而且代价很小。在宽带平顶字上，水平集占正比例（$f\approx0.3$–$0.85$），0 层平台的典型最长长度只是 $\log_{1/q}(Sf(1-q))$。若要求不出现长度 $\ge\ell$ 的平台，满足条件的字所占比例约为 $e^{-E_\ell}$，其中 $E_\ell=Sf(1-q)q^\ell$。在第四阶段尺度、$\ell=35$ 时，$E_\ell$ 约在 $20$ 到 $7\times10^3$ 之间（对应带宽 $5S$ 到 $2S$），熵损失只有 $10^1$–$10^4$ 位，而总熵为 $hS\approx2\times10^{11}$ 位。纯计数不能强迫危险平移上出现 35 位一致。小规模的贪心构造在保持约 58% 的位置 $N_t=b$ 的同时，把平台压到 $\le4$。

### Cited Findings
- 【算】$(S,R)=(1455,918)=3(485,306)$，均匀带状循环字（高度限制在宽 $W\cdot S$ 的带内，用后向计数 DP 精确均匀采样），每个 $W$ 取 6 个样本。$f=|\{N_t=b\}|/S$，$q=P(w_t=w_{t+a}\mid N_t=b)$，"最长公共"指 0 层平台对应的最长距离 $a$ 公共因子（`band.py`）：

| $W$（单位 $S$） | $f$ | $q$ | 0 层平台数 | 最长公共因子 | $g$ 的范围 |
|---|---|---|---|---|---|
| 1.05 | 0.977 | 0.976 | 34 | 109–204 | $-1..1$ |
| 1.3 | 0.846 | 0.817 | 225 | 22–36 | $-1..1$ |
| 1.6 | 0.729 | 0.696 | 322 | 17–23 | $-1..1$ |
| 2.0 | 0.604 | 0.628 | 327 | 10–26 | $-1..1$ |
| 3.0 | 0.433 | 0.580 | 264 | 10–13 | $-2..2$ |
| 5.0 | 0.264 | 0.541 | 175 | 5–13 | $-4..4$ |

  预测值 $\log_{1/q}(Sf(1-q))$ 在 $W=3$ 时为 10.2，实测 10–13 — 本笔记实验
- 【算】贪心破坏（`breaker.py`）：在 0 层最长平台中部做相邻 01↔10 交换，带宽上限放宽 $0.15S$。$W=2$、目标 $\ell_0=4$ 时用 35–53 次交换（汉明距离 70–94，占 5–6%），最长平台从 11–14 降到 4，$f$ 只从约 0.60 降到约 0.58。$W=3$、目标 4 时用 15–23 次交换，$f\approx0.43$ 几乎不变。有一次运行因交换在两个平台间振荡而卡住（2000 次上限），另一次因带宽约束找不到可行交换，停在 6 — 本笔记实验
- 【算·启】外推到首个幸存类 $S=342624982812$。局部统计 $(f,q)$ 只依赖以 $S$ 为单位的带宽：步长 $R/S$、$(S-R)/S$ 与 $S$ 无关，所以带内游走的统计随尺度不变（`extrap.py`；$h$ 为带状图的 Perron 熵）：

| $W$ | $h$（位/位置） | $E_{35}=Sf(1-q)q^{35}$ | 典型最长平台 | 避免 35 的熵代价（位） | $hS$（位） |
|---|---|---|---|---|---|
| 1.3 | 0.315 | $4.5\times10^7$ | 122 | $6.5\times10^7$ | $1.1\times10^{11}$ |
| 1.6 | 0.508 | $2.4\times10^5$ | 69 | $3.4\times10^5$ | $1.7\times10^{11}$ |
| 2.0 | 0.646 | $6.5\times10^3$ | 54 | $9.4\times10^3$ | $2.2\times10^{11}$ |
| 3.0 | 0.802 | 327 | 46 | 472 | $2.7\times10^{11}$ |
| 5.0 | 0.892 | 19 | 40 | 28 | $3.1\times10^{11}$ |

### Inferences
- 【启】**计数估计。** 在一个混合良好的平顶测度下，0 层平台近似为几何长度、Poisson 出现的事件：长度 $\ge\ell$ 的平台个数约为 $E_\ell=Sf(1-q)q^\ell$，$q\approx p_h^2+(1-p_h)^2$（$p_h$ 是该高度处出 1 的条件概率）。因此，$\#\{$满足平顶约束、$f$ 达到典型值、且没有长 $\ge\ell$ 的 0 层平台的字$\}\approx2^{hS}\exp(-E_\ell)$。对每个平台花 $O(1)$ 位做局部修改的构造给出同阶下界 $2^{hS-O(E_\ell)}$。由于 $E_\ell\ll hS$ 对所有 $W\ge1.3$ 都成立，避免是"便宜的"。这与报告的结论一致："对手只需在每个危险位置的窗口里各制造一处不同"。
- 【启】**但典型平顶字确实有长平台。** $W=2$–$5$ 时，第四阶段典型平顶字的最长 0 层平台为 40–54，超过所需的约 35。所以随机平顶字在危险平移上"自动成功"，失败字必须是刻意构造的，这一点与报告对一般点对的结论（典型 i.i.d. 字最长重复约 82–85 位）同方向。用熵对照，$W\approx2$（$h=0.65$）大致对应 $z\ge0.54$（$h^*\approx0.61$），$W\approx3$（$h=0.80$）大致对应 $z\ge0.31$（$h^*\approx0.83$）。这个对应只是按熵匹配，平顶型（$Z$）与带型约束并不等价。
- 【启】$\ell$ 每增加 1，$E_\ell$ 乘以 $q\in(0.54,0.82)$。要让计数论证起作用，需要 $E_\ell\gtrsim hS$，即 $\ell\lesssim\log_{1/q}(f(1-q)/h)$，为 $O(1)$。所以纯计数最多强迫长度 $O(1)$ 的平台，远低于 35。

### Gaps
- 没有找到任何文献对"给定水平集密度下、禁止距离 $a$ 长重复的字数"做过计数；上面的估计是 Poisson 聚集启发式加小规模实验，未证明。
- 实验只在 $S=1455$ 上做，外推依赖"带内统计与 $S$ 无关"这一假设（对带状均匀测度合理，对精确的 $Z(w)\ge zR$ 约束未验证）。
- 贪心破坏是一个弱对手；它不处理两侧上下文中的 3 进隐藏超额，也没有同时控制其他收敛平移（如 $(84,53)$、$(569,359)$）。

## 问题 4：偏差 / 平坦性对 (i) 水平集大小、(ii) 重复、(iii) 两者是否被强迫

### Takeaway
(i) 带宽 $<2S$（或宽 $S$ 带外位置少）可以**证明**水平集至少占正比例；$Z$ 型平顶本身不够。(ii) 任何有界偏差条件，只要允许正熵，就**不**强迫 0 层长平台。平台长度只受失配数 $m_a$ 控制，只有近机械（$E_v=o(S)$）才强迫长平台。(iii) 文献中的分离例子与本笔记实验都说明：低偏差 ⇏ 低因子复杂度 ⇏ 长重复。

### Cited Findings
- 【文】低偏差不推出低复杂度：$\mu$(Champernowne) 是 2-平衡的（$\rho^{ab}\le3$），因子复杂度却是指数级的 — [RSZ 2011](https://arxiv.org/abs/0911.2914)
- 【文】项目已证：机械段判据 $\max H-\min H<S$ 当且仅当一段可用单个机械截距表示；$p(w)\le\max(1,2E_v)$；$d(w)\le2E_v$（Lean：`hamming_of_prefix_exceptions`）— [G9.3-visits.md](../../G9.3-visits.md)
- 【文】项目已证：缩放偏差 $<1$ 当且仅当是机械字（`small_scaled_discrepancy_iff_mechanical`）；固定 $W$ 的 `00111b` 块族与机械字的交换距离 $\ge S/6$，但有一个至多两处失配的非零循环移位，公共未来窗口 $\ge2k-1$ — [README §G2.1](../../README.md)
- 【算】带宽 $W<2$ 的样本全部满足 $g\in\{-1,0,1\}$，$f\ge1/3$；$W=3,5$ 时 $g$ 的范围扩到 $\pm2,\pm4$，$f$ 降到 0.43、0.26，仍为正比例（表见问题 3）— 本笔记实验

### Inferences
- 【证】**(i) 的精确陈述。** 对 3(a,b) 类的任意本原循环字：
  (a) $|\{N_t=b\}|\ge2$；
  (b) $\max H-\min H<2S\Rightarrow|\{N_t=b\}|\ge S/3$；
  (c) $|\{N_t=b\}|\ge S-2E_v$（对任意 $v$）；
  (d) 若一个宽 $S$ 的带含比例 $\varphi$ 的位置，则 $|\{N_t=b\}|\ge a(3\varphi-1)/2$。
  更一般地，带宽 $W\cdot S$ 只推出 $|g|\le\lfloor W\rfloor$，即 $\rho^{ab}_w(a)\le2\lfloor W\rfloor+1$。三项和为零的约束加上 $|g|\le k$，并不能对 $k\ge2$ 给出零点的正比例下界（如 $(1,1,-2)$ 三元组不含 0），所以 $W\ge2$ 时比例下界要靠测度或集中假设，不是确定性的。
- 【证】**(ii) 的精确陈述。** 最长 0 层平台 $\ge|\{g=0\}|/m_a\ge(S-2E_v)/(2d_H(w,C))$，$C$ 为任一 $a$-周期字。在不对 $m_a$ 作假设时，只能保证平台长度 $\ge1$（当 $\{g=0\}\neq\emptyset$）。【算】实验中保持 $f\approx0.58$、平台 $\le4$ 的字存在（问题 3），说明在 $W\approx2$ 下这个"只能保证常数"在小尺度上是实际情形，不只是证明技术的不足。
- 【证/启】**(iii)。** 平坦性强迫两者的唯一已知机制是近机械：$E_v\le\varepsilon S$ 同时给出 $f\ge1-2\varepsilon$ 和平台 $\ge(1-2\varepsilon)/(4\varepsilon)-1$。第四阶段的平顶字熵 $h^*\approx0.61$–$0.83$，由计数，$a$-周期字只有 $2^{S/3}$ 个，其汉明半径 $\varepsilon S$ 邻域总共约 $2^{(1/3+H_2(\varepsilon))S}$ 个字；所以当 $H_2(\varepsilon)<h^*-1/3$（$h^*=0.61$ 时 $\varepsilon\approx0.05$）时，**绝大多数**平顶字到任何 $a$-周期字的距离 $\ge\varepsilon S$，$\varepsilon$ 不小（这是对多数字的结论，不排除个别近机械平顶字）。所以平坦性能强迫 (i)（在跨度 $<2S$ 或 $\varphi>1/3$ 的强形式下），不能强迫 (ii)。缺失的"一致"必须来自 $D\mid c$ 本身，而不是来自高度剖面的形状。这与 [有限系数集判据](../../../reports/有限系数集判据.md) 的结论一致，并把它精确化为：**需要证明的是整数循环的失配序列 $w_t\oplus w_{t+a}$ 在 $\{H_t=H_{t+a}\}$ 上有一个长约 35 的零游程。**
- 【启】可能有用的方向：由于 $g$ 是 $\{-1,0,1\}$ 步、三项和为零的游走，平台长度、平台个数与 $m_a$ 之间是纯组合关系；若能从 $D\mid c$ 推出 $m_a$ 的上界（例如 $m_a\le S/2^{30}$ 量级），平台下界立即成立。反过来，$m_a$ 的上界等价于 $w$ 与 $\sigma^aw$ 汉明距离小，即 [README §G2.1.1](../../README.md) 中 $H_{\min}$ 型的量在特定平移 $a$ 上的估计。

### Gaps
- 没有对 $Z(w)\ge zR$ 型平顶约束本身证明 $f$ 的正比例下界；上面 (b)、(d) 需要更强的集中假设。
- 没有找到"有界偏差（$C$-平衡）字的固定间隔重复/失配密度"的文献结果。

## 问题 5：把窗口和 / 交换复杂度用于 Collatz 奇偶字的文献

### Takeaway
已有文献只涉及 Sturm/Christoffel 端点（极平衡字）或实数/2 进扩展中的 Sturm 奇偶向量。没有找到任何把交换复杂度、窗口和水平集或固定间隔重复用于一般 Collatz 循环字的结果。

### Cited Findings
- 【文】Knight 证明"高循环"（给定长度与奇步数时元素最大的有理循环，其奇偶串是上 Christoffel 字）都不是整数循环（同行评审）。项目在 Lean 中证明了更强的机械字版本（`MechanicalWord.lean`）— [Knight, *Collatz high cycles do not exist*, Discrete Math. 349(3) 114812 (2026), doi:10.1016/j.disc.2025.114812](https://doi.org/10.1016/j.disc.2025.114812)；[项目 README 文献核查](../../README.md)
- 【文】Fernández 的预印本把非平凡循环问题改写为给定长度和密度的二元字问题，Christoffel（平衡）字作为极值情形 — [arXiv:2607.24844, *Christoffel words as extremal structures in Collatz dynamics*](https://arxiv.org/abs/2607.24844)；项目 README 记录其定理 7.3 已有反例（$N=3,r=1$），第 8 节依赖它（[README](../../README.md)）
- 【文】在实数与 2 进扩展中，某些 $3x+1$ 型轨道的奇偶向量是 Sturm 字 — [arXiv:2101.12747, *The 3x+1 periodicity conjecture in ℝ*](https://arxiv.org/abs/2101.12747)
- 【文】Cox–Ghosh–Sultanow 把 Halbeisen–Hungerbühler 关于有理 Collatz 循环长度最优界的方法推广到 $3n+c$ 循环 — [arXiv:2101.04067](https://arxiv.org/abs/2101.04067)（摘要中未提到平衡/Sturm 字，搜索摘要称其涉及 $\lfloor jn/l\rfloor$ 型奇偶向量，未核实）

### Inferences
- 【启】文献只处理了 $\rho^{ab}=2$（Sturm/Christoffel）这个端点。第四阶段需要的是 $\rho^{ab}_w(a)$ 在 3–9 左右、熵为正的中间区域，目前没有相关结果。

### Gaps
- 未核实 Halbeisen–Hungerbühler (Acta Arith. 1997) 原文对平衡奇偶向量的具体用法。
- arXiv:2603.11066 中的"Sturm 障碍"一节属于未审阅的探索性文档，未采信。
- 截至 2026 年 12 月，没有找到把交换复杂度或窗口和水平集用于 Collatz 循环字的同行评审工作。
