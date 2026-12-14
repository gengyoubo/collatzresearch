# G9-width 与下降次数文献的对照

对象是 [G9-width](G9-width.md) 第 2、4、5 节。要查的问题是：有没有人证明过循环的下降次数满足 $d(C)/\log|C|\to\infty$，以及按有界周期模式拼接的情形是否已有结果。

## 1. 已有结果

记号：$|C|$ 为循环的奇数元个数，即本文的 $R$；$m$ 为局部极小数，也就是连续奇数段的个数；Simons 指出它等于 Brox 意义下的下降次数 $d(C)$。全圈按奇偶交替切成的段数 $m_1\approx2m$。

| 文献 | 结论 | 方法 | 是否有效 |
|---|---|---|---|
| Steiner 1978 | 确定了全部只有一次下降的循环 | 有理逼近 | 有效 |
| Brox 2000（Acta Arith. 92, 181–188） | $d(C)<2\log\lvert C\rvert$ 的循环只有有限个；特别地，任意固定 $r$，$d(C)<r$ 的循环有限 | Baker–Feldman 界 | 原则上有效 |
| Mimuro 2001（SUT J. Math. 37） | 一类形如 $1^i$ 后接重复块的简单符号序列只给出有限个循环 | 对数线性形式 | 有效 |
| Luca 2005（SUT J. Math. 41） | 存在绝对常数 $C_1$，任一循环至少有 $C_1\log n$ 个上升（$n$ 为循环长）；上升指块值 $L_j=1$ 的块 | 对数线性形式 | 有效 |
| Simons–de Weger 2005；Hercher 2023（JIS 26） | 不存在 $m\le91$ 的非平凡 $m$-循环；Hercher 的引理 20 给出 $k_{i+j}\le\delta^j\log_2(n_i+1)$，$\delta=\log_23$ | Rhin 界、计算 | 有效 |

说明：

* Brox 的结论来自 Lagarias 注释书目 II 第 18 条，以及原文 PDF 的检索摘录。原文抓取被拒，没有读到，所以对数的底未核实。
* 上一次回复说 Brox 的文章附有撤回证明的勘误。这句话出自搜索摘要，与书目原文不符：书目第 18 条没有任何勘误，全书唯一的勘误属于 Luca（第 68 条）。前述说法作废。

## 2. 没有找到的东西

* $d(C)/\log|C|\to\infty$，即把 Brox 的常数 2 换成任意常数：在书目 II 全部 134 条和若干次检索中都没有出现。Hercher 2023 的引言也没有提到任何“$m$ 随循环长增长”的结果。
* 用子空间定理或 S-单位方程处理 Collatz 循环：书目 II 中没有。检索只找到一篇 2026 年关于发散轨道的 S-单位预印本（arXiv:2611.14569），与循环无关。
* 未覆盖的范围：书目 II 只到 2009 年；2010 年以后只做了网络检索，没有系统性的书目，所以不能断言没人做过。子空间定理给出这类“任意常数倍对数”的结论是行家容易想到的路线，可能以民间结论的形式存在。

## 3. 与 G9-width 的对应

1. **第 2 节 (4) 的初等弧长界**：与 Hercher 引理 20 本质相同。两者都是“奇数段长 $\le\log_2(n+1)$，每段后对数高度至多乘以 $\log_23$”。写文时应引用它，不必当作新结果。
2. **第 5.2 节末尾的全圈推论**：对全圈用 (8)，把 $W$ 换成 $S$，把 $L_*$ 换成 $\log_2(1+R/(3\eta))=O(\log R)$（用 Rhin 或 Simons–de Weger 的 $\Delta$ 下界），得
   $$m_1\ \ge\ \frac{K}{\ln3}\,\ln\frac{S}{L_*+C_K}\quad\Longrightarrow\quad \frac{d(C)}{\ln R}\to\infty .$$
   这把 Brox 的 $d\ge2\log|C|$ 强化成“任意常数倍”，代价是不再有效。按现有检索，这一形式没有先例。
3. **$P>1$ 的有界周期模式**：Mimuro 处理过一类特定的重复块结构，方法有效，但只针对固定形状的全圈符号序列。G9-width 引理 (6) 允许任意 $K$ 段、周期 $\le P$ 的拼接，并且对弧而不只是全圈成立。这是一般化，但 Mimuro 应作为先例引用。
4. **(10) 的跨度表述** $W\ge B-C\ln R\Rightarrow D\nmid c$：它是第 2 点用在下降弧上的版本。前人的结果都以下降次数或上升次数为参数，没有以跨度 $W$ 为参数的；与 [G9-inequality](G9-inequality.md) 的近机械排除放在一起才有意义。

## 4. 建议

* 第 4 节的引理是全文唯一可能是新结果的部分，应该优先核对。需要核对的是 Evertse 讲义定理 9.2 的确切假设：整数向量、各处线性形式独立、$\|X\|^{-\delta}$。
* 在 G9-width 中补上对 Brox、Luca、Hercher 引理 20、Mimuro 的引用，并把第 2 节标注为已知。
* 有效版本：$P=1$ 时 Brox 已经是有效的，所以“$d\ge c\log R$ 对任意给定 $c$ 有效成立”应该能沿 Baker–Feldman 路线推进，这是检验第 4 节结论的一个对照。

## 来源

* Lagarias，[The 3x+1 Problem: An Annotated Bibliography, II](https://arxiv.org/abs/math/0608208)，第 11、18、68、74、94、101 条
* Brox，[Collatz cycles with few descents](https://impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/92/2/111840/collatz-cycles-with-few-descents)
* Hercher，[There are no Collatz-m-Cycles with m ≤ 91](https://arxiv.org/abs/2201.00406)
* Kaneda，[Two remarks on the Collatz cycle conjecture](https://arxiv.org/abs/1010.6206)
* [Divergent trajectories in the 3x+1 problem and a S-units equation](https://arxiv.org/pdf/2611.14569)
