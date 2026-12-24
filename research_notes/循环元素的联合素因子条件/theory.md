# 循环元素的联合素因子条件：理论、约化与五重过滤

记号：映射 $T(x)=(ax+bc)/2^{u}$，$a$ 奇，$b=\pm1$，$c$ 奇。循环 $x_0,\dots,x_{K-1}$，间隔 $u_j$，$S=\sum u_j$，$D=2^S-a^K$。
对 $k\ge1$：$U_{j,k}=\sum_{i<k}u_{j+i}$，部分 $C$：$C_{j,k}=\sum_{i=0}^{k-1}a^{k-1-i}2^{U_{j,i}}$，$C_j:=C_{j,K}$（旋转字的 $C$）。
标注：【证明】【计算】【启发】【推断】。计算脚本：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/jp1/check.py`（`python -I` 运行）。
注：任务中提到的两份背景报告（`Størmer 型整数性条件/report.md`、`加法组合工具排除循环评估/report.md`）在磁盘上**不存在**，五重过滤按任务描述中的定义使用。

## 问题 1：约化引理——联合整除是"字的性质"还是新信息？

### Takeaway
【证明】对任何素数 $p$，$v_p(x_j)=v_p(c)+v_p(C_j)-v_p(D)$；故 $p\nmid D$ 时整除位置集与指数**完全由字 $w$（和 $c$）决定**，对所有缩放的有理循环相同；$p\mid D$ 时的条件正是 $D\mid cC$ 的分量。用户的蕴含及其**逆命题都成立**，二者都是恒等式 $2^{U_{j,k}}C_{j+k}=a^kC_j+D\,C_{j,k}$ 的直接推论。

### Cited Findings
- 循环元素的闭式 $x=\dfrac{\sum 3^{\cdot}2^{\cdot}}{2^m-3^n}$（Böhm–Sontacchi 1978 起，多次被重新发现；该公式也有非整数解，即本文的"有理循环"）— [arXiv 2412.02902](https://arxiv.org/pdf/2412.02902); [arXiv 1504.03040](https://pdf.arxiv.org/pdf/1504.03040)
- 以 "$2^n-3^k$ 整除 $A_k$" 表述的循环猜想 — [arXiv 1010.6206](https://arxiv.org/pdf/1010.6206)
- $3n+c$ 循环与 Collatz 循环的对应（缩放）— [arXiv 2101.04067](https://arxiv.org/pdf/2101.04067)

### Inferences
- 【证明】段关系：迭代 $2^{u_j}x_{j+1}=ax_j+bc$ 得
  $$2^{U_{j,k}}x_{j+k}=a^kx_j+bc\,C_{j,k}\qquad(\ast)$$
  取 $k=K$ 得 $x_j=bc\,C_j/D$。代入 $(\ast)$ 并乘 $D/(bc)$ 得**字恒等式**
  $$2^{U_{j,k}}C_{j+k}=a^kC_j+D\,C_{j,k}.\qquad(\ast\ast)$$
  【计算】随机 $a\in\{3,5,7,181\}$、$b=\pm1$、$c\in\{1,5,7,9,25\}$、$K\le9$ 的字，$(\ast)$、$(\ast\ast)$（含 $k$ 到 $2K-1$ 的绕圈情形）全部精确成立；$v_p$ 公式与下述等价式共 28457 次检验，0 例外。
- 【证明】约化：$v_p(x_j)=v_p(c)+v_p(C_j)-v_p(D)$（$b=\pm1$）。若 $p\nmid D$，则 $R_p=\{j:p\mid x_j\}$ 及各 $v_p(x_j)$ 只依赖 $(w,c)$；若 $p\nmid c$，只依赖 $w$。对缩放的整数循环 $3x+Q_1(w)$ 与有理 $3x+1$ 循环，在 $p\nmid Q_1$ 处 $v_p$ 完全相同（缩放过滤器）。
- 【证明】用户蕴含：$p$ 奇，$p\mid x_j,\ p\mid x_{j+k}\Rightarrow p\mid bc\,C_{j,k}$；若 $p\nmid c$ 则 $p\mid C_{j,k}$。**逆命题**：若 $p\mid x_j$ 且 $p\mid bcC_{j,k}$，则 $p\mid 2^{U}x_{j+k}$，$p$ 奇 $\Rightarrow p\mid x_{j+k}$。故在 $p\mid x_j$ 的前提下 $p\mid x_{j+k}\iff p\mid bcC_{j,k}$；对 $p^e$ 同理（$\min(v_p(x_j),v_p(x_{j+k}))\ge e \Rightarrow p^e\mid bcC_{j,k}$；逆向为 $v_p(x_j)\ge e,\ p^e\mid bcC_{j,k}\Rightarrow v_p(x_{j+k})\ge e$）。对有理循环在 $\mathbb Z_{(p)}$ 中同样成立。
- 【证明】全部整数性坍缩为一个同余：$(\ast\ast)$ 取 $k=1$：$2^{u_j}C_{j+1}=aC_j+D$，故 $D\mid C_j\iff D\mid C_{j+1}$。因此"所有 $x_j$ 均为整数"$\iff D\mid cC_0$（$c=1$ 时 $\iff D\mid C_0$）。
- 【证明】$k=K$（绕一整圈）：$p\mid x_j$ 与 $p\mid x_{j+K}=x_j$ 自动成立，条件变为 $x_j\mid bcC_j$，商恰为 $D$——即重新得到 $D\mid cC$，没有新内容（对应任务 3(b)）。
- 【推断】结论：任何"$p$ 同时整除 $x_j,x_{j+k}$"型条件 = （$p\nmid D$ 部分：字 $w$ 上关于整数 $C_j$ 的恒真事实）+（$p\mid D$ 部分：$D\mid cC$ 的分量）。它是闭包无关的（对轨道段成立），只有涉及 $p\mid D$ 时才携带循环的整数性内容。

### Gaps
- 原始 Böhm–Sontacchi (1978) 文本未取得，公式出处依二手文献。

## 问题 2：位置集 $R_p$ 的结构与上界

### Takeaway
【证明】对 $p\nmid 2a\,bc\,D$，$x_j\bmod p$ 是仿射映射 $y\mapsto2^{-u}(ay+bc)$ 的闭轨，$R_p$ 由字唯一决定。**被迫**的约束只有两类：(i) 相邻排斥 $|R_p|\le\lfloor K/2\rfloor$；(ii) 尺寸型 $|R_{p^e}|\cdot e\log p\le\Lambda(w):=\sum_j\log(a+2^{u_j})$（$|R_{p^e}|\ge2$ 时）。"$|R_p|\le K/p+$误差"**不是**被迫的：可构造字使 $5$（或任何满足 $-a\in\langle2\rangle\bmod p$ 的 $p$）整除一半元素。

### Cited Findings
- Størmer 定理：固定素数集上的相邻光滑数对有限，可经 Pell 方程全部求出；$k$ 个素数时至多 $3^k-2^k$ 对 — [Wikipedia: Størmer's theorem](https://en.wikipedia.org/wiki/St%C3%B8rmer%27s_theorem)
- Luca 与 Najman 用 Pell 方程解的紧表示扩展了 Lehmer 的相邻光滑数计算（Arch. Math. 97 (2011) 319–324）— [Najman, arXiv 1108.3710](https://ar5iv.arxiv.org/html/1108.3710)

### Inferences
- 【证明】mod $p$ 动力学：$F=f_{K-1}\circ\cdots\circ f_0$，$F(y)=2^{-S}(a^Ky+bcC_0)$；$p\nmid D$ 时唯一不动点 $y^*=bcC_0/D$，故 $R_p$ 由字决定（与问题 1 一致）。
- 【证明】相邻排斥：$p\nmid bc$ 时 $f_j(0)=bc\,2^{-u_j}\ne0$，所以 $j,j+1$ 不能同属 $R_p$（$C_{j,1}=1$）。循环上 $|R_p|\le\lfloor K/2\rfloor$。这与"每对相邻奇数元素至少一个含 $>97$ 素因子 $\Rightarrow |L|\ge\lceil K/2\rceil$"是同一种组合论证。另：$p\mid a,\ p\nmid c$ 时 $R_p=\varnothing$（$2^ux_{j+1}\equiv bc$）。
- 【证明】距离 2：$C_{j,2}=a+2^{u_j}$，故 $\gcd(x_j,x_{j+2})\mid bc(a+2^{u_j})$。一般地 $p\mid x_j$ 时下一次出现的距离 $k$ 是使 $p\mid C_{j,k}$ 的最小 $k$。
- 【证明+计算】构造（无一致上界 $K/p$）：$a=3,p=5$：$5\mid 3+2^{u}\iff u\equiv1\pmod4$。取 $K$ 偶，偶位置 $u_j\equiv1\pmod 4$，奇位置任意。从 $y_0=0$ 出发每两步回到 0，于是 $0$ 是 $F$ 的不动点；若 $5\nmid D$ 由唯一性 $y^*=0$，即 $5\mid C_j$ 对一切偶 $j$。【计算】229 个此类随机字（$5\nmid D$）全部满足，$|R_5|=K/2\gg K/5$。同法适用于存在 $u_0$ 使 $p\mid 3+2^{u_0}$ 的 $p$：计算得 $p=5,7,11,13,19,29,37,53,59,61,67,83$ 的最小 $u_0=1,2,3,10,4,19,8,43,21,36,6,31$；$p=17,41,43$ 无解（$-3\notin\langle2\rangle$）。对后者可用更长的回归模式 $p\mid C_{j,k}$（$k\ge3$）。
- 【证明】尺寸型界：由 $C_{j,k+1}=aC_{j,k}+2^{U_{j,k}}$ 与 $2^{U_{j,k}}\le2^{u_{j+k-1}}C_{j,k}$ 得
  $$C_{j,k}\le\prod_{i=0}^{k-2}\bigl(a+2^{u_{j+i}}\bigr).$$
  若 $p\nmid c$ 且 $p^e$ 在循环中出现 $\ge2$ 次，相邻出现之间的区间两两不交、绕圈覆盖，每段给出 $e\log p\le\log C_{j,k}$，求和得
  $$|R_{p^e}|\cdot e\log p\le\Lambda(w)=\sum_{j}\log(a+2^{u_j})\le S\log2+K\log(1+a/2).$$
  【计算】$C_{j,k}$ 上界与该不等式在 300 个随机字、377 个 $(p,e)$ 层上 0 违反，最大比值 0.725。大素数只能在长距离（$U$ 之和 $\gtrsim\log_2 p$）后重现。
- 【推断】这些界都是 $(\ast)$ 的推论，闭包无关（对轨道段同样成立），且对 $p\nmid D$ 由 $(\ast\ast)$ 对**每个字**自动成立——无法排除任何字。

### Gaps
- 未给出 $-a\notin\langle 2\rangle\bmod p$ 时 $|R_p|$ 能达到的最大密度的精确刻画（应为 $1/k_{\min}$，$k_{\min}$ 为 $\{f\text{ 的组合把 }0\text{ 送回 }0\}$ 的最短长度；未系统计算）。

## 问题 3–4：全局不等式尝试与五重过滤

### Takeaway
【证明/推断】所有候选——相邻/短距 gcd 界、$|R_{p^e}|$ 尺寸界、$k=K$ 绕圈、gcd/lcm 乘积——都归约为 (i) 段关系 $(\ast)$ 及其字恒等式 $(\ast\ast)$、(ii) $D\mid cC_0$、(iii) 乘积恒等式 $\prod(a+bc/x_j)=2^S$ 与尺寸。**未找到不可归约的非平凡全局不等式**；联合素因子条件不能单独排除循环，必须与 $x\ge X_0$ 结合，而结合后的信息仍然只经过 $D\mid C$ 进入。

### Cited Findings
- 用户所贴的">97 素因子"论证依赖 Størmer 定理与已发表光滑数计算；97-光滑相邻对可用 Størmer 方法全部求出 — [Wikipedia: Størmer's theorem](https://en.wikipedia.org/wiki/St%C3%B8rmer%27s_theorem); [Wolfram Demonstrations: Consecutive Smooth Numbers](https://demonstrations.wolfram.com/ConsecutiveSmoothNumbers/)

### Inferences
- 【证明】(a) gcd 结构：$c=1$ 时 $\gcd(x_j,x_{j+k})\mid C_{j,k}$，从而 $\le\prod_{i\le k-2}(a+2^{u_{j+i}})$；$k=1$ 给互素，$k=2$ 给 $\gcd\mid a+2^{u_j}$。对 $x\ge X_0\approx2^{71}$ 这是真实的"短距几乎互素"约束，但它是 $(\ast)$ 除以 $D$ 后的直接改写：若 $D\mid C_j$，则 $\gcd(C_j/D,C_{j+k}/D)\mid C_{j,k}$ 由 $(\ast\ast)$ 自动成立。故 = 闭包无关段性质 + $D\mid C$。
- 【证明】(b) $k=K$ 或 $k\ge K$：$C_{j,K+m}=a^mC_j+2^{S}C_{j,m}$（绕圈），条件化为 $x_j\mid C_j$（商 $D$），即 $D\mid C$。
- 【推断】(c) 全局乘积/lcm：$\sum_j\log x_j-\log\operatorname{lcm}(x_j)$（"共享质量"）$\le\sum_{p^e}(|R_{p^e}|-1)\log p$，每个 $p^e$ 层贡献 $\le\Lambda/e$，但参与共享的素数个数无先验上界，所以得不到优于平凡的全局界；成对求和 $\sum_{j,k}\log\gcd\le\sum_{j,k}\log C_{j,k}\approx K^2S\log2/2$，远大于 $\sum\log x_j$ 的任何已知下界，平凡。$\Pi_{j<l}\gcd(x_j,x_l)$ 同理。
- 【推断】与 $\sum\log x_j=\sum_p\log p\sum_jv_p(x_j)$ 结合：$p\nmid D$ 部分是字的恒等事实；$p\mid D$ 部分为 $v_p(C_j)\ge v_p(D)$；尺寸只通过 $\prod(a+bc/x_j)=2^S$ 进入，该恒等式只含 $1/x_j$，看不到素因子结构。因此任何"素因子分布 vs 尺寸"的不等式要排除字，必须对 $p\mid D$ 处的 $v_p(C_j)$ 说话——即 $D\mid C$ 本身。
- 【计算+证明】五重过滤（对每个候选）：
  - **缩放**：$p\nmid Q_1(w)$ 时整数循环 $3x+Q_1$ 与有理 $3x+1$ 循环 $v_p$ 完全相同；所有 gcd/$R_p$ 条件在 $p\nmid D$ 处对每个字成立 ⇒ 不排除任何字。失败（除非使用 $c=1$，即 $D\mid C$）。
  - **符号**：$3x-1$ 循环满足全部条件。【计算】$\{17,25,37,55,41,61,91\}$：$\gcd(25,55)=5=C_{1,2}=3+2^1$（$b=-1$ 时 $bcC$ 带符号，整除不变），$\{5,7\}$ 无共享。失败（条件不含 $b$ 的符号信息）。
  - **乘数**：$5x+1$ 的 $\{1,3\},\{13,33,83\},\{17,43,27\}$，$181x+1$ 的 $\{27,611\},\{35,99\}$ 全部满足 $\gcd(x_j,x_{j+k})\mid bcC_{j,k}$（【计算】）。条件对 $a$ 无特异性。失败。F3 族未单独计算，但作为整数循环必然满足（【证明】：条件是任意整数循环的必要条件）。
  - **Parseval**：候选不涉及加性/傅里叶结构，L1 引理不适用；不提供新障碍（【推断】）。
  - **闭包**：所有 gcd/尺寸型界由有限步 $(\ast)$ 推出，对轨道段同样成立；唯一需要闭包的是 $k\ge K$ 的绕圈，其整数性内容正是 $D\mid C$。失败。
- 【启发】与用户的直觉一致："如果最后还要依赖整数循环条件 $D\mid C$ 就不值得"——联合素因子条件恰好是这种情况：它要么是字的恒等事实，要么是 $D\mid C$ 的分量。唯一可能有价值的方向是把**特定** $p\mid D$ 的局部条件（$v_p(C_j)\ge v_p(D)$ 对一切 $j$，且 $R_p$ 在 $p\mid D$ 时退化为 $v_p(C_j)>v_p(D)$）与 $C_j$ 的大小结合，但这已是研究 $D\mid C$ 本身。

### Gaps
- 未证明"不存在任何不可归约的全局不等式"这一元命题；上述结论是对列出的候选类（gcd、$R_p$ 密度、lcm/乘积、绕圈）逐一归约，而非一般定理。
- Luca–Najman 对 100 以内素数光滑相邻对的具体最大值未在本轮搜索中核实（Wolfram 演示仅说明 97-光滑对可求出），因此">97 素因子"结论所需的"光滑对上界 $<X_0$"未独立核实。
