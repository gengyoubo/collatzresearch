# 集合方程 $2A = A_0 \sqcup (aA_1 + bc)$ 的结构定理

记号：$A\subset\mathbb Z$ 有限，$A_0$ = 偶元，$A_1$ = 奇元，$K=|A_1|$，$N=|A|$；$a\ge3$ 奇，$d:=bc$（奇，带符号）。
$T(n)=n/2$（$n$ 偶），$T(n)=(an+d)/2$（$n$ 奇）。$\rho:=-d/a\in\mathbb Z_2$，$r:=\mathrm{ord}_a(2)$。
$\mathbb Z_a:=\varprojlim \mathbb Z/a^n=\prod_{p\mid a}\mathbb Z_p$。

实验脚本（全部 `python -I` 运行）：`C:/Users/gengy/AppData/Local/Temp/claude/s/186297322193/scratchpad/se1/`
（`cyc.py` 循环枚举；`attr.py` 计算 $a$-进吸引子 $R_n$；`test1.py`–`test5.py` 验证）。
测试数据：$3x+d$（$|d|\le 499$，起点 $|n|\le 400$ 迭代找到的全部循环）、$5x\pm\cdot,7x\pm\cdot,181x\pm\cdot$ 小 $d$ 迭代、以及 $a\in\{3,\dots,31,33,35,45,63,105,1093\}$ 由奇偶向量（$K\le5$，$S\le 22/33$）构造的全部原始循环，共约 3.2 万个循环。

---

## 问题 0：集合方程与 $T$-循环的等价；分解与约化

### Takeaway
集合方程恰好等价于"$T$ 把 $A$ 双射到自身"，所以解 = 有限个 $T$-循环的不交并；每个非零循环符号恒定、$\gcd$ 整除 $d$，可约化到原始正循环。这部分是平凡的基础，但给出后面所有定理的统一语言："$A$ 上的均匀测度是 $T$-不变的"。

### Cited Findings
- 对 $3n+k$ 型映射，"$k$ 倍放大循环仍为循环""若 $3\nmid k$ 且 $k\nmid n$ 则轨道中无 $k$ 的倍数" 已见于文献 — [On Cycles of Generalized Collatz Sequences, arXiv:2008.11103](https://arxiv.org/pdf/2008.11103)
- 计算验证：约 3.2 万个循环全部满足 $\mathrm{sort}(2A)=\mathrm{sort}(A_0\cup(aA_1+d))$、$\gcd(A)\mid d$，未发现跨符号循环 — 本地脚本 `test1.py`、`test5.py`

### Inferences（定理与证明）

**定理 0（等价）.** 对有限 $A$，以下等价：
(i) $2A=A_0\sqcup(aA_1+d)$（作为集合的不交并）；
(ii) $T|_A:A\to A$ 是双射；
(iii) $A\subseteq T(A)$（每个元素在 $A$ 中有 $T$-原像）；
(iv) 对一切函数 $f:\mathbb Z\to\mathbb C$：$\sum_{x\in A}f(2x)=\sum_{x\in A_0}f(x)+\sum_{x\in A_1}f(ax+d)$。

*证明.* $2T(x)$ 对偶 $x$ 为 $x$，对奇 $x$ 为 $ax+d$，所以 $2\cdot T(A)$（多重集）$=A_0\uplus(aA_1+d)$。(i) 说该多重集等于集合 $2A$，即 $T(A)=A$ 作为多重集，于是 $T|_A$ 是 $A\to A$ 的满射，有限集上即双射；反之亦然。(iii)：$A\subseteq T(A)$ 且 $|T(A)|\le|A|$ 推出 $T(A)=A$ 且单射。(iv) 取 $f$ 为指示函数即回到多重集相等。∎

所以 **一切"生成函数/矩/单位根求值"恒等式都只是 (iv) 的特例**：$P_A(z^2)=P_{A_0}(z)+z^dP_{A_1}(z^a)$ 是 $f=z^{(\cdot)}$；幂和是 $f=x^k$；乘积恒等式是 $f=\log|x|$。全族等价于方程本身，单个特例严格更弱。真正的工作是挑出能产生**非平凡结构**的 $f$。

**引理 0.1（符号恒定）.** 每个循环 $C\ne\{0\}$ 要么全正要么全负。
*证明.* $x>0$ 映到 $\le0$ 需 $x$ 奇且 $ax+d\le0$，故需 $d<0$；$x<0$ 映到 $\ge0$ 需 $ax+d\ge0$，故需 $d>0$。一个循环若跨号必须两个方向都跨，矛盾。若 $T(x)=0$ 且 $x\ne0$，则 $0$ 是不动点，$x$ 不在循环中。∎
于是 $A=\{0\}^{?}\sqcup A^+\sqcup A^-$，且 $-A^-$ 解 $(a,-d)$ 的方程。**以下不妨设 $A$ 为正。**

**引理 0.2（gcd 与放缩）.** 对循环 $C$，$g=\gcd(C)$ 为奇且 $g\mid d$；$C/g$ 是 $T_{a,d/g}$ 的循环；反之 $\lambda C$（$\lambda$ 奇）是 $T_{a,\lambda d}$ 的循环。若素数 $p\mid d$、$p\nmid a$，则 $v_p$ 在循环上要么恒为同一值 $<v_p(d)$，要么处处 $\ge v_p(d)$。
*证明.* 全偶的有限集上 $T$ 为减半，无正循环，故 $g$ 奇。奇 $z\in C$：$az+d=2T(z)$，$g\mid z,g\mid T(z)\Rightarrow g\mid d$。$v_p$：$p$ 奇不受除 2 影响；若 $v_p(x)<v_p(d)$ 则 $v_p(ax+d)=v_p(x)$。∎
因此任何结构定理必须对 $x\mapsto\lambda x,d\mapsto\lambda d$ 协变——下面的 $a$-进定理正是以 $x/d$ 的形式陈述的。

**引理 0.3（奇骨架）.** 偶元 $x\in A$ 有 $x/2\in A$（因 $T(x)=x/2$）。故
$$A=\bigsqcup_{w\in A_1}\{w,2w,\dots,2^{e(w)-1}w\},\qquad e(w)=v_2(a\,\sigma^{-1}(w)+d)\ge1,$$
其中 $\sigma$ 是 $A_1$ 上的置换（下一个奇元）。$A$ 由 $(A_1,\sigma)$ 完全确定，$N=\sum_w e(w)$。对正、$d>0$：$\min A$ 为奇，$\max A=(a\max A_1+d)/2$（$\max$ 的原像不能是 $2\max$，只能是奇数，且必是最大奇元）。

### Gaps
- 无。此节全部为平凡层面，列出仅为固定语言。

---

## 问题 1：$a$-进结构——最佳候选定理（"普适 $a$-进吸引子"）

### Takeaway
所有 $T_{a,d}$ 的循环元 $x$ 都满足 $x/d\in L_a$，其中 $L_a\subset\mathbb Z_a^\times$ 是**只依赖 $a$、与 $d$ 无关**的紧开集（IFS $y\mapsto2^{-j}(1+ay)$ 的吸引子），且这一约束是**锐的**（$L_a$ 恰好是全体规范化循环元的 $a$-进闭包）。$L_a$ 的密度有显式公式；它在模 $a$ 层面就是"$x\in d\langle2\rangle\pmod a$"，但对"非正则"的 $a$（Wieferich 素数 1093、3511，以及 $21,39,55,57,105,\dots$）在模 $a^2$（或更高）处还有额外的切割。这是本次研究中最有结构内容、我认为文献中未见完整陈述的结果。

### Cited Findings
- 经典事实"$3x+1$ 循环中无 3 的倍数"及其 $3n+k$ 推广已有记载 — [arXiv:2008.11103](https://arxiv.org/pdf/2008.11103)；我未找到把它推广为"$x\in d\langle 2\rangle \bmod a$"或 $a$-进吸引子形式的文献（检索 "qx+1 cycles residue order of 2"、"Wieferich 1093 Collatz" 均无直接结果；Steiner 1981 的 $qx+1$ 论文只讨论 $q=5,181$ 的具体循环 — [Steiner, Fib. Quart. 19-3](https://www.mathstat.dal.ca/FQ/Scanned/19-3/steiner.pdf)）。
- 1093、3511 是目前仅知的 Wieferich 素数 — [Wikipedia: Wieferich prime](https://en.wikipedia.org/wiki/Wieferich_prime)
- 计算（`attr.py`）：模 $a^n$ 下 $L_a$ 在单位群中的密度 $\delta_n$：
  $a=3,5,9,11,13,181$：1；$a=7,15,17,23,33,35,45$：1/2；$a=31$：1/6；$a=43$：1/3；$a=127$：1/18；
  非正则：$a=21$：$1/2\to1/3$；$a=105$：$1/4\to1/6$；$a=55$：$1/2\to2/5$；$a=203$：$1/2\to3/14$；$a=253$：$1/2\to5/11$；$a=1093$：$1/3\to 0.11101=\tfrac{364}{1092}\cdot\tfrac{364}{1093}$。
- 小于 260 的非正则奇数 $a$：21, 39, 55, 57, 105, 111, 147, 155, 165, 171, 183, 195, 201, 203, 205, 219, 231, 237, 253（`test4.py`）；正则 $a$ 在第二层从不下降。
- 验证（`test1.py`,`test2.py`）：32366 个循环的全部元素满足 $x\equiv d\rho\pmod{a^n}$, $\rho\in R_n$（$n=3$ 或 2），0 例外；$a=1093$ 的 52719 个循环元（$K\le3$）全部落在密度 0.111 的 $R_2$ 中。锐性抽样：$a=7$ 时模 49 的 21 个类全部被实际循环元命中。

### Inferences（定理与证明）

**定义.** $R_0=\{0\}\subset\mathbb Z/1$，$R_n=\{2^{-j}(1+a\rho)\bmod a^n:\ j\ge1,\ \rho\in R_{n-1}\}$；等价地
$R_n=\{\sum_{k=1}^{n}a^{k-1}2^{-J_k}\bmod a^n:\ 1\le J_1<\dots<J_n\}$。$L_a:=\varprojlim R_n\subset\mathbb Z_a^\times$。
$\bar H:=\overline{2^{\mathbb Z}}\subset\mathbb Z_a^\times$，$U_1:=1+a\mathbb Z_a$，$u:=2^r$，
$$w_a:=\prod_{p\mid a}p^{\,v_p(2^r-1)-v_p(a)}\quad(\text{称 }a\text{ 正则若 }w_a=1).$$

**定理 A（普适 $a$-进吸引子）.** 设 $C$ 是 $T_{a,d}$ 的非零循环。
1. （约束）对每个 $x\in C$ 与每个 $n\ge1$，存在 $\rho\in R_n$ 使 $x\equiv d\rho\pmod{a^n}$。若 $\gcd(a,d)=1$，即 $x/d\in L_a$。特别地 $x\bmod a\in d\langle2\rangle$，$\gcd(a,d)=1$ 时 $\gcd(x,a)=1$。
2. （自相似）$L_a=\bar H\cdot(1+aL_a)$；$L_a$ 是 $\Gamma:=1+a w_a\mathbb Z_a$ 的有限个陪集之并，$L_a\subseteq \bar H U_1$（$=\langle 2\rangle \bmod a$ 的原像）。
3. （密度公式）$\displaystyle \delta(a):=\frac{\mu(L_a)}{\mu(\mathbb Z_a^\times)}=\frac{\mathrm{ord}_a(2)}{\varphi(a)}\cdot\frac{|L_a\bmod w_a|}{w_a}$。若 $w_a\mid a$，则 $|L_a\bmod w_a|=\mathrm{ord}_{w_a}(2)$。特别地 $a$ 正则 $\iff$ 约束完全由模 $a$ 决定；$a=p$ 为 Wieferich 素数（$w=p$）时 $\delta(p)=\mathrm{ord}_p(2)^2/((p-1)p)$。
4. （锐性）对每个 $n$ 与每个 $\rho\in R_n$，存在 $d$（$\gcd(d,a)=1$）与 $T_{a,d}$ 的循环元 $x$ 使 $x/d\equiv\rho\pmod{a^n}$。故 $L_a=\overline{\{x/d:\ x\text{ 是某个 }T_{a,d}\text{ 的循环元}\}}$。

*证明 1.* $x$ 在循环中，向后走必经过任意多个奇步。取向后恰含 $n$ 个奇步的段：$x=T^m(z)$，奇步时刻 $0\le t_0<\dots<t_{n-1}\le m-1$，标准公式给
$2^m x=a^n z+d\sum_{i=0}^{n-1}a^{n-1-i}2^{t_i}$。模 $a^n$ 并令 $J_k=m-t_{n-k}$：$x\equiv d\sum_{k=1}^n a^{k-1}2^{-J_k}\pmod{a^n}$，$1\le J_1<\dots<J_n$。∎

*证明 2.* $R_n$ 的递推即 $L_a=\overline{\bigcup_j2^{-j}(1+aL_a)}$；$\{2^{-j}:j\ge1\}$ 在紧群中的闭包为 $\bar H$，故 $L_a=\bar H(1+aL_a)$。$\bar H=\bigsqcup_{0\le j<r}2^j\Gamma'$，$\Gamma'=\overline{u^{\mathbb Z}}$；由于 $\mathbb Z$ 在 $\prod_{p\mid a}\mathbb Z_p$ 中稠密，且 $p$ 奇时 $u_p$ 拓扑生成 $1+p^{v_p(u-1)}\mathbb Z_p$，得 $\Gamma'=\prod_p(1+p^{v_p(u-1)}\mathbb Z_p)=1+aw_a\mathbb Z_a=\Gamma$。$L_a$ 是 $\bar H$-稳定的，故为 $\Gamma$-陪集之并；$1+aL_a\subset U_1$ 推出 $L_a\subseteq\bar HU_1$。∎

*证明 3.* $\bar H\cap U_1=\Gamma$（$2^j\in U_1\iff r\mid j$），故 $\bar HU_1/\bar H\cong U_1/\Gamma\cong\mathbb Z/w_a$（循环）。$L_a$ 是 $\bar H$-陪集之并，所选陪集为 $X=\{[1+a\ell]:\ell\in L_a\}\subset U_1/\Gamma$；而 $[1+a\ell]=[1+a\ell']\iff 1+a\ell\equiv1+a\ell'\pmod{aw_a}\iff\ell\equiv\ell'\pmod{w_a}$。所以 $|X|=|L_a\bmod w_a|$，$\mu(L_a)=|X|\mu(\bar H)$，$\mu(\bar H U_1)/\mu(\mathbb Z_a^\times)=r/\varphi(a)$，得公式。若 $w_a\mid a$：$L_a\bmod w_a=(L_a\bmod a)\bmod w_a=\langle2\rangle\bmod w_a$（$L_a\bmod a=R_1=\langle 2\rangle$）。∎
（数值核对：$21:\ \tfrac12\cdot\tfrac23$；$203:\ \tfrac12\cdot\tfrac37$；$253:\ \tfrac12\cdot\tfrac{10}{11}$；$155:\ \tfrac16\cdot\tfrac45$；$1093:\ \tfrac13\cdot\tfrac{364}{1093}$，均与 `attr.py` 一致；$57$（$w=9\nmid57$）给 $\tfrac12\cdot\tfrac69$，也一致。）

*证明 4.* 给定 $\rho=\sum_{k\le n}a^{k-1}2^{-J_k}$，取 $S>J_n$，$K=n$，奇步时刻 $t_i=S-J_{n-i}$，令 $d=2^S-a^n$（奇，与 $a$ 互素；若为负取 $b=-1$），$x_0=W:=\sum a^{n-1-i}2^{t_i}$。此时 $x_0=dW/(2^S-a^n)$ 是该周期奇偶向量的唯一 2-进点，且其所有旋转 $dW_j/(2^S-a^n)=W_j$ 都是整数，故 $x_0$ 是 $T_{a,d}$ 的整数循环元；由 $x_0(2^S-a^n)=dW$ 得 $x_0/d\equiv W2^{-S}=\rho\pmod{a^n}$。∎

**推论 A'（正则性判据，具体例子）.** $7x+d$ 循环元只落在 $d\{1,2,4\}\bmod 7$（一半单位）；$31x+d$：$d\{1,2,4,8,16\}\bmod31$（1/6）；$15x+d$：$d\{1,2,4,8\}\bmod15$ —— 注意模 3 和模 5 各自都无约束，**约束完全来自 CRT 耦合**；$21x+d$：模 21 占 1/2，模 441 进一步只占 1/3；$1093x+d$：模 $1093$ 占 1/3，模 $1093^2$ 只占约 1/9。对 $a=3,5,181$（2 为原根且非 Wieferich）完全没有超出"$\gcd(x,a)\mid d$"的 $a$-进约束。

**定理 B（模 $a$ 阶梯律，定理 A 在 $n=1$ 的计数加细）.** 设 $\gcd(a,d)=1$，$C_k=\{x\equiv d2^{-k}\pmod a\}$（$k=1..r$），$n_k=|A\cap C_k|$。则
$$n_1\ge n_2\ge\dots\ge n_r,\qquad n_{k+1}=|A_0\cap C_k|\ (k<r),\qquad n_1=|A_0\cap C_r|+K,$$
从而 $|A_1\cap C_k|=n_k-n_{k+1}$（$k<r$），$|A_1\cap C_r|=n_r-n_1+K$。例：$3x+1$ 循环中 $\#\{x\equiv2\bmod3\}\ge\#\{x\equiv1\bmod 3\}$。
*证明.* 由定理 A，$A\subset\bigcup C_k$。$T$ 把 $A_0\cap C_k$ 送入 $C_{k+1}$，把 $A_1$ 送入 $C_1$，且是双射。∎
这正是方向 1 中"在阶整除 $a$ 的单位根处求值"的显式解：$\zeta^a=1$ 时 $P_A(\zeta^2)-P_{A_0}(\zeta)=K\zeta^d$。阶与 $a$ 互素的单位根求值不给出任何封闭约束（$T$ 在模 $m\nmid a^\infty$ 下不良定义）。验证：7330 个循环，0 例外（`test4.py`）。

**新颖性评估.** 第 1 条模 $a$ 部分（$x\in d\langle2\rangle$）证明只需三行，很可能是民间知识，但我未找到明确出处；$a$-进吸引子的自相似刻画、锐性（第 4 条）、密度公式及"非正则 $a$ / Wieferich 素数在模 $a^2$ 处产生额外约束"这一现象，就我检索所及未见文献。必须诚实说明：它仍然是循环方程 $x(2^S-a^K)=d\,W$ 模 $a^n$ 的推论，不是独立于循环方程的新信息；它的价值在于把"所有循环（对所有 $d$）共同的 $a$-进限制"精确地、锐利地、显式地描述出来。

### Gaps
- $w_a\nmid a$ 时 $|L_a\bmod w_a|$ 的一般闭式未证（例 $a=57$ 数值上等于 $\mathrm{ord}_{w}(2)$，猜测一般成立但未验证足够多例子）。
- 锐性要求 $d$ 可变；**对固定 $d$**，哪些 $L_a$ 的类被实际命中是另一个（困难得多的）问题，与循环存在性本身相关。
- 未能在网上找到 Steiner/Matthews 关于广义映射模 $q$ 剩余的完整文本来彻底排除先例（PDF 未能解析）。

---

## 问题 2：实（阿基米德）结构——穿越平衡律

### Takeaway
对每个实数阈值 $s$，"向上穿越 $s$ 的元素数 = 向下穿越的元素数"，且这一族恒等式**等价于**整个集合方程。对正循环、$d>0$ 它化为显式窗口恒等式，并推出两个干净的"无大空隙"结论：每个二进窗口 $(s,2s]$ 中有偶元；按大小相邻的两个奇元满足 $z'\le T(z)$。乘积恒等式是它对 $ds/s$ 的积分。

### Cited Findings
- 文献中常见的是循环的"上步比例 $<\log_3 2$"计数界（即乘积恒等式），未见逐阈值的穿越表述 — [arXiv:2611.20344](https://arxiv.org/pdf/2611.20344)（检索 "level crossing / up-crossings Collatz cycle" 无直接结果）。
- 验证：二进窗口性质在 5969 个正、$d>0$ 循环中 0 例外；相邻奇元 $z'\le T(z)$ 0 例外（注意：最初猜的严格不等式 $z'<T(z)$ **是错的**，反例 $3x+5$ 的循环 $\{19,31,38,49,76\}$ 中 $T(19)=31$ 本身是奇数，1861 个循环违反严格版）— `test3.py`、`test5.py`

### Inferences

**定理 C（穿越平衡）.** 对任意 $s\in\mathbb R$：$\#\{x\in A:x\le s<Tx\}=\#\{x\in A:Tx\le s<x\}$。反之，若对一切 $s$ 成立（且 $T(A)\subset$ 某有限集），则 $T(A)=A$ 作为多重集。
*证明.* $\#\{x\le s\}-\#\{Tx\le s\}=U(s)-D(s)$；左边对一切 $s$ 为 0 当且仅当 $A$ 与 $T(A)$ 的计数函数相同。∎

**推论 C1（正循环，$d>0$ 的窗口形式）.** 此时奇元总上升、偶元总下降，故
$$\#\big(A_0\cap(s,2s]\big)=\#\Big(A_1\cap\big(\tfrac{2s-d}{a},\,s\big]\Big)\qquad\forall s.$$
($d<0$ 时右边多出一项：满足 $z>|d|/(a-2)$ 不成立的小奇元会下降，需加到左边。)

**推论 C2（无大空隙）.** 设 $C$ 是正循环、$d>0$，$m=\min C$，$M=\max C$。
(a) 对每个 $s\in[m,M)$，$C_0\cap(s,2s]\ne\varnothing$；特别地按大小相邻的元素 $x<x'$ 有 $x'\le2x$，且 $C$ 至少有 $\lceil\log_2(M/m)\rceil$ 个偶元。
(b) 按大小相邻的奇元 $z<z'$ 满足 $z'\le T(z)=(az+d)/2$；从而 $K\ge\log(\max C_1/m)/\log(a/2+d/(2m))$。
*证明.* 单个循环的元素在 $s$ 两侧都有时必穿越 $s$，故 $U(s)=D(s)\ge1$。(a) 由 C1 左边。(b) 取 $s=z'-\tfrac12\in[m,M)$，存在奇 $y\le s$ 且 $T(y)>s$，即 $y\le z$、$T(y)\ge z'$；$T$ 在奇数上递增，故 $z'\le T(y)\le T(z)$。∎

**注（与乘积恒等式的关系）.** $\int_0^\infty U(s)\,\frac{ds}{s}=\sum_{Tx>x}\log\frac{Tx}{x}$，对 $D$ 类似；两者相等即 $\prod_{A_1}(a+d/z)=2^{N}$。所以逐点的穿越平衡严格强于乘积恒等式。

**新颖性评估.** 定理 C 对任何有限置换都成立，本身平凡；C2(b) "相邻奇元比值 $\le a/2+O(d/z)$" 是一个具体但浅显的结构结论，可能未被明确写出。中等偏低。

### Gaps
- 想由 C1 + 乘积恒等式推出更强的跨度界（如 $M/m\ge a^{c}$）未成功；数值上 $d>0$ 正循环的最小跨度只由 $K=1$ 循环 $\{z,\dots,2^{S-1}z\}$ 给出，约 $2^{\lceil\log_2 a\rceil-1}$。

---

## 问题 3：2-进结构——2-进剖面恒等式

### Takeaway
$A$ 的 2-进赋值分布完全由奇元到 2-进点 $\rho=-d/a$ 的距离决定：$\#\{x\in A:v_2(x)=i\}=\#\{z\in A_1:v_2(z-\rho)\ge i+1\}$，并且 $\sum_{z\in A_1}v_2(z-\rho)=|A|$。结合乘积恒等式：正、$d>0$ 时奇元到 $\rho$ 的平均 2-进接近度 $N/K>\log_2a$，而随机奇数的期望值是 2——这给出"$a\ge5$ 时循环需要反常的 2-进聚集"的精确表述。

### Cited Findings
- 验证：12070 个循环上剖面恒等式与 $\sum v_2(az+d)=N$ 均 0 例外 — `test5.py`

### Inferences
**定理 D.** 对 $i\ge0$：$\#\{x\in A:v_2(x)=i\}=\#\{z\in A_1: z\equiv\rho\pmod{2^{i+1}}\}$。
*证明.* 在定理 0(iv) 中取 $f(y)=\mathbf 1[v_2(y)\ge i+1]$，得 $\#\{v_2(x)\ge i\}=\#\{v_2(x)\ge i+1\}+\#\{z:v_2(az+d)\ge i+1\}$，而 $v_2(az+d)=v_2(z-\rho)$。∎ 对 $i$ 求和得 $\sum_{A_1}v_2(z-\rho)=N$。

**新颖性评估.** 低：等价于"$N=S$（总步数）"和 $e(w)=v_2(a\sigma^{-1}w+d)$ 的重新组织。价值是与定理 A 对偶的语言（2-进点 $\rho$ vs $a$-进吸引子 $L_a$）。

### Gaps
- 2-进侧没有像定理 A 那样的"禁止区域"：任何周期奇偶向量都给出有理 2-进循环，故不存在 2-进的局部障碍（这是已知的共轭/移位结构的推论）。

---

## 问题 4：矩、生成函数与加法结构

### Takeaway
矩恒等式形成一个由 $A_1$ 的矩决定 $A_0$ 的矩的三角系统，平凡但给出"重心律"；Mellin 形式把矩恒等式（$s=k$）与乘积恒等式（$s\to0$ 的导数）统一。加法性质（等差、Sidon、无和）都**不是**被迫的。

### Cited Findings
- 实验：8842 个循环中，无长度 $\ge3$ 的等差数列；Sidon 集 7453 个、无和集 7784 个（均非全部）— `test3.py`

### Inferences
- $k$ 次矩：$(2^k-1)M_k(A_0)=(a^k-2^k)M_k(A_1)+\sum_{j<k}\binom kj a^j d^{k-j}M_j(A_1)$。$k=1$：$\Sigma A_0=(a-2)\Sigma A_1+dK$（$3x+1$：偶元和 = 奇元和 + 奇元个数）。于是偶元均值/奇元均值 $=\frac{(a-2)K}{N-K}+O(d/\bar z)\approx\frac{a-2}{\log_2a-1}$（$a=3$ 时约 1.71）。
- Mellin：$(2^s-1)\sum_{A_0}x^s=\sum_{A_1}[(ax+d)^s-(2x)^s]$；在 $s=0$ 求导得 $N\log2=K\log a+\sum\log(1+d/(az))$（乘积恒等式）。
- 新颖性：低。这些全是定理 0(iv) 的特例。

### Gaps
- "正循环（$K\ge2$）不可能是长度 $\ge3$ 的等差数列"只有数值证据，未证；证据偏弱（大多数循环很长，天然不是等差数列）。
- Sidon / 无和：数值显示"多数是"，但有反例，不构成定理。

---

## 总结与排序（按非平凡性/新颖性）

1. **定理 A（普适 $a$-进吸引子 + 密度公式 + 锐性 + 非正则/Wieferich 现象）** —— 最佳候选。陈述协变（以 $x/d$ 表述）、对所有 $d$ 一致、锐利、有显式密度 $\delta(a)=\frac{\mathrm{ord}_a2}{\varphi(a)}\cdot\frac{|L_a\bmod w_a|}{w_a}$，并揭示一个出乎意料的现象：对 $a=21,105,1093,\dots$ 约束在模 $a^2$ 处继续收紧，而对 $a=15$ 约束只在 CRT 耦合中出现。
2. **定理 B（模 $a$ 阶梯律）** —— A 的计数加细，单调不等式 $n_1\ge\dots\ge n_r$，简单而新鲜。
3. **推论 C2（无大空隙：二进窗口有偶元、相邻奇元 $z'\le T(z)$）** —— 浅显但具体。
4. 定理 D、矩/Mellin、等价与约化 —— 重新组织，低新颖性。

**诚实结论（回应"是否仍依赖整数循环条件"）：** 所有结论都等价于或推论于循环方程 $x(2^S-a^K)=d\,W$——这是不可避免的，因为定理 0 表明集合方程**就是**循环条件。真正"新"的只能是对这一条件的**结构化描述**；在这一意义下，定理 A 给出了一个完整、锐利的局部（$a$-进）描述：在 $a$ 处的局部约束恰好是 $x/d\in L_a$，不多不少；在 $p\nmid 2a d$ 处无局部约束；在 $2$ 和 $\infty$ 处的信息分别是定理 D 和定理 C。它不涉及循环的存在/排除。
