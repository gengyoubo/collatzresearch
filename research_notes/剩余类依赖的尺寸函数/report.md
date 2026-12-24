# 剩余类依赖的尺寸函数：Φ(x) = H(x mod 2ᵏ, log x)

接续 `research_notes/排除周期的势函数/propA_generalization.md`（定理 B，Lean：`G3Potential.lean` 的 `G3.B_holds`）。
标记：【证】已证明；【算】有数值；【推断】论证草图，未完全写细。

## 0. 问题与结论

提议：把定理 B 的类 $F(x\bmod2^k)+G(\log x)$ 推广为
$$\Phi(x)=G_{x\bmod 2^k}(\log x)=\sum_{r}\mathbf 1_{x\equiv r}\,G_r(\log x),$$
让不同剩余类拥有不同的尺寸函数，希望绕开两点证书。

**结论.**
1. 两点证书确实不再直接成立（§1）。
2. 但定理 B 的结论**原样成立**（定理 C，§3）：只要每个 $G_r$ 一致连续，且 $\Delta\Phi\ge0$ 最终成立，就有 $\Delta\Phi\to0$，并且所有 $G_r$ 渐近地等于同一个缓变函数。替代两点证书的是**剩余类图上的闭合游走证书**：每个顶点上，任意奇偶字都能接成闭合游走（§2）。
3. 定量版本【推断 + 算】：若 $G_r$ 是 $\Lambda$-Lipschitz 的，则在尺度 $X$ 上，任何一条边类上的严格量都满足 $\varepsilon\lesssim\Lambda\,k\,2^k/X$；若所有点都严格，则 $\varepsilon\lesssim\Lambda\,2^k/X$。LP 数据（§4）与 $1/X$ 的衰减吻合。所以这一类能保留的严格量，与 $3x+1$ 中 "+1" 产生的 $\log(1+\tfrac1{3x})$ 同阶。这说明它最多只能重新表述经典的循环方程。

## 1. 两点证书为什么失效【证】

增量为零的局部点仍然只有 $P_0=\{x\equiv0\}$ 与 $P_{-1}=\{x\equiv-1\}\pmod{2^{k+1}}$，但现在它们约束的是**不同**的函数：
$$G_0(t-\mu)\ge G_0(t)-o(1),\qquad G_{-1}(t+\lambda)\ge G_{-1}(t)-o(1)\qquad(\lambda=\log\tfrac32,\ \mu=\log2).$$
每个函数只受一个平移约束，Dirichlet 逼近无从下手。例如 $G_0(t)=-t$、$G_{-1}(t)=t$ 分别满足各自的自环。定理 B 的证明用的是"同一个 $G$ 同时受 $+\lambda$ 与 $-\mu$ 约束"，这一步断了。

## 2. 替代品：闭合游走【证】

记剩余类图 $\Gamma_k$：顶点 $\mathbb Z/2^k$，边 $s\in\mathbb Z/2^{k+1}$，从 $s\bmod2^k$ 指向 $T(s)\bmod2^k$。边的标号是 $s$ 的奇偶：奇边平移 $c_s=+\lambda$，偶边平移 $c_s=-\mu$。

**引理 C1（边不等式）.** 令 $\eta(t)=2\omega(2^{k+3}e^{-t})$，其中 $\omega$ 是所有 $G_r$ 的公共连续模（有限个，取最大即可）。对每条边 $s:r\to r'$ 及 $t\ge t_1$，
$$G_r(t)\le G_{r'}(t+c_s)+\eta(t).$$
*证明.* 与引理 B1 逐字相同：取 $x\equiv s\pmod{2^{k+1}}$，$e^t-2^{k+1}<x\le e^t$，则 $x\bmod2^k=r$，$Tx\bmod2^k=r'$。假设给出 $G_{r'}(\log Tx)\ge G_r(\log x)$，误差估计也不变。唯一的区别是：B1 只对 $s\in\{0,-1\}$ 使用，这里对**全部** $2^{k+1}$ 条边使用。$\square$

**引理 C2（任意字都能在给定顶点闭合）.** 用命题 B5 的同构 $\Gamma_k\cong B(2,k)$ 把顶点看成长度 $k$ 的奇偶字 $v$。对任意二进制字 $z$，字 $w=vz$ 标出一条从 $v$ 出发、回到 $v$、长度为 $|w|$ 的闭合游走。
*证明.* $B(2,k)$ 中长度 $L$ 的游走 ↔ 长度 $k+L$ 的二进制串（相邻的 $(k+1)$-窗口是边），边的标号是窗口首位。取串 $w\,v$：起点窗口是 $w$ 的前 $k$ 位，即 $v$；终点窗口是末 $k$ 位，也是 $v$；边标号依次是 $w$ 的各位。$\square$

（附注：反过来，长度 $L$、标号为 $w$ 的闭合游走恰有一条，它就是 2-adic 循环 $w^\infty$ 在 $\Gamma_k$ 中的投影。）

于是顶点 $v$ 处闭合游走的平移集合是
$$\sigma_v+\{a\lambda-b\mu:\ a,b\ge0\},\qquad \sigma_v=a(v)\lambda-b(v)\mu,$$
它在 $\mathbb R$ 中稠密。这正是定理 B 里 "$+\lambda$ 与 $-\mu$ 作用在同一个函数上" 的替代：**任意一个顶点都同时看到两个方向的平移**，只是附带一个固定偏移 $\sigma_v$ 和一段固定长度 $k$ 的前缀。

*形式化友好的版本.* 不必用 de Bruijn 串，也可以显式拼接：$r\to-1$（$k$ 步，Terras 双射 `cor_2_3`），在 $-1$ 自环 $a$ 次，$-1\to0$（$k$ 步），在 $0$ 自环 $b$ 次，$0\to r$（$k$ 步）。总平移为 $C_r+a\lambda-b\mu$，先升后降，中间高度有下界。这和 `chain_steps` 的结构一致。

## 3. 定理 C【证】

**定理 C.** 设 $k\ge0$，每个 $G_r$（$r\in\mathbb Z/2^k$）在 $[t_0,\infty)$ 上一致连续，$\Phi(x)=G_{x\bmod2^k}(\log x)$。若 $\Delta\Phi(x)\ge0$ 对一切 $x\ge X_0$ 成立，则
1. 对每个 $r$ 和每个 $L>0$，$\displaystyle\lim_{t\to\infty}\sup_{|s-t|\le L}|G_r(s)-G_r(t)|=0$（每个 $G_r$ 都缓变）；
2. 对任意 $r,r'$，$G_r(t)-G_{r'}(t)\to0$；
3. $\Delta\Phi(x)\to0$。所以不存在无限集 $S$ 与 $\varepsilon>0$ 使 $\Delta\Phi\ge\varepsilon$ 在 $S$ 上成立。

定理 B 是 $G_r=F(r)+G$ 的特例。

*证明.*
(1) 固定 $r$，给定 $\varepsilon>0$，取 $\delta$ 使 $\omega(\delta)<\varepsilon/2$。对 $|s-t|\le L$，用引理 B2 取 $a,b\le A(L+|C_r|,\delta)$，使 $|C_r+a\lambda-b\mu-(s-t)|\le\delta$。沿 §2 的拼接游走，逐边应用 C1：长度为 $3k+a+b$，所有中间高度 $\ge t-O(A+k)$，每步误差 $\le\eta(t-O(A+k))$。得到
$$G_r(t)\le G_r(s)+\omega(\delta)+(3k+2A)\,\eta(t-O(A+k)),$$
$t$ 充分大时右端误差 $<\varepsilon$。交换 $s,t$ 得到反向不等式。这一步就是引理 B3 的证明，只是游走从 $\{0,-1\}$ 上的自环换成了经过 $r$ 的闭合游走。

(2) 对边 $s:r\to r'$，由 C1 与 (1)（取 $L=\mu$）得 $G_r(t)\le G_{r'}(t)+o(1)$。$\Gamma_k$ 强连通，每对 $r,r'$ 之间双向都有路径，所以 $|G_r-G_{r'}|\to0$。

(3) $\Delta\Phi(x)=G_{r'}(\log Tx)-G_r(\log x)$，且 $|\log Tx-\log x|\le\mu$。由 (1)、(2)，它 $\to0$。$\square$

**解读.** 在一致连续的前提下，$H(x\bmod2^k,\log x)$ 渐近等价于 $G(\log x)+o(1)$：剩余类依赖在无穷远处被"抹平"。原因是强连通图上，每个剩余类都能经由别的类绕回自己，从而同时感受到 $+\lambda$ 与 $-\mu$。

**Lean（`G3Potential.lean`，`G3.C_holds`、`G3.C_no_uniform`，待 CI）.** 形式化用了比上面更短的路线，不经过实数上的边不等式：
1. `word_realize`：Terras 给出 $y$，前 $k$ 步奇偶同 $r$，接着 $1^a0^b$，再接 $s$ 的奇偶，于是 $y\equiv r$，$T^n y\equiv s\pmod{2^k}$，奇数步 $A=c_r+a$（$n=k+a+b$）。
2. `shift_le`：沿整数轨道 $y+2^{n+k}m$ 逐步用 $\Delta\Phi\ge0$，**无逐步误差**地得到 $H_r(\log y_m)\le H_s(\log T^n y_m)$；而 $\log T^ny_m-\log y_m\to A\log3-n\log2$（`log_affine_tendsto`）。再用 $H_r,H_s$ 的一致连续性传到所有实数 $t$。
3. `edge_small`：对边类 $x\equiv e\pmod{2^{k+1}}$，从 $Te$ 走回 $e$。取 `approx_lam_mu` 给出的近零组合 $d$，选 $a,b$ 使闭合后的总移位恰为 $(k+1)d+\rho$（乘 $k+1$ 吸收固定前缀 $c\le k$）。所以只需要 `approx_lam_mu`，不需要任意目标的稠密性。
4. 有限个边类取最大，得 `Tendsto (drpot k H) atTop (𝓝 0)`。

结论 (1)(2)（每个 $G_r$ 缓变、$G_r-G_{r'}\to0$）没有形式化，只形式化了 (3)。

## 4. 定量版本与 LP 数据

### 4.1 论证草图【推断】

设所有 $G_r$ 都是 $\Lambda$-Lipschitz，$\Delta\Phi\ge0$ 在窗口 $[X,MX]$ 的整数上成立，且在一个边类 $e$ 上 $\Delta\Phi\ge\varepsilon$。C1 的定量形式是：每步误差 $\le\Lambda\rho$，其中 $\rho\asymp2^{k}/X$（剩余类分辨率加上 $\tfrac1{3x}$ 项）。

取两条经过 $e$ 的圈 $C_\pm$，平移分别为 $\sigma_\pm\gtrless0$，长度 $P_\pm=O(k)$（$e$ 之后接到 $0$ 或 $-1$ 绕若干次自环，再回来）。贪心地交替使用：当前高度 $>0$ 时走 $C_-$，否则走 $C_+$。这样高度保持有界，总长 $L\to\infty$，经过 $e$ 的次数 $\ge L/\max P_\pm$。沿整条游走求和：
$$\varepsilon\cdot\frac{L}{P}\ \le\ \Lambda\cdot O(1)+L\cdot\Lambda\rho\quad\Longrightarrow\quad\varepsilon\le P\Lambda\rho\asymp\Lambda\,k\,2^k/X .$$
若所有点都严格，则每步都贡献 $\varepsilon$，得 $\varepsilon\le\Lambda\rho\asymp\Lambda2^k/X$。

若只假设 $G_r$ 的连续模为 $\omega$，同一论证给出 $\varepsilon\le P\,\omega(c\,2^k/X)$。因此，Hölder-$\beta$ 的 $G_r$ 只能有 $(2^k/X)^\beta$ 量级的严格量。

### 4.2 LP 实验【算】

`research_notes/排除周期的势函数/scripts/thmC_lp.py`：变量是窗口 $[X,16X]$ 内的 $\Phi(x)$，约束为同类内 1-Lipschitz（相对 $\log x$）、$\Delta\Phi\ge0$，以及严格类上 $\Delta\Phi\ge\varepsilon$；目标是最大化 $\varepsilon$。严格边类取 $e\equiv-1\pmod{2^{k+1}}$，也就是旧的两点证书中的那一类。

| $k$ | $X$=125 | 250 | 500 | 1000 | 2000 | 4000 | $\varepsilon_{\rm edge}X/2^k$（$X$=4000） | $\varepsilon_{\rm all}X/2^k$ |
|---|---|---|---|---|---|---|---|---|
| 0 | 9.95e-5 | 6.67e-5 | 3.48e-5 | 1.64e-5 | 8.03e-6 | 3.77e-6 | 0.015 | 0.008–0.011 |
| 1 | 3.88e-4 | 1.80e-4 | 1.24e-4 | 5.37e-5 | 2.82e-5 | 1.34e-5 | 0.027 | 0.008–0.011 |
| 2 | 1.83e-3 | 8.76e-4 | 4.10e-4 | 2.17e-4 | 1.12e-4 | 4.54e-5 | 0.045 | 0.009–0.012 |
| 3 | 7.91e-3 | 2.40e-3 | 1.41e-3 | 8.45e-4 | 4.36e-4 | 1.87e-4 | 0.094 | 0.009–0.014 |

（表中数值为 $\varepsilon_{\rm edge}$。原始输出见 `scripts/thmC_lp.txt`。）

- $\varepsilon_{\rm all}\cdot X/2^k\approx0.010$，对 $k=0,1,2,3$ 和所有 $X$ 都稳定，符合 $\Lambda2^k/X$。
- $\varepsilon_{\rm edge}$ 随 $X$ 翻倍而大约减半，即 $\propto1/X$；归一化常数 $0.015,0.027,0.045,0.094$ 随 $k$ 增长（$k=3$ 时快于线性，窗口 $[X,16X]$ 对较长的闭合游走偏窄），与 $\varepsilon\lesssim C_k2^k/X$ 一致。
- 我最初按"严格边只经过一次"估计得到的 $\sqrt{2^k/X}$ 偏松了。数据否定了它，真实衰减是 $1/X$，原因是游走可以反复经过严格边类。

### 4.3 含义【推断】

严格量 $\asymp1/X$ 与 $\log Tx-\log x-\lambda=\log(1+\tfrac1{3x})$ 同阶。一个真循环 $x_0,\dots,x_{L-1}$ 满足 $a\lambda-b\mu+\sum\log(1+\tfrac1{3x_i})=0$。尺寸部分 Lipschitz 的势函数只能看见这一项，所以这类证书最多只是循环方程 $2^L=3^a\prod(1+\tfrac1{3x_i})$ 的改写（Steiner / Simons–de Weger 路线），不会带来新的障碍。

这也细化了 `propA_generalization.md` §4 的漏洞："严格量衰减型"的势（例如 $\Delta\Phi\asymp1/\log x$）在 Lipschitz、乃至任意 Hölder 的 $G_r$ 下都不可能。它只能存在于连续模比任何幂都差的 $G_r$ 中，例如 $\omega(\delta)\gtrsim1/\log(1/\delta)$。

## 5. 还剩哪些出路

1. **$k$ 随 $x$ 增长.** 由 §4.1，要让严格量保持 $\Theta(1)$，需要 $k2^k\gtrsim X$，即 $k\ge\log_2X-\log_2\log_2X-O(1)$。这几乎等于用了 $x$ 的全部二进制位，相当于不再有"有限局部信息"。
2. **非一致连续的 $G_r$.** 不加正则性时，$H(x\bmod2^k,\log x)$ 可以是 $\mathbb N$ 上的任意函数（例如 $-$停时，若猜想成立它严格单调）。所以正则性条件就是全部内容，分界线正好在一致连续：一致连续时定理 C 成立；只看连续模时，严格量 $\le P\omega(2^k/X)$。
3. **多个尺寸变量 $H(x\bmod2^k,h_1(x),\dots,h_m(x))$.** 只要每个 $h_i(Tx)-h_i(x)$ 在剩余类上渐近地只依赖奇偶（像 $\log x$ 一样），§2 的游走论证同样适用【推断】。真正不同的特征必须在同一剩余类内部、对不同的 $x$ 给出不同的增量，比如 $v_3$、数字和、$x\bmod3^j$。这些是 `seven-methods` 系列里已经讨论过的方向。
