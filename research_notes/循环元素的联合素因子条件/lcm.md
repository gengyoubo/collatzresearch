# LCM 共享量 E = log(P/L)

**恒等式【证】**：$\mathcal E=\sum_p\sum_{e\ge1}(|R_{p^e}|-1)_+\log p$，因为 $v_p(P)=\sum_e|R_{p^e}|$，$v_p(L)=\#\{e:|R_{p^e}|\ge1\}$。

**改写成奇偶字的量【证】**：$x_j=C_j/D$，且 $D\mid C_j$ 对所有 $j$ 成立，所以 $L=\operatorname{lcm}(C_j)/D$，$P=\prod C_j/D^K$，
$$\mathcal E(x)=\mathcal E_C-(K-1)\log D,\qquad \mathcal E_C:=\log\frac{\prod C_j}{\operatorname{lcm}C_j}.$$
由 $2^{u_j}C_{j+1}=3C_j+D$，对 $p\nmid6$ 有 $\gcd(C_0,\dots,C_{K-1})=\gcd(D,C_0)=g$。若 $y_j=C_j/g$ 是 $3x+Q_1$ 的整数循环，则 $\mathcal E(y)=\mathcal E_C-(K-1)\log g$，所以
$$\mathcal E(x)\ge0\iff \mathcal E(y)\ge(K-1)\log Q_1 .$$
对真实的 $3x+1$ 循环有 $Q_1=1$，所以 $\mathcal E\ge0$ 只是 $D\mid C$ 的另一种写法。要推出矛盾需要证明 $\mathcal E_C<(K-1)\log D$，但 $\mathcal E_C$ 里包含 $(K-1)\log g$ 这一项，证明它小就等于证明 $g<D$，于是又回到 $D\nmid C$。

**实测【算】**（脚本 scripts/lcm_e.py，所有恒等式验证 200/200 通过）：
- $\mathcal E_C/((K-1)\log D)$ 在随机奇偶字上的平均值：K=10 为 0.066，K=40 为 0.034，K=160 为 0.013。也就是说，分子之间自发的共享只有 $D$ 所需的 1%–7%。
- $\mathcal E/\log P$：标度循环为 0.01–0.03；$2^{60}$ 附近的轨道段为 0.015–0.11，且随 K 增大而增大；真实 $3x+d$ 循环为 0–0.15。三类对象之间没有可区分的界线。
