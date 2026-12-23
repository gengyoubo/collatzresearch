# $E_2(w)$ 上界与 GCD 判据：$G\le E_2$ 是什么，什么结构条件能保证 $E_2<D$

（写作中，逐节更新。）

证据标签：**【证】**纸笔证明（本笔记给出，初等）；**【算】**精确整数/有理数计算（注明范围）；**【启】**启发式；**【猜】**猜想。本题是纯推导加精确计算，没有外部文献；"出处"一律指本项目笔记或本轮脚本。脚本在 `C:\Users\gengy\AppData\Local\Temp\claude\s\478572106675\scratchpad\e2_theory\`（临时目录，可能被清理）。

## 读法确认

记号沿用 [D2 理论笔记](../二阶差%20D2%20的高度判据/d2_theory.md)。$D=2^S-3^R$，$c_t=Dx_t\in\mathbb Z$，$2c_{t+1}=3^{w_t}c_t+w_tD$，$G=\gcd(c_0,D)$，$q=D/G$。窗口 $(p,q')$ 任取（$1\le p<S$，$q'\ge0$），$N_t=N_t(p)$，$r_t=3^{q'-N_t}$，$D_p=2^p-3^{q'}$，$\varepsilon_p=D_p/2^p$，$\rho=3^{q'}/2^p=1-\varepsilon_p$。

$$\widetilde D_2(t)=x_t-2r_tx_{t+p}+r_tr_{t+p}x_{t+2p},\qquad Z_2(t,p)=D\,\widetilde D_2(t)=c_t-2r_tc_{t+p}+r_tr_{t+p}c_{t+2p}\in\mathbb Z[1/3].$$

协调者的读法正确。
