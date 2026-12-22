# 约分后的椭圆内积

沿用 [两个方向的 gcd](G2-mirror-gcd.md) 记号。设 H=P²+PQ+Q²，t=gcd(H,u−w,v−w)，N=H/t，A=(u−w)/t，B=(v−w)/t。记 e=A²−AB+B²=E/t²。用户提出的条件是 e=kN，其中 k 为整数。

## 两个投影

在平面上用内积 ⟨(x,y),(z,w)⟩=xz+yw−(xw+yz)/2。取 U=(A,B)，V=(Q,−P)。则

$$
\langle U,U\rangle=e,\qquad \langle V,V\rangle=H,\qquad
t\langle U,U\rangle=k\langle V,V\rangle.
$$

定义 F=PA+QB，J=(P+Q)A−PB。有 det(V,U)=F，2⟨U,V⟩=2J−F，因此

$$
(2J-F)^2+3F^2=4He,\qquad J^2-JF+F^2=He.
$$

记 q=N/gcd(N,F)，这是差分的约分分母，不一定等于整圈分母 D/G。N | qF 和 PJ=(P+Q)F−HB 以及 gcd(N,P)=1 给出 N | qJ。设 x=qJ/N，y=qF/N。由三块递推，归一化切口 X,Y,Z 满足 x=q(Y−X)，y=q(Z−X)。故

$$
x^2-xy+y^2=q^2te/N=q^2tk.
$$

## 互异性给出的限制

若 J、F 非零且不相等，整数 0,x,y 互异。排序后两个相邻间距 p,r 都是正整数。上式左边是 p²+pr+r²。若 p=r=1，取值 3，三点构成等差数列。否则至少是 7。所以 q=1 时，tk<7 只能是 tk=3，且 J=2F、F=2J、J+F=0 中至少一式成立。切口是否互异须单独核实，任意缩放并不保持互异性。

不假设 e=kN 时亦有 q²te≥3N，非等差时 q²te≥7N。由 D/G≥q 得

$$
G^2\le D^2 E/(3H),
$$

非等差时分母常数换成 7。若 A、B 有公因子 g=gcd(A,B)>1，则 gcd(g,N)=1，g 同时整除 x,y，以上两式的分母常数还可以乘 g²。这条加强只适用于非碰撞情形。

## 例子及局限

* 长度 15 的串 111|1001|11001010 给出 t=1，k=3，J=2162，F=−3047。三条等差关系均失败，故 q>1。
* 长度 24 的串 11101000|01010110|01001101 给出 t=k=1，J=−106597，F=−63085，直接排除 q=1。
* 长度 48 的[格点实例](G2-ellipse-lift.md)给出 t=1，k=63，q=1。仍需总和同余。这些条件没有排除所有第四阶段候选。

[Lean](CollatzLean/G2NormDot.lean) 已验证内积恒等式、投影整除、约分后整数范数的离散间隙及等差条件。关于 G 的推论为纸笔证明。
