import CollatzLean.G3Closure

/-! # 标记轨道的 p 进进位和跨圈比较
等式中的变量为整数，C 是标记仿射式的平移项。 -/
namespace Collatz.G3Rotation

/-- z = r + p*q，r 是低位。适用于一步或任意一段。 -/
theorem carry_arc {A B C p r s q u k : ℤ} (hp : p ≠ 0)
    (h : B*(s+p*u) = A*(r+p*q)+C) (hk : p*k = A*r+C-B*s) :
    B*u = A*q+k := by
  apply mul_left_cancel₀ hp
  linear_combination h - hk

/-- 将两段相接，消去中间低位。 -/
theorem carry_compose {A B C E F G p r s t k l : ℤ}
    (h : p*k = A*r+C-B*s) (h' : p*l = E*s+G-F*t) :
    p*(E*k+B*l) = E*A*r + (E*C+B*G) - F*B*t := by
  linear_combination E*h + B*h'

/-- 末端商返回原值时整圈进位恰等于 D*q。 -/
theorem carry_closed {a b D K q : ℤ} (hD : b-a = D) (h : b*q = a*q+K) :
    K = D*q := by
  rw [← hD]
  linear_combination -h

/-- 从第一层命中走到另一个命中，两个提升能否同时发生。 -/
theorem step_between_hits {A B C p x y : ℤ} (h : B*y = A*x+C)
    (hb : IsCoprime (p^2) B) (hx : p^2 ∣ x) : p^2 ∣ y ↔ p^2 ∣ C := by
  constructor
  · intro hy
    rw [show C = B*y-A*x by linear_combination -h]
    exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)
  · intro hc
    apply hb.dvd_of_dvd_mul_left
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hx _) hc

/-- 先走完整圈再走前缀。从同一切口起算，归一化根的跨圈差清分母后
    正好是 D * B * y。A = 3^r, B = 2^t, a = 3^R, b = 2^S。 -/
theorem lap_difference {A B C a b D x y F G : ℤ}
    (hD : b-a = D) (hF : F = D*x)
    (hG : G = A*F+b*C) (h : B*y = A*x+C) :
    G-a*C = D*B*y := by
  rw [hG,hF,← hD, mul_assoc (b-a) B y, h]
  ring

/-- Q 是要检测的素数幂，P 是 D 中同一素数的完整幂。 -/
theorem fixed_test {P Q M B y diff : ℤ} (hp : P ≠ 0)
    (hM : IsCoprime Q M) (hB : IsCoprime Q B) (h : diff = (P*M)*B*y) :
    P*Q ∣ diff ↔ Q ∣ y := by
  rw [h,mul_assoc P M B,mul_assoc P (M*B) y,mul_dvd_mul_iff_left hp]
  exact ⟨fun hd => (hM.mul_right hB).dvd_of_dvd_mul_left hd,
    fun hy => dvd_mul_of_dvd_right hy _⟩

/-- 当 y = p*u 已有一阶命中，k 圈的归一化差检测到的是 p ∣ L 或 p ∣ u。
    L = (2^(k*S)-3^(k*R))/D。 -/
theorem multi_lap {p L u : ℤ} (hp : Prime p) :
    p^2 ∣ L * (p*u) ↔ p ∣ L ∨ p ∣ u := by
  rw [sq, mul_left_comm L p u, mul_dvd_mul_iff_left hp.ne_zero]
  exact hp.dvd_mul

/-- 各切口的一阶同余已合并到 P，格点误差严格小于 P 时恢复公共整数。 -/
theorem short_recovery {P V z a b : ℤ}
    (hz : P ∣ V-z) (hv : P^2 ∣ a-b*V)
    (hs : (a-b*z).natAbs < P.natAbs) : a = b*z := by
  have hd : P ∣ a-b*V := dvd_trans (dvd_pow_self P (by decide : 2 ≠ 0)) hv
  have hd' : P ∣ a-b*z := by
    rw [show a-b*z = a-b*V+b*(V-z) by ring]
    exact dvd_add hd (dvd_mul_of_dvd_right hz b)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' hs)

/-- 若 z-V = P*c，恢复公共整数后，未提升的素数都必须整除 b。 -/
theorem lift_or_denominator {P c V z a b p : ℤ}
    (hP : P ≠ 0) (hp : Prime p) (hd : p ∣ P)
    (hc : z-V = P*c) (hv : P^2 ∣ a-b*V) (he : a = b*z) :
    p ∣ c ∨ p ∣ b := by
  rw [he, ← mul_sub, hc, mul_left_comm b P c, sq, mul_dvd_mul_iff_left hP] at hv
  exact (hp.dvd_mul.mp (dvd_trans hd hv)).symm

end Collatz.G3Rotation
