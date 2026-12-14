import CollatzLean.G3Primes

/-! # 闭合等式、同余闭合与标记平方因子
仅将精确闭合与模闭合分开的代数部分。不假设 G3.2 成立。 -/
namespace Collatz.G3Closure
open G3Marked

/-- 旋转分子与标记。 -/
theorem marked_numerator {x S D : ℕ} (h : T^[S] x = x)
    (hD : 2^S = 3^oddCount S x + D) :
    rem S x + D*(1-x%2) = D * mark x := by
  have hk := k_step x S
  rw [h,hD,add_mul] at hk
  unfold mark
  rw [mul_add]
  omega

/-- 必须把 D 的整份重数保留在模数中。 -/
theorem square_test {x S D : ℕ} (h : T^[S] x = x)
    (hD : 2^S = 3^oddCount S x + D) (hd : D ≠ 0) (q : ℕ) :
    D * q^2 ∣ rem S x + D*(1-x%2) ↔ q^2 ∣ mark x := by
  rw [marked_numerator h hD, mul_dvd_mul_iff_left hd]

/-- 平移起点一个奇偶类的倍数，标记在前 S 个位置均为仿射函数。 -/
theorem marked_shift (x S i k : ℕ) (hi : i < S) :
    mark (T^[i] (x + 2^S*k)) =
      mark (T^[i] x) + 2^(S-i)*3^oddCount i x*k := by
  unfold mark
  rw [terras_parity x k S i hi]
  have he := T_iter_add x k i (S-i)
  rw [Nat.add_sub_of_le hi.le] at he
  rw [he]
  omega

/-- 从真循环平移所得的端点差精确为 D*k。 -/
theorem endpoint {x S D : ℕ} (h : T^[S] x = x)
    (hD : 2^S = 3^oddCount S x + D) (k : ℕ) :
    T^[S] (x + 2^S*k) + D*k = x + 2^S*k := by
  have he := T_iter_add x k S 0
  simp only [Nat.add_zero, pow_zero, one_mul,h] at he
  rw [he,hD]
  ring

/-- 一个有界的模闭合解必为精确解。 -/
theorem exact_of_small {D x u B : ℕ} (hm : D*x ≡ u [MOD B])
    (hx : D*x < B) (hu : u < B) : D*x = u := by
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hu] at hm

/-- 一个奇偶类中的大小判别。 -/
theorem close_of_small {x S D M : ℕ} (hD : 2^S = 3^oddCount S x + D)
    (hm : T^[S] x ≡ x [MOD M]) (hx : D*x < 2^S*M)
    (hu : rem S x < 2^S*M) : T^[S] x = x := by
  have hk := k_step x S
  have ha := hm.mul_left' (2^S)
  rw [hk, show 2^S*x = 3^oddCount S x*x + D*x by rw [hD,add_mul]] at ha
  have hb : D*x ≡ rem S x [MOD 2^S*M] := Nat.ModEq.add_left_cancel' _ ha.symm
  have he := exact_of_small hb hx hu
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^S)
  rw [hk, ← he, ← add_mul, ← hD]

/-- 两层整除判据。P 代表 p^(d+1)，第一层商 w 是不能丢掉的进位。 -/
theorem carry_test {P p U V F w : ℤ} (hp : P ≠ 0)
    (h : P*p ∣ F - (U + P*V)) (hw : U = P*w) :
    P*p ∣ F ↔ p ∣ w+V := by
  rw [hw, ← mul_add] at h
  rw [← mul_dvd_mul_iff_left hp (b := p) (c := w+V)]
  constructor
  · intro hd
    simpa using dvd_sub hd h
  · intro hd
    simpa using dvd_add h hd

/-- 去掉公共的第一层后，闭合的线性递推判定第二层是否提升。 -/
theorem lift_test {p a u l W : ℤ} (ha : IsCoprime p a) (hl : IsCoprime p l)
    (h : p ∣ a*u - l*W) : p ∣ u ↔ p ∣ W := by
  constructor
  · intro hu
    apply hl.dvd_of_dvd_mul_left
    simpa using dvd_sub (dvd_mul_of_dvd_right hu a) h
  · intro hw
    apply ha.dvd_of_dvd_mul_left
    simpa using dvd_add h (dvd_mul_of_dvd_right hw l)

end Collatz.G3Closure
