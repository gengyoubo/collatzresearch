import Mathlib

/-!
# 2^x − 3^y 的格结构与 gcd 定理

把 D 看成二元函数 f(x, y) = 2^x − 3^y。对与 6 互素的模 q，
L_q = {(x, y) : q ∣ 2^x − 3^y} 是 ℤ² 的格（(x, y) ↦ 2^x·3^{−y} 的核），
且 ℤ²/L_q ≅ ⟨2, 3⟩ ⊂ (ℤ/q)^*。若 a、b 都在 L_q 上，则 ⟨2, 3⟩ 的阶整除
d = |det(a, b)|，于是 2^d ≡ 3^d ≡ 1 (mod q)。

这里不用格论，直接用初等的等式链证明：
2^{x₁y₂} = (3^{y₁})^{y₂} = (2^{x₂})^{y₁} = 2^{x₂y₁}，再消去单位 2；3 同理。

* `unit_pow_natAbs`：单位 u 满足 u^m = u^n，则 u^|m − n| = 1。
* `two_three_units`：在交换环里，若 2^x = 3^y 且 x, y ≥ 1，则 2 和 3 都是单位。
* `pow_det_eq_one`（环版本）：2^x₁ = 3^y₁、2^x₂ = 3^y₂（x₁, y₁ ≥ 1）⇒ 2^d = 3^d = 1。
* `dvd_of_dvd_two`（整除版本）：q 同时整除两个 D ⇒ q ∣ 2^d − 1 且 q ∣ 3^d − 1。
* `gcd_dvd_pow_sub_one`：gcd(D(a), D(b)) 整除 2^d − 1 和 3^d − 1。
* `gcd_eq_one_of_det_one`：det = ±1（例如 log₂3 相邻的两个渐近分数）⇒ 两个 D 互素。

只要求第一个点 (x₁, y₁) 的两个坐标都 ≥ 1（保证 2、3 可逆）；第二个点任意。
-/

namespace Collatz.LatticeGcd

/-- 两个格点 (x₁, y₁)、(x₂, y₂) 的行列式的绝对值 |x₁y₂ − x₂y₁|。 -/
def det (x₁ y₁ x₂ y₂ : ℕ) : ℕ := Int.natAbs ((↑(x₁ * y₂) : ℤ) - ↑(x₂ * y₁))

/-- 单位 u 满足 u^m = u^n，则 u^|m − n| = 1。 -/
theorem unit_pow_natAbs {M : Type*} [CommMonoid M] {u : M} (hu : IsUnit u) {m n : ℕ}
    (h : u ^ m = u ^ n) : u ^ (Int.natAbs ((m : ℤ) - n)) = 1 := by
  rcases le_total m n with hmn | hmn
  · have hd : Int.natAbs ((m : ℤ) - n) = n - m := by omega
    rw [hd]
    apply (hu.pow m).mul_left_cancel
    rw [← pow_add, Nat.add_sub_of_le hmn, mul_one, h]
  · have hd : Int.natAbs ((m : ℤ) - n) = m - n := by omega
    rw [hd]
    apply (hu.pow n).mul_left_cancel
    rw [← pow_add, Nat.add_sub_of_le hmn, mul_one, h]

theorem isUnit_of_mul_eq_one' {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩

/-- 在交换环里，若 2^x = 3^y 且 x, y ≥ 1，则 2 和 3 都是单位。
（3^y − 1 被 2 整除，2^x − (−1)^x 被 3 整除。） -/
theorem two_three_units {R : Type*} [CommRing R] {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : (2 : R) ^ x = 3 ^ y) : IsUnit (2 : R) ∧ IsUnit (3 : R) := by
  constructor
  · obtain ⟨a, ha⟩ := sub_dvd_pow_sub_pow (3 : R) 1 y
    have h2 : (2 : R) ^ x = 2 * 2 ^ (x - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ x)]
    apply isUnit_of_mul_eq_one' (b := 2 ^ (x - 1) - a)
    linear_combination ha + h - h2
  · obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (2 : R) (-1) x
    have h3 : (3 : R) ^ y = 3 * 3 ^ (y - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ y)]
    have hs : (3 : R) * (3 ^ (y - 1) - b) = (-1) ^ x := by
      linear_combination hb - h - h3
    apply isUnit_of_mul_eq_one' (b := (3 ^ (y - 1) - b) * (-1) ^ x)
    rw [← mul_assoc, hs, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- **环版本。** 2^x₁ = 3^y₁、2^x₂ = 3^y₂（x₁, y₁ ≥ 1）⇒ 2^d = 1 且 3^d = 1，
d = |x₁y₂ − x₂y₁|。 -/
theorem pow_det_eq_one {R : Type*} [CommRing R] {x₁ y₁ x₂ y₂ : ℕ} (hx : 0 < x₁) (hy : 0 < y₁)
    (ha : (2 : R) ^ x₁ = 3 ^ y₁) (hb : (2 : R) ^ x₂ = 3 ^ y₂) :
    (2 : R) ^ det x₁ y₁ x₂ y₂ = 1 ∧ (3 : R) ^ det x₁ y₁ x₂ y₂ = 1 := by
  obtain ⟨h2, h3⟩ := two_three_units hx hy ha
  constructor
  · refine unit_pow_natAbs h2 (m := x₁ * y₂) (n := x₂ * y₁) ?_
    calc (2 : R) ^ (x₁ * y₂) = (2 ^ x₁) ^ y₂ := pow_mul _ _ _
      _ = (3 ^ y₁) ^ y₂ := by rw [ha]
      _ = (3 ^ y₂) ^ y₁ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (2 ^ x₂) ^ y₁ := by rw [hb]
      _ = 2 ^ (x₂ * y₁) := (pow_mul _ _ _).symm
  · refine unit_pow_natAbs h3 (m := x₁ * y₂) (n := x₂ * y₁) ?_
    calc (3 : R) ^ (x₁ * y₂) = (3 ^ y₂) ^ x₁ := by rw [← pow_mul, mul_comm]
      _ = (2 ^ x₂) ^ x₁ := by rw [hb]
      _ = (2 ^ x₁) ^ x₂ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (3 ^ y₁) ^ x₂ := by rw [ha]
      _ = 3 ^ (x₂ * y₁) := by rw [← pow_mul, mul_comm]

/-- **整除版本。** q 同时整除 2^x₁ − 3^y₁ 和 2^x₂ − 3^y₂（x₁, y₁ ≥ 1）
⇒ q ∣ 2^d − 1 且 q ∣ 3^d − 1。 -/
theorem dvd_of_dvd_two {q x₁ y₁ x₂ y₂ : ℕ} (hx : 0 < x₁) (hy : 0 < y₁)
    (ha : (q : ℤ) ∣ 2 ^ x₁ - 3 ^ y₁) (hb : (q : ℤ) ∣ 2 ^ x₂ - 3 ^ y₂) :
    (q : ℤ) ∣ 2 ^ det x₁ y₁ x₂ y₂ - 1 ∧ (q : ℤ) ∣ 3 ^ det x₁ y₁ x₂ y₂ - 1 := by
  have hcast : ∀ {u v : ℕ}, (q : ℤ) ∣ 2 ^ u - 3 ^ v → (2 : ZMod q) ^ u = 3 ^ v := by
    intro u v h
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
    push_cast at h0
    linear_combination h0
  obtain ⟨h2, h3⟩ := pow_det_eq_one hx hy (hcast ha) (hcast hb)
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination h2
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination h3

/-- gcd(2^x₁ − 3^y₁, 2^x₂ − 3^y₂) 整除 2^d − 1 和 3^d − 1，d = |x₁y₂ − x₂y₁|。 -/
theorem gcd_dvd_pow_sub_one {x₁ y₁ x₂ y₂ : ℕ} (hx : 0 < x₁) (hy : 0 < y₁) :
    ((Int.gcd (2 ^ x₁ - 3 ^ y₁) (2 ^ x₂ - 3 ^ y₂) : ℕ) : ℤ) ∣ 2 ^ det x₁ y₁ x₂ y₂ - 1 ∧
    ((Int.gcd (2 ^ x₁ - 3 ^ y₁) (2 ^ x₂ - 3 ^ y₂) : ℕ) : ℤ) ∣ 3 ^ det x₁ y₁ x₂ y₂ - 1 :=
  dvd_of_dvd_two hx hy (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)

/-- det = 1 ⇒ 两个 D 互素。 -/
theorem gcd_eq_one_of_det_one {x₁ y₁ x₂ y₂ : ℕ} (hx : 0 < x₁) (hy : 0 < y₁)
    (hd : det x₁ y₁ x₂ y₂ = 1) : Int.gcd (2 ^ x₁ - 3 ^ y₁) (2 ^ x₂ - 3 ^ y₂) = 1 := by
  have h := (gcd_dvd_pow_sub_one (x₂ := x₂) (y₂ := y₂) hx hy).1
  have h1 : (2 : ℤ) ^ 1 - 1 = ((1 : ℕ) : ℤ) := by norm_num
  rw [hd, h1, Int.natCast_dvd_natCast] at h
  exact Nat.dvd_one.1 h

/-- 例：log₂3 的相邻渐近分数 8/5 与 19/12（det = 96 − 95 = 1），
2^8 − 3^5 = 13 与 2^19 − 3^12 = −7153 互素。 -/
example : Int.gcd (2 ^ 8 - 3 ^ 5) (2 ^ 19 - 3 ^ 12) = 1 :=
  gcd_eq_one_of_det_one (by norm_num) (by norm_num) (by decide)

end Collatz.LatticeGcd
