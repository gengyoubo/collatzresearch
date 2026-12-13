import CollatzLean.G7Sparse

/-! # 归一化证书的整数形式。把固定窗口的贡献和中间可变部分分开。 -/
namespace Collatz.G7.Normalized

/-- 模 q 下，θ − 1 的几何和逆元。 -/
theorem theta_sub_unit {A : Type*} [CommRing A] {x : A} {R : ℕ} (h : x^R = 2) :
    IsUnit (x - 1) := by
  have he : (x-1) * (∑ i ∈ Finset.range R, x^i) = 1 := by
    rw [mul_comm, geom_sum_mul, h]
    ring
  exact ⟨⟨_, _, he, (mul_comm _ _).trans he⟩, rfl⟩

/-- 若 C = C₀ + M V，aD = C₀ + M T，则归一化后保留原来的整除信息。
单向蕴含只需 D 与 M 互素。 -/
theorem target_iff {D M C C₀ V T a : ℤ} (cop : IsCoprime D M)
    (hC : C = C₀ + M*V) (hT : a*D = C₀ + M*T) :
    D ∣ C ↔ D ∣ T - V := by
  have aux : a*D - C = M*(T-V) := by linear_combination hT - hC
  have hd : D ∣ a*D := dvd_mul_left _ _
  constructor
  · intro h
    exact cop.dvd_of_dvd_mul_left (aux ▸ dvd_sub hd h : D ∣ M*(T-V))
  · intro h
    have hm : D ∣ M*(T-V) := dvd_mul_of_dvd_right h M
    rw [← aux] at hm
    simpa using dvd_sub hd hm

/-- 同一证书给出所有补全串的共同排除条件。 -/
theorem all_completions {D M C C₀ V T a L U : ℤ} (cop : IsCoprime D M)
    (hC : C = C₀ + M*V) (hT : a*D = C₀ + M*T)
    (lo : L ≤ V) (hi : V ≤ U) (hu : U < T) (hl : T < L + D) :
    ¬ D ∣ C := by
  intro h
  have hh := (target_iff cop hC hT).mp h
  have hle := Int.le_of_dvd (sub_pos.mpr (hi.trans_lt hu)) hh
  linarith

/-- 同一窗口内，若中间量的变化小于 D，两个整除候选必有相同中间量。 -/
theorem unique_target {D M C₀ V W L U : ℤ} (cop : IsCoprime D M)
    (hV : D ∣ C₀+M*V) (hW : D ∣ C₀+M*W)
    (hv : L ≤ V ∧ V ≤ U) (hw : L ≤ W ∧ W ≤ U) (hd : U-L < D) :
    V = W := by
  have hdv : D ∣ V-W := by
    apply cop.dvd_of_dvd_mul_left
    convert dvd_sub hV hW using 1
    ring
  rcases lt_trichotomy V W with h|h|h
  · have hle := Int.le_of_dvd (sub_pos.mpr h) (show D ∣ W-V by
      simpa using (dvd_neg.mpr hdv))
    omega
  · exact h
  · have hle := Int.le_of_dvd (sub_pos.mpr h) hdv
    omega

/-- 局部剩余类超过峰值上界时，直接获得 0 < aD − C < MD。 -/
theorem peak_test {C D M a : ℤ} (hc : 0 < C) (hd : 0 < D)
    (ha : a < M) (hb : C < a*D) :
    0 < a*D-C ∧ a*D-C < M*D := by
  have := mul_lt_mul_of_pos_right ha hd
  omega

/-- 归一化值 p/q 位于两个 Farey 邻分数的开区间内。 -/
theorem farey_bound {a b c d p q : ℤ} (hb : 0 < b) (hd : 0 < d)
    (det : b*c - a*d = 1) (lo : a*q < b*p) (hi : d*p < c*q) :
    b + d ≤ q := by
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ b*p-a*q by omega) hd.le
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ c*q-d*p by omega) hb.le
  have h₃ : (b*c-a*d)*q = 1*q := congrArg (fun n : ℤ => n*q) det
  linarith

end Collatz.G7.Normalized
