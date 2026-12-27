import CollatzLean.GcdBound

/-!
# 共同高度与短前缀

在二进制字上用整数不等式 S * wOdd w k ≥ k * R 表示起点位于
对数轮廓的最低处。高度上界用交叉相乘的自然数形式，避免对 c / D 取整。
-/

namespace Collatz.G2Height

/-- 从第 i 位起读循环字。 -/
def phase (w : ℕ → Bool) (S i : ℕ) : ℕ → Bool := fun j => w ((i+j)%S)

/-- 前缀的中心化偏差均非负。 -/
def Anchor (w : ℕ → Bool) (S : ℕ) : Prop :=
  ∀ k ≤ S, k * wOdd w S ≤ S * wOdd w k

private theorem prefix_add (w : ℕ → Bool) (S i k : ℕ) :
    wOdd (phase w S 0) (i+k) = wOdd (phase w S 0) i + wOdd (phase w S i) k := by
  induction k with
  | zero => simp [wOdd]
  | succ k ih => rw [← Nat.add_assoc, wOdd, ih, wOdd, Nat.add_assoc]; simp [phase]

theorem phase_count (w : ℕ → Bool) (S i : ℕ) : wOdd (phase w S i) S = wOdd w S := by
  have he : wOdd (phase w S 0) S = wOdd w S :=
    (w_congr (fun j hj => by simp [phase, Nat.mod_eq_of_lt hj])).1
  have hs : phase w S S = phase w S 0 := by funext j; simp [phase, Nat.add_mod_left]
  have h := prefix_add w S i S
  rw [Nat.add_comm i S, prefix_add, hs, he] at h
  omega

/-- 任意正长度的字都可旋转至最低点。 -/
theorem exists_anchor (w : ℕ → Bool) {S : ℕ} (hs : 1 ≤ S) :
    ∃ i < S, Anchor (phase w S i) S := by
  let z (i : ℕ) : ℤ := S * (wOdd (phase w S 0) i : ℤ) - i * (wOdd w S : ℤ)
  have hp : Function.Periodic z S := by
    intro i
    dsimp [z]
    rw [prefix_add, phase_count]
    push_cast
    ring
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range S) z
    ⟨0, Finset.mem_range.mpr hs⟩
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  intro k hk
  have h := hmin ((i+k)%S) (Finset.mem_range.mpr (Nat.mod_lt _ hs))
  rw [hp.map_mod_nat] at h
  dsimp [z] at h
  rw [prefix_add] at h
  push_cast at h
  rw [phase_count]
  exact_mod_cast (show (k : ℤ) * wOdd w S ≤ S * (wOdd (phase w S i) k : ℤ) by
    linarith only [h])

/-- Rδ ≥ 3。 -/
def Large (S R : ℕ) : Prop := 3 ≤ (R : ℝ) * (S - R * Real.logb 2 3)

theorem large_pos {S R : ℕ} (h : Large S R) : 0 < R := by
  by_contra! he
  have : R = 0 := by omega
  norm_num [Large, this] at h

/-- 用 log t ≤ t - 1 将阈值转为整数分母下界。 -/
theorem denominator_bound {S R : ℕ} (h : Large S R) (hd : 3^R < 2^S) :
    2 * 2^S < 3 * R * (2^S - 3^R) := by
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast large_pos h
  have hl : (2 : ℝ) / 3 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have ht : (2 : ℝ) < R * (S * Real.log 2 - R * Real.log 3) := by
    unfold Large at h
    rw [Real.logb] at h
    have hh := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ Real.log 2)
    rw [mul_assoc, sub_mul, mul_assoc (R : ℝ) (Real.log 3 / Real.log 2),
      div_mul_cancel₀ _ (by linarith : Real.log 2 ≠ 0)] at hh
    linarith only [hl, hh]
  have hg := Real.log_le_sub_one_of_pos (by positivity : 0 < (2 : ℝ)^S / 3^R)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hg
  have ha := ht.trans_le (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [div_sub_one (by positivity : (3 : ℝ)^R ≠ 0), ← mul_div_assoc] at ha
  have hdiff : (0 : ℝ) < 2^S - 3^R := sub_pos.mpr (by exact_mod_cast hd)
  have hh : (2 : ℝ) * 3^R < R * (2^S - 3^R) := by
    exact (lt_div_iff₀ (by positivity)).mp ha
  have hub : (2 : ℝ) * 2^S < 3 * R * (2^S - 3^R) := by
    nlinarith only [hh, mul_le_mul_of_nonneg_right hr hdiff.le]
  have hc : (2 : ℝ) * 2^S < 3 * R * ((2^S - 3^R : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd.le]; push_cast; exact hub
  exact_mod_cast hc

private theorem prefix_scale {w : ℕ → Bool} {S : ℕ} (ha : Anchor w S)
    (hd : 3^wOdd w S < 2^S) (hr : 0 < wOdd w S) {k : ℕ} (hk : k ≤ S) :
    2^k * 3^wOdd w S ≤ 2^S * 3^wOdd w k := by
  have hg : (wOdd w S : ℝ) * Real.log 3 < S * Real.log 2 := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < 3^wOdd w S)
      (by exact_mod_cast hd : (3 : ℝ)^wOdd w S < 2^S)
    rwa [Real.log_pow, Real.log_pow] at h
  have hs : (0 : ℝ) < S := by
    have : 0 < S := by by_contra! h; simp [show S = 0 by omega, wOdd] at hr
    exact_mod_cast this
  have h1 : (k : ℝ) * wOdd w S ≤ S * (wOdd w k : ℝ) := by exact_mod_cast ha k hk
  have h2 : (k : ℝ) ≤ S := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_left hg.le (sub_nonneg.mpr h2)
  have h4 := mul_le_mul_of_nonneg_right h1 (Real.log_pos (by norm_num : (1:ℝ) < 3)).le
  have h5 : (2 : ℝ)^k * 3^wOdd w S ≤ 2^S * 3^wOdd w k := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    apply le_of_mul_le_mul_left _ hs
    linarith only [h3, h4]
  exact_mod_cast h5

/-- 对数轮廓最低点满足 3c ≤ R·2^S。 -/
theorem numerator_bound {w : ℕ → Bool} {S : ℕ} (ha : Anchor w S)
    (hd : 3^wOdd w S < 2^S) (hr : 0 < wOdd w S) :
    3 * wRem w S ≤ wOdd w S * 2^S := by
  have aux (k : ℕ) (hk : k ≤ S) :
      3 * wRem w k * 3^wOdd w S ≤ wOdd w k * 2^S * 3^wOdd w k := by
    induction k with
    | zero => simp [wRem, wOdd]
    | succ k ih =>
      have hk' : k ≤ S := by omega
      have h := ih hk'
      cases hb : w k with
      | false => simpa [wRem, wOdd, hb, bit] using h
      | true =>
        rw [wRem, wOdd, hb, show bit true = 1 by rfl, pow_one, pow_succ]
        linarith only [h, prefix_scale ha hd hr hk']
  exact le_of_mul_le_mul_right (aux S le_rfl) (by positivity)

/-- 2c < R² D，即正实数高度 H = c/D 严格小于 R²/2。 -/
theorem height_bound {w : ℕ → Bool} {S : ℕ} (ha : Anchor w S)
    (hd : 3^wOdd w S < 2^S) (h : Large S (wOdd w S)) :
    2 * wRem w S < (wOdd w S)^2 * (2^S - 3^wOdd w S) := by
  have h1 := numerator_bound ha hd (large_pos h)
  have h2 := mul_lt_mul_of_pos_left (denominator_bound h hd) (large_pos h)
  linarith only [h1,h2]

/-- 最短的 f 使 2^f ≥ R²。 -/
def window (R : ℕ) : ℕ := Nat.clog 2 (R^2)

theorem window_le {S R : ℕ} (hd : 3^R < 2^S) : window R ≤ S := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  refine le_trans ?_ hd.le
  clear hd
  induction R with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ 3]
    by_cases hr : r ≤ 1
    · interval_cases r <;> norm_num
    · nlinarith

/-- 只使用绝对高度界和 f 位前缀，不在定义中预设闭合。 -/
def Candidate (w : ℕ → Bool) (S n : ℕ) : Prop :=
  0 < n ∧ 2*n < (wOdd w S)^2 ∧
    2^window (wOdd w S) ∣ wAff w n (window (wOdd w S))

theorem candidate_unique {w : ℕ → Bool} {S n m : ℕ}
    (hn : Candidate w S n) (hm : Candidate w S m) : n = m := by
  let f := window (wOdd w S)
  have hp : Nat.Coprime (2^f) (3^wOdd w f) := Nat.Coprime.pow _ _ (by norm_num)
  have he : wAff w n f ≡ wAff w m f [MOD 2^f] :=
    hn.2.2.modEq_zero_nat.trans hm.2.2.modEq_zero_nat.symm
  have hnm : n ≡ m [MOD 2^f] := Nat.ModEq.cancel_left_of_coprime hp
    (Nat.ModEq.add_right_cancel' (wRem w f) he)
  have hle : (wOdd w S)^2 ≤ 2^f := Nat.le_pow_clog (by decide) _
  exact hnm.eq_of_lt_of_lt (by have := hn.2.1; omega) (by have := hm.2.1; omega)

/-- 每个正整数闭合解都通过短窗口。 -/
theorem candidate_of_closed {w : ℕ → Bool} {S n : ℕ} (ha : Anchor w S)
    (hd : 3^wOdd w S < 2^S) (h : Large S (wOdd w S)) (hn : 0 < n)
    (hc : wRem w S = (2^S - 3^wOdd w S)*n) : Candidate w S n := by
  have hb := height_bound ha hd h
  rw [hc, mul_left_comm, mul_comm ((wOdd w S)^2)] at hb
  refine ⟨hn, lt_of_mul_lt_mul_left hb (Nat.zero_le _), ?_⟩
  apply wAff_dvd (k := S) _ _ (window_le hd)
  exact ⟨n, by unfold wAff; rw [hc, ← Nat.add_mul, Nat.add_sub_cancel' hd.le]⟩

end Collatz.G2Height
