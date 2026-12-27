import CollatzLean.G2Reduction

/-! Finite refutation of G22 up to C = 8, with the project's own definitions.
The finite tables are checked via native_decide. See g22_common_height.md
for the separate asymptotic argument. -/

namespace Collatz.G22Counterexample

private def word (i : ℕ) : Bool :=
  "1111111010001100101010101100100010110111110000110000011010100101011110111110101110110111111101101110011111110111101111010001111011101001010100111011111111010".toList[i]?.getD '0' == '1'

private def c (i : ℕ) := wRem (fun t => word ((t+i)%157)) 157
private def diff (i j : ℕ) : ℕ := ((c i : ℤ) - c j).natAbs
private def factor (d : ℕ) : ℕ := d / Nat.gcd d (6^200)

private theorem table : ∀ i j : Fin 157, i ≠ j →
    factor (diff i j) ∣ diff i j ∧
    Nat.Coprime (factor (diff i j)) 2 ∧ Nat.Coprime (factor (diff i j)) 3 ∧
    10895197755692421096640227500994953222955727205 ≤ factor (diff i j) := by
  native_decide

private theorem rotAt (w : ℕ → Bool) {S : ℕ} (i j : ℕ) (hj : j < S) :
    rotN w S i j = w ((j+i)%S) := by
  induction i generalizing j with
  | zero => simp [rotN, Nat.mod_eq_of_lt hj]
  | succ i ih =>
    rw [rotN, rotW]
    split
    · rename_i h
      rw [ih _ h, show j+1+i = j+(i+1) by omega]
    · rw [ih 0 (by omega), show j+(i+1) = S+i by omega, Nat.add_mod_left, zero_add]

private theorem rem_eq (i : ℕ) : wRem (rotN word 157 i) 157 = c (i%157) := by
  suffices h : ∀ k ≤ 157, wRem (rotN word 157 i) k =
      wRem (fun t => word ((t+i%157)%157)) k from h 157 (by decide)
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    rw [wRem, wRem, ih (by omega), rotAt _ _ _ (by omega)]
    simp only [Nat.add_mod_mod]

private theorem prim : WordPrimitive word 157 := by
  have h : ∀ q : Fin 157, 0 < q.val → ∃ t : Fin 157,
      word ((t.val+q.val)%157) ≠ word t.val := by native_decide
  intro q hq hlt
  obtain ⟨t, ht⟩ := h ⟨q, hlt⟩ hq
  exact ⟨t.val, t.isLt, ht⟩

private theorem log_bound : (8 : ℝ) ≤ 99 * (157 - 99 * Real.logb 2 3) := by
  have hp : (3 : ℕ)^9801 ≤ 2^15535 := by native_decide
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 3^9801) (by exact_mod_cast hp : (3 : ℝ)^9801 ≤ 2^15535)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  linarith

theorem not_G22_of_le_eight {C : ℝ} (hC : C ≤ 8) : ¬ G22 C := by
  intro h
  have hr : wOdd word 157 = 99 := by native_decide
  have hD : wD word 157 = 10895197755692421096640227500994953222955727205 := by
    native_decide
  obtain ⟨i,j,a,b,z,he,hz,hlt⟩ := h word 157 (by decide) prim
    (by rw [hr]; native_decide) (by rw [hr]; norm_num; exact hC.trans log_bound)
  rw [rem_eq, rem_eq] at he
  rw [hD] at hlt
  let I : Fin 157 := ⟨i%157, Nat.mod_lt _ (by decide)⟩
  let J : Fin 157 := ⟨j%157, Nat.mod_lt _ (by decide)⟩
  change (c I : ℤ) - c J = _ at he
  have hne : I ≠ J := by
    intro eq
    rw [eq, sub_self] at he
    exact (mul_ne_zero (by positivity) hz) he.symm
  obtain ⟨hd,h2,h3,hmin⟩ := table I J hne
  have hc := (h2.pow_right a).mul_right (h3.pow_right b)
  have he' : diff I J = 2^a * 3^b * z.natAbs := by
    unfold diff
    rw [he, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    rfl
  have hd' : factor (diff I J) ∣ 2^a * 3^b * z.natAbs := by
    exact dvd_trans hd (dvd_of_eq he')
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (hc.dvd_of_dvd_mul_left hd')
  rw [← Int.natCast_natAbs] at hlt
  omega

theorem not_G22_three : ¬ G22 3 := not_G22_of_le_eight (by norm_num)

end Collatz.G22Counterexample
