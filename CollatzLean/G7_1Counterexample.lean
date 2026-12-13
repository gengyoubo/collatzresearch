import CollatzLean.G7_1

/-! # G7.1 的反例。按原 Pass 定义验证，四个下界串覆盖所有 14 种半圈窗口。 -/
namespace Collatz.G7.HalfWindow
namespace Counterexample

/-- 最低位为奇偶串的第 0 位。 -/
def digits (x : ℕ) : ℕ → Bool := fun i => x.testBit i
def w := digits 26410415

set_option maxHeartbeats 4000000 in
private theorem data :
    Admissible 27 17 ∧ wOdd w 27 = 17 ∧
    (∀ i : Fin 28, 17*i.val ≤ 27*wOdd w i.val) ∧
    wRem w 27 = 268505395 ∧
    (∀ i : Fin 14, 238645555 ≡ wRem w 27 [MOD step 27 17 i.val (13-i.val) w]) := by
  unfold Admissible
  decide +kernel

theorem peak : Peak 27 17 w := by
  exact ⟨data.2.1, fun i hi => data.2.2.1 ⟨i, by omega⟩⟩

/-- 一个串能同时覆盖从 lo 到 hi 的所有首窗长度。 -/
private def Lower (v : ℕ → Bool) (lo hi : ℕ) : Prop :=
  wOdd v 27 = 17 ∧ (∀ i : Fin 28, 17*i.val ≤ 27*wOdd v i.val) ∧
  (∀ i : Fin 27, (i.val < hi ∨ 14+lo ≤ i.val) → v i.val = w i.val) ∧
  wRem v 27 ≤ 238645555

set_option maxHeartbeats 4000000 in
private theorem lowerData :
    Lower (digits 26396671) 0 4 ∧ Lower (digits 26247151) 5 6 ∧
    Lower (digits 25296815) 7 9 ∧ Lower (digits 17300911) 10 13 := by
  unfold Lower
  decide +kernel

private theorem witness (k : ℕ) (hk : k ≤ 13) :
    ∃ v, Fits 27 17 k (13-k) w v ∧ wRem v 27 ≤ 238645555 := by
  suffices h : ∃ v lo hi, Lower v lo hi ∧ lo ≤ k ∧ k ≤ hi by
    obtain ⟨v,lo,hi,⟨ho,hp,he,hc⟩,hl,hr⟩ := h
    refine ⟨v, ⟨⟨ho, fun i hi' => hp ⟨i, by omega⟩⟩, ?_⟩, hc⟩
    intro i hi' hside
    exact he ⟨i,hi'⟩ (by change i < hi ∨ 14+lo ≤ i; omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := lowerData
  by_cases a : k ≤ 4
  · exact ⟨_,_,_,h₁,by omega⟩
  by_cases b : k ≤ 6
  · exact ⟨_,_,_,h₂,by omega⟩
  by_cases c : k ≤ 9
  · exact ⟨_,_,_,h₃,by omega⟩
  exact ⟨_,_,_,h₄,by omega⟩

theorem all_fail (k : ℕ) (hk : k ≤ 13) : ¬ Pass 27 17 k (13-k) w := by
  intro hp
  obtain ⟨v,hv,hlo⟩ := witness k hk
  have hw : Fits 27 17 k (13-k) w w := ⟨peak,fun _ _ _ => rfl⟩
  have hi : 238645555 ≤ wRem w 27 := by rw [data.2.2.2.1]; decide
  exact hp v w hv hw _ hlo hi (data.2.2.2.2 ⟨k,by omega⟩) ⟨47,by decide⟩

theorem actual_not_dvd : ¬ (2^27 - 3^17) ∣ wRem w 27 := by
  rw [data.2.2.2.1]
  decide

theorem not_G7_1 : ¬ Collatz.G7_1 := by
  intro h
  obtain ⟨k,l,hlen,hp⟩ := G7_1_iff_exact_half.mp h 27 17 data.1 w peak
  rw [show l = 13-k by omega] at hp
  exact all_fail k (by omega) hp

end Counterexample

/-- 相邻窗口的共同外窗若宽度小于 M D，两个候选整数必相同。 -/
theorem candidates_agree {D M a b L U : ℤ} (hd : 0 < D)
    (ha : L ≤ a*D ∧ a*D ≤ U) (hb : L ≤ b*D ∧ b*D ≤ U)
    (width : U-L < M*D) (cong : M ∣ a-b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have hh : M ≤ b-a := Int.le_of_dvd (sub_pos.mpr h) (by simpa using dvd_neg.mpr cong)
    have := mul_le_mul_of_nonneg_right hh hd.le
    linarith
  · exact h
  · have hh := Int.le_of_dvd (sub_pos.mpr h) cong
    have := mul_le_mul_of_nonneg_right hh hd.le
    linarith

end Collatz.G7.HalfWindow
