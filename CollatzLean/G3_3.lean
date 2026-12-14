import CollatzLean.OpenGoals
import CollatzLean.CycleMin
import CollatzLean.NearMechanicalCycle

/-! # G3.3：线性斜率节省

对所有非平凡正整数最小循环，`S ≤ (log₂3 − ε)·R + C`。

每个循环都有 `S > R·log₂3`（`cycleDefect_pos`），所以斜率节省 ε 只能用常数 C 抵消：
`SlopeBound ε C` 直接给出 `R < C/ε`。因此 G3.3 与 G3 等价，并且 ε 的大小无关紧要：
G3 成立时对**每个** ε > 0 都有相应的 C（`bound_of_G3`）。 -/

namespace Collatz

open Real

namespace G3_3

/-- 斜率界：每个非平凡最小循环满足 `S ≤ (log₂3 − ε)·R + C`。 -/
def SlopeBound (ε C : ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 → 1 ≤ k → T^[k] n = n →
    (∀ q, 0 < q → q < k → T^[q] n ≠ n) →
    (k : ℝ) ≤ (logb 2 3 - ε) * oddCount k n + C

/-- 斜率界的实际内容：奇数步数小于 `C/ε`。 -/
theorem R_lt {ε C : ℝ} (hε : 0 < ε) (hb : SlopeBound ε C) {n k : ℕ} (hn : 1 ≤ n)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (hk : 1 ≤ k) (hper : T^[k] n = n)
    (hmin : ∀ q, 0 < q → q < k → T^[q] n ≠ n) :
    (oddCount k n : ℝ) < C / ε := by
  have hd := cycleDefect_pos hn hk hper
  have hb' := hb n k hn h1 h2 hk hper hmin
  unfold cycleDefect at hd
  rw [sub_mul] at hb'
  rw [lt_div_iff₀ hε]
  linarith

/-- G3 成立时，任意 ε > 0 都有相应的常数 C。 -/
theorem bound_of_G3 (h : G3) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ SlopeBound ε C := by
  obtain ⟨R₀, hR⟩ := h
  refine ⟨(2 + ε) * R₀, mul_nonneg (by linarith) (Nat.cast_nonneg _),
    fun n k hn h1 h2 hk hper hmin => ?_⟩
  have hR' := hR n k hn h1 h2 hk hper hmin
  have hk2 := cycle_len_le hn hper (fun i _ => T_iter_pos hn i) le_rfl
  have hlb : 0 ≤ logb 2 3 := logb_nonneg (by norm_num) (by norm_num)
  have hkR : (k : ℝ) ≤ 2 * R₀ := by exact_mod_cast (hk2.trans (by omega))
  have hRR : (oddCount k n : ℝ) ≤ R₀ := by exact_mod_cast hR'
  have h0 : 0 ≤ logb 2 3 * (oddCount k n : ℝ) := mul_nonneg hlb (Nat.cast_nonneg _)
  have h3 : ε * (oddCount k n : ℝ) ≤ ε * R₀ := mul_le_mul_of_nonneg_left hRR hε.le
  rw [sub_mul]
  linarith

end G3_3

/-- **G3.3（线性斜率节省）**：存在 ε > 0 与 C ≥ 0，使所有非平凡最小循环满足
`S ≤ (log₂3 − ε)·R + C`。 -/
def G3_3 : Prop := ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ G3_3.SlopeBound ε C

namespace G3_3

theorem G3_of_G3_3 (h : G3_3) : G3 := by
  obtain ⟨ε, hε, C, -, hb⟩ := h
  refine ⟨⌈C / ε⌉₊, fun n k hn h1 h2 hk hper hmin => ?_⟩
  have hlt := R_lt hε hb hn h1 h2 hk hper hmin
  exact_mod_cast (hlt.trans_le (Nat.le_ceil _)).le

theorem G3_3_of_G3 (h : G3) : G3_3 := ⟨1, one_pos, bound_of_G3 h 1 one_pos⟩

theorem iff_G3 : G3_3 ↔ G3 := ⟨G3_of_G3_3, G3_3_of_G3⟩

/-- ε 的大小无关紧要：存在一个 ε 等价于对所有 ε 成立。 -/
theorem iff_forall : G3_3 ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ SlopeBound ε C :=
  ⟨fun h ε hε => bound_of_G3 (G3_of_G3_3 h) ε hε,
   fun h => ⟨1, one_pos, h 1 one_pos⟩⟩

end G3_3
end Collatz
