import CollatzLean.G2PhaseBand

/-! 通过所有单点模 18 检查，却在第 44 和 49 两个相位发生矛盾。
本证明不计算整圈的 wRem，也不计算 T 的 54 次迭代。 -/
namespace Collatz.G2Height.TwoCuts

def word (i : ℕ) : Bool :=
  "111110101101111111011110010111111100010100011001010010".toList[i]?.getD '0' == '1'

set_option maxHeartbeats 1000000

theorem count : wOdd word 54 = 34 := by decide +kernel

theorem primitive : WordPrimitive word 54 := by
  have hh : ∀ q : Fin 54, 0 < q.val → ∃ t : Fin 54,
      word ((t.val+q.val)%54) ≠ word t.val := by decide +kernel
  intro q hq hs
  obtain ⟨t, ht⟩ := hh ⟨q,hs⟩ hq
  exact ⟨t.val,t.isLt,ht⟩

theorem anchor : Anchor word 54 := by
  have hh : ∀ k : Fin 55, k.val * 34 ≤ 54 * wOdd word k := by decide +kernel
  intro k hk
  rw [count]
  exact hh ⟨k,by omega⟩

theorem large : Large 54 (wOdd word 54) := by
  rw [count]
  have hp : (3 : ℕ)^1156 ≤ 2^1833 := by decide +kernel
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 3^1156) (by exact_mod_cast hp : (3 : ℝ)^1156 ≤ 2^1833)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  unfold Large
  push_cast at h ⊢
  linarith

theorem candidate : Candidate word 54 31 := by
  unfold Candidate
  rw [count, show window 34 = 11 by decide +kernel]
  decide +kernel

/-- 用首段计数、尾段计数、两条过去同余和一条中间弧不等式排除 31。 -/
theorem exclude : wRem word 54 ≠ (2^54 - 3^wOdd word 54)*31 := by
  intro he
  obtain ⟨x,h0,hS,h⟩ := walk_of_closed (w := word) (S := 54)
    (by rw [count]; decide +kernel) he
  have left := h.lower 0 44 (by decide)
  have right := h.lower 49 5 (by decide)
  have middle := h.lower 44 5 (by decide)
  have hx := h.past 39 5 (by decide)
  have hy := h.past 44 5 (by decide)
  have hx2 := h.future 44 1 (by decide)
  have hy2 := h.future 49 1 (by decide)
  rw [show wOdd (segment word 0) 44 = 30 by decide +kernel, h0] at left
  rw [show wOdd (segment word 49) 5 = 2 by decide +kernel, show 49+5 = 54 by rfl, hS] at right
  have hc : wOdd (segment word 44) 5 = 2 := by decide +kernel
  rw [hc] at middle
  rw [Nat.ModEq, show wOdd (segment word 39) 5 = 2 by decide +kernel,
    show wRem (segment word 39) 5 = 19 by decide +kernel] at hx
  rw [Nat.ModEq, hc, show wRem (segment word 44) 5 = 11 by decide +kernel] at hy
  change 2 ∣ 3 * x 44 + 1 at hx2
  change 2 ∣ 3 * x 49 + 1 at hy2
  norm_num at left right middle hx hy
  have hu : 371 ≤ x 44 := by omega
  have hv : x 49 ≤ 103 := by omega
  omega

theorem exclude_all (n : ℕ) (hn : Candidate word 54 n) :
    wRem word 54 ≠ (2^54 - 3^wOdd word 54)*n := by
  rw [candidate_unique hn candidate]
  exact exclude

end Collatz.G2Height.TwoCuts
