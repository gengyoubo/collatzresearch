import CollatzLean.G2Rounding

/-! 第十篇字 D 的精确舍入证书。只验证 54 条局部提升等式。 -/
namespace Collatz.G2Height.Rounding.Demo

def word (i : ℕ) : Bool :=
  "111110101101110111101001110110111101101010010101010010".toList[i]?.getD '0' == '1'

def digit (i : ℕ) := if i = 33 then 1 else 0

def x : ℕ → ℕ
  | 0 => 31
  | i+1 => T (x i) + 3 * digit i

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

theorem hd : Digits digit 54 := by
  intro i hi
  unfold digit
  split <;> decide

theorem path : Path word 54 6 x digit := by
  have hp : ∀ i : Fin 54, x i % 2 = bit (word i) := by decide +kernel
  intro i hi
  rw [x, mul_add, two_mul_T, show x i % 2 = bit (word i) from hp ⟨i,hi⟩]
  ring

theorem end_eq : x 54 = 31 := by decide +kernel
theorem count : wOdd word 54 = 34 := by decide +kernel

theorem charge : cost word digit 54 = 2^33*3^9 := by decide +kernel

theorem paid_exactly :
    wRem word 54 + 6*cost word digit 54 = (2^54-3^wOdd word 54)*31 := by
  have h := path.budget (n := 31) rfl (by rw [count]; decide +kernel)
  rw [end_eq] at h
  exact Nat.add_right_cancel h

theorem not_closed : wRem word 54 ≠ (2^54-3^wOdd word 54)*31 := by
  intro hc
  have h := (closed_iff_exact (by decide : 6 ≠ 0) path (n := 31) rfl
    (by rw [count]; decide +kernel) (by rw [end_eq]) hd).mp hc
  have hzero := h.2
  rw [charge] at hzero
  norm_num at hzero

end Collatz.G2Height.Rounding.Demo
