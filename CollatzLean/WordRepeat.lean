import CollatzLean.GcdBound

/-! # 重复奇偶串的公因子

重复一个周期时，仿射常数项和分母同乘一个几何和。
-/

namespace Collatz

/-- 无限重复由前 k 位给定的有限串。 -/
def repeatW (w : ℕ → Bool) (k i : ℕ) : Bool := w (i % k)

/-- 把长度 k 的串重复 t 次时，常数项和分母所乘的几何和。 -/
def wRepeatFactor (w : ℕ → Bool) (k t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, (2 ^ k) ^ i * (3 ^ wOdd w k) ^ (t - 1 - i)

private theorem w_repeat_append {w : ℕ → Bool} {k : ℕ} (hp : Function.Periodic w k) (t : ℕ) :
    ∀ i < k * t + k, appendW (k * t) w w i = w i := by
  intro i _
  by_cases hi : i < k * t
  · exact appendW_lt hi
  · have hei : i = k * t + (i - k * t) := by omega
    conv_lhs => arg 4; rw [hei]
    rw [appendW_add]
    have hper : w ((i - k * t) + t * k) = w (i - k * t) := by
      rw [← Nat.nsmul_eq_mul]
      exact hp.nsmul t _
    have hindex : (i - k * t) + t * k = i := by rw [Nat.mul_comm t k]; omega
    simpa only [hindex] using hper.symm

/-- 有周期 k 的奇偶串，重复 t 次后的奇数步数为原来 t 倍。 -/
theorem wOdd_repeat {w : ℕ → Bool} {k : ℕ} (hp : Function.Periodic w k) (t : ℕ) :
    wOdd w (k * t) = wOdd w k * t := by
  induction t with
  | zero => simp [wOdd]
  | succ t ih =>
    rw [Nat.mul_succ, ← (w_congr (w_repeat_append hp t)).1, wOdd_append, ih, Nat.mul_succ]

/-- 重复 t 次后的仿射常数项乘上几何和。 -/
theorem wRem_repeat {w : ℕ → Bool} {k : ℕ} (hp : Function.Periodic w k) (t : ℕ) :
    wRem w (k * t) = wRepeatFactor w k t * wRem w k := by
  induction t with
  | zero => simp [wRem, wRepeatFactor]
  | succ t ih =>
    rw [Nat.mul_succ, ← (w_congr (w_repeat_append hp t)).2, wRem_append, ih, pow_mul]
    simp only [wRepeatFactor, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hseries :
        (∑ i ∈ Finset.range t, (2 ^ k) ^ i * (3 ^ wOdd w k) ^ (t - i)) =
          3 ^ wOdd w k * ∑ i ∈ Finset.range t, (2 ^ k) ^ i * (3 ^ wOdd w k) ^ (t - 1 - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show t - i = (t - 1 - i) + 1 by omega, pow_succ]
      ring
    rw [hseries]
    ring

/-- 重复 t 次后的分母乘上与常数项相同的几何和。 -/
theorem wD_repeat {w : ℕ → Bool} {k : ℕ} (hp : Function.Periodic w k) (t : ℕ) :
    wD w (k * t) = (wRepeatFactor w k t : ℤ) * wD w k := by
  unfold wD wRepeatFactor
  rw [wOdd_repeat hp t, pow_mul, pow_mul]
  push_cast
  exact (geom_sum₂_mul _ _ _).symm

/-- 重复串的 G 等于原来的 G 乘上公因子。 -/
theorem wG_repeat {w : ℕ → Bool} {k : ℕ} (hp : Function.Periodic w k) (t : ℕ) :
    wG w (k * t) = wRepeatFactor w k t * wG w k := by
  unfold wG
  rw [wRem_repeat hp t, wD_repeat hp t]
  change Nat.gcd (wRepeatFactor w k t * wRem w k)
    (((wRepeatFactor w k t : ℤ) * wD w k).natAbs) = _
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
  rfl

/-- 至少重复一份时，共同因子为正。 -/
theorem wRepeatFactor_pos (w : ℕ → Bool) (k : ℕ) {t : ℕ} (ht : 0 < t) :
    0 < wRepeatFactor w k t := by
  unfold wRepeatFactor
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.mpr ht, by positivity⟩

end Collatz
