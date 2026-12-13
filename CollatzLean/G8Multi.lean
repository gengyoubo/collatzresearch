import CollatzLean.G8Arcs

/-! # G8.1 多次进位的归一化与末项约束 -/
namespace Collatz.G8.Multi

/-- 以第 0 个负进位后的余数为起点。a 是相对权重，u 是进位后的两倍余数。
    对普通步也可使用，此时 k = 0。 -/
theorem telescope (a u k : ℕ → ℝ) (e : ℝ)
    (h0 : a 0 * u 0 = e + 1)
    (step : ∀ i, a (i+1) * u (i+1) = a i * u i - k (i+1) * a (i+1))
    (n : ℕ) :
    a n * u n = e + (1 - ∑ i ∈ Finset.range n, k (i+1) * a (i+1)) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [step, ih, Finset.sum_range_succ]
    ring

/-- E = ε e，η (1 + ε) = ε。末次正进位 j 满足 j (e + E) < (3-j) Y。 -/
theorem last_band {e E ε η j Y H : ℝ} (he : 0 < e) (hε : 0 < ε)
    (hj : 0 < j) (hη : η * (1 + ε) = ε) (hE : E = ε * e)
    (hH : H = Y + E) (hend : j * (e + E) < (3-j) * Y) :
    Y < H ∧ j * H < (j + (3-j) * η) * Y := by
  have hp : 0 < η := pos_of_mul_pos_left (hη.symm ▸ hε : 0 < η * (1 + ε)) (by linarith)
  have heq : η * (e + E) = E := by
    rw [hE]
    linear_combination e * hη
  constructor
  · rw [hH, hE]
    exact lt_add_of_pos_right _ (by positivity)
  · rw [hH]
    linear_combination η * hend - j * heq

/-- 两次负进位的情形。中间端点上界迫使 X > 1 + e。 -/
theorem two_negatives {X Y E e ε : ℝ}
    (he : 0 < e) (hε : ε < 1) (hE : 0 < E) (hsmall : E < ε)
    (hs : E = 1 + X - Y) (hm : e + (1 + X) < 2 * X) :
    1 + e < X ∧ X < Y ∧ Y < 2 * X ∧ 1 - ε < Y - X ∧ Y - X < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- 以最小点为第 0 位。第 4 个异常位置必须落在给定的长度之内。
    若一个周期至多三次，则第 4 个位置至少为一个周期。 -/
theorem fourth_position {a b c d L₀ L₁ L₂ L₃ : ℕ}
    (h₀ : a < L₀) (h₁ : b < a + 1 + L₁) (h₂ : c < b + 1 + L₂)
    (h₃ : d < c + 1 + L₃) : d < L₀ + L₁ + L₂ + L₃ := by
  omega

end Collatz.G8.Multi
