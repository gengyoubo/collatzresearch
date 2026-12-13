import CollatzLean.G8TwoSided

/-! # 把商环中的进位同余提升为两段整数轨道

这里不要求形式余数是最小非负代表元。数值下降证书由外部程序检查。
-/

namespace Collatz.G8.Arcs
open Split

/-- 分子与形式余数之差的递推。 -/
theorem difference (w : ℕ → Bool) {S t : ℕ} (ht : t < S)
    {r κ : ℕ → ℤ} (hr : 2*r (t+1) = 3^bit (w t)*r t - κ t*Dz w S) :
    2*((wRem (rotN w S (t+1)) S : ℤ)-r (t+1)) =
      3^bit (w t)*((wRem (rotN w S t) S : ℤ)-r t) + (bit (w t)+κ t)*Dz w S := by
  have h := rot_step w ht
  unfold Dz at *
  linear_combination h - hr

/-- 任取满足指定进位递推且首尾相接的整数形式余数。首位同余推出整圈整数商。 -/
theorem integer_lift (w : ℕ → Bool) {S : ℕ} (hS : 1 ≤ S)
    (hlt : 3^wOdd w S < 2^S) (r κ : ℕ → ℤ)
    (hr : ∀ t < S, 2*r (t+1) = 3^bit (w t)*r t - κ t*Dz w S)
    (hper : r S = r 0) (h0 : Dz w S ∣ (wRem w S : ℤ)-r 0) :
    ∃ q : ℕ → ℤ, q S = q 0 ∧
      (∀ t ≤ S, (wRem (rotN w S t) S : ℤ)-r t = Dz w S * q t) ∧
      ∀ t < S, 2*q (t+1) = 3^bit (w t)*q t + bit (w t) + κ t := by
  let x := fun t => (wRem (rotN w S t) S : ℤ)-r t
  have hc : IsCoprime (Dz w S) 2 := by
    obtain ⟨n,rfl⟩ : ∃ n, S = n+1 := ⟨S-1, by omega⟩
    exact D_coprime_two _ _
  have step (t : ℕ) (ht : t < S) :
      2*x (t+1) = 3^bit (w t)*x t + (bit (w t)+κ t)*Dz w S :=
    difference w ht (r := r) (κ := κ) (hr t ht)
  have dvd (t : ℕ) (ht : t ≤ S) : Dz w S ∣ x t := by
    induction t with
    | zero => exact h0
    | succ t ih =>
      apply hc.dvd_of_dvd_mul_left
      rw [step t ht]
      exact dvd_add (dvd_mul_of_dvd_right (ih (by omega)) _) (dvd_mul_left _ _)
  let q := fun t => x t / Dz w S
  have eq (t : ℕ) (ht : t ≤ S) : x t = Dz w S * q t :=
    (Int.mul_ediv_cancel' (dvd t ht)).symm
  have hd := (Dz_pos w hlt).ne'
  refine ⟨q, ?_, eq, ?_⟩
  · apply mul_left_cancel₀ hd
    rw [← eq S le_rfl, ← eq 0 (by omega)]
    unfold x
    rw [rot_period, rotN, hper]
  · intro t ht
    have h := step t ht
    rw [eq _ ht, eq _ ht.le] at h
    apply mul_left_cancel₀ hd
    linear_combination h

/-- 普通步与两种异常步的所有整数后继。 -/
theorem successors {n y : ℕ} {b : Bool} {k : ℤ}
    (he : 2*(y:ℤ) = 3^bit b*(n:ℤ) + bit b + k)
    (hk : k = 0 ∨ k = -1 ∨ (b = true ∧ (k = 1 ∨ k = 2))) :
    (k = 0 → y = T n) ∧
    (k ≠ 0 → y = (if n%2 = 1 then (n-1)/2 else 3*n/2) ∨
      y = (if n%2 = 1 then (3*n+3)/2 else 3*n/2+1)) := by
  cases b <;> simp [T, bit] at * <;> split_ifs <;> omega

/-- 从最小点出发。若遇到第一处异常之前已有下降，则矛盾。
否则异常后继的普通轨道也必须在第二处异常之前到达较小值。 -/
theorem two_arc_obstruction {m a H : ℕ} {F : ℕ → ℕ} (Q : ℕ → ℕ)
    (hfirst : ∀ i ≤ a, Q i = T^[i] m)
    (hjump : Q (a+1) = F (Q a))
    (hnext : ∀ i ≤ H, Q (a+1+i) = T^[i] (Q (a+1)))
    (hmin : ∀ i, m ≤ Q i)
    (cert : (∃ i ≤ a, T^[i] m < m) ∨ (∃ i ≤ H, T^[i] (F (T^[a] m)) < m)) :
    False := by
  rcases cert with ⟨i,hi,hd⟩ | ⟨i,hi,hd⟩
  · rw [← hfirst i hi] at hd
    exact (not_lt_of_ge (hmin _)) hd
  · rw [← hfirst a le_rfl, ← hjump, ← hnext i hi] at hd
    exact (not_lt_of_ge (hmin _)) hd

end Collatz.G8.Arcs
