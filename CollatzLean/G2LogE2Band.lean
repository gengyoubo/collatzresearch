import CollatzLean.G2LogE2

/-! # G2：窄带强制每三个时刻至少一个临界点 -/
namespace Collatz.G2LogE2.Orbit
open Finset
noncomputable section
variable {S : ℕ} (o : Orbit S)

def height (β : ℝ) (t : ℕ) := o.count 0 t - β*t
def critical (p q t : ℕ) := o.count t p = q ∧ o.count (t+p) p = q
def narrow (β : ℝ) (p q : ℕ) : Prop :=
  ∃ L W : ℝ, W+2*|(q : ℝ)-β*p| < 1+β ∧
    ∀ t, L ≤ o.height β t ∧ o.height β t ≤ L+W

theorem count_add (t p : ℕ) : o.count 0 (t+p) = o.count 0 t + o.count t p := by
  simp [count, sum_range_add]

theorem count_int (t p : ℕ) : ∃ k : ℤ, o.count t p = k := by
  induction p with
  | zero => exact ⟨0, by simp [count]⟩
  | succ p ih =>
    obtain ⟨k,h⟩ := ih
    have e : o.count t (p+1) = o.count t p + o.w (t+p) := sum_range_succ _ _
    rcases o.bit (t+p) with b|b
    · exact ⟨k, by rw [e,h,b,add_zero]⟩
    · exact ⟨k+1, by rw [e,h,b]; push_cast; rfl⟩

private theorem low {L W β x : ℝ} {d : ℤ} (hd : d ≠ 0)
    (hw : W < 1+β) (a : L ≤ x) (b : x ≤ L+W)
    (c : L ≤ x+d) (e : x+d ≤ L+W) :
    ∃ k : ℤ, L ≤ x+k ∧ x+k < L+β := by
  rcases lt_or_gt_of_ne hd with h|h
  · have : (d : ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
    exact ⟨d,c,by linarith⟩
  · have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    exact ⟨0,by push_cast; linarith,by push_cast; linarith⟩

private theorem rise {L β x y : ℝ} {k : ℤ} (a : x < L+β) (b : L ≤ y)
    (e : y = x + k - β) : x+1-β ≤ y := by
  have h : (0 : ℝ) < k := by linarith
  have hz : 0 < k := by exact_mod_cast h
  have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith

theorem three {β : ℝ} {p q : ℕ} (hw : o.narrow β p q) (hb : 3*β ≤ 2) (t : ℕ) :
    o.critical p q t ∨ o.critical p q (t+1) ∨ o.critical p q (t+2) := by
  obtain ⟨L,W,hW,band⟩ := hw
  let η : ℝ := q-β*p
  let A := L - 2*max η 0
  let B := W + 2*|η|
  have hB : B < 1+β := hW
  have rep (i : ℕ) (hn : ¬o.critical p q i) :
      ∃ k : ℤ, A ≤ o.height β i+k ∧ o.height β i+k < A+β := by
    obtain ⟨m,hm⟩ := o.count_int i p
    obtain ⟨n,hn'⟩ := o.count_int (i+p) p
    have H (j : ℕ) (d : ℝ) (hd : d = 0 ∨ d = η ∨ d = 2*η) :
        A ≤ o.height β j-d ∧ o.height β j-d ≤ A+B := by
      obtain ⟨l,u⟩ := band j
      unfold A B
      rcases le_total η 0 with h|h
      · rw [max_eq_right h, abs_of_nonpos h]
        rcases hd with rfl|rfl|rfl <;> constructor <;> linarith
      · rw [max_eq_left h, abs_of_nonneg h]
        rcases hd with rfl|rfl|rfl <;> constructor <;> linarith
    have a := H i 0 (.inl rfl)
    rw [sub_zero] at a
    by_cases e : m = (q : ℤ)
    · have ne : n - (q : ℤ) ≠ 0 := by
        intro he
        apply hn
        simp [critical, hm, hn', e, sub_eq_zero.mp he]
      have b := H (i+p+p) (2*η) (.inr (.inr rfl))
      have eq : o.height β (i+p+p)-2*η = o.height β i+↑(n-(q : ℤ)) := by
        unfold height η
        rw [o.count_add, o.count_add, hm, hn', e]
        push_cast
        ring
      rw [eq] at b
      exact low ne hB a.1 a.2 b.1 b.2
    · have b := H (i+p) η (.inr (.inl rfl))
      have eq : o.height β (i+p)-η = o.height β i+↑(m-(q : ℤ)) := by
        unfold height η
        rw [o.count_add, hm]
        push_cast
        ring
      rw [eq] at b
      exact low (sub_ne_zero.mpr e) hB a.1 a.2 b.1 b.2
  have step (i : ℕ) (k l : ℤ) (a : o.height β i+k < A+β)
      (b : A ≤ o.height β (i+1)+l) :
      o.height β i+k+1-β ≤ o.height β (i+1)+l := by
    obtain ⟨m,hm⟩ := o.count_int i 1
    apply rise (k := m+l-k) a b
    unfold height
    rw [o.count_add, hm]
    push_cast
    ring
  by_contra h
  simp only [not_or] at h
  obtain ⟨k,a,b⟩ := rep t h.1
  obtain ⟨l,c,d⟩ := rep (t+1) h.2.1
  obtain ⟨m,e,f⟩ := rep (t+2) h.2.2
  have h₁ := step t k l b c
  have h₂ := step (t+1) l m d e
  change o.height β (t+1)+l+1-β ≤ o.height β (t+2)+m at h₂
  linarith

end
end Collatz.G2LogE2.Orbit
