import CollatzLean.G2Join
import CollatzLean.G2NormDot

/-! 三刀同步移到下一块的起点。m 为总和，l 为第三点减第一点。 -/
namespace Collatz.TripleDot.Closure

/-- 只移动第一刀，不约去共同缩放因子。sign 取 1 或 -1。 -/
def track (w : ℕ → Bool) (sign z : ℤ) : ℕ → ℤ
  | 0 => z
  | t+1 => 3^bit (w t) * track w sign z t + sign * bit (w t) * 2^t

theorem track_eq (w : ℕ → Bool) (sign z : ℤ) (t : ℕ) :
    track w sign z t = 3^wOdd w t*z + sign*wRem w t := by
  induction t with
  | zero => simp [track,wOdd,wRem]
  | succ t ih =>
    rw [track,ih,wOdd,wRem,pow_add]
    push_cast
    ring

def Closed (P Q u v w : ℤ) : Prop :=
  ∃ m l₀ l₁ l₂ : ℤ,
    Q*m = P*m + (u+v+w) ∧
    Q*l₁ = P*l₀ + (w-u) ∧
    Q*l₂ = P*l₁ + (u-v) ∧
    Q*l₀ = P*l₂ + (v-w) ∧
    l₀+l₁+l₂ = 0

theorem closed_iff {P Q : ℤ} (hp : IsCoprime (H P Q) P)
    (hh : 0 < H P Q) (hd : P < Q) (u v w : ℤ) :
    Closed P Q u v w ↔ (Q-P) ∣ u+v+w ∧ H P Q ∣ L P Q u v w := by
  constructor
  · rintro ⟨m,l₀,l₁,l₂,hm,h₁,h₂,h₃,_⟩
    refine ⟨⟨m,by linear_combination -hm⟩,l₀,?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd.ne')
    unfold H L
    linear_combination -P^2*h₁ - P*Q*h₂ - Q^2*h₃
  · rintro ⟨⟨m,hm⟩,hl⟩
    obtain ⟨j,k,h₁,h₂⟩ := (lattice_iff hp hh).mp (show H P Q ∣ P*(u-w)+Q*(v-w) from hl)
    refine ⟨m,k,-j,j-k,?_,?_,?_,?_,by ring⟩
    · linear_combination -hm
    · linear_combination h₁
    · linear_combination h₂-h₁
    · linear_combination -h₂

theorem closed_iff_dvd {P Q : ℤ} (hp : IsCoprime (Q^3-P^3) P)
    (h3 : IsCoprime (Q-P) 3) (hh : 0 < H P Q) (hd : P < Q) (u v w : ℤ) :
    Closed P Q u v w ↔ Q^3-P^3 ∣ C P Q u v w := by
  have hf : H P Q ∣ Q^3-P^3 := ⟨Q-P,by unfold H; ring⟩
  exact (closed_iff (hp.of_isCoprime_of_dvd_left hf) hh hd u v w).trans (split hp h3).symm

/-- 三个互异且不被 3 整除的整数无法连续占据三个整数位置。 -/
theorem seven {x y z : ℤ} (hx : ¬ 3 ∣ x) (hy : ¬ 3 ∣ y) (hz : ¬ 3 ∣ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 7 ≤ E x y z := by
  by_contra! he
  have ht : ∀ a b c : ℤ, E a b c < 7 → a-b ≤ 2 ∧ -2 ≤ a-b := by
    intro a b c h
    unfold E at h
    have h2 : (a-b)^2 ≤ 8 := by nlinarith [sq_nonneg (a+b-2*c)]
    constructor <;> nlinarith
  have h1 := ht x y z he
  have h2 := ht y z x (by rw [show E y z x = E x y z by unfold E;ring]; exact he)
  have h3 := ht z x y (by rw [show E z x y = E x y z by unfold E;ring]; exact he)
  omega

theorem energy_bound {P Q x y z : ℤ} (hh : 0 < H P Q)
    (hx : ¬ 3 ∣ x) (hy : ¬ 3 ∣ y) (hz : ¬ 3 ∣ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    7 * H P Q ≤ E (Q*y-P*x) (Q*z-P*y) (Q*x-P*z) := by
  rw [energy,mul_comm 7]
  exact mul_le_mul_of_nonneg_left (seven hx hy hz hxy hxz hyz) hh.le

end Collatz.TripleDot.Closure
