import CollatzLean.G2Restricted

/-!
共享路径图的局部排除。先对任意连续中段证明两端必须有相容整数，
再给出保留真路径的同步删除原则。
-/
namespace Collatz.BoolPoly

def BridgeHit (i d k y z a t b A B L U C D : ℕ) : Prop :=
  ∃ x v : ℕ, ¬ 3 ∣ x ∧ ¬ 3 ∣ v ∧
    3^a*y+A ≤ 2^i*x ∧ 2^i*x ≤ 3^a*y+B ∧
    3^t*x+L ≤ 2^d*v ∧ 2^d*v ≤ 3^t*x+U ∧
    3^b*v+C ≤ 2^k*z ∧ 2^k*z ≤ 3^b*v+D

theorem bridge_hit_of_exact (p m q : ℕ → Bool) (i d k y z A B L U C D : ℕ)
    (hy : ¬ 3 ∣ y)
    (hp : A ≤ wRem p i ∧ wRem p i ≤ B)
    (hm : L ≤ wRem m d ∧ wRem m d ≤ U)
    (hq : C ≤ wRem q k ∧ wRem q k ≤ D)
    (he : wAff (appendW i p (appendW d m q)) y (i+(d+k)) = 2^(i+(d+k))*z) :
    BridgeHit i d k y z (wOdd p i) (wOdd m d) (wOdd q k) A B L U C D := by
  obtain ⟨x,hx,ht⟩ := cut_height p (appendW d m q) i (d+k) y z he
  obtain ⟨v,hv,hz⟩ := cut_height m q d k x z ht
  have ux : ¬ 3 ∣ x := by
    intro h
    apply aff_unit hy p i
    rw [hx]
    exact dvd_mul_of_dvd_right h _
  have uv : ¬ 3 ∣ v := by
    intro h
    apply aff_unit ux m d
    rw [hv]
    exact dvd_mul_of_dvd_right h _
  refine ⟨x,v,ux,uv,?_⟩
  rw [← hx, ← hv, ← hz]
  unfold wAff
  exact ⟨Nat.add_le_add_left hp.1 _, Nat.add_le_add_left hp.2 _,
    Nat.add_le_add_left hm.1 _, Nat.add_le_add_left hm.2 _,
    Nat.add_le_add_left hq.1 _, Nat.add_le_add_left hq.2 _⟩

/-- 一位边的相容整数必有该边的奇偶性。 -/
theorem one_edge_parity (b : Bool) (x v : ℕ)
    (he : 3^bit b*x + bit b = 2*v) : x % 2 = bit b := by
  cases b <;> simp [bit] at he ⊢ <;> omega

/-- 任意轮删边只要保留每条真解的路径，图为空就排除全部真解。
    alive t e 表示第 t 轮后仍保留的边，route w 给出字经过的边。 -/
theorem prune_no_path {Word Edge : Type} (root : Word → Prop)
    (route : Word → List Edge) (alive : ℕ → Edge → Prop)
    (init : ∀ w, root w → ∀ e ∈ route w, alive 0 e)
    (step : ∀ t w, root w → (∀ e ∈ route w, alive t e) → ∀ e ∈ route w, alive (t+1) e)
    (n : ℕ) (empty : ¬ ∃ w, ∀ e ∈ route w, alive n e) :
    ¬ ∃ w, root w := by
  rintro ⟨w,hw⟩
  apply empty
  refine ⟨w, ?_⟩
  clear empty
  induction n with
  | zero => exact init w hw
  | succ t ih => exact step t w hw ih

end Collatz.BoolPoly
