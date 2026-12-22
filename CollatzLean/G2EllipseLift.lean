import CollatzLean.G2Ellipse
import CollatzLean.G2Stage4Logs

/-! 格点方程仅控制切口差，中心坐标还需一次整除。 -/
namespace Collatz.TripleDot.Lift
open Real

def K (P Q u v w : ℤ) := (P+2*Q)*(u-w)-(2*P+Q)*(v-w)

/-- 格点坐标 j=Y-X, k=Z-X。椭圆等式和剩余的整除条件。 -/
theorem coordinates {P Q u v w : ℤ} (hp : IsCoprime (H P Q) P)
    (hh : 0 < H P Q) (hl : H P Q ∣ L P Q u v w) :
    ∃ j k : ℤ, L P Q u v w = H P Q*k ∧ K P Q u v w = H P Q*(2*j-k) ∧
      E u v w = H P Q*(j^2-j*k+k^2) ∧
      4*(j^2-j*k+k^2) = 3*k^2+(2*j-k)^2 ∧
      C P Q u v w = H P Q*(u-Q*j) ∧
      ((Q^3-P^3) ∣ C P Q u v w ↔ (Q-P) ∣ u-Q*j) := by
  obtain ⟨j,k,ha,hb⟩ := (lattice_iff hp hh).mp (show H P Q ∣ P*(u-w)+Q*(v-w) from hl)
  have hu : u = w + (Q*j+P*k) := by omega
  have hv : v = w + (-P*j+(P+Q)*k) := by omega
  have hc : C P Q u v w = H P Q*(u-Q*j) := by rw [hu,hv]; unfold C H; ring
  refine ⟨j,k,?_,?_,?_,by ring,hc,?_⟩
  · rw [hu,hv]; unfold L H; ring
  · rw [hu,hv]; unfold K H; ring
  · rw [hu,hv]; unfold E H; ring
  · rw [hc, show Q^3-P^3 = H P Q*(Q-P) by unfold H; ring]
    constructor
    · rintro ⟨a,ha'⟩
      exact ⟨a,mul_left_cancel₀ hh.ne' (by rw [← mul_assoc,ha'])⟩
    · rintro ⟨a,ha'⟩
      exact ⟨a, by rw [ha',mul_assoc]⟩

/-- 0000111110101111 | 1011011010101101 | 1100101100111011，最低位先读。 -/
def word (i : ℕ) := Nat.testBit 242801840092656 i

set_option maxHeartbeats 0 in
theorem primitive : WordPrimitive word 48 := by
  have h : ∀ q : ℕ, q < 48 → 0 < q → ∃ t < 48, word ((t+q)%48) ≠ word t := by
    decide +kernel
  exact fun q hq hq' => h q hq' hq

theorem regime : 3 < 30 * cycleDefect 48 30 ∧ cycleDefect 48 30 < 1/2 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · apply (mul_lt_mul_iff_left₀ hp).mp
    rw [mul_assoc, cycleDefect_mul_log]
    norm_num
    linarith [log_two_gt_d9,log_three_lt_d9]
  · apply (mul_lt_mul_iff_left₀ hp).mp
    rw [cycleDefect_mul_log]
    norm_num
    linarith [log_two_lt_d9,log_three_gt_d9]

set_option maxRecDepth 10000 in
theorem example48 :
    let u : ℤ := wRem word 16
    let v : ℤ := wRem (fun i => word (i+16)) 16
    let w : ℤ := wRem (fun i => word (i+32)) 16
    let P : ℤ := 3^10
    let Q : ℤ := 2^16
    wOdd word 48 = 30 ∧ wOdd word 16 = 10 ∧ wOdd word 32 = 20 ∧
    C P Q u v w = (wRem word 48 : ℤ) ∧
    L P Q u v w = H P Q*3 ∧ K P Q u v w = H P Q*15 ∧ E u v w = H P Q*63 ∧
    4*(63:ℤ) = 3*3^2+15^2 ∧ (u-Q*9) % (Q-P) = 2385 ∧
    3^30 < (2:ℕ)^48 ∧ ¬ (2^48-3^30) ∣ wRem word 48 := by decide +kernel

end Collatz.TripleDot.Lift
