import CollatzLean.G2Constant

/-! 三块内积。P=3^r，Q=2^s。块长与重量的变化由各边界的 2、3 幂吸收。 -/
namespace Collatz.TripleDot

def H (P Q : ℤ) := P^2 + P*Q + Q^2
def L (P Q u v w : ℤ) := P*(u-w) + Q*(v-w)
def C (P Q u v w : ℤ) := P^2*u + P*Q*v + Q^2*w
def E (u v w : ℤ) := u^2 + v^2 + w^2 - u*v - v*w - w*u

/-- 三个原块的乘子分别是 pᵢ/qᵢ，常数是 cᵢ/qᵢ。
aᵢ,bᵢ 分别为边界缩放的 2 幂和 3 幂。 -/
theorem normalize (P Q p₁ p₂ q₀ q₁ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℤ)
    (h₀ : a₀*q₀ = Q*a₁) (h₁ : a₁*q₁ = Q*a₂)
    (g₁ : b₂*p₁ = P*b₁) (g₂ : b₀*p₂ = P*b₂) :
    a₀*b₀*(p₂*p₁*c₀ + p₂*q₀*c₁ + q₀*q₁*c₂) =
      C P Q (a₀*b₁*c₀) (a₁*b₂*c₁) (a₂*b₀*c₂) := by
  unfold C
  linear_combination
    (b₀*p₂*c₁ + b₀*q₁*c₂)*h₀ + Q*b₀*c₂*h₁ +
    a₀*P*c₀*g₁ + (a₀*p₁*c₀ + Q*a₁*c₁)*g₂

theorem split {P Q u v w : ℤ} (hp : IsCoprime (Q^3-P^3) P)
    (h3 : IsCoprime (Q-P) 3) :
    (Q^3-P^3) ∣ C P Q u v w ↔
    (Q-P) ∣ (u+v+w) ∧ H P Q ∣ L P Q u v w := by
  have fact : Q^3-P^3 = (Q-P)*H P Q := by unfold H; ring
  rw [fact] at hp ⊢
  have hdp := hp.of_isCoprime_of_dvd_left (dvd_mul_right (Q-P) (H P Q))
  have hhp := hp.of_isCoprime_of_dvd_left (dvd_mul_left (H P Q) (Q-P))
  have cop : IsCoprime (Q-P) (H P Q) := by
    rw [show H P Q = 3*P^2 + (Q-P)*(Q+2*P) by unfold H; ring]
    exact (h3.mul_right hdp.pow_right).add_mul_left_right _
  have hd : (Q-P) ∣ C P Q u v w ↔ (Q-P) ∣ (u+v+w) := by
    rw [show C P Q u v w = P^2*(u+v+w) + (Q-P)*(P*v+(Q+P)*w) by unfold C; ring,
      dvd_add_left (dvd_mul_right _ _)]
    exact ⟨hdp.pow_right.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  have hh : H P Q ∣ C P Q u v w ↔ H P Q ∣ L P Q u v w := by
    rw [show C P Q u v w = P*L P Q u v w + H P Q*w by unfold C L H; ring,
      dvd_add_left (dvd_mul_right _ _)]
    exact ⟨hhp.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  rw [← hd, ← hh]
  exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
    fun h => cop.mul_dvd h.1 h.2⟩

/-- 只需提供缩放后分子的恒等式。缩放本身不改变整除。 -/
theorem split_scaled (s r i j : ℕ) (c u v w : ℤ)
    (he : 2^i*3^j*c = C (3^(r+1)) (2^(s+1)) u v w) :
    let P : ℤ := 3^(r+1)
    let Q : ℤ := 2^(s+1)
    (Q^3-P^3) ∣ c ↔ (Q-P) ∣ u+v+w ∧ H P Q ∣ L P Q u v w := by
  dsimp only
  have h2 : IsCoprime (((2:ℤ)^(s+1))^3 - (3^(r+1))^3) 2 := by
    rw [← pow_mul, ← pow_mul, show (s+1)*3 = (3*s+2)+1 by omega]
    exact D_coprime_two _ _
  have h3 : IsCoprime (((2:ℤ)^(s+1))^3 - (3^(r+1))^3) 3 := by
    rw [← pow_mul, ← pow_mul, show (r+1)*3 = (3*r+2)+1 by omega]
    exact D_coprime_three _ _
  rw [← split h3.pow_right (D_coprime_three _ _), ← he]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,
    (h2.pow_right.mul_right h3.pow_right).dvd_of_dvd_mul_left⟩

theorem contrast (P Q x y z : ℤ) :
    L P Q (Q*y-P*x) (Q*z-P*y) (Q*x-P*z) = H P Q*(z-x) := by
  unfold L H
  ring

theorem energy (P Q x y z : ℤ) :
    E (Q*y-P*x) (Q*z-P*y) (Q*x-P*z) = H P Q * E x y z := by
  unfold E H
  ring

theorem necessary_energy (P Q u v w : ℤ) (hc : IsCoprime (H P Q) P)
    (hl : H P Q ∣ L P Q u v w) : H P Q ∣ E u v w := by
  apply (hc.pow_right (n := 2)).dvd_of_dvd_mul_left
  rw [show P^2*E u v w =
      L P Q u v w * (P*(u-w)-(P+Q)*(v-w)) + H P Q*(v-w)^2 by unfold E L H; ring]
  exact dvd_add (dvd_mul_of_dvd_left hl _) (dvd_mul_right _ _)

/-- 直接接到 5G ≤ D，不需假定三个块长度或重量相等。 -/
theorem five_gcd (s r i j : ℕ) (c : ℕ) (u v w : ℤ)
    (hd : 3^((r+1)*3) < 2^((s+1)*3))
    (he : 2^i*3^j*(c:ℤ) = C (3^(r+1)) (2^(s+1)) u v w) :
    let P : ℤ := 3^(r+1)
    let Q : ℤ := 2^(s+1)
    let D : ℕ := 2^((s+1)*3) - 3^((r+1)*3)
    5 * Nat.gcd c D ≤ D ↔ ¬ ((Q-P) ∣ u+v+w ∧ H P Q ∣ L P Q u v w) := by
  dsimp only
  rw [five_gcd_iff_not_dvd (Nat.sub_pos_of_lt hd) (powGap_coprime_six (by omega) (by omega) hd),
      ← Int.natCast_dvd_natCast, Nat.cast_sub hd.le, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, pow_mul, pow_mul]
  exact not_congr (split_scaled s r i j c u v w he)

/-- 能量判据有假阳性。 -/
theorem energy_example :
    (5:ℤ) ∣ 152+66+157 ∧ H 27 32 ∣ E 152 66 157 ∧ ¬ H 27 32 ∣ L 27 32 152 66 157 := by
  decide +kernel

end Collatz.TripleDot
