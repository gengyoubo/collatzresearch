import CollatzLean.G2PhaseBand

/-!
# 多相位强制舍入的最小代价

用非负整数记录各边多付的模数个数。二进制数字给出同余类的最小代价。
预算与实际支付均乘以 3^R，避免浮点数与截断减法。
-/

namespace Collatz.G2Height.Rounding

def cost (w : ℕ → Bool) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 3^bit (w i) * cost w e i + 2^i * e i

def Digits (e : ℕ → ℕ) (S : ℕ) : Prop := ∀ i < S, e i ≤ 1

private theorem le_of_close {a b m : ℕ} (he : a ≡ b [MOD m]) (hl : a < b+m) :
    a ≤ b := by
  by_contra! h
  have hd := (Nat.modEq_iff_dvd' h.le).mp he.symm
  have := Nat.le_of_dvd (by omega : 0 < a-b) hd
  omega

/-- 在模 2^S 的同一纤维中，每个二进制表示都比任意非负表示便宜或相等。 -/
theorem binary_min {w : ℕ → Bool} {e g : ℕ → ℕ} {S : ℕ}
    (hd : Digits e S) (he : cost w e S ≡ cost w g S [MOD 2^S]) :
    cost w e S ≤ cost w g S := by
  induction S with
  | zero => simp [cost]
  | succ i ih =>
    have hm := he.of_dvd (pow_dvd_pow (2 : ℕ) (Nat.le_succ i))
    rw [cost, cost] at hm
    have hu : 2^i * e i ≡ 2^i * g i [MOD 2^i] :=
      (dvd_mul_right _ _).modEq_zero_nat.trans (dvd_mul_right _ _).modEq_zero_nat.symm
    have hp : Nat.Coprime (2^i) (3^bit (w i)) := Nat.Coprime.pow _ _ (by norm_num)
    have hprev := ih (fun t ht => hd t (by omega))
      (Nat.ModEq.cancel_left_of_coprime hp (hu.add_right_cancel hm))
    apply le_of_close he
    rw [cost, cost, pow_succ 2 i]
    have h1 := Nat.mul_le_mul_left (3^bit (w i)) hprev
    have h2 := Nat.mul_le_mul_left (2^i) (hd i (by omega))
    have h3 := Nat.zero_le (2^i * g i)
    have h4 : 0 < 2^i := by positivity
    linarith only [h1,h2,h3,h4]

theorem cost_zero (w : ℕ → Bool) (S : ℕ) : cost w (fun _ => 0) S = 0 := by
  induction S with
  | zero => rfl
  | succ i ih => simp [cost,ih]

/-- 全 1 代价等于 2^S - 3^R + 2c。 -/
theorem all_one (w : ℕ → Bool) (S : ℕ) :
    cost w (fun _ => 1) S + 3^wOdd w S = 2^S + 2*wRem w S := by
  induction S with
  | zero => simp [cost,wOdd,wRem]
  | succ i ih =>
    rw [cost, wOdd, wRem, pow_add 3, pow_succ 2 i]
    cases h : w i <;> norm_num [bit] <;> linarith only [ih]

/-- x 是模 M 提升路径，各步额外代价为 M·e_i。 -/
def Path (w : ℕ → Bool) (S M : ℕ) (x e : ℕ → ℕ) : Prop :=
  ∀ i < S, 2*x (i+1) = 3^bit (w i) * x i + bit (w i) + M*e i

theorem Path.total {w : ℕ → Bool} {x e : ℕ → ℕ} {n S M : ℕ}
    (p : Path w S M x e) (h0 : x 0 = n) :
    2^S * x S = 3^wOdd w S * n + wRem w S + M*cost w e S := by
  induction S with
  | zero => simp [cost,wOdd,wRem,h0]
  | succ i ih =>
    have ha := ih (fun j hj => p j (by omega))
    rw [pow_succ 2 i, mul_assoc, p i (by omega), cost, wOdd, wRem, pow_add 3]
    linear_combination 3^bit (w i) * ha

private theorem same_residue {w : ℕ → Bool} {x y e g : ℕ → ℕ} {n S M : ℕ}
    (hm : M ≠ 0) (p : Path w S M x e) (q : Path w S M y g)
    (hx : x 0 = n) (hy : y 0 = n) (he : x S ≡ y S [MOD M]) :
    cost w e S ≡ cost w g S [MOD 2^S] := by
  have hv := he.mul_left' (2^S)
  rw [p.total hx, q.total hy, mul_comm (2^S) M] at hv
  exact Nat.ModEq.mul_left_cancel' hm (Nat.ModEq.add_left_cancel' _ hv)

/-- 在端点同余固定的所有非负路径中，二进制路径终点最小。 -/
theorem endpoint_min {w : ℕ → Bool} {x y e g : ℕ → ℕ} {n S M : ℕ}
    (hm : M ≠ 0) (p : Path w S M x e) (q : Path w S M y g)
    (hx : x 0 = n) (hy : y 0 = n) (he : x S ≡ y S [MOD M]) (hd : Digits e S) :
    x S ≤ y S := by
  have h := binary_min hd (same_residue hm p q hx hy he)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^S)
  rw [p.total hx, q.total hy]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left M h) _

/-- 预算差恰为终点差乘 2^S，这里用加法形式。 -/
theorem Path.budget {w : ℕ → Bool} {x e : ℕ → ℕ} {n S M : ℕ}
    (p : Path w S M x e) (h0 : x 0 = n) (h : 3^wOdd w S < 2^S) :
    wRem w S + M*cost w e S + 2^S*n =
      (2^S-3^wOdd w S)*n + 2^S*x S := by
  rw [Nat.sub_mul, p.total h0]
  have := Nat.mul_le_mul_right n h.le
  omega

/-- 严格超预算时，超额至少有 2^S M。 -/
theorem overshoot_gap {w : ℕ → Bool} {x e : ℕ → ℕ} {n S M : ℕ}
    (p : Path w S M x e) (h0 : x 0 = n) (h : 3^wOdd w S < 2^S)
    (he : x S ≡ n [MOD M]) (hlt : n < x S) :
    (2^S-3^wOdd w S)*n + 2^S*M ≤ wRem w S + M*cost w e S := by
  have hv := (Nat.modEq_iff_dvd' hlt.le).mp he.symm
  have h1 := Nat.le_of_dvd (by omega : 0 < x S - n) hv
  have h2 := Nat.mul_le_mul_left (2^S) (show n + M ≤ x S by omega)
  rw [Nat.mul_add] at h2
  have := p.budget h0 h
  omega

/-- 等预算仍可能多付了一次。真正闭合等价于预算取等且二进制额外代价为零。 -/
theorem closed_iff_exact {w : ℕ → Bool} {x e : ℕ → ℕ} {n S M : ℕ}
    (hm : M ≠ 0) (p : Path w S M x e) (h0 : x 0 = n)
    (h : 3^wOdd w S < 2^S) (he : x S ≡ n [MOD M]) (hd : Digits e S) :
    wRem w S = (2^S-3^wOdd w S)*n ↔ x S = n ∧ cost w e S = 0 := by
  have hb := p.budget h0 h
  constructor
  · intro hc
    obtain ⟨y,hy,hs,hw⟩ := walk_of_closed h hc
    have hq : Path w S M y (fun _ => 0) := by
      intro i hi
      simpa only [mul_zero, add_zero] using hw i hi
    have hle := endpoint_min hm p hq h0 hy (by rwa [hs]) hd
    rw [hs] at hle
    have hlt := Nat.mul_le_mul_left (2^S) hle
    have hz : M*cost w e S = 0 := by omega
    have heq : 2^S * x S = 2^S * n := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) heq, (Nat.mul_eq_zero.mp hz).resolve_left hm⟩
  · rintro ⟨hs,hc⟩
    rw [hs,hc,mul_zero] at hb
    omega

end Collatz.G2Height.Rounding
