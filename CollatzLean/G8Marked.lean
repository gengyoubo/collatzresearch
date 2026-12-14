import CollatzLean.G8Integer

/-! # 整数轨道的局部一次因子。只含初等引理，不引入 abc 或高度假设。 -/
namespace Collatz.G8.Marked

/-- 奇数步取 n，偶数步取 n+1。平移项恒为奇数。 -/
theorem marked_step {n m : ℤ} {a b : Bool}
    (h : 2*m = (if a then 3 else 1)*n + (if a then 1 else 0)) :
    2*(m + (if b then 0 else 1)) =
      (if a then 3 else 1)*(n + (if a then 0 else 1)) +
      (1 + 2*(if a then 1 else 0) - 2*(if b then 1 else 0)) := by
  cases a <;> cases b <;> simp at * <;> omega

/-- 清除 3 的幂分母后，两串的失配强制平移项为奇数。 -/
theorem mismatch {a b : Bool} (h : a ≠ b) (u v : ℕ) :
    (3^u * (if b then 1 else 0) - 3^v * (if a then 1 else 0) : ℤ) % 2 = 1 := by
  have h3 (k : ℕ) : (3:ℤ)^k % 2 = 1 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  cases a <;> cases b <;> simp at * <;> have := h3 u <;> have := h3 v <;> omega

/-- 2^i W_i = a_i W_0 + c_i。若 i 的平移是奇数，则此后的行列式
    a_i c_j - a_j c_i 恰被 2^i 整除而不被 2^(i+1) 整除。 -/
theorem distinct_forms (a c m e : ℕ → ℤ)
    (ha : ∀ j, a (j+1) = m j * a j)
    (hc : ∀ j, c (j+1) = m j * c j + 2^j * e j)
    (hm : ∀ j, m j % 2 = 1)
    {i : ℕ} (hi : a i % 2 = 1) (he : e i % 2 = 1)
    (k : ℕ) : ∃ d : ℤ, d % 2 = 1 ∧
      a i * c (i+k+1) - a (i+k+1) * c i = 2^i * d := by
  have mulOdd {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) : x*y % 2 = 1 := by
    rw [Int.mul_emod, hx, hy]
    decide
  induction k with
  | zero =>
    refine ⟨a i * e i, mulOdd hi he, ?_⟩
    rw [Nat.add_zero, hc, ha]
    ring
  | succ k ih =>
    obtain ⟨d,hd,h⟩ := ih
    let j := i+k+1
    refine ⟨m j*d + 2*(a i * 2^k * e j), ?_, ?_⟩
    · have := mulOdd (hm j) hd
      omega
    · change a i * c (j+1) - a (j+1) * c i = _
      rw [hc, ha, show (2:ℤ)^j = 2^i * 2^k * 2 by rw [show j = i+k+1 by rfl, pow_succ, pow_add]]
      change a i * c j - a j * c i = _ at h
      linear_combination m j * h

/-- 一个因子 b = 1 + 3x 与一阶约化值的奇公共因子只能来自其他因子。
    b | (J + 2xP)，故 b | (3J - 2P)。 -/
theorem derivative_overlap {b x J P d : ℤ} (hb : b = 1+3*x)
    (h : b ∣ J + 2*x*P) (hd : d ∣ b) (hj : d ∣ J) (ho : IsCoprime d 2) :
    d ∣ P := by
  apply ho.dvd_of_dvd_mul_left
  have h1 := dvd_mul_of_dvd_right (dvd_trans hd h) (3:ℤ)
  have h2 := dvd_mul_of_dvd_left hd (2*P)
  have h3 := dvd_mul_of_dvd_right hj (3:ℤ)
  rw [show 2*P = 3*J - (3*(J+2*x*P) - b*(2*P)) by rw [hb]; ring]
  exact dvd_sub h3 (dvd_sub h1 h2)

/-- 连续两个转移，消去中间的奇数点。
    H 是 2^S - Y^R 在 3 处的一个展开系数，U,V,W 是高一阶的三个切口系数。
    u,v 是前两个切口的本阶系数。 -/
theorem three_cut_divisor {a b x y H U V W u v d : ℤ}
    (step : a*y = 3*x+1) (left : a*V = 3*U + u + x*H)
    (right : b*W = 3*V + v + y*H)
    (hU : d ∣ U) (hV : d ∣ V) (hW : d ∣ W)
    (hu : d ∣ u) (hv : d ∣ v) : d ∣ H := by
  have eq : H = a*(b*W-3*V-v)-3*(a*V-3*U-u) := by
    linear_combination -H * step + 3 * left - a * right
  rw [eq]
  exact dvd_sub
    (dvd_mul_of_dvd_right (dvd_sub (dvd_sub (dvd_mul_of_dvd_right hW _)
      (dvd_mul_of_dvd_right hV _)) hv) _)
    (dvd_mul_of_dvd_right (dvd_sub (dvd_sub (dvd_mul_of_dvd_right hV _)
      (dvd_mul_of_dvd_right hU _)) hu) _)

/-- 二阶的三个值就足够，D 为整圈幂差，H = -R * 3^(R-1)。 -/
theorem second_difference {a b x y D H U V W u v : ℤ}
    (step : a*y = 3*x+1) (first : a*v = 3*u+x*D)
    (left : a*V = 3*U + u + x*H) (right : b*W = 3*V + v + y*H) :
    a*b*W - 6*a*V + 9*U = x*D + H := by
  linear_combination H * step + first - 3 * left + a * right

end Collatz.G8.Marked
