import CollatzLean.Structure
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# G3.A 与 G3.B：「局部特征 + 尺寸特征」型势函数排除不了循环

研究笔记：`research_notes/排除周期的势函数/computation.md`（命题 A）与
`research_notes/排除周期的势函数/propA_generalization.md`（定理 B）。

势函数 Φ(x) = F(x mod 2ᵏ) + G(log x)，增量 ΔΦ(x) = Φ(T x) − Φ(x)。

* **G3.A（命题 A）**：取 G(t) = c·t。若在 [1, N]（N ≥ 2^{k+1}）上 ΔΦ ≥ 0，
  且严格集 S 含有一个 x ≡ −1 或 x ≡ 0 (mod 2^{k+1}) 的点 z ≤ N，
  则 S 上的统一严格量 ε ≤ 0。
* **G3.B（定理 B）**：G 在 [t₀, ∞) 上一致连续，ΔΦ(x) ≥ 0 对一切 x ≥ X₀ 成立，
  则 F 在全部剩余类上取同一个值，且 ΔΦ(x) → 0。所以不存在无限集 S 与 ε > 0
  使 ΔΦ ≥ ε 在 S 上成立（`G3.B_no_uniform`）。

两者都**已证明**（`G3.A_holds`、`G3.B_holds`）。

定理 B 的证明与笔记的路线略有不同：笔记用了定量稠密性引理（引理 B2）和
de Bruijn 图同构（命题 B5）。这里只需要两个目标 +log 2 与 −log(3/2)，
所以只用 Dirichlet 逼近（`Real.exists_int_int_abs_mul_sub_le`）；
「每条边在某个圈上」则用 Terras 双射（`cor_2_3`）直接构造长度 k 的路径。
-/

namespace Collatz

open Real Filter Topology

/-- 势函数 Φ(x) = F(x mod 2ᵏ) + G(log x)。 -/
noncomputable def pot (k : ℕ) (F : ℕ → ℝ) (G : ℝ → ℝ) (x : ℕ) : ℝ :=
  F (x % 2 ^ k) + G (Real.log x)

/-- 增量 ΔΦ(x) = Φ(T x) − Φ(x)。 -/
noncomputable def dpot (k : ℕ) (F : ℕ → ℝ) (G : ℝ → ℝ) (x : ℕ) : ℝ :=
  pot k F G (T x) - pot k F G x

/-- **G3.A（命题 A）**：L_k ⊕ span{log x} 类在 [1, N] 上没有正的统一严格量。 -/
def G3.A : Prop :=
  ∀ (k N : ℕ) (F : ℕ → ℝ) (c ε : ℝ) (S : Set ℕ),
    2 ^ (k + 1) ≤ N →
    (∀ x, 1 ≤ x → x ≤ N → 0 ≤ dpot k F (fun t => c * t) x) →
    (∀ x ∈ S, 1 ≤ x → x ≤ N → ε ≤ dpot k F (fun t => c * t) x) →
    (∃ z ∈ S, 1 ≤ z ∧ z ≤ N ∧
      (z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 ∨ z % 2 ^ (k + 1) = 0)) →
    ε ≤ 0

/-- **G3.B（定理 B）**：F(x mod 2ᵏ) + G(log x)（G 一致连续）若最终单调不减，
则 F 为常数且增量趋于 0。 -/
def G3.B : Prop :=
  ∀ (k X₀ : ℕ) (F : ℕ → ℝ) (G : ℝ → ℝ) (t₀ : ℝ),
    UniformContinuousOn G (Set.Ici t₀) →
    (∀ x, X₀ ≤ x → 0 ≤ dpot k F G x) →
    (∀ r s : ℕ, F (r % 2 ^ k) = F (s % 2 ^ k)) ∧
    Tendsto (dpot k F G) atTop (𝓝 0)

/-! ## 局部增量为零的两类剩余类 -/

/-- x ≡ 0 (mod 2^{k+1})：T x = x/2，且 T x ≡ x (mod 2ᵏ)。 -/
theorem P0_step {k z : ℕ} (h : z % 2 ^ (k + 1) = 0) :
    T z % 2 ^ k = z % 2 ^ k ∧ (T z : ℝ) = z / 2 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have hz : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ]; ring
  have hev : (2 ^ (k + 1) * q) % 2 = 0 := by rw [hz]; exact Nat.mul_mod_right 2 _
  have hT : T (2 ^ (k + 1) * q) = 2 ^ k * q := by
    rw [T_of_even hev, hz, Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h1 : 2 ^ k * q % 2 ^ k = 0 := Nat.mul_mod_right _ _
    have h2 : 2 ^ (k + 1) * q % 2 ^ k = 0 := by
      rw [hz, show 2 * (2 ^ k * q) = 2 ^ k * (2 * q) by ring]
      exact Nat.mul_mod_right _ _
    rw [hT, h1, h2]
  · rw [hT]; push_cast; ring

/-- x ≡ −1 (mod 2^{k+1})：x 为奇数，2·T x = 3x + 1，且 T x ≡ x (mod 2ᵏ)。 -/
theorem Pm1_step {k z : ℕ} (h : z % 2 ^ (k + 1) = 2 ^ (k + 1) - 1) :
    T z % 2 ^ k = z % 2 ^ k ∧ (2 : ℝ) * T z = 3 * z + 1 ∧ z % 2 = 1 := by
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have e1 : 2 ^ (k + 1) * (z / 2 ^ (k + 1)) + (2 ^ (k + 1) - 1) = z := by
    rw [← h]; exact Nat.div_add_mod z _
  have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have e3 : 2 * (2 ^ k * (z / 2 ^ (k + 1) + 1)) =
      2 ^ (k + 1) * (z / 2 ^ (k + 1)) + 2 ^ (k + 1) := by rw [e2]; ring
  have key : z + 1 = 2 * (2 ^ k * (z / 2 ^ (k + 1) + 1)) := by rw [e3]; omega
  generalize z / 2 ^ (k + 1) + 1 = m' at key
  have hodd : z % 2 = 1 := by omega
  have h2T : 2 * T z = 3 * z + 1 := by
    have := two_mul_T z
    rw [hodd, pow_one] at this
    exact this
  refine ⟨?_, by exact_mod_cast h2T, hodd⟩
  have hT1 : T z + 1 = 3 * (2 ^ k * m') := by omega
  -- T z + 1 与 z + 1 都是 2ᵏ 的倍数
  have h1 : (T z + 1) % 2 ^ k = 0 := by
    rw [hT1, show 3 * (2 ^ k * m') = 2 ^ k * (3 * m') by ring]
    exact Nat.mul_mod_right _ _
  have h2 : (z + 1) % 2 ^ k = 0 := by
    rw [key, show 2 * (2 ^ k * m') = 2 ^ k * (2 * m') by ring]
    exact Nat.mul_mod_right _ _
  exact (Nat.ModEq.add_right_cancel' 1 (h1.trans h2.symm : T z + 1 ≡ z + 1 [MOD 2 ^ k]) :
    T z ≡ z [MOD 2 ^ k])

/-! ## log T 的两个公式 -/

theorem log_T_even {n : ℕ} (hn : n % 2 = 0) (hpos : 0 < n) :
    Real.log (T n) = Real.log n - Real.log 2 := by
  have h := two_mul_T n
  rw [hn, pow_zero, one_mul, add_zero] at h
  have hc : (T n : ℝ) = n / 2 := by
    have : (2 : ℝ) * T n = n := by exact_mod_cast h
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hc, Real.log_div hn0 two_ne_zero]

theorem log_T_odd {n : ℕ} (hn : n % 2 = 1) :
    ∃ r, Real.log (T n) = Real.log n + Real.log (3 / 2) + r ∧ 0 ≤ r ∧ r ≤ 1 / n := by
  have hpos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have h := two_mul_T n
  rw [hn, pow_one] at h
  have h2 : (2 : ℝ) * T n = 3 * n + 1 := by exact_mod_cast h
  have hy : (0 : ℝ) ≤ 1 / (3 * n) := by positivity
  have hT : (T n : ℝ) = (3 / 2) * n * (1 + 1 / (3 * n)) := by
    have : (3 / 2 : ℝ) * n * (1 + 1 / (3 * n)) = (3 * n + 1) / 2 := by
      field_simp <;> ring
    rw [this]; linarith
  refine ⟨Real.log (1 + 1 / (3 * n)), ?_, Real.log_nonneg (by linarith), ?_⟩
  · have hA : (3 / 2 : ℝ) * n ≠ 0 := (mul_pos (by norm_num) hpos).ne'
    have hB : (1 : ℝ) + 1 / (3 * n) ≠ 0 := (show (0 : ℝ) < 1 + 1 / (3 * n) by positivity).ne'
    rw [hT, Real.log_mul hA hB, Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) hpos.ne']
    ring
  · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * n) by positivity)
    have h3 : 1 / (3 * (n : ℝ)) ≤ 1 / n := one_div_le_one_div_of_le hpos (by linarith)
    linarith

/-! ## 常数 log(3/2)、log 2 与 Dirichlet 逼近 -/

theorem lam_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)

theorem mu_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem mu_lt_two_lam : Real.log 2 < 2 * Real.log (3 / 2) := by
  have : Real.log ((3 / 2 : ℝ) ^ 2) = 2 * Real.log (3 / 2) := by
    rw [Real.log_pow]; norm_num
  rw [← this]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- 对任意 δ > 0，存在 a, b ∈ ℕ 使 |(a+1)·log(3/2) − (b+1)·log 2| < δ。 -/
theorem approx_lam_mu {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℕ, |((a : ℝ) + 1) * Real.log (3 / 2) - ((b : ℝ) + 1) * Real.log 2| < δ := by
  have hμ := mu_pos
  have hlam := lam_pos
  have h2 := mu_lt_two_lam
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log 2 / δ)
  obtain ⟨j, k, hk0, -, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le (Real.log (3 / 2) / Real.log 2) (Nat.succ_pos n)
  have hξ : Real.log 2 * (Real.log (3 / 2) / Real.log 2) = Real.log (3 / 2) :=
    mul_div_cancel₀ _ hμ.ne'
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have e : (k : ℝ) * Real.log (3 / 2) - j * Real.log 2 =
      Real.log 2 * ((k : ℝ) * (Real.log (3 / 2) / Real.log 2) - j) := by
    calc (k : ℝ) * Real.log (3 / 2) - j * Real.log 2
        = k * (Real.log 2 * (Real.log (3 / 2) / Real.log 2)) - j * Real.log 2 := by rw [hξ]
      _ = Real.log 2 * ((k : ℝ) * (Real.log (3 / 2) / Real.log 2) - j) := by ring
  -- |k·λ − j·μ| ≤ μ/(n+2)
  have hbound : |(k : ℝ) * Real.log (3 / 2) - j * Real.log 2|
      ≤ Real.log 2 * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
    rw [e, abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hjk hμ.le
  have hsmall : Real.log 2 * (1 / (((n + 1 : ℕ) : ℝ) + 1)) < δ := by
    rw [mul_one_div, div_lt_iff₀ hm]
    have := (div_lt_iff₀ hδ).1 hn
    push_cast
    nlinarith
  have hhalf : Real.log 2 * (1 / (((n + 1 : ℕ) : ℝ) + 1)) ≤ Real.log 2 / 2 := by
    rw [mul_one_div]
    refine div_le_div_of_nonneg_left hμ.le (by norm_num) ?_
    push_cast; linarith
  -- k ≥ 1，并且 j ≥ 1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  have hj1 : 1 ≤ j := by
    by_contra hj
    push_neg at hj
    have hj0 : (j : ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    have hge : Real.log (3 / 2) ≤ (k : ℝ) * Real.log (3 / 2) - j * Real.log 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hk1) hlam.le, mul_nonneg (neg_nonneg.2 hj0) hμ.le]
    have := le_abs_self ((k : ℝ) * Real.log (3 / 2) - j * Real.log 2)
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ, k = (a : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, j = (b : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
  refine ⟨a, b, ?_⟩
  have := lt_of_le_of_lt hbound hsmall
  rw [ha, hb] at this
  push_cast at this
  exact this

/-! ## 连锁：从近似单调到近似周期 -/

/-- 沿 +log(3/2) 走 a 步、沿 −log 2 走 b 步，每步误差 e。 -/
theorem chain_steps {G : ℝ → ℝ} {e T0 : ℝ}
    (hup : ∀ t ≥ T0, G t ≤ G (t + Real.log (3 / 2)) + e)
    (hdn : ∀ t ≥ T0, G t ≤ G (t - Real.log 2) + e) :
    ∀ a b : ℕ, ∀ t, T0 + b * Real.log 2 ≤ t →
      G t ≤ G (t + a * Real.log (3 / 2) - b * Real.log 2) + (a + b) * e := by
  have hlam := lam_pos
  have hμ := mu_pos
  have up : ∀ a : ℕ, ∀ t ≥ T0, G t ≤ G (t + a * Real.log (3 / 2)) + a * e := by
    intro a
    induction a with
    | zero => intro t _; simp
    | succ a ih =>
      intro t ht
      have h1 := ih t ht
      have ha : (0 : ℝ) ≤ a * Real.log (3 / 2) :=
        mul_nonneg (Nat.cast_nonneg a) hlam.le
      have h2 := hup (t + a * Real.log (3 / 2)) (by linarith)
      have e1 : t + ((a + 1 : ℕ) : ℝ) * Real.log (3 / 2) =
          t + a * Real.log (3 / 2) + Real.log (3 / 2) := by push_cast; ring
      rw [e1]
      push_cast
      linarith
  have down : ∀ b : ℕ, ∀ t, T0 + b * Real.log 2 ≤ t →
      G t ≤ G (t - b * Real.log 2) + b * e := by
    intro b
    induction b with
    | zero => intro t _; simp
    | succ b ih =>
      intro t ht
      push_cast at ht
      have h1 := ih t (by linarith)
      have hb : (0 : ℝ) ≤ b * Real.log 2 := mul_nonneg (Nat.cast_nonneg b) hμ.le
      have h2 := hdn (t - b * Real.log 2) (by linarith)
      have e1 : t - ((b + 1 : ℕ) : ℝ) * Real.log 2 = t - b * Real.log 2 - Real.log 2 := by
        push_cast; ring
      rw [e1]
      push_cast
      linarith
  intro a b t ht
  have hb : (0 : ℝ) ≤ b * Real.log 2 := mul_nonneg (Nat.cast_nonneg b) hμ.le
  have ha : (0 : ℝ) ≤ a * Real.log (3 / 2) := mul_nonneg (Nat.cast_nonneg a) hlam.le
  have h1 := up a t (by linarith)
  have h2 := down b (t + a * Real.log (3 / 2)) (by linarith)
  linarith

/-- 若 G 一致连续，且沿 +log(3/2)、−log 2 两个方向近似不减（误差可任意小），
则 G 沿这两个方向的增量都趋于 0。 -/
theorem almost_periodic {G : ℝ → ℝ} {t₀ : ℝ} (hU : UniformContinuousOn G (Set.Ici t₀))
    (hP : ∀ e > 0, ∃ T0, ∀ t ≥ T0,
      G t ≤ G (t + Real.log (3 / 2)) + e ∧ G t ≤ G (t - Real.log 2) + e) :
    ∀ ε > 0, ∃ T1, ∀ t ≥ T1,
      |G (t + Real.log (3 / 2)) - G t| < ε ∧ |G (t - Real.log 2) - G t| < ε := by
  intro ε hε
  have hlam := lam_pos
  have hμ := mu_pos
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨δ, hδ, hδU⟩ := hU (ε / 2) (by linarith)
  obtain ⟨a, b, hab⟩ := approx_lam_mu hδ
  obtain ⟨e, he0, hes⟩ := exists_pos_mul_lt (show (0 : ℝ) < ε / 2 by linarith) ((a : ℝ) + b + 1)
  obtain ⟨T0, hT0⟩ := hP e he0
  have hup : ∀ s ≥ T0, G s ≤ G (s + Real.log (3 / 2)) + e := fun s hs => (hT0 s hs).1
  have hdn : ∀ s ≥ T0, G s ≤ G (s - Real.log 2) + e := fun s hs => (hT0 s hs).2
  have hch := chain_steps hup hdn
  have hb0 : (0 : ℝ) ≤ ((b : ℝ) + 1) * Real.log 2 := mul_nonneg (by positivity) hμ.le
  have hab0 : (0 : ℝ) ≤ ((a : ℝ) + b) * e := mul_nonneg (by positivity) he0.le
  refine ⟨max t₀ T0 + ((b : ℝ) + 1) * Real.log 2 + δ, fun t ht => ?_⟩
  have htT0 : T0 ≤ t := by have := le_max_right t₀ T0; linarith
  have htt0 : t₀ + δ ≤ t := by have := le_max_left t₀ T0; linarith
  have htb : T0 + ((b : ℝ) + 1) * Real.log 2 + δ ≤ t := by
    have := le_max_right t₀ T0; linarith
  -- d = (a+1)λ − (b+1)μ，|d| < δ
  set d := ((a : ℝ) + 1) * Real.log (3 / 2) - ((b : ℝ) + 1) * Real.log 2 with hd
  have hdl : -δ < d := by have := neg_abs_le d; linarith
  have hnear : |G (t + d) - G t| < ε / 2 := by
    have := hδU (t + d) (by show t₀ ≤ t + d; linarith) t (by show t₀ ≤ t; linarith)
      (by rw [Real.dist_eq, show t + d - t = d by ring]; exact hab)
    rwa [Real.dist_eq] at this
  rw [abs_lt] at hnear
  constructor
  · -- +λ：G t ≤ G(t+λ) + e，且 G(t+λ) ≤ G(t+d) + (a+b+1)e
    have h1 := hch a (b + 1) (t + Real.log (3 / 2)) (by push_cast; linarith)
    have e2 : t + Real.log (3 / 2) + (a : ℝ) * Real.log (3 / 2) -
        ((b + 1 : ℕ) : ℝ) * Real.log 2 = t + d := by rw [hd]; push_cast; ring
    rw [e2] at h1
    push_cast at h1
    have h2 := hup t htT0
    rw [abs_lt]
    constructor <;> linarith [hnear.1, hnear.2]
  · -- −μ：G t ≤ G(t−μ) + e，且 G(t−μ) ≤ G(t+d) + (a+b+1)e
    have h1 := hch (a + 1) b (t - Real.log 2) (by linarith)
    have e1 : t - Real.log 2 + ((a + 1 : ℕ) : ℝ) * Real.log (3 / 2) -
        (b : ℝ) * Real.log 2 = t + d := by rw [hd]; push_cast; ring
    rw [e1] at h1
    push_cast at h1
    have h2 := hdn t htT0
    rw [abs_lt]
    constructor <;> linarith [hnear.1, hnear.2]

/-! ## 从整数假设到连续的近似单调（引理 B1） -/

/-- 在局部增量为零的点上，假设只剩 G(log x) ≤ G(log T x)。 -/
theorem G_le_of_res {k X₀ : ℕ} {F : ℕ → ℝ} {G : ℝ → ℝ}
    (hH : ∀ x, X₀ ≤ x → 0 ≤ dpot k F G x) {x : ℕ} (hx : X₀ ≤ x)
    (hres : T x % 2 ^ k = x % 2 ^ k) :
    G (Real.log x) ≤ G (Real.log (T x)) := by
  have h := hH x hx
  simp only [dpot, pot] at h
  rw [hres] at h
  linarith

/-- exp t ≤ x ≤ exp t + M ⇒ 0 ≤ log x − t ≤ M / exp t。 -/
theorem log_near {t x M : ℝ} (h1 : exp t ≤ x) (h2 : x ≤ exp t + M) :
    0 ≤ Real.log x - t ∧ Real.log x - t ≤ M / exp t := by
  have hE := exp_pos t
  have hx : 0 < x := lt_of_lt_of_le hE h1
  constructor
  · have := Real.log_le_log hE h1
    rw [Real.log_exp] at this
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hE)
    rw [Real.log_div hx.ne' hE.ne', Real.log_exp, div_sub_one hE.ne'] at h
    have : (x - exp t) / exp t ≤ M / exp t :=
      div_le_div_of_nonneg_right (by linarith) hE.le
    linarith

theorem approx_monotone {k X₀ : ℕ} {F : ℕ → ℝ} {G : ℝ → ℝ} {t₀ : ℝ}
    (hU : UniformContinuousOn G (Set.Ici t₀))
    (hH : ∀ x, X₀ ≤ x → 0 ≤ dpot k F G x) :
    ∀ e > 0, ∃ T0, ∀ t ≥ T0,
      G t ≤ G (t + Real.log (3 / 2)) + e ∧ G t ≤ G (t - Real.log 2) + e := by
  intro e he
  have hlam := lam_pos
  have hμ := mu_pos
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨δ, hδ, hδU⟩ := hU (e / 2) (by linarith)
  have hM1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hMr : (1 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hM1
  set M : ℕ := 2 ^ (k + 1) with hM
  have hMpos : (0 : ℝ) < M := by linarith
  refine ⟨max (t₀ + Real.log 2) (max (X₀ : ℝ) ((2 * M + 1) / δ)), fun t ht => ?_⟩
  have ht1 : t₀ + Real.log 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : (X₀ : ℝ) ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht3 : (2 * (M : ℝ) + 1) / δ ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hE := exp_pos t
  have hexp := Real.add_one_le_exp t
  have hsmall : (2 * (M : ℝ) + 1) / exp t < δ := by
    rw [div_lt_iff₀ hE]
    have := (div_le_iff₀ hδ).1 ht3
    nlinarith [mul_pos hδ (show (0 : ℝ) < exp t - t by linarith)]
  have hsum : (2 * (M : ℝ) + 1) / exp t = 2 * M / exp t + 1 / exp t := add_div _ _ _
  have hinv : (0 : ℝ) < 1 / exp t := by positivity
  -- 取 q = ⌈eᵗ/M⌉，x₀ = M q ∈ P₀，x₁ = M q + (M − 1) ∈ P₋₁
  set q := ⌈exp t / M⌉₊ with hq
  have hq1 : exp t / M ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) < exp t / M + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx0lo : exp t ≤ ((M * q : ℕ) : ℝ) := by
    have := (div_le_iff₀ hMpos).1 hq1
    push_cast; linarith
  have hx0hi : ((M * q : ℕ) : ℝ) ≤ exp t + M := by
    have := (lt_div_iff₀ hMpos).1 (show (q : ℝ) - 1 < exp t / M by linarith)
    push_cast; nlinarith
  have hM1r : (((M - 1 : ℕ)) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
  have hM1n : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hx1lo : exp t ≤ ((M * q + (M - 1) : ℕ) : ℝ) := by
    have : ((M * q + (M - 1) : ℕ) : ℝ) = ((M * q : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) :=
      Nat.cast_add _ _
    rw [this]; linarith
  have hx1hi : ((M * q + (M - 1) : ℕ) : ℝ) ≤ exp t + 2 * M := by
    have : ((M * q + (M - 1) : ℕ) : ℝ) = ((M * q : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) :=
      Nat.cast_add _ _
    rw [this]; linarith
  -- 两点都 ≥ X₀
  have hX0 : ∀ x : ℕ, exp t ≤ (x : ℝ) → X₀ ≤ x := by
    intro x hx
    have : (X₀ : ℝ) ≤ x := by linarith
    exact_mod_cast this
  have hres0 : (M * q) % 2 ^ (k + 1) = 0 := by rw [← hM]; exact Nat.mul_mod_right _ _
  have hres1 : (M * q + (M - 1)) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
    rw [← hM, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  constructor
  · -- P₋₁：G t ≤ G(log x₁) + e/2 ≤ G(log T x₁) + e/2 ≤ G(t + λ) + e
    set x₁ := M * q + (M - 1) with hx₁
    obtain ⟨hr, -, hodd⟩ := Pm1_step hres1
    have hG := G_le_of_res hH (hX0 x₁ hx1lo) hr
    obtain ⟨r, hlogT, hr0, hr1⟩ := log_T_odd hodd
    have hr2 : r ≤ 1 / exp t := le_trans hr1 (one_div_le_one_div_of_le hE hx1lo)
    obtain ⟨hl0, hl1⟩ := log_near hx1lo hx1hi
    have hU1 := hδU t (by show t₀ ≤ t; linarith) (Real.log x₁)
      (by show t₀ ≤ Real.log x₁; linarith)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hU2 := hδU (Real.log (T x₁)) (by show t₀ ≤ Real.log (T x₁); rw [hlogT]; linarith)
      (t + Real.log (3 / 2)) (by show t₀ ≤ t + Real.log (3 / 2); linarith)
      (by rw [Real.dist_eq, abs_lt, hlogT]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hU1 hU2
    linarith [hU1.1, hU1.2, hU2.1, hU2.2]
  · -- P₀：G t ≤ G(log x₀) + e/2 ≤ G(log x₀ − μ) + e/2 ≤ G(t − μ) + e
    set x₀ := M * q with hx₀
    obtain ⟨hr, -⟩ := P0_step hres0
    have hG := G_le_of_res hH (hX0 x₀ hx0lo) hr
    have hx0pos : 0 < x₀ := by
      have : (0 : ℝ) < x₀ := lt_of_lt_of_le hE hx0lo
      exact_mod_cast this
    have hev : x₀ % 2 = 0 := by
      have : 2 ∣ x₀ := by
        rw [hx₀, hM, pow_succ]
        exact Dvd.dvd.mul_right (dvd_mul_left 2 _) _
      omega
    rw [log_T_even hev hx0pos] at hG
    obtain ⟨hl0, hl1⟩ := log_near hx0lo (by linarith : ((x₀ : ℕ) : ℝ) ≤ exp t + 2 * M)
    have hU1 := hδU t (by show t₀ ≤ t; linarith) (Real.log x₀)
      (by show t₀ ≤ Real.log x₀; linarith)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hU2 := hδU (Real.log x₀ - Real.log 2) (by show t₀ ≤ Real.log x₀ - Real.log 2; linarith)
      (t - Real.log 2) (by show t₀ ≤ t - Real.log 2; linarith)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hU1 hU2
    linarith [hU1.1, hU1.2, hU2.1, hU2.2]

/-- ΔG(n) = G(log T n) − G(log n) → 0。 -/
theorem dG_small {k X₀ : ℕ} {F : ℕ → ℝ} {G : ℝ → ℝ} {t₀ : ℝ}
    (hU : UniformContinuousOn G (Set.Ici t₀))
    (hH : ∀ x, X₀ ≤ x → 0 ≤ dpot k F G x) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |G (Real.log (T n)) - G (Real.log n)| < ε := by
  intro ε hε
  have hlam := lam_pos
  have hμ := mu_pos
  obtain ⟨T1, hT1⟩ := almost_periodic hU (approx_monotone hU hH) (ε / 2) (by linarith)
  have hU' := hU
  rw [Metric.uniformContinuousOn_iff] at hU'
  obtain ⟨δ, hδ, hδU⟩ := hU' (ε / 2) (by linarith)
  set L := max (T1 + Real.log 2) t₀
  refine ⟨⌈exp L⌉₊ + ⌈1 / δ⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnL : exp L ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (exp L)
    have h2 : ((⌈exp L⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (show ⌈exp L⌉₊ ≤ n by omega)
    linarith
  have hnδ : 1 / (n : ℝ) < δ := by
    have h1 := Nat.le_ceil (1 / δ)
    have h2 : ((⌈1 / δ⌉₊ : ℕ) : ℝ) + 1 ≤ n := by
      exact_mod_cast (show ⌈1 / δ⌉₊ + 1 ≤ n by omega)
    have h3 : 1 / δ < (n : ℝ) := by linarith
    have h4 := (div_lt_iff₀ hδ).1 h3
    rw [div_lt_iff₀ hnpos]
    linarith
  have hlogL : L ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).2 hnL
  have hL1 : T1 + Real.log 2 ≤ L := le_max_left _ _
  have hL2 : t₀ ≤ L := le_max_right _ _
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · rw [log_T_even hev (by omega)]
    have := (hT1 (Real.log n) (by linarith)).2
    linarith [abs_nonneg (G (Real.log n - Real.log 2) - G (Real.log n))]
  · obtain ⟨r, hlogT, hr0, hr1⟩ := log_T_odd hodd
    rw [hlogT]
    have h1 := (hT1 (Real.log n) (by linarith)).1
    have h2 := hδU (Real.log n + Real.log (3 / 2) + r)
      (by show t₀ ≤ Real.log n + Real.log (3 / 2) + r; linarith)
      (Real.log n + Real.log (3 / 2)) (by show t₀ ≤ Real.log n + Real.log (3 / 2); linarith)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h2
    rw [abs_lt] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## 剩余类图：任意两类之间有长度 k 的路径（Terras） -/

theorem parity_mod_pow (y k i : ℕ) (hi : i < k) : T^[i] (y % 2 ^ k) % 2 = T^[i] y % 2 := by
  have h := terras_parity (y % 2 ^ k) (y / 2 ^ k) k i hi
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem mod_eq_of_parity {a b k : ℕ} (h : ∀ i < k, T^[i] a % 2 = T^[i] b % 2) :
    a % 2 ^ k = b % 2 ^ k :=
  terras_injective (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.mod_lt _ (Nat.two_pow_pos k))
    (fun i hi => by rw [parity_mod_pow a k i hi, parity_mod_pow b k i hi]; exact h i hi)

/-- 任给剩余类 r, s (mod 2ᵏ)，存在 y ≡ r 使 Tᵏ y ≡ s (mod 2ᵏ)。 -/
theorem residue_path (k r s : ℕ) :
    ∃ y, y % 2 ^ k = r % 2 ^ k ∧ T^[k] y % 2 ^ k = s % 2 ^ k := by
  let w : Fin (2 * k) → Fin 2 := fun i =>
    ⟨if (i : ℕ) < k then T^[i] r % 2 else T^[(i : ℕ) - k] s % 2,
      by split_ifs <;> exact Nat.mod_lt _ (by norm_num)⟩
  obtain ⟨y, -, hy⟩ := cor_2_3 (2 * k) w
  have hyv : ∀ i (hi : i < 2 * k),
      T^[i] y % 2 = if i < k then T^[i] r % 2 else T^[i - k] s % 2 :=
    fun i hi => congrArg Fin.val (congrFun hy ⟨i, hi⟩)
  refine ⟨y, mod_eq_of_parity fun i hi => ?_, mod_eq_of_parity fun i hi => ?_⟩
  · rw [hyv i (by omega), if_pos hi]
  · rw [← Function.iterate_add_apply, hyv (i + k) (by omega), if_neg (show ¬ (i + k < k) by omega),
      Nat.add_sub_cancel]

/-! ## 主定理 -/

theorem G3.B_holds : G3.B := by
  intro k X₀ F G t₀ hU hH
  have hG0 := dG_small hU hH
  -- 每条边上 ΔF ≥ 0
  have hmono : ∀ x, F (x % 2 ^ k) ≤ F (T x % 2 ^ k) := by
    intro x
    by_contra hlt
    push_neg at hlt
    obtain ⟨N, hN⟩ := hG0 (F (x % 2 ^ k) - F (T x % 2 ^ k)) (by linarith)
    set y := x + 2 * (2 ^ k * (N + X₀)) with hy
    have hy1 : y % 2 ^ k = x % 2 ^ k := by
      rw [hy, show 2 * (2 ^ k * (N + X₀)) = 2 ^ k * (2 * (N + X₀)) by ring,
        Nat.add_mul_mod_self_left]
    have hy2 : T y % 2 ^ k = T x % 2 ^ k := by
      rw [hy, T_add_two_mul,
        show 3 ^ (x % 2) * (2 ^ k * (N + X₀)) = 2 ^ k * (3 ^ (x % 2) * (N + X₀)) by ring,
        Nat.add_mul_mod_self_left]
    have hbig : N + X₀ ≤ 2 * (2 ^ k * (N + X₀)) := by
      have h1 := Nat.le_mul_of_pos_left (N + X₀) (Nat.two_pow_pos k)
      omega
    have h1 := hH y (by omega)
    have h2 := hN y (by omega)
    simp only [dpot, pot] at h1
    rw [hy1, hy2] at h1
    rw [abs_lt] at h2
    linarith [h2.1, h2.2]
  have hiter : ∀ j x, F (x % 2 ^ k) ≤ F (T^[j] x % 2 ^ k) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact le_trans (ih x) (hmono _)
  have hconst : ∀ r s : ℕ, F (r % 2 ^ k) = F (s % 2 ^ k) := by
    intro r s
    apply le_antisymm
    · obtain ⟨y, hy1, hy2⟩ := residue_path k r s
      rw [← hy1, ← hy2]
      exact hiter k y
    · obtain ⟨y, hy1, hy2⟩ := residue_path k s r
      rw [← hy1, ← hy2]
      exact hiter k y
  refine ⟨hconst, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hG0 ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have e : dpot k F G n = G (Real.log (T n)) - G (Real.log n) := by
    simp only [dpot, pot]
    rw [hconst (T n) n]
    ring
  rw [e]
  exact hN n hn

/-- 定理 B 的推论：不存在无限集 S 与 ε > 0 使 ΔΦ ≥ ε 在 S 上成立。 -/
theorem G3.B_no_uniform {k X₀ : ℕ} {F : ℕ → ℝ} {G : ℝ → ℝ} {t₀ : ℝ}
    (hU : UniformContinuousOn G (Set.Ici t₀))
    (hH : ∀ x, X₀ ≤ x → 0 ≤ dpot k F G x)
    {S : Set ℕ} (hS : S.Infinite) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ x ∈ S, ε ≤ dpot k F G x := by
  intro h
  have ht := (G3.B_holds k X₀ F G t₀ hU hH).2
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht ε hε
  obtain ⟨x, hxS, hxN⟩ := hS.exists_gt N
  have h1 := hN x hxN.le
  rw [Real.dist_eq, sub_zero, abs_lt] at h1
  have h2 := h x hxS
  linarith [h1.2]

theorem G3.A_holds : G3.A := by
  rintro k N F c ε S hN hall hS ⟨z, hzS, hz1, hzN, hz⟩
  have hμ := mu_pos
  have hM2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- 两类点上的增量
  have dP0 : ∀ x, x % 2 ^ (k + 1) = 0 → 0 < x →
      dpot k F (fun t => c * t) x = -(c * Real.log 2) := by
    intro x hx hpos
    obtain ⟨hres, hcast⟩ := P0_step hx
    have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [dpot, pot]
    rw [hres, hcast, Real.log_div hx0 two_ne_zero]
    ring
  have dPm1 : ∀ x, x % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 →
      dpot k F (fun t => c * t) x = c * (Real.log (T x) - Real.log x) ∧
        Real.log x < Real.log (T x) := by
    intro x hx
    obtain ⟨hres, h2T, hodd⟩ := Pm1_step hx
    refine ⟨?_, ?_⟩
    · simp only [dpot, pot]
      rw [hres]
      ring
    · have hpos : (0 : ℝ) < x := by
        have : 0 < x := by omega
        exact_mod_cast this
      exact Real.log_lt_log hpos (by linarith)
  -- x₁ = 2^{k+1} − 1 推出 c ≥ 0
  have hx1 : (2 ^ (k + 1) - 1) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 :=
    Nat.mod_eq_of_lt (by omega)
  obtain ⟨hd1, hlt1⟩ := dPm1 _ hx1
  have hc0 : 0 ≤ c := by
    by_contra h
    push_neg at h
    have h1 := hall (2 ^ (k + 1) - 1) (by omega) (by omega)
    rw [hd1] at h1
    have := mul_neg_of_neg_of_pos h (sub_pos.2 hlt1)
    linarith
  -- x₂ = 2^{k+1} 推出 c ≤ 0
  have hc1 : c ≤ 0 := by
    by_contra h
    push_neg at h
    have h1 := hall (2 ^ (k + 1)) (by omega) hN
    rw [dP0 _ (Nat.mod_self _) (by omega)] at h1
    have := mul_pos h hμ
    linarith
  have hc : c = 0 := le_antisymm hc1 hc0
  have hzε := hS z hzS hz1 hzN
  rcases hz with hz | hz
  · rw [(dPm1 z hz).1, hc, zero_mul] at hzε
    exact hzε
  · rw [dP0 z hz (by omega), hc, zero_mul, neg_zero] at hzε
    exact hzε

end Collatz
