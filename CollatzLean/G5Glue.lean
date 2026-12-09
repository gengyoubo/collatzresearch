import Mathlib
import CollatzLean.G5Fixed3R

/-!
# G5.3：把 G5.1（固定 2^S）与 G5.2（固定 3^R）放到同一条数轴上

参数 s、r 取实数（自然数 S、R 是特例，见 `fs_natCast`、`fr_natCast`、`sc_natCast`、`rc_natCast`）：
  f_s(x) = ln(2^s − 3^x)，定义在 x < S₀ = s·ln2/ln3；
  f_r(x) = ln(2^x − 3^r)，定义在 x > R₀ = r·ln3/ln2；
  S_c = S₀ − Δ(ε)，R_c = R₀ + Δ₂(ε)（Δ、Δ₂ 见 G5.1、G5.2）。

## G5.3.1：分段函数 F₁（S₀ ≤ R₀）

  F₁(x) = s ln2          （x < S_c）
        = ln(2^s − 3^x)  （S_c ≤ x < S₀）
        = 未定义          （S₀ ≤ x ≤ R₀）
        = ln(2^x − 3^r)  （R₀ < x ≤ R_c）
        = x ln2          （x > R_c）

用 `Option ℝ` 表示，`none` 即未定义。与"真函数" T₁（x < S₀ 取 f_s，x > R₀ 取 f_r）比较：
* `F1_eq_none_iff`、`T1_eq_none_iff`：两者都恰好在 [S₀, R₀] 上未定义；
* `F1_approx`：定义处 0 ≤ F₁ − T₁ < ε（两段对数上相等，两段直线上误差在 (0, ε) 内）；
* `F1_at_sc`、`F1_at_rc`：F₁ 在 S_c、R_c 处各有一个大小恰为 ε 的跳跃。

## G5.3.2：F₂（S₀ = R₀ = a，只有一个点未定义）

取 s = a·log₂3、r = a·log₃2（`sOf`、`rOf`），则 S₀ = R₀ = a，F₂ = F₁。
* `F2_eq_none_iff`：F₂(x) 未定义 ⇔ x = a；`F2_approx`：同 F₁。
* 对自然数 S、R ≥ 1，S₀ = R₀ 等价于 S·ln²2 = R·ln²3（`s0_le_r0_iff` 的等号情形），
  即 (log₂3)² = S/R 是有理数。由 Gelfond–Schneider，log₂3 是超越数，所以这不可能；
  这一点**没有**在 Lean 中证明，F₂ 只对实参数有意义。

## G5.3.3：叠加 F₃ = f_s + f_r（R_c < x < S_c）

* `F3_linear`：在共同线性区 R_c < x < S_c 内，0 < (s + x)·ln2 − F₃(x) < 2ε；
* `F3_slope`：共同区内任意两点，|F₃(y) − F₃(x) − (y − x)·ln2| < 2ε；
* `F1_F3_exclusive`：F₁ 需要 S₀ ≤ R₀，F₃ 的共同区需要 R_c < S_c，二者互斥。

通用核心：`log_sub_eq`：b < a 时 ln a − ln(a − b) = gap(ln b − ln a)，gap(u) = −ln(1 − e^u)。

全部无条件。**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz
namespace G5

/-! ## 0. 通用核心：gap(u) = −ln(1 − e^u) -/

/-- gap(u) = −ln(1 − e^u)（u < 0 时为正）。 -/
noncomputable def gap (u : ℝ) : ℝ := -Real.log (1 - Real.exp u)

theorem one_sub_exp_pos_of_neg {u : ℝ} (hu : u < 0) : 0 < 1 - Real.exp u := by
  have := Real.exp_lt_one_iff.mpr hu
  linarith

theorem gap_pos {u : ℝ} (hu : u < 0) : 0 < gap u := by
  unfold gap
  have h2 : 1 - Real.exp u < 1 := by have := Real.exp_pos u; linarith
  have := Real.log_neg (one_sub_exp_pos_of_neg hu) h2
  linarith

/-- gap(u) < ε ⇔ u < ln(1 − e^{−ε})（u < 0）。 -/
theorem gap_lt_iff {u ε : ℝ} (hε : 0 < ε) (hu : u < 0) :
    gap u < ε ↔ u < Real.log (1 - Real.exp (-ε)) := by
  have h1 := one_sub_exp_pos_of_neg hu
  have h2 := one_sub_exp_neg_pos hε
  unfold gap
  rw [Real.lt_log_iff_exp_lt h2]
  constructor
  · intro h
    have h' : -ε < Real.log (1 - Real.exp u) := by linarith
    rw [Real.lt_log_iff_exp_lt h1] at h'
    linarith
  · intro h
    have h' : Real.exp (-ε) < 1 - Real.exp u := by linarith
    rw [← Real.lt_log_iff_exp_lt h1] at h'
    linarith

theorem gap_at {ε : ℝ} (hε : 0 < ε) : gap (Real.log (1 - Real.exp (-ε))) = ε := by
  have h1 : (1 : ℝ) - (1 - Real.exp (-ε)) = Real.exp (-ε) := by ring
  unfold gap
  rw [Real.exp_log (one_sub_exp_neg_pos hε), h1, Real.log_exp, neg_neg]

/-- **核心恒等式**：0 < b < a ⇒ ln a − ln(a − b) = gap(ln b − ln a)。 -/
theorem log_sub_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    Real.log a - Real.log (a - b) = gap (Real.log b - Real.log a) := by
  have he : Real.exp (Real.log b - Real.log a) = b / a := by
    rw [Real.exp_sub, Real.exp_log hb, Real.exp_log ha]
  have h1 : 0 < 1 - b / a := by
    have := (div_lt_one ha).mpr hba
    linarith
  have hab : a - b = a * (1 - b / a) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ ha.ne']
  unfold gap
  rw [he, hab, Real.log_mul ha.ne' h1.ne']
  ring

theorem log_one_sub_exp_neg_neg {ε : ℝ} (hε : 0 < ε) : Real.log (1 - Real.exp (-ε)) < 0 := by
  have h2 : 1 - Real.exp (-ε) < 1 := by have := Real.exp_pos (-ε); linarith
  exact Real.log_neg (one_sub_exp_neg_pos hε) h2

/-! ## 1. 实参数版本的 f_s、f_r -/

/-- f_s(x) = ln(2^s − 3^x)。 -/
noncomputable def fs (s x : ℝ) : ℝ := Real.log ((2 : ℝ) ^ s - (3 : ℝ) ^ x)

/-- f_r(x) = ln(2^x − 3^r)。 -/
noncomputable def fr (r x : ℝ) : ℝ := Real.log ((2 : ℝ) ^ x - (3 : ℝ) ^ r)

/-- S₀ = s·ln2/ln3。 -/
noncomputable def s0 (s : ℝ) : ℝ := s * Real.log 2 / Real.log 3

/-- R₀ = r·ln3/ln2。 -/
noncomputable def r0 (r : ℝ) : ℝ := r * Real.log 3 / Real.log 2

/-- S_c = S₀ − Δ(ε)。 -/
noncomputable def sc (s ε : ℝ) : ℝ := s0 s - Delta ε

/-- R_c = R₀ + Δ₂(ε)。 -/
noncomputable def rc (r ε : ℝ) : ℝ := r0 r + Delta2 ε

theorem log_two_rpow (s : ℝ) : Real.log ((2 : ℝ) ^ s) = s * Real.log 2 :=
  Real.log_rpow (by norm_num) s

theorem log_three_rpow (x : ℝ) : Real.log ((3 : ℝ) ^ x) = x * Real.log 3 :=
  Real.log_rpow (by norm_num) x

theorem s0_mul (s : ℝ) : s0 s * Real.log 3 = s * Real.log 2 := by
  unfold s0
  rw [div_mul_cancel₀ _ log3_pos.ne']

theorem r0_mul (r : ℝ) : r0 r * Real.log 2 = r * Real.log 3 := by
  unfold r0
  rw [div_mul_cancel₀ _ log2_pos.ne']

theorem sc_mul (s ε : ℝ) : sc s ε * Real.log 3 = s * Real.log 2 + Real.log (1 - Real.exp (-ε)) := by
  unfold sc Delta
  rw [sub_mul, s0_mul, div_mul_cancel₀ _ log3_pos.ne']
  ring

theorem rc_mul (r ε : ℝ) : rc r ε * Real.log 2 = r * Real.log 3 - Real.log (1 - Real.exp (-ε)) := by
  unfold rc Delta2
  rw [add_mul, r0_mul, div_mul_cancel₀ _ log2_pos.ne']
  ring

theorem sc_lt_s0 {s ε : ℝ} (hε : 0 < ε) : sc s ε < s0 s := by
  unfold sc
  have := Delta_pos hε
  linarith

theorem r0_lt_rc {r ε : ℝ} (hε : 0 < ε) : r0 r < rc r ε := by
  unfold rc
  have := Delta2_pos hε
  linarith

/-- 把 x < c（c·k = m）换成 x·k < m（k > 0）。 -/
theorem lt_iff_mul_lt {x c k m : ℝ} (hk : 0 < k) (hc : c * k = m) : x < c ↔ x * k < m := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hk
    linarith
  · intro h
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_right h' hk.le
    linarith

theorem lt_s0_iff (s x : ℝ) : x < s0 s ↔ x * Real.log 3 - s * Real.log 2 < 0 := by
  rw [lt_iff_mul_lt log3_pos (s0_mul s)]
  constructor <;> intro h <;> linarith

theorem lt_sc_iff (s ε x : ℝ) :
    x < sc s ε ↔ x * Real.log 3 - s * Real.log 2 < Real.log (1 - Real.exp (-ε)) := by
  rw [lt_iff_mul_lt log3_pos (sc_mul s ε)]
  constructor <;> intro h <;> linarith

theorem r0_lt_iff (r x : ℝ) : r0 r < x ↔ r * Real.log 3 - x * Real.log 2 < 0 := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h log2_pos
    rw [r0_mul] at this
    linarith
  · intro h
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_right h' log2_pos.le
    rw [r0_mul] at this
    linarith

theorem rc_lt_iff (r ε x : ℝ) :
    rc r ε < x ↔ r * Real.log 3 - x * Real.log 2 < Real.log (1 - Real.exp (-ε)) := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h log2_pos
    rw [rc_mul] at this
    linarith
  · intro h
    by_contra h'
    push_neg at h'
    have := mul_le_mul_of_nonneg_right h' log2_pos.le
    rw [rc_mul] at this
    linarith

/-- s·ln2 − f_s(x) = gap(x ln3 − s ln2)（x < S₀）。 -/
theorem fs_gap {s x : ℝ} (hx : x < s0 s) :
    s * Real.log 2 - fs s x = gap (x * Real.log 3 - s * Real.log 2) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hb : (0 : ℝ) < (3 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have hu := (lt_s0_iff s x).mp hx
  have hba : (3 : ℝ) ^ x < (2 : ℝ) ^ s := by
    rw [← Real.log_lt_log_iff hb ha, log_two_rpow, log_three_rpow]
    linarith
  have h := log_sub_eq ha hb hba
  rw [log_two_rpow, log_three_rpow] at h
  unfold fs
  exact h

/-- x·ln2 − f_r(x) = gap(r ln3 − x ln2)（x > R₀）。 -/
theorem fr_gap {r x : ℝ} (hx : r0 r < x) :
    x * Real.log 2 - fr r x = gap (r * Real.log 3 - x * Real.log 2) := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  have hb : (0 : ℝ) < (3 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hu := (r0_lt_iff r x).mp hx
  have hba : (3 : ℝ) ^ r < (2 : ℝ) ^ x := by
    rw [← Real.log_lt_log_iff hb ha, log_two_rpow, log_three_rpow]
    linarith
  have h := log_sub_eq ha hb hba
  rw [log_two_rpow, log_three_rpow] at h
  unfold fr
  exact h

/-- x < S_c ⇒ 0 < s ln2 − f_s(x) < ε。 -/
theorem fs_linear {s ε x : ℝ} (hε : 0 < ε) (hx : x < sc s ε) :
    0 < s * Real.log 2 - fs s x ∧ s * Real.log 2 - fs s x < ε := by
  have hx0 := hx.trans (sc_lt_s0 hε)
  rw [fs_gap hx0]
  have hu0 := (lt_s0_iff s x).mp hx0
  exact ⟨gap_pos hu0, (gap_lt_iff hε hu0).mpr ((lt_sc_iff s ε x).mp hx)⟩

/-- x > R_c ⇒ 0 < x ln2 − f_r(x) < ε。 -/
theorem fr_linear {r ε x : ℝ} (hε : 0 < ε) (hx : rc r ε < x) :
    0 < x * Real.log 2 - fr r x ∧ x * Real.log 2 - fr r x < ε := by
  have hx0 := (r0_lt_rc hε).trans hx
  rw [fr_gap hx0]
  have hu0 := (r0_lt_iff r x).mp hx0
  exact ⟨gap_pos hu0, (gap_lt_iff hε hu0).mpr ((rc_lt_iff r ε x).mp hx)⟩

/-- f_s(S_c) = s ln2 − ε。 -/
theorem fs_at_sc {s ε : ℝ} (hε : 0 < ε) : fs s (sc s ε) = s * Real.log 2 - ε := by
  have h := fs_gap (sc_lt_s0 (s := s) hε)
  have ht : sc s ε * Real.log 3 - s * Real.log 2 = Real.log (1 - Real.exp (-ε)) := by
    rw [sc_mul]; ring
  rw [ht, gap_at hε] at h
  linarith

/-- f_r(R_c) = R_c·ln2 − ε。 -/
theorem fr_at_rc {r ε : ℝ} (hε : 0 < ε) : fr r (rc r ε) = rc r ε * Real.log 2 - ε := by
  have h := fr_gap (r0_lt_rc (r := r) hε)
  have ht : r * Real.log 3 - rc r ε * Real.log 2 = Real.log (1 - Real.exp (-ε)) := by
    rw [rc_mul]; ring
  rw [ht, gap_at hε] at h
  linarith

/-- 自然数参数与 G5.1、G5.2 的定义一致。 -/
theorem fs_natCast (S : ℕ) (x : ℝ) : fs (S : ℝ) x = fS S x := by
  unfold fs fS
  rw [Real.rpow_natCast]

theorem fr_natCast (R : ℕ) (y : ℝ) : fr (R : ℝ) y = gR R y := by
  unfold fr gR
  rw [Real.rpow_natCast]

theorem sc_natCast (S : ℕ) (ε : ℝ) : sc (S : ℝ) ε = xc S ε := rfl

theorem rc_natCast (R : ℕ) (ε : ℝ) : rc (R : ℝ) ε = yc R ε := rfl

/-- S₀ ≤ R₀ ⇔ s·ln²2 ≤ r·ln²3。 -/
theorem s0_le_r0_iff (s r : ℝ) :
    s0 s ≤ r0 r ↔ s * Real.log 2 ^ 2 ≤ r * Real.log 3 ^ 2 := by
  have hk : 0 < Real.log 2 * Real.log 3 := mul_pos log2_pos log3_pos
  have e1 : s0 s * (Real.log 2 * Real.log 3) = s * Real.log 2 ^ 2 := by
    have h := s0_mul s
    linear_combination Real.log 2 * h
  have e2 : r0 r * (Real.log 2 * Real.log 3) = r * Real.log 3 ^ 2 := by
    have h := r0_mul r
    linear_combination Real.log 3 * h
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h hk.le
    linarith
  · intro h
    by_contra h'
    push_neg at h'
    have := mul_lt_mul_of_pos_right h' hk
    linarith

/-! ## 2. G5.3.1：分段函数 F₁ -/

/-- **F₁**（`none` 表示未定义）。 -/
noncomputable def F1 (s r ε x : ℝ) : Option ℝ :=
  if x < sc s ε then some (s * Real.log 2)
  else if x < s0 s then some (fs s x)
  else if x ≤ r0 r then none
  else if x ≤ rc r ε then some (fr r x)
  else some (x * Real.log 2)

/-- 被近似的真函数 T₁：x < S₀ 取 f_s，x > R₀ 取 f_r，其余未定义。 -/
noncomputable def T1 (s r x : ℝ) : Option ℝ :=
  if x < s0 s then some (fs s x)
  else if x ≤ r0 r then none
  else some (fr r x)

theorem T1_eq_none_iff (s r x : ℝ) : T1 s r x = none ↔ s0 s ≤ x ∧ x ≤ r0 r := by
  unfold T1
  by_cases h1 : x < s0 s
  · rw [if_pos h1]
    constructor
    · intro h; exact Option.noConfusion h
    · intro h; exact absurd h.1 (not_le.mpr h1)
  · rw [if_neg h1]
    by_cases h2 : x ≤ r0 r
    · rw [if_pos h2]
      exact ⟨fun _ => ⟨not_lt.mp h1, h2⟩, fun _ => rfl⟩
    · rw [if_neg h2]
      constructor
      · intro h; exact Option.noConfusion h
      · intro h; exact absurd h.2 h2

/-- **F₁ 恰好在 [S₀, R₀] 上未定义**（与 T₁ 相同）。 -/
theorem F1_eq_none_iff {s r ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    F1 s r ε x = none ↔ s0 s ≤ x ∧ x ≤ r0 r := by
  have hsc := sc_lt_s0 (s := s) hε
  have hrc := r0_lt_rc (r := r) hε
  unfold F1
  by_cases h1 : x < sc s ε
  · rw [if_pos h1]
    constructor
    · intro h; exact Option.noConfusion h
    · intro h; exact absurd (h1.trans hsc) (not_lt.mpr h.1)
  · rw [if_neg h1]
    by_cases h2 : x < s0 s
    · rw [if_pos h2]
      constructor
      · intro h; exact Option.noConfusion h
      · intro h; exact absurd h2 (not_lt.mpr h.1)
    · rw [if_neg h2]
      by_cases h3 : x ≤ r0 r
      · rw [if_pos h3]
        exact ⟨fun _ => ⟨not_lt.mp h2, h3⟩, fun _ => rfl⟩
      · rw [if_neg h3]
        by_cases h4 : x ≤ rc r ε
        · rw [if_pos h4]
          constructor
          · intro h; exact Option.noConfusion h
          · intro h; exact absurd h.2 h3
        · rw [if_neg h4]
          constructor
          · intro h; exact Option.noConfusion h
          · intro h; exact absurd h.2 h3

/-- **F₁ 是 T₁ 的 ε–近似**：两者都有定义时 0 ≤ F₁ − T₁ < ε。 -/
theorem F1_approx {s r ε : ℝ} (hε : 0 < ε) {x v w : ℝ}
    (hv : F1 s r ε x = some v) (hw : T1 s r x = some w) : 0 ≤ v - w ∧ v - w < ε := by
  have hsc := sc_lt_s0 (s := s) hε
  by_cases h1 : x < sc s ε
  · have h2 : x < s0 s := h1.trans hsc
    rw [F1, if_pos h1] at hv
    rw [T1, if_pos h2] at hw
    cases hv
    cases hw
    have := fs_linear hε h1
    exact ⟨this.1.le, this.2⟩
  · by_cases h2 : x < s0 s
    · rw [F1, if_neg h1, if_pos h2] at hv
      rw [T1, if_pos h2] at hw
      cases hv
      cases hw
      rw [sub_self]
      exact ⟨le_refl 0, hε⟩
    · by_cases h3 : x ≤ r0 r
      · rw [F1, if_neg h1, if_neg h2, if_pos h3] at hv
        exact Option.noConfusion hv
      · rw [T1, if_neg h2, if_neg h3] at hw
        by_cases h4 : x ≤ rc r ε
        · rw [F1, if_neg h1, if_neg h2, if_neg h3, if_pos h4] at hv
          cases hv
          cases hw
          rw [sub_self]
          exact ⟨le_refl 0, hε⟩
        · rw [F1, if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hv
          cases hv
          cases hw
          have := fr_linear hε (not_le.mp h4)
          exact ⟨this.1.le, this.2⟩

/-- **S_c 处的跳跃**：左侧恒为 s ln2，F₁(S_c) = s ln2 − ε。 -/
theorem F1_at_sc {s r ε : ℝ} (hε : 0 < ε) :
    F1 s r ε (sc s ε) = some (s * Real.log 2 - ε) := by
  have hsc := sc_lt_s0 (s := s) hε
  rw [F1, if_neg (lt_irrefl (sc s ε)), if_pos hsc, fs_at_sc hε]

/-- **R_c 处的跳跃**：F₁(R_c) = R_c·ln2 − ε，右侧为 x ln2（S₀ ≤ R₀）。 -/
theorem F1_at_rc {s r ε : ℝ} (hε : 0 < ε) (hsr : s0 s ≤ r0 r) :
    F1 s r ε (rc r ε) = some (rc r ε * Real.log 2 - ε) := by
  have hsc := sc_lt_s0 (s := s) hε
  have hrc := r0_lt_rc (r := r) hε
  have n1 : ¬ rc r ε < sc s ε := by intro h; linarith
  have n2 : ¬ rc r ε < s0 s := by intro h; linarith
  have n3 : ¬ rc r ε ≤ r0 r := by intro h; linarith
  rw [F1, if_neg n1, if_neg n2, if_neg n3, if_pos (le_refl (rc r ε)), fr_at_rc hε]

/-! ## 3. G5.3.2：F₂（S₀ = R₀ = a） -/

/-- s = a·ln3/ln2（使 S₀ = a）。 -/
noncomputable def sOf (a : ℝ) : ℝ := a * Real.log 3 / Real.log 2

/-- r = a·ln2/ln3（使 R₀ = a）。 -/
noncomputable def rOf (a : ℝ) : ℝ := a * Real.log 2 / Real.log 3

theorem s0_sOf (a : ℝ) : s0 (sOf a) = a := by
  unfold s0 sOf
  rw [div_mul_cancel₀ _ log2_pos.ne', mul_div_cancel_right₀ _ log3_pos.ne']

theorem r0_rOf (a : ℝ) : r0 (rOf a) = a := by
  unfold r0 rOf
  rw [div_mul_cancel₀ _ log3_pos.ne', mul_div_cancel_right₀ _ log2_pos.ne']

/-- **F₂ = F₁(sOf a, rOf a)**。 -/
noncomputable def F2 (a ε x : ℝ) : Option ℝ := F1 (sOf a) (rOf a) ε x

/-- 对应的真函数 T₂。 -/
noncomputable def T2 (a x : ℝ) : Option ℝ := T1 (sOf a) (rOf a) x

/-- **F₂ 只在 x = a 一点未定义**。 -/
theorem F2_eq_none_iff {a ε : ℝ} (hε : 0 < ε) (x : ℝ) : F2 a ε x = none ↔ x = a := by
  unfold F2
  rw [F1_eq_none_iff hε, s0_sOf, r0_rOf]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  · rintro rfl
    exact ⟨le_refl _, le_refl _⟩

theorem F2_approx {a ε : ℝ} (hε : 0 < ε) {x v w : ℝ}
    (hv : F2 a ε x = some v) (hw : T2 a x = some w) : 0 ≤ v - w ∧ v - w < ε :=
  F1_approx hε hv hw

/-! ## 4. G5.3.3：叠加 F₃ = f_s + f_r -/

/-- **F₃(x) = f_s(x) + f_r(x)**。 -/
noncomputable def F3 (s r x : ℝ) : ℝ := fs s x + fr r x

/-- **共同线性区内 F₃ ≈ (s + x)·ln2**：R_c < x < S_c ⇒ 0 < (s + x) ln2 − F₃(x) < 2ε。 -/
theorem F3_linear {s r ε x : ℝ} (hε : 0 < ε) (h1 : rc r ε < x) (h2 : x < sc s ε) :
    0 < (s + x) * Real.log 2 - F3 s r x ∧ (s + x) * Real.log 2 - F3 s r x < 2 * ε := by
  obtain ⟨a1, a2⟩ := fs_linear hε h2
  obtain ⟨b1, b2⟩ := fr_linear hε h1
  unfold F3
  constructor <;> linarith

/-- **共同区内的斜率**：|F₃(y) − F₃(x) − (y − x)·ln2| < 2ε。 -/
theorem F3_slope {s r ε x y : ℝ} (hε : 0 < ε) (hx1 : rc r ε < x) (hx2 : x < sc s ε)
    (hy1 : rc r ε < y) (hy2 : y < sc s ε) :
    |F3 s r y - F3 s r x - (y - x) * Real.log 2| < 2 * ε := by
  obtain ⟨a1, a2⟩ := F3_linear hε hx1 hx2
  obtain ⟨b1, b2⟩ := F3_linear hε hy1 hy2
  rw [abs_lt]
  constructor <;> linarith

/-- 共同区非空 ⇔ R_c < S_c。 -/
theorem common_region_nonempty_iff (s r ε : ℝ) :
    (∃ x, rc r ε < x ∧ x < sc s ε) ↔ rc r ε < sc s ε := by
  constructor
  · rintro ⟨x, h1, h2⟩
    exact h1.trans h2
  · intro h
    exact ⟨(rc r ε + sc s ε) / 2, by linarith, by linarith⟩

/-- **F₁ 与 F₃ 互斥**：S₀ ≤ R₀ 时没有共同线性区。 -/
theorem F1_F3_exclusive {s r ε : ℝ} (hε : 0 < ε) (hsr : s0 s ≤ r0 r) :
    ¬ rc r ε < sc s ε := by
  have hsc := sc_lt_s0 (s := s) hε
  have hrc := r0_lt_rc (r := r) hε
  intro h
  linarith

end G5
end Collatz
