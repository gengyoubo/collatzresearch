import CollatzLean.G9
import CollatzLean.MechanicalWord

/-! # G9.3：整除 ⇒ 复杂度受限

见 `G9.3.md`。复杂度以同斜率 `R/S` 的机械词 `mechanicalWord S R a` 为基准：

* `PieceMech w S p`：存在逐点截距 `φ`，使 `w` 在 `[0,S)` 上逐点等于机械词，且 `φ`
  在整圈上至多切换 `p` 次。整圈上恰好一次切换不可能，所以段数 = `max 1 (切换数)`；
  门槛 `≥ 1` 时，“段数 ≤ B” 与 “切换数 ≤ B” 相同。
* `MechHamming w S d`：与某个截距的机械词在 `[0,S)` 上至多 `d` 处不同。

`G9_3 κ B` 与 `G9` 同形：存在 `K`，`R > K` 的非平凡整除本原串都有复杂度 `≤ B R`。
`ComplexityFloor κ B` 是反方向的已知型陈述：`R > K` 的整除串复杂度 `> B R`。

本文件证明：
* `G9 → G9_3 κ B`（空真）；`ComplexityFloor κ B → (G9_3 κ B ↔ G9)`；
* 无条件地，`B = 0` 时两种复杂度的下界都成立（机械词只给平凡循环），
  因而 `G9_3 PieceMech 0 ↔ G9`、`G9_3 MechHamming 0 ↔ G9`；
* 每个循环 00 对强制切换相位，固定相位的前缀差偏离常数的次数控制汉明距离。
* 在纸面门槛 `InnerThreshold`（G9-inner 门槛表，未形式化）下，
  主表述 `G9_3 PieceMech sqrt193 ↔ G9`。 -/

namespace Collatz

/-- 截距函数 `φ` 在整圈 `[0,S)` 上的切换次数：比较 `i-1`（循环）与 `i`。 -/
def phaseChanges (S : ℕ) (φ : ℕ → ℕ) : ℕ :=
  ((Finset.range S).filter fun i => φ ((i + S - 1) % S) ≠ φ i).card

/-- 分段复杂度：`w` 在 `[0,S)` 上逐点等于同斜率机械词，截距至多切换 `p` 次。 -/
def PieceMech (w : ℕ → Bool) (S p : ℕ) : Prop :=
  ∃ φ : ℕ → ℕ, (∀ i < S, w i = mechanicalWord S (wOdd w S) (φ i) i) ∧ phaseChanges S φ ≤ p

/-- `w` 与截距 `a` 的同斜率机械词在 `[0,S)` 上的不同位数。 -/
def mechMismatch (w : ℕ → Bool) (S a : ℕ) : ℕ :=
  ((Finset.range S).filter fun i => w i ≠ mechanicalWord S (wOdd w S) a i).card

/-- 汉明复杂度：与某个同斜率机械词至多 `d` 处不同。 -/
def MechHamming (w : ℕ → Bool) (S d : ℕ) : Prop :=
  ∃ a, mechMismatch w S a ≤ d

/-- **G9.3**：`R` 充分大的非平凡整除本原串，复杂度不超过 `B R`。 -/
def G9_3 (κ : (ℕ → Bool) → ℕ → ℕ → Prop) (B : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
    3^wOdd w S < 2^S → K < wOdd w S → (2^S-3^wOdd w S) ∣ wRem w S →
    ∃ k, k ≤ B (wOdd w S) ∧ κ w S k

/-- 复杂度下界：`R` 充分大的整除本原串，任何见证的复杂度都大于 `B R`。 -/
def ComplexityFloor (κ : (ℕ → Bool) → ℕ → ℕ → Prop) (B : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
    3^wOdd w S < 2^S → K < wOdd w S → (2^S-3^wOdd w S) ∣ wRem w S →
    ∀ k, κ w S k → B (wOdd w S) < k

/-- `⌊1.93·⌊√R⌋⌋`，不超过 `1.93√R`。 -/
def sqrt193 (R : ℕ) : ℕ := 193 * Nat.sqrt R / 100

/-- 纸面结果（未形式化）。G9-inner 的门槛表给出 `R ≥ 10^8` 时段数 `> 1.93√R`。 -/
def InnerThreshold : Prop := ComplexityFloor PieceMech sqrt193

namespace G9_3

/-! ### Young 反函数不等式后的代数估计

见 G9.3-young.md。这里只核对从两侧代价到带外点数的步骤，
没有把连续积分或离散排序估计当作已形式化的定理。 -/

/-- 单侧的实数下界。 -/
theorem young_side_real {e p : ℝ} (he : 0 ≤ e) :
    e^2 ≤ 2*(p^2 + (max 0 (e-p))^2) := by
  rcases le_total p e with hp | hp
  · rw [max_eq_right (by linarith : 0 ≤ e-p)]
    nlinarith only [sq_nonneg (2*p-e)]
  · rw [max_eq_left (by linarith : e-p ≤ 0)]
    nlinarith

/-- 两个方向合起来，同时保留越过多层的余项 T。 -/
theorem young_band_energy {V e p n T : ℝ} (he : 0 ≤ e)
    (h : p^2+n^2+(max 0 (e-n))^2+(max 0 (e-p))^2+T ≤ V) :
    e^2+T ≤ V ∧ (p+n)^2+2*T ≤ 2*V := by
  constructor
  · linarith only [h, young_side_real (p := p) he, young_side_real (p := n) he]
  · nlinarith only [h, sq_nonneg (p-n), sq_nonneg (max 0 (e-p)),
      sq_nonneg (max 0 (e-n))]

/-- 单侧整数估计。相邻整数之积非负给出额外的一阶项。 -/
theorem young_side_int {e p : ℤ} (he : 0 ≤ e) :
    e*(e+1) ≤ 2*(p^2 + (max 0 (e-p))*(max 0 (e-p)+1)) := by
  rcases le_total p e with hp | hp
  · rw [max_eq_right (by omega : 0 ≤ e-p)]
    have hh : 0 ≤ (2*p-e)*(2*p-e-1) := by
      by_cases h0 : 2*p ≤ e
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith only [hh]
  · rw [max_eq_left (by omega : e-p ≤ 0)]
    have hh : 0 ≤ e*(e-1) := by
      by_cases h0 : e = 0
      · simp [h0]
      · exact mul_nonneg he (by omega)
    nlinarith

/-- 互质情形的两侧离散估计。 -/
theorem young_band_energy_int {V e p n : ℤ} (he : 0 ≤ e)
    (h : p^2+n^2+(max 0 (e-n))*(max 0 (e-n)+1) +
      (max 0 (e-p))*(max 0 (e-p)+1) ≤ V) : e*(e+1) ≤ V := by
  linarith only [h, young_side_int (p := p) he, young_side_int (p := n) he]

/-! ### 高度带不等式的数值部分

对应 G9.3-band.md 的 (3)、(4)、(6)。这里把步数、窗口覆盖和点的大小界
当作输入，尚未形式化从整除到这些输入的全部过程。 -/

/-- 峰顶出游的往返步数控制高出带上沿的距离。A 已除以 R。 -/
theorem band_peak_bound {A R b u d E J : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hu : A ≤ u) (hd : R*A ≤ b*d)
    (hlen : u+d ≤ E-J+2) :
    A ≤ b/(R+b)*(E-J+2) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < R+b)]
  nlinarith only [hd, mul_le_mul_of_nonneg_left hu hb.le,
    mul_le_mul_of_nonneg_left hlen hb.le]

/-- 带内窗口或全程在带内，或跨过某条出带边。每条边至多影响 k 个起点。 -/
theorem band_window_count (inside clean exits : Finset ℕ) (cross : ℕ → Finset ℕ)
    (k : ℕ) (hclean : clean.card ≤ k+1)
    (hcross : ∀ i ∈ exits, (cross i).card ≤ k)
    (hcover : inside ⊆ clean ∪ exits.biUnion cross) :
    inside.card ≤ 1 + (exits.card+1)*k := by
  have he : (exits.biUnion cross).card ≤ exits.card*k := by
    calc
      _ ≤ ∑ i ∈ exits, (cross i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ exits, k := Finset.sum_le_sum hcross
      _ = _ := by simp
  have hc := (Finset.card_le_card hcover).trans
    (Finset.card_union_le clean (exits.biUnion cross))
  rw [Nat.add_mul, one_mul]
  omega

/-- 消掉出游次数 J 后得到的平方形式。t 表示 b/S。 -/
theorem band_square_bound {S E J k B t : ℝ}
    (ht : 0 < t) (hj : 0 ≤ J)
    (hcount : S-E ≤ 1+(J+1)*k) (hk : k ≤ B+t*(E-J+2)) :
    4*(t*(S+2)+B+1) ≤ (t*(E+3)+B+2)^2 := by
  have h : S-E ≤ 1+(J+1)*(B+t*(E-J+2)) :=
    hcount.trans (add_le_add_right (mul_le_mul_of_nonneg_left hk (by linarith)) _)
  nlinarith only [mul_le_mul_of_nonneg_left h ht.le,
    sq_nonneg ((t*(J+1)+1)-(t*(E-J+2)+B+1))]

/-- 带外点数的显式下界。 -/
theorem band_outside_lower {S E J k B t : ℝ}
    (ht : 0 < t) (hj : 0 ≤ J) (he : 0 ≤ E) (hb : 0 ≤ B)
    (hcount : S-E ≤ 1+(J+1)*k) (hk : k ≤ B+t*(E-J+2)) :
    (2*Real.sqrt (t*(S+2)+B+1)-B-2)/t-3 ≤ E := by
  have hs := band_square_bound ht hj hcount hk
  have hr : Real.sqrt (t*(S+2)+B+1) ≤ (t*(E+3)+B+2)/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [hs]⟩
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  linarith

/-- 计入跨越末位和首位的 00，以第二个 0 的位置为索引。 -/
def zeroPairs (w : ℕ → Bool) (S : ℕ) : ℕ :=
  ((Finset.range S).filter fun i => w ((i + S - 1) % S) = false ∧ w i = false).card

/-- 密度至少一半时，每个 00 的中间都要换截距。 -/
theorem zeroPairs_le {w : ℕ → Bool} {S p : ℕ} (hr : wOdd w S < S)
    (hh : S ≤ 2 * wOdd w S) (hp : PieceMech w S p) : zeroPairs w S ≤ p := by
  obtain ⟨φ, hag, hφ⟩ := hp
  apply le_trans _ hφ
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hmem, hprev, hnow⟩ := Finset.mem_filter.mp hi
  have hiS := Finset.mem_range.mp hmem
  let j := (i + S - 1) % S
  have hj : j < S := Nat.mod_lt _ (by omega)
  refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
  change φ j ≠ φ i
  intro he
  change w j = false at hprev
  rw [hag j hj, he] at hprev
  rw [hag i hiS] at hnow
  have hnext : mechanicalWord S (wOdd w S) (φ i) (j+1) = false := by
    by_cases hz : i = 0
    · have hj0 : j = S-1 := by simp [j, hz, Nat.mod_eq_of_lt (show S-1 < S by omega)]
      rw [hj0, Nat.sub_add_cancel (by omega : 1 ≤ S)]
      rw [hz] at hnow ⊢
      simpa [mechanicalWord, Nat.add_mod] using hnow
    · have hj1 : j = i-1 := by
        dsimp [j]
        rw [show i+S-1 = i-1+S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hj1, Nat.sub_add_cancel (by omega : 1 ≤ i)]
      exact hnow
  let R := wOdd w S
  have h₀ : (j*R + φ i) % S < S-R := by
    simpa only [R, mechanicalWord, decide_eq_false_iff_not, not_le] using hprev
  have h₁ : ((j+1)*R + φ i) % S < S-R := by
    simpa only [R, mechanicalWord, decide_eq_false_iff_not, not_le] using hnext
  change R < S at hr
  change S ≤ 2*R at hh
  rw [show (j+1)*R + φ i = (j*R + φ i)+R by ring, ← Nat.mod_add_mod,
      Nat.mod_eq_of_lt (by omega : (j*R + φ i) % S + R < S)] at h₁
  omega

/-- 若前缀计数差在 S 个切口中只有 E 处偏离给定常数，则汉明距离至多 2E。 -/
theorem hamming_of_prefix_exceptions {w : ℕ → Bool} {S a E : ℕ} (hr : wOdd w S < S)
    (z : ℤ)
    (h : ((Finset.range S).filter fun i =>
      (wOdd w i : ℤ) - wOdd (mechanicalWord S (wOdd w S) a) i ≠ z).card ≤ E) :
    MechHamming w S (2*E) := by
  let v := mechanicalWord S (wOdd w S) a
  let f (i : ℕ) : ℕ := if (wOdd w i : ℤ) - wOdd v i ≠ z then 1 else 0
  have hf : (∑ i ∈ Finset.range S, f i) ≤ E := by
    simpa only [f, v, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] using h
  have hend : f S = f 0 := by
    have he : wOdd v S = wOdd w S := mechanical_word_wOdd hr a
    simp [f, he, wOdd]
  have hs : (∑ i ∈ Finset.range S, f (i+1)) = ∑ i ∈ Finset.range S, f i := by
    have he := Finset.sum_range_succ' f S
    rw [Finset.sum_range_succ, hend] at he
    omega
  refine ⟨a, ?_⟩
  change ((Finset.range S).filter fun i => w i ≠ v i).card ≤ 2*E
  have hcard : ((Finset.range S).filter fun i => w i ≠ v i).card =
      ∑ i ∈ Finset.range S, (if w i ≠ v i then (1 : ℕ) else 0) := by
    rw [← Finset.sum_filter]
    simp
  rw [hcard]
  calc
    _ ≤ ∑ i ∈ Finset.range S, (f i + f (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : w i = v i
      · simp [hi]
      have hbit : bit (w i) ≠ bit (v i) := fun he => hi (bit_inj he)
      by_cases hz : (wOdd w i : ℤ) - wOdd v i = z
      · have hz' : (wOdd w (i+1) : ℤ) - wOdd v (i+1) ≠ z := by
          simp only [wOdd, Nat.cast_add]
          omega
        have hnext : f (i+1) = 1 := by simp [f, hz']
        rw [hnext]
        split <;> omega
      · have hnow : f i = 1 := by simp [f, hz]
        rw [hnow]
        split <;> omega
    _ ≤ 2*E := by rw [Finset.sum_add_distrib, hs]; omega

variable {κ : (ℕ → Bool) → ℕ → ℕ → Prop} {B B' : ℕ → ℕ}

/-- G9 ⇒ G9.3：没有大的非平凡整除串，命题空真。 -/
theorem of_G9 (h : G9) : G9_3 κ B := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun w S hs hw hlt hR hd => absurd hd (hK w S hs hw hlt hR)⟩

/-- 上界与下界夹逼给出 G9。 -/
theorem G9_of (hf : ComplexityFloor κ B) (h : G9_3 κ B) : G9 := by
  obtain ⟨K₁, h₁⟩ := hf
  obtain ⟨K₂, h₂⟩ := h
  refine ⟨max K₁ K₂, fun w S hs hw hlt hR hd => ?_⟩
  obtain ⟨k, hk, hκ⟩ := h₂ w S hs hw hlt (lt_of_le_of_lt (le_max_right _ _) hR) hd
  have hgt := h₁ w S hs hw hlt (lt_of_le_of_lt (le_max_left _ _) hR) hd k hκ
  exact absurd hk (not_le.mpr hgt)

theorem iff_G9 (hf : ComplexityFloor κ B) : G9_3 κ B ↔ G9 := ⟨G9_of hf, of_G9⟩

theorem iff_G3 (hf : ComplexityFloor κ B) : G9_3 κ B ↔ G3 := (iff_G9 hf).trans G9.iff_G3

/-- 门槛放大，G9.3 变弱。 -/
theorem mono (h : G9_3 κ B) (hB : ∀ R, B R ≤ B' R) : G9_3 κ B' := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun w S hs hw hlt hR hd => ?_⟩
  obtain ⟨k, hk, hκ⟩ := hK w S hs hw hlt hR hd
  exact ⟨k, hk.trans (hB _), hκ⟩

/-- 门槛缩小，下界变弱。 -/
theorem floor_anti (h : ComplexityFloor κ B') (hB : ∀ R, B R ≤ B' R) :
    ComplexityFloor κ B := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun w S hs hw hlt hR hd k hκ =>
    lt_of_le_of_lt (hB _) (hK w S hs hw hlt hR hd k hκ)⟩

/-- 在 `[0,S)` 上逐点等于单个同斜率机械词的非平凡本原串不能整除。 -/
theorem mechanical_agree_excluded {w : ℕ → Bool} {S a : ℕ} (hS : 1 ≤ S)
    (hw : WordPrimitive w S) (hlt : 3^wOdd w S < 2^S) (hR : 1 < wOdd w S)
    (hd : (2^S-3^wOdd w S) ∣ wRem w S)
    (hag : ∀ i < S, w i = mechanicalWord S (wOdd w S) a i) : False := by
  have hRS : wOdd w S < S := by
    by_contra! h
    have h1 : 2^S ≤ 2^wOdd w S := Nat.pow_le_pow_right (by decide) h
    have h2 : 2^wOdd w S ≤ 3^wOdd w S := Nat.pow_le_pow_left (by decide) _
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  have hc := w_congr hag
  have hmo : wOdd (mechanicalWord S (wOdd w S) a) S = wOdd w S := mechanical_word_wOdd hRS a
  have hcast : ((2^S - 3^wOdd w S : ℕ) : ℤ) = wD (mechanicalWord S (wOdd w S) a) S := by
    rw [Int.natCast_sub hlt.le]
    simp [wD, hmo]
  have hD : 0 < wD (mechanicalWord S (wOdd w S) a) S := by
    rw [← hcast]
    exact_mod_cast Nat.sub_pos_of_lt hlt
  have hdiv : wD (mechanicalWord S (wOdd w S) a) S ∣
      (wRem (mechanicalWord S (wOdd w S) a) S : ℤ) := by
    rw [← hcast, ← hc.2]
    exact Int.natCast_dvd_natCast.mpr hd
  have ht : (wRem (mechanicalWord S (wOdd w S) a) S : ℤ) = wD (mechanicalWord S (wOdd w S) a) S ∨
      (wRem (mechanicalWord S (wOdd w S) a) S : ℤ) =
        2 * wD (mechanicalWord S (wOdd w S) a) S :=
    mechanical_word_only_trivial (by omega) hRS a hD hdiv
  have hq := G9.large_quotient hS hw hlt hR hd
  have hpos : 0 < 2^S - 3^wOdd w S := Nat.sub_pos_of_lt hlt
  unfold G8.quotient at hq
  rw [← hcast, ← hc.2] at ht
  rcases ht with ht | ht
  · have he : wRem w S = 2^S - 3^wOdd w S := by exact_mod_cast ht
    rw [he, Nat.div_self hpos] at hq
    omega
  · have he : wRem w S = 2 * (2^S - 3^wOdd w S) := by exact_mod_cast ht
    rw [he, Nat.mul_div_cancel 2 hpos] at hq
    omega

/-- 切换次数为 0 时截距在 `[0,S)` 上为常数。 -/
theorem phase_const_of_changes_zero {S : ℕ} {φ : ℕ → ℕ} (h : phaseChanges S φ = 0) :
    ∀ i < S, φ i = φ 0 := by
  have hall : ∀ i < S, φ ((i + S - 1) % S) = φ i := by
    intro i hi
    unfold phaseChanges at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    by_contra hne
    exact h (Finset.mem_range.mpr hi) hne
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h1 := hall (i + 1) hi
    have h2 : (i + 1 + S - 1) % S = i := by
      rw [show i + 1 + S - 1 = i + S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2] at h1
    rw [← h1]
    exact ih (by omega)

/-- 无条件：`R > 1` 的整除本原串至少有一次截距切换（不是单个机械词）。 -/
theorem floor_pieceMech_zero : ComplexityFloor PieceMech (fun _ => 0) := by
  refine ⟨1, fun w S hS hw hlt hR hd k hk' => ?_⟩
  obtain ⟨φ, hag, hk⟩ := hk'
  show 0 < k
  by_contra! h0
  have hz : phaseChanges S φ = 0 := by omega
  have hc := phase_const_of_changes_zero hz
  exact mechanical_agree_excluded hS hw hlt hR hd (a := φ 0)
    (fun i hi => (hag i hi).trans (by rw [hc i hi]))

/-- 无条件：`R > 1` 的整除本原串与每个同斜率机械词至少有一处不同。 -/
theorem floor_mechHamming_zero : ComplexityFloor MechHamming (fun _ => 0) := by
  refine ⟨1, fun w S hS hw hlt hR hd k hk' => ?_⟩
  obtain ⟨a, ha⟩ := hk'
  show 0 < k
  by_contra! h0
  have hz : mechMismatch w S a = 0 := by omega
  unfold mechMismatch at hz
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
  exact mechanical_agree_excluded hS hw hlt hR hd (a := a)
    (fun i hi => by
      by_contra hne
      exact hz (Finset.mem_range.mpr hi) hne)

/-- 无条件的最弱实例：“大的整除串都是单个机械词” ⇔ G9。 -/
theorem pieceMech_zero_iff : G9_3 PieceMech (fun _ => 0) ↔ G9 :=
  iff_G9 floor_pieceMech_zero

theorem mechHamming_zero_iff : G9_3 MechHamming (fun _ => 0) ↔ G9 :=
  iff_G9 floor_mechHamming_zero

/-- 主表述：在纸面门槛下，`G9.3`（段数 ≤ 1.93√R）⇔ G9 ⇔ G3。 -/
theorem main_iff (h : InnerThreshold) : G9_3 PieceMech sqrt193 ↔ G9 := iff_G9 h

theorem main_iff_G3 (h : InnerThreshold) : G9_3 PieceMech sqrt193 ↔ G3 := iff_G3 h

end G9_3
end Collatz
