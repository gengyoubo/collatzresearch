import CollatzLean.WordCycles
import CollatzLean.CycleMin
import CollatzLean.OddStepSeries

/-!
# G3.1：用「对数体积」式的局部—整体框架表述 G3

（Lean 的模块名里不能有点，所以文件名写成 `G3_1`。）

思路参照 IUT 里对数体积的用法：一个量 = 各个素位局部贡献之和，用两种方式算同一个量，再比较。
搬到循环上：

* **实位（大小）**：非平凡循环满足 3^R < 2^S（`cycle_pow_lt`）。它不含 1、2，所有元素 ≥ 3
  （`cycle_ge_three`），由 `cycle_min_bound` 取 m = 3 得到 2^S·3^R ≤ 10^R（`cycle_cone`），
  即 S ≤ log₂(10/3)·R ≈ 1.737·R。这些都已证。
  平凡循环 1 → 2 → 1 在每个素位上都是真解，只有实位能把它排除。
  **锥不能放宽到 S ≤ 2R**：数值（`g3_1/main_term.py`）显示，在 S ≤ 2R 的锥里，R ≈ S/2 附近每个 S
  贡献的主项之和约为 1/2，随机模型预测的循环个数 Σ 主项/S 发散；在 10^R 锥里它收敛。
* **素位 2、3**：c 是奇数且 3 ∤ c，D 也是，没有贡献。
* **素位 p ∣ D**：要求 v_p(c) ≥ v_p(D)。若把串当成随机的，局部密度是 p^(−v_p(D))，
  乘起来正好是 1/D（`localDensity_eq`，已证）。
* **主项**：#串 × ∏ 局部密度 = #串 / D。#串 = C(S, R)（这个等式没有写进 Lean）。
  在 10^R 锥里，max_R log₂ 主项 ≈ −0.017·S（锥的边缘 R/S ≈ 0.576 处熵最大）；
  锥越窄（m 越大），斜率越接近 H(1/log₂3) − 1 ≈ −0.05。主项 ≥ 1 的只有
  (S, R) = (5, 3)、(8, 5)、(16, 10)、(27, 17)、(46, 29)，都在 log₂3 的渐近分数附近；
  S > 46 时主项都 < 1，最接近 1 的是 (65, 41)，约 0.95（这些都是数值，没有写进 Lean）。
* **误差 E(S, R)**：实际解数与主项之差。它对应 IUT 里 Ind1–Ind3 带来的体积放大。

本文件证明的是：

* `card_sols_ge`：解按旋转成组出现，一个非平凡循环给出 S 个不同的解。
* `G3_of_localGlobal`：局部—整体原理（误差 E）+ 余量（R 足够大时主项 + E < S）⇒ G3。
* `localGlobal_of_G3`：反过来，G3 ⇒ 存在这样的 E（取 E = 实际解数 − 主项）。
* `card_sols_eq_mul_card_cycleMinima`：解数等于周期乘以循环最小值的个数。
* `card_sols_eq_zero_of_steps_le_1000`：有限轨道筛查在内核中验证了 S ≤ 1000 的全部参数。
* `G3_iff_localGlobal`：两者合起来。也就是说，**「误差 < S − 主项」与 G3 等价**：
  阈值放宽到 S 以后，主项在锥里处处远小于 S（数值上主项/S ≤ 0.54），
  但误差仍要在模 D（D > #串）的尺度上控制，任何靠平均得到的误差估计都远大于 S。
  框架把困难全部集中到误差项上，但没有让它变小。

「本原」的说明：解集要求 x = c/D 在 T 下的最小周期就是 S。否则把一个非平凡循环绕 t 圈，
在 (tS, tR) 处也会出现解（类似平凡循环那样的结构性解），局部—整体原理不能指望对它们成立。
（最小周期为 S ⇔ 串是本原的；这个等价没有写进 Lean。）
-/

namespace Collatz.G3_1

open Finset

/-! ## 有限串 -/

/-- 把长度 S 的有限串延拓成 ℕ → Bool（第 S 位以后补 false）。 -/
def extW {S : ℕ} (w : Fin S → Bool) : ℕ → Bool := fun i => if h : i < S then w ⟨i, h⟩ else false

/-- n 的轨道前 k 步的奇偶串。 -/
def cycWord (n k : ℕ) : Fin k → Bool := fun i => trajWord n i

theorem extW_cycWord {n k i : ℕ} (hi : i < k) : extW (cycWord n k) i = trajWord n i := by
  simp only [extW, dif_pos hi, cycWord, Fin.val_mk]

/-- `wOdd` 只依赖前 k 位。 -/
theorem wOdd_congr {w w' : ℕ → Bool} {k : ℕ} (h : ∀ i < k, w i = w' i) :
    wOdd w k = wOdd w' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : w k = w' k := h k (by omega)
    have ih' := ih (fun i hi => h i (by omega))
    simp only [wOdd, ih', hk]

/-- `wRem` 只依赖前 k 位。 -/
theorem wRem_congr {w w' : ℕ → Bool} {k : ℕ} (h : ∀ i < k, w i = w' i) :
    wRem w k = wRem w' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : w k = w' k := h k (by omega)
    have ih' := ih (fun i hi => h i (by omega))
    simp only [wRem, ih', hk]

/-! ## 实位：非平凡循环的所有元素 ≥ 3 -/

/-- 1、2 的轨道停在 {1, 2} 里。 -/
theorem iterate_one_two (j : ℕ) {y : ℕ} (hy : y = 1 ∨ y = 2) : T^[j] y = 1 ∨ T^[j] y = 2 := by
  induction j generalizing y with
  | zero => exact hy
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    rcases hy with h | h
    · exact ih (Or.inr (by rw [h, T_one]))
    · exact ih (Or.inl (by rw [h, T_two]))

/-- 非平凡循环（n ≠ 1, 2）上的每个元素都 ≥ 3。 -/
theorem cycle_ge_three {n k : ℕ} (hn : 1 ≤ n) (h1 : n ≠ 1) (h2 : n ≠ 2) (hper : T^[k] n = n) :
    ∀ i < k, 3 ≤ T^[i] n := by
  intro i hi
  by_contra hlt
  have hpos := T_iter_pos hn i
  have hy : T^[i] n = 1 ∨ T^[i] n = 2 := by omega
  have hk : k = (k - i) + i := by omega
  rw [hk, Function.iterate_add_apply] at hper
  rcases iterate_one_two (k - i) hy with h | h
  · exact h1 (hper.symm.trans h)
  · exact h2 (hper.symm.trans h)

/-- **实位锥**：非平凡循环满足 2^S·3^R ≤ 10^R。 -/
theorem cycle_cone {n k : ℕ} (hn : 1 ≤ n) (h1 : n ≠ 1) (h2 : n ≠ 2) (hper : T^[k] n = n) :
    2 ^ k * 3 ^ oddCount k n ≤ 10 ^ oddCount k n := by
  have h := cycle_min_bound hn hper (cycle_ge_three hn h1 h2 hper)
  first
    | exact h
    | exact_mod_cast h
    | (norm_num at h; exact h)

/-- 长度 S、恰有 R 个奇数步的串（个数 = C(S, R)，这一点没有写进 Lean）。 -/
def words (S R : ℕ) : Finset (Fin S → Bool) :=
  univ.filter fun w => wOdd (extW w) S = R

open Classical in
/-- (S, R) 处的**本原非平凡循环解**：串 w 满足 D ∣ c，x = c/D ≥ 3，且 x 的最小周期就是 S。 -/
noncomputable def sols (S R : ℕ) : Finset (Fin S → Bool) :=
  (words S R).filter fun w => (2 ^ S - 3 ^ R) ∣ wRem (extW w) S ∧
    3 ≤ wRem (extW w) S / (2 ^ S - 3 ^ R) ∧
    ∀ q, 0 < q → q < S →
      T^[q] (wRem (extW w) S / (2 ^ S - 3 ^ R)) ≠ wRem (extW w) S / (2 ^ S - 3 ^ R)

/-! ## 局部密度：∏_{p ∣ D} p^(−v_p(D)) = 1/D -/

/-- 各素位 p ∣ D 的局部密度 p^(−v_p(D)) 之积。 -/
noncomputable def localDensity (D : ℕ) : ℝ :=
  ∏ p ∈ D.primeFactors, ((p : ℝ) ^ D.factorization p)⁻¹

/-- **局部密度之积 = 1/D**（乘积公式在 p ∣ D 处的部分）。 -/
theorem localDensity_eq {D : ℕ} (hD : D ≠ 0) : localDensity D = (D : ℝ)⁻¹ := by
  unfold localDensity
  rw [Finset.prod_inv_distrib]
  congr 1
  first
    | exact_mod_cast (Nat.prod_primeFactors_pow_factorization hD).symm
    | (conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hD]); push_cast; ring

/-- 主项 = #串 / D。 -/
theorem mainTerm_eq {S R : ℕ} (hlt : 3 ^ R < 2 ^ S) :
    ((words S R).card : ℝ) * localDensity (2 ^ S - 3 ^ R) =
      ((words S R).card : ℝ) / ((2 ^ S - 3 ^ R : ℕ) : ℝ) := by
  rw [localDensity_eq (Nat.sub_pos_of_lt hlt).ne', div_eq_mul_inv]

/-! ## 两个假设 -/

/-- **局部—整体原理（误差 E）**：在实位锥 3^R < 2^S、2^S·3^R ≤ 10^R 里，
本原循环解的个数 ≤ #串 × ∏ 局部密度 + E(S, R)。 -/
def LocalGlobal (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ S R : ℕ, 3 ^ R < 2 ^ S → 2 ^ S * 3 ^ R ≤ 10 ^ R →
    ((sols S R).card : ℝ) ≤ ((words S R).card : ℝ) * localDensity (2 ^ S - 3 ^ R) + E S R

/-- **余量**：R 足够大时，锥里的主项 + 误差 < S。
阈值是 S 而不是 1：解按旋转成组出现，非空时至少有 S 个（`card_sols_ge`）。
数值上（`g3_1/README.md` 第 6 节）主项/S 在整个锥里最大只有 0.54（(S, R) = (8, 5)），
所以按随机模型，这个条件对所有 R 都成立。 -/
def Margin (E : ℕ → ℕ → ℝ) : Prop :=
  ∃ R₀ : ℕ, ∀ S R : ℕ, R₀ < R → 3 ^ R < 2 ^ S → 2 ^ S * 3 ^ R ≤ 10 ^ R →
    ((words S R).card : ℝ) * localDensity (2 ^ S - 3 ^ R) + E S R < S

/-! ## 局部—整体 + 余量 ⇒ G3 -/

/-- 一个非平凡循环（以最小周期计）给出 (k, R) 处的一个本原解：它自己的奇偶串。 -/
theorem cycWord_mem_sols {n k : ℕ} (hn : 1 ≤ n) (h1 : n ≠ 1) (h2 : n ≠ 2) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hmin : ∀ q, 0 < q → q < k → T^[q] n ≠ n) :
    cycWord n k ∈ sols k (oddCount k n) := by
  have hagree : ∀ i < k, extW (cycWord n k) i = trajWord n i := fun i hi => extW_cycWord hi
  have hO : wOdd (extW (cycWord n k)) k = oddCount k n := by
    rw [wOdd_congr hagree, wOdd_trajWord]
  have hRm : wRem (extW (cycWord n k)) k = rem k n := by
    rw [wRem_congr hagree, wRem_trajWord]
  have hlt := cycle_pow_lt hn hk hper
  have e := k_step n k
  rw [hper] at e
  have hc : rem k n = (2 ^ k - 3 ^ oddCount k n) * n := by rw [Nat.sub_mul]; omega
  have hD : 0 < 2 ^ k - 3 ^ oddCount k n := Nat.sub_pos_of_lt hlt
  have hx : rem k n / (2 ^ k - 3 ^ oddCount k n) = n := by
    rw [hc, Nat.mul_div_cancel_left _ hD]
  simp only [sols, words, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hRm, hx]
  exact ⟨hO, ⟨n, hc⟩, by omega, hmin⟩

/-! ## 旋转：一个循环的 S 个元素给出 S 个不同的解 -/

/-- 循环点 y 的奇偶串满足 c = D·y，从而 c / D = y。 -/
theorem cycWord_val {y k : ℕ} (hy : 1 ≤ y) (hk : 1 ≤ k) (hper : T^[k] y = y) :
    wRem (extW (cycWord y k)) k = (2 ^ k - 3 ^ oddCount k y) * y ∧
      wRem (extW (cycWord y k)) k / (2 ^ k - 3 ^ oddCount k y) = y := by
  have hagree : ∀ i < k, extW (cycWord y k) i = trajWord y i := fun i hi => extW_cycWord hi
  have hRm : wRem (extW (cycWord y k)) k = rem k y := by
    rw [wRem_congr hagree, wRem_trajWord]
  have hlt := cycle_pow_lt hy hk hper
  have e := k_step y k
  rw [hper] at e
  have hc : rem k y = (2 ^ k - 3 ^ oddCount k y) * y := by rw [Nat.sub_mul]; omega
  have hD : 0 < 2 ^ k - 3 ^ oddCount k y := Nat.sub_pos_of_lt hlt
  rw [hRm, hc]
  exact ⟨rfl, Nat.mul_div_cancel_left _ hD⟩

/-- T 的迭代可交换。 -/
theorem iterate_comm (a b x : ℕ) : T^[a] (T^[b] x) = T^[b] (T^[a] x) := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]

/-- 循环上的每个点都以 k 为周期。 -/
theorem rot_period {n k i : ℕ} (hper : T^[k] n = n) : T^[k] (T^[i] n) = T^[i] n := by
  rw [iterate_comm k i n, hper]

/-- 循环上的每个点有相同的奇数步数。 -/
theorem oddCount_rot {n k i : ℕ} (hper : T^[k] n = n) : oddCount k (T^[i] n) = oddCount k n := by
  have h1 := oddCount_add i k n
  have h2 := oddCount_add k i n
  rw [hper] at h2
  rw [add_comm i k] at h1
  omega

/-- 循环上的每个点的最小周期都是 k。 -/
theorem minper_rot {n k i : ℕ} (hi : i < k) (hper : T^[k] n = n)
    (hmin : ∀ q, 0 < q → q < k → T^[q] n ≠ n) :
    ∀ q, 0 < q → q < k → T^[q] (T^[i] n) ≠ T^[i] n := by
  intro q hq hqk h
  have hn' : T^[k - i] (T^[i] n) = n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hper]
  apply hmin q hq hqk
  calc T^[q] n = T^[q] (T^[k - i] (T^[i] n)) := by rw [hn']
    _ = T^[k - i] (T^[q] (T^[i] n)) := iterate_comm _ _ _
    _ = T^[k - i] (T^[i] n) := by rw [h]
    _ = n := hn'

/-- 最小周期为 k 时，T⁰(n), …, T^{k−1}(n) 两两不同。 -/
theorem iterate_injOn {n k : ℕ} (hper : T^[k] n = n) (hmin : ∀ q, 0 < q → q < k → T^[q] n ≠ n)
    {i j : ℕ} (hi : i < k) (hj : j < k) (h : T^[i] n = T^[j] n) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exfalso
    apply minper_rot hi hper hmin (j - i) (by omega) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, h]
  · exact hij
  · exfalso
    apply minper_rot hj hper hmin (i - j) (by omega) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, h]

/-- **解按旋转成组出现**：一个非平凡循环（最小周期 k）的 k 个元素各给出一个不同的本原解，
所以 (k, R) 处至少有 k 个解。 -/
theorem card_sols_ge {n k : ℕ} (hn : 1 ≤ n) (h1 : n ≠ 1) (h2 : n ≠ 2) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hmin : ∀ q, 0 < q → q < k → T^[q] n ≠ n) :
    k ≤ (sols k (oddCount k n)).card := by
  have hge3 := cycle_ge_three hn h1 h2 hper
  have hmem : ∀ i < k, cycWord (T^[i] n) k ∈ sols k (oddCount k n) := by
    intro i hi
    have h3 := hge3 i hi
    have hm := cycWord_mem_sols (n := T^[i] n) (k := k) (by omega) (by omega) (by omega) hk
      (rot_period hper) (minper_rot hi hper hmin)
    rwa [oddCount_rot hper] at hm
  have hinj : ∀ i < k, ∀ j < k, cycWord (T^[i] n) k = cycWord (T^[j] n) k → i = j := by
    intro i hi j hj hw
    have vi := (cycWord_val (y := T^[i] n) (by have := hge3 i hi; omega) hk (rot_period hper)).2
    have vj := (cycWord_val (y := T^[j] n) (by have := hge3 j hj; omega) hk (rot_period hper)).2
    rw [oddCount_rot hper] at vi
    rw [oddCount_rot hper] at vj
    rw [hw] at vi
    exact iterate_injOn hper hmin hi hj (vi.symm.trans vj)
  calc k = (Finset.range k).card := (Finset.card_range k).symm
    _ ≤ (sols k (oddCount k n)).card := by
      refine Finset.card_le_card_of_injOn (fun i => cycWord (T^[i] n) k) ?_ ?_
      · intro i hi
        exact Finset.mem_coe.mpr (hmem i (Finset.mem_range.mp (Finset.mem_coe.mp hi)))
      · intro i hi j hj hw
        exact hinj i (Finset.mem_range.mp (Finset.mem_coe.mp hi))
          j (Finset.mem_range.mp (Finset.mem_coe.mp hj)) hw

/-! ## 用循环最小值计数 -/

private def solPoint {S : ℕ} (R : ℕ) (w : Fin S → Bool) : ℕ :=
  wRem (extW w) S / (2 ^ S - 3 ^ R)

private def IsCyclePoint (S R n : ℕ) : Prop :=
  3 ≤ n ∧ T^[S] n = n ∧ (∀ q, 0 < q → q < S → T^[q] n ≠ n) ∧ oddCount S n = R

private theorem solPoint_spec {S R : ℕ} (hlt : 3 ^ R < 2 ^ S) {w : Fin S → Bool}
    (hw : w ∈ sols S R) : IsCyclePoint S R (solPoint R w) ∧ cycWord (solPoint R w) S = w := by
  simp only [sols, words, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hO, hd, h3, hmin⟩ := hw
  have hb := boehm_sontacchi (w := extW w) (k := S) (by rwa [hO]) (by rwa [hO])
  rw [hO] at hb
  obtain ⟨hcyc, hpar⟩ := hb
  have hagree : ∀ i < S, trajWord (solPoint R w) i = extW w i := by
    intro i hi
    have hp : T^[i] (solPoint R w) % 2 = bit (extW w i) := hpar i hi
    simp only [trajWord]
    rw [hp]
    cases extW w i <;> rfl
  have hodd : oddCount S (solPoint R w) = R := by
    rw [← wOdd_trajWord, wOdd_congr hagree, hO]
  refine ⟨⟨h3, hcyc, hmin, hodd⟩, ?_⟩
  funext i
  simpa [cycWord, extW, i.isLt] using hagree i i.isLt

private theorem IsCyclePoint.rotate {S R n i : ℕ} (hn : IsCyclePoint S R n) (hi : i < S) :
    IsCyclePoint S R (T^[i] n) := by
  obtain ⟨h3, hperiod, hminimal, hodd⟩ := hn
  exact ⟨cycle_ge_three (by omega) (by omega) (by omega) hperiod i hi,
    rot_period hperiod, minper_rot hi hperiod hminimal, (oddCount_rot hperiod).trans hodd⟩

private noncomputable def solPoints (S R : ℕ) : Finset ℕ := (sols S R).image (solPoint R)

private theorem mem_solPoints {S R n : ℕ} (hS : 0 < S) (hlt : 3 ^ R < 2 ^ S) :
    n ∈ solPoints S R ↔ IsCyclePoint S R n := by
  constructor
  · intro hn
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
    exact (solPoint_spec hlt hw).1
  · rintro ⟨h3, hperiod, hminimal, hodd⟩
    have hw := cycWord_mem_sols (n := n) (by omega) (by omega) (by omega) hS hperiod hminimal
    have hx := (cycWord_val (y := n) (by omega) hS hperiod).2
    rw [hodd] at hw hx
    exact mem_image.mpr ⟨cycWord n S, hw, hx⟩

/-- 每个最小周期为 `S`、奇数步数为 `R` 的非平凡循环以其最小元素为代表。 -/
noncomputable def cycleMinima (S R : ℕ) : Finset ℕ := by
  classical
  exact (solPoints S R).filter fun n => ∀ i : Fin S, n ≤ T^[i.val] n

/-- 筛选循环最小值时可以直接使用轨道条件。 -/
theorem mem_cycleMinima_iff {S R n : ℕ} (hS : 0 < S) (hlt : 3 ^ R < 2 ^ S) :
    n ∈ cycleMinima S R ↔ 3 ≤ n ∧ T^[S] n = n ∧ (∀ q, 0 < q → q < S → T^[q] n ≠ n) ∧
      oddCount S n = R ∧ ∀ i < S, n ≤ T^[i] n := by
  classical
  simp only [cycleMinima, mem_filter, mem_solPoints hS hlt, IsCyclePoint, Fin.forall_iff, and_assoc]

private def orbitPoints (S n : ℕ) : Finset ℕ := (range S).image fun i => T^[i] n

private theorem orbitPoints_self {S n : ℕ} (hS : 0 < S) : n ∈ orbitPoints S n :=
  mem_image.mpr ⟨0, mem_range.mpr hS, by simp⟩

private theorem orbitPoints_rot_subset {S n : ℕ} (hS : 0 < S) (hper : Function.IsPeriodicPt T S n)
    (j : ℕ) : orbitPoints S (T^[j] n) ⊆ orbitPoints S n := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨(i + j) % S, mem_range.mpr (Nat.mod_lt _ hS), ?_⟩
  rw [hper.iterate_mod_apply, Function.iterate_add_apply]

private theorem orbitPoints_rot {S n j : ℕ} (hS : 0 < S) (hj : j < S) (hper : T^[S] n = n) :
    orbitPoints S (T^[j] n) = orbitPoints S n := by
  refine Finset.Subset.antisymm (orbitPoints_rot_subset hS hper j) ?_
  have hreturn : T^[S - j] (T^[j] n) = n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, hper]
  simpa only [hreturn] using orbitPoints_rot_subset hS (rot_period (i := j) hper) (S - j)

private theorem solPoints_biUnion {S R : ℕ} (hS : 0 < S) (hlt : 3 ^ R < 2 ^ S) :
    solPoints S R = (cycleMinima S R).biUnion (orbitPoints S) := by
  classical
  ext x
  rw [mem_biUnion]
  constructor
  · intro hx
    have hcycle := (mem_solPoints hS hlt).mp hx
    have hne : (orbitPoints S x).Nonempty := ⟨x, orbitPoints_self hS⟩
    let m := (orbitPoints S x).min' hne
    obtain ⟨i, hi, him⟩ := mem_image.mp (min'_mem (orbitPoints S x) hne)
    change T^[i] x = m at him
    have hiS := mem_range.mp hi
    have horbit : orbitPoints S m = orbitPoints S x := by
      rw [← him, orbitPoints_rot hS hiS hcycle.2.1]
    refine ⟨m, mem_filter.mpr ⟨?_, ?_⟩, horbit ▸ orbitPoints_self hS⟩
    · rw [← him]
      exact (mem_solPoints hS hlt).mpr (hcycle.rotate hiS)
    · intro j
      apply min'_le (orbitPoints S x)
      rw [← horbit]
      exact mem_image.mpr ⟨j, mem_range.mpr j.isLt, rfl⟩
  · rintro ⟨m, hm, hx⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hcycle := (mem_solPoints hS hlt).mp (mem_filter.mp hm).1
    exact (mem_solPoints hS hlt).mpr (hcycle.rotate (mem_range.mp hi))

/-- 每个同参数的循环恰好给出 `S` 个解。 -/
theorem card_sols_eq_mul_card_cycleMinima {S R : ℕ} (hS : 0 < S) (hlt : 3 ^ R < 2 ^ S) :
    (sols S R).card = S * (cycleMinima S R).card := by
  classical
  have hinj : Set.InjOn (solPoint (S := S) R) (↑(sols S R) : Set (Fin S → Bool)) := by
    intro w hw v hv heq
    rw [← (solPoint_spec hlt hw).2, ← (solPoint_spec hlt hv).2, heq]
  have hdisjoint : (↑(cycleMinima S R) : Set ℕ).PairwiseDisjoint (orbitPoints S) := by
    intro n hn m hm hne
    refine disjoint_left.mpr fun x hxn hxm => hne ?_
    obtain ⟨i, hi, hin⟩ := mem_image.mp hxn
    obtain ⟨j, hj, hjm⟩ := mem_image.mp hxm
    obtain ⟨hn, hnmin⟩ := mem_filter.mp hn
    obtain ⟨hm, hmmin⟩ := mem_filter.mp hm
    have hnper := ((mem_solPoints hS hlt).mp hn).2.1
    have hmper := ((mem_solPoints hS hlt).mp hm).2.1
    have horbit : orbitPoints S n = orbitPoints S m := by
      rw [← orbitPoints_rot hS (mem_range.mp hi) hnper, hin,
        ← orbitPoints_rot hS (mem_range.mp hj) hmper, hjm]
    have hle {a b : ℕ} (ha : ∀ k : Fin S, a ≤ T^[k.val] a) (hb : b ∈ orbitPoints S a) : a ≤ b := by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
      exact ha ⟨k, mem_range.mp hk⟩
    exact le_antisymm (hle hnmin (horbit ▸ orbitPoints_self hS))
      (hle hmmin (horbit.symm ▸ orbitPoints_self hS))
  have hcard n (hn : n ∈ cycleMinima S R) : (orbitPoints S n).card = S := by
    obtain ⟨_, hperiod, hminimal, _⟩ := (mem_solPoints hS hlt).mp (mem_filter.mp hn).1
    rw [orbitPoints, Finset.card_image_iff.mpr _, card_range]
    intro i hi j hj heq
    exact iterate_injOn hperiod hminimal (mem_range.mp hi) (mem_range.mp hj) heq
  calc
    (sols S R).card = (solPoints S R).card := (Finset.card_image_iff.mpr hinj).symm
    _ = ∑ n ∈ cycleMinima S R, (orbitPoints S n).card := by
      rw [solPoints_biUnion hS hlt, card_biUnion hdisjoint]
    _ = S * (cycleMinima S R).card := by
      rw [Finset.sum_congr rfl hcard]
      simp [Nat.mul_comm]

/-- 若有限集合 `A` 覆盖所有可能的最小值，则每个候选至多贡献 `S` 个解。 -/
theorem card_sols_le_mul_card_candidates {S R : ℕ} (hS : 0 < S) (hlt : 3 ^ R < 2 ^ S)
    {A : Finset ℕ} (hcover : cycleMinima S R ⊆ A) : (sols S R).card ≤ S * A.card := by
  rw [card_sols_eq_mul_card_cycleMinima hS hlt]
  exact Nat.mul_le_mul_left S (card_le_card hcover)

private theorem steps_pos {S R : ℕ} (hlt : 3 ^ R < 2 ^ S) : 0 < S := by
  by_contra! hS
  have h0 : S = 0 := by omega
  rw [h0, pow_zero] at hlt
  have hp : 0 < 3 ^ R := pow_pos (by decide) _
  omega

/-- 候选最小值的数量给出局部—整体原理中的一个有符号误差上界。 -/
theorem localGlobal_of_minimum_candidates {A : ℕ → ℕ → Finset ℕ}
    (hcover : ∀ S R, 3 ^ R < 2 ^ S → 2 ^ S * 3 ^ R ≤ 10 ^ R → cycleMinima S R ⊆ A S R) :
    LocalGlobal (fun S R => (S : ℝ) * (A S R).card -
      ((words S R).card : ℝ) * localDensity (2 ^ S - 3 ^ R)) := by
  intro S R hlt hcone
  have h := card_sols_le_mul_card_candidates (steps_pos hlt) hlt (hcover S R hlt hcone)
  have hr : ((sols S R).card : ℝ) ≤ (S : ℝ) * (A S R).card := by exact_mod_cast h
  linarith only [hr]

/-- 检查从 `n` 出发的前 `d` 步是否都不低于 `m`，含起点。 -/
def staysAbove (m : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (m ≤ n)
  | d + 1, n => decide (m ≤ n) && staysAbove m d (T n)

theorem staysAbove_iff {m d n : ℕ} : staysAbove m d n = true ↔ ∀ i ≤ d, m ≤ T^[i] n := by
  induction d generalizing n with
  | zero =>
    simp [staysAbove]
  | succ d ih =>
    simp only [staysAbove, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h, hs⟩ (_ | i) hi
      · simpa using h
      · simpa only [Function.iterate_succ_apply] using hs i (by omega)
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun i hi => by
        simpa only [Function.iterate_succ_apply] using h (i + 1) (by omega)⟩

/-- 小于 `B` 且前 `d` 步都不低于起点的最小值候选。 -/
def minimumCandidates (B d : ℕ) : Finset ℕ := (Ico 3 B).filter fun n => staysAbove n d n = true

/-- 整数形式的大小界与有限轨道筛查共同覆盖所有循环最小值。 -/
theorem cycleMinima_subset_minimumCandidates {S R B d : ℕ} (hlt : 3 ^ R < 2 ^ S)
    (hB : (3 * B + 1) ^ R < 2 ^ S * B ^ R) : cycleMinima S R ⊆ minimumCandidates B d := by
  intro n hn
  have hS := steps_pos hlt
  obtain ⟨h3, hper, _, hodd, hmin⟩ := (mem_cycleMinima_iff hS hlt).mp hn
  have hnB : n < B := by
    by_contra! h
    have hc := cycle_min_bound (by omega) hper (fun i hi => h.trans (hmin i hi))
    rw [hodd] at hc
    exact (not_le_of_gt hB) hc
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨h3, hnB⟩, staysAbove_iff.mpr fun i _ => ?_⟩
  have hper' : Function.IsPeriodicPt T S n := hper
  rw [← hper'.iterate_mod_apply i]
  exact hmin _ (Nat.mod_lt i hS)

/-- 若有限轨道筛查排除了全部候选，则该参数处的解数为零。 -/
theorem card_sols_eq_zero_of_minimumCandidates {S R B d : ℕ} (hlt : 3 ^ R < 2 ^ S)
    (hB : (3 * B + 1) ^ R < 2 ^ S * B ^ R) (hc : minimumCandidates B d = ∅) :
    (sols S R).card = 0 := by
  have h := card_sols_le_mul_card_candidates (steps_pos hlt) hlt
    (cycleMinima_subset_minimumCandidates (d := d) hlt hB)
  simpa [hc] using h

/-- 每个 `S` 只需在最大的可行奇数步数处检查最小值上界。 -/
theorem card_sols_eq_zero_of_log_cutoff {S R B d : ℕ} (hlt : 3 ^ R < 2 ^ S)
    (hB : (3 * B + 1) ^ Nat.log 3 (2 ^ S - 1) < 2 ^ S * B ^ Nat.log 3 (2 ^ S - 1))
    (hc : minimumCandidates B d = ∅) : (sols S R).card = 0 := by
  let rMax := Nat.log 3 (2 ^ S - 1)
  have hR : R ≤ rMax := Nat.le_log_of_pow_le (by decide) (by omega)
  let k := rMax - R
  have hk : R + k = rMax := Nat.add_sub_of_le hR
  have hm : (3 * B + 1) ^ R * B ^ k < (2 ^ S * B ^ R) * B ^ k := by
    calc
      _ ≤ (3 * B + 1) ^ rMax := by
        rw [← hk, pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < 2 ^ S * B ^ rMax := hB
      _ = _ := by rw [← hk, pow_add, mul_assoc]
  exact card_sols_eq_zero_of_minimumCandidates hlt (Nat.lt_of_mul_lt_mul_right hm) hc

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_period_candidates : minimumCandidates 99781 135 = ∅ := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_period_cutoff : ∀ s : Fin 1000,
    (3 * 99781 + 1) ^ Nat.log 3 (2 ^ (s.val + 1) - 1) <
      2 ^ (s.val + 1) * 99781 ^ Nat.log 3 (2 ^ (s.val + 1) - 1) := by
  decide +kernel

/-- 对所有 `S ≤ 1000`，整数上界和轨道筛查在内核中验证解数为零。 -/
theorem card_sols_eq_zero_of_steps_le_1000 {S R : ℕ} (hS : S ≤ 1000) : (sols S R).card = 0 := by
  by_cases hlt : 3 ^ R < 2 ^ S
  · have hpos := steps_pos hlt
    have hB := small_period_cutoff ⟨S - 1, by omega⟩
    simp only [show S - 1 + 1 = S by omega] at hB
    exact card_sols_eq_zero_of_log_cutoff hlt hB small_period_candidates
  · have hD : 2 ^ S - 3 ^ R = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hlt)
    suffices sols S R = ∅ by simp [this]
    ext w
    simp [sols, hD]

/-- **局部—整体原理 + 余量 ⇒ G3**。 -/
theorem G3_of_localGlobal {E : ℕ → ℕ → ℝ} (hLG : LocalGlobal E) (hM : Margin E) : G3 := by
  obtain ⟨R₀, hR₀⟩ := hM
  refine ⟨R₀, fun n k hn h1 h2 hk hper hmin => ?_⟩
  by_contra hR
  have hR' : R₀ < oddCount k n := not_le.mp hR
  have hlt := cycle_pow_lt hn hk hper
  -- 实位：2^S·3^R ≤ 10^R
  have hcone := cycle_cone hn h1 h2 hper
  -- 至少有 k 个解（循环的 k 个旋转）
  have hge := card_sols_ge hn h1 h2 hk hper hmin
  have h1' : (k : ℝ) ≤ (sols k (oddCount k n)).card := by exact_mod_cast hge
  have h3 := hLG k _ hlt hcone
  have h4 := hR₀ k _ hR' hlt hcone
  linarith

/-! ## 反方向：G3 ⇒ 存在这样的误差 E -/

/-- **G3 ⇒ 局部—整体 + 余量**（取 E = 实际解数 − 主项）。
所以 `LocalGlobal E ∧ Margin E` 对某个 E 成立，恰好等价于 G3：误差项里装着整个问题。 -/
theorem localGlobal_of_G3 (h : G3) : ∃ E : ℕ → ℕ → ℝ, LocalGlobal E ∧ Margin E := by
  obtain ⟨R₀, hR₀⟩ := h
  refine ⟨fun S R => ((sols S R).card : ℝ) - ((words S R).card : ℝ) * localDensity (2 ^ S - 3 ^ R),
    fun S R _ _ => ?_, R₀, fun S R hR hlt _ => ?_⟩
  · (try dsimp only); linarith
  · have hS : 1 ≤ S := by
      exact steps_pos hlt
    have hc : (sols S R).card = 0 := by
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      obtain ⟨h3, hcyc, hmin, hodd⟩ := (solPoint_spec hlt hw).1
      have := hR₀ (solPoint R w) S (by omega) (by omega) (by omega) hS hcyc hmin
      omega
    have hc' : ((sols S R).card : ℝ) = 0 := by exact_mod_cast hc
    have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    (try dsimp only); linarith

/-- **G3 ⇔ 存在误差 E，使局部—整体原理与余量同时成立。** -/
theorem G3_iff_localGlobal : G3 ↔ ∃ E : ℕ → ℕ → ℝ, LocalGlobal E ∧ Margin E :=
  ⟨localGlobal_of_G3, fun ⟨_, hLG, hM⟩ => G3_of_localGlobal hLG hM⟩

end Collatz.G3_1
