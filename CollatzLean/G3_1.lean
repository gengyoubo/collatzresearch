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
      rcases Nat.eq_zero_or_pos S with h0 | h0
      · rw [h0, pow_zero] at hlt
        have := pow_pos (by norm_num : (0 : ℕ) < 3) R
        omega
      · exact h0
    have hc : (sols S R).card = 0 := by
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      simp only [sols, words, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨hO, hd, h3, hmin⟩ := hw
      have hb := boehm_sontacchi (w := extW w) (k := S) (by rw [hO]; exact hlt)
        (by rw [hO]; exact hd)
      rw [hO] at hb
      obtain ⟨hcyc, hpar⟩ := hb
      set x := wRem (extW w) S / (2 ^ S - 3 ^ R) with hx
      have hagree : ∀ i < S, trajWord x i = extW w i := by
        intro i hi
        have hp := hpar i hi
        simp only [trajWord]
        rw [hp]
        cases extW w i <;> first | rfl | decide | simp [bit]
      have hodd : oddCount S x = R := by
        rw [← wOdd_trajWord, wOdd_congr hagree, hO]
      have := hR₀ x S (by omega) (by omega) (by omega) hS hcyc hmin
      omega
    have hc' : ((sols S R).card : ℝ) = 0 := by exact_mod_cast hc
    have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    (try dsimp only); linarith

/-- **G3 ⇔ 存在误差 E，使局部—整体原理与余量同时成立。** -/
theorem G3_iff_localGlobal : G3 ↔ ∃ E : ℕ → ℕ → ℝ, LocalGlobal E ∧ Margin E :=
  ⟨localGlobal_of_G3, fun ⟨_, hLG, hM⟩ => G3_of_localGlobal hLG hM⟩

end Collatz.G3_1
