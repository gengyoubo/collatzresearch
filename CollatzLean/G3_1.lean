import CollatzLean.WordCycles
import CollatzLean.CycleMin

/-!
# G3.1：用「对数体积」式的局部—整体框架表述 G3

（Lean 的模块名里不能有点，所以文件名写成 `G3_1`。）

思路参照 IUT 里对数体积的用法：一个量 = 各个素位局部贡献之和，用两种方式算同一个量，再比较。
搬到循环上：

* **实位（大小）**：非平凡循环满足 3^R < 2^S，且 S ≤ 2R（`cycle_pow_lt`、`cycle_len_le`，已证）。
  更细的锥 2^S ≤ (3 + 1/m)^R 来自 `cycle_min_bound`，这里只用粗的 S ≤ 2R。
  平凡循环 1 → 2 → 1 在每个素位上都是真解，只有实位（以及 x ≥ 3）能把它排除。
* **素位 2、3**：c 是奇数且 3 ∤ c，D 也是，没有贡献。
* **素位 p ∣ D**：要求 v_p(c) ≥ v_p(D)。若把串当成随机的，局部密度是 p^(−v_p(D))，
  乘起来正好是 1/D（`localDensity_eq`，已证）。
* **主项**：#串 × ∏ 局部密度 = #串 / D。#串 = C(S, R)（这个等式没有写进 Lean）。
  在锥里 log₂ C(S, R) ≈ 0.95·S，而 Rhin 型下界给出 log₂ D ≥ S − μ·log₂ S，
  所以主项约为 2^(−0.05·S)，指数级地小于 1（这一估计也没有写进 Lean）。
* **误差 E(S, R)**：实际解数与主项之差。它对应 IUT 里 Ind1–Ind3 带来的体积放大。

本文件证明的是：

* `G3_of_localGlobal`：局部—整体原理（误差 E）+ 余量（R 足够大时主项 + E < 1）⇒ G3。
* `localGlobal_of_G3`：反过来，G3 ⇒ 存在这样的 E（取 E = 实际解数 − 主项）。
* `G3_iff_localGlobal`：两者合起来。也就是说，**「误差 < 1 − 主项」与 G3 等价**：
  主项本身已经小于 1，任何靠平均得到的误差估计都至少是主项的量级，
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

/-- **局部—整体原理（误差 E）**：在实位锥 3^R < 2^S、S ≤ 2R 里，
本原循环解的个数 ≤ #串 × ∏ 局部密度 + E(S, R)。 -/
def LocalGlobal (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ S R : ℕ, 3 ^ R < 2 ^ S → S ≤ 2 * R →
    ((sols S R).card : ℝ) ≤ ((words S R).card : ℝ) * localDensity (2 ^ S - 3 ^ R) + E S R

/-- **余量**：R 足够大时，锥里的主项 + 误差 < 1。 -/
def Margin (E : ℕ → ℕ → ℝ) : Prop :=
  ∃ R₀ : ℕ, ∀ S R : ℕ, R₀ < R → 3 ^ R < 2 ^ S → S ≤ 2 * R →
    ((words S R).card : ℝ) * localDensity (2 ^ S - 3 ^ R) + E S R < 1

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

/-- **局部—整体原理 + 余量 ⇒ G3**。 -/
theorem G3_of_localGlobal {E : ℕ → ℕ → ℝ} (hLG : LocalGlobal E) (hM : Margin E) : G3 := by
  obtain ⟨R₀, hR₀⟩ := hM
  refine ⟨R₀, fun n k hn h1 h2 hk hper hmin => ?_⟩
  by_contra hR
  have hR' : R₀ < oddCount k n := not_le.mp hR
  have hlt := cycle_pow_lt hn hk hper
  -- 实位：S ≤ 2R
  have hcone : k ≤ 2 * oddCount k n :=
    cycle_len_le hn hper (fun i _ => T_iter_pos hn i) le_rfl
  -- 至少有一个解
  have hpos : 0 < (sols k (oddCount k n)).card :=
    Finset.card_pos.mpr ⟨_, cycWord_mem_sols hn h1 h2 hk hper hmin⟩
  have hpos1 : 1 ≤ (sols k (oddCount k n)).card := hpos
  have h1' : (1 : ℝ) ≤ (sols k (oddCount k n)).card := by exact_mod_cast hpos1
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
  · have hc : (sols S R).card = 0 := by
      by_contra hne
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      simp only [sols, words, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨hO, hd, h3, hmin⟩ := hw
      have hb := boehm_sontacchi (w := extW w) (k := S) (by rw [hO]; exact hlt)
        (by rw [hO]; exact hd)
      rw [hO] at hb
      obtain ⟨hcyc, hpar⟩ := hb
      have hS : 1 ≤ S := by
        rcases Nat.eq_zero_or_pos S with h0 | h0
        · rw [h0, pow_zero] at hlt
          have := pow_pos (by norm_num : (0 : ℕ) < 3) R
          omega
        · exact h0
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
    (try dsimp only); linarith

/-- **G3 ⇔ 存在误差 E，使局部—整体原理与余量同时成立。** -/
theorem G3_iff_localGlobal : G3 ↔ ∃ E : ℕ → ℕ → ℝ, LocalGlobal E ∧ Margin E :=
  ⟨localGlobal_of_G3, fun ⟨_, hLG, hM⟩ => G3_of_localGlobal hLG hM⟩

end Collatz.G3_1
