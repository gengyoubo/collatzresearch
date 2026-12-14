import CollatzLean.OpenGoals
import CollatzLean.OddStepSeries

/-!
# G10：循环最小元的超多项式下界（原 G2.F，见 `G10.md`）

`CycleMin.lean` 中的 `G2F` 没有要求 k 是最小周期。若存在非平凡循环，绕它 t 圈，
奇数步数 t·j 会超过最小元，所以 `G2F` 实际上排除了一切最小元 ≠ 1 的循环
（`eq_one_of_G2F`），已经和 G2 一样强。

这里按 `G3` 的写法，用最小周期重新表述：

* `G10`：对每个 B，存在 J₀，使每个非平凡循环（过 n、最小周期 k、最小元 m、
  奇数步数 j = `oddCount k n`）在 j ≥ J₀ 时满足 j^B < m。
* `G10_of_G3`：G3 ⇒ G10（j 有界时空洞成立）。
* `G3_of_rhin_G10`：Rhin + G10 ⇒ G3（只用到 B = μ + 2）。
* `G10_iff_G3_of_rhin`：在 Rhin 假设下 G10 ⇔ G3。
-/

namespace Collatz

open Real

/-- **G10**：循环最小元的超多项式下界（最小周期版）。
m 是过 n 的循环上的最小元：不超过轨道上每个元素，且出现在轨道上。 -/
def G10 : Prop :=
  ∀ B : ℝ, ∃ J₀ : ℕ, ∀ n k m : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 → 1 ≤ k → T^[k] n = n →
    (∀ q, 0 < q → q < k → T^[q] n ≠ n) →
    (∀ i < k, m ≤ T^[i] n) → (∃ i < k, T^[i] n = m) →
    J₀ ≤ oddCount k n → (oddCount k n : ℝ) ^ B < m

/-- **G3 ⇒ G10**：非平凡循环的奇数步数有界时，取 J₀ 超过这个界即可（空洞成立）。 -/
theorem G10_of_G3 (h : G3) : G10 := by
  obtain ⟨R₀, hR₀⟩ := h
  intro B
  refine ⟨R₀ + 1, ?_⟩
  intro n k m hn hn1 hn2 hk hper hprim _ _ hJ
  have := hR₀ n k hn hn1 hn2 hk hper hprim
  exfalso
  omega

/-- G2 ⇒ G10。 -/
theorem G10_of_G2 (h : G2) : G10 :=
  G10_of_G3 (G3_of_G2 h)

/-- **Rhin + G10 ⇒ G3**：与 `bounded_j_of_rhin_G2F` 同样的论证，
只是先取出循环的最小元，再对它用 G10（B = μ + 2）与 `cycle_min_rhin`。 -/
theorem G3_of_rhin_G10 {C μ : ℝ} (hC : 0 < C) (hμ : 0 ≤ μ) (hR : RhinBound C μ)
    (hF : G10) : G3 := by
  obtain ⟨J₀, hJ₀⟩ := hF (μ + 2)
  refine ⟨max J₀ (⌈(2 : ℝ) ^ μ / (3 * C)⌉₊ + 1), ?_⟩
  intro n k hn hn1 hn2 hk hper hprim
  by_contra hgt
  rw [not_le, max_lt_iff] at hgt
  obtain ⟨hgtJ₀, hgtC⟩ := hgt
  -- 循环的最小元 T^[i₀] n
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image (Finset.range k) (fun i => T^[i] n)
    ⟨0, Finset.mem_range.2 (by omega)⟩
  have hmin' : ∀ i < k, T^[i₀] n ≤ T^[i] n := fun i hi => hmin i (Finset.mem_range.2 hi)
  have hm1 : 1 ≤ T^[i₀] n := T_iter_pos hn i₀
  have hF' : (oddCount k n : ℝ) ^ (μ + 2) < ((T^[i₀] n : ℕ) : ℝ) :=
    hJ₀ n k (T^[i₀] n) hn hn1 hn2 hk hper hprim hmin' ⟨i₀, Finset.mem_range.1 hi₀, rfl⟩
      hgtJ₀.le
  have h3 : 3 * C * ((T^[i₀] n : ℕ) : ℝ) ≤ (oddCount k n : ℝ) * (k : ℝ) ^ μ :=
    cycle_min_rhin hR hn hk hper hmin' hm1
  have hlen := cycle_len_le hn hper hmin' hm1
  set x : ℝ := (oddCount k n : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ oddCount k n := by omega
    rw [hx]; exact_mod_cast this
  have hx0 : (0 : ℝ) < x := by linarith
  have hk2 : (k : ℝ) ≤ 2 * x := by rw [hx]; exact_mod_cast hlen
  have hkμ : (k : ℝ) ^ μ ≤ (2 * x) ^ μ := Real.rpow_le_rpow (by positivity) hk2 hμ
  have e1 : (2 * x) ^ μ = (2 : ℝ) ^ μ * x ^ μ := Real.mul_rpow (by norm_num) hx0.le
  have e2 : x ^ (μ + 2) = x ^ μ * x ^ 2 := by rw [Real.rpow_add hx0, Real.rpow_two]
  have hy : (0 : ℝ) < x ^ μ := Real.rpow_pos_of_pos hx0 μ
  have key : (3 * C * x) * (x * x ^ μ) < (2 : ℝ) ^ μ * (x * x ^ μ) := by
    calc (3 * C * x) * (x * x ^ μ) = 3 * C * x ^ (μ + 2) := by rw [e2]; ring
      _ < 3 * C * ((T^[i₀] n : ℕ) : ℝ) := by
          have := mul_lt_mul_of_pos_left hF' (by positivity : (0 : ℝ) < 3 * C); linarith
      _ ≤ x * (k : ℝ) ^ μ := h3
      _ ≤ x * ((2 : ℝ) ^ μ * x ^ μ) := mul_le_mul_of_nonneg_left (hkμ.trans_eq e1) hx0.le
      _ = (2 : ℝ) ^ μ * (x * x ^ μ) := by ring
  have hlt : 3 * C * x < (2 : ℝ) ^ μ := lt_of_mul_lt_mul_right key (by positivity)
  have hceil : (2 : ℝ) ^ μ / (3 * C) < x := by
    have h1 := Nat.le_ceil ((2 : ℝ) ^ μ / (3 * C))
    have h2 : ((⌈(2 : ℝ) ^ μ / (3 * C)⌉₊ + 1 : ℕ) : ℝ) ≤ x := by
      rw [hx]; exact_mod_cast hgtC.le
    push_cast at h2
    linarith
  rw [div_lt_iff₀ (by positivity)] at hceil
  linarith

/-- **在 Rhin 假设下 G10 ⇔ G3**（⇔ 非平凡循环只有有限个）。 -/
theorem G10_iff_G3_of_rhin {C μ : ℝ} (hC : 0 < C) (hμ : 0 ≤ μ) (hR : RhinBound C μ) :
    G10 ↔ G3 :=
  ⟨G3_of_rhin_G10 hC hμ hR, G10_of_G3⟩

/-- **旧定义 `G2F` 已经排除一切非平凡循环**：`G2F` 不要求 k 是最小周期，
绕循环 t = J₀ + n 圈后奇数步数 t·j ≥ n，与 (t·j)^1 < n 矛盾。
所以最小元 n 满足 n ≤ 轨道上每个元素的循环只能是 n = 1。 -/
theorem eq_one_of_G2F (hF : G2F) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n)
    (hmin : ∀ i < k, n ≤ T^[i] n) : n = 1 := by
  by_contra hn1
  obtain ⟨J₀, hJ₀⟩ := hF 1
  obtain ⟨t, ht⟩ : ∃ t, t = J₀ + n := ⟨_, rfl⟩
  have hper' : Function.IsPeriodicPt T k n := hper
  have hperT : T^[t * k] n = n := by
    simpa [mul_comm] using (hper'.mul_const t).eq
  have hk' : 1 ≤ t * k := le_trans hk (Nat.le_mul_of_pos_left k (by omega))
  have hmin2 : ∀ i < t * k, n ≤ T^[i] n := by
    intro i _
    rw [← hper'.iterate_mod_apply i]
    exact hmin _ (Nat.mod_lt i (by omega))
  have hj : 0 < oddCount k n := by
    have := cycle_len_le hn hper hmin hn
    omega
  have htj : t ≤ t * oddCount k n := Nat.le_mul_of_pos_right t hj
  have hJ : J₀ ≤ oddCount (t * k) n := by
    rw [oddCount_mul_of_periodic hper t]
    omega
  have h := hJ₀ n (t * k) hn hk' hperT hmin2 hn1 hJ
  rw [oddCount_mul_of_periodic hper t, Real.rpow_one] at h
  have h' : t * oddCount k n < n := by exact_mod_cast h
  omega

end Collatz
