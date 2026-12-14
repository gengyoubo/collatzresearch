import CollatzLean.G8Marked

/-! # G3 的标记窗口归约
窗口上界和正比例下界都是定理的显式前提。本文件不假定 abc 成立。 -/

namespace Collatz.G3Marked
open Finset
noncomputable section

/-- 奇数输入取自身，偶数输入取后继奇数 n + 1。 -/
def mark (n : ℕ) := n + (1 - n % 2)
def height (n : ℕ) := Real.log (mark n : ℝ)
def excess (n : ℕ) := height n -
  Real.log ((UniqueFactorizationMonoid.radical (mark n) : ℕ) : ℝ)

def total (f : ℕ → ℝ) (n k : ℕ) := ∑ t ∈ range k, f (T^[t] n)

/-- 固定窗口版本，常数允许依赖 L。对应笔记式 (9) 取 η = 1 后的逐点和。 -/
def WindowUpper : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    total excess x L ≤ 2 * height x + C

/-- 未解决的反向估计。只在奇数步数超过阈值时要求。 -/
def ExcessFloor : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ n S : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 →
    1 ≤ S → T^[S] n = n → (∀ q, 0 < q → q < S → T^[q] n ≠ n) →
    K < oddCount S n → c * total height n S ≤ total excess n S

theorem total_shift (f : ℕ → ℝ) {n S : ℕ} (hp : T^[S] n = n) (j : ℕ) :
    ∑ t ∈ range S, f (T^[j] (T^[t] n)) = total f n S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let g : ℕ → ℝ := fun t => f (T^[j] (T^[t] n))
    have eq : g S = g 0 := by simp [g, hp]
    have h : (∑ t ∈ range S, g (t+1)) = ∑ t ∈ range S, g t := by
      have hh := Finset.sum_range_succ g S
      rw [Finset.sum_range_succ', eq] at hh
      exact add_right_cancel hh
    refine Eq.trans ?_ (h.trans ih)
    apply Finset.sum_congr rfl
    intro t _
    change f (T^[j+1] (T^[t] n)) = f (T^[j] (T^[t+1] n))
    rw [Function.iterate_succ_apply T j, Function.iterate_succ_apply' T t]

/-- 每个位置恰好被 L 个环形窗口计入，包括 L > S 的情况。 -/
theorem sum_windows (f : ℕ → ℝ) {n S : ℕ} (hp : T^[S] n = n) (L : ℕ) :
    (∑ t ∈ range S, total f (T^[t] n) L) = (L : ℝ) * total f n S := by
  unfold total
  rw [Finset.sum_comm]
  simp only [total_shift f hp, sum_const, card_range, nsmul_eq_mul]
  rfl

theorem cycle_upper (upper : WindowUpper) {L : ℕ} (hL : 2 ≤ L) :
    ∃ C : ℝ, ∀ n S : ℕ, 1 ≤ n → T^[S] n = n →
      (L : ℝ) * total excess n S ≤ 2 * total height n S + (S : ℝ) * C := by
  obtain ⟨C,hC⟩ := upper L hL
  refine ⟨C, fun n S hn hp => ?_⟩
  rw [← sum_windows excess hp]
  have h := Finset.sum_le_sum (s := range S) (fun t _ => hC _ (T_iter_pos hn t))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  exact h

/-- 若整圈平均高度不超过 C，则会经过一个小整数。它的最小周期控制 R。 -/
theorem bounded_average (C : ℝ) :
    ∃ K : ℕ, ∀ n S : ℕ, 1 ≤ S → T^[S] n = n →
      (∀ q, 0 < q → q < S → T^[q] n ≠ n) →
      total height n S ≤ (S : ℝ)*C → oddCount S n ≤ K := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp C)
  refine ⟨(range N).sup (Function.minimalPeriod T), fun n S hS hp hmin hb => ?_⟩
  have ht : ∃ t ∈ range S, T^[t] n < N := by
    by_contra! h
    have he : (∑ _t ∈ range S, C) < total height n S := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      intro t hmem
      have ha : N ≤ mark (T^[t] n) := (h t hmem).trans (Nat.le_add_right _ _)
      have hh := hN.trans_le (show (N:ℝ) ≤ (mark (T^[t] n) : ℝ) by exact_mod_cast ha)
      exact (Real.lt_log_iff_exp_lt ((Real.exp_pos C).trans hh)).mpr hh
    rw [sum_const, card_range, nsmul_eq_mul] at he
    exact he.not_ge hb
  obtain ⟨t,_,ht⟩ := ht
  have hper : n ∈ Function.periodicPts T := Function.mk_mem_periodicPts hS hp
  have hl := Finset.le_sup (f := Function.minimalPeriod T) (mem_range.mpr ht)
  rw [Function.minimalPeriod_apply_iterate hper] at hl
  have hm : S ≤ Function.minimalPeriod T n := by
    by_contra! he
    exact hmin _ (Function.minimalPeriod_pos_of_mem_periodicPts hper) he
      (Function.isPeriodicPt_minimalPeriod T n)
  exact (oddCount_le _ _).trans (hm.trans hl)

theorem G3_of_windows (upper : WindowUpper) (lower : ExcessFloor) : G3 := by
  obtain ⟨c,hc,K,hK⟩ := lower
  obtain ⟨L,hL⟩ := exists_nat_gt (max (3/c) (2:ℝ))
  have hL' : 2 ≤ L := by exact_mod_cast (le_max_right _ _).trans hL.le
  have hLc : 3 ≤ (L:ℝ)*c := (div_le_iff₀ hc).mp ((le_max_left _ _).trans hL.le)
  obtain ⟨C,hC⟩ := cycle_upper upper hL'
  obtain ⟨B,hB⟩ := bounded_average C
  refine ⟨max K B, fun n S hn h1 h2 hS hp hm => ?_⟩
  by_cases hR : oddCount S n ≤ K
  · exact hR.trans (le_max_left _ _)
  have h0 : 0 ≤ total height n S := by
    apply Finset.sum_nonneg
    intro t _
    apply Real.log_nonneg
    exact_mod_cast (T_iter_pos hn t).trans (show T^[t] n ≤ mark (T^[t] n) from Nat.le_add_right _ _)
  have hlow := mul_le_mul_of_nonneg_left
    (hK n S hn h1 h2 hS hp hm (lt_of_not_ge hR)) (Nat.cast_nonneg (α := ℝ) L)
  apply le_trans (hB n S hS hp hm ?_) (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_right hLc h0, hC n S hn hp]

open UniqueFactorizationMonoid

/-- 仅对合并轨道标记乘积要求的局部根基下界。次数 L 固定后才选常数。 -/
def MarkedRadical : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ((L:ℝ) - 2) * height x ≤
      Real.log ((radical (∏ j ∈ range L, mark (T^[j] x)) : ℕ) : ℝ) + C

private theorem mark_pos (n : ℕ) : 0 < mark n := by unfold mark; omega

private theorem shift_height (n j : ℕ) :
    height (T^[j] n) ≤ height n + j * Real.log 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have aux (x : ℕ) : height (T x) ≤ height x + Real.log 3 := by
      have hm : mark (T x) ≤ mark x * 3 := by
        unfold mark T
        split <;> omega
      have hp : 0 < (mark x:ℝ) := by exact_mod_cast mark_pos x
      rw [height, height, ← Real.log_mul hp.ne' (by norm_num)]
      exact Real.log_le_log (by exact_mod_cast mark_pos (T x)) (by exact_mod_cast hm)
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    linarith [aux (T^[j] n)]

/-- 乘积的根基整除各项根基的乘积，因此不必假设各项互质。 -/
theorem radical_to_window (h : MarkedRadical) : WindowUpper := by
  intro L hL
  obtain ⟨C,hC⟩ := h L hL
  refine ⟨C + L * (L * Real.log 3), fun x hx => ?_⟩
  let z (i : ℕ) := mark (T^[i] x)
  have hr : Real.log ((radical (∏ i ∈ range L, z i) : ℕ) : ℝ) ≤
      ∑ i ∈ range L, Real.log ((radical (z i) : ℕ) : ℝ) := by
    have ha (i : ℕ) : 0 < ((radical (z i) : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos _
    rw [← Real.log_prod (s := range L) (f := fun i => ((radical (z i) : ℕ) : ℝ))
      (fun i _ => (ha i).ne')]
    apply Real.log_le_log (by exact_mod_cast Nat.radical_pos _)
    have hd : radical (∏ i ∈ range L, z i) ∣ ∏ i ∈ range L, radical (z i) :=
      radical_prod_dvd
    exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun i _ => Nat.radical_pos _) hd
  have hu : (∑ i ∈ range L, height (T^[i] x)) ≤
      ∑ _i ∈ range L, (height x + (L:ℝ) * Real.log 3) := by
    refine sum_le_sum fun i hi => (shift_height x i).trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le)
      (Real.log_nonneg (by norm_num))
  rw [sum_const, card_range, nsmul_eq_mul] at hu
  unfold total excess
  rw [sum_sub_distrib]
  unfold z at hr
  linarith [hC x hx]

theorem floor_of_G3 (h : G3) : ExcessFloor := by
  obtain ⟨K,hK⟩ := h
  exact ⟨1,one_pos,K,fun n S hn h1 h2 hS hp hm hr =>
    False.elim (hr.not_ge (hK n S hn h1 h2 hS hp hm))⟩

theorem G3_iff_floor (upper : WindowUpper) : G3 ↔ ExcessFloor :=
  ⟨floor_of_G3, G3_of_windows upper⟩

end
end Collatz.G3Marked
