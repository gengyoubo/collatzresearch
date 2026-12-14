import CollatzLean.G378

/-! # G3.2：标记整数的重复素因子对数占比有统一正下界

用扩展实数上的尾部下确界定义下极限。若奇数步数已经有界，
空尾部的下确界为 ⊤。原命题仍待证。 -/

namespace Collatz
open G3Marked Finset UniqueFactorizationMonoid
noncomputable section

namespace G3_2

/-- 带起点的非平凡正整数循环，S 必须是最小周期。 -/
structure Cycle where
  n : ℕ
  S : ℕ
  pos : 1 ≤ n
  ne1 : n ≠ 1
  ne2 : n ≠ 2
  len : 1 ≤ S
  closed : T^[S] n = n
  minimal : ∀ q, 0 < q → q < S → T^[q] n ≠ n

def Cycle.R (γ : Cycle) := oddCount γ.S γ.n

/-- 分子对每个标记单独取根基，分母在整圈所有合并步上求和。 -/
def Cycle.ratio (γ : Cycle) : ℝ :=
  total excess γ.n γ.S / total height γ.n γ.S

theorem mark_ge_one (x : ℕ) : 1 ≤ mark x := by unfold mark; omega

theorem Cycle.height_pos (γ : Cycle) : 0 < total height γ.n γ.S := by
  apply Finset.sum_pos'
  · intro t _
    apply Real.log_nonneg
    exact_mod_cast mark_ge_one _
  · refine ⟨0, mem_range.mpr γ.len, ?_⟩
    have hn : 1 < mark γ.n := by
      have := γ.pos
      have := γ.ne1
      unfold mark
      omega
    apply Real.log_pos
    exact_mod_cast hn

theorem Cycle.ratio_bounds (γ : Cycle) : 0 ≤ γ.ratio ∧ γ.ratio ≤ 1 := by
  have aux (x : ℕ) : 0 ≤ excess x ∧ excess x ≤ height x := by
    have hp := Nat.radical_pos (mark x)
    have hle : radical (mark x) ≤ mark x :=
      Nat.le_of_dvd (mark_ge_one x) radical_dvd_self
    unfold excess height
    exact ⟨sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hle)),
      sub_le_self _ (Real.log_nonneg (by exact_mod_cast hp))⟩
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => (aux _).1) γ.height_pos.le
  · exact (div_le_one γ.height_pos).mpr (sum_le_sum fun i _ => (aux _).2)

def tailInf (K : ℕ) : EReal :=
  ⨅ γ : Cycle, ⨅ _ : K < γ.R, (γ.ratio : EReal)

/-- 下极限按所有奇数步数超过 K 的循环取下确界，再对 K 取上确界。 -/
def lowerLimit : EReal := ⨆ K : ℕ, tailInf K

theorem lowerLimit_nonneg : 0 ≤ lowerLimit := by
  refine le_trans ?_ (le_iSup tailInf 0)
  exact le_iInf fun γ => le_iInf fun _ => EReal.coe_nonneg.mpr γ.ratio_bounds.1

end G3_2

/-- **G3.2**：当 R 趋于无穷时，逐点重复素因子对数占比的下极限严格为正。 -/
def G3_2 : Prop := 0 < G3_2.lowerLimit

namespace G3_2

theorem iff_uniform : G3_2 ↔
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ γ : Cycle, K < γ.R → c ≤ γ.ratio := by
  unfold G3_2 lowerLimit
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨K,hK⟩
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hK
    refine ⟨c,EReal.coe_pos.mp hc,K,fun γ hγ => EReal.coe_le_coe_iff.mp ?_⟩
    exact hc'.le.trans (iInf_le_of_le γ (iInf_le _ hγ))
  · rintro ⟨c,hc,K,hK⟩
    refine ⟨K,lt_of_lt_of_le (EReal.coe_pos.mpr hc) ?_⟩
    exact le_iInf fun γ => le_iInf fun hγ => EReal.coe_le_coe (hK γ hγ)

/-- 两种写法的等价性不依赖窗口上界。 -/
theorem iff_excessFloor : G3_2 ↔ ExcessFloor := by
  rw [iff_uniform]
  constructor
  · rintro ⟨c,hc,K,hK⟩
    refine ⟨c,hc,K,fun n S hn h1 h2 hS hp hm hr => ?_⟩
    let γ : Cycle := ⟨n,S,hn,h1,h2,hS,hp,hm⟩
    exact (le_div_iff₀ γ.height_pos).mp (hK γ hr)
  · rintro ⟨c,hc,K,hK⟩
    exact ⟨c,hc,K,fun γ hγ => (le_div_iff₀ γ.height_pos).mpr
      (hK γ.n γ.S γ.pos γ.ne1 γ.ne2 γ.len γ.closed γ.minimal hγ)⟩

/-- 恰在奇数步数有界时出现空尾部。 -/
theorem limit_top_iff : lowerLimit = ⊤ ↔ G3 := by
  constructor
  · intro h
    have hu : (1:EReal) < lowerLimit := by
      rw [h]
      exact EReal.coe_lt_top (1:ℝ)
    unfold lowerLimit at hu
    obtain ⟨K,hK⟩ := lt_iSup_iff.mp hu
    refine ⟨K,fun n S hn h1 h2 hS hp hm => ?_⟩
    let γ : Cycle := ⟨n,S,hn,h1,h2,hS,hp,hm⟩
    by_contra! hr
    have he : tailInf K ≤ (γ.ratio:EReal) := iInf_le_of_le γ (iInf_le _ hr)
    exact hK.not_ge (he.trans (by exact_mod_cast γ.ratio_bounds.2))
  · rintro ⟨K,hK⟩
    refine top_unique (le_trans ?_ (le_iSup tailInf K))
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    exact False.elim (hγ.not_ge (hK γ.n γ.S γ.pos γ.ne1 γ.ne2 γ.len γ.closed γ.minimal))

theorem of_G3 (h : G3) : G3_2 := iff_excessFloor.mpr (floor_of_G3 h)

theorem iff_G3 (upper : WindowUpper) : G3_2 ↔ G3 :=
  iff_excessFloor.trans (G3_iff_floor upper).symm

theorem goals (localBound : MarkedRadical) (h : G3_2) : G3 ∧ G7 ∧ G8 :=
  G378.of_radical_and_floor localBound (iff_excessFloor.mp h)

/-- 若窗口上界成立且 G3 失败，那么下极限只能为零。 -/
theorem limit_zero (upper : WindowUpper) (h : ¬ G3) : lowerLimit = 0 :=
  le_antisymm (le_of_not_gt fun hpos => h ((iff_G3 upper).mp hpos)) lowerLimit_nonneg

end G3_2
end
end Collatz
