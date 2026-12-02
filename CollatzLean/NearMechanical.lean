import CollatzLean.LocalRepeat

/-! # 距机械词有限次相邻交换的局部重复界 -/

namespace Collatz

/-- 每一步可交换一对循环相邻位，包括末位和首位。 -/
inductive CyclicSwapChain (S : ℕ) (base : ℕ → Bool) : ℕ → (ℕ → Bool) → Prop
  | base : CyclicSwapChain S base 0 base
  | swap {d : ℕ} {w : ℕ → Bool} (h : CyclicSwapChain S base d w) (p : ℕ) (hp : p < S) :
      CyclicSwapChain S base (d + 1) (fun t => w (Equiv.swap p ((p + 1) % S) t))

private def coveredByPairs (S : ℕ) (B : Finset ℕ) (u v : ℕ → Bool) : Prop :=
  ∀ t < S, u t ≠ v t → ∃ p ∈ B, t = p % S ∨ t = (p + 1) % S

private theorem unshift_eq {S q x y : ℕ} (hx : x < S) (hq : q < S)
    (he : (x + q) % S = y % S) : x = (y + S - q) % S := by
  have ht : y + S - q + q = y + S := by omega
  have hr : x + q ≡ (y + S - q) % S + q [MOD S] := by
    change (x + q) % S = ((y + S - q) % S + q) % S
    rw [he, Nat.mod_add_mod, ht, Nat.add_mod_right]
  have hc := Nat.ModEq.add_right_cancel' q hr
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_mod] using hc

private def inCyclicPair (S p t : ℕ) : Prop := t = p % S ∨ t = (p + 1) % S

private theorem changed_comparison {S p q t : ℕ} {w : ℕ → Bool} (hp : p < S) (hq : q < S)
    (ht : t < S) :
    let v := fun i => w (Equiv.swap p ((p + 1) % S) i)
    v t ≠ v ((t + q) % S) →
    inCyclicPair S p t ∨ inCyclicPair S (p + S - q) t ∨ w t ≠ w ((t + q) % S) := by
  intro v hdiff
  let u := (t + q) % S
  by_cases ht0 : t = p
  · exact Or.inl (Or.inl (by rw [Nat.mod_eq_of_lt hp, ht0]))
  by_cases ht1 : t = (p + 1) % S
  · exact Or.inl (Or.inr ht1)
  by_cases hu0 : u = p
  · have hum : (t + q) % S = p % S := by rwa [Nat.mod_eq_of_lt hp]
    exact Or.inr (Or.inl (Or.inl (unshift_eq ht hq hum)))
  by_cases hu1 : u = (p + 1) % S
  · have htt : t = (p + 1 + S - q) % S := unshift_eq ht hq hu1
    exact Or.inr (Or.inl (Or.inr (by simpa only [show p + 1 + S - q = p + S - q + 1 by omega] using htt)))
  change w (Equiv.swap p ((p + 1) % S) t) ≠ w (Equiv.swap p ((p + 1) % S) u) at hdiff
  rw [Equiv.swap_apply_of_ne_of_ne ht0 ht1, Equiv.swap_apply_of_ne_of_ne hu0 hu1] at hdiff
  exact Or.inr (Or.inr hdiff)

private theorem rotation_cover_after_swaps {S q d : ℕ} {base w : ℕ → Bool}
    (hq : q < S) {B : Finset ℕ}
    (hb : coveredByPairs S B base (fun t => base ((t + q) % S)))
    (h : CyclicSwapChain S base d w) :
    ∃ C : Finset ℕ, C.card ≤ B.card + 2 * d ∧
      coveredByPairs S C w (fun t => w ((t + q) % S)) := by
  induction h with
  | base => exact ⟨B, by simp, hb⟩
  | @swap d v h p hp ih =>
    obtain ⟨C, hC, hv⟩ := ih
    let p' := p + S - q
    refine ⟨insert p (insert p' C), ?_, ?_⟩
    · have h1 := Finset.card_insert_le p (insert p' C)
      have h2 := Finset.card_insert_le p' C
      omega
    · intro t ht hdiff
      rcases changed_comparison hp hq ht hdiff with ht0 | ht1 | hold
      · exact ⟨p, by simp, ht0⟩
      · exact ⟨p', by simp, ht1⟩
      · obtain ⟨z, hz, he⟩ := hv t ht hold
        exact ⟨z, by simp [hz], he⟩

private def starts_hitting_pair (S p L : ℕ) : Finset ℕ :=
  (Finset.range (L + 1)).image (fun t => (p + S + 1 - t) % S)

private theorem mem_starts_hitting_pair {S p L i t : ℕ} (hi : i < S) (hL : L ≤ S) (ht : t < L)
    (hh : inCyclicPair S p ((i + t) % S)) : i ∈ starts_hitting_pair S p L := by
  have htS : t < S := ht.trans_le hL
  rcases hh with h | h
  · have he := unshift_eq hi htS h
    exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), by
      rw [he, show p + S + 1 - (t + 1) = p + S - t by omega]⟩
  · have he := unshift_eq hi htS h
    exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), by
      rw [he, show p + S + 1 - t = p + 1 + S - t by omega]⟩

/-- 固定移位和长度，收集交换前共享、交换后失配的所有起点。 -/
noncomputable def lostCyclicWindows (w v : ℕ → Bool) (S q L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range S).filter (fun i =>
    SharedCyclicWindow w S i (i + q) L ∧ ¬ SharedCyclicWindow v S i (i + q) L)

/-- 固定移位 q 和长度 L 后，一次循环相邻交换至多破坏 2(L+1) 个原先匹配的起点。 -/
theorem cyclic_swap_lost_windows_le {S p q L : ℕ} {w : ℕ → Bool}
    (hp : p < S) (hq : q < S) (hL : L ≤ S) :
    let v := fun t => w (Equiv.swap p ((p + 1) % S) t)
    (lostCyclicWindows w v S q L).card ≤ 2 * (L + 1) := by
  classical
  intro v
  let A := starts_hitting_pair S p L
  let B := starts_hitting_pair S (p + S - q) L
  have hsub : lostCyclicWindows w v S q L ⊆ A ∪ B := by
    intro i hi
    unfold lostCyclicWindows at hi
    obtain ⟨hi, hwas, hnot⟩ := Finset.mem_filter.mp hi
    have hiS := Finset.mem_range.mp hi
    unfold SharedCyclicWindow at hnot
    push Not at hnot
    obtain ⟨t, ht, hne⟩ := hnot
    have hnext : (((i + t) % S) + q) % S = (i + q + t) % S := by
      rw [Nat.mod_add_mod, show i + t + q = i + q + t by omega]
    have hdiff : v ((i + t) % S) ≠ v ((((i + t) % S) + q) % S) := by rwa [hnext]
    rcases changed_comparison hp hq (Nat.mod_lt _ (by omega)) hdiff with ha | hb | hsame
    · exact Finset.mem_union_left _ (mem_starts_hitting_pair hiS hL ht ha)
    · exact Finset.mem_union_right _ (mem_starts_hitting_pair hiS hL ht hb)
    · rw [hnext] at hsame
      exact (hsame (hwas t ht)).elim
  have hcard (r : ℕ) : (starts_hitting_pair S r L).card ≤ L + 1 := by
    unfold starts_hitting_pair
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have ha : A.card ≤ L + 1 := hcard p
  have hb : B.card ≤ L + 1 := hcard (p + S - q)
  omega

private theorem test_blocks_same {L a b x y : ℕ}
    (hx0 : a * (L + 1) ≤ x) (hx1 : x < a * (L + 1) + L)
    (hy0 : b * (L + 1) ≤ y) (hy1 : y < b * (L + 1) + L)
    (hxy : x ≤ y + 1) (hyx : y ≤ x + 1) : a = b := by
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have h := Nat.mul_le_mul_right (L + 1) (show a + 1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega
  · have h := Nat.mul_le_mul_right (L + 1) (show b + 1 ≤ a by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

private theorem common_block_of_pair_cover {S L m : ℕ} (hL : 0 < L)
    (hm : m * (L + 1) ≤ S) {B : Finset ℕ} (hB : B.card < m)
    {u v : ℕ → Bool} (hc : coveredByPairs S B u v) :
    ∃ i, i < S ∧ i + L ≤ S ∧ ∀ t < L, u (i + t) = v (i + t) := by
  classical
  by_contra! hno
  have hblock (a : Fin m) : a.val * (L + 1) + L < S := by
    have h := Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt a.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h
    omega
  have hhit (a : Fin m) : ∃ p ∈ B, ∃ x, a.val * (L + 1) ≤ x ∧ x < a.val * (L + 1) + L ∧
      (x = p % S ∨ x = (p + 1) % S) := by
    obtain ⟨t, ht, hdiff⟩ := hno (a.val * (L + 1)) (by have := hblock a; omega) (hblock a).le
    obtain ⟨p, hp, he⟩ := hc _ (by have := hblock a; omega) hdiff
    exact ⟨p, hp, a.val * (L + 1) + t, by omega, by omega, he⟩
  choose p hp x hx0 hx1 hpair using hhit
  let f (a : Fin m) : B := ⟨p a, hp a⟩
  have hfin : Function.Injective f := by
    intro a b he
    have hpeq : p a = p b := congrArg Subtype.val he
    have hpairb := hpair b
    rw [← hpeq] at hpairb
    have hclose : x a ≤ x b + 1 ∧ x b ≤ x a + 1 := by
      rcases hpair a with ha | ha <;> rcases hpairb with hb | hb
      · omega
      · have hnext : (p a + 1) % S = p a % S + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by have := hx1 a; have := hblock a; omega)]
        omega
      · have hnext : (p a + 1) % S = p a % S + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by have := hx1 b; have := hblock b; omega)]
        omega
      · omega
    exact Fin.ext (test_blocks_same (hx0 a) (hx1 a) (hx0 b) (hx1 b) hclose.1 hclose.2)
  have hcard : m ≤ B.card := by simpa using Fintype.card_le_of_injective f hfin
  omega

private theorem shared_window_of_rotation_cover {S q M : ℕ} {w : ℕ → Bool} {C : Finset ℕ}
    (hq0 : 0 < q) (hq : q < S) (hC : C.card < M)
    (hc : coveredByPairs S C w (fun t => w ((t + q) % S))) :
    ∃ i j : ℕ, i < S ∧ j < S ∧ i ≠ j ∧ SharedCyclicWindow w S i j (S / M - 1) := by
  have hS : 0 < S := by omega
  let L := S / M - 1
  have hdiff (i : ℕ) (hi : i < S) : i ≠ (i + q) % S := by
    intro he
    have hmod : i + q ≡ i + 0 [MOD S] := by
      change (i + q) % S = (i + 0) % S
      rw [Nat.add_zero, ← he, Nat.mod_eq_of_lt hi]
    have hq' := Nat.ModEq.add_left_cancel' i hmod
    have : q = 0 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hq] using hq'
    omega
  by_cases hL : L = 0
  · refine ⟨0, (0 + q) % S, hS, Nat.mod_lt _ hS, hdiff 0 hS, ?_⟩
    intro t ht
    change t < L at ht
    omega
  · have hL1 : L + 1 = S / M := by dsimp only [L] at *; omega
    have hmult : M * (L + 1) ≤ S := by
      rw [hL1, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    obtain ⟨i, hi, hiL, hmatch⟩ :=
      common_block_of_pair_cover (Nat.pos_of_ne_zero hL) hmult hC hc
    refine ⟨i, (i + q) % S, hi, Nat.mod_lt _ hS, hdiff i hi, ?_⟩
    intro t ht
    change t < L at ht
    have hti : i + t < S := by omega
    rw [Nat.mod_eq_of_lt hti, Nat.mod_add_mod, show i + q + t = i + t + q by omega]
    exact hmatch t ht

/-- 与某个非零旋转仅在少量位置失配的串具有公共未来窗口。 -/
theorem shared_window_of_rotation_mismatches {S q K : ℕ} {w : ℕ → Bool}
    (hq0 : 0 < q) (hq : q < S)
    (hm : ((Finset.range S).filter fun t => w t ≠ w ((t + q) % S)).card < K) :
    ∃ i j : ℕ, i < S ∧ j < S ∧ i ≠ j ∧ SharedCyclicWindow w S i j (S / K - 1) := by
  apply shared_window_of_rotation_cover hq0 hq hm
  intro t ht hdiff
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hdiff⟩,
    Or.inl (Nat.mod_eq_of_lt ht).symm⟩

private theorem repeated_slope_cover {S R a d : ℕ} {w : ℕ → Bool} (hRS : R < S)
    (hcop : ¬ Nat.Coprime R S) (h : CyclicSwapChain S (mechanicalWord S R a) d w) :
    ∃ q, 0 < q ∧ q < S ∧ ∃ C : Finset ℕ, C.card ≤ 2 * d ∧
      coveredByPairs S C w (fun t => w ((t + q) % S)) := by
  obtain ⟨q, hq0, hq, he⟩ := mechanical_word_exact_short_rotation hRS hcop a
  have hb : coveredByPairs S ∅ (mechanicalWord S R a)
      (fun t => mechanicalWord S R a ((t + q) % S)) := by
    intro t _ hne
    exact (hne (he t).symm).elim
  obtain ⟨C, hcard, hcover⟩ := rotation_cover_after_swaps hq hb h
  exact ⟨q, hq0, hq, C, by simpa using hcard, hcover⟩

/-- 距任意斜率机械词 d 次循环相邻交换时，存在两个不同起点共享
至少 ⌊S/(2d+2)⌋−1 位未来。长度按自然数截断减法计算。 -/
theorem near_mechanical_shared_window {S R a d : ℕ} {w : ℕ → Bool}
    (hR0 : 0 < R) (hRS : R < S)
    (h : CyclicSwapChain S (mechanicalWord S R a) d w) :
    ∃ i j : ℕ, i < S ∧ j < S ∧ i ≠ j ∧ SharedCyclicWindow w S i j (S / (2 * d + 2) - 1) := by
  by_cases hcop : Nat.Coprime R S
  · obtain ⟨q, p, hq0, hq, hp, hm⟩ := mechanical_word_close_rotation hR0 hRS hcop a
    have hbase : coveredByPairs S {p} (mechanicalWord S R a)
        (fun t => mechanicalWord S R a ((t + q) % S)) := by
      intro t ht hne
      exact ⟨p, by simp, by simpa only [Nat.mod_eq_of_lt hp] using hm t ht hne⟩
    obtain ⟨C, hC, hc⟩ := rotation_cover_after_swaps hq hbase h
    exact shared_window_of_rotation_cover hq0 hq (by simp at hC; omega) hc
  · obtain ⟨q, hq0, hq, C, hC, hc⟩ := repeated_slope_cover hRS hcop h
    exact shared_window_of_rotation_cover hq0 hq (by omega) hc

/-- 非互素斜率的出发词已有精确短周期，因此窗口下界可用分母 2d+1。 -/
theorem near_mechanical_shared_window_repeated {S R a d : ℕ} {w : ℕ → Bool}
    (hRS : R < S) (hcop : ¬ Nat.Coprime R S) (h : CyclicSwapChain S (mechanicalWord S R a) d w) :
    ∃ i j : ℕ, i < S ∧ j < S ∧ i ≠ j ∧ SharedCyclicWindow w S i j (S / (2 * d + 1) - 1) := by
  obtain ⟨q, hq0, hq, C, hC, hc⟩ := repeated_slope_cover hRS hcop h
  exact shared_window_of_rotation_cover hq0 hq (by omega) hc

/-- 从第 0 位到第 i 位的线性对数偏差。 -/
noncomputable def wordDrift (w : ℕ → Bool) (i : ℕ) : ℝ := (wOdd w i : ℝ) * Real.logb 2 3 - i

private theorem abs_div_le_one_of_bounds {x y z : ℝ} (hz : 0 < z)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ z) (hy : y ≤ z) :
    |(x - y) / z| ≤ 1 := by
  rw [abs_div, abs_of_pos hz, div_le_one hz]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem mechanical_drift_le {S R : ℕ} (hRS : R < S) (a : ℕ) {i j : ℕ}
    (hi : i ≤ S) (hj : j ≤ S) :
    wordDrift (mechanicalWord S R a) i - wordDrift (mechanicalWord S R a) j ≤
      |(S : ℝ) - R * Real.logb 2 3| + Real.logb 2 3 := by
  let w := mechanicalWord S R a
  let α := Real.logb 2 3
  let δ : ℝ := S - R * α
  let residue := fun t => (t * R + a) % S
  have hS : 0 < S := by omega
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hα : 0 ≤ α := Real.logb_nonneg (by norm_num) (by norm_num)
  have hdiv (t : ℕ) : (residue t : ℝ) + S * ((wOdd w t : ℝ) + ((a / S : ℕ) : ℝ)) =
      (t : ℝ) * R + a := by
    have h := Nat.mod_add_div (t * R + a) S
    rw [← mechanical_word_prefix_count hRS a t] at h
    exact_mod_cast h
  have hcnt : ((wOdd w i : ℝ) - wOdd w j) * S =
      ((i : ℝ) - j) * R + ((residue j : ℝ) - residue i) := by
    linear_combination (hdiv i) - (hdiv j)
  have heq : wordDrift w i - wordDrift w j =
      (((j : ℝ) - i) / S) * δ + (((residue j : ℝ) - residue i) / S) * α := by
    field_simp [hSr.ne']
    dsimp only [wordDrift, δ, α]
    linear_combination Real.logb 2 3 * hcnt
  have hiR : (i : ℝ) ≤ S := by exact_mod_cast hi
  have hjR : (j : ℝ) ≤ S := by exact_mod_cast hj
  have hres (t : ℕ) : (residue t : ℝ) ≤ S := by
    exact_mod_cast (Nat.mod_lt (t * R + a) hS).le
  have htime : |((j : ℝ) - i) / S| ≤ 1 :=
    abs_div_le_one_of_bounds hSr (by positivity) (by positivity) hjR hiR
  have hrem : |((residue j : ℝ) - residue i) / S| ≤ 1 :=
    abs_div_le_one_of_bounds hSr (by positivity) (by positivity) (hres j) (hres i)
  calc
    wordDrift w i - wordDrift w j = _ := heq
    _ ≤ |(((j : ℝ) - i) / S) * δ| + |(((residue j : ℝ) - residue i) / S) * α| :=
      (le_abs_self _).trans (abs_add_le _ _)
    _ ≤ |δ| + α := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα]
      simpa only [one_mul] using
        add_le_add (mul_le_mul_of_nonneg_right htime (abs_nonneg δ)) (mul_le_mul_of_nonneg_right hrem hα)

/-- 交换两位只改变分隔两位的前缀计数。 -/
theorem odd_swap_error {p q : ℕ} (hpq : p < q) (w : ℕ → Bool) (i : ℕ) :
    (wOdd (fun t => w (Equiv.swap p q t)) i : ℤ) - wOdd w i =
      if p < i ∧ i ≤ q then (bit (w q) : ℤ) - bit (w p) else 0 := by
  induction i with
  | zero => simp [wOdd]
  | succ i ih =>
    have he :
        (wOdd (fun t => w (Equiv.swap p q t)) (i + 1) : ℤ) - wOdd w (i + 1) =
          ((wOdd (fun t => w (Equiv.swap p q t)) i : ℤ) - wOdd w i) +
          ((bit (w (Equiv.swap p q i)) : ℤ) - bit (w i)) := by
      simp only [wOdd, Nat.cast_add]
      ring
    rw [he, ih]
    by_cases hip : i = p
    · subst i
      simp [show p + 1 ≤ q by omega]
    by_cases hiq : i = q
    · subst i
      simp [hpq]
    have hcond : (p < i + 1 ∧ i + 1 ≤ q) ↔ (p < i ∧ i ≤ q) := by omega
    simp only [Equiv.swap_apply_of_ne_of_ne hip hiq, sub_self, add_zero, hcond]

/-- 循环相邻交换保持整圈的奇数步数。 -/
theorem cyclic_swap_chain_wOdd {S d : ℕ} {base w : ℕ → Bool} (h : CyclicSwapChain S base d w) :
    wOdd w S = wOdd base S := by
  induction h with
  | base => rfl
  | @swap d v _ p hp ih =>
    let q := (p + 1) % S
    have hq : q < S := Nat.mod_lt _ (by omega)
    have he : (wOdd (fun t => v (Equiv.swap p q t)) S : ℤ) - wOdd v S = 0 := by
      rcases lt_trichotomy p q with hpq | heq | hqp
      · rw [odd_swap_error hpq]
        simp [show ¬ S ≤ q by omega]
      · simp [heq]
      · rw [Equiv.swap_comm p q, odd_swap_error hqp]
        simp [show ¬ S ≤ p by omega]
    exact (show wOdd (fun t => v (Equiv.swap p q t)) S = wOdd v S by
      exact_mod_cast (sub_eq_zero.mp he)).trans ih

/-- 交换两位只改变分隔两位的前缀计数。 -/
theorem odd_swap_error_difference (w : ℕ → Bool) (p q i j : ℕ) :
    let v := fun t => w (Equiv.swap p q t)
    ((wOdd v i : ℤ) - wOdd w i) - ((wOdd v j : ℤ) - wOdd w j) ≤ 1 := by
  have hsorted {a b : ℕ} (h : a < b) :
      ((wOdd (fun t => w (Equiv.swap a b t)) i : ℤ) - wOdd w i) -
        ((wOdd (fun t => w (Equiv.swap a b t)) j : ℤ) - wOdd w j) ≤ 1 := by
    rw [odd_swap_error h w i, odd_swap_error h w j]
    have ha := bit_le_one (w a)
    have hb := bit_le_one (w b)
    split_ifs <;> omega
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact hsorted hpq
  · simp
  · simpa only [Equiv.swap_comm q p] using hsorted hqp

private theorem swap_drift_diff_le (w : ℕ → Bool) (p q i j : ℕ) :
    let v := fun t => w (Equiv.swap p q t)
    wordDrift v i - wordDrift v j ≤ wordDrift w i - wordDrift w j + Real.logb 2 3 := by
  intro v
  have h : ((wOdd v i : ℝ) - wOdd w i) - ((wOdd v j : ℝ) - wOdd w j) ≤ 1 := by
    exact_mod_cast (odd_swap_error_difference w p q i j)
  have hα := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 3)
  unfold wordDrift
  nlinarith [mul_le_mul_of_nonneg_right h hα]

private theorem near_mechanical_drift_le {S R a d : ℕ} {w : ℕ → Bool}
    (hRS : R < S) (h : CyclicSwapChain S (mechanicalWord S R a) d w)
    {i j : ℕ} (hi : i ≤ S) (hj : j ≤ S) :
    wordDrift w i - wordDrift w j ≤
      |(S : ℝ) - R * Real.logb 2 3| + ((d : ℝ) + 1) * Real.logb 2 3 := by
  induction h with
  | base => simpa using mechanical_drift_le hRS a hi hj
  | @swap d v _ p _ ih =>
    have hs := swap_drift_diff_le v p ((p + 1) % S) i j
    push_cast
    linarith

/-- 两两差的上界也控制由三个编号定义的局部宽度。 -/
theorem localRepeatWidth_le_of_pairwise {f : ℕ → ℝ} {i j S : ℕ} {W : ℝ}
    (hi : i ≤ S) (hj : j ≤ S) (h : ∀ x ≤ S, ∀ y ≤ S, f x - f y ≤ W) :
    localRepeatWidth f i j ≤ W := by
  let I : Finset ℕ := {0, i, j}
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  have hle (t : ℕ) (ht : t ∈ I) : t ≤ S := by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> omega
  obtain ⟨x, hx, heX⟩ := Finset.exists_mem_eq_sup' hI f
  obtain ⟨y, hy, heY⟩ := Finset.exists_mem_eq_inf' hI f
  change I.sup' hI f - I.inf' hI f ≤ _
  rw [heX, heY]
  exact h x (hle x hx) y (hle y hy)

/-- 从机械词出发的相邻交换链控制任意一对位置的局部宽度。 -/
theorem near_mechanical_width {S R a d i j : ℕ} {w : ℕ → Bool}
    (hRS : R < S) (h : CyclicSwapChain S (mechanicalWord S R a) d w) (hi : i ≤ S) (hj : j ≤ S) :
    localRepeatWidth (wordDrift w) i j ≤
      |(S : ℝ) - R * Real.logb 2 3| + ((d : ℝ) + 1) * Real.logb 2 3 := by
  exact localRepeatWidth_le_of_pairwise hi hj fun _ hx _ hy =>
    near_mechanical_drift_le hRS h hx hy

/-- 统一的 f 与 g 界，由同一对不同位置同时实现。 -/
theorem near_mechanical_local_repeat {S R a d : ℕ} {w : ℕ → Bool}
    (hR0 : 0 < R) (hRS : R < S)
    (h : CyclicSwapChain S (mechanicalWord S R a) d w) :
    wOdd w S = R ∧ ∃ i j : ℕ, i < S ∧ j < S ∧ i ≠ j ∧
      SharedCyclicWindow w S i j (S / (2 * d + 2) - 1) ∧
      localRepeatWidth (wordDrift w) i j ≤
        |(S : ℝ) - R * Real.logb 2 3| + ((d : ℝ) + 1) * Real.logb 2 3 := by
  obtain ⟨i, j, hi, hj, hne, hwindow⟩ := near_mechanical_shared_window hR0 hRS h
  exact ⟨(cyclic_swap_chain_wOdd h).trans (mechanical_word_wOdd hRS a),
    i, j, hi, hj, hne, hwindow, near_mechanical_width hRS h hi.le hj.le⟩

end Collatz
