import CollatzLean.EvenDensity

/-!
# 考拉兹猜想的若干等价形式（G8、G9、G12–G15）

| 编号 | 内容 | Lean |
|---|---|---|
| G8 | 每个轨道的奇数步下密度 ≤ 0.55 | `G8_iff` |
| G9 | 每个轨道的 Σ 2ⁱ/4^{Rᵢ} 发散 | `G9_iff` |
| G12 | 每个轨道的奇偶串最终交替 | `G12_iff` |
| G13 | 存在 V : ℕ → ℕ，n > 1 时 V(T n) < V(n) | `G13_iff` |
| G14 | 满足 f ∘ T = f 的实值函数都是常数 | `G14_iff` |
| G15 | 无向图 n — T(n)（正整数上）连通 | `G15_iff` |

这些都 ⇔ 考拉兹猜想；**命题本身未证**。

G8、G9 的关键是轨道的三分法 `orbit_cases`：不到达 1 的轨道要么最终进入一个所有元素 ≥ 3 的
非平凡循环，要么从某步起永远 ≥ 10。

* 非平凡循环（元素都 ≥ 3）：2ᵖ·3ᴷ ≤ 10ᴷ，所以 25K > 14p，即奇数步比例 K/p > 0.56
  （`cycle_odd_ratio`）。
* 永远 ≥ 10：2ʲ·10ᴿ ≤ 31ᴿ·y，奇数步比例 > log 2/log 3.1 ≈ 0.612（`growth_bound`）。

而到达 1 的轨道最终在 1 → 2 → 1 交替，奇数步比例是 1/2。
G10、G11 依赖的乘积 Pₓ(u) 没有给出定义，而且它们对所有有界轨道（包括非平凡循环）都成立，
不和猜想等价，这里不写。
-/

namespace Collatz

open Filter

/-! ## 基础 -/

theorem conjecture_iff_T : CollatzConjecture ↔ ∀ n, 1 ≤ n → TReachesOne n :=
  forall_congr' fun n => imp_congr_right fun _ => reachesOne_iff_T n

/-- 到达 1 在 T 下不变。 -/
theorem tReachesOne_T_iff {n : ℕ} : TReachesOne (T n) ↔ TReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      exact ⟨1, by simp⟩
    | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩

/-- 到达 1 的轨道：2·Rₖ ≤ k + 2(k₀ + 2)。 -/
theorem two_mul_oddCount_le_of_reach {n k0 : ℕ} (h : T^[k0] n = 1) (k : ℕ) :
    2 * oddCount k n ≤ k + 2 * (k0 + 2) := by
  have hper : T^[2] (T^[k0] n) = T^[k0] n := by rw [h]; decide
  have hb := oddCount_mul_le_of_eventually_periodic (by norm_num : 1 ≤ 2) hper k
  have hK : oddCount 2 (T^[k0] n) = 1 := by rw [h]; decide
  rw [hK] at hb
  omega

/-! ## G12：奇偶串最终交替 -/

/-- G12：每个正整数的奇偶串最终交替。 -/
def G12 : Prop := ∀ n, 1 ≤ n → ∃ K, ∀ k, K ≤ k → T^[k] n % 2 ≠ T^[k + 1] n % 2

theorem tReachesOne_of_alternating {n K : ℕ}
    (h : ∀ k, K ≤ k → T^[k] n % 2 ≠ T^[k + 1] n % 2) : TReachesOne n := by
  have key : ∀ x, ∀ k, K ≤ k → T^[k] n = x → x % 2 = 1 → TReachesOne n := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro k hk hx hodd
      by_cases h1 : x = 1
      · exact ⟨k, hx.trans h1⟩
      · have e1 : T^[k + 1] n = (3 * x + 1) / 2 := by
          rw [Function.iterate_succ_apply', hx, T_of_odd hodd]
        have p1 : T^[k + 1] n % 2 = 0 := by
          have := h k hk
          rw [hx] at this
          omega
        have e2 : T^[k + 2] n = (3 * x + 1) / 4 := by
          have e : T^[k + 2] n = T (T^[k + 1] n) := Function.iterate_succ_apply' T (k + 1) n
          rw [e, T_of_even p1, e1]
          omega
        have p2 : T^[k + 2] n % 2 = 1 := by
          have := h (k + 1) (by omega)
          rw [p1, show k + 1 + 1 = k + 2 from rfl] at this
          omega
        exact ih _ (by omega) (k + 2) (by omega) e2 (by rw [← e2]; exact p2)
  rcases Nat.mod_two_eq_zero_or_one (T^[K] n) with h0 | h0
  · exact key _ (K + 1) (by omega) rfl (by have := h K le_rfl; omega)
  · exact key _ K le_rfl rfl h0

theorem alternating_of_reach {n k0 : ℕ} (h : T^[k0] n = 1) :
    ∀ k, k0 ≤ k → T^[k] n % 2 ≠ T^[k + 1] n % 2 := by
  intro k hk
  rw [Function.iterate_succ_apply']
  rcases T_iter_of_reach h k hk with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

theorem G12_iff : G12 ↔ CollatzConjecture := by
  rw [conjecture_iff_T]
  constructor
  · intro h n hn
    obtain ⟨K, hK⟩ := h n hn
    exact tReachesOne_of_alternating hK
  · intro h n hn
    obtain ⟨k0, hk0⟩ := h n hn
    exact ⟨k0, alternating_of_reach hk0⟩

/-! ## G13：Lyapunov 函数 -/

/-- G13：存在 V : ℕ → ℕ，使 n > 1 时 V(T(n)) < V(n)。 -/
def G13 : Prop := ∃ V : ℕ → ℕ, ∀ n, 1 < n → V (T n) < V n

theorem G13_iff : G13 ↔ CollatzConjecture := by
  rw [conjecture_iff_T]
  constructor
  · rintro ⟨V, hV⟩
    suffices ∀ v n, V n = v → 1 ≤ n → TReachesOne n from fun n hn => this _ n rfl hn
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro n hv hn
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      · have hlt := hV n (by omega)
        rw [hv] at hlt
        exact tReachesOne_T_iff.mp (ih _ hlt (T n) rfl (T_pos hn))
  · intro h
    classical
    refine ⟨fun n => if hr : TReachesOne n then Nat.find hr else 0, fun n hn => ?_⟩
    have hr : TReachesOne n := h n (by omega)
    have hr' : TReachesOne (T n) := tReachesOne_T_iff.mpr hr
    dsimp only
    rw [dif_pos hr, dif_pos hr']
    have hs := Nat.find_spec hr
    obtain ⟨j, hj⟩ : ∃ j, Nat.find hr = j + 1 := by
      rcases hk : Nat.find hr with _ | j
      · rw [hk] at hs; simp at hs; omega
      · exact ⟨j, rfl⟩
    rw [hj, Function.iterate_succ_apply] at hs
    rw [hj]
    exact Nat.lt_succ_of_le (Nat.find_min' hr' hs)

/-! ## G14：不变函数都是常数 -/

/-- G14：满足 f(T(n)) = f(n) 的实值函数（在正整数上）都是常数。 -/
def G14 : Prop :=
  ∀ f : ℕ → ℝ, (∀ n, 1 ≤ n → f (T n) = f n) → ∀ m n, 1 ≤ m → 1 ≤ n → f m = f n

theorem G14_iff : G14 ↔ CollatzConjecture := by
  rw [conjecture_iff_T]
  constructor
  · intro h n hn
    classical
    let f : ℕ → ℝ := fun n => if TReachesOne n then 1 else 0
    have hf : ∀ n, 1 ≤ n → f (T n) = f n := fun n _ => by
      simp only [f, tReachesOne_T_iff]
    have := h f hf n 1 hn le_rfl
    have h1 : TReachesOne 1 := ⟨0, rfl⟩
    simp only [f, if_pos h1] at this
    by_contra hc
    rw [if_neg hc] at this
    norm_num at this
  · intro h f hf m n hm hn
    have hiter : ∀ x, 1 ≤ x → ∀ k, f (T^[k] x) = f x := by
      intro x hx k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', hf _ (T_iter_pos hx k), ih]
    obtain ⟨a, ha⟩ := h m hm
    obtain ⟨b, hb⟩ := h n hn
    rw [← hiter m hm a, ← hiter n hn b, ha, hb]

/-! ## G15：Collatz 无向图连通 -/

/-- 正整数上的 Collatz 无向图：n 与 T(n) 相邻。 -/
def collatzGraph : SimpleGraph {n : ℕ // 1 ≤ n} :=
  SimpleGraph.fromRel fun a b => b.1 = T a.1

/-- G15：Collatz 无向图连通。 -/
def G15 : Prop := collatzGraph.Connected

theorem T_ne_self {x : ℕ} (hx : 1 ≤ x) : T x ≠ x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [T_of_even h]; omega
  · rw [T_of_odd h]; omega

theorem G15_iff : G15 ↔ CollatzConjecture := by
  rw [conjecture_iff_T]
  let one : {n : ℕ // 1 ≤ n} := ⟨1, le_rfl⟩
  constructor
  · intro h n hn
    obtain ⟨w⟩ := h.preconnected ⟨n, hn⟩ one
    -- 沿路径「到达 1」保持不变
    have key : ∀ (u v : {n : ℕ // 1 ≤ n}), collatzGraph.Walk u v →
        (TReachesOne u.1 ↔ TReachesOne v.1) := by
      intro u v p
      induction p with
      | nil => rfl
      | cons hadj _ ih =>
        rename_i a b c
        refine Iff.trans ?_ ih
        simp only [collatzGraph, SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with e | e
        · rw [e, tReachesOne_T_iff]
        · rw [e, tReachesOne_T_iff]
    exact (key _ _ w).mpr ⟨0, rfl⟩
  · intro h
    have hstep : ∀ a : {n : ℕ // 1 ≤ n}, collatzGraph.Reachable a ⟨T a.1, T_pos a.2⟩ := by
      intro a
      apply SimpleGraph.Adj.reachable
      rw [collatzGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun e => T_ne_self a.2 (congrArg Subtype.val e).symm, Or.inl rfl⟩
    have hiter : ∀ (a : {n : ℕ // 1 ≤ n}) (k : ℕ),
        collatzGraph.Reachable a ⟨T^[k] a.1, T_iter_pos a.2 k⟩ := by
      intro a k
      induction k with
      | zero => rfl
      | succ k ih =>
        refine ih.trans ?_
        have := hstep ⟨T^[k] a.1, T_iter_pos a.2 k⟩
        convert this using 2
        exact Function.iterate_succ_apply' T k a.1
    have hone : ∀ a : {n : ℕ // 1 ≤ n}, collatzGraph.Reachable a one := by
      intro a
      obtain ⟨k, hk⟩ := h a.1 a.2
      convert hiter a k using 1
      exact Subtype.ext hk.symm
    show collatzGraph.Connected
    rw [SimpleGraph.connected_iff]
    exact ⟨fun a b => (hone a).trans (hone b).symm, ⟨one⟩⟩

/-- G14 ⇔ G15（都等价于猜想）。 -/
theorem G14_iff_G15 : G14 ↔ G15 := G14_iff.trans G15_iff.symm

/-! ## 轨道的三分法 -/

/-- 最终周期的轨道有界。 -/
theorem bounded_of_eventually_periodic {n i p : ℕ} (hp : 1 ≤ p)
    (hper : T^[p] (T^[i] n) = T^[i] n) : ∃ B, ∀ k, T^[k] n ≤ B := by
  refine ⟨(Finset.range (i + p)).sup (fun j => T^[j] n), fun k => ?_⟩
  have hq (q : ℕ) : T^[q * p] (T^[i] n) = T^[i] n := by
    have h : Function.IsPeriodicPt T p (T^[i] n) := hper
    simpa [mul_comm] using (h.mul_const q).eq
  obtain ⟨j, hj, e⟩ : ∃ j < i + p, T^[k] n = T^[j] n := by
    rcases lt_or_ge k i with hk | hk
    · exact ⟨k, by omega, rfl⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      refine ⟨i + d % p, by have := Nat.mod_lt d (show 0 < p by omega); omega, ?_⟩
      have hd : T^[d] (T^[i] n) = T^[d % p] (T^[i] n) := by
        conv_lhs => rw [← Nat.div_add_mod' d p]
        rw [add_comm, Function.iterate_add_apply, hq]
      rw [add_comm i d, Function.iterate_add_apply, hd, add_comm i, Function.iterate_add_apply]
  rw [e]
  exact Finset.le_sup (f := fun j => T^[j] n) (Finset.mem_range.2 hj)

/-- 三分法：到达 1；或最终进入元素都 ≥ 3 的循环；或从某步起永远 ≥ 10。 -/
theorem orbit_cases {n : ℕ} (hn : 1 ≤ n) :
    TReachesOne n ∨
      (∃ i p, 1 ≤ p ∧ T^[p] (T^[i] n) = T^[i] n ∧ ∀ j, 3 ≤ T^[j] (T^[i] n)) ∨
      (∃ k0, ∀ k, 10 ≤ T^[k] (T^[k0] n)) := by
  by_cases hb : ∃ B, ∀ k, T^[k] n ≤ B
  · obtain ⟨B, hB⟩ := hb
    obtain ⟨i, p, hp, hper⟩ := bounded_has_periodic hB
    by_cases hs : ∃ j, T^[j] (T^[i] n) ≤ 2
    · left
      obtain ⟨j, hj⟩ := hs
      have hpos := T_iter_pos hn (j + i)
      rw [Function.iterate_add_apply] at hpos
      rcases (show T^[j] (T^[i] n) = 1 ∨ T^[j] (T^[i] n) = 2 by omega) with h1 | h2
      · exact ⟨j + i, by rw [Function.iterate_add_apply, h1]⟩
      · exact ⟨j + i + 1, by
          rw [Function.iterate_succ_apply', Function.iterate_add_apply, h2, T_two]⟩
    · right; left
      push Not at hs
      exact ⟨i, p, hp, hper, fun j => by have := hs j; omega⟩
  · right; right
    have hinj : Function.Injective fun k => T^[k] n := by
      intro a b hab
      by_contra hne
      apply hb
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · refine bounded_of_eventually_periodic (i := a) (p := b - a) (by omega) ?_
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
        exact hab.symm
      · refine bounded_of_eventually_periodic (i := b) (p := a - b) (by omega) ?_
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
        exact hab
    have hfin : ((fun k => T^[k] n) ⁻¹' {x | x < 10}).Finite :=
      (Set.finite_lt_nat 10).preimage hinj.injOn
    obtain ⟨k0, hk0⟩ := hfin.bddAbove
    refine ⟨k0 + 1, fun k => ?_⟩
    by_contra hlt
    push Not at hlt
    rw [← Function.iterate_add_apply] at hlt
    have := hk0 (show k + (k0 + 1) ∈ (fun k => T^[k] n) ⁻¹' {x | x < 10} from hlt)
    omega

/-! ## 增长估计 -/

/-- 若前 j 步的值都 ≥ t，则 2ʲ·t^R·Tʲ(y) ≤ (3t+1)^R·y，R = jⱼ(y)。 -/
theorem growth_bound {y t : ℕ} :
    ∀ j, (∀ i < j, t ≤ T^[i] y) →
      2 ^ j * t ^ oddCount j y * T^[j] y ≤ (3 * t + 1) ^ oddCount j y * y := by
  intro j
  induction j with
  | zero => intro _; simp [oddCount]
  | succ j ih =>
    intro h
    have ih' := ih fun i hi => h i (by omega)
    have hx := h j (by omega)
    set x := T^[j] y with hxdef
    set R := oddCount j y
    rw [Function.iterate_succ_apply', oddCount, ← hxdef]
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · rw [h0, add_zero, T_of_even h0, pow_succ]
      have : 2 * (x / 2) = x := by omega
      calc 2 ^ j * 2 * t ^ R * (x / 2) = 2 ^ j * t ^ R * (2 * (x / 2)) := by ring
        _ = 2 ^ j * t ^ R * x := by rw [this]
        _ ≤ _ := ih'
    · rw [h1, T_of_odd h1, pow_succ, pow_succ, pow_succ]
      have h2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      have h3 : t * (3 * x + 1) ≤ (3 * t + 1) * x := by nlinarith
      calc 2 ^ j * 2 * (t ^ R * t) * ((3 * x + 1) / 2)
          = 2 ^ j * t ^ R * (t * (2 * ((3 * x + 1) / 2))) := by ring
        _ = 2 ^ j * t ^ R * (t * (3 * x + 1)) := by rw [h2]
        _ ≤ 2 ^ j * t ^ R * ((3 * t + 1) * x) := Nat.mul_le_mul_left _ h3
        _ = (3 * t + 1) * (2 ^ j * t ^ R * x) := by ring
        _ ≤ (3 * t + 1) * ((3 * t + 1) ^ R * y) := Nat.mul_le_mul_left _ ih'
        _ = (3 * t + 1) ^ R * (3 * t + 1) * y := by ring

/-- 元素都 ≥ 3 的循环：奇数步比例 K/p > 14/25 = 0.56。 -/
theorem cycle_odd_ratio {m p : ℕ} (hp : 1 ≤ p) (hper : T^[p] m = m)
    (h3 : ∀ j, 3 ≤ T^[j] m) : 14 * p < 25 * oddCount p m := by
  set K := oddCount p m
  have hg := growth_bound (y := m) (t := 3) p fun i _ => h3 i
  rw [hper] at hg
  have hm : 0 < m := by have := h3 0; simp at this; omega
  have hg' : 2 ^ p * 3 ^ K * m ≤ 10 ^ K * m := by norm_num at hg; exact hg
  have hnat : 2 ^ p * 3 ^ K ≤ 10 ^ K := Nat.le_of_mul_le_mul_right hg' hm
  by_contra hle
  push Not at hle
  set r : ℝ := 10 / 3 with hr
  have hr1 : 1 ≤ r := by norm_num [hr]
  have h2 : (2 : ℝ) ^ p ≤ r ^ K := by
    have : ((2 ^ p * 3 ^ K : ℕ) : ℝ) ≤ ((10 ^ K : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    rw [hr, div_pow, le_div_iff₀ (by positivity)]
    exact this
  have h25 : ((2 : ℝ) ^ 25) ^ p ≤ (r ^ 14) ^ p := by
    calc ((2 : ℝ) ^ 25) ^ p = ((2 : ℝ) ^ p) ^ 25 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (r ^ K) ^ 25 := pow_le_pow_left₀ (by positivity) h2 25
      _ = r ^ (25 * K) := by rw [← pow_mul, mul_comm]
      _ ≤ r ^ (14 * p) := pow_le_pow_right₀ hr1 hle
      _ = (r ^ 14) ^ p := by rw [pow_mul]
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : p ≠ 0)).mp h25
  norm_num [hr] at this

/-- 进入周期 p 的轨道：K·k ≤ p·Rₖ(n) + K·(i + p)。 -/
theorem oddCount_mul_ge_of_eventually_periodic {n i p : ℕ} (hp : 1 ≤ p)
    (hper : T^[p] (T^[i] n) = T^[i] n) (k : ℕ) :
    oddCount p (T^[i] n) * k ≤ p * oddCount k n + oddCount p (T^[i] n) * (i + p) := by
  set m := T^[i] n
  set K := oddCount p m
  rcases lt_or_ge k i with hk | hk
  · nlinarith [Nat.zero_le (p * oddCount k n)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hd : d = (d / p) * p + d % p := (Nat.div_add_mod' d p).symm
    have hr : d % p < p := Nat.mod_lt d (by omega)
    have hqp : T^[(d / p) * p] m = m := by
      have h : Function.IsPeriodicPt T p m := hper
      simpa [mul_comm] using (h.mul_const (d / p)).eq
    have hsplit : oddCount (i + d) n = oddCount i n + (d / p) * K + oddCount (d % p) m := by
      rw [oddCount_add]
      conv_lhs => rw [hd]
      rw [oddCount_add, oddCount_mul_of_periodic hper, hqp]
      ring
    have hdp : d ≤ p * (d / p) + p := by
      have := Nat.div_add_mod d p
      omega
    rw [hsplit]
    nlinarith [Nat.zero_le (oddCount i n), Nat.zero_le (oddCount (d % p) m), Nat.zero_le K]

/-- 永远 ≥ 10 的轨道：2ʲ ≤ (31/10)^R·y。 -/
theorem two_pow_le_of_ge_ten {y : ℕ} (hy : ∀ k, 10 ≤ T^[k] y) (j : ℕ) :
    (2 : ℝ) ^ j ≤ ((31 : ℝ) / 10) ^ oddCount j y * y := by
  have hg := growth_bound (y := y) (t := 10) j fun i _ => hy i
  have hx : 1 ≤ T^[j] y := by have := hy j; omega
  have hnat : 2 ^ j * 10 ^ oddCount j y ≤ 31 ^ oddCount j y * y :=
    le_trans (Nat.le_mul_of_pos_right _ hx) hg
  have : ((2 ^ j * 10 ^ oddCount j y : ℕ) : ℝ) ≤ ((31 ^ oddCount j y * y : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at this
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact this

/-! ## G8：奇数步下密度 ≤ 0.55 -/

/-- 轨道 n 的奇数步下密度 ≤ c：对每个 ε > 0，有无穷多个 k 使 Rₖ ≤ (c + ε)·k。 -/
def OddLowerDensityLE (c : ℝ) (n : ℕ) : Prop :=
  ∀ ε > 0, ∃ᶠ k : ℕ in atTop, (oddCount k n : ℝ) ≤ (c + ε) * k

/-- G8：每个正整数轨道的奇数步下密度 ≤ 0.55。 -/
def G8 : Prop := ∀ n, 1 ≤ n → OddLowerDensityLE (11 / 20) n

/-- 永远 ≥ 10 的轨道：最终 25·Rⱼ > 14·j + A。 -/
theorem eventually_oddCount_gt_of_ge_ten {y : ℕ} (hy : ∀ k, 10 ≤ T^[k] y) (A : ℕ) :
    ∀ᶠ j : ℕ in atTop, 14 * j + A < 25 * oddCount j y := by
  set r : ℝ := 31 / 10 with hr
  have hr1 : 1 ≤ r := by norm_num [hr]
  have hq : 1 < (2 : ℝ) ^ 25 / r ^ 14 := by
    rw [one_lt_div (by positivity)]
    norm_num [hr]
  clear_value r
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (r ^ A * (y : ℝ) ^ 25)
  filter_upwards [ht] with j hj
  by_contra hle
  push Not at hle
  have h2 := two_pow_le_of_ge_ten hy j
  rw [← hr] at h2
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have key : ((2 : ℝ) ^ 25) ^ j ≤ (r ^ 14) ^ j * (r ^ A * (y : ℝ) ^ 25) := by
    calc ((2 : ℝ) ^ 25) ^ j = ((2 : ℝ) ^ j) ^ 25 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (r ^ oddCount j y * y) ^ 25 := pow_le_pow_left₀ (by positivity) h2 25
      _ = r ^ (25 * oddCount j y) * (y : ℝ) ^ 25 := by rw [mul_pow, ← pow_mul, mul_comm 25]
      _ ≤ r ^ (14 * j + A) * (y : ℝ) ^ 25 := by gcongr
      _ = (r ^ 14) ^ j * (r ^ A * (y : ℝ) ^ 25) := by rw [pow_add, pow_mul]; ring
  rw [div_pow] at hj
  have : ((2 : ℝ) ^ 25) ^ j / (r ^ 14) ^ j ≤ r ^ A * (y : ℝ) ^ 25 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- 若 25·Rₖ ≤ 14·k 对无穷多个 k 成立，则轨道到达 1。 -/
theorem tReachesOne_of_frequently {n : ℕ} (hn : 1 ≤ n)
    (hf : ∃ᶠ k : ℕ in atTop, 25 * oddCount k n ≤ 14 * k) : TReachesOne n := by
  rcases orbit_cases hn with h | ⟨i, p, hp, hper, h3⟩ | ⟨k0, hk0⟩
  · exact h
  · exfalso
    have hr := cycle_odd_ratio hp hper h3
    set K := oddCount p (T^[i] n)
    obtain ⟨k, hk, hk'⟩ := frequently_atTop.mp hf (25 * K * (i + p) + 1)
    have hlow := oddCount_mul_ge_of_eventually_periodic hp hper k
    have h1 : (14 * p + 1) * k ≤ 25 * K * k := Nat.mul_le_mul_right k (by omega)
    nlinarith
  · exfalso
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (eventually_oddCount_gt_of_ge_ten hk0 (14 * k0))
    obtain ⟨k, hk, hk'⟩ := frequently_atTop.mp hf (k0 + J)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k0 ≤ k by omega)
    have h1 := hJ j (by omega)
    rw [oddCount_add] at hk'
    omega

theorem G8_iff : G8 ↔ CollatzConjecture := by
  rw [conjecture_iff_T]
  constructor
  · intro h n hn
    apply tReachesOne_of_frequently hn
    refine (h n hn (1 / 100) (by norm_num)).mono fun k hk => ?_
    have : ((25 * oddCount k n : ℕ) : ℝ) ≤ ((14 * k : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · intro h n hn ε hε
    obtain ⟨k0, hk0⟩ := h n hn
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop ⌈((k0 : ℝ) + 2) / ε⌉₊] with k hk
    have hk' : ((k0 : ℝ) + 2) / ε ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hε' : (k0 : ℝ) + 2 ≤ ε * k := by rwa [div_le_iff₀ hε, mul_comm] at hk'
    have hb := two_mul_oddCount_le_of_reach hk0 k
    have hb' : (2 : ℝ) * oddCount k n ≤ k + 2 * (k0 + 2) := by exact_mod_cast hb
    have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith

/-! ## G9：Σ 2ⁱ/4^{Rᵢ} 发散 -/

/-- G9：每个正整数轨道的 Σ 2ⁱ/4^{Rᵢ} 发散。 -/
def G9 : Prop := ∀ n, 1 ≤ n → ¬ Summable (fun i : ℕ => (2 : ℝ) ^ i / 4 ^ oddCount i n)

/-- 若 aₖᵖ ≤ C·rᵏ（0 ≤ r < 1），则 Σ aₖ 收敛。 -/
theorem summable_of_pow_le {a : ℕ → ℝ} {p : ℕ} {C r : ℝ} (hp : p ≠ 0) (ha : ∀ k, 0 ≤ a k)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ∀ k, a k ^ p ≤ C * r ^ k) : Summable a := by
  have hC : 0 ≤ C := by
    have := h 0
    simp only [pow_zero, mul_one] at this
    linarith [pow_nonneg (ha 0) p]
  set s := r ^ ((p : ℝ)⁻¹)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hr0 _
  have hs1 : s < 1 := Real.rpow_lt_one hr0 hr1 (by positivity)
  refine Summable.of_nonneg_of_le ha (fun k => ?_)
    ((summable_geometric_of_lt_one hs0 hs1).mul_left (C ^ ((p : ℝ)⁻¹)))
  have hrk : (r ^ k) ^ ((p : ℝ)⁻¹) = s ^ k := by
    rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr0, mul_comm, Real.rpow_mul hr0,
      Real.rpow_natCast]
  calc a k = (a k ^ p) ^ ((p : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (ha k) hp).symm
    _ ≤ (C * r ^ k) ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (ha k) p) (h k) (by positivity)
    _ = C ^ ((p : ℝ)⁻¹) * s ^ k := by rw [Real.mul_rpow hC (by positivity), hrk]

theorem not_tReachesOne_summable {n : ℕ} (hn : 1 ≤ n) (hnr : ¬ TReachesOne n) :
    Summable (fun i : ℕ => (2 : ℝ) ^ i / 4 ^ oddCount i n) := by
  rcases orbit_cases hn with h | ⟨i, p, hp, hper, h3⟩ | ⟨k0, hk0⟩
  · exact absurd h hnr
  · -- 非平凡循环：aₖᵖ ≤ 4^{K(i+p)}·(1/2)ᵏ
    have hr := cycle_odd_ratio hp hper h3
    set K := oddCount p (T^[i] n)
    refine summable_of_pow_le (p := p) (C := 2 ^ (2 * (K * (i + p)))) (r := 1 / 2) (by omega)
      (fun k => by positivity) (by norm_num) (by norm_num) (fun k => ?_)
    have hlow := oddCount_mul_ge_of_eventually_periodic hp hper k
    have hexp : k * p + k ≤ 2 * (K * (i + p)) + 2 * (oddCount k n * p) := by
      have h1 : (p + 1) * k ≤ 2 * K * k := Nat.mul_le_mul_right k (by omega)
      nlinarith
    rw [div_pow, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, one_div_pow,
      mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by linarith)
  · -- 永远 ≥ 10：(2ʲ/4^{Rⱼ})⁵ ≤ y⁶·(1/2)ʲ
    set y := T^[k0] n
    have hshift : Summable (fun j : ℕ => (2 : ℝ) ^ (j + k0) / 4 ^ oddCount (j + k0) n) := by
      refine summable_of_pow_le (p := 5) (C := ((2 : ℝ) ^ k0) ^ 5 * (y : ℝ) ^ 6) (r := 1 / 2)
        (by norm_num) (fun k => by positivity) (by norm_num) (by norm_num) (fun j => ?_)
      have h2 := two_pow_le_of_ge_ten hk0 j
      set R := oddCount j y
      have hR : (4 : ℝ) ^ R ≤ 4 ^ oddCount (j + k0) n := by
        rw [add_comm j k0, oddCount_add]
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
      -- (2ʲ)⁶ ≤ (4^R)⁵·y⁶
      have h6 : ((2 : ℝ) ^ j) ^ 6 ≤ ((4 : ℝ) ^ R) ^ 5 * (y : ℝ) ^ 6 := by
        calc ((2 : ℝ) ^ j) ^ 6 ≤ (((31 : ℝ) / 10) ^ R * y) ^ 6 :=
              pow_le_pow_left₀ (by positivity) h2 6
          _ = (((31 : ℝ) / 10) ^ 6) ^ R * (y : ℝ) ^ 6 := by rw [mul_pow, ← pow_mul, ← pow_mul,
              mul_comm R]
          _ ≤ ((4 : ℝ) ^ 5) ^ R * (y : ℝ) ^ 6 := by gcongr; norm_num
          _ = ((4 : ℝ) ^ R) ^ 5 * (y : ℝ) ^ 6 := by rw [← pow_mul, ← pow_mul, mul_comm 5]
      calc ((2 : ℝ) ^ (j + k0) / 4 ^ oddCount (j + k0) n) ^ 5
          ≤ ((2 : ℝ) ^ k0 * (2 ^ j / 4 ^ R)) ^ 5 := by
            gcongr
            rw [pow_add, mul_comm, mul_div_assoc]
            gcongr
        _ = ((2 : ℝ) ^ k0) ^ 5 * ((2 : ℝ) ^ j) ^ 5 / ((4 : ℝ) ^ R) ^ 5 := by
            rw [mul_pow, div_pow, mul_div_assoc]
        _ ≤ ((2 : ℝ) ^ k0) ^ 5 * (y : ℝ) ^ 6 * (1 / 2) ^ j := by
            rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : ((2 : ℝ) ^ j) ^ 5 * 2 ^ j = ((2 : ℝ) ^ j) ^ 6 := by ring
            nlinarith [pow_pos (show (0 : ℝ) < 2 ^ k0 by positivity) 5]
    exact (summable_nat_add_iff k0).mp hshift

theorem G9_iff : G9 ↔ CollatzConjecture := by
  rw [conjecture_iff_T]
  constructor
  · intro h n hn
    by_contra hnr
    exact h n hn (not_tReachesOne_summable hn hnr)
  · intro h n hn hs
    obtain ⟨k0, hk0⟩ := h n hn
    set c : ℝ := 1 / 2 ^ (2 * (k0 + 2))
    have hc : 0 < c := by positivity
    have hlow : ∀ k, c ≤ (2 : ℝ) ^ k / 4 ^ oddCount k n := by
      intro k
      have hb := two_mul_oddCount_le_of_reach hk0 k
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, div_le_div_iff₀ (by positivity)
        (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hc))
    linarith [hK K le_rfl, hlow K]

end Collatz
