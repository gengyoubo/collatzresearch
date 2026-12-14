import CollatzLean.G9
import CollatzLean.BlockCycles

/-! # G9：给定偶数步数的弧能包含多少个奇数步
只用初等轨道恒等式证明有限估计。 -/
namespace Collatz.G9Width
open Real
noncomputable section

def height (n : ℕ) := logb 2 ((n : ℝ)+1)

/-- 先走 a 个奇数步，若还有偶数步，经过一个偶数步后递归。
    允许连续 0 及空的首尾奇数段。 -/
inductive Arc : ℕ → ℕ → ℕ → Prop
  | last {n a : ℕ} (h : ∀ i < a, T^[i] n % 2 = 1) : Arc n a 0
  | step {n a r b : ℕ} (h : ∀ i < a, T^[i] n % 2 = 1)
      (he : T^[a] n % 2 = 0) (tail : Arc (T (T^[a] n)) r b) :
      Arc n (a+r) (b+1)

def budget : ℕ → ℝ
  | 0 => 1
  | b+1 => 1 + (8/5)*budget b

theorem budget_pos (b : ℕ) : 0 < budget b := by
  induction b with
  | zero => norm_num [budget]
  | succ b ih => rw [budget]; positivity

theorem odd_length {n a : ℕ} (h : ∀ i < a, T^[i] n % 2 = 1) :
    (a : ℝ) ≤ height n := by
  have hd := Nat.le_of_dvd (Nat.succ_pos _) (BlockCycles.two_pow_dvd_succ h)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) (show (2:ℝ)^a ≤ (n:ℝ)+1 by exact_mod_cast hd)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hl
  exact hl

theorem growth (n a : ℕ) : height (T^[a] n) ≤ height n + (3/5)*(a:ℝ) := by
  have hc : logb 2 3 ≤ (8:ℝ)/5 := by
    have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
      (by norm_num : (3:ℝ)^5 ≤ 2^8)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num)] at h
    norm_num at h
    linarith
  have ht : (2:ℝ)^a * ((T^[a] n : ℝ)+1) ≤ (3:ℝ)^a*((n:ℝ)+1) := by
    exact_mod_cast prop_5_1 n a
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) ht
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_pow,logb_pow,logb_self_eq_one (by norm_num)] at hl
  unfold height
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) a)]

theorem arc_bound {n r b : ℕ} (h : Arc n r b) :
    (r:ℝ) ≤ height n * budget b := by
  induction h with
  | last ho => simpa [budget] using odd_length ho
  | @step n a r b ho he _ ih =>
    have ha := odd_length ho
    have ht : height (T (T^[a] n)) ≤ height (T^[a] n) := by
      unfold height
      apply logb_le_logb_of_le (by norm_num) (by positivity)
      rw [T_of_even he]
      exact_mod_cast Nat.add_le_add_right (Nat.div_le_self _ _) 1
    have hu : height (T (T^[a] n)) ≤ (8/5) * height n := by
      linarith [growth n a]
    rw [Nat.cast_add, budget]
    linarith [mul_le_mul_of_nonneg_right hu (budget_pos b).le]

/-- W = gamma*r - b。若 r 的整除上界与宽度下界不交，排除该弧。 -/
theorem exclude {n r b : ℕ} {W gamma L : ℝ} (h : Arc n r b)
    (hg : 0 < gamma) (hw : W = gamma*r-b) (hl : height n ≤ L)
    (hs : gamma * (L * budget b) < W + b) : False := by
  have hr := (arc_bound h).trans (mul_le_mul_of_nonneg_right hl (budget_pos b).le)
  linarith [mul_le_mul_of_nonneg_left hr hg.le]

end
end Collatz.G9Width
