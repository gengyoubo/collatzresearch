import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # 第四阶段所需的对数区间及整数参数筛选 -/
namespace Collatz.Stage4
open Real Finset

set_option maxHeartbeats 5000000 in
theorem log2_cert :
    0.6931471805599453094172321 < log 2 ∧ log 2 < 0.6931471805599453094172322 := by
  have l := Real.sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 29
  have u := Real.log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 29
  norm_num [Finset.sum_range_succ] at l u
  constructor <;> linarith

set_option maxHeartbeats 5000000 in
theorem log3_cert :
    1.098612288668109691395245 < log 3 ∧ log 3 < 1.098612288668109691395246 := by
  have l := Real.sum_range_le_log_div (x := 1/5) (by norm_num) (by norm_num) 20
  have u := Real.log_div_le_sum_range_add (x := 1/5) (by norm_num) (by norm_num) 20
  rw [show (1+1/5 : ℝ)/(1-1/5) = 3/2 by norm_num, log_div (by norm_num) (by norm_num)] at l u
  norm_num [Finset.sum_range_succ] at l u
  obtain ⟨hl,hu⟩ := log2_cert
  constructor <;> linarith

end Collatz.Stage4
