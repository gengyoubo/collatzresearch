import CollatzLean.GcdBound

/-! # 两次不重叠相邻交换的分子差 -/

namespace Collatz

private def adjacentPair (b : Bool) : ℕ → Bool :=
  if b then (fun i => decide (i = 0)) else (fun i => decide (i = 1))

/-- 一次交换的分子改变量的符号。10 换成 01 时为正，反向时为负。 -/
def swapSign (b : Bool) : ℤ := if b then 1 else -1

/-- 前缀、第一对、间隔、第二对、后缀。每对的首位确定它是 10 还是 01。 -/
def doubleSwapWord (pre mid suf : ℕ → Bool) (m l : ℕ) (b c : Bool) : ℕ → Bool :=
  appendW (m + 2 + l + 2)
    (appendW (m + 2 + l) (appendW (m + 2) (appendW m pre (adjacentPair b)) mid)
      (adjacentPair c)) suf

private theorem wOdd_adjacentPair (b : Bool) : wOdd (adjacentPair b) 2 = 1 := by
  cases b <;> decide

/-- 两次交换的分子差是两个单次交换改变量之和。 -/
theorem wRem_double_swap (pre mid suf : ℕ → Bool) (m l n : ℕ) (b c : Bool) :
    let k := m + 2 + l + 2 + n
    (wRem (doubleSwapWord pre mid suf m l (!b) (!c)) k : ℤ) -
      wRem (doubleSwapWord pre mid suf m l b c) k =
      2 ^ m * 3 ^ wOdd suf n *
        (swapSign b * 3 ^ (wOdd mid l + 1) + swapSign c * 2 ^ (l + 2)) := by
  dsimp only
  have hChange (q : Bool) : (wRem (adjacentPair (!q)) 2 : ℤ) - wRem (adjacentPair q) 2 =
      swapSign q := by
    cases q <;> decide
  simp only [doubleSwapWord, wRem_append, wOdd_adjacentPair, pow_one]
  push_cast
  rw [show m + 2 + l = m + (l + 2) by omega, pow_add, pow_succ]
  linear_combination (2 ^ m * 3 ^ wOdd suf n * (3 ^ wOdd mid l * 3)) * hChange b +
    (2 ^ m * 3 ^ wOdd suf n * 2 ^ (l + 2)) * hChange c

/-- 若两次不重叠交换得到原串的旋转，则 G 不超过去掉公共因子后的分子差。
两个交换同向时取和，反向时取差。 -/
theorem rotation_double_swap_bound (pre mid suf : ℕ → Bool) (m l n i : ℕ) (b c : Bool) :
    let k := m + 2 + l + 2 + n
    let w := doubleSwapWord pre mid suf m l b c
    (∀ j < k, rotN w k i j = doubleSwapWord pre mid suf m l (!b) (!c) j) →
      (wG w k : ℤ) ≤ |swapSign b * 3 ^ (wOdd mid l + 1) + swapSign c * 2 ^ (l + 2)| := by
  intro k w hrot
  let z : ℤ := swapSign b * 3 ^ (wOdd mid l + 1) + swapSign c * 2 ^ (l + 2)
  have hk : k = (m + 2 + l + 1 + n) + 1 := by
    dsimp only [k]
    omega
  have hj : 1 ≤ wOdd w k := by
    dsimp only [k, w]
    simp only [doubleSwapWord, wOdd_append, wOdd_adjacentPair]
    omega
  have hodd (j : ℕ) : (3 : ℤ) ^ j % 2 = 1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have heven : (2 : ℤ) ^ (l + 2) % 2 = 0 := by
    rw [pow_succ, Int.mul_emod]
    simp
  have hz : z ≠ 0 := by
    intro h
    have hmod := congrArg (fun y : ℤ => y % 2) h
    dsimp only [z] at hmod
    rw [Int.add_emod, Int.mul_emod (swapSign b), Int.mul_emod (swapSign c), hodd, heven] at hmod
    cases b <;> cases c <;> norm_num [swapSign] at hmod
  have hdiff :
      (wRem (rotN w k i) k : ℤ) - wRem w k = 2 ^ m * 3 ^ wOdd suf n * z := by
    rw [(w_congr hrot).2]
    exact wRem_double_swap pre mid suf m l n b c
  rw [hk] at hj hdiff ⊢
  exact G_le_of_pair w _ hj i 0 m (wOdd suf n) z (by simpa only [rotN] using hdiff) hz

end Collatz
