import CollatzLean.G8Marked

/-! # G8 的三切口二阶定理。从真实轨道的 Horner 多项式推出整除结论。 -/

namespace Collatz.G8.Jets
open Polynomial G7.Defect
noncomputable section

def F (n S : ℕ) := defectPoly (trajWord n) n S
def gap (S R : ℕ) : ℤ[X] := Polynomial.C ((2:ℤ)^S) - X^R
def jet (n S j : ℕ) := (taylor (3:ℤ) (F n S)).coeff j
def V (n S : ℕ) := jet n S 2

private theorem at_zero (n : ℕ) : trajWord n 0 = decide (n%2=1) := rfl

private theorem next_int (n : ℕ) :
    2*(T n : ℤ) = 3^(n%2)*(n:ℤ) + (n%2:ℕ) := by
  exact_mod_cast two_mul_T n

private theorem tail (n k : ℕ) :
    Polynomial.C (2:ℤ) * horner (trajWord (T n)) (T n) k =
      horner (trajWord n) n (k+1) -
      X^(oddCount k (T n)) * (X - Polynomial.C 3) * Polynomial.C ((n%2:ℕ)*(n:ℤ)) := by
  induction k with
  | zero =>
    have eq := congrArg (Polynomial.C : ℤ →+* ℤ[X]) (next_int n)
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [horner, at_zero, h, oddCount]
      simp [h] at eq
      exact eq
    · simp [horner, at_zero, h, oddCount]
      simp [h] at eq
      linear_combination eq
  | succ k ih =>
    have ht : trajWord n (k+1) = trajWord (T n) k := by
      simp only [trajWord, Function.iterate_succ_apply] <;> rfl
    rw [horner, horner, ht, oddCount, ← bit_trajWord]
    cases hk : trajWord (T n) k
    · simpa [bit] using ih
    · simp only [bit, ite_true, pow_succ, map_mul, map_ofNat] at ih ⊢
      linear_combination X * ih

private theorem count_head (n k : ℕ) :
    oddCount (k+1) n = n%2 + oddCount k (T n) := by
  have hs : shiftW (trajWord n) = trajWord (T n) := by
    funext i
    simp only [shiftW, trajWord, Function.iterate_succ_apply]
    rfl
  rw [← wOdd_trajWord, (head_decomp _ _).1, hs, bit_trajWord, wOdd_trajWord]
  rfl

private theorem step_poly {n S : ℕ} (hs : 0 < S) (hp : T^[S] n = n) :
    Polynomial.C (2:ℤ) * F (T n) S =
      X^(n%2) * F n S + (X-Polynomial.C 3) * (Polynomial.C ((n%2:ℕ)*(n:ℤ)) * gap S (oddCount S n)) := by
  obtain ⟨k,rfl⟩ : ∃ k, S=k+1 := ⟨S-1,by omega⟩
  have hw : trajWord (T n) k = decide (n%2=1) := by
    simp only [trajWord, ← Function.iterate_succ_apply, hp]
  have he := congrArg (Polynomial.C : ℤ →+* ℤ[X]) (next_int n)
  have hh := tail n k
  unfold F defectPoly gap
  rw [horner, hw, count_head]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h, map_mul] at hh he ⊢
    linear_combination hh - 2^(k+1) * he
  · simp [h, map_mul, pow_add] at hh he ⊢
    linear_combination X * hh - 2^(k+1) * he

/-- 当前是奇数，接下来 a-1 个输入为偶数。 -/
def Block (n a : ℕ) : Prop :=
  0 < a ∧ n % 2 = 1 ∧ ∀ j, 0 < j → j < a → T^[j] n % 2 = 0

theorem block_transport {n S a : ℕ} (hs : 0 < S) (hp : T^[S] n = n)
    (ha : Block n a) :
    (2:ℤ)^a * (T^[a] n : ℤ) = 3*n + 1 ∧
    Polynomial.C ((2:ℤ)^a) * F (T^[a] n) S =
      X * F n S + (X-Polynomial.C 3) * (Polynomial.C (n:ℤ) * gap S (oddCount S n)) := by
  induction a with
  | zero => exact False.elim (Nat.lt_irrefl _ ha.1)
  | succ a ih =>
    by_cases hz : a=0
    · subst a
      have h := ha.2.1
      exact ⟨by simpa [h] using next_int n, by simpa [h] using step_poly hs hp⟩
    obtain ⟨hi,hf⟩ := ih ⟨by omega,ha.2.1,fun j hj h => ha.2.2 j hj (by omega)⟩
    have hev := ha.2.2 a (by omega) (by omega)
    have hx : T^[S] (T^[a] n) = T^[a] n := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
    have h1 := next_int (T^[a] n)
    have h2 := step_poly hs hx
    simp [hev] at h1
    simp only [hev, pow_zero, one_mul, Nat.cast_zero, zero_mul, map_zero, mul_zero, add_zero] at h2
    rw [Function.iterate_succ_apply', pow_succ, map_mul, mul_assoc, mul_assoc]
    exact ⟨by rw [h1,hi], by rw [h2,hf]⟩

private theorem count_rotate {n S : ℕ} (hp : T^[S] n = n) (a : ℕ) :
    oddCount S (T^[a] n) = oddCount S n := by
  have aux (m : ℕ) (h : T^[S] m = m) : oddCount S (T m) = oddCount S m := by
    have eq := count_head m S
    rw [oddCount, h] at eq
    omega
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : T^[S] (T^[a] n) = T^[a] n := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
    rw [Function.iterate_succ_apply', aux _ h, ih]

theorem jet_step {n S a : ℕ} (hs : 0 < S) (hp : T^[S] n = n)
    (ha : Block n a) (j : ℕ) :
    (2:ℤ)^a * jet (T^[a] n) S (j+1) =
      3 * jet n S (j+1) + jet n S j +
        n * (taylor (3:ℤ) (gap S (oddCount S n))).coeff j := by
  have eq := congrArg (fun p : ℤ[X] => (taylor (3:ℤ) p).coeff (j+1))
    (block_transport hs hp ha).2
  simp only [map_add, taylor_mul, taylor_C, taylor_X_sub_C, taylor_X, add_mul,
    coeff_add, coeff_X_mul, coeff_C_mul] at eq
  unfold jet
  linear_combination eq

private theorem jet_zero {n S : ℕ} (hp : T^[S] n = n) : jet n S 0 = 0 := by
  rw [jet, taylor_coeff_zero, F, eval_defect, wRem_trajWord, wOdd_trajWord,
      ← cycle_equation hp]
  ring

private theorem gap_one (S R : ℕ) :
    (taylor (3:ℤ) (gap S R)).coeff 1 = -((R:ℤ)*3^(R-1)) := by
  rw [gap, map_sub, taylor_C, taylor_pow, taylor_X, coeff_sub, coeff_X_add_C_pow, coeff_C]
  simp [mul_comm]

/-- 笔记式 (1)，三个切口均使用真实奇偶串。 -/
theorem three_cut {n S a b : ℕ} (hs : 0 < S) (hp : T^[S] n = n)
    (ha : Block n a) (hb : Block (T^[a] n) b) :
    (2:ℤ)^a * 2^b * V (T^[b] (T^[a] n)) S - 6*2^a * V (T^[a] n) S + 9 * V n S =
      n*((2:ℤ)^S - 3^oddCount S n) - (oddCount S n:ℤ)*3^(oddCount S n - 1) := by
  have hx : T^[S] (T^[a] n) = T^[a] n := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hp]
  have h0 := jet_step hs hp ha 0
  rw [jet_zero hp, taylor_coeff_zero, gap, eval_sub, eval_C, eval_pow, eval_X,
      add_zero] at h0
  have h1 := jet_step hs hp ha 1
  have h2 := jet_step hs hx hb 1
  rw [gap_one] at h1
  rw [count_rotate hp, gap_one] at h2
  exact Marked.second_difference (block_transport hs hp ha).1 h0 h1 h2

/-- 公共因子版本。任取整除 D 及三处二阶系数的 d，它整除奇数步数。 -/
theorem three_cut_dvd {n S a b : ℕ} (hs : 0 < S) (hp : T^[S] n = n)
    (ha : Block n a) (hb : Block (T^[a] n) b) {d : ℤ}
    (hd : d ∣ (2:ℤ)^S - 3^oddCount S n)
    (h0 : d ∣ V n S) (h1 : d ∣ V (T^[a] n) S)
    (h2 : d ∣ V (T^[b] (T^[a] n)) S) : d ∣ (oddCount S n:ℤ) := by
  have he := three_cut hs hp ha hb
  have h : d ∣ (oddCount S n:ℤ)*3^(oddCount S n - 1) := by
    rw [show (oddCount S n:ℤ)*3^(oddCount S n - 1) =
      n*((2:ℤ)^S - 3^oddCount S n) -
      ((2:ℤ)^a * 2^b * V (T^[b] (T^[a] n)) S - 6*2^a * V (T^[a] n) S + 9 * V n S) by
        linear_combination he]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_add
      (dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)) (dvd_mul_of_dvd_right h0 _))
  cases hr : oddCount S n with
  | zero => simp
  | succ r =>
    rw [hr] at hd h
    exact (IsCoprime.pow_right (n := r+1-1) ((D_coprime_three S r).of_isCoprime_of_dvd_left hd)).dvd_of_dvd_mul_right h

end
end Collatz.G8.Jets
