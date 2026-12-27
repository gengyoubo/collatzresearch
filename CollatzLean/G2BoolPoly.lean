import CollatzLean.G2Reduction

/-!
# G2 的布尔多项式形式

P 与 C 用前缀递推表示。变量索引为自然数，长度 S 的多项式只读前 S 项。
计算在整数上进行，因此 F = C - n(2^S - P) 无截断减法。
-/

namespace Collatz.BoolPoly
open MvPolynomial G2Height
noncomputable section

abbrev Poly := MvPolynomial ℕ ℤ

def prod : ℕ → Poly
  | 0 => 1
  | i+1 => (1 + 2*X i)*prod i

def constant : ℕ → Poly
  | 0 => 0
  | i+1 => (1 + 2*X i)*constant i + 2^i*X i

def defect (S n : ℕ) : Poly := constant S - MvPolynomial.C (n : ℤ)*(2^S - prod S)

def values (w : ℕ → Bool) (i : ℕ) : ℤ := bit (w i)

theorem eval_prod (w : ℕ → Bool) (S : ℕ) :
    eval (values w) (prod S) = 3^wOdd w S := by
  induction S with
  | zero => simp [prod, wOdd]
  | succ i ih =>
    rw [prod, map_mul, ih, wOdd, pow_add]
    cases h : w i <;> simp [values, bit, h]; ring

theorem eval_constant (w : ℕ → Bool) (S : ℕ) :
    eval (values w) (constant S) = (wRem w S : ℤ) := by
  induction S with
  | zero => simp [constant,wRem]
  | succ i ih =>
    rw [constant, map_add, map_mul, ih, wRem]
    cases h : w i <;> simp [values, bit, h]

theorem eval_defect (w : ℕ → Bool) (S n : ℕ) :
    eval (values w) (defect S n) =
      (wRem w S : ℤ) - n*((2 : ℤ)^S - 3^wOdd w S) := by
  simp [defect, eval_prod, eval_constant]

theorem zero_iff {w : ℕ → Bool} {S n : ℕ} (hd : 3^wOdd w S < 2^S) :
    eval (values w) (defect S n) = 0 ↔
      wRem w S = (2^S-3^wOdd w S)*n := by
  rw [eval_defect, sub_eq_zero, mul_comm (n : ℤ)]
  have hc : (2 : ℤ)^S - 3^wOdd w S = ((2^S - 3^wOdd w S : ℕ) : ℤ) := by
    rw [Nat.cast_sub hd.le]; push_cast; rfl
  rw [hc]
  exact_mod_cast Iff.rfl

theorem boolean_iff (b : ℕ → ℤ) :
    (∀ i, b i ^ 2 - b i = 0) ↔ ∃ w : ℕ → Bool, b = values w := by
  constructor
  · intro h
    refine ⟨fun i => decide (b i = 1), ?_⟩
    funext i
    have hi : b i * (b i - 1) = 0 := by linarith [h i]
    rcases mul_eq_zero.mp hi with h0|h1
    · simp [values,bit,h0]
    · simp [values,bit,sub_eq_zero.mp h1]
  · rintro ⟨w,rfl⟩ i
    cases h : w i <;> simp [values,bit,h]

/-- 任意整数布尔赋值。n ≥ 3 排除平凡周期，正分母是严格不等式。 -/
def NoRoot : Prop :=
  ∀ (S n : ℕ) (b : ℕ → ℤ), 1 ≤ S → 3 ≤ n → (∀ i, b i ^ 2 - b i = 0) →
    eval b (prod S) < 2^S → eval b (defect S n) ≠ 0

theorem G2_iff_noRoot : G2 ↔ NoRoot := by
  constructor
  · intro hg S n b hs hn hb hd he
    obtain ⟨w,rfl⟩ := (boolean_iff b).mp hb
    rw [eval_prod] at hd
    have hh : 3^wOdd w S < 2^S := by exact_mod_cast hd
    have hc := (zero_iff hh).mp he
    have ht := hg w S hs hh ⟨n,hc⟩
    rw [hc, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hh)] at ht
    omega
  · intro h w S hs hd hv
    obtain ⟨n,he⟩ := hv
    rw [he, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hd)]
    by_contra! hn
    apply h S n (values w) hs hn ((boolean_iff _).mpr ⟨w,rfl⟩)
    · rw [eval_prod]; exact_mod_cast hd
    · exact (zero_iff hd).mpr he

def NoCandidateRoot : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → Anchor w S →
    3^wOdd w S < 2^S → Large S (wOdd w S) →
    ∀ n : ℕ, Candidate w S n → eval (values w) (defect S n) ≠ 0

theorem G22'_iff_noCandidateRoot : G22' ↔ NoCandidateRoot := by
  constructor
  · intro h w S hs hp ha hd hl n hn he
    exact h w S hs hp ha hd hl n hn ((zero_iff hd).mp he)
  · intro h w S hs hp ha hd hl n hn he
    exact h w S hs hp ha hd hl n hn ((zero_iff hd).mpr he)

theorem G2_iff_candidate_and_G24 : G2 ↔ NoCandidateRoot ∧ G24 3 := by
  rw [← G22'_iff_noCandidateRoot, G2_iff_G22'_and_G24]

/-- 左块长 L、右块长 H。固定右块重量后，整圈常数仿射分离。 -/
theorem split_eval (u v : ℕ → Bool) (L H : ℕ) :
    eval (values (appendW L u v)) (constant (L+H)) =
      3^wOdd v H * eval (values u) (constant L) +
      2^L * eval (values v) (constant H) := by
  rw [eval_constant, eval_constant, eval_constant, wRem_append]
  push_cast
  rfl

/-- 去掉已验证的前缀和后缀。y,z 分别是中段入口和出口的整数高度。 -/
theorem two_cuts (u v s : ℕ → Bool) (f l h n : ℕ) (y z : ℤ)
    (hy : (3 : ℤ)^wOdd u f * n + wRem u f = 2^f * y)
    (hz : (3 : ℤ)^wOdd s h * z + wRem s h = 2^h * n) :
    eval (values (appendW (f+l) (appendW f u v) s)) (defect (f+l+h) n) =
      2^f * (3 : ℤ)^wOdd s h * (wRem v l + (3 : ℤ)^wOdd v l * y - 2^l * z) := by
  rw [eval_defect, wRem_append, wRem_append, wOdd_append, wOdd_append]
  push_cast
  simp only [pow_add]
  linear_combination
    (3 : ℤ)^wOdd v l * 3^wOdd s h * hy + (2 : ℤ)^f * 2^l * hz

/-- 外层一对互补位。b=false 表示 0 w 1，b=true 表示 1 w 0。 -/
def frame (b : Bool) (w : ℕ → Bool) (s : ℕ) : ℕ → Bool :=
  appendW (1+s) (appendW 1 (fun _ => b) w) (fun _ => !b)

theorem frame_count (b : Bool) (w : ℕ → Bool) (s : ℕ) :
    wOdd (frame b w s) (1+s+1) = wOdd w s + 1 := by
  unfold frame
  rw [wOdd_append, wOdd_append, wOdd_one, wOdd_one]
  cases b <;> simp [bit]
  omega

theorem frame_difference (w : ℕ → Bool) (s : ℕ) :
    (wRem (frame false w s) (1+s+1) : ℤ) - wRem (frame true w s) (1+s+1) =
      4 * (wRem w s : ℤ) + 2^(1+s) - 3^wOdd w s := by
  simp only [frame, wRem_append, wOdd_one, wRem_one]
  norm_num [bit]
  ring

/-- 每次用一对互补位包住内部的字，取所有开关的交错差。 -/
def mixed : ℕ → (ℕ → Bool) → ℕ → ℤ
  | 0, w, s => wRem w s
  | t+1, w, s => mixed t (frame false w s) (1+s+1) - mixed t (frame true w s) (1+s+1)

theorem mixed_formula (t : ℕ) (w : ℕ → Bool) (s : ℕ) :
    mixed (t+1) w s = 4^t * (4*(wRem w s : ℤ) + 2^(1+s) - 3^wOdd w s) := by
  induction t generalizing w s with
  | zero => simpa [mixed] using frame_difference w s
  | succ t ih =>
    rw [mixed, ih, ih, frame_count, frame_count, pow_succ 4 t]
    linear_combination (4^t * 4) * frame_difference w s

theorem mixed_empty (t : ℕ) (w : ℕ → Bool) : mixed (t+1) w 0 = 4^t := by
  rw [mixed_formula]
  norm_num [wOdd,wRem]

end
end Collatz.BoolPoly
