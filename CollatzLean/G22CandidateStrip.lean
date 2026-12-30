import CollatzLean.G22CandidateSieve
import CollatzLean.G2Reduction
import CollatzLean.G2Stage4

/-! G2.2′ 的无外部验证假设参数归约。 -/
namespace Collatz.G2Height.CandidateStrip

def Q : ℕ := 1000000000000
def A : ℕ := 1584962500721
def U : ℕ := 1584962513297

/-- 偶步倒数界和 Rδ ≥ 3 的整数外包。 -/
theorem band {S R : ℕ} (hl : Large S R)
    (hg : (S : ℝ)*Real.log 2 - R*Real.log 3 ≤ (S - (R : ℝ))/(2*2^25)) :
    3*Q ≤ R*(Q*S-A*R) ∧ Q*S ≤ U*R := by
  have lo : (1584962500721 : ℝ) ≤ 1000000000000 * Real.logb 2 3 := by
    rw [Real.logb,← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [Stage4.log2_cert.2, Stage4.log3_cert.1]
  constructor
  · unfold Large at hl
    have h := mul_le_mul_of_nonneg_left lo (sq_nonneg (R:ℝ))
    have hm : 3*Q + R*(A*R) ≤ R*(Q*S) := by
      unfold Q A
      exact_mod_cast (show (3:ℝ)*1000000000000 + R*(1584962500721*(R:ℝ)) ≤
        R*(1000000000000*(S:ℝ)) by linarith only [hl,h])
    rw [Nat.mul_sub_left_distrib]
    omega
  · have l := mul_le_mul_of_nonneg_right Stage4.log2_cert.1.le (Nat.cast_nonneg (α:=ℝ) S)
    have u := mul_le_mul_of_nonneg_right Stage4.log3_cert.2.le (Nat.cast_nonneg (α:=ℝ) R)
    unfold Q U
    suffices (1000000000000:ℝ)*S ≤ 1584962513297*R by exact_mod_cast this
    linarith only [hg,l,u,Nat.cast_nonneg (α:=ℝ) R]

theorem table : (List.range 28542).all
    (fun r => decide (r*(Q*((U*r)/Q)-A*r) < 3*Q)) = true := by native_decide

theorem cutoff {S R : ℕ} (lo : 3*Q ≤ R*(Q*S-A*R)) (hi : Q*S ≤ U*R) :
    28542 ≤ R ∧ 45238 ≤ S := by
  have hr : 28542 ≤ R := by
    by_contra! h
    have ht := of_decide_eq_true (List.all_eq_true.mp table R (List.mem_range.mpr h))
    have he : S ≤ U*R/Q := (Nat.le_div_iff_mul_le (by decide : 0 < Q)).mpr
      (by rwa [Nat.mul_comm S])
    exact (not_lt_of_ge (lo.trans (Nat.mul_le_mul_left R
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left Q he) _)))) ht
  have hp : A*R < Q*S := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero] at lo
    unfold Q at lo
    omega
  unfold A Q at hp
  exact ⟨hr,by omega⟩

def Strip (S R n : ℕ) : Prop :=
  (∀ i, 2^25 ≤ T^[i] n) ∧ 28542 ≤ R ∧ 45238 ≤ S ∧
  3*Q ≤ R*(Q*S-A*R) ∧ Q*S ≤ U*R

theorem necessary {w : ℕ → Bool} {S n : ℕ} (hs : 1 ≤ S)
    (hw : WordPrimitive w S) (hd : 3^wOdd w S < 2^S)
    (hl : Large S (wOdd w S)) (hn : Candidate w S n)
    (hc : wRem w S = (2^S - 3^wOdd w S) * n) : Strip S (wOdd w S) n := by
  have hdvd : 2^S - 3^wOdd w S ∣ wRem w S := ⟨n, hc⟩
  have hq : wRem w S / (2^S - 3^wOdd w S) = n := by
    rw [hc, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hd)]
  obtain ⟨hp,hb⟩ := boehm_sontacchi hd hdvd
  rw [hq] at hp hb
  have he (j : ℕ) (hj : j < S) : w j = trajWord n j :=
    bit_inj (by rw [bit_trajWord, hb j hj])
  have hnt : 3 ≤ n := by
    by_contra! hsmall
    have ht : T^[2] n = n := by
      rcases (show n = 1 ∨ n = 2 by have := hn.1; omega) with rfl | rfl <;> decide
    have hR : 2 ≤ wOdd w S := by
      by_contra! hlt
      have := hn.1
      have := hn.2.1
      nlinarith
    have hS : 2 < S := by
      have h9 : 3^2 ≤ 3^wOdd w S := Nat.pow_le_pow_right (by decide) hR
      by_contra! hle
      have h4 : 2^S ≤ 2^2 := Nat.pow_le_pow_right (by decide) hle
      omega
    obtain ⟨t,hts,hne⟩ := hw 2 (by decide) hS
    have hper : Function.Periodic (trajWord n) S := by
      intro j
      unfold trajWord
      rw [Function.iterate_add_apply,hp]
    apply hne
    rw [he _ (Nat.mod_lt _ hs), he _ hts, hper.map_mod_nat]
    unfold trajWord
    rw [Function.iterate_add_apply,ht]
  have hm : ∀ i, 2^25 ≤ T^[i] n :=
    cycle_mem_ge_of_barina verified hn.1 hs hp (by omega) (by omega)
  have hg := Stage4.gap_even (B := 2^25) Nat.one_le_two_pow hn.1 hp hm
  rw [Nat.cast_pow, Nat.cast_ofNat] at hg
  rw [(w_congr he).1,wOdd_trajWord] at hl ⊢
  have h := band hl hg
  have hh := cutoff h.1 h.2
  exact ⟨hm,hh.1,hh.2,h⟩

theorem exclude_small {w : ℕ → Bool} {S n : ℕ} (hs : 1 ≤ S)
    (hw : WordPrimitive w S) (hd : 3^wOdd w S < 2^S)
    (hl : Large S (wOdd w S)) (hn : Candidate w S n)
    (h : wOdd w S < 28542 ∨ S < 45238 ∨ n < 2^25) :
    wRem w S ≠ (2^S - 3^wOdd w S) * n := by
  intro hc
  obtain ⟨hm,hr,ht,_⟩ := necessary hs hw hd hl hn hc
  have h0 : 2^25 ≤ n := hm 0
  omega

/-- 最大化每个奇位位置。只在给定锚点下使用这个上界。 -/
def cap (S R r : ℕ) : ℕ :=
  (List.range r).foldl (fun c i => 3*c + 2^(i*S/R)) 0

theorem cap_succ (S R r : ℕ) :
    cap S R (r+1) = 3*cap S R r + 2^(r*S/R) := by
  simp [cap,List.range_succ]

/-- 任一前缀相对机械字的损失都以三的幂传到整圈。 -/
theorem prefix_loss {w : ℕ → Bool} {S : ℕ} (ha : Anchor w S)
    (hr : 0 < wOdd w S) {k j : ℕ} (hk : k ≤ j) (hj : j ≤ S) :
    wRem w j + 3^(wOdd w j - wOdd w k) * (cap S (wOdd w S) (wOdd w k) - wRem w k)
      ≤ cap S (wOdd w S) (wOdd w j) := by
  have inc (i : ℕ) (hi : i < S) : 2^i ≤ 2^(wOdd w i*S/wOdd w S) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm (wOdd w i)]; exact ha i hi.le)
  have ub (i : ℕ) (hi : i ≤ S) : wRem w i ≤ cap S (wOdd w S) (wOdd w i) := by
    induction i with
    | zero => simp [wOdd,wRem,cap]
    | succ i ih =>
      have a := ih (by omega)
      cases hb : w i with
      | false => simpa [wOdd,wRem,hb,bit] using a
      | true =>
        rw [wRem,wOdd,hb,show bit true = 1 by rfl,pow_one,cap_succ]
        have := inc i (by omega)
        omega
  induction j, hk using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,one_mul,Nat.add_sub_of_le (ub k hj)]
  | succ j h ih =>
    have a := ih (by omega)
    cases hb : w j with
    | false => simpa [wOdd,wRem,hb,bit] using a
    | true =>
      have hw : wOdd w k ≤ wOdd w j := by
        clear a ih hj hb
        induction j,h using Nat.le_induction with
        | base => exact le_rfl
        | succ j _ h => rw [wOdd]; omega
      rw [wRem,wOdd,hb,show bit true = 1 by rfl,pow_one,cap_succ,
        show wOdd w j + 1 - wOdd w k = wOdd w j - wOdd w k + 1 by omega,
        pow_succ, Nat.mul_right_comm _ 3]
      have := inc j (by omega)
      omega

theorem boundary : cap 45238 28542 28542 < (2^45238 - 3^28542)*2^25 := by
  native_decide

theorem next_table : (List.range 29207).all
    (fun r => decide (r*(Q*((U*r)/Q)-A*r) < 3*Q ∨ r = 28542)) = true := by
  native_decide

theorem anchored_cutoff {w : ℕ → Bool} {S n : ℕ} (hs : 1 ≤ S)
    (hw : WordPrimitive w S) (ha : Anchor w S) (hd : 3^wOdd w S < 2^S)
    (hl : Large S (wOdd w S)) (hn : Candidate w S n)
    (hc : wRem w S = (2^S - 3^wOdd w S) * n) :
    29207 ≤ wOdd w S ∧ 46292 ≤ S := by
  obtain ⟨hm,_,_,lo,hi⟩ := necessary hs hw hd hl hn hc
  have hp : A*wOdd w S < Q*S := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero] at lo
    unfold Q at lo
    omega
  have hr : 29207 ≤ wOdd w S := by
    by_contra! h
    have ht := of_decide_eq_true
      (List.all_eq_true.mp next_table _ (List.mem_range.mpr h))
    have he : S ≤ U*wOdd w S/Q := (Nat.le_div_iff_mul_le (by decide : 0 < Q)).mpr
      (by rwa [Nat.mul_comm S])
    have hr0 : wOdd w S = 28542 := ht.resolve_left
      (not_lt_of_ge (lo.trans (Nat.mul_le_mul_left _
        (Nat.sub_le_sub_right (Nat.mul_le_mul_left Q he) _))))
    have hs0 : S = 45238 := by
      unfold U Q at hi
      unfold A Q at hp
      omega
    have hc0 := prefix_loss ha (large_pos hl) (k:=S) (j:=S) le_rfl le_rfl
    have hc1 : (2^S - 3^wOdd w S)*2^25 ≤ cap S (wOdd w S) (wOdd w S) := by
      exact (Nat.mul_le_mul_left _ (show 2^25 ≤ n from hm 0)).trans
        (hc ▸ (Nat.le_add_right _ _).trans hc0)
    rw [hr0,hs0] at hc1
    exact (not_lt_of_ge hc1) boundary
  unfold A Q at hp
  exact ⟨hr,by omega⟩

theorem next_cap : cap 46292 29207 29207 / (2^46292 - 3^29207) = 41964857 := by
  native_decide

/-- 只检查真前缀，不把整圈等式写进筛选条件。 -/
def Fits (w : ℕ → Bool) (S n : ℕ) : Prop :=
  ∀ k < S, (2^S - 3^wOdd w S)*n +
    3^(wOdd w S - wOdd w k) * (cap S (wOdd w S) (wOdd w k) - wRem w k)
    ≤ cap S (wOdd w S) (wOdd w S)

theorem fits_of_closed {w : ℕ → Bool} {S n : ℕ} (ha : Anchor w S)
    (hl : Large S (wOdd w S)) (hc : wRem w S = (2^S - 3^wOdd w S) * n) :
    Fits w S n := by
  intro k hk
  rw [← hc]
  exact prefix_loss ha (large_pos hl) hk.le le_rfl

def Remaining : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → Anchor w S →
    3^wOdd w S < 2^S → Large S (wOdd w S) →
    ∀ n : ℕ, Candidate w S n → Strip S (wOdd w S) n →
      29207 ≤ wOdd w S → 46292 ≤ S → Fits w S n →
      wRem w S ≠ (2^S - 3^wOdd w S) * n

theorem reduced : G22' ↔ Remaining := by
  constructor
  · exact fun h w S hs hw ha hd hl n hn _ _ _ _ => h w S hs hw ha hd hl n hn
  · intro h w S hs hw ha hd hl n hn hc
    have hh := anchored_cutoff hs hw ha hd hl hn hc
    exact h w S hs hw ha hd hl n hn (necessary hs hw hd hl hn hc)
      hh.1 hh.2 (fits_of_closed ha hl hc) hc

end Collatz.G2Height.CandidateStrip
