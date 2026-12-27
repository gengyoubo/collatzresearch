import CollatzLean.G2SharedGraph

/-! 长边常数的条件区间、整格和短二进排除证书。 -/
namespace Collatz.BoolPoly

/-- 截至 k 位的低位同余强制整个前缀。 -/
theorem forced_head {w : ℕ → Bool} {x d k : ℕ} (hk : k ≤ d)
    (hd : 2^k ∣ wAff w x d) :
    wOdd w k = oddCount k x ∧ wRem w k = rem k x := by
  have hp : 2^k ∣ wAff w x k := by
    induction d, hk using Nat.le_induction with
    | base => exact hd
    | succ d hkd ih =>
      apply ih
      rw [wAff_succ] at hd
      have h : 2^k ∣ 3^bit (w d) * wAff w x d := (Nat.dvd_add_left (dvd_mul_of_dvd_right
        (show 2^k ∣ 2^d from pow_dvd_pow 2 (by omega)) (bit (w d)))).mp hd
      have hc : Nat.Coprime (2^k) (3^bit (w d)) := Nat.Coprime.pow _ _ (by norm_num)
      exact hc.dvd_of_dvd_mul_left h
  rw [← wOdd_trajWord, ← wRem_trajWord]
  apply w_congr
  intro i hi
  apply bit_inj
  rw [bit_trajWord, wAff_parity hp i hi]

/-- (2826,1783,8191)，首尾窗口 16。中段任何锚定补全都缺少目标低五位。 -/
theorem gap_2826 (w : ℕ → Bool) (d : ℕ) (hd : 5 ≤ d)
    (ha : 43*1783 ≤ 2826*(26+wOdd w 5)) : ¬ 32 ∣ wAff w 75754 d := by
  intro h
  have hp := (forced_head (k:=5) (x:=75754) (w:=w) hd h).1
  have ho : oddCount 5 75754 = 1 := by decide
  omega

/-- 剥掉固定前缀后，余段常数必须在给定区间与等差数列的交中。 -/
theorem conditional_gap (p v : ℕ → Bool) (k d x y z l u g : ℕ)
    (hy : wAff p x k = 2^k*y)
    (hb : l ≤ wRem v d ∧ wRem v d ≤ u)
    (hg : g ∣ wRem v d - l)
    (miss : ¬ ∃ a : ℕ, l+g*a ≤ u ∧ 3^wOdd v d*y+(l+g*a)=2^d*z) :
    wAff (appendW k p v) x (k+d) ≠ 2^(k+d)*z := by
  intro he
  obtain ⟨y',hp,hv⟩ := cut_height p v k d x z he
  have hyy : y = y' :=
    Nat.eq_of_mul_eq_mul_left (show 0 < 2^k by positivity) (hy.symm.trans hp)
  obtain ⟨a,ha⟩ := hg
  have hc : l+g*a = wRem v d := by omega
  apply miss
  refine ⟨a, ?_⟩
  rw [hc,hyy]
  exact ⟨hb.2,hv⟩

/-- 合并两个整格时，步长必须同时整除两组步长和基点差。 -/
theorem merge_stride {l r a b t : ℕ} (hl : l ≤ r) (hr : r ≤ t)
    (h : b ∣ t-r) : Nat.gcd (Nat.gcd a b) (r-l) ∣ t-l := by
  have h1 : Nat.gcd (Nat.gcd a b) (r-l) ∣ t-r :=
    (Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_right _ _).trans h)
  rw [show t-l = (t-r)+(r-l) by omega]
  exact dvd_add h1 (Nat.gcd_dvd_right _ _)

end Collatz.BoolPoly
