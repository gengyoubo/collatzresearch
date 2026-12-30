import Std

/-! 第三十二篇。三个相交条件均只检验相对于公共入口的模 29 投影。 -/
namespace Collatz.CoprimeCuts

def hits (z a b l u : Nat) : Prop :=
  (a*z+b+29-(l%29)) % 29 ≤ u-l

def first (z : Nat) := hits z 21 2 101 103
def second (z : Nat) := hits z 28 20 215 231
def third (z : Nat) := hits z 13 21 78 83

theorem pairwise : (first 2 ∧ second 2) ∧ (first 20 ∧ third 20) ∧
    (second 7 ∧ third 7) := by
  unfold first second third hits
  decide

theorem excluded {z : Nat} (hz : z < 29)
    (a : first z) (b : second z) (c : third z) : False := by
  have all : ∀ x : Fin 29, ¬ (first x.val ∧ second x.val ∧ third x.val) := by
    unfold first second third hits
    decide +kernel
  exact all ⟨z,hz⟩ ⟨a,b,c⟩

theorem intervals {a b c d e f : Nat}
    (i : 106 ≤ a ∧ a ≤ 107) (j : 509 ≤ b ∧ b ≤ 546)
    (k : 1304 ≤ c ∧ c ≤ 1408)
    (x : 243*a ≤ 256*d ∧ 256*d ≤ 243*a+431)
    (y : 27*b ≤ 64*e ∧ 64*e ≤ 27*b+74)
    (z : 243*c ≤ 4096*f ∧ 4096*f ≤ 243*c+1562) :
    (101 ≤ d ∧ d ≤ 103) ∧ (215 ≤ e ∧ e ≤ 231) ∧
    (78 ≤ f ∧ f ≤ 83) := by omega

/-- 样本 B。三个模 9 投影共享同一个模 5 的入口。 -/
theorem forced {z d e f : Nat} (hz : z < 5)
    (hd : 215 ≤ d ∧ d % 9 = 2 ∧ d % 5 = (4*z+2)%5)
    (he : 185 ≤ e ∧ e % 9 = 1 ∧ e % 5 = (3*z)%5)
    (hf : 175 ≤ f ∧ f % 9 = 8 ∧ f % 5 = (4*z+2)%5) :
    254 ≤ d ∨ 208 ≤ e ∨ 197 ≤ f := by
  have h : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  rcases h with h|h|h|h|h <;> subst z
  · right; right; omega
  · right; left; omega
  · right; left; omega
  · left; omega
  · right; left; omega

/-- 只保留前十二步普通费用和三个强制增量。省略未使用的上界。 -/
theorem overrun {z a b c d e f : Nat} (hz : z < 5)
    (ha : 226 ≤ a ∧ a ≤ 241 ∧ 243*a ≤ 256*d)
    (hb : 194 ≤ b ∧ b ≤ 208 ∧ 243*b ≤ 256*e)
    (hc : 184 ≤ c ∧ c ≤ 198 ∧ 243*c ≤ 256*f)
    (hd : d % 9 = 2 ∧ d % 5 = (4*z+2)%5)
    (he : e % 9 = 1 ∧ e % 5 = (3*z)%5)
    (hf : f % 9 = 8 ∧ f % 5 = (4*z+2)%5) :
    47*(2^54-3^34) + 2727092922200064 ≤
      29267 * 3^25 + 14281868906496 * (256*d-243*a) +
      16698832846848 * (256*e-243*b) + 17592186044416 * (256*f-243*c) := by
  have h := forced (d := d) (e := e) (f := f) hz
    ⟨by omega, hd⟩ ⟨by omega, he⟩ ⟨by omega, hf⟩
  change 62849190061324505 + 2727092922200064 ≤ 24797595732568281 + _ + _ + _
  rcases h with h|h|h <;> omega

end Collatz.CoprimeCuts
