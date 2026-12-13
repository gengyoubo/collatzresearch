import CollatzLean.G8Multi

/-! # G8 从整数循环出发：互补两段与缩放差 -/
namespace Collatz.G8.IntegerCycle

/-- 切口的一侧为下方逼近，另一侧为上方逼近。
    A = 2^u, B = 3^v, C = 2^(S-u), E = 3^(R-v).
    p,q 为两段的平移项。 -/
theorem cut_identity {A B C E x y p q : ℤ}
    (h : A*y = B*x+p) (k : C*x = E*y+q) :
    (A*C-B*E)*(y-x) = (C-E)*p+(B-A)*q := by
  linear_combination (C-E)*h + (B-A)*k

/-- 在同一公共分母 D 下，分子差可乘以 2 或 3 的幂归一化。
    若 a*N = Z*c + D*b，且 a,Z 在模 D 下为单位，则一个差即判定整除性。 -/
theorem gap_test {D a Z N c b : ℤ}
    (ha : IsCoprime D a) (hz : IsCoprime D Z)
    (h : a*N = Z*c + D*b) : D ∣ N ↔ D ∣ c := by
  constructor
  · intro hn
    apply hz.dvd_of_dvd_mul_left
    rw [eq_sub_of_add_eq h.symm]
    exact dvd_sub (dvd_mul_of_dvd_right hn _) (dvd_mul_right _ _)
  · intro hc
    apply ha.dvd_of_dvd_mul_left
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_right _ _)

/-- 如果一对整数切口的差至少为 G，则 Z' * x > E * G。
    这里 Z' = C-E。 -/
theorem cut_cost {C E x y q G : ℤ} (he : 0 < E) (hq : 0 < q)
    (h : C*x = E*y+q) (hd : G ≤ y-x) :
    E*G < (C-E)*x := by
  have hh := mul_le_mul_of_nonneg_left hd he.le
  nlinarith

/-- 将包含分母的有理循环写成整数分子形式，两侧分别计费。
    下界 L_i ≤ N_i 和上界 E*N_i < Z'*B_i。 -/
theorem gap_floor {E Z N B L : ℤ} (he : 0 < E)
    (hn : L ≤ N) (hu : E*N < Z*B) : E*L < Z*B :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn he.le) hu

/-- (S,R)=(27,17)，从最小点开始，取第 19 位。
    最小点上界、该段的正平移量和两条局部余数条件相矛盾。 -/
theorem exclude_suffix {m y p q : ℤ}
    (hm0 : 0 < m) (hm : m ≤ 149) (hp : 0 < p) (hq : 0 < q)
    (hf : 2^19*y = 3^14*m+p) (hb : 2^8*m = 3^3*y+q)
    (hr : m % 81 = 47) (hs : y % 81 = 10) : False := by
  have h : 0 < y-9*m := by
    linarith
  have hu : 27*(y-9*m) < 13*m := by linarith
  have hh : (y-9*m) % 81 = 73 := by omega
  omega

/-- 两个互质幂差不能同时吸收未约去的公共分母。 -/
theorem two_gaps {Q Z W : ℤ} (h : IsCoprime Z W)
    (hz : Q ∣ Z) (hw : Q ∣ W) : Q ∣ 1 := by
  obtain ⟨a,b,hab⟩ := h
  rw [← hab]
  exact dvd_add (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hw _)

/-- 同斜率切口的下降边。U,V 是缩放后的两个整数，其中一个没有缩放。 -/
theorem balanced_height {A B U V x y : ℤ} (hb : 0 < B) (ha : B < A)
    (h : B*U ≤ A*V) (hd : V < U) (unit : U = x ∨ V = y) :
    B ≤ (A-B)*max x y := by
  have hv : V ≤ max x y := by
    rcases unit with hx | hy
    · exact le_trans (by omega : V ≤ x) (le_max_left _ _)
    · rw [hy]
      exact le_max_right _ _
  have hp := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr ha.le)
  have hm := mul_le_mul_of_nonneg_left (show V+1 ≤ U by omega) hb.le
  nlinarith

end Collatz.G8.IntegerCycle
