import CollatzLean.Basic

/-!
# 代数桥梁：把 2、3 统一成同一个底数 θ 不丢失模 D 的信息

设 1 ≤ R < S，k = S − R，D = 2^S − 3^R > 0，gcd(S, R) = 1。

文档里的环是 𝒜/(θ^R − 2)，𝒜 = ℤ[1/6, θ]，θ = (3/2)^{1/k}。在任何 6 可逆的环里，
「θ^R = 2 且 θ^k = 3/2」⇔「θ^R = 2 且 θ^S = 3」（θ^S = θ^R·θ^k）；反过来在下面的
环 B 里 6 自动可逆（D = 0 且 gcd(D, 6) = 1）。所以这里用不需要局部化的等价形式

  B = ℤ[X] / (X^R − 2, X^S − 3)，θ = X 的像（`BridgeRing R S`、`bridgeTheta R S`）。

主要结果：
* `bridge_univ`（万有性质）：任何交换环 Q 中若 x^R = 2、x^S = 3，则 D = 0（第一步），
  且 x = 2^a·3^{−b}，其中 aR = bS + 1，3^{−1} 取 Bézout 系数（第二步：x 落在整数的像里）。
* `bridge_zmod`（第三步）：在 ℤ/D 中 t = 2^a·3^{−b} 满足 t^R = 2、t^S = 3。
* `bridgeEquiv`、`bridge_iso`：**B ≃+* ℤ/Dℤ**，θ ↦ t（`bridgeEquiv_theta`）。

与文档记号的关系：文档取 a′R + b′k = 1，t = 2^{a′}(3/2)^{b′}；令 a = a′ − b′、b = −b′
（必要时加上 S、R 的倍数调成自然数）就是这里的 aR = bS + 1、t = 2^a·3^{−b}。

**没有形式化的部分**：𝒜 ⊂ ℝ 与 ℤ[1/6][X]/(X^k − 3/2) 同构（需要 2X^k − 3 在 3 处的
Eisenstein 判别法和带余除法）。它只用来把实数里的子环 𝒜 和这里的抽象环对上。
-/

namespace Collatz

/-! ## 记号 -/

/-- D = 2^S − 3^R（自然数减法；在 3^R < 2^S 时就是通常的差）。 -/
def bridgeD (R S : ℕ) : ℕ := 2 ^ S - 3 ^ R

/-- t₀ = 2^a·u^b ∈ ℤ，其中 u 是 3 模 D 的 Bézout 逆（`Nat.gcdA 3 D`）。 -/
def bridgeT (R S a b : ℕ) : ℤ := 2 ^ a * Nat.gcdA 3 (bridgeD R S) ^ b

/-! ## 数论准备 -/

/-- gcd(S, R) = 1、1 ≤ R < S ⇒ 存在自然数 a, b 使 aR = bS + 1。 -/
theorem bridge_exists_bezout {R S : ℕ} (hR : 1 ≤ R) (hRS : R < S) (hcop : Nat.Coprime S R) :
    ∃ a b : ℕ, a * R = b * S + 1 := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (k := S) (n := R) hcop.symm (by omega)
  refine ⟨m, R * m / S, ?_⟩
  have h := Nat.div_add_mod (R * m) S
  rw [hm] at h
  rw [Nat.mul_comm m R, Nat.mul_comm (R * m / S) S]
  omega

/-- 3 ∤ D（R ≥ 1）。 -/
theorem bridge_coprime_three {R S : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S) :
    Nat.Coprime 3 (bridgeD R S) := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h
  have h3 : 3 ∣ 3 ^ R := dvd_pow_self 3 (by omega)
  have h2 : 3 ∣ 2 ^ S := by
    have := Nat.dvd_add h h3
    unfold bridgeD at this
    rwa [Nat.sub_add_cancel hD.le] at this
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
  omega

/-- 若 D 在 Q 中为 0，则 2^S = 3^R。 -/
theorem bridge_two_pow_eq {Q : Type*} [CommRing Q] {R S : ℕ} (hD : 3 ^ R < 2 ^ S)
    (h : ((bridgeD R S : ℕ) : Q) = 0) : (2 : Q) ^ S = 3 ^ R := by
  have h' : ((2 ^ S - 3 ^ R : ℕ) : Q) = 0 := h
  rw [Nat.cast_sub hD.le] at h'
  push_cast at h'
  exact sub_eq_zero.mp h'

/-- 若 D 在 Q 中为 0，则 3·u = 1（u = `Nat.gcdA 3 D`）。 -/
theorem bridge_three_inv {Q : Type*} [CommRing Q] {R S : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S)
    (h : ((bridgeD R S : ℕ) : Q) = 0) : (3 : Q) * (Nat.gcdA 3 (bridgeD R S) : Q) = 1 := by
  have hg := Nat.gcd_eq_gcd_ab 3 (bridgeD R S)
  rw [Nat.Coprime.gcd_eq_one (bridge_coprime_three hR hD)] at hg
  have hg' := congrArg (Int.cast : ℤ → Q) hg
  push_cast at hg'
  rw [h, zero_mul, add_zero] at hg'
  exact hg'.symm

/-- 第三步的计算：若 3v = 1、2^S = 3^R、aR = bS + 1，则 t = 2^a·v^b 满足 t^R = 2、t^S = 3。 -/
theorem bridge_pow {Q : Type*} [CommRing Q] {R S a b : ℕ} (hab : a * R = b * S + 1)
    {v : Q} (hv : 3 * v = 1) (h23 : (2 : Q) ^ S = 3 ^ R) :
    (2 ^ a * v ^ b) ^ R = 2 ∧ (2 ^ a * v ^ b) ^ S = 3 := by
  have e1 : (2 : Q) ^ (a * R) = 2 * 3 ^ (R * b) := by
    rw [hab, pow_succ, pow_mul' (2 : Q) b S, h23, ← pow_mul (3 : Q) R b]
    ring
  have e2 : (2 : Q) ^ (a * S) = 3 * 3 ^ (b * S) := by
    rw [pow_mul' (2 : Q) a S, h23, ← pow_mul (3 : Q) R a, Nat.mul_comm R a, hab, pow_succ]
    ring
  constructor
  · calc (2 ^ a * v ^ b) ^ R = (2 : Q) ^ (a * R) * v ^ (b * R) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = 2 * (3 * v) ^ (R * b) := by
          rw [e1, mul_pow, Nat.mul_comm b R]
          ring
      _ = 2 := by rw [hv, one_pow, mul_one]
  · calc (2 ^ a * v ^ b) ^ S = (2 : Q) ^ (a * S) * v ^ (b * S) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = 3 * (3 * v) ^ (b * S) := by
          rw [e2, mul_pow]
          ring
      _ = 3 := by rw [hv, one_pow, mul_one]

/-! ## 第一、二步：万有性质 -/

/-- **万有性质**：交换环 Q 中若 x^R = 2、x^S = 3，则
（第一步）D = 2^S − 3^R 在 Q 中为 0；（第二步）x = t₀ 落在整数的像里。 -/
theorem bridge_univ {Q : Type*} [CommRing Q] {R S a b : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S)
    (hab : a * R = b * S + 1) {x : Q} (hxR : x ^ R = 2) (hxS : x ^ S = 3) :
    ((bridgeD R S : ℕ) : Q) = 0 ∧ x = ((bridgeT R S a b : ℤ) : Q) := by
  have h23 : (2 : Q) ^ S = 3 ^ R := by
    calc (2 : Q) ^ S = (x ^ R) ^ S := by rw [hxR]
      _ = (x ^ S) ^ R := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = 3 ^ R := by rw [hxS]
  have hD0 : ((bridgeD R S : ℕ) : Q) = 0 := by
    show ((2 ^ S - 3 ^ R : ℕ) : Q) = 0
    rw [Nat.cast_sub hD.le]
    push_cast
    rw [h23, sub_self]
  refine ⟨hD0, ?_⟩
  have hv := bridge_three_inv hR hD hD0
  have e : (2 : Q) ^ a = 3 ^ b * x := by
    calc (2 : Q) ^ a = (x ^ R) ^ a := by rw [hxR]
      _ = x ^ (b * S + 1) := by rw [← pow_mul, Nat.mul_comm R a, hab]
      _ = (x ^ S) ^ b * x := by rw [pow_succ, pow_mul']
      _ = 3 ^ b * x := by rw [hxS]
  have hT : ((bridgeT R S a b : ℤ) : Q) = 2 ^ a * (Nat.gcdA 3 (bridgeD R S) : Q) ^ b := by
    simp [bridgeT]
  rw [hT]
  calc x = (3 * (Nat.gcdA 3 (bridgeD R S) : Q)) ^ b * x := by rw [hv, one_pow, one_mul]
    _ = (Nat.gcdA 3 (bridgeD R S) : Q) ^ b * (3 ^ b * x) := by rw [mul_pow]; ring
    _ = (Nat.gcdA 3 (bridgeD R S) : Q) ^ b * 2 ^ a := by rw [e]
    _ = 2 ^ a * (Nat.gcdA 3 (bridgeD R S) : Q) ^ b := mul_comm _ _

/-- 文档里的形式（6 可逆的环中 θ^R = 2、θ^k = 3/2，即 2θ^k = 3）推出 θ^S = 3。 -/
theorem bridge_pow_S_of_k {Q : Type*} [CommRing Q] {R S k : ℕ} (hk : S = R + k) {x : Q}
    (hxR : x ^ R = 2) (hxk : 2 * x ^ k = 3) : x ^ S = 3 := by
  rw [hk, pow_add, hxR, hxk]

/-! ## 第三步：ℤ/D 中的 t -/

/-- **第三步**：在 ℤ/D 中 t = 2^a·3^{−b} 满足 t^R = 2、t^S = 3。 -/
theorem bridge_zmod {R S a b : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S) (hab : a * R = b * S + 1) :
    ((bridgeT R S a b : ℤ) : ZMod (bridgeD R S)) ^ R = 2 ∧
      ((bridgeT R S a b : ℤ) : ZMod (bridgeD R S)) ^ S = 3 := by
  have hD0 : ((bridgeD R S : ℕ) : ZMod (bridgeD R S)) = 0 := ZMod.natCast_self _
  have hT : ((bridgeT R S a b : ℤ) : ZMod (bridgeD R S)) =
      2 ^ a * (Nat.gcdA 3 (bridgeD R S) : ZMod (bridgeD R S)) ^ b := by
    simp [bridgeT]
  rw [hT]
  exact bridge_pow hab (bridge_three_inv hR hD hD0) (bridge_two_pow_eq hD hD0)

/-! ## 商环 B = ℤ[X]/(X^R − 2, X^S − 3) 与同构 B ≃ ℤ/D -/

/-- 理想 (X^R − 2, X^S − 3)。 -/
noncomputable def bridgeIdeal (R S : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span {Polynomial.X ^ R - 2, Polynomial.X ^ S - 3}

/-- B = ℤ[X]/(X^R − 2, X^S − 3)。 -/
abbrev BridgeRing (R S : ℕ) := Polynomial ℤ ⧸ bridgeIdeal R S

/-- θ = X 在 B 中的像。 -/
noncomputable def bridgeTheta (R S : ℕ) : BridgeRing R S := Ideal.Quotient.mk (bridgeIdeal R S) Polynomial.X

theorem bridgeTheta_pow_R (R S : ℕ) : bridgeTheta R S ^ R = 2 := by
  have h : (Polynomial.X ^ R - 2 : Polynomial ℤ) ∈ bridgeIdeal R S :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h' : Ideal.Quotient.mk (bridgeIdeal R S) (Polynomial.X ^ R) =
      Ideal.Quotient.mk (bridgeIdeal R S) 2 := Ideal.Quotient.eq.mpr h
  unfold bridgeTheta
  -- simp 不会把 mk 2 化成 2，手动用 map_pow / map_ofNat。
  rw [← map_pow, h', map_ofNat]

theorem bridgeTheta_pow_S (R S : ℕ) : bridgeTheta R S ^ S = 3 := by
  have h : (Polynomial.X ^ S - 3 : Polynomial ℤ) ∈ bridgeIdeal R S :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h' : Ideal.Quotient.mk (bridgeIdeal R S) (Polynomial.X ^ S) =
      Ideal.Quotient.mk (bridgeIdeal R S) 3 := Ideal.Quotient.eq.mpr h
  unfold bridgeTheta
  -- simp 不会把 mk 3 化成 3，手动用 map_pow / map_ofNat。
  rw [← map_pow, h', map_ofNat]

/-- 第一步在 B 中：D = 0。 -/
theorem bridgeD_cast_zero {R S : ℕ} (hD : 3 ^ R < 2 ^ S) :
    ((bridgeD R S : ℕ) : BridgeRing R S) = 0 := by
  have h23 : (2 : BridgeRing R S) ^ S = 3 ^ R := by
    rw [← bridgeTheta_pow_R R S, ← bridgeTheta_pow_S R S, ← pow_mul, ← pow_mul, Nat.mul_comm]
  show ((2 ^ S - 3 ^ R : ℕ) : BridgeRing R S) = 0
  rw [Nat.cast_sub hD.le]
  push_cast
  rw [h23, sub_self]

/-- ℤ[X] → ℤ/D，X ↦ t。 -/
noncomputable def bridgeEval (R S a b : ℕ) : Polynomial ℤ →+* ZMod (bridgeD R S) :=
  Polynomial.eval₂RingHom (Int.castRingHom _) ((bridgeT R S a b : ℤ) : ZMod (bridgeD R S))

theorem bridgeEval_X (R S a b : ℕ) :
    bridgeEval R S a b Polynomial.X = ((bridgeT R S a b : ℤ) : ZMod (bridgeD R S)) := by
  unfold bridgeEval
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem bridgeIdeal_le_ker {R S a b : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S)
    (hab : a * R = b * S + 1) : bridgeIdeal R S ≤ RingHom.ker (bridgeEval R S a b) := by
  obtain ⟨htR, htS⟩ := bridge_zmod hR hD hab
  unfold bridgeIdeal
  rw [Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, map_ofNat, bridgeEval_X, htR,
      sub_self]
  · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, map_ofNat, bridgeEval_X, htS,
      sub_self]

/-- 反向映射 B → ℤ/D，θ ↦ t。 -/
noncomputable def bridgeToZMod {R S a b : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S)
    (hab : a * R = b * S + 1) : BridgeRing R S →+* ZMod (bridgeD R S) :=
  Ideal.Quotient.lift (bridgeIdeal R S) (bridgeEval R S a b)
    (fun p hp => RingHom.mem_ker.mp (bridgeIdeal_le_ker hR hD hab hp))

/-- 正向映射 ℤ/D → B（由 D = 0 in B）。 -/
noncomputable def zmodToBridge {R S : ℕ} (hD : 3 ^ R < 2 ^ S) :
    ZMod (bridgeD R S) →+* BridgeRing R S :=
  (Ideal.Quotient.lift (Ideal.span {((bridgeD R S : ℕ) : ℤ)}) (Int.castRingHom (BridgeRing R S))
    (fun z hz => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
      rw [map_mul, map_natCast, bridgeD_cast_zero hD, zero_mul])).comp
    (Int.quotientSpanNatEquivZMod (bridgeD R S)).symm.toRingHom

/-- **代数桥梁**：B = ℤ[X]/(X^R − 2, X^S − 3) ≃+* ℤ/Dℤ。 -/
noncomputable def bridgeEquiv {R S a b : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S)
    (hab : a * R = b * S + 1) : BridgeRing R S ≃+* ZMod (bridgeD R S) :=
  RingEquiv.ofRingHom (bridgeToZMod hR hD hab) (zmodToBridge hD)
    (RingHom.ext_zmod _ _)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        unfold bridgeToZMod
        rw [Ideal.Quotient.lift_mk, bridgeEval_X, map_intCast]
        exact (bridge_univ hR hD hab (bridgeTheta_pow_R R S) (bridgeTheta_pow_S R S)).2.symm)

/-- 同构把 θ 送到 t = 2^a·3^{−b}。 -/
theorem bridgeEquiv_theta {R S a b : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S)
    (hab : a * R = b * S + 1) :
    bridgeEquiv hR hD hab (bridgeTheta R S) = ((bridgeT R S a b : ℤ) : ZMod (bridgeD R S)) := by
  show bridgeToZMod hR hD hab (bridgeTheta R S) = _
  unfold bridgeToZMod bridgeTheta
  rw [Ideal.Quotient.lift_mk, bridgeEval_X]

/-- **代数桥梁（文档形式）**：1 ≤ R < S、2^S > 3^R、gcd(S, R) = 1 ⇒
ℤ[X]/(X^R − 2, X^S − 3) ≅ ℤ/(2^S − 3^R)。 -/
theorem bridge_iso {R S : ℕ} (hR : 1 ≤ R) (hRS : R < S) (hD : 3 ^ R < 2 ^ S)
    (hcop : Nat.Coprime S R) : Nonempty (BridgeRing R S ≃+* ZMod (2 ^ S - 3 ^ R)) := by
  obtain ⟨a, b, hab⟩ := bridge_exists_bezout hR hRS hcop
  exact ⟨bridgeEquiv hR hD hab⟩

end Collatz
