# Irrationality proofs by constructing small nonzero integers (the Apéry / Hermite–Padé family), with attention to unbounded length parameter at fixed dimension

Scope note for the report writer: the decisive axis throughout is **dimension (how many constants ξ_0,…,ξ_p are involved) vs. order/length (the parameter n in the construction)**. Almost every construction in this family has *fixed dimension and unbounded order* — that is the normal case, not the exotic one. What breaks when you push things is never the order parameter; it is the *arithmetic budget* (the size of the denominators you must clear) relative to the *analytic decay*. This is stated explicitly below in each case.

---

## Apéry's proof for ζ(3): construction, non-vanishing, decay, and the role of d_n^3

### Takeaway
Apéry's forms are built from a fixed 3-term recurrence (equivalently, from Hermite–Padé/Legendre-type approximation of order n), so the *order* n is unbounded while the *dimension* stays at 2 (the pair 1, ζ(3)); non-vanishing comes from a Casoratian/Wronskian-type positivity argument that holds for every n, and the whole proof is a budget inequality `(decay rate) × (denominator growth rate)³ < 1` in which the prime number theorem supplies the denominator growth rate exactly.

### Cited Findings
- Apéry's sequences satisfy the single recurrence `(n+1)³ y_{n+1} − (34n³ + 51n² + 27n + 5) y_n + n³ y_{n−1} = 0`, with initial values u_0=1, u_1=5, v_0=0, v_1=6 — [Fischler, *Irrationalité de valeurs de zêta*, Bourbaki exposé 910, §1.1, Définition 1.2](https://ar5iv.labs.arxiv.org/html/math/0303066)
- The explicit closed forms are `u_n = Σ_k C(n,k)² C(n+k,k)²` and `v_n = Σ_k C(n,k)² C(n+k,k)² ( Σ_{m≤n} 1/m³ + Σ_{m≤k} (−1)^{m−1} / (2m³ C(n,m) C(n+m,m)) )`; both are shown to satisfy the same recurrence via a double sequence A_{n,k} (creative telescoping) — [Fischler, §1.2](https://ar5iv.labs.arxiv.org/html/math/0303066)
- **Non-vanishing mechanism (analytic/positivity):** the Casoratian of the recurrence is `Δ_n = 6/n³`, which forces v_n/u_n to be *strictly* increasing; its limit ℓ satisfies the exact tail identity `u_n ℓ − v_n = Σ_{k>n} 6 u_n / (k³ u_k u_{k−1})`, which is **positive for every n**, hence I_n ≠ 0 for all n — [Fischler, §1.1](https://ar5iv.labs.arxiv.org/html/math/0303066)
- Fischler notes the structural requirement is only that non-vanishing hold **for infinitely many n**, not for all n — [Fischler, §1.1](https://ar5iv.labs.arxiv.org/html/math/0303066)
- **Decay:** the characteristic roots of the recurrence are `(√2 ± 1)^4`; the solution ℓu_n − v_n is the one tending to 0, so it follows the small root, giving `lim |I_n|^{1/n} = (√2 − 1)^4 ≈ 0.0294` — [Fischler, §1.1](https://ar5iv.labs.arxiv.org/html/math/0303066)
- The same constant appears as the maximum of `u(1−u)v(1−v)w(1−w) / (1 − w(1−uv))` on the unit cube, i.e. the saddle value of Beukers' integrand — [Fischler, §1.3](https://ar5iv.labs.arxiv.org/html/math/0303066)
- **Denominators:** with `d_n = lcm(1,…,n)`, one has `u_n ∈ ℤ` and `2 d_n³ v_n ∈ ℤ`, proved by p-adic valuation estimates on binomial coefficients — [Fischler, §1.2](https://ar5iv.labs.arxiv.org/html/math/0303066)
- **The contradiction:** if ζ(3) = p/q then `2 q d_n³ I_n` is a nonzero integer tending to 0. The prime number theorem gives `log(d_n)/n → 1`; Fischler's Remark 1.1 records that the weaker elementary bound `d_n < 3.23ⁿ` already suffices, because `(√2−1)^4 · 3.23³ < 1` — [Fischler, §1 intro and Remark 1.1](https://ar5iv.labs.arxiv.org/html/math/0303066)
- Beukers' (1979) triple integral is `I_n(z) = ∭ uⁿ(1−u)ⁿ vⁿ(1−v)ⁿ wⁿ(1−w)ⁿ / ((1−w)z + uvw)^{n+1} du dv dw`; integrating by parts turns it into an integral against Legendre polynomials P_n, and one gets `I_n(1) = 2(u_n ζ(3) − v_n)` with `u_n ∈ ℤ`, `2 d_n³ v_n ∈ ℤ` — [Fischler, §1.3](https://ar5iv.labs.arxiv.org/html/math/0303066)
- Nesterenko's complex-integral (Barnes/Mellin) version gives the sharp asymptotic `I_{ℂ,n}(1) ≈ π^{3/2} 2^{3/4} n^{−3/2} (√2−1)^{4n+2}` by saddle point — [Fischler, §1.4–1.5](https://ar5iv.labs.arxiv.org/html/math/0303066)

### Inferences
- The *dimension* in Apéry's proof is 2 (the ℚ-span of 1 and ζ(3)); the *order* is n, unbounded. Nothing in the construction references n other than through (i) the polynomial degree, (ii) the number of factorials, and (iii) the exponent 3 on d_n. So the method is structurally a *fixed-dimension, unbounded-order* method, and the number of underlying constants it needs is finite and small: the saddle value (√2−1)^4, the exponent 3 on the lcm, and the PNT constant 1.
- The exponent 3 on d_n is not cosmetic: it is the *weight* of ζ(3), and the whole proof lives or dies on the single scalar inequality `(√2−1)^4 · e^3 ≈ 0.59 < 1`. The margin is only a factor ~1.7. This is the general shape: **analytic decay rate × e^{(arithmetic weight)} < 1**.
- Non-vanishing here is *not* an afterthought; it is given for free by the sign structure (Casoratian positivity / an alternating tail with all terms positive). This is the cheapest of all the non-vanishing mechanisms, and it is available precisely because the construction is a *monotone* Padé/continued-fraction-type approximation.

### Gaps
- I did not retrieve Apéry's own 1979 announcement or van der Poorten's "A proof that Euler missed" directly; the account above is from Fischler's Bourbaki survey, which reconstructs both. The constants and formulas quoted are Fischler's.

---

## Beukers' integral reformulation and the Hermite–Padé / Rhin–Viola group structure: the general recipe

### Takeaway
The general recipe is: pick a rational function (or a multi-parameter Euler-type integral) with a factorial-normalized n-th power; the integral is automatically a ℤ-linear form in 1 and the target period with denominators controlled by lcm-powers; the saddle point gives the decay; and the *refinements* (Rhin–Viola, Zudilin) come from a finite **permutation group acting on the integral's parameters**, which produces extra common prime factors in the coefficients and so shrinks the effective denominator.

### Cited Findings
- Rhin–Viola, "The group structure for ζ(3)", Acta Arithmetica 97 (2001), 269–293, gives `μ(ζ(3)) < 5.513891`, improving Apéry's original ≈13.42; the method uses a finite permutation group (reported as of order 1920) acting on the parameters of Beukers-type integrals — [search synthesis of secondary sources citing Rhin–Viola](https://arxiv.org/pdf/math/0206176)
- Rhin–Viola's family is an eight-parameter family of integrals with parameters `h, j, k, l, m, q, r, s ≥ 0` subject to linear conditions, each yielding linear forms in 1 and ζ(3) — [Zudilin, *Arithmetic of linear forms involving odd zeta values*](https://arxiv.org/pdf/math/0206176)
- Zudilin's hypergeometric reformulation recovers the Rhin–Viola records for both ζ(2) and ζ(3) — [Zudilin, arXiv math/0206176](https://arxiv.org/pdf/math/0206176)
- **2026 update:** David Niedbala Giraudin, "A new upper bound for the irrationality exponent of ζ(3)" (arXiv:2609.26980, submitted 22 Sep 2026), gets `μ(ζ(3)) < 5.5138800` by applying *Rhin–Viola's own Theorem 5.1* at a new integral direction whose eight parameters are about 52,000 times Rhin–Viola's and shifted by at most 23; the improvement comes from the direction, not from widening the search range — [arXiv:2609.26980](https://arxiv.org/abs/2609.26980)
- Fischler's survey lists, as alternative routes to the *same* forms: Padé approximation (Prévost), hypergeometric series (§1.4), and modular forms (§1.10) — [Fischler, §1](https://ar5iv.labs.arxiv.org/html/math/0303066)
- Brown's "Irrationality proofs for zeta values, moduli spaces and dinner parties" reinterprets these integrals geometrically — [arXiv:1412.6508](https://arxiv.org/pdf/1412.6508)

### Inferences
- The Rhin–Viola parameters (h, j, k, l, m, q, r, s) are **not** the order parameter: the order is still a single n scaling all of them. The 2026 Giraudin paper makes this unusually explicit — the parameter vector is multiplied by ~52,000 and shifted by ≤23, i.e. it is a *direction* in the parameter cone, scaled arbitrarily far out. So even the heavily refined versions are "fixed dimension, unbounded scaling along a fixed direction".
- The group structure is an **arithmetic** device, not an analytic one: its function is to exhibit large common factors in the coefficients, which is equivalent to improving the denominator budget. This is the closest thing in the literature to "the integrality layer being improved on purpose".
- For the Collatz application the transferable idea is: when the naive denominator bound is too weak (as it is for Ball's very-well-poised series, below), the fix was found on the arithmetic side (common factors / finer valuations), never by making the analytic estimate sharper.

### Gaps
- I could not retrieve the full text of Rhin–Viola (2001); its paper is not freely available in the search results. The group order 1920 and the exact parameter conditions are from secondary sources (Zudilin and the 2026 Giraudin paper) and should be checked against the original before being stated as hypotheses.

---

## Ball–Rivoal and the "many values at once" generalizations: what changes when the number of constants grows

### Takeaway
When the dimension grows, the construction itself still has unbounded order, but two new problems appear that do not exist in the fixed-dimension case: (a) the denominator budget grows with the *weight*, and the naive integrality bound becomes insufficient; (b) non-vanishing stops being free and becomes the hardest step — this is stated outright in the recent literature.

### Cited Findings
- Ball's very-well-poised series `I_{TB,n}(z) = Σ_{k≥1} H_n(k) z^{−k}` satisfies `lim (log I_{TB,n}(1))/n = log((√2−1)^4)`, and naive integrality gives `2 d_n u_n ∈ ℤ`, `2 d_n⁴ v_n ∈ ℤ`. **This is not enough**, since `(√2−1)^4 · e^4 > 1`; the fix is to show `u_{TB,n} = u_{E,n}` and `v_{TB,n} = v_{E,n}`, recovering Apéry's sharper `d_n³` integrality — [Fischler, §1.9](https://ar5iv.labs.arxiv.org/html/math/0303066)
- **Ball–Rivoal (2001):** the dimension bound is `δ_ℓ ≥ (1−ε)/(1+log 2) · log ℓ` for the ℚ-span of 1, ζ(3), …, ζ(ℓ) — [Fischler, §2, Theorem 2.1 / Theorem 0.3](https://ar5iv.labs.arxiv.org/html/math/0303066)
- **Fischler–Sprang–Zudilin (Compositio Math. 2019), "Many odd zeta values are irrational":** for large odd s, at least `2^{(1−ε) log s / log log s}` of ζ(3),…,ζ(s) are irrational; the method constructs *several* linear forms with related coefficients, each coefficient depending on a divisor d in a simple way, so one can eliminate about as many odd zeta values as D has divisors — [Cambridge Core](https://www.cambridge.org/core/product/3F6B80B30009E47D75716A96E618779D); [arXiv:1802.09410](https://arxiv.org/pdf/1802.09410)
- **Fischler (2021), "Linear independence of odd zeta values using Siegel's lemma" (arXiv:2109.10136):** `dim_ℚ Span(1, ζ(3), ζ(5), …, ζ(s)) ≥ 0.21 √(s / log s)` for large odd s — the first *asymptotic* improvement over Ball–Rivoal's logarithmic bound. It uses **non-explicit** forms produced by Siegel's lemma, Siegel's criterion in place of Nesterenko's, and a generalization of Shidlovsky's lemma as the multiplicity estimate — [arXiv:2109.10136v3](https://arxiv.org/html/2109.10136v3)
- **Lai–Yu:** by modifying the auxiliary rational functions of Fischler–Sprang–Zudilin, at least `c √(s / log s)` of ζ(3),…,ζ(s) are irrational; their functions are **explicit**, which makes non-vanishing easier to verify than with Fischler's non-explicit ones — [search synthesis; see also arXiv:2407.14236](https://arxiv.org/pdf/2407.14236v2)
- **Fischler–Lai–Sprang–Zudilin, "Many more odd zeta values are irrational" (arXiv:2611.16156, v1 submitted 12 Nov 2026):** at least `2.78 √(s log log s / log s)` of ζ(3),…,ζ(s) are irrational, improving the previous bound by ~√(log log s). The proof combines four ingredients: the elimination technique, an arithmetic lemma of Fischler–Sprang–Zudilin, the hypergeometric constructions of Lai–Yu, and **the Hankel determinant method** as used in Fauzan's ζ(5) proof — [arXiv:2611.16156](https://arxiv.org/abs/2611.16156)
- **p-adic analogue (Lai, arXiv:2407.14236):** `dim_ℚ Span(1, ζ_p(3), ζ_p(5), …, ζ_p(s−1)) ≥ 1.119 log s / (1 + log 2)` for large even s; the authors note "the corresponding non-vanishing property is not obvious; it is proved in a delicate way" — [arXiv:2407.14236v2](https://arxiv.org/pdf/2407.14236v2)

### Inferences
- The failure mode when dimension grows is *always* the denominator exponent: Ball's series needs `d_n⁴` but only `d_n³` is affordable. The repair is arithmetic (identify the forms with Apéry's), never analytic.
- The sequence Ball–Rivoal (log s) → FSZ (2^{log s/log log s}) → Lai–Yu / Fischler (√(s/log s)) → FLSZ 2026 (√(s log log s/log s)) is a sequence of improvements in *dimension handling*, not in order handling. The order parameter n was never the obstruction in any of them.
- The explicit/non-explicit distinction (Lai–Yu's explicit rational functions vs. Fischler's Siegel-lemma forms) is exactly a trade between *constructibility* and *non-vanishing provability*: Siegel's lemma gives you small coefficients for free but tells you nothing about whether the resulting form is nonzero, which is why Fischler must import a Shidlovsky-type multiplicity estimate.

### Gaps
- I did not verify the exact ε-dependence or the precise constants in Lai–Yu; the constant c is quoted from a secondary summary.

---

## Nesterenko's criterion and the Siegel / Shidlovsky criteria: precise statements

### Takeaway
There are three distinct criteria with genuinely different hypotheses, and the difference between them *is* the handling of non-vanishing: Nesterenko needs a **two-sided bound** (a lower bound on |L_n(θ)|, strictly stronger than non-vanishing); Siegel needs a **full system** of independent forms (no lower bound); Fischler–Zudilin needs only a **ratio bound** |L_{n−1}|/|L_n| ≤ B_n.

### Cited Findings

**Siegel's criterion (1929)** — stated as Theorem 1.1 in Chantanasiri:
> *Hypotheses:* Let ϑ = (ϑ_1,…,ϑ_m) ∈ ℝ^m. For every ε > 0 there is a complete system of m+1 linearly independent integer linear forms `L_i(X) = Σ_{j=0}^m b_{ij} X_j` (i = 0,…,m) such that `max_i |L_i(1,ϑ)| ≤ ε / A^{m−1}`, where `A = max_{i,j} |b_{ij}|`.
> *Conclusion:* 1, ϑ_1, …, ϑ_m are linearly independent over ℚ.
— [Chantanasiri, "On the criteria for linear independence of Nesterenko, Fischler and Zudilin", Theorem 1.1](https://ar5iv.arxiv.org/html/0912.4904)

**Nesterenko's criterion (1985)** — stated as Theorem 1.2 in Chantanasiri:
> *Hypotheses:* c_1, c_2, τ_1, τ_2 positive reals; σ(n) positive, non-decreasing, with σ(n) → ∞ and `limsup σ(n+1)/σ(n) = 1`; ϑ ∈ ℝ^m. For all sufficiently large n there is an integer linear form `L_n = Σ ℓ_{in} X_i` in m+1 variables with
> `Σ |ℓ_{in}| ≤ e^{σ(n)}` and `c_1 e^{−τ_1 σ(n)} ≤ |L_n(1,ϑ)| ≤ c_2 e^{−τ_2 σ(n)}`.
> *Conclusion:* `dim_ℚ(ℚ + ℚϑ_1 + ⋯ + ℚϑ_m) ≥ (1+τ_1)/(1+τ_1−τ_2)`.
— [Chantanasiri, Theorem 1.2](https://ar5iv.arxiv.org/html/0912.4904)

- Nesterenko's original reference: *Vestnik Moskov. Univ. Ser. 1 Mat. Mekh.* (1985), 46–49; English translation *Moscow Univ. Math. Bull.* 40(1), 69–74 (1985). It is a variant of Siegel's 1929 criterion: Siegel uses upper bounds on *full systems* of forms, Nesterenko uses upper **and lower** bounds on a sufficiently dense sequence of *individual* forms. The proof was simplified by Amoroso and Colmez (2003) — [search synthesis](https://ar5iv.arxiv.org/html/0912.4904)
- Fischler's survey states a cleaner "exponential-rate" version as his **Theorem 2.8**: let `ℓ_n = Σ p_{j,n} X_j` have integer coefficients with `limsup |p_{j,n}|^{1/n} ≤ β` and `|ℓ_n(θ)|^{1/n} → α`, with `0 < α < 1` and `β > 1`. Then `dim_ℚ Span(θ_1,…,θ_s) ≥ 1 − log α / log β` — [Fischler, Theorem 2.8](https://ar5iv.labs.arxiv.org/html/math/0303066)
- **Fischler–Zudilin refinement** (Theorem 2.1 as developed in Chantanasiri), which *removes the lower bound entirely*:
> *Hypotheses:* ξ = (ξ_i)_{i≥0} real with ξ_0 = 1; (r_n) non-decreasing positive integers; (Q_n), (A_n), (B_n) positive reals with `lim A_n^{1/r_n} = ∞`; `Q_n B_n ≤ Q_{n+1} B_{n+1}` for large n. For all large n there is an integer form `L_n = Σ_{i=0}^{r_n} ℓ_{in} X_i` with `Σ_{i=0}^{r_n} |ℓ_{in}| ≤ Q_n`, `0 < |L_n(ξ)| ≤ 1/A_n` (**upper bound only**), and `|L_{n−1}(ξ)| / |L_n(ξ)| ≤ B_n`.
> *Conclusion:* `A_n ≤ 2^{r_n+1} (B_n Q_n)^{r_n}` for all sufficiently large n.
— [Chantanasiri, Theorem 2.1](https://ar5iv.arxiv.org/html/0912.4904)
- Chantanasiri's Corollary 2.3 recovers Nesterenko by setting `Q_n = c e^{σ(n)}`, `A_n = e^{τ'_2 σ(n+1)}`, `B_n = e^{(τ'_1 − τ'_2) σ(n)}`. Note that here **r_n is allowed to grow with n** — the number of variables need not be fixed — [Chantanasiri, Corollary 2.3](https://ar5iv.arxiv.org/html/0912.4904)
- Chantanasiri's Corollary 3.1 is the algebraic-independence analogue: with polynomial length ≤ e^{β_n}, degree ≤ d_n, and `e^{−α_n} ≤ |P_n(ϑ)| ≤ e^{−γ_n}`, one gets `γ_n ≤ log 2 + (C(d_n+t, t) − 1)(α_n + β_n − γ_{n−1} + log 2)`, under the monotonicity `α_n + β_n − γ_{n−1} ≤ α_{n+1} + β_{n+1} − γ_n` — [Chantanasiri, Corollary 3.1](https://ar5iv.arxiv.org/html/0912.4904)

**Siegel's criterion in Fischler's refined form** (his Proposition 1), which is what makes the √(s/log s) bound possible:
> *Setting:* θ_0,…,θ_p ∈ 𝕂_∞ with θ_0 ≠ 0; τ > 0; Q_n → +∞; an infinite set 𝒩 ⊂ ℕ; matrices [ℓ^{(n)}_{i,j}] with entries in 𝒪_𝕂.
> *(i)* As n → ∞ in 𝒩: `max_{i,j} |ℓ^{(n)}_{i,j}| ≤ Q_n^{1+o(1)}` and `max_i |ℓ^{(n)}_{i,0}θ_0 + ⋯ + ℓ^{(n)}_{i,p}θ_p| ≤ Q_n^{−τ+o(1)}`.
> *(ii)* For large n ∈ 𝒩, if all the linear forms vanish at (x_0,…,x_p) ∈ 𝕂^{p+1}, then **x_0 = 0** (not necessarily all x_i = 0).
> *Conclusion:* `dim_𝕂 Span_𝕂(θ_0,…,θ_p) ≥ ([𝕂_∞:ℝ]/[𝕂:ℚ])(τ+1)`.
Fischler notes the weakening of (ii) is legitimate because θ_0 ≠ 0, and that it allows the number of forms I_n+1 to be **less than** p+1 — [arXiv:2109.10136v3, Proposition 1](https://arxiv.org/html/2109.10136v3)

**Generalized Shidlovsky lemma** (Fischler's Theorem 3, from his reference [12]):
> For a system Y′ = AY with A ∈ M_N(ℂ(z)) and remainders `R(Y) = Σ_i S_i(z) y_i(z)` with deg S_i ≤ m: if the R(Y_j) lie in the Nilsson class at each point σ of a finite set Σ ∋ ∞ and are linearly independent, and if L is a nonzero differential operator of order μ annihilating all the R(Y_j), then the sum of the orders of vanishing at the points of Σ is bounded by `(m+1)(μ − #J_∞) + c_1`, where c_1 depends only on A and Σ. It rests on Fuchs' global relation on exponents.
— [arXiv:2109.10136v3, Theorem 3](https://arxiv.org/html/2109.10136v3)

### Inferences
- **The single most important structural fact for the user:** Nesterenko's criterion's *lower* bound `c_1 e^{−τ_1 σ(n)} ≤ |L_n(1,ϑ)|` is not just non-vanishing — it is a *quantitative* non-vanishing with a controlled rate. If you only have "F ≠ 0", you are in Siegel/Fischler–Zudilin territory, not Nesterenko territory. Fischler–Zudilin's Theorem 2.1 is the right template for someone who can prove 0 < |F_n| but has no rate: it substitutes the ratio condition `|L_{n−1}|/|L_n| ≤ B_n`.
- None of the four criteria constrains how the forms are built. They are pure black-box "if you can build it, you get the conclusion" statements. In particular **none of them requires polynomial or analytic interpolation** — a combinatorially constructed family of forms is admissible provided the size and bound hypotheses hold.
- Siegel's criterion (both versions) is the only one that needs *several* forms per n, i.e. a full or near-full system. That is a genuine extra cost: it forces you to have a whole matrix at each n, which is why Fischler must prove a multiplicity estimate.
- The dimension m (or p) is a *fixed* parameter in every statement; n ranges over all large integers. These criteria are therefore intrinsically "fixed dimension, unbounded order". The only one that lets the dimension grow with n is Fischler–Zudilin/Chantanasiri Theorem 2.1 via r_n.

### Gaps
- Sources differ in how they present Nesterenko's conclusion: Chantanasiri gives `(1+τ_1)/(1+τ_1−τ_2)` with the σ(n) formalism; Fischler gives `1 − log α / log β` with exponential rates. These should be reconcilable by reparametrization (α = e^{−τ_2}, β = e^{σ}), but I did not verify the identification, and the report should not assert they are literally the same statement.
- I could not retrieve Nesterenko's 1985 original (Russian, not freely available); all statements above are from restatements.

---

## Numbers built from two fixed primes {2^a 3^b}: Mahler's 3/2 problem, Z-numbers, powers of 3/2 mod 1

### Takeaway
There is a substantial literature on 2^a vs 3^b, but it is **not** of the Apéry type: nobody there constructs a small nonzero integer from an unbounded-length combination of 2^a 3^b. The two available technologies are (i) Baker/Matveev lower bounds for linear forms in two logarithms, which give *lower* bounds on |2^a − 3^b| but no matching construction, and (ii) the Flatto–Lagarias–Pollington "oscillation" bounds on {(3/2)^n}, which are inherently weaker than what is needed. The central problems are open.

### Cited Findings
- **Mahler (1968)** defined a Z-number as a real x with `{x (3/2)^n} < 1/2` for all n ∈ ℕ, and conjectured none exist. The conjecture is open — [Wikipedia, Mahler's 3/2 problem](https://en.wikipedia.org/wiki/Mahler%27s_3/2_problem); [Encyclopedia of Mathematics, Z-number](https://encyclopediaofmath.org/wiki/Z-number)
- **Flatto–Lagarias–Pollington (1995), Acta Arithmetica 70, 125–147** bound the oscillation Ω(p/q) of fractional parts of powers of a rational p/q > 1 from below. The Encyclopedia of Mathematics states it as `Ω(p/q) > 1/q`; the Google DeepMind formal-conjectures page states `1/p` instead. **These two sources conflict** — the original should be consulted — [Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Z-number); [DeepMind formal-conjectures, Mahler32](https://google-deepmind.github.io/formal-conjectures/FormalConjectures/Wikipedia/Mahler32.html)
- Mahler's conjecture would follow if `Ω(3/2) > 1/2`; the FLP bound does not reach that threshold for 3/2. A later result gives `limsup − liminf ≥ 1/3` for all real x > 0, still short of 1/2 — [Wikipedia, Mahler's 3/2 problem](https://en.wikipedia.org/wiki/Mahler%27s_3/2_problem)
- A 2024 preprint by Nikhil Kumar claims there are no Z-numbers in ℤ_+ = {1,2,3,…} — a restricted case only — [arXiv:2411.03468](https://arxiv.org/pdf/2411.03468)
- **Uniform distribution of (3/2)^n mod 1 is open.** One arXiv paper reports numerical evidence out to n = 10^8 with statistical tests, and explicitly notes the sequence's relevance to unsolved problems "including the Collatz conjecture" — [arXiv:1806.03559](https://www.arxiv.org/pdf/1806.03559)
- **Waring connection:** if an integer n > 6 satisfies a certain inequality on `{(3/2)^n}` then `g(n) = 2^n + ⌊(3/2)^n⌋ − 2`. Mahler showed the inequality holds for all sufficiently large n, but the effective threshold is open — [search synthesis; MathWorld, Power Fractional Parts](https://mathworld.wolfram.com/PowerFractionalParts.html)
- **Erdős's ternary problem** (the closest thing on the 2-side): does the base-3 expansion of 2^n ever omit the digit 2? Erdős conjectured yes for only finitely many n; verified up to n = 2·3^20 by Vardi; open — [Lagarias, "Ternary expansions of powers of 2"](https://arxiv.org/pdf/math/0512006)
- **Effective lower bounds for |3^m − 2^n|** go through Matveev's theorem on linear forms in logarithms, applied to `Λ = 3^n 2^{−m} − 1` with α_1 = 3, α_2 = 2, giving bounds of shape `|Λ| > (e·m)^{−8.4·10^8}`; for forms in only two logarithms there are results with much smaller constants (Laurent, Mignotte–Voutier) — [Kimura survey (Nihon Univ.)](https://www.cst.nihon-u.ac.jp/research/gakujutu/69/pdf/P-6.pdf); [Springer, s10998-025-00649-x](https://link.springer.com/article/10.1007/s10998-025-00649-x)
- Stewart's lecture notes on the primitive-divisor / linear-forms technology for such differences — [Stewart notes, Waterloo](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/stewart.notes_1_0_0.pdf)

### Inferences
- The {2,3} literature has the *opposite* logical direction from the Apéry recipe. Baker/Matveev gives you a lower bound on a nonzero quantity from *transcendence theory*; the Apéry recipe gives an upper bound from *analysis* plus a lower bound from *integrality*. In the 2–3 setting there is no analytic family producing arbitrarily small nonzero combinations, which is exactly why the problems are open: there is no "F" to squeeze.
- Note the direction of the Collatz quantity: `D = 2^S − 3^R` and `c(w) = Σ_{i: w_i=1} 3^{o(i)} 2^i`. The Apéry recipe needs |F| < 1 with F ∈ ℤ, i.e. the *archimedean* smallness of an integer. For `D | c(w)` the natural auxiliary is `c(w)/D`, which is not small — it is the *divisibility* that must fail. So the honest reading of the literature is that the Collatz question is closer to an S-unit/divisibility question than to a Diophantine-approximation question, and the Apéry recipe does not obviously translate without a genuinely new auxiliary.
- The one genuinely encouraging transfer is the *valuation* version (next section), where the "upper bound" layer is replaced by a p-adic valuation estimate and the "lower bound" layer by a product-formula/global argument. That machinery is about divisibility, not size.

### Gaps
- I found **no** work constructing small nonzero integers from unbounded-length {2^a 3^b} combinations in the Apéry/Hermite–Padé sense. If such work exists I did not locate it, and the searches above (Mahler 3/2, Z-numbers, Erdős ternary, |3^m − 2^n|) all returned the transcendence-theory or ergodic-theory literature instead.
- I did not find a source directly on "2^n mod 3^n" as a named Erdős problem; the nearby named problems are the ternary-digit problem and the (3/2)^n distribution problem. A targeted search of erdosproblems.com would be needed.
- The FLP constant (1/q vs 1/p) is genuinely disputed between two reference sources; do not state either without checking Acta Arith. 70 (1995).

---

## Catalogue of non-vanishing (F ≠ 0) mechanisms — including p-adic/integrality ones

### Takeaway
There are at least six distinct mechanisms, and **two of them are purely arithmetic** (a mod-q reduction of a determinant, and a valuation comparison among the coefficients). The 2026 Hankel-determinant work is the first place where the arithmetic mechanism is the *main* mechanism rather than a fallback.

### Cited Findings

**(1) Sign / positivity / Casoratian (Apéry, Beukers).** The tail identity `u_n ℓ − v_n = Σ_{k>n} 6u_n/(k³ u_k u_{k−1})` has all terms positive, so it is nonzero for every n. Equivalently the Beukers integrand is strictly positive on the open unit cube — [Fischler, §1.1, §1.3](https://ar5iv.labs.arxiv.org/html/math/0303066)

**(2) Asymptotic/saddle-point non-degeneracy (Nesterenko's complex integral).** The explicit asymptotic `I_{ℂ,n}(1) ≈ π^{3/2} 2^{3/4} n^{−3/2}(√2−1)^{4n+2}` is nonzero for large n, which gives non-vanishing as a corollary of the decay estimate itself — [Fischler, §1.4–1.5](https://ar5iv.labs.arxiv.org/html/math/0303066)

**(3) Multiplicity estimates / Shidlovsky-type lemmas (Fischler 2021).** When the forms come from Siegel's lemma they are non-explicit, so non-vanishing must be imported from the differential system: a nonzero operator of order μ annihilating the remainders forces a bound on total vanishing order, via Fuchs' global relation — [arXiv:2109.10136v3, Theorem 3](https://arxiv.org/html/2109.10136v3)

**(4) Valuation comparison on the coefficients (Lai–Sprang 2023/2025) — arithmetic, replaces non-vanishing entirely.** Their Lemma 2.2:
> Let ξ_0,…,ξ_s ∈ ℚ_p with ξ_0 ≠ 0, and L_n = ℓ_{0,n}X_0 + ⋯ + ℓ_{s,n}X_s ∈ ℤ[X] non-trivial. Suppose there is an unbounded I ⊆ ℕ and for each n ∈ I a prime ℓ(n) with
> (1) `max_i |ℓ_{i,n}| · |L_n(ξ)|_p → 0`;
> (2) for n ∈ I, `v_{ℓ(n)}(ℓ_{0,n}) < v_{ℓ(n)}(ℓ_{i,n})` for i = 1,…,s;
> (3) `ℓ(n) → ∞`.
> Then at least one of ξ_0,…,ξ_s is irrational.
The mechanism: if all ξ_i were rational then for almost all n they are ℓ(n)-adically integral with ξ_0 a unit (since ℓ(n) → ∞), so condition (2) forces `v_{ℓ(n)}(L_n(ξ)) = v_{ℓ(n)}(ℓ_{0,n})`, which is **finite**, hence L_n(ξ) ≠ 0. Non-vanishing is *deduced* from a valuation comparison on the coefficients, not proved about the values. An archimedean analogue is their Lemma 2.3, replacing (1) by `|L_n(ξ)| → 0` — [arXiv:2306.10393, Lemma 2.2](https://ar5iv.labs.arxiv.org/html/2306.10393)
- Lai–Sprang state the motivation plainly: "the main difficulty consists in proving the non-vanishing of the resulting linear forms", and the archimedean arguments of Fischler–Sprang–Zudilin and Lai–Yu "do not work in the case of p-adic zeta values"; it is also not known whether all p-adic odd zeta values are nonzero — [arXiv:2306.10393](https://ar5iv.labs.arxiv.org/html/2306.10393)

**(5) Reduction of a determinant modulo a well-chosen prime (Lai, Oct 2026) — arithmetic.** For the determinant `J_n = (1/∏_{i=0}^{3n−1} i!²) · det(ℒ_n(t^{i+j}))_{0≤i,j<3n}`: pick a prime `q ≡ 1 (mod 9)` with `q > |b|`, set `m = (q−1)/9`; then reducing a suitable basis matrix mod q gives determinant `≡ ∏(−4b² b_j²) (mod q)`, a unit, hence `J_{2m} ≠ 0`. Dirichlet's theorem on primes in arithmetic progressions then supplies infinitely many such q, so `J_n ≠ 0` for infinitely many n — [arXiv:2610.06838v1 (Li Lai, Xiamen Univ., submitted 5 Oct 2026)](https://arxiv.org/html/2610.06838v1)

**(6) Positivity of a Gram determinant (Davidson, Dec 2026).** Davidson's independent ζ(5) proof uses "positive Gram determinants of factorially normalized polynomials" — i.e. mechanism (1) applied to a determinant, since a Gram determinant of linearly independent vectors is automatically > 0 — [arXiv:2612.06858 (Morley Davidson, v1 4 Dec 2026)](https://arxiv.org/abs/2612.06858)

**Supporting arithmetic in the determinant method (Lai, Oct 2026)** — the p-adic side of the squeeze, worth stating because it is the closest thing in the literature to a pure-integrality lower bound:
- Entries are rational by partial fractions with poles at 0, −1, …, −6n of order ≤ 2.
- lcm denominators enter via: `lcm[1,…,i] · (d/dt)(t choose i)` evaluated at t = −k is an integer, giving `v_p ≥ −⌊log_p(3n)⌋` on derivatives of binomials; and `v_p(H_k^{(s)}) ≥ −s⌊log_p k⌋`.
- Lemma 4.1: `v_p(J_n) ≥ −12n⌊log_p(8n)⌋` for all p; `v_p(J_n) ≥ −12n` for `p > √(8n)`; `v_p(J_n) ≥ 0` for `p > 6n`.
- Finer bounds for `√(8n) < p ≤ 6n` come from splitting by residue classes mod p and using **rank restrictions** on the matrix (Lemmas 4.3–4.4) — this is where "it's a determinant, not just a number" pays off.
- Proposition 5.5: `Σ_p v_p(J_n) log p ≥ −(30.83 + o(1)) n²`; the product formula converts this into a lower bound on |J_n| for nonzero J_n.
- Proposition 6.6 (the analytic side): `|J_n| ≤ e^{−31 n²}` for large n, from a contour representation, Heine's identity, and orthogonal polynomials for the weight `2/(e^{πy} + e^{−πy})`.
- Contradiction: the two bounds (−30.83 n² vs −31 n²) conflict along the infinite subsequence where J_n ≠ 0. **Theorem 1.6: 1, ζ(3), ζ(4) are linearly independent over ℚ.**
— [arXiv:2610.06838v1](https://arxiv.org/html/2610.06838v1)
- Li Lai's summary of why Fauzan's method works at all: "using basic properties of determinants, and assuming that ζ(5) ∈ ℚ, Fauzan was able to show that v_p(I_n) is much larger than the entrywise lower bound", and "Hankel determinants yield finer p-adic estimates" — [search synthesis of arXiv:2610.06838 and arXiv:2611.16156](https://arxiv.org/html/2611.16156v1)

### Inferences
- **Yes, non-vanishing is sometimes proved by a p-adic/integrality argument rather than an analytic one** — this is mechanism (4) and (5), and both are from 2023–2026. Mechanism (5) in particular is: *reduce the integer matrix mod a prime chosen in an arithmetic progression and show the reduction is invertible.* This is the cleanest template available for someone whose hardest step is non-vanishing and whose object is combinatorial/integral rather than analytic.
- Mechanisms (4) and (5) both need a *supply* of primes (ℓ(n) → ∞ for (4); Dirichlet's theorem for (5)). That is the price: non-vanishing holds only along a subsequence, which is exactly why the criteria were weakened to "for infinitely many n".
- For the Collatz setting, mechanism (5) is the structurally closest: it proves 0 < |F| by exhibiting a prime q where the reduction is a unit, and it proves the size bound by *summing valuations over all primes and invoking the product formula*. Both layers are arithmetic; only Proposition 6.6 is analytic. That inverts the usual balance of the Apéry recipe.
- Mechanism (5) is also where the determinant's *rank structure* is used arithmetically (Lemmas 4.3–4.4: residue classes mod p plus rank restrictions). A single number has no rank; a matrix does. This is the technical reason the Hankel method beats the single-linear-form method.

### Gaps
- Fauzan's own preprint is on Zenodo, not arXiv, and I could not open it. The two cited Zenodo DOIs conflict (…22826418 vs …22826419) across sources. Everything about Fauzan's construction above is from Lai's and FLSZ's descriptions of it, not from the original.
- I did not retrieve the precise definition of ℒ_n in Lai's paper beyond "combines sums over m ≥ 1 of R_n(t)P(t) and its derivatives at t = m", with `R_n(t) = [(6n)!²/(2n)!³] · (t−2n)_{2n}³ / (t)_{6n+1}²`.

---

## Small nonzero integers from combinatorial objects of unbounded length (words, paths, walks)

### Takeaway
The genuine answer is: the closest existing examples are **determinantal**, not word- or path-based. The 2026 Hankel/Gram-determinant proofs of ζ(5) are a construction whose *order grows without bound at fixed dimension* and whose non-vanishing is proved combinatorially/arithmetically; but I found **no** irrationality proof in which the small nonzero integer is indexed by a word or a lattice path.

### Cited Findings
- **Fauzan (17 Sep 2026), "ζ(5) is irrational"** — the first proof of irrationality of ζ(5), posted on Zenodo, using Hankel determinants. FLSZ's abstract dates it to 17 September 2026 and notes it appeared "a few weeks after powerful AI tools became available" — [arXiv:2611.16156](https://arxiv.org/html/2611.16156v1)
- MathWorld describes the construction as integer polynomials built from rationally normalized Hankel determinants, which give a tiny nonzero value at ζ(5) and hence a contradiction, with a reported irrationality measure ≤ 260 — [MathWorld, ζ(5)](https://mathworld.wolfram.com/RiemannZetaFunctionZeta5.html)
- arXiv:2611.01708 improves the ζ(5) irrationality-exponent bound to 171 — [arXiv:2611.01708](https://arxiv.org/pdf/2611.01708)
- **Formal verification:** the Archive of Formal Proofs entry *The Irrationality of ζ(5)* (Alex Raymond Hyman, 26 Oct 2026) formalizes Fauzan's argument in Isabelle/HOL, as a port of a Lean 4/Mathlib formalization by "domino14". The port replaces Lean's dependently typed matrices with Jordan_Normal_Form matrices and ℚ_p with truncated rational series modulo powers of p. Dependencies include the Prime Number Theorem entry (used for prime sums in the Riemann-sum limit results); the only oracle is `holds`, from 72 numeric inequalities discharged by `approximation`; the author states the port was done with AI assistance and that he has audited it — [AFP, Zeta_5_Irrational](https://isa-afp.org/entries/Zeta_5_Irrational.html)
  - Note: one search summary attributed the Lean formalization to Romik; the AFP page itself attributes it to "domino14". **Sources conflict on the Lean author.**
- **Davidson (4 Dec 2026), "The irrationality of ζ(5) and finite windows of odd zeta values":** an independent proof using positive Gram determinants of factorially normalized polynomials, a local argument making the determinant a primitive integer polynomial, and a logarithmic potential for the decay estimate at ζ(5); the author states Lean verifies the proof and its finite inequalities. For *finite windows*, the paper selects **nonzero minors of Hankel matrices built from derivatives of rational functions** and applies uniform estimates with arithmetic and contour certificates, concluding that in each of the windows {5,7}, {7,9,11,13}, {9,11,…,21}, {15,17,…,41} at least one zeta value is irrational, and that the windows at 7 and 15 together give at least two irrational values among ζ(7),…,ζ(41) — [arXiv:2612.06858](https://arxiv.org/abs/2612.06858)
- Earlier Hankel-determinant work on zeta values exists (e.g. "Hankel Determinants of Zeta Values", arXiv:1510.01901, 2015), predating the 2026 breakthrough — [arXiv:1510.01901](https://arxiv.org/pdf/1510.01901)
- **Negative result on the combinatorial question:** a dedicated search for irrationality proofs built on lattice paths / Lindström–Gessel–Viennot returned only enumerative determinant-evaluation literature (Catalan/Hankel determinants, non-intersecting lattice path families, LGV), with **no** source linking these tools to a proof that a number is irrational or to a construction forcing a nonzero integer determinant — [search over arXiv:1801.05608, arXiv:0911.1737, arXiv:math/0702566](https://arxiv.org/pdf/0911.1737)

### Inferences
- The 2026 Hankel/Gram determinant method is the best available model of "arbitrarily large combinatorial object, fixed dimension": the matrix has order 3n (Lai's J_n) or similar, growing without bound, while the dimension stays at 2 or 3 constants. Crucially, the *extra power* comes from the matrix having rank structure that a single linear form lacks — rank restrictions mod p are what give the finer valuation bounds.
- The LGV/non-intersecting-path machinery is in principle exactly the tool for evaluating such determinants combinatorially, and the 2026 proofs use determinants whose entries are explicit rational-function functionals. Bridging the two (a combinatorially-evaluated Hankel determinant used for an irrationality proof) appears to be genuinely unexplored, not merely unfound by me.
- For the user's diagram: in Lai's proof the "archimedean upper bound" is `|J_n| ≤ e^{−31 n²}` and the "integrality lower bound" is `Σ_p v_p(J_n) log p ≥ −30.83 n²` via the product formula. Both scale as n², not n — i.e. the order parameter enters quadratically because it is a determinant of size ∝ n. That is a *good* sign for an unbounded length parameter: the squeeze gets *stronger*, not weaker, as n grows, and the margin (31 vs 30.83) is a fixed ratio independent of n.
- Nothing I found requires a bounded order parameter. The constructions that *fail* fail for arithmetic-budget reasons at fixed order-growth rate (Ball's d_n⁴ vs the affordable d_n³), not because the order could not grow.

### Gaps
- I could not read Fauzan's original preprint (Zenodo only, DOI disputed between sources), nor the body text of Davidson's paper (the PDF did not decode to readable prose through the fetch tool; only the abstract page was readable).
- I have not verified whether Fauzan's ζ(5) result has been peer-reviewed; the primary sources are preprints plus two independent formalizations (Lean/Mathlib and Isabelle/AFP), which is strong but not journal publication. MathWorld's reference list reportedly gives a 2006 date for Fauzan's preprint, conflicting with the 2026 date in the arXiv papers — treat the MathWorld bibliography entry as unreliable here.
- No source was found for the specific question of whether anyone has used words over {0,1} or Collatz-type combinatorial data as the index set for a small-nonzero-integer construction.
