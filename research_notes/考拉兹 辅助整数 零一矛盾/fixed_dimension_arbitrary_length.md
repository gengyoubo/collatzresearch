# Methods that prove nonvanishing / finiteness for FIXED dimension but ARBITRARY length

Scope note for the report writer: the target application is Collatz cycles written as words in the two
affine maps α(x) = (3x+1)/2, β(x) = x/2. A word w of length S with R letters α composes to
x ↦ (3^R/2^S)x + c(w)/2^S, fixed point c(w)/D with D = 2^S − 3^R; a nontrivial cycle exists iff D | c(w).
Here c(w) = Σ_{j=1}^{R} 3^{R−j} 2^{s_j} is a sum of **R terms** in the multiplicative group ⟨2,3⟩, so the
number of monomials grows with the word. Every section below states what is fixed, what grows, and what
absorbs the growth. A general caveat on sources: the December-2026 Skolem/Positivity/Vojta results are
machine-assisted (Lean) preprints whose independent verification is itself recent; I flag provenance where
relevant.

Primary source used throughout for the Skolem material: P. Bacik, T. Karimov, F. Luca, J. Nieuwveld,
J. Ouaknine, D. Purser, J. Worrell, *A Survey of the Skolem and Positivity Problems for Linear Recurrence
Sequences*, dated **22 December 2026** — [survey PDF](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
(I extracted the full text of this PDF locally; quotations and theorem numbers below are from it.)

## Q1. Skolem–Mahler–Lech and the p-adic Skolem method: statement, mechanism, limits, 2026 status

### Takeaway
Skolem's p-adic method is the cleanest instance of "fixed dimension, arbitrary index": the order d of the
recurrence is fixed, the index n is unbounded, and the growth is absorbed by **interpolating the index into a
p-adic variable** (a Mahler series in x that agrees with u_{Ln+r} at every n ∈ ℕ), after which Strassmann's
theorem bounds the zeros of a *single* p-adic analytic function. The mechanism gives finiteness but **no
stopping rule**; as of November 2026 the Skolem Problem was open in general, and in December 2026 it was
announced as decidable for integer LRS of every order via machine-assisted proofs built on an effective
Subspace Theorem / Vojta's conjecture.

### Cited Findings
- **Theorem (Skolem–Mahler–Lech).** For an LRS u over a field of characteristic 0, the zero set
  Z(u) = {n ∈ ℕ : u_n = 0} "is the union of finitely many full arithmetic progressions together with a
  finite set"; equivalently each non-zero non-degenerate subsequence has finitely many zeros. Proved by
  Skolem (ℚ), Mahler (algebraic), Lech (general char 0); "All three proofs proceed via Skolem's p-adic
  method" — [survey, Theorem 16, §3.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **The p-adic method, step by step** (survey §5.2): write u_n = e₁ᵀAⁿv₀ with A the companion matrix,
  det A = ±a₀ ≠ 0. Pick an odd prime p ∤ det(A). Pigeonhole mod p gives A^i ≡ A^j (mod p); cancelling A^i
  gives **A^L = I + pB** with B integral, L = j − i. Then for each residue r,
  u_{Ln+r} = e₁ᵀA^r(I+pB)^n v₀ = Σ_{k≥0} C(n,k)·p^k e₁ᵀA^rB^k v₀. Setting c_{r,k} = p^k e₁ᵀA^rB^kv₀ and
  f_r(x) = Σ_k c_{r,k} C(x,k) (a Mahler series), v_p(c_{r,k}) ≥ k, which for odd p suffices for f_r to be
  analytic on ℤ_p, and f_r(n) = u_{Ln+r} for all n ∈ ℕ. Either f_r ≡ 0 (a full progression of zeros) or
  Strassmann bounds its zeros on ℤ_p — [survey §5.2](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Where the ineffectivity sits** (verbatim sense): "Strassmann's Theorem gives a computable bound on the
  number of zeros of each non-zero f_r in ℤ_p. Suppose, for instance, that the bound is one. How far along
  the subsequence should we search before concluding that no term vanishes? The bound gives us no stopping
  rule. Even if we know that a p-adic zero exists, we still have to decide whether it belongs to ℤ or ... to
  ℕ." — [survey §5.2](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Effective bound on the NUMBER of zeros (not their size).** Theorem 17: there is an effectively computable
  N(d) such that any non-zero non-degenerate LRS of order d has at most N(d) zeros; explicitly one may take
  N(d) = (8d^d)^{8d^{6d}} (Schmidt, then Allen, then Amoroso–Viada, Acta Arith. 147 (2011) 387–396). Beukers
  showed order 3 has ≤ 6 zeros (Berstel's sequence u_{n+3}=2u_{n+2}−4u_{n+1}+4u_n, zero set
  {0,1,4,6,13,52}), while N(3) > 10^{10^9}. "no effective bound is currently known in general on the
  magnitude of the zeros, and Theorem 17 does not directly help with their computation: even if one knows
  that there are at most N zeros, one does not know in what range to search for them" —
  [survey §3.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Characteristic 0 is essential.** Over 𝔽_p(x), u_n = (x+1)^n − x^n − 1 (order 3) vanishes exactly at powers
  of p: infinite zero set with no infinite arithmetic progression. Structure in char p is given by Derksen's
  theorem via p-automatic sets, and Skolem is decidable there —
  [survey §3.3, §9](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Status at end of November 2026.** Unconditional decidability was known only at low orders (order ≤ 4;
  Bacik, *Completing the picture for the Skolem problem on order-4 linear recurrence sequences*, TheoretiCS
  4(28), 2025 — [arXiv:2409.01221](https://arxiv.org/abs/2409.01221)); conditional decidability for simple
  LRS of every order follows from a weak form of the **p-adic Schanuel Conjecture** (Bilu, Luca, Nieuwveld,
  Ouaknine, Purser, Worrell, *Skolem meets Schanuel*, MFCS 2022 — [arXiv:2204.13417](https://www.arxiv.org/abs/2204.13417));
  a Cramér-type prime-gap heuristic also yields conditional decidability (*Conjectural Decidability of the
  Skolem Problem* — [arXiv:2607.15510](https://arxiv.org/pdf/2607.15510)). The problem is NP-hard and "No
  hardness result stronger than NP-hardness is currently known" —
  [survey §5.1, §1](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **December 2026 breakthrough.** "On 7 December 2026, L. Alpöge, an anonymous collaborator, and Anthropic's
  Claude announced results that settle several of the questions in Section 9.3. Their proofs are written in
  Lean. A. V. Sutherland describes how he independently checked the formal proofs." Consequence: "Given an
  integer LRS of any order, we can now compute its entire zero set", Bi-Skolem and algebraic LRS follow, and
  ℕ itself is a Universal Skolem Set. On 11 December OpenAI announced a proof of the full p-adic Schanuel
  Conjecture (also checked by Sutherland), making the p-adic Skolem algorithm unconditional. Positivity is
  now decidable for **simple** LRS of every order, with an explicit threshold N = E₇(d! + H + 490) where
  E_j is j-fold exponentiation; with repeated roots Positivity "remains open even at order 6" —
  [survey §10](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
  Related independent routes cited there: He–Jian and Kravatskiy, *Decidability of the Skolem problem from
  Vojta's conjecture* (arXiv:2612.25347, 2026); Jian–He, arXiv:2612.20482; all drawing on OpenAI's
  *Vojta's conjecture and strong Bombieri–Lang*.
- Wikipedia's *Skolem problem* page (last edited 19 Dec 2026) still opens with "It is not known whether there
  exists an algorithm that can solve this problem", while recording the December 2026 Alpöge announcement and
  the Lean formal statements, with "citation needed" tags — [Wikipedia](https://en.wikipedia.org/wiki/Skolem_problem).
  This is a genuine conflict of currency between the Wikipedia lead and the December-22 survey; the survey is
  the better source.
- **Effective quantitative core of the new results** (survey §10.2, reporting Bacik–Karimov–Majumdar–Ouaknine–
  Worrell, *On the complexity of the Skolem problem*, 2026, Theorems 1 and 3): for fixed order there is a
  deterministic polynomial-time algorithm computing the whole zero set; every "exceptional" zero satisfies
  n ≤ F(k)·d⁴·s where s is the input bit length and k the number of root groups. "The proof ... uses a form
  of the **abc inequality for several summands**, derived from an intermediate step in the proof of the
  effective Subspace Theorem. What makes this inequality useful is that it counts each prime ideal only once.
  Raising a number to a high power introduces no new prime divisors." The toy mechanism given there is
  exactly a 0/1-type squeeze: if A(n)2ⁿ + B(n)3ⁿ = 0 with A, B of fixed degree and O(s)-bit coefficients,
  then 3ⁿ | A(n), but A(n) has only O(s + log(n+1)) bits while a non-zero multiple of 3ⁿ needs ≥ n bits,
  forcing n = O(s) —
  [survey §10.2](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **The order must stay fixed for polynomial time, but multiplicities may grow:** the algorithm runs in
  E₂(O(m log(m+1)))·s^{O(1)} where m counts *distinct* characteristic roots — "fixing the number of distinct
  roots suffices for polynomial time, even if their multiplicities grow without bound" —
  [survey §10.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Positivity is Diophantine-hard beyond order 5.** Theorem 54: decidability of (Ultimate) Positivity at
  order 6 would make the approximation type L(t) (resp. Lagrange constant L_∞(t)) uniformly computable for
  the dense family t = arg(p+qi)/2π with p²+q²=1, pq ≠ 0 — constants not known for even a single such
  number; "even proofs of undecidability would have substantial Diophantine consequences" —
  [survey §7.4](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).

### Inferences
- The mechanism that absorbs unbounded length here is **p-adic interpolation of the length parameter**: a
  one-parameter family indexed by n is replaced by one analytic function of a p-adic variable. This requires
  the family to be *finitely generated by a fixed linear map* — u_{n+1} = Au_n. The Collatz word family is not
  of this form: different words of length S are not successive iterates of one fixed matrix, they form a
  binary tree of 2^S leaves. To use Skolem's method one must first collapse the tree to a one-parameter
  family, e.g. fix a periodic pattern w = v^k and let k → ∞, in which case c(v^k) and D(v^k) *are* LRS in k
  and the SML machinery applies verbatim. That is precisely the "fixed number of blocks" reduction the Collatz
  cycle literature already performs (see Q6).
- Even in the best case, Skolem gives finiteness of the exceptional set and (post-December 2026) effectivity,
  but it answers "for which n does an LRS vanish", not "for which of 2^S words does a divisibility hold". The
  number of unknowns in the Collatz problem grows with S; that is the structural difference, not the size of n.
- The *useful* transferable piece is not Strassmann but the §10.2 squeeze: divisibility by a large power of a
  prime versus bit length. That is a genuine 0 < |F| < 1 argument valid at unbounded index with a **fixed
  number of summands**.

### Gaps
- I could not independently verify the Alpöge–Anonymous–Claude Lean proofs or Sutherland's verification notes
  (these are cited in the survey as "Lean proof, Project 3/11, 2026" and MIT verification pages, not as
  refereed publications). Some cited "other proofs" are attributed to AI systems (e.g. reference [63]
  "GPT-6.3 Astra ... Piloted by F. Baccetti"), so provenance is unusual and should be reported as such.
- No source found giving an *effective* version of Skolem's p-adic method itself (i.e. effectivity from
  Strassmann alone); every effective route goes through Baker, Subspace or Vojta.

## Q2. Strassmann / Weierstrass preparation as a nonvanishing device — and could it count words?

### Takeaway
Strassmann bounds zeros of **one** p-adic power series by the index of its largest coefficient; it is the
p-adic analogue of "a non-zero analytic function on a compact disc has finitely many zeros". It counts zeros
of a function of one variable, so it can only count words if the word family is parametrised by one (or
boundedly many) p-adic variables — which is false for arbitrary binary words.

### Cited Findings
- **Theorem (Strassmann).** Let f(x) = Σ_{n≥0} c_n x^n be a non-zero p-adic power series converging on the
  closed unit disc D(0,1), and let N be the largest index with |c_N|_p = max_{n≥0} |c_n|_p. Then f has at
  most N zeros in D(0,1). "Strassmann's Theorem is the p-adic analogue of the basic complex-analytic fact
  that a non-zero analytic function on a compact disc has only finitely many zeros, and is what underlies the
  finiteness assertion of the Skolem–Mahler–Lech Theorem" —
  [survey, Theorem 9, §2.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Weierstrass preparation.** Any such f factors as f(x) = u(x)·P(x) with deg P = N, all roots of P in the
  closed unit disc of ℂ_p, and u a unit (convergent, zero-free) on the disc; "Some roots of P may lie outside
  ℚ_p. For example, x²+1 has two roots in the closed unit disc of ℂ₃ and none in ℤ₃. This finer statement
  underlies the complexity results of Section 5.5" —
  [survey §2.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Mahler-series convergence criterion** (the bridge from integer sequences to power series): f(x) =
  Σ_k c_k C(x,k) with |c_k|_p → 0 defines a continuous f : ℤ_p → ℚ_p (Mahler), and it rearranges to a power
  series convergent on the closed unit disc once v_p(c_k) − v_p(k!) → ∞; since v_p(k!) = Σ_{j≥1}⌊k/p^j⌋ ≤
  k/(p−1), **v_p(c_k) ≥ k suffices for odd p** and v_2(c_k) ≥ 2k for p = 2 —
  [survey §2.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Isolation of a known zero (leapfrogging), Lemma 22.** If f(q+y) = a_m y^m + a_{m+1}y^{m+1} + … converges
  on ℤ_p with m ≥ 1, a_m ≠ 0, all a_j ∈ ℤ_p and ν = v_p(a_m), then v_p(f(x)) = ν + m·v_p(x−q) whenever
  v_p(x−q) > ν. This gives an effective disc around a known zero containing no other zero, and can sometimes
  be used to certify zero-freeness —
  [survey §5.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).

### Inferences
- The counting is strictly one-dimensional in the *variable*, not in the data: N is the index of the dominant
  coefficient, and in the Skolem construction the p-adic smallness comes from the factor p^k in
  c_{r,k} = p^k e₁ᵀA^rB^kv₀, i.e. from A^L ≡ I (mod p). An analogous device for words would need a map
  ℤ_p → ℤ_p (or ℤ_p^t, t fixed) whose zeros correspond to cyclic words, i.e. a p-adic interpolation of
  w ↦ c(w) − k·D. Words of length S form a set of size 2^S, not a p-adic line, so there is no such
  interpolation unless the letters are themselves a function of a bounded number of p-adic parameters
  (periodic words, words from a fixed finite automaton driven by n, etc.).
- A promising *partial* transfer: the map k ↦ c(v^k) mod D(v^k) for a fixed block v is a one-parameter
  family, and Strassmann/leapfrogging would bound the number of k with D | c for that fixed v. This bounds
  words *within each periodic family*, which is a measure-zero subfamily of all words; it cannot bound all
  words of length S.
- Strassmann does give a template for the kind of statement the user wants ("at most N solutions"), but the
  bound N there is the index of the dominant coefficient of an explicitly constructed series — any analogue
  for words would require the analogous "dominant monomial" structure in a generating object indexed by words,
  e.g. a non-commutative/automatic power series Σ_w c(w) X^w. I found no literature doing this.

### Gaps
- I found no published attempt to run a Strassmann-type zero count over a free monoid (words) rather than over
  a p-adic disc. This appears to be genuinely absent from the literature, not merely unfound.

## Q3. Mahler's method: fixed functions, arbitrary iteration depth

### Takeaway
Mahler's method is the one classical transcendence method whose *structural* parameter is iteration depth:
a fixed linear functional system f(z^q) = A(z)f(z) is iterated k times, k → ∞, and the growth is absorbed by
the functional equation itself (self-similarity), the nonvanishing step being a **vanishing theorem** saying
an auxiliary polynomial/power series cannot vanish at the deep iterates α^{q^k} for a "large" (piecewise
syndetic) set of k.

### Cited Findings
- Adamczewski and Faverjon, *Mahler's method in several variables and finite automata*
  ([arXiv:2012.08283](https://arxiv.org/abs/2012.08283)), "develop a theory of linear Mahler systems in
  several variables" that applies "without any restriction on the matrices defining the corresponding Mahler
  systems"; applications include that "no irrational real number can be automatic in two multiplicatively
  independent integer bases", a generalization of Cobham's theorem, and a multivariate generalization of
  Nishioka's theorem.
- **Lifting + purity.** Their Theorem 2.3 (lifting) shows algebraic relations among the *values* lift to
  relations among the *functions*; Theorems 2.6 and 2.8 (purity) conclude that "the only algebraic relations
  between the coordinates of ℰ are those that can be trivially derived from the pure algebraic relations",
  under either equal spectral radii plus a T-independence condition on the point (2.6) or pairwise
  multiplicatively independent spectral radii (2.8) —
  [ar5iv HTML of arXiv:2012.08283](https://ar5iv.labs.arxiv.org/html/2012.08283).
- **The vanishing theorem (their Theorem 5.4).** Fixed data: transformation matrices T₁,…,T_r in a class ℳ
  with pairwise multiplicatively independent spectral radii, admissible pairs (T_i, α_i), and a non-zero
  power series g. Growing data: an iteration vector 𝒌_l = (k_{l,1},…,k_{l,r}) with ‖𝒌_l − lΘ‖ = O(1),
  Θ = (1/log ρ(T₁),…,1/log ρ(T_r)) — so the depths grow linearly in l along a fixed direction. Conclusion:
  the set of l for which g vanishes at T_{𝒌_l}α is **negligible, i.e. not piecewise syndetic**. The proof
  "is based on [Corvaja–Zannier's] vanishing theorem, which is derived from the subspace theorem"; Szemerédi's
  theorem (arbitrarily long APs in piecewise syndetic sets) and Brown's lemma enter via Lemma 5.2 and are used
  in an auxiliary Lemma 5.6 — [ar5iv HTML of arXiv:2012.08283](https://ar5iv.labs.arxiv.org/html/2012.08283).
- **Simplifications.** Nishioka, Tanaka and Tanuma (*Mahler Method and Vanishing Theorem*,
  [arXiv:2610.23435](https://arxiv.org/abs/2610.23435), v1 16 Oct 2026, v2 29 Oct 2026) aim "to simplify
  their long proofs"; they observe that "a vanishing theorem for polynomials, rather than power series, is
  sufficient", prove the vanishing theorem **without** Szemerédi's or Corvaja–Zannier's theorems, give a
  refined version in the single-transformation case, and apply it to algebraic independence of certain
  continued fractions.
- A separate, elementary one-variable proof of Nishioka's theorem by Adamczewski and Faverjon appeared in
  Comptes Rendus Mathématique 361 (2023), 1011–1028; their own summary notes the multivariable setting "needs
  a general vanishing theorem and tools from ergodic Ramsey theory and Diophantine approximation"
  (search-result summary of [doaj record](https://doaj.org/article/f816a44e54f740f6bb36bc85fab351c4) and
  [author page PDF](https://adamczewski.perso.math.cnrs.fr/Nishioka.pdf); I did not read the full texts).

### Inferences
- The absorbing mechanism is **a fixed functional equation plus a nonvanishing statement at deep iterates**.
  Crucially, the conclusion is of the form "the bad set of depths is small (not piecewise syndetic)", not
  "the bad set is empty" — the method tolerates sporadic deep coincidences. For a Collatz contradiction device
  one needs emptiness, so even a perfect Mahler analogue would leave an unbounded sparse exceptional set.
- The Collatz word map does have a self-similarity: appending a letter is a fixed affine substitution on
  (c, 2^S, 3^R). So a Mahler-style setup is conceivable: generating function F(z) = Σ_w c(w) z^{|w|} satisfies
  a linear q-difference/Mahler-type relation only if the letter choice is driven by a base-q digit expansion,
  i.e. for *automatic* words. Arbitrary words again fall outside.
- Both the Adamczewski–Faverjon and the Nishioka–Tanaka–Tanuma vanishing theorems ultimately rest on
  Subspace-Theorem technology (Corvaja–Zannier) or on Szemerédi-type combinatorics; neither yields effective
  bounds. So Mahler's method is not a source of an explicit 0 < |F| < 1 device.

### Gaps
- I did not retrieve the exact statement of the refined single-transformation vanishing theorem of
  Nishioka–Tanaka–Tanuma (only the abstract), so I cannot say whether its refinement reaches "empty
  exceptional set" in any case.

## Q4. Products of matrices from a finite set: joint spectral radius and arithmetic of long products

### Takeaway
For the *norm* growth of long products the relevant theory (joint spectral radius) is well developed but the
natural finiteness statement is **false**: the Lagarias–Wang finiteness conjecture has explicit
counterexamples already for two 2×2 matrices, and the extremal products are Sturmian rather than periodic.
For the *arithmetic* of long products — whether a specified matrix (identity, zero, a given target) occurs —
the problems are undecidable in dimension ≥ 3 or 4, which is the sharpest possible "no method exists"
statement for the user's setting.

### Cited Findings
- **Finiteness conjecture (Lagarias–Wang 1995):** every finite set of real d×d matrices has the finiteness
  property, i.e. the joint spectral radius is attained by some periodic product. **Refuted** by Bousch and
  Mairesse (2002) by a measure-theoretic argument using Sturmian sequences; further counterexamples by
  Blondel–Theys–Vladimirov and by Kozyakin, all non-explicit —
  [Hare, Morris, Sidorov, Theys, arXiv:1006.2117](https://arxiv.org/abs/1006.2117v2).
- **First explicit counterexample:** Hare–Morris–Sidorov–Theys take A₀ = [[1,1],[0,1]], A₁ = [[1,0],[1,1]]
  and show that A₁ scaled by an explicit constant α* ≈ 0.7493 gives a counterexample; the construction is in
  terms of **balanced (Sturmian) words** — [arXiv:1006.2117](https://arxiv.org/abs/1006.2117v2). Related
  analysis of the 2×2 case via Sturmian measures: Jenkinson and Pollicott, *Joint spectral radius, Sturmian
  measures, and the finiteness conjecture* — [arXiv:1501.03419](https://arxiv.org/pdf/1501.03419).
- **Mortality problem** (is the zero matrix a product?): undecidable for ℤ^{3×3} (Paterson, 1970); the 2×2
  case is open in general, decidable for sets of two matrices and for sets containing at most one invertible
  matrix — [Wikipedia, Mortal matrix problem](https://en.wikipedia.org/wiki/Mortal_matrix_problem).
- **Identity problem** (is the identity in the generated semigroup?): undecidable for integer matrices from
  dimension four upward; decidable for the group of 3×3 unitriangular integer matrices, with n ≥ 4 open there
  — search-result summaries of [arXiv:2202.05225](https://arxiv.org/pdf/2202.05225) and
  [arXiv:1902.10188](https://arxiv.org/pdf/1902.10188.pdf) (abstract-level only; I did not read full texts).
- **Membership problem** for 2×2 integer matrices is decidable in significant cases —
  [arXiv:1604.02303](https://arxiv.org/pdf/1604.02303). Restricting to non-negative integer entries makes
  mortality/identity decidable (same search summaries).
- **Undecidability thresholds** reported in that literature: undecidable already for 6 matrices when n = 3,
  4 matrices when n = 5, 3 matrices when n = 9, 2 matrices when n = 15 (search-result summary; not verified
  against a primary source).

### Inferences
- The Collatz cycle condition is literally a statement about a product of two fixed 2×2 integer matrices
  (α and β as Möbius/affine maps, M_α = [[3,1],[0,2]], M_β = [[1,0],[0,2]] up to normalisation): "does some
  product fix a positive integer". The decidability results above say the 2×2 case is the borderline where
  such questions are sometimes decidable, and the 3×3 case is already undecidable — so **no general theory
  can settle membership-type questions for long products**, and any Collatz-relevant result must exploit the
  specific arithmetic of 2 and 3, not generic matrix-semigroup theory.
- The failure of the finiteness conjecture with Sturmian extremal words is a cautionary analogue of the
  user's recorded "scaling obstruction": the worst/extremal words for a fixed pair of 2×2 integer matrices are
  typically **aperiodic of a specific Sturmian type**, so criteria that implicitly assume the extremal word is
  periodic (or that test only periodic/short words) will fail.
- I found **no** results on "the arithmetic of long products" in the sense the user wants (which specific
  integer entries, congruences, or divisibilities can occur in a long product of a fixed finite matrix set),
  other than the decidability/undecidability dichotomy above. The joint spectral radius literature controls
  growth rates and not residues.

### Gaps
- No source found that bounds or characterises the *entries modulo m*, or divisibility relations among
  entries, of long products from a fixed finite integer matrix set. The only systematic tool in that direction
  is the finite monoid of reductions mod m (which the user's notes already record as blind to the relevant
  invariant).

## Q5. Automatic sequences, Adamczewski–Bugeaud, and the exact trick that absorbs unbounded word length

### Takeaway
This is the key mechanism and it is worth stating exactly: the unbounded word length never increases the
dimension, because an arbitrarily long repetition U V^w is converted into **one algebraic approximant of a
fixed three-term shape** P_n(β)/(β^{r_n}(β^{s_n} − 1)). The Subspace Theorem is applied in a fixed dimension
m = 3; the growing length enters only through the *exponents* inside the three coordinates, hence only through
the height of a point in ℙ². The price is that the conclusion holds only along an infinite subsequence
(pigeonhole over the finitely many exceptional subspaces) and is ineffective.

### Cited Findings
- **Result.** Adamczewski and Bugeaud, *On the complexity of algebraic numbers I. Expansions in integer
  bases*, Ann. of Math. 165 (2007) 547–565: the complexity function of the b-adic expansion of every
  irrational algebraic number satisfies lim inf p(n)/n = +∞; in particular irrational automatic numbers are
  transcendental — [arXiv:math/0511674](https://arxiv.org/abs/math/0511674).
- **Theorem 5 (their combinatorial transcendence criterion).** "Let β > 1 be a Pisot or a Salem number. Let
  a = (a_k)_{k≥1} be a bounded sequence of rational integers. If there exists a real number w > 1 such that a
  satisfies Condition (∗)_w, then the real number α := Σ_{k≥1} a_k/β^k either belongs to ℚ(β), or is
  transcendental." Its proof "rests on the Schmidt Subspace Theorem, and more precisely on a p-adic
  generalization due to Schlickewei and Evertse" — [arXiv:math/0511674, §2](https://arxiv.org/abs/math/0511674).
  Condition (∗)_w asserts prefixes of the form U_n V_n^{w} with |V_n| = s_n → ∞ (repetitions of exponent > 1).
- **The construction (verbatim structure).** For each n define the eventually periodic sequence b^{(n)} with
  preperiod U_n and period V_n, and α_n = Σ_k b^{(n)}_k/β^k. Lemma 1: α_n = P_n(β)/(β^{r_n}(β^{s_n} − 1))
  where P_n(X) = Σ_{k≤r_n} a_k X^{r_n−k}(X^{s_n}−1) + Σ_{k≤s_n} a_{r_n+k} X^{s_n−k} has degree ≤ r_n+s_n−1
  and **coefficients bounded by 2·max_k |a_k| independently of n** —
  [arXiv:math/0511674, Lemma 1](https://arxiv.org/abs/math/0511674).
- **Fixed-dimension Subspace application.** Assuming α algebraic, set K = ℚ(β), d = [K:ℚ], and
  x_n = (β^{r_n+s_n}, −β^{r_n}, −P_n(β)) ∈ K³. At the place v given by β ↦ β take linear forms L₁ = x,
  L₂ = y, L₃ = αx + αy + z, so that |L₃(x_n)|_v = |α β^{r_n}(β^{s_n}−1) − P_n(β)|^{1/d} ≪ β^{−(w−1)s_n/d};
  at all other places in S (other infinite places, finite places dividing β) take L₁=x, L₂=y, L₃=z. The
  product formula collapses the double product to Π = Π_{v∈S} |L₃(x_n)|_v/|x_n|³_v, integrality of P_n and
  |conjugates of β| ≤ 1 give |L₃(x_n)|_v ≤ 1 at finite places and ≪ (r_n+s_n)^{d_v/d} at the other infinite
  places, and H(x_n) ≪ (r_n+s_n)^d β^{(r_n+s_n)/d}. Condition (∗)_w then yields
  Π ≪ (r_n+s_n)^{dw} H(x_n)^{−(w−1)s_n/(r_n+s_n)} H(x_n)^{−3} ≪ H(x_n)^{−3−ε} for some ε > 0 —
  [arXiv:math/0511674, §2](https://arxiv.org/abs/math/0511674).
- **Pigeonhole and conclusion.** "It then follows from Theorem E that the points
  (β^{r_n+s_n}, −β^{r_n}, −P_n(β)) lie in a finite number of proper subspaces of K³. Thus, there exist a
  non-zero triple (x₀,y₀,z₀) in K³ and infinitely many integers n such that
  x₀ − y₀β^{r_n}/β^{r_n+s_n} − z₀P_n(β)/β^{r_n+s_n} = 0. Taking the limit along this subsequence of integers
  and noting that (s_n) tends to infinity, we get that x₀ = z₀α. Thus, α belongs to K = ℚ(β)" —
  [arXiv:math/0511674, §2](https://arxiv.org/abs/math/0511674).
- The Subspace Theorem used (Evertse's formulation, their Theorem E): for a number field K, m ≥ 2, finite S
  containing the infinite places, and for each v ∈ S linear forms L_{1,v},…,L_{m,v} of rank m, the solutions
  x ∈ K^m of Π_{v∈S} Π_{i} |L_{i,v}(x)|_v/|x|_v ≤ H(x)^{−m−ε} "lies in finitely many proper subspaces of
  K^m"; quantitative versions bound the number of exceptional subspaces (Evertse, Compositio) —
  [arXiv:math/0511674, Theorem E](https://arxiv.org/abs/math/0511674).
- Quantitative refinements of this circle: Bugeaud and Evertse apply a quantitative Subspace Theorem to get
  lower bounds for block complexity and for the number of digit changes of algebraic numbers
  ([Bugeaud–Evertse PDF](https://math.leidenuniv.nl/~evertsejh/BuEv2.pdf)); Adamczewski–Cassaigne–Le Gonidec
  note that Cobham's claim was confirmed "using a totally different approach based on a p-adic version of the
  subspace Theorem" (search-result summary).

### Inferences
- **The trick, stated for the user's setting.** Unbounded length is absorbed because (i) the word is assumed
  to contain a long *repetition*, so the infinite word is approximated by a *periodic* one; (ii) a periodic
  tail sums geometrically, giving a closed form with exactly **three** β-monomials (numerator polynomial,
  β^{r}, β^{s}−1); (iii) length then appears only in exponents, i.e. in the height H(x_n), and the Subspace
  Theorem's hypothesis is scale-invariant in H. The dimension is the number of *monomials in the closed form*,
  not the length of the word.
- Direct consequence for Collatz: c(w) for an arbitrary word has R ≈ 0.63·S monomials in ⟨2,3⟩, so the
  corresponding point has growing dimension and the Subspace Theorem does not apply. It applies exactly when
  the word compresses to boundedly many monomials — i.e. when the word is a bounded concatenation of runs
  (m blocks), which is the Simons–de Weger regime, or when the word is eventually periodic. **Any
  Subspace-based attack on Collatz cycles must therefore first bound the number of runs**, which is the known
  sticking point.
- The output type is also wrong for a 0 < |F| < 1 device: the conclusion is "infinitely many n lie in one
  subspace", a pigeonhole, which gives no inequality valid for *every* word and no effective bound on S.

### Gaps
- No source found that applies a Subspace-type theorem with the number of linear forms m growing with the
  word length; the theorem's exceptional-subspace count already grows badly in m, and the hypothesis
  H(x)^{−m−ε} becomes vacuous — but I found no paper that states this limitation explicitly as an obstruction.

## Q6. Baker's theorem: linear forms with arbitrarily large integer coefficients over a fixed set of logarithms

### Takeaway
Baker's theorem is exactly "fixed dimension (number of logarithms), arbitrary length (integer coefficients)",
and it is effective — but it delivers only a **lower bound** |Λ| > H^{−C}; it never produces a non-zero
integer of absolute value < 1, and it is useless unless one already knows Λ ≠ 0.

### Cited Findings
- **Archimedean Baker (survey Theorem 7).** For a linear form Λ in logarithms of fixed algebraic numbers with
  integer coefficients: "If Λ ≠ 0, then there is an effectively computable constant C > 0, depending only on
  n, on the [degrees and heights]" giving the lower bound; and **p-adic Baker (Theorem 8)** bounds
  v_p(α₁^{b₁}···α_n^{b_n} − 1) with "C > 0 an effectively computable constant depending only on n, d, and p".
  "The Archimedean and p-adic versions of Baker's Theorem are the basic tools underlying" the separation-bound
  certificates — [survey §2.2](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **How it is used, and its exact limitation.** Separation-bound certificates "establish |u_n| > 0 for all n
  beyond an effectively computable threshold N, by exhibiting a quantitative lower bound on |u_n| that holds
  for all such n. Such bounds often follow from Baker's Theorem ... or its p-adic analogue." But when several
  terms can cancel, "we know that only finitely many terms can be negative, but we have no effective bound on
  how far" — [survey §4.1, §7](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Baker in the Collatz cycle literature.** Simons and de Weger, *Theoretical and computational bounds for
  m-cycles of the 3n+1 problem*, Acta Arith. 117 (2005) — [journal record](https://geodesic.mathdoc.fr/articles/10.4064/aa117-1-3);
  the method lower-bounds cycle length via approximation of ratios of cycle elements and gets an upper bound
  "from a Laurent–Mignotte–Nesterenko result on linear forms in logarithms", then checks convergents of
  log₂3 numerically (described for the 2-cycle case in Simons, *On the nonexistence of 2-cycles for the 3x+1
  problem*, Math. Comp. 74 (2005) — [AMS record](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)).
- **Current reach of that method:** no non-trivial m-cycles for m ≤ 68 (Simons–de Weger 2005), improved to
  m ≥ 76 and then m ≥ 83 with better bounds on verified starting values, and no m-cycles for m ≤ 91 in
  Hercher's 2023 Journal of Integer Sequences paper —
  [Hercher PDF](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf); historical context in
  Lagarias's annotated bibliography — [arXiv:math/0608208](https://arxiv.org/pdf/math/0608208).

### Inferences
- Structurally, Baker's method handles precisely the user's parameter regime: the number of logarithms
  (log 2, log 3) is fixed at 2, and the integer coefficients (S, R) are unbounded. What is *also* fixed in
  Simons–de Weger is the number of runs m — the method needs a Diophantine inequality in boundedly many
  S-unit terms, so pushing m → ∞ degrades the bound; this is exactly why the published results are of the
  form "no m-cycles for m ≤ 91" rather than "no m-cycles".
- Baker gives |2^S − 3^R| > 2^{S}·S^{−C} type separation, i.e. the "D is not too small" side. The user's
  desired device needs the opposite: an integer forced to be both non-zero and < 1 in absolute value. Baker
  cannot provide the non-vanishing itself; it only quantifies non-vanishing already known. Any Collatz proof
  of this shape must get non-vanishing from somewhere else (congruences, an algebraic factorisation, or a
  Subspace/Vojta-type input).

### Gaps
- None material; this question is well settled in the literature.

## Q7. S-unit equations: fixed number of terms vs. growing number of terms; unlikely intersections

### Takeaway
The whole effective/ineffective and bounded/unbounded structure of this area turns on the number of terms n:
for n = 2 terms (the classical unit equation) everything is **effective** via Baker; for n ≥ 3 one has
**ineffective** finiteness with an explicit count from the Subspace Theorem, and that count grows like
exp((6n)^{3n}(r+1)); and for n growing with a parameter there is **nothing**. The Collatz divisibility
D | c(w) sits in the "n growing" regime, which is why the method stalls.

### Cited Findings
- **Counting theorem (Evertse–Schlickewei–Schmidt).** For Γ a multiplicative group of finite rank r, the
  number of non-degenerate solutions of a₁x₁ + … + a_nx_n = 1 with x_i ∈ Γ is at most **exp((6n)^{3n}(r+1))**;
  "non-degenerate" means no non-empty subsum vanishes. *Linear equations in variables which lie in a
  multiplicative group*, Ann. of Math. (2) 155 (2002) 807–836 —
  [ar5iv HTML](https://ar5iv.labs.arxiv.org/html/math/0409604); the same bound is quoted as "at most
  e^{(6n)^{3n}(r+1)} non-degenerate solutions" in [arXiv:math/0312235](https://arxiv.org/pdf/math/0312235).
  (Caveat noted in search results: a related 2002 Evertse paper in a different setting has exponent 5n rather
  than 3n; the Annals statement should be checked directly before quoting an exponent.)
- Earlier explicit bounds: Schlickewei (1990) first gave an explicit bound for S-unit groups; Evertse's
  bound (235n²)^{n³s} with s = |S|, and Schlickewei–Schmidt's degree-dependent (2d)^{41n³}-type bounds, are
  quoted in Evertse's survey material — [Evertse, decomposable forms survey](https://math.leidenuniv.nl/~evertsejh/95-decforms.pdf)
  (search-result summary; I did not fetch the full PDF).
- **Effectivity is restricted to two-term equations.** Baker (1968) and Coates (1968/69) "implicitly proved
  effective finiteness results for certain special (S-)unit equations"; Győry (1974, 1979) showed that over
  the ring of S-integers of a number field the solutions "can be determined effectively in principle";
  Evertse–Győry (Math. Proc. Camb. Phil. Soc., 2013) extend effective results to arbitrary finitely generated
  domains, with tools "effective finiteness results for (*) over number fields and function fields, an
  effective specialization argument developed by Győry in the 1980's", using Mason's abc-theorem over
  function fields — [ar5iv HTML of arXiv:1107.5756](https://ar5iv.arxiv.org/html/1107.5756). All of this is
  for the two-unknown equation x + y = 1 (equivalently ax + by = c).
- **Closest published analogue of "D | c" at unbounded index.** Corvaja and Zannier, *Finiteness of integral
  values for the ratio of two linear recurrences*, Invent. Math. 149 (2002) 431–451: if the set N of indices
  n with G(n) ≠ 0 and F(n)/G(n) in a fixed finitely generated ring is infinite, then there is a non-zero
  polynomial P with both n ↦ P(n)F(n)/G(n) and n ↦ G(n)/P(n) linear recurrences; "The proof of Theorem 1.1
  makes use of Schmidt's Subspace Theorem". Corollary: if F/G is not an LRS then N has zero density. This
  extends the Hadamard quotient theorem (Pourchet/van der Poorten/Rumely), which covers the case where N
  contains all large n — [Springer record](https://link.springer.com/article/10.1007/s002220200221).
  Quantitative refinement by C. Sanna (J. Number Theory, 2017): #(N ∩ [1,x]) ≪ x(log log x/log x)^h with h
  computable from F and G, "optimal except for the log log x term" under the Hardy–Littlewood k-tuple
  conjecture — [arXiv:1703.10047](https://arxiv.org/pdf/1703.10047). A 2026 preprint, *The quotient problem
  for linear recurrence sequences* ([arXiv:2605.05784](https://arxiv.org/pdf/2605.05784)), extends this to
  quasi-integral values with polynomially growing denominators, again via the Subspace Theorem.
- **Effective Subspace Theorem (new).** The December-2026 Lean corpus includes "L. Alpöge, Anonymous, and
  Claude. *Effective Subspace Theorem*. Lean proof, Project 11, 2026", and the Skolem complexity bounds are
  derived from "an intermediate step in the proof of the effective Subspace Theorem" —
  [survey, refs [10],[15] and §10.2](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).

### Inferences
- Translating the Collatz condition: D | c(w) means c(w) = k·(2^S − 3^R) for some integer k, i.e.
  Σ_{j=1}^{R} 3^{R−j}2^{s_j} − k·2^S + k·3^R = 0. This is a vanishing sum with **R + 2 terms** over the
  rank-2 group ⟨2,3⟩ *and* with k a free rational integer (not an S-unit), so it is not even an S-unit
  equation unless k factors over {2,3}. Both defects are fatal for ESS: the term count grows with S, and
  exp((6n)^{3n}·3) is vacuous already for modest n.
- Grouping the word into m runs turns c into a sum of a *fixed* number (2m, per the user's own notes) of
  ⟨2,3⟩-monomials with unbounded exponents, which is exactly the ESS/Baker regime — hence the published
  Collatz m-cycle results are precisely coextensive with the fixed-term theory. The pattern across Q5–Q7 is
  uniform: **every available theorem is a theorem about boundedly many monomials with unbounded exponents.**
- Corvaja–Zannier is the structurally closest result to what the user wants (an integrality/divisibility
  condition between two exponential sums, holding for unboundedly many indices, with a fixed number of
  terms), and its conclusion is instructive: the only way the divisibility can hold infinitely often is if it
  holds *identically* up to a polynomial factor. The Collatz analogue of that conclusion would be: "D(w) | c(w)
  for infinitely many w in a fixed finitely-generated family only if c/D is itself of recurrence type along
  that family" — a plausible and apparently unexplored line for periodic/automatic word families.
- With the effective Subspace Theorem now in the Lean corpus, the ineffectivity barrier in the fixed-term
  regime may have moved; but nothing in that corpus addresses growing term count.

### Gaps
- I found **no** result of any kind (effective or not) for vanishing sums of S-units where the number of terms
  grows with a parameter. The ESS bound's dependence exp((6n)^{3n}) makes this a hard barrier rather than a
  gap in the search.
- I found no Zilber–Pink / unlikely-intersection result applicable to arbitrarily long words. Unlikely
  intersections fix an ambient variety and vary the point; the "long word" direction corresponds to varying
  the ambient dimension, which is outside the Zilber–Pink framework. I state this as an inference from the
  shape of the statements, not as a sourced claim — no source was found that addresses it directly.

## Q8. Is there any published construction of an integer F from a word of unbounded length with 0 < |F| < 1?

### Takeaway
I found no published result that builds such an F from an **arbitrary** word of unbounded length. The
"0 < |F| < 1" device does appear in published work in a weaker but genuine form: as a **divisibility-versus-
bit-length squeeze** at unbounded index with a fixed number of exponential terms, most explicitly in the 2026
Skolem complexity bounds. The general mechanism (Liouville/Thue–Siegel–Roth: a non-zero algebraic integer of
small absolute value) always needs an independent non-vanishing input, and providing that at unbounded length
is exactly the open part.

### Cited Findings
- **The one explicit squeeze found, at unbounded index.** "suppose that A(n)2ⁿ + B(n)3ⁿ = 0, where A and B
  are integer polynomials of fixed degree and neither value is zero. Then 3ⁿ divides A(n). If the coefficients
  take O(s) bits, A(n) takes only O(s + log(n+1)) bits, whereas a non-zero multiple of 3ⁿ needs at least n
  bits. Since log(n+1) grows more slowly than n, this gives n = O(s)." The general case ("several
  contributions cancel but no two of them do") is handled by bounding the height of the ratio of any two
  contributions by O(s + log(n+1)) at fixed order, using "a form of the abc inequality for several summands,
  derived from an intermediate step in the proof of the effective Subspace Theorem", then
  n·h(λ/μ) = h((λ/μ)^n) = O(s + log(n+1)) with h(λ/μ) bounded below in terms of d alone, giving n = O(s)
  again — [survey §10.2, reporting Bacik–Karimov–Majumdar–Ouaknine–Worrell, Theorem 1](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Non-Archimedean certificates alone are insufficient.** The survey explicitly warns that "A modular or
  p-adic certificate of zero-freeness therefore tells us nothing by itself" about sign/positivity, and that
  the low-order decidability proofs must "combine Archimedean separation (via Baker) with p-adic separation
  (via p-adic Baker)" — [survey §4](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- **Finiteness-of-number-of-zeros does not give a search range** (restated here because it is the recurring
  failure mode of the "0 < |F| < 1" ambition): Theorem 17 bounds the count N(d) effectively while leaving the
  magnitude unbounded — [survey §3.3](https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf).
- In the word/Mahler setting, the best available non-vanishing statements are "the exceptional set of depths
  is not piecewise syndetic" (Adamczewski–Faverjon Theorem 5.4), i.e. non-empty exceptional sets are
  tolerated — [ar5iv HTML of arXiv:2012.08283](https://ar5iv.labs.arxiv.org/html/2012.08283).

### Inferences
- The only published 0/1-squeeze mechanisms that survive at unbounded length share one feature: the integer
  F is built from a **bounded number of exponential terms**, and smallness comes from a *height* or *bit-length*
  comparison (archimedean size vs. forced divisibility), not from analytic cancellation. Translating to the
  user's setting: the feasible shape is "D | c(w) forces |c(w)| ≥ |D| = |2^S − 3^R|, while the monomial
  structure of c(w) forces |c(w)| ≤ (explicit)" — the classical Collatz size argument — and the only way to
  strengthen it is to *lower* the achievable |c(w)| using the word's structure, or to *raise* the forced
  divisibility using an algebraic factor of D. The user's own notes already record that the naive and
  polynomial-A forms of that strengthening are false.
- A second feasible shape, suggested by §10.2, is a **bit-length squeeze**: if one can show that D | c(w)
  forces c(w) to be divisible by something of ≥ S bits beyond the trivial 2-adic part while c(w) admits a
  representation of o(S) bits, that is a genuine contradiction at arbitrary S. The hard half is a compressed
  representation of c(w) — which exists only for words with few runs or automatic structure. This is the same
  bottleneck identified in Q5 and Q7.
- Honest conclusion for the report: **no method in the surveyed families absorbs unbounded word length at
  fixed alphabet while the arithmetic data (number of monomials) also grows.** Every mechanism found
  (p-adic interpolation, Strassmann, Mahler self-similarity, Subspace pigeonhole, Baker, ESS) absorbs
  unbounded *exponents* with a *fixed number of terms*. The Collatz cycle problem for unbounded run-count is
  outside all of them, and the matrix-semigroup undecidability results (Q4) indicate that no fully general
  method can exist.

### Gaps
- I did not find, and believe does not exist, a published example of an auxiliary integer built from an
  arbitrary word over a finite alphabet with a proof that 0 < |F| < 1. I searched the Skolem/Positivity,
  Mahler, Subspace, S-unit and matrix-semigroup literatures; if such a construction exists it is probably in
  the symbolic-dynamics or automatic-sequence transcendence literature under terminology I did not hit.
- I was unable to extract the Evertse–Győry book (Cambridge 2015) or Everest–van der Poorten–Shparlinski–Ward
  *Recurrence Sequences* (AMS Surveys 104) directly; the 2026 Ouaknine-group survey covers the same
  Skolem–Mahler–Lech material in more current form and was used instead.
- Two PDF downloads (Evertse's own survey PDFs) timed out, so the exact ESS exponent (3n vs 5n) is quoted
  from secondary sources and should be checked against the Annals paper before being asserted in the report.
