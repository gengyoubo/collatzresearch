# The auxiliary function method in transcendence theory: construction, non-vanishing, smallness, and the bounded-parameter requirement

*Scope note for the report writer.* The evaluative thread running through all sections is the question posed in the assignment: **which auxiliary-function constructions tolerate an unbounded length/degree parameter while the number of "base" algebraic quantities stays fixed?** In the Collatz-cycle setting the base set is `{2, 3}` (so "dimension" = 2, fixed), but the word length `S` is unbounded, and `S` appears simultaneously in (a) the number of S-unit terms of `c(w) = Σ_{i: w_i=1} 3^{o(i)} 2^i`, (b) the height `≈ S log 2`, and (c) the modulus `D = 2^S − 3^R` itself. Every bound below is annotated for how it behaves under that scaling. Note also the structural constraint `0 < R/S < log 2 / log 3 = 0.6309…` forced by `D > 0`.

---

## Q1. How is the auxiliary function constructed (Siegel's lemma / Thue–Siegel pigeonhole / Bombieri–Vaaler), and what determines coefficient size and the unknowns-vs-equations count?

### Takeaway

The construction is always the same: posit `F = Σ_{λ=1}^{N} p_λ φ_λ` with *unknown* rational-integer coefficients `p_λ`, impose `M` linear vanishing (or smallness) conditions with `N > M`, and invoke a pigeonhole bound. The *only* free quantity the method gets out of this step is the exponent `M/(N−M)` in the coefficient bound — the entire proof is then an arithmetic competition in which that exponent must beat the analytic decay rate. Crucially, the coefficient bound `A` of the linear system is itself exponential in (degrees) × (heights) of the base data, so `N`, `M` and `A` are not independent dials.

### Cited Findings

- **Thue–Siegel lemma, as stated in Waldschmidt's survey §3.1.** Take `m` linear forms in `n` variables with integer coefficients, `n > m`; let `A` be a positive integer bounding the absolute values of all `mn` coefficients. Then `y_1 = … = y_m = 0` has a solution in integers `x_1, …, x_n`, not all zero, with
  `max_i |x_i| ≤ 1 + (nA)^{m/(n−m)}`.
  The survey explicitly separates the two ingredients: existence of a nontrivial solution is pure linear algebra (`n > m`); the *explicit size bound* is the extra content supplied by Dirichlet's box principle, and "it is essential to the Thue, Siegel, Gel'fond and Schneider arguments." — [Waldschmidt, "Auxiliary functions in transcendence proofs", arXiv:0908.4024, §3.1](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Siegel's original 1929 form** is quoted in the same shape, roughly `1 + (na)^{k/(n−k)}` for `k` equations in `n` unknowns with coefficients bounded by `a`. — [Wikipedia, "Siegel's lemma"](https://en.wikipedia.org/wiki/Siegel%27s_lemma)
- **Bombieri–Vaaler (Invent. Math. 73 (1983) 11–32), Theorem 1**, replaces pigeonhole by geometry of numbers (Minkowski's second theorem): for an `s × r` integer matrix `A` of rank `s` with `r > s`, there is a nontrivial integer solution of `Ax = 0` with
  `max_i |x_i| ≤ ( D^{−1} · √|det(A Aᵀ)| )^{1/(r−s)}`,
  where `D` is the gcd of the `s × s` minors of `A`. This is a *clean closed form* and is the source of the best known general constant `c_n ≤ √n`. — [Bounded rational points on curves, arXiv:1308.0574, Thm 2.1 citing Bombieri–Vaaler Thm 1](https://arxiv.org/pdf/1308.0574)
- **The `D` in Bombieri–Vaaler is expensive**: computing it requires determinants of all `C(n,k)` square minors, i.e. exponential time; Zhang and Cheng give a polynomial-time version of the bound. — [Zhang–Cheng, "An Efficient Version of the Bombieri–Vaaler Lemma", arXiv:1707.05941](https://arxiv.org/pdf/1707.05941)
- **Bombieri–Vaaler also gave the first subspace/number-field version**; Evertse derives a basis-independent variant from it, and Forst–Fukshansky discuss an "absolute" version. — [Forst–Fukshansky, arXiv:2308.05827](https://www.arxiv.org/pdf/2308.05827)
- **Waldschmidt's "universal auxiliary function" (Proposition 3.12, with M. Mignotte, 1974)** is the variant that asks for *small Taylor coefficients at the origin* instead of many zeros. With `W = N + U + V` and `n` the (fixed) number of complex variables, assume
  - `W ≥ 12n²`,
  - `e ≤ R/r ≤ e^{W/6}`,
  - `Σ_λ |φ_λ|_R ≤ e^U`,
  - `(2W)^{n+1} ≤ L · N · (log(R/r))^n`.

  Then there exist rational integers `p_1, …, p_L` with `0 < max_λ |p_λ| ≤ e^N` such that `F = Σ_λ p_λ φ_λ` satisfies `|F|_r ≤ e^{−V}`. The survey says this was "useful for extending Schneider's method to several variables" and is one of the tools in D. Roy's work on Schanuel's conjecture. — [arXiv:0908.4024, §3.2.1](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Mahler's method (§3.3) does not need the size bound at all** — it uses only the linear-algebra existence of a nontrivial solution. — [arXiv:0908.4024, §3.3](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Duality (§3.2.2).** The construction has a dual form using analytic functionals / the Fourier–Borel transform; for exponential polynomials,
  `D^σ( z^τ e^{t·z} )(s) = D^τ( z^σ e^{s·z} )(t)`,
  and the survey says this duality "accounts for the relation between Gel'fond's and Schneider's methods, and between Baker's method and Schneider's method in several variables." Both sides of the Gel'fond–Schneider duality produce the *same* numbers `(s_1 + s_2 β)^{t_0} α^{t_1 s_1} (α^β)^{t_1 s_2}`. — [arXiv:0908.4024, §3.2.2](https://ar5iv.labs.arxiv.org/html/0908.4024)

### Inferences

- **The exponent `M/(N−M)` is the only slack, and it is bought at the cost of `A`.** To make `max|p_λ|` small one wants `N ≫ M`. But in every concrete construction the `φ_λ` are monomials in a *fixed* finite set of base quantities (e.g. `z^{t_0} α^{t_1 z}`, or `e^{x_1 z}, …, e^{x_d z}`): the number of such monomials of multidegree `≤ L` in `n` fixed base quantities is `~ L^n/n!`, a *polynomial* in `L`, while the coefficient bound `A` of the linear system is `exp(c · L · h)` — *exponential* in `L`. So increasing `N` increases `A` exponentially while increasing `N − M` only polynomially. There is no regime where `N → ∞` improves the bound; this is the quantitative core of the "fixed dimension" rigidity.
- **The requirement is a ratio, not a size.** Nothing in Siegel's lemma forbids `N` or `M` from being large in absolute terms; the construction step alone is therefore *not* where an unbounded `S` breaks the method. It breaks downstream, when the height of `F` (which grows with `log N + log max|p_λ|`) has to be reconciled with the analytic smallness (Q3).
- **For the Collatz word problem**, the natural `φ_λ` are the `R` monomials `3^{o(i)} 2^i` appearing in `c(w)` — but these are *given*, not chosen, and their number `R` grows linearly in `S`. One would need a family of `N(S)` auxiliary quantities with `N(S) > M(S)` *and* with `A(S)` subexponential in `S`; since `A` is at least of size `2^S`, `M/(N−M)` would need to be `o(1/S)`, i.e. `N − M ≫ S·M`. No classical construction supplies that.

### Gaps

- I could not retrieve the primary Bombieri–Vaaler paper text; the Theorem 1 statement above is quoted at second hand from arXiv:1308.0574. The exact hypotheses (rank condition, whether `A` is required to have rank `s`) should be checked against Invent. Math. 73 (1983) 11–32 before being used in a formal write-up.
- The Leiden server (`math.leidenuniv.nl` / `pub.math.leidenuniv.nl`, Evertse's lecture notes `02-siegel.pdf` and `08-subspace.pdf`) timed out repeatedly during this research; those notes are the best single source for Siegel's lemma over number fields with explicit degree-`d` dependence, and were not read.

---

## Q2. How is NON-VANISHING of F established, and which technique is the actual bottleneck?

### Takeaway

Non-vanishing is the hard half, and in the modern formulation it is a **zero estimate / multiplicity estimate on a commutative algebraic group**: a lower bound on the degree of a polynomial that can vanish to prescribed order on a given finitely generated subgroup. Its strength is governed by `dim G`, the degrees of the obstruction subgroups, and the *rank* of the point group — and it is precisely this step, not the Siegel-lemma step, that is the structural bottleneck, because the conclusion degrades combinatorially with the number of independent base quantities and with the number of conditions imposed.

### Cited Findings

- **Definition and attribution.** "A zero estimate gives a lower bound on the degree of a polynomial (or a multiplicity count) vanishing at given points." The theory is credited to D. W. Masser, P. Philippon, G. Wüstholz and Yu. V. Nesterenko. — [arXiv:0908.4024](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Primary references.** Masser–Wüstholz, "Zero estimates on group varieties I", *Invent. Math.* **64** (1981) 489–516; "II", *Invent. Math.* **80** (1985) 233–267. Wüstholz, "Multiplicity estimates on group varieties", *Ann. of Math.* **129** (1989) 471–500. Philippon, "Lemmes de zéros dans les groupes algébriques commutatifs", *Bull. Soc. Math. France* **114** (1986) 355–383, with "Errata et addenda", *ibid.* **115** (1987). — [Numdam, Philippon 1986](https://www.numdam.org/item/BSMF_1986__114__355_0); bibliographic data corroborated in [Roy, Ottawa 2008 lecture notes](https://mysite.science.uottawa.ca/droy/summer-school-2008/droy_lecture1-2.pdf)
- **The Masser–Wüstholz estimate is valid for a quasi-projective commutative algebraic group variety over a field of characteristic zero** (i.e. the *group* structure is essential; there is no version for an arbitrary finitely generated semigroup of integers). — corroborated via search of the Masser–Wüstholz literature, [Roy lecture notes](https://mysite.science.uottawa.ca/droy/summer-school-2008/droy_lecture1-2.pdf)
- **Multiplicity estimate vs. zero estimate.** Fischler–Nakamaye define
  `μ(Γ, G) = min_{H ⊊ G connected algebraic subgroup} (rank Γ − rank(Γ ∩ H)) / (dim G − dim H)`,
  and state that "a crucial step in most transcendence proofs is the multiplicity estimate, called a zero estimate when `T = 1`." — [Fischler–Nakamaye, arXiv:1501.03247](https://arxiv.org/pdf/1501.03247)
- **Philippon's key refinement** over Masser's work is "a crucial idea … which makes possible to take into account the degree of the so-called obstruction subgroup." — [Roy, Ottawa 2008](https://mysite.science.uottawa.ca/droy/summer-school-2008/droy_lecture1-2.pdf)
- **Laurent's interpolation determinants (1991)** replace the Dirichlet box principle entirely: "In 1991, M. Laurent discovered that one may get rid of the Dirichlet's box principle." The zero estimate "can be converted into the non-vanishing of some determinant"; Laurent then works with that determinant directly, getting a **lower bound from a Liouville-type estimate** and **sharp upper bounds from Schwarz-type analytic estimates**. Decisively, "the analytic estimates need only one variable" — even for a many-variable function, restricting to a complex line suffices — which is why the method is especially valuable in several variables, where Schwarz lemmas are lacking. — [arXiv:0908.4024, §4.2](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Bost's slope inequalities (1994)** go further and dispense with the *choice of bases* that interpolation determinants require: "bases are no longer required: the method is more intrinsic." The argument rests on Arakelov theory; Waldschmidt notes E. Gaudron's follow-up giving Baker-type estimates by this route. — [arXiv:0908.4024, §5](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Schwarz lemma / small-value lemma hierarchy.** "A Schwarz lemma implies a zero estimate. A small-value lemma implies a Schwarz lemma, but needs stronger hypotheses, such as a condition on the distance between points." Proposition 3.8 of the survey is a several-variable Schwarz lemma with bounds involving the **generalized Dirichlet exponent `Ω(S)`**. When a sharp zero estimate is available, the argument can skip the multivariable Schwarz lemma; Masser's zero estimate for exponentials in several variables is given as the example. — [arXiv:0908.4024, §3](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Masser's book** (*Auxiliary Polynomials in Number Theory*, Cambridge Tracts 207) has chapters: 1 Prologue, 2 Irrationality I, 3 Irrationality II – Mahler's Method, 4 Diophantine equations – Runge's Method, 5 Irreducibility, 6 Elliptic curves – Stepanov's Method, 7 Exponential sums, 8 Irrationality measures I – Mahler, 9 Integer-valued entire functions I – Pólya, 10 Integer-valued entire functions II – Gramain, 11 Transcendence I – Mahler, 12 Irrationality measures II – Thue, 13 Transcendence II – Hermite–Lindemann, 14 Heights, 15 Equidistribution – Bilu, 16 Height lower bounds – Dobrowolski, 17 Height upper bounds, 18 Counting – Bombieri–Pila, 19 Transcendence III – Gelfond–Schneider–Lang, 20 Elliptic functions, 21 Modular functions, 22 Algebraic independence; plus an appendix on Néron's square root. Over 700 exercises. — [Cambridge chapter listing](https://www.cambridge.org/core/books/abs/auxiliary-polynomials-in-number-theory/references/15D290F2E4B9568996F095F022AAD8F3); [frontmatter PDF](https://assets.cambridge.org/97811070/61576/frontmatter/9781107061576_frontmatter.pdf); [MIT Press listing](https://mitpressbookstore.mit.edu/book/9781107061576)

### Inferences

- **The bottleneck is the zero/multiplicity estimate, not Siegel's lemma.** Siegel's lemma is a soft, universally available input (it only needs `N > M` plus a height bound). The zero estimate is where the *geometry* enters: it requires an ambient commutative algebraic group `G` of fixed dimension and a point group `Γ` of finite rank, and it concludes via the obstruction-subgroup lattice of `G`. Two consequences for an unbounded word length `S`:
  1. If one models the Collatz relation inside `G_m^2` (the only natural choice for the base set `{2,3}`), then `dim G = 2` and `rank Γ = 2` are both *fixed* — so `μ(Γ,G)` is a fixed finite number and cannot absorb `S` conditions. Imposing `~S` independent vanishing conditions simply exceeds what any polynomial of controlled degree on a 2-dimensional group can do, so the zero estimate returns a *degree lower bound growing with `S`*, which then blows up the height of `F` and destroys the Liouville step.
  2. Conversely, if one enlarges `G` so that each of the `R ≈ 0.46S`–`0.63S` monomials `3^{o(i)}2^i` is its own coordinate, then `dim G` and `rank Γ` grow linearly in `S`, and every known zero-estimate constant is at least exponential in `dim G` (see the explicit counts in Q4/Q5). Either horn is fatal. **This is the precise ingredient that fails.**
- **Interpolation determinants and Bost's slope method change the bookkeeping, not the dimensional constraint.** They remove the need for the box principle and for an explicit basis, but the determinant whose non-vanishing they establish still has size governed by the same zero estimate, and its Liouville lower bound still involves the degree of the field and the height of the entries. They are an improvement in *constants and in flexibility across variables*, not in tolerance of an unbounded number of base quantities.
- **The Thue–Siegel "two approximations" trick** (use a second, much better approximation `p_2/q_2` with `q_2 ≫ q_1` to force the auxiliary polynomial not to vanish at the first) is the historical origin of non-vanishing arguments, and is the source of the *ineffectivity* of Thue/Siegel/Roth: one never knows which `q_1` to start from. It is structurally inapplicable to the Collatz divisibility question, because there is no "second approximation" parameter — the object `D | c(w)` is a single exact relation, not an approximation of varying quality.

### Gaps

- I did not obtain the full text of Philippon 1986 or Masser–Wüstholz I/II, so no exact inequality from a zero estimate is quoted here. For a formal write-up, the statement to quote is Philippon's Théorème 1 (Bull. SMF 114, 1986) or Wüstholz's Theorem (Ann. of Math. 129, 1989, p. 471–500).
- A search summary asserted that "Chapter 5 of Masser's book is devoted to multiplicity estimates." This **conflicts** with the Cambridge chapter listing, where Chapter 5 is "Irreducibility", and with chronology (Waldschmidt's survey is 2009, Masser's book 2016). The claim is most likely a mis-attribution, possibly to Chapter 5 of Nesterenko–Philippon, *Introduction to Algebraic Independence Theory* (Springer LNM 1752). **Do not repeat the "Masser Chapter 5" claim without checking.**
- I found no source giving an exact statement of Roth's lemma with its constants (the index bound `index ≤ m ω^{1/2^{m−1}}`-type inequality, Roth 1955 / Bombieri–Gubler Ch. 6). The qualitative points below are reliable; the constants are not verified here.

---

## Q3. How is smallness |F| < 1 established, and what is traded against what?

### Takeaway

Smallness is archimedean analysis: either a Schwarz lemma (`F` has many zeros in a disc, so the maximum modulus on a smaller disc is tiny) or a direct Taylor-coefficient/maximum-modulus estimate. The contradiction is then `Liouville lower bound ≤ |F| ≤ analytic upper bound`, i.e. a single inequality of the shape
`−(d − 1)·h(F) − c ≤ log|F| ≤ −N·log(R/r) + log(N · max|p_λ| · max|φ_λ|_R)`.
Both sides are *linear in the same parameters* (degrees `L_i`, heights `h_i`, field degree `d`, number of zeros `N`). The trade is therefore not "degree vs. height vs. number of variables" in any free sense: it is a single scalar inequality whose margin is supplied by the `M/(N−M)` exponent of Q1 and by the zero estimate of Q2.

### Cited Findings

- **Schwarz lemma as the smallness engine.** Laurent's method is described as: "a Liouville-type estimate produces a lower bound," while "analytic estimates like Schwarz Lemma produce sharp upper bounds." — [arXiv:0908.4024, §4.2](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Several-variable Schwarz lemma** (Proposition 3.8 of the survey) involves the generalized Dirichlet exponent `Ω(S)`; the survey stresses that Schwarz lemmas are *hard or unavailable* in several variables, which is exactly why interpolation determinants (one-variable restriction) and the Bost slope method were developed. — [arXiv:0908.4024, §3, §4.2, §5](https://ar5iv.labs.arxiv.org/html/0908.4024)
- **Smallness can be imposed directly instead of derived.** Waldschmidt's Proposition 3.12 (quoted in Q1) *outputs* `|F|_r ≤ e^{−V}` from the box principle, with `max|p_λ| ≤ e^N`, subject to `W = N + U + V`, `W ≥ 12n²`, `e ≤ R/r ≤ e^{W/6}`, `Σ_λ |φ_λ|_R ≤ e^U`, and `(2W)^{n+1} ≤ L·N·(log(R/r))^n`. Here the budget `W` is split three ways — `N` (coefficient size), `U` (size of the data), `V` (smallness achieved) — making the trade-off completely explicit: **you buy smallness `V` only by spending from the same budget `W` that pays for coefficient size `N` and data size `U`.** — [arXiv:0908.4024, §3.2.1](https://ar5iv.labs.arxiv.org/html/0908.4024)

### Inferences

- **The three-way split `W = N + U + V` is the cleanest available formalization of "what is traded against what."** Read it as: `U ≈ Σ_i L_i h_i` (height of the data), `N ≈` log of the Siegel-lemma coefficient bound `≈ (M/(N−M))·log A`, and `V` must exceed the Liouville denominator `≈ (d−1)·h(F)`. For a fixed base set, `U` grows linearly in the degree parameters while the number `L` of available functions grows only polynomially — so the side condition `(2W)^{n+1} ≤ L·N·(log(R/r))^n` is the *hard* constraint, and `n` (the number of variables, i.e. the dimension) sits in the exponent.
- **For the Collatz setting the smallness side is actually the *easy* side and that is the trap.** `|c(w)/D|` is genuinely an integer-valued quantity, and `c(w) < 2^S · const` while `|D| ≈ 2^S`, so the ratio is `O(1)` — not `< 1`, but also not large. The method's correct shape here is **`0 < |F| < |D|` with `D | F`** rather than `0 < |F| < 1`; i.e. one needs an auxiliary integer divisible by `D` by construction and provably of absolute value `< |D|`. The classical machinery produces archimedean smallness, not divisibility by a *varying* modulus, so the two halves cannot be matched (see Q5 on Yu's `p`-adic theorem for the only candidate bridge, and why it is vacuous).
- **The condition `W ≥ 12n²` in Prop 3.12 is a direct statement that the construction needs the budget to dominate the square of the dimension.** If the dimension is allowed to grow with `S` (one coordinate per monomial of `c(w)`), the budget must grow at least quadratically in `S` *before any arithmetic happens*, and the arithmetic already costs `≈ S log 2`.

### Gaps

- I did not locate a quotable explicit form of the Liouville inequality ("size inequality": for a nonzero algebraic `γ` of degree `d` and house/height `H`, `|γ| ≥ c·H^{−(d−1)}`) in the sources fetched. Standard references are Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups* (Springer GL 326, 2000), §3.5 (Liouville's inequality), and Bombieri–Gubler, *Heights in Diophantine Geometry*, Ch. 1. Constants unverified here.

---

## Q4. Tracing the pattern through concrete theorems: what must stay bounded

### Takeaway

In every classical theorem the *number of base algebraic quantities* and the *degree of the ground field* must stay bounded; what is allowed to be unbounded is only the integer multiplicity/coefficient parameters, and then only inside a logarithm. Baker's theorem is the sharpest instance of exactly this dichotomy: `n` and `d` sit in a factorial/exponential constant, while `B` (the coefficient bound) enters only as `log B`.

### Cited Findings

**Schneider–Lang criterion (⇒ Hermite–Lindemann, Gelfond–Schneider).** Let `K` be a number field and `f_1, …, f_d` entire functions. Assume `f_1, f_2` are algebraically independent over `K` and of **finite order**; assume each `f_i′` is a polynomial in `f_1, …, f_d` with coefficients in `K`. Then the set `S` of `w ∈ ℂ` with all `f_i(w) ∈ K` is **finite**. The survey notes this criterion yields Hermite–Lindemann and Gelfond–Schneider **but not** the six exponentials theorem. — [arXiv:0908.4024, §3.1.3](https://ar5iv.labs.arxiv.org/html/0908.4024)
*Must stay bounded:* `d` = number of functions; the order `ρ`; `[K : ℚ]`. The conclusion is only *finiteness*, with a cardinality bound of the form `≤ ρ·[K:ℚ]/(something)` in the standard proof.

**Six exponentials theorem (§3.1.5).** Let `x_1, …, x_d` be ℚ-linearly independent and `y_1, …, y_ℓ` be ℚ-linearly independent. If `dℓ > d + ℓ` then at least one of the `e^{x_i y_j}` is transcendental. "The only relevant cases are `(d, ℓ) = (2,3)` or `(3,2)`." Schneider's proof uses an auxiliary function `F(z) = P(e^{x_1 z}, …, e^{x_d z})`. Philippon and others introduced redundant variables ("Landau's trick"); Lemma 3.11 of the survey gives an upper bound for an interpolation-type determinant. — [arXiv:0908.4024, §3.1.5](https://ar5iv.labs.arxiv.org/html/0908.4024)
*Must stay bounded:* `d` and `ℓ` literally must be 2 and 3 — the theorem is a statement about a **6-element grid**, and no version exists with `dℓ` growing. (The four-exponentials conjecture, `d = ℓ = 2`, is open — i.e. even shrinking the grid by one is beyond reach.)

**Baker's theorem (qualitative).** If `λ_1, …, λ_n` are logarithms of nonzero algebraic numbers, linearly independent over ℚ, then for any algebraic `β_0, …, β_n` not all zero, `|β_0 + β_1λ_1 + ⋯ + β_nλ_n| > H^{−C}`, where `H` is the maximum height of the `β_i` and `C` is **effectively computable**, depending on `n`, the `λ_i`, and `d = max deg β_i`. If `β_0 ≠ 0` the linear independence hypothesis may be dropped. — [Wikipedia, "Baker's theorem"](https://en.wikipedia.org/wiki/Baker%27s_theorem)

**Baker–Wüstholz (1993), explicit form, integer coefficients.**
`log|Λ| > −C · h(α_1) h(α_2) ⋯ h(α_n) · log( max{|β_1|, …, |β_n|} )`,
with
`C = 18 (n+1)! · n^{n+1} · (32 d)^{n+2} · log(2 n d)`,
`d` the degree of the field generated by the `α_i`. Dependence: `n` enters through `(n+1)!`, `n^{n+1}`, `(32d)^{n+2}`, `log(2nd)`; `d` through `(32d)^{n+2}` and `log(2nd)`; the heights enter as a **product**; the coefficient size enters **only logarithmically**. Original: A. Baker and G. Wüstholz, "Logarithmic forms and group varieties", *J. Reine Angew. Math.* **442** (1993), 19–62. — [Wikipedia, "Baker's theorem"](https://en.wikipedia.org/wiki/Baker%27s_theorem); paper metadata [geodesic.mathdoc.fr JRAM 442 (1993) 19–62](https://geodesic.mathdoc.fr/item/JRAM_1993__442_153550); [De Gruyter DOI 10.1515/crll.1993.442.19](https://www.degruyterbrill.com/document/doi/10.1515/crll.1993.442.19/html)

**Baker's 1977 explicit version** (for comparison): if `α_j` have heights `≤ A_j ≥ 4` and `β_j` heights `≤ B ≥ 4`, then `Λ = β_0 + β_1λ_1 + ⋯ + β_nλ_n` is either `0` or satisfies
`log|Λ| > −(16 n d)^{200 n} · Ω (log Ω − log log A_n)(log B + log Ω)`, with `Ω = log A_1 ⋯ log A_n`; when `β_0 = 0` and all `β_j` are integers the `log Ω` term can be dropped. — [Wikipedia, "Baker's theorem"](https://en.wikipedia.org/wiki/Baker%27s_theorem)

**The improvement in Baker–Wüstholz came from Wüstholz's analytic subgroup theorem**; earlier results had dependence on **higher powers of `log B`**, and the 1993 result is "a vast improvement" because the dependence is linear in `log B`. — [Wikipedia, "Analytic subgroup theorem"](https://en.wikipedia.org/wiki/Analytic_subgroup_theorem)

**Thue–Siegel–Roth.** Roth's proof builds an auxiliary polynomial in `m` variables, where `m` must be chosen as a function of `ε` and of the quality of the approximations; the non-vanishing step is Roth's lemma (an index estimate), and the method is ineffective. — qualitative; see Gaps. Masser devotes Ch. 12 ("Irrationality measures II – Thue") to the one-variable ancestor. — [Cambridge chapter listing](https://www.cambridge.org/core/books/abs/auxiliary-polynomials-in-number-theory/references/15D290F2E4B9568996F095F022AAD8F3)
*Must stay bounded:* the number of variables `m` is determined by `ε` (roughly `m ≫ ε^{−2}`), and the degrees `r_1 ≫ r_2 ≫ ⋯ ≫ r_m` must satisfy `q_h^{r_h} ≈ q_1^{r_1}`, which requires the approximations to be found *in increasing order of quality* — the source of ineffectivity.

**Schmidt Subspace Theorem — quantitative versions.** Evertse's survey states: the set of solutions with `‖x‖ > max(n·2^n/δ, H)` is contained in a union of at most
`4^{(n+9)²} · δ^{−n−4} · log(4D) · log log(4D)`
proper linear subspaces of `ℚ^n`. Because `n` appears **in the exponent**, the count grows exponentially (indeed doubly so) in `n`; `δ` also sits in the exponent. Schmidt (1989) gave the first quantitative version; Schlickewei and Evertse improved it; an absolute version of the form `(2D)^{226 n δ^{−2}}` is cited by Evertse–Schlickewei. — [Evertse, "On the quantitative Subspace Theorem" (2010), via ar5iv:1008.2268](https://ar5iv.arxiv.org/html/1008.2268); [Evertse, "A further improvement of the quantitative Subspace Theorem", arXiv:1008.2340 / Ann. of Math. 177 (2013)](https://arxiv.org/pdf/1008.2340); [Evertse–Schlickewei absolute parametric version](https://pub.math.leidenuniv.nl/%7Eevertsejh/98-absolute.pdf)
*Must stay bounded:* `n` (number of variables / linear forms) and `δ`. Note the striking feature: the bound is **independent of the coefficients and heights of the linear forms** — so the Subspace Theorem is *exactly* the kind of result that tolerates unbounded height. What it cannot tolerate is unbounded `n`.

**Evertse–Schlickewei–Schmidt (Ann. of Math. 155 (2002), 807–836), Theorem 0.1.** Let `K` be algebraically closed of characteristic 0, `Γ ≤ (K^*)^n` of finite rank `r`. Then the number of **non-degenerate** solutions `x ∈ Γ` of `a_1x_1 + ⋯ + a_nx_n = 1` satisfies
`A(a_1,…,a_n; Γ) ≤ A(n, r) = exp( (6n)^{3n} (r + 1) )`.
"Non-degenerate" means no subsum vanishes: `Σ_{i∈I} a_i x_i ≠ 0` for every nonempty `I ⊆ {1,…,n}`. The bound "depends only on the dimension `n` and the rank `r`" — not on the coefficients `a_i`, not on a field degree. Sharpness: `Ã(n,1) ≥ n`; Bavencoffe–Bézivin give `Ã(n,1) ≥ c n²`; for `n = p − 1` with `p` prime, `Ã(n,0) ≥ n!`; Erdős–Stewart–Tijdeman give `Ã(2,r) ≥ exp(c (r/log r)^{1/2})`, extended to `Ã(n,r) ≥ exp(c(n) (r/log r)^{(n−1)/n})`. For `n = 2`, Beukers–Schlickewei give the much better `2^{9(r+1)}`. — [Evertse–Schlickewei–Schmidt, arXiv:math/0409604, Thm 0.1](https://ar5iv.labs.arxiv.org/html/math/0409604)

### Inferences

- **The single most informative data point for the Collatz question is ESS Theorem 0.1.** The Collatz cycle condition `D | c(w)` is, after dividing, a relation `Σ_{i: w_i = 1} 3^{o(i)} 2^i = D · x` among `R` terms, each a unit of the group `Γ = ⟨2,3⟩` of **rank `r = 2`**. ESS therefore applies with `n = R` and `r = 2`, giving a solution count `≤ exp((6R)^{3R} · 3)`. With `r` fixed at 2 and `n = R → ∞`, the bound is **finite but astronomically growing and completely useless**; and the lower-bound example `Ã(n, 0) ≥ n!` shows that no improvement to a bound polynomial in `n` is possible. **This is a theorem-level demonstration that "fixed dimension, unbounded number of terms" is the one regime the S-unit machinery does not cover** — the machinery is built to be uniform in heights and non-uniform in term count, which is exactly backwards for Collatz.
- **Baker's theorem is the one classical result with the right shape** (fixed base set, unbounded integer exponents) — see Q5.
- **The Subspace Theorem's independence of heights is the attractive feature and `n`'s position in the exponent is the fatal one.** If someone proposes applying the Subspace Theorem to `c(w)/D`, the number of linear forms is `R + 1`, growing linearly in `S`, and the number of exceptional subspaces grows like `4^{(R+9)²}` — more subspaces than there are words of length `S`, so the conclusion is empty.

### Gaps

- No primary verification of the Baker–Wüstholz constant: the value `C = 18(n+1)! n^{n+1}(32d)^{n+2} log(2nd)` is as rendered by Wikipedia. Also, in the original the heights are the **modified heights** `h′(α) = max{h(α), |log α|/d, 1/d}`; I could not confirm this definition from a fetched source, so flag it. Check JRAM 442 (1993), p. 20, Theorem.
- I found no explicit statement of Rhin's sharpened two-logarithm bound for `x log 2 + y log 3`. A review paper confirms only that "Laurent et al. give a bound for two logarithms and Rhin derived a sharper lower bound for the specific case `x log 2 + y log 3`", and a separate source records Rhin (1987) obtaining `μ(log 3) ≤ 8.616` via `ν(1, log 2, log 3) ≤ 7.616` — which is a linear-independence *measure*, related but not the explicit lower bound. — [arXiv:2205.08899](https://pdf.arxiv.org/pdf/2205.08899); [Korea Science, "On the linear independence measures of logarithms of rational numbers II"](https://koreascience.kr/article/JAKO202410280801188.pdf). **The constant in `|S log 2 − R log 3| > S^{−κ}` should be taken from Rhin's original paper or Laurent–Mignotte–Nesterenko before use.**
- No exact statement of Roth's lemma with constants was obtained (see Q2 Gaps).

---

## Q5. Variants where the auxiliary integer is built from arbitrarily long products over a FIXED finite set — what Baker does and does not give

### Takeaway

**Yes, Baker's theorem (and its `p`-adic analogue, Yu's theorem) is exactly of this shape, and it is essentially the only such result.** But it delivers a lower bound for the *archimedean* (resp. *fixed-prime*) absolute value of a **linear form in `n` logarithms with `n` bounded** — it does not deliver anything about a sum of unboundedly many S-unit terms, and it does not deliver a statement about divisibility by a modulus that grows with the word. In the Collatz setting Baker controls `2^S − 3^R` (a two-term relation) and says nothing about `c(w)`.

### Cited Findings

- **Baker's theorem does allow unbounded coefficients with a fixed base set**: the bound is `log|Λ| > −C(n,d) · h(α_1)⋯h(α_n) · log B` with `B = max|β_i|` entering only as `log B`, while `n` and `d` are locked into `C`. — [Wikipedia, "Baker's theorem"](https://en.wikipedia.org/wiki/Baker%27s_theorem)
- **The dependence on `n` is factorial-exponential**: `(n+1)! · n^{n+1} · (32d)^{n+2} · log(2nd)`. So "number of base algebraic numbers" is the parameter Baker *cannot* let grow. — same source.
- **`p`-adic analogue (Yu).** Yu Kunrui, "Linear forms in `p`-adic logarithms" II, *Compositio Math.* (1990); III, *Compositio Math.* **91** (1994) 241–276. As restated in Palojärvi–Seppälä, Theorem A.2 (from Yu):
  `v_p( (x_1/y_1)^{b_1} ⋯ (x_m/y_m)^{b_m} − 1 ) < (16e)^{2(m+1)} · m^{3/2} · (log 2m)² · p/(log p)² · max{ (log A_1)⋯(log A_m)(log T), δB/B_m }`
  with `T = (2B_n/δ) · e^{(m+1)(6m+5)} · p^{m+1} · (log A_1)⋯(log A_{m−1})`, hypotheses `A_i ≥ max{|x_i|, |y_i|, e}`, `B ≥ max{|b_1|,…,|b_m|, 3}`, `B ≥ B_m ≥ |b_m|`, `0 < δ ≤ 1/2`, and (for the translation into a lower bound on `|Λ|_p`) `v_p(x_i/y_i − 1) > 1/(p−1)`. — [Palojärvi–Seppälä, "A p-adic lower bound for a linear form in logarithms", arXiv:2107.00971, Appendix A, Thm A.2](https://ar5iv.labs.arxiv.org/html/2107.00971)
- **The `p`-dependence is the known bottleneck of the `p`-adic theory.** Yu's 2013 *Acta Mathematica* paper on `p`-adic logarithmic forms and Erdős's problem states that "the main bottleneck in that application was the dependence of the estimates on the prime `p`", and that Yu later improved this dependence. — [Yu, Acta Math. 2013](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6782-11511_2013_Article_106.pdf)
- A Thue–Mahler paper states the general shape `ord_𝔓(Λ) < n · c_4(n, D, 𝔓) · h_1 ⋯ h_n · log B`, with the constant depending on the prime ideal 𝔓, attributing the general theorem to Yu. — [Efficient resolution of Thue–Mahler equations, arXiv:2207.14492](https://arxiv.org/pdf/2207.14492)

### Inferences

**What Baker does give in the Collatz setting.** Take `n = 2`, `α_1 = 2`, `α_2 = 3`, `d = 1`, `β_1 = S`, `β_2 = −R`, `B = max(S,R) = S`. Then `Λ = S log 2 − R log 3` is nonzero and
`log|Λ| > −C(2,1) · h(2) h(3) · log S`, i.e. `|Λ| > S^{−κ}` with `κ` effective.
Since `2^S − 3^R = 2^S(1 − e^{−Λ})` and `|1 − e^{−Λ}| ≍ |Λ|` for small `Λ`, this gives
**`|D| = |2^S − 3^R| > 2^S · S^{−κ}`** with effective `κ`.
This is exactly the input used in the classical Collatz-cycle literature (Steiner-type arguments) to bound the lengths of cycles with few "runs". *This derivation is my own assembly from the cited Baker–Wüstholz statement; I did not find a source performing it verbatim, and the numerical `κ` should come from Rhin or Laurent–Mignotte–Nesterenko, not from the general Baker–Wüstholz constant.*

**What Baker does not give.**
1. **It bounds one linear form, i.e. a two-term S-unit relation.** `c(w)` is a sum of `R` S-unit terms. To bound `c(w)` from below by Baker-type methods one would need `n = R` logarithms, and `C(n,d) ≥ (n+1)! n^{n+1}` destroys the bound long before `R` reaches useful size. There is no "many-term Baker" — the many-term analogue *is* the Subspace Theorem / ESS, and those have the `n`-in-the-exponent problem of Q4.
2. **It is archimedean, not a congruence.** Baker says `|Λ|` is not too small. The Collatz condition is `D | c(w)`, a statement about a residue class, not about size. Nothing in the archimedean theory converts "`|c(w)|` is not too small" into "`c(w) ≢ 0 mod D`".
3. **The `p`-adic bridge is vacuous for a varying modulus.** Yu's bound carries the factor `p/(log p)²` and `p^{m+1}` inside `T`: the bound on `v_p(Λ)` is **linear in `p`**. But the trivial bound for any nonzero integer `X ≤ 2^S` is already `v_p(X) ≤ S log 2 / log p`. For a prime `p | D` with `p` possibly as large as `2^S`, Yu's bound `≈ p/(log p)²` exceeds the trivial bound by an astronomical margin, so it is **completely uninformative**. Yu's theory is designed for a *fixed small* prime `p` with large exponents `b_i`; the Collatz problem needs the opposite — a *large, varying* modulus `D = 2^S − 3^R` whose prime factorization is unknown. **This is a second, independent point of structural failure**, and it is the one most often overlooked.
4. **`D` is not a prime and not of bounded smoothness.** Even granting a good `p`-adic bound for each prime `p | D`, one would need to assemble them across the (unknown, unbounded) factorization of `D`. No linear-forms result is uniform over all prime divisors of a varying integer.

**Summary judgement on the assignment's central question.** Of all the constructions surveyed, the ones that tolerate an unbounded *integer coefficient/exponent* parameter over a fixed base set are: Baker's theorem, Baker–Wüstholz, Matveev-type refinements, and Yu's `p`-adic analogue (all with the number of logarithms `n` fixed and small). The ones that tolerate unbounded *heights* are the Subspace Theorem and ESS (uniform in heights, exponential in the number of terms `n`). **No result tolerates an unbounded number of terms with a fixed base set.** That combination — `n → ∞`, `r` fixed — is precisely the Collatz configuration, and the ESS lower-bound example `Ã(n,0) ≥ n!` shows the term count genuinely must appear in any such bound.

### Gaps

- Matveev's refinement of Baker–Wüstholz (E. M. Matveev, *Izv. Math.* 64 (2000), 1217–1269) was not retrieved; the Wikipedia article did not mention it. Its constant is of the form `C ≈ 3·30^{n+4}(n+1)^{5.5} d² log(ed)` — **I state this from memory and did not verify it; treat as unverified.** Its relevance: it improves the `n`-dependence from factorial to `30^n`, which is a genuine improvement but still exponential in `n`, so it does not change the structural verdict.
- I did not find any paper attempting a Baker/auxiliary-function attack on the full Collatz divisibility `D | c(w)` (as opposed to on `|2^S − 3^R|`). If one exists it would be the most directly relevant source and was not surfaced by these searches.

---

## Q6. Siegel's lemma's quantitative limit, and why one cannot simply take N → ∞ with S

### Takeaway

Siegel's lemma is not the binding constraint in absolute terms — it has no upper limit on `N` or `M` — but its bound `1 + (NA)^{M/(N−M)}` is useless when `A` itself grows exponentially in the same parameter that drives `N` and `M`. The real limit is that the number of available auxiliary monomials grows *polynomially* in the degree parameters while the coefficient bound `A` grows *exponentially*, so `N − M` can never be pushed far enough ahead of `M` to compensate.

### Cited Findings

- The bound and its structure: `|x_i| ≤ 1 + (nA)^{m/(n−m)}` for `m` forms in `n` unknowns with coefficients bounded by `A`; the existence of a nonzero solution is pure linear algebra, and the size bound is the content. — [arXiv:0908.4024, §3.1](https://ar5iv.labs.arxiv.org/html/0908.4024)
- Bombieri–Vaaler sharpens this to `(D^{−1}√|det(AAᵀ)|)^{1/(r−s)}` — note the exponent is now `1/(r−s)` applied to a determinant, i.e. the improvement is in replacing `(nA)^{s}` by `√det(AAᵀ)`, which is smaller when the matrix is far from worst-case; the *exponent structure* `1/(#unknowns − #equations)` is unchanged. — [arXiv:1308.0574, Thm 2.1](https://arxiv.org/pdf/1308.0574)
- Waldschmidt's Prop 3.12 makes the budget explicit: `W = N + U + V` with the side condition `(2W)^{n+1} ≤ L·N·(log(R/r))^n`, `W ≥ 12n²`. — [arXiv:0908.4024, §3.2.1](https://ar5iv.labs.arxiv.org/html/0908.4024)
- Mahler's method is the explicit example of a method that *drops* the size bound and uses only `n > m`. — [arXiv:0908.4024, §3.3](https://ar5iv.labs.arxiv.org/html/0908.4024)

### Inferences

Four distinct reasons `N → ∞` does not help, in increasing order of depth:

1. **`N` re-enters the smallness estimate.** `F = Σ_{λ=1}^{N} p_λ φ_λ` gives `|F|_r ≤ N · max|p_λ| · max_λ |φ_λ|_r`. Taking `N` large to shrink the exponent `M/(N−M)` inflates this prefactor and, more importantly, the height `h(F) ≤ log N + max log|p_λ| + Σ log|data|`, which is what the Liouville lower bound charges against you. The gain in the exponent is `O(M/N²)` while the loss in the height is `O(log N)` plus the growth of `A`.

2. **`A` is exponential in the degree parameters.** If `φ_λ` ranges over monomials `α_1^{t_1}⋯α_k^{t_k} z^{t_0}` with `t_i ≤ L`, then `N ≈ L^{k+1}` but `A ≈ exp(c L Σ h(α_i))`. So `log(NA)^{M/(N−M)} ≈ (M/(N−M))·cL` — and `M`, the number of interpolation conditions, is itself a product of range parameters. Both `M` and `L` are driven by the *same* target precision, so the ratio does not improve as you scale up; this is why all classical proofs end with a *fixed* numerical inequality between exponents (e.g. `dℓ > d + ℓ` in six exponentials) rather than an asymptotic one.

3. **The zero estimate caps how many conditions a nonzero `F` can satisfy.** Even if Siegel's lemma hands you a small nonzero coefficient vector, `F` could still be identically zero as a function unless the `φ_λ` are linearly independent *and* the zero estimate shows that no nonzero `F` of the allowed degree vanishes at all the chosen points to the chosen order. On a fixed-dimension group the number of points you may use is bounded by a *polynomial* in the degree, with the polynomial's exponent equal to `dim G`. Pushing `N` and `M` up past that threshold makes the zero estimate fail, and then you cannot prove `F ≠ 0` at the test point. **This is the precise sense in which "fixed dimension but unbounded length" is incompatible: length gives you more conditions to impose, but dimension caps how many conditions a nonzero auxiliary function can absorb.**

4. **For the Collatz instance the two sides scale identically.** The target is `|c(w)| < |D|` with `D | c(w)`, where `|D| ≈ 2^S` and `c(w)`'s height is `≈ S log 2`. The analytic decay available from any construction over `{2, 3}` is at best `exp(−c · (degree) · log 2)` and the arithmetic denominator is `exp(+c′ · (degree) · log 2)`; since `S` appears linearly in both, the final inequality degenerates to a comparison of two constants `c` vs `c′` that are determined by the same combinatorics — there is no `S`-dependence left to exploit. Honest conclusion: **a Siegel-lemma / interpolation-determinant construction cannot produce a `0 < |F| < 1` contradiction for Collatz cycles of unbounded length, because the smallness and the integrality are both of size `2^{Θ(S)}` with no asymptotic gap.** The only way out would be a construction whose auxiliary integer is divisible by `D` *by design* (so the comparison is `|F| < |D|`, not `|F| < 1`) and whose size is `2^{(1−δ)S}` for some fixed `δ > 0`; nothing in the transcendence literature surveyed supplies such a construction, and the `p`-adic theory (Q5, point 3) is the natural candidate and is vacuous for a varying modulus.

### Gaps

- The exact number-field version of Siegel's lemma with its `d`-dependence (the usual statement has the bound raised to a power involving `[K:ℚ]` and an extra factor `c_1(K)^{...}`, e.g. Bombieri–Gubler Lemma 2.9.1 / Waldschmidt *DALAG* Lemma 4.11) could not be fetched because the Leiden server was unreachable. For a formal write-up, cite Bombieri–Gubler, *Heights in Diophantine Geometry*, §2.9, or Waldschmidt *DALAG* §4.3.
- No source was found that states, in print, the negative claim "no auxiliary-function construction tolerates an unbounded number of terms over a fixed base". The claim as written here is an inference assembled from the quantitative shapes of Baker–Wüstholz, the quantitative Subspace Theorem, ESS Theorem 0.1 and its lower-bound examples, and Yu's `p`-dependence. It should be presented as a reasoned assessment, not as a cited theorem.
