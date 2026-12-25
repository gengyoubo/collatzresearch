# Interpolation determinants and linear forms in two logarithms: state of the art for |S log 2 − R log 3| and μ(log₂3)

> Scope note: researched 2026-12-25. Primary sources consulted in full text where PDFs were extractable
> (Zudilin's essay, Bajpai–Bennett 2023, Hercher 2022/23, Liu–Jiang–Zhang 2026). Three primary sources
> could **not** be opened (AMS Math. Comp. 403, Gouillon JTNB 503, koreascience timeout); claims coming only
> from search snippets or from secondary quotation are flagged inline as such.

## Headline summary (read this first)

The single most important quantitative fact for the Collatz application is a **shape** fact, not a constant:

- Every two-logarithm Baker-type bound (LMN 1995, Laurent 2008, interpolation determinants generally) has the form
  `log|Λ| ≥ −C · (log b′ + κ)² · log A₁ · log A₂`, i.e. `Λ ≥ exp(−C′ log² R)` — a **quasi-polynomial** bound whose
  effective exponent `C′ log R` grows without bound.
- The Collatz squeeze needs a **power** bound `Λ ≳ R^{−(m−1)}` with *m fixed*. Plugging the quasi-polynomial bound
  into the squeeze yields a cycle bound of `R ≳ 1.6` — literally nothing (computation below).
- The bounds that actually do work for 2 and 3 are **Padé/hypergeometric** (Rhin 1987: linear independence
  measure < 7.616 for (1, log 2, log 3), giving μ(log₂3) ≤ 8.616), and — much more powerfully in practice —
  the **explicitly computed continued fraction of log₂3**, which is what Eliahou and Hercher actually use.

So: "machinery that depends only on the number of logarithms" is exactly the machinery that *cannot* reach this
problem. The machinery that reaches it depends on the specific arithmetic of the two primes 2 and 3 (Padé tables,
denominators of binomial-type integrals, and the partial quotients of log₂3).

---

## Q1. What is Laurent's interpolation-determinant method, and why does it beat Siegel's lemma?

### Takeaway
Instead of using Siegel's lemma to manufacture an auxiliary function with many prescribed zeros, one writes down
the determinant of the matrix of values `(φ_λ(ζ_μ))` of a chosen family of exponential monomials at a chosen grid
of points. That determinant is (after clearing a controlled denominator) a nonzero *integer*, so it is ≥ 1 in
absolute value; a Schwarz-lemma/maximum-modulus estimate makes it tiny when Λ is tiny; 1 ≤ |Δ| ≤ tiny is the
contradiction. The gain over Siegel's lemma is that no slack between "number of unknowns" and "number of
equations" is needed, which removes a multiplicative constant from the final bound.

### Cited Findings
- The method is introduced for two logarithms in M. Laurent, *Linear forms in two logarithms and interpolation
  determinants*, Acta Arith. **66** (1994), 181–199 — [Acta Arith. 66(2)](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/66/2/108147/linear-forms-in-two-logarithms-and-interpolation-determinants); the sequel is M. Laurent, *Linear forms in two logarithms
  and interpolation determinants II*, Acta Arith. **133** (2008), no. 4, 325–348, DOI 10.4064/aa133-4-3 — [Acta Arith. 133(4)](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/133/4/82485/linear-forms-in-two-logarithms-and-interpolation-determinants-ii).
- Laurent's 1994 paper is described as decreasing "the constant to less than one hundred when the logarithms
  involved are real numbers" — reported in search results summarizing the Acta Arithmetica abstract pages (snippet only, abstract not independently opened) — [Acta Arith. 66(2)](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/66/2/108147/linear-forms-in-two-logarithms-and-interpolation-determinants).
- The general-purpose exposition of the determinant technique in the 2-logarithm case is M. Laurent,
  *Interpolation determinants of exponential polynomials*, Publ. Math. Debrecen **56** (2000), 457–473,
  DOI 10.5486/PMD.2000.2310 — cited as [5] in [Liu–Jiang–Zhang, arXiv:2610.10192](https://arxiv.org/abs/2610.10192).
- Laurent's 2008 Theorem 1.1 is explicitly a determinant statement: it fixes an integer `K ≥ 2` and positive
  integers `L, R₁, R₂, S₁, S₂`, sets `R = R₁+R₂−1`, `S = S₁+S₂−1`, `N = KL`, `g = 1/4 − N/(12RS)`,
  `σ = (1+2μ−μ²)/2`, and `b = ((R−1)b₂ + (S−1)b₁)/2 · (∏_{k=1}^{K−1} k!)^{−2/(K²−K)}`. The two combinatorial
  hypotheses are exactly the statements that the interpolation data are rich enough:
  `#{α₁^r α₂^s : 0 ≤ r < R₁, 0 ≤ s < S₁} ≥ L` and `#{r b₂ + s b₁ : 0 ≤ r < R₂, 0 ≤ s < S₂} > (K−1)L`.
  The analytic/arithmetic balance hypothesis is
  `K(σL − 1) log ρ − (D+1) log N − D(K−1) log b − gL(R a₁ + S a₂) > ε(N)` with
  `ε(N) = 2 log(N!·N^{−N+1}(e^N + (e−1)^N))/N`. Conclusion: `|Λ′| > ρ^{−μKL}`
  — [Yamada, *A note on Laurent's paper…*, arXiv:1906.00419 (ar5iv)](https://ar5iv.labs.arxiv.org/html/1906.00419).
- The two moving parts named in the abstract of the most recent refinement are precisely "the arithmetic lower
  bounds and the analytic upper bounds": D. Lombardo, *Interpolation determinants and the Lebesgue–Nagell
  equation a²−D=b^p*, arXiv:2609.23899, v1 20 Sep 2026, v2 14 Dec 2026, 44 pp. — "refines the interpolation
  determinant method for linear forms in two logarithms in special cases, introducing new ideas for both the
  arithmetic lower bounds and the analytic upper bounds" — [arXiv:2609.23899](https://arxiv.org/abs/2609.23899).
- The 2026 irrationality-exponent paper uses the same device and names it: keywords "interpolation determinants;
  weighted polynomial interpolation; blow-ups", and its proof "deriv[es] a contradiction between arithmetic lower
  bounds and analytic upper bounds" — [Liu–Jiang–Zhang, arXiv:2610.10192](https://arxiv.org/abs/2610.10192).
- Comparison of constants: a search snippet reports that N. Gouillon's 2006 JTNB paper gives a constant of about
  `5·10⁴` in the two-logarithm case, improving on a figure near `10⁸` obtained by Baker-type (auxiliary-function)
  methods. **I could not open the Gouillon PDF (HTTP 503), so this comparison is snippet-level only** —
  [JTNB 2006 article 08 (unreachable)](https://emis.univie.ac.at/journals/JTNB/2006-1/article08.pdf).

### Inferences
- Mechanically, the device is the "small nonzero integer" (零一矛盾) pattern in its purest form. In the
  classical Gel'fond–Baker setup one picks unknown integer coefficients `p_{λμ}` for
  `F(z) = Σ p_{λμ} α₁^{λz} α₂^{μz}` so that `F` vanishes to prescribed order on a grid; Siegel's lemma supplies
  such `p` only if the number of unknowns exceeds the number of linear conditions, and the size of the solution
  it guarantees degrades like `(N·H)^{M/(N−M)}`. That forced inequality (unknowns > equations, typically by a
  factor 2) and that exponent are both pure loss, and they propagate into the final constant.
- The determinant method deletes both. One takes `L` functions `φ_λ` and exactly `L` points `ζ_μ`, forms the
  square matrix, and takes `Δ = det(φ_λ(ζ_μ))`. For `α₁, α₂` rational (our case: 2 and 3) every entry is rational
  with denominator dividing an explicit product, so `den·Δ ∈ Z`. Nonvanishing is *not* assumed: `Δ = 0` would mean
  some nonzero element of the span of the `φ_λ` vanishes at all `L` points, which a zero estimate (or, for the
  pure-exponential grid, a Vandermonde/multiplicative-independence argument) forbids — this is where hypothesis
  (1.9) above, the two counting conditions, is used. Hence `|den·Δ| ≥ 1`.
- Smallness is proved analytically: regard `Δ` as an analytic function of one complex variable by letting the
  interpolation points slide along a line (`ζ_μ(t) = t·z_μ`). The determinant then vanishes to total order roughly
  `L²/2` at `t = 0` because the rows become dependent to that order, and the maximum-modulus principle on a disc of
  radius `ρ` gives `|Δ| ≤ ρ^{−(order)}·max_{|t|=ρ}|Δ|`. If `|Λ|` is small the matrix entries at the two "nearly
  equal" exponents `b₂ log α₂` and `b₁ log α₁` nearly coincide, which is what forces the high vanishing order. The
  `ρ^{−μKL}` in Laurent's conclusion and the factor `ε(N)` are exactly the bookkeeping of this Schwarz lemma.
- Why the constants improve: the arithmetic lower bound is `1` *exactly* (not "size of a Siegel solution"), and the
  matrix is square (no `N > M` slack), so the only remaining loss is the Schwarz-lemma exponent. Empirically this is
  what took the two-logarithm constant from `~10⁸` down to `~10²`–`10⁴` depending on the normalisation
  (see the Gouillon snippet above, flagged).

### Gaps
- I could not read Laurent (1994), Laurent (2008) or Laurent (2000) in full text; the structural description above
  is reconstructed from Yamada's faithful restatement of Theorem 1.1 plus standard knowledge of the method, not
  from Laurent's own prose. Treat the paragraph-level mechanics as exposition, not quotation.
- Gouillon's exact theorem statement and the exact meaning of its `5·10⁴` (which degree/height normalisation) is
  unverified.
- Bugeaud's book *Linear Forms in Logarithms and Applications* (EMS Tracts in Mathematics 28, 2018) was **not**
  consulted; it is the natural place to check the above exposition and the constant table.

---

## Q2. Best current explicit lower bounds for linear forms in two logarithms

### Takeaway
The usable statements are all of the form `log|Λ| ≥ −C·D⁴·(max{log b′ + κ, c/D, c′})²·log A₁·log A₂` with
`C ∈ {24.34 (LMN 1995), 25.2/23.4/20.3/17.9 (Laurent 2008, depending on the auxiliary parameter m)}`. Specialized
to `Λ = |α log 2 − β log 3|` with `D = 1`, the best published form in the literature I verified is
`log|Λ| ≥ −17.9·(max{log b′ + 0.38, 30, 1})²·log 3`, which for `β ≥ 100` gives `log Λ ≥ −19.8 log²β`.

### Cited Findings
- **Laurent–Mignotte–Nesterenko (1995)**, *Formes linéaires en deux logarithmes et déterminants d'interpolation*,
  J. Number Theory **55** (1995), 285–321. Its **Corollaire 2** is quoted by a 2026 arXiv paper (as its Theorem B.8)
  with the constant **24.34**, the factor **D⁴**, the shift **+0.14** inside the logarithm, and the maximum taken
  against **21/D** and **1/2** — i.e. `log|Λ| ≥ −24.34 D⁴ (max{log b′ + 0.14, 21/D, 1/2})² log A₁ log A₂`.
  This is a **secondary quotation**; search summary of [arXiv:2611.29740](https://arxiv.org/pdf/2611.29740). I could
  not open LMN 1995 itself.
- **LMN 1995, Théorème 3** (the `b₂ log α − b₁ π i` case), restated verbatim by Yamada: with
  `D = [Q(α):Q]/2`, `a = max{20, 10.98|log α| + 2D h(α)}`,
  `h = max{17, √D/10, D(log(b₁/(2a) + b₂/68.9) + 2.35) + 5.03}`, one gets `log|Λ₀| ≥ −8.87·a·h²`
  — [arXiv:1906.00419 (ar5iv)](https://ar5iv.labs.arxiv.org/html/1906.00419).
- **Laurent (2008), Corollary 2, specialized** — the cleanest fully explicit version I could verify in primary text.
  Bajpai–Bennett state it as their Proposition 4.1: let `α₁, α₂` be positive real multiplicatively independent
  algebraic numbers with `log α₁, log α₂ > 0`, `D = [Q(α₁,α₂):Q]`, `b₁, b₂` positive integers,
  `Λ = |b₂ log α₂ − b₁ log α₁|`, `b′ = b₁/(D log A₂) + b₂/(D log A₁)` where
  `log A_i ≥ max{h(α_i), |log α_i|/D, 1/D}`. Then
  **`log|Λ| ≥ −17.9 D⁴ (max{log b′ + 0.38, 30/D, 1})² log A₁ log A₂`**
  — [Bajpai–Bennett, arXiv:2308.05162, Prop. 4.1](https://arxiv.org/abs/2308.05162).
- Other published specializations of **Laurent (2008) Corollary 2** circulating in the literature use constants
  **20.3** or **17.9** with shift **+0.38** and threshold `m/D`; a **Corollary 1** form uses shift **+0.21**
  (search-level, secondary) — [arXiv:2411.12009](https://arxiv.org/pdf/2411.12009), [arXiv:2109.09128](https://arxiv.org/pdf/2109.09128).
- **Yamada's own improvement** (for the special `Λ₁ = b₂ log α − b₁ π i` shape, α of modulus 1):
  `log|Λ₁| > −(2.76701a + 0.12945)h²` and `log|Λ₁| > −(1.86151a + 0.00143)h′²`, where
  `b′ = |b₁|/a + |b₂|/(9π)`, `a = 9π + 2D h(α)`, `h = max{17, D, D(log b′ + 2.96) + 0.01}`,
  `h′ = max{1000, D, D(log b′ + 2.96) + 0.01}`; the proof takes `ρ = 18` (resp. `22.5`) and `μ = 0.59`,
  `σ = 0.91595` in Laurent's Theorem 1.1 — [arXiv:1906.00419 (ar5iv)](https://ar5iv.labs.arxiv.org/html/1906.00419).
- **General-n comparison** (to show how much the n = 2 case gains): Matveev (2000) gives
  `log|Λ| ≥ −(1/κ)(en)^κ 30^{n+3} n^{3.5} D² log(eD) log(eB) A₁···A_n`, which for `n = 2, D = 1, κ = 1` carries the
  factor `30⁵·2^{3.5}·e²·2 ≈ 10⁹` — [Bajpai–Bennett, Thm. 4](https://arxiv.org/abs/2308.05162).
- **Specialization to 2 and 3.** Bajpai–Bennett apply Prop. 4.1 with `b₂ = α, α₂ = 2, b₁ = β, α₁ = 3, D = 1`,
  so `log A₁ = log 3`, `log A₂ = 1`, `b′ = β + α/log 3`, and obtain
  **`log Λ ≥ −17.9 (1.1 + log β)² log 3 > −19.8 log² β`** for `Λ = |α log 2 − β log 3|`, valid once `β ≥ 100`
  — [arXiv:2308.05162, proof of Prop. 4.3](https://arxiv.org/abs/2308.05162).

### Inferences
- With `D = 1` and `{2, 3}` the degree factor `D⁴` is 1 and `log A₁ log A₂ = log 3 ≈ 1.0986`, so the entire bound
  collapses to `≈ 19.7·(log R + 1.1)²` in the exponent. Among LMN's 24.34 and Laurent's 17.9, the only difference
  is a factor 1.36 in the exponent — irrelevant for Collatz (see Q7).
- Bajpai–Bennett write `b′ = β + α/log 3 < 2β`, but with `α ≈ β log₂3 ≈ 1.585β` one gets
  `b′ ≈ β(1 + 1.585/1.0986) ≈ 2.44β`, so `log b′ + 0.38 ≈ log β + 1.27`, slightly larger than the `log β + 1.1`
  they use. The discrepancy is immaterial for their argument (they only need `−19.8 log²β`) but **their `< 2β`
  looks like a slip**; the honest specialization is `log Λ ≥ −17.9(log β + 1.27)² log 3`.

### Gaps
- LMN 1995's own text (hence the exact hypotheses of Corollaire 2, and whether the constant is 24.34 or something
  else in the published version) is unverified — only secondary quotation.
- **Mignotte** and **Bugeaud–Mignotte** two-logarithm corollaries were not located in primary form.
- **Gouillon (2006)** could not be opened.
- Lombardo's arXiv:2609.23899 claims refinements "in special cases"; the abstract page makes **no** claim of a
  stronger *general* two-logarithm bound than Laurent (2008) and does not cite Laurent 2008 in the abstract. A
  separate search snippet claimed some 2020s interpolation-determinant paper said "preliminary calculations suggest
  that our approach gives general lower bounds for linear forms in two logarithms that are stronger than [Lau08]" —
  **I could not localise that sentence in Lombardo's abstract; treat it as unverified.**

---

## Q3. Best published bounds specifically for |S log 2 − R log 3| / |2^S − 3^R|

### Takeaway
The best clean published statement is Bajpai–Bennett (2023): `|2^α − 3^β| > max{2^α, 3^β}·exp(−20 log²β)` for
`β ≥ 2`. The best *power*-type statement is Rhin (1987): the linear independence measure of `(1, log 2, log 3)`
is `< 7.616`, equivalently `μ(log₂3) ≤ 8.616`. I found nothing superseding Rhin for the pair (log 2, log 3) up to
December 2026; the 2024–2026 literature I checked either reuses Laurent 2008/Rhin verbatim or improves a different
quantity (μ(log 3), p-adic analogues, three-or-more-logarithm linear independence).

### Cited Findings
- **Bajpai–Bennett (2023), Proposition 4.3:** "If α and β are two positive integers, with β ≥ 2, then
  `|2^α − 3^β| > max{2^α, 3^β}·exp(−20 log²β)`." Their proof route: assume failure ⟹ `β ≥ 100` ⟹
  `Λ = |α log 2 − β log 3| < 1.1·exp(−20 log²β)` ⟹ `|log₂3 − α/β| < 1.6/(β exp(20 log²β))` ⟹ `α/β` is a convergent
  — [arXiv:2308.05162](https://arxiv.org/abs/2308.05162).
- **Rhin (1987)**, *Approximants de Padé et mesures effectives d'irrationalité*, Séminaire de Théorie des Nombres,
  Paris 1985–86, Progr. Math. **71**, Birkhäuser, 1987, 155–164. Zudilin states the consequence as:
  "**Theorem 3.** The irrationality exponent of any nonzero γ ∈ Q log 2 + Q log 3 satisfies the inequality
  `μ(γ) < 8.616`." Rhin's construction uses simultaneous Padé approximation to `log(2/3)` and `log(4/3)` with the
  explicit auxiliary polynomial
  `H_n(z) = 2¹⁴·3^{2n+7}·(z−1)^{⌊0.704324n⌋}(z−2/3)^{⌊0.552418n⌋}(z−4/3)^{⌊0.447582n⌋}(5z−4)^{⌊0.109072n⌋}(17z²−34z+16)^{⌊0.038934n⌋}(19z²−36z+16)^{⌊0.054368n⌋}`
  — [Zudilin, arXiv:math/0404523v2, §3.4](https://arxiv.org/abs/math/0404523v2).
- **Rhin's result in its primary (linear-independence) form:** a 2003 Mathematics of Computation paper states that
  Rhin obtained a linear independence measure of `1, log 2, log 3` **less than 7.616**, and calls it "the best
  linear independence measure known for 1, log 2, log 3"; the same paper says Rhin did not give a general theorem
  of the kind it presents — search summary of [Math. Comp. 72 (2003), 901–911](https://www.ams.org/journals/mcom/2003-72-242/S0025-5718-02-01442-4/)
  (Q. Wu, *On the linear independence measure of logarithms of rational numbers*). **AMS returned HTTP 403, so this
  is snippet-level.**
- **Conflicting figure, low-confidence source:** a GitHub "frozen research record" on Collatz cycles claims Rhin's
  proposition gives `|u₀ + u₁ log 2 + u₂ log 3| > H^{−13.3}`. That repository carries its own erratum retracting its
  main theorem, so the 13.3 should not be relied on — [Collatz-Junction-Theorem repo](https://github.com/ericmerle3789/Collatz-Junction-Theorem).
  **Conflict with the 7.616 figure above is unresolved from primary sources.**
- **Weaker intermediate bound (1984 lineage):** Zudilin notes that choosing `a = 4/3, b = 3/2`, `n₀=n₁=n₂=2n`,
  `m = 3n` in the hypergeometric construction gives `μ(γ) ≤ 11.1017577…` for `γ ∈ Q log 2 + Q log 3`
  (his ref. [12], Corollary 3.1) — [arXiv:math/0404523v2, §3.1](https://arxiv.org/abs/math/0404523v2).
- **Adjacent improvements (different quantity!):** `μ(log 2) ≤ 3.57455391` (Marcovecchio, 2009) and
  `μ(log 3) ≤ 5.1163` (Wu and a co-author, 2014, "arithmetical method applied to Salikhov's integrals"),
  improving Rhin's 1987 `μ(log 3) ≤ 8.616` — search summaries of [arXiv:2111.01044](https://arxiv.org/pdf/2111.01044) and
  [J. Number Theory, *On the irrationality measure of log 3*](https://www.sciencedirect.com/science/article/pii/S0022314X14001218).
  **Caution: `μ(log 3) ≤ 8.616` and the `(1, log 2, log 3)` linear-independence exponent `< 7.616` are different
  statements that both trace to Rhin 1987 and are routinely conflated in secondary sources.** The 5.1163
  improvement is for `μ(log 3)` alone and does **not** give a linear-independence measure, hence does **not**
  improve `μ(log₂3)`.
- **2024 follow-up** (Bouchelaghem, He, Li, Wu, *On the linear independence measures of logarithms of rational
  numbers II*): gives e.g. `ν(1, log(3/4), log(5/4)) ≤ 9.197` in special cases — search summary of
  [koreascience JAKO202410280801188](https://koreascience.kr/article/JAKO202410280801188.pdf) (**fetch timed out;
  snippet only**). Nothing in the snippet concerns `(1, log 2, log 3)`.
- **Simons–de Weger (2005)**, *Theoretical and computational bounds for m-cycles of the 3n+1-problem*,
  Acta Arith. **117** (2005): per the Lagarias annotated bibliography, they "use a transcendence result of G. Rhin,
  together with other methods and extensive computations" to prove no nontrivial m-cycles for `1 ≤ m ≤ 68`; a later
  update extended this to `69 ≤ m ≤ 74` (and, with a newer X₀, `m ≥ 76`)
  — search summary of [arXiv:math/0608208, *The 3x+1 Problem: An Annotated Bibliography, II*](https://arxiv.org/pdf/math/0608208)
  and [Hercher](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).
- **Nothing newer than 2020 improving the (log 2, log 3) pair** was found. The 2026 items located are:
  Lombardo arXiv:2609.23899 (Lebesgue–Nagell, special-case refinements), Liu–Jiang–Zhang arXiv:2610.10192
  (irrationality exponents of `log r`, see Q4), and Aydın–Batte–İnam–Luca–Demirkol Özkaya,
  *On the Diophantine Inequality |x² − 2^a 3^b| < 3 max{a,b}*, arXiv:2606.18500 (June 2026) — whose body text I could
  not extract beyond metadata — [arXiv:2606.18500](https://arxiv.org/abs/2606.18500).

### Inferences
- Rhin's `< 7.616` linear independence measure for `(1, log 2, log 3)` means `|u₀ + u₁ log 2 + u₂ log 3| > H^{−7.616}`
  for `H = max|u_i|` large. Setting `u₀ = 0, u₁ = S, u₂ = −R` and dividing by `log 2` gives
  `|log₂3 − S/R| > H^{−7.616}/(R log 2)`, i.e. `μ(log₂3) ≤ 8.616`. **This derivation is mine, not quoted**, but it is
  the standard route and explains why the same paper is cited for both numbers.
- Note the direction of the Bajpai–Bennett argument is instructive for Collatz: having reduced to "`α/β` must be a
  convergent", they finish *not* with Baker but by **computing partial quotients** — see Q5.

### Gaps
- Simons–de Weger's own statement of the Rhin input (which `H₀`, which exponent, whether they used 7.616 or an
  effective variant) is unverified; AMS and Acta Arith. full texts were inaccessible.
- Rhin 1987 itself was not read; the effective threshold `H₀` in his theorem is unknown to me. **This matters:**
  Padé-type measures of this kind are usually effective but with an unstated-in-secondary-sources `H₀`, and a
  Collatz application needs `H₀` explicitly.

---

## Q4. What is μ(log₂3) believed to be? Conditional/heuristic results, and what an improvement needs

### Takeaway
`μ(log₂3)` is believed to be exactly 2 (`2 + o(1)` in the sense that the known partial quotients are of ordinary
size), but there is **no proof and, as of Dec 2026, no credible claim of one**. The most relevant 2026 development
— a claimed proof that `μ(log r) = 2` for every positive rational `r ≠ 1`, Lean-verified — **does not cover
log₂3** (a ratio, not a rational linear combination) and is **explicitly ineffective**, so it would give nothing
for Collatz even if it did.

### Cited Findings
- `μ(x) ≥ 2` for every irrational real `x` by Dirichlet — [Liu–Jiang–Zhang, arXiv:2610.10192, §1](https://arxiv.org/abs/2610.10192).
- **Liu, Jiang, Zhang, *Irrationality exponents of logarithms of positive rational numbers*, 7 Oct 2026 (v1),
  rev. 5 Nov 2026 (v3), arXiv:2610.10192.** Abstract: "This work builds on OpenAI's proof concerning the
  irrationality measure of π. We extend the separated-weight interpolation theorem to moving centres. Using this
  theorem, we prove that `μ(log r) = 2` for every `r ∈ Q_{>0} \ {1}`… The authors developed the proof strategy,
  while GPT-6 Astra supplied the detailed proof… The results presented in this paper have been formally verified in
  Lean." — [arXiv:2610.10192](https://arxiv.org/abs/2610.10192).
- Its **Corollary 12** is the only statement touching linear combinations: "Let `r₁,…,r_s` be positive rational
  numbers and `c₁,…,c_s` rational numbers. If `ξ = Σ c_k log r_k ≠ 0`, then `μ(ξ) = 2`. More generally,
  `μ(uξ + v) = 2` for every `u ∈ Q\{0}`, `v ∈ Q`." The proof clears denominators to a single `log r*`
  — [arXiv:2610.10192, §7](https://arxiv.org/abs/2610.10192).
- Its **§8 "Scope and effectivity"** states: "The proof is qualitative in the denominator threshold `Q(r,ν)`…
  The proof does not estimate the centre-dependent Serre-vanishing threshold in Corollary 4, so it gives no
  effective denominator threshold in Theorem 1." — [arXiv:2610.10192, §8](https://arxiv.org/abs/2610.10192).
- Its reference [1] is "OpenAI, *The irrationality exponent of π is 2*, preprint, 24 September 2026, especially
  Sections 2–4. Public manuscript in the OpenAI mathematics repository." — [arXiv:2610.10192, refs](https://arxiv.org/abs/2610.10192).
- Empirical support for `μ(log₂3) = 2`: in the first 10 000 partial quotients of `log 3/log 2`, the largest is
  `a_4313 = 8228` — [Bajpai–Bennett, arXiv:2308.05162, proof of Prop. 4.3](https://arxiv.org/abs/2308.05162).

### Inferences
- **Corollary 12 does not apply to log₂3.** `log 3/log 2` is a *ratio* of logarithms, not an element of
  `Q log 2 + Q log 3`; there is no `D` with `D·(log3/log2) = log r*`. So the 2026 result says nothing about
  `μ(log₂3)`.
- **Even for the quantities it does cover, it is useless for linear forms with growing coefficients.** Corollary 12
  fixes `ξ` and then bounds `|ξ − p/q|`. The Collatz quantity `S log 2 − R log 3` is a *different* `ξ` for each
  `(S,R)`, with both coefficients growing. A statement "for each fixed ξ, μ(ξ)=2 with an ineffective threshold" is
  formally compatible with `|S log 2 − R log 3|` being arbitrarily small relative to `R`.
- Therefore: the status of `μ(log₂3)` in December 2026 is still **Rhin 1987, ≤ 8.616**, with the conjecture `= 2`.
  Caveat: I did not search exhaustively for a 2024–2026 paper on `μ(log₂3)` specifically; see Gaps.
- An improvement would require a *linear independence measure* for `(1, log 2, log 3)` (or directly a measure for
  the ratio), which is the hard case: Rhin's method needs simultaneous Padé approximants to two logarithms with a
  common denominator, and the LLL-based optimisation of the auxiliary polynomial (Q. Wu's algorithm, cited by
  Zudilin as [20]) is already close to the limit of what the construction permits —
  [Zudilin, §3.3–3.4](https://arxiv.org/abs/math/0404523v2).

### Gaps
- I did **not** verify whether any 2024–2026 paper improves `(1, log 2, log 3)` below 7.616. My searches covered
  Wu/Wang, the 2024 "linear independence measures II" paper, and recent arXiv two-log papers, and none claimed it.
  Treat "Rhin is still best" as well-supported but not exhaustively checked.
- The Liu–Jiang–Zhang paper is an **unrefereed preprint** that attributes its detailed proof to a language model
  and claims Lean verification; I did not inspect the Lean artifact. Its correctness is unverified here. (This is
  consistent with the user's existing memory note on "late-2026 proofs".)
- No conditional results (e.g. "assuming a Lang-type conjecture, μ(log₂3) = 2 with explicit constant") were found.

---

## Q5. What the continued fraction of log₂3 actually gives, and Eliahou's method

### Takeaway
The CF of `log₂3` is both far stronger than the worst-case measure and the actual engine of every published
Collatz cycle-length bound. Eliahou (1993) and all successors (Hercher–Puchert, Hercher 2023) use a finite CF
computation — "the smallest denominator in an interval" — and use **no transcendence theory at all**. At least
10 000 partial quotients are known (`q₁₀₀₀₀ > 10^5144`).

### Cited Findings
- **Eliahou (1993)**, *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*, Discrete Math. **118**
  (1993), no. 1–3, 45–56 — [Université de Genève archive record](https://archive-ouverte.unige.ch/unige:12087).
  Hercher describes it: "Eliahou [3] used methods derived from diophantine approximation and continued fractions to
  prove that such a nontrivial cycle must include at least `K > 10⁷` o-steps. This bound was subsequently improved by
  Hercher and Puchert [4, 5, 9] to the current `K > 7.2·10¹⁰`."
  — [Hercher, JIS 26 (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).
- **The CF device as actually used (Hercher's Lemma 22):** "Let `0 < α < β` be two real numbers with continued
  fraction expansions `α = [a₀; a₁,…,a_{k−1}, a_k,…]` and `β = [a₀; a₁,…,a_{k−1}, b_k,…]`. Then every fraction in the
  open interval `(α, β)` has a denominator which is not smaller than the one of `γ = [a₀; a₁,…,a_{k−1}, c_k]` with
  `c_k = min(a_k, b_k) + 1`." — [Hercher, JIS 26 (2023), Lemma 22](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).
- **How it drives the bootstrap (Hercher's Main Theorem 23, "There is no m-cycle with m ≤ 91"):** starting from
  `K > 7·10¹¹` (Simons–de Weger) and `X₀ = 695·2⁶⁰ ≈ 8·10²⁰` (Barina), he gets `m₂ ≥ 47`, then
  `δ < (K+L)/K < δ + 6.9·10⁻³²`, then by Lemma 22 `K > 5.2·10¹⁵`; iterating:
  `m₂ ≥ 67 → δ + 5.1·10⁻³⁶ → K > 3.97·10¹⁷`; `m₂ ≥ 77 → δ + 4.1·10⁻³⁸ → K > 4.64·10¹⁸`;
  `m₂ ≥ 82 → δ + 2.3·10⁻³⁹ → K > 2.74·10¹⁹`; `m₂ ≥ 86 → δ + 2.3·10⁻⁴⁰ → K > 7.76·10¹⁹`;
  `m₂ ≥ 88 → δ + 5.3·10⁻⁴¹ → K > 2.05·10²⁰`; finally `m₂ ≥ 91 → δ + 1.11·10⁻⁴³ → K > 7.94·10²¹`, contradicting
  the Simons–de Weger upper bound `K < 1.4784 m δ m < 2.2·10²⁰`
  — [Hercher, JIS 26 (2023), Thm. 23](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).
- **Unconditional-in-m bound:** Hercher's Table 1 ends with "For all m ∈ N, `K > 7.20·10¹⁰`"
  — [Hercher, JIS 26 (2023), Cor. 24](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).
- **Extent of the CF computation:** Bajpai–Bennett, needing `a_{i+1} > 10¹⁸¹`, write: "A routine computation then
  implies that `i ≥ 10000` (the largest `a_{i+1}` with `i < 10000` is given by `a₄₃₁₃ = 8228`), so that
  `α > β ≥ q₁₀₀₀₀ > 10^5144`." — [arXiv:2308.05162](https://arxiv.org/abs/2308.05162).
- **The elementary CF inequality they use:** `|log 3/log 2 − p_i/q_i| > 1/((a_{i+1} + 2) q_i²)`
  — [arXiv:2308.05162](https://arxiv.org/abs/2308.05162).
- **The X₀ input:** `X₀ = 695·2⁶⁰` (Barina), the largest verified Collatz bound at the time of Hercher's writing
  — [Hercher, JIS 26 (2023), Def. 4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).
- **Simons–de Weger's own forecast on progress:** based on 2005 growth rates of `X₀` they "estimated that bounds on
  `m` like `m ≥ 77` were unlikely to be obtained before the year 2419", and later that `m ≥ 83` "could not be reached
  before the year 2429" absent new insight — [Hercher, JIS 26 (2023), §1](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).

### Inferences
- Hercher's `δ` is `log 3/log 2 = log₂3` and `(K+L)/K = S/R`; the chain "`δ < S/R < δ + tiny`" plus Lemma 22 is
  exactly "a rational in a tiny interval around `log₂3` must have a huge denominator", read off the computed partial
  quotients. **This is sharper than any irrationality measure**, because it uses the actual `a_i` rather than a
  worst-case exponent — but it is only available on the computed range, so it is a finite verification, not a
  theorem about all `R`.
- Equivalently: the CF gives `ε = R|log₂3 − S/R| > 1/((a_{i+1}+2)R)`, a bound of *power type with exponent 1*
  (i.e. `m = 2`) whenever the relevant `a_{i+1}` is small. The observed maximum `a₄₃₁₃ = 8228` over the first 10⁴
  partial quotients shows `log₂3` behaves like a generic number in this range.
- **This is why the two-logarithm machinery is irrelevant in practice:** it would supply
  `ε > exp(−19.7 log²R)`, which is weaker than `1/((a+2)R)` for every `R` beyond a trivially small threshold.

### Gaps
- Eliahou's 1993 paper itself was not read (paywalled); the "`K > 10⁷`" figure is Hercher's characterisation of it.
  Eliahou's own headline is usually quoted as a cycle *length* bound (≈ 17 087 915) rather than an o-step count;
  I could not reconcile the two forms from a primary source.
- I found no source stating how far the CF of `log₂3` has been computed beyond the 10 000 partial quotients used by
  Bajpai–Bennett. Computing far more is routine (it is just a high-precision CF expansion), so 10 000 is almost
  certainly a working choice, not a limit.

---

## Q6. p-adic analogue: can it bound |2^S − 3^R|_p from below for p | D?

### Takeaway
Yes, the p-adic two-logarithm theory exists and is sharp: Bugeaud–Laurent give an explicit **upper bound on
`v_p(2^S − 3^R)` of size `O_p(log² max(S,R))`**. So no fixed prime can divide `D = 2^S − 3^R` to a large power.
But this is an upper bound on a valuation, not a lower bound on `|D|`; it cannot help the archimedean squeeze.
It may nonetheless be directly useful to the user's `D | c` divisibility questions.

### Cited Findings
- **Bugeaud–Laurent**, *Minoration effective de la distance p-adique entre puissances de nombres algébriques*,
  J. Number Theory **61** (1996), 311–342 — cited as [6] in [Bajpai–Bennett](https://arxiv.org/abs/2308.05162).
  Their sharper two-logarithm version is Y. Bugeaud, *Linear forms in two m-adic logarithms and applications to
  Diophantine problems*, Compositio Math. (2002) — [Cambridge](https://resolve.cambridge.org/core/journals/compositio-mathematica/article/linear-forms-in-two-madic-logarithms-and-applications-to-diophantine-problems/C29F69887B6E1FDAFA5557110BBA8433);
  described there as "the best known result for two logarithms", "a sharp upper bound for the p-adic valuation of a
  linear form in two algebraic numbers" (search-level characterisation of the abstract).
- **Explicit statement as used (Bajpai–Bennett Prop. 4.2, "a slightly simplified version of Theorem 2 of
  Bugeaud"):** let `p` be prime, `x₁/y₁, x₂/y₂` nonzero rationals, `g` the least positive integer with
  `ν_p((x₁/y₁)^g − 1) > 0` and `ν_p((x₂/y₂)^g − 1) > 0`, and `E` real with `ν_p((x₁/y₁)^g − 1) ≥ E > 1/(p−1)`.
  With `Λ = (x₁/y₁)^{b₁} − (x₂/y₂)^{b₂}`, `b′ = b₁/log A₂ + b₂/log A₁`,
  `log A_i ≥ max{log|x_i|, log|y_i|, E log p}`:
  **`ν_p(Λ) ≤ 36.1 g E³ (log p)⁴ (max{log b′ + log(E log p) + 0.4, 6E log p, 5})² log A₁ log A₂`**
  if `p` odd or (`p = 2` and `ν₂(x₂/y₂ − 1) ≥ 2`); and for `p = 2` with `ν₂(x₂/y₂ − 1) ≤ 1`,
  **`ν₂(Λ) ≤ 208 (max{log b′ + 0.04, 10})² log A₁ log A₂`**
  — [Bajpai–Bennett, arXiv:2308.05162, Prop. 4.2](https://arxiv.org/abs/2308.05162).
- **Yu Kunrui (1998)**, *p-adic logarithmic forms and group varieties I*, J. reine angew. Math. **502** (1998),
  29–92, as quoted by Bajpai–Bennett (Theorem 5), general `n`: with `B ≥ max{|b₁|,…,|b_n|, 3}`,
  `A_j = max{h(α_j), log p}`, and `Λ = α₁^{b₁}···α_n^{b_n} − 1 ≠ 0`,
  `ord_p(Λ) < 12 (6(n+1)D/√log p)^{2(n+1)} (p^D − 1) log(e⁵ n D) A₁···A_n log B`
  — [arXiv:2308.05162, Thm. 5](https://arxiv.org/abs/2308.05162).

### Inferences
- **Specialization to `D = 2^S − 3^R` (my computation, from Prop. 4.2).** Take `x₁/y₁ = 2`, `x₂/y₂ = 3`,
  `b₁ = S`, `b₂ = R`. For `p ≥ 5`, `g = lcm(ord_p 2, ord_p 3) | p−1`, generically `E = 1`, `log A₁ = log A₂ = log p`
  for `p ≥ 5`. Then `ν_p(2^S − 3^R) ≤ 36.1 g (log p)⁶ (max{log b′ + log log p + 0.4, 6 log p, 5})²`.
  Worked example `p = 5` (`ord₅ 2 = ord₅ 3 = 4`, so `g = 4`, `log 5 = 1.609`):
  `36.1·4·(1.609)⁴·(1.609)²·(max{log b′ + 0.875, 9.66})² ≈ 2.5·10³·(…)²`. With `R ≈ 10¹¹`, `b′ ≈ 2.6R/1.609`,
  `log b′ ≈ 26.3`, giving `ν₅(D) ≲ 1.8·10⁶`, i.e. `5^{ν₅(D)} ≲ 10^{1.3·10⁶}`.
- **Consequence that matters:** `log₂ D ≈ S`, so for cycle-scale `S ∼ 10¹¹` the whole p-part at any fixed small
  prime is a vanishingly small fraction (`~10⁻⁵`) of `D`. **For every fixed prime `p`,
  `v_p(2^S − 3^R) = O_p(log² R)` while `log D ≈ S ≈ 1.585 R`.** Hence `D` cannot be smooth, and cannot be a near-power
  of a fixed small prime: its factorisation must involve primes growing with `R`. This is a genuine, explicit,
  *unconditional* structural constraint on `D` that the user's `D | c` work could use directly.
- **What it cannot do:** `|2^S − 3^R|_p ≥ p^{−O(log² R)}` is a statement about the p-adic size; the archimedean
  squeeze needs `|2^S − 3^R|` (ordinary absolute value) to be large, and the p-adic bound is silent on that. There is
  no product-formula route from the p-adic bound to the archimedean one for a two-term difference.

### Gaps
- Bugeaud's Compositio paper and Bugeaud–Laurent 1996 were not read in primary form; Prop. 4.2 is Bajpai–Bennett's
  "slightly simplified" restatement (their own text even has an unresolved `??` reference at that point), so the
  constants 36.1 and 208 should be re-checked against Bugeaud's Theorem 2 before being used in print.
- I did not find any paper that applies the p-adic bound specifically to `|2^S − 3^R|_p` in the Collatz context.

---

## Q7. Quantifying: how the Collatz cycle-length bound moves with the measure m

### Takeaway
With `ε = S − R log₂3` and the squeeze `x_min ≤ R/(3 ε ln 2)` against `x_min > X₀`, a measure
`|log₂3 − S/R| > c·R^{−m}` yields `R > (3 c ln 2 · X₀)^{1/m}`. The bound is therefore `X₀^{1/m}` — exponentially
sensitive to `m` and only polynomially sensitive to `X₀`. Going from `m = 8.616` to `m = 2` moves the cycle bound
from `R ≳ 2.6·10²` to `R ≳ 2.5·10¹⁰`. Baker/Laurent-type bounds (exponent `≈ 19.7 log R`, not fixed) give
`R ≳ 1.6` — nothing.

### Cited Findings
(The inputs are cited above: squeeze form from the user's brief; `X₀ = 2⁶⁸` from the brief and `X₀ = 695·2⁶⁰` from
[Hercher Def. 4](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf); `m = 8.616` from
[Zudilin §3.4](https://arxiv.org/abs/math/0404523v2); `m = 7.616` from the
[Math. Comp. 72 (2003)](https://www.ams.org/journals/mcom/2003-72-242/S0025-5718-02-01442-4/) snippet;
`19.8 log²β` from [Bajpai–Bennett Prop. 4.3](https://arxiv.org/abs/2308.05162);
`K > 7.20·10¹⁰` from [Hercher Cor. 24](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf).)

### Inferences
**Derivation.** `ε = R·|log₂3 − S/R| > c R^{1−m}`. A cycle forces `R/(3 ε ln 2) > X₀`, i.e.
`ε < R/(3 ln 2 · X₀)`. Combining: `c R^{1−m} < R/(3 ln 2 X₀)`, so `R^m > 3 c ln 2 X₀`, i.e.

> **`R > (3 c ln 2 · X₀)^{1/m}`.**

With `c = 1` (I take `c = 1` throughout; a genuine effective constant `c < 1` shifts the table slightly):

| measure `m` | source | `R >` with `X₀ = 2⁶⁸` | `R >` with `X₀ = 695·2⁶⁰` |
|---|---|---|---|
| `≈ 19.7 log R` (not fixed) | LMN 1995 / Laurent 2008 | **≈ 1.6** (i.e. nothing) | ≈ 1.6 |
| 8.616 | Rhin 1987, μ(log₂3) | 2.59·10² | 2.90·10² |
| 7.616 | Rhin 1987, lin. indep. measure | 5.36·10² | 6.12·10² |
| 5.1163 | (hypothetical, by analogy with μ(log 3) 2014) | 1.16·10⁴ | 1.41·10⁴ |
| 4 | hypothetical | 1.57·10⁵ | 2.02·10⁵ |
| 3 | hypothetical | 8.50·10⁶ | 1.19·10⁷ |
| 2.5 | hypothetical | 2.07·10⁸ | 3.08·10⁸ |
| 2 (conjectured truth) | — | 2.48·10¹⁰ | 4.08·10¹⁰ |

(`3 ln 2 · 2⁶⁸ = 6.137·10²⁰`; `3 ln 2 · 695·2⁶⁰ = 1.666·10²¹`.)

**Why Baker gives nothing.** With `log Λ ≥ −17.9(log R + 1.1)² log 3`, the contradiction condition becomes
`19.66(log R + 1.1)² + log R > log(3 ln 2 X₀) = 47.87`. Evaluating: `log R = 0 → 23.79`; `0.2 → 33.43`;
`0.4 → 44.63`; `0.5 → 50.83`. So the condition already holds at `R ≈ e^{0.45} ≈ 1.57`, i.e. the two-logarithm bound
is consistent with cycles of every length `R ≥ 2`. Improving 17.9 to 24.34 or to 1 would move this threshold
negligibly, because the obstruction is the `log²R` shape, not the constant.

**Reality check against the literature.** The `m = 2` row (`4.08·10¹⁰`) is within a factor 2 of Hercher's actual
unconditional `K > 7.20·10¹⁰`, obtained purely from computed partial quotients. That is the expected agreement: the
CF computation *is* an `m = 2` power bound on the computed range, with the constant `c ≈ 1/(a_max + 2)` and a
sharper squeeze than the crude `R/(3ε ln 2)`. So the continued-fraction route has already extracted essentially all
of what a perfect `μ(log₂3) = 2` would give, for `R` up to the computed range.

**Strategic consequences.**
- `R ∝ X₀^{1/m}`: doubling `X₀` multiplies the bound by `2^{1/m}` — for `m = 8.616` that is a factor 1.083. This is
  the arithmetic behind Simons–de Weger's "not before 2419" remarks.
- `R ∝ X₀^{1/m}` in `m`: halving `m` roughly squares the bound. Measure improvements are worth vastly more than
  computation.
- Even a *proved, effective* `μ(log₂3) = 2` would only reproduce the current `≈ 10¹⁰`–`10¹¹` bound as a theorem for
  all `R`, not improve it. **To exclude cycles entirely one needs something other than a measure**: the measure
  route is structurally capped at `R ≳ √X₀`, and `X₀` grows only with computation.
- Corollary for the user's framing: the claim that "the only applicable machinery is the one depending solely on the
  number of logarithms" is, on these numbers, the claim that *no applicable machinery exists*. The quantity that
  does the work for 2 and 3 is not the count of logarithms but the specific Padé/CF arithmetic of the pair.

### Gaps
- The squeeze constant `R/(3 ε ln 2)` was taken from the brief and not independently verified against Eliahou or
  Simons–de Weger; a different constant changes the table only by a multiplicative factor inside `(·)^{1/m}`, i.e.
  negligibly for large `m`.
- Rhin's effective threshold `H₀` and constant `c` are unknown to me (see Q3 Gaps), so the `m = 8.616` and
  `m = 7.616` rows are "shape" figures: they would need Rhin's `H₀` to be a genuine theorem for all `R`.
