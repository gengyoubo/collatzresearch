# Algebraic and modular invariants for Collatz-type maps, and the known barriers

Notation used throughout: T(x) = x/2 (x even), (3x+1)/2 (x odd), extended to the 2-adic integers Z_2. A parity word w in {0,1}^S with R ones gives T^S(x) = (3^R x + c(w))/2^S, the cycle point x_w = c(w)/(2^S - 3^R), and an integer cycle iff (2^S - 3^R) | c(w). T_d(x) = (3x+d)/2 or x/2 is the "3x+d" map.

## Q1. Modular invariants: Collatz mod 2^k, mod 3^k, mod p; modular graphs and permutations

### Takeaway
Mod 2^k the Collatz map carries no information at all: its residue graph is a binary De Bruijn graph and every parity word of length k occurs in exactly one class mod 2^k, so no mod-2^k invariant can exclude any parity word. For other moduli the graphs have a structured but cycle-irrelevant algebra (determinants via ord_d(3)), and the authors themselves say they see no route to the conjecture.

### Cited Findings
- Laarhoven and de Weger, "The Collatz conjecture and De Bruijn graphs", Indagationes Math. 24(4) (2013) 971-983: for moduli 2^k the graph of T acting on congruence classes is isomorphic to the binary De Bruijn graph; the isomorphism extends to Z_2, where it is the conjugacy map of Bernstein and Lagarias; analogous 2-adic and p-adic De Bruijn results hold for generalized 3n+1 functions — [arXiv:1209.3495](https://arxiv.org/abs/1209.3495v1)
- Karras and de Weger, "Determinants of modular Collatz graphs and variants" (arXiv 21 Jan 2026): G_N has vertices Z/N, edge n -> t if some v ≡ n has T(v) ≡ t (mod N); out-degree 2. For even N, det C_N = 0, rank N/2, and P_N(x) = x^{N-N0} P_{N0}(x) for N = 2^k N0. For odd N = 3^h N0 (3 ∤ N0), det C_N = 0 if some k_p = ord_p(3) is even, otherwise ±2^{K_N} with K_N = Σ_{d|N0} φ(d)/k_d, sign set by N mod 8; proof via permutation cycles and the Lerch–Zolotarev sign lemma. Analogues for pn+q (Thm 3) and Conway's amusical permutation (Thm 4). They retract the 2013 remark that non-2-power graphs "seem to be unstructured", and state "we fail to see how they could help in proving the Collatz conjecture" — [arXiv:2601.15463](https://arxiv.org/html/2601.15463v1)
- Bernstein–Lagarias (1996), "The 3x+1 conjugacy map", Canad. J. Math 48: Φ mod 2^n is a permutation of Z/2^n of order 2^{n-4} (n ≥ 6); Φ has odd fixed points -1 and 1/3 and a 2-cycle {1, -1/3}, inherited by every Φ mod 2^n; empirically about 2n fixed points mod 2^n; heuristic that -1, 1/3 are the only odd fixed points (open) — [Lagarias annotated bibliography I, arXiv math/0309224](https://arxiv.org/pdf/math/0309224)
- Matthews–Watts (1984, 1985), Buttsworth–Matthews (1990), Matthews (1992): for generalized maps T(x) = (m_i x - r_i)/d on x ≡ i (mod d), T extends to Z_d and is strongly mixing (ergodic) on Z_d; almost all d-adic trajectories equidistribute mod d^k; the Markov matrices on residues mod m and the "ergodic sets" mod m (which link into finitely many projective systems giving T-invariant measures on the profinite integers) are the systematic residue-class invariants — [Lagarias bibliography I](https://arxiv.org/pdf/math/0309224)
- Lagarias (1985) survey states that the 3x+1 map on Z_2 is conjugate to the shift, which is the formal reason every finite parity word is realized by exactly one class mod 2^S — [Lagarias bibliography II, entry on Q_3/Q_∞](https://arxiv.org/pdf/math/0608208)

### Inferences
- Since T mod 2^k is (conjugate to) the full shift on words of length k, any invariant that is a function of residues mod 2^k of cycle elements is a function of the parity word only, and every word is realized; so a mod-2^k argument can never exclude a word by itself — it has to be combined with the archimedean size condition or with divisibility by 2^S - 3^R.
- Mod-3 facts are elementary but real constraints on cycles: a multiple of 3 cannot be (3y+1)/2, so in a cycle its predecessor would be 2x, again divisible by 3, forcing an all-even cycle, impossible; hence nontrivial cycles avoid 0 mod 3. This kind of residue obstruction holds equally for 3x+q cycles coprime to 3 and so cannot separate q = 1 from q = 5, 7, 13.
- The Karras–de Weger determinant data depend only on ord_d(3) and N mod 8, i.e. on the multiplicative structure of 3 mod N; nothing in them sees which parity words close up into integer cycles.

### Gaps
- I did not find a paper that extracts from G_N (N not a 2-power) a quantity conserved along integer cycles; the 2026 paper explicitly disclaims applications.
- The full text of Laarhoven–de Weger 2013 was not read; details beyond abstract-level claims are from the 2026 follow-up and the abstract.

## Q2. Conway (1972), Kurtz–Simon (2007) and related undecidability: what they do and do not imply

### Takeaway
Undecidability is a statement about uniform algorithms over an infinite family of maps; it rules out a single computable "invariant" that correctly certifies convergence for every generalized Collatz map, but says nothing about one fixed map such as 3x+1 (for which the answer is a constant). Kurtz himself stresses that Π^0_2-completeness "gives very little information" about 3n+1.

### Cited Findings
- Conway (1972), "Unpredictable iterations": for maps g(n) = a_j n on n ≡ j (mod N) (rational a_j), for any partial recursive f there is g with 2^{f(n)} = g^k(2^n) for the least k reaching a power of 2; so there is no decision procedure for "does the orbit of 2^n reach another power of 2 / reach 1". Computation is encoded in exponents of a fixed finite set of primes (Minsky machine) — [Lagarias bibliography I](https://arxiv.org/pdf/math/0309224)
- Kurtz–Simon (2007), "The undecidability of the generalized Collatz problem", TAMC 2007, LNCS 4484, 542–553: generalized Collatz functions g(x) = a_i x + b_i on x ≡ i (mod m). Theorem 1: from an index e one computes g_e with M_e total iff every x ≥ 1 reaches 1 under g_e. Theorem 2: the Generalized Collatz Problem (decide, given g, whether all x reach 1) is Π^0_2-complete. Conference paper without detailed proofs — [Lagarias bibliography II, entry 52](https://arxiv.org/pdf/math/0608208); [researchr](https://researchr.org/publication/KurtzS07)
- Kurtz (Usenet comp.theory): totality for generalized Collatz functions is equivalent to Turing-machine totality, "Π_2 complete (with respect to 1-reductions)"; this "gives very little information about how difficult the original 3n+1 problem is", since a Π_2-complete set "necessarily contains both easy & hard problems" — [Kurtz post](https://utzoo.superglobalmegacorp.com/usenet/b181/comp/theory/1085.txt)
- Lehtonen (2008), "Two undecidable versions of Collatz's problems", TCS 407: (i) a map f(x) = 3x+t on recursive sets A_t (t = -9..9) partitioning the odd numbers, x/2 on evens, for which "does x reach 1" is undecidable; (ii) a recursive bijection of N of Collatz-permutation type for which "is n in a finite cycle" is undecidable — [Lagarias bibliography II, entry 57](https://arxiv.org/pdf/math/0608208)
- Dhiman–Pandey (arXiv Jan 2026, rev. June 2026), "Logical undefinability of the generalized Collatz transition relation in Büchi arithmetic": for odd prime q and odd d, the arbitrary-step transition relation of T_{q,d} is not first-order definable in base-2 Büchi arithmetic (else the powers of q would be, contradicting Cobham–Semënov); hence no finite automaton on base-2 input recognizes the reachability relation — [arXiv:2601.12772](https://arxiv.org/abs/2601.12772)
- A STACS 2013 paper (Dagstuhl LIPIcs) on mortality of iterated piecewise-affine integer maps reports undecidability (Π^0_2-completeness) beginning in dimension two — [LIPIcs STACS 2013.514](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2013.514)
- Belaga (1998) discusses, pro and con, the possibility that 3x+1 is itself undecidable (expository) — [Lagarias bibliography I](https://arxiv.org/pdf/math/0309224)

### Inferences
- Precise consequence for "invariants built only from generating rules": suppose a procedure takes the finite description (modulus m, coefficients a_i, b_i) and computes an invariant whose verification certifies "no nontrivial cycles and no divergence". If it were sound and complete for the whole class, Π^0_2 problems would become decidable. So any such rule-level method must be incomplete: there are generalized maps where it gives no verdict. It does not show that it fails on 3x+1.
- Undecidability concerns convergence/totality. The "no nontrivial cycles" part alone is Σ^0_1-refutable (a cycle is a finite witness), and for a fixed number of odd steps R the cycle question for 3x+q is a finite computation (Belaga–Mignotte bounds below). The hard part is uniformity in R, not decidability.
- The Dhiman–Pandey result means that invariants computable by finite automata on binary expansions (regular-language invariants of parity words that track actual integer values) cannot express multi-step reachability; word-combinatorial invariants of the parity word itself (rotation class, balance) remain possible but they lose the value information.

### Gaps
- The STACS 2013 author attribution and exact theorem were not fetched (I believe it is A. M. Ben-Amram, "Mortality of iterated piecewise affine functions over the integers", but did not verify).
- No paper found proving that "no nontrivial cycles" is undecidable for some explicit 3x+q-shaped family with only two residue classes; Lehtonen's construction needs many residue classes (recursive sets A_t).

## Q3. 2-adic / 3-adic conjugacies, functional equations, generating functions, (p,q)-adic analysis

### Takeaway
The 2-adic conjugacy Φ, the Berg–Meinardus functional equations and Siegel's (p,q)-adic "numen" give exact reformulations (cycle iff rational/value condition), and produce a few genuine 3x+1-specific statements (Monks–Yazinski: {1,2} is the only self-conjugate integer cycle). None yields a conserved quantity that excludes general cycles; Opfer's 2011 claimed proof via Berg–Meinardus was withdrawn after flaws were found.

### Cited Findings
- Bernstein (1994): Φ(Σ 2^{d_j}) = -Σ 3^{-(j+1)} 2^{d_j} is a homeomorphism of Z_2 with Φ^{-1}∘T∘Φ = shift; 3x+1 conjecture ⇔ Z^+ ⊆ Φ((1/3)Z); Q_∞ = Φ^{-1} is nowhere differentiable (Müller 1991); Q ∩ Z_2 ⊆ Q_∞(Q ∩ Z_2) — [Lagarias bibliography I, entry 22](https://arxiv.org/pdf/math/0309224)
- Akin (2004) generalizes: for odd rational a, T_a(x) = (ax+1)/2 or x/2 has a conjugacy Q_a; "Rationality Conjecture" (Q_a maps rationals with odd denominator to rationals) true for a = ±1, false for non-integer a, open for other odd integers — [Lagarias bibliography II](https://arxiv.org/pdf/math/0608208)
- Monks–Yazinski (2004), "The autoconjugacy of the 3x+1 function", Discrete Math 275: Aut(T) on Z_2 = {id, Ω}, Ω = Φ∘V∘Φ^{-1}, V(x) = -1-x (bit complement of the parity word). Autoconjugacy Conjecture Ω(Q_odd) ⊆ Q_odd is equivalent to no rational with odd denominator having a divergent orbit. A cycle C with Ω(C) = C is "self-conjugate"; {1,2} is the only self-conjugate integer cycle, and all self-conjugate cycles are positive rationals — [Lagarias bibliography II, entry 77](https://arxiv.org/pdf/math/0608208)
- Monks (2002), "3X+1 minus the +": via a FRACTRAN encoding, derives an identity for any integer 3x+1 cycle: the sum of its even elements equals the sum of its odd elements plus the number of odd elements (also derivable directly) — [Lagarias bibliography II, entry 76](https://arxiv.org/pdf/math/0608208)
- Kraft–Monks (2010) and Maria Monks (2009): conjugating continuous shift endomorphisms (block maps, e.g. the "discrete derivative" 00,11→0; 01,10→1) by Φ gives a family of maps H_f commuting-type relations with T — [Lagarias bibliography II, entries 50, 79](https://arxiv.org/pdf/math/0608208)
- Berg–Meinardus (1994, 1995): generating functions f_m(z) = Σ_n T^m(n) z^n are rational, p_m(z)/(1 - z^{2^m})^2; the bivariate F(z,w) satisfies a functional equation with cube roots of unity, uniquely determining it; 3x+1 conjecture ⇔ "the only analytic solutions in |z|<1 of h(z^3) = h(z^6) + (1/3z) Σ_j ω^j h(ω^j z^2) are c0 + c1 z/(1-z)"; entire solutions are constants (1995); system split into h(z)+h(-z) = 2h(z^2) and a second equation, transformed to φ(3ξ)+φ(3ξ+3/2) = φ(2ξ)+φ(2ξ+1)+φ(2ξ+2) — [Lagarias bibliography I, entries 20–21](https://arxiv.org/pdf/math/0309224)
- Opfer (2011, Hamburger Beiträge zur Angewandten Mathematik): claimed the conjecture follows if the only simultaneous solutions of the two Berg–Meinardus equations form the 2-dimensional space; the claim was announced, then "It now appears that the proof has flaws" and the paper was withdrawn — [Bailey/Borwein blog](https://experimentalmath.info/blog/?p=1321); [i-programmer](https://www.i-programmer.info/news/112-theory/2525-collatz-conjecture-proved.html); Opfer's draft notes that a nonconstant holomorphic kernel element must have a singularity, and leaves open whether such a singularity must exist — [draft copy](https://www.scribd.com/doc/80908436/conjectura-de-collatz)
- Siegel, (p,q)-adic analysis: Part I (arXiv:2007.15936) builds a "numen" χ_q: Z_2 → Z_q for T_q toy models with a Correspondence Principle linking periodic points to values of χ_q — [arXiv:2007.15936](https://arxiv.org/abs/2007.15936v3); Part I.5 recasts the weak Collatz conjecture as a contour integral using functional equations like χ_q(2z) = χ_q(z)/2 — [arXiv:2111.07883](https://arxiv.org/pdf/2111.07883v2); PhD thesis (Dec 2024, 467 pp.): nonzero integer x is periodic for H iff x = χ_H(z) for a rational p-adic z that is not a nonnegative integer; via a (p,q)-adic Wiener Tauberian theorem this becomes a density question for translates of the Fourier transform of χ_H − x. It is a reformulation; no cycle is excluded — [arXiv:2412.02902](https://arxiv.org/abs/2412.02902); Jan 2026 manual on "Hydra maps and numens" (definitions changed from earlier papers) — [arXiv:2601.17030](https://arxiv.org/abs/2601.17030)
- Functional equations for Collatz-type maps on rings of integers of number fields (Siegel) — [arXiv:2111.07882](https://arxiv.org/pdf/2111.07882)

### Inferences
- Siegel's characterization "x periodic iff x = χ_H(z), z rational non-integer in Z_p" is exactly the cycle-point formula x_w = c(w)/(2^S - 3^R) with z the 2-adic integer whose expansion is the periodic word w^∞; the numen is c(w)/(2^S - 3^R) extended continuously. It is rotation-covariant (rotating w moves to another point of the same cycle), not invariant.
- Monks' identity (Σ even = Σ odd + #odd) is a genuine conserved quantity on cycles, but its analogue holds for every 3x+q cycle (with q·#odd), because it is just Σ_{cycle} (T(x) − x) = 0 rewritten. Any identity of the form "Σ over the cycle of (F(T x) − F(x)) = 0" is automatically conserved and automatically true for all 3x+q cycles, so it cannot separate q = 1.
- Monks–Yazinski's self-conjugacy is the one clean example of a symmetry of parity words (complementation, conjugated by Φ) that is specific to 3x+1 and yields an exclusion, but only for cycles invariant under that symmetry.

### Gaps
- I did not find a primary source identifying the exact step that failed in Opfer's 2011 argument; the location "existence of a singularity of kernel elements" is suggested by the draft but not confirmed by a referee report or retraction note.
- Whether Akin's Rationality Conjecture is open for a = 3 specifically (it is equivalent to statements about rational periodic orbits) was not checked beyond the bibliography text.

## Q4. Tao (2019/2022): what parity-sequence structure is used, and why it says nothing about cycles

### Takeaway
Tao uses that the 2-adic valuations a_i of 3N+1 along Syracuse orbits are approximately i.i.d. geometric (P(a) = 2^{-a}) and that the induced "Syracuse random variable" Σ 3^{n-i} 2^{-(a_1+...+a_i)} mod 3^n stabilizes in total variation (a 3-adic fine-mixing statement proved via characteristic-function bounds). This is an almost-all (logarithmic density) statement; cycles and divergent orbits form a density-zero set invisible to it.

### Cited Findings
- Tao, "Almost all orbits of the Collatz map attain almost bounded values", Forum Math. Pi 10 (2022) e12: for any f → ∞, Col_min(N) < f(N) for almost all N in logarithmic density (improving Korec's N^θ, θ > log 3/log 4); proof via an approximate transport property for a first-passage variable of the Syracuse iteration, from high-frequency bounds on the characteristic function of a skew random walk on 3-adic cyclic groups, analyzed through a two-dimensional renewal process and unions of triangles — [arXiv:1909.03562](https://arxiv.org/abs/1909.03562)
- Remark 1.4: whether Col_min(N) ≤ C0 for almost all N is likely almost as hard as the full conjecture; a later version adds Remark 5.1 that almost all numbers lie outside periodic orbits (not read in full) — [arXiv:1909.03562 v5 listing](https://arxiv.org/abs/1909.03562v5)
- Tao's blog (2019): a_i geometric with mean 2, making Syr(N) ≡ 2 mod 3 twice as likely as ≡ 1; Syrac(Z/3^n) is built from i.i.d. geometric variables as a sum of powers of 3 times powers of 2; key estimate is total-variation stabilization in n, heuristically because the tuple has entropy n log 4 > n log 3; the full conjecture is "basically at least as difficult as Baker's theorem"; establishing it for all N "remains out of reach of current techniques" — [Tao blog 2019](https://terrytao.wordpress.com/2019/09/10/almost-all-collatz-orbits-attain-almost-bounded-values/)
- Gonçalves, Greenfield, Madrid extend Tao's theorem to generalized Collatz-like maps under conditions on p, q — [arXiv:2111.06170](https://arxiv.org/pdf/2111.06170)
- Tao, "The Collatz conjecture, Littlewood–Offord theory, and powers of 2 and 3" (blog, 2011): nontrivial cycle ⇔ (2^{a_{k+1}} − 3^k) n = Σ 3^{k−i} 2^{a_i} for odd n > 1; heuristic probability 1/q that q | S, giving a convergent sum (terms ≈ 0.9659^a); Baker gives q ≫ 2^a/a^C; conditional Proposition 6 (weak conjecture ⇒ 2^a − 3^k ≫ k via a parallelepiped in Z/q avoiding 0) and sketched Prop. 7 ((1+ε)^k via Riesz products/Bohr sets). Barrier: Littlewood–Offord shows S is equidistributed mod q but "does not directly give any way to prevent" S ≡ 0; Tao knows "no way to get a nontrivial separation property between powers of" 2 and 3 other than transcendence theory; any proof "must either use existing results in transcendence theory" or new ones — [Tao blog 2011](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/)

### Inferences
- Since 3x+5, 3x+7, 3x+13 have cycles while statistical (density) results of Tao type extend to generalized maps, any purely probabilistic/equidistribution property of parity sequences is compatible with cycles; it cannot exclude them.
- Tao's 2011 analysis is the precise form of the user's question: the only q-sensitive input is whether D = 2^S − 3^R divides c(w); equidistribution of c(w) mod D over words (Littlewood–Offord) is exactly what one expects for every D, so it gives the heuristic count, not an exclusion.

### Gaps
- Remark 5.1 of Tao's paper was not read in full.

## Q5. Residue-class counting: Krasikov, Applegate–Lagarias, Krasikov–Lagarias difference inequalities

### Takeaway
Difference inequalities mod 3^k bound from below how many n ≤ x reach a given a (≥ x^{0.84}); they concern the inverse tree, not cycles, and do not yield a cycle invariant.

### Cited Findings
- Krasikov (1989): for a ≢ 0 mod 3, #{n ≤ x : some T^k(n) = a} ≥ x^{3/7}; for each k a system of difference inequalities built from information mod 3^k — [Lagarias bibliography I, entry 105](https://arxiv.org/pdf/math/0309224)
- Applegate–Lagarias (1995b): nonlinear programming to extract bounds; Krasikov–Lagarias (2003), Acta Arith. 109: nonlinear programs from the mod-3^k inequalities, expected optimal for the method; k = 11 gives π_a(x) > x^{0.841}; the hoped-for x^{1−ε} not yet realized — [Lagarias bibliography II, entry 51](https://arxiv.org/pdf/math/0608208)
- Wirsching's predecessor-density work (1993–1998) uses uniform distribution in Z_3^* — [Lagarias bibliography I, entries 182–187](https://arxiv.org/pdf/math/0309224)

### Inferences
- These are counting statements about the backward tree from a; a nontrivial cycle is a separate tree component and would not affect lower bounds for π_1(x), so the method is structurally blind to cycles.

### Gaps
- No work found that turns mod-3^k inequalities into cycle exclusions.

## Q6. Meta-results / folklore barriers: what is specific to 3x+1

### Takeaway
Every parity word is a rational 3x+1 cycle and an integer cycle of some 3x+k map (Lagarias 1990), and 3x+d maps genuinely have many cycles (Belaga–Mignotte tables). Therefore any argument that uses only the combinatorics of parity words (concatenation, rotation, swaps) plus properties shared by all 3x+d maps cannot exclude nontrivial 3x+1 cycles. The proven exclusions (Steiner, Simons–de Weger, Hercher; Eliahou) all use size information on 2^S − 3^R from transcendence theory (Baker) plus computational verification, and only for bounded numbers of blocks m.

### Cited Findings
- Lagarias (1990), "The set of rational cycles for the 3x+1 problem", Acta Arith. 56, 33–53: studies integer cycles of T_k with gcd(x,k) = 1, k ≡ ±1 mod 6, corresponding to rational cycles x/k of T; conjectures every T_k has such a cycle; infinitely many k have ≥ k^{1−ε} cycles of period ≤ log k, infinitely many have none of period < k^{1/3}; C(k, 1.01k) ≤ 5k(log k)^5 — [Lagarias bibliography I, entry 108](https://arxiv.org/pdf/math/0309224)
- Belaga–Mignotte (1999), "Embedding the 3x+1 conjecture in a 3x+d context", Exp. Math. 7: at most d k^c periodic orbits containing at most k odd integers, c effective (Baker–Wüstholz) — [Lagarias bibliography I, entry 18](https://arxiv.org/pdf/math/0309224)
- Belaga (2003), Acta Arith. 106: for any 3x+d cycle with length l and k odd elements, min element ≤ d/(2^{l/k} − 3), hence log_2 3 < l/k ≤ log_2(d+3); number of cycles with k odd elements ≤ d k^{c0} (c0 = 32 admissible) — [Lagarias bibliography II, entry 11](https://arxiv.org/pdf/math/0608208)
- Belaga–Mignotte (2006): tables of primitive cycles of 3x+d for 1 < d < 20000, and factorizations of 2^l − 3^k for l ≤ 114; such D give 3x+D problems with many primitive cycles — [Lagarias bibliography II, entries 13–14](https://arxiv.org/pdf/math/0608208)
- 3x+5 has at least the cycles {1,8,4,2} and {5,20,10,5}, multiples of 5 staying multiples of 5 — [Lagarias bibliography I, entry 19](https://arxiv.org/pdf/math/0309224)
- Simons (2008), "Exotic Collatz cycles": for px+q, p ≥ 5, modulo a conjecture, for each p some q has arbitrarily many cycles; Simons (2008) gives non-existence criteria for m-cycles of 3x+q, px+1 noting such problems may have m-cycles for small m — [Lagarias bibliography II, entries 96–97](https://arxiv.org/pdf/math/0608208)
- Cycle exclusions via transcendence: Steiner (1978) no nontrivial 1-cycles; Simons (2005) no 2-cycles; Simons–de Weger m ≤ 68, extended toward m ≤ 73 — [Lagarias bibliography II, entries 94–98](https://arxiv.org/pdf/math/0608208); Hercher, no m-cycles for m ≤ 91 — [arXiv:2201.00406](https://arxiv.org/abs/2201.00406v3); Eliahou (1993): any nontrivial cycle has period p = 301994A + 17087915B + 85137581C (from continued fractions of log_2 3 and verification below 2^40), so length ≥ 17087915 — [Lagarias bibliography I, entry 53](https://arxiv.org/pdf/math/0309224)
- Applegate–Lagarias (2006): the "weak 3x+1 conjecture" (Farkas) — the multiplicative semigroup generated by (2n+1)/(3n+2) and 2 contains all positive integers — is proved; it is the multiplicative shadow of the inverse map — [Lagarias bibliography II, entry 9](https://arxiv.org/pdf/math/0608208)
- Misiurewicz–Rodrigues (2005): x/2 and (3x+1)/2 generate a free semigroup; orbits dense in (0,∞); the generated group (maps x ↦ 2^k 3^l x + m/(2^i 3^j)) is not free — [Lagarias bibliography II, entry 75](https://arxiv.org/pdf/math/0608208)

### Inferences
- Uniformity barrier (direct consequence of the user's background): if I(w) is any function of the word alone (rotation-invariant, concatenation-additive, swap-invariant, or not), then for every w there is q (= D/gcd(c,D)) whose map has w as an integer cycle. So "I(w) = value forbidden for cycles" can only work if it uses the specific numbers c(w) mod D(w) — i.e. the 3x+1 arithmetic of 2^S − 3^R and the integer c(w) — not merely the generating rules. In particular a conserved quantity under concatenation/rotation/swap that is defined for all words cannot distinguish 3x+1 cycles from 3x+5/7/13 cycles unless it encodes q.
- The free-semigroup fact means there are no relations among the generators x/2, (3x+1)/2 that a "local swap" could exploit at the level of affine maps; swapping adjacent letters changes c(w) by a computable amount (c is additive-like under concatenation: c(uv) = 3^{R(v)} c(u) + 2^{S(u)} c(v) in one convention), and this explicit cocycle is the natural "generating-rule invariant" — its residue mod D is the only cycle-relevant quantity.
- What is 3x+1-specific and has been used: (1) the 1-cycle-type size bounds (Belaga: minimum element ≤ d/(2^{l/k} − 3), which for d = 1 is tiny), (2) Baker-type lower bounds on |2^S − 3^R|, (3) the verified range of convergence. Every proven cycle exclusion uses (2)+(3).

### Gaps
- I found no published formal theorem stating "any proof valid for all 3x+q fails"; it is folklore implied by the existence of 3x+q cycles (Lagarias 1990; Belaga–Mignotte). Lagarias' book "The Ultimate Challenge" (AMS 2010) was not accessed for his exact wording.

## Q7. 2024–2026 developments (current date Dec 2026)

### Takeaway
Recent work is reformulation and structural (Siegel's thesis and Hydra manual, Karras–de Weger determinants, Büchi-arithmetic undefinability, Christoffel extremality), plus many unrefereed claimed proofs; no accepted resolution of the cycle problem was found.

### Cited Findings
- Siegel PhD thesis (Dec 2024) and Hydra/numen manual (Jan 2026) — [arXiv:2412.02902](https://arxiv.org/abs/2412.02902); [arXiv:2601.17030](https://arxiv.org/abs/2601.17030)
- Karras–de Weger (Jan 2026), determinants of modular Collatz graphs — [arXiv:2601.15463](https://arxiv.org/html/2601.15463v1)
- Dhiman–Pandey (Jan/June 2026), non-definability in base-2 Büchi arithmetic — [arXiv:2601.12772](https://arxiv.org/abs/2601.12772)
- Fernández–Ibáñez (July 2026), "Christoffel words as extremal structures in Collatz dynamics": defines a functional C(d) on parity words giving iterates and characterizing cycles, a rotation action matching cyclic structure, and C_min(d) = minimum over a rotation class; main theorem: Christoffel words are, up to rotation, the unique maximizers of C_min on words of length N with r ones; consequences: restrictions on nontrivial cycles and explicit bounds on the minimum element of an orbit in terms of length and odd proportion — [arXiv:2607.24844](https://arxiv.org/abs/2607.24844)
- Unrefereed claims of cycle non-existence (e.g. Sha, arXiv:2112.12962, repeatedly revised; Zenodo preprints 2025) are not accepted results — [arXiv:2112.12962](https://arxiv.org/abs/2112.12962); [Zenodo 17266036](https://zenodo.org/records/17266036)

### Inferences
- The Christoffel/balanced-word result is the closest published thing to the user's "rotation-invariant arithmetic quantity on parity words": the rotation-class minimum C_min is a rotation invariant, and extremality is attained by balanced (Sturmian/Christoffel) words. It bounds the cycle minimum (size information) but, as a function of the word alone, it is subject to the uniformity barrier of Q6.

### Gaps
- A search summary attributed a "ghost cycle" (unique 2-adic solution of the cycle equation) claim to arXiv:2601.12772; the abstract does not contain it, so it is treated as unsupported.
- I did not systematically scan arXiv 2025–2026 listings; other relevant preprints may exist.
