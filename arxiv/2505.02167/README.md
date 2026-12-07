# A Cubic Composite Test (`arXiv:2505.02167v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, using standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of Pierre Laurent and Paul Underwood, *A Cubic Composite Test* (`arXiv:2505.02167v1`, `main.tex`, dated `2025-05-04`).

## Formalization Notes

- **Section 6 screening implication (lines 125–127)**: The source observes empirically ("more often than not ... There is no known case of this implication for primes $a$ and $n$ to the contrary") that for prime $a = 7 + k(k - 1)$ and prime $n$, $B \equiv 1 \pmod{n, x^3 - ax - a}$ implies $n^{(a - 1)/3} \equiv 1 \pmod a$. Theorem `Papers.arxiv_2505_02167.screening_pow_modEq_one_of_modX_pow_sub_one_eq_one` in `CubicPeriodScreening.lean` proves this implication unconditionally for all prime $a = 7 + k(k - 1)$ and all prime $n$.
- **Section 10 cubic reducibility (line 209)**: Under the standing non-vanishing condition $\gcd(a, n) = 1$ of Section 2 (in particular $a \neq 0$), $a = 8$ is the unique integer for which $x^3 - ax - a$ is reducible over $\mathbb{Q}$ (`Papers.arxiv_2505_02167.not_irreducible_depressedCubic_rat_iff`); over all $a \in \mathbb{Z}$, reducibility holds if and only if $a = 0$ or $a = 8$ (`Papers.arxiv_2505_02167.not_irreducible_depressedCubic_rat_iff_eq_zero_or_eight`).
- **Section 10 Selfridge correspondence (lines 215–218)**: For odd $n$ with $J(5 \mid n) = -1$ ($n \equiv 2, 3 \pmod 5$), base `$-4$` Euler probable primality together with $z^{(n + 1)/2} \equiv J(-1 \mid n) \pmod{n, z^2 + 3z + 1}$ is equivalent (`Papers.arxiv_2505_02167.quadraticTest_iff_fibFrobenius`) to base `2` Fermat probable primality combined with $x^{n + 1} \equiv -1 \pmod{n, x^2 - x - 1}$ (i.e. $n \mid F_{n + 1}$ and $F_n \equiv -1 \pmod n$), which implies Selfridge's condition $2^{n - 1} \equiv 1 \pmod n$ and $n \mid F_{n + 1}$ (`Papers.arxiv_2505_02167.quadraticTest_imp_selfridge`); `n = 323 = 17 \cdot 19` (`Papers.arxiv_2505_02167.composite_witness_323`) satisfies $n \mid F_{n + 1}$ with $F_{323} \equiv 1 \not\equiv -1 \pmod{323}$ and fails both the Frobenius congruence and base-`2` Fermat test.

## Source & Attribution

- **Title**: *A Cubic Composite Test*
- **Author(s)**: Pierre Laurent, Paul Underwood
- **Copyright**: Copyright © 2025 Pierre Laurent, Paul Underwood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02167v1 (`arXiv:2505.02167v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic identities, prime-splitting results, algorithm equivalence and complexity bounds, soundness theorems, and concrete prime/composite witnesses across Sections 1–11 and Appendix I of `main.tex`, with zero `sorry`s and no custom axioms:

- **Sections 1–2 (`ModCubicRing.lean`)**: Modular polynomial quotient rings `ModRing n f := AdjoinRoot (modPoly n f)`, the depressed cubic $f_a = x^3 - ax - a$, the unique quadratic coordinate basis `(ZMod n × ZMod n × ZMod n) ≃ ModRing n (depressedCubic a)`, invertibility of $x$ from $\gcd(a, n) = 1$, modular projections, and the Chinese Remainder isomorphism.
- **Section 3 & Section 10 cubic reducibility (`DiscriminantAndRoots.lean`)**: The parameter family $a(k) = 7 + k(k - 1)$, cubic discriminant $4a^3 - 27a^2 = (a(2k - 1))^2$, Kronecker/Jacobi symbol non-negativity, three distinct real roots via the Intermediate Value Theorem (with boundary sharpness at $a = 27/4$ and $a = 1$), the factorization $f_8 = (x + 2)(x^2 - 2x - 4)$, and the irreducibility classification over $\mathbb{Q}$ and $\mathbb{Z}$.
- **Section 4 (`CompanionAndGcd.lean`)**: Companion matrix $C_a$ of $x^3 - ax - a$, scaled squared companion matrix $-a^{-1} C_a^2$, characteristic polynomial $z^3 + 2z^2 + z + a^{-1}$, the $a = 1/2$ factorization $(z + 2)(z^2 + 1)$, the $\gcd(2a - 1, n)$ bridge, and the composite example $n = 13040299 = 2833 \cdot 4603$ at $a = 69121405197$.
- **Sections 4–6 & Appendix I (`CubicReinforcement.lean`)**: Computable coordinate multiplication and binary exponentiation (`mulCoords`, `powCoords`), the prime congruence $x^{3n} - ax^n - a \equiv 0 \pmod{n, f_a}$, full CRT verification that `n = 13040299` satisfies $x^{3n} - ax^n - a \equiv 0 \pmod{n, f_a}$, the line-by-line Section 5 derivation of $B^2 + B + 1 \equiv -x^2 + x + a$, the algebraic prime dichotomy (`B = 1` vs. reinforcement `(**)` for prime $n \nmid a(2k - 1)$), modulo-`3` properties of `paramA k`, and hypothesis-sharpness counterexamples.
- **Section 6 (`CubicPeriodScreening.lean`)**: Unconditional proof of the Section 6 screening implication $B \equiv 1 \pmod{n, f_a} \implies n^{(a - 1)/3} \equiv 1 \pmod a$ for all primes $a = 7 + k(k - 1)$ and all primes $n$, established via Gauss's cubic Gaussian period equation (`CyclotomicField`), uniqueness of $4a = L^2 + 27 M^2$, conductor-exponent bounds, and Kummer–Dedekind, together with an exact equivalence under $\gcd(a(2k - 1), n) = 1$ and converse sharpness at $(n, k) = (5, 3)$.
- **Sections 7–9 & Appendix I (`CubicTest.lean`)**: Verbatim implementation of Appendix I's `cubicB` algorithm (`cubicBStep`, `cubicBCoords`, `cubicB`) proved equal to $x^{n - 1}$, exact loop operation counts (`6 * Nat.log 2 (n - 1)` multiplications and `3 * Nat.log 2 (n - 1)` modular reductions), single-step and bounded-loop cubic composite tests (`cubicTestStep`, `cubicTestBounded`), unconditional prime/composite soundness theorems, `IsCubicPseudoprime` and Section 8 semiprime family predicates, and verified witnesses (`7`, `11`, `27`, `561`, `1105`, `1729`, `51`, `291`, `393`).
- **Sections 10–11 (`QuadraticTest.lean`)**: Involutive `ZMod n`-algebra equivalence $z \mapsto -(x + 1)$ between $\mathbb{Z}_n[z]/(z^2 + 3z + 1)$ and $\mathbb{Z}_n[x]/(x^2 - x - 1)$, equivalence of base `$-4$` Euler-Jacobi probable primality with base `2` Fermat probable primality, exact characterization of the combined Section 10 test via $2^{n-1} \equiv 1 \pmod n$ and the Fibonacci Frobenius congruence $n \mid F_{n+1} \land F_n \equiv -1 \pmod n$ (implying Selfridge's divisibility test), prime soundness, composite separation witnesses (`323`, `1387`), and Section 11 weakness witnesses (`561`, `35`).

Large-scale external C++ and PARI/GP computational searches summarized in Section 8 and Appendix II (exhaustive checks up to $10^{15}$, Feitsma's tables $< 2^{64}$, Goutier's Carmichael list $< 10^{22}$, and pseudorandom trials) as well as concrete FFT runtime benchmarks (Section 9) lie outside kernel verification; in Lean we verify the exact algebraic predicates, loop operation counts, soundness theorems, and representative prime, Carmichael, and semiprime examples.

## Module Index

| Module | Sections | Content |
|:--- |:--- |:--- |
| [ModCubicRing.lean](Papers/arxiv_2505_02167/ModCubicRing.lean) | Sections 1–2 | $\mathbb{Z}_n[x]/(f)$, depressed cubics, quadratic coordinate basis, first g.c.d., CRT |
| [DiscriminantAndRoots.lean](Papers/arxiv_2505_02167/DiscriminantAndRoots.lean) | Sections 3, 10 | Parametric family `paramA`, discriminants, Kronecker/Jacobi symbols, real roots, reducibility |
| [CompanionAndGcd.lean](Papers/arxiv_2505_02167/CompanionAndGcd.lean) | Section 4 | Companion matrix algebra, $-a^{-1}C_a^2$ charpoly, $a = 1/2$ factorization, third g.c.d. |
| [CubicReinforcement.lean](Papers/arxiv_2505_02167/CubicReinforcement.lean) | Sections 4–6, App. I | Coordinate binary exponentiation, `13040299` witness, Section 5 derivation & prime dichotomy |
| [CubicPeriodScreening.lean](Papers/arxiv_2505_02167/CubicPeriodScreening.lean) | Section 6 | Unconditional screening proof $B = 1 \implies n^{(a-1)/3} \equiv 1 \pmod a$ via Gaussian periods |
| [CubicTest.lean](Papers/arxiv_2505_02167/CubicTest.lean) | Sections 7–9, App. I | `cubicB`, operation counts, `cubicTestStep`/`cubicTestBounded`, soundness, Carmichael witnesses |
| [QuadraticTest.lean](Papers/arxiv_2505_02167/QuadraticTest.lean) | Sections 10–11 | `quadTestAlgEquiv`, Euler `-4` vs Fermat `2`, Selfridge bridge, `323`/`1387`/`561`/`35` witnesses |

Top-level umbrella: [`Papers/arxiv-2505.02167.lean`](Papers/arxiv_2505_02167/).
