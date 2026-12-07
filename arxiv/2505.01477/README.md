# Optimal Discrete Morse Vector Field on $M_7$ (`arXiv:2505.01477v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the corrigendum establishing an optimal gradient vector field $\mathcal{M}^\odot$ on the matching complex $M_7$ of the complete graph $K_7$ and refuting Conjecture 5.1 of Mondal–Mukherjee–Saha (2024).

## Source & Attribution

- **Title**: *Corrigendum to "Topology of matching complexes of complete graphs via discrete Morse theory'' [arXiv:2305.02973, Discrete Math. Theor. Comput. Sci. 26:3#13 (2024)]*
- **Author(s)**: Anupam Mondal, Sajal Mukherjee, Kuldeep Saha
- **Copyright**: Copyright © 2025 Anupam Mondal, Sajal Mukherjee, Kuldeep Saha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01477 (`arXiv:2505.01477v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithful Coverage**: Every compiled mathematical construction, TikZ diagram gradient-path analysis (Figures 1–3), critical simplex count, homology lower bound, optimality theorem, and Conjecture 5.1 disproof in `arXiv:2505.01477v1` (`matching-complex-corrigendum.tex`) is formalized unconditionally.
- **Canonical Foundations Reused**: Built on `Mathlib`'s `SimpleGraph`, `TauCeti`'s `AbstractSimplicialComplex`, `SimplicialHomology`, and `OrderedSimplicialChain`, and the reusable `PaperLib` modules:
  - [`DiscreteMorseCancellation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/DiscreteMorseCancellation.lean) (Forman discrete vector fields, acyclicity, single-path and Hersh simultaneous multi-pair cancellations)
  - [`EulerPoincare.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/EulerPoincare.lean) (simplicial Betti numbers and Euler–Poincaré formula)
  - [`DiscreteMorseInequalities.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/DiscreteMorseInequalities.lean) (weak Morse inequalities and Betti-attainment optimality criterion)
  - [`MatchingComplex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/AlgebraicTopology/SimplicialComplex/MatchingComplex.lean) (`SimpleGraph.matchingComplex` and cardinality/disjointness API)

## Module Map

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2505_01477.lean`](Papers/arxiv_2505_01477/) | Root export module for `Papers.arxiv_2505_01477` |
| [`BaseField.lean`](Papers/arxiv_2505_01477/BaseField.lean) | Grid vertices `v11..v31`, matching complex `M7`, named simplices `eta1..eta3`, `sigma1..sigma4`, element-order cascade acyclicity, and gradient vector fields `mField` ($\mathcal{M}$) and `mStar` ($\mathcal{M}^*$) |
| [`GradientPaths.lean`](Papers/arxiv_2505_01477/GradientPaths.lean) | Seven explicit gradient paths from Figures 1–3, exhaustive face-to-critical path classifications (`isFaceToCritPath_eta{1,2,3}_iff`), refutation of the Conjecture 5.1 premise (`not_mms_conjecture51_premise`), `(i)–(iii)` path uniqueness, and Hersh unique-bijection criteria (`hersh_unique_perm_{two,three}`) |
| [`CriticalSimplices.lean`](Papers/arxiv_2505_01477/CriticalSimplices.lean) | Complete critical-simplex classification for $\mathcal{M}^*$ (`1` critical `0`-simplex `{e12_13}`, `4` critical `1`-simplices `{sigma1, sigma2, sigma3, sigma4}`, `24` critical `2`-simplices including `eta1..eta3`, `0` in dimensions `≥ 3`) and `χ(M_7) = 21` (`eulerChar_M7`) |
| [`OptimalField.lean`](Papers/arxiv_2505_01477/OptimalField.lean) | Simultaneous two-pair field `mDoubleStar` ($\mathcal{M}^{**}$, critical counts `(1, 2, 22, 0)`), three-pair field `mOdot` ($\mathcal{M}^\odot$, critical counts `(1, 1, 21, 0)`), Betti numbers of $M_7$ over `ZMod 3` (`(1, 1, 21, 0)` for any linear edge order), theoretical lower bounds (`morse_lower_bound_M7`), Theorem 2.1 (`mOdot_isOptimal`, `exists_optimal_gradientVectorField_M7`), and disproof of Conjecture 5.1 (`not_mDoubleStar_isOptimal`) |
| [Formalization Notes](#formalization-notes) | Formalization note on the proof-prose index slip in Section 2 |

## Source Correspondence

| Paper Item (`arXiv:2505.01477v1`) | Lean 4 Declaration(s) |
| :--- | :--- |
| Section 1 (L53–58): $\mathcal{M}, \mathcal{M}^*, \mathcal{M}^{**}$ and counts $(22, 2, 1)$ | `mField`, `mStar`, `mDoubleStar`, `criticalCount_mDoubleStar_{zero,one,two,ge_three}`, `criticalSimplices_mDoubleStar_one` |
| Section 1 (L56–58, L587) & Figure 1: $\eta_3$ paths to $\sigma_1, \sigma_2, \sigma_3$ and refutation of Conjecture 5.1 premise | `pathEta3Sigma1`, `pathEta3Sigma2`, `pathEta3Sigma3`, `isFaceToCritPath_eta3_iff`, `exists_faceToCritPath_eta3_sigma1`, `not_exists_faceToCritPath_eta3_sigma4`, `not_mms_conjecture51_premise` |
| Section 1 & Abstract: Conjecture 5.1 disproof ($\mathcal{M}^{**}$ is not optimal) | `not_mDoubleStar_isOptimal` |
| Section 2, Theorem 2.1 (L592–594): optimal gradient vector field on $M_7$ with $(21, 1, 1)$ critical simplices | `exists_optimal_gradientVectorField_M7`, `mOdot_isOptimal` |
| Section 2 proof, Figures 2–3, items `(i)–(iii)` | `pathEta1Sigma4`, `pathEta1Sigma1`, `pathEta2Sigma2`, `pathEta2Sigma3`, `isFaceToCritPath_eta{1,2}_iff`, `unique_faceToCritPath_{eta1_sigma4,eta2_sigma3,eta3_sigma1}` |
| Section 2 proof (L1324–1326): Hersh criterion, $\mathcal{M}^\odot$, counts $(21, 1, 1)$, and $\mathbb{F}_3$-Betti bounds | `hersh_unique_perm_three`, `mOdot`, `mOdot_isGradientVectorField`, `criticalCount_mOdot_{zero,one,two,ge_three}`, `criticalSimplices_mOdot_one`, `bettiNumber_M7_zmod3_{zero,one,two,ge_three}`, `morse_lower_bound_M7` |

## Formalization Notes

This note records mathematical discrepancies encountered in the compiled LaTeX source (`matching-complex-corrigendum.tex`, `arXiv:2505.01477v1`) when formalizing the arguments in Lean 4 under standard Lean axioms.

### 1. Index slip in the surviving critical $1$-simplex in Section 2 (`L1326`)

- **Compiled location**: Section 2, proof of Theorem 2.1, line 1326 of `matching-complex-corrigendum.tex` (`arXiv:2505.01477v1`).
- **Source text**:
  > "With respect to $\mathcal{M}^\odot$, $\eta_1$, $\eta_2$, $\eta_3$, $\sigma_4$, $\sigma_3$, and $\sigma_1$ are no longer critical, while the criticality of all other simplices remains unchanged. Thus, there are $24-3=21$ critical $2$-simplices, $4-3=1$ critical $1$-simplex (viz., $\sigma_4$), and one critical $0$-simplex, with respect to $\mathcal{M}^\odot$."
- **Discrepancy**: In the preceding sentence (and earlier in `(i)` at line 1318 and line 1324), the critical pair $(\eta_1, \sigma_4)$ was cancelled, leaving $\sigma_4$ non-critical with respect to $\mathcal{M}^\odot$. Writing "(viz., $\sigma_4$)" is a proof-prose index slip for $\sigma_2$. The four critical $1$-simplices of $\mathcal{M}^*$ are $\sigma_1, \sigma_2, \sigma_3, \sigma_4$, and cancelling $(\eta_1, \sigma_4)$, $(\eta_2, \sigma_3)$, and $(\eta_3, \sigma_1)$ leaves $\sigma_2$ as the unique surviving critical $1$-simplex of $\mathcal{M}^\odot$.
- **Lean counterexample & sharp repair**:
  - Counterexample under all standing constructions of the paper (`Papers/arxiv_2505_01477/OptimalField.lean`):
    `Papers.arxiv_2505_01477.not_isCritical_mOdot_sigma4 : ¬ mOdot.IsCritical sigma4`.
  - Sharp repair (`Papers/arxiv_2505_01477/OptimalField.lean`):
    `Papers.arxiv_2505_01477.isCritical_mOdot_sigma2 : mOdot.IsCritical sigma2` and `Papers.arxiv_2505_01477.criticalSimplices_mOdot_one : mOdot.criticalSimplices 1 = {sigma2}`.
  - Impact on main results: The Theorem 2.1 statement (Section 2, lines 592–594) asserts only the existence of an optimal gradient vector field on $M_7$ with `21` critical `2`-simplices, `1` critical `1`-simplex, and `1` critical `0`-simplex, and holds verbatim as `exists_optimal_gradientVectorField_M7` and `mOdot_isOptimal`.

*Note*: The refutations of the motivating premise of Conjecture 5.1 (`not_mms_conjecture51_premise`) and of Conjecture 5.1 itself (`not_mDoubleStar_isOptimal`) formalize intentional disproofs of claims in Mondal–Mukherjee–Saha (2024) proved by `arXiv:2505.01477v1`, not discrepancies in `arXiv:2505.01477v1`.
