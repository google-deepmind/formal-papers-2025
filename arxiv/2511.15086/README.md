# On Relationship Among Three Types of Birkhoff–James Orthogonality (`arXiv:2511.15086`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Soumitra Daptari, Koki Igarashi, Jumpei Nakamura, and Ryotaro
Tanaka, *"On relationship among three types of Birkhoff-James orthogonality"*
(`arXiv:2511.15086`, submitted 2025-11-19), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

- **`[Nontrivial A]` / `[Nontrivial H]` convention for nonzero $C^*$-algebras and Hilbert spaces**: `strongBirkhoffJamesOrthogonal_imp_quasiStrong`, Theorem 3.1 (`bjEquivStrongQuasiStrong_iff_isMulCommutative`), and Corollary 3.6 (`bjEquivStrong_iff_nonempty_nonUnitalStarAlgEquiv_complex`, `bjEquivStrong_iff_nonempty_starAlgEquiv_complex`) assume `[Nontrivial A]` to exclude the degenerate zero $C^*$-algebra $A = \{0\}$ (whose state space is empty, so `QuasiStrongBirkhoffJamesOrthogonal {0} 0 0` fails while `StrongBirkhoffJamesOrthogonal {0} 0 0`, `IsMulCommutative {0}`, and `BJEquivStrong {0} {0}` hold). Similarly, Proposition 3.2 (`bjEquivQuasiStrong_compactOperators`) and `IsElementaryCStarAlgebra` assume `[Nontrivial H]` to exclude $H = \{0\}$ (for which $\mathcal{K}(\{0\}) = \{0\}$ has empty state space). By contrast, `strongBirkhoffJamesOrthogonal_imp_birkhoffJames` and Theorem 3.5 (`isPrimeRing_of_bjEquivQuasiStrong`, `isPrimeRing_of_bjEquivQuasiStrong_algebra`) hold without `[Nontrivial A]`.
- **Clarification of Theorem 3.5's hypothesis (`BJEquivQuasiStrong A M` vs. `on A` in `main.tex`)**: In `main.tex`, Theorem 3.5 states "If $\perp_{BJ}^q$ and $\perp_{BJ}$ are equivalent on $A$, then $A$ is prime" while assuming a full Hilbert $A$-module $M$ and using equivalence on $M$ in the proof (matching the abstract and introduction). Both the intended module-level statement `isPrimeRing_of_bjEquivQuasiStrong` (assuming `BJEquivQuasiStrong A M`) and the literal algebra-hypothesis corollary `isPrimeRing_of_bjEquivQuasiStrong_algebra` (assuming `BJEquivQuasiStrong A A`, deduced via Proposition 3.2) are proved in `Prime.lean`.
- **Singularity on $\widetilde{\mathfrak{A}}$ (`IsSingularOnUnitization`)**: In `PureStateDichotomy.lean`, `IsSingularOnUnitization` is defined directly by the standard condition that `CStarAlgebra.unitizationExtend ρ` dominates no nonzero ultraweakly continuous positive linear functional on $\widetilde{\mathfrak{A}}$, from which clause (ii) (`vanish_compactTwoSidedIdeal_of_singular`) is proved directly.

## Source & Attribution

- **Title**: *On relationship among three types of Birkhoff-James orthogonality*
- **Author(s)**: Soumitra Daptari, Koki Igarashi, Jumpei Nakamura, Ryotaro Tanaka
- **Copyright**: Copyright © 2025 Soumitra Daptari, Koki Igarashi, Jumpei Nakamura, Ryotaro Tanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15086 (`arXiv:2511.15086v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All compiled definitions, lemmas, propositions, theorems, corollaries, structural implications,
and open-problem statements from `main.tex` (`arXiv:2511.15086v1`)
are formalized inside `namespace Papers.arxiv_2511_15086` on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`CStarModule Aᵐᵒᵖ M`, `TauCeti.stateSpace A`,
`extremePoints ℝ (TauCeti.stateSpace A)`, `ContinuousLinearMap.compactTwoSidedIdeal ℂ H`,
`Unitization ℂ`, `TwoSidedIdeal A`, and `IsPrimeRing A`) under standard Lean axioms.

## Theorem & Definition Inventory

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2511_15086.*`) | Module |
|:--- |:--- |:--- |
| Definition 1.1 | `BirkhoffJamesOrthogonal` | `Defs.lean` |
| Definition 1.2 (Strong BJ orthogonality) | `StrongBirkhoffJamesOrthogonal` | `Defs.lean` |
| Definition 1.3 (Quasi-strong BJ orthogonality) | `QuasiStrongBirkhoffJamesOrthogonal` | `Defs.lean` |
| Section 1 implication chain $\perp_{BJ}^s \Rightarrow \perp_{BJ}^q \Rightarrow \perp_{BJ}$ | `strongBirkhoffJamesOrthogonal_imp_quasiStrong`, `quasiStrongBirkhoffJamesOrthogonal_imp_birkhoffJames`, `strongBirkhoffJamesOrthogonal_imp_birkhoffJames` | `Defs.lean` |
| Section 2 fullness & inner product | `cstarInner`, `IsFullCStarModule`, `isFullCStarModule_self` | `Defs.lean` |
| Section 3 inner-product reductions | `birkhoffJamesOrthogonal_iff_cstarInner`, `quasiStrongBirkhoffJamesOrthogonal_iff_cstarInner` | `Defs.lean` |
| Theorem 3.1 | `bjEquivStrongQuasiStrong_iff_isMulCommutative` | `Commutative.lean` |
| Proposition 3.2 | `bjEquivQuasiStrong_of_algebra`, `bjEquivQuasiStrong_compactOperators` | `PureStateDichotomy.lean` |
| Lemma 3.3 | `mem_extremePoints_stateSpace_restrict_of_norm_eq_one` | `Prime.lean` |
| Lemma 3.4 | `pullbackFunctional_eq_zero_or_eq_zero_of_inf_eq_bot` | `Prime.lean` |
| Theorem 3.5 | `isPrimeRing_of_bjEquivQuasiStrong`, `isPrimeRing_of_bjEquivQuasiStrong_algebra` | `Prime.lean` |
| Corollary 3.6 (Arambašić–Rajić, 2015) | `bjEquivStrong_iff_nonempty_nonUnitalStarAlgEquiv_complex`, `bjEquivStrong_iff_nonempty_starAlgEquiv_complex` | `Prime.lean` |
| Section 4 pure-state dichotomy (i)–(iii) | `exists_vector_state_of_ultraweak_continuous`, `vanish_compactTwoSidedIdeal_of_singular`, `pure_state_dichotomy_compactOperators_le` | `PureStateDichotomy.lean` |
| Theorem 4.1 | `bjEquivQuasiStrong_iff_eq_compactOperators` | `CompactAndDichotomy.lean` |
| Theorem 4.2 (carrier form) | `bjEquivQuasiStrong_unitization_compactIdealCarrier_of_not_separable` | `UnitizedCompactsThm.lean` |
| Theorem 4.2 | `bjEquivQuasiStrong_unitization_compactOperators_of_not_separable` | `UnitizedCompactsCor.lean` |
| Corollary 4.3 | `bjEquivQuasiStrong_unitization_compactOperators_iff_not_separable` | `UnitizedCompactsCor.lean` |
| Section 4 $C^*$-algebra hierarchy & examples | `isElementaryCStarAlgebra_imp_isSimpleCStarAlgebra`, `isSimpleCStarAlgebra_imp_isPrimitiveCStarAlgebra`, `isPrimitiveCStarAlgebra_imp_isPrimeRing`, `not_isSimpleCStarAlgebra_unitization_compactOperators`, `isPrimitiveCStarAlgebra_unitization_compactOperators` | `UnitizedCompactsCor.lean` |
| Open Problems 4.4 & 4.5 | `SimpleImpliesBJEquivQuasiStrongProblem`, `BJEquivQuasiStrongImpliesPrimitiveProblem` | `UnitizedCompactsCor.lean` |
