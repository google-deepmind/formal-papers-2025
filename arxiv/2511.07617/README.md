# Formalization of *The three kinds of three-qubit entanglement*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The three kinds of three-qubit entanglement*
- **Author(s)**: Szilárd Szalay
- **Copyright**: Copyright © 2026 Szilárd Szalay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.07617 (`arXiv:2511.07617v3`); DOI: https://doi.org/10.22331/q-2026-10-22-2242; Quantum 10, 2242 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of Szilárd Szalay, *The three kinds of three-qubit entanglement* (`arXiv:2511.07617v3`, Quantum 10, 2242 (2026)). All declarations live in `namespace Papers.arxiv_2511_07617` and are exported through `Papers/arxiv_2511_07617.lean`.

The formalization uses canonical Hilbert-space and quantum-information carriers:
- Three-qubit state space `ThreeQubitVec := EuclideanSpace ℂ (Fin 3 → Fin 2)` (with unitary equivalence `qubitSpaceEquiv` to `QuantumInformation.QubitSpace 3`), normalized states `QuantumInformation.IsNormalizedState ψ`, pure density matrix `Matrix.pureStateDensity ψ`, and reduced density operators `Matrix.marginal a (densityOp ψ)` and `(Matrix.sitePerm a (densityOp ψ)).partialTraceRight`.
- Two-qubit warmup concurrence and spin-flip reuse the canonical `PaperLib.InformationTheory.Quantum.Concurrence` definitions (`QuantumInformation.twoQubitConcurrence`, `QuantumInformation.twoQubitSpinFlip`, `QuantumInformation.twoQubitSpinFlipAmplitude`).
- Local symmetry groups `Matrix.unitaryGroup (Fin 2) ℂ` ($\mathrm{LU}$), `Matrix.SpecialLinearGroup (Fin 2) ℂ` ($\mathrm{LSL}$), and `GL (Fin 2) ℂ` ($\mathrm{LGL}$), acting via `Matrix.piIsometry`.
- All three polynomial entanglement measures — bipartite concurrence $c_{a|bc}(\psi)$, the $\mathrm{W}$-entanglement measure $\omega(\psi) = 2\|T(\psi)\|$, and the three-tangle $\tau(\psi) = 2|q(\psi)| = 4|\mathrm{Det}(\psi)|$ — along with the algebraically independent $\mathrm{LU}$-invariants $I_0, I_a, I_4, I_5$ and Acín's $\mathrm{LU}$-canonical form.

## Module Layout

| Module | Contents |
|---|---|
| `Papers/arxiv_2511_07617.lean` | Root umbrella module re-exporting all 12 submodules. |
| `Papers/arxiv_2511_07617/Defs.lean` | Core carriers, $\epsilon$-tensor, local actions, $\mathrm{LU}/\mathrm{LSL}/\mathrm{LGL}$ equivalences, two-qubit and three-qubit forms ($q, T, \gamma_a$), measures ($c_{a|bc}, \omega, \tau$), invariants ($I_0, I_a, I_4, I_5$), SLOCC classes and representatives, and pure LOCC protocols. |
| `Papers/arxiv_2511_07617/TensorActions.lean` | $\epsilon$-contraction identities (`eq:epsilontraf`), local group equivalence properties, subsystem permutations, and the complete two-qubit concurrence warmup (`eq:c12`, faithfulness, Bell-state maximization). |
| `Papers/arxiv_2511_07617/TensorInvariants.lean` | Multiple equivalent index contractions for $q$ (`eq:q`) and $T$ (`eq:T`), local transformation laws (`eq:qltraf`, `eq:Tltraf`, `eq:Galtraf`), positive homogeneity, $\mathrm{LU}/\mathrm{LSL}$ invariances, and $\mathrm{LGL}$ vanishing invariance. |
| `Papers/arxiv_2511_07617/ReducedInvariants.lean` | Hermiticity/positivity and unitary covariance of $\rho_a, \rho_{bc}$, linear-entropy and determinant formulas for $c_{a|bc}$ (`eq:ca`), independence of the Kempe invariant $I_4$ from the omitted subsystem, $\mathrm{LU}$-invariance of $I_0, I_a, I_4, I_5$, and the invariant identities (`eq:invsbyI`), including the counterexample and repair for `3qbW.tex:543`. |
| `Papers/arxiv_2511_07617/SingleQubitSVD.lean` | Complex $2 \times 2$ SVD and simultaneous two-outcome SVD for Kraus operators satisfying $A_1^\dagger A_1 + A_2^\dagger A_2 = \mathbb{I}$. |
| `Papers/arxiv_2511_07617/KrausReduction.lean` | Reduction of general $m$-outcome pure LOCC protocols and product Kraus families to two-outcome single-party monotonicity, plus the increasing-concave composition theorem. |
| `Papers/arxiv_2511_07617/Monotonicity.lean` | Result (i) — pure-LOCC entanglement monotonicity of $\omega$, $c_{a|bc}^2$, $c_{a|bc}$, and $\tau$; product-Kraus monotonicity of $\omega$; and explicit counterexamples showing $\tau^2$, $\omega^2$, and $c_{a|bc}^4$ are not entanglement monotones. |
| `Papers/arxiv_2511_07617/Ordering.lean` | Result (ii) — unnormalized and normalized entanglement ordering (`eq:entorder.nn`, `eq:entorder.n`), spin-flip inner-product identity and equality conditions, $\tau \le c_{a|bc}^2$, and counterexample showing $n\omega \not\le c_{a|bc}^2$. |
| `Papers/arxiv_2511_07617/CanonicalForm.lean` | Acín $\mathrm{LU}$-canonical form (`eq:canonical`) with $0 \le \theta \le \pi$ and explicit canonical measure evaluations (`eq:invsbyI.canonical`). |
| `Papers/arxiv_2511_07617/SLOCC.lean` | Dür–Vidal–Cirac 7-orbit $\mathrm{LGL}$ classification, FTS rank (`ftsRank`), full Table 1 (`tab:222classes`) measure characterizations, faithful positivity equivalences, and product-form characterizations (`IsTriseparable`, `IsCutSeparable`). |
| `Papers/arxiv_2511_07617/SLOCCStratification.lean` | Non-$\mathrm{LSL}$-invariance of $\omega$ and $c_{a|bc}$, vanishing of continuous $\mathrm{LSL}$-invariants on class $\mathrm{W}$, and topological closures of the $\mathrm{GHZ}$, $\mathrm{W}$, $a|bc$, and $1|2|3$ SLOCC strata (`fig:Strat`). |
| `Papers/arxiv_2511_07617/Maximizations.lean` | Result (iii) — maximizations (`eq:max`) and $\mathrm{LU}$-orbit uniqueness for $|\psi_{\mathrm{GHZ}}\rangle$, $|\psi_{\mathrm{W}}\rangle$, and $|\psi_{a|bc}\rangle$; further closure-of-$\mathrm{W}$ bounds (simultaneous concurrence, average concurrence, conditional $c_{b|ac}=1$ bound on $\omega$) including the counterexample and sharp repair for `3qbW.tex:1222`; and explicit superposition families and special points from Figures 2 (`fig:toc1`) and 4 (`fig:toc2`). |

## Mapping to Paper Claims

- **Section 2 (Preliminaries, `3qbW.tex:215-548`)**:
  - `eq:epsilontraf`: `epsilon_traf` (`TensorActions.lean`)
  - Two-qubit warmup & `eq:c12`: `twoQubitQuadForm_localAction₂`, `twoQubitConcurrence_eq_det_partialTraceRight`, `twoQubitConcurrence_eq_linearEntropy_partialTraceRight`, `twoQubitConcurrence_pos_iff_not_product`, `twoQubitConcurrence_bellVec`, `twoQubitConcurrence_le_one` (`TensorActions.lean`)
  - `eq:q`, `eq:qltraf`, `eq:tau`: `quarticForm_eq_neg_two_cayleyHyperdet`, `quarticForm_eq_form2`, `quarticForm_eq_form3`, `quarticForm_localAction`, `threeTangle_lu_invariant`, `threeTangle_lsl_invariant`, `threeTangle_lgl_eq_zero_iff` (`TensorInvariants.lean`)
  - `eq:T`, `eq:Tltraf`, `eq:omega`: `cubicTensor_eq_form2`, `cubicTensor_eq_form3`, `cubicTensor_localAction`, `wMeasure_lu_invariant`, `wMeasure_lgl_eq_zero_iff` (`TensorInvariants.lean`), `not_wMeasure_lsl_invariant` (`SLOCCStratification.lean`)
  - `eq:gammaa`, `eq:Galtraf`, `eq:ca`: `quadTensor_symm`, `quadTensor_localAction`, `concurrence_lu_invariant`, `concurrence_lgl_eq_zero_iff` (`TensorInvariants.lean`), `concurrence_eq_sqrt_linearEntropy`, `concurrence_eq_two_sqrt_det` (`ReducedInvariants.lean`), `not_concurrence_lsl_invariant` (`SLOCCStratification.lean`)
  - Table 1 (`tab:222classes`) & Figure 1 (`fig:Classes`): `existsUnique_inSLOCCClass`, `inSLOCCClass_null_iff`, `inSLOCCClass_trisep_iff`, `inSLOCCClass_bisep_iff`, `inSLOCCClass_wClass_iff`, `inSLOCCClass_ghzClass_iff`, `threeTangle_pos_iff`, `wMeasure_pos_iff`, `concurrence_pos_iff`, `inSLOCCClass_trisep_iff_isTriseparable`, `inSLOCCClass_bisep_iff_product` (`SLOCC.lean`)
  - `eq:invsI` & `eq:invsbyI`: `invI₄_independent`, `invI₀_lu_invariant`, `invI_lu_invariant`, `invI₄_lu_invariant`, `invI₅_lu_invariant`, `norm_sq_eq_invI₀`, `concurrence_sq_eq_invs`, `wMeasure_sq_eq_invs`, `threeTangle_sq_eq_invs` (`ReducedInvariants.lean`)
- **Section 3 & Appendix A.1 — Result (i) (`3qbW.tex:559-560, 617-647, 921-1063`)**:
  - SVD & protocol reductions: `exists_simultaneous_svd_two_outcome` (`SingleQubitSVD.lean`), `isEntanglementMonotone_of_twoOutcome`, `productKraus_expectedValue_le_of_isEntanglementMonotone`, `isEntanglementMonotone_comp_on` (`KrausReduction.lean`)
  - Entanglement monotonicity: `wMeasure_isEntanglementMonotone`, `productKraus_wMeasure_expectedValue_le`, `concurrence_sq_isEntanglementMonotone`, `concurrence_isEntanglementMonotone`, `threeTangle_isEntanglementMonotone` (`Monotonicity.lean`)
  - Non-monotonicity counterexamples (`3qbW.tex:641`): `not_isEntanglementMonotone_threeTangle_sq`, `not_isEntanglementMonotone_wMeasure_sq`, `not_isEntanglementMonotone_concurrence_pow_four` (`Monotonicity.lean`)
- **Section 3 & Appendix A.2 — Result (ii) (`3qbW.tex:562-575, 653-659, 1067-1151`)**:
  - Entanglement ordering (`eq:entorder.nn`, `eq:entorder.n`): `entanglement_ordering_unnormalized`, `entanglement_ordering_normalized` (`Ordering.lean`)
  - Component inequalities & equality conditions (`eq:claim.ii1`, `eq:claim.ii2`, `eq:claim.ii3`): `quarticForm_eq_neg_inner_spinFlip₃`, `threeTangle_eq_norm_mul_wMeasure_iff`, `norm_sq_mul_concurrence_sq_sub_wMeasure_sq`, `norm_mul_wMeasure_eq_norm_sq_mul_concurrence_iff`, `norm_mul_wMeasure_eq_norm_sq_mul_concurrence_of_reduced₁_eq_half_one`, `concurrence_eq_norm_sq_iff` (`Ordering.lean`)
  - CKW comparison (`3qbW.tex:653-655`): `threeTangle_le_concurrence_sq`, `exists_isNormalizedState_concurrence_sq_lt_norm_mul_wMeasure`, `not_norm_mul_wMeasure_le_concurrence_sq` (`Ordering.lean`)
- **Section 3 & Figure 3 — Stratification & $\mathrm{LSL}$ remarks (`3qbW.tex:661-668, 703-723`)**:
  - `zero_mem_closure_lsl_orbit_psiW`, `continuous_lsl_invariant_eq_zero_on_wClass`, `closure_ghzClass`, `closure_wClass`, `closure_bisep`, `closure_trisep` (`SLOCCStratification.lean`)
- **Section 3 & Appendix A.3 — Result (iii) & Figures 2, 4 (`3qbW.tex:577-603, 785-827, 1155-1235`)**:
  - Acín canonical form (`eq:canonical`, `eq:invsbyI.canonical`): `exists_lu_acinCanonical`, `exists_lu_acinCanonical_of_isNormalizedState`, `concurrence_zero_sq_acinCanonical`, `concurrence_one_sq_acinCanonical`, `concurrence_two_sq_acinCanonical`, `wMeasure_sq_acinCanonical`, `threeTangle_acinCanonical`, `threeTangle_sq_acinCanonical` (`CanonicalForm.lean`)
  - Maximizations (`eq:max`): `max_threeTangle_is_psiGHZ`, `threeTangle_eq_one_iff_luEquiv_psiGHZ`, `measures_eq_one_of_luEquiv_psiGHZ`, `max_wMeasure_on_closure_W`, `wMeasure_eq_max_of_threeTangle_eq_zero_iff`, `max_concurrence_on_closure_bisep`, `concurrence_eq_one_on_closure_bisep_iff` (`Maximizations.lean`)
  - Closure-of-$\mathrm{W}$ bounds (`3qbW.tex:822-827, 1217-1229`): `simultaneous_concurrence_le_of_threeTangle_eq_zero`, `not_all_concurrence_eq_one_of_threeTangle_eq_zero`, `simultaneous_concurrence_eq_max_iff`, `avgConcurrence_le_of_threeTangle_eq_zero`, `avgConcurrence_eq_max_of_threeTangle_eq_zero_iff`, `wMeasure_le_of_threeTangle_eq_zero_and_concurrence_eq_one`, `exists_max_wMeasure_of_concurrence_eq_one` (`Maximizations.lean`)
  - Figures 2 & 4 (`fig:toc1`, `fig:toc2`): `isNormalizedState_superposGHZW`, `superposGHZW_at_one`, `superposGHZW_at_neg_one`, `superposGHZW_at_zero`, `superposGHZW_at_sqrt_two_fifths`, `superposGHZW_threeTangle_zero_point`, `psiBisepPrime_luEquiv_psiBisep`, `isNormalizedState_superposWBisep`, `threeTangle_superposWBisep` (`Maximizations.lean`)

## Formalization Notes

Two minor source-text inaccuracies were encountered in `3qbW.tex` (`arXiv:2511.07617v3`); both are strictly localized, easily repaired, and leave all main results of the paper intact:

1. **Factor of $4$ vs. $16$ in $\tau^2$ in terms of $I_5$ (`3qbW.tex:543`, `\eqref{eq:invsbyI}`, `arXiv:2511.07617v3`)**:
   - The paper defines $\tau(\psi) := 2|q(\psi)| = 4|\mathrm{Det}(\psi)|$ (`3qbW.tex:402`) and $I_5(\psi) := |\mathrm{Det}(\psi)|^2$ (`3qbW.tex:516`), but writes $\tau^2 = 4 I_5$ in `\eqref{eq:invsbyI}` (`3qbW.tex:543`). Since $(4|\mathrm{Det}(\psi)|)^2 = 16|\mathrm{Det}(\psi)|^2$, the exact identity is $\tau(\psi)^2 = 16 I_5(\psi)$.
   - **Counterexample**: `Papers.arxiv_2511_07617.threeTangle_sq_ne_four_invI₅_psiGHZ` (and `exists_norm_one_threeTangle_sq_ne_four_invI₅` in `ReducedInvariants.lean`), evaluating on the normalized GHZ state $|\psi_{\mathrm{GHZ}}\rangle$ where $\tau^2 = 1$ while $4 I_5 = 1/4$.
   - **Repair**: `Papers.arxiv_2511_07617.threeTangle_sq_eq_invs` proves $\tau(\psi)^2 = 16 I_5(\psi)$ for all $\psi \in \mathcal{H}_1 \otimes \mathcal{H}_2 \otimes \mathcal{H}_3$.

2. **Degenerate zero-concurrence branch in equal-concurrence equivalence (`3qbW.tex:1222`, `arXiv:2511.07617v3`)**:
   - For normalized Acín canonical states with $\eta_4 = 0$, the paper writes that the three squared concurrences $c_{1|23}^2 = 4\eta_0(\eta_2+\eta_3)$, $c_{2|13}^2 = 4\eta_3(\eta_0+\eta_2)$, and $c_{3|12}^2 = 4\eta_2(\eta_0+\eta_3)$ take the same value "if and only if $\eta_0 = \eta_2 = \eta_3 \le 1/3$." As written, this omits the degenerate triseparable branch where at least two of $\{\eta_0, \eta_2, \eta_3\}$ vanish and all three concurrences equal $0$ (for example, $\eta = (1, 0, 0, 0, 0)$, corresponding to $|000\rangle$).
   - **Counterexample**: `Papers.arxiv_2511_07617.not_canonical_equal_concurrences_iff_eta_eq` (`Maximizations.lean`).
   - **Sharp repair & downstream results**: `Papers.arxiv_2511_07617.canonical_equal_concurrences_iff` establishes the exact equivalence (either $\eta_0 = \eta_2 = \eta_3 \le 1/3$ or at least two of $\eta_0, \eta_2, \eta_3$ vanish), `canonical_equal_concurrences_of_pos_iff` recovers the original equivalence under $c_{1|23}(\psi_{\mathrm{C}}) > 0$, and all downstream maximization claims (`simultaneous_concurrence_le_of_threeTangle_eq_zero`, `not_all_concurrence_eq_one_of_threeTangle_eq_zero`, `simultaneous_concurrence_eq_max_iff`) are proved in full generality.
