# Adaptive Quantum Phase Estimation Can Be Better Than Non-Adaptive (`arXiv:2511.05372`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Noah Linden and Ronald de Wolf, *Adaptive quantum phase estimation can be better than non-adaptive* (`arXiv:2511.05372v1`), proving every mathematical claim in the paper unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Adaptive quantum phase estimation can be better than non-adaptive*
- **Author(s)**: Noah Linden, Ronald de Wolf
- **Copyright**: Copyright © 2025 Noah Linden, Ronald de Wolf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.05372 (`arXiv:2511.05372v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, matching `formalization.yaml`; see https://www.apache.org/licenses/LICENSE-2.0).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2511_05372` and are re-exported by `Papers/arxiv_2511_05372.lean`:

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2511_05372` | Top-level export umbrella importing all nine submodules |
| `Papers.arxiv_2511_05372.Defs` | Circular phase distance `circDist`, `minPhaseGap`, `phaseExp`, single-qubit `phaseGate`, controlled `ctrlPhaseGate` (and its realization from a single `phaseGate`), `qftMatrix`, `stateAngle`, `NonAdaptiveAlgorithm`, `reducedPhaseState`, `AdaptiveCircuit`, `AdaptiveProtocol` (with intermediate Kraus measurements and classical branching), and phase sets `fourPhaseSet` (`F₁`) and `generalPhaseSet` (`F_ℓ`) |
| `Papers.arxiv_2511_05372.AngleBounds` | Appendix A maximum rotation angle per `C(U_φ)`, Appendix B Gram-matrix triangle inequality for `stateAngle`, POVM overlap-to-error tradeoff, and coherent adaptive circuit lower bound |
| `Papers.arxiv_2511_05372.DeferredMeasurement` | Principle of Deferred Measurement (`AdaptiveProtocol.exists_equivalent_circuit`) and general adaptive query lower bounds (`adaptive_protocol_lower_bound`, `adaptive_generalPhase_lower_bound`) |
| `Papers.arxiv_2511_05372.NonAdaptiveReduction` | Two-way reduction between `U_φ^{⊗ N}` non-adaptive algorithms and `(N + 1)`-dimensional reduced phase states, projective POVMs `povmOfOrthonormal`, and phase-sum bounds |
| `Papers.arxiv_2511_05372.NonAdaptiveUpper` | Nearest-multiple rounding `nearestMultiple`, non-adaptive initial state `nonAdaptivePhaseInit`, inner-product near-orthogonality, and non-adaptive upper bounds on `F_ℓ` (Section 3.2) and `F₁` (Section 2.2, both improved `2/3 · 2^k` and naive `3/4 · 2^k`) |
| `Papers.arxiv_2511_05372.AdaptiveUpper` | Explicit two-stage adaptive protocols with intermediate measurement and classical branching achieving `(2^ℓ - 1) + 2^{k-1}` queries on `F_ℓ` (Section 3.1) and `1 + 2^{k-1}` queries on `F₁` (Section 2.1) |
| `Papers.arxiv_2511_05372.PhaseEstimation` | QPE product-state factorization (eqs. (1)–(2)), exact `k`-bit recovery, cat-state flattening (Section 1.2), Nielsen–Chuang eq. (5.35) tail bound, and Section 4 maximum separation upper bounds |
| `Papers.arxiv_2511_05372.FarkasTrig` | Trigonometric polynomials `trigPoly` (`f₁`, `f_ℓ`), zero-constant Fourier representations, sign patterns, `ℓ = 3` illustration, Footnote 8 coprimality, and perturbed Farkas dual certificates |
| `Papers.arxiv_2511_05372.NonAdaptiveLower` | Farkas's lemma non-adaptive lower bounds on `F_ℓ` and `F₁`, asymptotic `o(1)` formulations, headline separation theorems (`fourPhase_adaptive_vs_nonAdaptive_separation`, `generalPhase_adaptive_vs_nonAdaptive_separation`, `separation_ratio_tendsto_two`), and concrete non-vacuity witness `concrete_fourPhase_witness` |

## Formalization Mapping

Every mathematical definition and result in the source paper (`main.tex`, lines 1–633) is mapped 1:1 below:

| Paper Section / Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2511_05372.*`) |
| :--- | :--- |
| Sec. 1.1, eqs. (1)–(2) (QPE state & product factorization) | `qpeState`, `norm_qpeState`, `qpe_product_state_factorization`, `qpe_exact_kBit_recovery` |
| Sec. 1.1 (Principle of Deferred Measurement) | `AdaptiveProtocol`, `AdaptiveCircuit`, `AdaptiveProtocol.exists_equivalent_circuit` |
| Sec. 1.2, eq. (3) & `C(U_φ)` from single `U_φ` | `phaseGate`, `ctrlPhaseGate`, `cswapZeroGate`, `ctrlPhaseGate_via_single_phaseGate` |
| Sec. 1.2 (Cat-state flattening & parallel exact QPE) | `catState`, `norm_catState`, `catCNOTUnitary`, `catState_phase_action`, `nonAdaptive_exact_kBit_upper_bound` |
| Sec. 1.3 (Adaptive query lower bound `(1/2 - o(1)) 2^k`) | `adaptive_circuit_lower_bound`, `adaptive_protocol_lower_bound`, `adaptive_generalPhase_lower_bound` |
| Sec. 1.3 & Sec. 2 (Main Theorem 1: factor `4/3` separation on `F₁`) | `fourPhase_adaptive_vs_nonAdaptive_separation`, `concrete_fourPhase_witness` |
| Sec. 1.3 & Sec. 3 (Main Theorem 2: factor `2 · 2^ℓ / (2^ℓ + 1) → 2` separation on `F_ℓ`) | `generalPhase_adaptive_vs_nonAdaptive_separation`, `separation_ratio_tendsto_two` |
| Sec. 2.1 (4-phase set `F₁` & adaptive upper bound `2^{k-1} + 1`) | `fourPhaseSet`, `adaptive_fourPhase_upper_bound` |
| Sec. 2.2, eqs. (5)–(7) (Non-adaptive model & `(N+1)`-dim reduction) | `NonAdaptiveAlgorithm`, `reducedPhaseState`, `NonAdaptiveAlgorithm.hammingWeights`, `nonAdaptive_reduced_inner_eq`, `NonAdaptiveAlgorithm.ofReduced`, `NonAdaptiveAlgorithm.ofProductReduced` |
| Sec. 2.2 (Naive `3/4 · 2^k + 1` & improved `2/3 · 2^k` non-adaptive bounds) | `nonAdaptive_fourPhase_naive_upper_bound`, `nonAdaptive_fourPhase_upper_bound` |
| Sec. 2.3, eqs. (13)–(23) (`f₁`, `\tilde f₁` & `2/3 · 2^k` lower bound via Farkas) | `norm_inner_le_two_sqrt_of_povm_error`, `trigPoly_one_eq_fourier`, `exists_farkas_dual_fourPhase`, `nonAdaptive_fourPhase_lower_bound`, `nonAdaptive_fourPhase_lower_bound_tendsto` |
| Sec. 3.1 (General phase set `F_ℓ` & adaptive upper bound `(2^ℓ - 1) + 2^{k-1}`) | `generalPhaseSet`, `generalPhaseSet_one_eq_fourPhaseSet`, `generalPhaseSet_isKBit`, `card_generalPhaseSet`, `minPhaseGap_generalPhaseSet`, `adaptive_generalPhase_upper_bound` |
| Sec. 3.2, eqs. (26)–(28) (Non-adaptive upper bound `(2^ℓ / (2^ℓ + 1)) 2^k` on `F_ℓ`) | `nearestMultiple`, `two_pow_two_mul_dvd_nearestMultiple`, `abs_nearestMultiple_sub_lt`, `nonAdaptivePhaseInit`, `nonAdaptive_generalPhase_inner_bound`, `nonAdaptive_generalPhase_upper_bound` |
| Sec. 3.3, eqs. (29)–(36) & Footnote 8 (`f_ℓ`, `ℓ = 3` sign pattern, coprimality, `\tilde f_ℓ`, lower bound) | `trigPoly`, `trigPoly_fourier_rep`, `trigPoly_pos_on_subinterval`, `trigPoly_eq_zero_at_grid`, `trigPoly_three_pos_on_intervals`, `coprime_two_pow_add_one`, `farkasShift`, `farkasShift_three`, `shifted_trigPoly_pos_at_zeros`, `exists_farkas_dual_general`, `nonAdaptive_generalPhase_lower_bound`, `nonAdaptive_generalPhase_lower_bound_tendsto` |
| Sec. 4 (Maximum separation for `k`-bit & general phase sets; Nielsen–Chuang eq. (5.35)) | `nonAdaptive_qpe_tail_bound`, `nonAdaptive_general_phaseSet_upper_bound`, `max_separation_kBit_phaseSet`, `max_separation_general_phaseSet` |
| Appendix A, eqs. (37)–(41) (Max angle induced by `C(U_φ) ⊗ I`) | `stateAngle`, `inner_ctrlPhaseGate_norm_sq_ge`, `inner_ctrlPhaseGate_norm_sq_attained`, `stateAngle_ctrlPhaseGate_le`, `stateAngle_ctrlPhaseGate_pair_le` |
| Appendix B, eqs. (42)–(45) (Gram-matrix triangle inequality for state angles) | `gram_trig_identity`, `gram_det_three_nonneg`, `stateAngle_triangle` |

## Upstream Library Reuse

- **CSLib / `cslib-frontier`**:
  - `CslibFrontier.Foundations.Quantum.POVM` (`Cslib.Quantum.POVM`, `prob`, `kronecker`, `reindex`, `const`, `ofReal_prob`, `prob_nonneg`, `sum_prob`, `star_dotProduct_submatrix_mulVec`)
  - `CslibFrontier.Foundations.Quantum.Measurement` (`Cslib.Quantum.ket`, `ket_apply`, `norm_ket`)
  - `CslibFrontier.Foundations.Quantum.Bipartite` (`Cslib.Quantum.prodState`, `prodState_apply`, `norm_prodState`, `kronecker_mulVec_prodState`)
  - `CslibFrontier.Foundations.Quantum.POVM.OutcomeVector` (`POVM.outcomeVector`, `norm_outcomeVector_sq`, `sqrtEffect`, `conjTranspose_sqrtEffect`, `sqrtEffect_mul_self`)
  - `CslibFrontier.Foundations.Quantum.POVM.Postprocessing` (`POVM.map`, `POVM.map_effect`)
  - `CslibFrontier.Foundations.Quantum.DensityMatrix` (`pureState`, `pureState_apply`, `posSemidef_pureState`)
  - `CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2` (`Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self`)
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` (`Matrix.not_exists_nonneg_mulVec_eq_iff`)
- **Mathlib**: `EuclideanSpace`, `Matrix.unitaryGroup`, `Matrix.PosSemidef`, trigonometric/inverse-trigonometric analysis (`Real.sin`, `Real.cos`, `Real.arccos`, `Real.arcsin`), compactness (`IsCompact.exists_isMinOn`), and asymptotic `Filter.Tendsto` machinery.
