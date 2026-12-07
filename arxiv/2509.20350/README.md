# Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity (`arXiv:2509.20350`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of *Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity* by Honghao Fu, Minglong Qin, Haochen Xu, and Penghui Yao (`arXiv:2509.20350`). Every definition, fact, lemma, proposition, and theorem in the compiled source (`main.tex`) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with three minor source-preprint discrepancies documented and resolved via compiling counterexamples and sharp repairs in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity*
- **Author(s)**: Honghao Fu, Minglong Qin, Haochen Xu, Penghui Yao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2509.20350 (`arXiv:2509.20350v2`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All paper declarations live in `namespace Papers.arxiv_2509_20350` across the modules in `Papers/arxiv_2509_20350/`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Normalized trace, Frobenius norm, observables, projectors, `StandardONB`, Pauli bases, quantum maximal correlation, correlation matrices, depolarizing channels, `ChshNoiseModel` |
| `GameDefs.lean` | `MixedQuantumStrategy`, `chshGame`, `chshViolation`, `chshTraceError`, Magic Square (`msRowObs`, `msColObs`, `msTraceError`, `msWinProb`, `msCanonicalTable`), `TwoOfNChshStrategy`, `TwoOfNMagicSquareStrategy` |
| `TraceTest.lean` | Hoeffding's inequality (`fact_hoeffding`) and the i.i.d. CHSH trace test (`prop_chsh_trace_test`) |
| `MatrixRigidity.lean` | Contraction stability (`fact_approx_multiply`), `lemma_closetobservable`, spectral rounding (`fact_sqrt_approx_project`), four-effect near-orthogonality (`lemma_approx0`) |
| `FourPOVMComm.lean` | Jordan-block approximate commutation for four-effect POVMs (`four_povm_projector_comm_bound`, `four_povm_marginals_comm_bound`) |
| `Hypercontractivity.lean` | Discrete Bonami `(2, 4)` hypercontractivity (`hypercontractivity_fin_pow`), degree-1 squaring bridge (`degOne_sq_approx_one`), single-register localization (`lemma_mgs_one_reg`) |
| `PauliAnalysis.lean` | Partial-trace pairing, EPR vectorization, Parseval's identity, `StandardONB` expansion and degree-1 truncation |
| `CorrelationMatrix.lean` | Correlation matrix tensorization (`fact_corr_tensor`), SVD diagonalization (`fact_corr_diag`), depolarized EPR/two-EPR correlation matrices, observable scaling (`lemma_general_obs_scaling`) |
| `QubitGeometry.lean` | Qubit Pauli geometry (`fact_commute_anticommute`, `fact_onb_anticommute`, `fact_onb_to_pauli`, `fact_anti_commute_to_ZX`, `fact_pre_not_separable`, `fact_equiv_to_epr`, `chshNoiseModel_epr_rep`) |
| `LocalUnitary.lean` | Two-qubit local unitary alignment (`lemma_mgs_local_unitary`) |
| `CHSH.lean` | Separable CHSH bound, SOS identity, noisy CHSH value upper bound (`thm_chsh_violation_upper_bound`, `thm_chsh_winProb_upper_bound`), tightness (`thm_chsh_violation_tight`), observable scaling (`prop_chsh_observable_scaling`) |
| `CHSHSelfTest.lean` | Anti-commutation (`prop_chsh_almost_anticommute`), localization, register matching, source-coefficient rigidity, and noisy CHSH self-testing (`thm_chsh_self_test`) |
| `CorrelationSet.lean` | Traceless noisy CHSH correlation disk characterization (`thm_correlation_set_disk_upper`, `thm_correlation_set_disk_boundary`, `thm_correlation_set_disk_achievable`) |
| `TwoOfNCHSH.lean` | 2-out-of-`n` CHSH value upper bound (`thm_two_of_n_chsh_value_upper_bound`), cross-commutation (`lem_two_of_n_chsh_cross_comm`), and parallel rigidity (`thm_two_of_n_chsh_self_test`) |
| `MagicSquare.lean` | Depolarized two-EPR pairing, noisy Magic Square value upper bound (`thm_mgs_winning_rate_upper_bound`), faulty-parity error bound (`lem_mgs_faulty_bounded_error`) |
| `MagicSquareAlgebra.lean` | Consistency extraction (`lem_mgs_consist_row_col`), same-line commutation (`lem_mgs_commute_same_row_col`), triple-product constraints (`lem_mgs_obs_constraint`), off-line anti-commutation (`lem_mgs_anti_commute`) |
| `MagicSquareLocalization.lean` | Canonical-table properties, single-observable localization (`lem_mgs_single_observable_localization`), common-register concentration (`lem_mgs_common_register`) |
| `MagicSquareSelfTest.lean` | Local canonical alignment (`lem_mgs_local_canonical_form`) and noisy Magic Square self-testing (`thm_mgs_self_test`) |
| `MagicSquareTightness.lean` | Optimal canonical Magic Square strategy (`thm_mgs_winning_rate_tight`) and compiling source-note counterexamples |
| `TwoOfNMagicSquare.lean` | 2-out-of-`n` Magic Square value upper bound (`thm_two_of_n_mgs_value_upper_bound`), cross-commutation (`lem_two_of_n_mgs_cross_comm`), and parallel rigidity (`thm_two_of_n_mgs_rigidity`) |
| `Witnesses.lean` | Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for all headline theorems |

## Theorem Mapping (`main.tex`)

| Source label (`main.tex`) | Lean declaration (`Papers.arxiv_2509_20350.*`) |
| :--- | :--- |
| `def:chsh`, `share-state-assumption` | `ChshNoiseModel` |
| `def:magic_square` | `depolarizedTwoEpr`, `isDensityMatrix_depolarizedTwoEpr` |
| `fact:partialtrace`, `vec-epr`, `approx-epr` | `fact_partialtrace`, `fact_vec_epr`, `fact_approx_epr` |
| `Parseval's identity` | `fact_parseval`, `StandardONB.normFrob_sq_eq_sum_pauliCoeff` |
| `def:maximalcorrelation`, Correlation Matrix | `quantumMaximalCorrelation`, `corrMatrix`, `corrMatrixPower` |
| `qylemma7.2`, `qylemma7.3` | `fact_corr_tensor`, `fact_corr_diag` |
| Depolarizing channel | `depolarizingChannel`, `depolarizedEpr`, `depolarizedTwoEpr` |
| `def-chsh`, `def-mgs-game` | `chshGame`, `chshViolation`, `msWinProb`, `msCanonicalTable` |
| `traceless-chsh-vio-upperbound` (Thm. III.3) | `thm_chsh_violation_upper_bound`, `thm_chsh_winProb_upper_bound`, `thm_chsh_violation_tight` |
| `chsh-selftest-main-thm` (Thm. III.5) | `thm_chsh_self_test` |
| `thm-close-to-deg1`, `cor-almost-anti-commute` | `prop_chsh_observable_scaling`, `prop_chsh_almost_anticommute` |
| `lem:single-observable-localization`, `lem:same-register`, `lem:register-matching`, `lem:source-coefficient-rigidity` | `lem_chsh_single_observable_localization`, `lem_chsh_same_register`, `lem_chsh_register_matching`, `lem_chsh_source_coefficient_rigidity` |
| Correlation Set Disk (§3.2) | `thm_correlation_set_disk_upper`, `thm_correlation_set_disk_boundary`, `thm_correlation_set_disk_achievable` |
| `multiple-single-test`, `thm-multiple-self-test` (Thm. III.13) | `TwoOfNChshStrategy`, `thm_two_of_n_chsh_value_upper_bound`, `lem_two_of_n_chsh_cross_comm`, `thm_two_of_n_chsh_self_test` |
| `mgs-upper-bound-winning-rate` (Thm. IV.1) | `thm_mgs_winning_rate_upper_bound`, `thm_mgs_winning_rate_tight` |
| `mgs-self-testing-main-thm` (Thm. IV.2) | `thm_mgs_self_test` |
| `mgs-consist-row-col`, `mag-commute-same-row`, `mgs-obs-constraint`, `claim-mgs-anti-commute` | `lem_mgs_consist_row_col`, `lem_mgs_commute_same_row_col`, `lem_mgs_obs_constraint`, `lem_mgs_anti_commute` |
| `lem:ms-single-observable-localization`, `lem:ms-common-register`, `lem:ms-local-canonical-form` | `lem_mgs_single_observable_localization`, `lem_mgs_common_register`, `lem_mgs_local_canonical_form` |
| `2-of-n-mgs-single`, `2-of-n-thm-rigidity` (Thm. IV.11), `eq:2n-ms-cross-comm` | `TwoOfNMagicSquareStrategy`, `thm_two_of_n_mgs_value_upper_bound`, `lem_two_of_n_mgs_cross_comm`, `thm_two_of_n_mgs_rigidity` |
| `approx_multiply`, `closetobservable`, `general-obs-scaling` | `fact_approx_multiply`, `lemma_closetobservable`, `lemma_general_obs_scaling` |
| `anti-commute-to-ZX`, `sqrt-approx-project`, `commute-anticommute`, `ONB-anitcommute`, `ONBtoPauli`, `pre-not-separable`, `EquivtoEPR` | `fact_anti_commute_to_ZX`, `fact_sqrt_approx_project`, `fact_commute_anticommute`, `fact_onb_anticommute`, `fact_onb_to_pauli`, `fact_pre_not_separable`, `fact_equiv_to_epr` |
| `fact:Hoeffding`, `prop:chsh-trace-test-appendix` | `fact_hoeffding`, `prop_chsh_trace_test` |
| `prop:faultyboundederror`, `lem:approx0`, `mgs-one-reg`, `mgs-local-unitary` | `lem_mgs_faulty_bounded_error`, `lemma_approx0`, `lemma_mgs_one_reg`, `lemma_mgs_local_unitary` |

## Upstream Libraries Used

- **Mathlib**: spectral theorem for Hermitian matrices, continuous functional calculus (`CFC.sqrt`), Loewner order (`Matrix.PosSemidef`), Kronecker products, finite-dimensional inner product spaces, sub-Gaussian concentration.
- **TauCeti**: single-qubit Pauli vector map (`TauCeti.pauli`, `TauCeti.pauliCoord`, `TauCeti.pauli_mul_self`, `TauCeti.trace_pauli`).
- **Cslib / CslibFrontier**: quantum states, density matrices, partial trace (`Cslib.Quantum.IsDensityMatrix`, `partialTraceLeft`, `partialTraceRight`, `POVM`), maximally entangled states (`Cslib.Quantum.maxEntangled`), two-prover games and CHSH (`Cslib.PCP.TwoProverGame`, `TwoProverGame.chsh`), polar decomposition (`Matrix.exists_unitary_polar`), and finite-product Hoeffding bounds (`PMF.pi_abs_sum_div_sub_sum_mul_ge_le`).

## Formalization Notes

During formalization of `arXiv:2509.20350` (`main.tex`), three minor statement-level discrepancies were identified and verified with compiling witnesses under standard Lean axioms in `Papers/arxiv_2509_20350/MagicSquareTightness.lean`. Each has a natural sharp repair matching the paper's own proofs and downstream sections:

1. **Depolarizing channel dimension normalization** (`main.tex:1227–1236`, vs. `main.tex:2966`): The definition at `main.tex:1227–1236` writes `\Delta_\rho^{(m)}(M) = \rho M + (1 - \rho) \mathrm{Tr}(M) I_m` without the `1/m` normalization factor used in `main.tex:2966` (`\Delta_\rho^{(16)}(\Phi^{\otimes 2}) = \rho \Phi^{\otimes 2} + (1 - \rho) I / 16`). As witnessed by `Papers.arxiv_2509_20350.counterexample_depolarizing_missing_dim_factor`, omitting `1/m` yields trace `\rho + (1 - \rho) m \neq 1` whenever `m \ge 2` and `\rho \neq 1`. The formalization uses the trace-preserving definition `depolarizingChannel`.
2. **Parity-test hypothesis in `mgs-obs-constraint` and `claim-mgs-anti-commute`** (`main.tex:3125–3138`): The statements of `mgs-obs-constraint` (`main.tex:3125`) and `claim-mgs-anti-commute` (`main.tex:3134`) cite "the same assumptions as in `mgs-consist-row-col`", which explicitly assumes only consistency-test near-optimality (`msConsistencyPassProb \ge (1 + \rho)/2 - \varepsilon_{\mathrm{win}}`). However, the proofs of both lemmas (in Appendix D) use near-optimality of the full Magic Square winning probability (which includes the parity test via `lem_mgs_faulty_bounded_error`). As witnessed by `Papers.arxiv_2509_20350.counterexample_mgs_consistency_only_not_obs_constraint`, a strategy measuring `X \otimes I` identically on every line and cell achieves zero trace error and exact consistency optimality `(1 + \rho)/2` while violating both the column-3 product constraint (`\lVert P_{0,2} P_{1,2} P_{2,2} + I \rVert_2 = \sqrt{2}`) and off-line anti-commutation (`\lVert \{P_{0,0}, P_{1,1}\} \rVert_2 = 2`). Accordingly, `lem_mgs_obs_constraint`, `lem_mgs_anti_commute`, and `lem_mgs_common_register` take the full Magic Square winning-probability hypothesis matching `mgs-self-testing-main-thm`.
3. **Bob's local unitary conjugation formula in `lem:ms-local-canonical-form` and the proof of `mgs-self-testing-main-thm`** (`main.tex:3191, 3246`, vs. `main.tex:3077, 3382`): At `main.tex:3191` and `main.tex:3246`, Bob's canonicalization is written `U \overline{Q} U^\intercal \approx Q^\star`, whereas transposing `U P U^\dagger \approx P^\star` with `Q \approx P^\intercal` and `(P^\star)^\intercal = P^\star` yields `\overline{U} Q U^\intercal \approx Q^\star` (the form written in the statements of Theorem `mgs-self-testing-main-thm` at `main.tex:3077` and Theorem `2-of-n-thm-rigidity` at `main.tex:3382`). As witnessed by `Papers.arxiv_2509_20350.counterexample_mgs_local_canonical_conjugation`, taking `V = \mathrm{diag}(1, i, 1, 1) \in U(4)`, `P_{i,j} = V^\dagger P^\star_{i,j} V`, and `Q_{i,j} = P_{i,j}^\intercal` gives `V P_{i,j} V^\dagger = P^\star_{i,j}` and `\overline{V} Q_{i,j} V^\intercal = P^\star_{i,j}` identically, while `V \overline{Q_{0,1}} V^\intercal \neq P^\star_{0,1}`. Both `lem_mgs_local_canonical_form` and `thm_mgs_self_test` use the exact unitary conjugation `(U.map star) * Q * Uᵀ`, matching `thm_two_of_n_mgs_rigidity`.
