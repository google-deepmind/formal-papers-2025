# Bias-Class Discrimination of Universal QRAM Boolean Memories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bias-Class Discrimination of Universal QRAM Boolean Memories* by
Leonardo Bohac (`arXiv:2512.17503`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Bias-Class Discrimination of Universal QRAM Boolean Memories*
- **Author(s)**: Leonardo Bohac
- **Copyright**: Copyright © 2025 Leonardo Bohac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17503 (`arXiv:2512.17503v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization models a Universal QRAM (U-QRAM) system with address register $A$ (basis type
`α` with $N = |\alpha|$, instantiated to `Fin n → Bool` with $N = 2^n$ for $n$-qubit address
registers), single-qubit data register $D$ (`Bool`), and $N$-qubit memory register $M$
(`α → Bool`), built directly on canonical quantum-information carriers from `CslibFrontier`
(`Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.POVM`,
`Cslib.Quantum.POVM.densityProb`, `Cslib.Quantum.traceDistance`,
`Cslib.Quantum.helstrom_success_le`, `Cslib.Quantum.Gate.hadamardMatrix`,
`Matrix.kroneckerPow`) and probability/linear-algebra libraries from `Mathlib`
(`ProbabilityTheory.binomial`, `Equiv.Perm.permMatrix`, `Matrix.charpoly`, `Asymptotics.IsTheta`).

## Module Structure

- `Papers/arxiv_2512_17503.lean` — Root export module re-exporting all submodules.
- `Papers/arxiv_2512_17503/Model.lean` — Section 2: U-QRAM basis query unitary `U_UQRAM`,
  involution/unitarity, memory preservation and address locality, phase-oracle reduction
  (Lemma `lem:reduction`), and conditionally i.i.d. repeated queries under persistent memory
  (Corollary `cor:iid`).
- `Papers/arxiv_2512_17503/Ensemble.lean` — Section 3: bias `p(f)` and phase-bias `μ(f)`,
  exact-weight classes `ℱ(m)`, complement symmetry `ρ_{1-p} = ρ_p`, permutation invariance and
  Schur-lemma decomposition on `ℂ^N`, closed-form single-copy ensemble state `ρ_p`
  (Theorem `thm:ensemble-state`), and two-eigenspace / commutativity structure
  (Corollary `cor:eigenstructure`).
- `Papers/arxiv_2512_17503/Discrimination.lean` — Section 4: trace distance
  `D(ρ_{p₀}, ρ_{p₁}) = |μ₀² - μ₁²|`, Helstrom optimality of `{|+⟩⟨+|, Π_⊥}`, exact POVM
  equivalence with applying `H^{⊗ n}` and measuring `0^n` in the computational basis, optimal
  success probability `P_succ = (1 + Δ) / 2` (Theorem `thm:discrimination`), and Deutsch--Jozsa
  and symmetric-bias special cases.
- `Papers/arxiv_2512_17503/MultiQuery.lean` — Section 5: `t`-copy persistent-memory state
  `ρ_p^{(t)}` (including a concrete witness that `ρ_p^{(t)} ≠ ρ_p^{⊗ t}` at `N = 4, m = 1, t = 2`),
  independent separable `{|+⟩⟨+|, Π_⊥}` measurement, exact `Binomial(t, μ²)` distribution of the
  `|+⟩`-count, likelihood-ratio Chernoff bound `P_err(t) ≤ (1/2) exp(-t ξ_cl)`
  (Theorem `thm:multi-query`), and small-bias-gap `t = Θ(1 / ε²)` scaling (Corollary in Section 5).
- `Papers/arxiv_2512_17503/Witnesses.lean` — Concrete 2-qubit (`N = 4`) intended-domain
  non-vacuity witnesses exercising the headline results jointly.

## Statement Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2512_17503.*`) |
| :--- | :--- |
| Def. U-QRAM query on basis memories (`main.tex:126-137`, `eq:uqram-general`) | `uqramPerm`, `uqramMatrix`, `uqramApply`, `uqramApply_basis` |
| Remark: Unitarity (`main.tex:139-141`) | `uqramMatrix_isHermitian`, `uqramMatrix_mul_self`, `uqramMatrix_mem_unitaryGroup`, `norm_uqramApply` |
| Remark: Key properties (`main.tex:152-159`) | `uqramApply_preserves_basis_memory`, `uqramPerm_address_local` |
| Lemma `lem:reduction`: U-QRAM--Phase-Oracle Reduction (`main.tex:163-177`) | `phaseOracle`, `addressState`, `addressState_eq_phaseOracle_mulVec`, `uqram_phase_oracle_reduction` |
| Corollary `cor:iid`: Conditionally i.i.d. repeated queries (`main.tex:202-210`) | `tensorPowState`, `repeatedUqramPerm`, `repeatedUqramPerm_eq_list_prod`, `repeated_uqram_conditionally_iid`, `partialTraceRight_repeated_uqram_output` |
| Remark `rem:gram`: Gram-matrix viewpoint (`main.tex:212-217`) | `inner_addressState` |
| Def. Bias and phase-bias (`main.tex:231-237`) | `bias`, `phaseBias`, `phaseBias_eq_one_sub_two_mul_bias` |
| Remark: Complement symmetry (`main.tex:239-242`) | `addressState_compl`, `phaseBias_compl`, `ensembleState_compl_weight`, `multiQueryEnsembleState_compl_weight` |
| Def. Exact-weight bias class (`main.tex:244-251`) | `exactWeightClass`, `card_exactWeightClass` |
| Theorem `thm:ensemble-state`: Ensemble state structure (`main.tex:267-275`, `eq:rho-p`) | `ensembleState`, `isDensityMatrix_ensembleState`, `ensembleState_perm_invariant`, `exists_eq_smul_one_add_smul_plusProj_of_perm_invariant`, `ensembleState_eq_two_eigenspace` |
| Corollary `cor:eigenstructure`: Two-eigenspace structure (`main.tex:312-320`) | `lambdaPlus`, `lambdaPerp`, `kerPlus`, `ensembleState_mulVec_plusState`, `ensembleState_mulVec_of_mem_kerPlus`, `finrank_span_plusState`, `finrank_kerPlus`, `ensembleState_charpoly`, `ensembleState_eigenspaces_of_ne`, `ensembleState_commute` |
| Theorem `thm:discrimination`: Optimal single-copy discrimination (`main.tex:329-348`) | `biasDelta`, `plusPerpPOVM`, `optimalBiasPOVM`, `hadamardN`, `hadamardZeroTestPOVM`, `hadamardZeroTestPOVM_eq_plusPerpPOVM`, `traceDistance_ensembleState`, `singleCopy_discrimination_success_le`, `optimalBiasPOVM_success_prob`, `optimal_single_copy_discrimination` |
| Remark: Special cases (`main.tex:381-388`) | `deutschJozsa_special_case`, `symmetricBias_special_case` |
| Theorem `thm:multi-query`: Achievable separable multi-query strategy (`main.tex:402-430`) | `multiQueryEnsembleState`, `multiQueryEnsembleState_not_factor_witness`, `separablePlusPerpPOVM`, `plusCount`, `singleShot_plus_prob_const`, `multiQuery_plusCount_law`, `lrtDecide`, `countDecisionError`, `separablePOVM_decisionError_eq_countDecisionError`, `chernoffAffinity`, `chernoffMin`, `chernoffInfo`, `countDecisionError_lrtDecide_le_chernoffMin_pow`, `countDecisionError_lrtDecide_le_exp_chernoffInfo`, `countDecisionError_lrtDecide_eq_zero_of_disjoint`, `multiQuery_separable_strategy` |
| Corollary: Scaling for small bias gap (`main.tex:445-452`) | `posCountDecide`, `smallGap_lrt_and_error`, `smallGap_query_bounds`, `smallGap_exactWeight_scaling`, `minQueriesForError`, `smallGap_minQueries_isTheta` |

## Conventions

- **Non-degenerate address spaces**: Results involving `(1 - μ²) / (N - 1)` explicitly assume
  `2 ≤ Fintype.card α` (corresponding to `n ≥ 1` address qubits so `N = 2^n ≥ 2` and `N - 1 > 0`),
  avoiding division by zero.
- **Eigenvalue degeneracy in Corollary `cor:eigenstructure`**: `ensembleState_charpoly` proves
  `charpoly(ρ_p) = (X - λ_+) (X - λ_⊥)^{N - 1}` unconditionally for all `N ≥ 2` and `m ≤ N`,
  giving algebraic multiplicities `1` and `N - 1` on the orthogonal invariant subspaces
  `span{|+⟩}` and `ker(⟨+|)`. When `λ_+ ≠ λ_⊥` (`N μ² ≠ 1`), `ensembleState_eigenspaces_of_ne`
  identifies the full eigenspaces with `span{|+⟩}` and `ker(⟨+|)`; when `N μ² = 1` (illustrated
  at `N = 4, m = 1` in `ensembleState_four_one_eq_maxMixed`), `ρ_p = (1 / N) I` is maximally
  mixed and the two eigenvalues coincide.
- **Boundary parameters in Chernoff information**: Matching the continuity convention stated in
  Theorem `thm:multi-query`(c), `chernoffAffinity` continuously extends
  `q₀^s q₁^{1 - s} + (1 - q₀)^s (1 - q₁)^{1 - s}` from `(0, 1)` to `[0, 1]`. Both the
  unconditional bound `P_err(t) ≤ (1 / 2) (chernoffMin q₀ q₁)^t` and the exponential bound
  `P_err(t) ≤ (1 / 2) exp(-t ξ_cl)` (when supports are non-disjoint, i.e., `chernoffMin > 0`,
  with `P_err(t) = 0` on disjoint supports for `t ≥ 1`) are proved.
