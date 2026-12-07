# Growing Avoiders from the Right: An Operator-Theoretic Approach

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Reza Rastegar, *Growing Avoiders from the Right: An Operator-Theoretic
Approach* (`arXiv:2511.06118v4`, source file
`main6_fixed_continuity_issue.tex`).

## Source & Attribution

- **Title**: *Growing Avoiders from the Right: An Operator-Theoretic Approach*
- **Author(s)**: Reza Rastegar
- **Copyright**: Copyright © 2025 Reza Rastegar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06118 (`arXiv:2511.06118v4`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2511_06118.lean`: Public entry module re-exporting all six paper modules.
- `Papers/arxiv_2511_06118/RightInsertion.lean`: Right insertion `ins(π, r)` on `Equiv.Perm (Fin n)`
  and the inductive Lehmer-code bijection with explicit cardinality `n!` and unique factorization
  (`def:right-insertion`, `lem:lehmer`).
- `Papers/arxiv_2511_06118/Frontier.lean`: `(k - 1)`-partial occurrences, contiguous forbidden rank
  intervals, pruned frontier `𝓕_v(π)`, state space `X_v`, legal insertion closure, and frontier
  monotonicity (`def:frontier-v`, `lem:frontier-finite-sound`, `lem:frontier-intervals`,
  `def:state-space-v`, `lem:legal-preserves-Av`, `lem:frontier-monotone`).
- `Papers/arxiv_2511_06118/WeightedBanach.lean`: Specialization of canonical
  `SequenceSpace.WeightedLp` and `SequenceSpace.WeightedC0`
  (`PaperLib.Analysis.SequenceSpace.WeightedC0`) to `𝓑_{θ,κ}`, `𝓑_{θ,κ}⁰`, and `ℓ¹(X, w)`,
  canonical duality pairing, Dirac atoms, and isometric equivalence
  `WeightedL1 hw ≃ₗᵢ[ℂ] StrongDual ℂ (WeightedC0 hw)` (`def:two-parameter`, `subsec:main`).
- `Papers/arxiv_2511_06118/TransferOperator.lean`: Abstract `RightVisibleSystem`, transfer operators
  `T_z` for all `0 < θ < 1` and `0 < κ < 1`, boundedness on `‖z‖ ≤ r₀`, finite-core/tail
  decomposition, tail contraction, finite-rank compactness, essential spectral radius bound and
  quasi-compactness, and the all-permutations witness plus discontinuity of the counting functional
  (`def:RV-system`, `lem:Tvz-bounded`, `lem:tail`, `prop:quasi`, `rem:noncontinuous-count`).
- `Papers/arxiv_2511_06118/DualOperator.lean`: `𝓑_{θ,κ}⁰`-invariance (`lem:B0-invariant`), Banach
  adjoint `T_1^*` with uniqueness and exact operator norm identity `‖T_1^*‖ = ‖T_1|_{𝓑_{θ,κ}⁰}‖`
  (`def:dual-operator`), Theorem `thm:RV-abstract` together with its Neumann-series resolvent
  inverse `neumannSeries_dualRVTransferOp` / `abstract_rightVisible_growth_neumann`, Remark
  `avoidance_admissibleRanks_nonempty` (`2 ≤ v.size`), and specialization `avoidanceGrowthSystem v`
  (`cor:SW-from-RV`).
- `Papers/arxiv_2511_06118/CountingSeries.lean`: Dual coordinate push-forward formula
  (`\eqref{eq:T_v1}`), forward and snoc legal insertion histories (`ForwardHistory`, `SnocHistory`,
  `legalHistoryCount`), iterate counting identities (`tsum_iterate_dualRVTransferOp_dirac`,
  `lem:Tv-iterates-count`), generating series summability, analyticity ↔ finite `limsup`
  exponential growth rate, and operator-Neumann representation (`thm:MT-operator`,
  `cor:SW-from-RV`), plus `n!` history count and zero-radius divergence of `∑ n! z^n` for
  `allPermGrowthSystem` (`rem:noncontinuous-count`).

## Statement Correspondence

All line numbers refer to `main6_fixed_continuity_issue.tex`
(`arXiv:2511.06118v4`).

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Definition `def:right-insertion` | Section 2.1 (L130–137) | `rightInsert`, `rightInsert_last`, `rightInsert_castSucc`, `rightInsertStepEquiv` |
| Lemma `lem:lehmer` | Section 2.1 (L141–149) | `rightInsertSeq`, `rightInsertEquiv`, `rightInsertSeq_bijective`, `card_lehmerTuple`, `existsUnique_rightInsertSeq` |
| Definition `def:frontier-v` | Section 2.2 (L164–207) | `IsPartialOccurrence`, `forbiddenRanks`, `frontier`, `allForbiddenRanks`, `legalRanks` |
| Lemma `lem:frontier-finite-sound` | Section 2.2 (L212–218) | `card_frontier_le`, `mem_legalRanks_iff_avoidsPattern_rightInsert`, `avoidsPattern_rightInsert_of_notMem_allForbiddenRanks` |
| Lemma `lem:frontier-intervals` | Section 2.2 (L268–279) | `forbiddenRanks_nonempty`, `forbiddenRanks_eq_Icc`, `forbiddenRanks_eq_empty_or_Icc` |
| Definition `def:state-space-v` | Section 2.3 (L358–386) | `AvoidanceState`, `AvoidanceState.empty`, `AvoidanceState.frontier`, `AvoidanceState.frontierSize`, `AvoidanceState.admissibleRanks`, `AvoidanceState.card_admissibleRanks_le` |
| Lemma `lem:legal-preserves-Av` | Section 2.3 (L394–400) | `AvoidanceState.avoids_rightInsert_of_mem_admissibleRanks`, `AvoidanceState.step`, `avoidance_admissibleRanks_nonempty` |
| Lemma `lem:frontier-monotone` | Section 2.3 (L422–449) | `isPartialOccurrence_rightInsert_iff`, `forbiddenRanks_liftPartialEmb`, `frontier_monotone_of_rightInsert`, `AvoidanceState.frontierSize_le_step` |
| Definition `def:two-parameter` | Section 3 (L536–544) | `WeightedLInf`, `RightVisibleSystem.weight` |
| Lemma `lem:Tvz-bounded` | Section 3 (L559–561) | `rvTransferOp`, `norm_rvTransferOp_le`, `exists_radius_norm_rvTransferOp_le`, `exists_kappa_norm_rvTransferOp_le`, `exists_kappa_norm_avoidanceTransferOp_le` |
| Lemma `lem:tail` | Section 4.2 (L714–724) | `coreProj`, `tailProj`, `tailBlock`, `exists_cutoff_norm_tailBlock_lt_one` |
| Proposition `prop:quasi` | Section 4.3 (L776–783) | `corePerturbation`, `hasFiniteRange_corePerturbation`, `isCompactOperator_corePerturbation`, `essentialSpectralRadiusReal_rvTransferOp_le`, `isQuasiCompactOperator_rvTransferOp` |
| Lemma `lem:B0-invariant` | Section 4.4 (L860–862) | `WeightedC0`, `tendsto_cofinite_iff_forall_length_le`, `rvTransferOp_mem_weightedC0`, `avoidanceTransferOp_mem_weightedC0`, `rvTransferOpC0`, `norm_rvTransferOpC0_le` |
| Definition `def:dual-operator` | Section 4.4 (L957–968, L972–974) | `WeightedL1`, `toStrongDualEquiv`, `pairing`, `dualRVTransferOp`, `pairing_dualRVTransferOp`, `dualRVTransferOp_unique`, `norm_dualRVTransferOp_le`, `norm_dualRVTransferOp_eq` |
| Lemma `lem:Tv-iterates-count` | Section 4.4 (L1006–1032) | `dualRVTransferOp_apply`, `SnocHistory`, `ForwardHistory`, `forwardHistoryEquivSnoc`, `iterate_dualRVTransferOp_dirac_apply`, `summable_iterate_dualRVTransferOp_dirac`, `tsum_iterate_dualRVTransferOp_dirac`, `avoidsCount`, `summable_iterate_dualAvoidanceTransferOp_dirac`, `tsum_iterate_dualAvoidanceTransferOp_dirac` |
| Theorem `thm:MT-operator` | Section 4.4 (L1178–1188) | `avoidanceGeneratingSeries`, `avoidanceCount_pow_one_div_le`, `limsup_avoidanceCount_rpow_le`, `limsup_avoidanceCount_rpow_lt_top`, `avoidanceGeneratingSeries_summable`, `avoidanceGeneratingSeries_analyticOnNhd`, `avoidanceGeneratingSeries_analytic_iff_limsup_lt_top`, `avoidanceGeneratingSeries_eq_neumann_tsum` |
| Definition `def:RV-system` | Section 4.5 (L1230–1263) | `RightVisibleSystem`, `ForwardHistory`, `legalHistoryCount`, `avoidanceGrowthSystem` |
| Theorem `thm:RV-abstract` | Section 4.5 (L1282–1292) | `abstract_rightVisible_growth`, `neumannSeries_dualRVTransferOp`, `analyticOnNhd_neumannSeries_dualRVTransferOp`, `abstract_rightVisible_growth_neumann` |
| Remark `rem:noncontinuous-count` | Section 4.5 (L1313–1327) | `allPermGrowthSystem`, `rightVisibleSystem_witness`, `not_exists_continuous_counting_functional`, `not_exists_continuous_counting_functional_allPerm`, `legalHistoryCount_allPerm`, `tsum_iterate_dualAllPermTransferOp_dirac`, `not_summable_factorial_series`, `not_analyticOnNhd_factorial_series` |
| Corollary `cor:SW-from-RV` | Section 4.5 (L1330–1332) | `avoidanceGrowthSystem_quasiCompact`, `stanleyWilf_from_rightVisible`, `stanleyWilf_from_rightVisible_neumann` |

## Formalization Notes

None.
