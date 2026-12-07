# Matching Correlated VAR Time Series (`arXiv:2511.18553`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the statistical model, maximum likelihood and linear assignment estimators, cycle determinant and Gaussian tail bounds, convex relaxations, and permutation recovery guarantees from Ernesto Araya and Hemant Tyagi, *Matching correlated VAR time series*.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Ernesto Araya and Hemant Tyagi, *Matching correlated VAR time series* (`arXiv:2511.18553v2`).

### 1. Index Ordering and Summation Limit in Lemma 10

- **Source location**:
  - `analysis.tex:827–840` (Lemma 10)
  - `appendix_proofs.tex:234–466` (Appendix D.4, display equation at lines `457–463`)

#### Description of the discrepancy

In the statement of Lemma 10, the explicit determinant formula is stated for *"any cycle $C_t = (i_1, \ldots, i_t)$, where $t \ge 2$,"* as
$$\det(P^\top P) = \left(\prod_{k=1}^{t-1} \det\left(\sum_{l=0}^{i_k - i_{k-1} - 1} ((A^*)^l)^\top (A^*)^l\right)\right) \left(\det\left(\sum_{l=0}^{i_t - 1} ((A^*)^l)^\top (A^*)^l\right)\right) \ge 1.$$
Two small discrepancies arise between this printed display and the proof construction:

1. **Missing cycle-ordering assumption on the explicit product formula**: Earlier in Section 3.4 (`analysis.tex:654`, see also Remark 8 at `analysis.tex:877–879`), the indices of $C_t$ are ordered strictly decreasingly as $i_1 > i_2 > \dots > i_t$, and the block factorization in Appendix D.4 (`appendix_proofs.tex:254–357`) relies on this strictly decreasing ordering. The statement of Lemma 10 omits $i_1 > i_2 > \dots > i_t$ and quantifies over arbitrary (or canonical $i_1 = \max_k i_k$) $t$-cycles. Without decreasing order, the explicit product formula fails even for non-zero stable $A^*$ (whereas the lower bound $\det(P^\top P) \ge 1$ still holds for every injective cycle because permuting the block columns of $P$ conjugates $P^\top P$ by an orthogonal permutation matrix).
2. **Subscript in the summation upper limit**: In both `analysis.tex:835` and `appendix_proofs.tex:460`, the upper summation limit is printed as $i_k - i_{k-1} - 1$ for $k \in \{1, \ldots, t - 1\}$ (referencing an undefined $i_0$ at $k = 1$, and yielding negative upper limits for $k \ge 2$ when $i_1 > i_2 > \dots > i_t$). The orthogonal blocks $V_1, \ldots, V_{t-1}$ defined in `appendix_proofs.tex:254–357` have heights $i_k - i_{k+1}$, giving the upper limit $i_k - i_{k+1} - 1$.

#### Compiling Lean counterexample

In [`Papers/arxiv-2511.18553/RecoveryBounds.lean`](Papers/arxiv_2511_18553/RecoveryBounds.lean), `Papers.arxiv_2511_18553.det_PtP_formula_counterexample` exhibits a genuine non-degenerate system matrix and canonical $3$-cycle:
- $d = 1$, $A^* = [1/2] \neq 0$ with $\|A^*\|_2 = 1/2 < 1$,
- canonical $3$-cycle $C_3 = (3, 1, 2)$ ($i_1 = 3, i_2 = 1, i_3 = 2$, satisfying `IsCanonicalCycle` and $1 \le i_k \le 3$, violating $i_1 > i_2 > i_3$).

The lemma proves that $\det(P^\top P) = 1$, whereas:
- the product formula with $i_k - i_{k+1} - 1$ (whether $\mathbb{N}$-truncated or signed $\mathbb{Z}$-indexed) evaluates to $0 \neq 1$ because $i_2 - i_3 - 1 = -2$ produces an empty block sum;
- omitting empty/nonpositive factors yields $(5/4) \cdot (5/4) = 25/16 \neq 1$; and
- the literal printed formula with $i_k - i_{k-1} - 1$ (under $i_0 = 0$) likewise evaluates to $0 \neq 1$, or to $105/64 \neq 1$ if the empty factor is omitted.

#### Repaired Lean statements

In [`Papers/arxiv-2511.18553/DeterminantBound.lean`](Papers/arxiv_2511_18553/DeterminantBound.lean):
- `Papers.arxiv_2511_18553.det_transpose_cycleP_mul_cycleP` states and proves the corrected explicit product formula with summation upper limit $i_k - i_{k+1} - 1$ (`Finset.range (r k.castSucc - r k.succ)`) under the decreasing-order hypothesis `StrictAnti r` (and `1 ≤ r k ≤ m`).
- `Papers.arxiv_2511_18553.one_le_det_transpose_cycleP_mul_cycleP` proves `1 ≤ ((cycleP A m r)ᵀ * cycleP A m r).det` for every injective index map `r` (`1 ≤ r k ≤ m`) by permuting columns into strictly decreasing order and applying `one_le_det_transpose_cycleP_mul_cycleP_of_strictAnti`, preserving the downstream proof of Proposition 2 without loss of generality.

## Source & Attribution

- **Title**: *Matching correlated VAR time series*
- **Author(s)**: Ernesto Araya, Hemant Tyagi
- **Copyright**: Copyright © 2025 Ernesto Araya, Hemant Tyagi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18553 (`arXiv:2511.18553v2`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, and algorithmic/metric specifications across `{introduction,problem_setup,analysis,algorithms,appendix_proofs,error_bound_working_file}.tex` (together with the recovery fraction and matrix MSE definitions in `experiments.tex`) are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture hypotheses.

- **Included**:
  - `CVAR(1, d, T; A*, π*, σ)` generative model (`varTrajectory`, `cvarNoiseMeasure`, `cvarMeasure`, `IsCVARData`), the `A* = 0` reduction (`cvarPrimeTraj_zero`), and `σ = 0` noiseless exact recovery (`ae_unique_perm_cvarSharpTraj_zero`, `expected_card_mismatchSet_eq_zero_of_sigma_zero`).
  - Joint observation density (`cvarObsPDFReal`, `cvarMeasure_eq_withDensity`), MLE derivation (Lemma 1), `σ = 0` separability (`ae_unique_perm_and_separable_of_sigma_zero`), fixed-`A` MLE and `A = 0` linear assignment equivalence (`isMLEFixedA_zero_iff_isLAEstimator`), closed-form pseudoinverse `A`-update (Lemma 2 via `mleAEstimator` and `eq_mleAEstimator_of_isMinOn_of_isUnit`), and unordered base-series invariance (`unordBaseMLEObjective`, `isLAEstimator_mul_permMat_transpose_iff`).
  - Convex relaxations (`hyperplaneConstraint`, `simplexConstraint`, `birkhoffConstraint`, Birkhoff–von Neumann theorem), existence of relaxed minimizers, linear assignment rounding, and alternating minimization steps (Algorithms 1–2), plus evaluation metrics (`recoveryFraction`, `mseMat`).
  - Augmenting-cycle decomposition (`card_mismatchSet_le_sum_augmentingCycles`), first-moment mismatch inequality (`expected_card_mismatchSet_le`), `2`-cycle Gaussian variance and tail bounds (Lemma 3, `measure_isAugmentingCycle_two_le`), and general `t`-cycle conditional variance and probability bounds (Proposition 1).
  - Cycle Gram matrix factorization, super-additivity of geometric means (Lemma 6), log-determinant bound (Lemma 5), rank identities (Lemma 7), pseudo-determinant congruence (Lemma 8), Poincaré separation bound (Lemma 9), repaired `det(Pᵀ P)` formula (Lemma 10, see `## Formalization Notes`), block Gershgorin eigenvalue bound (Lemma 11), and Proposition 2.
  - Three-regime recovery guarantees (Theorem 1, Lemmas 12–14) and a concrete non-degenerate `2 × 2` non-symmetric `CVAR(1)` witness (`exampleAStar`, `nonvacuity_main_upper_bound_witness`).
- **Omitted**:
  - Empirical synthetic data experiments, hyperparameter schedules, first-order heuristic iteration plots (`experiments.tex`, `additional_experiments.tex`), and informal future-work discussion (`conclusion.tex`) contain no theorem statements and are not formalized.

## Module and Paper Correspondence

| Lean file | Source sections / labels | Main formal content |
|:--- |:--- |:--- |
| [`Papers/arxiv-2511.18553.lean`](Papers/arxiv_2511_18553/) | All theoretical sections | Root barrel exporting all paper modules |
| [`Defs.lean`](Papers/arxiv_2511_18553/Defs.lean) | `introduction.tex` (`subsec:corr_var_model`, Remarks 1–2); `problem_setup.tex` (`sec:MLE_pi`, `sec:LA`); `algorithms.tex`; `experiments.tex` (metrics) | `colVec`, `trajMatrix`, `shiftMat`, `permMat`, `varTrajectory`, `cvarNoiseMeasure`, `cvarMeasure`, `IsCVARData`, `similarityMat`, `IsLAEstimator`, `laEstimator`, `mismatchSet`, `recoveryFraction`, `mseMat`, convex constraints |
| [`CycleMatrix.lean`](Papers/arxiv_2511_18553/CycleMatrix.lean) | `analysis.tex` (`subsec:analsysis_LA_gen_cycle`, `subsec:proof_Prop_tcycles`, `subsec:proof_prop_det_bound`) | `cycleBlockVec`, `cycleEdgeB`, `cycleP`, `cycleIncidence`, `cycleLaplacian`, `pseudoDet_cycleLaplacian_eq_sq`, `cycleMatrixL`, rank and factorization `L = P (L_{C_t} ⊗ I_d) Pᵀ` |
| [`MLE.lean`](Papers/arxiv_2511_18553/MLE.lean) | `problem_setup.tex` (`lem:MLE_sigma_known`, `lem:MLE_A_pi_fixed_sigma_known`, `rem:unord_base_time_series`, `rem:LA_agnostic_temporal`); `appendix_proofs.tex` (`app:proof_MLE_A_pi_fixed_sigma_known`); `algorithms.tex` (`alg:relaxMLE_round`, `alg:TS_matching_alternating`) | `cvarObsPDFReal`, `cvarMeasure_eq_withDensity`, `cvarNegLogLik`, `ae_unique_perm_and_separable_of_sigma_zero`, `mleAEstimator`, `eq_mleAEstimator_of_isMinOn_of_isUnit`, `unordBaseMLEObjective`, `relaxMLERoundStep`, `alternatingMLEIterate` |
| [`DeterminantBound.lean`](Papers/arxiv_2511_18553/DeterminantBound.lean) | `analysis.tex` (`lem:bound_logarithm_quant`, `lem:superadd_geo_means`, `lem:rank_P_L`, `lem:pseudodet_gen_PLPt`, `lem:bound_PUtPU`, `lem:det_PtP`, `lem:gerschgorin_PtP`, `prop:det_bound`); `appendix_proofs.tex` | `superadd_geo_means`, `det_smul_add_one_rpow_neg_half_le`, `pseudoDet_mul_mul_transpose_exists_basis`, `det_le_l2_opNorm_pow_mul_det_transpose_mul_mul`, `det_transpose_cycleP_mul_cycleP`, `one_le_det_transpose_cycleP_mul_cycleP`, `l2_opNorm_transpose_cycleP_mul_cycleP_le`, `det_cycleMatrixL_bound` |
| [`AugmentingCycles.lean`](Papers/arxiv_2511_18553/AugmentingCycles.lean) | `analysis.tex` (`sec:analysis_upper_bound`, `lem:Gaussian_2cycles`, `eq:2cycle_fin_bound`, `prop:tcycles`, `subsec:proof_Prop_tcycles`); `appendix_proofs.tex` (`app:proof_Gaussian_2cycles`) | `IsAugmentingCycle`, `IsCanonicalCycle`, `augmentingCyclesOf`, `card_mismatchSet_le_sum_augmentingCycles`, `hasLaw_twoCycle_gaussian`, `twoCycle_sigma_bound`, `measure_isAugmentingCycle_two_le`, `barSigmaSq_le_div_pow_three`, `measure_isAugmentingCycle_le` |
| [`RecoveryBounds.lean`](Papers/arxiv_2511_18553/RecoveryBounds.lean) | `introduction.tex` (Remark 2); `analysis.tex` (`eq:first_moment`, `lem:det_PtP`); `problem_setup.tex` (`thm:main_upper_bound`); `error_bound_working_file.tex` (`lem:error_bound_genA_regime1`–`3`) | `expected_card_mismatchSet_eq_zero_of_sigma_zero`, `expected_card_mismatchSet_le`, `sZero`, `lem_error_bound_genA_regime1`–`3`, `main_upper_bound`, `laEstimator_main_upper_bound`, `exampleAStar`, `nonvacuity_main_upper_bound_witness`, `det_PtP_formula_counterexample` |

Supporting paper-independent matrix analysis developed alongside this formalization lives in [`PaperLib/Analysis/Matrix/PseudoDeterminant.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/PseudoDeterminant.lean), [`PaperLib/Analysis/Matrix/BlockGershgorin/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/BlockGershgorin/Basic.lean), and [`PaperLib/Analysis/Matrix/BlockGershgorin/Toeplitz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/BlockGershgorin/Toeplitz.lean).
