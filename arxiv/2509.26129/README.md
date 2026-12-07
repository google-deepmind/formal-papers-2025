# Formalization of `arXiv:2509.26129`: Sum of Initial Longest Increasing Sequences in Cycles of a Random Permutation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Ljuben Mutafchiev, *"A Note on the Distribution of the Sum of Lengths of the Initial Longest Increasing Sequences in Cycles of a Random Permutation"* (`arXiv:2509.26129v1`). Every compiled definition, worked example, combinatorial identity, asymptotic estimate, Lemma 1, and Theorem 1 in the paper is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproved hypotheses.

## Formalization Notes

- **Title**: *A Note on the Distribution of the Sum of Lengths of the Initial Longest Increasing Sequences in Cycles of a Random Permutation*
- **Author**: Ljuben Mutafchiev
- **Source**: https://arxiv.org/abs/2509.26129 (`arXiv:2509.26129v1`)

None.

## Source & Attribution

- **Title**: *A note on the distribution of the sum of lengths of the initial longest increasing sequences in cycles of random permutations*
- **Author(s)**: Ljuben Mutafchiev
- **Copyright**: Copyright © 2025 Ljuben Mutafchiev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26129 (`arXiv:2509.26129`, version `arXiv:2509.26129v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers

- Permutations $S_n$: `Equiv.Perm (Fin n)` (`Mathlib.GroupTheory.Perm.Fin`).
- Longest increasing subsequence $L_n(\sigma)$: `Equiv.Perm.lis` (`PaperLib.Probability.IncreasingSubsequence.Basic`).
- Cycle orbits and uniform probability measure $\mathbb{P}$ on $S_n$: `Equiv.Perm.cycleOrbit`, `Equiv.Perm.totalCycleCount`, and `@Equiv.Perm.uniformMeasure (Fin n) ⊤` (`PaperLib.Probability.Combinatorics.RandomPermutation.Basic`).
- Formal exponential generating functions, set-partition exponential formula, Darboux coefficient extraction, and Gamma-ratio asymptotics: `PowerSeries.egf`, `PowerSeries.factorial_smul_coeff_exp_subst_egf`, `Ring.multichoose`, `Combinatorics.Analytic.exists_norm_taylorCoeff_add_cpow_sub_le`, and `Complex.norm_gamma_ratio_div_cpow_sub_one_le`.
- Curtiss's MGF continuity theorem and standard normal law / cumulative distribution function: `ProbabilityTheory.tendsto_gaussianReal_and_moments_of_tendsto_mgf`, `ProbabilityTheory.gaussianReal 0 1`, `ProbabilityTheory.cdf`, and `MeasureTheory.ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2509_26129` and are re-exported by `Papers/arxiv_2509_26129.lean`:

| Module | Mathematical Content & Source Correspondence (`arXiv:2509.26129v1`) |
|:--- |:--- |
| `Defs.lean` | Initial longest increasing sequence length `ilisList` and `ilisPerm` ($l(\sigma)$, Eq. (1)), characterization `ilisList_eq_iff` / `le_ilisPerm_iff`, identity characterization `ilisPerm_eq_self_iff`, and comparison `ilisPerm_le_lis` with `Equiv.Perm.lis` ($L_n(\sigma)$). |
| `Cycles.lean` | Full cycle support decomposition `cycleFinsets` and `orbitFinpartition` ($C_n(\sigma)$, including fixed points), bijection `cycleFinsetsEquivQuotient` with `Quotient (Equiv.Perm.SameCycle.setoid σ)`, minimum-first linear cycle word `cycleWord`, cycle ILIS length `cycleIlis` ($l(c)$), maximum `maxCycleIlis` ($\mathcal{L}_n(\sigma)$), and sum `sumCycleIlis` ($s_n(\sigma)$, Eq. (3)). |
| `PermMeasure.lean` | Discrete probability and expectation API for `@Equiv.Perm.uniformMeasure (Fin n) ⊤`, standardized sum `standardizedSumCycleIlis` ($s_n'$, Eq. (4) of Theorem 1), and complete verification of the worked example `examplePerm` on `Fin 7` (Eq. (2): $l(\tilde{\sigma}) = 3$, $L_7(\tilde{\sigma}) = 4$, $\mathcal{L}_7(\tilde{\sigma}) = 4$, $s_7(\tilde{\sigma}) = 7$). |
| `CycleCounting.lean` | Weight polynomials `fVal` ($f_n(y)$, Eq. (6) of Lemma 1), expectation identity `fVal_div_factorial_eq_expectation`, single-orbit cycle predicate `IsSingleOrbit` and weight `cycleWeight`, set-partition decomposition `permEquivPartitionCycles`, and formal exponential formula `egf_fVal_eq_exp_subst`. |
| `CycleWeightEGF.lean` | Canonical bijection `permEquivSingleOrbit` between $S_k$ and single-orbit $(k+1)$-cycles, exact count `card_filter_le_ilisPerm` ($|\{\rho \in S_k : m \le l(\rho)\}| \cdot m! = k!$), single-orbit weight formula `cycleWeight_succ_div_factorial`, formal differential equation `one_sub_X_mul_derivative_egf_cycleWeight`, and unit-disc convergence `onOpenDisc_egf_cycleWeight`. |
| `MansourIdentity.lean` | Lemma 1 (`mansour_identity_hasSum`, Eq. (7)) and its expectation EGF form (`mansour_expectation_egf_hasSum`, Eq. (8); probability-mass decomposition `sum_pmf_eq_expectation_pow_sumCycleIlis`; coefficient extraction `iteratedDeriv_mansourRHS_zero_div_factorial_eq_expectation`, Eq. (14)); also the Section 2 auxiliary quantities: entire alternating series `seriesH` / `seriesHReal` ($h(y)$, Eq. (16)), exponential integral `singInt` (Eq. (13)), and algebraic-singularity parameters `singExp` and `singAnalyticFactor` (Eq. (12), Eq. (15), and conditions (i)–(iii) on Eq. (9)). |
| `SingularityAsymptotic.lean` | Single algebraic singularity model `algSingFunction` (Eq. (10)), Darboux's single algebraic singularity theorem `darboux_single_algebraic_singularity` / `isEquivalent_darboux_single_algebraic_singularity` (Eq. (11)), and quantitative uniform $O(1/n)$ Darboux ratio bound `exists_uniform_darboux_ratio_Icc_half_three_halves` for real exponents $\kappa \in [1/2, 3/2]$. |
| `MgfAsymptotics.lean` | Moment generating function `mgfStandardizedSumCycleIlis` ($M_n(t)$, Eq. (18)), exponential substitution `expSubst` ($y = e^{t/\sqrt{3e\log n}}$, Eq. (20)), eventual neighborhood inclusion `eventually_expSubst_mem_Ioo`, and asymptotic expansions `isBigO_expSubst_sub_one` (Eq. (21)), `isBigO_exp_expSubst` (Eq. (22)), `isBigO_expSubst_sub_one_mul_exp` (Eq. (23)), `isBigO_gamma_one_add_expSubst_sub_one_mul_exp` (Eq. (24)), and `rpow_natCast_expSubst_eq_exp` / `isBigO_exponent_natCast_rpow` (Eq. (26)). |
| `LimitTheorem.lean` | Theorem 1 (weak convergence `tendsto_standardizedSumCycleIlisLaw` and pointwise CDF limit `tendsto_prob_standardizedSumCycleIlis_le`, Eq. (5)), proved via the Section 2 intermediate asymptotics: uniform expectation asymptotic `exists_uniform_expectation_pow_sumCycleIlis_ratio` / `tendstoUniformlyOn_expectation_pow_sumCycleIlis_ratio` (Eq. (17)), series factor estimate `isBigO_exp_neg_expSubst_sub_one_mul_exp_mul_seriesHReal` (Eq. (25)), unnormalized expectation asymptotic `isEquivalent_expectation_exp_div_sumCycleIlis`, and MGF convergence `tendsto_mgfStandardizedSumCycleIlis` / `exists_pos_tendsto_mgfStandardizedSumCycleIlis` (Eq. (19)). |
