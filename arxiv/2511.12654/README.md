# The Ginibre Ensemble Conditioned on an Overcrowding Event

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an
Overcrowding Event* (`arXiv:2511.12654`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Ginibre Ensemble Conditioned on an Overcrowding Event*
- **Author(s)**: Offer Kopelevitch
- **Copyright**: Copyright © 2026 Offer Kopelevitch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12654 (`arXiv:2511.12654v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and
remarks in `GinibreOvercrowdingRMTA2.tex` (`arXiv:2511.12654`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with six
source-preprint statement or proof discrepancies resolved and witnessed in [Formalization Notes](#formalization-notes):

- **Appendices A & B (`TemmeCoefficients.lean`, `TemmeAsymptotics.lean`, `SpecialFunctions.lean`)**:
  incomplete gamma recurrence (`incomplete_gamma_recursion`), exponential tail decay
  (`upperIncompleteGamma_isBigO_exp_neg_half`), two-term `erfc` asymptotics (`erfc_asymptotics`,
  `erfc_neg_eq`), uniform Temme complementary-error-function representation and full
  uniform-in-`z ∈ (0, ∞)` asymptotic series expansion (`q_temme_representation`,
  `q_temme_asymptotic_expansion`, `abs_temmeRemainder_uniform_le`, `q_temme_tendsto_zero`) with
  globally bounded smooth coefficients `temmeCoeff j`, uniform Laplace-type upper and lower tail
  approximations (`incomplete_gamma_upper_asymp`, `incomplete_gamma_upper_asymp_Icc`,
  `incomplete_gamma_lower_asymp`), counterexamples for the Lemma A.3 and Lemma A.5(2) sign
  errata (`q_temme_sign_erratum_counterexample`, `incomplete_gamma_lower_asymp_sign_counterexample`),
  finite Erlang series and monotonicity (`series_rep_of_incomplete`, `incomplete_gamma_monotone`),
  and subexponential growth of the partition function (`partition_function_bound`).
- **Sections 1–2 (`SubsetBijection.lean`, `DeterminantalBounds.lean`, `GinibreMeasure.lean`,
  `GinibreEnsemble.lean`, `GinibreCorrelations.lean`, `MixtureDecompositions.lean`,
  `ConditionedMixtures.lean`, `GeneratingMixtures.lean`, `ConditionedMixtureLaws.lean`,
  `SetDistributionTail.lean`, `SetDistribution.lean`)**: complex Ginibre ensemble
  `ginibreMeasure`, determinantal correlations `ginibre_correlation_eq_det`, Cauchy–Binet
  factorization and unconditioned/conditioned determinantal mixture representations inside and
  outside `D(0, R)` (`ginibre_outer_unconditioned_mixture`, `ginibre_outer_conditioned_mixture`,
  `ginibre_inner_conditioned_mixture`), unit-mass normalization verification and `1/k!`
  counterexample (`ginibreSubsetExp_const_one`, `ginibre_choose_normalization_counterexample`),
  subset-to-partition bijection `subsetToPartitionVec`, tail bounds (`first_bound`,
  `bound_on_big_sum`), and typical-set weights (`set_distribution`).
- **Section 3 (`OvercrowdingProbability.lean`, `OvercrowdingCounterexample.lean`)**:
  overcrowding probability asymptotics (`overcrowding_probability`) using the ground-state outer
  product `groundOuterProd`, exact hole-event boundary identity at $c = 1$
  (`overcrowding_probability_hole`), and counterexamples to the variance-mismatched
  $\mathcal{G}_{N_c}$ hole factor (`overcrowding_hole_factor_counterexample`,
  `overcrowding_theorem_1_1_asymptotic_counterexample`).
- **Section 4 & Main Summary (`BulkRegionsKernel.lean`, `BulkRegionsExteriorKernel.lean`,
  `BulkRegionsDiagonalKernel.lean`, `BulkRegions.lean`, `BulkRegionsCounterexample.lean`,
  `HardWallKernel.lean`, `HardWallEdgeAsymp.lean`, `HardWallLimit.lean`, `HardWallEdge.lean`,
  `MainResults.lean`)**: bulk interior and exterior `O((\log N)/N)` limits
  (`ginibre_regions_interior`, `ginibre_regions_interior_hole`, `ginibre_regions_exterior`),
  hard-wall kernel `hardWallKernel` on `Complex.openRightHalfPlane` and its positive
  semidefiniteness (`hardWallKernel_positive_semidefinite`), edge scaling limit
  (`hard_wall_limit_distribution`, `hardWall_asymptoticallySimilar`,
  `hardWall_asymptoticallySimilar_rhp`), $o(c_N^k)$ asymptotic similarity bridges and
  $k$-point correlation integral identities (`conditional_distribution_summary`,
  `condGinibreOuterSumExp_eq_integral_kPoint`, `condGinibreInnerSumExp_eq_integral_kPoint`),
  region intensity orders (`intensity_orders_summary`), rotational invariance around
  $R e^{i\theta}$ (`condGinibreSumExp_rot_eq`, `rotational_invariance_hardWall`), and formal
  counterexamples for Section 4 discrepancies (`ginibre_regions_normalization_counterexample`,
  `ginibre_regions_interior_normalization_counterexample`, `off_diagonal_inner_kernel_counterexample`,
  `phase_gauge_erratum_counterexample`, `e2_kappa_bound_counterexample`).

### Formalization Notes & Exclusions

- Six statement or proof discrepancies in `GinibreOvercrowdingRMTA2.tex` are resolved with
  proved repairs and compiling counterexamples; see [Formalization Notes](#formalization-notes).
- In Appendix A (`TemmeAsymptotics.lean`), `q_temme_asymptotic_expansion` holds uniformly for all
  $a \ge 1$ and $z \in (0, \infty)$, and `q_temme_tendsto_zero` proves the $z \to 0^+$ boundary
  limit ($\eta \to -\infty$), avoiding Lean's totalized `Real.log 0 = 0` value at $z = 0$.
- Figure 1 (`fig:GinibreSim`) is an empirical simulation scatter plot for $N = 4000$, $R = 0.7$,
  $c = 0.9$ rather than a mathematical claim.
- The unnumbered Introduction display in `GinibreOvercrowdingRMTA2.tex` (lines 85–90) is
  expository commentary substituting Charlier's hole-probability expansion (2024, Theorem 1.7)
  into the mismatched $\mathcal{G}_{N_c}$ factor of Theorem 1.1 and Equation (3.3).

## Module Map

- [Papers/arxiv_2511_12654.lean](Papers/arxiv_2511_12654/) — root export module.
- [TemmeCoefficients.lean](Papers/arxiv_2511_12654/TemmeCoefficients.lean) — Temme change of variables $u \mapsto s$, smooth derivatives $f_k, g_k, c_j$, and global uniform bounds.
- [TemmeAsymptotics.lean](Papers/arxiv_2511_12654/TemmeAsymptotics.lean) — Appendix A Lemma `Q representation` (`q_temme_asymptotic_expansion`, `abs_temmeRemainder_uniform_le`, `q_temme_tendsto_zero`) and sign counterexample.
- [SpecialFunctions.lean](Papers/arxiv_2511_12654/SpecialFunctions.lean) — Appendices A and B (re-exports `TemmeAsymptotics`, Laplace tail bounds, Lemma A.5(2) sign counterexample, Erlang series, partition bound).
- [SubsetBijection.lean](Papers/arxiv_2511_12654/SubsetBijection.lean) — overcrowding count and subset-to-partition bijection.
- [DeterminantalBounds.lean](Papers/arxiv_2511_12654/DeterminantalBounds.lean) — determinantal expectations, `AsymptoticallySimilar`, comparison bounds, and `g_maximum`.
- [GinibreMeasure.lean](Papers/arxiv_2511_12654/GinibreMeasure.lean) — orthonormal basis modes, kernels, and Ginibre measure definition.
- [GinibreEnsemble.lean](Papers/arxiv_2511_12654/GinibreEnsemble.lean) — Ginibre normalization and probability measure proof.
- [GinibreCorrelations.lean](Papers/arxiv_2511_12654/GinibreCorrelations.lean) — `k`-point determinantal correlation formula and finite hole-factor witness.
- [MixtureDecompositions.lean](Papers/arxiv_2511_12654/MixtureDecompositions.lean) — unconditioned outer mixture representation (Proposition 2.1), descending-factorial normalization check (`ginibreSubsetExp_const_one`), and `1/k!` normalization counterexample (`ginibre_choose_normalization_counterexample`).
- [ConditionedMixtures.lean](Papers/arxiv_2511_12654/ConditionedMixtures.lean) — outer slot events and conditioned expectation helpers.
- [GeneratingMixtures.lean](Papers/arxiv_2511_12654/GeneratingMixtures.lean) — polynomial generating identity and Cauchy–Binet subset kernel lemmas.
- [ConditionedMixtureLaws.lean](Papers/arxiv_2511_12654/ConditionedMixtureLaws.lean) — conditioned outer and inner mixtures (Propositions 2.2 and 2.3).
- [SetDistributionTail.lean](Papers/arxiv_2511_12654/SetDistributionTail.lean) — exponential gap and super-logarithmic tail lemmas (`first_bound`, `bound_on_big_sum`).
- [SetDistribution.lean](Papers/arxiv_2511_12654/SetDistribution.lean) — typical-set asymptotic ratio (`set_distribution`).
- [OvercrowdingProbability.lean](Papers/arxiv_2511_12654/OvercrowdingProbability.lean) — partition generating series and Theorem 1.1 (`overcrowding_probability`, `overcrowding_probability_hole`).
- [OvercrowdingCounterexample.lean](Papers/arxiv_2511_12654/OvercrowdingCounterexample.lean) — asymptotic divergence counterexample for the $\mathcal{G}_{N_c}$ hole factor.
- [BulkRegionsKernel.lean](Papers/arxiv_2511_12654/BulkRegionsKernel.lean) — subset-kernel norm bounds and interior kernel convergence.
- [BulkRegionsExteriorKernel.lean](Papers/arxiv_2511_12654/BulkRegionsExteriorKernel.lean) — exterior kernel convergence to `ginibreKernel`.
- [BulkRegionsDiagonalKernel.lean](Papers/arxiv_2511_12654/BulkRegionsDiagonalKernel.lean) — diagonal `O(\log N)` bound and off-diagonal counterexample.
- [BulkRegions.lean](Papers/arxiv_2511_12654/BulkRegions.lean) — Section 4 bulk regions (`ginibre_regions_interior`, `ginibre_regions_interior_hole`, `ginibre_regions_exterior`).
- [BulkRegionsCounterexample.lean](Papers/arxiv_2511_12654/BulkRegionsCounterexample.lean) — Section 4 Part 1 and Part 2 subset-normalization counterexamples.
- [HardWallKernel.lean](Papers/arxiv_2511_12654/HardWallKernel.lean) — `hardWallKernel` on `Complex.openRightHalfPlane`, positive semidefiniteness, gauge invariance, and uniform edge kernel bounds.
- [HardWallEdgeAsymp.lean](Papers/arxiv_2511_12654/HardWallEdgeAsymp.lean) — $E_1$, $E_2$, and $E_3$ edge kernel asymptotics.
- [HardWallLimit.lean](Papers/arxiv_2511_12654/HardWallLimit.lean) — Section 4 edge convergence (`hard_wall_limit_distribution`).
- [HardWallEdge.lean](Papers/arxiv_2511_12654/HardWallEdge.lean) — region intensities, `hardWall_asymptoticallySimilar`, rotational symmetry, and edge proof witnesses.
- [MainResults.lean](Papers/arxiv_2511_12654/MainResults.lean) — `conditional_distribution_summary`, bulk $o(c_N^k)$ bridges, $k$-point correlation integral formulas, and intensity summary.

Upstream shared foundations imported from `PaperLib`:
- `PaperLib.Analysis.Complex.HardySpace.HalfPlane`
- `PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`
- `PaperLib.Analysis.SpecialFunctions.StirlingGamma`
- `PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics`
- `PaperLib.Combinatorics.Partition.LogAsymptotic`

## Formalization Notes

Source: Offer Kopelevitch, *The Ginibre Ensemble Conditioned on an Overcrowding Event*,
`arXiv:2511.12654` (`GinibreOvercrowdingRMTA2.tex`).

Each item below records a mathematical discrepancy in the compiled preprint, references a
formal counterexample verified in Lean 4 under all standing assumptions of the paper, and notes
the corresponding proved statement in the formalization.

### 1. Variance-Mismatched Hole Factor in Theorem 1.1 and Eq. (3.3)

- **Source location**: `GinibreOvercrowdingRMTA2.tex`, Theorem `overcrowding probability`
  (Theorem 1.1, lines 75–83), the unnumbered Introduction Charlier remark (lines 85–90), and
  Eq. (3.3) (`outer eigenvalues prob estimate`, lines 466–468).
- **Discrepancy**: For $c \in (1 - R^2, 1)$, the ground-state outer product appearing in
  $\tilde{P}_{\mathbf{0}}$ is
  $$\prod_{k = N - N_c}^{N - 1} Q(k + 1, N R^2) = \prod_{j = N - N_c + 1}^{N} Q(j, N R^2),$$
  whereas Theorem 1.1 and Eq. (3.3) write $\mathbb{P}_{\mathcal{G}_{N_c}}(\forall \lambda :
  |\lambda| > R) = \prod_{j = 1}^{N_c} Q(j, N_c R^2)$ (which omits the index shift and
  replaces $N R^2$ by $N_c R^2$). When $c < 1$, these factors differ asymptotically by an
  exponential-in-$N^2$ ratio (in particular, the unnumbered Charlier display at lines 85–90
  also inherits this factor when substituting Charlier's hole-probability expansion).
- **Counterexamples**:
  - `overcrowding_hole_factor_counterexample` (`GinibreCorrelations.lean`): finite boundary
    witness at $N = 2$, $m = 1$, $R = 1 / \sqrt{2}$ (satisfying the boundary equality $c =
    1 - R^2 = 1/2$), where $\mathbb{P}_{\mathcal{G}_1}(\forall \lambda : |\lambda| > R) =
    e^{-1/2} \ne 2 e^{-1} = \prod_{j=2}^{2} Q(j, 2 R^2)$.
  - `overcrowding_theorem_1_1_asymptotic_counterexample` (`OvercrowdingCounterexample.lean`):
    asymptotic witness satisfying the strict standing condition $1 - R^2 < c < 1$ at
    $c = 2/3$, $R = 3/5$ ($R^2 = 9/25 > 1/3 = 1 - c$), where the ratio
    $$\frac{\mathbb{P}_{\mathcal{G}_N}(\#\{\lambda : |\lambda| > R\} = N_c)}{\mathbb{P}_{\mathcal{G}_{N_c}}(\forall \lambda : |\lambda| > R) \cdot \sum_{l=0}^{\infty} p(l)\bigl(\tfrac{1-c}{R^2}\bigr)^l}$$
    is unbounded above as $N \to \infty$ (diverging along $N = 12M$).
- **Repaired formalization**: `overcrowding_probability` (`OvercrowdingProbability.lean`) proves
  the $(1 + O((\log^3 N)/N))$ asymptotic formula with `groundOuterProd N (overcrowdingCount c N)
  R`, and `overcrowding_probability_hole` confirms exact agreement with
  $\mathbb{P}_{\mathcal{G}_N}(\forall \lambda : |\lambda| > R)$ at $c = 1$.

### 2. Subset Normalization in Theorem `Ginibre regions` and Lemma 4.1 (Line 575)

- **Source location**: `GinibreOvercrowdingRMTA2.tex`, §1 Notations (line 172), Theorem
  `Ginibre regions` (lines 506–522), and Lemma `determinantal process expectation bound` Eq. (4.2)
  (lines 536–539, proof line 575).
- **Discrepancy**:
  1. *(Missing $1/k!$ factor, line 575)*: Because $\int_{\mathbb{C}^k} f(x_1,\dots,x_k)
     p_m^{(k)}(x_1,\dots,x_k)\,\mathrm{d}x_1\cdots\mathrm{d}x_k$ sums over all $N^{\underline{k}}
     = k!\binom{N}{k}$ ordered distinct $k$-tuples rather than $\binom{N}{k}$ unordered subsets,
     line 575's prefactor $\binom{N}{k}^{-1}$ evaluates to $k!$ rather than $1$ for $f \equiv 1$
     when $k \ge 2$ (whereas a probability expectation over $\mathcal{Y}^{\wedge k}$ requires
     $(N^{\underline{k}})^{-1} = (k!\binom{N}{k})^{-1}$).
  2. *(Interior/outer conditioning denominator, line 507)*: Line 507 defines a single expectation
     $E_f = \mathbb{E}_{\{\lambda_1, \dots, \lambda_k\} \sim \mathcal{G}_{N,c,R}^{\wedge k}}
     f(\lambda_1, \dots, \lambda_k)$ normalized over all $N$ eigenvalues. Under the global
     $(N^{\underline{k}})^{-1}$ normalization, Part 2 holds as stated (`ginibre_regions_exterior`),
     whereas normalizing Part 2 by $(N_c^{\underline{k}})^{-1}$ over the $N_c$ outer points
     (`condGinibreOuterSubsetExp`) fails by a limiting factor $c^{-k} \ne 1$ since roughly
     $(c - (1 - R^2))N$ eigenvalues condense onto $|z| = R$. Conversely, under global
     $(N^{\underline{k}})^{-1}$ normalization, **Part 1 fails** for $k \ge 1$ and $c \in (1 - R^2,
     1)$ by a limiting factor $(1 - c)^k \ne 1$, and requires normalizing over the $N - N_c$ inner
     eigenvalues by $((N - N_c)^{\underline{k}})^{-1}$ (`condGinibreInnerSubsetExp`).
- **Counterexamples**:
  - `ginibre_choose_normalization_counterexample` (`MixtureDecompositions.lean`): witnesses at $N = 2$,
    $k = 2$ that the $\binom{2}{2}^{-1}$-normalized ordered $2$-point expectation of $f \equiv 1$
    evaluates to $2 \ne 1$, and exhibits a compactly supported bounded Lipschitz product bump
    for which the $\binom{2}{2}^{-1}$ and $(2^{\underline{2}})^{-1}$ normalizations disagree.
  - `ginibre_regions_normalization_counterexample` (`BulkRegionsCounterexample.lean`): exhibits
    a radial compactly supported Lipschitz function $f$ supported in $\{|z| > 9/10\}$ at
    $k = 1$, $c = 1/2$, $R = 4/5$, $\varepsilon = 1/10$ for which `condGinibreOuterSubsetExp`
    ($(N_c^{\underline{1}})^{-1} = \binom{N_c}{1}^{-1}$) remains uniformly separated from
    `ginibreSubsetExp` ($(N^{\underline{1}})^{-1} = \binom{N}{1}^{-1}$).
  - `ginibre_regions_interior_normalization_counterexample` (`BulkRegionsCounterexample.lean`):
    exhibits a radial compactly supported Lipschitz function $f$ supported in $\{|z| < 4/5\}$ at
    $k = 1$, $c = 1/2$, $R = 4/5$ for which the global
    `((N.descFactorial 1 : ℝ)⁻¹) * condGinibreInnerSumExp` expectation remains uniformly separated
    from `scaledGinibreSubsetExp (N - N_c) 1 √((N - N_c)/N) f`.
- **Repaired formalization**: `detSubsetExpectation` (`DeterminantalBounds.lean`),
  `condGinibreOuterSubsetExp`, `condGinibreInnerSubsetExp`, and `ginibreSubsetExp`
  (`MixtureDecompositions.lean`) use the descending-factorial probability normalizations
  $(N^{\underline{k}})^{-1}$, $(m^{\underline{k}})^{-1}$, and $((N - m)^{\underline{k}})^{-1}$
  (verified at $f \equiv 1$ by `ginibreSubsetExp_const_one` and
  `detSubsetExpectation_ginibreKernel_const_one`), `determinantal_subset_expectation_bound`
  (`DeterminantalBounds.lean`) incorporates the $1/k!$ cancellation, `ginibre_regions_interior`
  (`BulkRegions.lean`) uses `condGinibreInnerSubsetExp`, `ginibre_regions_exterior`
  (`BulkRegions.lean`) uses $(N^{\underline{k}})^{-1}$, and
  `ginibre_regions_interior_sum_isLittleO` / `ginibre_regions_exterior_sum_isLittleO`
  (`MainResults.lean`) establish the unnormalized $o(c_N^k)$ comparisons.

### 3. Off-Diagonal Interior Kernel Step in Proof of Theorem `Ginibre regions`, Part 1

- **Source location**: `GinibreOvercrowdingRMTA2.tex`, lines 601–602 and 719 (proof of Theorem
  `Ginibre regions`, Part 1).
- **Discrepancy**: Line 601 replaces $x \overline{y}$ by $|xy|$ when forming $\delta_k =
  |\tilde{\phi}_{l_k - n_k}(x)\overline{\tilde{\phi}_{l_k - n_k}(y)} -
  \tilde{\phi}_{l_k}(x)\overline{\tilde{\phi}_{l_k}(y)}|$, which is valid on the diagonal $x = y$
  (and equal-argument rays) but omits the alternating factor $(x\overline{y} / |xy|)^k$. On
  antipodal pairs $(r, -r)$ with $r = \sqrt{1 - c} < R$, $(-1)^{l_k}$ causes adjacent terms to add
  rather than cancel, yielding an $\Omega(\sqrt{N})$ kernel difference instead of the uniform
  $O(\log N)$ bound stated at line 719.
- **Counterexamples**: `off_diagonal_inner_kernel_counterexample` and
  `not_off_diagonal_inner_kernel_O_log` (`BulkRegionsDiagonalKernel.lean`), alongside the valid
  diagonal bound `inner_kernel_diag_diff_le`.
- **Repaired proof**: `ginibre_regions_interior` (`BulkRegions.lean`) proves the $O((\log N)/N)$
  convergence theorem directly via Cauchy–Binet and Gram-determinant perturbation bounds
  (`norm_detSumExpectation_subsetRegionKernel_sub_le` in `BulkRegionsKernel.lean`), without
  relying on a uniform off-diagonal kernel estimate.

### 4. Phase Gauge and $E_2$ Truncation Bound in Proof of Theorem `hard wall limit distribution`

- **Source location**: `GinibreOvercrowdingRMTA2.tex`, lines 800, 815–827, 856, and 876–889
  (proof of Theorem `hard wall limit distribution`).
- **Discrepancies**:
  1. *(Real prefactor and unitary phase gauge, lines 800, 815–827, 876–889)*: Dropping
     imaginary parts when passing from $-\frac{1}{2} R (z + \overline{z} + w + \overline{w})$ to
     $-R \cdot \mathrm{Re}(z + w)$ drops the cross-phase $\exp(i R (\mathrm{Im}(s_0 z) -
     \mathrm{Im}(s_0 w)))$, and lines 876–889 later omit the remaining factor
     $e^{-R\cdot\mathrm{Re}(z+w)}$ when matching with $K_{\mathcal{X}}(z, w)$.
  2. *(Uniform $E_2$ bound, line 856)*: The claim $e^4 / (k_n - 1) \le C / \sqrt{N}$ across
     $\lfloor N R^2 - \delta_N \rfloor < n \le \lfloor N R^2 + \delta_N \rfloor$ with $\delta_N =
     \sqrt{N}\log N$ fails near the left endpoint $n = \lfloor N R^2 - \sqrt{N}\log N \rfloor +
     1$, where $k_n - 1 \asymp \sqrt{N} / \log N$ gives $(\log N) / \sqrt{N}$ rather than
     $O(1/\sqrt{N})$.
- **Counterexamples**: `phase_gauge_erratum_counterexample` (showing at $R = 1/2, c = 1$ that the
  ungauged kernel remains bounded away from both $e^{-R\cdot\mathrm{Re}(z+w)}K_{\mathcal{X}}(z,
  w)$ at $z = w = 1$ and $K_{\mathcal{X}}(z, w)$ at $z = 1 + i, w = 1$) and
  `e2_kappa_bound_counterexample` in `HardWallEdge.lean`.
- **Repaired proof**: `phase_gauge_correct_invariance` (`HardWallEdge.lean`) shows that unitary
  conjugation by `hardWallGaugeFactor` preserves `detCorrelation` exactly while converging to
  $K_{\mathcal{X}}$, and `HardWallEdgeAsymp.lean` proves the true $O((\log^2 N)/N)$ estimate for
  $E_2$, yielding `hard_wall_limit_distribution` at rate $O((\log^2 N)/N)$.

### 5. Sign Error in Appendix A, Lemma `Q representation`

- **Source location**: `GinibreOvercrowdingRMTA2.tex`, Appendix A, Lemma `Q representation`
  (lines 940–950; display at line 943).
- **Discrepancy**: Line 943 writes $Q(a, z) = \frac{1}{2}\operatorname{erfc}(-\eta\sqrt{a/2}) -
  R_a(\eta)$ with $\eta = (\lambda - 1)\sqrt{2(\lambda - 1 - \log\lambda)/(\lambda - 1)^2}$ and
  $\lambda = z / a$. Because $\eta > 0$ for $\lambda > 1$, $-\eta\sqrt{a/2} < 0$ makes
  $\frac{1}{2}\operatorname{erfc}(-\eta\sqrt{a/2}) > 1/2$ and tend to $1$ as $a \to \infty$,
  whereas $Q(a, \lambda a) < 1/2$ and tends to $0$ (making $\frac{1}{2}\operatorname{erfc}
  (-\eta\sqrt{a/2}) - Q(a, \lambda a) \to 1 \ne 0$). The true identity is $Q(a, z) =
  \frac{1}{2}\operatorname{erfc}(+\eta\sqrt{a/2}) + R_a(\eta)$.
- **Counterexample**: `q_temme_sign_erratum_counterexample` (`TemmeAsymptotics.lean`) proves both
  the finite pointwise violation at $a = 1, z = 2$ ($Q(1, 2) = e^{-2} < 1/2 < \frac{1}{2}
  \operatorname{erfc}(-\eta(2)/\sqrt{2})$) and the $a \to \infty$ divergence along $z = 2a$
  ($\frac{1}{2}\operatorname{erfc}(-\eta(2)\sqrt{a/2}) - Q(a, 2a) \to 1$).
- **Repaired formalization**: `q_temme_representation` (`TemmeCoefficients.lean`) and
  `q_temme_asymptotic_expansion` / `abs_temmeRemainder_uniform_le` / `q_temme_tendsto_zero`
  (`TemmeAsymptotics.lean`) prove the full uniform-in-$z \in (0, \infty)$ asymptotic series
  expansion to every truncation order $M \in \mathbb{N}$ with globally bounded coefficients
  `temmeCoeff j` and the $z \to 0^+$ limit.

### 6. Denominator Sign Error in Appendix A, Lemma `Incomplete Gamma estimates` (Part 2)

- **Source location**: `GinibreOvercrowdingRMTA2.tex`, Appendix A, Lemma `Incomplete Gamma
  estimates`, Part 2 (lines 969–972; display at line 971).
- **Discrepancy**: Line 971 writes $\frac{\Gamma(a, \lambda a)}{\Gamma(a)} = 1 -
  \frac{e^{-a(\lambda - 1 - \log\lambda)}}{\sqrt{2\pi}(\lambda - 1)\sqrt{a}}\bigl(1 +
  O(\frac{1}{a} + \frac{1}{a(\lambda - 1)^2})\bigr)$ as $a \to \infty$ with $(1 - \lambda)\sqrt{a}
  \to \infty$. Because $(1 - \lambda)\sqrt{a} \to \infty$ forces $0 < \lambda < 1$, the
  denominator factor $\lambda - 1$ is strictly negative, making the right-hand side strictly
  greater than $1$ while $Q(a, \lambda a) < 1$ for every $a > 0$ and $\lambda \in (0, 1)$. The
  true positive denominator is $1 - \lambda$.
- **Counterexample**: `incomplete_gamma_lower_asymp_sign_counterexample` (`SpecialFunctions.lean`)
  proves both the pointwise violation for every $\lambda \in (0, 1)$ and $a > 0$
  ($Q(a, \lambda a) < 1 < 1 - \frac{e^{-a(\lambda - 1 - \log\lambda)}}{\sqrt{2\pi}(\lambda - 1)\sqrt{a}}$)
  and the asymptotic $a \to \infty$ failure at $\lambda = 1/2$.
- **Repaired formalization**: `incomplete_gamma_lower_asymp` (`SpecialFunctions.lean`) proves the
  uniform lower-tail asymptotic bound with denominator $1 - \lambda$.
