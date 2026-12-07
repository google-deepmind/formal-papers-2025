# A Pure Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Anum Fatima and Gesine Reinert
- **Preprint**: `arXiv:2505.21580v3` (<https://arxiv.org/abs/2505.21580>)
- **Root Lean Module**: `Papers.arxiv_2505_21580` (`Papers/arxiv_2505_21580.lean`)

## Scope

This directory formalizes the mathematical definitions, constructions, intermediate lemmas,
propositions, theorems, corollaries, and theoretical remarks in Sections 2, 3, 5, and Supplementary
Material Sections A, E, and F of `arXiv:2505.21580v3` inside `namespace Papers.arxiv_2505_21580`.
All formalized declarations hold under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms and zero external megatheorems.

- **Formalized mathematical content**:
  - **Sections 2.1–2.3 & F**: Inhomogeneous random graph (`IRG`) likelihood and odds-ratio product
    representation (Eq. (1)), Erdős–Rényi mixture models (`ERMM`), Poissonised degree-corrected
    stochastic blockmodels (`DCSBM`) with Bernoulli–Poisson link approximation bounds (Section 2.1),
    general Stein discrepancies (Eq. (2)), and reproducing kernel Hilbert space (`RKHS`) kernelised
    Stein discrepancies (Section 2.3 and Supplementary Material Section F).
  - **Sections 3.1–3.4 & 5**: Single-edge Glauber perturbations (`x^{(s,1)}`, `x^{(s,0)}`), the
    single-site and full `IRG` Stein operators (Eqs. (3) and (4)), the mean-zero Stein
    characterization (**Proposition 3.1**, Eq. (5)), the `IRG-gKSS` statistic and its closed-form
    RKHS unit-ball supremum evaluation (Eq. (6)), the edge-resampled `IRG-gKSS` estimator (Eq. (8))
    with its multiplicity-count rewrite (Eq. (11)), and the two-sided Monte Carlo `p`-value formula.
  - **Supplementary Material Section E**: Continuous-time Glauber Markov generator on finite simple
    graphs (Section E), detailed balance / reversibility, unique stationarity of the `IRG(p)`
    distribution (**Proposition E.1**), semigroup solution of the `IRG` Stein equation and its
    single-edge difference bound (**Lemma E.2**), cross-expectation comparison identity (Section E),
    expectation and Stein discrepancy bounds between two `IRG` models (**Theorem E.3**),
    specialization to `ERMM` and homogeneous Erdős–Rényi models (**Corollary E.4**), and the network
    triangle-proportion discrepancy bound (**Remark E.5**).
  - **Section 5 & Supplementary Material Section A**: Product graph RKHS interface
    (**Assumption 5.1**) and concrete Moore–Aronszajn constructions of general product graph RKHSs
    and Gaussian vertex-edge histogram RKHSs; exact off-diagonal and diagonal factorizations,
    moments, and covariances of the Stein Gram matrix `h_x(s, s')`; mutual independence of edge
    indicators under `IRG(p)`; centered orthogonal Hoeffding decomposition and exact variance of
    `IRG-gKSS²`; exact variance-positivity characterization and sharp cubic and linear variance
    lower bounds (Eq. (19)); both the ordered-pair Chen–Goldstein–Shao local-dependence
    `1`-Wasserstein bound (Eq. (24)) and the orthogonal Hoeffding `1`-Wasserstein bounds
    (**Theorem 5.2**, Eqs. (10) and (16)); sparse-regime (`p(n) ≫ n⁻²`) and dense-regime asymptotic
    normality in `1`-Wasserstein and Kolmogorov–Smirnov distances (**Remark 5.3(1)** and
    **Remark A.1**); and alternative-model `1`-Wasserstein normal approximation together with
    two-sided rejection and level-`α` asymptotic power lower bounds (**Remark 5.3(2)** and
    **Remark A.2**).
- **Out-of-scope empirical sections**:
  - Section 4 (`EXPERIMENTS`) and Supplementary Material Sections B (`COMPUTATIONAL COMPLEXITY`),
    C (`ADDITIONAL DETAILS AND RESULTS FOR SYNTHETIC EXPERIMENTS`), and D (`REAL DATA APPLICATIONS`)
    consist of empirical `R`/`Python` runtime measurements, synthetic Monte Carlo rejection-rate
    tables/plots, and real-network case studies (Lazega's lawyers, Zachary's karate club,
    Florentine marriage, and Lusseau's dolphins). Note also that the passing prose mention of
    Proposition 2 of Xu and Reinert (2021) for fixed-graph multinomial asymptotics of edge
    resampling (Section 5, line 455) is background discussion rather than a theorem proved in
    `arXiv:2505.21580v3`.

## Canonical Shared Carriers

All definitions and theorems are stated directly on shared upstream carriers:

- **Graphs and `IRG` measures**: `SimpleGraph V`, `SimpleGraph.nonDiagSym2Finset V`,
  `SimpleGraph.inhomogeneousWeight`, `SimpleGraph.inhomogeneousRandomMeasure`, and
  `SimpleGraph.binomialRandom` (`PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous`),
  `SimpleGraph.deleteEdges`, and `SimpleGraph.cliqueFinset`.
- **Reproducing kernel Hilbert spaces and positive semidefinite kernels**: `RKHS ℝ H X ℝ`,
  `RKHS.kerFun`, `RKHS.kernel`, and `RKHS.OfKernel` (`Mathlib.Analysis.InnerProductSpace.Reproducing`),
  together with Schur-product and Gaussian kernel positive semidefiniteness
  (`TauCeti.posSemidef_schur_finset_prod`, `TauCeti.posSemidef_cexp_neg_mul_sq_norm`).
- **Continuous-time Markov generators and reversibility**: `Matrix.IsMarkovGenerator`,
  `NormedSpace.exp`, and `ProbabilityTheory.IsReversibleMeasure`
  (`PaperLib.Probability.MarkovProcess.MatrixUniformization`,
  `PaperLib.Probability.MarkovChain.FiniteMixing`).
- **Optimal transport, Gaussian CDF, Kolmogorov–Smirnov distance, and local-dependence Stein method**:
  `TauCeti.wassersteinEDist 1`, `ProbabilityTheory.gaussianReal 0 1`, `ProbabilityTheory.cdf`,
  `ProbabilityTheory.kolmogorovSmirnovDist`, and the general Chen–Goldstein–Shao local-dependence
  `1`-Wasserstein and Kolmogorov–Wasserstein bounds in
  `PaperLib.Probability.SteinMethod.LocalDependence`.

## Module Map

| Module | Contents | Source Sections (`arXiv:2505.21580v3`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_21580/Defs.lean` | `IRG` odds representation, `ERMM`, Poissonised `DCSBM`, `setEdge`, `edgeDiff`, `maxEdgeDiffNorm` | Sections 2.1, 3, E |
| `Papers/arxiv_2505_21580/KernelStatistic.lean` | `irgSiteSteinOp`, `irgSteinOp`, `steinDiscrepancy`, `kernelSteinDiscrepancy`, `irgGKSS`, `irgGKSSSq`, `resampledIrgGKSSSq`, `irgGKSSPValue` | Sections 2.2–2.3, 3.1–3.4, 5, F |
| `Papers/arxiv_2505_21580/SteinTheory.lean` | Proposition 3.1, Glauber generator & Proposition E.1, Stein solution & Lemma E.2, Theorem E.3, Corollary E.4, Remark E.5 | Sections 3.2, E |
| `Papers/arxiv_2505_21580/ProductKernel.lean` | `IsProductGraphRKHS` (Assumption 5.1), `ProductGraphRKHS`, `GaussianGraphRKHS`, Stein Gram factorizations | Sections 5, A |
| `Papers/arxiv_2505_21580/ProductKernelMoments.lean` | Edge independence under `IRG(p)`, site & Stein Gram moments/covariances, Hoeffding decomposition & exact variance of `irgGKSSSq` | Section A |
| `Papers/arxiv_2505_21580/VarianceBounds.lean` | `variance_irgGKSSSq_pos_iff`, `irgActivePairs`, extremal parameters, sharp cubic/linear variance lower bounds, counterexamples | Sections 5, A |
| `Papers/arxiv_2505_21580/NormalApprox.lean` | `irgStandardizedGKSSSq`, local-dependence Chen–Goldstein–Shao bound, Theorem 5.2 `1`-Wasserstein bounds, `p ≡ 1/2` counterexample | Sections 5, A |
| `Papers/arxiv_2505_21580/SparseAsymptotics.lean` | Uniform sparse `1`-Wasserstein bound, sparse/dense asymptotic normality (Remark 5.3(1), Remark A.1), Kolmogorov–Smirnov bounds | Sections 5, A |
| `Papers/arxiv_2505_21580/AlternativeNormalApprox.lean` | Cross-parameter Hoeffding decomposition, alternative variance positivity, `W₁` normal approximation under `IRG(p₁)` (Remark 5.3(2), Remark A.2) | Sections 5, A |
| `Papers/arxiv_2505_21580/PowerGuarantees.lean` | Two-sided rejection bound, open/closed level-`α` asymptotic power bounds (Remark A.2), concrete Gaussian-kernel witness | Sections 5, A |

Discrepancies identified during formalization (together with compiling counterexamples and repaired
statements) are documented in `## Formalization Notes`.

## Formalization Notes

The notes below record places where a compiled statement or intermediate algebraic expression in
`Paper_arXiv.tex` (`arXiv:2505.21580v3`) requires an additional non-degeneracy hypothesis or a
corrected algebraic coefficient/sign, together with the compiling Lean 4 counterexamples and amended
theorems in `namespace Papers.arxiv_2505_21580`.

---

### 1. Symmetric Edge Probabilities (`p_s = 1 / 2`) in Theorem 5.2 and the Variance Lower Bound

- **Source location (`arXiv:2505.21580v3`)**:
  - Section 5, Theorem 5.2 (Eq. (10), `Paper_arXiv.tex` lines 425–431), and
  - Supplementary Material Section A, Eq. (19) (`Paper_arXiv.tex` lines 643–645 and 850–852).
- **Description**:
  Under Assumption 5.1, `N_0 = |{s ∈ E : p_s ≠ 0, 1}|` (Eq. (9), line 422) excludes boundary
  probabilities `0` and `1`, and Eq. (19) states the variance lower bound
  `σ² ≥ (32 N_0³ / N⁴) d_min⁴ p_min³`. In the distinct-pair covariance formula (Section A, line 815)
  and the fourth sum of `N⁴ σ²` (line 843), however, the leading `O(N_0³)` variance term carries the
  squared asymmetry factor `(1 - 2 p_s)²`, and all single-site centered variables equal
  `(l_s(1, 0) - 1) (1 - 2 p_s) (X_s - p_s)`. When `p_s = 1 / 2` for every `s ∈ E` on `n ≥ 3`
  vertices, every pair is active (`N_0 = N > 0`) and `p_min = 1 / 4 > 0`, yet `(1 - 2 p_s) = 0` on
  every edge, so `IRG-gKSS²(p, X)` is deterministically constant across all graphs on `V`. Hence
  `σ² = 0` (rather than `≥ 32 d_min⁴ p_min³ / N > 0`), and the standardized statistic vanishes
  identically, giving `W₁(Law(W), N(0, 1)) = W₁(δ_0, N(0, 1)) = √(2 / π) > 0` independent of `N`.
  (In the sparse regime `p(n) → 0` of Remark 5.3(1) / Remark A.1, `1 - 2 p_s → 1`, so this
  symmetric degeneracy does not arise asymptotically.)
- **Lean counterexamples**:
  - `Papers.arxiv_2505_21580.irgGKSSSq_eq_const_of_forall_eq_half` and
    `Papers.arxiv_2505_21580.variance_irgGKSSSq_gaussianGraphRKHS_half_eq_zero`
    (`Papers/arxiv_2505_21580/VarianceBounds.lean`), showing `Var(IRG-gKSS²) = 0` on
    `GaussianGraphRKHS (Fin n) 1` at `p ≡ 1 / 2`.
  - `Papers.arxiv_2505_21580.not_exists_uniform_const_irgStandardizedGKSSSq_half`
    (`Papers/arxiv_2505_21580/NormalApprox.lean`), showing that no `n`-independent constant `C₁` can
    satisfy Eq. (10) across all `n ≥ 3` on `GaussianGraphRKHS (Fin n) 1` at `p ≡ 1 / 2`.
- **Amended Lean statements**:
  - Exact variance-positivity characterization:
    `Papers.arxiv_2505_21580.variance_irgGKSSSq_pos_iff` (`σ² > 0` iff there exists `s ∈ E` with
    `0 < p_s < 1` and `p_s ≠ 1 / 2`).
  - Sharp unconditional variance lower bounds incorporating `irgAsymMin` and `irgNonSymPairCount`:
    `Papers.arxiv_2505_21580.variance_irgGKSSSq_ge_cubic`,
    `Papers.arxiv_2505_21580.variance_irgGKSSSq_ge_cubic_of_asym_bound`, and
    `Papers.arxiv_2505_21580.variance_irgGKSSSq_ge_linear`.
  - Quantitative `1`-Wasserstein normal approximation bounds under non-symmetric active pairs
    (`∀ s ∈ irgActivePairs V p, (p s : ℝ) ≠ 1 / 2` or uniform margin `γ ≤ |1 - 2 p_s|`):
    `Papers.arxiv_2505_21580.wassersteinEDist_irgStandardizedGKSSSq_sparse_le`,
    `Papers.arxiv_2505_21580.wassersteinEDist_irgStandardizedGKSSSq_le`,
    `Papers.arxiv_2505_21580.wassersteinEDist_irgStandardizedGKSSSq_le_of_bounds`, and
    `Papers.arxiv_2505_21580.wassersteinEDist_irgAltStandardizedGKSSSq_le` (with the resulting
    null Kolmogorov–Wasserstein calibration remainder `4 (R_0 / √N)^{1/2}` in Remark A.2 formalized
    in `Papers.arxiv_2505_21580.irgPower_level_alpha_ge` and
    `Papers.arxiv_2505_21580.irgPower_level_alpha_closed_ge`).

---

### 2. Diagonal Stein Gram Formula and Propagated Diagonal Moments in Section A

- **Source location (`arXiv:2505.21580v3`)**:
  - Supplementary Material Section A, Eqs. (22)–(23) (`Paper_arXiv.tex` lines 737–753), the
    diagonal mean and variance formulas (lines 821–825), and lines 826–842.
- **Description**:
  In Eqs. (22)–(23), the diagonal entry `h_x(s, s)` of the Stein Gram matrix is written as
  `(1 - x_s) p_s² g_s(0) - x_s (1 - p_s)² g_s(1)` with a minus sign on the `x_s = 1` branch and an
  extra factor `l_s(x_s, ·)` inside the site norm `g_s`, and line 828 evaluates
  `Cov(h_X(s, s), h_X(s, t))` by treating `h_X(s, s)` as `f(X_s)²`. Since
  `h_x(s, s) = ‖A_IRG^(s) K(x, ·)‖_H²` is a squared norm in `H`, it is nonnegative for every graph;
  for unit-diagonal product kernels (`l_s(x_s, x_s) = 1`),
  `‖l_s(1, ·) - l_s(0, ·)‖_{H_s}² = 2 (1 - l_s(1, 0))`, so
  `h_x(s, s) = 2 (1 - l_s(1, 0)) (p_s - x_s)² = 2 (1 - l_s(1, 0)) ((1 - x_s) p_s² + x_s (1 - p_s)²)`.
- **Lean counterexample**:
  - `Papers.arxiv_2505_21580.exists_gaussianGraphRKHS_diag_ne_sub_formula`
    (`Papers/arxiv_2505_21580/ProductKernel.lean`), showing on `GaussianGraphRKHS (Fin 2) 1` at the
    complete graph `G = ⊤` (`x_s = 1`) and `p ≡ 1 / 4` that `h_G(s, s) > 0` whereas the signed
    expression `(1 - x_s) p_s² g_s(0) - x_s (1 - p_s)² g_s(1)` is strictly negative.
- **Amended Lean statements**:
  - `Papers.arxiv_2505_21580.irgSteinKernelMatrix_diag` and
    `Papers.arxiv_2505_21580.irgSteinKernelMatrix_diag_eq_cases`
    (`Papers/arxiv_2505_21580/ProductKernel.lean`).
  - `Papers.arxiv_2505_21580.integral_irgSteinKernelMatrix_diag`,
    `Papers.arxiv_2505_21580.variance_irgSteinKernelMatrix_diag`,
    `Papers.arxiv_2505_21580.cov_irgSteinKernelMatrix_diag_offDiag`, and
    `Papers.arxiv_2505_21580.variance_irgGKSSSq_eq`
    (`Papers/arxiv_2505_21580/ProductKernelMoments.lean`).

---

### 3. Off-Diagonal Stein Gram Variance Coefficient in Section A

- **Source location (`arXiv:2505.21580v3`)**:
  - Supplementary Material Section A, off-diagonal variance formula (`Paper_arXiv.tex` lines
    806–808) and line 841.
- **Description**:
  For `s ≠ s'`, Eq. (30) gives
  `𝔼[h_X(s, s')] = 4 p_s (1 - p_s) p_{s'} (1 - p_{s'}) (l_s(1, 0) - 1) (l_{s'}(1, 0) - 1)` and
  Eq. (31) gives
  `𝔼[h_X(s, s')²] = (l_s(1, 0) - 1)² (l_{s'}(1, 0) - 1)² p_s (1 - p_s) p_{s'} (1 - p_{s'})`.
  Subtracting `(𝔼[h_X(s, s')])²` from `𝔼[h_X(s, s')²]` yields the factor
  `1 - 16 p_s (1 - p_s) p_{s'} (1 - p_{s'})` rather than `1 - 4 p_s (1 - p_s) p_{s'} (1 - p_{s'})`.
  At `p_s = p_{s'} = 1 / 2`, `h_X(s, s')` is deterministically constant with zero variance, where
  `1 - 16 (1/4)(1/4) = 0` vanishes while `1 - 4 (1/4)(1/4) = 3 / 4 > 0`.
- **Lean counterexample**:
  - `Papers.arxiv_2505_21580.variance_irgSteinKernelMatrix_gaussianGraphRKHS_half_eq_zero`
    (`Papers/arxiv_2505_21580/ProductKernelMoments.lean`), on `GaussianGraphRKHS (Fin 3) 1` at
    `p ≡ 1 / 2`.
- **Amended Lean statement**:
  - `Papers.arxiv_2505_21580.variance_irgSteinKernelMatrix_of_ne`
    (`Papers/arxiv_2505_21580/ProductKernelMoments.lean`).

---

### 4. Sign in the Cross-Expectation Stein Comparison Identity

- **Source location (`arXiv:2505.21580v3`)**:
  - Supplementary Material Section E, cross-expectation comparison identity (`Paper_arXiv.tex` line
    1802).
- **Description**:
  With `f_h` solving the `IRG` Stein equation (`A_p f_h(x) = h(x) - 𝔼[h(X)]`, where the semigroup
  solution `f_h` carries a leading minus sign), evaluating at `W ~ IRG(q)` and subtracting
  `0 = 𝔼[A_q f_h(W)]` gives `𝔼[h(W)] - 𝔼[h(X)] = N⁻¹ ∑_{s ∈ E} (p_s - q_s) 𝔼[Δ_s f_h(W)]` rather
  than `(q_s - p_s)`. Taking absolute values immediately yields the absolute-value comparison
  inequality and Theorem E.3, which are unaffected.
- **Lean counterexample**:
  - `Papers.arxiv_2505_21580.exists_irg_integral_sub_ne_swapped_sum_edgeDiff`
    (`Papers/arxiv_2505_21580/SteinTheory.lean`), on `SimpleGraph (Fin 2)`.
- **Amended Lean statement**:
  - `Papers.arxiv_2505_21580.integral_sub_irg_eq_sum_edgeDiff`
    (`Papers/arxiv_2505_21580/SteinTheory.lean`).

## Source & Attribution

- **Title**: *A Pure Hypothesis Test for Inhomogeneous Random Graph Models Based on a Kernelised Stein Discrepancy*
- **Authors**: Anum Fatima, Gesine Reinert
- **Copyright**: Copyright © 2026 Anum Fatima, Gesine Reinert (retained under CC BY 4.0; the source
  preprint notes: *"For the purpose of Open Access, the authors have applied a CC BY public
  copyright licence to any Author Accepted Manuscript version arising from this submission."*).
- **Source**: <https://arxiv.org/abs/2505.21580> (`arXiv:2505.21580v3`, `stat.ML` / `cs.LG` /
  `math.ST` / `stat.TH`, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind
  (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2505_21580.lean` and
  `Papers/arxiv_2505_21580/*.lean`) and companion `README.md` are an AI-generated mathematical
  formalization adapted from `arXiv:2505.21580v3`. Mathematical definitions, statements, and proofs
  have been translated into Lean 4 and organized into modular theories.
- **Non-Endorsement**: No endorsement by, or affiliation with, the original authors or copyright
  holders is implied.
