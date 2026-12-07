# Spectra of Random Graphs with Discrete Scale Invariance (`arXiv:2509.12407`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, asymptotic analyses, random
matrix bounds, and repaired statement discrepancies in Alessio Catanzaro, Rajat Subhra Hazra, and
Diego Garlaschelli, *Spectra of random graphs with discrete scale invariance* (`arXiv:2509.12407`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom
axioms or megatheorems.

## Source & Attribution

- **Title**: *Spectra of random graphs with discrete scale invariance*
- **Author(s)**: Alessio Catanzaro, Rajat Subhra Hazra, Diego Garlaschelli
- **Copyright**: Copyright © 2025 Alessio Catanzaro, Rajat Subhra Hazra, Diego Garlaschelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12407 (`arXiv:2509.12407v2`; no journal DOI assigned); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2509_12407` and in the supporting structured random matrix
modules `PaperLib.Probability.RandomMatrix.{GoeMoments,EvenWalkComparison,BandeiraVanHandel}`
is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including a
complete proof from scratch of Bandeira and van Handel's (2016) nonasymptotic trace-moment,
expectation, and exponential tail bounds for structured symmetric random matrices with independent
bounded entries.

Scope boundaries relative to the informal preprint:
- Numerical eigensolver experiments and plots (`Methods` and `Figures 1–5`, `Figures S1–S6`) are
  empirical illustrations rather than mathematical claims and are not formalized.
- Where the paper passes heuristically from the finite matrix eigenvalue problem `P v_k = λ_k v_k`
  to the continuum integral operator `Π_{α, ε_n}[ν_k] = (λ_k / n) ν_k` (Eq. (6)) and from the
  exact leave-one-out Schur complement to the deterministic self-consistent cavity equation
  (Eq. (S27)), both the exact finite-`n` matrix identities and the exact/asymptotic properties of
  the continuum integral and cavity operators are proved explicitly.
- Statement discrepancies in the source preprint (signs, prefactors, domain endpoints, and the
  sparse-regime entry-scale parameter in the Bandeira–van Handel bounds) are documented with
  compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Structure

All paper declarations reside inside `namespace Papers.arxiv_2509_12407`:

- [`Papers/arxiv_2509_12407.lean`](Papers/arxiv_2509_12407/): root module exporting all paper
  submodules.
- [`Papers/arxiv_2509_12407/Basic.lean`](Papers/arxiv_2509_12407/Basic.lean): Multi-Scale Model connection probability
  `msmLinkProb`, exact coarse-graining identities (`one_sub_prod_one_sub_msmLinkProb`,
  `one_sub_prod_one_sub_msmExpectedMatrix`, `msmGraphMeasure_real_exists_adj`), expected matrix
  `msmExpectedMatrix`, equal-weight eigenvector symmetry and antisymmetric counterexample,
  infinite-mean `paretoMeasure 1 α` moments, sparse scaling `msmScale`, quantile weights
  `detParetoWeight`, and canonical quenched inhomogeneous random graph law `msmGraphMeasure` with
  `A = P + H` (`msmAdjMatrix`, `msmNoiseMatrix`, `Sym2` independence, conditional expectation, and
  entrywise variance).
- [`Papers/arxiv_2509_12407/LaplaceOperator.lean`](Papers/arxiv_2509_12407/LaplaceOperator.lean): continuum integral
  operator `msmIntegralOp`, complex Pareto Laplace transform `paretoLaplaceTransform`, representation
  and quantitative small-`t` and small-`s` remainder bounds on `Complex.upperIncompleteGamma`,
  endpoint/sign/strip counterexamples, and principal eigenmode `principalEigenvalue` (`k = 1`).
- [`Papers/arxiv_2509_12407/LogarithmicSpiral.lean`](Papers/arxiv_2509_12407/LogarithmicSpiral.lean): complex scaling
  exponents `betaPlus`/`betaMinus`, conjugate logarithmic spirals `msmSpiralPlus`/`msmSpiralMinus`,
  continuum eigenfunction `msmEigenfn`, quantitative `msmIntegralOp` asymptotic eigenmode remainder
  bound, principal argument `argNegPi` in `[-π, π)`, admissible frequency predicate
  `IsAdmissibleFreq`, `k = 0` non-existence for large `n`, `k = 1` exact solution, repaired
  `(-1)^{k + 1}` eigenvalue formula with `(-1)^k` counterexample, and intermediate-value existence
  for `k ≥ 2`.
- [`Papers/arxiv_2509_12407/OutlierSpectrum.lean`](Papers/arxiv_2509_12407/OutlierSpectrum.lean): vertical derivative of
  `arg Γ(-α / 2 + i ω)`, unwrapped Weierstrass phase series `msmGammaPhaseSeries` and Gauss
  digamma derivative series, zeroth-order stationary frequency `omegaApprox`, linear frequency
  approximation `approxFreq`, vertical Stirling exponential decay and `approxFreq`-substituted
  asymptotics, `O(log n)` outlier cutoff `outlier_index_lt_of_cutoff`, eigenvector entry formulas
  `msmEigenvecEntry` with repaired hub-scaled identities and counterexamples, and `√n`
  bulk-versus-outlier synthesis `msm_bulk_vs_outlier_scale`.
- [`Papers/arxiv_2509_12407/BulkResolvent.lean`](Papers/arxiv_2509_12407/BulkResolvent.lean): `1 / √n`-scaled resolvent
  `scaledResolvent`, normalized Stieltjes transform `stieltjesTransform`, leave-one-out Schur
  complement and `{0, 1}` cavity decomposition, Herglotz positivity and norm bounds,
  Hoffman–Wielandt sorted-eigenvalue and Lipschitz spectral-measure bounds between `A / √n` and
  `H / √n`, finite-`n` cavity operator `cavityOpFinite`, and Banach fixed-point existence and
  uniqueness for `1 < Im z`.
- [`Papers/arxiv_2509_12407/PoissonCavity.lean`](Papers/arxiv_2509_12407/PoissonCavity.lean): limiting Poisson cavity
  operator `cavityOpLimit`, exact `x^α Γ(1 - α)` fractional-Laplace kernel, weighted-metric Herglotz
  fixed-point existence (`exists_fixedPoint_cavityOpLimit`) and uniqueness
  (`fixedPoint_cavityOpLimit_unique_on_Ici`) in the contraction regime
  `2 * Γ(1 - α / 2) < (Im z)^2`, LePage power-law pushforward
  `map_rpow_neg_inv_volume_Ioi_eq_paretoTailIntensity` and Poisson mapping, Laplace-functional
  convergence `tendsto_laplaceFunctional_rescaledParetoPointProcess` of the rescaled i.i.d.
  `Pareto(1, α)` empirical point process, Campbell's formula `integral_poisson_cavity_eq`, and
  Sokhotski–Plemelj Stieltjes inversion `tendsto_stieltjesTransform_inversion_interval` with `-1 / π`
  sign counterexample.
- [`Papers/arxiv_2509_12407/SpectralNorm.lean`](Papers/arxiv_2509_12407/SpectralNorm.lean): quenched variance profile
  `msmVarProfile`, row-variance standard deviation `msmRowStd`, entrywise scale `msmMaxEntryStd`,
  maximal expected degree `msmMaxDegree`, Bandeira–van Handel expectation, exponential upper-tail,
  degree, and universal `√n` bounds on `‖msmNoiseMatrix‖`, genuine-MSM counterexamples refuting
  literal `σ_* = max √v_{ij}` in the sparse regime, and unconditional exponential lower-tail
  concentration `measureReal_opNorm_msmNoiseMatrix_ge_lower`.
- [Formalization Notes](#formalization-notes): statement discrepancies, counterexamples, and
  repaired formulations.

### Supporting Library Modules

- [`PaperLib/Probability/RandomMatrix/GoeMoments.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/GoeMoments.lean):
  Gaussian Orthogonal Ensemble (`ProbabilityTheory.symmetrizedGaussianMatrix`) entry laws, `Sym2`
  independence, even trace-power Schatten convexity, Sudakov–Fernique expectation bound `2 √M`,
  Gaussian log-Sobolev concentration, and sharp `L^{2p}` operator-norm moment bounds.
- [`PaperLib/Probability/RandomMatrix/EvenWalkComparison.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/EvenWalkComparison.lean):
  closed-walk expansions of `Tr(A^r)`, expectation factorization over unordered vertex pairs
  (`Matrix.IsSymm.sym2Lift`), canonical first-visit spanning-tree encoding, and the Bandeira–van
  Handel combinatorial even-walk comparison theorem.
- [`PaperLib/Probability/RandomMatrix/BandeiraVanHandel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/BandeiraVanHandel.lean):
  Bandeira–van Handel (2016) Theorem 3.1, Corollary 3.12, and Remark 3.13 even trace-power moment,
  exponential tail, and expectation bounds for symmetric and general centered bounded structured
  random matrices.

## Formalization Notes

This section records statement discrepancies identified while formalizing Alessio Catanzaro, Rajat
Subhra Hazra, and Diego Garlaschelli, *Spectra of random graphs with discrete scale invariance*
(`arXiv:2509.12407v2`, `IDRM.tex`).

### 1. Equal-Weight Eigenvector Symmetry at the Antisymmetric Eigenvalue (`IDRM.tex`, line 221)

- **Source statement**: Line 221 states without qualification that if two vertices have equal
  realized fitness `x_i = x_j`, then the `i`-th and `j`-th entries of every eigenvector `v_k` of
  the expected adjacency matrix `P` are equal (`v_k^{(i)} = v_k^{(j)}`).
- **Discrepancy**: Because diagonal entries vanish (`P_{ii} = 0`) while off-diagonal entries satisfy
  `P_{ij} = f_n(x_i, x_i) > 0` for `i ≠ j`, subtracting rows `i` and `j` of `P v = μ v` yields
  `(μ + f_n(x_i, x_i)) (v_i - v_j) = 0`. At the negative eigenvalue `μ = -f_n(x_i, x_i)`, the
  antisymmetric vector `e_i - e_j` is an exact nonzero eigenvector of `P` with `v_i = 1 ≠ -1 = v_j`.
- **Formalized counterexample & sharp statement** ([`Basic.lean`](Papers/arxiv_2509_12407/Basic.lean)):
  - Counterexample: `msmExpectedMatrix_eigenvector_ne_counterexample` (on genuine MSM parameters
    `0 < α < 1`, `n = 2`, `ε = msmScale α 2`, `x = (2, 2)` with `x_k ≥ 1`).
  - Sharp statement: `msmExpectedMatrix_mulVec_sub_eq_zero`,
    `msmExpectedMatrix_eigenvector_eq_of_weight_eq` (`μ ≠ -msmLinkProb ε (x i) (x i)`), and
    `msmExpectedMatrix_eigenvector_eq_of_nonneg_eigenvalue` (`0 ≤ μ`).

### 2. Ordering Direction of Deterministic Pareto Quantile Weights (`IDRM.tex`, lines 235–236)

- **Source statement**: Line 235 writes `x_1 ≤ x_2 ≤ … ≤ x_n` immediately before defining
  `x_j = (n / j)^{1 / α}` on line 236.
- **Discrepancy**: For `0 < α`, `j ↦ (n / j)^{1 / α}` is strictly decreasing on `j ≥ 1`, placing
  the largest weight (the hub node, consistent with lines 366, 434, 846, and 1007) at `j = 1`.
- **Formalized counterexample & sharp statement** ([`Basic.lean`](Papers/arxiv_2509_12407/Basic.lean)):
  - Counterexample: `detParetoWeight_two_lt_one` (`detParetoWeight α 2 2 < detParetoWeight α 2 1`).
  - Sharp statement: `detParetoWeight_strictAnti` and `detParetoWeight_eq_quantile`.

### 3. Upper Endpoint `β = 1` in the Pareto Laplace-Transform Asymptotic (`IDRM.tex`, line 261, Eq. (13))

- **Source statement**: Eq. (13) states `1 - φ_β(t) ~ t^β Γ(1 - β)` as `t → 0^+` for
  `0 ≤ β ≤ 1`.
- **Discrepancy**: At `β = 1`, `Γ(1 - β)` has a simple pole at `0` and `(1 - φ_1(t)) / t` diverges
  logarithmically to `+∞` as `t → 0^+`, so `(1 - φ_1(t)) / t` admits no finite limit.
- **Formalized counterexample & sharp statement** ([`LaplaceOperator.lean`](Papers/arxiv_2509_12407/LaplaceOperator.lean)):
  - Counterexample: `tendsto_one_sub_paretoLaplaceTransform_one_div_atTop` and
    `not_tendsto_one_sub_paretoLaplaceTransform_one_div`.
  - Sharp statement: `norm_one_sub_paretoLaplaceTransform_sub_le` and
    `tendsto_one_sub_paretoLaplaceTransform_div` (valid for all `β : ℂ` with `Re(β) < 1`).

### 4. Sign and Strip Condition in the Incomplete-Gamma Asymptotic (`IDRM.tex`, lines 556–566, Eqs. (S2) and (S3))

- **Source statement**: Supplementary Eq. (S2) (line 558) states
  `Γ(z, s) ~ Γ(z) + s^z / z` as `s → 0^+` for `Re(z) < 0`. Substituting `z = -β` yields line
  565's `Γ(-β) - (ε_n x)^{-β} / β`, and a compensating sign slip on line 566 simplifies
  `1 - β s^β (Γ(-β) - s^{-β} / β) = 2 - β s^β Γ(-β)` to `-β s^β Γ(-β)`.
- **Discrepancy**: From the recurrence `Γ(z + 1, s) = z Γ(z, s) + s^z e^{-s}`, solving for
  `Γ(z, s)` gives `Γ(z) - s^z / z + o(1)` as `s → 0^+` strictly on the strip `-1 < Re(z) < 0`.
  With `+ s^z / z` at `z = -1 / 2`, the difference blows up as `+2 s^{-1 / 2} → +∞`; moreover, for
  `Re(z) ≤ -1` (for instance `z = -3 / 2`), even the two-term additive remainder
  `Γ(z, s) - (Γ(z) - s^z / z)` (used after cancelling the leading term in Eq. (S3))
  diverges as `s → 0^+` because the subleading term `O(s^{1 + Re(z)})` ceases to vanish.
- **Formalized counterexamples & sharp statement** ([`LaplaceOperator.lean`](Papers/arxiv_2509_12407/LaplaceOperator.lean)):
  - Counterexamples: `upperIncompleteGamma_plus_sign_counterexample`,
    `not_tendsto_upperIncompleteGamma_add`,
    `upperIncompleteGamma_neg_three_halves_counterexample`, and
    `not_tendsto_upperIncompleteGamma_sub_neg_three_halves`.
  - Sharp statement: `norm_upperIncompleteGamma_sub_le` and
    `tendsto_upperIncompleteGamma_sub` (for `-1 < Re(z) < 0`).

### 5. Sign Exponent in the Outlier Eigenvalue Formula (`IDRM.tex`, lines 305 and 622, Eqs. (19) and (S11))

- **Source statement**: Eqs. (19) and (S11) write
  `λ_k = (-1)^k α |Γ(-α / 2 + i ω_k)| n^{1 / 2}` for admissible frequencies satisfying
  `arg Γ(-α / 2 + i ω_k) = (ω_k / α) ln n - k π` (`k ≥ 1`).
- **Discrepancy**: At the principal admissible root `k = 1, ω_1 = 0`, `Γ(-α / 2) < 0` gives
  `arg Γ(-α / 2) = -π` and `σ^+(0) = -α Γ(-α / 2) n^{1 / 2} > 0`, whereas `(-1)^1` produces a
  strictly negative value. Substituting `arg Γ(-α / 2 + i ω_k) = (ω_k / α) ln n - k π` into
  `σ^+(ω_k) = -α Γ(-α / 2 - i ω_k) n^{1 / 2} exp(i (ω_k / α) ln n)` yields `-(-1)^k = (-1)^{k + 1}`.
- **Formalized counterexample & sharp statement** ([`LogarithmicSpiral.lean`](Papers/arxiv_2509_12407/LogarithmicSpiral.lean)):
  - Counterexample: `counterexample_eigenvk_sign`.
  - Sharp statement: `msmSpiralPlus_eq_of_isAdmissibleFreq`.

### 6. Prefactor, Sign, and Cosine Argument in the Hub-Scaled Eigenvector Formulas (`IDRM.tex`, lines 1005–1014)

- **Source statement**: The hub-scaled eigenvector equations in the Supplementary Information
  (`IDRM.tex`, lines 1005–1014) rewrite `v_k^{(j)}` in terms of `λ_k` as
  `v_k^{(j)} = ((-1)^{k + 1} λ_k / √j) (α / 4 + ω_k^2 / α) cos((i ω_k / α) ln j)`, with hub entry
  `v_k^{(1)} = (-1)^{k + 1} λ_k (α / 4 + ω_k^2 / α)`.
- **Discrepancy**: Comparing directly with the preceding Supplementary eigenvector expression
  (cf. Eq. (24)) and
  `λ_k = Re(σ^+(ω_k)) = -α √n Re(Γ(-α / 2 - i ω_k) exp(i (ω_k / α) ln n))` shows three algebraic
  transcription slips: (i) dividing out `-α √n` leaves a factor `λ_k / α` rather than `λ_k`,
  (ii) no extra `(-1)^{k + 1}` sign factor appears once `λ_k` carries its true sign, and
  (iii) `Re(j^{i ω_k / α}) = cos((ω_k / α) ln j)` rather than `cos((i ω_k / α) ln j) = cosh((ω_k / α) ln j)`.
- **Formalized counterexamples & sharp statements** ([`OutlierSpectrum.lean`](Papers/arxiv_2509_12407/OutlierSpectrum.lean)):
  - Counterexamples: `counterexample_eigenvec_missing_inv_alpha`,
    `counterexample_eigenvec_spurious_sign`, and `counterexample_eigenvec_spurious_I`.
  - Sharp statements: `msmEigenvecEntry_eq_repaired`, `msmEigenvecEntry_one_eq_repaired`, and
    `msmEigenvecEntry_eq_first_mul_cos`.

### 7. Sokhotski–Plemelj Sign Under `(A_n / √n - z I)⁻¹` (`IDRM.tex`, line 909)

- **Source statement**: After defining the resolvent as `G(z) = (A_n / √n - z I)⁻¹` (lines 807,
  830, and 895), line 909 writes the Sokhotski–Plemelj inversion formula with a minus sign:
  `ρ_H(λ) = -(1 / π) lim_{ε → 0^+} Im g(λ + i ε)`.
- **Discrepancy**: Under the sign convention `(M - z I)⁻¹ = ∫ (t - z)⁻¹ dμ(t)` (as opposed to
  `(z I - M)⁻¹`), `Im((t - (λ + i ε))⁻¹) = +ε / ((t - λ)^2 + ε^2) > 0` for `ε > 0`, so Stieltjes
  inversion carries `+1 / π`; with `-1 / π`, the recovered spectral mass is negative.
- **Formalized counterexample & sharp statement** ([`PoissonCavity.lean`](Papers/arxiv_2509_12407/PoissonCavity.lean)):
  - Counterexample: `counterexample_stieltjes_inversion_minus_sign`.
  - Sharp statement: `tendsto_stieltjesTransform_inversion_interval`.

### 8. Sparse-Regime Entry-Scale Parameter `σ_*` in the Bandeira–van Handel Bounds (`IDRM.tex`, lines 919–929, Eqs. (S35) and (S36))

- **Source statement**: Lines 919–929 define `σ_* := max_{i ≠ j} √v_{ij}` with
  `v_{ij} = p_{ij}(1 - p_{ij})` and state universal-constant expectation and tail bounds
  `𝔼‖H‖ ≤ C(σ + σ_* √(log n))` (Eq. (S35)) and
  `ℙ(‖H‖ ≥ (1 + ε) 2 √2 σ + t) ≤ n exp(-t^2 / (c_ε σ_*^2))` (Eq. (S36)).
- **Discrepancy**: Standardized centered Bernoulli variables `(A_{ij} - p_{ij}) / √v_{ij}` do not
  have uniformly bounded sub-Gaussian norm as `p_{ij} → 0^+`; in Bandeira and van Handel (2016),
  Corollary 3.12 and Remark 3.13, the parameter multiplying `√(log n)` and governing the Gaussian
  tail denominator is the `L^∞` entry bound `max_{i ≠ j} ‖H_{ij}‖_∞ ≤ 1` (as subsequently used in
  lines 939 and 946–956), not the entry standard deviation `max_{i ≠ j} √v_{ij}`. Under the
  standing MSM scaling `ε_n = n^{-1 / α}` (`α = 1 / 4 ∈ (0, 1)`) and Pareto-supported weights
  `x_i ≥ 1`, both Eqs. (S35) and (S36) with literal
  `σ_* = max_{i ≠ j} √v_{ij}` fail for every choice of constants `C > 0` and `c_ε > 0`.
- **Formalized counterexamples & sharp statements** ([`SpectralNorm.lean`](Papers/arxiv_2509_12407/SpectralNorm.lean)):
  - Counterexamples: `counterexample_msm_exp_literal_sigma_star` and
    `counterexample_msm_tail_literal_sigma_star`.
  - Sharp statements: `integral_opNorm_msmNoiseMatrix_le_of_abs_le`,
    `integral_opNorm_msmNoiseMatrix_le`, `measureReal_opNorm_msmNoiseMatrix_ge_le_of_abs_le`,
    `measureReal_opNorm_msmNoiseMatrix_ge_le`, `integral_opNorm_msmNoiseMatrix_le_maxDegree`, and
    `integral_opNorm_msmNoiseMatrix_le_sqrt_n`.
