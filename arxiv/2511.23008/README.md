# Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alessia Caponera, Vinicius Ferreira, and Emilio Porcu, *Functional
Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures* (`arXiv:2511.23008`,
`Caponera_arXiv.tex`, submitted 2025-11-28).

All definitions and theorems are verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All declarations
in `Papers/arxiv_2511_23008/` live inside `namespace Papers.arxiv_2511_23008`.

## Formalization Notes

The notes below record discrepancies between literal compiled statements in
`Caponera_arXiv.tex` (`arXiv:2511.23008`, Alessia Caponera,
Vinicius Ferreira, and Emilio Porcu, *Functional Gaussian Fields on Hyperspheres with their
Equivalent Gaussian Measures*) and the mathematically sound formulations verified in Lean 4.

### 1. Index Reversal in Corollary 1 and Eq. (16)

- **Source location**: `Caponera_arXiv.tex`, lines 506–512 (Eq. (16))
  and lines 547–556 (Corollary 1).
- **Note**: In Corollary 1, the displayed inequality
  places $\langle b_l^{(2)} u, u \rangle_{\mathcal{H}}$ in the numerator and
  $\langle b_l^{(1)} u, u \rangle_{\mathcal{H}}$ in the denominator on the left-hand side while
  evaluating $\|(b_l^{(2)})^{-1/2} b_l^{(1)} (b_l^{(2)})^{-1/2} - I\|_{\mathcal{L}_2(\mathcal{H})}^2$
  on the right-hand side (and the proof at line 555 reverses $A = b_l^{(2)}, B = b_l^{(1)}$ when
  invoking Proposition 3.2):
  $$\sum_{l \ge 0} h(l) \left( \frac{\langle b_l^{(2)} u, u \rangle_{\mathcal{H}}}{\langle b_l^{(1)} u, u \rangle_{\mathcal{H}}} - 1 \right)^2 \le \sum_{l \ge 0} h(l) \lVert (b_l^{(2)})^{-1/2} b_l^{(1)} (b_l^{(2)})^{-1/2} - I \rVert_{\mathcal{L}_2(\mathcal{H})}^2.$$
  (Line 505 also prints $(\mathcal{B}_u^{(2)})^{1-2}$ in prose instead of
  $(\mathcal{B}_u^{(2)})^{-1/2}$.)
- **Counterexample (`scalarMarginal_indexSwap_counterexample`, `ScalarMarginalization.lean`)**: On
  $\mathcal{H} = \mathbb{R}$, $d = 1$, $u = 1$, taking the strictly positive $1$-functional
  Schoenberg sequences $b_l^{(2)} = 2^{-(l+1)} I$, $d_l = -2^{-(l+1)} I$ (so
  $\ker(1 + d_l) = \{0\}$), and $b_l^{(1)} = (1 - 2^{-(l+1)}) 2^{-(l+1)} I$ makes both series
  summable with $\sum_{l \ge 0} h(l)\|d_l\|_{\mathcal{L}_2(\mathcal{H})}^2 < \infty$, yet
  for every $l \ge 0$ the swapped left-hand side term satisfies
  $h(l) \|d_l\|_{\mathcal{L}_2(\mathcal{H})}^2 <
  h(l) \bigl(\frac{\langle b_l^{(2)} u, u \rangle}{\langle b_l^{(1)} u, u \rangle} - 1\bigr)^2$
  and the infinite sum inequality strictly fails as well.
- **Formalization**: Keeping consistent indices—$b_l^{(1)}$ in the numerator and $b_l^{(2)}$ in the
  denominator on the left-hand side—makes the levelwise, summed, and Gaussian `MeasureEquiv`
  conclusions valid (`mul_sq_inner_div_sub_one_le`, `summable_and_tsum_scalarMarginal_le`,
  `measureEquiv_map_scalarProj_of_summable_hs`).

### 2. Fixed Denominator Exponent in Multiquadratic Eq. (21) (Proposition 3.3)

- **Source location**: `Caponera_arXiv.tex`, lines 579–595 (Proposition 3.3, Eq. (21)).
- **Note**: Eq. (21) writes the bivariate multiquadratic kernel with fixed numerator exponent
  $2$ and denominator exponent $1$:
  $$\varphi_{i,j,M}(\theta \mid \alpha, \rho, \sigma) = \rho_{i,j} \sigma_i \sigma_j \frac{(1 - \alpha_{i,j})^2}{1 + \alpha_{i,j}^2 - 2\alpha_{i,j}\cos\theta},$$
  whereas the Schoenberg coefficients in the proof of Proposition 3.3,
  $$b_n(i, j) = \rho_{i,j} \sigma_i \sigma_j \binom{d + n - 2}{n} \alpha_{i,j}^n (1 - \alpha_{i,j})^{d - 1},$$
  sum via the Gegenbauer generating function for general $d \ge 2$ (`hasSum_multiquadraticSchoenbergEntry_gegenbauer`) to
  $$\rho_{i,j} \sigma_i \sigma_j \frac{(1 - \alpha_{i,j})^{d - 1}}{(1 + \alpha_{i,j}^2 - 2\alpha_{i,j}\cos\theta)^{(d - 1)/2}},$$
  which coincides with literal Eq. (21) only at $d = 3$ (`multiquadraticExactKernel_three_eq_literal`).
- **Counterexample (`multiquadratic_d2_ne_literal_counterexample`, `Multiquadratic.lean`)**: For valid
  parameters on $\mathbb{S}^2$ ($d = 2$, $\alpha_{11} = \alpha_{22} = 1/2$, $\alpha_{12} = 1/4$,
  $\rho_{12} = 1/2$, $\sigma_1 = \sigma_2 = 1$), at $i = j = 0$ and $\theta = \pi$ the true
  Schoenberg kernel evaluates to $1/3$ whereas literal Eq. (21) evaluates to $1/9$.
- **Formalization**: Define `multiquadraticExactKernel` with numerator exponent $d - 1$ and denominator
  exponent $(d - 1)/2$; Proposition 3.3 (`exists_isotropicGaussianField_multiquadratic`,
  `multiquadraticExactKernel_posSemidef` in `MultiquadraticRealization.lean`) and Proposition 3.4
  (`summable_hilbertSchmidtNorm_sq_multiquadratic_iff` in `Multiquadratic.lean`,
  `measureEquiv_multiquadraticMode_iff`, `measureEquiv_hilbertGaussian_multiquadratic_iff`, and
  `measureEquiv_map_fieldPathLp_multiquadratic_iff` in `MultiquadraticEquiv.lean`) hold cleanly with
  this dimension-dependent kernel.

### 3. Missing Trace-Class Condition $\nu > 1/2$ in Section 3.4 and Proposition 3.5

- **Source location**: `Caponera_arXiv.tex`, lines 716–725 (Eq. (24) and Proposition 3.5).
- **Note**: Eq. (24) defines the $2$-functional Legendre–Matérn spectral weights on
  $\mathbb{S}^2$ by $h(l)\gamma_{l,k} = \sigma^2 / (\alpha + k^2 + l^2)^{\nu + 1/2}$ under the
  parameter range $\alpha, \nu, \sigma > 0$, while the trace-class requirement on line 709 demands
  $\sum_{l \ge 0} h(l)\sum_{k=-\infty}^\infty \gamma_{l,k} < \infty$. Whenever $0 < \nu \le 1/2$,
  the double sum $\sum_{l,k \ge 0} \sigma^2 / (\alpha + k^2 + l^2)^{\nu + 1/2}$ diverges, so
  Eq. (24) does not define trace-class covariance operators $b_l$ or an isotropic $L^2([0,1])$-valued
  Gaussian field on $\mathbb{S}^2$.
- **Counterexamples (`LegendreMatern.lean`)**: `not_summable_legendreMatern_of_le_half` and
  `not_isSchoenbergOperatorSeq_legendreMatern_of_le_half` disprove trace-class summability and the
  Schoenberg operator sequence property for all $0 < \nu \le 1/2$, with concrete boundary witnesses
  at $\nu = 1/2, \alpha = 1, \sigma = 1$ (`not_summable_legendreMatern_half_counterexample`,
  `not_isSchoenbergOperatorSeq_legendreMatern_half_counterexample`).
- **Formalization**: Add the sharp trace-class hypothesis $\nu > 1/2$, under which `legendreMaternGamma`
  yields strictly positive $2$-functional Schoenberg operator sequences
  (`isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern`), Hilbert–Schmidt characterization
  (`legendreMatern_hilbertSchmidt_equiv_iff`), and Proposition 3.5 Gaussian `MeasureEquiv`
  equivalence on periodic $L^2([0,1])$ (`realFourierBasis`) and $\ell^2(\mathbb{Z}, \mathbb{R})$
  (`measureEquiv_legendreMatern_iff`, `measureEquiv_hilbertGaussian_legendreMatern_periodicL2_iff`,
  `measureEquiv_hilbertGaussian_legendreMatern_l2Int_iff`,
  `measureEquiv_map_fieldPathLp_legendreMatern_iff` in `LegendreMaternEquiv.lean`).

### 4. Omitted Multiplicity Factor in Eq. (7) and Addition Identity

- **Source location**: `Caponera_arXiv.tex`, lines 323–326 (displayed spherical harmonic summation
  identity on line 323 and Eq. (7)).
- **Note**: Under fully normalized real spherical harmonics
  $\{\mathcal{Y}_{l,m}\}_{m=1}^{h(l)}$ satisfying $\int_{\mathbb{S}^d} \mathcal{Y}_{l,m}^2\,\mathrm{d}\sigma = 1$
  for the normalized probability measure $\sigma(\mathbb{S}^d) = 1$, line 323 writes
  $C_l^{(d-1)/2}(x \cdot y) = \sum_{m=1}^{h(l)} \mathcal{Y}_{l,m}(x)\mathcal{Y}_{l,m}(y)$ and
  consequently Eq. (7) omits the factor $(2l + d - 1)/(d - 1)$ (for $d \ge 2$, matching
  $C_l^{(d-1)/2}(1) = \binom{l + d - 2}{l}$ vs $\sum_{m=1}^{h(l)} \mathcal{Y}_{l,m}(x)^2 = h(l) = \frac{2l + d - 1}{d - 1}\binom{l + d - 2}{l}$):
  $$R(x, y) = \sum_{l \ge 0} b_l\, C_l^{(d-1)/2}(x \cdot y).$$
- **Counterexample (`gegenbauer_literal_eq7_d2_counterexample`, `MultiquadraticEquiv.lean`)**: At
  $d = 2$ and $l = 1$, for every $x \in \mathbb{S}^2$, $C_1^{(1/2)}(\langle x, x \rangle) = 1 \ne 3 =
  \sum_{m=1}^{h(1)} \mathcal{Y}_{1,m}(x)^2$. Moreover, for the genuine $\mathbb{R}^2$-valued
  isotropic Gaussian random field on $\mathbb{S}^2$ with valid multiquadratic parameters
  $(\alpha_{11}, \alpha_{22}, \alpha_{12}, \rho_{12}, \sigma_1, \sigma_2) = (1/2, 1/2, 1/4, 1/2, 1, 1)$
  at $x = y = e_0$, the true $(0,0)$-variance is $1$ whereas the unscaled Eq. (7) operator sum
  has $(0,0)$-entry at most $2/3 < 1$.
- **Formalization**: Supply the exact $(2l + d - 1)/(d - 1)$ factor for $d \ge 2$ in the spherical
  harmonic addition identity (`sum_sphericalHarmonicBasisFun_mul_eq_gegenbauer`, `SphericalField.lean`)
  and Gegenbauer covariance series (`crossCovOp_eq_tsum_gegenbauer`, `SphericalCovariance.lean`),
  together with the harmonic-mode normalization $b_n / h(d, n)$ in `multiquadraticModeOp`
  (`MultiquadraticField.lean`).

## Source & Attribution

- **Title**: *Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures*
- **Author(s)**: Alessia Caponera, Vinicius Ferreira, Emilio Porcu
- **Copyright**: Copyright © 2025 Alessia Caponera, Vinicius Ferreira, Emilio Porcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23008 (`arXiv:2511.23008v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Standing Assumptions

- **Verified scope**: All compiled mathematical results in `Caponera_arXiv.tex` (Theorem 2.1,
  Propositions 3.1–3.5, Theorem 3.1, Corollaries 1–2, and displayed equations (1)–(24))
  are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) on canonical shared Hilbert-space, spherical-harmonic, Gegenbauer, operator-ideal,
  and Gaussian measure carriers.
- **Spectral factorization hypothesis**: Following the standard infinite-dimensional Feldman–Hájek
  framework (`PaperLib.Probability.Distributions.FeldmanHajek`), when `dim H = ∞` the compact
  trace-class operators `b_l^(2)` have unbounded inverses `(b_l^(2))^(-1/2)` defined only on
  proper dense subspaces. Accordingly, `measureEquiv_iff_summable_hilbertSchmidtNorm_sq` states the
  existence of bounded self-adjoint Hilbert–Schmidt operators `d_l` satisfying
  `ker (1 + d_l) = ⊥` and `b_l^(1) = (b_l^(2))^(1/2) ∘ (1 + d_l) ∘ (b_l^(2))^(1/2)` with
  `∑ h(l) ‖d_l‖_{L_2}^2 < ∞`; `exists_infiniteDim_nonCompact_diagonal_mutuallySingular` constructs an
  explicit `ℓ²(ℕ, ℝ)` example showing mutual singularity if `d_l` is only bounded and not
  Hilbert–Schmidt.
- **Source discrepancies repaired**: Four statement discrepancies in the compiled preprint—the
  omitted `(2l + d - 1)/(d - 1)` multiplicity factor in Eq. (7), swapped
  operator indices in Corollary 1 / Eq. (16), the fixed denominator exponent in Eq. (21)
  (Proposition 3.3), and the missing trace-class lower bound `ν > 1/2` for Eq. (24) /
  Proposition 3.5—are documented with compiling counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Module Map

### Supporting Probability Foundations (`PaperLib/`)

- `PaperLib/Probability/Distributions/GaussianKakutani.lean`: `MeasureTheory.MeasureEquiv`
  (mutual absolute continuity) and Kakutani's dichotomy for infinite product Gaussian measures.
- `PaperLib/Probability/Distributions/FeldmanHajek.lean`: Feldman–Hájek equivalence criterion
  (`ProbabilityTheory.isGaussian_measureEquiv_iff_hilbertSchmidt`), Gaussian dichotomy, diagonal
  Hilbert-basis specialization, and concrete `ℓ²(ℕ, ℝ)` witnesses on separable real Hilbert spaces.

### Paper Formalization (`Papers/arxiv_2511_23008/`)

- `Papers/arxiv_2511_23008.lean`: top-level entry-point module re-exporting all paper modules.
- `Papers/arxiv_2511_23008/SphericalField.lean`: hyperspherical harmonic dimension `h(l)`,
  projections `sphereProj`, pointwise operator action `postcompLp`, `IsSchoenbergOperatorSeq`,
  `IsStrictlyPositiveSchoenbergOperatorSeq`, `schoenbergCovOp`, and `cfc_sqrt_schoenbergCovOp`.
- `Papers/arxiv_2511_23008/SphericalIsotropic.lean`: `IsIsotropicSphericalField`, `crossCovOp`,
  Bochner harmonic coefficients `harmonicCoeff`, path map `fieldPathLp`, and orthogonality/trace
  properties of `isotropicSchoenbergOp` (Theorem 2.1, Eq. (5)).
- `Papers/arxiv_2511_23008/SphericalCovariance.lean`: `L²` and uniform pointwise convergence of
  spherical harmonic partial sums (Theorem 2.1, Eq. (4)), spherical harmonic and Gegenbauer kernel
  expansions (Eqs. (6)–(7)), and covariance operator identity `B = ∑ b_l P_l` (Eq. (9)).
- `Papers/arxiv_2511_23008/FeldmanHajekSphere.lean`: range of `B^(1/2)` and inverse series
  `B^(-1/2)` (Proposition 3.1, Eq. (11)), functional Feldman–Hájek equivalence criterion
  (Theorem 3.1, Eq. (12)), and infinite-dimensional non-Hilbert–Schmidt witness.
- `Papers/arxiv_2511_23008/ScalarMarginalization.lean`: pointwise operator ratio bound
  (Proposition 3.2, Eq. (17)), scalar marginalization bound and equivalence + index-swap
  counterexample (Corollary 1, Eq. (16)), and finite-dimensional matrix specialization on `ℝ^p`
  (Corollary 2, Eq. (20)).
- `Papers/arxiv_2511_23008/Multiquadratic.lean`: bivariate multiquadratic Schoenberg matrices on
  `𝕊^d`, Gegenbauer generating function + `d = 2` literal Eq. (21) counterexample
  (Proposition 3.3), and Hilbert–Schmidt parameter criterion (Proposition 3.4).
- `Papers/arxiv_2511_23008/MultiquadraticField.lean` and
  `Papers/arxiv_2511_23008/MultiquadraticRealization.lean`: harmonic-mode normalized multiquadratic
  operators `multiquadraticModeOp`, canonical Karhunen–Loève isotropic `ℝ²`-valued Gaussian random
  field realization `multiquadraticKLField` on `𝕊^d`, and kernel positive semidefiniteness
  (Proposition 3.3).
- `Papers/arxiv_2511_23008/MultiquadraticEquiv.lean`: full Gaussian `MeasureEquiv` equivalence
  criterion for bivariate multiquadratic fields on `L²(𝕊^d; ℝ²)` (Proposition 3.4) and `d = 2`
  Eq. (7) Gegenbauer counterexample.
- `Papers/arxiv_2511_23008/LegendreMatern.lean`: symmetric Fourier-diagonal Schoenberg operators,
  Legendre–Matérn spectral weights (Eq. (24)), `0 < ν ≤ 1/2` non-trace-class counterexamples, and
  Hilbert–Schmidt series criterion for `ν > 1/2` on `𝕊^2` (Proposition 3.5).
- `Papers/arxiv_2511_23008/LegendreMaternEquiv.lean`: orthonormal real Fourier basis
  `realFourierBasis` of periodic `L²([0, 1])` (`Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)`)
  and full Gaussian `MeasureEquiv` equivalence for Legendre–Matérn fields on `𝕊^2` (Proposition 3.5).

## Result Correspondence

| Source Result (`Caponera_arXiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2511_23008`) | Status |
|:--- |:--- |:--- |
| Theorem 2.1 (Eqs. (4)–(5)) | `crossCovOp_harmonicCoeff`, `tendsto_integral_norm_sub_harmonicPartialSum_sq`, `tendsto_iSup_integral_norm_sub_harmonicPartialSum_sq` | Verified |
| Eqs. (6)–(10) (Covariances & `B = ∑ b_l P_l`) | `crossCovOp_eq_tsum_sphericalHarmonic`, `crossCovOp_eq_tsum_gegenbauer`, `centeredCovarianceOperator_map_fieldPathLp_eq_schoenbergCovOp`, `gegenbauer_literal_eq7_d2_counterexample` | Repaired (`(2l+d-1)/(d-1)`) + counterexample |
| Proposition 3.1 (Eq. (11)) | `cfc_sqrt_schoenbergCovOp_eq_of_postcompLp_sphereProj`, `hasSum_cfc_sqrt_schoenbergCovOp_inv`, `mem_range_cfc_sqrt_schoenbergCovOp_iff` | Verified |
| Theorem 3.1 (Eq. (12)) | `measureEquiv_iff_summable_hilbertSchmidtNorm_sq`, `measureEquiv_map_fieldPathLp_iff_summable_hilbertSchmidtNorm_sq` | Verified |
| Proposition 3.2 (Eq. (17)) | `abs_inner_sub_div_inner_le_hilbertSchmidtNorm` | Verified |
| Corollary 1 (Eq. (16)) | `mul_sq_inner_div_sub_one_le`, `summable_and_tsum_scalarMarginal_le`, `measureEquiv_map_scalarProj_of_summable_hs`, `scalarMarginal_indexSwap_counterexample` | Repaired + counterexample |
| Corollary 2 (Eq. (20)) | `isInvertible_cfc_sqrt_of_finiteDimensional`, `measureEquiv_iff_summable_hilbertSchmidtNorm_sq_of_finiteDimensional`, `measureEquiv_iff_summable_norm_sq_euclidean` | Verified |
| Proposition 3.3 (Eq. (21)) | `isStrictlyPositiveSchoenbergOperatorSeq_multiquadraticMode`, `hasSum_multiquadraticMode_gegenbauer`, `exists_isotropicGaussianField_multiquadratic`, `multiquadraticExactKernel_posSemidef`, `multiquadraticExactKernel_three_eq_literal`, `multiquadratic_d2_ne_literal_counterexample` | Repaired + counterexample |
| Proposition 3.4 (Multiquadratic equivalence) | `summable_hilbertSchmidtNorm_sq_multiquadratic_iff`, `measureEquiv_multiquadraticMode_iff`, `measureEquiv_multiquadraticSchoenberg_iff`, `measureEquiv_hilbertGaussian_multiquadratic_iff`, `measureEquiv_map_fieldPathLp_multiquadratic_iff` | Verified |
| Proposition 3.5 & Eq. (24) (Legendre–Matérn) | `realFourierBasis`, `isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern`, `legendreMatern_hilbertSchmidt_equiv_iff`, `measureEquiv_legendreMatern_iff`, `measureEquiv_hilbertGaussian_legendreMatern_periodicL2_iff`, `measureEquiv_hilbertGaussian_legendreMatern_l2Int_iff`, `measureEquiv_map_fieldPathLp_legendreMatern_iff`, `not_summable_legendreMatern_half_counterexample` | Repaired (`ν > 1/2`) + counterexample |
