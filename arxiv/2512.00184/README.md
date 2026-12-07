# On Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey G. Bobkov and Friedrich Götze, *On Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions* (`arXiv:2512.00184v3`, compiled TeX source `Orlicz-norms6-Revision2.tex`).

## Formalization Notes

This section documents mathematical discrepancies present in the compiled LaTeX source `Orlicz-norms6-Revision2.tex` of `arXiv:2512.00184v3`, together with formal counterexamples and verified repairs in `namespace Papers.arxiv_2512_00184`. (In this `v3` revision, display (2.2) uses the radius $\lvert h \rvert \le r$ at lines 186–187 and Proposition 5.1 (c)–(d) are stated for $s \ge 1$ and $r \ge 1$ at lines 600–605; those sections are formalized directly as stated.)

### 1. Section 3, Proof of Proposition 3.1 — Hausdorff Discontinuity of the Intrinsic Lebesgue Barycenter

- **Location**: `Orlicz-norms6-Revision2.tex`, Section 3, proof of Proposition 3.1, lines 394–400.
- **Original statement**: For nonempty compact convex sets $K \in \mathbb{K}_n$, lines 395–399 define $b(K) = \int_K z\,dm_K(z)$ (where $m_K$ is the uniform probability distribution on $K$ in $\mathrm{aff}(K)$, as in display (3.1)) and assert that $b : \mathbb{K}_n \to \mathbb{R}^n$ is continuous with respect to Hausdorff distance.
- **Counterexample**: Continuity of the intrinsic Lebesgue barycenter fails when the affine dimension of $K_\varepsilon$ drops in the Hausdorff limit. In $\mathbb{R}^2$, the right triangles $K_\varepsilon = \mathrm{conv}\{(0, 0), (1, 0), (1, \varepsilon)\}$ ($\varepsilon > 0$) have 2D Lebesgue centroids $(2/3, \varepsilon/3) \to (2/3, 0)$ while converging in Hausdorff metric as $\varepsilon \to 0^+$ to the horizontal segment $K_0 = [0, 1] \times \{0\}$, whose 1D uniform centroid is $(1/2, 0) \ne (2/3, 0)$ (`Papers.arxiv_2512_00184.not_continuous_intrinsicBarycenter_convexBody` in [`MeasurableSubgradients.lean`](Papers/arxiv_2512_00184/MeasurableSubgradients.lean)).
- **Resolution**: While display (3.1) defines a valid subgradient selection $b(\partial L(x)) \in \partial L(x)$ at every point (`Papers.arxiv_2512_00184.subdiffBarycenter_mem_subdiff`), Proposition 3.1 is proved directly by composing $x \mapsto \partial L(x)$ with the Steiner point $\mathrm{St}(\partial L(x))$, which is Hausdorff-continuous (`Papers.arxiv_2512_00184.continuous_steinerPoint`, `Papers.arxiv_2512_00184.measurable_steinerPoint_subdiffBody`, and `Papers.arxiv_2512_00184.exists_measurable_subdiff` in [`MeasurableSubgradients.lean`](Papers/arxiv_2512_00184/MeasurableSubgradients.lean)).

### 2. Section 4, Conjecture 4.1 — Steiner Identity vs. Non-Equality with Display (3.1)

- **Location**: `Orlicz-norms6-Revision2.tex`, Section 4, Conjecture 4.1, lines 464–466.
- **Original statement**: For a convex function $L : \mathbb{R}^n \to \mathbb{R}$, display (4.1) sets $y_{(4.1)}(x) = n \int_{S^{n-1}} L'(x, \theta)\,\theta\,d\sigma_{n-1}(\theta)$, and Conjecture 4.1 states that $y_{(4.1)}(x) \in \partial L(x)$ for all $x \in \mathbb{R}^n$ and asks: *"Is that map identical to the map defined in (3.1)?"*
- **Counterexample**: In dimension $n = 2$, for $L(x) = \max(0, \max(x_0, 2 x_1))$ at $x = 0$, the subdifferential $\partial L(0) = \{z \in \mathbb{R}^2 \mid z_0 \ge 0,\, z_1 \ge 0,\, z_0 + z_1 / 2 \le 1\}$ has positive 2D Lebesgue area $1$ and 2D Lebesgue barycenter $y_{(3.1)}(0) = (1/3, 2/3)$, whereas $y_{(4.1)}(0)_1 \ge 3/4 > 2/3$, refuting equality between (4.1) and (3.1) (`Papers.arxiv_2512_00184.conjecture_4_1_second_part_counterexample` and `Papers.arxiv_2512_00184.not_forall_sphericalDirDerivAvg_eq_subdiffBarycenter` in [`SphericalSubgradients.lean`](Papers/arxiv_2512_00184/SphericalSubgradients.lean)).
- **Resolution**: Because $L'(x, \theta) = \sigma_{\partial L(x)}(\theta)$ is positively $1$-homogeneous, weighted integration by parts on the unit ball identifies $y_{(4.1)}(x)$ with the Steiner point $\mathrm{St}(\partial L(x))$ in all dimensions (`Papers.arxiv_2512_00184.steinerPoint_eq_sphericalSupportAvg` and `Papers.arxiv_2512_00184.sphericalDirDerivAvg_eq_steinerPoint`), establishing the first part $y_{(4.1)}(x) \in \partial L(x)$ and Borel measurability unconditionally (`Papers.arxiv_2512_00184.sphericalDirDerivAvg_mem_subdiff` and `Papers.arxiv_2512_00184.measurable_sphericalDirDerivAvg` in [`SphericalSubgradients.lean`](Papers/arxiv_2512_00184/SphericalSubgradients.lean)).

### 3. Section 7, Remark 7.3 — Piecewise Conjugate of $L(x) = \lvert x \rvert \max(\lvert x \rvert, 1)$

- **Location**: `Orlicz-norms6-Revision2.tex`, Section 7, Remark 7.3, line 1036.
- **Original statement**: For $L(x) = \lvert x \rvert \max(\lvert x \rvert, 1)$, line 1036 writes
  $$L^*(x) = \max\big\{0, \lvert x \rvert - 1, \lvert x \rvert^2 / 4\big\},$$
  followed immediately by the remark that this function vanishes for $\lvert x \rvert \le 1$.
- **Counterexample**: Since $\lvert x \rvert^2 / 4 > 0$ for every $x \ne 0$, the printed formula evaluates to $1/4 > 0$ at $\lvert x \rvert = 1$, contradicting both $L^*(x) = 0$ on $\lvert x \rvert \le 1$ and the paper's subsequent remark (`Papers.arxiv_2512_00184.remark_7_3_printed_formula_counterexample` in [`TwoSidedDeltaTwoDuality.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoDuality.lean)).
- **Resolution**: The true Legendre conjugate is $0$ for $\lvert x \rvert \le 1$, $\lvert x \rvert - 1$ for $1 \le \lvert x \rvert \le 2$, and $\lvert x \rvert^2 / 4$ for $\lvert x \rvert \ge 2$ (`Papers.arxiv_2512_00184.example_remark_7_3`, together with the general vanishing theorem `legendre_eq_zero_of_linear_lower_bound` and `eventually_legendre_eq_zero_of_linear_lower_bound` in [`TwoSidedDeltaTwoDuality.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoDuality.lean)).

### 4. Section 8, Definition 8.1 — Modular Equality at the Luxemburg Pseudo-Norm

- **Location**: `Orlicz-norms6-Revision2.tex`, Section 8, Definition 8.1, lines 1119–1124.
- **Original statement**: For an extended-real convex cost $L : \mathbb{R}^n \to [0, \infty]$ satisfying the standing assumptions of Section 8, lines 1119–1124 state that $\int L(u / \|u\|_L)\,d\lambda = 1$ whenever $0 < \|u\|_L < \infty$, appealing to the dominated convergence theorem as $r \uparrow \|u\|_L$.
- **Counterexample**: When $L$ takes the value $+\infty$ and $\int L(u / c)\,d\lambda = +\infty$ for all $0 < c < \|u\|_L$, no integrable dominating function exists on $(0, \|u\|_L)$. For $L(x) = \lvert x \rvert / 2$ on $\lvert x \rvert \le 1$ and $L(x) = +\infty$ on $\lvert x \rvert > 1$ over $(\mathbb{R}, \delta_0)$ with $u \equiv 1$, we have $\|u\|_L = 1$ whereas $\int L(u / 1)\,d\delta_0 = 1/2 < 1$ (`Papers.arxiv_2512_00184.luxemburgPseudoNorm_lintegral_lt_one_counterexample` in [`PseudoNorms.lean`](Papers/arxiv_2512_00184/PseudoNorms.lean)).
- **Resolution**: Left-continuity of $r \mapsto L(rx)$ yields $\int L(u / \|u\|_L)\,d\mu \le 1$ unconditionally (`lintegral_div_luxemburgPseudoNorm_le_one`), and equality $\int L(u / \|u\|_L)\,d\mu = 1$ holds under the local integrability condition $\int L(u / c)\,d\mu < \infty$ for some $0 < c < \|u\|_L$ (`lintegral_div_luxemburgPseudoNorm_eq_one` in [`PseudoNorms.lean`](Papers/arxiv_2512_00184/PseudoNorms.lean)).

### 5. Section 10, Proposition 10.1 — Lower Bound in Conjugate Perturbation Convergence

- **Location**: `Orlicz-norms6-Revision2.tex`, Section 10, proof of Proposition 10.1, lines 1440–1451.
- **Original statement**: To show $\liminf_{\varepsilon \downarrow 0} L_\varepsilon^*(x) \ge L^*(x)$ for $L_\varepsilon = L + \varepsilon L_0$, lines 1443–1450 write $L_0(x)$ instead of $L_0(y)$ inside $\sup_{y \in \mathbb{R}^n}$ and bound $\inf_{y \in \mathbb{R}^n} \varepsilon(\langle x, y \rangle - L_0(y))$ below by $-\varepsilon L_0^*(x)$:
  $$L_\varepsilon^*(x) \ge \sup_{y \in \mathbb{R}^n} \big[\langle (1 - \varepsilon)x, y \rangle - L(y)\big] - \varepsilon \sup_{y \in \mathbb{R}^n} \big[\langle x, y \rangle - L_0(x)\big] = L^*((1 - \varepsilon)x) - \varepsilon L_0^*(x).$$
- **Counterexample**: Because $-\sup_y (\langle x, y \rangle - L_0(y)) = \inf_y (L_0(y) - \langle x, y \rangle) \ne \inf_y (\langle x, y \rangle - L_0(y))$, the lower bound $-\varepsilon L_0^*(x)$ has the wrong sign. For $L_0(y) = \lvert y \rvert^2 / 2$ on $\mathbb{R}$, $x = 0$, and $\varepsilon = 1$, we have $\inf_{y \in \mathbb{R}} (\langle 0, y \rangle - L_0(y)) = -\infty < 0 = -L_0^*(0)$ (`Papers.arxiv_2512_00184.eq_10_3_inf_conj_counterexample` in [`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean)).
- **Resolution**: Monotone convergence $L_\varepsilon^*(x) \uparrow L^*(x)$ as $\varepsilon \downarrow 0$ holds directly for every finite extended convex cost $L_0$ by pointwise convergence of $\langle x, y \rangle - L_\varepsilon(y)$ at any $y$ with $\langle x, y \rangle - L(y) > a$ (`Papers.arxiv_2512_00184.tendsto_extLegendre_costPerturb` in [`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean)).

### 6. Section 11, Propositions 11.2 and 11.3 — Shift Sign in Convolution Inequalities

- **Location**: `Orlicz-norms6-Revision2.tex`, Section 11, Proposition 11.2, display (11.4) (line 1587), and Proposition 11.3, display at line 1624.
- **Original statement**: For probability measures $\lambda, \kappa$ on $\mathbb{R}^m$, displays (11.4) and line 1624 write
  $$\|u\|_{L(\lambda * \kappa)} \ge \int \|u(x - y)\|_{L(\lambda(dx))}\,d\kappa(y)$$
  (with factor $\gamma$ on the right-hand side at line 1624).
- **Counterexample**: Under standard measure convolution $(\lambda * \kappa)(A) = \iint \mathbf{1}_A(x + y)\,d\lambda(x)\,d\kappa(y)$, the translates of $\lambda$ are $x \mapsto u(x + y)$ (or $x \mapsto u(x - y)$ integrated against the reflected measure $\bar\kappa$). On $G = E = \mathbb{R}$ with $L(x) = \lvert x \rvert$, $u(x) = \max(-x, 0)$, $\lambda = \delta_0$, and $\kappa = \delta_1$, we have $\lambda * \kappa = \delta_1$ so $\|u\|_{L(\lambda * \kappa)} = \lvert u(1) \rvert = 0$, whereas $\int \|u(x - y)\|_{L(\lambda)}\,d\kappa(y) = \lvert u(-1) \rvert = 1 > 0$ (`Papers.arxiv_2512_00184.not_luxemburgPseudoNorm_conv_ge_sub_integral` in [`Concavity.lean`](Papers/arxiv_2512_00184/Concavity.lean)).
- **Resolution**: Formalized with the shift $u(x + y)$ in `luxemburgPseudoNorm_conv_ge_integral_of_posHomogeneous` and `luxemburgPseudoNorm_conv_ge_gamma_mul_integral`, together with the $u(x - y)$ version for negation-invariant $\kappa$ in `luxemburgPseudoNorm_conv_ge_sub_integral_of_map_neg` ([`Concavity.lean`](Papers/arxiv_2512_00184/Concavity.lean)).

## Source & Attribution

- **Title**: *On Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions*
- **Author(s)**: Sergey G. Bobkov, Friedrich Götze
- **Copyright**: Copyright © 2026 Sergey G. Bobkov, Friedrich Götze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.00184 (`arXiv:2512.00184v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2512_00184.lean`](Papers/arxiv_2512_00184/) | Sections 2–11 | Root paper module re-exporting all submodules |
| [`Basic.lean`](Papers/arxiv_2512_00184/Basic.lean) | Section 2 | `subdiff`, `legendre`, `extLegendre`, `dirDeriv`, `leftDirDeriv`, `IsRadialConvexCost`, `IsExtConvexCost`, Proposition 2.1 |
| [`MeasurableSubgradients.lean`](Papers/arxiv_2512_00184/MeasurableSubgradients.lean) | Section 3 | `HausdorffUpperSemicontinuous`, Lemma 3.2, Steiner-point measurable subgradient selector (`steinerPoint`, `continuous_steinerPoint`, Proposition 3.1), `intrinsicBarycenter` and `subdiffBarycenter` (eq. (3.1)), Hausdorff discontinuity counterexample (`not_continuous_intrinsicBarycenter_convexBody`) |
| [`SphericalSubgradients.lean`](Papers/arxiv_2512_00184/SphericalSubgradients.lean) | Section 4 | `sphericalDirDerivAvg` (eq. (4.1)), `steinerPoint_eq_sphericalSupportAvg`, resolution and 2D refutation for Conjecture 4.1, `ballAvgGrad` (eq. (4.2)), Proposition 4.2, Remark 4.3 (`ballAvgGrad_eq_sphericalIntegral`) |
| [`DeltaTwo.lean`](Papers/arxiv_2512_00184/DeltaTwo.lean) | Section 5 | `HasDelta2`, `deltaTwoRatio` ($R_L$), Proposition 5.1, Proposition 5.2 |
| [`TwoSidedDeltaTwo.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwo.lean) | Section 6 | `HasTwoSidedDelta2` (Definition 6.1), `youngRatio` ($\Phi_L$), `lowerYoungRatio` ($\Psi_L$), Proposition 6.2, Proposition 6.3, Corollary 6.4 |
| [`TwoSidedDeltaTwoChar.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoChar.lean) | Sections 6–7 | Examples 6.5, 6.6, 6.7, and Proposition 7.1 |
| [`TwoSidedDeltaTwoDuality.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoDuality.lean) | Section 7 | Proposition 7.2, Remark 7.3 (`legendre_eq_zero_of_linear_lower_bound`, counterexample to printed formula), Proposition 7.4 |
| [`PseudoNorms.lean`](Papers/arxiv_2512_00184/PseudoNorms.lean) | Section 8 | `luxemburgPseudoNorm`, `orliczPseudoNorm` (Definition 8.1), `lt_top_of_isExtConvexCost_of_two_smul_le`, Proposition 8.2 |
| [`PowerOrliczExample.lean`](Papers/arxiv_2512_00184/PowerOrliczExample.lean) | Section 8 | Example 8.3 for $L(x) = \lvert x \rvert^p$ ($1 < p < \infty$) |
| [`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean) | Sections 9–10 | Proposition 9.1, Proposition 9.2, Remark 9.3 (`power_orlicz_constant_bounds`), `HasSuperlinearGrowth`, `extLegendre_lt_top_of_hasSuperlinearGrowth`, `costPerturb`, Proposition 10.1 |
| [`Concavity.lean`](Papers/arxiv_2512_00184/Concavity.lean) | Section 11 | Proposition 11.1, Proposition 11.2, `concavityFactor` ($\gamma(p_1, p_0)$), Proposition 11.3 |

## Paper-to-Lean Correspondence

### Section 2: Subgradients and Legendre Transform
- **Subdifferential, Legendre conjugate, directional derivatives, superlinear finiteness** (eqs. (2.1)–(2.4), lines 134–223): `subdiff`, `legendre`, `dirDeriv`, `leftDirDeriv`, `subdiff_convex`, `subdiff_isClosed`, `subdiff_nonempty`, `norm_le_of_mem_subdiff`, `subdiff_isCompact`, `isGreatest_inner_subdiff_eq_dirDeriv` ([`Basic.lean`](Papers/arxiv_2512_00184/Basic.lean)); `extLegendre_lt_top_of_hasSuperlinearGrowth` ([`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean)).
- **Proposition 2.1** (eqs. (2.5)–(2.7), lines 229–265): `prop_2_1_legendre_ne_top`, `prop_2_1_fenchel_young_iff`, `prop_2_1_toReal_add_eq`, `prop_2_1_legendre_sup_le`, `subdiff_duality_iff` ([`Basic.lean`](Papers/arxiv_2512_00184/Basic.lean)).

### Sections 3–4: Measurable Subgradients, Spherical Averages, and Ball-Averaged Gradients
- **Intrinsic barycenter (3.1), Hausdorff upper semi-continuity & Lemma 3.2** (eqs. (3.1)–(3.3)): `intrinsicBarycenter`, `subdiffBarycenter`, `subdiffBarycenter_mem_subdiff`, `subdiffBarycenter_eq_average_volume_of_volume_pos`, `HausdorffUpperSemicontinuous`, `measurable_of_hausdorffUpperSemicontinuous`, `hausdorffUpperSemicontinuous_subdiff` ([`MeasurableSubgradients.lean`](Papers/arxiv_2512_00184/MeasurableSubgradients.lean)).
- **Proposition 3.1 & Hausdorff discontinuity of (3.1)**: `steinerPoint`, `continuous_steinerPoint`, `measurable_steinerPoint_subdiffBody`, `exists_measurable_subdiff`, `not_continuous_intrinsicBarycenter_convexBody` ([`MeasurableSubgradients.lean`](Papers/arxiv_2512_00184/MeasurableSubgradients.lean)).
- **Spherical averages & Conjecture 4.1** (eq. (4.1)): `sphericalDirDerivAvg`, `sphericalDirDerivAvg_eq_gradient_of_differentiableAt`, `sphericalDirDerivAvg_real`, `steinerPoint_eq_sphericalSupportAvg`, `sphericalDirDerivAvg_eq_steinerPoint`, `sphericalDirDerivAvg_mem_subdiff`, `measurable_sphericalDirDerivAvg`, `conjecture_4_1_second_part_counterexample`, `not_forall_sphericalDirDerivAvg_eq_subdiffBarycenter` ([`SphericalSubgradients.lean`](Papers/arxiv_2512_00184/SphericalSubgradients.lean)).
- **Proposition 4.2 & Remark 4.3** (eqs. (4.2)–(4.4), lines 476–548): `ballAvgGrad`, `continuous_ballAvgGrad`, `prop_4_2_measurable_and_mem_subdiff`, `ballAvgGrad_eq_sphericalIntegral`, `prop_4_2_nonempty_witness` ([`SphericalSubgradients.lean`](Papers/arxiv_2512_00184/SphericalSubgradients.lean)).

### Section 5: The $\Delta_2$-Condition
- **Definition (5.1) & radial growth function (5.3)**: `HasDelta2`, `hasDelta2_iff_one_le`, `hasDelta2_iff_one`, `hasDelta2_iff_bddAbove_two`, `hasDelta2_iff_bddAbove_deltaTwoRatio`, `deltaTwoRatio`, `quadCost_hasDelta2` ([`DeltaTwo.lean`](Papers/arxiv_2512_00184/DeltaTwo.lean)).
- **Proposition 5.1** (eq. (5.4)): `deltaTwoRatio_nonneg`, `deltaTwoRatio_zero`, `deltaTwoRatio_one`, `deltaTwoRatio_mono`, `convexOn_deltaTwoRatio`, `deltaTwoRatio_pos`, `one_le_leftDirDeriv_deltaTwoRatio`, `leftDirDeriv_le_rightDirDeriv_deltaTwoRatio`, `deltaTwoRatio_mul_le`, `deltaTwoRatio_le_rpow_right`, `deltaTwoRatio_le_self_of_le_one`, `one_sub_leftDirDeriv_mul_le_deltaTwoRatio`, `le_const_mul_norm_rpow_of_hasDelta2` ([`DeltaTwo.lean`](Papers/arxiv_2512_00184/DeltaTwo.lean)).
- **Proposition 5.2** (eqs. (5.7)–(5.8)): `sSup_dirDeriv_div_eq_sSup_subdiff`, `sSup_dirDeriv_div_le_rightDirDeriv`, `prop_5_2_iff`, `prop_5_2_subdiff_iff`, `prop_5_2_differentiable_iff`, `prop_5_2_legendre_iff` ([`DeltaTwo.lean`](Papers/arxiv_2512_00184/DeltaTwo.lean)).

### Sections 6–7: Two-Sided $\Delta_2$-Condition, Examples, and Characterizations
- **Definition 6.1 & Associated Young functions** (eqs. (6.1), (6.2), (6.4), (6.5)): `HasTwoSidedDelta2`, `HasTwoSidedDelta2.hasDelta2`, `youngRatio`, `lowerYoungRatio`, `hasTwoSidedDelta2_iff_bddAbove_youngRatio`, `lowerYoungRatio_eq_inv_youngRatio` ([`TwoSidedDeltaTwo.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwo.lean)).
- **Proposition 6.2 & Proposition 6.3** (eqs. (6.3), (6.6)): `youngRatio_*`, `lowerYoungRatio_*`, `hasDerivWithinAt_Iic_lowerYoungRatio_one`, `hasDerivWithinAt_Ici_lowerYoungRatio_one` ([`TwoSidedDeltaTwo.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwo.lean)).
- **Corollary 6.4** (eq. (6.7)): `p_eq_dirDeriv_of_hasDerivAt_youngRatio_one`, `hasDerivAt_youngRatio_one_tfae`, `hasDerivAt_youngRatio_one_iff`, `youngRatio_differentiableAt_one_tfae`, `youngRatio_differentiableAt_one_iff` ([`TwoSidedDeltaTwo.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwo.lean)).
- **Examples 6.5, 6.6, 6.7** (eqs. (6.8)–(6.9)): `example_6_5`, `example_6_6`, `example_6_7` ([`TwoSidedDeltaTwoChar.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoChar.lean)).
- **Proposition 7.1** (eqs. (7.1)–(7.2)): `prop_7_1_iff`, `prop_7_1_subdiff_iff`, `prop_7_1_differentiable_iff`, `prop_7_1_legendre_iff` ([`TwoSidedDeltaTwoChar.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoChar.lean)).
- **Proposition 7.2** (eq. (7.3)): `HasTwoSidedDelta2.legendre`, `prop_7_2_nonempty_witness` ([`TwoSidedDeltaTwoDuality.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoDuality.lean)).
- **Remark 7.3** (lines 1026–1038): `legendre_eq_zero_of_linear_lower_bound`, `eventually_legendre_eq_zero_of_linear_lower_bound`, `example_remark_7_3`, `remark_7_3_printed_formula_counterexample` ([`TwoSidedDeltaTwoDuality.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoDuality.lean)).
- **Proposition 7.4** (lines 1044–1069): `hasTwoSidedDelta2_of_posHomogeneous`, `posHomogeneous_legendre_of_one_lt`, `posHomogeneous_one_legendre_dichotomy`, `posHomogeneous_legendre_ereal_delta2_iff`, `posHomogeneous_legendre_iff` ([`TwoSidedDeltaTwoDuality.lean`](Papers/arxiv_2512_00184/TwoSidedDeltaTwoDuality.lean)).

### Section 8: Luxemburg and Orlicz Pseudo-Norms for Vector-Valued Functions
- **Definition 8.1** (eqs. (8.1)–(8.3)): `luxemburgPseudoNorm`, `orliczPseudoNorm`, `lt_top_of_isExtConvexCost_of_two_smul_le`, `luxemburgPseudoNorm_le_coe_iff`, `lintegral_div_luxemburgPseudoNorm_le_one`, `lintegral_div_luxemburgPseudoNorm_eq_one`, `luxemburgPseudoNorm_lintegral_lt_one_counterexample`, `luxemburgPseudoNorm_eq_zero_iff_ae_eq_zero`, `orliczPseudoNorm_eq_iSup_nonneg`, `orliczPseudoNorm_eq_zero_iff_ae_eq_zero` ([`PseudoNorms.lean`](Papers/arxiv_2512_00184/PseudoNorms.lean)).
- **Proposition 8.2 & evenness remark**: `luxemburgPseudoNorm_smul_of_nonneg`, `luxemburgPseudoNorm_convex`, `luxemburgPseudoNorm_add_le`, `orliczPseudoNorm_smul_of_nonneg`, `orliczPseudoNorm_convex`, `orliczPseudoNorm_add_le`, `extLegendre_neg`, `luxemburgPseudoNorm_neg`, `orliczPseudoNorm_neg` ([`PseudoNorms.lean`](Papers/arxiv_2512_00184/PseudoNorms.lean)).
- **Example 8.3** (eq. (8.4)): `example_8_3_extLegendre`, `example_8_3_luxemburg`, `example_8_3_luxemburg_conjugate`, `example_8_3_orlicz` ([`PowerOrliczExample.lean`](Papers/arxiv_2512_00184/PowerOrliczExample.lean)).

### Sections 9–10: Relationship Between Pseudo-Norms and Perturbations
- **Proposition 9.1** (eqs. (9.1)–(9.2)): `lintegral_inner_pos_le_two_mul` ([`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean)).
- **Proposition 9.2** (eqs. (9.3)–(9.7)): `luxemburgPseudoNorm_le_orliczPseudoNorm`, `orliczPseudoNorm_le_two_mul_luxemburgPseudoNorm` ([`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean)).
- **Remark 9.3**: `sharp_constant_two_remark`, `power_orlicz_constant_bounds` ([`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean)).
- **Proposition 10.1** (lines 1406–1501): `HasSuperlinearGrowth`, `extLegendre_lt_top_of_hasSuperlinearGrowth`, `costPerturb`, `hasSuperlinearGrowth_costPerturb`, `costPerturb_ge`, `costPerturb_antitone`, `tendsto_costPerturb`, `extLegendre_costPerturb_le`, `extLegendre_costPerturb_antitone`, `tendsto_extLegendre_costPerturb`, `luxemburgPseudoNorm_le_costPerturb`, `luxemburgPseudoNorm_costPerturb_antitone`, `tendsto_luxemburgPseudoNorm_costPerturb`, `luxemburgPseudoNorm_extLegendre_costPerturb_le`, `luxemburgPseudoNorm_extLegendre_costPerturb_antitone`, `tendsto_luxemburgPseudoNorm_extLegendre_costPerturb`, `eq_10_3_inf_conj_counterexample` ([`DualityAndPerturbation.lean`](Papers/arxiv_2512_00184/DualityAndPerturbation.lean)).

### Section 11: Concavity of the Luxemburg Pseudo-Norm
- **Measure functional (11.1) & Proposition 11.1** (eqs. (11.1)–(11.3)): `luxemburgPseudoNorm_quasiConcave_measure`, `luxemburgPseudoNorm_concave_measure_of_posHomogeneous` ([`Concavity.lean`](Papers/arxiv_2512_00184/Concavity.lean)).
- **Proposition 11.2** (eq. (11.4)): `luxemburgPseudoNorm_conv_ge_integral_of_posHomogeneous`, `luxemburgPseudoNorm_conv_ge_sub_integral_of_map_neg`, `not_luxemburgPseudoNorm_conv_ge_sub_integral` ([`Concavity.lean`](Papers/arxiv_2512_00184/Concavity.lean)).
- **Concavity factor $\gamma(p_1, p_0)$ & Proposition 11.3** (eqs. (11.5)–(11.7) and line 1624): `concavityFactor`, `concavityFactor_pos_and_le_one`, `concavityFactor_eq_one_iff`, `luxemburgPseudoNorm_sum_measure_ge`, `luxemburgPseudoNorm_conv_ge_gamma_mul_integral`, `prop_11_3_nonempty_witness` ([`Concavity.lean`](Papers/arxiv_2512_00184/Concavity.lean)).
