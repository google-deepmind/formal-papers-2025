# New Norm Estimate for Composition Operators (`arXiv:2509.14655v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *New norm estimate for composition operators*
- **Authors**: Preeti Kumari, P. Muthukumar, and Jaydeb Sarkar
- **Source**: [`arXiv:2509.14655v2`](https://arxiv.org/abs/2509.14655)

All declarations live in `namespace Papers.arxiv_2509_14655` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Original Work Title**: *New norm estimate for composition operators*
- **Original Authors / Creators**: Preeti Kumari, P. Muthukumar, and Jaydeb Sarkar
- **Copyright Notice**: Copyright © 2025 Preeti Kumari, P. Muthukumar, and Jaydeb Sarkar.
- **Source Identifier & URI**: `arXiv:2509.14655v2` — <https://arxiv.org/abs/2509.14655>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  "as-is" and "as-available", without representations or warranties of any kind, as set forth in
  Section 5 of the `CC BY 4.0` legal code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modification Notice**: The Lean 4 source files in `Papers/arxiv_2509_14655/`
  and this documentation are an AI-generated adaptation and translation of the mathematical
  definitions, statements, examples, and proofs of `arXiv:2509.14655v2` into the Lean 4 theorem
  prover.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert or imply that the original authors or licensors are connected with, sponsor, or endorse
  this adaptation or its use.

## Mathematical Overview

For an analytic self-map $\varphi : \mathbb{D} \to \mathbb{D}$ of the open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, Littlewood's subordination theorem and the Ryff
(1966) / Nordgren (1968) inequality bound the operator norm of the composition operator
$C_\varphi f = f \circ \varphi$ on the Hardy space $H^2(\mathbb{D})$ by
$$\|C_\varphi\| \le \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$
Kumari, Muthukumar, and Sarkar (`arXiv:2509.14655v2`) derive a sharper upper bound via
reproducing kernel positivity and the de Branges–Rovnyak kernel
$$k_\varphi(z, w) = \frac{1 - \varphi(z)\overline{\varphi(w)}}{1 - z\overline{w}} \ge 0$$
together with the kernel identities (Eqs. (2.4)–(2.5))
$$k_\varphi(0, 0)\,k_\varphi(z, w) - k_\varphi(z, 0)\,k_\varphi(0, w) \ge 0,$$
$$\|k_\varphi(\cdot, 0)\|^2_{\mathcal{H}(k_\varphi)}\,
  \frac{1}{k_\varphi(z, 0)}\,\frac{1}{1 - z\overline{w}}\,\frac{1}{\overline{k_\varphi(w, 0)}}
  - \frac{1}{1 - \varphi(z)\overline{\varphi(w)}} \ge 0,$$
proving (Theorem 1.1 / Theorem 2.1) that
$$\|C_\varphi\| \le
  \left\|\frac{\sqrt{1 - |\varphi(0)|^2}}{1 - \overline{\varphi(0)}\varphi}\right\|_\infty
  \le \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$
They further characterize strictness and equality of the two upper bounds in terms of the boundary
condition $\frac{\varphi(0)}{|\varphi(0)|} \in \partial(\varphi(\mathbb{D}))$ (equivalently
$\partial(\overline{\varphi(\mathbb{D})})$; Theorems 1.2 / 3.3, Theorem 3.1, and Proposition 3.2),
extend the kernel-factorization method to general
reproducing kernel Hilbert spaces (Theorem 4.1) and to composition operators
$C_\varphi : H^2(\mathbb{D}) \to H^2(\mathbb{B}^n)$ over the open unit ball
$\mathbb{B}^n \subset \mathbb{C}^n$ (Corollary 4.2), and analyze explicit examples, compactness
and non-compactness phenomena, and lower/upper bounds (Examples 5.1–5.5, Remark 5.6, and
Proposition 6.1).

## Module Structure

- `Papers/arxiv_2509_14655/Defs.lean`: core carriers, norm-estimate functionals, kernels, and
  concrete symbols/domains:
  - `discSupNorm`, `IsDiscSelfMap`, `discCompositionOp` (wrapping `TauCeti.HardySpace.compositionOp`
    on `TauCeti.HardySpace`)
  - `newNormEstimateFun`, `newNormEstimate`, `classicalNormEstimate`, and the fundamental
    inequalities `IsDiscSelfMap.sqrt_one_sub_sq_div_eq_classicalNormEstimate`,
    `IsDiscSelfMap.one_sub_norm_zero_le_norm_one_sub_conj_mul` (Eq. (2.6)),
    `IsDiscSelfMap.newNormEstimate_le_classicalNormEstimate`, and
    `IsDiscSelfMap.inv_sqrt_one_sub_sq_le_newNormEstimate`
  - `szegoKernel` and `deBrangesRovnyakKernel` on `Metric.ball (0 : ℂ) 1`
  - `monomialPlusConst`, `lunarDomain`, `inscribedSquareDomain`, `deddensThirdMap`,
    `deddensHalfMap`, `schwartzRatio`, and `schwartzNormEstimate`
- `Papers/arxiv_2509_14655/RKHSComposition.lean`: general reproducing kernel Hilbert space (`RKHS`)
  kernel-positivity theory (Sections 2 and 4):
  - `IsPosSemidefKernel` and its closure operations (Schur product `.mul`, powers `.pow`,
    pullback `.pullback`, diagonal rescaling `.conj_rescaling`, rank-one `.rankOne`, Euclidean
    inner product `.inner`, RKHS kernel `.rkhs_kernel`, and $2 \times 2$ determinant inequality
    `.diag_mul_sub_apply_mul_conj`)
  - Vector membership characterization (Eq. (2.1)):
    `exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel`
  - Two-RKHS and single-RKHS multiplier characterization and norm (Eqs. (2.2)–(2.3), Paulsen–Raghupathi
    Theorem 5.21): `IsRKHSMultiplierBetween`, `rkhsMultiplierOp`,
    `isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel`,
    `isRKHSMultiplierBetween_iff_exists_isPosSemidefKernel`, `norm_rkhsMultiplierOp_eq_sInf`,
    `isMultiplier_and_norm_le_iff_isPosSemidefKernel`, `norm_multiplierOp_eq_sInf`
  - Composition operator characterization and norm (Eq. (4.1)):
    `IsRKHSCompositionBounded`, `rkhsCompositionOp`,
    `isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel`, `norm_rkhsCompositionOp_eq_sInf`
  - Quotient kernel `rkhsQuotientKernel`, algebraic identities Eq. (4.2) and Eq. (4.3)
    (`isPosSemidefKernel_quotientKernel_eq_E2`, `isPosSemidefKernel_quotientKernel_eq_E3`), and
    Theorem 4.1 (`rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel`)
  - Hardy space multiplier isometry (`isMultiplier_hardySpace_of_isBoundedHolomorphicOn`,
    `multiplierOp_hardySpace_eq_analyticToeplitz`, `norm_multiplierOp_hardySpace_eq_discSupNorm`),
    de Branges–Rovnyak identities Eq. (2.4) and Eq. (2.5)
    (`isPosSemidefKernel_deBrangesRovnyak_eq_R1`, `isPosSemidefKernel_deBrangesRovnyak_eq_R2`),
    Theorem 1.1 / Theorem 2.1 (`norm_discCompositionOp_le_newNormEstimate`,
    `norm_discCompositionOp_le_newNormEstimate_le_classicalNormEstimate`), and concrete witness
    `isRKHSMultiplierBetween_hardySpace_deddensThirdMap`
- `Papers/arxiv_2509_14655/SharperEstimates.lean`: Section 3 analysis of strictness and equality of
  the new and classical norm bounds:
  - Theorem 3.1: `newNormEstimate_le_sqrt_div_one_sub_mul_discSupNorm`,
    `newNormEstimate_lt_classicalNormEstimate_of_discSupNorm_lt_one`
  - Origin-fixing case ($\varphi(0) = 0$): `classicalNormEstimate_eq_one_of_map_zero`,
    `newNormEstimate_eq_one_of_map_zero`, `newNormEstimate_eq_classicalNormEstimate_of_map_zero`
  - Eq. (3.1) and Proposition 3.2:
    `discSupNorm_monomialPlusConst`, `isDiscSelfMap_monomialPlusConst_iff`,
    `newNormEstimate_monomialPlusConst`,
    `newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff`,
    `image_monomialPlusConst_ball`, `frontier_image_monomialPlusConst_ball`,
    `norm_add_norm_eq_one_iff_div_norm_mem_frontier_image_monomialPlusConst`
  - Theorem 1.2 / Theorem 3.3: `unit_mem_frontier_image_iff_mem_closure`,
    `unit_mem_frontier_closure_image_iff_mem_frontier`,
    `newNormEstimate_eq_classicalNormEstimate_iff_mem_closure`,
    `newNormEstimate_eq_classicalNormEstimate_iff_frontier`,
    `newNormEstimate_eq_classicalNormEstimate_iff_frontier_closure`
- `Papers/arxiv_2509_14655/BallHardy.lean`: Section 4 multivariable Hardy space $H^2(\mathbb{B}^n)$
  and Corollary 4.2:
  - `ballHardyWeight`, `ballSzegoKernel`, `hasSum_monomial_div_ballHardyWeight`,
    `hasSum_norm_monomial_sq_div_ballHardyWeight`,
    `tsum_monomial_div_ballHardyWeight_eq_ballSzegoKernel`
  - `BallHardySpace n` (`lp (fun _ : Fin n → ℕ ↦ ℂ) 2`), `instRKHSBallHardySpace`,
    `ballHardySpace_kernel_apply_one`
  - Weighted Bergman-to-Hardy limit (`monomialWeight_div_zero_le_ballHardyWeight`,
    `tendsto_monomialWeight_div_zero_ballHardyWeight`) and bounded holomorphic multiplier theorem
    `isMultiplier_ballHardySpace_of_bounded_holomorphic`
  - `IsBallToDiscMap`, `ballNewNormEstimateFun`, `ballNewNormEstimate`,
    `isPosSemidefKernel_ballQuotientKernel`, Corollary 4.2
    (`ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp`,
    `ballHardy_compositionOp_bounded_and_norm_le`), and concrete witnesses
    (`ballCoordAddOneDivThree`, `ballNewNormEstimate_ballCoordAddOneDivThree`,
    `ballHardy_compositionOp_bounded_and_norm_le_witness`,
    `isRKHSMultiplierBetween_druryArveson_ballHardy`)
- `Papers/arxiv_2509_14655/OperatorProperties.lean`: Riemann mappings, compactness, and
  non-compactness / boundary behavior for Section 5:
  - Simple connectivity and Riemann mapping existence onto `lunarDomain` and
    `inscribedSquareDomain`: `isSimplyConnected_lunarDomain`, `exists_riemannMap_lunarDomain`,
    `isSimplyConnected_inscribedSquareDomain`, `exists_riemannMap_inscribedSquareDomain`
  - Compactness criteria: `isCompactOperator_discCompositionOp_of_discSupNorm_lt_one`
    ($\|\varphi\|_\infty < 1 \implies C_\varphi$ compact) and
    `isCompactOperator_discCompositionOp_of_mapsTo_inscribedSquareDomain` (polygonal compactness
    for analytic maps into `inscribedSquareDomain`)
  - Non-compactness and boundary values: `not_isCompactOperator_discCompositionOp_deddensHalfMap`,
    `not_isCompactOperator_discCompositionOp_of_bijOn_lunarDomain`,
    `not_isInnerFunction_of_bijOn_lunarDomain`,
    `unitCircleMeasure_norm_innerRadialMap_eq_one_pos_of_bijOn_lunarDomain`
- `Papers/arxiv_2509_14655/ExactNorms.lean`: cited exact operator-norm identities for Remark 5.6:
  - Nordgren's inner-function norm attainment (`norm_discCompositionOp_eq_classicalNormEstimate_of_isInnerFunction`)
  - Cowen–MacCluer Theorem 9.4 (`norm_discCompositionOp_deddensThirdMap`, proving
    $\|C_{\varphi}\| = \sqrt{6 / (3 + \sqrt{5})}$ for $\varphi(z) = \frac{1 + z}{3}$ via unitary
    conjugation by self-adjoint involutive Möbius weighted composition operators)
- `Papers/arxiv_2509_14655/ExamplesAndSchwartz.lean`: Sections 5 and 6 (Examples 5.1–5.5, Remark
  5.6, and Proposition 6.1):
  - Example 5.1: `one_notMem_closure_lunarDomain`, `one_notMem_frontier_closure_lunarDomain`,
    `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_lunarDomain`,
    `discSupNorm_eq_one_of_closure_image_eq_closure_lunarDomain`, `example_5_1_riemannMap`,
    together with the auxiliary affine witness `lunarWitnessMap` (`discSupNorm_lunarWitnessMap`,
    `newNormEstimate_lunarWitnessMap_lt_classicalNormEstimate`)
  - Example 5.2: `inscribedSquareDomain_subset_ball`, `closure_inscribedSquareDomain`,
    `one_notMem_closure_inscribedSquareDomain`,
    `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_inscribedSquareDomain`,
    `discSupNorm_eq_one_of_closure_image_eq_closure_inscribedSquareDomain`,
    `mapsTo_lunarWitnessMap_inscribedSquareDomain`, `example_5_2_riemannMap`
  - Example 5.3: `isDiscSelfMap_deddensThirdMap`, `discSupNorm_deddensThirdMap`,
    `seven_ninths_le_norm_one_sub_conj_mul_deddensThirdMap`, `newNormEstimate_deddensThirdMap`,
    `classicalNormEstimate_deddensThirdMap`, `norm_discCompositionOp_deddensThirdMap_le`,
    `six_mul_sqrt_two_div_seven_lt_sqrt_two`,
    `newNormEstimate_deddensThirdMap_lt_classicalNormEstimate`
  - Example 5.4 (`bddCO.tex:797-810`): `inscribedSquareVertex`,
    `inscribedSquareVertex_mem_frontier_closure`,
    `div_norm_eq_inscribedSquareVertex_of_eq_one_add_I_div_four`,
    `newNormEstimate_eq_classicalNormEstimate_of_mapsTo_inscribedSquareDomain_diag`,
    `example_5_4_riemannMap`
  - Example 5.5 (`bddCO.tex:815-829`): `isDiscSelfMap_deddensHalfMap`,
    `discSupNorm_deddensHalfMap`, `one_mem_frontier_image_deddensHalfMap`,
    `newNormEstimate_deddensHalfMap_eq_classicalNormEstimate`,
    `classicalNormEstimate_deddensHalfMap`, `newNormEstimate_deddensHalfMap`
  - Remark 5.6: `inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp`,
    `inv_sqrt_le_norm_discCompositionOp_le_classicalNormEstimate`,
    `norm_discCompositionOp_eq_one_of_map_zero`, `isDiscSelfMap_const`,
    `newNormEstimate_const_eq`, `norm_discCompositionOp_const_eq`,
    `norm_discCompositionOp_eq_newNormEstimate_eq_classicalNormEstimate_of_isInnerFunction`,
    `sqrt_six_div_three_add_sqrt_five_lt_six_mul_sqrt_two_div_seven`,
    `sqrt_six_div_three_add_sqrt_five_lt_newNormEstimate_deddensThirdMap`,
    `norm_discCompositionOp_deddensThirdMap_lt_newNormEstimate`,
    `norm_discCompositionOp_deddensThirdMap_lt_classicalNormEstimate`
  - Section 6, Proposition 6.1: `norm_zero_lt_discSupNorm_iff_exists_ne`,
    `classicalRatio_lt_schwartzRatio_of_discSupNorm_lt_one`,
    `classicalNormEstimate_le_schwartzNormEstimate`,
    `classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one`,
    `classicalNormEstimate_eq_schwartzNormEstimate_iff_or`,
    `classicalNormEstimate_eq_schwartzNormEstimate_iff`,
    `norm_discCompositionOp_lt_classical_lt_schwartz`, and concrete evaluations
    (`schwartzRatio_deddensThirdMap`, `schwartzNormEstimate_deddensThirdMap`,
    `norm_discCompositionOp_lt_classical_lt_schwartz_deddensThirdMap`)

## Formalization Notes

- **Introduction inequality-chain typo (`bddCO.tex:179`):** At the end of the four-term chain in the
  Introduction (`bddCO.tex:177-179`), the manuscript prints "$\|\varphi\|_\infty < 1$ and
  $\varphi(0) = 0$" where $\varphi(0) \neq 0$ is intended (as in `bddCO.tex:171` and Proposition 6.1);
  indeed, when $\varphi(0) = 0$, the middle strict inequalities collapse to equalities. The Lean
  theorem `norm_discCompositionOp_lt_classical_lt_schwartz` faithfully uses `hφ0 : φ 0 ≠ 0`.
- **Proposition 6.1 (Non-constancy hypothesis):** In `arXiv:2509.14655v2`, Proposition 6.1 is
  stated under the hypotheses $\|\varphi\|_\infty < 1$ and $\varphi(0) \neq 0$, omitting a
  non-constancy assumption. For a nonzero constant self-map $\varphi(z) \equiv c$ with
  $0 < |c| < 1$, one has $\|\varphi\|_\infty = |\varphi(0)|$, so the denominator
  $\|\varphi\|_\infty - |\varphi(0)|$ in H. Schwartz's ratio vanishes. The Lean formalization
  (`classicalRatio_lt_schwartzRatio_of_discSupNorm_lt_one` and
  `classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one`) makes the required
  non-constancy hypothesis explicit as `hnonconst : ‖φ 0‖ < discSupNorm φ`, which is shown to be
  equivalent to $\varphi$ being non-constant on $\mathbb{D}$ in `norm_zero_lt_discSupNorm_iff_exists_ne`.
- **Positive-integer convention in Proposition 3.2:** Following the paper's convention
  $\mathbb{N} = \{1, 2, \dots\}$, the Lean formalization of Proposition 3.2
  (`isDiscSelfMap_monomialPlusConst_iff`, `newNormEstimate_monomialPlusConst`, and
  `newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff`) includes `0 < n` for `n : ℕ`
  and drops the redundant `a ≠ 0` hypothesis where not needed.
- **Non-vanishing denominators and kernel index conventions in Eq. (4.1) & Theorem 4.1 (`bddCO.tex:613, 647`):**
  The formalization of Theorem 4.1 (`rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel`)
  makes explicit the non-vanishing denominator hypotheses `hk₁_ne` and `hkα_ne` that are
  implicit in the paper's quotient expressions. In Eq. (4.1) (`bddCO.tex:613`), the manuscript
  writes $c^2 k_1(x, y) - k_2(\varphi(x), \varphi(y)) \ge 0$ where
  $c^2 k_2(x, y) - k_1(\varphi(x), \varphi(y)) \ge 0$ is intended for
  $C_\varphi : \mathcal{H}(k_1) \to \mathcal{H}(k_2)$ (matching Eqs. (4.2)–(4.3) and
  `bddCO.tex:639-647`), and in the display at `bddCO.tex:647` it writes
  $k_1(\varphi(y), \varphi(x))$ where $k_1(\varphi(x), \varphi(y))$ is meant. The Lean
  formalization (`isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel` and
  `rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel`) uses the consistent kernel
  $(x, y) \mapsto M^2 k_2(x, y) - k_1(\varphi(x), \varphi(y))$ (the transpose preserves positive
  semi-definiteness).
- **Example 5.1 Riemann map vs. auxiliary affine witness:** In addition to the unconditional Riemann
  mapping existence and properties on `lunarDomain` (`example_5_1_riemannMap`, which achieves
  `discSupNorm φ = 1`, unimodular boundary values on positive measure, non-innerness, and
  non-compactness), the formalization retains the explicit auxiliary affine witness
  `lunarWitnessMap` ($\varphi(z) = \frac{1}{4} + \frac{1}{8}z$), noting explicitly that it has
  $\|\varphi\|_\infty = \frac{3}{8} < 1$ (`discSupNorm_lunarWitnessMap`).

## Source-to-Lean Correspondence Table

| Paper Item (`bddCO.tex`) | Description | Lean 4 Declaration (`Papers.arxiv_2509_14655.*`) |
| :--- | :--- | :--- |
| Theorem 1.1 / Theorem 2.1 | $\|C_\varphi\| \le \text{newNormEstimate}(\varphi) \le \text{classicalNormEstimate}(\varphi)$ on $H^2(\mathbb{D})$ | `norm_discCompositionOp_le_newNormEstimate`, `IsDiscSelfMap.newNormEstimate_le_classicalNormEstimate`, `norm_discCompositionOp_le_newNormEstimate_le_classicalNormEstimate` |
| Theorem 1.2 | Equality holds iff $\varphi(0)/|\varphi(0)| \in \partial(\varphi(\mathbb{D}))$ (equivalently $\partial(\overline{\varphi(\mathbb{D})})$; for $\varphi(0) \ne 0$) | `newNormEstimate_eq_classicalNormEstimate_iff_frontier`, `newNormEstimate_eq_classicalNormEstimate_iff_frontier_closure` |
| Eq. (2.1) | $f \in \mathcal{H}_k$ with $\|f\| \le c$ iff $c^2 k(z,w) - f(z)\overline{f(w)} \ge 0$ | `exists_rkhs_eq_and_norm_le_iff_isPosSemidefKernel` |
| Eqs. (2.2)–(2.3) | Multiplier positivity characterization and operator norm (two-RKHS and single-RKHS) | `IsRKHSMultiplierBetween`, `rkhsMultiplierOp`, `isRKHSMultiplierBetween_and_norm_le_iff_isPosSemidefKernel`, `isRKHSMultiplierBetween_iff_exists_isPosSemidefKernel`, `norm_rkhsMultiplierOp_eq_sInf`, `isMultiplier_and_norm_le_iff_isPosSemidefKernel`, `norm_multiplierOp_eq_sInf` |
| Eqs. (2.4)–(2.6) | de Branges–Rovnyak kernel factorization and denominator lower bound on $H^2(\mathbb{D})$ | `isPosSemidefKernel_deBrangesRovnyak_eq_R1`, `isPosSemidefKernel_deBrangesRovnyak_eq_R2`, `IsDiscSelfMap.one_sub_norm_zero_le_norm_one_sub_conj_mul` |
| Theorem 3.1 | Strict inequality when $\|\varphi\|_\infty < 1$ and $\varphi(0) \ne 0$ | `newNormEstimate_le_sqrt_div_one_sub_mul_discSupNorm`, `newNormEstimate_lt_classicalNormEstimate_of_discSupNorm_lt_one` |
| Eq. (3.1) & Proposition 3.2 | Norm and equality criterion for $\varphi(z) = a z^n + b$ | `discSupNorm_monomialPlusConst`, `isDiscSelfMap_monomialPlusConst_iff`, `newNormEstimate_monomialPlusConst`, `newNormEstimate_monomialPlusConst_eq_classicalNormEstimate_iff`, `norm_add_norm_eq_one_iff_div_norm_mem_frontier_image_monomialPlusConst` |
| Theorem 3.3 | Equality holds iff $\varphi(0)/|\varphi(0)| \in \partial(\varphi(\mathbb{D}))$ (for $\varphi(0) \ne 0$) | `newNormEstimate_eq_classicalNormEstimate_iff_mem_closure`, `newNormEstimate_eq_classicalNormEstimate_iff_frontier` |
| Eq. (4.1) | Composition operator positivity characterization and norm on an RKHS | `isRKHSCompositionBounded_and_norm_le_iff_isPosSemidefKernel`, `norm_rkhsCompositionOp_eq_sInf` |
| Eqs. (4.2)–(4.3) & Theorem 4.1 | General RKHS quotient-kernel positivity identities and composition operator norm bound | `isPosSemidefKernel_quotientKernel_eq_E2`, `isPosSemidefKernel_quotientKernel_eq_E3`, `rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel` |
| Corollary 4.2 (`bddCO.tex:660-681`) | Composition operator norm estimate $C_\varphi : H^2(\mathbb{D}) \to H^2(\mathbb{B}^n)$ | `isPosSemidefKernel_ballQuotientKernel`, `ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp`, `ballHardy_compositionOp_bounded_and_norm_le` |
| Example 5.1 | Lunar domain $\Omega = \{z \in \mathbb{D} : |z - 1| > 1/2\}$: Riemann map with $\|\varphi\|_\infty = 1$, non-innerness, unimodular boundary values on positive measure, non-compactness, strict inequality, and compactness when $\|\varphi\|_\infty < 1$ | `example_5_1_riemannMap`, `not_isInnerFunction_of_bijOn_lunarDomain`, `unitCircleMeasure_norm_innerRadialMap_eq_one_pos_of_bijOn_lunarDomain`, `not_isCompactOperator_discCompositionOp_of_bijOn_lunarDomain`, `isCompactOperator_discCompositionOp_of_discSupNorm_lt_one`, `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_lunarDomain`, `discSupNorm_eq_one_of_closure_image_eq_closure_lunarDomain` |
| Example 5.2 | Inscribed square domain Riemann map with $\varphi(0) = 1/4$, $\|\varphi\|_\infty = 1$, polygonal compactness, and strict inequality | `example_5_2_riemannMap`, `isCompactOperator_discCompositionOp_of_mapsTo_inscribedSquareDomain`, `inscribedSquareDomain_subset_ball`, `closure_inscribedSquareDomain`, `newNormEstimate_lt_classicalNormEstimate_of_mapsTo_inscribedSquareDomain`, `discSupNorm_eq_one_of_closure_image_eq_closure_inscribedSquareDomain` |
| Example 5.3 | Affine symbol $\varphi(z) = \frac{1}{3}(1 + z)$: $\|C_\varphi\| \le \frac{6\sqrt{2}}{7} < \sqrt{2}$ | `discSupNorm_deddensThirdMap`, `seven_ninths_le_norm_one_sub_conj_mul_deddensThirdMap`, `newNormEstimate_deddensThirdMap`, `classicalNormEstimate_deddensThirdMap`, `norm_discCompositionOp_deddensThirdMap_le`, `newNormEstimate_deddensThirdMap_lt_classicalNormEstimate` |
| Example 5.4 (`bddCO.tex:797-810`) | Inscribed square domain Riemann map with $\varphi(0) = \frac{1+i}{4}$, polygonal compactness, and equality | `example_5_4_riemannMap`, `inscribedSquareVertex_mem_frontier_closure`, `div_norm_eq_inscribedSquareVertex_of_eq_one_add_I_div_four`, `newNormEstimate_eq_classicalNormEstimate_of_mapsTo_inscribedSquareDomain_diag` |
| Example 5.5 (`bddCO.tex:815-829`) | Affine symbol $\varphi(z) = \frac{1+z}{2}$ achieving equality at $\sqrt{3}$ with non-compact $C_\varphi$ | `one_mem_frontier_image_deddensHalfMap`, `newNormEstimate_deddensHalfMap_eq_classicalNormEstimate`, `classicalNormEstimate_deddensHalfMap`, `newNormEstimate_deddensHalfMap`, `not_isCompactOperator_discCompositionOp_deddensHalfMap` |
| Remark 5.6 | Lower bound $(1 - |\varphi(0)|^2)^{-1/2} \le \|C_\varphi\|$, exact norms for $\varphi(0) = 0$, constants, and inner functions (Nordgren), Cowen–MacCluer Theorem 9.4 norm and strict gap for $\varphi(z) = \frac{1}{3}(1 + z)$ | `inv_sqrt_one_sub_norm_zero_sq_le_norm_discCompositionOp`, `norm_discCompositionOp_eq_one_of_map_zero`, `norm_discCompositionOp_const_eq`, `norm_discCompositionOp_eq_classicalNormEstimate_of_isInnerFunction`, `norm_discCompositionOp_eq_newNormEstimate_eq_classicalNormEstimate_of_isInnerFunction`, `norm_discCompositionOp_deddensThirdMap`, `sqrt_six_div_three_add_sqrt_five_lt_newNormEstimate_deddensThirdMap`, `norm_discCompositionOp_deddensThirdMap_lt_newNormEstimate` |
| Section 6, Proposition 6.1 | Classical estimate is sharper than H. Schwartz's thesis estimate ($\text{classicalNormEstimate} \le \text{schwartzNormEstimate}$, strict when $\|\varphi\|_\infty < 1$, $\varphi(0) \ne 0$, and $\|\varphi(0)\| < \|\varphi\|_\infty$) | `classicalNormEstimate_le_schwartzNormEstimate`, `classicalNormEstimate_lt_schwartzNormEstimate_of_discSupNorm_lt_one`, `classicalNormEstimate_eq_schwartzNormEstimate_iff`, `norm_discCompositionOp_lt_classical_lt_schwartz` |
