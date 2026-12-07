# Identifying Memorization of Diffusion Models through $p$-Laplace Analysis: Estimators, Bounds and Applications

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, differential and integral operators, score-based
$p$-Laplace estimators, diffusion score identities, Gaussian convolution regularity, analytical
Gaussian mixture formulas, and boundary flux error bounds from `arXiv:2505.08246v2`.

## Formalization Notes

All citations below refer to the compiled LaTeX source `jmiv_submission.tex`
of `arXiv:2505.08246v2`.

### 1. Normalization and Scaling of the Induced Noisy Density (Section 3.4, lines 393–397)

- **Source location (`arXiv:2505.08246v2`):** Section 3.4, paragraph *Regularity for Applying the
  Divergence Theorem*, `jmiv_submission.tex` lines 393–397.
- **Printed statement:** The display equation writes the density induced by the forward perturbation
  $x = \sqrt{1 - \alpha}\, x_0 + \sqrt{\alpha}\, \varepsilon$ (Eq. `\ref{eq:alpha_perturb}`) as
  $$p_\alpha(x) = \sqrt{1 - \alpha} \int_{\mathbb{R}^d} p_0(y)\, G_\alpha(x - y)\, \mathrm{d}y,$$
  where $G_\alpha = \mathcal{N}(0, \alpha I_d)$.
- **Discrepancy:** Because both $p_0$ and $G_\alpha$ integrate to $1$ on $\mathbb{R}^d$, their
  convolution $p_0 * G_\alpha$ integrates to $1$, so multiplying by $\sqrt{1 - \alpha}$ yields
  total integral $\sqrt{1 - \alpha} \ne 1$ for every $\alpha \in (0, 1)$, and omits the
  $\sqrt{1 - \alpha}$ rescaling of $x_0$ inside the argument of $p_0$ (or $G_\alpha$). The true
  probability density of $x = \sqrt{1 - \alpha}\, x_0 + \sqrt{\alpha}\, \varepsilon$ with
  $x_0 \sim p_0$ is
  $$p_\alpha^{\text{true}}(x) = \int_{\mathbb{R}^d} p_0(y)\, G_\alpha(x - \sqrt{1 - \alpha}\, y)\, \mathrm{d}y = \bigl((1 - \alpha)^{-d/2} p_0(\cdot / \sqrt{1 - \alpha})\bigr) * G_\alpha(x).$$
- **Formalized counterexample:**
  `Papers.arxiv_2505_08246.erratum_gaussianConvolvedDensity_not_unit_mass` in
  `Papers/arxiv_2505_08246/GaussianConvolution.lean` proves that for the standard isotropic
  Gaussian probability density $p_0 = \mathcal{N}(0, I_d)$ on $\mathbb{R}^d$ (which is $C^\infty$,
  strictly positive, and has $\int p_0 = 1$) at $\alpha = 1/2$, the printed formula
  `paperWrittenConvolvedDensity (1/2) p₀` integrates to $\sqrt{1/2} \ne 1$.
- **Repaired formalization:** `Papers.arxiv_2505_08246.inducedNoisyDensity` in
  `Papers/arxiv_2505_08246/GaussianConvolution.lean` formalizes the exact induced density
  $p_\alpha^{\text{true}}$, proves its convolution form (`inducedNoisyDensity_eq_convolution`),
  $C^\infty$ smoothness (`contDiff_inducedNoisyDensity`), strict positivity
  (`inducedNoisyDensity_pos`), and unit total mass (`integral_inducedNoisyDensity_eq_one`). The
  qualitative conclusion of Section 3.4—that $p_\alpha$ is $C^\infty$ and strictly positive for
  $\alpha > 0$—remains valid for both formulas (`contDiff_paperWrittenConvolvedDensity`,
  `paperWrittenConvolvedDensity_pos`).

### 2. Equality vs. Inequality in the Multivariable Mean Value Theorem Step (Appendix A, lines 685–687)

- **Source location (`arXiv:2505.08246v2`):** Appendix A, *Proof of Proposition 1*,
  `jmiv_submission.tex` lines 685–687.
- **Printed statement:** For $F(x) = \|x\|^k (x \cdot n)$ on $B_M(0)$ and $u, v$ satisfying
  Assumptions `(a)–(c)` of Proposition 1, the proof states that by the Mean Value Theorem there
  exists $c \in \{t u + (1 - t) v \mid t \in [0, 1]\}$ such that
  $$|F(u) - F(v)| = \|\nabla F(c)\| \cdot \|u - v\|.$$
- **Discrepancy:** The multivariable Mean Value Theorem gives
  $F(u) - F(v) = \langle \nabla F(c), u - v \rangle$, which by Cauchy–Schwarz yields the inequality
  $|F(u) - F(v)| \le \|\nabla F(c)\| \cdot \|u - v\|$, not equality whenever $\nabla F(c)$ is not
  collinear with $u - v$.
- **Formalized counterexample:**
  `Papers.arxiv_2505_08246.erratum_appendixA_mvt_equality_false` in
  `Papers/arxiv_2505_08246/ErrorBounds.lean` proves on $\mathbb{R}^2$ with $p = 2$ ($k = 0$), unit
  normal $n = e_0$, $u = e_0 + e_1$, and $v = e_0 - e_1$ (satisfying $\|n\| = 1$ and
  $\|t u + (1 - t) v\| \ge 1 > 1/2$ for all $t \in [0, 1]$) that $|F(u) - F(v)| = 0$, whereas
  $\|\nabla F(c)\| \cdot \|u - v\| = 2 \ne 0$ for every point $c$ on the line segment $[u, v]$.
- **Repaired formalization:** `Papers.arxiv_2505_08246.exists_mem_Ioo_directionalPLaplaceFlux_sub_eq`
  and `Papers.arxiv_2505_08246.exists_mem_Ioo_abs_directionalPLaplaceFlux_sub_le` in
  `Papers/arxiv_2505_08246/ErrorBounds.lean` establish the exact inner-product MVT identity and
  the Cauchy–Schwarz upper bound $|F(u) - F(v)| \le \|\nabla F(c)\| \cdot \|u - v\|$, from which
  Proposition 1 (`abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound` and its variants) follows
  without change to the theorem statement.

## Source & Attribution

- **Title:** Identifying Memorization of Diffusion Models through $p$-Laplace Analysis: Estimators, Bounds and Applications
- **Authors:** Jonathan Brokman, Itay Gershon, Amit Giloni, Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa
- **Copyright:** Copyright © 2025–2026 Jonathan Brokman, Itay Gershon, Amit Giloni, Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa (retained under CC BY 4.0)
- **Source:** <https://arxiv.org/abs/2505.08246> (`arXiv:2505.08246v2`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties:** The original work is licensed under CC BY 4.0 without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0 Legal Code (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2505_08246.lean` and `Papers/arxiv_2505_08246/` together with this `README.md` constitute an AI-generated formalization adapted from `arXiv:2505.08246v2`, translating the paper's mathematical definitions, identities, estimators, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, and theorems in this formalization are proved inside
`namespace Papers.arxiv_2505_08246` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms, zero external megatheorems, and zero open-conjecture
hypotheses. Every mathematical object is stated directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, including `TauCeti.PDE.pLaplaceVec`, `MeasureTheory.fderivDivergence`,
`MeasureTheory.integral_fderivDivergence_ball_eq_sphere`,
`TauCeti.Probability.multivariateGaussianPDFReal`,
`TauCeti.Probability.multivariateGaussianMixturePDFReal`, `TauCeti.heatKernel`, and
`MeasureTheory.convolution`.

The empirical experiments in Section 4 (training a 2-layer MLP diffusion model via stochastic
gradient descent on synthetic 2D samples and evaluating pre-trained Stable Diffusion v1.4 on
LAION-5B prompts) are numerical benchmarks outside the scope of deductive proof. All analytical
quantities, identities, and models entering Section 4—including isotropic Gaussian and Gaussian
mixture model (GMM) log-probability densities and score fields, the exact $p$-Laplace boundary flux
at Gaussian peaks ($\overline{\Delta_1 s}(x_0) = -d/R = -2$ for $d = 2, R = 1$), the
$0$-homogeneity / magnitude-error invariance of the $1$-Laplace boundary estimator,
replication-induced mixture weights, Classifier-Free Guidance (CFG) and promptless score-magnitude
baselines, and concrete 2D intended-domain verifications of Proposition 1—are formalized.

Two minor discrepancies in the printed text of `arXiv:2505.08246v2` (Section 3.4 lines 393–397 and
Appendix A lines 685–687) are documented with compiling Lean counterexamples and repaired
statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2505.08246v2`) | Lean 4 Module | Key Formalized Declarations (`Papers.arxiv_2505_08246.*`) |
|:--- |:--- |:--- |
| Section 1: Introduction & Section 3.4 Geometry | `Papers.arxiv_2505_08246.PLaplaceOperators` | `scoreField`, `pLaplaceField`, `pLaplace`, `pLaplaceVec_smul_real`, `pLaplaceField_smul`, `pLaplace_smul`, `euclideanPDirichletEnergy`, `euclideanPDirichletEnergy_eq_integral_inner_pLaplaceVec`, `euclideanPDirichletEnergy_eq_integral_neg_pLaplace_mul`, `integral_neg_pLaplace_mul_self_nonneg`, `ballVolume`, `sphereSurfaceArea`, `outwardUnitNormal`, `ballVolume_eq_pi_rpow_div_gamma`, `sphereSurfaceArea_eq_two_mul_pi_rpow_div_gamma`, `sphereSurfaceArea_div_ballVolume` |
| Section 3.1: Hypothesis & Section 3.4: $p$-Laplace Estimation | `Papers.arxiv_2505_08246.PLaplaceEstimators` | `avgVolumePLaplace`, `avgBoundaryPLaplace`, `avgVolumePLaplace_eq_avgBoundaryPLaplace`, `avgVolumePLaplace_eq_avgBoundaryPLaplace_of_ne_zero`, `mcVolumePLaplace`, `mcBoundaryPLaplace`, `unnormalizedMcBoundaryPLaplace`, `mcBoundaryPLaplace_eq_dim_div_radius_mul_unnormalized`, `avgBoundaryPLaplace_one_congr_pos_smul`, `mcBoundaryPLaplace_one_congr_pos_smul`, `avgBoundaryPLaplace_neg_of_inward`, `mcBoundaryPLaplace_neg_of_inward` |
| Sections 3.2–3.3: Diffusion Model Settings & Score Learning | `Papers.arxiv_2505_08246.DiffusionScore` | `gradient_log_multivariateGaussianPDFReal_smul_one`, `forwardPerturb`, `forwardTransitionPDF`, `marginalNoisyPDF`, `contDiff_marginalNoisyPDF`, `marginalNoisyPDF_pos`, `gradient_marginalNoisyPDF`, `contDiff_scoreField_marginalNoisyPDF`, `mmseNoisePredictor`, `mmseNoisePredictor_eq_neg_sqrt_smul_gradient_log`, `mmseNoisePredictor_eq_neg_sqrt_smul_scoreField`, `empiricalMmseNoisePredictor_eq_neg_sqrt_smul_gradient_log`, `vpNoiseSchedule`, `reverseTimePDF`, `vpReverseDrift`, `latentForwardPerturb`, `latentDecode` |
| Section 3.4: Regularity for Applying the Divergence Theorem | `Papers.arxiv_2505_08246.GaussianConvolution` | `inducedNoisyDensity`, `inducedNoisyDensity_eq_convolution`, `contDiff_inducedNoisyDensity`, `inducedNoisyDensity_pos`, `integral_inducedNoisyDensity_eq_one`, `paperWrittenConvolvedDensity`, `contDiff_paperWrittenConvolvedDensity`, `integral_paperWrittenConvolvedDensity_eq_sqrt_sub`, `erratum_gaussianConvolvedDensity_not_unit_mass` |
| Section 3.5: Error Bounds (Proposition 1) & Appendix A: Proof of Proposition 1 | `Papers.arxiv_2505_08246.ErrorBounds` | `directionalPLaplaceFlux`, `gradient_directionalPLaplaceFlux`, `norm_gradient_directionalPLaplaceFlux_le`, `norm_gradient_directionalPLaplaceFlux_le_of_nonneg`, `norm_gradient_directionalPLaplaceFlux_le_of_neg`, `exists_mem_Ioo_abs_directionalPLaplaceFlux_sub_le`, `erratum_appendixA_mvt_equality_false`, `pointwisePLaplaceErrorBound`, `pLaplaceErrorBound`, `abs_inner_pLaplaceVec_sub_le_pointwisePLaplaceErrorBound`, `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_aestronglyMeasurable`, `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_continuousOn`, `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound`, `abs_avgVolumePLaplace_sub_le_pLaplaceErrorBound`, `abs_mcBoundaryPLaplace_sub_le_pLaplaceErrorBound` |
| Sections 4.1–4.5: Analytical GMM Setup, Replication Weights, CFG Baselines, and Error Bound Verification | `Papers.arxiv_2505_08246.AnalyticalGMM` | `isotropicGMMPDF`, `contDiff_isotropicGMMPDF`, `scoreField_isotropicGMMPDF`, `replicatedMixtureDensity`, `replicatedMixtureDensity_paper_params`, `cfgGuidanceMagnitude`, `promptlessScoreMagnitude`, `avgBoundaryPLaplace_scoreField_gaussian`, `avgBoundaryPLaplace_one_scoreField_gaussian_fin_two_radius_one`, `gmm2D_proposition1_joint_witness`, `gmm2D_proposition1_directional_witness` |
