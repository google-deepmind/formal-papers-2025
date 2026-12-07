# Formalization of `arXiv:2509.05765v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, and Xiaoqi Yang,
*A Globalized Semismooth Newton Method for Prox-regular Optimization Problems* (`arXiv:2509.05765v1`,
`Final_version.tex`), exported via
[`Papers/arxiv_2509_05765/`](Papers/arxiv_2509_05765/) inside `namespace Papers.arxiv_2509_05765`.

## Source & Attribution

- **Title**: *A Globalized Semismooth Newton Method for Prox-regular Optimization Problems*
- **Author(s)**: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, Xiaoqi Yang
- **Copyright**: Copyright © 2025 Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, Xiaoqi Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05765 (`arXiv:2509.05765v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Mathematical coverage**: Formalizes all definitions, assumptions, algorithms, lemmas,
  propositions, theorems, remarks, regularizer examples (`ℓ_q^q` for `0 < q < 1` including
  `q = 1/2, 2/3`, and matrix-general / forward-difference fused zero-norm with box constraints),
  and both Appendix A subsections from `arXiv:2509.05765v1`.
- **Empirical / prose sections**: Section 6 (`Numerical experiments`, Tables 1–3) reports MATLAB
  R2024b empirical benchmarks on LIBSVM datasets and blurred `cameraman.tif` recovery, and Section 7
  (`Conclusions`) is a prose summary; neither introduces unproved mathematical theorems (the
  single-valuedness / local Lipschitz verification remark at `Final_version.tex:947` is covered by
  the Section 5 proofs).
- **Source clarifications & repairs**: Formalized counterexamples and sharp repairs for source
  claims in `arXiv:2509.05765v1` are documented below under `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Modules

| Module | Contents |
|---|---|
| `PaperLib.Optimization.VariationalAnalysis.MetricSubregularityGrowth` | `IsMetricallySubregularAt` API, linear pre-composition invariance (`isMetricallySubregularAt_comp_clm_iff`), Artacho–Geoffroy quadratic growth via Ekeland's principle, FBE KL-exponent transfer, and sharpness witnesses. |
| `PaperLib.Optimization.VariationalAnalysis.ProxRegularProximal` | Uniform quadratic minorant characterization (`isProxRegularAt_iff_uniform_minorant`), local single-valuedness / Lipschitzness / monotonicity of `highOrderProxOp`, strict / `C¹` Moreau envelope differentiability, symmetric gradient Clarke Jacobians, right-diffeomorphism Clarke chain rule, and `-√\|·\|` / `\|·\|` witnesses. |

### `Papers/arxiv_2509_05765/` Leaves

| Module | Paper Coverage & Key Declarations |
|---|---|
| `Defs.lean` | Composite model (Eq. (1)), Assumption 1 (`IsCompositeRegular`), PG map `pgMap` & residual `pgResidualSet` / `pgResidual` (Eq. (2)), `IsLStationaryPoint`, `hessianShift`, `fbeGenHessian` (Eq. (14)), `IsProxRegularObjective`, `IsPGSSNConstants` / `IsPGSSNStep` / `IsPGSSNRun`, asymptotic objects (Eq. (17)), `IsClusterProxModulusBounded`, `IsLocalConvergenceRegime`, `(C1)`–`(C3)`. |
| `Preliminaries.lean` | Section 2: `hessianShift_symm`, `isLStationaryPoint_iff_zero_mem_limitingSubdiff`, Lemma 2.1, Proposition 2.1 (`exists_proxOp_singleValued_lipschitz_monotone_around` + `counterexample_prop_proxmap_empty_subdiff`), Lemma 2.2 (`compositeObj_le_forwardBackwardEnvelope_sub` + `counterexample_lemma_pgDescent_disconnected_domain`), Proposition 2.2, Proposition 2.3, KL/subregularity definitions, Lemma 2.3, Lemma 2.4. |
| `AlgorithmWellDefined.lean` | Section 3 well-definedness: symmetry and nonemptiness of `fbeGenHessian`, monotonicity/continuity of `F_γ`, well-definedness of Steps (1a)–(2c), recursive construction `exists_pgSSNRun`, and `counterexample_wellDefined_empty_subdiff`. |
| `AlgorithmDescent.lean` | Section 3 global properties: Proposition 3.1, Lemma 3.2, Proposition 3.2. |
| `ClusterProperties.lean` | Section 4 cluster analysis: nonemptiness and compactness of `ω(x⁰)`, Proposition 4.1(i)–(iv), and `counterexample_prop_supp_modulus_ge_lTilde`. |
| `GlobalConvergence.lean` | Section 4 global convergence: Theorem 4.1 (`summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt`, on `[1/2, 1/(2 - ϱ))`), Remark 4.1(ii), and closed-endpoint extension under eventually PSD `H_k` (`summable_increments_and_tendsto_endpoint_of_eventually_psd`). |
| `GlobalConvergenceCounterexample.lean` | `ℝ¹` counterexample showing Theorem 4.1 fails at the right endpoint `θ = 1 / (2 - ϱ)` without eventual positive semidefiniteness of `H_k` (`counterexample_thm_gconvergence_endpoint`). |
| `EigenvalueAndLocalFBE.lean` | Section 5 operator & FBE geometry: symmetric `minEigenval` and Weyl perturbation bounds, curvature coercivity (Eq. (12)), local FBE minimality, projection attainment onto `𝒳*`, Eq. (23), and Eq. (22). |
| `SuperlinearRate.lean` | Section 5 superlinear rate: Lemma 5.1 (`eventually_unit_ssnStep`), Proposition 5.1 (`eventually_gk_newton_eq`), `infDist_x_le_mul_infDist_y`, and Theorem 5.1 (`superlinear_convergence_of_localRegime`). |
| `SuperlinearWitness.lean` | Section 5 joint non-vacuity witness (`exists_joint_nonvacuous_superlinear_witness` on `ℝ²` for `f(u) = ½ ‖u‖²`, `g(u) = ‖u‖₀`, non-stationary `y⁰`). |
| `LqProximal.lean` | Section 5 `ℓ_q^q` (`0 ≤ λ`, `0 < q < 1`) variational theory: global regularity, prox-regularity (`isProxRegularAt_lqQuasiNormReg`), scalar threshold `lqJumpPoint`, `C²` inverse smoothness away from jumps, and `q = 1/2, 2/3` root identities. |
| `LqExamples.lean` | Section 5 Proposition 5.2(i) and verification of `IsClusterProxModulusBounded`, `(C1)`, and `(C3)` for `λ ‖·‖_q^q` (`0 < q < 1`, plus `q = 1/2, 2/3` specializations). |
| `FusedSeparableProx.lean` | Appendix A carriers (`prefixVec`, `onesVec`, `concatPrefix`, `fusedJumpCount`, `boxSet`, `fusedZeroBoxReg`) and Subsection A.2 (Assumption 5, Eq. (38)): dynamic programming, optimal changepoint partitions, and single-valuedness under partition & block uniqueness. |
| `FusedZeroProx.lean` | Appendix A Subsection A.1: Eq. (34), Eq. (35), Eq. (36), Lemma A.1, Proposition A.1 (`changepointProfile_eq_iff_mem_activeRegion` + `counterexample_prop_Ps_outside_box`), Algorithm 2, and Proposition A.2 single-valuedness equivalence. |
| `FusedZeroProxRegular.lean` | Section 5 fused zero-norm regularizer Eq. (31)(ii): `fusedZeroMatrixBoxReg`, `forwardDiffMatrix`, `fusedZeroBoxReg_eq_fusedZeroMatrixBoxReg`, global properties, `effSubspace`, unconditional `0`-prox-regularity, and `IsClusterProxModulusBounded`. |
| `FusedZeroUniformBound.lean` | Self-contained proof of the uniform nonzero-magnitude lower bound Eq. (32) (`uniform_lb_fusedZeroMatrixBoxReg_ball`, `uniform_lb_pgMap_fusedZeroMatrixBoxReg`) with explicit `0 < λ`, `0 < λ₀` positivity guards. |
| `FusedZeroExamples.lean` | Section 5 Proposition 5.2(ii) via local stabilization of `𝒮(x)` and orthogonal projection `proxSelection_fusedZeroMatrixBoxReg_eq_starProjection_nhds`, `(C1)`/`(C3)` verification, and `fusedZeroBoxReg` specializations. |

## Formalization Notes

During formalization of `arXiv:2509.05765v1` (`Final_version.tex`),
several statements required sharpened hypotheses to hold without exception; each counterexample and
repaired theorem below is proved under standard Lean axioms in `Papers/arxiv_2509_05765/`.

1. **Convexity of the smooth domain `\mathcal{O}` (`Final_version.tex:101-103`, `321-328`, `arXiv:2509.05765v1`)**:
   Assumption 1(i) assumes only that `\mathcal{O} ⊃ \mathrm{dom}\, g` is open,
   whereas the smooth descent lemma invoked in Lemma 2.2(ii) integrates
   `\nabla f` along the segment `[x, z]`. On the disconnected open set
   `\mathcal{O} = (-\infty, -1) \cup (1, \infty) \subset \mathbb{R}` with a locally constant-gradient
   smooth objective taking distinct values on the two branches, Lemma 2.2(ii) fails
   (`Papers.arxiv_2509_05765.counterexample_lemma_pgDescent_disconnected_domain` in
   `Preliminaries.lean`). Adding `Convex ℝ O` to `IsCompositeRegular` (`Defs.lean`) restores
   Lemma 2.2(ii) and all downstream results.

2. **Nonempty limiting subdifferential in local proximal regularity (`Final_version.tex:227-231`, `332-334`, `509-511`, `arXiv:2509.05765v1`)**:
   Proposition 2.1 does not state `\partial h(\overline{x}) \neq \emptyset`,
   although its proof sets `r := 1 + 4 \min_{v \in \partial h(\overline{x})} \|v\|`. The proper,
   lsc, prox-bounded function `h(t) = -\sqrt{|t|}` on `\mathbb{R}` is vacuously prox-regular at `0`
   since `\partial h(0) = \emptyset`, yet `\mathcal{P}_\gamma h(0) = \{\pm (\gamma / 2)^{2/3}\}` is
   two-valued for every `\gamma > 0`
   (`Papers.arxiv_2509_05765.counterexample_prop_proxmap_empty_subdiff` in `Preliminaries.lean`,
   and `Papers.arxiv_2509_05765.counterexample_wellDefined_empty_subdiff` in
   `AlgorithmWellDefined.lean` for Step (2a) at an arbitrary `x^0` with `\partial g(x^0) = \emptyset`).
   Assuming `(innerLimitingSubdiff h xBar).Nonempty` repairs Proposition 2.1
   (`exists_proxOp_singleValued_lipschitz_monotone_around`) and Proposition 2.2
   (`exists_pgMap_singleValued_lipschitz_and_fderiv_fbe`, using local `IsProxRegularAt g xBar`
   and `1 / L ≤ γ_g` matching `Final_version.tex:332-334`), while every `PGSSN` iterate
   generated by Step (1a) automatically satisfies `(innerLimitingSubdiff g (x k)).Nonempty`
   (`exists_pgSSNRun`).

3. **Local prox-regularity modulus bound at cluster points (`Final_version.tex:622-626`, `arXiv:2509.05765v1`)**:
   Proposition 4.1(ii) applies [Themelis–Stella–Patrinos 2018, Theorem 4.7]
   at each cluster point `\overline{x} \in \omega(x^0)` without recording its local prox-regularity
   modulus condition `r < \widetilde{L}` at `(\overline{x}, -\nabla f(\overline{x}))`. In
   `ClusterProperties.lean`, `Papers.arxiv_2509_05765.counterexample_prop_supp_modulus_ge_lTilde`
   exhibits a `PGSSN` run on `\mathbb{R}^1` satisfying Assumptions 1–3 with `0 \in \omega(x^0)` where
   `\mathcal{T}_*` fails to be locally single-valued and Lipschitz at `0` and `m_k \ge 1` for all `k`.
   The repaired statements (Proposition 4.1(ii)–(iii) and downstream convergence theorems, while
   Proposition 4.1(i) and (iv) hold unconditionally) use `HasProxModulusLtAt` /
   `IsClusterProxModulusBounded` (`Defs.lean`), which are verified unconditionally for both
   Section 5 regularizer families (`isClusterProxModulusBounded_lqQuasiNormReg`,
   `isClusterProxModulusBounded_fusedZeroMatrixBoxReg`).

4. **Right endpoint of the KL exponent interval in Theorem 4.1 (`Final_version.tex:654`, `701`, `arXiv:2509.05765v1`)**:
   Theorem 4.1 states `\theta \in [1/2, 1/(2 - \varrho)]`, while the
   desingularizing function `\widetilde{\phi}(t) = t^{1-\theta(2-\varrho)} / ([c(1-\theta)]^{\varrho-2}[1-\theta(2-\varrho)])`
   at `Final_version.tex:701` has zero denominator at `\theta = 1/(2 - \varrho)`. Moreover,
   without eventual positive semidefiniteness of `H_k`, the closed endpoint fails even under
   `IsClusterProxModulusBounded`: in `GlobalConvergenceCounterexample.lean`,
   `Papers.arxiv_2509_05765.counterexample_thm_gconvergence_endpoint` (proved under standard Lean
   axioms) exhibits a `PGSSN` run on `\mathbb{R}^1` with `f(u) = (1/2)‖u‖²`,
   `F(u) = (1/12)|u₀|³ + B(u₀)`, `\varrho = 1/2`, and `\theta = 1/(2 - \varrho) = 2/3` satisfying
   Assumptions 1–3, `IsClusterProxModulusBounded`, and global KL exponent `2/3`, yet having
   non-summable increments `∑ ‖x_{k+1} - x_k‖ = ∞` and `∑ ‖y_{k+1} - y_k‖ = ∞` (with non-PSD
   `H_k`). We formalize Theorem 4.1 on the sharp half-open interval `[1/2, 1/(2 - \varrho))`
   (`summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt`) together with Remark 4.1(ii)
   (`summable_increments_and_tendsto_of_hasSubdiffLojasiewiczAt_mono`), and recover the closed
   endpoint `\theta = 1/(2 - \varrho)` when `H_k` is eventually positive semidefinite
   (`summable_increments_and_tendsto_endpoint_of_eventually_psd`).

5. **Box feasibility guard in Proposition A.1(ii) (`Final_version.tex:1213`, `1243`, `arXiv:2509.05765v1`)**:
   Proposition A.1(ii) states `P_s^*(\alpha) = P_s(i, \alpha) \iff \alpha \in \mathcal{R}_s^i`
   for all `\alpha \in \mathbb{R}`, using cancellation of `\frac{1}{2}(\alpha - z_s)^2 + \omega_s(\alpha)`.
   Outside the box `[l_s, u_s]`, `\omega_s(\alpha) = +\infty`, so both sides equal `+\infty` even
   when `\alpha \notin \mathcal{R}_s^i`
   (`Papers.arxiv_2509_05765.counterexample_prop_Ps_outside_box` in `FusedZeroProx.lean`). The
   backward implication holds for all `\alpha \in \mathbb{R}`
   (`mem_activeRegion_imp_changepointProfile_eq`), the equivalence holds for all `\alpha \in [l_s, u_s]`
   (`changepointProfile_eq_iff_mem_activeRegion`), and all minimizers lie in `[l_s, u_s]`, leaving
   Algorithm 2 and Proposition A.2 unaffected.
