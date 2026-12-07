# Real eigenvalue/vector distributions of random real antisymmetric tensors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Nicolas Delporte, Giacomo La Scala,
Naoki Sasakura, and Reiko Toriumi, *"Real eigenvalue/vector distributions of random real
antisymmetric tensors"* (`arXiv:2510.20398v1`).

## Source & Attribution

- **Title**: *Real eigenvalue/vector distributions of random real antisymmetric tensors*
- **Author(s)**: Nicolas Delporte, Giacomo La Scala, Naoki Sasakura, Reiko Toriumi
- **Copyright**: Copyright © 2025 Nicolas Delporte, Giacomo La Scala, Naoki Sasakura, Reiko Toriumi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20398 (`arXiv:2510.20398v1`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, and corollaries are formalized
strictly inside `namespace Papers.arxiv_2510_20398` (exported via
[Papers/arxiv_2510_20398.lean](Papers/arxiv_2510_20398/)) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems,
and zero conjecture axioms (`0` `RH` / `GRH` conditional dependencies).

All four discrepancies identified in `main.tex` (`arXiv:2510.20398v1`)
are resolved with formal standard-Lean-axioms counterexamples together with their sharp repairs
and all downstream derivations; see [Formalization Notes](#formalization-notes) for exact equations, line numbers,
and disproof theorems.

Figures 1–2 (`antiSignedL{4..7}iter10000Legend*.png`) and Appendix F
present 10,000-sample Monte Carlo simulations plotted against the finite-`N` analytic signed
formulas for `p = 3, 4` and `N = 4..7`, generated via an external Mathematica repository linked in
Appendix F (`main.tex:2385`). All analytical derivations, exact `p = 3, 4` finite-`N` polynomial
evaluations (with Erratum 2 repaired at `(p = 3, N = 6)`), and large-`N` asymptotics are proved
in Lean 4; the external Mathematica scripts and empirical histogram plots are empirical validation
artifacts outside formal mathematical proof, and Section 10 summarizes the results proved across
Sections 2–9.

## Canonical Upstream Carriers

- Totally antisymmetric real order-`p` tensors:
  `AlternatingMap ℝ (EuclideanSpace ℝ (Fin N)) ℝ (Fin p)` (`AntisymTensor N p`)
- Orthonormal `p`-frames: `TauCeti.stiefel (EuclideanSpace ℝ (Fin N)) p`
- Orthogonal and special orthogonal groups: `Matrix.orthogonalGroup (Fin p) ℝ`,
  `Matrix.specialOrthogonalGroup (Fin p) ℝ`
- Sphere and `SO(p)` volumes: `TauCeti.roundSphereVolume`, `TauCeti.orthogonalGroupMeasure`,
  `TauCeti.specialOrthogonalGroupVolume`, `MeasureTheory.Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure`
- Multiplicity area formulas:
  `TauCeti.setIntegral_abs_det_fderiv_smul_comp_eq_integral_ncard_smul`,
  `TauCeti.integral_det_fderiv_smul_comp_eq_integral_ncard_sub_ncard_smul`
- Stirling bounds & Catalan numbers: `TauCeti.abs_log_norm_Gamma_sub_stirling_le`, `catalan`
- Grassmann/Berezin integration & Pfaffians: `ExteriorAlgebra`, `Module.Basis.topIntegral`,
  `ExteriorAlgebra.prodFiberIntegral`, `Matrix.IsAlternating.pfaffian`
- Tensor Gaussian ensemble: `ProbabilityTheory.gaussianReal`

## Module Map & Section Correspondence

| Module | Paper Sections & Equations | Key Formalized Results |
| :--- | :--- | :--- |
| [Eigenproblem.lean](Papers/arxiv_2510_20398/Eigenproblem.lean) | §2.1, §8.4 (`eq:eigenvalues-all-equal`–`eq:fia-def`) | `eigenOp`, `eigenResidual`, `IsUnitEigenpair`, `unitEigenpair_mem_stiefel`, `rescalingEquiv`, `injectiveNorm_eq_sSup_eigenvalue`, `injectiveNorm_eq_inv_sInf_norm_pow`, `detTensor3` |
| [TensorGaussian.lean](Papers/arxiv_2510_20398/TensorGaussian.lean) | §2.2, §5.1–5.2, App. B (`eq:tensor-gaussian-measure`, `eq:delta-ftildes-to-delta-f-g`) | `antisymTensorCoordEquiv`, `tensorGaussianMeasure`, `tensorGaussianMeasure_coord_variance`, `kacRice_genuine_areaFormula`, `kacRice_signed_areaFormula`, `appendixBUpperMap`, `detTensor3_kacRice_nondegenerate` |
| [GrassmannVolume.lean](Papers/arxiv_2510_20398/GrassmannVolume.lean) | App. A (`eq:convention-sop-volume`), §6.2, §8.2 | `specialOrthogonalGroupVolume_eq_formula`, `chartBlock`, `integral_det_one_add_mul_transpose_rpow`, `two_mul_grassmannChartVolume_eq` |
| [GaugeFixing.lean](Papers/arxiv_2510_20398/GaugeFixing.lean) | §3.1–3.3, §6.2 (`eq:chosen-gauge-conditions`, `Δ₀ = Δ`) | `soAction`, `exists_soAction_strictTriangularGauge`, `unique_soAction_strictTriangularGauge`, `gaugeResidual`, `orbitFpMatrix_eq_fpMatrix`, `fpDet_linearGauge_of_triangularGauge` |
| [ParallelTransverse.lean](Papers/arxiv_2510_20398/ParallelTransverse.lean) | §4.1–4.2, §5.3, App. A.2–A.3, App. D (`sec:split`) | `gramMatrix`, `parProjector`, `perpProjector`, `parExpand`, `eigenResidual_eq_zero_epsilon_contract`, `jacOp_par_perp_zero`, `jacOp_perp_par_zero`, `gaugeResidualFDeriv_par_split` |
| [ParallelDeterminant.lean](Papers/arxiv_2510_20398/ParallelDeterminant.lean) | §5.3 (`sec:psiintegrals`, `eq:mtilde-det-ms`–`eq:mtilde-det-ma`) | `parSymIndexEquiv`, `parSymChangeMatrix`, `det_parMtildeSym`, `det_parMtildeDiag`, `det_parMtildeAntisym`, `det_parMtilde_tildeG` |
| [ParallelBerezin.lean](Papers/arxiv_2510_20398/ParallelBerezin.lean) | §5.3 (`eq:psi-par-integrated`), §8.3.1 (`eq:intpsiparafinal`) | `parGrassmannBasis`, `berezinParWithShift_eq_det`, `inv_gramDet_mul_berezinParWithShift_tildeG`, `abs_det_parMtilde_div_gram_tildeG`, **Erratum 3** (`erratum3_intpsiparafinal_counterexample`) |
| [TensorGaussianIntegration.lean](Papers/arxiv_2510_20398/TensorGaussianIntegration.lean) | §5.1, §5.3, §8.2, App. D (`eq:pjp`, `eq:quartic-transverse`) | `integral_cexp_I_tensorLamPairing_eq_tensorLamQuad`, `sum_bfDot_add_transFermiQuarticAvg_eq`, `superFieldJacOp_split`, `genuineQuarticAvg_eq_quarticAction`, `stdFrame3_tensorGaussianIntegration_witness` |
| [LambdaIntegration.lean](Papers/arxiv_2510_20398/LambdaIntegration.lean) | §5.2, §6.1, §8.3 (`eq:lambda-par-action`–`eq:rhotildebare`) | `lamActionQuad_split`, `lamParQuad_eq`, `lamPerpQuad_eq`, `integral_muZero_gaussian_diag`, `integral_lamPerp_gaussian`, `lambdaIntegration_prefactor_eq`, `distribution_prefactor_eq` |
| [FourFermiPfaffian.lean](Papers/arxiv_2510_20398/FourFermiPfaffian.lean) | App. A.1, §5.4 (`eq:fermi-measure-convention`, `sec:four-fermi`) | `fermiDetBerezin_eq_det`, `pfaffianSourceMat`, `transQuadPartition_eq_sign_mul_pfaffian_pow`, `transQuadPartition_free_eq_one`, **Erratum 1** (`erratum1_pfaffian_sign_counterexample`) |
| [FourFermiWick.lean](Papers/arxiv_2510_20398/FourFermiWick.lean) | §5.4, App. C (`eq:exponential-derivative-full-formulation`–`eq:pf-wick-contractions`) | `transFourFermiAction`, `transPartitionFn`, `transPartitionFn_swap`, `transPartitionFn_one_left`, `transPartitionFn_one_right`, `expDiffOp_exp_bilinear`, `transPartitionFn_eq_diffOp_pfaffian` |
| [FourFermiSparseList.lean](Papers/arxiv_2510_20398/FourFermiSparseList.lean) – [FourFermiSparseBridge.lean](Papers/arxiv_2510_20398/FourFermiSparseBridge.lean) | §5.4 sparse Wick contraction engine (7 modules) | Computable sparse polynomial algebra (`FourFermiSparseList`), nilpotent differential ops (`FourFermiSparseDiff`), parity signatures (`FourFermiSparseSig`), run-length specs (`FourFermiSparseRuns`), bucket join soundness (`FourFermiSparseCollapse`), fast evaluator `evalZPolyFast` (`FourFermiSparse`), and bridge `transPartitionFn_eq_evalZPolyFast` (`FourFermiSparseBridge`) |
| [FourFermiPolynomials.lean](Papers/arxiv_2510_20398/FourFermiPolynomials.lean) | §5.4 explicit polynomials (`p = 3, N = 4..7`; `p = 4, N = 5..7`) | `transPartitionFn_p3_N4`..`transPartitionFn_p3_N7`, `transPartitionFn_p4_N5`..`transPartitionFn_p4_N7`, **Erratum 2** (`erratum2_p3_N6_polynomial_counterexample`, `erratum2_p3_N6_ne_printed`) |
| [SaddlePoint.lean](Papers/arxiv_2510_20398/SaddlePoint.lean) | §7 (`eq:gamma-large-n`–`eq:nhb`) | `normDensityPrefactor`, `tendsto_log_normDensityPrefactor_div`, `signedEffAction`, `signedSaddle`, `hasSum_catalan_mul_pow`, `prefactorLimit_add_signedEffAction`, `universalRate`, `universalRateC` |
| [GenuineSuperalgebra.lean](Papers/arxiv_2510_20398/GenuineSuperalgebra.lean) | §8.1 (`eq:ns`, `eq:noncomp`, `eq:susy`) | `GenuineSuperAlg`, `actionBF`, `gl1_rescaling_actionBF`, `susyDeriv`, `susyDeriv_leibniz`, `susyDeriv_anticomm`, `susyDeriv_sq_eq_zero`, `susyDeriv_actionBF_zero` |
| [GenuineRegularization.lean](Papers/arxiv_2510_20398/GenuineRegularization.lean) | §8.1 (`eq:detabs`) | `regDetNum`, `regDetDen`, `regDetNum_eq_ofReal_det_sq_add`, `tendsto_regDetNum_div_regDetDen`, `tendsto_regDetNum_div_regDetDen_diag` |
| [GenuineQuarticAction.lean](Papers/arxiv_2510_20398/GenuineQuarticAction.lean) | §8.1, App. E (`eq:nstot`–`eq:ngammabf`, `app:nsperpexp`) | `gammaBlock`, `gammaSym`, `actionBF_eq_gammaBlock`, `quarticAction_eq_BB_add_BF_add_FF` |
| [GenuineBosonSaddle.lean](Papers/arxiv_2510_20398/GenuineBosonSaddle.lean) | §8.3.4–8.3.5 (`eq:QBbelow`–`eq:QBabove`) | `bosonQB1Reg`, `bosonQB2Reg`, `bosonQB3Reg`, `bosonSaddleReg_stationary`, `tendsto_bosonSaddleReg_subcritical`, `tendsto_bosonSaddleReg_supercritical`, `tendsto_bosonPart` |
| [GenuineFermiSaddle.lean](Papers/arxiv_2510_20398/GenuineFermiSaddle.lean) | §8.3.3 (`eq:QFbelow`–`eq:QFabove`) | `fermiSaddleReg`, `fermiSaddleReg_stationary`, `tendsto_fermiSaddleReg_zero`, `tendsto_fermiSaddleReg_subcritical`, `tendsto_fermiSaddleReg_supercritical` (**Erratum 4**) |
| [GenuineSaddle.lean](Papers/arxiv_2510_20398/GenuineSaddle.lean) | §8.3.2, §8.3.5 (`eq:nseffq`, `eq:nh`) | `genuineEffAction`, `genuineEffActionZero_eq`, `tendsto_genuineEffAction_half_susy`, `tendsto_genuineEffAction_half_susy_critical` |
| [EdgeAndUniversality.lean](Papers/arxiv_2510_20398/EdgeAndUniversality.lean) | §8.4, §9 (`x^edge_p`, injective-norm scaling, universality) | `spectralEdge`, `existsUnique_spectralEdge`, `spectralEdge_three_bounds`, `edgeInjectiveBound_of_unitVar`, `tendsto_edgeInjectiveBound_asymptotic`, `realSymRate_eq_universalRate`, `complexIndepRate_eq_two_mul_universalRate`, `complexSymRate_eq_two_mul_universalRate_three` |
| [SignedAndGenuineDistributions.lean](Papers/arxiv_2510_20398/SignedAndGenuineDistributions.lean) | §6.1–6.2, §8.2, §8.4, §9 (`eq:unsimple-signed-distribution`–`eq:analSignedRho`, `eq:nrhovbare`–`eq:nrhovzperp`) | `signedBareDensity_eq_rescaled`, `soHaarAvg_orbit_representative`, `signedNormDensity_eq_analSignedRho`, `signedNormDensity_eq_bruhatChart`, `erratum2_signedNormDensity_p3_N6_ne_printed`, `signedNormDensity_eq_neg_genuineNormDensity`, `erratum4_qfAbove_ne_printed`, `tendsto_genuineNormDensity_rate`, `injectiveNorm_le_edgeInjectiveBound_of_forall_norm_ge`, `measure_edgeInjectiveBound_lt_le_integral`, `universality_summary`, `detTensor3_signedAndGenuine_witness` |

## Formalization Notes

This note documents mathematical discrepancies found during the formalization of
Nicolas Delporte, Giacomo La Scala, Naoki Sasakura, and Reiko Toriumi,
*"Real eigenvalue/vector distributions of random real antisymmetric tensors"*
(`arXiv:2510.20398v1`, `main.tex`). Each item is resolved
via an explicit counterexample and a sharp repair with all downstream consequences proved
in `namespace Papers.arxiv_2510_20398` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### Erratum 1 — Missing sign factor in the transverse Pfaffian identity (`main.tex:972`)

- **Source location**: `main.tex:972`.
- **Discrepancy**: For the quadratic transverse Grassmann integral $Z_{\perp, 2}$ over
  $m = N - p$ copies of $p$ conjugate fermion pairs $(\bar{\psi}^\perp_a, \psi^\perp_a)$,
  the source writes $Z_{\perp, 2} = (\operatorname{pf} K)^{N - p}$ without the
  reordering/block sign factor $(-1)^{(N - p) p (p + 1) / 2}$. While $(-1)^{(N - p) p (p + 1) / 2} = +1$
  for $p = 3, 4$, it equals $-1$ whenever $m = N - p$ is odd and $p \equiv 1, 2 \pmod{4}$
  (for instance, $p = 5, N = 6$).
- **Formal disproof**: `Papers.arxiv_2510_20398.erratum1_pfaffian_sign_counterexample`
  ([FourFermiPfaffian.lean](Papers/arxiv_2510_20398/FourFermiPfaffian.lean)) proves at $p = 5, m = 1$ ($N = 6$) and
  free couplings $(\bar{k}, k, \tilde{k}) = (0, 0, I_5)$ that
  $(\operatorname{pf} K)^1 = -1 \ne 1 = Z_{\perp, 2}(0, 0, I_5)$.
- **Sharp repair & downstream proofs**: `transQuadPartition_eq_sign_mul_pfaffian_pow` and
  `transQuadPartitionRing_eq_sign_mul_pfaffian_pow`
  ([FourFermiPfaffian.lean](Papers/arxiv_2510_20398/FourFermiPfaffian.lean)) prove
  $Z_{\perp, 2}(\bar{k}, k, \tilde{k}) = (-1)^{m p (p + 1) / 2} (\operatorname{pf} K)^m$
  for all $p, m \in \mathbb{N}$ and all couplings, and this repaired identity is propagated through
  `transPartitionFn_eq_diffOp_pfaffian` ([FourFermiWick.lean](Papers/arxiv_2510_20398/FourFermiWick.lean)) and
  `transPartitionFn_eq_evalZPolyFast` ([FourFermiSparseBridge.lean](Papers/arxiv_2510_20398/FourFermiSparseBridge.lean)).

---

### Erratum 2 — Coefficient of $\nu^6$ in $Z_\perp(\nu^2, 6)$ for $p = 3, \alpha = 1$ (`main.tex:994`)

- **Source location**: `main.tex:994` (`\label{sec:four-fermi}`,
  $p = 3, N = 6, \alpha = 1$ case of the tabulated four-fermion polynomials).
- **Discrepancy**: The source prints
  $$1 - \frac{3}{2}\nu^2 + \frac{13}{16}\nu^4 - \frac{6}{36}\nu^6 + \frac{5}{1152}\nu^8,$$
  whereas the exact Wick contraction / exponential-Pfaffian evaluation yields $-\frac{5}{36}\nu^6$
  (matching $1 - 36 c + 468 c^2 - 1920 c^3 + 1440 c^4$ at $c = \nu^2 / 24$ since
  $-1920 / 24^3 = -5 / 36 \ne -6 / 36$).
- **Formal disproofs**:
  - `Papers.arxiv_2510_20398.erratum2_p3_N6_polynomial_counterexample`
    ([FourFermiPolynomials.lean](Papers/arxiv_2510_20398/FourFermiPolynomials.lean)) proves that at $\nu = 1$,
    the true partition value is $205 / 1152$, whereas the printed polynomial evaluates to $173 / 1152$.
  - `Papers.arxiv_2510_20398.erratum2_p3_N6_ne_printed`
    ([FourFermiPolynomials.lean](Papers/arxiv_2510_20398/FourFermiPolynomials.lean)) proves the discrepancy for every
    $\nu \ne 0$.
  - `Papers.arxiv_2510_20398.erratum2_signedNormDensity_p3_N6_ne_printed`
    ([SignedAndGenuineDistributions.lean](Papers/arxiv_2510_20398/SignedAndGenuineDistributions.lean)) propagates the
    discrepancy into the $(p = 3, N = 6, \alpha = 1)$ signed norm density $\tilde{\rho}(\nu)$ for
    all $\nu > 0$.
- **Sharp repair & downstream proofs**: `transPartitionFn_p3_N6`
  ([FourFermiPolynomials.lean](Papers/arxiv_2510_20398/FourFermiPolynomials.lean)) and `signedNormDensity_p3_N6`
  ([SignedAndGenuineDistributions.lean](Papers/arxiv_2510_20398/SignedAndGenuineDistributions.lean)) establish the exact
  repaired polynomial $1 - \frac{3}{2}\nu^2 + \frac{13}{16}\nu^4 - \frac{5}{36}\nu^6 + \frac{5}{1152}\nu^8$
  and finite-$N$ signed distribution at $(p = 3, N = 6, \alpha = 1)$.

---

### Erratum 3 — Missing absolute value $|\Delta|$ in genuine parallel integral (`main.tex:1554, 1572`)

- **Source location**: `main.tex:1554`
  and `main.tex:1572`.
- **Discrepancy**: In the genuine distribution, integrating the parallel superfields yields the
  modulus of the parallel Jacobian determinant, $2^{p - 1}(p - 2)|\Delta|$, because the bosonic
  regularized ratio converges to $|\det \tilde{J}| = \lim_{\epsilon,\tilde{\epsilon}\to 0^+}
  \frac{\det(\tilde{J}^2 + \tilde{\epsilon} I)}{\sqrt{\det(\tilde{J}^{\mathsf{T}}\tilde{J} + \epsilon I)}}$.
  The source omits the absolute value bars and prints $2^{p - 1}(p - 2)\Delta$ in
  `\label{eq:intpsiparafinal}` and $(p - 2)\Delta$ in `\label{eq:nrhovbare}` even though $\Delta$
  is negative on the paper's own gauge slice $G^{i,j}(v) = \beta v^j_i$ ($\beta > 0$, $v^i_i > 0$)
  for $p = 3$ (specifically $\Delta = -\beta^3 (v^1_1)^2 v^2_2 < 0$).
- **Formal disproof**: `Papers.arxiv_2510_20398.erratum3_intpsiparafinal_counterexample`
  ([ParallelBerezin.lean](Papers/arxiv_2510_20398/ParallelBerezin.lean)) proves on the determinant tensor `detTensor3` and
  standard frame `stdFrame3` ($N = p = 3$) in `linearGauge (le_refl 3) 1` that `fpDet = -1 < 0`,
  the normalized positive parallel super-determinant equals $4$, matching
  $2^{p - 1}(p - 2)|\Delta| = 4$ and refuting $2^{p - 1}(p - 2)\Delta = -4$.
- **Sharp repair & downstream proofs**: `abs_det_parMtilde_div_gram` and
  `abs_det_parMtilde_div_gram_tildeG` ([ParallelBerezin.lean](Papers/arxiv_2510_20398/ParallelBerezin.lean)) establish the
  exact modulus identity $2^{p-1}(p-2)|\Delta|$, and `genuineBareDensity` and
  `genuineBareDensity_eq_neg_signed_of_nonpos`
  ([SignedAndGenuineDistributions.lean](Papers/arxiv_2510_20398/SignedAndGenuineDistributions.lean)) propagate $|\Delta|$
  into the bare and gauge-invariant genuine distributions (accounting for the sign reversal between
  `signedNormDensity` and `genuineNormDensity` when $\Delta \le 0$).

---

### Erratum 4 — Swapped supercritical fermionic saddle labels $Q^F_1, Q^F_2$ (`main.tex:1739`)

- **Source location**: `main.tex:1739`.
- **Discrepancy**: With regularization signs $s_1 = 1$, $s_2 = -1$ (`main.tex:1693`) and the
  principal square-root branch cut along $(-\infty, 0]$ (`main.tex:1731` footnote), as
  $\tilde{\epsilon} \to 0^+$ for $\xi > 1 / 4$, the discriminant $(1 + i s_1 \sqrt{\tilde{\epsilon}})^2 - 4\xi$
  approaches the negative real axis $1 - 4\xi < 0$ from the upper half-plane, so
  $\sqrt{(1 + i \sqrt{\tilde{\epsilon}})^2 - 4\xi} \to +i\sqrt{4\xi - 1}$ and hence
  $Q^F_1 \to \frac{1 - i\sqrt{4\xi - 1}}{2\xi}$, while $Q^F_2 \to \frac{1 + i\sqrt{4\xi - 1}}{2\xi}$.
  Equation `\label{eq:QFabove}` prints the opposite signs $+i$ for $Q^F_1$ and $-i$ for $Q^F_2$.
- **Formal disproofs**: `Papers.arxiv_2510_20398.erratum4_qfAbove_ne_printed` (all $\xi > 1 / 4$)
  and `Papers.arxiv_2510_20398.erratum4_qfAbove_half_counterexample` ($\xi = 1 / 2$) in
  [SignedAndGenuineDistributions.lean](Papers/arxiv_2510_20398/SignedAndGenuineDistributions.lean) prove that
  `fermiSaddleReg 0 ξ ε̃` does not converge to $(1 + i\sqrt{4\xi - 1}) / (2\xi)$ and
  `fermiSaddleReg 1 ξ ε̃` does not converge to $(1 - i\sqrt{4\xi - 1}) / (2\xi)$.
- **Sharp repair & downstream proofs**: `tendsto_fermiSaddleReg_supercritical`
  ([GenuineFermiSaddle.lean](Papers/arxiv_2510_20398/GenuineFermiSaddle.lean)) establishes the exact limits
  $\frac{1 - i\sqrt{4\xi - 1}}{2\xi}$ for $\kappa = 0$ ($s_1 = 1$) and
  $\frac{1 + i\sqrt{4\xi - 1}}{2\xi}$ for $\kappa = 1$ ($s_2 = -1$). Since `genuineEffAction`
  is symmetric under exchanging $Q^F_1$ and $Q^F_2$, the half-supersymmetry cancellation theorem
  `tendsto_genuineEffAction_half_susy` ([GenuineSaddle.lean](Papers/arxiv_2510_20398/GenuineSaddle.lean)) and large-$N$
  rate theorem `tendsto_genuineNormDensity_rate`
  ([SignedAndGenuineDistributions.lean](Papers/arxiv_2510_20398/SignedAndGenuineDistributions.lean)) hold unchanged.
