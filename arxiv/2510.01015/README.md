# Quantifying the Noise Sensitivity of the Wasserstein Metric for Images (`arXiv:2510.01015v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and remarks of Erik
Lager, Gilles Mordant, and Amit Moscovich, *"Quantifying the noise sensitivity of the Wasserstein
metric for images"*, `arXiv:2510.01015v3` (`2026-08-12` source; compiled TeX file
`ICML_camera_ready_for_arxiv.tex`). All paper declarations live
strictly inside `namespace Papers.arxiv_2510_01015`.

---

## Source & Attribution

- **Title**: *Quantifying the noise sensitivity of the Wasserstein metric for images*
- **Author(s)**: Erik Lager (Tel Aviv University), Gilles Mordant (Yale University), and Amit
  Moscovich (Tel Aviv University)
- **Copyright**: Copyright © 2026 Erik Lager, Gilles Mordant, and Amit Moscovich (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01015 (`arXiv:2510.01015v3`, `2026-08-12` LaTeX source
  snapshot in `ICML_camera_ready_for_arxiv.tex`); arXiv math.ST
  (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  (`Papers/arxiv_2510_01015/*.lean`), companion `README.md`, and `formalization.yaml` are an
  AI-generated mathematical formalization adapted from the source preprint, including explicit
  statement refinements documented under `## Formalization Notes` below. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

- **Formalized sections**:
  - **Section 2** (*Wasserstein metrics for signed and noise corrupted measures*): Mainini's
    positive–negative split signed Wasserstein cost `MeasureTheory.signedWassersteinEDist` /
    `MeasureTheory.signedWassersteinDist` and finitely supported signed measures
    `MeasureTheory.discreteSignedMeasure` (reused from
    `PaperLib.MeasureTheory.OptimalTransport.SignedWasserstein` on Mathlib's
    `MeasureTheory.SignedMeasure` and TauCeti's `TauCeti.wassersteinEDist`), cyclic
    $n \times n$ 2-torus grid measures `gridMeasure`, `splitPosPartMeasure`, `splitNegPartMeasure`,
    normalized split measures `rescaledSplitPosMeasure` and `rescaledSplitNegMeasure`, and
    Proposition 2.1 (`Papers.arxiv_2510_01015.prop_multiscale`).
  - **Section 3.1** (*The impact of rescaling*): Kantorovich dual decomposition of rescaled noisy
    split measures `rescaled_wp_duality_decomposition`, exact deterministic representation
    `thm_noiseImpact_deterministic`, denominator expectation lower bound `integral_splitNegMass_ge`,
    Theorem 3.1 (`thm_noiseImpact`, proving the uniform-in-$\sigma$
    $\mathrm{O}_p(1 / n)$ mass-imbalance bound across all $\sigma > 0$ and all equal-sum grid
    images without pixel-amplitude assumptions), the companion $\mathrm{O}_p(\sigma n)$
    mass-imbalance bound `thm_noiseImpact_mass_imbalance`, and uniqueness of the mass-balancing
    factor `rescaling_unbalanced_sup_unbounded`.
  - **Section 3.2** (*Noise model*): Assumption 3.2, equicorrelated
    zero-sum multivariate Gaussian measure `ProbabilityTheory.zeroSumGaussian` with covariance
    matrix `ProbabilityTheory.zeroSumCovMatrix`, and Proposition 3.3
    (`prop_noise_model_properties`).
  - **Section 3.3** (*Multiscale $W_p$ bound on a single image*):
    - Theorem 3.4: two-independent-noise
      two-sided bound `thm_w1_between_measure_and_noisy_counterpart` (combining the lower bound
      $n\sigma / \sqrt{\pi}$ in `thm_w1_between_measure_and_noisy_counterpart_ge` and the upper
      bound $(2\sqrt{2}\log_2 n + 1/\sqrt{2})/\sqrt{\pi}\cdot n\sigma$ in
      `thm_w1_between_measure_and_noisy_counterpart_le`, proved for all $n \ge 2$ and arbitrary
      signed grid signals).
    - Theorem 3.5: two-independent-noise $p$-th moment bound
      `thm_wavBound1Pic_rpow` ($\le (4\sqrt{2}/\sqrt{\pi}) n \sigma$) and two-sided expectation
      bound `thm_wavBound1Pic` (combining the Gamma-constant lower bound
      $C_p n^{2/p - 1} \sigma^{1/p}$ with $C_p = \frac{2^{1/p - 1}}{\sqrt{\pi}}\Gamma(\frac{1}{2p}
      + \frac{1}{2})$ in `thm_wavBound1Pic_ge` and the Jensen upper bound in
      `thm_wavBound1Pic_le`, for integer $p > 1$ and $n = 2^\eta \ge 2$).
    - Remark 3.6: single-noise upper bounds removing the factor $\sqrt{2}$
      (`rmk_single_noise_w1_upper`, `rmk_single_noise_wavBound1Pic_rpow`,
      `rmk_single_noise_wavBound1Pic`).
  - **Section 3.4** (*Multiscale $W_p$ bound on two noisy images*):
    - Theorem 3.7: `thm_wavBound_sharp` and `thm_wavBound` (proved for
      all $n \ge 2$ and equal-sum signed images without requiring noise independence).
    - Theorem 3.8:
      `thm_wp_bound_between_noisy_images_equal_mass` and `thm_wp_bound_between_noisy_images` with
      the exact `v3` coefficient $\frac{1}{\sqrt{\pi}} n$ (proved for all $n \ge 2$ and real
      $p \ge 1$).
  - **Appendix A** (*Proofs*): Propositions A.1–A.4
    (`prop_wasserstein_distance_decomposition`, `prop_additive_noise_wasserstein`,
    `prop_decomposition_via_kr_duality`, `prop_wp_to_w1_on_noisy_images`).
  - **Appendix B** (*Unbalanced optimal transport*): canonical
    subcouplings `MeasureTheory.IsSubCoupling` and unbalanced transport cost
    `MeasureTheory.unbalancedTransportCost` (reused from
    `PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport`), unbalanced
    Kantorovich–Rubinstein discrepancy `krUnbalancedCost` / `krUnbalancedDist` /
    `signedKrUnbalancedDist`, cutoff level `krCutoffLevel`, Proposition B.1 (
    `prop_kr_rpow`, `prop_kr_one`, `prop_kr_eta_zero`), and Theorem B.2
    (`thm_kr_between_measure_and_noisy_counterpart_p1`,
    `thm_kr_between_measure_and_noisy_counterpart_p2_sq`,
    `thm_kr_between_measure_and_noisy_counterpart_p2`).
- **Empirical sections not containing formal theorems**: Section 4 (*Numerical experiments and
  results*, `ICML_camera_ready_for_arxiv.tex:436-555`) reports empirical plots on DOTMark microscopy
  and hsp90 cryo-EM datasets and contains no mathematical theorems or definitions.

---

## Formalization Notes

Two statement refinements identified while formalizing
`ICML_camera_ready_for_arxiv.tex` (`arXiv:2510.01015v3`) are
documented below with compiling counterexamples in
`Papers/arxiv_2510_01015/Errata.lean` and repaired statements together with all downstream
proofs. Standard tacit domain hypotheses used in the source proofs—namely `2 ≤ n` (required to
divide by `n² - 1` in Assumption 3.2, `ICML_camera_ready_for_arxiv.tex:306`; sharpness verified
in `Papers.arxiv_2510_01015.not_ae_sum_eq_zero_torusGrid_one`), `0 < σ` in Theorem 3.1 (so noisy
split masses are strictly positive; sharpness verified in
`Papers.arxiv_2510_01015.rescaling_small_signal_sharpness`), `0 ≤ σ` for standard deviations,
and equal clean total mass `∑ μ = ∑ ν` in Theorem 3.1 (explicitly used at
`ICML_camera_ready_for_arxiv.tex:815-819`)—are stated explicitly in the Lean signatures.

### 1. Domain-Diameter Scaling in the Dyadic Partition Condition (Proposition 2.1)

- **Compiled source location**: `ICML_camera_ready_for_arxiv.tex:215-240` (`arXiv:2510.01015v3`),
  Section 2, Proposition 2.1 (lines 215–231) and the accompanying dyadic
  partition definition (lines 232–240).
- **Statement note**: Proposition 2.1 adapts Proposition 1 of Weed and Bach (2019) from domains of
  unit diameter to domains $S$ of arbitrary finite diameter by multiplying the right-hand side of
  the Wasserstein bound by $\mathrm{diam}(S)^p$:
  $$
  W_p^p(\mu, \nu) \le \mathrm{diam}(S)^p \left(\delta^{p k^*}
    + \sum_{k=1}^{k^*} \delta^{p(k-1)} \sum_{Q \in \mathcal{Q}^k} |\mu(Q) - \nu(Q)|\right).
  $$
  In line 235, however, the dyadic partition definition retains the unscaled cell-diameter
  condition $\mathrm{diam}(Q) \le \delta^k$ from the $\mathrm{diam}(S) = 1$ setting rather than the
  homogeneously scaled condition $\mathrm{diam}(Q) \le \delta^k \,\mathrm{diam}(S)$. When
  $\mathrm{diam}(S) < 1$, coarse partitions whose cells have diameter $\mathrm{diam}(S)$ satisfy
  $\mathrm{diam}(Q) \le \delta^k$ for all $k \le \lfloor \log_\delta \mathrm{diam}(S)\rfloor$
  without refining $S$, making the $\mathrm{diam}(S)^p$-scaled upper bound strictly smaller than
  $W_p^p(\mu, \nu)$. On the cyclic 2-torus pixel grid $G_n$ ($n \ge 2$), cyclic wrap-around halves
  the global diameter to $\mathrm{diam}(G_n) \le \sqrt{2}/2$, whereas non-wrapping level-$k$
  quadrants ($k \ge 1$) have torus diameter bounded by $2^{-k}\sqrt{2} = 2 \cdot 2^{-k}(\sqrt{2}/2)$
  (attaining $3\sqrt{2}/8 > \sqrt{2}/4$ at $n = 8, k = 1$; see
  `Papers.arxiv_2510_01015.torusDyadicRadius_eight_one_gt_quarter_sqrt_two` in
  `Papers/arxiv_2510_01015/DyadicPartition.lean`) and singleton diameter $0$ at
  $k^* = \lceil \log_2 n\rceil$ (`Papers.arxiv_2510_01015.isMultiscalePartition_torusDyadicCell`).
  All main theorems in Sections 3.3–3.4 hold with their exact stated constants because the sharp
  multiscale coupling bound (`MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition`)
  carries a $\frac{1}{2}$ factor on the multiscale discrepancy sum, cancelling that factor of $2$.
- **Lean counterexample**: `Papers.arxiv_2510_01015.erratum_prop_multiscale_unscaled_diam` in
  `Papers/arxiv_2510_01015/Errata.lean` (specializing
  `MeasureTheory.exists_counterexample_unscaled_dyadic_diam` in
  `PaperLib/MeasureTheory/OptimalTransport/DyadicMultiscale.lean`) constructs the 2-point metric
  subspace $S = \{0, 1/4\} \subset \mathbb{R}$ ($\mathrm{diam}(S) = 1/4$), $\delta = 1/2$,
  $k^* = 3$, nested measurable partitions $\mathcal{Q}^1 = \mathcal{Q}^2 = \{S\}$ and
  $\mathcal{Q}^3 = \{\{0\}, \{1/4\}\}$, and probability measures $\mu = \delta_0$,
  $\nu = \delta_{1/4}$. Every cell satisfies the unscaled condition $\mathrm{diam}(Q) \le (1/2)^k$,
  yet at $p = 1$ the displayed right-hand side equals
  $\frac{1}{4}\bigl((1/2)^3 + 0 + 0 + (1/2)^2 \cdot 2\bigr) = \frac{5}{32} < \frac{1}{4} = W_1(\mu, \nu)$.
- **Repaired Lean statement**: `Papers.arxiv_2510_01015.prop_multiscale` in
  `Papers/arxiv_2510_01015/WassersteinDecomp.lean` formulates Proposition 2.1 using
  `MeasureTheory.IsDyadicPartition`, which requires
  `Metric.ediam (Q k i) ≤ ENNReal.ofReal (δ ^ k * Metric.diam Set.univ)`.

### 2. Missing $p$-th Power in Unbalanced Kantorovich–Rubinstein Bounds for $p > 1$ (Proposition B.1 & Theorem B.2)

- **Compiled source location**: `ICML_camera_ready_for_arxiv.tex:1416-1437` (Appendix B,
  Proposition B.1) and `ICML_camera_ready_for_arxiv.tex:1449-1460` (Theorem B.2,
  `arXiv:2510.01015v3`).
- **Statement note**: Line 1407 defines $\operatorname{KR}_{p, C}(\mu, \nu)$ with an outer
  $1/p$-th root, so $\operatorname{KR}_{p, C}(\alpha\mu, \alpha\nu) = \alpha^{1/p}
  \operatorname{KR}_{p, C}(\mu, \nu)$ scales like the $1/p$-th power of total mass (and like
  $\sigma^{1/p}$ under zero-sum Gaussian noise of scale $\sigma$). In Proposition B.1 (line 1421),
  however, the left-hand side is printed as $\operatorname{KR}_{p, C}(\mu, \nu)$ rather than
  $\operatorname{KR}_{p, C}(\mu, \nu)^p$, while every term on the right-hand side is homogeneous of
  degree $1$ in the measures (and degree $p$ in distance/cutoff $C$). Similarly, Theorem B.2's
  $p = 2$ branch (line 1457) bounds $\mathbb{E}[\operatorname{KR}_{2, C}^\pm(\mu + \varepsilon, \mu)]$
  by a quantity linear in $\sigma$, whereas $\mathbb{E}[\operatorname{KR}_{2, C}^\pm(\mu +
  \varepsilon, \mu)] = \Omega(\sqrt{\sigma})$ as $\sigma \to 0^+$. In addition, line 1435 uses an
  unstated parameter $L$ in $\ell^* = 1 + \min\bigl(L, \lfloor\max(0, \log_2(2\,\mathrm{diam}(S)/C))
  \rfloor\bigr)$; taking $L = \eta - 1$ for $\eta \ge 1$ ensures $1 \le \ell^* \le \eta$ so that the
  finest-scale term $k = \eta$ is retained for arbitrarily small $C > 0$. For $p = 1$, both
  Proposition B.1 and Theorem B.2 hold literally as printed.
- **Lean counterexamples**:
  1. `Papers.arxiv_2510_01015.erratum_prop_kr_missing_rpow` in
     `Papers/arxiv_2510_01015/Errata.lean` constructs $\mu = \frac{1}{100}\delta_{x_0}$ and
     $\nu = 0$ on `TorusGrid 2` ($\eta = 1$, $C = 1$, $p = 2$, $\ell^* = 1$), proving
     $\operatorname{KR}_{2, 1}(\mu, \nu) \ge (1/200)^{1/2} > 9/200 = \mathrm{RHS}$.
  2. `Papers.arxiv_2510_01015.erratum_thm_kr_p2_missing_rpow` in
     `Papers/arxiv_2510_01015/Errata.lean` takes the probability measure $\mu = \delta_{x_0}$ on
     `TorusGrid 2` ($\eta = 1$, $C = 1$, $\ell^* = 1$) and an explicit small $\sigma > 0$, proving
     under `zeroSumGaussian (TorusGrid 2) σ` that
     $\mathbb{E}[\operatorname{KR}_{2, 1}^\pm(\mu + \varepsilon, \mu)] > \mathrm{RHS}$.
- **Repaired Lean statements**:
  1. `Papers.arxiv_2510_01015.prop_kr_rpow` (with $\operatorname{KR}_{p, C}(\mu, \nu)^p$ on the
     LHS for all $\eta \ge 1$, $p \ge 1$, $C > 0$), `prop_kr_one` (exact printed Proposition B.1 at
     $p = 1$), and `prop_kr_eta_zero` ($\eta = 0$) in
     `Papers/arxiv_2510_01015/UnbalancedKRProp.lean`.
  2. `Papers.arxiv_2510_01015.thm_kr_between_measure_and_noisy_counterpart_p1` (exact printed
     Theorem B.2 at $p = 1$), `thm_kr_between_measure_and_noisy_counterpart_p2_sq` (bounding
     $\mathbb{E}[\operatorname{KR}_{2, C}^\pm(\mu + \varepsilon, \mu)^2]$ by the exact printed
     RHS of line 1457), and `thm_kr_between_measure_and_noisy_counterpart_p2` (square-root
     corollary via Cauchy–Schwarz) in `Papers/arxiv_2510_01015/UnbalancedKR.lean`.

---

## Module Architecture & Section Mapping

### Reusable Mathematical Infrastructure (`PaperLib/`)

- `PaperLib/MeasureTheory/OptimalTransport/SignedWasserstein.lean`: Mainini's signed
  $p$-Wasserstein cost `MeasureTheory.signedWassersteinEDist` / `signedWassersteinDist` on
  `MeasureTheory.SignedMeasure` and `TauCeti.wassersteinEDist`, finitely supported discrete signed
  measures `MeasureTheory.discreteSignedMeasure`, overlap-dropping inequalities, and $W_1^\pm$
  Kantorovich–Rubinstein duality.
- `PaperLib/MeasureTheory/OptimalTransport/UnbalancedTransport.lean`: subcouplings
  `MeasureTheory.IsSubCoupling` and unbalanced optimal transport cost
  `MeasureTheory.unbalancedTransportCost`.
- `PaperLib/Probability/Distributions/ZeroSumGaussian.lean`: equicorrelated zero-sum covariance
  matrix `ProbabilityTheory.zeroSumCovMatrix`, centered multivariate Gaussian measure
  `ProbabilityTheory.zeroSumGaussian`, coordinate marginals, almost-sure hyperplane concentration
  `∑ i, x i = 0`, exact Gaussian laws and $L^1$ bounds for `Finset` sums, and closure of independent
  differences with scale $\sqrt{2}\,\sigma$.
- `PaperLib/MeasureTheory/OptimalTransport/DyadicMultiscale.lean`: nested multiscale partitions
  `MeasureTheory.IsMultiscalePartition`, dyadic partitions `MeasureTheory.IsDyadicPartition`, the
  recursive fine-to-coarse multiscale coupling bound
  `MeasureTheory.wassersteinDist_rpow_le_of_isMultiscalePartition`, the scaled Weed–Bach dyadic
  bound `MeasureTheory.wassersteinDist_rpow_le_of_isDyadicPartition`, and bounded-diameter
  $W_p$–$W_1$ interpolation `MeasureTheory.wassersteinDist_le_diam_rpow_mul_wassersteinDist_one`.

### Paper Modules (`Papers/arxiv_2510_01015/`)

All declarations in the modules below live strictly inside `namespace Papers.arxiv_2510_01015`:

| Paper Section / Label | Module | Key Declarations |
| :--- | :--- | :--- |
| §2 Core definitions (`UnitTorus2`, `TorusGrid`, `gridMeasure`, split/rescaled measures, `iidGaussianGrid`) | `Papers/arxiv_2510_01015/Defs.lean` | `UnitTorus2`, `TorusGrid`, `torusGridEquiv`, `gridMeasure`, `splitPosPartMeasure`, `splitNegPartMeasure`, `rescaledSplitPosMeasure`, `rescaledSplitNegMeasure`, `iidGaussianGrid` |
| §2 Torus diameter/separation bounds & Mainini split identities | `Papers/arxiv_2510_01015/TorusGrid.lean` | `torusGrid_one_div_le_dist_of_ne`, `torusGrid_diam_eq_of_even`, `torusGrid_diam_eq_of_pow_two`, `torusGrid_three_diam_lt`, `signedWassersteinEDist_discreteSignedMeasure` |
| §2 Nested multiscale dyadic partition on `TorusGrid` | `Papers/arxiv_2510_01015/DyadicPartition.lean` | `dyadicCell1D`, `torusDyadicCell`, `torusDyadicRadius`, `isMultiscalePartition_torusDyadicCell`, `sum_sqrt_card_torusDyadicCellFinset_le` |
| §2 Prop. 2.1; §3.1 rescaling duality; Appendix A Propositions A.1–A.4 | `Papers/arxiv_2510_01015/WassersteinDecomp.lean` | `prop_multiscale`, `rescaled_wp_duality_decomposition`, `thm_noiseImpact_deterministic`, `prop_wasserstein_distance_decomposition`, `prop_additive_noise_wasserstein`, `prop_decomposition_via_kr_duality`, `prop_wp_to_w1_on_noisy_images` |
| §3.1 I.i.d. Gaussian grid noise, denominator lower bound & split-mass second moments | `Papers/arxiv_2510_01015/GaussianGridNoise.lean` | `map_eval_iidGaussianGrid`, `hasLaw_total_mass_imbalance_iidGaussianGrid`, `integral_splitNegMass_ge`, `splitNegMass_sum_stats` |
| §3.1 Theorem 3.1 uniform $\mathrm{O}_p(1/n)$ & witnesses | `Papers/arxiv_2510_01015/Rescaling.lean` | `thm_noiseImpact`, `thm_noiseImpact_mass_imbalance`, `rescaling_unbalanced_sup_unbounded`, `rescaling_torusGrid_two_witness`, `rescaling_small_signal_sharpness` |
| §3.2 Assumption 3.2, Proposition 3.3; measurability & multiscale noise bounds | `Papers/arxiv_2510_01015/NoiseModel.lean` | `card_torusGrid_gt_one`, `zeroSumCovMatrix_torusGrid_apply`, `prop_noise_model_properties`, `measurable_signedWassersteinDist_noise`, `integral_wassersteinDist_rpow_noise_le_multiscale` |
| §3.3 Lower bounds for Theorems 3.4 & 3.5; fractional half-normal Gamma moment | `Papers/arxiv_2510_01015/SingleImageLowerBounds.lean` | `integral_max_zero_rpow_gaussianReal`, `thm_w1_between_measure_and_noisy_counterpart_eq`, `thm_w1_between_measure_and_noisy_counterpart_ge`, `thm_wavBound1Pic_ge` |
| §3.3 Theorems 3.4 & 3.5, Remark 3.6 | `Papers/arxiv_2510_01015/SingleImageBounds.lean` | `integral_wassersteinDist_one_zeroSumGaussian_le`, `thm_w1_between_measure_and_noisy_counterpart`, `thm_wavBound1Pic_rpow`, `thm_wavBound1Pic`, `rmk_single_noise_w1_upper`, `rmk_single_noise_wavBound1Pic_rpow`, `rmk_single_noise_wavBound1Pic`, `singleImageBounds_pow_two_witness` |
| §3.4 Theorems 3.7 & 3.8; joint $4 \times 4$ witness | `Papers/arxiv_2510_01015/TwoImageBounds.lean` | `thm_wavBound_sharp`, `thm_wavBound`, `thm_wp_bound_between_noisy_images_equal_mass`, `thm_wp_bound_between_noisy_images`, `twoImageBounds_torusGrid_four_witness` |
| Appendix B Unbalanced KR definitions (on `MeasureTheory.IsSubCoupling` & `unbalancedTransportCost`) | `Papers/arxiv_2510_01015/UnbalancedKRDefs.lean` | `krUnbalancedCost`, `krUnbalancedEDist`, `krUnbalancedDist`, `signedKrUnbalancedDist`, `krCutoffLevel` |
| Appendix B Greedy dyadic subcoupling bound & Proposition B.1 | `Papers/arxiv_2510_01015/UnbalancedKRProp.lean` | `krUnbalancedDist_rpow_le_multiscale`, `prop_kr_rpow`, `prop_kr_one`, `prop_kr_eta_zero` |
| Appendix B Theorem B.2, lower bound & witness | `Papers/arxiv_2510_01015/UnbalancedKR.lean` | `measurable_signedKrUnbalancedDist_noise`, `integrable_signedKrUnbalancedDist_noise`, `thm_kr_between_measure_and_noisy_counterpart_p1`, `thm_kr_between_measure_and_noisy_counterpart_p2_sq`, `thm_kr_between_measure_and_noisy_counterpart_p2`, `krUnbalancedDist_ge_min_inv_n_mul_posPart_rpow`, `unbalancedKR_torusGrid_four_witness` |
| Statement-refinement counterexamples | `Papers/arxiv_2510_01015/Errata.lean` | `erratum_prop_multiscale_unscaled_diam`, `erratum_prop_kr_missing_rpow`, `erratum_thm_kr_p2_missing_rpow` |
