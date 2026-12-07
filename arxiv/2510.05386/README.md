# A Neural Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds (`arXiv:2510.05386v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and main theorems
from Mikil Foss and Andrew Lamperski, *A Neural Network Algorithm for KL Divergence Estimation
with Quantitative Error Bounds* (`arXiv:2510.05386v1`).

## Formalization Notes

All line and label references below refer to the compiled source files of
`arXiv:2510.05386v1` in the source archive.

1. **Printed constants $b_1, b_2, b_3, b_4$ in Theorem 1 (`algorithm.tex:237-241`, derived in `mainProof.tex:402, 411-414, 437-447, 466-469`)**
   - **Note**: Substituting the quantities $D_\Theta = 2 C_\Theta / \sqrt{m}$,
     $D_{\mathcal{Z}} = e^{2 R C_\Theta}$, $L_z = 2 R \sqrt{m} e^{2 R C_\Theta}$,
     $G = 2 R \sqrt{m} (1 + e^{4 R C_\Theta})$, $L_F = 2 R \sqrt{m} e^{6 R C_\Theta}$, and
     $\nu = e^{2 R C_\Theta}$ from Lemma 10 (`mainProof.tex:17-33`)
     into Lemma 12 (`mainProof.tex:238-242`) and the proof of Theorem 1
     (`mainProof.tex:402, 411-414, 437-447, 466-469`) yields
     $$b_1 = L_F D_\Theta D_{\mathcal{Z}} = 4 R C_\Theta e^{8 R C_\Theta}, \qquad
       b_2 = \tfrac{1}{2} m D_\Theta^2 = 2 C_\Theta^2,$$
     $$b_3 = \tfrac{1}{m}\!\left(L_F L_z D_\Theta G + \tfrac{G^2}{2}\right)
       = 16 R^3 C_\Theta (e^{8 R C_\Theta} + e^{12 R C_\Theta})
         + 2 R^2 (1 + e^{4 R C_\Theta})^2,$$
     $$b_4 = \nu L_F D_\Theta = 4 R C_\Theta e^{8 R C_\Theta}.$$
     The printed formulas in `algorithm.tex:237-241` give $2 R C_\Theta e^{8 R C_\Theta}$ for
     $b_1$, $C_\Theta^2 / 2$ for $b_2$,
     $8 R^3 C_\Theta (e^{8 R C_\Theta} + e^{12 R C_\Theta}) + 2 R^2 (1 + e^{4 R C_\Theta})^2$
     for $b_3$, and $2 R C_\Theta e^{10 R C_\Theta}$ for $b_4$.
   - **Formal verification**: Verified in `MainTheorem.lean` by
     `b1RawPaper_lt_b1Const`, `b2RawPaper_lt_b2Const`, `b3RawPaper_lt_b3Const`,
     `b4RawPaper_gt_b4Const_of_large`, `b4RawPaper_lt_b4Const_of_small`,
     `errata_printed_constants_at_one_one`, and `errata_b4_small_regime`, with the exact
     product identities proved in `KlApproxAndRate.lean` (`b1Const_eq_product`,
     `b2Const_eq_product`, `b3Const_eq_split`, `b4Const_eq_product`).

2. **Geometric-series drift factor in Lemma 11 (`mainProof.tex:125-131, 146-184`), propagating to Lemma 12 (`mainProof.tex:238-242`) and Theorem 1 (`algorithm.tex:233, 246-262`)**
   - **Note**: In the proof of Lemma 11 (`mainProof.tex:140`), the one-step recursion is
     $z_{k+1} - z^\star(\theta_{k+1}) = (1-\alpha)(z_k - z^\star(\theta_k)) + \alpha(g(\theta_k,\zeta_k) - z^\star(\theta_k)) + (z^\star(\theta_k) - z^\star(\theta_{k+1}))$.
     When unrolling to line 146, an extra factor of $\alpha$ is placed in front of the
     parameter-drift term $\sum_{i=0}^{k-1} (1-\alpha)^{k-1-i} (z^\star(\theta_i) - z^\star(\theta_{i+1}))$.
     Summing $\sum_{i=0}^{k-1} (1-\alpha)^{k-1-i} \le \alpha^{-1}$ cancels one $\alpha$ from
     $|z^\star(\theta_i) - z^\star(\theta_{i+1})| \le \alpha r L_z G$, giving drift bound
     $r L_z G$ rather than $\alpha r L_z G$. In Lemma 12 and Theorem 1, the resulting drift
     contribution is therefore $r L_F L_z D_\Theta G = r m b_{3,1}$ (without $\alpha$), where
     $b_{3,1} = 16 R^3 C_\Theta (e^{8 R C_\Theta} + e^{12 R C_\Theta})$.
     Consequently, under the analytical parameter choice
     $\alpha = 2^{2/3} T^{-2/3}$, $r = \frac{T^{1/6}}{m} 2^{-2/3}\sqrt{b_2 / b_3}$ in
     Theorem 1 (`algorithm.tex:246-248`):
     - At $T = 2$, $\alpha = 2^{2/3} 2^{-2/3} = 1$, which lies on the boundary outside the
       strict assumption $\alpha < 1$ of Lemma 11 and Lemma 12 (`optAlpha_two_eq_one`).
     - For $T \ge 3$, the residual drift term $(1 - \alpha) r m b_{3,1}$ scales as
       $\Theta(T^{1/6})$ and diverges as $T \to \infty$ (`errata_opt_drift_diverges`) rather than
       decaying as $T^{-1/2}$.
   - **Formal verification & repair**: Proved the genuine-carrier counterexample
     `exists_zError_printed_bound_counterexample` (`ZErrorCounterexample.lean`), establishing a
     1D probability-measure, neural-network, and step-size witness satisfying all standing
     (including $C_\Theta$ and the parameter box $\Theta$ from `algorithm.tex:205-218`) and local hypotheses of Lemma 11 for
     which the printed inequality fails strictly, along with
     `zError_drift_factor_lt_true`, `errata_zError_drift_factor`, `optAlpha_two_eq_one`, and
     `errata_opt_drift_diverges` (`KlApproxAndRate.lean`, `MainTheorem.lean`).
     The formalization establishes the exact uncancelled bound in `NormalizationTracking.lean`
     (`expected_abs_z_sub_zStar_le`), `OptimizationAnalysis.lean`
     (`expected_klObjective_algAvgTheta_sub_sInf_le`), and `MainTheorem.lean`
     (`thm_main_general_of_continuous`, `thm_main_opt_schedule_of_continuous`), together with a
     vanishing $O(m^{-1/2} + T^{-1/6})$ bound for $T \ge 3$ under the repaired scaling
     $r_{\mathrm{rep}} = T^{-1/6}/m$ (`thm_main_repaired_vanishing_rate`,
     `thm_main_repaired_vanishing_rate_of_ac`).

3. **Intermediate Gautschi inequality in Lemma 9 (`approximation.tex:564`)**
   - **Note**: The displayed inequality
     $\Gamma((n+1)/2) / \Gamma(n/2) < \sqrt{(n-1)/2}$ at `approximation.tex:564` has the
     inequality reversed for all $n \ge 2$ (Gautschi's lower bound is $\sqrt{(n-1)/2} < \Gamma((n+1)/2)/\Gamma(n/2)$); for $n = 2$, $\Gamma(3/2)/\Gamma(1) = \sqrt{\pi}/2 > 1/\sqrt{2} = \sqrt{(2-1)/2}$. The final bound $\Gamma((n+1)/2)/\Gamma(n/2) < \sqrt{n/2}$ used in Lemma 9 remains valid for all $n \ge 1$.
   - **Formal verification & repair**: Counterexample proved at $n = 2$ in
     `MainTheorem.lean` (`errata_gautschi_intermediate_false`); the direct upper bound
     $\le \sqrt{n/2}$ is proved for all $n \ge 1$ via log-convexity of $\Gamma$ in
     `OptimalFeatureRep.lean` (`sphereArea_div_sphereHalfArea_le`).

## Source & Attribution

- **Title**: *A Neural Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds*
- **Author(s)**: Mikil Foss, Andrew Lamperski
- **Copyright**: Copyright © 2025 Mikil Foss, Andrew Lamperski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05386 (`arXiv:2510.05386v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematics**: Covers every compiled mathematical definition, assumption, lemma,
  corollary, proposition, and theorem in the source archive (`algorithm.tex`,
  `elementary.tex`, `approximation.tex`, `mainProof.tex`), including the full $W^{k,1}(\mathbb{R}^n)$
  weak-derivative formulation of Lemma 5 (with a non-$C^1$ tent witness), exact $L^\infty$ norm
  equalities (Corollary 1, Lemma 8, Corollary 2), a 1D uniform non-vacuity witness, and a
  strictly positive-KL exponential-tilt witness.
- **Regularity assumptions for Fourier inversion and `L^∞(B_R)` transfer**: Following the
  paper's proof of Fourier inversion (`approximation.tex`, line 176), the random-feature
  approximation theorems require `Integrable g volume`; transferring the Lebesgue-a.e.
  `L^∞(B_R)` bound into `P`- and `Q`-expectations in Lemma 13 and Theorem 1 is proved
  both when `g` is continuous (`_of_continuous`) and when `P, Q ≪ volume` (`_of_ac`), with
  positivity `∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal`.
- **Empirical / plot boundary**: Section 3 (`numerical.tex`, empirical Python/scikit-learn
  benchmarks and Figures 4–7) and Figure 1–3 parameter-scaling plots (`algorithm.tex`,
  Remark 2) are non-theorem experimental/plotting content and are outside the formal
  proof scope.
- **Amended statements**: Printed constant-factor misprints in Theorem 1 ($b_1$–$b_4$),
  the missing $\alpha^{-1}$ geometric-series factor in Lemma 11 (and its effect on Lemma 12
  and Theorem 1 at `T ≥ 3`), and a reversed intermediate Gautschi inequality at $n = 2$ are
  repaired and accompanied by compiling genuine-carrier counterexamples; see
  `## Formalization Notes`.

## Module Map

| Module | Contents | Primary Source Reference |
|:--- |:--- |:--- |
| `Defs` | Sign function, random-feature network (`Real.relu`/`reluRidgeNet`), objective, smoothness norm, iterates, constants | `algorithm.tex` |
| `SphericalCoords` | Spherical coordinates $h(\phi)$, Jacobian norm-determinant and Gram identity | `elementary.tex` |
| `SphereIntegrals` | Hausdorff sphere integral, rotational invariance, 1D projection, sign-moment identities | `elementary.tex`, `approximation.tex` |
| `DudleyTail` | Finite sub-Gaussian maxima, truncated Dudley entropy integral, covering bound | `elementary.tex`, `approximation.tex` |
| `OptimizationConstants` | Parameter-box diameter, $\mathcal{Z}$-invariance, Lipschitz and variance bounds | `mainProof.tex` (Lemma 10) |
| `NormalizationTracking` | Normalization constant tracking error bound | `mainProof.tex` (Lemma 11) |
| `OptimizationAnalysis` | Objective convexity, exact gradient, optimization excess-risk bound | `mainProof.tex` (Lemma 12) |
| `SobolevBound` | Weak multi-index derivatives, $W^{k,1}(\mathbb{R}^n)$ norm, Sobolev-to-$F^k$ bound, non-$C^1$ witness | `approximation.tex` (Lemma 5) |
| `FourierSmoothness` | Spectral $L^1$ moments, affine ReLU integral representation | `approximation.tex` (Lemma 6) |
| `OptimalFeatureRep` | Optimal $L^\infty$ constant/linear representations (exact norms), Gautschi ratio, affine-free density | `approximation.tex` |
| `RandomFeatureMeasure` | Uniform sphere (`TauCeti.Probability.uniformSphereMeasure`) and interval parameter probability space | `algorithm.tex`, `approximation.tex` |
| `RandomFeatureApprox` | High-probability $L^\infty(B_R)$ random-feature approximation bound | `algorithm.tex` (Proposition 1) |
| `KlApproxAndRate` | Donsker–Varadhan approximation bound, rate algebra, witness, constant/drift checks | `mainProof.tex` (Lemma 13) |
| `MainTheorem` | Combined high-probability KL bounds, repaired rate, positive-KL witness, formalization notes counterexamples | `algorithm.tex` (Theorem 1), `mainProof.tex` |
| `ZErrorCounterexample` | Genuine-carrier counterexample refuting the printed Lemma 11 drift inequality | `mainProof.tex` (Lemma 11) |

## Build & Verification

Run scoped verification from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_05386'
lake exe axioms --module 'Papers.arxiv_2510_05386'
```
