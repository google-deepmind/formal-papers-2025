module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Güler, Magdalena Toda,
   "Henneberg-Type Minimal Immersions in $\mathbb{R}^4$", arXiv:2512.07852 (v2),
   https://arxiv.org/abs/2512.07852. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HarmonicSurface.ConformalMetricHarmonic
public import PaperLib.Geometry.Riemannian.IsothermalEikonal
public import Papers.arxiv_2512_07852.OrderOneOne

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Gaussian Curvature of the Order-(1,1) Henneberg-Type Minimal Surface $\mathcal{H}_{(1,1)}$

Formalization of Section 3.3, Proposition 3.4 of
`Henneberg_arXiv_corrected.tex` (`arXiv:2512.07852v2`,
lines 642–677):

1. **Regular locus and conformal metric coefficients (`henneberg11RegOpen`, `henneberg11RegOpenC`,
   `curvatureCoeffA`, `curvatureCoeffB`, `curvaturePolyP`, `henneberg11MetricFactorE`,
   `henneberg11MetricFactorSqrt`)**:
   $a = 1 + |\lambda|^2$, $b = |1 + \lambda^2|^2$, $P(r) = 1 + 2 a r^2 + b r^4$, and the
   induced conformal factor $E(\omega) = \frac{|f(\omega)|^2}{4} P(|\omega|)$ for
   $f(\omega) = 2(1 - \omega^{-4})$ on the regular locus
   $\Omega = \{p \in \mathbb{R}^2 : \omega \neq 0 \wedge \omega^4 \neq 1\}$, together with
   positivity, smoothness, and the induced metric identification
   `henneberg11_firstFundForm_eq`, `henneberg11_pullbackMetric_eq`, and
   `henneberg11_inducedMetric_eq_isothermalMetric`.
2. **Laplacian and harmonicity steps (`euclidLaplacian2D_log_henneberg11_f_sq_eq_zero`,
   `euclidLaplacian2D_log_curvaturePolyP`)**:
   harmonicity of $\log |f(\omega)|^2$ on the regular locus via Wirtinger calculus and the exact
   Laplacian identity $\Delta \log P(|\omega|) = \frac{8 (a + 2 b r^2 + a b r^4)}{P(r)^2}$.
3. **Exact Gaussian curvature, strict negativity, and witness (`henneberg11_gaussianCurvature_eq`,
   `henneberg11_conformalGaussCurvature_eq`, `henneberg11_gaussianCurvature_neg`,
   `exists_henneberg11_gaussianCurvature_witness`)**:
   the Levi-Civita sectional curvature (Gaussian curvature) of the induced isothermal Riemannian
   metric `TauCeti.Manifold.isothermalMetric` (and `Complex.conformalGaussCurvature`) equals
   $K = -\frac{16 (a + 2 b r^2 + a b r^4)}{|f(\omega)|^2 P(r)^3} < 0$ at every regular point.

## Main declarations

- `Papers.arxiv_2512_07852.curvatureCoeffA`,
  `Papers.arxiv_2512_07852.curvatureCoeffB`,
  `Papers.arxiv_2512_07852.curvaturePolyP`,
  `Papers.arxiv_2512_07852.henneberg11MetricFactorE`,
  `Papers.arxiv_2512_07852.henneberg11MetricFactorSqrt`.
- `Papers.arxiv_2512_07852.henneberg11RegOpen`,
  `Papers.arxiv_2512_07852.henneberg11RegOpenC`,
  `Papers.arxiv_2512_07852.r2ToComplex_eq_repr_symm`,
  `Papers.arxiv_2512_07852.henneberg11RegOpen_eq_conformalMetricOpenR2`.
- `Papers.arxiv_2512_07852.henneberg11_firstFundForm_eq`,
  `Papers.arxiv_2512_07852.henneberg11_pullbackMetric_eq`,
  `Papers.arxiv_2512_07852.henneberg11_inducedMetric_eq_isothermalMetric`.
- `Papers.arxiv_2512_07852.euclidLaplacian2D_log_henneberg11_f_sq_eq_zero`,
  `Papers.arxiv_2512_07852.euclidLaplacian2D_log_curvaturePolyP`.
- `Papers.arxiv_2512_07852.henneberg11_sectionalCurvature_eq_laplacian_log_P`,
  `Papers.arxiv_2512_07852.henneberg11_gaussianCurvature_eq`,
  `Papers.arxiv_2512_07852.henneberg11_conformalGaussCurvature_eq`,
  `Papers.arxiv_2512_07852.henneberg11_gaussianCurvature_neg`,
  `Papers.arxiv_2512_07852.exists_henneberg11_gaussianCurvature_witness`.
-/

public section

open Bundle InnerProductSpace Laplacian MinimalSurface WithLp
open scoped RealInnerProductSpace Topology ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2512_07852

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Coefficient `a = 1 + ‖λ‖^2` in Proposition 3.4 (`Henneberg_arXiv_corrected.tex`, line 645). -/
@[expose, nolint defsWithUnderscore] def curvatureCoeffA (lam : ℂ) : ℝ := 1 + ‖lam‖ ^ 2

/-- Coefficient `b = ‖1 + λ^2‖^2` in Proposition 3.4 (`Henneberg_arXiv_corrected.tex`,
line 646). -/
@[expose, nolint defsWithUnderscore] def curvatureCoeffB (lam : ℂ) : ℝ := ‖1 + lam ^ 2‖ ^ 2

/-- Radial polynomial `P(r) = 1 + 2 a r^2 + b r^4` in Proposition 3.4
(`Henneberg_arXiv_corrected.tex`, line 647). -/
@[expose, nolint defsWithUnderscore] def curvaturePolyP (lam : ℂ) (r : ℝ) : ℝ :=
  1 + 2 * curvatureCoeffA lam * r ^ 2 + curvatureCoeffB lam * r ^ 4

/-- Induced conformal metric factor `E(p) = (|f(ω)|^2 / 4) * P(|ω|)` of $\mathcal{H}_{(1,1)}$
(`Henneberg_arXiv_corrected.tex`, line 652). -/
@[expose, nolint defsWithUnderscore] def henneberg11MetricFactorE (lam : ℂ) (p : ℝ²) : ℝ :=
  (1 / 4 : ℝ) * ‖2 * (1 - r2ToComplex p ^ (-4 : ℤ))‖ ^ 2 *
    curvaturePolyP lam ‖r2ToComplex p‖

/-- Square root conformal factor `℘(ω) = (1 / 2) * ‖f(ω)‖ * √(P(‖ω‖))` on `ℂ` such that
`℘(ω)^2 = E(ω)` (`Henneberg_arXiv_corrected.tex`, line 652). -/
@[expose, nolint defsWithUnderscore] def henneberg11MetricFactorSqrt (lam : ℂ) (w : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖2 * (1 - w ^ (-4 : ℤ))‖ * Real.sqrt (curvaturePolyP lam ‖w‖)

/-! ### Regular locus and bridge lemmas -/

section RegularLocus

/-- Identification between `MinimalSurface.r2ToComplex` and
`Complex.orthonormalBasisOneI.repr.symm`. -/
theorem r2ToComplex_eq_repr_symm (p : ℝ²) :
    r2ToComplex p = Complex.orthonormalBasisOneI.repr.symm p := by
  apply Complex.ext
  · simp [r2ToComplex_def, Complex.orthonormalBasisOneI_repr_symm_apply]
  · simp [r2ToComplex_def, Complex.orthonormalBasisOneI_repr_symm_apply]

private lemma r2ToComplex_repr (w : ℂ) :
    r2ToComplex (Complex.orthonormalBasisOneI.repr w) = w := by
  rw [r2ToComplex_eq_repr_symm]
  exact Complex.orthonormalBasisOneI.repr.symm_apply_apply w

private lemma continuous_r2ToComplex : Continuous (r2ToComplex : ℝ² → ℂ) := by
  simpa only [funext r2ToComplex_eq_repr_symm] using
    Complex.orthonormalBasisOneI.repr.symm.continuous

/-- Open regular locus `{w : ℂ | w ≠ 0 ∧ w ^ 4 ≠ 1}` in `ℂ` for $\mathcal{H}_{(1,1)}$
(`Henneberg_arXiv_corrected.tex`, line 649). -/
@[nolint defsWithUnderscore] def henneberg11RegOpenC : TopologicalSpace.Opens ℂ :=
  ⟨{w : ℂ | w ≠ 0 ∧ w ^ 4 ≠ 1},
    isOpen_compl_singleton.inter (isOpen_compl_singleton.preimage (continuous_pow 4))⟩

/-- Membership characterization for `henneberg11RegOpenC`. -/
theorem mem_henneberg11RegOpenC_iff {w : ℂ} :
    w ∈ henneberg11RegOpenC ↔ w ≠ 0 ∧ w ^ 4 ≠ 1 := Iff.rfl

/-- Open regular locus `{p : ℝ² | r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1}` in `ℝ²` for
$\mathcal{H}_{(1,1)}$ (`Henneberg_arXiv_corrected.tex`, line 649). -/
@[nolint defsWithUnderscore] def henneberg11RegOpen : TopologicalSpace.Opens ℝ² :=
  ⟨{p : ℝ² | r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1},
    henneberg11RegOpenC.isOpen.preimage continuous_r2ToComplex⟩

/-- Membership characterization for `henneberg11RegOpen`. -/
theorem mem_henneberg11RegOpen_iff {p : ℝ²} :
    p ∈ henneberg11RegOpen ↔ r2ToComplex p ≠ 0 ∧ r2ToComplex p ^ 4 ≠ 1 := Iff.rfl

/-- Identification of `henneberg11RegOpen` with `Complex.conformalMetricOpenR2` applied to
`henneberg11RegOpenC`. -/
theorem henneberg11RegOpen_eq_conformalMetricOpenR2 :
    henneberg11RegOpen = Complex.conformalMetricOpenR2 henneberg11RegOpenC :=
  TopologicalSpace.Opens.ext (Set.ext fun p ↦ by
    simp only [SetLike.mem_coe, Complex.mem_conformalMetricOpenR2_iff, ← r2ToComplex_eq_repr_symm]
    rfl)

/-- Membership in `henneberg11RegOpen` matches membership of `r2ToComplex p` in
`henneberg11RegOpenC`. -/
theorem r2ToComplex_mem_henneberg11RegOpenC_iff {p : ℝ²} :
    r2ToComplex p ∈ henneberg11RegOpenC ↔ p ∈ henneberg11RegOpen := Iff.rfl

/-- Membership of `Complex.orthonormalBasisOneI.repr w` in `henneberg11RegOpen` matches membership
of `w` in `henneberg11RegOpenC`. -/
theorem repr_mem_henneberg11RegOpen_iff {w : ℂ} :
    Complex.orthonormalBasisOneI.repr w ∈ henneberg11RegOpen ↔ w ∈ henneberg11RegOpenC := by
  rw [henneberg11RegOpen_eq_conformalMetricOpenR2, Complex.repr_mem_conformalMetricOpenR2_iff]
  rfl

end RegularLocus

/-! ### Positivity and smoothness of the conformal metric factor -/

section PositivityAndSmoothness

/-- `curvatureCoeffA lam ≥ 1` for every `lam : ℂ`. -/
theorem one_le_curvatureCoeffA (lam : ℂ) : 1 ≤ curvatureCoeffA lam := by
  unfold curvatureCoeffA
  linarith [sq_nonneg ‖lam‖]

/-- `0 < curvatureCoeffA lam` for every `lam : ℂ`. -/
theorem curvatureCoeffA_pos (lam : ℂ) : 0 < curvatureCoeffA lam := by
  linarith [one_le_curvatureCoeffA lam]

/-- `0 ≤ curvatureCoeffB lam` for every `lam : ℂ`. -/
theorem curvatureCoeffB_nonneg (lam : ℂ) : 0 ≤ curvatureCoeffB lam := by
  unfold curvatureCoeffB
  positivity

/-- `curvaturePolyP lam r ≥ 1` for all `lam : ℂ` and `r : ℝ`. -/
theorem one_le_curvaturePolyP (lam : ℂ) (r : ℝ) : 1 ≤ curvaturePolyP lam r := by
  unfold curvaturePolyP
  have ha : 0 < curvatureCoeffA lam := curvatureCoeffA_pos lam
  have hb : 0 ≤ curvatureCoeffB lam := curvatureCoeffB_nonneg lam
  have h1 : 0 ≤ 2 * curvatureCoeffA lam * r ^ 2 := by positivity
  have h2 : 0 ≤ curvatureCoeffB lam * r ^ 4 := by positivity
  linarith

/-- `0 < curvaturePolyP lam r` for all `lam : ℂ` and `r : ℝ`. -/
theorem curvaturePolyP_pos (lam : ℂ) (r : ℝ) : 0 < curvaturePolyP lam r := by
  linarith [one_le_curvaturePolyP lam r]

/-- Strict positivity of the numerator factor `a + 2 b r^2 + a b r^4` in Proposition 3.4. -/
theorem curvatureNumerator_pos (lam : ℂ) (r : ℝ) :
    0 < curvatureCoeffA lam + 2 * curvatureCoeffB lam * r ^ 2 +
      curvatureCoeffA lam * curvatureCoeffB lam * r ^ 4 := by
  have ha : 0 < curvatureCoeffA lam := curvatureCoeffA_pos lam
  have hb : 0 ≤ curvatureCoeffB lam := curvatureCoeffB_nonneg lam
  positivity

/-- Nonvanishing of `f(w) = 2 (1 - w⁻⁴)` on `henneberg11RegOpenC`. -/
theorem henneberg11_f_ne_zero_of_mem {w : ℂ} (hw : w ∈ henneberg11RegOpenC) :
    2 * (1 - w ^ (-4 : ℤ)) ≠ 0 := by
  rw [mem_henneberg11RegOpenC_iff] at hw
  rcases hw with ⟨hw0, hw4⟩
  refine mul_ne_zero (by norm_num) (sub_ne_zero.mpr ?_)
  intro h1
  apply hw4
  have hmul : w ^ (4 : ℤ) * w ^ (-4 : ℤ) = w ^ (4 : ℤ) := by rw [← h1, mul_one]
  rw [← zpow_add₀ hw0] at hmul
  norm_num at hmul
  exact hmul.symm

/-- Strict positivity of `henneberg11MetricFactorE lam p` on `henneberg11RegOpen`. -/
theorem henneberg11MetricFactorE_pos (lam : ℂ) {p : ℝ²} (hp : p ∈ henneberg11RegOpen) :
    0 < henneberg11MetricFactorE lam p := by
  have hf : 2 * (1 - r2ToComplex p ^ (-4 : ℤ)) ≠ 0 :=
    henneberg11_f_ne_zero_of_mem (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr hp)
  have hP : 0 < curvaturePolyP lam ‖r2ToComplex p‖ := curvaturePolyP_pos lam _
  have hfnorm : 0 < ‖2 * (1 - r2ToComplex p ^ (-4 : ℤ))‖ := norm_pos_iff.mpr hf
  unfold henneberg11MetricFactorE
  positivity

/-- Strict positivity of `henneberg11MetricFactorSqrt lam w` on `henneberg11RegOpenC`. -/
theorem henneberg11MetricFactorSqrt_pos (lam : ℂ) {w : ℂ} (hw : w ∈ henneberg11RegOpenC) :
    0 < henneberg11MetricFactorSqrt lam w := by
  have hf : 2 * (1 - w ^ (-4 : ℤ)) ≠ 0 := henneberg11_f_ne_zero_of_mem hw
  have hP : 0 < curvaturePolyP lam ‖w‖ := curvaturePolyP_pos lam _
  have hfnorm : 0 < ‖2 * (1 - w ^ (-4 : ℤ))‖ := norm_pos_iff.mpr hf
  unfold henneberg11MetricFactorSqrt
  positivity

/-- Squaring identity `henneberg11MetricFactorSqrt lam w ^ 2 = (|f(w)|^2 / 4) * P(|w|)`. -/
theorem sq_henneberg11MetricFactorSqrt (lam : ℂ) (w : ℂ) :
    henneberg11MetricFactorSqrt lam w ^ 2 =
      (1 / 4 : ℝ) * ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2 * curvaturePolyP lam ‖w‖ := by
  have hP : 0 ≤ curvaturePolyP lam ‖w‖ := (curvaturePolyP_pos lam _).le
  unfold henneberg11MetricFactorSqrt
  rw [mul_pow, mul_pow, Real.sq_sqrt hP]
  ring

/-- `Complex.conformalMetricToR2 (henneberg11MetricFactorSqrt lam)` equals
`henneberg11MetricFactorE lam`. -/
theorem conformalMetricToR2_henneberg11MetricFactorSqrt (lam : ℂ) :
    Complex.conformalMetricToR2 (henneberg11MetricFactorSqrt lam) =
      henneberg11MetricFactorE lam := by
  ext p
  rw [Complex.conformalMetricToR2_apply, ← r2ToComplex_eq_repr_symm,
    sq_henneberg11MetricFactorSqrt]
  rfl

private lemma r2ToComplexCLM_contDiff :
    ContDiff ℝ ∞ (Complex.orthonormalBasisOneI.repr.symm : ℝ² →L[ℝ] ℂ) :=
  ContinuousLinearMap.contDiff _

private lemma contDiff_curvaturePolyP_complex (lam : ℂ) :
    ContDiff ℝ ∞ (fun w : ℂ ↦ curvaturePolyP lam ‖w‖) := by
  have hsq : ContDiff ℝ ∞ (fun w : ℂ ↦ ‖w‖ ^ 2) := ContDiff.norm_sq ℂ contDiff_id
  have h4 : ContDiff ℝ ∞ (fun w : ℂ ↦ ‖w‖ ^ 4) := by
    have heq : (fun w : ℂ ↦ ‖w‖ ^ 4) = fun w : ℂ ↦ (‖w‖ ^ 2) ^ 2 := by
      ext w; ring
    rw [heq]
    exact hsq.pow 2
  simpa only [curvaturePolyP] using
    (contDiff_const.add (contDiff_const.mul hsq)).add (contDiff_const.mul h4)

/-- Global smoothness of `p ↦ curvaturePolyP lam ‖r2ToComplex p‖` on `ℝ²`. -/
theorem contDiff_curvaturePolyP_r2 (lam : ℂ) :
    ContDiff ℝ ∞ (fun p : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex p‖) := by
  have heq : (fun p : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex p‖) =
      (fun w : ℂ ↦ curvaturePolyP lam ‖w‖) ∘
        (Complex.orthonormalBasisOneI.repr.symm : ℝ² →L[ℝ] ℂ) := by
    ext p
    simp [r2ToComplex_eq_repr_symm]
  rw [heq]
  exact (contDiff_curvaturePolyP_complex lam).comp r2ToComplexCLM_contDiff

private lemma differentiableOn_henneberg11_f :
    DifferentiableOn ℂ (fun w : ℂ ↦ 2 * (1 - w ^ (-4 : ℤ))) {w : ℂ | w ≠ 0} := by
  intro w hw
  have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (-4 : ℤ)) w :=
    (hasDerivAt_zpow (-4 : ℤ) w (Or.inl hw)).differentiableAt
  exact ((differentiableAt_const 1).sub hpow).const_mul 2 |>.differentiableWithinAt

private lemma contDiffOn_henneberg11_f_norm_sq :
    ContDiffOn ℝ ∞ (fun w : ℂ ↦ ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2) henneberg11RegOpenC := by
  have hcdC : ContDiffOn ℂ ∞ (fun w : ℂ ↦ 2 * (1 - w ^ (-4 : ℤ))) {w : ℂ | w ≠ 0} :=
    differentiableOn_henneberg11_f.contDiffOn isOpen_compl_singleton
  have hcdR : ContDiffOn ℝ ∞ (fun w : ℂ ↦ 2 * (1 - w ^ (-4 : ℤ))) {w : ℂ | w ≠ 0} :=
    hcdC.restrict_scalars ℝ
  have hsq : ContDiffOn ℝ ∞ (fun w : ℂ ↦ ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2) {w : ℂ | w ≠ 0} := by
    intro w hw
    exact (hcdR w hw).norm_sq ℂ
  exact hsq.mono fun w hw ↦ hw.1

/-- Smoothness of `henneberg11MetricFactorSqrt lam` on `henneberg11RegOpenC`. -/
theorem contDiffOn_henneberg11MetricFactorSqrt (lam : ℂ) :
    ContDiffOn ℝ ∞ (henneberg11MetricFactorSqrt lam) henneberg11RegOpenC := by
  have hnorm_cd : ContDiffOn ℝ ∞ (fun w : ℂ ↦ ‖2 * (1 - w ^ (-4 : ℤ))‖) henneberg11RegOpenC := by
    intro w hw
    have hsq_pos : ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (henneberg11_f_ne_zero_of_mem hw))
    have hsqrt : ContDiffAt ℝ ∞
        (fun z : ℂ ↦ Real.sqrt (‖2 * (1 - z ^ (-4 : ℤ))‖ ^ 2)) w :=
      (Real.contDiffAt_sqrt hsq_pos).comp w
        ((contDiffOn_henneberg11_f_norm_sq w hw).contDiffAt
          (henneberg11RegOpenC.isOpen.mem_nhds hw))
    have hcongr : (fun z : ℂ ↦ Real.sqrt (‖2 * (1 - z ^ (-4 : ℤ))‖ ^ 2)) =
        fun z : ℂ ↦ ‖2 * (1 - z ^ (-4 : ℤ))‖ := by
      ext z
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hcongr] at hsqrt
    exact hsqrt.contDiffWithinAt
  have hP_sqrt : ContDiff ℝ ∞ (fun w : ℂ ↦ Real.sqrt (curvaturePolyP lam ‖w‖)) := by
    rw [contDiff_iff_contDiffAt]
    intro w
    exact (Real.contDiffAt_sqrt (curvaturePolyP_pos lam ‖w‖).ne').comp w
      ((contDiff_curvaturePolyP_complex lam).contDiffAt)
  intro w hw
  have h1 : ContDiffWithinAt ℝ ∞
      (fun z : ℂ ↦ (1 / 2 : ℝ) * ‖2 * (1 - z ^ (-4 : ℤ))‖ * Real.sqrt (curvaturePolyP lam ‖z‖))
      henneberg11RegOpenC w :=
    (contDiffWithinAt_const.mul (hnorm_cd w hw)).mul hP_sqrt.contDiffAt.contDiffWithinAt
  change ContDiffWithinAt ℝ ∞
    (fun z : ℂ ↦ (1 / 2 : ℝ) * ‖2 * (1 - z ^ (-4 : ℤ))‖ * Real.sqrt (curvaturePolyP lam ‖z‖))
    henneberg11RegOpenC w
  exact h1

/-- Smoothness of `henneberg11MetricFactorE lam` on `henneberg11RegOpen`. -/
theorem contDiffOn_henneberg11MetricFactorE (lam : ℂ) :
    ContDiffOn ℝ ∞ (henneberg11MetricFactorE lam) henneberg11RegOpen := by
  rw [← conformalMetricToR2_henneberg11MetricFactorSqrt lam,
    henneberg11RegOpen_eq_conformalMetricOpenR2]
  exact Complex.contDiffOn_conformalMetricToR2 (contDiffOn_henneberg11MetricFactorSqrt lam)

end PositivityAndSmoothness

/-! ### Induced conformal metric and first fundamental form -/

section InducedMetric

private lemma curvaturePolyP_eq_weierstrass_factor (lam w : ℂ) :
    1 + 2 * ‖w‖ ^ 2 + 2 * ‖lam * w‖ ^ 2 + ‖w ^ 2 + (lam * w) ^ 2‖ ^ 2 =
      curvaturePolyP lam ‖w‖ := by
  have hfac : w ^ 2 + (lam * w) ^ 2 = (1 + lam ^ 2) * w ^ 2 := by ring
  rw [hfac, norm_mul, norm_mul, norm_pow, mul_pow, mul_pow]
  simp only [curvaturePolyP, curvatureCoeffA, curvatureCoeffB]
  ring

/-- First fundamental form coefficients `E = G = (|f|^2 / 4) P(r)`, `F = 0` of
$\mathcal{H}_{(1,1)}$ (`Henneberg_arXiv_corrected.tex`, line 666). -/
theorem henneberg11_firstFundForm_eq (lam : ℂ) {p : ℝ²} (hp0 : r2ToComplex p ≠ 0) :
    ⟪paramTangent2D (henneberg11Surface lam) p 0,
        paramTangent2D (henneberg11Surface lam) p 0⟫ = henneberg11MetricFactorE lam p ∧
      ⟪paramTangent2D (henneberg11Surface lam) p 1,
          paramTangent2D (henneberg11Surface lam) p 1⟫ = henneberg11MetricFactorE lam p ∧
      ⟪paramTangent2D (henneberg11Surface lam) p 0,
          paramTangent2D (henneberg11Surface lam) p 1⟫ = 0 := by
  have hconf := isConformalAt2D_henneberg11Surface lam hp0
  rw [isConformalAt2D_iff] at hconf
  have hE : ⟪paramTangent2D (henneberg11Surface lam) p 0,
      paramTangent2D (henneberg11Surface lam) p 0⟫ = henneberg11MetricFactorE lam p := by
    rw [henneberg11_metric_factor lam hp0, curvaturePolyP_eq_weierstrass_factor]
    rfl
  exact ⟨hE, hconf.1.symm.trans hE, hconf.2⟩

private lemma r2_decompose (u : ℝ²) :
    u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- Pullback Riemannian metric formula
`⟪DX_p(u), DX_p(v)⟫ = E(p) * ⟪u, v⟫` on `ℝ²` (`Henneberg_arXiv_corrected.tex`, line 652). -/
theorem henneberg11_pullbackMetric_eq (lam : ℂ) {p : ℝ²} (hp0 : r2ToComplex p ≠ 0)
    (u v : ℝ²) :
    ⟪fderiv ℝ (henneberg11Surface lam) p u, fderiv ℝ (henneberg11Surface lam) p v⟫ =
      henneberg11MetricFactorE lam p * ⟪u, v⟫ := by
  obtain ⟨hE, hG, hF⟩ := henneberg11_firstFundForm_eq lam hp0
  simp only [paramTangent2D_def] at hE hG hF
  set e0 : ℝ² := EuclideanSpace.single 0 1
  set e1 : ℝ² := EuclideanSpace.single 1 1
  set D := fderiv ℝ (henneberg11Surface lam) p
  have hu : u = u 0 • e0 + u 1 • e1 := r2_decompose u
  have hv : v = v 0 • e0 + v 1 • e1 := r2_decompose v
  have huv : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hlhs : ⟪D u, D v⟫ = henneberg11MetricFactorE lam p * (u 0 * v 0 + u 1 * v 1) := by
    conv_lhs => rw [hu, hv]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    have hF' : ⟪D e1, D e0⟫ = 0 := by rw [real_inner_comm]; exact hF
    rw [hE, hG, hF, hF']
    ring
  rw [hlhs, huv]

/-- Equality between the pullback metric of `henneberg11Surface lam` on `henneberg11RegOpen` and
the Riemannian metric `TauCeti.Manifold.isothermalMetric` for `henneberg11MetricFactorE lam`. -/
theorem henneberg11_inducedMetric_eq_isothermalMetric (lam : ℂ) (p : henneberg11RegOpen)
    (u v : TangentSpace 𝓘(ℝ, ℝ²) p) :
    (TauCeti.Manifold.isothermalMetric henneberg11RegOpen (henneberg11MetricFactorE lam)
        (contDiffOn_henneberg11MetricFactorE lam)
        (fun _ hq ↦ henneberg11MetricFactorE_pos lam hq)).inner p u v =
      ⟪fderiv ℝ (henneberg11Surface lam) p.1 (tangentSpaceCastModel 𝓘(ℝ, ℝ²) p u),
        fderiv ℝ (henneberg11Surface lam) p.1 (tangentSpaceCastModel 𝓘(ℝ, ℝ²) p v)⟫ := by
  rw [TauCeti.Manifold.isothermalMetric_inner]
  exact (henneberg11_pullbackMetric_eq lam p.2.1 _ _).symm

/-- Equality between the pullback metric of `henneberg11Surface lam` and
`Complex.conformalIsothermalMetric` for `henneberg11MetricFactorSqrt lam`. -/
theorem henneberg11_inducedMetric_eq_conformalIsothermalMetric (lam : ℂ)
    (p : Complex.conformalMetricOpenR2 henneberg11RegOpenC) (u v : TangentSpace 𝓘(ℝ, ℝ²) p) :
    (Complex.conformalIsothermalMetric henneberg11RegOpenC (henneberg11MetricFactorSqrt lam)
        (contDiffOn_henneberg11MetricFactorSqrt lam)
        (fun _ hw ↦ henneberg11MetricFactorSqrt_pos lam hw)).inner p u v =
      ⟪fderiv ℝ (henneberg11Surface lam) p.1 (tangentSpaceCastModel 𝓘(ℝ, ℝ²) p u),
        fderiv ℝ (henneberg11Surface lam) p.1 (tangentSpaceCastModel 𝓘(ℝ, ℝ²) p v)⟫ := by
  rw [Complex.conformalIsothermalMetric_inner]
  have hp_mem : p.1 ∈ henneberg11RegOpen := by
    rw [henneberg11RegOpen_eq_conformalMetricOpenR2]
    exact p.2
  have hsq : henneberg11MetricFactorSqrt lam (Complex.orthonormalBasisOneI.repr.symm p.1) ^ 2 =
      henneberg11MetricFactorE lam p.1 := by
    rw [← Complex.conformalMetricToR2_apply, conformalMetricToR2_henneberg11MetricFactorSqrt]
  rw [hsq]
  exact (henneberg11_pullbackMetric_eq lam hp_mem.1 _ _).symm

end InducedMetric

/-! ### Harmonicity of `log |f|^2` and Laplacian of `log P` -/

section LaplacianComputations

private theorem laplacian_log_norm_sq_eq_zero_of_differentiableOn {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {z : ℂ} (hz : z ∈ U) (hFz : F z ≠ 0) :
    Δ (fun w : ℂ ↦ Real.log (‖F w‖ ^ 2)) z = 0 := by
  let c : ℂ := (F z)⁻¹
  let G : ℂ → ℂ := fun w ↦ c * F w
  let H : ℂ → ℂ := fun w ↦ Complex.log (G w)
  have hF_an : AnalyticAt ℂ F z := hF.analyticAt (hU.mem_nhds hz)
  have hG_an : AnalyticAt ℂ G z := (analyticAt_const).mul hF_an
  have hG_cont : ContinuousAt G z := hG_an.continuousAt
  have hGz : G z = 1 := inv_mul_cancel₀ hFz
  have hG_slit : ∀ᶠ w in 𝓝 z, G w ∈ Complex.slitPlane := by
    refine hG_cont.preimage_mem_nhds ?_
    rw [hGz]
    exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have hF_ne : ∀ᶠ w in 𝓝 z, F w ≠ 0 :=
    hF_an.continuousAt.eventually_ne hFz
  have hlog_an : AnalyticAt ℂ Complex.log (G z) := by
    have hdiff_slit : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
      fun _ hw ↦ (Complex.differentiableAt_log hw).differentiableWithinAt
    refine hdiff_slit.analyticAt ?_
    rw [hGz]
    exact Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have hH_an : AnalyticAt ℂ H z := hlog_an.comp hG_an
  have hH_diff_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ H w := by
    filter_upwards [hG_slit, hF_an.eventually_analyticAt] with w hw_slit hw_an
    exact (Complex.differentiableAt_log hw_slit).comp w
      ((differentiableAt_const c).mul hw_an.differentiableAt)
  have hdH_an : AnalyticAt ℂ (deriv H) z := hH_an.deriv
  have hdH_diff : DifferentiableAt ℂ (deriv H) z := hdH_an.differentiableAt
  have hlog_eq : (fun w : ℂ ↦ (Real.log (‖F w‖ ^ 2) : ℂ)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (Real.log (‖F z‖ ^ 2) : ℂ) + H w + star (H w) := by
    filter_upwards [hF_ne] with w hw
    have hc0 : c ≠ 0 := inv_ne_zero hFz
    have hGw0 : G w ≠ 0 := mul_ne_zero hc0 hw
    have hnorm : ‖F w‖ ^ 2 = ‖F z‖ ^ 2 * ‖G w‖ ^ 2 := by
      simp only [G, c, norm_mul, norm_inv]
      field_simp [norm_ne_zero_iff.mpr hFz]
    have h1 : Real.log (‖F w‖ ^ 2) = Real.log (‖F z‖ ^ 2) + Real.log (‖G w‖ ^ 2) := by
      rw [hnorm, Real.log_mul (pow_pos (norm_pos_iff.mpr hFz) 2).ne'
        (pow_pos (norm_pos_iff.mpr hGw0) 2).ne']
    have h2 : (H w + star (H w)) = (Real.log (‖G w‖ ^ 2) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj, Complex.log_re]
      have hsq : (Real.log (‖G w‖ ^ 2) : ℂ) = ((2 : ℝ) * Real.log ‖G w‖ : ℂ) := by
        rw [Real.log_pow]; push_cast; ring
      rw [hsq]
      push_cast
      rfl
    rw [h1]
    push_cast
    rw [← h2]
    ring
  have hbar_ev : Complex.planarWirtingerDerivBar (fun w : ℂ ↦ (Real.log (‖F w‖ ^ 2) : ℂ)) =ᶠ[𝓝 z]
      fun w : ℂ ↦ star (deriv H w) := by
    filter_upwards [hlog_eq.eventuallyEq_nhds, hH_diff_ev] with w hw_eq hw_diff
    rw [hw_eq.planarWirtingerDerivBar]
    have h1 : DifferentiableAt ℝ (fun u : ℂ ↦ (Real.log (‖F z‖ ^ 2) : ℂ) + H u) w :=
      (differentiableAt_const _).add (hw_diff.restrictScalars ℝ)
    have h2 : DifferentiableAt ℝ (fun u : ℂ ↦ star (H u)) w :=
      Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp w
        (hw_diff.restrictScalars ℝ)
    have hadd_f : (fun u : ℂ ↦ (Real.log (‖F z‖ ^ 2) : ℂ) + H u + star (H u)) =
        fun u : ℂ ↦ ((Real.log (‖F z‖ ^ 2) : ℂ) + H u) + star (H u) := rfl
    rw [hadd_f, Complex.planarWirtingerDerivBar_add h1 h2]
    have hc_diff : DifferentiableAt ℝ (fun _ : ℂ ↦ (Real.log (‖F z‖ ^ 2) : ℂ)) w :=
      differentiableAt_const _
    rw [Complex.planarWirtingerDerivBar_add hc_diff (hw_diff.restrictScalars ℝ),
      Complex.planarWirtingerDerivBar_const,
      Complex.planarWirtingerDerivBar_of_differentiableAt hw_diff,
      Complex.planarWirtingerDerivBar_star_comp (hw_diff.restrictScalars ℝ),
      Complex.planarWirtingerDeriv_of_differentiableAt hw_diff]
    simp
  have hcd_phi : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log (‖F w‖ ^ 2)) z := by
    have hF_cd : ContDiffAt ℝ 2 F z := (hF_an.contDiffAt (n := 2)).restrict_scalars ℝ
    have hsq_pos : ‖F z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hFz)
    exact (Real.contDiffAt_log.mpr hsq_pos).comp z (hF_cd.norm_sq ℂ)
  have h4 := Complex.four_mul_planarWirtingerDeriv_ofReal_laplacian hcd_phi
  have hzero : Complex.planarWirtingerDeriv
      (Complex.planarWirtingerDerivBar (fun w : ℂ ↦ (Real.log (‖F w‖ ^ 2) : ℂ))) z = 0 := by
    rw [hbar_ev.planarWirtingerDeriv,
      Complex.planarWirtingerDeriv_star_comp (hdH_diff.restrictScalars ℝ),
      Complex.planarWirtingerDerivBar_of_differentiableAt hdH_diff]
    simp
  rw [hzero, mul_zero] at h4
  exact Complex.ofReal_eq_zero.mp h4.symm

/-- Harmonicity of `log |f(ω)|^2` on the regular locus `henneberg11RegOpen`
(`Henneberg_arXiv_corrected.tex`, lines 668–669). -/
theorem euclidLaplacian2D_log_henneberg11_f_sq_eq_zero {p : ℝ²} (hp : p ∈ henneberg11RegOpen) :
    TauCeti.Manifold.euclidLaplacian2D
      (fun q : ℝ² ↦ Real.log (‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2)) p = 0 := by
  set w : ℂ := r2ToComplex p
  have hp_repr : p = Complex.orthonormalBasisOneI.repr w := by
    dsimp only [w]
    rw [r2ToComplex_eq_repr_symm]
    exact (Complex.orthonormalBasisOneI.repr.apply_symm_apply p).symm
  have hw : w ∈ ({z : ℂ | z ≠ 0} : Set ℂ) := hp.1
  have hfw : 2 * (1 - w ^ (-4 : ℤ)) ≠ 0 :=
    henneberg11_f_ne_zero_of_mem (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr hp)
  have heq : (fun q : ℝ² ↦ Real.log (‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2)) =
      fun q : ℝ² ↦ Real.log (‖2 * (1 -
        (Complex.orthonormalBasisOneI.repr.symm q) ^ (-4 : ℤ))‖ ^ 2) := by
    ext q
    rw [r2ToComplex_eq_repr_symm]
  rw [heq, hp_repr, Complex.euclidLaplacian2D_comp_repr_symm
    (fun z : ℂ ↦ Real.log (‖2 * (1 - z ^ (-4 : ℤ))‖ ^ 2)) w]
  exact laplacian_log_norm_sq_eq_zero_of_differentiableOn
    isOpen_compl_singleton differentiableOn_henneberg11_f hw hfw

private def coordProjCLM (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q : ℝ² ↦ q i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma hasFDerivAt_coordProjCLM (i : Fin 2) (q : ℝ²) :
    HasFDerivAt (fun x : ℝ² ↦ x i) (coordProjCLM i) q :=
  (coordProjCLM i).hasFDerivAt

private lemma coordProjCLM_single_self (i : Fin 2) :
    coordProjCLM i (EuclideanSpace.single i 1) = 1 := by
  change (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1
  simp [EuclideanSpace.single]

private lemma coordProjCLM_single_ne {i j : Fin 2} (hij : j ≠ i) :
    coordProjCLM i (EuclideanSpace.single j 1) = 0 := by
  change (EuclideanSpace.single j (1 : ℝ)).ofLp i = 0
  simp [EuclideanSpace.single, hij.symm]

private lemma norm_sq_r2ToComplex_eq (q : ℝ²) :
    ‖r2ToComplex q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [r2ToComplex_def]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma curvaturePolyP_r2_eq (lam : ℂ) (q : ℝ²) :
    curvaturePolyP lam ‖r2ToComplex q‖ =
      1 + 2 * curvatureCoeffA lam * (q 0 ^ 2 + q 1 ^ 2) +
        curvatureCoeffB lam * (q 0 ^ 2 + q 1 ^ 2) ^ 2 := by
  have h4 : ‖r2ToComplex q‖ ^ 4 = (q 0 ^ 2 + q 1 ^ 2) ^ 2 := by
    rw [show ‖r2ToComplex q‖ ^ 4 = (‖r2ToComplex q‖ ^ 2) ^ 2 by ring, norm_sq_r2ToComplex_eq]
  rw [curvaturePolyP, norm_sq_r2ToComplex_eq, h4]

private lemma hasFDerivAt_curvaturePolyP_r2 (lam : ℂ) (q : ℝ²) :
    HasFDerivAt (fun x : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex x‖)
      ((4 * (curvatureCoeffA lam + curvatureCoeffB lam * (q 0 ^ 2 + q 1 ^ 2)) * q 0) •
          coordProjCLM 0 +
        (4 * (curvatureCoeffA lam + curvatureCoeffB lam * (q 0 ^ 2 + q 1 ^ 2)) * q 1) •
          coordProjCLM 1) q := by
  have heq : (fun x : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex x‖) =
      fun x : ℝ² ↦ 1 + 2 * curvatureCoeffA lam * (x 0 ^ 2 + x 1 ^ 2) +
        curvatureCoeffB lam * (x 0 ^ 2 + x 1 ^ 2) ^ 2 :=
    funext (curvaturePolyP_r2_eq lam)
  rw [heq]
  have h0 := hasFDerivAt_coordProjCLM 0 q
  have h1 := hasFDerivAt_coordProjCLM 1 q
  have hr2 : HasFDerivAt (fun x : ℝ² ↦ x 0 ^ 2 + x 1 ^ 2)
      ((2 * q 0) • coordProjCLM 0 + (2 * q 1) • coordProjCLM 1) q := by
    have h0sq := h0.pow 2
    have h1sq := h1.pow 2
    convert h0sq.add h1sq using 1
    ext v; simp [mul_assoc]
  have hr4 : HasFDerivAt (fun x : ℝ² ↦ (x 0 ^ 2 + x 1 ^ 2) ^ 2)
      ((2 * (q 0 ^ 2 + q 1 ^ 2)) •
        ((2 * q 0) • coordProjCLM 0 + (2 * q 1) • coordProjCLM 1)) q := by
    convert hr2.pow 2 using 1
    ext v; simp [pow_one]; ring
  have hmain := ((hasFDerivAt_const (1 : ℝ) q).add (hr2.const_mul (2 * curvatureCoeffA lam))).add
    (hr4.const_mul (curvatureCoeffB lam))
  convert hmain using 1
  ext v
  simp [coordProjCLM]
  ring

private lemma euclidLaplacian2D_curvaturePolyP (lam : ℂ) (p : ℝ²) :
    TauCeti.Manifold.euclidLaplacian2D
        (fun q : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex q‖) p =
      8 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖r2ToComplex p‖ ^ 2) := by
  have hcd : ContDiffAt ℝ 2 (fun q : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex q‖) p :=
    (contDiff_curvaturePolyP_r2 lam).contDiffAt.of_le (by simp)
  rw [TauCeti.Manifold.euclidLaplacian2D_eq_fderiv_sum hcd]
  have hf0 : (fun z : ℝ² ↦
      fderiv ℝ (fun x : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex x‖) z
        (EuclideanSpace.single 0 1)) =
      fun z : ℝ² ↦
        4 * curvatureCoeffA lam * z 0 +
          4 * curvatureCoeffB lam * (z 0 ^ 3 + z 0 * z 1 ^ 2) := by
    ext z
    rw [(hasFDerivAt_curvaturePolyP_r2 lam z).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      coordProjCLM_single_self, coordProjCLM_single_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_one, mul_zero, add_zero]
    ring
  have hf1 : (fun z : ℝ² ↦
      fderiv ℝ (fun x : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex x‖) z
        (EuclideanSpace.single 1 1)) =
      fun z : ℝ² ↦
        4 * curvatureCoeffA lam * z 1 +
          4 * curvatureCoeffB lam * (z 0 ^ 2 * z 1 + z 1 ^ 3) := by
    ext z
    rw [(hasFDerivAt_curvaturePolyP_r2 lam z).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      coordProjCLM_single_self, coordProjCLM_single_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_one, mul_zero, zero_add]
    ring
  have h0 := hasFDerivAt_coordProjCLM 0 p
  have h1 := hasFDerivAt_coordProjCLM 1 p
  have hd0 : HasFDerivAt
      (fun z : ℝ² ↦ 4 * curvatureCoeffA lam * z 0 +
        4 * curvatureCoeffB lam * (z 0 ^ 3 + z 0 * z 1 ^ 2))
      ((4 * curvatureCoeffA lam + 4 * curvatureCoeffB lam * (3 * p 0 ^ 2 + p 1 ^ 2)) •
          coordProjCLM 0 +
        (8 * curvatureCoeffB lam * p 0 * p 1) • coordProjCLM 1) p := by
    have h0_3 : HasFDerivAt (fun z : ℝ² ↦ z 0 ^ 3) ((3 * p 0 ^ 2) • coordProjCLM 0) p := by
      convert h0.pow 3 using 1
      ext v; simp [coordProjCLM]
    have h01_2 : HasFDerivAt (fun z : ℝ² ↦ z 0 * z 1 ^ 2)
        ((p 1 ^ 2) • coordProjCLM 0 + (2 * p 0 * p 1) • coordProjCLM 1) p := by
      convert h0.mul (h1.pow 2) using 1
      ext v; simp [coordProjCLM]; ring
    convert (h0.const_mul (4 * curvatureCoeffA lam)).add
      ((h0_3.add h01_2).const_mul (4 * curvatureCoeffB lam)) using 1
    ext v; simp [coordProjCLM]; ring
  have hd1 : HasFDerivAt
      (fun z : ℝ² ↦ 4 * curvatureCoeffA lam * z 1 +
        4 * curvatureCoeffB lam * (z 0 ^ 2 * z 1 + z 1 ^ 3))
      ((8 * curvatureCoeffB lam * p 0 * p 1) • coordProjCLM 0 +
        (4 * curvatureCoeffA lam + 4 * curvatureCoeffB lam * (p 0 ^ 2 + 3 * p 1 ^ 2)) •
          coordProjCLM 1) p := by
    have h1_3 : HasFDerivAt (fun z : ℝ² ↦ z 1 ^ 3) ((3 * p 1 ^ 2) • coordProjCLM 1) p := by
      convert h1.pow 3 using 1
      ext v; simp [coordProjCLM]
    have h0_21 : HasFDerivAt (fun z : ℝ² ↦ z 0 ^ 2 * z 1)
        ((2 * p 0 * p 1) • coordProjCLM 0 + (p 0 ^ 2) • coordProjCLM 1) p := by
      convert (h0.pow 2).mul h1 using 1
      ext v; simp [coordProjCLM]; ring
    convert (h1.const_mul (4 * curvatureCoeffA lam)).add
      ((h0_21.add h1_3).const_mul (4 * curvatureCoeffB lam)) using 1
    ext v; simp [coordProjCLM]; ring
  rw [hf0, hf1, hd0.fderiv, hd1.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coordProjCLM_single_self, coordProjCLM_single_ne (by decide : (0 : Fin 2) ≠ 1),
    coordProjCLM_single_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, zero_add]
  rw [norm_sq_r2ToComplex_eq]
  ring

/-- Exact Laplacian formula `Δ log P(|ω|) = 8 (a + 2 b r^2 + a b r^4) / P(r)^2`
(`Henneberg_arXiv_corrected.tex`, line 674). -/
theorem euclidLaplacian2D_log_curvaturePolyP (lam : ℂ) (p : ℝ²) :
    TauCeti.Manifold.euclidLaplacian2D
        (fun q : ℝ² ↦ Real.log (curvaturePolyP lam ‖r2ToComplex q‖)) p =
      8 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖r2ToComplex p‖ ^ 2 +
          curvatureCoeffA lam * curvatureCoeffB lam * ‖r2ToComplex p‖ ^ 4) /
        curvaturePolyP lam ‖r2ToComplex p‖ ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (fun q : ℝ² ↦ curvaturePolyP lam ‖r2ToComplex q‖) p :=
    (contDiff_curvaturePolyP_r2 lam).contDiffAt.of_le (by simp)
  have hpos : 0 < curvaturePolyP lam ‖r2ToComplex p‖ := curvaturePolyP_pos lam _
  rw [TauCeti.Manifold.euclidLaplacian2D_log hcd hpos, euclidLaplacian2D_curvaturePolyP,
    (hasFDerivAt_curvaturePolyP_r2 lam p).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    coordProjCLM_single_self, coordProjCLM_single_ne (by decide : (0 : Fin 2) ≠ 1),
    coordProjCLM_single_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, zero_add]
  have hr4 : ‖r2ToComplex p‖ ^ 4 = (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
    rw [show ‖r2ToComplex p‖ ^ 4 = (‖r2ToComplex p‖ ^ 2) ^ 2 by ring, norm_sq_r2ToComplex_eq]
  rw [curvaturePolyP, norm_sq_r2ToComplex_eq, hr4]
  ring

end LaplacianComputations

/-! ### Proposition 3.4: Exact Gaussian curvature and strict negativity -/

section GaussianCurvature

private lemma euclidLaplacian2D_congr {φ₁ φ₂ : ℝ² → ℝ} {p : ℝ²} (h : φ₁ =ᶠ[𝓝 p] φ₂) :
    TauCeti.Manifold.euclidLaplacian2D φ₁ p = TauCeti.Manifold.euclidLaplacian2D φ₂ p := by
  simp only [TauCeti.Manifold.euclidLaplacian2D_def]
  have h2 := (h.iteratedFDeriv ℝ 2).eq_of_nhds
  rw [h2]

private lemma euclidLaplacian2D_add {φ₁ φ₂ : ℝ² → ℝ} {p : ℝ²}
    (h₁ : ContDiffAt ℝ 2 φ₁ p) (h₂ : ContDiffAt ℝ 2 φ₂ p) :
    TauCeti.Manifold.euclidLaplacian2D (fun q ↦ φ₁ q + φ₂ q) p =
      TauCeti.Manifold.euclidLaplacian2D φ₁ p + TauCeti.Manifold.euclidLaplacian2D φ₂ p := by
  have hsum : ContDiffAt ℝ 2 (fun q ↦ φ₁ q + φ₂ q) p := h₁.add h₂
  rw [TauCeti.Manifold.euclidLaplacian2D_eq_fderiv_sum hsum,
    TauCeti.Manifold.euclidLaplacian2D_eq_fderiv_sum h₁,
    TauCeti.Manifold.euclidLaplacian2D_eq_fderiv_sum h₂]
  have hd1 : DifferentiableAt ℝ (fderiv ℝ φ₁) p :=
    (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ₂) p :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff_ev : ∀ᶠ q in 𝓝 p,
      fderiv ℝ (fun x ↦ φ₁ x + φ₂ x) q = fderiv ℝ φ₁ q + fderiv ℝ φ₂ q := by
    filter_upwards [(h₁.eventually (by norm_num)), (h₂.eventually (by norm_num))] with q hq1 hq2
    exact fderiv_add (hq1.differentiableAt (by norm_num)) (hq2.differentiableAt (by norm_num))
  have happly (v : ℝ²) :
      (fun q : ℝ² ↦ fderiv ℝ (fun x ↦ φ₁ x + φ₂ x) q v) =ᶠ[𝓝 p]
        fun q : ℝ² ↦ fderiv ℝ φ₁ q v + fderiv ℝ φ₂ q v := by
    filter_upwards [hdiff_ev] with q hq
    simp [hq]
  have hd1v (v : ℝ²) : DifferentiableAt ℝ (fun q : ℝ² ↦ fderiv ℝ φ₁ q v) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp p hd1
  have hd2v (v : ℝ²) : DifferentiableAt ℝ (fun q : ℝ² ↦ fderiv ℝ φ₂ q v) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp p hd2
  have hf0 : fderiv ℝ (fun q ↦ fderiv ℝ (fun x ↦ φ₁ x + φ₂ x) q (EuclideanSpace.single 0 1)) p =
      fderiv ℝ (fun q ↦ fderiv ℝ φ₁ q (EuclideanSpace.single 0 1)) p +
        fderiv ℝ (fun q ↦ fderiv ℝ φ₂ q (EuclideanSpace.single 0 1)) p := by
    rw [(happly (EuclideanSpace.single 0 1)).fderiv_eq]
    exact fderiv_add (hd1v _) (hd2v _)
  have hf1 : fderiv ℝ (fun q ↦ fderiv ℝ (fun x ↦ φ₁ x + φ₂ x) q (EuclideanSpace.single 1 1)) p =
      fderiv ℝ (fun q ↦ fderiv ℝ φ₁ q (EuclideanSpace.single 1 1)) p +
        fderiv ℝ (fun q ↦ fderiv ℝ φ₂ q (EuclideanSpace.single 1 1)) p := by
    rw [(happly (EuclideanSpace.single 1 1)).fderiv_eq]
    exact fderiv_add (hd1v _) (hd2v _)
  rw [hf0, hf1]
  simp only [add_apply]
  ring

private lemma euclidLaplacian2D_log_metricFactorE_eq (lam : ℂ) {p : ℝ²}
    (hp : p ∈ henneberg11RegOpen) :
    TauCeti.Manifold.euclidLaplacian2D
        (fun q : ℝ² ↦ Real.log (henneberg11MetricFactorE lam q)) p =
      TauCeti.Manifold.euclidLaplacian2D
        (fun q : ℝ² ↦ Real.log (curvaturePolyP lam ‖r2ToComplex q‖)) p := by
  have hlog_ev : (fun q : ℝ² ↦ Real.log (henneberg11MetricFactorE lam q)) =ᶠ[𝓝 p]
      fun q : ℝ² ↦
        (Real.log (1 / 4 : ℝ) +
          Real.log (‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2)) +
          Real.log (curvaturePolyP lam ‖r2ToComplex q‖) := by
    filter_upwards [henneberg11RegOpen.isOpen.mem_nhds hp] with q hq
    have hfq : ‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (henneberg11_f_ne_zero_of_mem (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr hq)))
    have hPq : curvaturePolyP lam ‖r2ToComplex q‖ ≠ 0 := (curvaturePolyP_pos lam _).ne'
    have hprod : (1 / 4 : ℝ) * ‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) hfq
    rw [henneberg11MetricFactorE, Real.log_mul hprod hPq, Real.log_mul (by norm_num) hfq]
  have hcd_f : ContDiffAt ℝ 2
      (fun q : ℝ² ↦ Real.log (‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2)) p := by
    have heq : (fun q : ℝ² ↦ ‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2) =
        (fun w : ℂ ↦ ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2) ∘ r2ToComplex := rfl
    have hr2_cd : ContDiff ℝ ∞ r2ToComplex := by
      have : r2ToComplex = fun q : ℝ² ↦ Complex.orthonormalBasisOneI.repr.symm q :=
        funext r2ToComplex_eq_repr_symm
      rw [this]
      exact Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff
    have hf_cd : ContDiffAt ℝ 2 (fun q : ℝ² ↦ ‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2) p := by
      rw [heq]
      have hsub : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2) (r2ToComplex p) :=
        ((contDiffOn_henneberg11_f_norm_sq _
          (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr hp)).contDiffAt
          (henneberg11RegOpenC.isOpen.mem_nhds
            (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr hp))).of_le (by norm_num)
      exact hsub.comp p (hr2_cd.contDiffAt.of_le (by norm_num))
    have hf_ne : ‖2 * (1 - r2ToComplex p ^ (-4 : ℤ))‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (henneberg11_f_ne_zero_of_mem (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr hp)))
    exact (Real.contDiffAt_log.mpr hf_ne).comp p hf_cd
  have hcd_P : ContDiffAt ℝ 2
      (fun q : ℝ² ↦ Real.log (curvaturePolyP lam ‖r2ToComplex q‖)) p :=
    (Real.contDiffAt_log.mpr (curvaturePolyP_pos lam _).ne').comp p
      ((contDiff_curvaturePolyP_r2 lam).contDiffAt.of_le (by norm_num))
  have hcd_cf : ContDiffAt ℝ 2
      (fun q : ℝ² ↦ Real.log (1 / 4 : ℝ) +
        Real.log (‖2 * (1 - r2ToComplex q ^ (-4 : ℤ))‖ ^ 2)) p :=
    contDiffAt_const.add hcd_f
  rw [euclidLaplacian2D_congr hlog_ev, euclidLaplacian2D_add hcd_cf hcd_P,
    euclidLaplacian2D_add contDiffAt_const hcd_f, TauCeti.Manifold.euclidLaplacian2D_const,
    euclidLaplacian2D_log_henneberg11_f_sq_eq_zero hp, zero_add, zero_add]

/-- Sectional curvature formula `K = -(2E)⁻¹ Δ log P` (`Henneberg_arXiv_corrected.tex`,
line 671). -/
theorem henneberg11_sectionalCurvature_eq_laplacian_log_P (lam : ℂ) (p : henneberg11RegOpen)
    (u v : TangentSpace 𝓘(ℝ, ℝ²) p) (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : Bundle.RiemannianBundle (fun y : henneberg11RegOpen ↦ TangentSpace 𝓘(ℝ, ℝ²) y) :=
      { g := (TauCeti.Manifold.isothermalMetric henneberg11RegOpen
          (henneberg11MetricFactorE lam) (contDiffOn_henneberg11MetricFactorE lam)
          (fun _ hq ↦ henneberg11MetricFactorE_pos lam hq)).toRiemannianMetric };
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ²) henneberg11RegOpen).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ²)) p u v) =
      -(2 * henneberg11MetricFactorE lam p.1)⁻¹ *
        TauCeti.Manifold.euclidLaplacian2D
          (fun q : ℝ² ↦ Real.log (curvaturePolyP lam ‖r2ToComplex q‖)) p.1 := by
  rw [TauCeti.Manifold.sectionalCurvature_isothermalMetric
      henneberg11RegOpen (henneberg11MetricFactorE lam)
      (contDiffOn_henneberg11MetricFactorE lam)
      (fun _ hq ↦ henneberg11MetricFactorE_pos lam hq) p u v huv,
    euclidLaplacian2D_log_metricFactorE_eq lam p.2]

/-- **Proposition 3.4 (Gaussian curvature of $\mathcal{H}_{(1,1)}$).** At every regular point
`p ∈ henneberg11RegOpen`, the Levi-Civita sectional curvature (Gaussian curvature) of the
induced isothermal metric equals
`-(16 * (a + 2 b r^2 + a b r^4)) / (|f(ω)|^2 * P(r)^3)`
(`Henneberg_arXiv_corrected.tex`, lines 655–659). -/
theorem henneberg11_gaussianCurvature_eq (lam : ℂ) (p : henneberg11RegOpen)
    (u v : TangentSpace 𝓘(ℝ, ℝ²) p) (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : Bundle.RiemannianBundle (fun y : henneberg11RegOpen ↦ TangentSpace 𝓘(ℝ, ℝ²) y) :=
      { g := (TauCeti.Manifold.isothermalMetric henneberg11RegOpen
          (henneberg11MetricFactorE lam) (contDiffOn_henneberg11MetricFactorE lam)
          (fun _ hq ↦ henneberg11MetricFactorE_pos lam hq)).toRiemannianMetric };
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ²) henneberg11RegOpen).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ²)) p u v) =
      -(16 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 2 +
          curvatureCoeffA lam * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 4)) /
        (‖2 * (1 - r2ToComplex p.1 ^ (-4 : ℤ))‖ ^ 2 *
          curvaturePolyP lam ‖r2ToComplex p.1‖ ^ 3) := by
  rw [henneberg11_sectionalCurvature_eq_laplacian_log_P lam p u v huv,
    euclidLaplacian2D_log_curvaturePolyP lam p.1, henneberg11MetricFactorE]
  have hf : ‖2 * (1 - r2ToComplex p.1 ^ (-4 : ℤ))‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (henneberg11_f_ne_zero_of_mem (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr p.2)))
  have hP : curvaturePolyP lam ‖r2ToComplex p.1‖ ≠ 0 := (curvaturePolyP_pos lam _).ne'
  field_simp [hf, hP]
  ring

private lemma linearIndependent_euclid2_single :
    LinearIndependent ℝ
      ![(EuclideanSpace.single 0 1 : ℝ²),
        (EuclideanSpace.single 1 1 : ℝ²)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun t : ℝ² ↦ t.ofLp 0) hg
  have h1 := congrArg (fun t : ℝ² ↦ t.ofLp 1) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, zero_add,
    PiLp.zero_apply] at h0 h1
  fin_cases i <;> assumption

/-- Proposition 3.4 Gaussian curvature identity via `Complex.conformalGaussCurvature` for
`henneberg11MetricFactorSqrt lam` on `henneberg11RegOpenC`. -/
theorem henneberg11_conformalGaussCurvature_eq (lam : ℂ) {w : ℂ}
    (hw : w ∈ henneberg11RegOpenC) :
    Complex.conformalGaussCurvature (henneberg11MetricFactorSqrt lam) w =
      -(16 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖w‖ ^ 2 +
          curvatureCoeffA lam * curvatureCoeffB lam * ‖w‖ ^ 4)) /
        (‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2 * curvaturePolyP lam ‖w‖ ^ 3) := by
  let x : Complex.conformalMetricOpenR2 henneberg11RegOpenC :=
    ⟨Complex.orthonormalBasisOneI.repr w, Complex.repr_mem_conformalMetricOpenR2_iff.mpr hw⟩
  let u : TangentSpace 𝓘(ℝ, ℝ²) x := EuclideanSpace.single 0 1
  let v : TangentSpace 𝓘(ℝ, ℝ²) x := EuclideanSpace.single 1 1
  have huv : LinearIndependent ℝ ![u, v] := linearIndependent_euclid2_single
  rw [← Complex.conformalGaussCurvature_eq_sectionalCurvature henneberg11RegOpenC
    (henneberg11MetricFactorSqrt lam) (contDiffOn_henneberg11MetricFactorSqrt lam)
    (fun _ hw' ↦ henneberg11MetricFactorSqrt_pos lam hw') hw u v huv]
  rw [Complex.conformalGaussCurvature_eq_sectionalCurvature henneberg11RegOpenC
    (henneberg11MetricFactorSqrt lam) (contDiffOn_henneberg11MetricFactorSqrt lam)
    (fun _ hw' ↦ henneberg11MetricFactorSqrt_pos lam hw') hw u v huv]
  rw [Complex.conformalGaussCurvature_def]
  have heq : (fun q : ℝ² ↦
      Real.log (henneberg11MetricFactorSqrt lam (Complex.orthonormalBasisOneI.repr.symm q))) =ᶠ[
      𝓝 (Complex.orthonormalBasisOneI.repr w)]
      fun q : ℝ² ↦
        (1 / 2 : ℝ) * Real.log (henneberg11MetricFactorE lam q) := by
    filter_upwards with q
    have hsq : henneberg11MetricFactorSqrt lam (Complex.orthonormalBasisOneI.repr.symm q) ^ 2 =
        henneberg11MetricFactorE lam q := by
      rw [← Complex.conformalMetricToR2_apply, conformalMetricToR2_henneberg11MetricFactorSqrt]
    rw [← hsq, Real.log_pow]
    ring
  have hp_mem : Complex.orthonormalBasisOneI.repr w ∈ henneberg11RegOpen :=
    repr_mem_henneberg11RegOpen_iff.mpr hw
  have hhalf_lap : TauCeti.Manifold.euclidLaplacian2D
      (fun q : ℝ² ↦ (1 / 2 : ℝ) * Real.log (henneberg11MetricFactorE lam q))
      (Complex.orthonormalBasisOneI.repr w) =
      (1 / 2 : ℝ) * TauCeti.Manifold.euclidLaplacian2D
        (fun q : ℝ² ↦ Real.log (henneberg11MetricFactorE lam q))
        (Complex.orthonormalBasisOneI.repr w) := by
    have hcdE : ContDiffAt ℝ 2 (fun q : ℝ² ↦ Real.log (henneberg11MetricFactorE lam q))
        (Complex.orthonormalBasisOneI.repr w) :=
      (Real.contDiffAt_log.mpr (henneberg11MetricFactorE_pos lam hp_mem).ne').comp _
        (((contDiffOn_henneberg11MetricFactorE lam _ hp_mem).contDiffAt
          (henneberg11RegOpen.isOpen.mem_nhds hp_mem)).of_le (by norm_num))
    rw [TauCeti.Manifold.euclidLaplacian2D_eq_laplacian,
      TauCeti.Manifold.euclidLaplacian2D_eq_laplacian]
    exact InnerProductSpace.laplacian_smul (1 / 2 : ℝ) hcdE
  rw [euclidLaplacian2D_congr heq, hhalf_lap, euclidLaplacian2D_log_metricFactorE_eq lam hp_mem,
    euclidLaplacian2D_log_curvaturePolyP, r2ToComplex_repr, sq_henneberg11MetricFactorSqrt]
  have hf : ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (henneberg11_f_ne_zero_of_mem hw))
  have hP : curvaturePolyP lam ‖w‖ ≠ 0 := (curvaturePolyP_pos lam _).ne'
  field_simp [hf, hP]
  ring

/-- Sectional curvature of `Complex.conformalIsothermalMetric` for
`henneberg11MetricFactorSqrt lam` equals the Proposition 3.4 Gaussian curvature formula. -/
theorem henneberg11_conformalIsothermalMetric_sectionalCurvature_eq (lam : ℂ) {w : ℂ}
    (hw : w ∈ henneberg11RegOpenC)
    (u v : TangentSpace 𝓘(ℝ, ℝ²)
      (⟨Complex.orthonormalBasisOneI.repr w,
        Complex.repr_mem_conformalMetricOpenR2_iff.mpr hw⟩ :
        Complex.conformalMetricOpenR2 henneberg11RegOpenC))
    (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : Bundle.RiemannianBundle
        (fun y : Complex.conformalMetricOpenR2 henneberg11RegOpenC ↦ TangentSpace 𝓘(ℝ, ℝ²) y) :=
      { g := (Complex.conformalIsothermalMetric henneberg11RegOpenC
          (henneberg11MetricFactorSqrt lam) (contDiffOn_henneberg11MetricFactorSqrt lam)
          (fun _ hw' ↦ henneberg11MetricFactorSqrt_pos lam hw')).toRiemannianMetric };
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ²)
        (Complex.conformalMetricOpenR2 henneberg11RegOpenC)).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ²))
        ⟨Complex.orthonormalBasisOneI.repr w,
          Complex.repr_mem_conformalMetricOpenR2_iff.mpr hw⟩ u v) =
      -(16 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖w‖ ^ 2 +
          curvatureCoeffA lam * curvatureCoeffB lam * ‖w‖ ^ 4)) /
        (‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2 * curvaturePolyP lam ‖w‖ ^ 3) := by
  rw [Complex.conformalGaussCurvature_eq_sectionalCurvature henneberg11RegOpenC
    (henneberg11MetricFactorSqrt lam) (contDiffOn_henneberg11MetricFactorSqrt lam)
    (fun _ hw' ↦ henneberg11MetricFactorSqrt_pos lam hw') hw u v huv]
  exact henneberg11_conformalGaussCurvature_eq lam hw

/-- **Proposition 3.4 (strict negativity of Gaussian curvature).** At every regular point
`p ∈ henneberg11RegOpen`, the Gaussian curvature of $\mathcal{H}_{(1,1)}$ is strictly negative
(`Henneberg_arXiv_corrected.tex`, line 660). -/
theorem henneberg11_gaussianCurvature_neg (lam : ℂ) (p : henneberg11RegOpen)
    (u v : TangentSpace 𝓘(ℝ, ℝ²) p) (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : Bundle.RiemannianBundle (fun y : henneberg11RegOpen ↦ TangentSpace 𝓘(ℝ, ℝ²) y) :=
      { g := (TauCeti.Manifold.isothermalMetric henneberg11RegOpen
          (henneberg11MetricFactorE lam) (contDiffOn_henneberg11MetricFactorE lam)
          (fun _ hq ↦ henneberg11MetricFactorE_pos lam hq)).toRiemannianMetric };
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ²) henneberg11RegOpen).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ²)) p u v) < 0 := by
  rw [henneberg11_gaussianCurvature_eq lam p u v huv]
  have hnum : 0 < curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 2 +
      curvatureCoeffA lam * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 4 :=
    curvatureNumerator_pos lam _
  have hf : 0 < ‖2 * (1 - r2ToComplex p.1 ^ (-4 : ℤ))‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr
      (henneberg11_f_ne_zero_of_mem (r2ToComplex_mem_henneberg11RegOpenC_iff.mpr p.2))) 2
  have hP : 0 < curvaturePolyP lam ‖r2ToComplex p.1‖ ^ 3 :=
    pow_pos (curvaturePolyP_pos lam _) 3
  have hpos : 0 <
      (16 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 2 +
        curvatureCoeffA lam * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 4)) /
      (‖2 * (1 - r2ToComplex p.1 ^ (-4 : ℤ))‖ ^ 2 * curvaturePolyP lam ‖r2ToComplex p.1‖ ^ 3) :=
    div_pos (mul_pos (by norm_num) hnum) (mul_pos hf hP)
  rw [neg_div]
  linarith

/-- Strict negativity of `Complex.conformalGaussCurvature (henneberg11MetricFactorSqrt lam)` on
`henneberg11RegOpenC`. -/
theorem henneberg11_conformalGaussCurvature_neg (lam : ℂ) {w : ℂ}
    (hw : w ∈ henneberg11RegOpenC) :
    Complex.conformalGaussCurvature (henneberg11MetricFactorSqrt lam) w < 0 := by
  rw [henneberg11_conformalGaussCurvature_eq lam hw]
  have hnum : 0 < curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖w‖ ^ 2 +
      curvatureCoeffA lam * curvatureCoeffB lam * ‖w‖ ^ 4 :=
    curvatureNumerator_pos lam _
  have hf : 0 < ‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (henneberg11_f_ne_zero_of_mem hw)) 2
  have hP : 0 < curvaturePolyP lam ‖w‖ ^ 3 := pow_pos (curvaturePolyP_pos lam _) 3
  have hpos : 0 <
      (16 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖w‖ ^ 2 +
        curvatureCoeffA lam * curvatureCoeffB lam * ‖w‖ ^ 4)) /
      (‖2 * (1 - w ^ (-4 : ℤ))‖ ^ 2 * curvaturePolyP lam ‖w‖ ^ 3) :=
    div_pos (mul_pos (by norm_num) hnum) (mul_pos hf hP)
  rw [neg_div]
  linarith

/-- Non-vacuity witness for Proposition 3.4: for every `lam : ℂ`, `p = !₂[2, 0]` belongs to
`henneberg11RegOpen`, is a minimal immersion point of `henneberg11Surface lam`, has strictly
positive metric factor `E(p) > 0`, and its Gaussian curvature satisfies Proposition 3.4's formula
and strict negativity. -/
theorem exists_henneberg11_gaussianCurvature_witness (lam : ℂ) :
    ∃ (p : henneberg11RegOpen) (u v : TangentSpace 𝓘(ℝ, ℝ²) p),
      p.1 = !₂[2, 0] ∧
      LinearIndependent ℝ ![u, v] ∧
      TauCeti.IsMinimalAt (henneberg11Surface lam) p.1 ∧
      0 < henneberg11MetricFactorE lam p.1 ∧
      (let _ : Bundle.RiemannianBundle (fun y : henneberg11RegOpen ↦ TangentSpace 𝓘(ℝ, ℝ²) y) :=
        { g := (TauCeti.Manifold.isothermalMetric henneberg11RegOpen
            (henneberg11MetricFactorE lam) (contDiffOn_henneberg11MetricFactorE lam)
            (fun _ hq ↦ henneberg11MetricFactorE_pos lam hq)).toRiemannianMetric };
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ²) henneberg11RegOpen).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ²)) p u v =
          -(16 * (curvatureCoeffA lam + 2 * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 2 +
            curvatureCoeffA lam * curvatureCoeffB lam * ‖r2ToComplex p.1‖ ^ 4)) /
            (‖2 * (1 - r2ToComplex p.1 ^ (-4 : ℤ))‖ ^ 2 *
              curvaturePolyP lam ‖r2ToComplex p.1‖ ^ 3) ∧
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℝ²) henneberg11RegOpen).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℝ²)) p u v < 0) := by
  have hw2 : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) = (2 : ℂ) := by
    apply Complex.ext <;> simp [r2ToComplex_def]
  have hp0 : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) ≠ 0 := by rw [hw2]; norm_num
  have hp4 : r2ToComplex (!₂[(2 : ℝ), 0] : ℝ²) ^ 4 ≠ 1 := by rw [hw2]; norm_num
  have hp_mem : (!₂[(2 : ℝ), 0] : ℝ²) ∈ henneberg11RegOpen := ⟨hp0, hp4⟩
  let p : henneberg11RegOpen := ⟨!₂[2, 0], hp_mem⟩
  let u : TangentSpace 𝓘(ℝ, ℝ²) p := EuclideanSpace.single 0 1
  let v : TangentSpace 𝓘(ℝ, ℝ²) p := EuclideanSpace.single 1 1
  have huv : LinearIndependent ℝ ![u, v] := linearIndependent_euclid2_single
  refine ⟨p, u, v, rfl, huv, isMinimalAt_henneberg11Surface lam hp0 hp4,
    henneberg11MetricFactorE_pos lam hp_mem, ?_, ?_⟩
  · exact henneberg11_gaussianCurvature_eq lam p u v huv
  · exact henneberg11_gaussianCurvature_neg lam p u v huv

end GaussianCurvature

end Papers.arxiv_2512_07852
