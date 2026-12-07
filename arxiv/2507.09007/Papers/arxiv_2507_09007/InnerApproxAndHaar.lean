module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2507_09007.CredalAndApproximation
public import Papers.arxiv_2507_09007.ObservedBernsteinVonMises
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Inner Probabilistic Approximation BvM and Right-Haar Posterior Exactness

This module proves the probabilistic Bernstein-von Mises theorems inherited by inner probabilistic
approximations `Q_star` of `possibilisticIMContourOnTT` and identifies the right-Haar Bayesian
posterior in invariant statistical models as an exact inner probabilistic approximation
(`imreview.tex`, `arXiv:2507.09007v2`, Section 4.2):

1. **Multivariate ellipsoidal inner-approximation BvM**: `observedEllipsoid`,
   `inner_approx_ellipsoid_prob_upper_tendsto`, and `inner_approx_ellipsoid_prob_tendsto`.
2. **One-dimensional Kolmogorov CDF BvM**: `inner_approx_real_cdf_tendsto` for symmetric
   two-endpoint boundary mixtures `(1/2) δ_{low} + (1/2) δ_{upp}` integrated against
   `uniformMeasure 0 1`, without a compact tightness hypothesis.
3. **Right-Haar posterior on invariant group models**: `rightHaarPosterior`,
   `isProbabilityMeasure_rightHaarPosterior`, `map_rightHaarPosterior_inv_mul_eq`,
   `possibilisticIMContour_invariant_eq`, `isInnerProbabilisticApprox_rightHaarPosterior`, and the
   concrete Euclidean Gaussian location specialization
   `isInnerProbabilisticApprox_gaussian_location`.

## Main declarations

- `Papers.arxiv_2507_09007.observedEllipsoid`
- `Papers.arxiv_2507_09007.inner_approx_ellipsoid_prob_upper_tendsto`,
  `Papers.arxiv_2507_09007.inner_approx_ellipsoid_prob_tendsto`
- `Papers.arxiv_2507_09007.inner_approx_real_cdf_tendsto`
- `Papers.arxiv_2507_09007.rightHaarPosterior`,
  `Papers.arxiv_2507_09007.isProbabilityMeasure_rightHaarPosterior`,
  `Papers.arxiv_2507_09007.map_rightHaarPosterior_inv_mul_eq`,
  `Papers.arxiv_2507_09007.possibilisticIMContour_invariant_eq`,
  `Papers.arxiv_2507_09007.isInnerProbabilisticApprox_rightHaarPosterior`,
  `Papers.arxiv_2507_09007.isInnerProbabilisticApprox_gaussian_location`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 4.2 (`imreview.tex:689`): `inner_approx_ellipsoid_prob_upper_tendsto`,
  `inner_approx_ellipsoid_prob_tendsto`, `inner_approx_real_cdf_tendsto`,
  `rightHaarPosterior`, `isInnerProbabilisticApprox_rightHaarPosterior`,
  `isInnerProbabilisticApprox_gaussian_location`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Multivariate Ellipsoidal Inner-Approximation Bernstein-von Mises -/

section EllipsoidalInnerApprox

section
variable {Z : Type*} {d : ℕ}

/-- The observed-information confidence ellipsoid around `mleSeq TT p n z` of radius `r`:
`{θ | ‖(CFC.sqrt J_{z^n}) (θ - θ̂_{z^n})‖ ≤ r}`. -/
def observedEllipsoid (obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ)
    (TT : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ)
    (z : Fin n → Z) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ‖(CFC.sqrt (observedFisherMatrix obsInfoOne n (mleSeq TT p n) z)).toEuclideanLin
    (θ - mleSeq TT p n z)‖ ≤ r}

lemma observedEllipsoid_def
    (obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ)
    (TT : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ)
    (z : Fin n → Z) (r : ℝ) :
    observedEllipsoid obsInfoOne TT p n z r =
      {θ | ‖(CFC.sqrt (observedFisherMatrix obsInfoOne n (mleSeq TT p n) z)).toEuclideanLin
        (θ - mleSeq TT p n z)‖ ≤ r} := by rfl

@[simp, grind =]
lemma mem_observedEllipsoid_iff
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ} {n : ℕ}
    {z : Fin n → Z} {r : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ observedEllipsoid obsInfoOne TT p n z r ↔
      ‖(CFC.sqrt (observedFisherMatrix obsInfoOne n (mleSeq TT p n) z)).toEuclideanLin
        (θ - mleSeq TT p n z)‖ ≤ r := by rfl

end

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private lemma gaussianIMContour_local_inv_eq [NeZero d]
    {I₀ : Matrix (Fin d) (Fin d) ℝ} (hI : I₀.PosDef) (n : ℕ)
    (θ₀ Δ θ : EuclideanSpace ℝ (Fin d)) :
    gaussianIMContour (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ) (((n + 1 : ℝ)⁻¹) • I₀⁻¹) θ =
      1 - cdf (chiSquaredMeasure d)
        ⟪(n + 1 : ℝ).sqrt • (θ - θ₀) - Δ,
          I₀.toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ)⟫ := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcov_pos : (((n + 1 : ℝ)⁻¹) • I₀⁻¹).PosDef := hI.inv.smul (inv_pos.mpr hn_pos)
  rw [gaussianIMContour_eq_one_sub_cdf_chiSquared _ hcov_pos]
  congr 2
  have hu : IsUnit I₀.det := isUnit_iff_ne_zero.mpr hI.det_pos.ne'
  have hinv_eq : (((n + 1 : ℝ)⁻¹) • I₀⁻¹)⁻¹ = (n + 1 : ℝ) • I₀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul,
      Matrix.nonsing_inv_mul _ hu]
  have hsmul_lin (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
      (c • I₀).toEuclideanLin v = c • I₀.toEuclideanLin v :=
    PiLp.ext fun a ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hn_sqrt_ne : (n + 1 : ℝ).sqrt ≠ 0 := by positivity
  have hvec : θ - (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ) =
      ((n + 1 : ℝ).sqrt)⁻¹ • ((n + 1 : ℝ).sqrt • (θ - θ₀) - Δ) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hn_sqrt_ne, one_smul]; abel
  rw [mahalanobisForm_def, hinv_eq, hsmul_lin, hvec, map_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right]
  have hcoef : ((n + 1 : ℝ).sqrt)⁻¹ * (n + 1 : ℝ) * ((n + 1 : ℝ).sqrt)⁻¹ = 1 := by
    have hsq : (n + 1 : ℝ).sqrt * (n + 1 : ℝ).sqrt = (n + 1 : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc ((n + 1 : ℝ).sqrt)⁻¹ * (n + 1 : ℝ) * ((n + 1 : ℝ).sqrt)⁻¹
        = (n + 1 : ℝ) * (((n + 1 : ℝ).sqrt)⁻¹ * ((n + 1 : ℝ).sqrt)⁻¹) := by ring
      _ = ((n + 1 : ℝ).sqrt * (n + 1 : ℝ).sqrt) *
            ((n + 1 : ℝ).sqrt * (n + 1 : ℝ).sqrt)⁻¹ := by rw [mul_inv, hsq]
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero hn_sqrt_ne hn_sqrt_ne)
  rw [← mul_assoc, ← mul_assoc, hcoef, one_mul]

private lemma norm_sq_cfc_sqrt_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt A).toEuclideanLin x‖ ^ 2 = ⟪x, A.toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin (𝕜 := ℝ)
    (CFC.sqrt A) (1 : Matrix (Fin d) (Fin d) ℝ) x
  have h1 (y : EuclideanSpace ℝ (Fin d)) :
      (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y = y := by simp
  have hsymm : (CFC.sqrt A)ᴴ = CFC.sqrt A := hA.posDef_cfc_sqrt.isHermitian.eq
  have htr : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm
  have hsq : (CFC.sqrt A)ᴴ * 1 * CFC.sqrt A = A := by
    rw [hsymm, Matrix.mul_one]
    conv_rhs => rw [← hA.posSemidef.sqrt_mul_transpose_sqrt]
    rw [htr]
  simpa only [h1, hsq] using h

private lemma cfc_sqrt_smul {c : ℝ} (hc : 0 < c) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  open scoped Matrix.Norms.L2Operator in
  have hsqrt_psd : (CFC.sqrt A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hb_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Real.sqrt c • CFC.sqrt A :=
    Matrix.nonneg_iff_posSemidef.mpr (hsqrt_psd.smul (Real.sqrt_nonneg c))
  have hmul : (Real.sqrt c • CFC.sqrt A) * (Real.sqrt c • CFC.sqrt A) = c • A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le,
      CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]
  exact CFC.sqrt_unique hmul hb_nn

/-- **Unconditional asymptotic upper bound for inner probabilistic approximations on observed
ellipsoids**: without any tightness assumption, `(Q_star n z).real (observedEllipsoid ... r)`
never exceeds `cdf (chiSquaredMeasure d) (r ^ 2) + ε` with probability tending to `1` for every
radius `r : ℝ` (including `0 < r`). -/
theorem inner_approx_ellipsoid_prob_upper_tendsto
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {Q_star : (n : ℕ) → (Fin (n + 1) → Z) → Measure (EuclideanSpace ℝ (Fin d))}
    (hinner : ∀ n z, IsInnerProbabilisticApprox
      (possibilisticIMContourOnTT TT P p (n + 1)) z (Q_star n z))
    {r : ℝ} {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        cdf (chiSquaredMeasure d) (r ^ 2) + ε ≤
          (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r)})
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  by_cases htop : 1 < cdf (chiSquaredMeasure d) (r ^ 2) + ε
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    symm; rw [measureReal_eq_zero_iff]
    have hemp : {z : Fin (n + 1) → Z | cdf (chiSquaredMeasure d) (r ^ 2) + ε ≤
        (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r)} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      let _ : IsProbabilityMeasure (Q_star n z) := (mem_possibilisticCredalSet_iff.mp
        (isInnerProbabilisticApprox_iff.mp (hinner n z)).1).1
      exact measureReal_le_one.trans_lt htop
    rw [hemp, measure_empty]
  · push Not at htop
    let α : ℝ := 1 - cdf (chiSquaredMeasure d) (r ^ 2) - ε / 2
    have hα_mem : α ∈ Icc (0 : ℝ) 1 := by
      have hcdf_nn := cdf_nonneg (chiSquaredMeasure d) (r ^ 2)
      dsimp only [α]
      exact ⟨by linarith only [htop, hε], by linarith only [hcdf_nn, hε]⟩
    let 𝒰 : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 r
    have h𝒰_comp : IsCompact 𝒰 := isCompact_closedBall 0 r
    have hbvm := possibilistic_bernstein_von_mises_observed hreg
      hθ₀ htwice h𝒰_comp (half_pos hε)
    have hpd := tendsto_prob_observedFisher_posDef hreg hθ₀ htwice
    have hsum : Tendsto (fun n : ℕ ↦
        (iidLaw P (n + 1) θ₀).real {z | ∃ u ∈ 𝒰,
          ε / 2 ≤ |possibilisticIMContourOnTT TT P p (n + 1) z
            (mleSeq TT p (n + 1) z +
              ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
                (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u) -
            stdGaussianIMContour u|} +
        (iidLaw P (n + 1) θ₀).real {z | ¬ (observedFisherMatrix obsInfoOne (n + 1)
          (mleSeq TT p (n + 1)) z).PosDef}) atTop (𝓝 0) := by
      simpa only [add_zero] using hbvm.add hpd
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro z hz
    dsimp only [Set.mem_ofPred_eq] at hz
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or] at hnot
    obtain ⟨hz_bvm, hz_pd⟩ := hnot
    push Not at hz_bvm hz_pd
    let J := observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z
    have hsub : observedEllipsoid obsInfoOne TT p (n + 1) z r ⊆
        imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z := by
      intro θ hθ
      rw [mem_observedEllipsoid_iff] at hθ
      let u : EuclideanSpace ℝ (Fin d) := (CFC.sqrt J).toEuclideanLin (θ - mleSeq TT p (n + 1) z)
      have hu_mem : u ∈ 𝒰 := by simpa only [𝒰, Metric.mem_closedBall, dist_zero_right] using hθ
      have hθ_eq : mleSeq TT p (n + 1) z + ((CFC.sqrt J)⁻¹).toEuclideanLin u = θ := by
        have hlin : ((CFC.sqrt J)⁻¹).toEuclideanLin u = θ - mleSeq TT p (n + 1) z := by
          dsimp only [u, J]
          have hmat : ((CFC.sqrt J)⁻¹ * CFC.sqrt J).toEuclideanLin
              (θ - mleSeq TT p (n + 1) z) = θ - mleSeq TT p (n + 1) z := by
            rw [hz_pd.inv_cfc_sqrt_mul_cfc_sqrt]; simp
          simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
            hmat
        rw [hlin]; abel
      have hu_bvm := hz_bvm u hu_mem
      rw [hθ_eq] at hu_bvm
      have hstd_ge : 1 - cdf (chiSquaredMeasure d) (r ^ 2) ≤ stdGaussianIMContour u := by
        rw [stdGaussianIMContour_eq_one_sub_cdf_chiSquared]
        have hsq : ‖u‖ ^ 2 ≤ r ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg u) hθ 2
        exact sub_le_sub_left (monotone_cdf (chiSquaredMeasure d) hsq) 1
      have hlow : α < possibilisticIMContourOnTT TT P p (n + 1) z θ := by
        have h1 := (abs_lt.mp hu_bvm).1
        dsimp only [α]
        linarith only [h1, hstd_ge]
      exact mem_imConfidenceSet_iff.mpr hlow.le
    let _ : IsProbabilityMeasure (Q_star n z) := (mem_possibilisticCredalSet_iff.mp
      (isInnerProbabilisticApprox_iff.mp (hinner n z)).1).1
    have hq_le : (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r) ≤ 1 - α :=
      (measureReal_mono hsub).trans_eq ((isInnerProbabilisticApprox_iff.mp (hinner n z)).2 α hα_mem)
    dsimp only [α] at hq_le
    linarith only [hq_le, hz, hε]

/-- **Inner probabilistic approximation Bernstein-von Mises on observed ellipsoids**: under
`IsRegularIIDModel`, `HasTwiceDiffLikelihood` at `θ₀ ∈ TT`, and compact contour tightness on `𝒯 ⊆
TT`, every sequence of inner probabilistic approximations `Q_star n z` assigns mass converging in
probability to `cdf (chiSquaredMeasure d) (r ^ 2)` to `observedEllipsoid ... r`. -/
theorem inner_approx_ellipsoid_prob_tendsto
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) [NeZero d]
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {𝒯 : Set (EuclideanSpace ℝ (Fin d))} (h𝒯_comp : IsCompact 𝒯) (h𝒯_sub : 𝒯 ⊆ TT)
    (htight : ∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        ¬ (imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z ⊆ 𝒯)}) atTop (𝓝 0))
    {Q_star : (n : ℕ) → (Fin (n + 1) → Z) → Measure (EuclideanSpace ℝ (Fin d))}
    (hinner : ∀ n z, IsInnerProbabilisticApprox
      (possibilisticIMContourOnTT TT P p (n + 1)) z (Q_star n z))
    {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        ε ≤ |(Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r) -
          cdf (chiSquaredMeasure d) (r ^ 2)|}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  have hupp := inner_approx_ellipsoid_prob_upper_tendsto hreg
    hθ₀ htwice (r := r) hinner hε
  suffices hlow : Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r) ≤
          cdf (chiSquaredMeasure d) (r ^ 2) - ε}) atTop (𝓝 0) by
    have hsum : Tendsto (fun n : ℕ ↦
        (iidLaw P (n + 1) θ₀).real {z | cdf (chiSquaredMeasure d) (r ^ 2) + ε ≤
          (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r)} +
        (iidLaw P (n + 1) θ₀).real {z |
          (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r) ≤
            cdf (chiSquaredMeasure d) (r ^ 2) - ε}) atTop (𝓝 0) := by
      simpa only [add_zero] using hupp.add hlow
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    intro z hz
    simp only [mem_union, Set.mem_ofPred_eq] at hz ⊢
    rcases le_abs.mp hz with h1 | h1
    · exact Or.inl (by linarith only [h1])
    · exact Or.inr (by linarith only [h1])
  by_cases hbot : cdf (chiSquaredMeasure d) (r ^ 2) < ε
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    symm; rw [measureReal_eq_zero_iff]
    have hemp : {z : Fin (n + 1) → Z |
        (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r) ≤
          cdf (chiSquaredMeasure d) (r ^ 2) - ε} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (lt_of_lt_of_le (by linarith only [hbot]) measureReal_nonneg)
    rw [hemp, measure_empty]
  · push Not at hbot
    let α : ℝ := 1 - cdf (chiSquaredMeasure d) (r ^ 2) + ε / 2
    have hα_Ioo : α ∈ Ioo (0 : ℝ) 1 := by
      have hcdf1 := cdf_le_one (chiSquaredMeasure d) (r ^ 2)
      dsimp only [α]
      exact ⟨by linarith only [hcdf1, hε], by linarith only [hbot, hε]⟩
    have hα_Icc : α ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hα_Ioo
    obtain ⟨δ_cdf, hδ_cdf_pos, hδ_cdf⟩ :=
      Metric.uniformContinuous_iff.mp (uniformContinuous_one_sub_cdf_chiSquared d)
        (ε / 4) (by positivity)
    let η_r : ℝ := min (r / 2) (δ_cdf / (4 * r))
    have hη_r_pos : 0 < η_r := lt_min (half_pos hr) (by positivity)
    let C_sqrtI₀ : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))‖ + 1
    have hC_sqrtI₀_pos : 0 < C_sqrtI₀ := by positivity
    let η_mat : ℝ := min 1 (η_r / (2 * (r + 1)))
    have hη_mat_pos : 0 < η_mat := lt_min zero_lt_one (by positivity)
    let η_lin : ℝ := η_r / (4 * C_sqrtI₀)
    have hη_lin_pos : 0 < η_lin := by positivity
    have hbvm1 := possibilistic_bernstein_von_mises hreg
      hθ₀ h𝒯_comp h𝒯_sub (by positivity : 0 < ε / 4)
    have htight_α := htight α hα_Ioo
    have hmat_ev := tendsto_prob_cfc_sqrt_observedFisher_mul_inv_cfc_sqrt hreg
      hθ₀ htwice hη_mat_pos
    have hlin_ev := tendsto_prob_sqrt_mle_sub_efficientScoreSeq hreg hθ₀ hη_lin_pos
    have hpd_ev := tendsto_prob_observedFisher_posDef hreg hθ₀ htwice
    let E₁ (n : ℕ) : Set (Fin (n + 1) → Z) := {z | ∃ θ ∈ 𝒯,
      ε / 4 ≤ |possibilisticIMContourOnTT TT P p (n + 1) z θ -
        gaussianIMContour
          (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • efficientScoreSeq score fisherInfo (n + 1) θ₀ z)
          (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ|}
    let E₂ (n : ℕ) : Set (Fin (n + 1) → Z) :=
      {z | ¬ (imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z ⊆ 𝒯)}
    let E₃ (n : ℕ) : Set (Fin (n + 1) → Z) := {z |
      η_mat ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (CFC.sqrt (((n + 1 : ℝ)⁻¹) • observedFisherMatrix obsInfoOne (n + 1)
          (mleSeq TT p (n + 1)) z) * (CFC.sqrt (fisherInfo θ₀))⁻¹ - 1)‖}
    let E₄ (n : ℕ) : Set (Fin (n + 1) → Z) := {z |
      η_lin ≤ ‖(n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) -
        efficientScoreSeq score fisherInfo (n + 1) θ₀ z‖}
    let E₅ (n : ℕ) : Set (Fin (n + 1) → Z) :=
      {z | ¬ (observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z).PosDef}
    have hsum : Tendsto (fun n : ℕ ↦
        (iidLaw P (n + 1) θ₀).real (E₁ n) + (iidLaw P (n + 1) θ₀).real (E₂ n) +
          (iidLaw P (n + 1) θ₀).real (E₃ n) + (iidLaw P (n + 1) θ₀).real (E₄ n) +
          (iidLaw P (n + 1) θ₀).real (E₅ n)) atTop (𝓝 0) := by
      simpa only [add_zero] using (((hbvm1.add htight_α).add hmat_ev).add hlin_ev).add hpd_ev
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
    have hun : (iidLaw P (n + 1) θ₀).real (E₁ n ∪ E₂ n ∪ E₃ n ∪ E₄ n ∪ E₅ n) ≤
        (iidLaw P (n + 1) θ₀).real (E₁ n) + (iidLaw P (n + 1) θ₀).real (E₂ n) +
          (iidLaw P (n + 1) θ₀).real (E₃ n) + (iidLaw P (n + 1) θ₀).real (E₄ n) +
          (iidLaw P (n + 1) θ₀).real (E₅ n) := by
      linarith only [
        measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E₁ n ∪ E₂ n ∪ E₃ n ∪ E₄ n) (E₅ n),
        measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E₁ n ∪ E₂ n ∪ E₃ n) (E₄ n),
        measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E₁ n ∪ E₂ n) (E₃ n),
        measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E₁ n) (E₂ n)]
    refine (measureReal_mono ?_).trans hun
    intro z hz
    dsimp only [Set.mem_ofPred_eq] at hz
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨⟨hz_bvm, hz_tight⟩, hz_mat⟩, hz_lin⟩, hz_pd⟩ := hnot
    dsimp only [E₁, E₂, E₃, E₄, E₅, Set.mem_ofPred_eq] at hz_bvm hz_tight hz_mat hz_lin hz_pd
    push Not at hz_bvm hz_tight hz_mat hz_lin hz_pd
    have hI₀ : (fisherInfo θ₀).PosDef := hreg.posDef_fisherInfo θ₀ hθ₀
    let Δ := efficientScoreSeq score fisherInfo (n + 1) θ₀ z
    let J := observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z
    let JBar := ((n + 1 : ℝ)⁻¹) • J
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hJBar_pd : JBar.PosDef := hz_pd.smul (inv_pos.mpr hn_pos)
    have hJ_eq : J = (n + 1 : ℝ) • JBar := by
      dsimp only [JBar]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    have hsqrt_J_eq : CFC.sqrt J = (n + 1 : ℝ).sqrt • CFC.sqrt JBar := by
      rw [hJ_eq]; exact cfc_sqrt_smul hn_pos hJBar_pd.posSemidef
    have hsub : imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z ⊆
        observedEllipsoid obsInfoOne TT p (n + 1) z r := by
      intro θ hθ
      have hθ𝒯 : θ ∈ 𝒯 := hz_tight hθ
      have hπ_ge : α ≤ possibilisticIMContourOnTT TT P p (n + 1) z θ :=
        mem_imConfidenceSet_iff.mp hθ
      have hγ_err := (abs_lt.mp (hz_bvm θ hθ𝒯)).2
      have hγ_eq := gaussianIMContour_local_inv_eq hI₀ n θ₀ Δ θ
      let w : EuclideanSpace ℝ (Fin d) := (n + 1 : ℝ).sqrt • (θ - θ₀)
      let v₀ : EuclideanSpace ℝ (Fin d) := (CFC.sqrt (fisherInfo θ₀)).toEuclideanLin (w - Δ)
      have hv₀_sq : ‖v₀‖ ^ 2 = ⟪w - Δ, (fisherInfo θ₀).toEuclideanLin (w - Δ)⟫ :=
        norm_sq_cfc_sqrt_toEuclideanLin hI₀ (w - Δ)
      have hcdf_lt : cdf (chiSquaredMeasure d) (‖v₀‖ ^ 2) <
          cdf (chiSquaredMeasure d) (r ^ 2) - ε / 4 := by
        rw [hv₀_sq]
        have h1 : α - ε / 4 < 1 - cdf (chiSquaredMeasure d)
            ⟪w - Δ, (fisherInfo θ₀).toEuclideanLin (w - Δ)⟫ := by
          dsimp only [w]
          have hγ_err' : possibilisticIMContourOnTT TT P p (n + 1) z θ -
              gaussianIMContour (θ₀ + ((n + 1 : ℝ).sqrt)⁻¹ • Δ)
                (((n + 1 : ℝ)⁻¹) • (fisherInfo θ₀)⁻¹) θ < ε / 4 := hγ_err
          linarith only [hπ_ge, hγ_err', hγ_eq]
        dsimp only [α] at h1
        linarith only [h1]
      have hq_le : ‖v₀‖ ^ 2 ≤ r ^ 2 - δ_cdf := by
        by_contra hgt; push Not at hgt
        by_cases hle_r : ‖v₀‖ ^ 2 ≤ r ^ 2
        · have hdist : dist (‖v₀‖ ^ 2) (r ^ 2) < δ_cdf := by
            rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith only [hgt, hle_r]
          have huc := hδ_cdf hdist
          rw [Real.dist_eq,
            show (1 - cdf (chiSquaredMeasure d) (‖v₀‖ ^ 2)) -
              (1 - cdf (chiSquaredMeasure d) (r ^ 2)) =
              cdf (chiSquaredMeasure d) (r ^ 2) -
                cdf (chiSquaredMeasure d) (‖v₀‖ ^ 2) by ring] at huc
          linarith only [(abs_lt.mp huc).2, hcdf_lt]
        · push Not at hle_r
          have hm := monotone_cdf (chiSquaredMeasure d) hle_r.le
          linarith only [hm, hcdf_lt, hε]
      have hvr : ‖v₀‖ ≤ r := by
        have hsq : ‖v₀‖ ^ 2 ≤ r ^ 2 := by linarith only [hq_le, hδ_cdf_pos]
        nlinarith [norm_nonneg v₀]
      have hv₀_lt : ‖v₀‖ + η_r < r := by
        have h1 : 2 * r * η_r ≤ δ_cdf / 2 := by
          calc 2 * r * η_r ≤ 2 * r * (δ_cdf / (4 * r)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = δ_cdf / 2 := by field_simp [hr.ne']; norm_num
        have h2 : η_r ^ 2 ≤ δ_cdf / 8 := by
          calc η_r ^ 2 = η_r * η_r := by ring
            _ ≤ (r / 2) * (δ_cdf / (4 * r)) :=
                mul_le_mul (min_le_left _ _) (min_le_right _ _) hη_r_pos.le (by positivity)
            _ = δ_cdf / 8 := by field_simp [hr.ne']; ring
        have hsq_lt : (‖v₀‖ + η_r) ^ 2 < r ^ 2 := by
          calc (‖v₀‖ + η_r) ^ 2 = ‖v₀‖ ^ 2 + 2 * ‖v₀‖ * η_r + η_r ^ 2 := by ring
            _ ≤ (r ^ 2 - δ_cdf) + 2 * r * η_r + η_r ^ 2 := by
                nlinarith [hq_le, hvr, hη_r_pos]
            _ ≤ (r ^ 2 - δ_cdf) + δ_cdf / 2 + δ_cdf / 8 := by linarith only [h1, h2]
            _ < r ^ 2 := by linarith only [hδ_cdf_pos]
        nlinarith [norm_nonneg v₀, hη_r_pos]
      let e_hat : EuclideanSpace ℝ (Fin d) :=
        (n + 1 : ℝ).sqrt • (mleSeq TT p (n + 1) z - θ₀) - Δ
      let M_err : Matrix (Fin d) (Fin d) ℝ :=
        CFC.sqrt JBar * (CFC.sqrt (fisherInfo θ₀))⁻¹ - 1
      have hvec_eq : (CFC.sqrt J).toEuclideanLin (θ - mleSeq TT p (n + 1) z) =
          v₀ + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err) v₀ -
            (CFC.sqrt JBar).toEuclideanLin e_hat := by
        have hlin_s : (CFC.sqrt J).toEuclideanLin (θ - mleSeq TT p (n + 1) z) =
            (CFC.sqrt JBar).toEuclideanLin ((w - Δ) - e_hat) := by
          have h1 : (n + 1 : ℝ).sqrt • (θ - mleSeq TT p (n + 1) z) = (w - Δ) - e_hat := by
            dsimp only [w, e_hat]; module
          rw [hsqrt_J_eq]
          have hsm : ((n + 1 : ℝ).sqrt • CFC.sqrt JBar).toEuclideanLin
              (θ - mleSeq TT p (n + 1) z) =
              (CFC.sqrt JBar).toEuclideanLin ((n + 1 : ℝ).sqrt • (θ - mleSeq TT p (n + 1) z)) :=
            PiLp.ext fun a ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          rw [hsm, h1]
        have hsplit : (CFC.sqrt JBar).toEuclideanLin (w - Δ) =
            v₀ + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err) v₀ := by
          have hmul : (CFC.sqrt JBar * (CFC.sqrt (fisherInfo θ₀))⁻¹).toEuclideanLin v₀ =
              (CFC.sqrt JBar).toEuclideanLin (w - Δ) := by
            dsimp only [v₀]
            have ha : (CFC.sqrt JBar * (CFC.sqrt (fisherInfo θ₀))⁻¹ *
                CFC.sqrt (fisherInfo θ₀)).toEuclideanLin (w - Δ) =
                (CFC.sqrt JBar).toEuclideanLin (w - Δ) := by
              rw [Matrix.mul_assoc, hI₀.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.mul_one]
            simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
              ha
          rw [← hmul]
          exact PiLp.ext fun a ↦ by
            simp [M_err, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              sub_eq_add_neg]
        rw [hlin_s, map_sub, hsplit]
      have hterm1 : ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err) v₀‖ ≤ η_r / 2 := by
        have hle := ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err) v₀
        have h2 : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err‖ * ‖v₀‖ ≤ η_mat * (r + 1) :=
          mul_le_mul hz_mat.le (by linarith only [hvr]) (norm_nonneg _) hη_mat_pos.le
        have h3 : η_mat * (r + 1) ≤ η_r / 2 := by
          have hr1 : r + 1 ≠ 0 := by positivity
          calc η_mat * (r + 1) ≤ (η_r / (2 * (r + 1))) * (r + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = η_r / 2 := by field_simp [hr1]
        exact hle.trans (h2.trans h3)
      have hterm2 : ‖(CFC.sqrt JBar).toEuclideanLin e_hat‖ ≤ η_r / 2 := by
        have hfac : CFC.sqrt JBar = (M_err + 1) * CFC.sqrt (fisherInfo θ₀) := by
          dsimp only [M_err]
          rw [sub_add_cancel, Matrix.mul_assoc, hI₀.inv_cfc_sqrt_mul_cfc_sqrt, Matrix.mul_one]
        have hclm : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt JBar)‖ ≤
            2 * C_sqrtI₀ := by
          rw [hfac]
          have hcomp : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              ((M_err + 1) * CFC.sqrt (fisherInfo θ₀)) =
              (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M_err + 1)).comp
                (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt (fisherInfo θ₀))) := by
            ext x a; simp [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              Matrix.mulVec_mulVec]
          rw [hcomp]
          have h1 : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M_err + 1)‖ ≤ 2 := by
            have hadd : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (M_err + 1) =
                Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err +
                  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) 1 := by
              ext x a; simp [Matrix.toEuclideanCLM_apply]
            have hone : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
                (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
            have hm1 : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err‖ ≤ 1 :=
              hz_mat.le.trans (min_le_left _ _)
            rw [hadd]
            exact (norm_add_le _ _).trans (by linarith only [hm1, hone])
          have h2 : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
              (CFC.sqrt (fisherInfo θ₀))‖ ≤ C_sqrtI₀ := by
            dsimp only [C_sqrtI₀]; linarith only
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num))
        have hle := ContinuousLinearMap.le_opNorm
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt JBar)) e_hat
        rw [Matrix.toEuclideanCLM_apply] at hle
        have h3 : (2 * C_sqrtI₀) * η_lin = η_r / 2 := by
          dsimp only [η_lin]
          field_simp [hC_sqrtI₀_pos.ne']; ring
        exact hle.trans ((mul_le_mul hclm hz_lin.le (norm_nonneg _) (by positivity)).trans_eq h3)
      rw [mem_observedEllipsoid_iff]
      change ‖(CFC.sqrt J).toEuclideanLin (θ - mleSeq TT p (n + 1) z)‖ ≤ r
      rw [hvec_eq]
      have htri1 := norm_sub_le (v₀ + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err) v₀)
        ((CFC.sqrt JBar).toEuclideanLin e_hat)
      have htri2 := norm_add_le v₀ ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M_err) v₀)
      linarith only [htri1, htri2, hterm1, hterm2, hv₀_lt]
    let _ : IsProbabilityMeasure (Q_star n z) := (mem_possibilisticCredalSet_iff.mp
      (isInnerProbabilisticApprox_iff.mp (hinner n z)).1).1
    have hq_ge : 1 - α ≤ (Q_star n z).real (observedEllipsoid obsInfoOne TT p (n + 1) z r) :=
      ((isInnerProbabilisticApprox_iff.mp (hinner n z)).2 α hα_Icc).symm.trans_le
        (measureReal_mono hsub)
    dsimp only [α] at hq_ge
    linarith only [hq_ge, hz, hε]

end EllipsoidalInnerApprox

/-! ### 2. One-Dimensional Kolmogorov CDF BvM for Boundary-Mixture Inner Approximations -/

section RealCdfInnerApprox

private lemma cfc_sqrt_finOne_eq {J : Matrix (Fin 1) (Fin 1) ℝ} (hJ : J.PosDef) :
    0 < J 0 0 ∧
      CFC.sqrt J = Matrix.diagonal (fun _ : Fin 1 ↦ Real.sqrt (J 0 0)) ∧
      (CFC.sqrt J)⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (Real.sqrt (J 0 0))⁻¹) := by
  have hJ00 : 0 < J 0 0 := by simpa using hJ.2 (x := .single 0 1) (by simp)
  have hs_pos : 0 < Real.sqrt (J 0 0) := Real.sqrt_pos.mpr hJ00
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ Real.sqrt (J 0 0)
  have hA_sq : A * A = J := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [A, Real.mul_self_sqrt hJ00.le]
  have hsqrt : CFC.sqrt J = A := by
    open scoped Matrix.Norms.L2Operator in
    exact CFC.sqrt_unique hA_sq
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.diagonal fun _ ↦ hs_pos.le))
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ (Real.sqrt (J 0 0))⁻¹
  have hinv : (CFC.sqrt J)⁻¹ = B := by
    rw [hsqrt]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [A, B, mul_inv_cancel₀ hs_pos.ne']
  exact ⟨hJ00, hsqrt, hinv⟩

private lemma one_sub_cdf_chiSquared_one_sq (t : ℝ) :
    1 - cdf (chiSquaredMeasure 1) (t ^ 2) =
      if 0 ≤ t then 2 * (1 - cdf (gaussianReal 0 1) t) else 2 * cdf (gaussianReal 0 1) t := by
  have hchi_eq : chiSquaredMeasure 1 = (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2) := by
    have h1 := map_mahalanobisForm_multivariateGaussian_zero (I₀ := Fin 1) Matrix.PosDef.one
    have hmah : mahalanobisForm (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (fun x : ℝ ↦ x ^ 2) ∘ (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) := by
      ext v
      rw [mahalanobisForm_one, EuclideanSpace.norm_sq_eq]
      simp
    have heval : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1).map
        (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) = gaussianReal 0 1 := by
      simpa using (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 1))) Matrix.PosSemidef.one (i := 0)).map_eq
    rw [Fintype.card_fin, Nat.cast_one] at h1
    rw [← h1, hmah, ← Measure.map_map (continuous_pow 2).measurable
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable), heval]
  have hpos (x : ℝ) (hx : 0 ≤ x) :
      1 - cdf (chiSquaredMeasure 1) (x ^ 2) = 2 * (1 - cdf (gaussianReal 0 1) x) := by
    have h1 : 1 - cdf (chiSquaredMeasure 1) (x ^ 2) =
        (chiSquaredMeasure 1).real (Ici (x ^ 2)) := by
      simpa using (measureReal_Ici_chiSquaredMeasure 1 (x ^ 2)).symm
    have hpre : (fun r : ℝ ↦ r ^ 2) ⁻¹' Ici (x ^ 2) = (Ioo (-x) x)ᶜ := by
      ext r
      simp only [mem_preimage, mem_Ici, mem_compl_iff, mem_Ioo]
      rw [sq_le_sq, abs_of_nonneg hx, ← not_lt, abs_lt]
    have hmap : (chiSquaredMeasure 1).real (Ici (x ^ 2)) =
        (gaussianReal 0 1).real (Ioo (-x) x)ᶜ := by
      rw [hchi_eq, Measure.real,
        Measure.map_apply (continuous_pow 2).measurable measurableSet_Ici, hpre, Measure.real]
    rw [h1, hmap, probReal_compl_eq_one_sub measurableSet_Ioo,
      measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith) subset_rfl
        Ioo_subset_Icc_self]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, cdf_gaussianReal_zero_one_neg]
    ring
  split_ifs with ht
  · exact hpos t ht
  · push Not at ht
    have hneg := hpos (-t) (by linarith)
    rw [neg_sq] at hneg
    rw [hneg, cdf_gaussianReal_zero_one_neg]
    ring

private lemma uniformMeasure_zero_one_singleton (c : ℝ) :
    uniformMeasure 0 1 {c} = 0 := by
  rw [uniformMeasure_apply]
  have hinter : ({c} : Set ℝ) ∩ Ioc 0 1 ⊆ {c} := inter_subset_left
  rw [measure_mono_null hinter Real.volume_singleton, mul_zero]

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ α ∂(uniformMeasure 0 1), α ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1),
    compl_mem_ae_iff.mpr (uniformMeasure_zero_one_singleton 1)] with α hIoc hne1
  exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne1⟩

private lemma uniformMeasure_zero_one_real_Ioo_gt {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (uniformMeasure 0 1).real {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ c < α} = 1 - c := by
  have hcongr : (uniformMeasure 0 1).real {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ c < α} =
      (uniformMeasure 0 1).real (Ici c) := by
    refine measureReal_congr ?_
    filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one,
      compl_mem_ae_iff.mpr (uniformMeasure_zero_one_singleton c)] with α hα hne
    simp only [mem_Ici]
    exact ⟨fun h ↦ h.2.le, fun h ↦ ⟨hα, lt_of_le_of_ne h (Ne.symm hne)⟩⟩
  rw [hcongr, measureReal_def, uniformMeasure_Ici zero_lt_one hc.1, sub_zero, div_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc.2)]

private lemma uniformMeasure_zero_one_real_Ioo_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (uniformMeasure 0 1).real {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ α ≤ c} = c := by
  have hcongr : (uniformMeasure 0 1).real {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ α ≤ c} =
      (uniformMeasure 0 1).real (Iio c) := by
    refine measureReal_congr ?_
    filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one,
      compl_mem_ae_iff.mpr (uniformMeasure_zero_one_singleton c)] with α hα hne
    simp only [mem_Iio]
    exact ⟨fun h ↦ lt_of_le_of_ne h.2 hne, fun h ↦ ⟨hα, h.le⟩⟩
  rw [hcongr, measureReal_def, uniformMeasure_Iio zero_lt_one hc.2]
  simp only [sub_zero, div_one, ENNReal.toReal_ofReal hc.1]

private lemma possibilisticIMContourOnTT_mem_Icc {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
    {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    (n : ℕ) (z : Fin n → Z) (θ : EuclideanSpace ℝ (Fin d)) :
    possibilisticIMContourOnTT TT P p n z θ ∈ Icc (0 : ℝ) 1 := by
  by_cases hθ : θ ∈ TT
  · rw [possibilisticIMContourOnTT_of_mem P p n z hθ, possibilisticIMContour_def]
    let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ hθ
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  · rw [possibilisticIMContourOnTT_of_notMem P p n z hθ]
    exact ⟨le_rfl, zero_le_one⟩

private lemma possibilisticIMContourOnTT_mle_eq_one {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
    {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {n : ℕ} {z : Fin (n + 1) → Z}
    (hex : ∃ ϑ ∈ TT, ∀ ϑ' ∈ TT,
      sampleDensity p (n + 1) ϑ' z ≤ sampleDensity p (n + 1) ϑ z) :
    possibilisticIMContourOnTT TT P p (n + 1) z (mleSeq TT p (n + 1) z) = 1 := by
  obtain ⟨hθHat_mem, hθHat_max⟩ := mleSeq_mem_and_le_of_exists hex
  let θHat := mleSeq TT p (n + 1) z
  let _ : Nonempty TT := ⟨⟨θHat, hθHat_mem⟩⟩
  let _ : IsProbabilityMeasure (P θHat) := hreg.isProb θHat hθHat_mem
  rw [possibilisticIMContourOnTT_of_mem P p (n + 1) z hθHat_mem, possibilisticIMContour_def]
  have hrel_z : relativeLikelihood (fun ϑ : TT ↦ sampleDensity p (n + 1) ϑ.1) z
      ⟨θHat, hθHat_mem⟩ = 1 := by
    rw [relativeLikelihood_def]
    obtain ⟨hbdd_z, _⟩ :=
      sSup_sampleDensity_eq_exp_sSup_sampleLogLik hreg ⟨θHat, hθHat_mem⟩ (n + 1) z
    have hsup_eq : sSup (range fun ϑ : TT ↦ sampleDensity p (n + 1) ϑ.1 z) =
        sampleDensity p (n + 1) θHat z := by
      refine le_antisymm (csSup_le (range_nonempty _) ?_)
        (le_csSup hbdd_z (mem_range_self (⟨θHat, hθHat_mem⟩ : TT)))
      rintro _ ⟨ϑ, rfl⟩
      exact hθHat_max ϑ.1 ϑ.2
    rw [hsup_eq]
    exact div_self (sampleDensity_pos (hreg.pos_density θHat hθHat_mem) z).ne'
  have huniv : {w : Fin (n + 1) → Z |
      relativeLikelihood (fun ϑ : TT ↦ sampleDensity p (n + 1) ϑ.1) w ⟨θHat, hθHat_mem⟩ ≤
        relativeLikelihood (fun ϑ : TT ↦ sampleDensity p (n + 1) ϑ.1) z ⟨θHat, hθHat_mem⟩} =
      univ := by
    refine eq_univ_of_forall fun w ↦ mem_ofPred_eq.mpr ?_
    rw [hrel_z, relativeLikelihood_def]
    obtain ⟨hbdd_w, _⟩ :=
      sSup_sampleDensity_eq_exp_sSup_sampleLogLik hreg ⟨θHat, hθHat_mem⟩ (n + 1) w
    have hpos : 0 < sSup (range fun ϑ : TT ↦ sampleDensity p (n + 1) ϑ.1 w) :=
      lt_of_lt_of_le (sampleDensity_pos (hreg.pos_density θHat hθHat_mem) w)
        (le_csSup hbdd_w (mem_range_self (⟨θHat, hθHat_mem⟩ : TT)))
    exact (div_le_one hpos).mpr (le_csSup hbdd_w (mem_range_self (⟨θHat, hθHat_mem⟩ : TT)))
  rw [huniv, probReal_univ]

/-- **One-dimensional Kolmogorov CDF Bernstein-von Mises theorem for symmetric boundary-mixture
inner approximations**: for `d = 1`, when `imConfidenceSet` on `(0, 1)` takes interval form
`[low n z α, upp n z α]` and `Q_star n z = (uniformMeasure 0 1).bind (K n z)` puts mass `1 / 2` on
each endpoint `low n z α` and `upp n z α`, the standardized CDF of `Q_star n z` converges
uniformly in `iidLaw P (n + 1) θ₀`-probability to `cdf (gaussianReal 0 1)`. No compact tightness
hypothesis is required. -/
theorem inner_approx_real_cdf_tendsto {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {P : EuclideanSpace ℝ (Fin 1) → Measure Z}
    {TT : Set (EuclideanSpace ℝ (Fin 1))} {p : EuclideanSpace ℝ (Fin 1) → Z → ℝ}
    {score : EuclideanSpace ℝ (Fin 1) → Z → EuclideanSpace ℝ (Fin 1)}
    {fisherInfo : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ₀ : EuclideanSpace ℝ (Fin 1)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin 1) → Z → Matrix (Fin 1) (Fin 1) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne)
    {low upp : (n : ℕ) → (Fin (n + 1) → Z) → ℝ → ℝ}
    (hinterval : ∀ n z, ∀ α ∈ Ioo (0 : ℝ) 1,
      imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z =
        {θ : EuclideanSpace ℝ (Fin 1) | low n z α ≤ θ.ofLp 0 ∧ θ.ofLp 0 ≤ upp n z α})
    {K : (n : ℕ) → (Fin (n + 1) → Z) → Kernel ℝ (EuclideanSpace ℝ (Fin 1))}
    [∀ n z, IsMarkovKernel (K n z)]
    (hK_eq : ∀ n z, ∀ α ∈ Ioo (0 : ℝ) 1,
      K n z α =
        ENNReal.ofReal (1 / 2) • Measure.dirac (WithLp.toLp 2 fun _ : Fin 1 ↦ low n z α) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (WithLp.toLp 2 fun _ : Fin 1 ↦ upp n z α))
    {Q_star : (n : ℕ) → (Fin (n + 1) → Z) → Measure (EuclideanSpace ℝ (Fin 1))}
    (hQ : ∀ n z, Q_star n z = (uniformMeasure 0 1).bind (K n z))
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
    Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real
      {z : Fin (n + 1) → Z |
        ε ≤ sSup (Set.range fun t : ℝ ↦
          |cdf ((Q_star n z).map fun θ : EuclideanSpace ℝ (Fin 1) ↦
              Real.sqrt (observedFisherMatrix obsInfoOne (n + 1)
                (mleSeq TT p (n + 1)) z 0 0) * (θ.ofLp 0 - (mleSeq TT p (n + 1) z).ofLp 0)) t -
            cdf (gaussianReal 0 1) t|)}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
      (Metric.ball_mem_nhds 1 (by positivity : 0 < ε / 8)))
  let R : ℝ := max R₁ 1
  have hR_pos : 0 < R := by positivity
  have hΦ_top : 1 - cdf (gaussianReal 0 1) R < ε / 8 := by
    have h1 := hR₁ R (le_max_left R₁ 1)
    rw [Real.dist_eq, abs_sub_lt_iff] at h1
    linarith [h1.1]
  have hΦ_bot : cdf (gaussianReal 0 1) (-R) < ε / 8 := by
    rw [cdf_gaussianReal_zero_one_neg]; exact hΦ_top
  let δ : ℝ := min 1 (ε / 8)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_cdf (t : ℝ) : |cdf (gaussianReal 0 1) (t + δ) - cdf (gaussianReal 0 1) t| ≤ ε / 8 := by
    have hlip := abs_cdf_gaussianReal_sub_le 0 one_ne_zero (t + δ) t
    have hpi : (1 : ℝ) ≤ 2 * Real.pi * ((1 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_one, mul_one]; linarith [Real.two_le_pi]
    have hinv : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hpi)
    rw [add_sub_cancel_left, abs_of_pos hδ_pos] at hlip
    exact hlip.trans ((mul_le_of_le_one_left hδ_pos.le hinv).trans (min_le_right _ _))
  let 𝒰 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (R + 1)
  have hmle_ev := tendsto_unif_mle_exists_and_close_compact hreg
    isCompact_singleton (singleton_subset_iff.mpr hθ₀) zero_lt_one
  simp only [image_singleton, csSup_singleton] at hmle_ev
  have hpd_ev := tendsto_prob_observedFisher_posDef hreg hθ₀ htwice
  have hbvm_ev := possibilistic_bernstein_von_mises_observed hreg
    hθ₀ htwice (isCompact_closedBall 0 (R + 1)) (by positivity : 0 < ε / 4)
  let E₁ (n : ℕ) : Set (Fin (n + 1) → Z) := {z | ¬ ((∃ ϑ ∈ TT, ∀ ϑ' ∈ TT,
    sampleDensity p (n + 1) ϑ' z ≤ sampleDensity p (n + 1) ϑ z) ∧
    ‖mleSeq TT p (n + 1) z - θ₀‖ < 1)}
  let E₂ (n : ℕ) : Set (Fin (n + 1) → Z) :=
    {z | ¬ (observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z).PosDef}
  let E₃ (n : ℕ) : Set (Fin (n + 1) → Z) := {z | ∃ u ∈ 𝒰,
    ε / 4 ≤ |possibilisticIMContourOnTT TT P p (n + 1) z
      (mleSeq TT p (n + 1) z +
        ((CFC.sqrt (observedFisherMatrix obsInfoOne (n + 1)
          (mleSeq TT p (n + 1)) z))⁻¹).toEuclideanLin u) -
      stdGaussianIMContour u|}
  have hsum : Tendsto (fun n : ℕ ↦ (iidLaw P (n + 1) θ₀).real (E₁ n) +
      (iidLaw P (n + 1) θ₀).real (E₂ n) + (iidLaw P (n + 1) θ₀).real (E₃ n)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hmle_ev.add hpd_ev).add hbvm_ev
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hun : (iidLaw P (n + 1) θ₀).real (E₁ n ∪ E₂ n ∪ E₃ n) ≤
      (iidLaw P (n + 1) θ₀).real (E₁ n) + (iidLaw P (n + 1) θ₀).real (E₂ n) +
        (iidLaw P (n + 1) θ₀).real (E₃ n) := by
    linarith only [
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E₁ n ∪ E₂ n) (E₃ n),
      measureReal_union_le (μ := iidLaw P (n + 1) θ₀) (E₁ n) (E₂ n)]
  refine (measureReal_mono ?_).trans hun
  intro z hz
  dsimp only [Set.mem_ofPred_eq] at hz
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨hz_mle, hz_pd⟩, hz_bvm⟩ := hnot
  dsimp only [E₁, E₂, E₃, Set.mem_ofPred_eq] at hz_mle hz_pd hz_bvm
  push Not at hz_mle hz_pd hz_bvm
  let θHat := mleSeq TT p (n + 1) z
  let J := observedFisherMatrix obsInfoOne (n + 1) (mleSeq TT p (n + 1)) z
  obtain ⟨hJ00, _, hJ_inv⟩ := cfc_sqrt_finOne_eq hz_pd
  let s : ℝ := Real.sqrt (J 0 0)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hJ00
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ s * (θ.ofLp 0 - θHat.ofLp 0)
  have hf_meas : Measurable f :=
    (continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const)).measurable
  let _ : IsProbabilityMeasure (uniformMeasure 0 1) := isProbabilityMeasure_uniformMeasure_zero_one
  let _ : IsProbabilityMeasure (Q_star n z) := ⟨by
    rw [hQ n z, Measure.bind_apply MeasurableSet.univ (K n z).aemeasurable]; simp⟩
  let _ : IsProbabilityMeasure ((Q_star n z).map f) := inferInstance
  have hmle_one : possibilisticIMContourOnTT TT P p (n + 1) z θHat = 1 :=
    possibilisticIMContourOnTT_mle_eq_one hreg hz_mle.1
  have hmle_bounds : ∀ α ∈ Ioo (0 : ℝ) 1,
      low n z α ≤ θHat.ofLp 0 ∧ θHat.ofLp 0 ≤ upp n z α := fun α hα ↦ by
    have hmem : θHat ∈ imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z :=
      mem_imConfidenceSet_iff.mpr (hmle_one ▸ hα.2.le)
    rw [hinterval n z α hα] at hmem
    exact hmem
  let ϑ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦
    θHat + ((CFC.sqrt J)⁻¹).toEuclideanLin (WithLp.toLp 2 fun _ : Fin 1 ↦ x)
  have hϑ_apply (x : ℝ) : (ϑ x).ofLp 0 = θHat.ofLp 0 + x / s := by
    dsimp only [ϑ]
    rw [hJ_inv]
    simp [J, s, Matrix.toEuclideanLin, Matrix.toLpLin_apply, div_eq_mul_inv, mul_comm]
  have hϑ_mem_𝒰 (x : ℝ) (hx : |x| ≤ R + 1) :
      (WithLp.toLp 2 fun _ : Fin 1 ↦ x) ∈ 𝒰 := by
    dsimp only [𝒰]
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ ^ 2 ≤ (R + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs]
      exact sq_le_sq' (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ x))]
  have hπ_bvm (x : ℝ) (hx : |x| ≤ R + 1) :
      |possibilisticIMContourOnTT TT P p (n + 1) z (ϑ x) -
        (if 0 ≤ x then 2 * (1 - cdf (gaussianReal 0 1) x)
          else 2 * cdf (gaussianReal 0 1) x)| < ε / 4 := by
    have h1 := hz_bvm (WithLp.toLp 2 fun _ : Fin 1 ↦ x) (hϑ_mem_𝒰 x hx)
    have hstd : stdGaussianIMContour (WithLp.toLp 2 fun _ : Fin 1 ↦ x) =
        if 0 ≤ x then 2 * (1 - cdf (gaussianReal 0 1) x) else 2 * cdf (gaussianReal 0 1) x := by
      rw [stdGaussianIMContour_eq_one_sub_cdf_chiSquared]
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ ^ 2 = x ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [hnorm, Nat.cast_one, one_sub_cdf_chiSquared_one_sq]
    simpa only [hstd] using h1
  have hcdf_Q (t : ℝ) :
      cdf ((Q_star n z).map f) t =
        (∫⁻ α, K n z α (f ⁻¹' Iic t) ∂(uniformMeasure 0 1)).toReal := by
    rw [cdf_eq_real, Measure.real, Measure.map_apply hf_meas measurableSet_Iic, hQ n z,
      Measure.bind_apply (measurableSet_Iic.preimage hf_meas) (K n z).aemeasurable]
  have hhalf_add : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hhalf_ne_one : ENNReal.ofReal (1 / 2) ≠ 1 := by
    intro h; have h1 := congr_arg ENNReal.toReal h
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.toReal_one] at h1
    norm_num at h1
  have hK_eval (t α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
      K n z α (f ⁻¹' Iic t) =
        ENNReal.ofReal (1 / 2) * (if s * (low n z α - θHat.ofLp 0) ≤ t then 1 else 0) +
        ENNReal.ofReal (1 / 2) * (if s * (upp n z α - θHat.ofLp 0) ≤ t then 1 else 0) := by
    rw [hK_eq n z α hα]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_Iic.preimage hf_meas), f]
    rfl
  have hstrip (t : ℝ) (ht : t ∈ Icc (-R) R) :
      |cdf ((Q_star n z).map f) t - cdf (gaussianReal 0 1) t| ≤ ε / 4 := by
    by_cases ht0 : t < 0
    · let B : Set ℝ := {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        α ≤ possibilisticIMContourOnTT TT P p (n + 1) z (ϑ t)}
      have hB_meas : MeasurableSet B := measurableSet_Ioo.inter measurableSet_Iic
      have hae : ∀ᵐ α ∂(uniformMeasure 0 1),
          K n z α (f ⁻¹' Iic t) = ENNReal.ofReal (1 / 2) * B.indicator (fun _ ↦ 1) α := by
        filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with α hα
        rw [hK_eval t α hα]
        have hupp_gt : ¬ (s * (upp n z α - θHat.ofLp 0) ≤ t) := by
          have := mul_nonneg hs_pos.le (sub_nonneg.mpr (hmle_bounds α hα).2)
          linarith
        rw [ite_eq_right hupp_gt, mul_zero, add_zero]
        have hmem_iff : s * (low n z α - θHat.ofLp 0) ≤ t ↔ α ∈ B := by
          have h1 : s * (low n z α - θHat.ofLp 0) ≤ t ↔ low n z α ≤ (ϑ t).ofLp 0 := by
            rw [hϑ_apply]
            constructor <;> intro h
            · have := div_le_div_of_nonneg_right h hs_pos.le
              rw [mul_div_cancel_left₀ _ hs_pos.ne'] at this; linarith
            · have := mul_le_mul_of_nonneg_left (show low n z α - θHat.ofLp 0 ≤ t / s by linarith)
                hs_pos.le
              rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
          have hϑ_lt_upp : (ϑ t).ofLp 0 ≤ upp n z α := by
            rw [hϑ_apply]
            have : t / s < 0 := div_neg_of_neg_of_pos ht0 hs_pos
            linarith [(hmle_bounds α hα).2]
          rw [h1, show α ∈ B ↔ α ∈ Ioo (0 : ℝ) 1 ∧
            (ϑ t) ∈ imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z from by
              simp [B, mem_imConfidenceSet_iff]]
          rw [hinterval n z α hα]
          exact ⟨fun h ↦ ⟨hα, h, hϑ_lt_upp⟩, fun h ↦ h.2.1⟩
        by_cases hαB : α ∈ B
        · rw [ite_eq_left (hmem_iff.mpr hαB), indicator_of_mem hαB]
        · rw [ite_eq_right (mt hmem_iff.mp hαB), indicator_of_notMem hαB, mul_zero]
      have hQ_eq : cdf ((Q_star n z).map f) t =
          (1 / 2) * possibilisticIMContourOnTT TT P p (n + 1) z (ϑ t) := by
        rw [hcdf_Q t, lintegral_congr_ae hae,
          lintegral_const_mul _ (measurable_const.indicator hB_meas),
          lintegral_indicator hB_meas, setLIntegral_const, one_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by norm_num), ← measureReal_def,
          uniformMeasure_zero_one_real_Ioo_le
            (possibilisticIMContourOnTT_mem_Icc hreg (n + 1) z (ϑ t))]
      have hb := hπ_bvm t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [ite_eq_right (not_le.mpr ht0)] at hb
      rw [hQ_eq, show (1 / 2 : ℝ) * possibilisticIMContourOnTT TT P p (n + 1) z (ϑ t) -
          cdf (gaussianReal 0 1) t = (1 / 2) * (possibilisticIMContourOnTT TT P p (n + 1) z (ϑ t) -
            2 * cdf (gaussianReal 0 1) t) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    · push Not at ht0
      have hlow_le {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : s * (low n z α - θHat.ofLp 0) ≤ t := by
        have := mul_nonpos_of_nonneg_of_nonpos hs_pos.le (sub_nonpos.mpr (hmle_bounds α hα).1)
        linarith
      let B : Set ℝ := {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ K n z α (f ⁻¹' Iic t) = 1}
      have hB_meas : MeasurableSet B := measurableSet_Ioo.inter
        ((measurableSet_singleton (1 : ℝ≥0∞)).preimage
          ((K n z).measurable_coe (measurableSet_Iic.preimage hf_meas)))
      have hB_iff {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
          α ∈ B ↔ s * (upp n z α - θHat.ofLp 0) ≤ t := by
        rw [show α ∈ B ↔ α ∈ Ioo (0 : ℝ) 1 ∧ K n z α (f ⁻¹' Iic t) = 1 from Iff.rfl,
          and_iff_right hα, hK_eval t α hα, ite_eq_left (hlow_le hα), mul_one]
        by_cases hupp : s * (upp n z α - θHat.ofLp 0) ≤ t
        · rw [ite_eq_left hupp, mul_one, hhalf_add]; exact iff_of_true rfl hupp
        · rw [ite_eq_right hupp, mul_zero, add_zero]; exact iff_of_false hhalf_ne_one hupp
      have hae : ∀ᵐ α ∂(uniformMeasure 0 1),
          K n z α (f ⁻¹' Iic t) =
            ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) * B.indicator (fun _ ↦ 1) α := by
        filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with α hα
        rw [hK_eval t α hα, ite_eq_left (hlow_le hα), mul_one]
        by_cases hαB : α ∈ B
        · rw [ite_eq_left ((hB_iff hα).mp hαB), mul_one, indicator_of_mem hαB, mul_one]
        · rw [ite_eq_right (mt (hB_iff hα).mpr hαB), mul_zero, add_zero, indicator_of_notMem hαB,
            mul_zero, add_zero]
      have hQ_eq : cdf ((Q_star n z).map f) t = 1 / 2 + (1 / 2) * (uniformMeasure 0 1).real B := by
        rw [hcdf_Q t, lintegral_congr_ae hae, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (measurable_const.indicator hB_meas),
          lintegral_indicator hB_meas, setLIntegral_const, one_mul,
          ENNReal.toReal_add ENNReal.ofReal_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ← measureReal_def]
      have hsub_low : {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
          possibilisticIMContourOnTT TT P p (n + 1) z (ϑ t) < α} ⊆ B := fun α hα ↦ by
        rw [hB_iff hα.1]
        have hnot_mem : ϑ t ∉ imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z :=
          fun hm ↦ not_lt_of_ge (mem_imConfidenceSet_iff.mp hm) hα.2
        rw [hinterval n z α hα.1] at hnot_mem
        have hlow_mem : low n z α ≤ (ϑ t).ofLp 0 := by
          rw [hϑ_apply]; have : 0 ≤ t / s := div_nonneg ht0 hs_pos.le
          linarith [(hmle_bounds α hα.1).1]
        have hupp_lt : upp n z α < (ϑ t).ofLp 0 := by
          by_contra hle; push Not at hle; exact hnot_mem ⟨hlow_mem, hle⟩
        rw [hϑ_apply] at hupp_lt
        have := mul_le_mul_of_nonneg_left (show upp n z α - θHat.ofLp 0 ≤ t / s by linarith)
          hs_pos.le
        rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
      have hsub_upp : B ⊆ {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
          possibilisticIMContourOnTT TT P p (n + 1) z (ϑ (t + δ)) < α} := fun α hαB ↦ by
        have hα : α ∈ Ioo (0 : ℝ) 1 := hαB.1
        refine ⟨hα, ?_⟩
        have hle := (hB_iff hα).mp hαB
        have hupp_lt : upp n z α < (ϑ (t + δ)).ofLp 0 := by
          rw [hϑ_apply]
          have h1 : upp n z α - θHat.ofLp 0 ≤ t / s := by
            have := div_le_div_of_nonneg_right hle hs_pos.le
            rwa [mul_div_cancel_left₀ _ hs_pos.ne'] at this
          have h2 : 0 < δ / s := div_pos hδ_pos hs_pos
          linarith [show (t + δ) / s = t / s + δ / s by ring]
        by_contra hge; push Not at hge
        have hmem : ϑ (t + δ) ∈ imConfidenceSet (possibilisticIMContourOnTT TT P p (n + 1)) α z :=
          mem_imConfidenceSet_iff.mpr hge
        rw [hinterval n z α hα] at hmem
        linarith [hmem.2]
      have hB_ge : 1 - possibilisticIMContourOnTT TT P p (n + 1) z (ϑ t) ≤
          (uniformMeasure 0 1).real B :=
        (uniformMeasure_zero_one_real_Ioo_gt
          (possibilisticIMContourOnTT_mem_Icc hreg (n + 1) z (ϑ t))).symm.trans_le
          (measureReal_mono hsub_low)
      have hB_le : (uniformMeasure 0 1).real B ≤
          1 - possibilisticIMContourOnTT TT P p (n + 1) z (ϑ (t + δ)) :=
        (measureReal_mono hsub_upp).trans_eq
          (uniformMeasure_zero_one_real_Ioo_gt
            (possibilisticIMContourOnTT_mem_Icc hreg (n + 1) z (ϑ (t + δ))))
      have hbt := hπ_bvm t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [ite_eq_left ht0] at hbt
      have hbtδ := hπ_bvm (t + δ)
        (abs_le.mpr ⟨by linarith [ht.1, hδ_pos], by linarith [ht.2, min_le_left 1 (ε / 8)]⟩)
      rw [ite_eq_left (by linarith [ht0, hδ_pos])] at hbtδ
      have hcd := hδ_cdf t
      rw [abs_sub_le_iff] at hcd
      have hbt_hi := (abs_lt.mp hbt).2
      have hbtδ_lo := (abs_lt.mp hbtδ).1
      rw [hQ_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
  have hall (t : ℝ) : |cdf ((Q_star n z).map f) t - cdf (gaussianReal 0 1) t| ≤ 3 * ε / 8 := by
    by_cases htL : t < -R
    · have h1 := hstrip (-R) ⟨le_rfl, by linarith [hR_pos]⟩
      have hq_le := monotone_cdf ((Q_star n z).map f) htL.le
      have hq_nn := cdf_nonneg ((Q_star n z).map f) t
      have hg_le := monotone_cdf (gaussianReal 0 1) htL.le
      have hg_nn := cdf_nonneg (gaussianReal 0 1) t
      rw [abs_le] at h1 ⊢
      exact ⟨by linarith, by linarith⟩
    · push Not at htL
      by_cases htR : R < t
      · have h1 := hstrip R ⟨by linarith [hR_pos], le_rfl⟩
        have hq_ge := monotone_cdf ((Q_star n z).map f) htR.le
        have hq_le1 := cdf_le_one ((Q_star n z).map f) t
        have hg_ge := monotone_cdf (gaussianReal 0 1) htR.le
        have hg_le1 := cdf_le_one (gaussianReal 0 1) t
        rw [abs_le] at h1 ⊢
        exact ⟨by linarith, by linarith⟩
      · push Not at htR
        exact (hstrip t ⟨htL, htR⟩).trans (by linarith)
  have hsup_lt : sSup (Set.range fun t : ℝ ↦
      |cdf ((Q_star n z).map f) t - cdf (gaussianReal 0 1) t|) < ε :=
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hall t)).trans_lt (by linarith)
  exact not_lt_of_ge hz hsup_lt

end RealCdfInnerApprox

/-! ### 3. Right-Haar Posterior Exactness for Invariant Group Models -/

section RightHaarPosterior

private lemma measureReal_cdf_le_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    μ.real {y : ℝ | cdf μ y ≤ α} = α := by
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · have huniv : {y : ℝ | cdf μ y ≤ 1} = univ := eq_univ_of_forall fun y ↦ cdf_le_one μ y
    rw [huniv, probReal_univ]
  · rw [measureReal_def, Measure.cdf_sublevel_measure μ α hα_lt, ENNReal.toReal_ofReal hα.1]

private lemma measureReal_cdf_lt_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    μ.real {y : ℝ | cdf μ y < α} = α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · have hemp : {y : ℝ | cdf μ y < 0} = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ not_lt_of_ge (cdf_nonneg μ y) (mem_ofPred_eq.mp hy)
    rw [hemp, measureReal_empty]
  · let β : ℕ → ℝ := fun n ↦ max 0 (α - ((n + 1 : ℝ))⁻¹)
    have hβ_mem (n : ℕ) : β n ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one
        (by linarith [hα.2, show (0 : ℝ) < ((n + 1 : ℝ))⁻¹ by positivity])⟩
    have hβ_lt (n : ℕ) : β n < α :=
      max_lt hα_pos (by linarith [show (0 : ℝ) < ((n + 1 : ℝ))⁻¹ by positivity])
    have hβ_mono : Monotone β := fun m n hmn ↦ max_le_max_left 0 (sub_le_sub_left
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) α)
    let s : ℕ → Set ℝ := fun n ↦ {y : ℝ | cdf μ y ≤ β n}
    have hs_mono : Monotone s := fun m n hmn y hy ↦ (mem_ofPred_eq.mp hy).trans (hβ_mono hmn)
    have hs_union : (⋃ n : ℕ, s n) = {y : ℝ | cdf μ y < α} := by
      ext y; simp only [s, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩; exact hn.trans_lt (hβ_lt n)
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
        refine ⟨n, le_trans ?_ (le_max_right 0 _)⟩
        rw [one_div] at hn; linarith
    have hlim_meas :
        Tendsto (fun n ↦ μ.real (s n)) atTop (𝓝 (μ.real {y : ℝ | cdf μ y < α})) := by
      rw [← hs_union]
      have ht := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, s n))).comp
        (tendsto_measure_iUnion_atTop (μ := μ) hs_mono)
      simpa only [Function.comp_def, measureReal_def] using ht
    have hlim_val : Tendsto (fun n ↦ μ.real (s n)) atTop (𝓝 α) := by
      have heq : (fun n ↦ μ.real (s n)) = β :=
        funext fun n ↦ measureReal_cdf_le_eq μ (hβ_mem n)
      rw [heq]
      have hsub : Tendsto (fun n : ℕ ↦ α - ((n + 1 : ℝ))⁻¹) atTop (𝓝 (α - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      simpa only [sub_zero, max_eq_right hα.1] using
        (tendsto_const_nhds (x := (0 : ℝ))).max hsub
    exact tendsto_nhds_unique hlim_meas hlim_val

private lemma measureReal_cdf_ge_eq_one_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    μ.real {y : ℝ | α ≤ cdf μ y} = 1 - α := by
  have hm : MeasurableSet {y : ℝ | cdf μ y < α} :=
    (isOpen_lt (Measure.continuous_cdf_of_noAtoms μ) continuous_const).measurableSet
  have hcompl : {y : ℝ | α ≤ cdf μ y} = {y : ℝ | cdf μ y < α}ᶜ := by
    ext y; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hm, measureReal_cdf_lt_eq μ hα]

private lemma isProbabilityMeasure_withDensity_of_integral_one {G : Type*} [MeasurableSpace G]
    (ν : Measure G) {f₀ : G → ℝ} (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_int1 : ∫ x, f₀ x ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) := by
  have hf₀_int : Integrable f₀ ν := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hf₀_int1] at h0
    norm_num at h0
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf₀_int (Eventually.of_forall hf₀_nn), hf₀_int1,
    ENNReal.ofReal_one]

section RightHaarDef

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G]

/-- The **right-Haar Bayesian posterior** on a locally compact group `G` for reference density
`f₀` and left Haar measure `ν`:
`Q_z(dθ) = Δ(z)⁻¹ * f₀(θ⁻¹ * z) * ν.inv(dθ)`. -/
def rightHaarPosterior (ν : Measure G) (f₀ : G → ℝ) (z : G) : Measure G :=
  ((Measure.modularCharacterFun z : ℝ≥0∞)⁻¹) •
    (ν.inv).withDensity fun θ : G ↦ ENNReal.ofReal (f₀ (θ⁻¹ * z))

lemma rightHaarPosterior_def (ν : Measure G) (f₀ : G → ℝ) (z : G) :
    rightHaarPosterior ν f₀ z = ((Measure.modularCharacterFun z : ℝ≥0∞)⁻¹) •
      (ν.inv).withDensity fun θ : G ↦ ENNReal.ofReal (f₀ (θ⁻¹ * z)) := by rfl

end RightHaarDef

/-- Pushing `rightHaarPosterior ν f₀ z` forward along the pivotal map `θ ↦ θ⁻¹ * z` yields the
base sampling law `P_e = ν.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))`, canceling the modular
character factor. -/
theorem map_rightHaarPosterior_inv_mul_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] (f₀ : G → ℝ) (z : G) :
    (rightHaarPosterior ν f₀ z).map (fun θ : G ↦ θ⁻¹ * z) =
      ν.withDensity fun x : G ↦ ENNReal.ofReal (f₀ x) := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hreg_ν : ν.Regular := Measure.regular_of_isMulLeftInvariant hK_comp
    ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩ hK_comp.measure_lt_top.ne
  let φ : G ≃ᵐ G := (MeasurableEquiv.inv G).trans (MeasurableEquiv.mulRight z)
  have hφ_symm (u : G) : (φ.symm u)⁻¹ * z = u := by
    change φ (φ.symm u) = u
    exact φ.apply_symm_apply u
  have hmap_inv : (ν.inv).map φ = (Measure.modularCharacterFun z : ℝ≥0∞) • ν := by
    have hcomp : (ν.inv).map φ = ((ν.inv).map Inv.inv).map (· * z) := by
      change (ν.inv).map ((· * z) ∘ Inv.inv) = _
      exact (Measure.map_map (measurable_mul_const z) measurable_inv).symm
    rw [hcomp, ← Measure.inv_def, Measure.inv_inv,
      Measure.map_right_mul_eq_modularCharacter_smul_of_regular ν z,
      TauCeti.modularCharacter_apply, ENNReal.smul_def]
  have hpos : (Measure.modularCharacterFun z : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.coe_eq_zero]
    exact (Measure.modularCharacterFun_pos z).ne'
  rw [rightHaarPosterior_def, Measure.map_smul _ (measurable_inv.mul_const z).aemeasurable]
  change ((Measure.modularCharacterFun z : ℝ≥0∞)⁻¹) •
      ((ν.inv).withDensity fun θ ↦ ENNReal.ofReal (f₀ (θ⁻¹ * z))).map φ = _
  rw [MeasurableEquiv.map_withDensity φ ν.inv fun θ ↦ ENNReal.ofReal (f₀ (θ⁻¹ * z))]
  simp_rw [hφ_symm, hmap_inv, withDensity_smul_measure, smul_smul,
    ENNReal.inv_mul_cancel hpos ENNReal.coe_ne_top, one_smul]

/-- Under a nonnegative unit-integral reference density `f₀` wrt left Haar measure `ν`,
`rightHaarPosterior ν f₀ z` is a probability measure for every `z : G`. -/
theorem isProbabilityMeasure_rightHaarPosterior {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] {f₀ : G → ℝ}
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_int1 : ∫ x, f₀ x ∂ν = 1) (z : G) :
    IsProbabilityMeasure (rightHaarPosterior ν f₀ z) := by
  let _ : IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :=
    isProbabilityMeasure_withDensity_of_integral_one ν hf₀_nn hf₀_int1
  refine ⟨?_⟩
  have hmeas : Measurable (fun θ : G ↦ θ⁻¹ * z) := measurable_inv.mul_const z
  rw [← Set.preimage_univ (f := fun θ : G ↦ θ⁻¹ * z),
    ← Measure.map_apply hmeas MeasurableSet.univ,
    map_rightHaarPosterior_inv_mul_eq ν f₀ z, measure_univ]

/-- For an invariant group model `P θ = P_e.map (fun u ↦ θ * u)` with likelihood
`p θ z = f₀ (θ⁻¹ * z)`, the possibilistic IM contour equals the pivotal transform
`probToPossTransform P_e f₀ (θ⁻¹ * z)`. -/
theorem possibilisticIMContour_invariant_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) {f₀ : G → ℝ} (hf₀_meas : Measurable f₀)
    (hsup_pos : 0 < sSup (Set.range f₀)) (z θ : G) :
    let P_e : Measure G := ν.withDensity fun x : G ↦ ENNReal.ofReal (f₀ x)
    possibilisticIMContour (fun ϑ : G ↦ P_e.map (fun u : G ↦ ϑ * u))
      (fun ϑ w : G ↦ f₀ (ϑ⁻¹ * w)) z θ = probToPossTransform P_e f₀ (θ⁻¹ * z) := by
  intro P_e
  have hrange_eq (w : G) : Set.range (fun ϑ : G ↦ f₀ (ϑ⁻¹ * w)) = Set.range f₀ := by
    ext y; simp only [mem_range]
    refine ⟨fun ⟨ϑ, hϑ⟩ ↦ ⟨ϑ⁻¹ * w, hϑ⟩, fun ⟨u, hu⟩ ↦ ⟨w * u⁻¹, ?_⟩⟩
    simpa [_root_.mul_inv_rev, mul_assoc] using hu
  have hsub_iff (w : G) :
      relativeLikelihood (fun ϑ w ↦ f₀ (ϑ⁻¹ * w)) w θ ≤
        relativeLikelihood (fun ϑ w ↦ f₀ (ϑ⁻¹ * w)) z θ ↔
      f₀ (θ⁻¹ * w) ≤ f₀ (θ⁻¹ * z) := by
    rw [relativeLikelihood_def, relativeLikelihood_def, hrange_eq w, hrange_eq z]
    exact div_le_div_iff_of_pos_right hsup_pos
  rw [possibilisticIMContour_def, probToPossTransform_def]
  have hset : {w : G | relativeLikelihood (fun ϑ w ↦ f₀ (ϑ⁻¹ * w)) w θ ≤
      relativeLikelihood (fun ϑ w ↦ f₀ (ϑ⁻¹ * w)) z θ} =
      {w : G | f₀ (θ⁻¹ * w) ≤ f₀ (θ⁻¹ * z)} := by
    ext w; exact hsub_iff w
  have hm : MeasurableSet {w : G | f₀ (θ⁻¹ * w) ≤ f₀ (θ⁻¹ * z)} :=
    measurableSet_Iic.preimage (hf₀_meas.comp (measurable_const_mul θ⁻¹))
  have hpre : (fun u : G ↦ θ * u) ⁻¹' {w : G | f₀ (θ⁻¹ * w) ≤ f₀ (θ⁻¹ * z)} =
      {u : G | f₀ u ≤ f₀ (θ⁻¹ * z)} := by
    ext u; simp [inv_mul_cancel_left]
  rw [hset, Measure.real, Measure.map_apply (measurable_const_mul θ) hm, hpre, Measure.real]

/-- **Right-Haar Posterior = Exact Inner Probabilistic Approximation (`arXiv:2507.09007v2`, Section
4.2)**: in any invariant locally compact second-countable group model `P θ = P_e.map (θ * ·)` with
`p θ z = f₀ (θ⁻¹ * z)` and atomless reference law `P_e.map f₀`, `rightHaarPosterior ν f₀ z`
satisfies `IsInnerProbabilisticApprox (possibilisticIMContour P p) z (rightHaarPosterior ν f₀ z)`
for every `z : G`. -/
theorem isInnerProbabilisticApprox_rightHaarPosterior {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] {f₀ : G → ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₀_int1 : ∫ x, f₀ x ∂ν = 1)
    (hsup_pos : 0 < sSup (Set.range f₀))
    [NullSingletonClass ((ν.withDensity fun x : G ↦ ENNReal.ofReal (f₀ x)).map f₀)] (z : G) :
    let P_e : Measure G := ν.withDensity fun x : G ↦ ENNReal.ofReal (f₀ x)
    IsInnerProbabilisticApprox (possibilisticIMContour (fun ϑ : G ↦ P_e.map (fun u : G ↦ ϑ * u))
      (fun ϑ w : G ↦ f₀ (ϑ⁻¹ * w))) z (rightHaarPosterior ν f₀ z) := by
  intro P_e
  let _ : IsProbabilityMeasure P_e :=
    isProbabilityMeasure_withDensity_of_integral_one ν hf₀_nn hf₀_int1
  let _ : IsProbabilityMeasure (rightHaarPosterior ν f₀ z) :=
    isProbabilityMeasure_rightHaarPosterior ν hf₀_nn hf₀_int1 z
  let _ : IsProbabilityMeasure (P_e.map f₀) := inferInstance
  let π : G → G → ℝ := possibilisticIMContour (fun ϑ : G ↦ P_e.map (fun u : G ↦ ϑ * u))
    (fun ϑ w : G ↦ f₀ (ϑ⁻¹ * w))
  have hπ_eq (θ : G) : π z θ = probToPossTransform P_e f₀ (θ⁻¹ * z) :=
    possibilisticIMContour_invariant_eq ν hf₀_meas hsup_pos z θ
  have hπ_meas : Measurable (π z) := by
    have hfn : π z = (probToPossTransform P_e f₀) ∘ (fun θ : G ↦ θ⁻¹ * z) := funext hπ_eq
    rw [hfn]
    exact (measurable_probToPossTransform P_e hf₀_meas).comp (measurable_inv.mul_const z)
  have h01 : ∀ θ : G, 0 ≤ π z θ ∧ π z θ ≤ 1 := fun θ ↦ by
    rw [hπ_eq]
    exact ⟨probToPossTransform_nonneg P_e f₀ _, probToPossTransform_le_one P_e f₀ _⟩
  have hexact : ∀ α ∈ Icc (0 : ℝ) 1,
      (rightHaarPosterior ν f₀ z).real (imConfidenceSet π α z) = 1 - α := fun α hα ↦ by
    let S_u : Set G := {u : G | α ≤ cdf (P_e.map f₀) (f₀ u)}
    have hS_u_meas : MeasurableSet S_u :=
      measurableSet_Ici.preimage ((monotone_cdf (P_e.map f₀)).measurable.comp hf₀_meas)
    have hpre : imConfidenceSet π α z = (fun θ : G ↦ θ⁻¹ * z) ⁻¹' S_u := by
      ext θ
      rw [mem_imConfidenceSet_iff, hπ_eq,
        probToPossTransform_eq_cdf_map P_e hf₀_meas.aemeasurable]
      rfl
    have h1 : (rightHaarPosterior ν f₀ z).real (imConfidenceSet π α z) = P_e.real S_u := by
      rw [hpre, Measure.real,
        ← Measure.map_apply (measurable_inv.mul_const z) hS_u_meas,
        map_rightHaarPosterior_inv_mul_eq ν f₀ z, Measure.real]
    have hS_y : S_u = f₀ ⁻¹' {y : ℝ | α ≤ cdf (P_e.map f₀) y} := rfl
    have hSy_meas : MeasurableSet {y : ℝ | α ≤ cdf (P_e.map f₀) y} :=
      measurableSet_Ici.preimage (monotone_cdf (P_e.map f₀)).measurable
    rw [h1, hS_y, Measure.real, ← Measure.map_apply hf₀_meas hSy_meas, ← Measure.real,
      measureReal_cdf_ge_eq_one_sub (P_e.map f₀) hα]
  exact isInnerProbabilisticApprox_iff.mpr
    ⟨(mem_imCredalSet_iff_imConfidenceSet hπ_meas h01).mpr fun α hα ↦ (hexact α hα).ge, hexact⟩

private lemma measurable_mahalanobisForm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) : Measurable (mahalanobisForm S) := by
  rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop

private lemma map_sub_mahalanobisForm_multivariateGaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian m S).map (fun w : EuclideanSpace ℝ (Fin d) ↦
        mahalanobisForm S (w - m)) = chiSquaredMeasure d := by
  have hshift : (multivariateGaussian m S).map (fun w : EuclideanSpace ℝ (Fin d) ↦ w - m) =
      multivariateGaussian 0 S := by
    simpa [sub_eq_add_neg] using
      map_affine_multivariateGaussian m hS.posSemidef (1 : Matrix (Fin d) (Fin d) ℝ) (-m)
  change (multivariateGaussian m S).map (mahalanobisForm S ∘ fun w ↦ w - m) = _
  rw [← Measure.map_map (measurable_mahalanobisForm hS) (by fun_prop), hshift,
    map_mahalanobisForm_multivariateGaussian_zero hS, Fintype.card_fin]

/-- **Concrete Gaussian Location Specialization**: for `d ≥ 1` and `S.PosDef`, the multivariate
Gaussian posterior `N_d(z, S)` (the right-Haar / flat-Lebesgue Bayesian posterior for location model
`N_d(θ, S)`) is an exact inner probabilistic approximation of `possibilisticIMContour` at every
observation `z : EuclideanSpace ℝ (Fin d)`. -/
theorem isInnerProbabilisticApprox_gaussian_location {d : ℕ} [NeZero d]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ (Fin d)) :
    IsInnerProbabilisticApprox
      (possibilisticIMContour (fun θ ↦ multivariateGaussian θ S)
        (fun θ z ↦ multivariateGaussianPDFReal θ S z))
      z (multivariateGaussian z S) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by have := hS.det_pos; positivity
  have hsup (w : EuclideanSpace ℝ (Fin d)) :
      sSup (Set.range fun ϑ : EuclideanSpace ℝ (Fin d) ↦
        multivariateGaussianPDFReal ϑ S w) = c := by
    have hle (ϑ : EuclideanSpace ℝ (Fin d)) : multivariateGaussianPDFReal ϑ S w ≤ c := by
      rw [multivariateGaussianPDFReal_def]
      dsimp only
      refine mul_le_of_le_one_right hc_pos.le (Real.exp_le_one_iff.mpr ?_)
      have hmah : 0 ≤ mahalanobisForm S (w - ϑ) := mahalanobisForm_nonneg hS (w - ϑ)
      rw [mahalanobisForm_def] at hmah
      linarith
    have hself : multivariateGaussianPDFReal w S w = c := by
      rw [multivariateGaussianPDFReal_def]; simp [c]
    exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ϑ, rfl⟩; exact hle ϑ))
      (hself ▸ le_csSup ⟨c, by rintro _ ⟨ϑ, rfl⟩; exact hle ϑ⟩ (mem_range_self w))
  have hcontour (θ : EuclideanSpace ℝ (Fin d)) :
      possibilisticIMContour (fun ϑ ↦ multivariateGaussian ϑ S)
          (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w) z θ =
        gaussianPossibilityContour z S θ := by
    have hrel (x : EuclideanSpace ℝ (Fin d)) :
        relativeLikelihood (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w) x θ =
          Real.exp (-mahalanobisForm S (x - θ) / 2) := by
      rw [relativeLikelihood_def, hsup x, multivariateGaussianPDFReal_def, mahalanobisForm_def]
      dsimp only [c]
      rw [mul_div_cancel_left₀ _ hc_pos.ne']
    have hset : {w : EuclideanSpace ℝ (Fin d) |
        relativeLikelihood (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w) w θ ≤
          relativeLikelihood (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w) z θ} =
        (fun w ↦ mahalanobisForm S (w - θ)) ⁻¹' Ici (mahalanobisForm S (θ - z)) := by
      ext w
      simp only [mem_ofPred_eq, mem_preimage, mem_Ici, hrel w, hrel z, Real.exp_le_exp]
      rw [show mahalanobisForm S (z - θ) = mahalanobisForm S (θ - z) by
        rw [← mahalanobisForm_neg S (θ - z), neg_sub]]
      constructor <;> intro h <;> linarith
    have hmeas_θ : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ mahalanobisForm S (w - θ)) :=
      (measurable_mahalanobisForm hS).comp (by fun_prop)
    rw [possibilisticIMContour_def, hset, Measure.real,
      ← Measure.map_apply hmeas_θ measurableSet_Ici,
      map_sub_mahalanobisForm_multivariateGaussian hS θ, ← Measure.real,
      measureReal_Ici_chiSquaredMeasure d]
    let _ : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    simpa [Fintype.card_fin] using
      (gaussianPossibilityContour_eq_one_sub_cdf_chiSquared z hS θ).symm
  have hcredal : multivariateGaussian z S ∈
      possibilisticCredalSet (possibilisticIMContour (fun ϑ ↦ multivariateGaussian ϑ S)
        (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w) z) := by
    rw [show possibilisticIMContour (fun ϑ ↦ multivariateGaussian ϑ S)
        (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w) z = gaussianPossibilityContour z S from
      funext hcontour]
    rw [show gaussianPossibilityContour z S =
        probToPossTransform (multivariateGaussian z S) (multivariateGaussianPDFReal z S) from
      funext (gaussianPossibilityContour_def z S)]
    exact self_mem_possibilisticCredalSet_probToPossTransform (multivariateGaussian z S)
      (measurable_multivariateGaussianPDFReal z S)
  have hexact : ∀ α ∈ Icc (0 : ℝ) 1,
      (multivariateGaussian z S).real (imConfidenceSet
        (possibilisticIMContour (fun ϑ ↦ multivariateGaussian ϑ S)
          (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w)) α z) = 1 - α := fun α hα ↦ by
    let _ : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    let T : Set ℝ := {y : ℝ | cdf (chiSquaredMeasure d) y ≤ 1 - α}
    have hT_meas : MeasurableSet T :=
      measurableSet_Iic.preimage (monotone_cdf (chiSquaredMeasure d)).measurable
    have hpre : imConfidenceSet
        (possibilisticIMContour (fun ϑ ↦ multivariateGaussian ϑ S)
          (fun ϑ w ↦ multivariateGaussianPDFReal ϑ S w)) α z =
        (fun θ ↦ mahalanobisForm S (θ - z)) ⁻¹' T := by
      ext θ
      rw [mem_imConfidenceSet_iff, hcontour θ]
      have hg := gaussianPossibilityContour_eq_one_sub_cdf_chiSquared z hS θ
      rw [Fintype.card_fin] at hg
      rw [hg]
      simp only [T, mem_preimage, mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    let _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
      isProbabilityMeasure_chiSquaredMeasure hd_pos.le
    let _ : NullSingletonClass (chiSquaredMeasure d) := nullSingletonClass_chiSquaredMeasure hd_pos
    have hmeas_z : Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ mahalanobisForm S (θ - z)) :=
      (measurable_mahalanobisForm hS).comp (by fun_prop)
    rw [hpre, Measure.real, ← Measure.map_apply hmeas_z hT_meas,
      map_sub_mahalanobisForm_multivariateGaussian hS z, ← Measure.real]
    exact measureReal_cdf_le_eq (chiSquaredMeasure d) ⟨sub_nonneg.mpr hα.2, sub_le_self 1 hα.1⟩
  exact isInnerProbabilisticApprox_iff.mpr ⟨hcredal, hexact⟩

end RightHaarPosterior

end Papers.arxiv_2507_09007
