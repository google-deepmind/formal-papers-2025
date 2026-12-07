module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit
   Giloni, Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization
   of Diffusion Models through $p$-Laplace Analysis: Estimators, Bounds and Applications",
   arXiv:2505.08246, https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit Giloni,
Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization of Diffusion
Models through p-Laplace Analysis: Estimators, Bounds and Applications", arXiv:2505.08246 (v2),
https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2025-2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, Disclaimer
of Warranties and Limitation of Liability, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2505_08246.PLaplaceOperators

import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Volume and Boundary `p`-Laplace Estimators, Gauss–Green Equivalence, and Inward Flux

This module formalizes the continuous volume-averaged and boundary-flux-averaged `p`-Laplace
estimators, their equivalence via the canonical `d`-dimensional ball Gauss–Green theorem
(`MeasureTheory.integral_fderivDivergence_ball_eq_sphere`), the discrete Monte Carlo volume and
boundary estimators, `1`-Laplace magnitude-error invariance, and strict negativity under
inward-pointing score fields from Sections 3.1, 3.4, 4.2, and 4.5 of `arXiv:2505.08246v2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2505_08246`:

* `avgVolumePLaplace`, `avgBoundaryPLaplace`, `avgVolumePLaplace_eq_avgBoundaryPLaplace`,
  `avgVolumePLaplace_eq_avgBoundaryPLaplace_of_contDiff`,
  `contDiff_pLaplaceVec_comp_of_ne_zero`, `avgVolumePLaplace_eq_avgBoundaryPLaplace_of_ne_zero`
* `mcVolumePLaplace`, `mcBoundaryPLaplace`, `unnormalizedMcBoundaryPLaplace`,
  `mcBoundaryPLaplace_eq_mul_unnormalized`,
  `mcBoundaryPLaplace_eq_dim_div_radius_mul_unnormalized`,
  `mcBoundaryPLaplace_lt_iff_unnormalized_lt`
* `pLaplaceVec_one_smul_of_pos`, `avgBoundaryPLaplace_one_congr_pos_smul`,
  `unnormalizedMcBoundaryPLaplace_one_congr_pos_smul`, `mcBoundaryPLaplace_one_congr_pos_smul`
* `inner_pLaplaceVec_outwardUnitNormal_neg_of_inward`, `avgBoundaryPLaplace_neg_of_inward`,
  `unnormalizedMcBoundaryPLaplace_neg_of_inward`, `mcBoundaryPLaplace_neg_of_inward`

## Source correspondence

* `jmiv_submission.tex`, Section 3.1 (line 269), Section 3.4
  (lines 352–389, Eqs. (10)–(11) `\label{eq:volume_formulation}`), Section 4.2 (line 488), and
  Section 4.5 (line 573).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2505_08246

/-! ### Section 3.4: Volume and boundary integral formulations via ball Gauss–Green -/

/-- The volume-averaged `p`-Laplace estimator on `B_R(x_0)`:
`overline{Δ_p s}(x_0) = |B_R(x_0)|⁻¹ ∫_{B_R(x_0)} div (‖s(x)‖^{p - 2} s(x)) dx`
(Section 3.4 lines 354–357). -/
def avgVolumePLaplace {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℝ :=
  (ballVolume x₀ R)⁻¹ * ∫ x in ball x₀ R, pLaplaceField p s x

/-- Definitional unfolding of `avgVolumePLaplace`. -/
theorem avgVolumePLaplace_def {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    avgVolumePLaplace p s x₀ R =
      (ballVolume x₀ R)⁻¹ * ∫ x in ball x₀ R, pLaplaceField p s x := by rfl

/-- The boundary-flux-averaged `p`-Laplace estimator on `∂B_R(x_0)`:
`overline{Δ_p s}(x_0) = |B_R(x_0)|⁻¹ ∫_{∂B_R(x_0)} ⟪‖s(y)‖^{p - 2} s(y), n(y)⟫ dℋ^{d - 1}(y)`
(Section 3.4 line 360). -/
def avgBoundaryPLaplace {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) : ℝ :=
  (ballVolume x₀ R)⁻¹ *
    ∫ y in sphere x₀ R, ⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ ∂μHE[d - 1]

/-- Definitional unfolding of `avgBoundaryPLaplace`. -/
theorem avgBoundaryPLaplace_def {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    avgBoundaryPLaplace p s x₀ R =
      (ballVolume x₀ R)⁻¹ *
        ∫ y in sphere x₀ R, ⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ ∂μHE[d - 1] := by rfl

/-- Equivalence of the volume-averaged and boundary-flux-averaged `p`-Laplace formulations on
`B_R(x_0) ⊂ ℝ^d` (`d ≥ 1`, `R > 0`) under minimal boundary continuity: whenever the flux field
`y ↦ pLaplaceVec p (s y)` lies in `C(closedBall x₀ R) ∩ C^1(ball x₀ R)` with integrable divergence
on `ball x₀ R`, the volume and boundary estimators agree (Section 3.4 lines 354–362), directly by
the canonical `d`-dimensional ball Gauss–Green theorem
`MeasureTheory.integral_fderivDivergence_ball_eq_sphere`. -/
theorem avgVolumePLaplace_eq_avgBoundaryPLaplace {d : ℕ} [NeZero d] (p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn (fun y ↦ pLaplaceVec p (s y)) (closedBall x₀ R))
    (hdiff : ContDiffOn ℝ 1 (fun y ↦ pLaplaceVec p (s y)) (ball x₀ R))
    (hint : IntegrableOn (pLaplaceField p s) (ball x₀ R) volume) :
    avgVolumePLaplace p s x₀ R = avgBoundaryPLaplace p s x₀ R := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))
  have hint' : IntegrableOn (fderivDivergence fun y ↦ pLaplaceVec p (s y)) (ball x₀ R) volume := by
    rwa [← funext (pLaplaceField_def p s)]
  simp_rw [avgVolumePLaplace_def, avgBoundaryPLaplace_def, pLaplaceField_def, outwardUnitNormal_def]
  rw [PaperLib.MeasureTheory.integral_fderivDivergence_ball_eq_sphere hd x₀ hR hcont hdiff hint']

/-- Equivalence of the volume-averaged and boundary-flux-averaged `p`-Laplace formulations when
the flux field `y ↦ pLaplaceVec p (s y)` is globally `C^1` on `ℝ^d` (Section 3.4 lines 354–362). -/
theorem avgVolumePLaplace_eq_avgBoundaryPLaplace_of_contDiff {d : ℕ} [NeZero d] (p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ContDiff ℝ 1 (fun y ↦ pLaplaceVec p (s y))) :
    avgVolumePLaplace p s x₀ R = avgBoundaryPLaplace p s x₀ R := by
  have hint : IntegrableOn (pLaplaceField p s) (ball x₀ R) volume := by
    rw [funext (pLaplaceField_def p s)]
    exact ((continuous_fderivDivergence_of_contDiff hs).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
  exact avgVolumePLaplace_eq_avgBoundaryPLaplace p x₀ hR hs.continuous.continuousOn hs.contDiffOn
    hint

/-- If a vector field `s : E → F` is `C^1` and nowhere vanishing, then `y ↦ pLaplaceVec p (s y)`
is `C^1` for every real exponent `p ∈ ℝ`. -/
theorem contDiff_pLaplaceVec_comp_of_ne_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (p : ℝ)
    {s : E → F} (hs : ContDiff ℝ 1 s) (hne : ∀ y, s y ≠ 0) :
    ContDiff ℝ 1 (fun y ↦ pLaplaceVec p (s y)) := by
  have hsq : ContDiff ℝ 1 (fun y ↦ ‖s y‖ ^ 2) := (contDiff_norm_sq ℝ).comp hs
  have hrpow : ContDiff ℝ 1 (fun y ↦ (‖s y‖ ^ 2) ^ ((p - 2) / 2)) :=
    contDiff_iff_contDiffAt.mpr fun y ↦
      (hsq.contDiffAt).rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne y)))
  have heq : (fun y ↦ pLaplaceVec p (s y)) =
      fun y ↦ (‖s y‖ ^ 2) ^ ((p - 2) / 2) • s y := by
    ext y
    rw [pLaplaceVec_def, ← Real.rpow_natCast ‖s y‖ 2, ← Real.rpow_mul (norm_nonneg (s y)),
      show (2 : ℕ) * ((p - 2) / 2) = p - 2 by push_cast; ring]
  rw [heq]
  exact hrpow.smul hs

/-- Equivalence of the volume-averaged and boundary-flux-averaged `p`-Laplace formulations on
`B_R(x_0) ⊂ ℝ^d` (`d ≥ 1`, `R > 0`) for any nowhere-vanishing `C^1` score field `s` and any
`p ∈ ℝ`. -/
theorem avgVolumePLaplace_eq_avgBoundaryPLaplace_of_ne_zero {d : ℕ} [NeZero d] (p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ContDiff ℝ 1 s) (hne : ∀ y, s y ≠ 0) :
    avgVolumePLaplace p s x₀ R = avgBoundaryPLaplace p s x₀ R :=
  avgVolumePLaplace_eq_avgBoundaryPLaplace_of_contDiff p x₀ hR
    (contDiff_pLaplaceVec_comp_of_ne_zero p hs hne)

/-! ### Sections 3.4, 4.2 & 4.5: Discrete Monte Carlo estimators, `1`-Laplace invariance, and
inward flux -/

/-- Discrete Monte Carlo volume integral estimator of the local average `p`-Laplace over `N`
points sampled in `B_R(x_0)` (Section 3.4 Eq. (10) `\label{eq:volume_formulation}`):
`N⁻¹ ∑_{i=1}^N div (‖s(x_i)‖^{p - 2} s(x_i))`. -/
def mcVolumePLaplace {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, pLaplaceField p s (pts i)

/-- Definitional unfolding of `mcVolumePLaplace`. -/
theorem mcVolumePLaplace_def {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcVolumePLaplace p s pts = (N : ℝ)⁻¹ * ∑ i : Fin N, pLaplaceField p s (pts i) := by rfl

/-- Discrete Monte Carlo boundary integral estimator of the local average `p`-Laplace over `N`
points sampled on `∂B_R(x_0)` (Section 3.4 Eq. (11) `\label{eq:boundary_formulation}`):
`(|∂B_R(x_0)| / |B_R(x_0)|) (N⁻¹ ∑_{i=1}^N ⟪‖s(y_i)‖^{p - 2} s(y_i), n(y_i)⟫)`. -/
def mcBoundaryPLaplace {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (sphereSurfaceArea x₀ R / ballVolume x₀ R) *
    ((N : ℝ)⁻¹ * ∑ i : Fin N, ⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ)

/-- Definitional unfolding of `mcBoundaryPLaplace`. -/
theorem mcBoundaryPLaplace_def {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcBoundaryPLaplace p s x₀ R pts =
      (sphereSurfaceArea x₀ R / ballVolume x₀ R) *
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ) := by rfl

/-- The unnormalized discrete Monte Carlo boundary `p`-Laplace estimator obtained by omitting the
uniform geometric factor `|∂B_R(x_0)| / |B_R(x_0)|` across samples of fixed neighborhood radius
(Section 4.5 line 573). -/
def unnormalizedMcBoundaryPLaplace {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ

/-- Definitional unfolding of `unnormalizedMcBoundaryPLaplace`. -/
theorem unnormalizedMcBoundaryPLaplace_def {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    unnormalizedMcBoundaryPLaplace p s x₀ pts =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        ⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ := by rfl

/-- Factorization of `mcBoundaryPLaplace` into the geometric surface-to-volume ratio times
`unnormalizedMcBoundaryPLaplace`. -/
theorem mcBoundaryPLaplace_eq_mul_unnormalized {d : ℕ} (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcBoundaryPLaplace p s x₀ R pts =
      (sphereSurfaceArea x₀ R / ballVolume x₀ R) *
        unnormalizedMcBoundaryPLaplace p s x₀ pts := by rfl

/-- Explicit `(d / R)` prefactor formula for `mcBoundaryPLaplace` when `d ≥ 1` and `R > 0`. -/
theorem mcBoundaryPLaplace_eq_dim_div_radius_mul_unnormalized {d : ℕ} [NeZero d] (p : ℝ)
    (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    mcBoundaryPLaplace p s x₀ R pts =
      ((d : ℝ) / R) * unnormalizedMcBoundaryPLaplace p s x₀ pts := by
  rw [mcBoundaryPLaplace_eq_mul_unnormalized, sphereSurfaceArea_div_ballVolume x₀ hR]

/-- Omitting the positive geometric factor `|∂B_R(x_0)| / |B_R(x_0)|` (`d ≥ 1`, `R > 0`) preserves
strict rankings between Monte Carlo boundary `p`-Laplace estimates (Section 4.5 line 573). -/
theorem mcBoundaryPLaplace_lt_iff_unnormalized_lt {d : ℕ} [NeZero d] (p : ℝ)
    (s₁ s₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {N₁ N₂ : ℕ} (pts₁ : Fin N₁ → EuclideanSpace ℝ (Fin d))
    (pts₂ : Fin N₂ → EuclideanSpace ℝ (Fin d)) :
    mcBoundaryPLaplace p s₁ x₀ R pts₁ < mcBoundaryPLaplace p s₂ x₀ R pts₂ ↔
      unnormalizedMcBoundaryPLaplace p s₁ x₀ pts₁ <
        unnormalizedMcBoundaryPLaplace p s₂ x₀ pts₂ := by
  rw [mcBoundaryPLaplace_eq_mul_unnormalized, mcBoundaryPLaplace_eq_mul_unnormalized]
  exact mul_lt_mul_iff_right₀
    (div_pos (sphereSurfaceArea_pos x₀ hR) (ballVolume_pos x₀ hR))

/-- **Magnitude invariance of the `1`-Laplace nonlinearity (`p = 1`).**
For any positive scalar `c > 0` and vector `ξ ∈ E`, `pLaplaceVec 1 (c • ξ) = pLaplaceVec 1 ξ`
(Section 4.2 line 488). -/
theorem pLaplaceVec_one_smul_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (ξ : E) :
    pLaplaceVec 1 (c • ξ) = pLaplaceVec 1 ξ := by
  rw [pLaplaceVec_smul_real 1 c ξ, abs_of_pos hc, show (1 : ℝ) - 2 = -1 by ring,
    Real.rpow_neg_one, mul_inv_cancel₀ hc.ne', one_smul]

/-- **Magnitude-error invariance of the continuous `1`-Laplace boundary estimator**
(Section 4.2 line 488): if an approximated score field `sHat` has the same direction as `s` on
`∂B_R(x_0)` (`sHat y = scale y • s y` with `scale y > 0`), then
`avgBoundaryPLaplace 1 sHat x₀ R = avgBoundaryPLaplace 1 s x₀ R`. -/
theorem avgBoundaryPLaplace_one_congr_pos_smul {d : ℕ}
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {scale : EuclideanSpace ℝ (Fin d) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (hscale : ∀ y ∈ sphere x₀ R, 0 < scale y ∧ sHat y = scale y • s y) :
    avgBoundaryPLaplace 1 sHat x₀ R = avgBoundaryPLaplace 1 s x₀ R := by
  rw [avgBoundaryPLaplace, avgBoundaryPLaplace]
  congr 1
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
  obtain ⟨hpos, heq⟩ := hscale y hy
  rw [heq, pLaplaceVec_one_smul_of_pos hpos]

/-- **Magnitude-error invariance of the unnormalized discrete Monte Carlo `1`-Laplace boundary
estimator** (Section 4.2 line 488 and Section 4.5 line 573). -/
theorem unnormalizedMcBoundaryPLaplace_one_congr_pos_smul {d : ℕ}
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d))
    {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin d)} {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i ∧ sHat (pts i) = scale i • s (pts i)) :
    unnormalizedMcBoundaryPLaplace 1 sHat x₀ pts =
      unnormalizedMcBoundaryPLaplace 1 s x₀ pts := by
  rw [unnormalizedMcBoundaryPLaplace, unnormalizedMcBoundaryPLaplace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hpos, heq⟩ := hscale i
  rw [heq, pLaplaceVec_one_smul_of_pos hpos]

/-- **Magnitude-error invariance of the discrete Monte Carlo `1`-Laplace boundary estimator**
(Section 4.2 line 488): pointwise positive rescaling of the score vectors at the sphere sample
points leaves `mcBoundaryPLaplace 1` unchanged. -/
theorem mcBoundaryPLaplace_one_congr_pos_smul {d : ℕ}
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin d)} {scale : Fin N → ℝ}
    (hscale : ∀ i : Fin N, 0 < scale i ∧ sHat (pts i) = scale i • s (pts i)) :
    mcBoundaryPLaplace 1 sHat x₀ R pts = mcBoundaryPLaplace 1 s x₀ R pts := by
  rw [mcBoundaryPLaplace_eq_mul_unnormalized, mcBoundaryPLaplace_eq_mul_unnormalized,
    unnormalizedMcBoundaryPLaplace_one_congr_pos_smul x₀ hscale]

/-- If a score vector `s y` points strictly inward toward the ball center `x₀`
(`⟪s y, y - x₀⟫ < 0`), then its `p`-Laplace boundary flux integrand
`⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫` is strictly negative for every `p ∈ ℝ`
(Section 3.1 line 269). -/
theorem inner_pLaplaceVec_outwardUnitNormal_neg_of_inward {d : ℕ} (p : ℝ)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ y : EuclideanSpace ℝ (Fin d)} (hin : ⟪s y, y - x₀⟫_ℝ < 0) :
    ⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ < 0 := by
  have hs_ne : s y ≠ 0 := fun h0 ↦ by simp [h0] at hin
  have hy_ne : y - x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hin
  rw [pLaplaceVec_def, outwardUnitNormal_def, real_inner_smul_left, real_inner_smul_right]
  have h1 : 0 < ‖s y‖ ^ (p - 2) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hs_ne) _
  have h2 : 0 < ‖y - x₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hy_ne)
  exact mul_neg_of_pos_of_neg h1 (mul_neg_of_pos_of_neg h2 hin)

/-- Around a local maximum where a continuous score field `s` points strictly inward everywhere on
`∂B_R(x_0)` (`⟪s y, y - x₀⟫ < 0`), the continuous boundary-averaged `p`-Laplace estimator is
strictly negative for every `p ∈ ℝ` (Section 3.1 line 269). -/
theorem avgBoundaryPLaplace_neg_of_inward {d : ℕ} [NeZero d] (p : ℝ)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hs_cont : ContinuousOn s (sphere x₀ R))
    (hin : ∀ y ∈ sphere x₀ R, ⟪s y, y - x₀⟫_ℝ < 0) :
    avgBoundaryPLaplace p s x₀ R < 0 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ -⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ
  have hf_cont : ContinuousOn f (sphere x₀ R) := by
    refine ContinuousOn.neg (ContinuousOn.inner ?_ ?_)
    · simp_rw [pLaplaceVec_def]
      intro y hy
      have hs_ne : s y ≠ 0 := fun h0 ↦ by simpa [h0] using hin y hy
      exact ((hs_cont y hy).norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hs_ne))).smul
        (hs_cont y hy)
    · rw [funext (outwardUnitNormal_def x₀)]
      intro y hy
      have hy_ne : ‖y - x₀‖ ≠ 0 := by rw [mem_sphere_iff_norm.mp hy]; exact hR.ne'
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).norm.inv₀ hy_ne).smul
        (continuousWithinAt_id.sub continuousWithinAt_const)
  have hne : (sphere x₀ R).Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin d) :=
      EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1
    refine ⟨x₀ + R • e0, ?_⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    simp [e0]
  obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere x₀ R).exists_isMinOn hne hf_cont
  have hpos_min : 0 < f y₀ :=
    neg_pos.mpr (inner_pLaplaceVec_outwardUnitNormal_neg_of_inward p (hin y₀ hy₀))
  have hfin_sph : μHE[d - 1] (sphere x₀ R) < ⊤ := by
    let Ed := EuclideanSpace ℝ (Fin d)
    have hfin : d - 1 = finrank ℝ Ed - 1 := by rw [finrank_euclideanSpace_fin]
    rw [hfin, TauCeti.euclideanHausdorffMeasure_sphere x₀ hR, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have : Fact (μHE[d - 1] (sphere x₀ R) < ⊤) := ⟨hfin_sph⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere x₀ R).exists_bound_of_continuousOn hf_cont
  have hf_int : IntegrableOn f (sphere x₀ R) μHE[d - 1] := by
    refine Integrable.mono' (integrable_const C)
      (hf_cont.aestronglyMeasurable isClosed_sphere.measurableSet) ?_
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
    exact hC y hy
  have hint_pos : 0 < ∫ y in sphere x₀ R, f y ∂μHE[d - 1] := by
    have hle : (∫ _y in sphere x₀ R, f y₀ ∂μHE[d - 1]) ≤
        ∫ y in sphere x₀ R, f y ∂μHE[d - 1] := by
      refine integral_mono_ae (integrable_const _) hf_int ?_
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
      exact hmin hy
    rw [setIntegral_const, Measure.real, ← sphereSurfaceArea_def, smul_eq_mul] at hle
    exact (mul_pos (sphereSurfaceArea_pos x₀ hR) hpos_min).trans_le hle
  have hint_neg :
      (∫ y in sphere x₀ R, ⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ ∂μHE[d - 1]) < 0 := by
    have hneg : (∫ y in sphere x₀ R, f y ∂μHE[d - 1]) =
        -(∫ y in sphere x₀ R, ⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ ∂μHE[d - 1]) :=
      integral_neg _
    linarith
  rw [avgBoundaryPLaplace_def]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (ballVolume_pos x₀ hR)) hint_neg

/-- Around a local maximum where all sampled score vectors point strictly inward toward `x₀`
(`⟪s (pts i), pts i - x₀⟫ < 0`), the unnormalized Monte Carlo boundary `p`-Laplace estimator is
strictly negative (Section 3.1 line 269). -/
theorem unnormalizedMcBoundaryPLaplace_neg_of_inward {d : ℕ} (p : ℝ)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) {N : ℕ} (hN : 0 < N)
    {pts : Fin N → EuclideanSpace ℝ (Fin d)}
    (hin : ∀ i : Fin N, ⟪s (pts i), pts i - x₀⟫_ℝ < 0) :
    unnormalizedMcBoundaryPLaplace p s x₀ pts < 0 := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [unnormalizedMcBoundaryPLaplace]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (Finset.sum_neg (fun i _ ↦ inner_pLaplaceVec_outwardUnitNormal_neg_of_inward p (hin i))
      Finset.univ_nonempty)

/-- Around a local maximum where all sampled score vectors point strictly inward toward `x₀`
(`⟪s (pts i), pts i - x₀⟫ < 0`), the Monte Carlo boundary `p`-Laplace estimator is strictly
negative (Section 3.1 line 269). -/
theorem mcBoundaryPLaplace_neg_of_inward {d : ℕ} [NeZero d] (p : ℝ)
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {pts : Fin N → EuclideanSpace ℝ (Fin d)}
    (hin : ∀ i : Fin N, ⟪s (pts i), pts i - x₀⟫_ℝ < 0) :
    mcBoundaryPLaplace p s x₀ R pts < 0 := by
  rw [mcBoundaryPLaplace_eq_mul_unnormalized]
  exact mul_neg_of_pos_of_neg
    (div_pos (sphereSurfaceArea_pos x₀ hR) (ballVolume_pos x₀ hR))
    (unnormalizedMcBoundaryPLaplace_neg_of_inward p x₀ hN hin)

end Papers.arxiv_2505_08246

end
