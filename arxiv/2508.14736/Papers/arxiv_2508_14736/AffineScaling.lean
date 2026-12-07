module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14736.EnergySetup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# Affine Rescaling of `W^{1,2}` Energy Minimizers

This module formalizes Section 2.2 ("Scaling") of *Borderline regularity in singular free
boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean axioms. For
`x₀ ∈ ℝ^{n + 1}` and scaling factors `a, b > 0`, we construct the pullback operator
`Papers.«arxiv-2508.14736».affinePullbackW1p` along `x ↦ x₀ + a • x` and the ball rescaling
`w(x) = u(x₀ + a • x) / b` (`Papers.«arxiv-2508.14736».rescaleW1p`), prove the change-of-variables
identity for `dirichletPotentialEnergy`, establish scaling invariance of global and local energy
minimizers (`\label{scaling of functional}`), and record the rescaled potential bound for `a = r`,
`b = r ^ β` (`\eqref{august}`).

## Main declarations

* `Papers.«arxiv-2508.14736».hasFDerivAt_affineMap`,
  `Papers.«arxiv-2508.14736».fderiv_affineMap`,
  `Papers.«arxiv-2508.14736».det_fderiv_affineMap`,
  `Papers.«arxiv-2508.14736».norm_fderiv_affineMap`,
  `Papers.«arxiv-2508.14736».differentiableOn_affineMap`,
  `Papers.«arxiv-2508.14736».injective_affineMap`,
  `Papers.«arxiv-2508.14736».mapsTo_affineMap_ball`,
  `Papers.«arxiv-2508.14736».image_affineMap_ball`: calculus and mapping properties of
  `y ↦ x₀ + a • y`.
* `Papers.«arxiv-2508.14736».affineImageOpen`,
  `Papers.«arxiv-2508.14736».coe_affineImageOpen`,
  `Papers.«arxiv-2508.14736».mem_affineImageOpen`: open image of a domain under `y ↦ x₀ + a • y`.
* `Papers.«arxiv-2508.14736».affinePullbackW1p`,
  `Papers.«arxiv-2508.14736».value_affinePullbackW1p_ae`,
  `Papers.«arxiv-2508.14736».gradient_affinePullbackW1p_ae`,
  `Papers.«arxiv-2508.14736».affinePullbackW1p_mem_w1p0Submodule`,
  `Papers.«arxiv-2508.14736».affinePullbackW1p_inverse_left`,
  `Papers.«arxiv-2508.14736».affinePullbackW1p_inverse_right`,
  `Papers.«arxiv-2508.14736».affinePullbackW1p_mem_w1p0Submodule_iff`: affine pullback on `W^{1,2}`
  and preservation of `W^{1,2}_0`.
* `Papers.«arxiv-2508.14736».rescaleW1p`,
  `Papers.«arxiv-2508.14736».rescaleW1p_def`,
  `Papers.«arxiv-2508.14736».value_rescaleW1p_ae`,
  `Papers.«arxiv-2508.14736».gradient_rescaleW1p_ae`: rescaling `w(x) = u(x₀ + a • x) / b` from
  `B_a(x₀)` to `B_1(0)`.
* `Papers.«arxiv-2508.14736».dirichletPotentialEnergy_eq_affinePullback`,
  `Papers.«arxiv-2508.14736».dirichletPotentialEnergy_eq_rescaleW1p`: change-of-variables identities
  for `dirichletPotentialEnergy`.
* `Papers.«arxiv-2508.14736».isEnergyMinimizer_affinePullback_iff`,
  `Papers.«arxiv-2508.14736».isEnergyMinimizer_rescaleW1p_iff`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_rescaleW1p_iff`,
  `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_rescaleW1p_restrictL`: scaling invariance of
  global and local energy minimizers.
* `Papers.«arxiv-2508.14736».abs_rescaledPotential_le_of_rpow`: the rescaled potential bound
  `|(r / r^β)² σ(x₀ + r • x, r^β t)| ≤ |σ(x₀ + r • x, r^β t)|` for `0 < r ≤ 1` and `β ≤ 1`.

## Source correspondence

Corresponds to Section 2.2 ("Scaling") of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* `\label{scaling of functional}`: `rescaleW1p`, `dirichletPotentialEnergy_eq_rescaleW1p`,
  `isEnergyMinimizer_rescaleW1p_iff`, `isLocalEnergyMinimizer_rescaleW1p_iff`,
  `isLocalEnergyMinimizer_rescaleW1p_restrictL`.
* `\eqref{august}`: `abs_rescaledPotential_le_of_rpow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open MeasureTheory Set TopologicalSpace TauCeti
open scoped Distributions ENNReal InnerProductSpace

section Scaling

variable {n : ℕ}

/-! ### Calculus and mapping properties of `y ↦ x₀ + a • y` -/

/-- The affine scaling map `y ↦ x₀ + a • y` has Fréchet derivative `a • id` everywhere. -/
theorem hasFDerivAt_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y)
      (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • y)
      (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) x :=
    (hasFDerivAt_id x).const_smul a
  convert (hasFDerivAt_const x₀ x).add h1 using 1
  simp

/-- The Fréchet derivative of `y ↦ x₀ + a • y` is `a • id`. -/
theorem fderiv_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) x =
      a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (hasFDerivAt_affineMap x₀ a x).fderiv

/-- The Jacobian determinant of `y ↦ x₀ + a • y` on `ℝ^{n + 1}` is `a ^ (n + 1)`. -/
theorem det_fderiv_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) x).det = a ^ (n + 1) := by
  rw [fderiv_affineMap, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin]

/-- For `a > 0`, the operator norm of the derivative of `y ↦ x₀ + a • y` is `a`. -/
theorem norm_fderiv_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) x‖ = a := by
  rw [fderiv_affineMap, norm_smul, Real.norm_of_nonneg ha.le,
    ContinuousLinearMap.norm_id, mul_one]

/-- The affine scaling map `y ↦ x₀ + a • y` is differentiable on every set. -/
theorem differentiableOn_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (a : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    DifferentiableOn ℝ (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) s :=
  fun x _ ↦ (hasFDerivAt_affineMap x₀ a x).differentiableAt.differentiableWithinAt

/-- For `a > 0`, the affine scaling map `y ↦ x₀ + a • y` is injective. -/
theorem injective_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a) :
    Function.Injective (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) :=
  (add_right_injective x₀).comp (smul_right_injective _ ha.ne')

/-- For `a > 0`, `y ↦ x₀ + a • y` maps `B_1(0)` into `B_a(x₀)`. -/
theorem mapsTo_affineMap_ball (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a) :
    MapsTo (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y)
      (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (ballOpen x₀ a : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro y hy
  simp only [coe_ballOpen, Metric.mem_ball, dist_eq_norm,
    sub_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le] at hy ⊢
  calc a * ‖y‖ < a * 1 := mul_lt_mul_of_pos_left hy ha
    _ = a := mul_one a

/-- For `a > 0`, the image of `B_1(0)` under `y ↦ x₀ + a • y` is `B_a(x₀)`. -/
theorem image_affineMap_ball (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a) :
    (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) ''
        (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (ballOpen x₀ a : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  ext z
  simp only [Set.mem_image, coe_ballOpen, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    rw [sub_zero] at hy
    calc a * ‖y‖ < a * 1 := mul_lt_mul_of_pos_left hy ha
      _ = a := mul_one a
  · intro hz
    refine ⟨a⁻¹ • (z - x₀), ?_, ?_⟩
    · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
      exact (inv_mul_lt_iff₀ ha).2 (by simpa using hz)
    · rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]

/-! ### Open images and affine pullback on `W^{1,2}` -/

private theorem isOpen_image_affineMap (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsOpen ((fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) ''
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have heq :
      (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • y) ''
          (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (fun z ↦ a⁻¹ • (z - x₀)) ⁻¹' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne'] using hy
    · intro hz
      exact ⟨a⁻¹ • (z - x₀), hz,
        by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]⟩
  rw [heq]
  exact U.isOpen.preimage ((continuous_id.sub continuous_const).const_smul a⁻¹)

/-- The open image of `U` under the affine map `x ↦ x₀ + a • x` for `a > 0`. -/
def affineImageOpen (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨(fun y ↦ x₀ + a • y) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    isOpen_image_affineMap x₀ ha⟩

/-- Underlying set of `affineImageOpen`. -/
@[simp, grind =]
theorem coe_affineImageOpen (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    (U : Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
    (affineImageOpen x₀ ha U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (fun y ↦ x₀ + a • y) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by rfl

/-- Membership characterization for `affineImageOpen`. -/
@[simp]
theorem mem_affineImageOpen {x₀ y : EuclideanSpace ℝ (Fin (n + 1))} {a : ℝ} {ha : 0 < a}
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} :
    y ∈ affineImageOpen x₀ ha U ↔ ∃ x ∈ U, x₀ + a • x = y := by rfl

/-- Pullback of a Sobolev function along the affine map `x ↦ x₀ + a • x` with `a > 0`. -/
def affinePullbackW1p (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    W1p volume V 2 →L[ℝ] W1p volume U 2 :=
  W1p.compL (fun x ↦ x₀ + a • x) (by norm_num)
    (differentiableOn_affineMap x₀ a (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (injective_affineMap x₀ ha).injOn hmap
    (fun x _ ↦ le_of_eq (norm_fderiv_affineMap x₀ ha x)) (pow_pos ha (n + 1))
    (fun x _ ↦ by rw [det_fderiv_affineMap, abs_of_pos (pow_pos ha (n + 1))])

/-- Almost everywhere on `U`, the value of `affinePullbackW1p` is `x ↦ u(x₀ + a • x)`. -/
theorem value_affinePullbackW1p_ae (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p volume V 2) :
    W1p.value (affinePullbackW1p x₀ ha hmap u) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ W1p.value u (x₀ + a • x) := by
  rw [affinePullbackW1p]
  exact W1p.value_compL_ae _ _ _ _ _ _ _ _ u

/-- Almost everywhere on `U`, the weak gradient of `affinePullbackW1p` is
`x ↦ a • ∇u(x₀ + a • x)`. -/
theorem gradient_affinePullbackW1p_ae (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p volume V 2) :
    W1p.gradient (affinePullbackW1p x₀ ha hmap u) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ a • W1p.gradient u (x₀ + a • x) := by
  rw [affinePullbackW1p]
  filter_upwards [W1p.gradient_compL_ae (fun x ↦ x₀ + a • x) (by norm_num)
    (differentiableOn_affineMap x₀ a (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (injective_affineMap x₀ ha).injOn hmap
    (fun x _ ↦ le_of_eq (norm_fderiv_affineMap x₀ ha x)) (pow_pos ha (n + 1))
    (fun x _ ↦ by rw [det_fderiv_affineMap, abs_of_pos (pow_pos ha (n + 1))]) u] with x hx
  rw [hx, fderiv_affineMap]
  simp only [map_smul, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply]

/-- Pulling back along `x ↦ x₀ + a • x` preserves `W^{1,2}_0` whenever `V` is the affine image of
`U`. -/
theorem affinePullbackW1p_mem_w1p0Submodule (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ}
    (ha : 0 < a) {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {u : W1p volume V 2} (hu : u ∈ w1p0Submodule volume V 2) :
    affinePullbackW1p x₀ ha hmap u ∈ w1p0Submodule volume U 2 := by
  rw [affinePullbackW1p]
  refine W1p.compL_mem_w1p0Submodule_of_leftInvOn (fun x ↦ x₀ + a • x) (by norm_num)
    (differentiableOn_affineMap x₀ a (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (injective_affineMap x₀ ha).injOn hmap
    (fun x _ ↦ le_of_eq (norm_fderiv_affineMap x₀ ha x)) (pow_pos ha (n + 1))
    (fun x _ ↦ by rw [det_fderiv_affineMap, abs_of_pos (pow_pos ha (n + 1))])
    (Ψ := fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ a⁻¹ • (z - x₀))
    ((continuous_id.sub continuous_const).const_smul a⁻¹).continuousOn ?_ ?_ hu
  · intro z hz
    rw [← himg] at hz
    rcases hz with ⟨y, hy, rfl⟩
    simpa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne'] using hy
  · intro y _
    simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne']

/-- Pulling back along the inverse affine map `y ↦ (-a⁻¹ • x₀) + a⁻¹ • y` is a left inverse to
pulling back along `x ↦ x₀ + a • x` (`T ∘ T⁻¹ = id` on `W^{1,2}(U)`). -/
theorem affinePullbackW1p_inverse_left (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ}
    (ha : 0 < a) {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hmap_inv : MapsTo (fun y ↦ (-a⁻¹ • x₀) + a⁻¹ • y)
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p volume U 2) :
    affinePullbackW1p x₀ ha hmap
      (affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv u) = u := by
  rw [affinePullbackW1p, affinePullbackW1p]
  refine W1p.compL_compL_of_leftInvOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ u
  intro x _
  dsimp only
  rw [smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, neg_smul, neg_add_cancel_left]

/-- Pulling back along the inverse affine map `y ↦ (-a⁻¹ • x₀) + a⁻¹ • y` is a right inverse to
pulling back along `x ↦ x₀ + a • x` (`T⁻¹ ∘ T = id` on `W^{1,2}(V)`). -/
theorem affinePullbackW1p_inverse_right (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ}
    (ha : 0 < a) {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hmap_inv : MapsTo (fun y ↦ (-a⁻¹ • x₀) + a⁻¹ • y)
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (v : W1p volume V 2) :
    affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv
      (affinePullbackW1p x₀ ha hmap v) = v := by
  rw [affinePullbackW1p, affinePullbackW1p]
  refine W1p.compL_compL_of_leftInvOn _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ v
  intro y _
  dsimp only
  simp only [smul_add, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
    add_neg_cancel_left]

private theorem mapsTo_inv_of_image_eq (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    MapsTo (fun y ↦ (-a⁻¹ • x₀) + a⁻¹ • y)
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro y hy
  rw [← himg] at hy
  rcases hy with ⟨x, hx, rfl⟩
  simpa [smul_add, smul_smul, inv_mul_cancel₀ ha.ne', neg_smul] using hx

private theorem image_inv_of_image_eq (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (fun y ↦ (-a⁻¹ • x₀) + a⁻¹ • y) '' (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mapsTo_inv_of_image_eq x₀ ha himg hy
  · intro hx
    refine ⟨x₀ + a • x, himg ▸ ⟨x, hx, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, neg_smul, neg_add_cancel_left]

/-- Pullback along `x ↦ x₀ + a • x` preserves membership in `W^{1,2}_0` in both directions when
`V = (x₀ + a • ·) '' U`. -/
theorem affinePullbackW1p_mem_w1p0Submodule_iff (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ}
    (ha : 0 < a) {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p volume V 2) :
    affinePullbackW1p x₀ ha hmap u ∈ w1p0Submodule volume U 2 ↔
      u ∈ w1p0Submodule volume V 2 := by
  constructor
  · intro hu
    have hmap_inv := mapsTo_inv_of_image_eq x₀ ha himg
    have himg_inv := image_inv_of_image_eq x₀ ha himg
    have hback := affinePullbackW1p_mem_w1p0Submodule (-a⁻¹ • x₀) (inv_pos.2 ha)
      hmap_inv himg_inv hu
    rwa [affinePullbackW1p_inverse_right x₀ ha hmap hmap_inv u] at hback
  · exact affinePullbackW1p_mem_w1p0Submodule x₀ ha hmap himg

/-! ### Rescaling on balls and energy change of variables -/

/-- Affine rescaling `w(x) = u(x₀ + a • x) / b` from `W^{1,2}(B_a(x₀))` to `W^{1,2}(B_1(0))`. -/
def rescaleW1p (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (u : W1p volume (ballOpen x₀ a) 2) :
    W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 :=
  b⁻¹ • affinePullbackW1p x₀ ha (mapsTo_affineMap_ball x₀ ha) u

/-- Defining formula of `rescaleW1p`. -/
theorem rescaleW1p_def (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : W1p volume (ballOpen x₀ a) 2) :
    rescaleW1p x₀ ha hb u =
      b⁻¹ • affinePullbackW1p x₀ ha (mapsTo_affineMap_ball x₀ ha) u := by rfl

/-- Almost everywhere on `B_1(0)`, the value of `rescaleW1p x₀ ha hb u` is `u(x₀ + a • x) / b`. -/
theorem value_rescaleW1p_ae (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (u : W1p volume (ballOpen x₀ a) 2) :
    W1p.value (rescaleW1p x₀ ha hb u) =ᵐ[
        volume.restrict
          (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :
            Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ W1p.value u (x₀ + a • x) / b := by
  rw [rescaleW1p_def]
  filter_upwards [W1p.value_smul_ae b⁻¹ (affinePullbackW1p x₀ ha (mapsTo_affineMap_ball x₀ ha) u),
    value_affinePullbackW1p_ae x₀ ha (mapsTo_affineMap_ball x₀ ha) u] with x hsmul hval
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hval, div_eq_inv_mul]

/-- Almost everywhere on `B_1(0)`, the weak gradient of `rescaleW1p x₀ ha hb u` is
`(a / b) • ∇u(x₀ + a • x)`. -/
theorem gradient_rescaleW1p_ae (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (u : W1p volume (ballOpen x₀ a) 2) :
    W1p.gradient (rescaleW1p x₀ ha hb u) =ᵐ[
        volume.restrict
          (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :
            Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ (a / b) • W1p.gradient u (x₀ + a • x) := by
  rw [rescaleW1p_def]
  have hgrad_smul : W1p.gradient (b⁻¹ • affinePullbackW1p x₀ ha (mapsTo_affineMap_ball x₀ ha) u) =
      b⁻¹ • W1p.gradient (affinePullbackW1p x₀ ha (mapsTo_affineMap_ball x₀ ha) u) := by
    simp only [← W1p.gradientL_apply, map_smul]
  rw [hgrad_smul]
  filter_upwards [Lp.coeFn_smul b⁻¹
      (W1p.gradient (affinePullbackW1p x₀ ha (mapsTo_affineMap_ball x₀ ha) u)),
    gradient_affinePullbackW1p_ae x₀ ha (mapsTo_affineMap_ball x₀ ha) u] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_smul, div_eq_inv_mul]

/-- Change of variables for set integrals under `x ↦ x₀ + a • x` with `a > 0`. -/
private theorem setIntegral_affine_image_eq
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    (∫ y in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), g y) =
      a ^ (n + 1) * ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))), g (x₀ + a • x) := by
  have himg_int :
      (∫ y in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), g y) =
        ∫ y in ((fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1))))), g y := by
    rw [himg]
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet
    (f := fun x ↦ x₀ + a • x)
    (f' := fun _ ↦ a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (fun x _ ↦ (hasFDerivAt_affineMap x₀ a x).hasFDerivWithinAt)
    (injective_affineMap x₀ ha).injOn g
  have hdet_eq :
      |(a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).det| = a ^ (n + 1) := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
      finrank_euclideanSpace_fin, abs_of_pos (pow_pos ha (n + 1))]
  calc (∫ y in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), g y)
      = ∫ y in ((fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1))))), g y :=
        himg_int
    _ = ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          |(a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))).det| •
            g (x₀ + a • x) := hjac
    _ = ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))), a ^ (n + 1) * g (x₀ + a • x) := by
        simp only [hdet_eq, smul_eq_mul]
    _ = a ^ (n + 1) * ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))), g (x₀ + a • x) :=
        integral_const_mul _ _

/-- Change-of-variables energy identity on general open domains `U` and `V = (x₀ + a • ·) '' U`. -/
theorem dirichletPotentialEnergy_eq_affinePullback
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ) (u : W1p volume V 2) :
    dirichletPotentialEnergy σ u =
      a ^ (n + 1) * (b / a) ^ 2 *
        dirichletPotentialEnergy
          (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
          (b⁻¹ • affinePullbackW1p x₀ ha hmap u) := by
  have hlhs :
      (∫ y in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ((1 / 2 : ℝ) * ‖W1p.gradient u y‖ ^ 2 + σ y (W1p.value u y))) =
        a ^ (n + 1) * ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ((1 / 2 : ℝ) * ‖W1p.gradient u (x₀ + a • x)‖ ^ 2 +
            σ (x₀ + a • x) (W1p.value u (x₀ + a • x))) :=
    setIntegral_affine_image_eq x₀ ha himg
      (fun y ↦ (1 / 2 : ℝ) * ‖W1p.gradient u y‖ ^ 2 + σ y (W1p.value u y))
  have hgrad_smul : W1p.gradient (b⁻¹ • affinePullbackW1p x₀ ha hmap u) =
      b⁻¹ • W1p.gradient (affinePullbackW1p x₀ ha hmap u) := by
    simp only [← W1p.gradientL_apply, map_smul]
  have hval_ae := W1p.value_smul_ae b⁻¹ (affinePullbackW1p x₀ ha hmap u)
  have hval_pull := value_affinePullbackW1p_ae x₀ ha hmap u
  have hgrad_ae : W1p.gradient (b⁻¹ • affinePullbackW1p x₀ ha hmap u) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ (a / b) • W1p.gradient u (x₀ + a • x) := by
    rw [hgrad_smul]
    filter_upwards [Lp.coeFn_smul b⁻¹ (W1p.gradient (affinePullbackW1p x₀ ha hmap u)),
      gradient_affinePullbackW1p_ae x₀ ha hmap u] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_smul, div_eq_inv_mul]
  have hint_congr :
      (∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ((1 / 2 : ℝ) * ‖W1p.gradient u (x₀ + a • x)‖ ^ 2 +
            σ (x₀ + a • x) (W1p.value u (x₀ + a • x)))) =
        (b / a) ^ 2 *
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            ((1 / 2 : ℝ) * ‖W1p.gradient (b⁻¹ • affinePullbackW1p x₀ ha hmap u) x‖ ^ 2 +
              (a / b) ^ 2 *
                σ (x₀ + a • x) (b * W1p.value (b⁻¹ • affinePullbackW1p x₀ ha hmap u) x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae U.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 hval_ae,
      (ae_restrict_iff' U.isOpen.measurableSet).1 hval_pull,
      (ae_restrict_iff' U.isOpen.measurableSet).1 hgrad_ae] with x hv1 hv2 hg hxU
    rw [hg hxU, hv1 hxU, Pi.smul_apply, smul_eq_mul, hv2 hxU, norm_smul,
      Real.norm_of_nonneg (div_nonneg ha.le hb.le)]
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hbt : b * (b⁻¹ * W1p.value u (x₀ + a • x)) = W1p.value u (x₀ + a • x) := by
      field_simp
    rw [hbt]
    field_simp
  have hrhs := dirichletPotentialEnergy_def
    (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
    (b⁻¹ • affinePullbackW1p x₀ ha hmap u)
  calc dirichletPotentialEnergy σ u
      = ∫ y in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ((1 / 2 : ℝ) * ‖W1p.gradient u y‖ ^ 2 + σ y (W1p.value u y)) :=
        dirichletPotentialEnergy_def σ u
    _ = a ^ (n + 1) * ∫ x in (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          ((1 / 2 : ℝ) * ‖W1p.gradient u (x₀ + a • x)‖ ^ 2 +
            σ (x₀ + a • x) (W1p.value u (x₀ + a • x))) := hlhs
    _ = a ^ (n + 1) * ((b / a) ^ 2 *
          dirichletPotentialEnergy (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
            (b⁻¹ • affinePullbackW1p x₀ ha hmap u)) :=
        congrArg (a ^ (n + 1) * ·)
          (hint_congr.trans (congrArg ((b / a) ^ 2 * ·) hrhs.symm))
    _ = a ^ (n + 1) * (b / a) ^ 2 *
          dirichletPotentialEnergy (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
            (b⁻¹ • affinePullbackW1p x₀ ha hmap u) :=
        (mul_assoc _ _ _).symm

/-- Change-of-variables energy identity on balls:
`J(u, B_a(x₀)) = a^{n+1} (b/a)² J̃(rescaleW1p u, B_1(0))`. -/
theorem dirichletPotentialEnergy_eq_rescaleW1p
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume (ballOpen x₀ a) 2) :
    dirichletPotentialEnergy σ u =
      a ^ (n + 1) * (b / a) ^ 2 *
        dirichletPotentialEnergy
          (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
          (rescaleW1p x₀ ha hb u) :=
  dirichletPotentialEnergy_eq_affinePullback x₀ ha hb
    (mapsTo_affineMap_ball x₀ ha) (image_affineMap_ball x₀ ha) σ u

/-! ### Scaling invariance of energy minimizers (`\label{scaling of functional}`) -/

private theorem affinePullbackW1p_inv_smul
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hmap_inv : MapsTo (fun y ↦ (-a⁻¹ • x₀) + a⁻¹ • y)
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (w : W1p volume U 2) :
    b⁻¹ • affinePullbackW1p x₀ ha hmap
        (b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w) = w :=
  have h1 : affinePullbackW1p x₀ ha hmap
      (b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w) = b • w :=
    ((affinePullbackW1p x₀ ha hmap).map_smul b _).trans
      (congrArg (b • ·) (affinePullbackW1p_inverse_left x₀ ha hmap hmap_inv w))
  (congrArg (b⁻¹ • ·) h1).trans (inv_smul_smul₀ hb.ne' w)

private theorem affinePullbackW1p_inv_sub_mem
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hmap_inv : MapsTo (fun y ↦ (-a⁻¹ • x₀) + a⁻¹ • y)
      (V : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p volume V 2) {w : W1p volume U 2}
    (hw : w - b⁻¹ • affinePullbackW1p x₀ ha hmap u ∈ w1p0Submodule volume U 2) :
    b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w - u ∈
      w1p0Submodule volume V 2 := by
  have hmem : b • (w - b⁻¹ • affinePullbackW1p x₀ ha hmap u) ∈ w1p0Submodule volume U 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume U 2).toSubmodule.smul_mem b
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw))
  have h1 : affinePullbackW1p x₀ ha hmap
      (b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w) = b • w :=
    ((affinePullbackW1p x₀ ha hmap).map_smul b _).trans
      (congrArg (b • ·) (affinePullbackW1p_inverse_left x₀ ha hmap hmap_inv w))
  have heq : affinePullbackW1p x₀ ha hmap
        (b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w - u) =
      b • (w - b⁻¹ • affinePullbackW1p x₀ ha hmap u) :=
    ((affinePullbackW1p x₀ ha hmap).map_sub _ u).trans
      ((congrArg (· - affinePullbackW1p x₀ ha hmap u) h1).trans
        ((congrArg (b • w - ·)
          (smul_inv_smul₀ hb.ne' (affinePullbackW1p x₀ ha hmap u)).symm).trans
          (smul_sub b w (b⁻¹ • affinePullbackW1p x₀ ha hmap u)).symm))
  exact (affinePullbackW1p_mem_w1p0Submodule_iff x₀ ha hmap himg _).1 (heq ▸ hmem)

private theorem affinePullbackW1p_smul_sub_mem
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a) (b : ℝ)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u v : W1p volume V 2) (hv : v - u ∈ w1p0Submodule volume V 2) :
    b⁻¹ • affinePullbackW1p x₀ ha hmap v - b⁻¹ • affinePullbackW1p x₀ ha hmap u ∈
      w1p0Submodule volume U 2 := by
  have hmem : b⁻¹ • affinePullbackW1p x₀ ha hmap (v - u) ∈ w1p0Submodule volume U 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume U 2).toSubmodule.smul_mem b⁻¹
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2
          (affinePullbackW1p_mem_w1p0Submodule x₀ ha hmap himg hv)))
  have heq : b⁻¹ • affinePullbackW1p x₀ ha hmap (v - u) =
      b⁻¹ • affinePullbackW1p x₀ ha hmap v - b⁻¹ • affinePullbackW1p x₀ ha hmap u :=
    (congrArg (b⁻¹ • ·) ((affinePullbackW1p x₀ ha hmap).map_sub v u)).trans
      (smul_sub b⁻¹ (affinePullbackW1p x₀ ha hmap v) (affinePullbackW1p x₀ ha hmap u))
  exact heq ▸ hmem

/-- Scaling invariance of global energy minimizers on general open sets `U` and
`V = (x₀ + a • ·) '' U`. -/
theorem isEnergyMinimizer_affinePullback_iff
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hmap : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (himg : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ) (u : W1p volume V 2) :
    IsEnergyMinimizer σ u ↔
      IsEnergyMinimizer
        (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
        (b⁻¹ • affinePullbackW1p x₀ ha hmap u) := by
  have hfactor : 0 < a ^ (n + 1) * (b / a) ^ 2 := by positivity
  have hmap_inv := mapsTo_inv_of_image_eq x₀ ha himg
  rw [isEnergyMinimizer_iff, isEnergyMinimizer_iff]
  constructor
  · intro hu w hw
    have hv_sub := affinePullbackW1p_inv_sub_mem x₀ ha hb hmap himg hmap_inv u hw
    have hv_pull := affinePullbackW1p_inv_smul x₀ ha hb hmap hmap_inv w
    have hle := hu (b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w) hv_sub
    have hu_eq := dirichletPotentialEnergy_eq_affinePullback x₀ ha hb hmap himg σ u
    have hv_eq := dirichletPotentialEnergy_eq_affinePullback x₀ ha hb hmap himg σ
      (b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w)
    have hv_eq' : dirichletPotentialEnergy σ
          (b • affinePullbackW1p (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_inv w) =
        a ^ (n + 1) * (b / a) ^ 2 *
          dirichletPotentialEnergy
            (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t)) w :=
      hv_eq.trans (congrArg
        (fun z ↦ a ^ (n + 1) * (b / a) ^ 2 *
          dirichletPotentialEnergy (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t)) z)
        hv_pull)
    exact le_of_mul_le_mul_left ((hu_eq.symm.trans_le hle).trans_eq hv_eq') hfactor
  · intro hw v hv
    have hw_sub := affinePullbackW1p_smul_sub_mem x₀ ha b hmap himg u v hv
    have hle := hw (b⁻¹ • affinePullbackW1p x₀ ha hmap v) hw_sub
    have hu_eq := dirichletPotentialEnergy_eq_affinePullback x₀ ha hb hmap himg σ u
    have hv_eq := dirichletPotentialEnergy_eq_affinePullback x₀ ha hb hmap himg σ v
    exact (hu_eq.trans_le (mul_le_mul_of_nonneg_left hle hfactor.le)).trans_eq hv_eq.symm

/-- Scaling invariance of global energy minimizers on balls (`\label{scaling of functional}`). -/
theorem isEnergyMinimizer_rescaleW1p_iff
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume (ballOpen x₀ a) 2) :
    IsEnergyMinimizer σ u ↔
      IsEnergyMinimizer
        (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
        (rescaleW1p x₀ ha hb u) :=
  isEnergyMinimizer_affinePullback_iff x₀ ha hb
    (mapsTo_affineMap_ball x₀ ha) (image_affineMap_ball x₀ ha) σ u

/-- Helper commuting restriction with affine rescaling onto a subdomain `U ≤ B_1(0)`. -/
private theorem restrictL_rescaleW1p_eq
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : U ≤ ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hV : V ≤ ballOpen x₀ a)
    (hmapU : MapsTo (fun x ↦ x₀ + a • x)
      (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p volume (ballOpen x₀ a) 2) :
    W1p.restrictL hU (rescaleW1p x₀ ha hb u) =
      b⁻¹ • affinePullbackW1p x₀ ha hmapU (W1p.restrictL hV u) := by
  refine W1p.ext_value (Lp.ext ?_)
  have hres := W1p.value_restrictL_ae hU (rescaleW1p x₀ ha hb u)
  have hsc := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU)
    (value_rescaleW1p_ae x₀ ha hb u)
  have hsmul := W1p.value_smul_ae b⁻¹ (affinePullbackW1p x₀ ha hmapU (W1p.restrictL hV u))
  have hpull := value_affinePullbackW1p_ae x₀ ha hmapU (W1p.restrictL hV u)
  have hpull_res : (fun x ↦ W1p.value (W1p.restrictL hV u) (x₀ + a • x)) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun x ↦ W1p.value u (x₀ + a • x) :=
    ae_comp_of_map_absolutelyContinuous
      ((differentiableOn_affineMap x₀ a
        (U : Set (EuclideanSpace ℝ (Fin (n + 1))))).continuousOn.aemeasurable
        U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen
          (differentiableOn_affineMap x₀ a (U : Set (EuclideanSpace ℝ (Fin (n + 1)))))
          (injective_affineMap x₀ ha).injOn hmapU (pow_pos ha (n + 1))
          (fun x _ ↦ by rw [det_fderiv_affineMap, abs_of_pos (pow_pos ha (n + 1))])))
      (W1p.value_restrictL_ae hV u)
  filter_upwards [hres, hsc, hsmul, hpull, hpull_res] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5, div_eq_inv_mul]

/-- Scaling invariance of local energy minimizers on balls (`\label{scaling of functional}`). -/
theorem isLocalEnergyMinimizer_rescaleW1p_iff
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (u : W1p volume (ballOpen x₀ a) 2) :
    IsLocalEnergyMinimizer σ u ↔
      IsLocalEnergyMinimizer
        (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
        (rescaleW1p x₀ ha hb u) := by
  rw [isLocalEnergyMinimizer_iff, isLocalEnergyMinimizer_iff]
  constructor
  · intro hu U hU
    let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := affineImageOpen x₀ ha U
    have hV : V ≤ ballOpen x₀ a := by
      rintro y ⟨x, hx, rfl⟩
      exact mapsTo_affineMap_ball x₀ ha (hU hx)
    have hmapU : MapsTo (fun x ↦ x₀ + a • x)
        (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      fun x hx ↦ ⟨x, hx, rfl⟩
    have himgU : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) := rfl
    rw [restrictL_rescaleW1p_eq x₀ ha hb hU hV hmapU u]
    exact (isEnergyMinimizer_affinePullback_iff x₀ ha hb hmapU himgU σ (W1p.restrictL hV u)).1
      (hu V hV)
  · intro hw V hV
    let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
      affineImageOpen (-a⁻¹ • x₀) (inv_pos.2 ha) V
    have hU : U ≤ ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      rintro x ⟨y, hy, rfl⟩
      exact mapsTo_inv_of_image_eq x₀ ha (image_affineMap_ball x₀ ha) (hV hy)
    have himgU : (fun x ↦ x₀ + a • x) '' (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      ext y
      simp only [U, coe_affineImageOpen, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simp only [smul_add, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
          add_neg_cancel_left]
        exact hz
      · intro hy
        refine ⟨(-a⁻¹ • x₀) + a⁻¹ • y, ⟨y, hy, rfl⟩, ?_⟩
        simp only [smul_add, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
          add_neg_cancel_left]
    have hmapU : MapsTo (fun x ↦ x₀ + a • x)
        (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      fun x hx ↦ himgU ▸ ⟨x, hx, rfl⟩
    have hcomm := restrictL_rescaleW1p_eq x₀ ha hb hU hV hmapU u
    have hwU := hw U hU
    rw [hcomm] at hwU
    exact (isEnergyMinimizer_affinePullback_iff x₀ ha hb hmapU himgU σ (W1p.restrictL hV u)).2 hwU

/-- Restricting a local energy minimizer `u` on `Ω` to a ball `B_a(x₀) ≤ Ω` and rescaling gives
a local energy minimizer of the rescaled potential on `B_1(0)`. -/
theorem isLocalEnergyMinimizer_rescaleW1p_restrictL
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hball : ballOpen x₀ a ≤ Omega)
    {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} {u : W1p volume Omega 2}
    (hu : IsLocalEnergyMinimizer σ u) :
    IsLocalEnergyMinimizer
      (fun x t ↦ (a / b) ^ 2 * σ (x₀ + a • x) (b * t))
      (rescaleW1p x₀ ha hb (W1p.restrictL hball u)) :=
  (isLocalEnergyMinimizer_rescaleW1p_iff x₀ ha hb σ (W1p.restrictL hball u)).1 (hu.mono hball)

/-! ### Rescaled potential bound (`\eqref{august}`) -/

/-- For `a = r` and `b = r ^ β` with `0 < r ≤ 1` and `β ≤ 1`, the rescaled potential
satisfies `|(r / r^β)² σ(x₀ + r • x, r^β t)| ≤ |σ(x₀ + r • x, r^β t)|`. -/
theorem abs_rescaledPotential_le_of_rpow
    (σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin (n + 1))) {r β : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hβ1 : β ≤ 1) (t : ℝ) :
    |(r / r ^ β) ^ 2 * σ (x₀ + r • x) (r ^ β * t)| ≤ |σ (x₀ + r • x) (r ^ β * t)| := by
  have hpow : r ≤ r ^ β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hβ1
  have hdiv_nonneg : 0 ≤ r / r ^ β := div_nonneg hr0.le (Real.rpow_nonneg hr0.le β)
  have hdiv_le : r / r ^ β ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hr0 β)).2 hpow
  have hsq_le : (r / r ^ β) ^ 2 ≤ 1 := by nlinarith
  have hsq_nonneg : 0 ≤ (r / r ^ β) ^ 2 := sq_nonneg _
  rw [abs_mul, abs_of_nonneg hsq_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) hsq_le

end Scaling

end Papers.arxiv_2508_14736
