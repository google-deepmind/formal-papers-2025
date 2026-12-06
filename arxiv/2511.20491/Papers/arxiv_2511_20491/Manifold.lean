module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus
public import TauCeti.Analysis.Normed.Operator.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.Homogeneous

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Left-Invariant Riemannian Geometry on the Heisenberg Group

Formalization of the Riemannian manifold structure from Section 2 of Yu. Sachkov,
*"Family of Riemannian problems on the Heisenberg group"* (`arXiv:2511.20491v1`):

- The Heisenberg group `M = ℝ × ℝ × ℝ` with multiplication `Heisenberg.symmMul`, left-invariant
  frame `{frameX₁, frameX₂, frameX₃}`, contact 1-form `contactOneForm`, and left-invariant
  Riemannian metrics `g_ε` (`ε > 0`) making `{X₁, X₂, ε X₃}` orthonormal.
- Smooth Riemannian manifold carrier `HeisenbergSpace ε hε`, coordinate diffeomorphism
  `toHeisenbergDiffeomorph`, isometric identification `toNilIsometry` of
  `(HeisenbergSpace 1 zero_lt_one, g_1)` with `TauCeti.Nil`, and left-translation isometries
  `leftMulIsometry`.
- Metric completeness, properness, geodesicity, everywhere-defined exponential map
  `expDomain_heisenbergSpace_eq_univ`, left invariance of distance, and parabolic homothety
  scaling `dist_heisenbergSpace_eq`.

## Main declarations

- `Papers.«arxiv-2511.20491».frameX₁`, `Papers.«arxiv-2511.20491».frameX₂`,
  `Papers.«arxiv-2511.20491».frameX₃`, `Papers.«arxiv-2511.20491».contactOneForm`,
  `Papers.«arxiv-2511.20491».heisenbergBilinearForm`: left-invariant frame, contact 1-form, and
  left-invariant metric bilinear form `g_ε`.
- `Papers.«arxiv-2511.20491».HeisenbergSpace`, `Papers.«arxiv-2511.20491».toHeisenberg`,
  `Papers.«arxiv-2511.20491».ofHeisenberg`, `Papers.«arxiv-2511.20491».toHeisenbergDiffeomorph`,
  `Papers.«arxiv-2511.20491».heisenbergRiemannianMetric`,
  `Papers.«arxiv-2511.20491».toNilIsometry`, `Papers.«arxiv-2511.20491».leftMulIsometry`,
  `Papers.«arxiv-2511.20491».dist_heisenbergSpace_eq`: Riemannian manifold carrier, isometry to
  `TauCeti.Nil`, completeness, and homothety distance scaling.

## Source correspondence

- `riem_heis.tex`, Section 2 (left-invariant frame and metric
  `{X₁, X₂, ε X₃}` preceding eq. (1)).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 1. Left-Invariant Frame, Contact Form, and Metric Bilinear Form on `ℝ × ℝ × ℝ` -/

section LeftInvariantStructure

private def coordXL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private def coordYL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def coordZL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Left-invariant horizontal frame field `X₁ = ∂_x - (y / 2) ∂_z` on `ℝ³`. -/
@[expose, nolint defsWithUnderscore] def frameX₁ (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (1, 0, -q.2.1 / 2)

/-- Left-invariant horizontal frame field `X₂ = ∂_y + (x / 2) ∂_z` on `ℝ³`. -/
@[expose, nolint defsWithUnderscore] def frameX₂ (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 1, q.1 / 2)

/-- Left-invariant vertical frame field `X₃ = ∂_z` on `ℝ³`. -/
@[expose, nolint defsWithUnderscore] def frameX₃ (_q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (0, 0, 1)

@[grind =] lemma frameX₁_apply (q : ℝ × ℝ × ℝ) : frameX₁ q = (1, 0, -q.2.1 / 2) := rfl

@[grind =] lemma frameX₂_apply (q : ℝ × ℝ × ℝ) : frameX₂ q = (0, 1, q.1 / 2) := rfl

@[grind =] lemma frameX₃_apply (q : ℝ × ℝ × ℝ) : frameX₃ q = (0, 0, 1) := rfl

/-- Smoothness of `frameX₁`. -/
theorem contDiff_frameX₁ {n : WithTop ℕ∞} : ContDiff ℝ n frameX₁ := by
  unfold frameX₁; fun_prop

/-- Smoothness of `frameX₂`. -/
theorem contDiff_frameX₂ {n : WithTop ℕ∞} : ContDiff ℝ n frameX₂ := by
  unfold frameX₂; fun_prop

/-- Differentiability of `frameX₁`. -/
theorem differentiable_frameX₁ : Differentiable ℝ frameX₁ :=
  (contDiff_frameX₁ (n := ω)).differentiable (by simp)

/-- Differentiability of `frameX₂`. -/
theorem differentiable_frameX₂ : Differentiable ℝ frameX₂ :=
  (contDiff_frameX₂ (n := ω)).differentiable (by simp)

/-- Left-invariant contact 1-form `θ_q(v) = v₃ + (y / 2) v₁ - (x / 2) v₂` on `ℝ³`. -/
@[expose, nolint defsWithUnderscore] def contactOneForm (q v : ℝ × ℝ × ℝ) : ℝ :=
  v.2.2 + q.2.1 / 2 * v.1 - q.1 / 2 * v.2.1

@[grind =] lemma contactOneForm_apply (q v : ℝ × ℝ × ℝ) :
    contactOneForm q v = v.2.2 + q.2.1 / 2 * v.1 - q.1 / 2 * v.2.1 := rfl

/-- Frame expansion `v = v₁ X₁(q) + v₂ X₂(q) + θ_q(v) X₃(q)` at every point `q ∈ ℝ³`. -/
theorem eq_frame_expansion (q v : ℝ × ℝ × ℝ) :
    v = v.1 • frameX₁ q + v.2.1 • frameX₂ q + contactOneForm q v • frameX₃ q := by
  simp only [frameX₁_apply, frameX₂_apply, frameX₃_apply, contactOneForm_apply]
  ext <;> simp; ring

@[simp] theorem contactOneForm_frameX₁ (q : ℝ × ℝ × ℝ) : contactOneForm q (frameX₁ q) = 0 := by
  rw [contactOneForm_apply, frameX₁_apply]; ring

@[simp] theorem contactOneForm_frameX₂ (q : ℝ × ℝ × ℝ) : contactOneForm q (frameX₂ q) = 0 := by
  rw [contactOneForm_apply, frameX₂_apply]; ring

@[simp] theorem contactOneForm_frameX₃ (q : ℝ × ℝ × ℝ) : contactOneForm q (frameX₃ q) = 1 := by
  rw [contactOneForm_apply, frameX₃_apply]; ring

/-- Derivative of left translation `Heisenberg.symmLeftMul p` at `q` applied to `v`. -/
theorem fderiv_symmLeftMul_apply (p q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (Heisenberg.symmLeftMul p) q v =
      (v.1, v.2.1, v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2) := by
  have hd : DifferentiableAt ℝ (Heisenberg.symmLeftMul p) q :=
    (Heisenberg.contDiff_symmLeftMul (n := ω) p).differentiable (by simp) q
  have hd' : DifferentiableAt ℝ (Heisenberg.symmLeftMul p) (q + (0 : ℝ) • v) := by
    simpa using hd
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • v) v 0 := by
    simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  have h1 : HasDerivAt (fun t : ℝ ↦ p.1 + (q.1 + t * v.1)) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add (p.1 + q.1)
  have h2 : HasDerivAt (fun t : ℝ ↦ p.2.1 + (q.2.1 + t * v.2.1)) v.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add (p.2.1 + q.2.1)
  have h3 : HasDerivAt (fun t : ℝ ↦ (p.2.2 + (q.2.2 + t * v.2.2)) +
      (p.1 * (q.2.1 + t * v.2.1) - (q.1 + t * v.1) * p.2.1) / 2)
      (v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2) 0 := by
    have ha : HasDerivAt (fun t : ℝ ↦ p.2.2 + (q.2.2 + t * v.2.2)) v.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add (p.2.2 + q.2.2)
    have hb : HasDerivAt (fun t : ℝ ↦ p.1 * (q.2.1 + t * v.2.1)) (p.1 * v.2.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add q.2.1).const_mul p.1
    have hcc : HasDerivAt (fun t : ℝ ↦ (q.1 + t * v.1) * p.2.1) (v.1 * p.2.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).mul_const p.2.1
    convert ha.add ((hb.sub hcc).div_const 2) using 1
  have hprod0 : HasDerivAt (fun t : ℝ ↦ (p.1 + (q.1 + t * v.1), p.2.1 + (q.2.1 + t * v.2.1),
      (p.2.2 + (q.2.2 + t * v.2.2)) +
        (p.1 * (q.2.1 + t * v.2.1) - (q.1 + t * v.1) * p.2.1) / 2))
      (v.1, v.2.1, v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2) 0 :=
    h1.prodMk (h2.prodMk h3)
  have hprod : HasDerivAt (fun t : ℝ ↦ Heisenberg.symmLeftMul p (q + t • v))
      (v.1, v.2.1, v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2) 0 := by
    convert hprod0 using 1
    ext t <;> simp [Heisenberg.symmLeftMul_def, Heisenberg.symmMul_def]
  simpa using hc.unique hprod

/-- Left translation `Heisenberg.symmLeftMul p` preserves the contact 1-form. -/
theorem contactOneForm_leftMulDeriv (p q v : ℝ × ℝ × ℝ) :
    contactOneForm (Heisenberg.symmMul p q)
      (fderiv ℝ (Heisenberg.symmLeftMul p) q v) = contactOneForm q v := by
  rw [fderiv_symmLeftMul_apply]
  simp only [contactOneForm_apply, Heisenberg.symmMul_fst, Heisenberg.symmMul_snd_fst]
  ring

/-- Left invariance of `frameX₁`, `frameX₂`, and `frameX₃`. -/
theorem fderiv_symmLeftMul_frame (p q : ℝ × ℝ × ℝ) :
    fderiv ℝ (Heisenberg.symmLeftMul p) q (frameX₁ q) = frameX₁ (Heisenberg.symmMul p q) ∧
      fderiv ℝ (Heisenberg.symmLeftMul p) q (frameX₂ q) = frameX₂ (Heisenberg.symmMul p q) ∧
      fderiv ℝ (Heisenberg.symmLeftMul p) q (frameX₃ q) = frameX₃ (Heisenberg.symmMul p q) := by
  simp only [fderiv_symmLeftMul_apply, frameX₁_apply, frameX₂_apply, frameX₃_apply,
    Heisenberg.symmMul_fst, Heisenberg.symmMul_snd_fst]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp <;> ring

private def contactOneFormCLM (q : ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  coordZL + (q.2.1 / 2) • coordXL - (q.1 / 2) • coordYL

private lemma contactOneFormCLM_apply (q v : ℝ × ℝ × ℝ) :
    contactOneFormCLM q v = contactOneForm q v := by
  simp only [contactOneFormCLM, coordZL, coordXL, coordYL, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, contactOneForm_apply]

/-- Left-invariant bilinear form `g_ε(q)(v, w)` with orthonormal frame `{X₁, X₂, ε X₃}`. -/
@[nolint defsWithUnderscore]
def heisenbergBilinearForm (ε : ℝ) (q : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  coordXL.smulRight coordXL + coordYL.smulRight coordYL +
    (ε ^ 2)⁻¹ • (contactOneFormCLM q).smulRight (contactOneFormCLM q)

/-- Pointwise evaluation formula for `heisenbergBilinearForm ε q v w`. -/
theorem heisenbergBilinearForm_apply (ε : ℝ) (q v w : ℝ × ℝ × ℝ) :
    heisenbergBilinearForm ε q v w =
      v.1 * w.1 + v.2.1 * w.2.1 +
        (ε ^ 2)⁻¹ * contactOneForm q v * contactOneForm q w := by
  simp only [heisenbergBilinearForm, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    contactOneFormCLM_apply, coordXL, coordYL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

theorem heisenbergBilinearForm_symm (ε : ℝ) (q v w : ℝ × ℝ × ℝ) :
    heisenbergBilinearForm ε q v w = heisenbergBilinearForm ε q w v := by
  rw [heisenbergBilinearForm_apply, heisenbergBilinearForm_apply]; ring

theorem contDiff_heisenbergBilinearForm (ε : ℝ) :
    ContDiff ℝ ⊤ (heisenbergBilinearForm ε) := by
  have hθ : ContDiff ℝ ⊤ contactOneFormCLM := by
    unfold contactOneFormCLM
    have h1 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ (q.2.1 / 2) • coordXL) :=
      ((contDiff_fst.comp contDiff_snd).div_const 2).smul contDiff_const
    have h2 : ContDiff ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ (q.1 / 2) • coordYL) :=
      (contDiff_fst.div_const 2).smul contDiff_const
    exact (contDiff_const.add h1).sub h2
  exact (contDiff_const.add contDiff_const).add ((hθ.smulRight hθ).const_smul (ε ^ 2)⁻¹)

theorem isCoercive_heisenbergBilinearForm {ε : ℝ} (hε : ε ≠ 0) (q : ℝ × ℝ × ℝ) :
    IsCoercive (heisenbergBilinearForm ε q) := by
  let K : ℝ := 4 + 4 * (q.2.1 / 2) ^ 2 + 4 * (q.1 / 2) ^ 2 + 4 * ε ^ 2
  refine ⟨K⁻¹, inv_pos.2 (by positivity), fun v ↦ ?_⟩
  have hv : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 := by
    simpa [sq] using v.norm_mul_self_le_sq_add_sq_add_sq
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ (by positivity), heisenbergBilinearForm_apply]
  set cform := contactOneForm q v
  have hv3 : v.2.2 = cform - (q.2.1 / 2) * v.1 + (q.1 / 2) * v.2.1 := by
    dsimp [cform]; rw [contactOneForm_apply]; ring
  have hsq3 : v.2.2 ^ 2 ≤
      3 * cform ^ 2 + 3 * ((q.2.1 / 2) ^ 2 * v.1 ^ 2) + 3 * ((q.1 / 2) ^ 2 * v.2.1 ^ 2) := by
    rw [hv3]
    nlinarith [sq_nonneg (cform + (q.2.1 / 2) * v.1), sq_nonneg (cform - (q.1 / 2) * v.2.1),
      sq_nonneg ((q.2.1 / 2) * v.1 + (q.1 / 2) * v.2.1)]
  have hcsq : cform ^ 2 = ε ^ 2 * ((ε ^ 2)⁻¹ * cform * cform) := by field_simp [hε]
  have h1 : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤
      (1 + 3 * (q.2.1 / 2) ^ 2) * v.1 ^ 2 + (1 + 3 * (q.1 / 2) ^ 2) * v.2.1 ^ 2 +
        3 * ε ^ 2 * ((ε ^ 2)⁻¹ * cform * cform) := by
    linarith
  have hnonneg : 0 ≤ (ε ^ 2)⁻¹ * cform * cform := by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (sq_nonneg cform)
  have h2 : (1 + 3 * (q.2.1 / 2) ^ 2) * v.1 ^ 2 + (1 + 3 * (q.1 / 2) ^ 2) * v.2.1 ^ 2 +
      3 * ε ^ 2 * ((ε ^ 2)⁻¹ * cform * cform) ≤
      K * (v.1 * v.1 + v.2.1 * v.2.1 + (ε ^ 2)⁻¹ * cform * cform) := by
    dsimp [K]
    nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg (q.2.1 / 2), sq_nonneg (q.1 / 2),
      sq_nonneg ε, hnonneg]
  linarith

/-- Orthonormality of `{X₁(q), X₂(q), ε X₃(q)}` under `g_ε(q)`. -/
theorem heisenbergBilinearForm_frame_orthonormal {ε : ℝ} (hε : ε ≠ 0) (q : ℝ × ℝ × ℝ) :
    heisenbergBilinearForm ε q (frameX₁ q) (frameX₁ q) = 1 ∧
      heisenbergBilinearForm ε q (frameX₂ q) (frameX₂ q) = 1 ∧
      heisenbergBilinearForm ε q (ε • frameX₃ q) (ε • frameX₃ q) = 1 ∧
      heisenbergBilinearForm ε q (frameX₁ q) (frameX₂ q) = 0 ∧
      heisenbergBilinearForm ε q (frameX₁ q) (ε • frameX₃ q) = 0 ∧
      heisenbergBilinearForm ε q (frameX₂ q) (ε • frameX₃ q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [heisenbergBilinearForm_apply] <;>
    simp only [frameX₁_apply, frameX₂_apply, frameX₃_apply, contactOneForm_apply,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · ring
  · ring
  · field_simp [hε]; ring
  · ring
  · ring
  · ring

end LeftInvariantStructure

/-! ### 2. Riemannian Manifold Carrier `HeisenbergSpace ε hε`, Completeness & Homothety -/

section RiemannianCarrier

/-- The Heisenberg manifold `M = ℝ³` equipped with the left-invariant Riemannian metric `g_ε`. -/
@[expose, nolint defsWithUnderscore] def HeisenbergSpace (ε : ℝ) (_hε : 0 < ε) : Type := ℝ × ℝ × ℝ

section CarrierInstances

variable {ε : ℝ} {hε : 0 < ε}

/-- Coordinate equivalence `ℝ × ℝ × ℝ ≃ HeisenbergSpace ε hε`. -/
@[expose, nolint defsWithUnderscore] def toHeisenberg (ε : ℝ) (hε : 0 < ε) :
    ℝ × ℝ × ℝ ≃ HeisenbergSpace ε hε :=
  Equiv.refl _

/-- Underlying coordinate projection `HeisenbergSpace ε hε ≃ ℝ × ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore] def ofHeisenberg (ε : ℝ) (hε : 0 < ε) :
    HeisenbergSpace ε hε ≃ ℝ × ℝ × ℝ :=
  Equiv.refl _

@[simp] lemma toHeisenberg_symm : (toHeisenberg ε hε).symm = ofHeisenberg ε hε := rfl

@[simp] lemma ofHeisenberg_symm : (ofHeisenberg ε hε).symm = toHeisenberg ε hε := rfl

@[simp, grind =] lemma ofHeisenberg_toHeisenberg (p : ℝ × ℝ × ℝ) :
    ofHeisenberg ε hε (toHeisenberg ε hε p) = p := rfl

@[simp, grind =] lemma toHeisenberg_ofHeisenberg (p : HeisenbergSpace ε hε) :
    toHeisenberg ε hε (ofHeisenberg ε hε p) = p := rfl

@[ext] theorem HeisenbergSpace.ext {p q : HeisenbergSpace ε hε}
    (h : ofHeisenberg ε hε p = ofHeisenberg ε hε q) : p = q :=
  (ofHeisenberg ε hε).injective h

@[nolint defsWithUnderscore]
instance : TopologicalSpace (HeisenbergSpace ε hε) :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ))

instance : T2Space (HeisenbergSpace ε hε) :=
  inferInstanceAs (T2Space (ℝ × ℝ × ℝ))

instance : PreconnectedSpace (HeisenbergSpace ε hε) :=
  inferInstanceAs (PreconnectedSpace (ℝ × ℝ × ℝ))

@[nolint defsWithUnderscore]
instance : ChartedSpace (ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ω (HeisenbergSpace ε hε) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ))

instance : Nonempty (HeisenbergSpace ε hε) := ⟨toHeisenberg ε hε 0⟩

instance : Nontrivial (HeisenbergSpace ε hε) :=
  ⟨toHeisenberg ε hε 0, toHeisenberg ε hε (1, 0, 0), fun h ↦ by
    have h1 := congrArg Prod.fst ((toHeisenberg ε hε).injective h)
    norm_num at h1⟩

/-- Global coordinate diffeomorphism `(ℝ × ℝ × ℝ) ≃ₘ HeisenbergSpace ε hε`. -/
@[expose, nolint defsWithUnderscore] def toHeisenbergDiffeomorph (ε : ℝ) (hε : 0 < ε) :
    (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ HeisenbergSpace ε hε where
  toEquiv := toHeisenberg ε hε
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] lemma coe_toHeisenbergDiffeomorph :
    ⇑(toHeisenbergDiffeomorph ε hε) = toHeisenberg ε hε := rfl

@[simp] lemma coe_toHeisenbergDiffeomorph_symm :
    ⇑(toHeisenbergDiffeomorph ε hε).symm = ofHeisenberg ε hε := rfl

/-- The analytic Riemannian metric `g_ε` on `HeisenbergSpace ε hε`. -/
@[nolint defsWithUnderscore]
def heisenbergRiemannianMetric (ε : ℝ) (hε : 0 < ε) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ)
      (fun x : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  TauCeti.coerciveRiemannianMetric (heisenbergBilinearForm ε)
    (contDiff_heisenbergBilinearForm ε) (heisenbergBilinearForm_symm ε)
    (isCoercive_heisenbergBilinearForm hε.ne')

@[nolint defsWithUnderscore]
instance :
    RiemannianBundle (fun x : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  ⟨(heisenbergRiemannianMetric ε hε).toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ω (ℝ × ℝ × ℝ)
    (fun x : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  Bundle.instIsContMDiffRiemannianBundle (heisenbergRiemannianMetric ε hε)

instance : IsContinuousRiemannianBundle (ℝ × ℝ × ℝ)
    (fun x : HeisenbergSpace ε hε ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x) :=
  Bundle.instIsContinuousRiemannianBundle
    (heisenbergRiemannianMetric ε hε).toContinuousRiemannianMetric

@[nolint defsWithUnderscore]
instance : MetricSpace (HeisenbergSpace ε hε) :=
  let _ : T3Space (HeisenbergSpace ε hε) := inferInstanceAs (T3Space (ℝ × ℝ × ℝ))
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)

instance : IsRiemannianManifold 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) :=
  let _ : T3Space (HeisenbergSpace ε hε) := inferInstanceAs (T3Space (ℝ × ℝ × ℝ))
  inferInstance

/-- Inner product formula on `TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p` for `HeisenbergSpace ε hε`. -/
@[simp] theorem heisenbergSpace_inner_def (p : HeisenbergSpace ε hε)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    inner ℝ v w =
      heisenbergBilinearForm ε (ofHeisenberg ε hε p)
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v)
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w) :=
  TauCeti.coerciveRiemannianMetric_inner (heisenbergBilinearForm ε)
    (contDiff_heisenbergBilinearForm ε) (heisenbergBilinearForm_symm ε)
    (isCoercive_heisenbergBilinearForm hε.ne') (ofHeisenberg ε hε p) v w

/-- Squared norm formula on `TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p` for `HeisenbergSpace ε hε`. -/
theorem heisenbergSpace_norm_sq_eq (p : HeisenbergSpace ε hε)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    ‖v‖ ^ 2 =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).1 ^ 2 +
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v).2.1 ^ 2 +
        (ε ^ 2)⁻¹ * contactOneForm (ofHeisenberg ε hε p)
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, heisenbergSpace_inner_def, heisenbergBilinearForm_apply]
  ring

private lemma fderiv_symmToNil_apply (r v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) r v =
      (v.1, v.2.1, v.2.2 + (v.1 * r.2.1 + r.1 * v.2.1) / 2) := by
  have hd : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) r := by fun_prop
  have hd' : DifferentiableAt ℝ
      (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) (r + (0 : ℝ) • v) := by
    simpa using hd
  have hline : HasDerivAt (fun t : ℝ ↦ r + t • v) v 0 := by
    simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add r
  have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  have h1 : HasDerivAt (fun t : ℝ ↦ r.1 + t * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add r.1
  have h2 : HasDerivAt (fun t : ℝ ↦ r.2.1 + t * v.2.1) v.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add r.2.1
  have h3 : HasDerivAt (fun t : ℝ ↦ (r.2.2 + t * v.2.2) +
      (r.1 + t * v.1) * (r.2.1 + t * v.2.1) / 2)
      (v.2.2 + (v.1 * r.2.1 + r.1 * v.2.1) / 2) 0 := by
    have hz : HasDerivAt (fun t : ℝ ↦ r.2.2 + t * v.2.2) v.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add r.2.2
    convert hz.add ((h1.mul h2).div_const 2) using 1; ring
  have hprod0 : HasDerivAt (fun t : ℝ ↦ (r.1 + t * v.1, r.2.1 + t * v.2.1,
      (r.2.2 + t * v.2.2) + (r.1 + t * v.1) * (r.2.1 + t * v.2.1) / 2))
      (v.1, v.2.1, v.2.2 + (v.1 * r.2.1 + r.1 * v.2.1) / 2) 0 :=
    h1.prodMk (h2.prodMk h3)
  have hprod : HasDerivAt
      (fun t : ℝ ↦ (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) (r + t • v))
      (v.1, v.2.1, v.2.2 + (v.1 * r.2.1 + r.1 * v.2.1) / 2) 0 := by
    convert hprod0 using 1
  simpa using hc.unique hprod

private def toNilFun (p : HeisenbergSpace 1 zero_lt_one) : TauCeti.Nil :=
  Heisenberg.symmToNil (ofHeisenberg 1 zero_lt_one p)

private def toNilInv (q : TauCeti.Nil) : HeisenbergSpace 1 zero_lt_one :=
  toHeisenberg 1 zero_lt_one (Heisenberg.symmToNil.symm q)

private lemma contMDiff_toNilFun :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ toNilFun := by
  have hfun : toNilFun = TauCeti.Nil.toProdDiffeomorph.symm ∘
      (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) ∘
      (toHeisenbergDiffeomorph 1 zero_lt_one).symm := by
    funext p; ext <;> simp [toNilFun]
  rw [hfun]
  exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.comp
    (((by fun_prop : ContDiff ℝ ω fun p : ℝ × ℝ × ℝ ↦
      (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)).contMDiff.of_le le_top).comp
      (toHeisenbergDiffeomorph 1 zero_lt_one).symm.contMDiff)

private lemma contMDiff_toNilInv :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ toNilInv := by
  have hfun : toNilInv = toHeisenbergDiffeomorph 1 zero_lt_one ∘
      (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1, q.2.2 - q.1 * q.2.1 / 2)) ∘
      TauCeti.Nil.toProdDiffeomorph := by
    funext q; ext <;> simp [toNilInv]
  rw [hfun]
  exact (toHeisenbergDiffeomorph 1 zero_lt_one).contMDiff.comp
    (((by fun_prop : ContDiff ℝ ω fun q : ℝ × ℝ × ℝ ↦
      (q.1, q.2.1, q.2.2 - q.1 * q.2.1 / 2)).contMDiff.of_le le_top).comp
      TauCeti.Nil.toProdDiffeomorph.contMDiff)

/-- Exact Riemannian isometry from `(HeisenbergSpace 1 zero_lt_one, g_1)` onto `TauCeti.Nil`. -/
@[nolint defsWithUnderscore]
def toNilIsometry :
    TauCeti.RiemannianIsometry 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (HeisenbergSpace 1 zero_lt_one) TauCeti.Nil where
  toFun := toNilFun
  invFun := toNilInv
  left_inv p := by simp [toNilFun, toNilInv]
  right_inv q := by simp [toNilFun, toNilInv]
  contMDiff_toFun := contMDiff_toNilFun
  contMDiff_invFun := contMDiff_toNilInv
  inner_mfderiv' p v w := by
    let Φ : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ :=
      fun r ↦ (r.1, r.2.1, r.2.2 + r.1 * r.2.1 / 2)
    have hΦ : DifferentiableAt ℝ Φ (ofHeisenberg 1 zero_lt_one p) := by
      dsimp [Φ]; fun_prop
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd.symm
        (Φ (ofHeisenberg 1 zero_lt_one p)) := by
      rw [← TauCeti.Nil.coe_toProdDiffeomorph_symm]
      exact (TauCeti.Nil.toProdDiffeomorph.symm.mdifferentiable (by simp)) _
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ (ofHeisenberg 1 zero_lt_one p)
        (fderiv ℝ Φ (ofHeisenberg 1 zero_lt_one p)) :=
      hΦ.hasFDerivAt.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ofHeisenberg 1 zero_lt_one) p
        (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) :=
      (hasFDerivAt_id (ofHeisenberg 1 zero_lt_one p)).hasMFDerivAt
    have hfun : toNilFun = TauCeti.Nil.toProd.symm ∘ (Φ ∘ ofHeisenberg 1 zero_lt_one) := by
      funext q
      dsimp only [Function.comp_apply]
      apply TauCeti.Nil.ext <;> simp [toNilFun, Φ]
    have hm : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toNilFun p
        ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd.symm
            (Φ (ofHeisenberg 1 zero_lt_one p))).comp
          ((fderiv ℝ Φ (ofHeisenberg 1 zero_lt_one p)).comp
            (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)))) :=
      (h1.hasMFDerivAt.comp p (h2.comp p h3)).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun hfun))
    have hcast : ∀ u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p,
        tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toNilFun p)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toNilFun p u) =
          fderiv ℝ Φ (ofHeisenberg 1 zero_lt_one p)
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u) := fun u ↦ by
      have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toNilFun p u =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd.symm
            (Φ (ofHeisenberg 1 zero_lt_one p))
            (fderiv ℝ Φ (ofHeisenberg 1 zero_lt_one p)
              (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p u)) :=
        congrArg (· u) hm.mfderiv
      have hpt : toNilFun p = TauCeti.Nil.toProd.symm (Φ (ofHeisenberg 1 zero_lt_one p)) :=
        congrFun hfun p
      rw [hmf, hpt]
      exact TauCeti.Nil.tangentSpaceCastModel_mfderiv_toProd_symm
        (Φ (ofHeisenberg 1 zero_lt_one p)) _
    change inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toNilFun p v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) toNilFun p w) = inner ℝ v w
    rw [TauCeti.Nil.inner_def, heisenbergSpace_inner_def, heisenbergBilinearForm_apply,
      hcast v, hcast w, fderiv_symmToNil_apply, fderiv_symmToNil_apply]
    set V := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v
    set W := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p w
    simp only [toNilFun, Heisenberg.symmToNil_apply, TauCeti.Nil.x_mk, contactOneForm_apply,
      one_pow, inv_one, one_mul]
    ring

/-- Left translation by `p : ℝ × ℝ × ℝ` as a Riemannian isometry of `HeisenbergSpace ε hε`. -/
@[expose, nolint defsWithUnderscore] def leftMulIsometry (ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ × ℝ) :
    TauCeti.Isom 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) where
  toFun q := toHeisenberg ε hε (Heisenberg.symmMul p (ofHeisenberg ε hε q))
  invFun q := toHeisenberg ε hε (Heisenberg.symmMul (Heisenberg.symmInv p) (ofHeisenberg ε hε q))
  left_inv q := by
    apply HeisenbergSpace.ext
    simp [← Heisenberg.symmMul_assoc]
  right_inv q := by
    apply HeisenbergSpace.ext
    simp [← Heisenberg.symmMul_assoc]
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (toHeisenbergDiffeomorph ε hε ∘ Heisenberg.symmLeftMul p ∘
        (toHeisenbergDiffeomorph ε hε).symm)
    exact (toHeisenbergDiffeomorph ε hε).contMDiff.comp
      (((Heisenberg.contDiff_symmLeftMul (n := ω) p).contMDiff.of_le le_top).comp
        (toHeisenbergDiffeomorph ε hε).symm.contMDiff)
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (toHeisenbergDiffeomorph ε hε ∘ Heisenberg.symmLeftMul (Heisenberg.symmInv p) ∘
        (toHeisenbergDiffeomorph ε hε).symm)
    exact (toHeisenbergDiffeomorph ε hε).contMDiff.comp
      (((Heisenberg.contDiff_symmLeftMul (n := ω) (Heisenberg.symmInv p)).contMDiff.of_le
        le_top).comp (toHeisenbergDiffeomorph ε hε).symm.contMDiff)
  inner_mfderiv' q v w := by
    have hd : DifferentiableAt ℝ (Heisenberg.symmLeftMul p) (ofHeisenberg ε hε q) :=
      (Heisenberg.contDiff_symmLeftMul (n := ω) p).differentiable (by simp) _
    have hL : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun x : HeisenbergSpace ε hε ↦
          toHeisenberg ε hε (Heisenberg.symmMul p (ofHeisenberg ε hε x)))
        q (fderiv ℝ (Heisenberg.symmLeftMul p) (ofHeisenberg ε hε q)) :=
      hd.hasFDerivAt.hasMFDerivAt
    have hcast : ∀ u : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q,
        tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ)
            (toHeisenberg ε hε (Heisenberg.symmMul p (ofHeisenberg ε hε q)))
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
              (fun x : HeisenbergSpace ε hε ↦
                toHeisenberg ε hε (Heisenberg.symmMul p (ofHeisenberg ε hε x))) q u) =
          fderiv ℝ (Heisenberg.symmLeftMul p) (ofHeisenberg ε hε q)
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q u) := fun u ↦ by
      rw [hL.mfderiv]
      rfl
    change inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun x : HeisenbergSpace ε hε ↦
          toHeisenberg ε hε (Heisenberg.symmMul p (ofHeisenberg ε hε x))) q v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun x : HeisenbergSpace ε hε ↦
          toHeisenberg ε hε (Heisenberg.symmMul p (ofHeisenberg ε hε x))) q w) = inner ℝ v w
    rw [heisenbergSpace_inner_def, heisenbergSpace_inner_def,
      heisenbergBilinearForm_apply, heisenbergBilinearForm_apply, hcast v, hcast w]
    set V := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q v
    set W := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) q w
    rw [ofHeisenberg_toHeisenberg,
      contactOneForm_leftMulDeriv p (ofHeisenberg ε hε q) V,
      contactOneForm_leftMulDeriv p (ofHeisenberg ε hε q) W,
      fderiv_symmLeftMul_apply, fderiv_symmLeftMul_apply]

@[simp] theorem leftMulIsometry_apply (p : ℝ × ℝ × ℝ) (q : HeisenbergSpace ε hε) :
    leftMulIsometry ε hε p q = toHeisenberg ε hε (Heisenberg.symmMul p (ofHeisenberg ε hε q)) :=
  rfl

instance : MulAction.IsPretransitive
    (TauCeti.Isom 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε))
    (HeisenbergSpace ε hε) where
  exists_smul_eq x y := by
    refine ⟨leftMulIsometry ε hε
      (Heisenberg.symmMul (ofHeisenberg ε hε y) (Heisenberg.symmInv (ofHeisenberg ε hε x))), ?_⟩
    rw [TauCeti.RiemannianIsometry.smul_def, leftMulIsometry_apply]
    apply HeisenbergSpace.ext
    simp [Heisenberg.symmMul_assoc]

instance : CompleteSpace (HeisenbergSpace ε hε) :=
  TauCeti.completeSpace_of_isPretransitive_isom_of_finiteDimensional (E := ℝ × ℝ × ℝ)
    (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (HeisenbergSpace ε hε)

instance : ProperSpace (HeisenbergSpace ε hε) :=
  TauCeti.Manifold.properSpace_of_expDomain_eq_univ
    (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (toHeisenberg ε hε 0))

instance : TauCeti.IsGeodesicSpace (HeisenbergSpace ε hε) :=
  TauCeti.Manifold.isGeodesicSpace_of_completeSpace 𝓘(ℝ, ℝ × ℝ × ℝ)

/-- The exponential map on `HeisenbergSpace ε hε` is defined on the entire tangent space. -/
@[simp] theorem expDomain_heisenbergSpace_eq_univ (p : HeisenbergSpace ε hε) :
    TauCeti.Manifold.expDomain 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p = Set.univ :=
  TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (E := ℝ × ℝ × ℝ) (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) p

/-- Left invariance of Riemannian distance on `HeisenbergSpace ε hε`. -/
theorem dist_heisenbergSpace_symmMul_left (a p q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε hε (Heisenberg.symmMul a p))
        (toHeisenberg ε hε (Heisenberg.symmMul a q)) =
      dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) := by
  have hisom : Isometry (leftMulIsometry ε hε a) :=
    TauCeti.RiemannianIsometry.instIsometryClass.isometry (leftMulIsometry ε hε a)
  simpa only [leftMulIsometry_apply, ofHeisenberg_toHeisenberg] using
    hisom.dist_eq (toHeisenberg ε hε p) (toHeisenberg ε hε q)

/-- Parabolic homothety `(x, y, z) ↦ (x / ε, y / ε, z / ε²)` mapping `g_ε` to `g_1`. -/
@[expose, nolint defsWithUnderscore] def homothetyMap (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 / ε, p.2.1 / ε, p.2.2 / ε ^ 2)

@[simp, grind =] lemma homothetyMap_apply (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    homothetyMap ε p = (p.1 / ε, p.2.1 / ε, p.2.2 / ε ^ 2) := rfl

private lemma fderiv_homothetyMap_apply (ε : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (homothetyMap ε) p v = homothetyMap ε v := by
  have hd : DifferentiableAt ℝ (homothetyMap ε) p := by
    unfold homothetyMap; fun_prop
  have hd' : DifferentiableAt ℝ (homothetyMap ε) (p + (0 : ℝ) • v) := by
    simpa using hd
  have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  have h1 : HasDerivAt (fun t : ℝ ↦ (p.1 + t * v.1) / ε) (v.1 / ε) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1).div_const ε
  have h2 : HasDerivAt (fun t : ℝ ↦ (p.2.1 + t * v.2.1) / ε) (v.2.1 / ε) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1).div_const ε
  have h3 : HasDerivAt (fun t : ℝ ↦ (p.2.2 + t * v.2.2) / ε ^ 2) (v.2.2 / ε ^ 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2).div_const (ε ^ 2)
  have hprod0 : HasDerivAt (fun t : ℝ ↦ ((p.1 + t * v.1) / ε, (p.2.1 + t * v.2.1) / ε,
      (p.2.2 + t * v.2.2) / ε ^ 2)) (homothetyMap ε v) 0 :=
    h1.prodMk (h2.prodMk h3)
  have hprod : HasDerivAt (fun t : ℝ ↦ homothetyMap ε (p + t • v)) (homothetyMap ε v) 0 := by
    convert hprod0 using 1
    rfl
  simpa using hc.unique hprod

private lemma pathELength_homothetyMap {γ : ℝ → HeisenbergSpace ε hε} {a b : ℝ} :
    Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t ↦ toHeisenberg 1 zero_lt_one (homothetyMap ε (ofHeisenberg ε hε (γ t)))) a b =
      ENNReal.ofReal ε⁻¹ * Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ a b := by
  let ψ : HeisenbergSpace ε hε → HeisenbergSpace 1 zero_lt_one :=
    fun x ↦ toHeisenberg 1 zero_lt_one (homothetyMap ε (ofHeisenberg ε hε x))
  have hψ_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ψ := by
    have hfun : ψ = toHeisenbergDiffeomorph 1 zero_lt_one ∘ homothetyMap ε ∘
        (toHeisenbergDiffeomorph ε hε).symm := rfl
    rw [hfun]
    exact (toHeisenbergDiffeomorph 1 zero_lt_one).contMDiff.comp
      (((by unfold homothetyMap; fun_prop : ContDiff ℝ ω (homothetyMap ε)).contMDiff.of_le
        le_top).comp (toHeisenbergDiffeomorph ε hε).symm.contMDiff)
  have hψ_diff := hψ_smooth.mdifferentiable (by simp)
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 hε.le)]
  congr 1
  by_cases hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t
  · have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ψ ∘ γ) t 1 =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ψ (γ t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t 1) := by
      rw [mfderiv_comp t (hψ_diff (γ t)) hγt, ContinuousLinearMap.comp_apply]
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ψ ∘ γ) t 1‖ =
      ε⁻¹ * ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t 1‖
    rw [hcomp]
    set u := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t 1
    have hd : DifferentiableAt ℝ (homothetyMap ε) (ofHeisenberg ε hε (γ t)) := by
      unfold homothetyMap; fun_prop
    have hψ_deriv : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ψ (γ t)
        (fderiv ℝ (homothetyMap ε) (ofHeisenberg ε hε (γ t))) :=
      hd.hasFDerivAt.hasMFDerivAt
    have hcast : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (ψ (γ t))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ψ (γ t) u) =
        homothetyMap ε (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) u) := by
      rw [hψ_deriv.mfderiv]
      exact fderiv_homothetyMap_apply ε (ofHeisenberg ε hε (γ t)) _
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.2 hε.le) (norm_nonneg _))).mp ?_
    rw [mul_pow, heisenbergSpace_norm_sq_eq, heisenbergSpace_norm_sq_eq, hcast]
    set U := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t) u
    have hθ : contactOneForm (ofHeisenberg 1 zero_lt_one (ψ (γ t))) (homothetyMap ε U) =
        (ε ^ 2)⁻¹ * contactOneForm (ofHeisenberg ε hε (γ t)) U := by
      simp only [ψ, ofHeisenberg_toHeisenberg, homothetyMap_apply, contactOneForm_apply]
      field_simp [hε.ne']
    rw [hθ]
    simp only [homothetyMap_apply, one_pow, inv_one, one_mul]
    field_simp [hε.ne']
  · have hcomp_nd : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ψ ∘ γ) t := by
      intro hc
      let ψInv : HeisenbergSpace 1 zero_lt_one → HeisenbergSpace ε hε :=
        fun y ↦ toHeisenberg ε hε (homothetyMap ε⁻¹ (ofHeisenberg 1 zero_lt_one y))
      have hψInv : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ψInv := by
        have hfun : ψInv = toHeisenbergDiffeomorph ε hε ∘ homothetyMap ε⁻¹ ∘
            (toHeisenbergDiffeomorph 1 zero_lt_one).symm := rfl
        rw [hfun]
        exact (toHeisenbergDiffeomorph ε hε).contMDiff.comp
          (((by unfold homothetyMap; fun_prop : ContDiff ℝ ω (homothetyMap ε⁻¹)).contMDiff.of_le
            le_top).comp (toHeisenbergDiffeomorph 1 zero_lt_one).symm.contMDiff)
      have hcomp_eq : ψInv ∘ (ψ ∘ γ) = γ := by
        funext s
        apply HeisenbergSpace.ext
        simp only [Function.comp_apply, ψInv, ψ, ofHeisenberg_toHeisenberg, homothetyMap_apply,
          inv_pow]
        ext <;> field_simp [hε.ne']
      exact hγt (hcomp_eq ▸ (hψInv.mdifferentiable (by simp) _).comp t hc)
    rw [show (fun t ↦ toHeisenberg 1 zero_lt_one (homothetyMap ε (ofHeisenberg ε hε (γ t)))) =
        ψ ∘ γ from rfl,
      mfderiv_zero_of_not_mdifferentiableAt hγt, mfderiv_zero_of_not_mdifferentiableAt hcomp_nd]
    simp only [zero_apply, norm_zero, mul_zero]

/-- Exact homothety relation `d_ε(p, q) = ε * d_1(homothetyMap ε p, homothetyMap ε q)`. -/
theorem dist_heisenbergSpace_eq (p q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) =
      ε * dist (toHeisenberg 1 zero_lt_one (homothetyMap ε p))
        (toHeisenberg 1 zero_lt_one (homothetyMap ε q)) := by
  have hed : edist (toHeisenberg ε hε p) (toHeisenberg ε hε q) =
      ENNReal.ofReal ε * edist (toHeisenberg 1 zero_lt_one (homothetyMap ε p))
        (toHeisenberg 1 zero_lt_one (homothetyMap ε q)) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ × ℝ × ℝ)),
      IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ × ℝ × ℝ))]
    refine le_antisymm ?_ ?_
    · rw [mul_comm,
        ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top,
        div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos hε]
      refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ₁ h0 h1 hγ₁ ↦ ?_
      let γ : ℝ → HeisenbergSpace ε hε :=
        fun t ↦ toHeisenberg ε hε (homothetyMap ε⁻¹ (ofHeisenberg 1 zero_lt_one (γ₁ t)))
      have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1
          (fun y : HeisenbergSpace 1 zero_lt_one ↦
            toHeisenberg ε hε (homothetyMap ε⁻¹ (ofHeisenberg 1 zero_lt_one y))) := by
        have hfun : (fun y : HeisenbergSpace 1 zero_lt_one ↦
            toHeisenberg ε hε (homothetyMap ε⁻¹ (ofHeisenberg 1 zero_lt_one y))) =
            toHeisenbergDiffeomorph ε hε ∘ homothetyMap ε⁻¹ ∘
              (toHeisenbergDiffeomorph 1 zero_lt_one).symm := rfl
        rw [hfun]
        exact ((toHeisenbergDiffeomorph ε hε).contMDiff.comp
          (((by unfold homothetyMap; fun_prop : ContDiff ℝ ω (homothetyMap ε⁻¹)).contMDiff.of_le
            le_top).comp (toHeisenbergDiffeomorph 1 zero_lt_one).symm.contMDiff)).of_le (by simp)
      have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 1) :=
        hφ.comp_contMDiffOn hγ₁
      have h0' : γ 0 = toHeisenberg ε hε p := by
        dsimp only [γ]; rw [h0, ofHeisenberg_toHeisenberg]
        congr 1; ext <;> simp [homothetyMap_apply] <;> field_simp [hε.ne']
      have h1' : γ 1 = toHeisenberg ε hε q := by
        dsimp only [γ]; rw [h1, ofHeisenberg_toHeisenberg]
        congr 1; ext <;> simp [homothetyMap_apply] <;> field_simp [hε.ne']
      have hle := Manifold.riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) hγ h0' h1'
        zero_le_one
      have hcomp : (fun t ↦ toHeisenberg 1 zero_lt_one (homothetyMap ε (ofHeisenberg ε hε (γ t)))) =
          γ₁ := by
        funext t
        apply HeisenbergSpace.ext
        simp only [γ, ofHeisenberg_toHeisenberg, homothetyMap_apply, inv_pow]
        ext <;> field_simp [hε.ne']
      have hp := pathELength_homothetyMap (γ := γ) (a := 0) (b := 1)
      rw [hcomp] at hp
      calc ENNReal.ofReal ε⁻¹ *
            Manifold.riemannianEDist 𝓘(ℝ, ℝ × ℝ × ℝ)
              (toHeisenberg ε hε p) (toHeisenberg ε hε q)
          ≤ ENNReal.ofReal ε⁻¹ * Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 :=
            mul_le_mul_right hle (ENNReal.ofReal ε⁻¹)
        _ = Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ₁ 0 1 := hp.symm
    · refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
      let γ₁ : ℝ → HeisenbergSpace 1 zero_lt_one :=
        fun t ↦ toHeisenberg 1 zero_lt_one (homothetyMap ε (ofHeisenberg ε hε (γ t)))
      have hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1
          (fun x : HeisenbergSpace ε hε ↦
            toHeisenberg 1 zero_lt_one (homothetyMap ε (ofHeisenberg ε hε x))) := by
        have hfun : (fun x : HeisenbergSpace ε hε ↦
            toHeisenberg 1 zero_lt_one (homothetyMap ε (ofHeisenberg ε hε x))) =
            toHeisenbergDiffeomorph 1 zero_lt_one ∘ homothetyMap ε ∘
              (toHeisenbergDiffeomorph ε hε).symm := rfl
        rw [hfun]
        exact ((toHeisenbergDiffeomorph 1 zero_lt_one).contMDiff.comp
          (((by unfold homothetyMap; fun_prop : ContDiff ℝ ω (homothetyMap ε)).contMDiff.of_le
            le_top).comp (toHeisenbergDiffeomorph ε hε).symm.contMDiff)).of_le (by simp)
      have hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ₁ (Icc 0 1) :=
        hψ.comp_contMDiffOn hγ
      have h0' : γ₁ 0 = toHeisenberg 1 zero_lt_one (homothetyMap ε p) := by
        dsimp only [γ₁]; rw [h0]; rfl
      have h1' : γ₁ 1 = toHeisenberg 1 zero_lt_one (homothetyMap ε q) := by
        dsimp only [γ₁]; rw [h1]; rfl
      have hle := Manifold.riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) hγ₁ h0' h1'
        zero_le_one
      rw [pathELength_homothetyMap] at hle
      calc ENNReal.ofReal ε *
            Manifold.riemannianEDist 𝓘(ℝ, ℝ × ℝ × ℝ)
              (toHeisenberg 1 zero_lt_one (homothetyMap ε p))
              (toHeisenberg 1 zero_lt_one (homothetyMap ε q))
          ≤ ENNReal.ofReal ε *
              (ENNReal.ofReal ε⁻¹ * Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1) :=
            mul_le_mul_right hle (ENNReal.ofReal ε)
        _ = (ENNReal.ofReal ε * ENNReal.ofReal ε⁻¹) *
              Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 := by
            rw [mul_assoc]
        _ = Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 := by
            rw [← ENNReal.ofReal_mul hε.le, mul_inv_cancel₀ hε.ne', ENNReal.ofReal_one, one_mul]
  have hdist := congrArg ENNReal.toReal hed
  simpa [dist_edist, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] using hdist

end CarrierInstances

end RiemannianCarrier

end Papers.arxiv_2511_20491
