module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Diatta, M. Ciss, A. S. Diallo, "Ricci
   Solitons on a family of three dimensional Lorentzian Walker manifolds", arXiv:2508.10217,
   https://arxiv.org/abs/2508.10217. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Papers.arxiv_2508_10217.Coords
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Three-Dimensional Lorentzian Walker Metrics

This module formalizes the family of three-dimensional Walker metrics `g_f` introduced in Section 2
(`eq2.1`) of Diatta, Ciss, and Diallo (`arXiv:2508.10217`), together with matrix and inverse
formulas, Lorentzian signature verification, the lightlike coordinate field `∂_t`, and chart-metric
compatibility on `U : TopologicalSpace.Opens E3`.

## Main declarations

* `Papers.arxiv_2508_10217.walkerBilinCLM`, `Papers.arxiv_2508_10217.walkerMatrix`,
  `Papers.arxiv_2508_10217.walkerInvMatrix`: the Walker bilinear form, its `3 × 3` matrix
  `eq2.1`, and its explicit inverse for `ε² = 1`.
* `Papers.arxiv_2508_10217.walkerMetric`: smooth nondegenerate metric
  `ContMDiffNondegenerateMetric (I := I3) (M := U)` for any smooth `f` and `ε² = 1`.
* `Papers.arxiv_2508_10217.walkerMetric_signature_pos`,
  `Papers.arxiv_2508_10217.walkerMetric_isLorentzian`,
  `Papers.arxiv_2508_10217.walkerMetric_signature_neg`,
  `Papers.arxiv_2508_10217.walkerMetric_isLightlike_dt`: signature `(2, 1)` for `ε = 1`,
  signature `(1, 2)` for `ε = -1`, and nullity of `∂_t`.
* `Papers.arxiv_2508_10217.walkerMetric_chartMetric_eventuallyEq`: local chart-metric agreement.

## Source correspondence

* Section 2 of Diatta, Ciss, and Diallo (`arXiv:2508.10217`):
  - Equation (2.1): `walkerMatrix`, `walkerBilinCLM`, `walkerMetric`,
    `walkerMetric_isLorentzian`, `walkerMetric_signature_neg`, `walkerMetric_isLightlike_dt`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Matrix Metric Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2508_10217

/-! ### 1. The Walker Bilinear Form, Matrix, Inverse, and Metric (`eq2.1`) -/

/-- The symmetric continuous bilinear form
`g_{ε,c}(u, v) = u₀ v₂ + u₂ v₀ + ε u₁ v₁ + c u₂ v₂` on `E3`. -/
def walkerBilinCLM (ε c : ℝ) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (projE3 0).smulRight (projE3 2) + (projE3 2).smulRight (projE3 0) +
    ε • (projE3 1).smulRight (projE3 1) + c • (projE3 2).smulRight (projE3 2)

theorem walkerBilinCLM_def (ε c : ℝ) :
    walkerBilinCLM ε c =
      (projE3 0).smulRight (projE3 2) + (projE3 2).smulRight (projE3 0) +
        ε • (projE3 1).smulRight (projE3 1) + c • (projE3 2).smulRight (projE3 2) := by
  rfl

@[simp, grind =]
theorem walkerBilinCLM_apply (ε c : ℝ) (u v : E3) :
    walkerBilinCLM ε c u v = u 0 * v 2 + u 2 * v 0 + ε * (u 1 * v 1) + c * (u 2 * v 2) := by
  simp only [walkerBilinCLM_def, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    projE3_apply, smul_eq_mul]

theorem contDiff_walkerBilinCLM (ε : ℝ) : ContDiff ℝ ∞ (walkerBilinCLM ε) := by
  let _ : NormedAddCommGroup (E3 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E3 →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
  exact ((contDiff_const.add contDiff_const).add contDiff_const).add
    (contDiff_id.smul contDiff_const)

theorem walkerBilinCLM_isSymm (ε c : ℝ) : (walkerBilinCLM ε c).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, walkerBilinCLM_apply]; ring⟩

theorem walkerBilinCLM_nondegenerate {ε : ℝ} (hε : ε ^ 2 = 1) (c : ℝ) :
    (walkerBilinCLM ε c).toBilinForm.Nondegenerate := by
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  have hsep : ∀ u : E3, (∀ v : E3, (walkerBilinCLM ε c).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    have h0 := hu (walkerBasis 0)
    have h1 := hu (walkerBasis 1)
    have h2 := hu (walkerBasis 2)
    simp only [ContinuousLinearMap.toBilinForm_apply, walkerBilinCLM_apply, walkerBasis_apply]
      at h0 h1 h2
    have hu2 : u 2 = 0 := by simpa using h0
    have hu1 : u 1 = 0 := by
      have : ε * u 1 = 0 := by simpa using h1
      exact (mul_eq_zero.mp this).resolve_left hε0
    have hu0 : u 0 = 0 := by simpa [hu2] using h2
    ext i
    fin_cases i <;> simp [hu0, hu1, hu2]
  exact ⟨hsep, fun v hv ↦
    hsep v fun u ↦ by rw [(walkerBilinCLM_isSymm ε c).eq]; exact hv u⟩

/-- The `3 × 3` symmetric Walker metric matrix `eq2.1`:
`[[0, 0, 1], [0, ε, 0], [1, 0, c]]`. -/
def walkerMatrix (ε c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, ε, 0; 1, 0, c]

/-- The inverse Walker matrix `[[-c, 0, 1], [0, ε, 0], [1, 0, 0]]` for `ε² = 1`. -/
def walkerInvMatrix (ε c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-c, 0, 1; 0, ε, 0; 1, 0, 0]

theorem walkerMatrix_def (ε c : ℝ) :
    walkerMatrix ε c = !![0, 0, 1; 0, ε, 0; 1, 0, c] := by rfl

theorem walkerInvMatrix_def (ε c : ℝ) :
    walkerInvMatrix ε c = !![-c, 0, 1; 0, ε, 0; 1, 0, 0] := by rfl

theorem walkerMatrix_eq_toMatrix₂ (ε c : ℝ) :
    LinearMap.toMatrix₂ walkerBasis walkerBasis (walkerBilinCLM ε c).toBilinForm =
      walkerMatrix ε c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix₂_apply, walkerMatrix_def, walkerBilinCLM_apply]

theorem walkerMatrix_mul_walkerInvMatrix {ε : ℝ} (hε : ε ^ 2 = 1) (c : ℝ) :
    walkerMatrix ε c * walkerInvMatrix ε c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkerMatrix_def, walkerInvMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
  linarith [hε]

theorem walkerInvMatrix_mul_walkerMatrix {ε : ℝ} (hε : ε ^ 2 = 1) (c : ℝ) :
    walkerInvMatrix ε c * walkerMatrix ε c = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [walkerMatrix_def, walkerInvMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
  linarith [hε]

theorem walkerInvMatrix_eq_inv {ε : ℝ} (hε : ε ^ 2 = 1) (c : ℝ) :
    (walkerMatrix ε c)⁻¹ = walkerInvMatrix ε c :=
  Matrix.inv_eq_right_inv (walkerMatrix_mul_walkerInvMatrix hε c)

@[simp]
theorem det_walkerMatrix (ε c : ℝ) : (walkerMatrix ε c).det = -ε := by
  rw [walkerMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private def walkerRawBilinSection (U : Opens E3) (f : E3 → ℝ) (ε : ℝ) (p : U) :
    TangentSpace I3 p →L[ℝ] TangentSpace I3 p →L[ℝ] ℝ :=
  let e := (walkerTangentEquiv p).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (walkerBilinCLM ε (f p.1))

private theorem walkerRawBilinSection_apply (U : Opens E3) (f : E3 → ℝ) (ε : ℝ) (p : U)
    (u v : TangentSpace I3 p) :
    walkerRawBilinSection U f ε p u v =
      walkerBilinCLM ε (f p.1) (walkerTangentEquiv p u) (walkerTangentEquiv p v) := by
  rfl

/-- The smooth 3D Lorentzian Walker metric `g_f` on an open subset `U ⊆ E3`, defined by `f` and
`ε` (`ε² = 1`). -/
def walkerMetric (U : Opens E3) (f : E3 → ℝ) (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    (ε : ℝ) (hε : ε ^ 2 = 1) :
    ContMDiffNondegenerateMetric (I := I3) (M := U) where
  toContMDiffSection :=
    ⟨walkerRawBilinSection U f ε, by
      intro x
      rw [contMDiffAt_section_iff]
      have hfx : ContDiffAt ℝ ∞ f x.1 := hf.contDiffAt (U.isOpen.mem_nhds x.2)
      have hcomp : ContMDiffAt I3 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ) ∞
          (fun y : U ↦ walkerBilinCLM ε (f y.1)) x :=
        ((contDiff_walkerBilinCLM ε).contDiffAt.comp x.1 hfx).contMDiffAt.comp x
          contMDiff_subtype_val.contMDiffAt
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [
        (trivializationAt E3 (TangentSpace I3 : U → Type _) x).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E3 (TangentSpace I3 : U → Type _) x),
        eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I3) x] with y hy hsymm
      have hy' : y ∈ (chartAt E3 x).source := by simpa using hy
      have hyhom : y ∈ (trivializationAt (E3 →L[ℝ] ℝ)
          (fun z : U ↦ TangentSpace I3 z →L[ℝ] ℝ) x).baseSet := by
        simpa using hy'
      ext v w
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_apply,
        Trivialization.linearMapAt_apply, hy, hyhom, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ↓reduceIte]
      rw [walkerRawBilinSection_apply]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet,
        Set.mem_univ, ↓reduceIte, Trivial.trivialization_apply]
      have hsymm' (z : E3) :
          walkerTangentEquiv y
              ((trivializationAt E3 (TangentSpace I3 : U → Type _) x).symm y z) = z := by
        rw [← Trivialization.symmL_apply (R := ℝ) _ hy, walkerTangentEquiv_def,
          ContinuousLinearEquiv.trans_apply, hsymm z, TangentBundle.symmL_model_space]
        exact NormedSpace.fromTangentSpace_apply _ _
      rw [hsymm' v, hsymm' w]⟩
  symm x := ⟨fun v w ↦ by
    change walkerRawBilinSection U f ε x v w = walkerRawBilinSection U f ε x w v
    rw [walkerRawBilinSection_apply, walkerRawBilinSection_apply]
    exact (walkerBilinCLM_isSymm ε (f x.1)).eq _ _⟩
  nondegenerate x := by
    convert (walkerBilinCLM_nondegenerate hε (f x.1)).congr
      (walkerTangentEquiv x).symm.toLinearEquiv using 1
    ext v w
    change walkerRawBilinSection U f ε x v w =
      (walkerBilinCLM ε (f x.1)) ((walkerTangentEquiv x).symm.symm v)
        ((walkerTangentEquiv x).symm.symm w)
    rw [walkerRawBilinSection_apply]
    simp

@[simp, grind =]
theorem walkerMetric_apply {U : Opens E3} {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f (U : Set E3))
    {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) (u v : TangentSpace I3 p) :
    walkerMetric U f hf ε hε p u v =
      walkerTangentEquiv p u 0 * walkerTangentEquiv p v 2 +
        walkerTangentEquiv p u 2 * walkerTangentEquiv p v 0 +
        ε * (walkerTangentEquiv p u 1 * walkerTangentEquiv p v 1) +
        f p.1 * (walkerTangentEquiv p u 2 * walkerTangentEquiv p v 2) := by
  change walkerRawBilinSection U f ε p u v = _
  rw [walkerRawBilinSection_apply, walkerBilinCLM_apply]

/-! ### 2. Lorentzian Signature and Lightlike Coordinate Vector Field -/

private def walkerDiagEquiv (c : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] E3 where
  toFun a := mkWalkerPt (((1 - c) / 2) * a 0 - ((1 + c) / 2) * a 2) (a 1) (a 0 + a 2)
  invFun u := ![u 0 + ((1 + c) / 2) * u 2, u 1, -u 0 + ((1 - c) / 2) * u 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by ext i; fin_cases i <;> simp <;> ring
  left_inv a := by
    ext i; fin_cases i <;> simp [Fin.isValue] <;> ring
  right_inv u := by
    ext i; fin_cases i <;> simp [Fin.isValue] <;> ring

private theorem walkerBilinCLM_equivalent_weightedSumSquares (ε c : ℝ) :
    QuadraticMap.Equivalent (walkerBilinCLM ε c).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ ![1, ε, -1]) := by
  refine ⟨{ toLinearEquiv := (walkerDiagEquiv c).symm, map_app' := fun u ↦ ?_ }⟩
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
    LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    walkerBilinCLM_apply]
  have h0 : (walkerDiagEquiv c).symm u 0 = u 0 + ((1 + c) / 2) * u 2 := by rfl
  have h1 : (walkerDiagEquiv c).symm u 1 = u 1 := by rfl
  have h2 : (walkerDiagEquiv c).symm u 2 = -u 0 + ((1 - c) / 2) * u 2 := by rfl
  change 1 * ((walkerDiagEquiv c).symm u 0 * (walkerDiagEquiv c).symm u 0) +
      ε * ((walkerDiagEquiv c).symm u 1 * (walkerDiagEquiv c).symm u 1) +
      -1 * ((walkerDiagEquiv c).symm u 2 * (walkerDiagEquiv c).symm u 2) = _
  rw [h0, h1, h2]
  ring

private theorem walkerMetric_equiv_signs {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    QuadraticMap.Equivalent
      ((walkerMetric U f hf ε hε p).toBilinForm.toQuadraticMap)
      (QuadraticMap.weightedSumSquares ℝ ![1, ε, -1]) := by
  have h1 : QuadraticMap.Equivalent
      ((walkerMetric U f hf ε hε p).toBilinForm.toQuadraticMap)
      (walkerBilinCLM ε (f p.1)).toBilinForm.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := (walkerTangentEquiv p).toLinearEquiv, map_app' := fun v ↦ ?_ }⟩
    change walkerMetric U f hf ε hε p v v =
      walkerBilinCLM ε (f p.1) (walkerTangentEquiv p v) (walkerTangentEquiv p v)
    rw [walkerMetric_apply, walkerBilinCLM_apply]
  exact h1.trans (walkerBilinCLM_equivalent_weightedSumSquares ε (f p.1))

private theorem card_signType_pos_two_one :
    ({i : Fin 3 | (![1, 1, -1] : Fin 3 → SignType) i = 1}.ncard = 2) ∧
      ({i : Fin 3 | (![1, 1, -1] : Fin 3 → SignType) i = -1}.ncard = 1) := by
  have h1 : {i : Fin 3 | (![1, 1, -1] : Fin 3 → SignType) i = 1} = {0, 1} := by
    ext i; fin_cases i <;> simp
  have h2 : {i : Fin 3 | (![1, 1, -1] : Fin 3 → SignType) i = -1} = {2} := by
    ext i; fin_cases i <;> simp
  rw [h1, h2]
  simp

private theorem card_signType_one_two :
    ({i : Fin 3 | (![1, -1, -1] : Fin 3 → SignType) i = 1}.ncard = 1) ∧
      ({i : Fin 3 | (![1, -1, -1] : Fin 3 → SignType) i = -1}.ncard = 2) := by
  have h1 : {i : Fin 3 | (![1, -1, -1] : Fin 3 → SignType) i = 1} = {0} := by
    ext i; fin_cases i <;> simp
  have h2 : {i : Fin 3 | (![1, -1, -1] : Fin 3 → SignType) i = -1} = {1, 2} := by
    ext i; fin_cases i <;> simp
  rw [h1, h2]
  simp

/-- For `ε = 1`, the Walker metric has Lorentzian signature `(2, 1)` at every point of `U`. -/
theorem walkerMetric_signature_pos {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (p : U) :
    (walkerMetric U f hf 1 (by norm_num)).signature p = (2, 1) := by
  have heq := walkerMetric_equiv_signs hf (by norm_num : (1 : ℝ) ^ 2 = 1) p
  have hcast : (QuadraticMap.weightedSumSquares ℝ ![1, (1 : ℝ), -1]) =
      QuadraticMap.weightedSumSquares ℝ fun i : Fin 3 ↦
        ((![1, 1, -1] : Fin 3 → SignType) i : ℝ) := by
    congr 1; funext i; fin_cases i <;> simp
  rw [hcast] at heq
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq,
      QuadraticForm.sigPos_weightedSumSquares_signType, card_signType_pos_two_one.1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq,
      QuadraticForm.sigNeg_weightedSumSquares_signType, card_signType_pos_two_one.2]

/-- For `ε = 1`, `walkerMetric U f hf 1 _` is a 3-dimensional Lorentzian metric in the sense of
`TauCeti.Manifold.IsLorentzianMetric 2`. -/
theorem walkerMetric_isLorentzian {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) :
    IsLorentzianMetric 2 (walkerMetric U f hf 1 (by norm_num)) :=
  (isLorentzianMetric_iff 2 (walkerMetric U f hf 1 (by norm_num))).2 fun p ↦
    walkerMetric_signature_pos hf p

/-- For `ε = -1`, the Walker metric has signature `(1, 2)` at every point of `U`. -/
theorem walkerMetric_signature_neg {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (p : U) :
    (walkerMetric U f hf (-1) (by norm_num)).signature p = (1, 2) := by
  have heq := walkerMetric_equiv_signs hf (by norm_num : (-1 : ℝ) ^ 2 = 1) p
  have hcast : (QuadraticMap.weightedSumSquares ℝ ![1, (-1 : ℝ), -1]) =
      QuadraticMap.weightedSumSquares ℝ fun i : Fin 3 ↦
        ((![1, -1, -1] : Fin 3 → SignType) i : ℝ) := by
    congr 1; funext i; fin_cases i <;> simp
  rw [hcast] at heq
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, heq.sigPos_eq,
      QuadraticForm.sigPos_weightedSumSquares_signType, card_signType_one_two.1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, heq.sigNeg_eq,
      QuadraticForm.sigNeg_weightedSumSquares_signType, card_signType_one_two.2]

/-- The first coordinate vector `∂_t` is lightlike (null) everywhere for `g_f`. -/
theorem walkerMetric_isLightlike_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    IsLightlikeVector (walkerMetric U f hf ε hε) p
      ((walkerTangentEquiv p).symm (walkerBasis 0)) := by
  rw [isLightlikeVector_iff]
  refine ⟨?_, ?_⟩
  · rw [walkerMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    simp
  · intro h
    have h' := congrArg (fun v : TangentSpace I3 p ↦ (walkerTangentEquiv p v) 0) h
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero, walkerBasis_zero, mkWalkerPt_zero,
      PiLp.zero_apply] at h'
    norm_num at h'

/-! ### 3. Chart-Metric Bridges -/

theorem mem_interior_range_I3 {U : Opens E3} (p : U) :
    extChartAt I3 p p ∈ interior (Set.range I3) := by
  rw [ModelWithCorners.range_eq_univ, interior_univ]
  exact Set.mem_univ _

theorem extChartAt_symm_walker {U : Opens E3} (p : U) {z : E3}
    (hz : z ∈ (extChartAt I3 p).target) :
    ((extChartAt I3 p).symm z : E3) = z := by
  rw [Opens.coe_extChartAt_symm_apply U p hz]
  rfl

/-- Near `p : U`, the canonical tangent identification `walkerTangentEquiv` inverts the inverse
trivialization at `p`. -/
theorem walkerTangentEquiv_trivializationAt_symm {U : Opens E3} (p : U) :
    ∀ᶠ y in 𝓝 p, ∀ v : E3,
      walkerTangentEquiv y ((trivializationAt E3 (TangentSpace I3 : U → Type _) p).symm y v) =
        v := by
  filter_upwards [
    (trivializationAt E3 (TangentSpace I3 : U → Type _) p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E3 (TangentSpace I3 : U → Type _) p),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I3) p] with y hy hsy v
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy, walkerTangentEquiv_def,
    ContinuousLinearEquiv.trans_apply, hsy v, TangentBundle.symmL_model_space]
  exact NormedSpace.fromTangentSpace_apply _ _

/-- Near `p.1 : E3`, the chart metric of `walkerMetric U f hf ε hε` coincides with the raw model
bilinear field `z ↦ walkerBilinCLM ε (f z)`. -/
theorem walkerMetric_chartMetric_eventuallyEq {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).chartMetric p =ᶠ[𝓝 p.1] fun z ↦ walkerBilinCLM ε (f z) := by
  have htarget : (extChartAt I3 p).target ∈ 𝓝 p.1 := by
    rw [Opens.extChartAt_opens_target]
    exact U.isOpen.mem_nhds p.2
  have hsymm_cont : ContinuousAt (extChartAt I3 p).symm p.1 :=
    (continuousOn_extChartAt_symm (I := I3) p).continuousAt htarget
  have hsymm_p : (extChartAt I3 p).symm p.1 = p := by
    change (extChartAt I3 p).symm (extChartAt I3 p p) = p
    exact (extChartAt I3 p).left_inv (mem_extChartAt_source p)
  have hloc_z : ∀ᶠ z in 𝓝 p.1, ∀ v : E3,
      walkerTangentEquiv ((extChartAt I3 p).symm z)
        ((trivializationAt E3 (TangentSpace I3 : U → Type _) p).symm
          ((extChartAt I3 p).symm z) v) = v := by
    have htend : Tendsto (extChartAt I3 p).symm (𝓝 p.1) (𝓝 p) := by
      conv_rhs => rw [← hsymm_p]
      exact hsymm_cont.tendsto
    exact htend.eventually (walkerTangentEquiv_trivializationAt_symm p)
  filter_upwards [htarget, hloc_z] with z hz hv
  ext u w
  rw [(walkerMetric U f hf ε hε).chartMetric_apply hz u w,
    walkerMetric_apply hf hε, hv u, hv w, extChartAt_symm_walker p hz, walkerBilinCLM_apply]

end Papers.arxiv_2508_10217

end
