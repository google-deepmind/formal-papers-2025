module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyun Xu, Ming Xu, "Left invariant complex
   Finsler metrics on a complex Lie group", arXiv:2512.19353v2, https://arxiv.org/abs/2512.19353v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19353.Defs
public import Papers.arxiv_2512_19353.HolomorphicFrames
public import Papers.arxiv_2512_19353.InvariantVectors
public import Papers.arxiv_2512_19353.InvariantFrames
public import PaperLib.Geometry.Finsler.Complex.Metric
public import PaperLib.Geometry.Finsler.Complex.Wirtinger
public import PaperLib.Geometry.Manifold.HolomorphicCompleteLift

import PaperLib.Geometry.Finsler.Complex.ChernConnection
import PaperLib.Geometry.Lie.EquivariantTangent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Chart Frame Transition Matrices and Complete Lifts for `arXiv:2512.19353`

Formalization of the chart transition calculus of Section 3.2 of `arXiv:2512.19353` inside
`namespace Papers.arxiv_2512_19353`:
- Equation (3.9): chart transition matrices `leftFrameMat`, `leftFrameInvMat`, `rightFrameMat`,
  `rightFrameInvMat`, inverse and adjoint identities, fiber coordinate changes, holomorphicity,
  and vertical frame formulas in induced holomorphic tangent charts.
- Lemma 3.5: coordinate expressions of $\widetilde{U}_j$, $\widetilde{V}_j$, and $\partial_{z^j}$
  in terms of complete lifts and vertical lifts of the invariant frames.

All declarations in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Set TauCeti Topology
  VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2512_19353

section ChartHelpers

private lemma mfderiv_symm_comp_chart
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (e : OpenPartialHomeomorph M N)
    (he_to : ContMDiffOn I I' ∞ e e.source) (he_inv : ContMDiffOn I' I ∞ e.symm e.target)
    {z : N} (hz : z ∈ e.target) :
    ((tangentSpaceCast I' (e (e.symm z)) z).toContinuousLinearMap.comp
        (mfderiv I I' e (e.symm z))).comp (mfderiv I' I e.symm z) =
      ContinuousLinearMap.id 𝕜 (TangentSpace I' z) ∧
      (mfderiv I' I e.symm z).comp
        ((tangentSpaceCast I' (e (e.symm z)) z).toContinuousLinearMap.comp
          (mfderiv I I' e (e.symm z))) =
        ContinuousLinearMap.id 𝕜 (TangentSpace I (e.symm z)) := by
  have hx := e.map_target hz
  have hd_to := (he_to.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd_inv := (he_inv.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · have hL : (e ∘ e.symm) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun _ hw ↦ e.right_inv hw
    have hid := ((hasMFDerivAt_id (I := I') (M := N) z).congr_of_eventuallyEq_abuse hL).mfderiv
    ext v; exact DFunLike.congr_fun
      ((hd_to.hasMFDerivAt.comp z hd_inv.hasMFDerivAt).mfderiv.symm.trans hid :
        (_ : E' →L[𝕜] E') = _) v
  · have hR : (e.symm ∘ e) =ᶠ[𝓝 (e.symm z)] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun _ hw ↦ e.left_inv hw
    have hd_inv' : MDifferentiableAt I' I e.symm (e (e.symm z)) := by rwa [e.right_inv hz]
    have hcomp := (hd_inv'.hasMFDerivAt.comp (e.symm z) hd_to.hasMFDerivAt).mfderiv
    have hid :=
      ((hasMFDerivAt_id (I := I) (M := M) (e.symm z)).congr_of_eventuallyEq_abuse hR).mfderiv
    have hstep : ∀ y, y = e (e.symm z) →
        ((mfderiv I' I e.symm y).comp ((tangentSpaceCast I' (e (e.symm z))
          y).toContinuousLinearMap.comp (mfderiv I I' e (e.symm z))) : E →L[𝕜] E) =
          (ContinuousLinearMap.id 𝕜 (TangentSpace I (e.symm z)) : E →L[𝕜] E) := by
      rintro y rfl; exact hcomp.symm.trans hid
    ext u; exact DFunLike.congr_fun (hstep z (e.right_inv hz).symm) u

private lemma mfderiv_chart_symm_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    (e : OpenPartialHomeomorph G E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z w) : E) = w :=
  DFunLike.congr_fun (mfderiv_symm_comp_chart e (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hz).1 w

private lemma mfderiv_symm_chart_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    (e : OpenPartialHomeomorph G E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (v : TangentSpace 𝓘(ℂ, E) (e.symm z)) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z) v) : E) = (v : E) :=
  DFunLike.congr_fun (mfderiv_symm_comp_chart e (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hz).2 v

private lemma mpullback_chart_symm_eq
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) ∞ M)
    (V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x) {z : E} (hz : z ∈ e.target) :
    (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z : E) =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e (e.symm z) (V (e.symm z)) : E) := by
  have ⟨h1, h2⟩ := mfderiv_symm_comp_chart e (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hz
  rw [VectorField.mpullback_apply]
  exact DFunLike.congr_fun (ContinuousLinearMap.inverse_eq h2 h1) (V (e.symm z))

private lemma md_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (a x : G) : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (· * a) x :=
  (contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := a)).mdifferentiable (by simp) x

private lemma mulRightInvariantVectorField_mfderiv_mul_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {g : G} (v : TangentSpace 𝓘(ℂ, E) g) :
    (mulRightInvariantVectorField (I := 𝓘(ℂ, E)) ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm
      (tangentSpaceCastModel 𝓘(ℂ, E) (g * g⁻¹) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g⁻¹) g v))) g :
      E) = (v : E) := by
  have hcomp := mfderiv_comp_apply_of_eq g (md_mul_right g 1) (md_mul_right g⁻¹ g)
    (mul_inv_cancel g) v
  rw [show (· * g) ∘ (· * g⁻¹) = id from funext (inv_mul_cancel_right · g),
    mfderiv_id, ContinuousLinearMap.id_apply] at hcomp
  rw [mulRightInvariantVectorField_apply]; exact hcomp.symm

private lemma mfderiv_mul_inv_mulRightInvariantVectorField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (w : GroupLieAlgebra 𝓘(ℂ, E) G) (g : G) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g⁻¹) g
      (mulRightInvariantVectorField (I := 𝓘(ℂ, E)) w g) : E) = (w : E) := by
  have hcomp := mfderiv_comp_apply_of_eq (1 : G) (md_mul_right g⁻¹ g) (md_mul_right g 1)
    (one_mul g) w
  rw [show (· * g⁻¹) ∘ (· * g) = id from funext (mul_inv_cancel_right · g),
    mfderiv_id, ContinuousLinearMap.id_apply] at hcomp
  rw [mulRightInvariantVectorField_apply]; exact hcomp.symm

private lemma contDiffAt_prod_field {𝕜 ι V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (s : Finset ι) {f : ι → V → ℂ}
    [NormedAlgebra 𝕜 ℂ] {x : V} (hf : ∀ i ∈ s, ContDiffAt 𝕜 ∞ (f i) x) :
    ContDiffAt 𝕜 ∞ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffAt_const
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y from
      funext fun y ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_matrix_inv_of_isUnit {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAlgebra 𝕜 ℂ]
    {n : ℕ} (M : V → Matrix (Fin n) (Fin n) ℂ) {x : V}
    (hM : ∀ i j : Fin n, ContDiffAt 𝕜 ∞ (fun y ↦ M y i j) x) (hU : IsUnit (M x)) (i j : Fin n) :
    ContDiffAt 𝕜 ∞ (fun y ↦ (M y)⁻¹ i j) x := by
  have hdet_cd : ContDiffAt 𝕜 ∞ (fun y : V ↦ (M y).det) x := by
    rw [show (fun y : V ↦ (M y).det) = fun y : V ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin n, M y (σ a) a from
      funext fun y ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul
      (contDiffAt_prod_field Finset.univ fun a _ ↦ hM (σ a) a)
  have hadj_cd : ContDiffAt 𝕜 ∞
      (fun y : V ↦ ((M y).updateRow j (Pi.single i (1 : ℂ))).det) x := by
    rw [show (fun y : V ↦ ((M y).updateRow j (Pi.single i (1 : ℂ))).det) =
        fun y : V ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ a : Fin n, (if σ a = j then Pi.single i (1 : ℂ) a else M y (σ a) a) from
      funext fun y ↦ by
        simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun a _ ↦ ?_)
        by_cases ha : σ a = j <;> simp [ha]]
    refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod_field Finset.univ
      fun a _ ↦ if ha : σ a = j then (by simpa [ha] using contDiffAt_const)
        else (by simpa [ha] using hM (σ a) a))
  rw [show (fun y : V ↦ (M y)⁻¹ i j) = fun y : V ↦ (M y).det⁻¹ *
      ((M y).updateRow j (Pi.single i (1 : ℂ))).det from funext fun y ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]]
  exact ((contDiffAt_inv (𝕜 := 𝕜) ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero).comp x
    hdet_cd).mul hadj_cd

private lemma repr_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) {ι : Type*} (s : Finset ι) (f : ι → V) (i : Fin n) :
    b.repr (∑ j ∈ s, f j) i = ∑ j ∈ s, b.repr (f j) i := by
  rw [← b.coord_apply, map_sum]; simp only [Module.Basis.coord_apply]

end ChartHelpers

section ChartFramePullbacks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
  (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)

/-- Pullback of the left-invariant frame vector field $U_j$ into chart `e`:
$e_*^{-1} U_j(z) = \sum_i A^i_j(z) \partial_{z^i}$. -/
theorem mpullback_leftFrameVec (j : Fin n) (z : E) :
    VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (leftFrameVec b j) z =
      ∑ i : Fin n, leftFrameMat b e be z i j • be i := by
  simp only [leftFrameMat_apply]; exact (be.sum_repr _).symm

/-- Pullback of the right-invariant frame vector field $V_j$ into chart `e`:
$e_*^{-1} V_j(z) = \sum_i C^i_j(z) \partial_{z^i}$. -/
theorem mpullback_rightFrameVec (j : Fin n) (z : E) :
    VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (rightFrameVec b j) z =
      ∑ i : Fin n, rightFrameMat b e be z i j • be i := by
  simp only [rightFrameMat_apply]; exact (be.sum_repr _).symm

omit [Group G] in
private lemma frameVec_eq_sum_chartDeriv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) (c : Fin n → ℂ) {z : E} (hz : z ∈ e.target)
    (hV : VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z = ∑ i : Fin n, c i • be i) :
    V (e.symm z) = ∑ i : Fin n, c i • mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be i) := by
  let D : E →L[ℂ] TangentSpace 𝓘(ℂ, E) (e.symm z) :=
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z).comp
      (tangentSpaceCastModel 𝓘(ℂ, E) z).symm.toContinuousLinearMap
  have h1 : D (tangentSpaceCastModel 𝓘(ℂ, E) z
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z)) = V (e.symm z) := by
    apply (tangentSpaceCastModel 𝓘(ℂ, E) (e.symm z)).injective
    change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z
        (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z) : E) = _
    rw [mpullback_chart_symm_eq e he V hz]; exact mfderiv_symm_chart_apply e he hz (V (e.symm z))
  have hmp : tangentSpaceCastModel 𝓘(ℂ, E) z
      (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z) = ∑ i : Fin n, c i • be i := hV
  rw [← h1, hmp, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ D.map_smul _ _

/-- **Equation (3.9)**: $U_j = \sum_i A^i_j \partial_{z^i}$ on `e.target`. -/
theorem leftFrameVec_eq_sum_chartDeriv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (j : Fin n) :
    leftFrameVec b j (e.symm z) =
      ∑ i : Fin n, leftFrameMat b e be z i j • mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be i) :=
  frameVec_eq_sum_chartDeriv e be he (leftFrameVec b j) (fun i ↦ leftFrameMat b e be z i j) hz
    (mpullback_leftFrameVec b e be j z)

/-- **Equation (3.9)**: $V_j = \sum_i C^i_j \partial_{z^i}$ on `e.target`. -/
theorem rightFrameVec_eq_sum_chartDeriv (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (j : Fin n) :
    rightFrameVec b j (e.symm z) =
      ∑ i : Fin n, rightFrameMat b e be z i j • mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be i) :=
  frameVec_eq_sum_chartDeriv e be he (rightFrameVec b j) (fun i ↦ rightFrameMat b e be z i j) hz
    (mpullback_rightFrameVec b e be j z)

end ChartFramePullbacks

section ChartFrameTransitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
  (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)

/-- **Equation (3.9)**: $\partial_{z^j} = \sum_i B^i_j U_i$. -/
theorem chartDeriv_eq_sum_leftFrameVec (z : E) (j : Fin n) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j) =
      ∑ i : Fin n, leftFrameInvMat b e be z i j • leftFrameVec b i (e.symm z) := by
  let v : GroupLieAlgebra 𝓘(ℂ, E) G :=
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm z)⁻¹ * ·) (e.symm z)
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))
  have hsum : ∑ i : Fin n, leftFrameInvMat b e be z i j • leftFrameVec b i (e.symm z) =
      TauCeti.leftTrivializationFiberLinearEquiv 𝓘(ℂ, E) G (e.symm z)
        (∑ i : Fin n, b.repr v i • b i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, TauCeti.leftTrivializationFiberLinearEquiv_apply, leftFrameVec_apply,
        leftFrameInvMat_apply]
  rw [hsum, b.sum_repr v, TauCeti.leftTrivializationFiberLinearEquiv_apply]
  exact (TauCeti.mulInvariantVectorField_mfderiv_inv_mul _).symm

/-- **Equation (3.9)**: $\partial_{z^j} = \sum_i D^i_j V_i$. -/
theorem chartDeriv_eq_sum_rightFrameVec (z : E) (j : Fin n) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j) =
      ∑ i : Fin n, rightFrameInvMat b e be z i j • rightFrameVec b i (e.symm z) := by
  let v : GroupLieAlgebra 𝓘(ℂ, E) G :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm
      (tangentSpaceCastModel 𝓘(ℂ, E) (e.symm z * (e.symm z)⁻¹)
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (e.symm z)⁻¹) (e.symm z)
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))))
  have hsum : ∑ i : Fin n, rightFrameInvMat b e be z i j • rightFrameVec b i (e.symm z) =
      mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (∑ i : Fin n, b.repr v i • b i)
        (e.symm z) := by
    rw [mulRightInvariantVectorField_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * e.symm z) 1).map_smul, rightFrameVec_apply,
        rightFrameInvMat_apply, mulRightInvariantVectorField_apply]; rfl
  rw [hsum, b.sum_repr v]
  exact (mulRightInvariantVectorField_mfderiv_mul_inv _).symm

omit [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma frameMat_mul_frameInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (V : Fin n → ∀ g : G, TangentSpace 𝓘(ℂ, E) g) (M B : E → Fin n → Fin n → ℂ)
    {z : E} (hz : z ∈ e.target)
    (hchart : ∀ k, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be k) = ∑ j : Fin n, B z j k • V j (e.symm z))
    (hM : ∀ j i, M z i j = be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (V j) z) i)
    (i k : Fin n) :
    ∑ j : Fin n, M z i j * B z j k = if i = k then 1 else 0 := by
  let T : TangentSpace 𝓘(ℂ, E) (e.symm z) →L[ℂ] E :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (e (e.symm z))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z))
  have h0 := congrArg (fun v : TangentSpace 𝓘(ℂ, E) (e.symm z) ↦ be.repr (T v) i) (hchart k)
  have hT : T (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be k)) = be k := mfderiv_chart_symm_apply e he hz _
  rw [hT, be.repr_self, Finsupp.single_apply, map_sum, repr_sum] at h0
  have hterm (j : Fin n) : be.repr (T (B z j k • V j (e.symm z))) i = M z i j * B z j k := by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, hM j i,
      mpullback_chart_symm_eq e he (V j) hz]; rfl
  simp_rw [hterm] at h0; simpa only [eq_comm] using h0

/-- **Equation (3.9)**: $\sum_j A^i_j B^j_k = \delta^i_k$. -/
theorem leftFrameMat_mul_leftFrameInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i k : Fin n) :
    ∑ j : Fin n, leftFrameMat b e be z i j * leftFrameInvMat b e be z j k =
      if i = k then 1 else 0 :=
  frameMat_mul_frameInvMat e be he (leftFrameVec b) (leftFrameMat b e be)
    (leftFrameInvMat b e be) hz (chartDeriv_eq_sum_leftFrameVec b e be z)
    (fun j i ↦ leftFrameMat_apply b e be z i j) i k

/-- **Equation (3.9)**: $\sum_j C^i_j D^j_k = \delta^i_k$. -/
theorem rightFrameMat_mul_rightFrameInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i k : Fin n) :
    ∑ j : Fin n, rightFrameMat b e be z i j * rightFrameInvMat b e be z j k =
      if i = k then 1 else 0 :=
  frameMat_mul_frameInvMat e be he (rightFrameVec b) (rightFrameMat b e be)
    (rightFrameInvMat b e be) hz (chartDeriv_eq_sum_rightFrameVec b e be z)
    (fun j i ↦ rightFrameMat_apply b e be z i j) i k

omit [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma frameInvMat_mul_frameMat (_he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (V : Fin n → ∀ g : G, TangentSpace 𝓘(ℂ, E) g) (M B : E → Fin n → Fin n → ℂ)
    {z : E} (_hz : z ∈ e.target)
    (L : TangentSpace 𝓘(ℂ, E) (e.symm z) →L[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G)
    (hLV : ∀ k, L (V k (e.symm z)) = b k)
    (hLB : ∀ i j, b.repr (L (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i = B z i j)
    (hV : ∀ k, V k (e.symm z) = ∑ j : Fin n, M z j k • mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))
    (i k : Fin n) :
    ∑ j : Fin n, B z i j * M z j k = if i = k then 1 else 0 := by
  have h0 := congrArg (fun v : TangentSpace 𝓘(ℂ, E) (e.symm z) ↦ b.repr (L v) i) (hV k)
  rw [hLV k, b.repr_self, Finsupp.single_apply, map_sum, repr_sum] at h0
  have hterm (j : Fin n) :
      b.repr (L (M z j k • mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i = B z i j * M z j k := by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, hLB i j]
  simp_rw [hterm] at h0; simpa only [eq_comm] using h0

/-- **Equation (3.9)**: $\sum_j B^i_j A^j_k = \delta^i_k$. -/
theorem leftFrameInvMat_mul_leftFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i k : Fin n) :
    ∑ j : Fin n, leftFrameInvMat b e be z i j * leftFrameMat b e be z j k =
      if i = k then 1 else 0 :=
  frameInvMat_mul_frameMat b e be he (leftFrameVec b) (leftFrameMat b e be)
    (leftFrameInvMat b e be) hz
    ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℂ, E) ((e.symm z)⁻¹ * e.symm z)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm z)⁻¹ * ·) (e.symm z))))
    (fun k ↦ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective (by
      rw [leftFrameVec_apply]
      exact congrArg (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G))
        (TauCeti.mfderiv_inv_mul_mulInvariantVectorField (b k) (e.symm z))))
    (fun i j ↦ (leftFrameInvMat_apply b e be z i j).symm)
    (fun k ↦ leftFrameVec_eq_sum_chartDeriv b e be he hz k) i k

/-- **Equation (3.9)**: $\sum_j D^i_j C^j_k = \delta^i_k$. -/
theorem rightFrameInvMat_mul_rightFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i k : Fin n) :
    ∑ j : Fin n, rightFrameInvMat b e be z i j * rightFrameMat b e be z j k =
      if i = k then 1 else 0 :=
  frameInvMat_mul_frameMat b e be he (rightFrameVec b) (rightFrameMat b e be)
    (rightFrameInvMat b e be) hz
    ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℂ, E) (e.symm z * (e.symm z)⁻¹)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (e.symm z)⁻¹) (e.symm z))))
    (fun k ↦ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective (by
      rw [rightFrameVec_apply]
      exact mfderiv_mul_inv_mulRightInvariantVectorField (b k) (e.symm z)))
    (fun i j ↦ (rightFrameInvMat_apply b e be z i j).symm)
    (fun k ↦ rightFrameVec_eq_sum_chartDeriv b e be he hz k) i k

omit [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma frameInvMat_mul_otherMat (e : OpenPartialHomeomorph G E)
    (be : Module.Basis (Fin n) ℂ E) {z : E} (V₁ : ∀ g : G, TangentSpace 𝓘(ℂ, E) g)
    (V₂ : Fin n → ∀ g : G, TangentSpace 𝓘(ℂ, E) g)
    (M₁ : E → Fin n → ℂ) (B₂ : E → Fin n → Fin n → ℂ) (c : Fin n → ℂ)
    (L : TangentSpace 𝓘(ℂ, E) (e.symm z) →L[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G)
    (hV₁₂ : V₁ (e.symm z) = ∑ l : Fin n, c l • V₂ l (e.symm z))
    (hV₁D : V₁ (e.symm z) = ∑ k : Fin n, M₁ z k • mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be k))
    (hLV₂ : ∀ l, L (V₂ l (e.symm z)) = b l)
    (hLB₂ : ∀ k, b.repr (L (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be k))) = fun m ↦ B₂ z m k)
    (i : Fin n) :
    ∑ k : Fin n, B₂ z i k * M₁ z k = c i := by
  have h0 := congrArg (fun v : TangentSpace 𝓘(ℂ, E) (e.symm z) ↦ b.repr (L v) i)
    (hV₁₂.symm.trans hV₁D)
  rw [map_sum, repr_sum, map_sum, repr_sum] at h0
  have hL1 (l : Fin n) : b.repr (L (c l • V₂ l (e.symm z))) i = c l * (if l = i then 1 else 0) := by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hLV₂ l, b.repr_self,
      Finsupp.single_apply]
  have hL2 (k : Fin n) :
      b.repr (L (M₁ z k • mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be k))) i = B₂ z i k * M₁ z k := by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, hLB₂ k]
  simp_rw [hL1, hL2] at h0; simpa using h0.symm

/-- **Equation (3.9)**: $\sum_k B^i_k C^k_j = \psi^i_j(e^{-1}(z))$. -/
theorem leftFrameInvMat_mul_rightFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i j : Fin n) :
    ∑ k : Fin n, leftFrameInvMat b e be z i k * rightFrameMat b e be z k j =
      adInvMat b (e.symm z) i j :=
  frameInvMat_mul_otherMat b e be (rightFrameVec b j) (leftFrameVec b)
    (fun z' k ↦ rightFrameMat b e be z' k j) (leftFrameInvMat b e be)
    (fun l ↦ adInvMat b (e.symm z) l j)
    ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℂ, E) ((e.symm z)⁻¹ * e.symm z)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm z)⁻¹ * ·) (e.symm z))))
    (rightFrameVec_eq_sum_leftFrameVec b j (e.symm z))
    (rightFrameVec_eq_sum_chartDeriv b e be he hz j)
    (fun l ↦ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective (by
      rw [leftFrameVec_apply]
      exact congrArg (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G))
        (TauCeti.mfderiv_inv_mul_mulInvariantVectorField (b l) (e.symm z))))
    (fun k ↦ funext fun m ↦ (leftFrameInvMat_apply b e be z m k).symm) i

/-- **Equation (3.9)**: $\sum_k D^i_k A^k_j = \phi^i_j(e^{-1}(z))$. -/
theorem rightFrameInvMat_mul_leftFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i j : Fin n) :
    ∑ k : Fin n, rightFrameInvMat b e be z i k * leftFrameMat b e be z k j =
      adMat b (e.symm z) i j :=
  frameInvMat_mul_otherMat b e be (leftFrameVec b j) (rightFrameVec b)
    (fun z' k ↦ leftFrameMat b e be z' k j) (rightFrameInvMat b e be)
    (fun l ↦ adMat b (e.symm z) l j)
    ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℂ, E) (e.symm z * (e.symm z)⁻¹)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (e.symm z)⁻¹) (e.symm z))))
    (leftFrameVec_eq_sum_rightFrameVec b j (e.symm z))
    (leftFrameVec_eq_sum_chartDeriv b e be he hz j)
    (fun l ↦ (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective (by
      rw [rightFrameVec_apply]
      exact mfderiv_mul_inv_mulRightInvariantVectorField (b l) (e.symm z)))
    (fun k ↦ funext fun m ↦ (rightFrameInvMat_apply b e be z m k).symm) i

private lemma mat_mul_inv_cancel_left {M B C D : Fin n → Fin n → ℂ}
    (hMB : ∀ i r, ∑ j : Fin n, M i j * B j r = if i = r then 1 else 0)
    (hBC : ∀ r k, ∑ j : Fin n, B r j * C j k = D r k) (i k : Fin n) :
    ∑ j : Fin n, M i j * D j k = C i k := by
  simp_rw [← hBC, Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum (r : Fin n) : ∑ j : Fin n, M i j * (B j r * C r k) =
      (if i = r then 1 else 0) * C r k := by
    rw [← hMB i r, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  simp_rw [hsum]; simp

/-- **Equation (3.9)**: $\sum_j A^i_j \psi^j_k(e^{-1}(z)) = C^i_k$. -/
theorem leftFrameMat_mul_adInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i k : Fin n) :
    ∑ j : Fin n, leftFrameMat b e be z i j * adInvMat b (e.symm z) j k =
      rightFrameMat b e be z i k :=
  mat_mul_inv_cancel_left (leftFrameMat_mul_leftFrameInvMat b e be he hz)
    (leftFrameInvMat_mul_rightFrameMat b e be he hz) i k

/-- **Equation (3.9)**: $\sum_j C^i_j \phi^j_k(e^{-1}(z)) = A^i_k$. -/
theorem rightFrameMat_mul_adMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i k : Fin n) :
    ∑ j : Fin n, rightFrameMat b e be z i j * adMat b (e.symm z) j k =
      leftFrameMat b e be z i k :=
  mat_mul_inv_cancel_left (rightFrameMat_mul_rightFrameInvMat b e be he hz)
    (rightFrameInvMat_mul_leftFrameMat b e be he hz) i k

private lemma frameCoord_symm_eq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (coord : Fin n → TangentBundle 𝓘(ℂ, E) G → ℂ) (B : E → Fin n → Fin n → ℂ)
    {z : E} (w : E) (L : TangentSpace 𝓘(ℂ, E) (e.symm z) →L[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G)
    (hc : ∀ i, coord i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      b.repr (L (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z w)) i)
    (hB : ∀ i j, B z i j = b.repr (L (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z (be j))) i)
    (i : Fin n) :
    coord i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      ∑ j : Fin n, B z i j * be.repr w j := by
  let D : E →L[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G :=
    L.comp ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z).comp
      (tangentSpaceCastModel 𝓘(ℂ, E) z).symm.toContinuousLinearMap)
  rw [hc i]; conv_lhs => rw [← be.sum_repr w]
  change b.repr (D (∑ j : Fin n, be.repr w j • be j)) i = _
  rw [map_sum, repr_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, hB i j]; rfl

/-- **Equation (3.9)**: $u^i = \sum_j B^i_j w^j$ at $\Phi_e^{-1}(z, w)$. -/
theorem leftFrameCoord_symm_eq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (_hz : z ∈ e.target) (w : E) (i : Fin n) :
    leftFrameCoord b i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      ∑ j : Fin n, leftFrameInvMat b e be z i j * be.repr w j :=
  frameCoord_symm_eq b e be he (leftFrameCoord b) (leftFrameInvMat b e be) w
    ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℂ, E) ((e.symm z)⁻¹ * e.symm z)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm z)⁻¹ * ·) (e.symm z))))
    (fun k ↦ by simp [leftFrameCoord_apply, ComplexFinsler.tangentHolomorphicChart_symm_apply]; rfl)
    (fun k j ↦ leftFrameInvMat_apply b e be z k j) i

/-- **Equation (3.9)**: $v^i = \sum_j D^i_j w^j$ at $\Phi_e^{-1}(z, w)$. -/
theorem rightFrameCoord_symm_eq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (_hz : z ∈ e.target) (w : E) (i : Fin n) :
    rightFrameCoord b i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      ∑ j : Fin n, rightFrameInvMat b e be z i j * be.repr w j :=
  frameCoord_symm_eq b e be he (rightFrameCoord b) (rightFrameInvMat b e be) w
    ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℂ, E) (e.symm z * (e.symm z)⁻¹)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (e.symm z)⁻¹) (e.symm z))))
    (fun k ↦ by
      simp [rightFrameCoord_apply, ComplexFinsler.tangentHolomorphicChart_symm_apply]; rfl)
    (fun k j ↦ rightFrameInvMat_apply b e be z k j) i

/-- **Equation (3.9)**: $w^i = \sum_j A^i_j u^j$ at $\Phi_e^{-1}(z, w)$. -/
theorem chartCoord_eq_sum_leftFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (i : Fin n) :
    be.repr w i = ∑ j : Fin n, leftFrameMat b e be z i j *
      leftFrameCoord b j ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  simp_rw [leftFrameCoord_symm_eq b e be he hz w, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, leftFrameMat_mul_leftFrameInvMat b e be he hz i, ite_mul, one_mul,
    zero_mul]; simp

/-- **Equation (3.9)**: $w^i = \sum_j C^i_j v^j$ at $\Phi_e^{-1}(z, w)$. -/
theorem chartCoord_eq_sum_rightFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (i : Fin n) :
    be.repr w i = ∑ j : Fin n, rightFrameMat b e be z i j *
      rightFrameCoord b j ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  simp_rw [rightFrameCoord_symm_eq b e be he hz w, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, rightFrameMat_mul_rightFrameInvMat b e be he hz i, ite_mul, one_mul,
    zero_mul]; simp

/-- **Equation (3.9)**: $u^i(p) = \sum_j B^i_j(e(p.1)) w^j(p)$ for $p.1 \in e.\mathrm{source}$. -/
theorem leftFrameCoord_eq_sum_leftFrameInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.1 ∈ e.source) (i : Fin n) :
    leftFrameCoord b i p = ∑ j : Fin n, leftFrameInvMat b e be (e p.1) i j *
      be.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e p.1 p.2) j := by
  have hinv := (ComplexFinsler.tangentHolomorphicChart e he).left_inv hp
  rw [ComplexFinsler.tangentHolomorphicChart_apply] at hinv
  conv_lhs => rw [← hinv]
  exact leftFrameCoord_symm_eq b e be he (e.map_source hp) _ i

/-- **Equation (3.9)**: $v^i(p) = \sum_j D^i_j(e(p.1)) w^j(p)$ for $p.1 \in e.\mathrm{source}$. -/
theorem rightFrameCoord_eq_sum_rightFrameInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {p : TangentBundle 𝓘(ℂ, E) G} (hp : p.1 ∈ e.source) (i : Fin n) :
    rightFrameCoord b i p = ∑ j : Fin n, rightFrameInvMat b e be (e p.1) i j *
      be.repr (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e p.1 p.2) j := by
  have hinv := (ComplexFinsler.tangentHolomorphicChart e he).left_inv hp
  rw [ComplexFinsler.tangentHolomorphicChart_apply] at hinv
  conv_lhs => rw [← hinv]
  exact rightFrameCoord_symm_eq b e be he (e.map_source hp) _ i

private lemma contDiffAt_mpullback_chart_coord
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) G)))
    {z : E} (hz : z ∈ e.target) (i : Fin n) :
    ContDiffAt ℂ ∞
      (fun z' ↦ be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z') i) z := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  have he_tm : ContMDiffOn 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent ∞
      (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) e) (TotalSpace.proj ⁻¹' e.source) := fun q hq ↦
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hq)).contMDiffAt_tangentMap (m := ∞) le_rfl).contMDiffWithinAt
  have hes := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hz)
  have hcomp := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℂ, E))).contMDiffAt.comp z
    ((he_tm.contMDiffAt ((e.open_source.preimage (FiberBundle.continuous_proj E
      (TangentSpace 𝓘(ℂ, E)))).mem_nhds (e.map_target hz))).comp z ((hV (e.symm z)).comp z hes))
  have hsnd : ContDiffAt ℂ ∞ (fun z' : E ↦
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z') (V (e.symm z')) : E)) z := by
    have hcd := (contMDiffAt_iff.mp hcomp).2
    simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at hcd
    exact contDiff_snd.contDiffAt.comp z hcd
  refine ((be.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z hsnd).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun z' hz' ↦ ?_)
  rw [show (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z' : E) =
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z') (V (e.symm z')) : E) from
    mpullback_chart_symm_eq e he V hz']; rfl

/-- Holomorphicity of $A^i_j(z)$ on `e.target`. -/
theorem contDiffAt_leftFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i j : Fin n) :
    ContDiffAt ℂ ∞ (fun z' ↦ leftFrameMat b e be z' i j) z := by
  simpa only [leftFrameMat_apply] using
    contDiffAt_mpullback_chart_coord e be he (leftFrameVec_contMDiff b j) hz i

/-- Holomorphicity of $C^i_j(z)$ on `e.target`. -/
theorem contDiffAt_rightFrameMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i j : Fin n) :
    ContDiffAt ℂ ∞ (fun z' ↦ rightFrameMat b e be z' i j) z := by
  simpa only [rightFrameMat_apply] using
    contDiffAt_mpullback_chart_coord e be he (rightFrameVec_contMDiff b j) hz i

private lemma frameMat_isUnit_and_inv {M B : Fin n → Fin n → ℂ}
    (h : ∀ i k, ∑ j : Fin n, M i j * B j k = if i = k then 1 else 0) :
    IsUnit (Matrix.of M) ∧ (Matrix.of M)⁻¹ = Matrix.of B := by
  have hmul : Matrix.of M * Matrix.of B = 1 := by
    ext i k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]; exact h i k
  have hdet : (Matrix.of M).det * (Matrix.of B).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩),
    Matrix.inv_eq_right_inv hmul⟩

omit [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma contDiffAt_frameInvMat (_he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {M B : E → Fin n → Fin n → ℂ} {z : E} (hz : z ∈ e.target)
    (hcd : ∀ z' ∈ e.target, ∀ r s, ContDiffAt ℂ ∞ (fun x ↦ M x r s) z')
    (hinv : ∀ z' ∈ e.target, ∀ i k, ∑ j : Fin n, M z' i j * B z' j k = if i = k then 1 else 0)
    (i j : Fin n) :
    ContDiffAt ℂ ∞ (fun z' ↦ B z' i j) z := by
  refine (contDiffAt_matrix_inv_of_isUnit (fun z' ↦ Matrix.of (M z')) (hcd z hz)
    (frameMat_isUnit_and_inv (hinv z hz)).1 i j).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun z' hz' ↦ ?_)
  rw [(frameMat_isUnit_and_inv (hinv z' hz')).2]; rfl

/-- Holomorphicity of $B^i_j(z)$ on `e.target`. -/
theorem contDiffAt_leftFrameInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i j : Fin n) :
    ContDiffAt ℂ ∞ (fun z' ↦ leftFrameInvMat b e be z' i j) z :=
  contDiffAt_frameInvMat e he hz (fun _ hz' ↦ contDiffAt_leftFrameMat b e be he hz')
    (fun _ hz' ↦ leftFrameMat_mul_leftFrameInvMat b e be he hz') i j

/-- Holomorphicity of $D^i_j(z)$ on `e.target`. -/
theorem contDiffAt_rightFrameInvMat (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (i j : Fin n) :
    ContDiffAt ℂ ∞ (fun z' ↦ rightFrameInvMat b e be z' i j) z :=
  contDiffAt_frameInvMat e he hz (fun _ hz' ↦ contDiffAt_rightFrameMat b e be he hz')
    (fun _ hz' ↦ rightFrameMat_mul_rightFrameInvMat b e be he hz') i j

/-- Holomorphicity of $g \mapsto B^i_j(e(g))$ at any $g_0 \in e.\mathrm{source}$. -/
theorem contMDiffAt_leftFrameInvMat_comp (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {g₀ : G} (hg₀ : g₀ ∈ e.source) (i j : Fin n) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun g ↦ leftFrameInvMat b e be (e g) i j) g₀ :=
  (contDiffAt_leftFrameInvMat b e be he (e.map_source hg₀) i j).contMDiffAt.comp g₀
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hg₀))

/-- Holomorphicity of $g \mapsto D^i_j(e(g))$ at any $g_0 \in e.\mathrm{source}$. -/
theorem contMDiffAt_rightFrameInvMat_comp (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {g₀ : G} (hg₀ : g₀ ∈ e.source) (i j : Fin n) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (fun g ↦ rightFrameInvMat b e be (e g) i j) g₀ :=
  (contDiffAt_rightFrameInvMat b e be he (e.map_source hg₀) i j).contMDiffAt.comp g₀
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hg₀))

end ChartFrameTransitions

section ChartFrameVertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
  (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)

omit [Group G] in
private lemma mpullback_tangentChart_verticalLift [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) {z : E} (hz : z ∈ e.target) (w : E) :
    VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm (Manifold.verticalLiftComplex V) (z, w) =
      ((0 : E), VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z) := by
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let q₀ : ModelProd E E := (z, w); let p := Φ.symm q₀
  let u : E := VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z
  have hmem := ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas e he
  let D : E →L[ℂ] E := (tangentSpaceCastModel 𝓘(ℂ, E) p.1).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z)
  have hΦs_md : MDifferentiableAt (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀ :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hmem).contMDiffAt
      (Φ.open_target.mem_nhds ⟨hz, Set.mem_univ _⟩)).mdifferentiableAt (by simp)
  have hcomp_mf := hΦs_md.hasMFDerivAt.comp w
    ((hasMFDerivAt_const (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E)) z w).prodMk (hasMFDerivAt_id w))
  have hcomp_chart : writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent w (Φ.symm ∘ fun w' ↦ (z, w')) =
      fun w' : E ↦ ((extChartAt 𝓘(ℂ, E) p.1 p.1 : E), D w') := by
    funext w'; refine Prod.ext rfl ?_
    change (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.1 (Φ.symm (z, w'))).2 = D w'
    rw [TangentBundle.trivializationAt_apply]
    exact tangentCoordChange_self (mem_extChartAt_source p.1)
  have hlin : HasFDerivAt (fun w' : E ↦ ((extChartAt 𝓘(ℂ, E) p.1 p.1 : E), D w'))
      ((0 : E →L[ℂ] E).prod D) w :=
    (hasFDerivAt_const (extChartAt 𝓘(ℂ, E) p.1 p.1 : E) w).prodMk D.hasFDerivAt
  have hmf_eq : (mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀
      ((0 : E), u) : E × E) = (Manifold.verticalLiftComplex V p : E × E) := by
    have h1 := DFunLike.congr_fun hcomp_mf.mfderiv u
    have h2 := DFunLike.congr_fun hcomp_mf.mdifferentiableAt.mfderiv u
    simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ,
      extChartAt_model_space_eq_id] at h2
    change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (Φ.symm ∘ fun w' ↦ (z, w')) w u : E × E) =
      (mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀ ((0 : E), u) : E × E) at h1
    change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E).tangent (Φ.symm ∘ fun w' ↦ (z, w')) w u : E × E) =
      fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent w (Φ.symm ∘ fun w' ↦ (z, w'))) w u
      at h2
    rw [hcomp_chart, hlin.fderiv] at h2
    have hDu : D u = (V p.1 : E) := by
      change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z u : E) = _
      dsimp only [u]; rw [mpullback_chart_symm_eq e he V hz]
      exact mfderiv_symm_chart_apply e he hz (V (e.symm z))
    rw [Manifold.verticalLiftComplex_apply]
    change (mfderiv _ _ Φ.symm q₀ ((0 : E), u) : E × E) = ((0 : E), (V p.1 : E))
    rw [← hDu]; exact h1.symm.trans h2
  have ⟨h1, h2⟩ := mfderiv_symm_comp_chart Φ (contMDiffOn_of_mem_maximalAtlas hmem)
    (contMDiffOn_symm_of_mem_maximalAtlas hmem) (z := q₀) ⟨hz, Set.mem_univ _⟩
  rw [VectorField.mpullback_apply, ContinuousLinearMap.inverse_eq h2 h1]
  have hvmf : mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀ ((0 : E), u) =
      Manifold.verticalLiftComplex V p :=
    (tangentSpaceCastModel 𝓘(ℂ, E).tangent p).injective hmf_eq
  rw [← hvmf]; exact DFunLike.congr_fun h1 ((0 : E), u)

omit [Group G] in
private lemma holoDirDeriv_tangentChart_eq [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (U : ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q)
    (f : TangentBundle 𝓘(ℂ, E) G → ℂ) {z : E} (hz : z ∈ e.target) (w : E)
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    holoDirDeriv U f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      TauCeti.wirtingerDeriv
        (fun q : E × E ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm q)) (z, w)
        (VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
          (ComplexFinsler.tangentHolomorphicChart e he).symm U (z, w)) := by
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let q₀ : ModelProd E E := (z, w); let p := Φ.symm q₀
  let g : ModelProd E E → ℂ := fun q ↦ f (Φ.symm q)
  let I_T := 𝓘(ℂ, E).tangent; let I_MP := 𝓘(ℂ, E).prod 𝓘(ℂ, E)
  have hmem := ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas e he
  have hp_src : p ∈ Φ.source := Φ.map_target ⟨hz, Set.mem_univ _⟩
  have hΦp : Φ p = q₀ := Φ.right_inv ⟨hz, Set.mem_univ _⟩
  have hΦ_cd : ContMDiffAt I_T I_MP ∞ Φ p :=
    (contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt (Φ.open_source.mem_nhds hp_src)
  have hΦs_cd : ContMDiffAt I_MP I_T ∞ Φ.symm q₀ :=
    (contMDiffOn_symm_of_mem_maximalAtlas hmem).contMDiffAt
      (Φ.open_target.mem_nhds ⟨hz, Set.mem_univ _⟩)
  have hΦ_C : MDifferentiableAt I_T I_MP Φ p := hΦ_cd.mdifferentiableAt (by simp)
  have hΦ_R : MDifferentiableAt (I_T.restrictScalars ℝ) (I_MP.restrictScalars ℝ) Φ p :=
    (hΦ_cd.restrictScalars ℝ).mdifferentiableAt (by simp)
  have hg_M : MDifferentiableAt (I_MP.restrictScalars ℝ) 𝓘(ℝ, ℂ) g (Φ p) := by
    rw [hΦp]; exact hf.comp q₀ ((hΦs_cd.restrictScalars ℝ).mdifferentiableAt (by simp))
  have hf_eq : f =ᶠ[𝓝 p] g ∘ Φ :=
    Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hp_src) fun q hq ↦ by simp [g, Φ.left_inv hq]
  have hmv (v : TangentSpace (I_T.restrictScalars ℝ) p) :
      mvfderiv (I_T.restrictScalars ℝ) f p v = fderiv ℝ (fun q : E × E ↦ f (Φ.symm q)) (z, w)
        (mfderiv (I_T.restrictScalars ℝ) (I_MP.restrictScalars ℝ) Φ p v) := by
    have h0 : mvfderiv (I_T.restrictScalars ℝ) f p v =
        mvfderiv (I_T.restrictScalars ℝ) (g ∘ Φ) p v := by
      simp only [mvfderiv, hf_eq.mfderiv_eq]; rfl
    rw [h0, DFunLike.congr_fun (mvfderiv_comp_of_eq hg_M hΦ_R rfl) v,
      ContinuousLinearMap.comp_apply]
    have h1 := DFunLike.congr_fun hg_M.mfderiv
      (mfderiv (I_T.restrictScalars ℝ) (I_MP.restrictScalars ℝ) Φ p v)
    simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h1
    change (mvfderiv (I_MP.restrictScalars ℝ) g (Φ p) _ : ℂ) = _ at h1
    have hwr_g : writtenInExtChartAt (I_MP.restrictScalars ℝ) 𝓘(ℝ, ℂ) (Φ p) g =
        fun q : E × E ↦ f (Φ.symm q) := by
      funext q; simp only [writtenInExtChartAt, ModelWithCorners.extChartAt_restrictScalars]; rfl
    have hext : (extChartAt (I_MP.restrictScalars ℝ) (Φ p) (Φ p) : E × E) = (z, w) := by
      rw [ModelWithCorners.extChartAt_restrictScalars]; exact hΦp
    rw [hwr_g, hext] at h1; exact h1
  have hΦ_wr : DifferentiableAt ℂ (writtenInExtChartAt I_T I_MP p Φ) (extChartAt I_T p p) :=
    hΦ_C.differentiableWithinAt_writtenInExtChartAt.differentiableAt
      (by simp [ModelWithCorners.range_eq_univ])
  have hcast (v : TangentSpace I_T p) :
      (mfderiv (I_T.restrictScalars ℝ) (I_MP.restrictScalars ℝ) Φ p
        ((tangentSpaceCastModel (I_T.restrictScalars ℝ) p).symm
          (tangentSpaceCastModel I_T p v)) : E × E) = (mfderiv I_T I_MP Φ p v : E × E) := by
    have h1 := DFunLike.congr_fun hΦ_R.mfderiv
      ((tangentSpaceCastModel (I_T.restrictScalars ℝ) p).symm (tangentSpaceCastModel I_T p v))
    have h2 := DFunLike.congr_fun hΦ_C.mfderiv v
    simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h1 h2
    have hwr : writtenInExtChartAt (I_T.restrictScalars ℝ) (I_MP.restrictScalars ℝ) p Φ =
        writtenInExtChartAt I_T I_MP p Φ := by funext q; simp [writtenInExtChartAt, I_MP]
    rw [hwr, ModelWithCorners.extChartAt_restrictScalars, hΦ_wr.fderiv_restrictScalars ℝ] at h1
    exact (show _ = _ from h1).trans (show _ = _ from h2).symm
  have ⟨h1, h2⟩ := mfderiv_symm_comp_chart Φ (contMDiffOn_of_mem_maximalAtlas hmem)
    (contMDiffOn_symm_of_mem_maximalAtlas hmem) (z := q₀) ⟨hz, Set.mem_univ _⟩
  let v : E × E := (VectorField.mpullback I_MP I_T Φ.symm U q₀ : E × E)
  have hmp : (mfderiv I_T I_MP Φ p (U p) : E × E) = v := by
    dsimp only [v]; rw [VectorField.mpullback_apply]
    exact (DFunLike.congr_fun (ContinuousLinearMap.inverse_eq h2 h1) (U p)).symm
  have hmpI : (mfderiv I_T I_MP Φ p (Complex.I • U p) : E × E) = Complex.I • v := by
    rw [map_smul, hmp]; rfl
  change _ = TauCeti.wirtingerDeriv (fun q : E × E ↦ f (Φ.symm q)) (z, w) v
  rw [holoDirDeriv_apply, TauCeti.wirtingerDeriv_apply, hmv, hmv]; simp only [smul_eq_mul]
  rw [show (mfderiv (I_T.restrictScalars ℝ) (I_MP.restrictScalars ℝ) Φ p
      ((tangentSpaceCastModel (I_T.restrictScalars ℝ) p).symm
        (tangentSpaceCastModel I_T p (U p))) : E × E) = v from (hcast (U p)).trans hmp,
    show (mfderiv (I_T.restrictScalars ℝ) (I_MP.restrictScalars ℝ) Φ p
      ((tangentSpaceCastModel (I_T.restrictScalars ℝ) p).symm
        (tangentSpaceCastModel I_T p (Complex.I • U p))) : E × E) = Complex.I • v from
      (hcast (Complex.I • U p)).trans hmpI]

private lemma wirtingerDeriv_prod_inr (g : E × E → ℂ) (z w v : E)
    (hg : DifferentiableAt ℝ g (z, w)) :
    TauCeti.wirtingerDeriv g (z, w) ((0 : E), v) =
      TauCeti.wirtingerDeriv (fun w' ↦ g (z, w')) w v := by
  have hφ : HasFDerivAt (fun w' : E ↦ (z, w'))
      ((0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E)) w :=
    (hasFDerivAt_const z w).prodMk (hasFDerivAt_id w)
  have hc := ComplexFinsler.wirtingerDeriv_comp_holomorphic (φ := Prod.mk z) hg
    hφ.differentiableAt v
  rw [hφ.fderiv] at hc; simpa [ContinuousLinearMap.prod_apply, Function.comp_def] using hc.symm

private lemma wirtingerDeriv_prod_inl (g : E × E → ℂ) (z w v : E)
    (hg : DifferentiableAt ℝ g (z, w)) :
    TauCeti.wirtingerDeriv g (z, w) (v, (0 : E)) =
      TauCeti.wirtingerDeriv (fun z' ↦ g (z', w)) z v := by
  have hψ : HasFDerivAt (fun z' : E ↦ (z', w))
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] E)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const w z)
  have hc := ComplexFinsler.wirtingerDeriv_comp_holomorphic (φ := fun z' : E ↦ (z', w)) hg
    hψ.differentiableAt v
  rw [hψ.fderiv] at hc; simpa [ContinuousLinearMap.prod_apply, Function.comp_def] using hc.symm

omit [Group G] in
private lemma differentiableAt_comp_tangentChart_symm [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) {z : E} (hz : z ∈ e.target) (w : E)
    {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    DifferentiableAt ℝ
      (fun q : E × E ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm q)) (z, w) := by
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let q₀ : ModelProd E E := (z, w)
  have hmem := ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas e he
  have h := (hf.comp q₀ ((((contMDiffOn_symm_of_mem_maximalAtlas hmem).contMDiffAt
    (Φ.open_target.mem_nhds ⟨hz, Set.mem_univ _⟩)).restrictScalars ℝ).mdifferentiableAt
    (by simp))).differentiableWithinAt_writtenInExtChartAt.differentiableAt (by simp)
  have hwr : writtenInExtChartAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) q₀
      (f ∘ Φ.symm) = fun q : E × E ↦ f (Φ.symm q) := by
    funext q; simp only [writtenInExtChartAt, ModelWithCorners.extChartAt_restrictScalars]; rfl
  have hext : (extChartAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) q₀ q₀ : E × E) = (z, w) := by
    rw [ModelWithCorners.extChartAt_restrictScalars]; rfl
  dsimp only [Φ] at hwr; rwa [hwr, hext] at h

omit [Group G] in
private lemma holoDirDeriv_verticalLift_eq_sum_partialW [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) (M : Fin n → ℂ) {z : E} (hz : z ∈ e.target)
    (hV : VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z = ∑ i : Fin n, M i • be i)
    (w : E) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    holoDirDeriv (Manifold.verticalLiftComplex V) f
        ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      ∑ i : Fin n, M i * ComplexFinsler.partialW be i
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w := by
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let gE : E × E → ℂ := fun q ↦ f (Φ.symm q)
  have hg := differentiableAt_comp_tangentChart_symm e he hz w hf
  rw [holoDirDeriv_tangentChart_eq e he (Manifold.verticalLiftComplex V) f hz w hf]
  change TauCeti.wirtingerDeriv gE (z, w) (VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E))
    𝓘(ℂ, E).tangent Φ.symm (Manifold.verticalLiftComplex V) (z, w)) = _
  rw [mpullback_tangentChart_verticalLift e he V hz w]
  change TauCeti.wirtingerDeriv gE (z, w)
      ((0 : E), (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z : E)) = _
  rw [hV, show ((0 : E), ∑ i : Fin n, M i • be i) = ∑ i : Fin n, M i • ((0 : E), be i) from
    Prod.ext (by rw [Prod.fst_sum]; simp) (by rw [Prod.snd_sum]; simp), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, wirtingerDeriv_prod_inr gE z w (be i) hg,
      ComplexFinsler.partialW_apply]

/-- Pullback of $\partial_{u^j} = U_j^{\mathrm{vert}}$ into $\Phi_e$:
$(\Phi_e)_* \partial_{u^j} = \sum_i A^i_j(z) \partial_{w^i}$. -/
theorem mpullback_leftFrameVert [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) :
    VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm (leftFrameVert b j) (z, w) =
      ((0 : E), ∑ i : Fin n, leftFrameMat b e be z i j • be i) := by
  rw [leftFrameVert_def, mpullback_tangentChart_verticalLift e he (leftFrameVec b j) hz w]
  exact Prod.ext rfl (mpullback_leftFrameVec b e be j z)

/-- Pullback of $\partial_{v^j} = V_j^{\mathrm{vert}}$ into $\Phi_e$:
$(\Phi_e)_* \partial_{v^j} = \sum_i C^i_j(z) \partial_{w^i}$. -/
theorem mpullback_rightFrameVert [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) :
    VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm (rightFrameVert b j) (z, w) =
      ((0 : E), ∑ i : Fin n, rightFrameMat b e be z i j • be i) := by
  rw [rightFrameVert_def, mpullback_tangentChart_verticalLift e he (rightFrameVec b j) hz w]
  exact Prod.ext rfl (mpullback_rightFrameVec b e be j z)

/-- $\partial_{u^j}(f) = \sum_i A^i_j(z) \partial_{w^i}(f \circ \Phi_e^{-1})$ on `e.target`. -/
theorem holoDirDeriv_leftFrameVert_eq_sum_partialW [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    holoDirDeriv (leftFrameVert b j) f
        ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      ∑ i : Fin n, leftFrameMat b e be z i j *
        ComplexFinsler.partialW be i
          (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w := by
  rw [leftFrameVert_def]
  exact holoDirDeriv_verticalLift_eq_sum_partialW e be he (leftFrameVec b j)
    (fun i ↦ leftFrameMat b e be z i j) hz (mpullback_leftFrameVec b e be j z) w hf

/-- $\partial_{v^j}(f) = \sum_i C^i_j(z) \partial_{w^i}(f \circ \Phi_e^{-1})$ on `e.target`. -/
theorem holoDirDeriv_rightFrameVert_eq_sum_partialW [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    holoDirDeriv (rightFrameVert b j) f
        ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) =
      ∑ i : Fin n, rightFrameMat b e be z i j *
        ComplexFinsler.partialW be i
          (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w := by
  rw [rightFrameVert_def]
  exact holoDirDeriv_verticalLift_eq_sum_partialW e be he (rightFrameVec b j)
    (fun i ↦ rightFrameMat b e be z i j) hz (mpullback_rightFrameVec b e be j z) w hf

omit [Group G] in
private lemma partialW_eq_sum_holoDirDeriv_vert [IsManifold 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G) (M B : Fin n → Fin n → ℂ)
    (V : Fin n → ∀ p : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent p)
    {z : E} (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hV : ∀ i, holoDirDeriv (V i) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) = ∑ k : Fin n, M k i *
        ComplexFinsler.partialW be k
          (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w)
    (hMB : ∀ k, ∑ i : Fin n, M k i * B i j = if k = j then 1 else 0) :
    ComplexFinsler.partialW be j
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      ∑ i : Fin n, B i j * holoDirDeriv (V i) f
        ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  simp_rw [hV, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (k : Fin n) : ∑ i : Fin n, B i j * (M k i * ComplexFinsler.partialW be k
      (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w) =
      (if k = j then 1 else 0) * ComplexFinsler.partialW be k
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w := by
    rw [← hMB k, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- $\partial_{w^j}(f \circ \Phi_e^{-1}) = \sum_i B^i_j(z) \partial_{u^i}(f)$ on `e.target`. -/
theorem partialW_eq_sum_holoDirDeriv_leftFrameVert [LieGroup 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    ComplexFinsler.partialW be j
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      ∑ i : Fin n, leftFrameInvMat b e be z i j *
        holoDirDeriv (leftFrameVert b i) f
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
  partialW_eq_sum_holoDirDeriv_vert e be he (leftFrameMat b e be z) (leftFrameInvMat b e be z)
    (leftFrameVert b) w j (fun i ↦ holoDirDeriv_leftFrameVert_eq_sum_partialW b e be he hz w i hf)
    (fun k ↦ leftFrameMat_mul_leftFrameInvMat b e be he hz k j)

/-- $\partial_{w^j}(f \circ \Phi_e^{-1}) = \sum_i D^i_j(z) \partial_{v^i}(f)$ on `e.target`. -/
theorem partialW_eq_sum_holoDirDeriv_rightFrameVert [LieGroup 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    ComplexFinsler.partialW be j
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      ∑ i : Fin n, rightFrameInvMat b e be z i j *
        holoDirDeriv (rightFrameVert b i) f
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
  partialW_eq_sum_holoDirDeriv_vert e be he (rightFrameMat b e be z) (rightFrameInvMat b e be z)
    (rightFrameVert b) w j
    (fun i ↦ holoDirDeriv_rightFrameVert_eq_sum_partialW b e be he hz w i hf)
    (fun k ↦ rightFrameMat_mul_rightFrameInvMat b e be he hz k j)

/-- Conjugation relation for $\partial_{\overline{w}^j}(f \circ \Phi_e^{-1})$ in terms of
$\partial_{u^i}(\overline{f})$. -/
theorem partialWBar_eq_conj_sum_holoDirDeriv_leftFrameVert [LieGroup 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    ComplexFinsler.partialWBar be j
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      conj (∑ i : Fin n, leftFrameInvMat b e be z i j *
        holoDirDeriv (leftFrameVert b i) (fun q ↦ conj (f q))
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) := by
  have hconj : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q ↦ conj (f q)) ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
    ((Complex.conjCLE.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _).comp _ hf
  have h := congrArg conj (partialW_eq_sum_holoDirDeriv_leftFrameVert b e be he hz w j hconj)
  rw [ComplexFinsler.conj_partialW] at h; simpa only [conj_conj] using h

/-- For real-valued $f : T^{1,0}G \to \mathbb{R}$,
$\partial_{\overline{w}^j}(f \circ \Phi_e^{-1}) =
\overline{\sum_i B^i_j(z) \partial_{u^i}(f)}$. -/
theorem partialWBar_ofReal_eq_conj_sum_holoDirDeriv_leftFrameVert [LieGroup 𝓘(ℂ, E) ∞ G]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℝ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    ComplexFinsler.partialWBar be j
        (fun z' w' ↦ (f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w')) : ℂ))
        z w =
      conj (∑ i : Fin n, leftFrameInvMat b e be z i j *
        holoDirDeriv (leftFrameVert b i) (fun q ↦ (f q : ℂ))
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) := by
  have hfC : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q ↦ (f q : ℂ)) ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
    ((Complex.ofRealCLM.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _).comp _ hf
  have h := partialW_eq_sum_holoDirDeriv_leftFrameVert b e be he hz w j hfC
  rw [← ComplexFinsler.conj_partialW_ofReal be j
    (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w]
  exact congrArg conj h

end ChartFrameVertical

section ChartFrameCompleteLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G]

private lemma mpullback_completeLift_frame [IsManifold 𝓘(ℂ, E) ∞ G] [T2Space G]
    {n : ℕ} (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞ (fun g ↦ (⟨g, V g⟩ : TangentBundle 𝓘(ℂ, E) G)))
    (M : E → Fin n → ℂ)
    (hM : ∀ z' i, M z' i = be.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z') i)
    {z : E} (hz : z ∈ e.target) (w : E) :
    VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm (Manifold.completeLift V) (z, w) =
      (∑ i : Fin n, M z i • be i,
       ∑ k : Fin n, (∑ i : Fin n, be.repr w i *
         TauCeti.wirtingerDeriv (fun z' ↦ M z' k) z (be i)) • be k) := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  have hΦp : Φ (Φ.symm (z, w)) = (z, w) := Φ.right_inv ⟨hz, Set.mem_univ _⟩
  have hp_src : (Φ.symm (z, w)).1 ∈ e.source := by
    simpa [Φ, ComplexFinsler.tangentHolomorphicChart_symm_apply] using e.map_target hz
  have hl2 := lemma2_completeLift_inChart be e he hV hp_src
  dsimp only at hl2; rw [congrArg Prod.fst hΦp, congrArg Prod.snd hΦp] at hl2
  dsimp only at hl2; simp_rw [← hM] at hl2; exact hl2

/-- **Lemma 3.5**: pullback of $\widetilde{U}_j$ into $\Phi_e$:
$(\Phi_e)_* \widetilde{U}_j = \sum_i A^i_j \partial_{z^i} +
\sum_k (\sum_i w^i \partial_{z^i} A^k_j) \partial_{w^k}$. -/
theorem mpullback_completeLift_leftFrameVec [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) :
    VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm
        (Manifold.completeLift (leftFrameVec b j)) (z, w) =
      (∑ i : Fin n, leftFrameMat b e be z i j • be i,
       ∑ k : Fin n, (∑ i : Fin n, be.repr w i *
         TauCeti.wirtingerDeriv (fun z' ↦ leftFrameMat b e be z' k j) z (be i)) • be k) := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  exact mpullback_completeLift_frame e be he (leftFrameVec_contMDiff b j)
    (fun z' i ↦ leftFrameMat b e be z' i j) (fun z' i ↦ leftFrameMat_apply b e be z' i j) hz w

/-- **Lemma 3.5**: pullback of $\widetilde{V}_j$ into $\Phi_e$:
$(\Phi_e)_* \widetilde{V}_j = \sum_i C^i_j \partial_{z^i} +
\sum_k (\sum_i w^i \partial_{z^i} C^k_j) \partial_{w^k}$. -/
theorem mpullback_completeLift_rightFrameVec [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) :
    VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm
        (Manifold.completeLift (rightFrameVec b j)) (z, w) =
      (∑ i : Fin n, rightFrameMat b e be z i j • be i,
       ∑ k : Fin n, (∑ i : Fin n, be.repr w i *
         TauCeti.wirtingerDeriv (fun z' ↦ rightFrameMat b e be z' k j) z (be i)) • be k) := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  exact mpullback_completeLift_frame e be he (rightFrameVec_contMDiff b j)
    (fun z' i ↦ rightFrameMat b e be z' i j) (fun z' i ↦ rightFrameMat_apply b e be z' i j) hz w

private lemma chartBasisVec_eq_completeLift_frame [IsManifold 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (V : Fin n → ∀ g : G, TangentSpace 𝓘(ℂ, E) g)
    (Vvert : Fin n → ∀ p : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent p)
    (coord : Fin n → TangentBundle 𝓘(ℂ, E) G → ℂ) (A B : E → Fin n → Fin n → ℂ)
    (hA_cd : ∀ z' ∈ e.target, ∀ i j, ContDiffAt ℂ ∞ (fun x ↦ A x i j) z')
    (hB_cd : ∀ z' ∈ e.target, ∀ i j, ContDiffAt ℂ ∞ (fun x ↦ B x i j) z')
    (hV_mp : ∀ j w' {z'}, z' ∈ e.target →
      VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
          (ComplexFinsler.tangentHolomorphicChart e he).symm (Manifold.completeLift (V j))
          (z', w') = (∑ i : Fin n, A z' i j • be i,
         ∑ k : Fin n, (∑ r : Fin n, be.repr w' r *
           TauCeti.wirtingerDeriv (fun x ↦ A x k j) z' (be r)) • be k))
    (hVv_mp : ∀ k w' {z'}, z' ∈ e.target →
      VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
          (ComplexFinsler.tangentHolomorphicChart e he).symm (Vvert k) (z', w') =
        ((0 : E), ∑ m : Fin n, A z' m k • be m))
    (hVc : ∀ i {z'}, z' ∈ e.target →
      VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (V i) z' = ∑ r : Fin n, A z' r i • be r)
    (hAB : ∀ z' ∈ e.target, ∀ m j, ∑ k : Fin n, A z' m k * B z' k j = if m = j then 1 else 0)
    (hw : ∀ {z'}, z' ∈ e.target → ∀ w' r, be.repr w' r =
      ∑ i : Fin n, A z' r i * coord i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w')))
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) :
    mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)
        ((be j, (0 : E)) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (z, w)) =
      ∑ i : Fin n, B z i j •
        Manifold.completeLift (V i) ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) +
      ∑ k : Fin n, (∑ i : Fin n,
        coord i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
          holoDirDeriv (V i) (fun g ↦ B (e g) k j) (e.symm z)) •
        Vvert k ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let q₀ : ModelProd E E := (z, w); let p := Φ.symm q₀
  have hmem := ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas e he
  have ⟨h1, h2⟩ := mfderiv_symm_comp_chart Φ (contMDiffOn_of_mem_maximalAtlas hmem)
    (contMDiffOn_symm_of_mem_maximalAtlas hmem) (z := q₀) ⟨hz, Set.mem_univ _⟩
  let P : TangentSpace 𝓘(ℂ, E).tangent p →L[ℂ] TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀ :=
    (tangentSpaceCast (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (Φ p) q₀).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) Φ p)
  have hP_mp (U : ∀ q, TangentSpace 𝓘(ℂ, E).tangent q) :
      P (U p) = VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm U q₀ := by
    rw [VectorField.mpullback_apply]
    exact (DFunLike.congr_fun (ContinuousLinearMap.inverse_eq h2 h1) (U p)).symm
  have hdir (i k : Fin n) : holoDirDeriv (V i) (fun g ↦ B (e g) k j) (e.symm z) =
      ∑ r : Fin n, A z r i * TauCeti.wirtingerDeriv (fun x ↦ B x k j) z (be r) := by
    rw [holoDirDeriv_inChart be e he (V i) (fun g ↦ B (e g) k j) (e.map_target hz), e.right_inv hz]
    have hev : ((fun g ↦ B (e g) k j) ∘ e.symm) =ᶠ[𝓝 z] fun x ↦ B x k j :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun x hx ↦ by simp [e.right_inv hx]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hVc i hz, repr_sum]
    simp [map_smul, be.repr_self, Finsupp.single_apply, hev.wirtingerDeriv_eq]
  have hcoeff (k : Fin n) : (∑ i : Fin n, coord i p *
      holoDirDeriv (V i) (fun g ↦ B (e g) k j) (e.symm z)) =
      ∑ r : Fin n, be.repr w r * TauCeti.wirtingerDeriv (fun x ↦ B x k j) z (be r) := by
    simp_rw [hdir, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hw hz w r, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hprod_zero (m r : Fin n) :
      ∑ k : Fin n, (B z k j * TauCeti.wirtingerDeriv (fun x ↦ A x m k) z (be r) +
        A z m k * TauCeti.wirtingerDeriv (fun x ↦ B x k j) z (be r)) = 0 := by
    have hA_d (k : Fin n) := (hA_cd z hz m k).differentiableAt (by simp)
    have hB_d (k : Fin n) := (hB_cd z hz k j).differentiableAt (by simp)
    have hsum_d : HasFDerivAt (fun x ↦ ∑ k : Fin n, A x m k * B x k j)
        (∑ k : Fin n, (A z m k • fderiv ℂ (fun x ↦ B x k j) z +
          B z k j • fderiv ℂ (fun x ↦ A x m k) z)) z := by
      rw [show (fun x ↦ ∑ k : Fin n, A x m k * B x k j) =
          ∑ k : Fin n, (fun x ↦ A x m k) * (fun x ↦ B x k j) from funext fun x ↦ by simp]
      exact HasFDerivAt.sum fun k _ ↦ (hA_d k).hasFDerivAt.mul (hB_d k).hasFDerivAt
    have happ := DFunLike.congr_fun (((hasFDerivAt_const (if m = j then (1 : ℂ) else 0) z
      ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz)
        fun x hx ↦ hAB x hx m j)).unique hsum_d) (be r)
    simp only [zero_apply, sum_apply, add_apply, smul_apply, smul_eq_mul,
      ← (hA_d _).wirtingerDeriv_eq_fderiv, ← (hB_d _).wirtingerDeriv_eq_fderiv] at happ
    rw [show (∑ k : Fin n, (B z k j * TauCeti.wirtingerDeriv (fun x ↦ A x m k) z (be r) +
        A z m k * TauCeti.wirtingerDeriv (fun x ↦ B x k j) z (be r))) =
        ∑ k : Fin n, (A z m k * TauCeti.wirtingerDeriv (fun x ↦ B x k j) z (be r) +
          B z k j * TauCeti.wirtingerDeriv (fun x ↦ A x m k) z (be r)) from
      Finset.sum_congr rfl fun k _ ↦ add_comm _ _, ← happ]
  have hP_inj : Injective P := fun x y hxy ↦ by
    have h := congrArg (mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀) hxy
    have h2' : (mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀).comp P =
        ContinuousLinearMap.id ℂ _ := h2
    change ((mfderiv _ _ Φ.symm q₀).comp P) x = ((mfderiv _ _ Φ.symm q₀).comp P) y at h
    simpa only [h2', ContinuousLinearMap.id_apply] using h
  apply hP_inj
  let cast := tangentSpaceCastModel (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀
  have hLHS : cast (P (mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀
      (be j, (0 : E)))) = (be j, (0 : E)) := DFunLike.congr_fun h1 (be j, (0 : E))
  have hP_V (i : Fin n) : cast (P (Manifold.completeLift (V i) p)) =
      (∑ m : Fin n, A z m i • be m, ∑ m : Fin n, (∑ r : Fin n, be.repr w r *
        TauCeti.wirtingerDeriv (fun x ↦ A x m i) z (be r)) • be m) := by
    rw [hP_mp (Manifold.completeLift (V i)), hV_mp i w hz]; rfl
  have hP_Vv (k : Fin n) : cast (P (Vvert k p)) = ((0 : E), ∑ m : Fin n, A z m k • be m) := by
    rw [hP_mp (Vvert k), hVv_mp k w hz]; rfl
  dsimp only [p, Φ, q₀] at hP_V hP_Vv hcoeff
  apply cast.injective; rw [hLHS]; simp only [map_add, map_sum, map_smul]; simp_rw [hP_V, hP_Vv,
    hcoeff]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    simp only [Prod.smul_mk, smul_zero, Finset.sum_const_zero, add_zero, Finset.smul_sum,
      smul_smul]; rw [Finset.sum_comm]
    have hfst (r : Fin n) : (∑ i : Fin n, (B z i j * A z r i) • be r) =
        (if r = j then (1 : ℂ) else 0) • be r := by
      rw [← Finset.sum_smul, ← hAB z hz r j]
      exact congrArg (· • be r) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    simp only [hfst, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
    simp only [Prod.smul_mk, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]; convert zero_smul ℂ (be m)
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib, show (∑ x, (B z x j * (be.repr w r *
        TauCeti.wirtingerDeriv (fun x_1 ↦ A x_1 m x) z (be r)) + be.repr w r *
        TauCeti.wirtingerDeriv (fun x_1 ↦ B x_1 x j) z (be r) * A z m x)) =
      be.repr w r * ∑ x, (B z x j * TauCeti.wirtingerDeriv (fun x_1 ↦ A x_1 m x) z (be r) +
        A z m x * TauCeti.wirtingerDeriv (fun x_1 ↦ B x_1 x j) z (be r)) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring, hprod_zero m r, mul_zero]

/-- **Lemma 3.5**: $\partial_{z^j} = \sum_i B^i_j \widetilde{U}_i +
\sum_k (\sum_i u^i U_i(B^k_j \circ e)) \partial_{u^k}$ on `e.target`. -/
theorem chartBasisVec_eq_completeLift_leftFrame [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) :
    mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)
        ((be j, (0 : E)) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (z, w)) =
      ∑ i : Fin n, leftFrameInvMat b e be z i j •
        Manifold.completeLift (leftFrameVec b i)
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) +
        ∑ k : Fin n, (∑ i : Fin n,
          leftFrameCoord b i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
            holoDirDeriv (leftFrameVec b i)
              (fun g ↦ leftFrameInvMat b e be (e g) k j) (e.symm z)) •
          leftFrameVert b k ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
  chartBasisVec_eq_completeLift_frame e be he (leftFrameVec b) (leftFrameVert b)
    (leftFrameCoord b) (leftFrameMat b e be) (leftFrameInvMat b e be)
    (fun _ hz' _ _ ↦ contDiffAt_leftFrameMat b e be he hz' _ _)
    (fun _ hz' _ _ ↦ contDiffAt_leftFrameInvMat b e be he hz' _ _)
    (fun j w' _ hz' ↦ mpullback_completeLift_leftFrameVec b e be he hz' w' j)
    (fun k w' _ hz' ↦ mpullback_leftFrameVert b e be he hz' w' k)
    (fun i _ _ ↦ mpullback_leftFrameVec b e be i _)
    (fun _ hz' m j ↦ leftFrameMat_mul_leftFrameInvMat b e be he hz' m j)
    (fun hz' w' r ↦ chartCoord_eq_sum_leftFrameMat b e be he hz' w' r) hz w j

/-- **Lemma 3.5**: $\partial_{z^j} = \sum_i D^i_j \widetilde{V}_i +
\sum_k (\sum_i v^i V_i(D^k_j \circ e)) \partial_{v^k}$ on `e.target`. -/
theorem chartBasisVec_eq_completeLift_rightFrame [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) :
    mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
        (ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)
        ((be j, (0 : E)) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (z, w)) =
      ∑ i : Fin n, rightFrameInvMat b e be z i j •
        Manifold.completeLift (rightFrameVec b i)
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) +
        ∑ k : Fin n, (∑ i : Fin n,
          rightFrameCoord b i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
            holoDirDeriv (rightFrameVec b i)
              (fun g ↦ rightFrameInvMat b e be (e g) k j) (e.symm z)) •
          rightFrameVert b k ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) :=
  chartBasisVec_eq_completeLift_frame e be he (rightFrameVec b) (rightFrameVert b)
    (rightFrameCoord b) (rightFrameMat b e be) (rightFrameInvMat b e be)
    (fun _ hz' _ _ ↦ contDiffAt_rightFrameMat b e be he hz' _ _)
    (fun _ hz' _ _ ↦ contDiffAt_rightFrameInvMat b e be he hz' _ _)
    (fun j w' _ hz' ↦ mpullback_completeLift_rightFrameVec b e be he hz' w' j)
    (fun k w' _ hz' ↦ mpullback_rightFrameVert b e be he hz' w' k)
    (fun i _ _ ↦ mpullback_rightFrameVec b e be i _)
    (fun _ hz' m j ↦ rightFrameMat_mul_rightFrameInvMat b e be he hz' m j)
    (fun hz' w' r ↦ chartCoord_eq_sum_rightFrameMat b e be he hz' w' r) hz w j

private lemma partialZ_eq_holoDirDeriv_chartBasisVec [IsManifold 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    ComplexFinsler.partialZ be j
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      holoDirDeriv (I := 𝓘(ℂ, E).tangent) (fun q : TangentBundle 𝓘(ℂ, E) G ↦
        ((mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent
          (ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)
          ((be j, (0 : E)) : TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) (z, w)) : E × E) :
          TangentSpace 𝓘(ℂ, E).tangent q)) f
        ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let q₀ : ModelProd E E := (z, w)
  let V : ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q := fun _ ↦
    (mfderiv (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm q₀ ((be j, (0 : E)) :
      TangentSpace (𝓘(ℂ, E).prod 𝓘(ℂ, E)) q₀) : E × E)
  have hmem := ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas e he
  have ⟨h1, h2⟩ := mfderiv_symm_comp_chart Φ (contMDiffOn_of_mem_maximalAtlas hmem)
    (contMDiffOn_symm_of_mem_maximalAtlas hmem) (z := q₀) ⟨hz, Set.mem_univ _⟩
  have hmp : VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm V q₀ =
      (be j, (0 : E)) := by
    rw [VectorField.mpullback_apply, ContinuousLinearMap.inverse_eq h2 h1]
    exact DFunLike.congr_fun h1 (be j, (0 : E))
  rw [holoDirDeriv_tangentChart_eq e he V f hz w hf, hmp,
    wirtingerDeriv_prod_inl _ z w (be j) (differentiableAt_comp_tangentChart_symm e he hz w hf),
    ComplexFinsler.partialZ_apply]

private lemma holoDirDeriv_frame_linear [IsManifold 𝓘(ℂ, E) ∞ G] {n : ℕ}
    {X : ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q}
    {U V : Fin n → ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q}
    (c d : Fin n → ℂ) (f : TangentBundle 𝓘(ℂ, E) G → ℂ) (p : TangentBundle 𝓘(ℂ, E) G)
    (hX : X p = ∑ i : Fin n, c i • U i p + ∑ k : Fin n, d k • V k p) :
    holoDirDeriv X f p = ∑ i : Fin n, c i * holoDirDeriv (U i) f p +
      ∑ k : Fin n, d k * holoDirDeriv (V k) f p := by
  have hadd (A B : ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q) :
      holoDirDeriv (fun q ↦ A q + B q) f p = holoDirDeriv A f p + holoDirDeriv B f p := by
    simp only [holoDirDeriv_apply, smul_add, map_add]; ring
  have hsum (W : Fin n → ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q)
      (a : Fin n → ℂ) :
      holoDirDeriv (fun q ↦ ∑ i : Fin n, a i • W i q) f p =
        ∑ i : Fin n, a i * holoDirDeriv (W i) f p := by
    suffices ∀ s : Finset (Fin n), holoDirDeriv (fun q ↦ ∑ i ∈ s, a i • W i q) f p =
        ∑ i ∈ s, a i * holoDirDeriv (W i) f p from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, holoDirDeriv_apply, smul_zero, map_zero, mul_zero, sub_zero]
    | insert m s hm ih =>
      simp_rw [Finset.sum_insert hm]
      rw [hadd (fun q ↦ a m • W m q) (fun q ↦ ∑ i ∈ s, a i • W i q), ih, holoDirDeriv_smul_vec]
  rw [show holoDirDeriv X f p = holoDirDeriv (fun q ↦ ∑ i, c i • U i q + ∑ k, d k • V k q) f p
      from by simp only [holoDirDeriv_apply, hX], hadd, hsum, hsum]

/-- **Lemma 3.5** (differential operator form, left frame):
$\partial_{z^j}(f \circ \Phi_e^{-1}) = \sum_i B^i_j \widetilde{U}_i(f) +
\sum_k (\sum_i u^i U_i(B^k_j \circ e)) \partial_{u^k}(f)$. -/
theorem partialZ_eq_completeLift_leftFrame [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    ComplexFinsler.partialZ be j
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      ∑ i : Fin n, leftFrameInvMat b e be z i j *
        holoDirDeriv (Manifold.completeLift (leftFrameVec b i)) f
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) +
        ∑ k : Fin n, (∑ i : Fin n,
          leftFrameCoord b i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
            holoDirDeriv (leftFrameVec b i)
              (fun g ↦ leftFrameInvMat b e be (e g) k j) (e.symm z)) *
          holoDirDeriv (leftFrameVert b k) f
            ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  rw [partialZ_eq_holoDirDeriv_chartBasisVec e be he hz w j hf]
  exact holoDirDeriv_frame_linear _ _ f _ (chartBasisVec_eq_completeLift_leftFrame b e be he hz w j)

/-- **Lemma 3.5** (differential operator form, right frame):
$\partial_{z^j}(f \circ \Phi_e^{-1}) = \sum_i D^i_j \widetilde{V}_i(f) +
\sum_k (\sum_i v^i V_i(D^k_j \circ e)) \partial_{v^k}(f)$. -/
theorem partialZ_eq_completeLift_rightFrame [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (w : E) (j : Fin n) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f
      ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w))) :
    ComplexFinsler.partialZ be j
        (fun z' w' ↦ f ((ComplexFinsler.tangentHolomorphicChart e he).symm (z', w'))) z w =
      ∑ i : Fin n, rightFrameInvMat b e be z i j *
        holoDirDeriv (Manifold.completeLift (rightFrameVec b i)) f
          ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) +
        ∑ k : Fin n, (∑ i : Fin n,
          rightFrameCoord b i ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
            holoDirDeriv (rightFrameVec b i)
              (fun g ↦ rightFrameInvMat b e be (e g) k j) (e.symm z)) *
          holoDirDeriv (rightFrameVert b k) f
            ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  rw [partialZ_eq_holoDirDeriv_chartBasisVec e be he hz w j hf]
  exact holoDirDeriv_frame_linear _ _ f _
    (chartBasisVec_eq_completeLift_rightFrame b e be he hz w j)

end ChartFrameCompleteLift

end Papers.arxiv_2512_19353

end
