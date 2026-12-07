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
public import PaperLib.Geometry.Manifold.HolomorphicCompleteLift
public import PaperLib.Geometry.Manifold.HolomorphicVectorField
public import PaperLib.Geometry.Manifold.RealCompleteLift
public import PaperLib.Geometry.Manifold.TangentAlmostComplex

import PaperLib.Geometry.Manifold.TangentJet
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Holomorphic Frames and Complete Lifts for `arXiv:2512.19353`

Formalization of Sections 2.1, 2.2, and 5 (Appendix) of `arXiv:2512.19353` inside
`namespace Papers.arxiv_2512_19353`:
- Complexification of real tangent spaces, the `+i`-eigenspace identification
  $V = \frac{1}{2}(V^\circ - i J(V^\circ))$, coordinate expansion of `holoDirDeriv`, and
  Lemma 2.1 on realified holomorphic Lie brackets.
- Holomorphicity and chart expression of complete lifts `Manifold.completeLift` (Lemma 2.2),
  $J$-commutation $\widetilde{J_M(V^\circ)} = J_{TM}(\widetilde{V^\circ}) =
  (\widetilde{i V})^\circ$ (Lemma 2.3), frame expansion of $\widetilde{U}$ for $U = f^i V_i$
  (Lemma 2.4), and Lie bracket preservation $[\widetilde{U}, \widetilde{V}] = \widetilde{[U, V]}$
  (Lemma 2.5).
- Appendix (Section 5) coordinate formula (Lemma 5.1) and Lie bracket preservation (Lemma 5.2) for
  real complete lifts `Manifold.completeLiftReal`.

All declarations in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Bundle Complex Filter Function Manifold Module Set TauCeti Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold TensorProduct

noncomputable section

namespace Papers.arxiv_2512_19353

section ChartHelpers

private lemma mfderiv_symm_inverse_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (e : OpenPartialHomeomorph M N)
    (he_to : ContMDiffOn I I' ∞ e e.source) (he_inv : ContMDiffOn I' I ∞ e.symm e.target)
    {z : N} (hz : z ∈ e.target) (w : TangentSpace I (e.symm z)) :
    ((mfderiv I' I e.symm z).inverse w : E') = (mfderiv I I' e (e.symm z) w : E') := by
  have hx : e.symm z ∈ e.source := e.map_target hz
  have hd_to := (he_to.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd_inv := (he_inv.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  let L₁ : TangentSpace I (e.symm z) →L[𝕜] TangentSpace I' z :=
    (tangentSpaceCast I' (e (e.symm z)) z).toContinuousLinearMap.comp (mfderiv I I' e (e.symm z))
  let L₂ : TangentSpace I' z →L[𝕜] TangentSpace I (e.symm z) := mfderiv I' I e.symm z
  have h1 : L₁.comp L₂ = ContinuousLinearMap.id 𝕜 (TangentSpace I' z) := by
    have hL : (e ∘ e.symm) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun _ hw ↦ e.right_inv hw
    have hcomp := (hd_to.hasMFDerivAt.comp z hd_inv.hasMFDerivAt).mfderiv
    have hid : HasMFDerivAt I' I' (e ∘ e.symm) z
        (ContinuousLinearMap.id 𝕜 (TangentSpace I' z)) :=
      (hasMFDerivAt_id z).congr_of_eventuallyEq_abuse hL
    ext v; exact DFunLike.congr_fun (hcomp.symm.trans hid.mfderiv : (_ : E' →L[𝕜] E') = _) v
  have h2 : L₂.comp L₁ = ContinuousLinearMap.id 𝕜 (TangentSpace I (e.symm z)) := by
    have hR : (e.symm ∘ e) =ᶠ[𝓝 (e.symm z)] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun _ hw ↦ e.left_inv hw
    have hd_inv' : MDifferentiableAt I' I e.symm (e (e.symm z)) := by rwa [e.right_inv hz]
    have hcomp := (hd_inv'.hasMFDerivAt.comp (e.symm z) hd_to.hasMFDerivAt).mfderiv
    have hid : HasMFDerivAt I I (e.symm ∘ e) (e.symm z)
        (ContinuousLinearMap.id 𝕜 (TangentSpace I (e.symm z))) :=
      (hasMFDerivAt_id (e.symm z)).congr_of_eventuallyEq_abuse hR
    have hstep : ∀ y, y = e (e.symm z) →
        ((mfderiv I' I e.symm y).comp ((tangentSpaceCast I' (e (e.symm z))
          y).toContinuousLinearMap.comp (mfderiv I I' e (e.symm z))) : E →L[𝕜] E) =
          (ContinuousLinearMap.id 𝕜 (TangentSpace I (e.symm z)) : E →L[𝕜] E) := by
      rintro y rfl; exact hcomp.symm.trans hid.mfderiv
    ext u; exact DFunLike.congr_fun (hstep z (e.right_inv hz).symm) u
  exact DFunLike.congr_fun (ContinuousLinearMap.inverse_eq h2 h1) w

private lemma mpullback_chart_symm_eq
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) ∞ M)
    (V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x) {z : E} (hz : z ∈ e.target) :
    (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z : E) =
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e (e.symm z) (V (e.symm z)) : E) := by
  rw [VectorField.mpullback_apply]
  exact mfderiv_symm_inverse_apply e (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) hz (V (e.symm z))

private lemma mpullback_chart_symm_diff
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ∞ M]
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) ∞ M)
    {V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x}
    (hV : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)))
    {z : E} (hz : z ∈ e.target) :
    DifferentiableAt 𝕜 (fun z' : E ↦
      (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z' : E)) z := by
  have he_tm : ContMDiffOn 𝓘(𝕜, E).tangent 𝓘(𝕜, E).tangent ∞
      (tangentMap 𝓘(𝕜, E) 𝓘(𝕜, E) e) (TotalSpace.proj ⁻¹' e.source) := fun q hq ↦
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hq)).contMDiffAt_tangentMap (m := ∞) le_rfl).contMDiffWithinAt
  have hes : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ e.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hz)
  have hcomp : ContMDiffAt 𝓘(𝕜, E) (𝓘(𝕜, E).prod 𝓘(𝕜, E)) ∞
      (fun z' : E ↦ tangentBundleModelSpaceHomeomorph 𝓘(𝕜, E)
        (tangentMap 𝓘(𝕜, E) 𝓘(𝕜, E) e ⟨e.symm z', V (e.symm z')⟩)) z :=
    (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(𝕜, E))).contMDiffAt.comp z
      ((he_tm.contMDiffAt ((e.open_source.preimage (FiberBundle.continuous_proj E
        (TangentSpace 𝓘(𝕜, E)))).mem_nhds (e.map_target hz))).comp z ((hV (e.symm z)).comp z hes))
  have hsnd : ContDiffAt 𝕜 ∞ (fun z' : E ↦
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e (e.symm z') (V (e.symm z')) : E)) z := by
    have hcd := (contMDiffAt_iff.mp hcomp).2
    simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at hcd
    exact contDiff_snd.contDiffAt.comp z hcd
  have hev : (fun z' : E ↦ (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z' : E)) =ᶠ[𝓝 z]
      fun z' : E ↦ (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e (e.symm z') (V (e.symm z')) : E) :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun z' hz' ↦
      mpullback_chart_symm_eq e he V hz'
  exact (hsnd.differentiableAt (by simp)).congr_of_eventuallyEq hev

private lemma tangentMap_chart_mfderiv_lift
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ∞ M]
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) ∞ M)
    {V : ∀ x : M, TangentSpace 𝓘(𝕜, E) x}
    (hV : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(𝕜, E) M)))
    {p : TangentBundle 𝓘(𝕜, E) M} (hp : p.1 ∈ e.source) :
    let e₀ := extChartAt 𝓘(𝕜, E) p.1
    let V₀ : E → E := fun z' ↦ (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e₀.symm V z' : E)
    let Ve : E → E := fun z' ↦ (VectorField.mpullback 𝓘(𝕜, E) 𝓘(𝕜, E) e.symm V z' : E)
    let u : TangentSpace 𝓘(𝕜, E).tangent p := (V p.1, fderiv 𝕜 V₀ (e₀ p.1) p.2)
    (mfderiv 𝓘(𝕜, E).tangent (𝓘(𝕜, E).prod 𝓘(𝕜, E))
      (fun q : TangentBundle 𝓘(𝕜, E) M ↦
        tangentBundleModelSpaceHomeomorph 𝓘(𝕜, E) (tangentMap 𝓘(𝕜, E) 𝓘(𝕜, E) e q)) p u :
      E × E) =
      (Ve (e p.1), fderiv 𝕜 Ve (e p.1) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e p.1 p.2)) := by
  intro e₀ V₀ Ve u
  set v₀ : E := p.2
  set eT₀ := extChartAt 𝓘(𝕜, E).tangent p
  let Φto : TangentBundle 𝓘(𝕜, E) M → ModelProd E E :=
    fun q ↦ tangentBundleModelSpaceHomeomorph 𝓘(𝕜, E) (tangentMap 𝓘(𝕜, E) 𝓘(𝕜, E) e q)
  let φ : E → E := e ∘ e₀.symm
  have hΦ_md : MDifferentiableAt 𝓘(𝕜, E).tangent (𝓘(𝕜, E).prod 𝓘(𝕜, E)) Φto p := by
    have he_tm : ContMDiffOn 𝓘(𝕜, E).tangent 𝓘(𝕜, E).tangent ∞
        (tangentMap 𝓘(𝕜, E) 𝓘(𝕜, E) e) (TotalSpace.proj ⁻¹' e.source) := fun q hq ↦
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
        (e.open_source.mem_nhds hq)).contMDiffAt_tangentMap (m := ∞) le_rfl).contMDiffWithinAt
    exact ((contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(𝕜, E))).contMDiffAt.comp p
      (he_tm.contMDiffAt ((e.open_source.preimage (FiberBundle.continuous_proj E
        (TangentSpace 𝓘(𝕜, E)))).mem_nhds hp))).mdifferentiableAt (by simp)
  have heT₀_p : eT₀ p = (e₀ p.1, v₀) :=
    Prod.ext rfl (tangentCoordChange_self (mem_extChartAt_source p.1))
  have hφ_cd : ContDiffAt 𝕜 ∞ φ (e₀ p.1) := by
    have hes : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ e₀.symm (e₀ p.1) :=
      (contMDiffOn_extChartAt_symm (n := ∞) p.1).contMDiffAt (extChartAt_target_mem_nhds p.1)
    have he_at : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ e (e₀.symm (e₀ p.1)) := by
      rw [extChartAt_to_inv]
      exact (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hp)
    exact contMDiffAt_iff_contDiffAt.mp (he_at.comp (e₀ p.1) hes)
  have hφ_diff : ∀ᶠ z' : E in 𝓝 (e₀ p.1), DifferentiableAt 𝕜 φ z' :=
    ((hφ_cd.of_le (m := 1) (by simp)).eventually (by norm_num)).mono
      fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hev_Φ : (Φto ∘ eT₀.symm : E × E → E × E) =ᶠ[𝓝 (eT₀ p)]
      fun a : E × E ↦ (φ a.1, fderiv 𝕜 φ a.1 a.2) := by
    have ha1 : ∀ᶠ a : E × E in 𝓝 (eT₀ p), a.1 ∈ e₀.target :=
      continuousAt_fst.eventually ((isOpen_extChartAt_target p.1).mem_nhds
        (by rw [heT₀_p]; exact mem_extChartAt_target p.1))
    have ha3 : ∀ᶠ a : E × E in 𝓝 (eT₀ p), DifferentiableAt 𝕜 φ a.1 :=
      continuousAt_fst.eventually (by rw [heT₀_p]; exact hφ_diff)
    filter_upwards [ha1, ha3] with a ha1' ha3'
    let q := eT₀.symm a
    have hq1 : q.1 = e₀.symm a.1 := TangentBundle.coe_chartAt_symm_fst a p
    have ha_tgt : a ∈ eT₀.target := by
      rw [extChartAt_target]
      exact ⟨(TangentBundle.mem_chart_target_iff a p).2 (by simpa [e₀] using ha1'),
        mem_range_self _⟩
    have hq_src : q.1 ∈ e₀.source := by rw [hq1]; exact e₀.map_target ha1'
    have hright := eT₀.right_inv ha_tgt
    have hf1 : e₀ q.1 = a.1 := congrArg Prod.fst hright
    have hf2 : (trivializationAt E (TangentSpace 𝓘(𝕜, E)) p.1 q).2 = a.2 :=
      congrArg Prod.snd hright
    have he₀_q2 : (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e₀ q.1 q.2 : E) = a.2 := by
      rw [← hf2, TangentBundle.trivializationAt_apply_tangentCoordChange,
        ← mfderiv_chartAt_eq_tangentCoordChange (by simpa [e₀] using hq_src)]; rfl
    have hme := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hq_src (by rwa [hf1])
    refine Prod.ext (by change e q.1 = φ a.1; rw [hq1]; rfl) ?_
    change (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e q.1 q.2 : E) = fderiv 𝕜 φ a.1 a.2
    rw [DFunLike.congr_fun hme q.2]
    change fderiv 𝕜 φ (e₀ q.1) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e₀ q.1 q.2 : E) = fderiv 𝕜 φ a.1 a.2
    rw [he₀_q2, hf1]
  have hderiv : HasFDerivAt (fun a : E × E ↦ (φ a.1, fderiv 𝕜 φ a.1 a.2))
      ((fderiv 𝕜 φ (e₀ p.1)).comp (ContinuousLinearMap.fst 𝕜 E E) |>.prod
        (((fderiv 𝕜 (fderiv 𝕜 φ) (e₀ p.1)).comp (ContinuousLinearMap.fst 𝕜 E E)).flip v₀ +
          (fderiv 𝕜 φ (e₀ p.1)).comp (ContinuousLinearMap.snd 𝕜 E E))) (e₀ p.1, v₀) :=
    ((hφ_cd.differentiableAt (by simp)).hasFDerivAt.comp (e₀ p.1, v₀)
      (hasFDerivAt_fst (𝕜 := 𝕜) (E := E) (F := E))).prodMk
      (((((hφ_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.comp
        (e₀ p.1, v₀) (hasFDerivAt_fst (𝕜 := 𝕜) (E := E) (F := E))).clm_apply
        (hasFDerivAt_snd (𝕜 := 𝕜) (E := E) (F := E))).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [add_comm]))
  have hmf : (mfderiv 𝓘(𝕜, E).tangent (𝓘(𝕜, E).prod 𝓘(𝕜, E)) Φto p u : E × E) =
      (fderiv 𝕜 φ (e₀ p.1) (u : E × E).1,
       fderiv 𝕜 (fderiv 𝕜 φ) (e₀ p.1) (u : E × E).1 v₀ + fderiv 𝕜 φ (e₀ p.1) (u : E × E).2) := by
    let u' : E × E := u
    have hchart := DFunLike.congr_fun hΦ_md.mfderiv u
    simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ] at hchart
    have hcomp_eq : (extChartAt (𝓘(𝕜, E).prod 𝓘(𝕜, E)) (Φto p) ∘ Φto ∘ eT₀.symm) =
        (Φto ∘ eT₀.symm : E × E → E × E) := by
      have hrefl : (extChartAt (𝓘(𝕜, E).prod 𝓘(𝕜, E)) (Φto p) : ModelProd E E → E × E) = id := by
        ext a <;> simp [extChartAt]
      rw [hrefl]; rfl
    have hfd_eq : fderiv 𝕜 (Φto ∘ eT₀.symm : E × E → E × E) (eT₀ p) u' =
        (fderiv 𝕜 φ (e₀ p.1) u'.1,
         fderiv 𝕜 (fderiv 𝕜 φ) (e₀ p.1) u'.1 v₀ + fderiv 𝕜 φ (e₀ p.1) u'.2) := by
      rw [hev_Φ.fderiv_eq, heT₀_p, hderiv.fderiv]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply,
        ContinuousLinearMap.flip_apply]
    change _ = fderiv 𝕜 (extChartAt (𝓘(𝕜, E).prod 𝓘(𝕜, E)) (Φto p) ∘ Φto ∘ eT₀.symm)
        (eT₀ p) u' at hchart
    rwa [hcomp_eq, hfd_eq] at hchart
  have hV_rel : (Ve ∘ φ) =ᶠ[𝓝 (e₀ p.1)] fun z' : E ↦ fderiv 𝕜 φ z' (V₀ z') := by
    filter_upwards [extChartAt_target_mem_nhds p.1, hφ_diff,
      (continuousAt_extChartAt_symm (I := 𝓘(𝕜, E)) p.1).eventually
        (e.open_source.mem_nhds (by rw [extChartAt_to_inv]; exact hp))] with z' hz1' hz3' hz2'
    have hy₀ : e₀.symm z' ∈ e₀.source := e₀.map_target hz1'
    have hme := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy₀ (by rwa [e₀.right_inv hz1'])
    have hVe_eq : Ve (φ z') = (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e (e₀.symm z') (V (e₀.symm z')) : E) := by
      have hmp := mpullback_chart_symm_eq e he V (e.map_source hz2'); rwa [e.left_inv hz2'] at hmp
    have hV₀_eq : V₀ z' = (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e₀ (e₀.symm z') (V (e₀.symm z')) : E) := by
      have hmp := VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv V hy₀
        (by rw [ModelWithCorners.range_eq_univ]; exact Filter.univ_mem)
      rwa [e₀.right_inv hz1'] at hmp
    change Ve (φ z') = fderiv 𝕜 φ z' (V₀ z')
    rw [hVe_eq, DFunLike.congr_fun hme (V (e₀.symm z'))]
    change fderiv 𝕜 φ (e₀ (e₀.symm z'))
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e₀ (e₀.symm z') (V (e₀.symm z')) : E) = fderiv 𝕜 φ z' (V₀ z')
    rw [hV₀_eq, e₀.right_inv hz1']
  have hV₀_cd : ContDiffAt 𝕜 ∞ V₀ (e₀ p.1) := by
    have h := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := p.1) (by simp)
    rw [preimage_univ, inter_univ, (isOpen_extChartAt_target (I := 𝓘(𝕜, E)) p.1).interior_eq] at h
    exact h.contDiffAt (extChartAt_target_mem_nhds (I := 𝓘(𝕜, E)) p.1)
  have hVe_diff : DifferentiableAt 𝕜 Ve (e p.1) :=
    mpullback_chart_symm_diff e he hV (e.map_source hp)
  have hV₀_self : V₀ (e₀ p.1) = V p.1 := by
    have hs := VectorField.mpullbackWithin_extChartAt_symm_self V p.1
    rwa [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] at hs
  have he_self : φ (e₀ p.1) = e p.1 := congrArg e (extChartAt_to_inv p.1)
  have he_p2 : (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e p.1 p.2 : E) = fderiv 𝕜 φ (e₀ p.1) v₀ := by
    have hme := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
      (mem_extChartAt_source p.1) (hφ_cd.differentiableAt (by simp))
    rw [DFunLike.congr_fun hme p.2]
    change fderiv 𝕜 φ (e₀ p.1) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e₀ p.1 p.2 : E) = fderiv 𝕜 φ (e₀ p.1) v₀
    rw [TauCeti.mfderiv_extChartAt_eq_id]; rfl
  have hderiv_lhs : HasFDerivAt (Ve ∘ φ)
      ((fderiv 𝕜 Ve (e p.1)).comp (fderiv 𝕜 φ (e₀ p.1))) (e₀ p.1) := by
    have hVe_d' : DifferentiableAt 𝕜 Ve (φ (e₀ p.1)) := by rwa [he_self]
    have hcomp := hVe_d'.hasFDerivAt.comp (e₀ p.1) (hφ_cd.differentiableAt (by simp)).hasFDerivAt
    rwa [he_self] at hcomp
  have hderiv_rhs : HasFDerivAt (fun z' ↦ fderiv 𝕜 φ z' (V₀ z'))
      ((fderiv 𝕜 (fderiv 𝕜 φ) (e₀ p.1)).flip (V₀ (e₀ p.1)) +
        (fderiv 𝕜 φ (e₀ p.1)).comp (fderiv 𝕜 V₀ (e₀ p.1))) (e₀ p.1) :=
    (((hφ_cd.fderiv_right (m := 1) (by simp)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply
      (hV₀_cd.differentiableAt (by simp)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [add_comm])
  have hval := congrArg (fun L : E →L[𝕜] E ↦ L v₀)
    ((hderiv_lhs.congr_of_eventuallyEq hV_rel.symm).unique hderiv_rhs)
  have hsymm := (hφ_cd.isSymmSndFDerivAt (by simp)).eq v₀ (V p.1)
  rw [hmf]
  refine Prod.ext ?_ ?_
  · have h0 := hV_rel.self_of_nhds
    change Ve (e (e₀.symm (e₀ p.1))) = fderiv 𝕜 φ (e₀ p.1) (V₀ (e₀ p.1)) at h0
    rw [extChartAt_to_inv, hV₀_self] at h0; exact h0.symm
  · change fderiv 𝕜 (fderiv 𝕜 φ) (e₀ p.1) (V p.1) v₀ +
        fderiv 𝕜 φ (e₀ p.1) (fderiv 𝕜 V₀ (e₀ p.1) v₀) =
      fderiv 𝕜 Ve (e p.1) (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e p.1 v₀)
    rw [← hsymm, he_p2, ← hV₀_self]; exact hval.symm

private lemma fderiv_basis_prod {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {n : ℕ} (b : Module.Basis (Fin n) 𝕜 E) {Vloc : E → E} {z : E}
    (hVloc : DifferentiableAt 𝕜 Vloc z) (w : E) :
    (Vloc z, fderiv 𝕜 Vloc z w) =
      (∑ i : Fin n, b.repr (Vloc z) i • b i,
       ∑ i : Fin n, (∑ j : Fin n, b.repr w j *
         fderiv 𝕜 (fun z' ↦ b.repr (Vloc z') i) z (b j)) • b i) := by
  let f : Fin n → E → 𝕜 := fun i z' ↦ b.repr (Vloc z') i
  have hf_diff (i : Fin n) : DifferentiableAt 𝕜 (f i) z :=
    (b.coord i).toContinuousLinearMap.differentiableAt.comp z hVloc
  have hV_sum : Vloc = fun z' ↦ ∑ i : Fin n, f i z' • b i := funext fun z' ↦ (b.sum_repr _).symm
  have hfd_sum : fderiv 𝕜 Vloc z w = ∑ i : Fin n, fderiv 𝕜 (f i) z w • b i := by
    rw [hV_sum, fderiv_fun_sum (fun i _ ↦ (hf_diff i).smul_const (b i))]
    simp only [sum_apply, fderiv_smul_const (hf_diff _)]; rfl
  refine Prod.ext (b.sum_repr (Vloc z)).symm ?_
  dsimp only; rw [hfd_sum]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i) ?_
  conv_lhs => rw [← b.sum_repr w]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

end ChartHelpers

section ComplexManifoldAndVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- For every `v : TangentSpace 𝓘(ℂ, E) x`, `Manifold.holomorphicTangentSpaceEquiv x v` lies in
the `+i`-eigenspace of the complexified almost complex structure $J_{M, x} \otimes \mathbb{C}$. -/
theorem holomorphicTangentSpaceEquiv_eigenspace_I (x : M) (v : TangentSpace 𝓘(ℂ, E) x) :
    ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).almostComplexStructureAt
        x).toLinearMap.baseChange ℂ
      (Manifold.holomorphicTangentSpaceEquiv x v : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      Complex.I • (Manifold.holomorphicTangentSpaceEquiv x v : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) :=
  Module.End.mem_eigenspace_iff.mp (Manifold.holomorphicTangentSpaceEquiv x v).2

/-- **Equation (2.1) / Section 2.1 bridge**: starting from a real vector field `X`, the associated
$(1,0)$-vector `Manifold.ofRealVectorField X x` maps under `holomorphicTangentSpaceEquiv x` to
$\frac{1}{2}(X_x - i J_{M, x}(X_x))$ in the $+i$-eigenspace of $T_x M \otimes \mathbb{C}$. -/
theorem holoVec_ofRealVectorField (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (x : M) :
    (Manifold.holomorphicTangentSpaceEquiv x (Manifold.ofRealVectorField X x) :
        ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] X x -
        Complex.I • (1 : ℂ) ⊗ₜ[ℝ]
          TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x (X x)) := by
  rw [Manifold.holomorphicTangentSpaceEquiv_apply,
    TauCeti.AlmostComplexStructure.holomorphicPart_apply]
  simp [Manifold.ofRealVectorField_apply]

/-- For a $(1,0)$-vector field `V`, `Manifold.holomorphicTangentSpaceEquiv x (V x)` equals
$\frac{1}{2}(V^\circ_x - i J_{M, x}(V^\circ_x))$ in $T_x M \otimes \mathbb{C}$. -/
theorem holomorphicTangentSpaceEquiv_realVectorField (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (x : M) :
    (Manifold.holomorphicTangentSpaceEquiv x (V x) : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      (2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] Manifold.realVectorField V x -
        Complex.I • (1 : ℂ) ⊗ₜ[ℝ]
          TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
            (Manifold.realVectorField V x)) := by
  simpa only [Manifold.ofRealVectorField_realVectorField] using
    holoVec_ofRealVectorField (Manifold.realVectorField V) x

/-- Inverse bridge for `V = 1/2 (V° - i J(V°))`: recovering `V x` from the $+i$-eigenspace
representative $\frac{1}{2}(V^\circ_x - i J_{M, x}(V^\circ_x))$ via
`(Manifold.holomorphicTangentSpaceEquiv x).symm`. -/
theorem ofRealVectorField_holoVec (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (x : M) :
    (Manifold.holomorphicTangentSpaceEquiv x).symm
      ⟨(2 : ℂ)⁻¹ • ((1 : ℂ) ⊗ₜ[ℝ] Manifold.realVectorField V x -
          Complex.I • (1 : ℂ) ⊗ₜ[ℝ]
            TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
              (Manifold.realVectorField V x)),
        by
          rw [← TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
            ← TauCeti.AlmostComplexStructure.holomorphicPart_apply]
          exact TauCeti.AlmostComplexStructure.holomorphicPart_mem_eigenspace_baseChange_I _ _⟩ =
      V x := by
  apply (Manifold.holomorphicTangentSpaceEquiv x).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (holomorphicTangentSpaceEquiv_realVectorField V x).symm

/-- Realification identity $V^\circ = V + \overline{V}$ inside
$T_x M \otimes_{\mathbb{R}} \mathbb{C}$. -/
theorem holomorphicTangentSpaceEquiv_add_conj (V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (x : M) :
    (Manifold.holomorphicTangentSpaceEquiv x (V x) : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) +
      TauCeti.tmulConj (TangentSpace 𝓘(ℝ, E) x)
        (Manifold.holomorphicTangentSpaceEquiv x (V x) : ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, E) x) =
      (1 : ℂ) ⊗ₜ[ℝ] Manifold.realVectorField V x := by
  rw [Manifold.holomorphicTangentSpaceEquiv_apply,
    TauCeti.AlmostComplexStructure.tmulConj_holomorphicPart,
    TauCeti.AlmostComplexStructure.holomorphicPart_add_antiholomorphicPart]
  rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Chart Wirtinger representation of `holoDirDeriv U f x`: in any holomorphic chart `(e, he)`
with `x ∈ e.source`, `holoDirDeriv U f x` equals the directional Wirtinger derivative
`TauCeti.wirtingerDeriv (f ∘ e.symm) (e x)` along the chart pullback of `U`. -/
theorem holoDirDeriv_eq_wirtingerDeriv
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (U : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (f : M → ℂ) {x : M} (hx : x ∈ e.source) :
    holoDirDeriv U f x =
      TauCeti.wirtingerDeriv (f ∘ e.symm) (e x)
        (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U (e x)) := by
  have he_md := ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
    (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hes_md := ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hx))).mdifferentiableAt (by simp)
  let u : E := VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U (e x)
  have hu : u = (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x (U x) : E) := by
    change (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U (e x) : E) = _
    rw [mpullback_chart_symm_eq e he U (e.map_source hx), e.left_inv hx]
  have hcast_J : ∀ (J : ModelWithCorners ℝ E E), J = 𝓘(ℝ, E) →
      (2 : ℂ)⁻¹ * (mvfderiv J f x
          ((tangentSpaceCastModel J x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (U x))) -
        Complex.I * mvfderiv J f x
          ((tangentSpaceCastModel J x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (Complex.I • U x)))) =
      (2 : ℂ)⁻¹ * (mvfderiv 𝓘(ℝ, E) f x
          ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (U x))) -
        Complex.I * mvfderiv 𝓘(ℝ, E) f x ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm
            (tangentSpaceCastModel 𝓘(ℂ, E) x (Complex.I • U x)))) := by rintro J rfl; rfl
  change holoDirDeriv U f x = TauCeti.wirtingerDeriv (f ∘ e.symm) (e x) u
  rw [(holoDirDeriv_apply U f x).trans (hcast_J _ (modelWithCornersSelf_restrictScalars ℝ)),
    TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul]
  by_cases hfd : DifferentiableAt ℝ (f ∘ e.symm) (e x)
  · have hf_eq : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun y hy ↦ by simp [e.left_inv hy]
    have hm1 : mvfderiv 𝓘(ℝ, E) f x = mvfderiv 𝓘(ℝ, E) ((f ∘ e.symm) ∘ e) x := by
      simp only [mvfderiv, hf_eq.mfderiv_eq]; rfl
    have hmv : mvfderiv 𝓘(ℝ, E) f x =
        (fderiv ℝ (f ∘ e.symm) (e x)).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := E) (e x) ∘L
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x) := by
      rw [hm1, mvfderiv_comp_of_eq hfd.mdifferentiableAt (he_md.restrictScalars ℝ) rfl,
        mvfderiv_eq_fderiv]; rfl
    have hcast (v : TangentSpace 𝓘(ℂ, E) x) :
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
            ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x v)) : E) =
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x v : E) :=
      DFunLike.congr_fun (he_md.mfderiv_restrictScalars ℝ) (tangentSpaceCastModel 𝓘(ℂ, E) x v)
    have hI : (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x (Complex.I • U x) : E) = Complex.I • u := by
      rw [map_smul, hu]; rfl
    rw [hmv]
    simp only [ContinuousLinearMap.comp_apply]
    change (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ e.symm) (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
            ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm (tangentSpaceCastModel 𝓘(ℂ, E) x (U x)))) -
        Complex.I * fderiv ℝ (f ∘ e.symm) (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
            ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm
              (tangentSpaceCastModel 𝓘(ℂ, E) x (Complex.I • U x))))) =
      (2 : ℂ)⁻¹ * (fderiv ℝ (f ∘ e.symm) (e x) u -
        Complex.I * fderiv ℝ (f ∘ e.symm) (e x) (Complex.I • u))
    rw [hcast (U x), hcast (Complex.I • U x), hI, hu]
  · have hnot : ¬ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x := fun hf_md ↦ by
      have hf_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f (e.symm (e x)) := by rwa [e.left_inv hx]
      exact hfd (mdifferentiableAt_iff_differentiableAt.mp
        (hf_at.comp (e x) (hes_md.restrictScalars ℝ)))
    rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnot,
      fderiv_zero_of_not_differentiableAt hfd]
    simp

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Coordinate expansion of `holoDirDeriv U f x` in a holomorphic chart `(e, he)` and a model
basis `b : Module.Basis (Fin n) ℂ E`:
$U(f)(x) = \sum_i U^i(e(x)) \frac{\partial (f \circ e^{-1})}{\partial z^i}(e(x))$. -/
theorem holoDirDeriv_inChart {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    (U : ∀ x : M, TangentSpace 𝓘(ℂ, E) x) (f : M → ℂ) {x : M} (hx : x ∈ e.source) :
    holoDirDeriv U f x =
      ∑ i : Fin n,
        b.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U (e x)) i *
          TauCeti.wirtingerDeriv (f ∘ e.symm) (e x) (b i) := by
  rw [holoDirDeriv_eq_wirtingerDeriv e he U f hx]
  conv_lhs => rw [← b.sum_repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm U (e x))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

/-- **Lemma 2.1 (`\label{lemma-1}`, part 1)**: for holomorphic vector fields $U, V$ on $M$,
$[U^\circ, V^\circ] = [U, V]^\circ$. -/
theorem lemma1_realBracket [FiniteDimensional ℂ E]
    {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℝ, E) (Manifold.realVectorField U) (Manifold.realVectorField V) =
      Manifold.realVectorField (VectorField.mlieBracket 𝓘(ℂ, E) U V) :=
  (Manifold.realVectorField_mlieBracket hU hV).symm

/-- **Lemma 2.1 (`\label{lemma-1}`, part 2)**: for holomorphic vector fields $U, V$ on $M$,
$[J_M(U^\circ), V^\circ] = J_M([U, V]^\circ)$. -/
theorem lemma1_bracket_J_left [FiniteDimensional ℂ E]
    {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℝ, E)
        (fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (Manifold.realVectorField U x))
        (Manifold.realVectorField V) =
      fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
        (Manifold.realVectorField (VectorField.mlieBracket 𝓘(ℂ, E) U V) x) :=
  Manifold.mlieBracket_ofComplexManifold_left hU hV

/-- **Lemma 2.1 (`\label{lemma-1}`, part 3)**: for holomorphic vector fields $U, V$ on $M$,
$[U^\circ, J_M(V^\circ)] = J_M([U, V]^\circ)$. -/
theorem lemma1_bracket_J_right [FiniteDimensional ℂ E]
    {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℝ, E) (Manifold.realVectorField U)
        (fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (Manifold.realVectorField V x)) =
      fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
        (Manifold.realVectorField (VectorField.mlieBracket 𝓘(ℂ, E) U V) x) :=
  Manifold.mlieBracket_ofComplexManifold_right hU hV

end ComplexManifoldAndVectorField

section HoloDirDerivHolomorphic

/-- On a holomorphic function $f : M \to \mathbb{C}$, `holoDirDeriv V f x` coincides with
`mvfderiv I f x (V x)`. -/
theorem holoDirDeriv_eq_of_isHolomorphic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (V : ∀ x : M, TangentSpace I x) {f : M → ℂ} (hf : ContMDiff I 𝓘(ℂ, ℂ) ∞ f) (x : M) :
    holoDirDeriv V f x = mvfderiv I f x (V x) :=
  holoDirDeriv_eq_mvfderiv (hf.mdifferentiable (by simp) x)

end HoloDirDerivHolomorphic

section CompleteLiftHolomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- **Lemma 2.2 (`\label{lemma-2}`, holomorphicity)**: the complex complete lift
`Manifold.completeLift V` of a holomorphic vector field $V$ on $M$ is a holomorphic vector field
on $T^{1,0}M$. -/
theorem lemma2_completeLift_holomorphic {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent ∞
      (fun p ↦ (⟨p, Manifold.completeLift V p⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) M))) :=
  Manifold.contMDiff_completeLift hV

/-- **Lemma 2.2 (`\label{lemma-2}`, local chart formula)**: in any holomorphic chart `(e, he)` and
basis `b : Module.Basis (Fin n) ℂ E`, at `p` over `e.source` with induced holomorphic tangent
coordinates `(z, w) = ComplexFinsler.tangentHolomorphicChart e he p`, the pullback of
`Manifold.completeLift V` is $\sum_i f^i(z) \partial_{z^i} +
\sum_i (\sum_j w^j \partial_{z^j} f^i(z)) \partial_{w^i}$, where $f^i(z) = b^\vee_i(V_e(z))$. -/
theorem lemma2_completeLift_inChart {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    {p : TangentBundle 𝓘(ℂ, E) M} (hp : p.1 ∈ e.source) :
    let Φ := ComplexFinsler.tangentHolomorphicChart e he
    let z := (Φ p).1
    let w := (Φ p).2
    let f : Fin n → E → ℂ :=
      fun i z' ↦ b.repr (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z') i
    VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm
        (Manifold.completeLift V) (z, w) =
      (∑ i : Fin n, f i z • b i,
       ∑ i : Fin n, (∑ j : Fin n, b.repr w j * TauCeti.wirtingerDeriv (f i) z (b j)) • b i) := by
  intro Φ z w f
  have he_mem := ComplexFinsler.tangentHolomorphicChart_mem_maximalAtlas e he
  have hmp_eq : (VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm
      (Manifold.completeLift V) (z, w) : E × E) =
      (mfderiv 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) Φ p (Manifold.completeLift V p) :
        E × E) := by
    rw [VectorField.mpullback_apply]
    have hinv := mfderiv_symm_inverse_apply Φ (contMDiffOn_of_mem_maximalAtlas he_mem)
      (contMDiffOn_symm_of_mem_maximalAtlas he_mem) ⟨e.map_source hp, mem_univ _⟩
      (Manifold.completeLift V (Φ.symm (z, w)))
    have hcongr : ∀ q, q = p →
        (mfderiv 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) Φ q (Manifold.completeLift V q) :
          E × E) =
          (mfderiv 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) Φ p (Manifold.completeLift V p) :
            E × E) := by rintro q rfl; rfl
    exact hinv.trans (hcongr (Φ.symm (z, w)) (Φ.left_inv hp))
  let Ve : E → E := fun z' ↦ (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z' : E)
  have hlift : (mfderiv 𝓘(ℂ, E).tangent (𝓘(ℂ, E).prod 𝓘(ℂ, E)) Φ p
      (Manifold.completeLift V p) : E × E) = (Ve z, fderiv ℂ Ve z w) := by
    rw [Manifold.completeLift_apply hV p]; exact tangentMap_chart_mfderiv_lift e he hV hp
  have hVe_diff : DifferentiableAt ℂ Ve z := mpullback_chart_symm_diff e he hV (e.map_source hp)
  have hf_diff (i : Fin n) : DifferentiableAt ℂ (f i) z :=
    (b.coord i).toContinuousLinearMap.differentiableAt.comp z hVe_diff
  change (VectorField.mpullback (𝓘(ℂ, E).prod 𝓘(ℂ, E)) 𝓘(ℂ, E).tangent Φ.symm
      (Manifold.completeLift V) (z, w) : E × E) = _
  rw [hmp_eq, hlift, fderiv_basis_prod b hVe_diff w]
  refine Prod.ext rfl ?_; dsimp only
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i) ?_
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(hf_diff i).wirtingerDeriv_eq_fderiv]

/-- **Lemma 2.2 (`\label{lemma-2}`, preferred extended-chart form)**: pullback expression of
`Manifold.completeLift V` along `(extChartAt 𝓘(ℂ, E).tangent p₀).symm` expanded in `b`. -/
theorem lemma2_completeLift_inExtChartAt {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p₀ : TangentBundle 𝓘(ℂ, E) M) {q : E × E} (hq : q.1 ∈ (chartAt E p₀.1).target) :
    let V₀ : E → E :=
      fun z' ↦ VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p₀.1).symm V z'
    let f : Fin n → E → ℂ := fun i z' ↦ b.repr (V₀ z') i
    VectorField.mpullback 𝓘(ℂ, E × E) 𝓘(ℂ, E).tangent
        (extChartAt 𝓘(ℂ, E).tangent p₀).symm (Manifold.completeLift V) q =
      (∑ i : Fin n, f i q.1 • b i,
       ∑ i : Fin n, (∑ j : Fin n, b.repr q.2 j * TauCeti.wirtingerDeriv (f i) q.1 (b j)) •
         b i) := by
  intro V₀ f
  rw [Manifold.mpullback_extChartAt_symm_completeLift hV p₀ hq]
  have hV₀_cd : ContDiffAt ℂ ∞ V₀ q.1 := by
    have h := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := p₀.1) (by simp)
    rw [preimage_univ, inter_univ, (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) p₀.1).interior_eq] at h
    exact h.contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) p₀.1).mem_nhds (by simpa using hq))
  have hV₀_diff : DifferentiableAt ℂ V₀ q.1 := hV₀_cd.differentiableAt (by simp)
  have hf_diff (i : Fin n) : DifferentiableAt ℂ (f i) q.1 :=
    (b.coord i).toContinuousLinearMap.differentiableAt.comp q.1 hV₀_diff
  refine (fderiv_basis_prod b hV₀_diff q.2).trans ?_
  refine Prod.ext rfl ?_; dsimp only
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i) ?_
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(hf_diff i).wirtingerDeriv_eq_fderiv]

/-- **Lemma 2.3 (`\label{lemma-7}`)**: for a holomorphic vector field $V$ on $M$,
$\widetilde{J_M(V^\circ)} = J_{TM}(\widetilde{V^\circ})$ and
$\widetilde{J_M(V^\circ)} = (\widetilde{i V})^\circ$. -/
theorem lemma3_completeLift_J_comm {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (q : TangentBundle 𝓘(ℝ, E) M) (p : TangentBundle 𝓘(ℂ, E) M) :
    Manifold.completeLiftReal
        (fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (Manifold.realVectorField V x)) q =
      Manifold.tangentBundleAlmostComplexStructure E M q
        (Manifold.completeLiftReal (Manifold.realVectorField V) q) ∧
    Manifold.completeLiftReal
        (fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
          (Manifold.realVectorField V x))
        (TangentBundle.restrictScalarsHomeomorph ℝ M p) =
      (Manifold.completeLift (Complex.I • V) p : E × E) := by
  refine ⟨Manifold.completeLiftReal_ofComplexManifold hV q, ?_⟩
  have h_eq : (fun x ↦ TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M x
      (Manifold.realVectorField V x)) = Manifold.realVectorField (Complex.I • V) :=
    funext fun x ↦ (Manifold.realVectorField_I_smul V x).symm
  rw [h_eq]; exact (Manifold.completeLift_eq_completeLiftReal (Complex.I • V) p).symm

/-- Standalone equality $J_{TM}(\widetilde{V}^\circ) = (\widetilde{i V})^\circ$ on $T^{1,0}M$. -/
theorem lemma3_tangentBundleJ_completeLift {V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    Manifold.tangentBundleAlmostComplexStructure E M
        (TangentBundle.restrictScalarsHomeomorph ℝ M p)
        (Manifold.completeLift V p : E × E) =
      (Manifold.completeLift (Complex.I • V) p : E × E) := by
  have h := lemma3_completeLift_J_comm hV (TangentBundle.restrictScalarsHomeomorph ℝ M p) p
  rw [Manifold.completeLift_eq_completeLiftReal V p]; exact h.1.symm.trans h.2

/-- **Lemma 2.4 (`\label{lemma-6}`)**: for a holomorphic frame $\{V_i\}$ with fiberwise
coordinates `coord i` satisfying $\sum_i \mathrm{coord}_i(p) V_i(\pi(p)) = p.2$ and holomorphic
coefficients `f i`, the complete lift of $U = \sum_i f^i V_i$ is
$\widetilde{U} = \sum_i f^i \widetilde{V_i} + \sum_j (\sum_i \mathrm{coord}_i \cdot V_i(f^j))
V_j^{\mathrm{vert}}$. -/
theorem lemma4_completeLift_frame {n : ℕ}
    (V : Fin n → ∀ x : M, TangentSpace 𝓘(ℂ, E) x)
    (hV : ∀ i, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V i y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (coord : Fin n → TangentBundle 𝓘(ℂ, E) M → ℂ)
    (hcoord : ∀ p : TangentBundle 𝓘(ℂ, E) M, ∑ i : Fin n, coord i p • V i p.1 = p.2)
    (f : Fin n → M → ℂ)
    (hf : ∀ i, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ∞ (f i))
    (p : TangentBundle 𝓘(ℂ, E) M) :
    let U : ∀ x : M, TangentSpace 𝓘(ℂ, E) x := fun x ↦ ∑ i : Fin n, f i x • V i x
    Manifold.completeLift U p =
      ∑ i : Fin n, f i p.1 • Manifold.completeLift (V i) p +
        ∑ j : Fin n, (∑ i : Fin n, coord i p * holoDirDeriv (V i) (f j) p.1) •
          Manifold.verticalLiftComplex (V j) p := by
  intro U
  have hsum := Manifold.completeLift_sum_smul (Finset.univ : Finset (Fin n))
    f (fun i _ ↦ hf i) V (fun i _ ↦ hV i) p
  change Manifold.completeLift U p = _ at hsum
  rw [hsum, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • Manifold.verticalLiftComplex (V j) p) ?_
  conv_lhs => rw [← hcoord p]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, holoDirDeriv_eq_of_isHolomorphic (V i) (hf j) p.1]; rfl

/-- **Lemma 2.5 (`\label{lemma-11}`)**: for any two holomorphic vector fields $U, V$ on $M$,
$[\widetilde{U}, \widetilde{V}] = \widetilde{[U, V]}$. -/
theorem lemma5_completeLift_mlieBracket {U V : ∀ x : M, TangentSpace 𝓘(ℂ, E) x}
    (hU : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℂ, E) M)))
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℂ, E) M))) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent
        (Manifold.completeLift U) (Manifold.completeLift V) =
      Manifold.completeLift (VectorField.mlieBracket 𝓘(ℂ, E) U V) :=
  Manifold.mlieBracket_completeLift hU hV

end CompleteLiftHolomorphic

section RealCompleteLiftAppendix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Lemma 5.1 (`\label{lemma-9}`, general chart form)**: in any smooth real chart `(e, he)` and
real basis `b : Module.Basis (Fin n) ℝ E`, the pushforward of `Manifold.completeLiftReal V p`
into the induced tangent chart coordinates `(x, y) = (e p.1, mfderiv e p.1 p.2)` equals
$\sum_i f^i(x) \partial_{x^i} + \sum_i (\sum_j y^j \partial_{x^j} f^i(x)) \partial_{y^i}$. -/
theorem appendix_completeLiftReal_inChart {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {p : TangentBundle 𝓘(ℝ, E) M} (hp : p.1 ∈ e.source) :
    let x := e p.1
    let y := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p.1 p.2
    let f : Fin n → E → ℝ :=
      fun i x' ↦ b.repr (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm V x') i
    mfderiv 𝓘(ℝ, E).tangent (𝓘(ℝ, E).prod 𝓘(ℝ, E))
        (fun q : TangentBundle 𝓘(ℝ, E) M ↦
          tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E) (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e q))
        p (Manifold.completeLiftReal V p) =
      (∑ i : Fin n, f i x • b i,
       ∑ i : Fin n, (∑ j : Fin n, b.repr y j * fderiv ℝ (f i) x (b j)) • b i) := by
  intro x y f
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  rw [Manifold.completeLiftReal_apply (hV.of_le (by simp)) p]
  exact (tangentMap_chart_mfderiv_lift e he hV hp).trans
    (fderiv_basis_prod b (mpullback_chart_symm_diff e he hV (e.map_source hp)) y)

/-- **Lemma 5.1 (`\label{lemma-9}`, preferred extended-chart form)**: pullback expression of
`Manifold.completeLiftReal V` along `(extChartAt 𝓘(ℝ, E).tangent p₀).symm` expanded in `b`. -/
theorem appendix_completeLiftReal_inExtChartAt {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p₀ : TangentBundle 𝓘(ℝ, E) M) {w : E × E} (hw : w.1 ∈ (chartAt E p₀.1).target) :
    let V₀ : E → E :=
      fun x' ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p₀.1).symm V x'
    let f : Fin n → E → ℝ := fun i x' ↦ b.repr (V₀ x') i
    VectorField.mpullback 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent
        (extChartAt 𝓘(ℝ, E).tangent p₀).symm (Manifold.completeLiftReal V) w =
      (∑ i : Fin n, f i w.1 • b i,
       ∑ i : Fin n, (∑ j : Fin n, b.repr w.2 j * fderiv ℝ (f i) w.1 (b j)) • b i) := by
  intro V₀ f
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  rw [Manifold.mpullback_extChartAt_symm_completeLiftReal (hV.of_le (by simp)) p₀ hw]
  have hV₀_cd : ContDiffAt ℝ ∞ V₀ w.1 := by
    have h := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm
      (n := ∞) (x := p₀.1) (by simp)
    rw [preimage_univ, inter_univ, (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p₀.1).interior_eq] at h
    exact h.contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p₀.1).mem_nhds (by simpa using hw))
  exact fderiv_basis_prod b (hV₀_cd.differentiableAt (by simp)) w.2

/-- **Lemma 5.2 (`\label{lemma-10}`)**: for smooth real vector fields $U, V$ on $M$,
$[\widetilde{U}, \widetilde{V}] = \widetilde{[U, V]}$. -/
theorem appendix_completeLiftReal_mlieBracket {U V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hU : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ (⟨y, U y⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    VectorField.mlieBracket 𝓘(ℝ, E).tangent
        (Manifold.completeLiftReal U) (Manifold.completeLiftReal V) =
      Manifold.completeLiftReal (VectorField.mlieBracket 𝓘(ℝ, E) U V) :=
  Manifold.mlieBracket_completeLiftReal (hU.of_le (by simp)) (hV.of_le (by simp))

end RealCompleteLiftAppendix

end Papers.arxiv_2512_19353

end
