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

public import Papers.arxiv_2512_19353.BerwaldSpray
public import Papers.arxiv_2512_19353.Defs
public import PaperLib.Geometry.Finsler.Complex.ChernConnection
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Kähler Equivalences and Lie Algebra Rigidity for `arXiv:2512.19353`

Formalization of Section 4.2 (`\label{main-thm-2}`, Theorem 1.3) and the Section 2.3 line 515
counterexample on $\mathbb{C}^\times$ for `arXiv:2512.19353` inside
`namespace Papers.arxiv_2512_19353`:
- Chart torsion identity on `rightFrameInvMat` (`[∂_{z^j}, ∂_{z^k}] = 0`).
- `NormedSpace.exp` + Liouville Lie algebra rigidity (`isLieAbelian_of_ad_deriv_sqNorm_zero`)
  requiring no connectedness assumption on $G$.
- Counterexample `stdNormCX` on $\mathbb{C}^\times$ disproving the literal Section 2.3 line 515
  weakly Kähler formula.
- Kähler equivalences (`section KahlerEquivalences`, Equation (4.12), and Theorem 1.3
  `kahler_equivalences_of_isLeftInvariant`) showing strongly Kähler, Kähler, and weakly Kähler are
  all equivalent to Abelianness of $\mathfrak{g}$.

All declarations in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Set TauCeti Topology
  VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2512_19353

section ChartTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]

omit [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma mfderiv_symm_comp_chart'
    (e : OpenPartialHomeomorph G E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) :
    ((tangentSpaceCast 𝓘(ℂ, E) (e (e.symm z)) z).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z))).comp (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z) =
      ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, E) z) ∧
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z).comp
        ((tangentSpaceCast 𝓘(ℂ, E) (e (e.symm z)) z).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z))) =
        ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, E) (e.symm z)) := by
  have hx := e.map_target hz
  have hd_to := ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
    (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd_inv := ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
    (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · have hL : (e ∘ e.symm) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun _ hw ↦ e.right_inv hw
    have hid := ((hasMFDerivAt_id (I := 𝓘(ℂ, E)) (M := E) z).congr_of_eventuallyEq_abuse
      hL).mfderiv
    ext v
    exact DFunLike.congr_fun
      ((hd_to.hasMFDerivAt.comp z hd_inv.hasMFDerivAt).mfderiv.symm.trans hid :
        (_ : E →L[ℂ] E) = _) v
  · have hR : (e.symm ∘ e) =ᶠ[𝓝 (e.symm z)] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun _ hw ↦ e.left_inv hw
    have hd_inv' : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (e (e.symm z)) := by
      rwa [e.right_inv hz]
    have hcomp := (hd_inv'.hasMFDerivAt.comp (e.symm z) hd_to.hasMFDerivAt).mfderiv
    have hid := ((hasMFDerivAt_id (I := 𝓘(ℂ, E)) (M := G)
      (e.symm z)).congr_of_eventuallyEq_abuse hR).mfderiv
    have hstep : ∀ y, y = e (e.symm z) →
        ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm y).comp
          ((tangentSpaceCast 𝓘(ℂ, E) (e (e.symm z)) y).toContinuousLinearMap.comp
            (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z))) : E →L[ℂ] E) =
          (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, E) (e.symm z)) : E →L[ℂ] E) := by
      rintro y rfl; exact hcomp.symm.trans hid
    ext u; exact DFunLike.congr_fun (hstep z (e.right_inv hz).symm) u

omit [Group G] [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma mpullback_chart_symm_eq'
    (e : OpenPartialHomeomorph G E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    (V : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) {z : E} (hz : z ∈ e.target) :
    (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm V z : E) =
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z) (V (e.symm z)) : E) := by
  have ⟨h1, h2⟩ := mfderiv_symm_comp_chart' e he hz
  rw [VectorField.mpullback_apply]
  exact DFunLike.congr_fun (ContinuousLinearMap.inverse_eq h2 h1) (V (e.symm z))

private lemma mlieBracket_sum_right' [CompleteSpace E] {ι : Type*} (s : Finset ι)
    (U : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) (W : ι → ∀ x : G, TangentSpace 𝓘(ℂ, E) x) (x : G)
    (hW : ∀ i ∈ s, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, W i y⟩ : TangentBundle 𝓘(ℂ, E) G)) x) :
    VectorField.mlieBracket 𝓘(ℂ, E) U (fun y ↦ ∑ i ∈ s, W i y) x =
      ∑ i ∈ s, VectorField.mlieBracket 𝓘(ℂ, E) U (W i) x := by
  induction s using Finset.cons_induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun VectorField.mlieBracket_zero_right x
  | cons a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ Finset.cons a s ha, W i y) = W a + (fun y ↦ ∑ i ∈ s, W i y) from
      funext fun _ ↦ Finset.sum_cons ha, VectorField.mlieBracket_add_right
        (hW a (Finset.mem_cons_self a s)) (MDifferentiableAt.sum_section fun i hi ↦
          hW i (Finset.mem_cons_of_mem hi)), ih fun i hi ↦ hW i (Finset.mem_cons_of_mem hi),
      Finset.sum_cons]

private lemma mlieBracket_sum_left' [CompleteSpace E] {ι : Type*} (s : Finset ι)
    (V : ι → ∀ x : G, TangentSpace 𝓘(ℂ, E) x) (W : ∀ x : G, TangentSpace 𝓘(ℂ, E) x) (x : G)
    (hV : ∀ i ∈ s, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun y ↦ (⟨y, V i y⟩ : TangentBundle 𝓘(ℂ, E) G)) x) :
    VectorField.mlieBracket 𝓘(ℂ, E) (fun y ↦ ∑ i ∈ s, V i y) W x =
      ∑ i ∈ s, VectorField.mlieBracket 𝓘(ℂ, E) (V i) W x := by
  induction s using Finset.cons_induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun VectorField.mlieBracket_zero_left x
  | cons a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ Finset.cons a s ha, V i y) = V a + (fun y ↦ ∑ i ∈ s, V i y) from
      funext fun _ ↦ Finset.sum_cons ha, VectorField.mlieBracket_add_left
        (hV a (Finset.mem_cons_self a s)) (MDifferentiableAt.sum_section fun i hi ↦
          hV i (Finset.mem_cons_of_mem hi)), ih fun i hi ↦ hV i (Finset.mem_cons_of_mem hi),
      Finset.sum_cons]

omit [LieGroup 𝓘(ℂ, E) ∞ G] in
private lemma rightFrame_repr_sum {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) {ι : Type*} (s : Finset ι)
    (f : ι → GroupLieAlgebra 𝓘(ℂ, E) G) (r : Fin n) :
    b.repr (∑ j ∈ s, f j) r = ∑ j ∈ s, b.repr (f j) r := by
  rw [← b.coord_apply, map_sum]; simp only [Module.Basis.coord_apply]

/-- Chart torsion identity expressing $[\partial_{z^j}, \partial_{z^k}] = 0$ in terms of
`rightFrameInvMat` ($D^i_j$) and the structure constants `bracketCoeff` ($c^r_{pq}$). -/
theorem rightFrameInvMat_torsion {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z : E} (hz : z ∈ e.target) (j k r : Fin n) :
    ∑ a : Fin n, (rightFrameInvMat b e be z a j *
        holoDirDeriv (rightFrameVec b a)
          (fun g ↦ rightFrameInvMat b e be (e g) r k) (e.symm z) -
      rightFrameInvMat b e be z a k *
        holoDirDeriv (rightFrameVec b a)
          (fun g ↦ rightFrameInvMat b e be (e g) r j) (e.symm z)) =
      ∑ p : Fin n, ∑ q : Fin n,
        rightFrameInvMat b e be z p j * rightFrameInvMat b e be z q k * bracketCoeff b p q r := by
  let _ : FiniteDimensional ℂ E := be.finiteDimensional_of_finite
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : IsManifold 𝓘(ℂ, E) (minSmoothness ℂ 2) G := IsManifold.of_le (n := ∞) (by simp)
  let g₀ : G := e.symm z
  have hg₀ : g₀ ∈ e.source := e.map_target hz
  have heg₀ : e g₀ = z := e.right_inv hz
  let f : Fin n → Fin n → G → ℂ := fun a m g ↦ rightFrameInvMat b e be (e g) a m
  let X : Fin n → ∀ g : G, TangentSpace 𝓘(ℂ, E) g :=
    fun m g ↦ ∑ a : Fin n, f a m g • rightFrameVec b a g
  have hf_md (a m : Fin n) : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (f a m) g₀ :=
    (contMDiffAt_rightFrameInvMat_comp b e be he hg₀ a m).mdifferentiableAt (by simp)
  have hV_md (a : Fin n) : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun g ↦ (⟨g, rightFrameVec b a g⟩ : TangentBundle 𝓘(ℂ, E) G)) g₀ :=
    (rightFrameVec_contMDiff b a).mdifferentiable (by simp) g₀
  have hX_md (m : Fin n) : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E).tangent
      (fun g ↦ (⟨g, X m g⟩ : TangentBundle 𝓘(ℂ, E) G)) g₀ :=
    MDifferentiableAt.sum_section fun a _ ↦ (hf_md a m).smul_section (hV_md a)
  have hmp (m : Fin n) : VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (X m) =ᶠ[𝓝 z]
      fun _ : E ↦ be m := by
    filter_upwards [e.open_target.mem_nhds hz] with z' hz'
    have hX_eq : X m (e.symm z') = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z' (be m) := by
      dsimp only [X, f]; simp_rw [e.right_inv hz']
      exact (chartDeriv_eq_sum_rightFrameVec b e be z' m).symm
    apply (tangentSpaceCastModel 𝓘(ℂ, E) z').injective
    change (VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm (X m) z' : E) = be m
    rw [mpullback_chart_symm_eq' e he (X m) hz', hX_eq]
    exact DFunLike.congr_fun (mfderiv_symm_comp_chart' e he hz').1 (be m)
  have hes_cd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hz)
  have hmp_br : VectorField.mpullback 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm
      (VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k)) z = 0 := by
    rw [VectorField.mpullback_mlieBracket (f := (e.symm : E → G)) (hX_md j) (hX_md k) hes_cd
      (by simp), (hmp j).mlieBracket_vectorField_eq (hmp k),
      VectorField.mlieBracket_const_model_space]
  have hbr_zero : VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k) g₀ = 0 := by
    have h0 : ((tangentSpaceCast 𝓘(ℂ, E) (e (e.symm z)) z).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z)))
          (VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k) g₀) = 0 := by
      apply (tangentSpaceCastModel 𝓘(ℂ, E) z).injective
      change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (e.symm z)
        (VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k) g₀) : E) = 0
      rw [← mpullback_chart_symm_eq' e he (VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k)) hz,
        hmp_br]; rfl
    have hinv := DFunLike.congr_fun (mfderiv_symm_comp_chart' e he hz).2
      (VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k) g₀)
    rw [ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.id_apply] at hinv
    exact hinv.symm
  let L : TangentSpace 𝓘(ℂ, E) g₀ →L[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G :=
    (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toContinuousLinearMap.comp
      ((tangentSpaceCastModel 𝓘(ℂ, E) (g₀ * g₀⁻¹)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g₀⁻¹) g₀))
  have hL_basis (s : Fin n) : L (rightFrameVec b s g₀) = b s := by
    apply (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective
    have hmd1 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g₀⁻¹) g₀ :=
      (contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := g₀⁻¹)).mdifferentiable (by simp) _
    have hmd2 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g₀) 1 :=
      (contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := g₀)).mdifferentiable (by simp) 1
    have hcomp := mfderiv_comp_apply_of_eq 1 hmd1 hmd2 (one_mul g₀) (b s)
    rw [show (· * g₀⁻¹) ∘ (· * g₀) = id from funext (mul_inv_cancel_right · g₀), mfderiv_id,
      ContinuousLinearMap.id_apply] at hcomp
    change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * g₀⁻¹) g₀ (rightFrameVec b s g₀) : E) = (b s : E)
    rw [rightFrameVec_apply, mulRightInvariantVectorField_apply]
    exact congrArg (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)) hcomp.symm
  have hL_single (s : Fin n) : b.repr (L (rightFrameVec b s g₀)) r = if s = r then 1 else 0 := by
    rw [hL_basis s, b.repr_self, Finsupp.single_apply]
  have hL_zero : b.repr (L (VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k) g₀)) r = 0 := by
    rw [hbr_zero, map_zero, map_zero, Finsupp.zero_apply]
  have hexp : VectorField.mlieBracket 𝓘(ℂ, E) (X j) (X k) g₀ =
      ∑ p : Fin n, ∑ q : Fin n,
        (-(f q k g₀ * holoDirDeriv (rightFrameVec b q) (f p j) g₀) • rightFrameVec b p g₀ +
         (f p j g₀ * holoDirDeriv (rightFrameVec b p) (f q k) g₀) • rightFrameVec b q g₀ -
         (f p j g₀ * f q k g₀) •
           ∑ s : Fin n, bracketCoeff b p q s • rightFrameVec b s g₀) := by
    dsimp only [X]
    rw [mlieBracket_sum_left' Finset.univ (fun p g ↦ f p j g • rightFrameVec b p g)
      (fun g ↦ ∑ a, f a k g • rightFrameVec b a g) g₀
      fun p _ ↦ (hf_md p j).smul_section (hV_md p)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mlieBracket_sum_right' Finset.univ (fun g ↦ f p j g • rightFrameVec b p g)
      (fun q g ↦ f q k g • rightFrameVec b q g) g₀
      fun q _ ↦ (hf_md q k).smul_section (hV_md q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have h1 := VectorField.mlieBracket_smul_left (I := 𝓘(ℂ, E))
      (f := f p j) (V := rightFrameVec b p) (W := f q k • rightFrameVec b q)
      (hf_md p j) (hV_md p)
    have h2 := VectorField.mlieBracket_smul_right (I := 𝓘(ℂ, E))
      (f := f q k) (V := rightFrameVec b p) (W := rightFrameVec b q) (hf_md q k) (hV_md q)
    change VectorField.mlieBracket 𝓘(ℂ, E) (f p j • rightFrameVec b p)
      (f q k • rightFrameVec b q) g₀ = _
    rw [h1, h2]
    have hd1 : mvfderiv 𝓘(ℂ, E) (f p j) g₀ ((f q k • rightFrameVec b q) g₀) =
        f q k g₀ * holoDirDeriv (rightFrameVec b q) (f p j) g₀ := by
      change mvfderiv 𝓘(ℂ, E) (f p j) g₀ (f q k g₀ • rightFrameVec b q g₀) = _
      rw [map_smul, smul_eq_mul, holoDirDeriv_eq_mvfderiv (hf_md p j)]
    have hd2 : mvfderiv 𝓘(ℂ, E) (f q k) g₀ (rightFrameVec b p g₀) =
        holoDirDeriv (rightFrameVec b p) (f q k) g₀ :=
      (holoDirDeriv_eq_mvfderiv (hf_md q k)).symm
    rw [hd1, hd2, mlieBracket_rightFrameVec b p q]
    simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg, add_assoc]
  rw [hexp] at hL_zero
  simp only [map_sum, Finsupp.finsetSum_apply] at hL_zero
  have hterm (p q : Fin n) :
      b.repr (L (-(f q k g₀ * holoDirDeriv (rightFrameVec b q) (f p j) g₀) •
          rightFrameVec b p g₀ +
        (f p j g₀ * holoDirDeriv (rightFrameVec b p) (f q k) g₀) • rightFrameVec b q g₀ -
        (f p j g₀ * f q k g₀) • ∑ s : Fin n, bracketCoeff b p q s • rightFrameVec b s g₀)) r =
      (-(f q k g₀ * holoDirDeriv (rightFrameVec b q) (f p j) g₀) * (if p = r then 1 else 0) +
       (f p j g₀ * holoDirDeriv (rightFrameVec b p) (f q k) g₀) * (if q = r then 1 else 0) -
       f p j g₀ * f q k g₀ * bracketCoeff b p q r) := by
    rw [map_sub, map_add, map_smul, map_smul, map_smul, map_sum,
      map_sub, map_add, map_smul, map_smul, map_smul, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hL_single p, hL_single q, rightFrame_repr_sum]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hL_single, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hL_zero
  have hS1 : (∑ p : Fin n, ∑ q : Fin n,
      -(f q k g₀ * holoDirDeriv (rightFrameVec b q) (f p j) g₀) *
        (if p = r then (1 : ℂ) else 0)) =
      - ∑ a : Fin n, rightFrameInvMat b e be z a k *
          holoDirDeriv (rightFrameVec b a) (f r j) g₀ := by
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [f, heg₀]
  have hS2 : (∑ p : Fin n, ∑ q : Fin n,
      f p j g₀ * holoDirDeriv (rightFrameVec b p) (f q k) g₀ *
        (if q = r then (1 : ℂ) else 0)) =
      ∑ a : Fin n, rightFrameInvMat b e be z a j *
        holoDirDeriv (rightFrameVec b a) (f r k) g₀ := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [f, heg₀]
  have hS3 : (∑ p : Fin n, ∑ q : Fin n, f p j g₀ * f q k g₀ * bracketCoeff b p q r) =
      ∑ p : Fin n, ∑ q : Fin n,
        rightFrameInvMat b e be z p j * rightFrameInvMat b e be z q k * bracketCoeff b p q r := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [f, heg₀]
  rw [hS1, hS2, hS3] at hL_zero
  rw [Finset.sum_sub_distrib]
  exact eq_of_sub_eq_zero (by linear_combination hL_zero)

end ChartTorsion

section LieAlgebraRigidity

/-- **Lie algebra rigidity via `NormedSpace.exp` and Liouville's theorem**: without any
connectedness hypothesis on $G$, if a complex Minkowski norm $F_0$ on $E \cong \mathfrak{g}$
satisfies $D(F_0^2)(v)([X, v]) = 0$ for all $X \in \mathfrak{g}$ and
$v \in \mathfrak{g} \setminus \{0\}$, then $\mathfrak{g}$ is Abelian. -/
theorem isLieAbelian_of_ad_deriv_sqNorm_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F₀ : E → ℝ} (hF₀ : ComplexFinsler.IsComplexMinkowskiNorm F₀)
    (hzero : ∀ (X : GroupLieAlgebra 𝓘(ℂ, E) G) (v : E), v ≠ 0 →
      fderiv ℝ (fun u : E ↦ (F₀ u) ^ 2) v
        (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)
          ⁅X, (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm v⁆) = 0) :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E) G) := by
  let 𝔤 := GroupLieAlgebra 𝓘(ℂ, E) G
  let φ : 𝔤 ≃L[ℂ] E := tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  let adC : 𝔤 → (E →L[ℂ] E) := fun Z ↦
    (φ.toLinearMap.comp ((LieAlgebra.ad ℂ 𝔤 Z).comp φ.symm.toLinearMap)).toContinuousLinearMap
  have hadC_apply (Z : 𝔤) (u : E) : adC Z u = φ ⁅Z, φ.symm u⁆ := by
    change φ ((LieAlgebra.ad ℂ 𝔤 Z) (φ.symm u)) = φ ⁅Z, φ.symm u⁆
    rw [LieAlgebra.ad_apply]
  refine ⟨fun X Y ↦ ?_⟩
  let v : E := φ Y
  by_cases hv : v = 0
  · have hY : Y = 0 := φ.injective (hv.trans (map_zero φ).symm)
    rw [hY, lie_zero]
  · have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
    have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hcomp.exists_isMinOn hsphere_ne hF₀.continuous.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, Metric.mem_sphere, dist_self] at hu₀_mem
      exact zero_ne_one hu₀_mem
    have hm_pos : 0 < F₀ u₀ := hF₀.pos hu₀_ne
    have hm_le (u : E) : F₀ u₀ * ‖u‖ ≤ F₀ u := by
      by_cases hu : u = 0
      · subst hu; simp [hF₀.nonneg]
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hw_mem : (‖u‖⁻¹ : ℝ) • u ∈ Metric.sphere (0 : E) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
        have hle : F₀ u₀ ≤ F₀ ((‖u‖⁻¹ : ℝ) • u) := hu₀_min hw_mem
        have hhom : F₀ ((‖u‖⁻¹ : ℝ) • u) = ‖u‖⁻¹ * F₀ u := by
          rw [show (‖u‖⁻¹ : ℝ) • u = ((‖u‖⁻¹ : ℝ) : ℂ) • u from rfl, hF₀.homog,
            Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
        rw [hhom] at hle
        calc F₀ u₀ * ‖u‖ ≤ (‖u‖⁻¹ * F₀ u) * ‖u‖ := mul_le_mul_of_nonneg_right hle hu_pos.le
          _ = F₀ u := by rw [mul_comm (‖u‖⁻¹), mul_assoc, inv_mul_cancel₀ hu_pos.ne', mul_one]
    let f : ℂ → E := fun z ↦ NormedSpace.exp (z • adC X) v
    have hf0 : f 0 = v := by
      change NormedSpace.exp ((0 : ℂ) • adC X) v = v
      rw [zero_smul, NormedSpace.exp_zero]
      rfl
    have hf_hasDeriv (z : ℂ) : HasDerivAt f (adC X (f z)) z := by
      have h1 := (hasDerivAt_exp_smul_const' (adC X) z).clm_apply (hasDerivAt_const z v)
      refine h1.congr_deriv ?_
      rw [map_zero, add_zero, ContinuousLinearMap.mul_def]
      rfl
    have hF_inv (z : ℂ) : F₀ (f z) = F₀ v := by
      let line : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight z
      let γ : ℝ → E := fun s ↦ f (line s)
      have hline_one : line 1 = z := by
        simp [line, ContinuousLinearMap.smulRight_apply]
      have hline_zero : line 0 = 0 := map_zero line
      have hne (s : ℝ) : γ s ≠ 0 := by
        intro h0
        have hcomm : Commute (-(line s) • adC X) (line s • adC X) :=
          ((Commute.refl (adC X)).smul_left (-(line s))).smul_right (line s)
        have hinv :
            (NormedSpace.exp (-(line s) • adC X) * NormedSpace.exp (line s • adC X)) v = v := by
          rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
            NormedSpace.exp_zero]
          rfl
        change NormedSpace.exp (-(line s) • adC X) (γ s) = v at hinv
        rw [h0, map_zero] at hinv
        exact hv hinv.symm
      have hγ_deriv (s : ℝ) : HasDerivAt γ (φ ⁅z • X, φ.symm (γ s)⁆) s := by
        have h1 := ((hf_hasDeriv (line s)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
          (line.hasFDerivAt (x := s)).hasDerivAt
        refine h1.congr_deriv ?_
        simp [hline_one, hadC_apply, γ]
      let g : E → ℝ := fun u ↦ (F₀ u) ^ 2
      have hderiv (s : ℝ) : HasDerivAt (g ∘ γ) 0 s := by
        have hcd : ContDiffAt ℝ ∞ g (γ s) :=
          (hF₀.contDiffOn.contDiffAt (isOpen_ne.mem_nhds (hne s))).pow 2
        have hcomp := (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
        exact hcomp.congr_deriv (hzero (z • X) (γ s) (hne s))
      have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
        (fun s ↦ (hderiv s).deriv) 1 0
      have hsq : (F₀ (f z)) ^ 2 = (F₀ v) ^ 2 := by
        simpa only [Function.comp_apply, g, γ, hline_one, hline_zero, hf0] using hconst
      exact (sq_eq_sq₀ (hF₀.nonneg _) (hF₀.nonneg _)).mp hsq
    have hf_diff : Differentiable ℂ f := fun z ↦ (hf_hasDeriv z).differentiableAt
    have hf_bound : Bornology.IsBounded (Set.range f) := by
      have hsub : Set.range f ⊆ Metric.closedBall (0 : E) (F₀ v / F₀ u₀) := by
        rintro _ ⟨z, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hm_pos, mul_comm]
        exact (hm_le (f z)).trans (hF_inv z).le
      exact Metric.isBounded_closedBall.subset hsub
    have hf_const : f = fun _ ↦ v :=
      funext fun z ↦ (hf_diff.apply_eq_apply_of_bounded hf_bound z 0).trans hf0
    have h0 : HasDerivAt f 0 0 := hf_const.symm ▸ hasDerivAt_const (0 : ℂ) v
    have h1 : HasDerivAt f (adC X v) 0 := hf0 ▸ hf_hasDeriv 0
    have had0 : adC X v = 0 := h1.unique h0
    apply φ.injective
    have hEq : φ ⁅X, Y⁆ = adC X v := by
      rw [hadC_apply]
      exact congrArg (fun u ↦ φ ⁅X, u⁆) (φ.symm_apply_apply Y).symm
    rw [hEq, had0, map_zero]

end LieAlgebraRigidity

section ErrataCounterexampleCX

/-- The standard left-invariant complex Finsler metric `F(z, w) = ‖w‖ / ‖z‖` on `ℂˣ`, induced by
the Euclidean norm on `ℂ`. -/
def stdNormCX : TangentBundle 𝓘(ℂ, ℂ) ℂˣ → ℝ :=
  leftInvariantComplexFinsler (G := ℂˣ)
    (fun v ↦ ‖tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ) v‖)

theorem stdNormCX_def :
    stdNormCX = leftInvariantComplexFinsler (G := ℂˣ)
      (fun v ↦ ‖tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ) v‖) := by
  rfl

@[simp] theorem stdNormCX_apply (p : TangentBundle 𝓘(ℂ, ℂ) ℂˣ) :
    stdNormCX p = leftInvariantComplexFinsler (G := ℂˣ)
      (fun v ↦ ‖tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ) v‖) p := by
  rfl

/-- The standard Euclidean norm on `ℂ` is a complex Minkowski norm. -/
theorem isComplexMinkowskiNorm_norm_complex :
    ComplexFinsler.IsComplexMinkowskiNorm (fun v : ℂ ↦ ‖v‖) := by
  rw [ComplexFinsler.isComplexMinkowskiNorm_iff]
  refine ⟨fun _ ↦ norm_nonneg _, continuous_norm, ?_, fun _ hw ↦ norm_pos_iff.mpr hw,
    fun c w ↦ norm_smul c w, fun w _ ↦ ?_⟩
  · intro x hx
    have hsq : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) x :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    refine ((Real.contDiffAt_sqrt hpos).comp x hsq).contDiffWithinAt.congr
      (fun y _ ↦ (Real.sqrt_sq (norm_nonneg y)).symm) (Real.sqrt_sq (norm_nonneg x)).symm
  · rw [TauCeti.isStrictlyPlurisubharmonicAt_iff]
    intro v hv
    rw [TauCeti.leviForm_norm_sq]
    change 0 < RCLike.re (inner ℂ v v)
    rw [← norm_sq_eq_re_inner]
    exact pow_pos (norm_pos_iff.mpr hv) 2

/-- `stdNormCX` is a left-invariant complex Finsler metric on `ℂˣ`. -/
theorem isLeftInvariantComplexFinsler_stdNormCX : IsLeftInvariantComplexFinsler stdNormCX := by
  rw [stdNormCX_def]
  exact isLeftInvariantComplexFinsler_leftInvariantComplexFinsler (G := ℂˣ)
    isComplexMinkowskiNorm_norm_complex

/-- `stdNormCX` is strongly Kähler on `ℂˣ` (since `dim_ℂ ℂˣ = 1`). -/
theorem isStronglyKahler_stdNormCX : ComplexFinsler.IsStronglyKahler stdNormCX :=
  ComplexFinsler.isStronglyKahler_of_finrank_eq_one (E := ℂ) (M := ℂˣ) (by simp) stdNormCX

/-- `stdNormCX` is weakly Kähler on `ℂˣ`. -/
theorem isWeaklyKahler_stdNormCX : ComplexFinsler.IsWeaklyKahler stdNormCX :=
  isStronglyKahler_stdNormCX.isKahler.isWeaklyKahler

private lemma cx_mfderiv_inv_mul (g : ℂˣ) (v : TangentSpace 𝓘(ℂ, ℂ) g) :
    tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ g⁻¹ * u) g v) =
      (g : ℂ)⁻¹ * tangentSpaceCastModel 𝓘(ℂ, ℂ) g v := by
  have hval_md (u : ℂˣ) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) u :=
    (Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := ∞)).mdifferentiable (by simp) u
  have hmul_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ g⁻¹ * u) g :=
    (contMDiff_mul_left (I := 𝓘(ℂ, ℂ)) (n := ∞) (a := g⁻¹)).mdifferentiable (by simp) g
  have hcomp_eq :
      (Units.val : ℂˣ → ℂ) ∘ (fun u : ℂˣ ↦ g⁻¹ * u) =
        (fun x : ℂ ↦ (g : ℂ)⁻¹ * x) ∘ Units.val :=
    funext fun u ↦ by simp
  have hc1 := mfderiv_comp g (hval_md (g⁻¹ * g)) hmul_md
  have hlin_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ℂ ↦ (g : ℂ)⁻¹ * x) (g : ℂ) :=
    ((contDiff_const.mul (contDiff_id : ContDiff ℂ 1 id)).differentiable
      (by simp)).differentiableAt.mdifferentiableAt
  have hc2 := mfderiv_comp g hlin_md (hval_md g)
  rw [hcomp_eq] at hc1
  have hL := congrArg (fun L : TangentSpace 𝓘(ℂ, ℂ) g →L[ℂ] ℂ ↦ L v) (hc1.symm.trans hc2)
  have hv1 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) (g⁻¹ * g)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ g⁻¹ * u) g v) =
      tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ g⁻¹ * u) g v) := by
    change mvfderiv 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) (g⁻¹ * g)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ g⁻¹ * u) g v) = _
    rw [Units.mvfderiv_val]; rfl
  have hv2 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) g v =
      tangentSpaceCastModel 𝓘(ℂ, ℂ) g v := by
    change mvfderiv 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) g v = _
    rw [Units.mvfderiv_val]; rfl
  have hfd : fderiv ℂ (fun x : ℂ ↦ (g : ℂ)⁻¹ * x) (g : ℂ) =
      (g : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
    rw [show (fun x : ℂ ↦ (g : ℂ)⁻¹ * x) = ⇑((g : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) from
        funext fun _ ↦ (smul_eq_mul _ _).symm, ContinuousLinearMap.fderiv]
  change mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) (g⁻¹ * g)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ g⁻¹ * u) g v) =
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ℂ ↦ (g : ℂ)⁻¹ * x) (g : ℂ)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) g v) at hL
  rw [hv1, hv2, mfderiv_eq_fderiv, hfd] at hL
  change tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ g⁻¹ * u) g v) =
      (g : ℂ)⁻¹ • tangentSpaceCastModel 𝓘(ℂ, ℂ) g v at hL
  exact hL.trans (smul_eq_mul _ _)

private lemma cx_chart_symm_mem_and_deriv {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    let e := chartAt ℂ (1 : ℂˣ)
    z ∈ e.target ∧ ((e.symm z : ℂˣ) : ℂ) = z ∧
      tangentSpaceCastModel 𝓘(ℂ, ℂ) (e.symm z) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z w) = w := by
  intro e
  let u : ℂˣ := Units.mk0 z hz
  have hu_src : u ∈ e.source :=
    (Units.chartAt_source (R := ℂ) (a := (1 : ℂˣ))) ▸ Set.mem_univ u
  have heu : e u = z := Units.chartAt_apply
  have hz_tgt : z ∈ e.target := heu ▸ e.map_source hu_src
  have hsymm : e.symm z = u := by rw [← heu]; exact e.left_inv hu_src
  have hval : ((e.symm z : ℂˣ) : ℂ) = z := by rw [hsymm]; simp [u]
  refine ⟨hz_tgt, hval, ?_⟩
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞) (1 : ℂˣ)
  have hval_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) (e.symm z) :=
    (Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := ∞)).mdifferentiable (by simp) _
  have hinv_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hz_tgt)).mdifferentiableAt (by simp)
  have hev : ((Units.val : ℂˣ → ℂ) ∘ e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz_tgt] with z' hz'
    change ((e.symm z' : ℂˣ) : ℂ) = z'
    rw [← Units.chartAt_apply (R := ℂ) (a := (1 : ℂˣ)) (b := e.symm z'), e.right_inv hz']
  have hcw : mvfderiv 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) (e.symm z)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm z w) = w := by
    have hc := (mfderiv_comp z hval_md hinv_md).symm.trans hev.mfderiv_eq
    rw [mfderiv_id] at hc
    exact DFunLike.congr_fun hc w
  rw [Units.mvfderiv_val] at hcw
  exact hcw

private lemma cx_coordSqNorm_eq (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he z w =
      (w * conj w) * (z * conj z)⁻¹ := by
  obtain ⟨_, hval, hderiv⟩ := cx_chart_symm_mem_and_deriv hz w
  rw [ComplexFinsler.coordSqNorm_apply, ComplexFinsler.tangentHolomorphicChart_symm_apply]
  simp only [stdNormCX_apply, leftInvariantComplexFinsler_apply,
    TauCeti.leftTrivializationInvMap_apply]
  rw [cx_mfderiv_inv_mul, hval, hderiv]
  rw [norm_mul, norm_inv, mul_pow, inv_pow, Complex.mul_conj', Complex.mul_conj']
  push_cast
  ring

private lemma cx_wirtinger_normSq (w : ℂ) :
    TauCeti.wirtingerDeriv (fun w' : ℂ ↦ w' * conj w') w 1 = conj w ∧
      TauCeti.conjWirtingerDeriv (fun w' : ℂ ↦ w' * conj w') w 1 = w := by
  let hcCLM : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  have hfd : HasFDerivAt (fun w' : ℂ ↦ w' * conj w')
      (w • hcCLM + (conj w) • ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id (𝕜 := ℝ) w).mul (hcCLM.hasFDerivAt (x := w))
  have hv1 : fderiv ℝ (fun w' : ℂ ↦ w' * conj w') w 1 = w + conj w := by
    rw [hfd.fderiv]; simp [hcCLM]
  have hvI : fderiv ℝ (fun w' : ℂ ↦ w' * conj w') w Complex.I = Complex.I * (conj w - w) := by
    rw [hfd.fderiv]; simp [hcCLM]; ring
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply]
  simp_rw [smul_eq_mul, mul_one, hv1, hvI]
  constructor
  · calc (2 : ℂ)⁻¹ * (w + conj w - Complex.I * (Complex.I * (conj w - w)))
      _ = (2 : ℂ)⁻¹ * (w + conj w - Complex.I * Complex.I * (conj w - w)) := by ring
      _ = conj w := by rw [Complex.I_mul_I]; ring
  · calc (2 : ℂ)⁻¹ * (w + conj w + Complex.I * (Complex.I * (conj w - w)))
      _ = (2 : ℂ)⁻¹ * (w + conj w + Complex.I * Complex.I * (conj w - w)) := by ring
      _ = w := by rw [Complex.I_mul_I]; ring

private lemma cx_wirtinger_inv_normSq {z : ℂ} (hz : z ≠ 0) :
    TauCeti.wirtingerDeriv (fun z' : ℂ ↦ (z' * conj z')⁻¹) z 1 = -z⁻¹ * (z * conj z)⁻¹ := by
  let hcCLM : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
  have hmul : HasFDerivAt (fun z' : ℂ ↦ z' * conj z')
      (z • hcCLM + (conj z) • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).mul (hcCLM.hasFDerivAt (x := z))
  have hzz : z * conj z ≠ 0 := mul_ne_zero hz (star_ne_zero.mpr hz)
  have hinv := ((hasFDerivAt_inv (𝕜 := ℂ) hzz).restrictScalars ℝ).comp z hmul
  have hv1 : fderiv ℝ (fun z' : ℂ ↦ (z' * conj z')⁻¹) z 1 = -(z + conj z) / (z * conj z) ^ 2 := by
    change fderiv ℝ ((fun x : ℂ ↦ x⁻¹) ∘ fun z' ↦ z' * conj z') z 1 = _
    rw [hinv.fderiv]; simp [hcCLM, smul_eq_mul]; ring
  have hvI : fderiv ℝ (fun z' : ℂ ↦ (z' * conj z')⁻¹) z Complex.I =
      -(Complex.I * (conj z - z)) / (z * conj z) ^ 2 := by
    change fderiv ℝ ((fun x : ℂ ↦ x⁻¹) ∘ fun z' ↦ z' * conj z') z Complex.I = _
    rw [hinv.fderiv]; simp [hcCLM, smul_eq_mul]; ring
  rw [TauCeti.wirtingerDeriv_apply]
  simp_rw [smul_eq_mul, mul_one, hv1, hvI]
  have hI : Complex.I * (-(Complex.I * (conj z - z)) / (z * conj z) ^ 2) =
      (conj z - z) / (z * conj z) ^ 2 := by
    calc Complex.I * (-(Complex.I * (conj z - z)) / (z * conj z) ^ 2)
      _ = -((Complex.I * Complex.I) * (conj z - z)) / (z * conj z) ^ 2 := by ring
      _ = (conj z - z) / (z * conj z) ^ 2 := by rw [Complex.I_mul_I]; ring
  rw [hI]
  field_simp [hz, star_ne_zero.mpr hz]
  ring

private lemma cx_partialW_coordSqNorm
    (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.partialW (Module.Basis.singleton (Fin 1) ℂ) 0
        (ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he) z w =
      conj w * (z * conj z)⁻¹ := by
  have hev : (fun w' : ℂ ↦
      ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he z w') =ᶠ[𝓝 w]
      fun w' : ℂ ↦ (w' * conj w') * (z * conj z)⁻¹ :=
    Filter.Eventually.of_forall fun w' ↦ cx_coordSqNorm_eq he hz w'
  rw [ComplexFinsler.partialW_apply, Module.Basis.singleton_apply, hev.wirtingerDeriv_eq]
  have hdiff : DifferentiableAt ℝ (fun w' : ℂ ↦ w' * conj w') w :=
    differentiableAt_id.mul Complex.conjCLE.differentiableAt
  have hmul := TauCeti.wirtingerDeriv_smul_apply (c := fun _ ↦ (z * conj z)⁻¹)
    (g := fun w' : ℂ ↦ w' * conj w') (differentiableAt_const _) hdiff 1
  have hconst_w : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ (z * conj z)⁻¹) w 1 = 0 := by
    simp
  rw [show (fun w' : ℂ ↦ (w' * conj w') * (z * conj z)⁻¹) =
      fun w' : ℂ ↦ (z * conj z)⁻¹ • (w' * conj w') from funext fun _ ↦ mul_comm _ _]
  rw [hmul, hconst_w, zero_smul, add_zero, smul_eq_mul, (cx_wirtinger_normSq w).1, mul_comm]

private lemma cx_partialWBar_coordSqNorm
    (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.partialWBar (Module.Basis.singleton (Fin 1) ℂ) 0
        (ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he) z w =
      w * (z * conj z)⁻¹ := by
  have hev : (fun w' : ℂ ↦
      ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he z w') =ᶠ[𝓝 w]
      fun w' : ℂ ↦ (w' * conj w') * (z * conj z)⁻¹ :=
    Filter.Eventually.of_forall fun w' ↦ cx_coordSqNorm_eq he hz w'
  rw [ComplexFinsler.partialWBar_apply, Module.Basis.singleton_apply, hev.conjWirtingerDeriv_eq]
  have hdiff : DifferentiableAt ℝ (fun w' : ℂ ↦ w' * conj w') w :=
    differentiableAt_id.mul Complex.conjCLE.differentiableAt
  have hmul := TauCeti.conjWirtingerDeriv_smul_apply (c := fun _ ↦ (z * conj z)⁻¹)
    (g := fun w' : ℂ ↦ w' * conj w') (differentiableAt_const _) hdiff 1
  have hconst_w : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (z * conj z)⁻¹) w 1 = 0 := by
    simp
  rw [show (fun w' : ℂ ↦ (w' * conj w') * (z * conj z)⁻¹) =
      fun w' : ℂ ↦ (z * conj z)⁻¹ • (w' * conj w') from funext fun _ ↦ mul_comm _ _]
  rw [hmul, hconst_w, zero_smul, add_zero, smul_eq_mul, (cx_wirtinger_normSq w).2, mul_comm]

private lemma cx_metricTensor_eq
    (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.metricTensor stdNormCX (chartAt ℂ (1 : ℂˣ)) he
        (Module.Basis.singleton (Fin 1) ℂ) z w 0 0 = (z * conj z)⁻¹ := by
  have hev : (fun w' : ℂ ↦ ComplexFinsler.partialWBar (Module.Basis.singleton (Fin 1) ℂ) 0
      (ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he) z w') =ᶠ[𝓝 w]
      fun w' : ℂ ↦ w' * (z * conj z)⁻¹ :=
    Filter.Eventually.of_forall fun w' ↦ cx_partialWBar_coordSqNorm he hz w'
  rw [ComplexFinsler.metricTensor_apply, ComplexFinsler.partialW_apply,
    Module.Basis.singleton_apply, hev.wirtingerDeriv_eq]
  have hd : DifferentiableAt ℂ (fun w' : ℂ ↦ w' * (z * conj z)⁻¹) w :=
    differentiableAt_id.mul (differentiableAt_const _)
  rw [hd.wirtingerDeriv_eq_fderiv,
    show (fun w' : ℂ ↦ w' * (z * conj z)⁻¹) =
        ⇑((z * conj z)⁻¹ • ContinuousLinearMap.id ℂ ℂ) from funext fun _ ↦ by simp [mul_comm],
    ContinuousLinearMap.fderiv]
  simp

private lemma cx_invMetricTensor_eq
    (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.invMetricTensor stdNormCX (chartAt ℂ (1 : ℂˣ)) he
        (Module.Basis.singleton (Fin 1) ℂ) z w 0 0 = z * conj z := by
  let M := ComplexFinsler.metricTensor stdNormCX (chartAt ℂ (1 : ℂˣ)) he
    (Module.Basis.singleton (Fin 1) ℂ) z w
  have hM : M = Matrix.of (fun _ _ : Fin 1 ↦ (z * conj z)⁻¹) := by
    ext i j; fin_cases i; fin_cases j; exact cx_metricTensor_eq he hz w
  have hmul : M * Matrix.of (fun _ _ : Fin 1 ↦ z * conj z) = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [hM, Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.one_apply_eq]
    field_simp [hz, star_ne_zero.mpr hz]
  rw [ComplexFinsler.invMetricTensor_apply, congrFun (congrFun (Matrix.inv_eq_right_inv hmul) 0) 0]
  rfl

private lemma cx_partialZ_coordSqNorm
    (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.partialZ (Module.Basis.singleton (Fin 1) ℂ) 0
        (ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he) z w =
      -(w * conj w) * z⁻¹ * (z * conj z)⁻¹ := by
  have hev : (fun z' : ℂ ↦
      ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he z' w) =ᶠ[𝓝 z]
      fun z' : ℂ ↦ (w * conj w) * (z' * conj z')⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with z' hz'
    exact cx_coordSqNorm_eq he hz' w
  rw [ComplexFinsler.partialZ_apply, Module.Basis.singleton_apply, hev.wirtingerDeriv_eq]
  have hdiff : DifferentiableAt ℝ (fun z' : ℂ ↦ (z' * conj z')⁻¹) z :=
    (differentiableAt_id.mul Complex.conjCLE.differentiableAt).inv
      (mul_ne_zero hz (star_ne_zero.mpr hz))
  have hsm := TauCeti.wirtingerDeriv_smul_apply (c := fun _ ↦ w * conj w)
    (g := fun z' : ℂ ↦ (z' * conj z')⁻¹) (differentiableAt_const _) hdiff 1
  have hconst_w : TauCeti.wirtingerDeriv (fun _ : ℂ ↦ w * conj w) z 1 = 0 := by
    simp
  change TauCeti.wirtingerDeriv (fun z' : ℂ ↦ (w * conj w) • (z' * conj z')⁻¹) z 1 = _
  rw [hsm, hconst_w, zero_smul, add_zero, smul_eq_mul, cx_wirtinger_inv_normSq hz]
  ring

private lemma cx_nonlinearConn_eq
    (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.nonlinearConn stdNormCX (chartAt ℂ (1 : ℂˣ)) he
        (Module.Basis.singleton (Fin 1) ℂ) z w 0 0 = -w * z⁻¹ := by
  rw [ComplexFinsler.nonlinearConn_apply, Fin.sum_univ_one, cx_invMetricTensor_eq he hz w]
  have hev : (fun w' : ℂ ↦ ComplexFinsler.partialZ (Module.Basis.singleton (Fin 1) ℂ) 0
      (ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he) z w') =ᶠ[𝓝 w]
      fun w' : ℂ ↦ (-z⁻¹ * (z * conj z)⁻¹) * (w' * conj w') := by
    filter_upwards with w'
    rw [cx_partialZ_coordSqNorm he hz w']; ring
  have hwb : ComplexFinsler.partialWBar (Module.Basis.singleton (Fin 1) ℂ) 0
      (ComplexFinsler.partialZ (Module.Basis.singleton (Fin 1) ℂ) 0
        (ComplexFinsler.coordSqNorm stdNormCX (chartAt ℂ (1 : ℂˣ)) he)) z w =
      (-z⁻¹ * (z * conj z)⁻¹) * w := by
    rw [ComplexFinsler.partialWBar_apply, Module.Basis.singleton_apply, hev.conjWirtingerDeriv_eq]
    have hdiff : DifferentiableAt ℝ (fun w' : ℂ ↦ w' * conj w') w :=
      differentiableAt_id.mul Complex.conjCLE.differentiableAt
    have hsm := TauCeti.conjWirtingerDeriv_smul_apply (c := fun _ ↦ -z⁻¹ * (z * conj z)⁻¹)
      (g := fun w' : ℂ ↦ w' * conj w') (differentiableAt_const _) hdiff 1
    have hconst_w : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ -z⁻¹ * (z * conj z)⁻¹) w 1 = 0 := by
      simp
    change TauCeti.conjWirtingerDeriv
      (fun w' : ℂ ↦ (-z⁻¹ * (z * conj z)⁻¹) • (w' * conj w')) w 1 = _
    rw [hsm, hconst_w, zero_smul, add_zero, smul_eq_mul, (cx_wirtinger_normSq w).2]
  rw [hwb]
  field_simp [hz, star_ne_zero.mpr hz]

private lemma cx_chernConnCoeff_eq
    (he : chartAt ℂ (1 : ℂˣ) ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ∞ ℂˣ)
    {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ComplexFinsler.chernConnCoeff stdNormCX (chartAt ℂ (1 : ℂˣ)) he
        (Module.Basis.singleton (Fin 1) ℂ) z w 0 0 0 = -z⁻¹ := by
  have hev : (fun w' : ℂ ↦ ComplexFinsler.nonlinearConn stdNormCX (chartAt ℂ (1 : ℂˣ)) he
      (Module.Basis.singleton (Fin 1) ℂ) z w' 0 0) =ᶠ[𝓝 w] fun w' : ℂ ↦ w' * (-z⁻¹) := by
    filter_upwards with w'
    rw [cx_nonlinearConn_eq he hz w']; ring
  rw [ComplexFinsler.chernConnCoeff_apply, ComplexFinsler.partialW_apply,
    Module.Basis.singleton_apply, hev.wirtingerDeriv_eq]
  have hd : DifferentiableAt ℂ (fun w' : ℂ ↦ w' * (-z⁻¹)) w :=
    differentiableAt_id.mul (differentiableAt_const _)
  rw [hd.wirtingerDeriv_eq_fderiv,
    show (fun w' : ℂ ↦ w' * (-z⁻¹)) =
        ⇑((-z⁻¹) • ContinuousLinearMap.id ℂ ℂ) from funext fun _ ↦ by simp [mul_comm],
    ContinuousLinearMap.fderiv]
  simp

/-- **Errata counterexample (Section 2.3, line 515)**: the literal published formula
$w^k(\Gamma^i_{j;k} - \mathrm{G}_i \Gamma^i_{k;j})\mathrm{G}_i = 0$ fails even for the
strongly Kähler standard left-invariant metric `stdNormCX` ($F(z, w) = \|w\| / \|z\|$) on
$\mathbb{C}^\times$ in `chartAt ℂ (1 : ℂˣ)` at `(z, w) = (1, 2)`, where it evaluates to `4 ≠ 0`. -/
theorem errata_sec23_weaklyKahler_typo_counterexample :
    let e := chartAt ℂ (1 : ℂˣ)
    let he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ∞) (1 : ℂˣ)
    let b := Module.Basis.singleton (Fin 1) ℂ
    ComplexFinsler.IsStronglyKahler stdNormCX ∧
      ComplexFinsler.IsWeaklyKahler stdNormCX ∧
      (1 : ℂ) ∈ e.target ∧ (2 : ℂ) ≠ 0 ∧
      ComplexFinsler.chernConnCoeff stdNormCX e he b 1 2 0 0 0 = -1 ∧
      ComplexFinsler.partialW b 0 (ComplexFinsler.coordSqNorm stdNormCX e he) 1 2 = 2 ∧
      (∑ i : Fin 1, ∑ k : Fin 1, b.repr (2 : ℂ) k *
        (ComplexFinsler.chernConnCoeff stdNormCX e he b 1 2 i 0 k -
          ComplexFinsler.partialW b i (ComplexFinsler.coordSqNorm stdNormCX e he) 1 2 *
          ComplexFinsler.chernConnCoeff stdNormCX e he b 1 2 i k 0) *
        ComplexFinsler.partialW b i (ComplexFinsler.coordSqNorm stdNormCX e he) 1 2) = 4 ∧
      (4 : ℂ) ≠ 0 := by
  intro e he b
  have h1 : (1 : ℂ) ∈ e.target := (cx_chart_symm_mem_and_deriv one_ne_zero (2 : ℂ)).1
  have hG : ComplexFinsler.partialW b 0 (ComplexFinsler.coordSqNorm stdNormCX e he) 1 2 = 2 := by
    rw [cx_partialW_coordSqNorm he one_ne_zero 2]
    apply Complex.ext <;> simp
  have hGam : ComplexFinsler.chernConnCoeff stdNormCX e he b 1 2 0 0 0 = -1 := by
    rw [cx_chernConnCoeff_eq he one_ne_zero 2]
    norm_num
  refine ⟨isStronglyKahler_stdNormCX, isWeaklyKahler_stdNormCX, h1, by norm_num, hGam, hG, ?_,
    by norm_num⟩
  simp only [Fin.sum_univ_one, b, Module.Basis.singleton_repr, hGam, hG]
  norm_num

end ErrataCounterexampleCX

section KahlerEquivalences

/-- **Equation (4.11) torsion difference**:
$\Gamma^i_{j;k} - \Gamma^i_{k;j} = \sum_{r,p,q} C^i_r D^p_j D^q_k c^r_{pq}$. -/
theorem chernConnCoeff_sub_eq_bracketCoeff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (i j k : Fin n) :
    ComplexFinsler.chernConnCoeff F e he be z w i j k -
        ComplexFinsler.chernConnCoeff F e he be z w i k j =
      ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        rightFrameMat b e be z i r * rightFrameInvMat b e be z p j *
          rightFrameInvMat b e be z q k * bracketCoeff b p q r := by
  rw [chernConnCoeff_eq_sum_rightFrame b hF e be he hz hw i j k,
    chernConnCoeff_eq_sum_rightFrame b hF e be he hz hw i k j]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hfactor : ∑ a : Fin n, (rightFrameMat b e be z i r * rightFrameInvMat b e be z a j *
      holoDirDeriv (rightFrameVec b a)
        (fun g ↦ rightFrameInvMat b e be (e g) r k) (e.symm z) -
      rightFrameMat b e be z i r * rightFrameInvMat b e be z a k *
        holoDirDeriv (rightFrameVec b a)
          (fun g ↦ rightFrameInvMat b e be (e g) r j) (e.symm z)) =
      rightFrameMat b e be z i r * ∑ a : Fin n, (rightFrameInvMat b e be z a j *
        holoDirDeriv (rightFrameVec b a)
          (fun g ↦ rightFrameInvMat b e be (e g) r k) (e.symm z) -
        rightFrameInvMat b e be z a k * holoDirDeriv (rightFrameVec b a)
          (fun g ↦ rightFrameInvMat b e be (e g) r j) (e.symm z)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfactor, rightFrameInvMat_torsion b e be he hz j k r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- For a left-invariant complex Finsler metric on a complex Lie group, the Kähler and strongly
Kähler properties are equivalent. -/
theorem isKahler_iff_isStronglyKahler
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F) :
    ComplexFinsler.IsKahler F ↔ ComplexFinsler.IsStronglyKahler F := by
  refine ⟨fun hK ↦ ?_, fun hSK ↦ hSK.isKahler⟩
  rw [ComplexFinsler.isStronglyKahler_iff]
  intro e he n be z w hz hw i j k
  let b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
    be.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearEquiv
  have h1 := chernConnCoeff_eq_sum_rightFrame b hF e be he hz hw i j k
  have h2 := chernConnCoeff_eq_sum_rightFrame b hF e be he hz (be.ne_zero k) i j k
  have h3 := chernConnCoeff_eq_sum_rightFrame b hF e be he hz hw i k j
  have h4 := chernConnCoeff_eq_sum_rightFrame b hF e be he hz (be.ne_zero k) i k j
  have hk := hK e he be hz (be.ne_zero k) i j
  simp only [be.repr_self, Finsupp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
  rw [h1, ← h2, h3, ← h4, hk]

private lemma sum_contract_left {n : ℕ} (A B : Fin n → Fin n → ℂ)
    (hAB : ∀ i k, ∑ j : Fin n, A i j * B j k = if i = k then 1 else 0)
    (f : Fin n → ℂ) (i : Fin n) :
    ∑ j : Fin n, A i j * ∑ k : Fin n, B j k * f k = f i := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (k : Fin n) : (∑ j : Fin n, A i j * (B j k * f k)) =
      (if i = k then 1 else 0) * f k := by
    rw [← hAB i k, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp [hterm]

private lemma sum_contract_right {n : ℕ} (A B : Fin n → Fin n → ℂ)
    (hAB : ∀ i k, ∑ j : Fin n, A i j * B j k = if i = k then 1 else 0)
    (f : Fin n → ℂ) (k : Fin n) :
    ∑ j : Fin n, B j k * ∑ i : Fin n, A i j * f i = f k := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (i : Fin n) : (∑ j : Fin n, B j k * (A i j * f i)) =
      (if i = k then 1 else 0) * f i := by
    rw [← hAB i k, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp [hterm]

/-- A left-invariant complex Finsler metric on a finite-dimensional complex Lie group is strongly
Kähler if and only if the complex Lie algebra of $G$ is Abelian. -/
theorem isStronglyKahler_iff_isLieAbelian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F) :
    ComplexFinsler.IsStronglyKahler F ↔ IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E) G) := by
  constructor
  · intro hSK
    let n : ℕ := Module.finrank ℂ E
    by_cases hn : n = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hn
      have : Subsingleton (GroupLieAlgebra 𝓘(ℂ, E) G) :=
        (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).injective.subsingleton
      exact ⟨fun x y ↦ Subsingleton.elim _ _⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let be := Module.finBasis ℂ E
      let b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
        be.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearEquiv
      let e := chartAt E (1 : G)
      have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G :=
        IsManifold.chart_mem_maximalAtlas (1 : G)
      let z : E := e (1 : G)
      have hz : z ∈ e.target := e.map_source (mem_chart_source E (1 : G))
      let w : E := be ⟨0, hpos⟩
      have hw : w ≠ 0 := be.ne_zero ⟨0, hpos⟩
      let C := rightFrameMat b e be z
      let D := rightFrameInvMat b e be z
      have hDC : ∀ i k, ∑ j : Fin n, D i j * C j k = if i = k then 1 else 0 :=
        rightFrameInvMat_mul_rightFrameMat b e be he hz
      have hbr (a c s : Fin n) : bracketCoeff b a c s = 0 := by
        have h0 (i j k : Fin n) :
            ∑ r : Fin n, C i r * ∑ p : Fin n, D p j * ∑ q : Fin n, D q k *
              bracketCoeff b p q r = 0 := by
          have hsub := hSK e he be hz hw i j k
          rw [chernConnCoeff_sub_eq_bracketCoeff hF b e be he hz hw i j k] at hsub
          rw [← hsub]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
          ring
        have h1 (i j : Fin n) :
            ∑ r : Fin n, C i r * ∑ p : Fin n, D p j * bracketCoeff b p c r = 0 := by
          have hk : ∑ k : Fin n, C k c * (∑ r : Fin n, C i r *
              ∑ p : Fin n, D p j * ∑ q : Fin n, D q k * bracketCoeff b p q r) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [h0 i j k, mul_zero]
          have hswap : (∑ k : Fin n, C k c * (∑ r : Fin n, C i r *
              ∑ p : Fin n, D p j * ∑ q : Fin n, D q k * bracketCoeff b p q r)) =
              ∑ r : Fin n, C i r * ∑ p : Fin n, D p j * bracketCoeff b p c r := by
            have hpush1 : ∀ k : Fin n, C k c * (∑ r : Fin n, C i r *
                ∑ p : Fin n, D p j * ∑ q : Fin n, D q k * bracketCoeff b p q r) =
                ∑ r : Fin n, C i r * ∑ p : Fin n, D p j *
                  (C k c * ∑ q : Fin n, D q k * bracketCoeff b p q r) := fun k ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [← mul_assoc, Finset.mul_sum]
              conv_rhs => rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
            simp_rw [hpush1]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.mul_sum, sum_contract_right D C hDC (fun q ↦ bracketCoeff b p q r) c]
          exact hswap.symm.trans hk
        have h2 (i : Fin n) : ∑ r : Fin n, C i r * bracketCoeff b a c r = 0 := by
          have hj : ∑ j : Fin n, C j a * (∑ r : Fin n, C i r *
              ∑ p : Fin n, D p j * bracketCoeff b p c r) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [h1 i j, mul_zero]
          have hswap : (∑ j : Fin n, C j a * (∑ r : Fin n, C i r *
              ∑ p : Fin n, D p j * bracketCoeff b p c r)) =
              ∑ r : Fin n, C i r * bracketCoeff b a c r := by
            have hpush2 : ∀ j : Fin n, C j a * (∑ r : Fin n, C i r *
                ∑ p : Fin n, D p j * bracketCoeff b p c r) =
                ∑ r : Fin n, C i r *
                  (C j a * ∑ p : Fin n, D p j * bracketCoeff b p c r) := fun j ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
            simp_rw [hpush2]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.mul_sum, sum_contract_right D C hDC (fun p ↦ bracketCoeff b p c r) a]
          exact hswap.symm.trans hj
        have h3 : ∑ i : Fin n, D s i * ∑ r : Fin n, C i r * bracketCoeff b a c r = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [h2 i, mul_zero]
        rwa [sum_contract_left D C hDC (fun r ↦ bracketCoeff b a c r) s] at h3
      let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
      let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
      refine ⟨fun X Y ↦ ?_⟩
      rw [← b.sum_repr X, ← b.sum_repr Y, sum_lie]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [smul_lie, lie_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
      rw [lie_smul, ← sum_bracketCoeff_smul b a c]
      simp [hbr a c]
  · intro hAb
    rw [ComplexFinsler.isStronglyKahler_iff]
    intro e he n be z w hz hw i j k
    let b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
      be.map (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.toLinearEquiv
    rw [chernConnCoeff_sub_eq_bracketCoeff hF b e be he hz hw i j k]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have h0 : ⁅b p, b q⁆ = 0 := @trivial_lie_zero _ _ _ _ hAb (b p) (b q)
    simp [bracketCoeff_apply, h0]

/-- A left-invariant complex Finsler metric on a finite-dimensional complex Lie group is Kähler if
and only if the complex Lie algebra of $G$ is Abelian. -/
theorem isKahler_iff_isLieAbelian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F) :
    ComplexFinsler.IsKahler F ↔ IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E) G) :=
  (isKahler_iff_isStronglyKahler hF).trans (isStronglyKahler_iff_isLieAbelian hF)

/-- **Equation (4.12)**: the weakly Kähler tensor expressed in the right-invariant frame
$\{V_p, v^p, \partial_{v^r}\}$. -/
theorem weaklyKahler_frame_deriv_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))
    (e : OpenPartialHomeomorph G E) (be : Module.Basis (Fin n) ℂ E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G)
    {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) (j : Fin n) :
    ∑ i : Fin n, ∑ k : Fin n, be.repr w k *
        (ComplexFinsler.chernConnCoeff F e he be z w i j k -
          ComplexFinsler.chernConnCoeff F e he be z w i k j) *
        ComplexFinsler.partialW be i (ComplexFinsler.coordSqNorm F e he) z w =
      ∑ p : Fin n, rightFrameInvMat b e be z p j *
        ∑ q : Fin n, ∑ r : Fin n,
          rightFrameCoord b q ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) *
            bracketCoeff b p q r *
            holoDirDeriv (rightFrameVert b r) (fun pt ↦ ((F pt) ^ 2 : ℂ))
              ((ComplexFinsler.tangentHolomorphicChart e he).symm (z, w)) := by
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  have hf := mdifferentiableAt_sqNorm_comp hF (tangentHolomorphicChart_symm_snd_ne_zero e he hz hw)
  have hRV (r : Fin n) :
      holoDirDeriv (rightFrameVert b r) (fun pt ↦ ((F pt) ^ 2 : ℂ)) (Φ.symm (z, w)) =
        ∑ i : Fin n, rightFrameMat b e be z i r *
          ComplexFinsler.partialW be i (ComplexFinsler.coordSqNorm F e he) z w := by
    have h0 := holoDirDeriv_rightFrameVert_eq_sum_partialW b e be he hz w r hf
    simp_rw [Complex.ofReal_pow] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp_rw [ComplexFinsler.coordSqNorm_def, Complex.ofReal_pow]
  have hRC (q : Fin n) :
      rightFrameCoord b q (Φ.symm (z, w)) =
        ∑ k : Fin n, rightFrameInvMat b e be z q k * be.repr w k :=
    rightFrameCoord_symm_eq b e be he hz w q
  let dW (i : Fin n) : ℂ := ComplexFinsler.partialW be i (ComplexFinsler.coordSqNorm F e he) z w
  let wk (k : Fin n) : ℂ := be.repr w k
  let C := rightFrameMat b e be z
  let D := rightFrameInvMat b e be z
  have hinner (i : Fin n) :
      (∑ k : Fin n, wk k * (ComplexFinsler.chernConnCoeff F e he be z w i j k -
          ComplexFinsler.chernConnCoeff F e he be z w i k j) * dW i) =
        ∑ r : Fin n, C i r * dW i * ∑ p : Fin n, D p j *
          ∑ q : Fin n, (∑ k : Fin n, D q k * wk k) * bracketCoeff b p q r := by
    simp_rw [chernConnCoeff_sub_eq_bracketCoeff hF b e be he hz hw i j]
    have hrew (k : Fin n) :
        wk k * (∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          C i r * D p j * D q k * bracketCoeff b p q r) * dW i =
          ∑ r : Fin n, C i r * dW i * ∑ p : Fin n, D p j *
            ∑ q : Fin n, (D q k * wk k) * bracketCoeff b p q r := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [Finset.sum_congr rfl fun k _ ↦ hrew k]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_mul]
  calc ∑ i : Fin n, ∑ k : Fin n, wk k *
        (ComplexFinsler.chernConnCoeff F e he be z w i j k -
          ComplexFinsler.chernConnCoeff F e he be z w i k j) * dW i
    _ = ∑ i : Fin n, ∑ r : Fin n, C i r * dW i * ∑ p : Fin n, D p j *
          ∑ q : Fin n, (∑ k : Fin n, D q k * wk k) * bracketCoeff b p q r :=
        Finset.sum_congr rfl fun i _ ↦ hinner i
    _ = ∑ r : Fin n, (∑ i : Fin n, C i r * dW i) * ∑ p : Fin n, D p j *
          ∑ q : Fin n, (∑ k : Fin n, D q k * wk k) * bracketCoeff b p q r := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ r : Fin n, ∑ p : Fin n, D p j * ∑ q : Fin n,
          (∑ k : Fin n, D q k * wk k) * bracketCoeff b p q r * (∑ i : Fin n, C i r * dW i) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p : Fin n, D p j * ∑ q : Fin n, ∑ r : Fin n,
          (∑ k : Fin n, D q k * wk k) * bracketCoeff b p q r * (∑ i : Fin n, C i r * dW i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.mul_sum]
        exact congrArg (D p j * ·) Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ ↦ congrArg (D p j * ·) ?_
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hRC q, hRV r]

/-- If a left-invariant complex Finsler metric on a finite-dimensional complex Lie group is
weakly Kähler, then the complex Lie algebra of $G$ is Abelian. -/
theorem isWeaklyKahler_imp_isLieAbelian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F)
    (hWK : ComplexFinsler.IsWeaklyKahler F) :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E) G) := by
  let cast := tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)
  let F₀ : E → ℝ := fun u ↦ F ⟨(1 : G), cast.symm u⟩
  have hF₀ : ComplexFinsler.IsComplexMinkowskiNorm F₀ :=
    isComplexMinkowskiNorm_one_of_isLeftInvariant hF
  refine isLieAbelian_of_ad_deriv_sqNorm_zero hF₀ fun X v hv ↦ ?_
  let n : ℕ := Module.finrank ℂ E
  let be := Module.finBasis ℂ E
  let b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G) :=
    be.map cast.symm.toLinearEquiv
  let e := chartAt E (1 : G)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ G :=
    IsManifold.chart_mem_maximalAtlas (1 : G)
  let Φ := ComplexFinsler.tangentHolomorphicChart e he
  let z : E := e (1 : G)
  have hz : z ∈ e.target := e.map_source (mem_chart_source E (1 : G))
  let v_alg : GroupLieAlgebra 𝓘(ℂ, E) G := cast.symm v
  let w : E := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e (1 : G) v_alg
  have hp_src : (⟨(1 : G), v_alg⟩ : TangentBundle 𝓘(ℂ, E) G) ∈ Φ.source := by
    rw [ComplexFinsler.tangentHolomorphicChart_source]
    exact mem_chart_source E (1 : G)
  have hΦ_eq : Φ ⟨(1 : G), v_alg⟩ = (z, w) := rfl
  have hΦ_symm : Φ.symm (z, w) = ⟨(1 : G), v_alg⟩ := by
    rw [← hΦ_eq]; exact Φ.left_inv hp_src
  have hw : w ≠ 0 := by
    intro h0
    have heq : (⟨(1 : G), v_alg⟩ : TangentBundle 𝓘(ℂ, E) G) =
        ⟨e.symm z, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm z 0⟩ := by
      rw [← hΦ_symm, h0]; rfl
    have hsnd := congrArg (fun p : TangentBundle 𝓘(ℂ, E) G ↦
      (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2) heq
    rw [TauCeti.leftTrivializationInvMap_one, TauCeti.leftTrivializationInvMap_def,
      map_zero, map_zero] at hsnd
    have hv0 : v = 0 := by
      calc v = cast (cast.symm v) := (cast.apply_symm_apply v).symm
        _ = cast 0 := congrArg cast hsnd
        _ = 0 := cast.map_zero
    exact hv hv0
  have hwk_j (j : Fin n) : ∑ p : Fin n, rightFrameInvMat b e be z p j *
      ∑ q : Fin n, ∑ r : Fin n,
        rightFrameCoord b q ⟨(1 : G), v_alg⟩ * bracketCoeff b p q r *
          holoDirDeriv (rightFrameVert b r) (fun pt ↦ ((F pt) ^ 2 : ℂ)) ⟨(1 : G), v_alg⟩ = 0 := by
    have h0 := hWK e he be hz hw j
    rwa [weaklyKahler_frame_deriv_eq hF b e be he hz hw j, hΦ_symm] at h0
  have hwk_p (p₀ : Fin n) : ∑ q : Fin n, ∑ r : Fin n,
      rightFrameCoord b q ⟨(1 : G), v_alg⟩ * bracketCoeff b p₀ q r *
        holoDirDeriv (rightFrameVert b r) (fun pt ↦ ((F pt) ^ 2 : ℂ)) ⟨(1 : G), v_alg⟩ = 0 := by
    let term : Fin n → ℂ := fun p ↦ ∑ q : Fin n, ∑ r : Fin n,
      rightFrameCoord b q ⟨(1 : G), v_alg⟩ * bracketCoeff b p q r *
        holoDirDeriv (rightFrameVert b r) (fun pt ↦ ((F pt) ^ 2 : ℂ)) ⟨(1 : G), v_alg⟩
    have hsum : ∑ j : Fin n, rightFrameMat b e be z j p₀ *
        ∑ p : Fin n, rightFrameInvMat b e be z p j * term p = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hwk_j j, mul_zero]
    change term p₀ = 0
    rw [← sum_contract_right (rightFrameInvMat b e be z) (rightFrameMat b e be z)
      (rightFrameInvMat_mul_rightFrameMat b e be he hz) term p₀]
    exact hsum
  have hrc_one (q : Fin n) : rightFrameCoord b q ⟨(1 : G), v_alg⟩ = b.repr v_alg q := by
    rw [rightFrameCoord_apply]
    have hm : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * (1 : G)⁻¹) (1 : G) v_alg = v_alg := by
      have hcomp : HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E) (fun g : G ↦ g * (1 : G)⁻¹) (1 : G)
          (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, E) (1 : G))) :=
        (hasMFDerivAt_id (I := 𝓘(ℂ, E)) (M := G) (1 : G)).congr_of_eventuallyEq_abuse
          (Filter.Eventually.of_forall fun g : G ↦ by simp)
      exact DFunLike.congr_fun hcomp.mfderiv v_alg
    exact congrArg (fun x ↦ b.repr x q) hm
  have hrv_eq_lv (r : Fin n) :
      rightFrameVert b r ⟨(1 : G), v_alg⟩ = leftFrameVert b r ⟨(1 : G), v_alg⟩ := by
    apply (tangentSpaceCastModel 𝓘(ℂ, E).tangent
      (⟨(1 : G), v_alg⟩ : TangentBundle 𝓘(ℂ, E) G)).injective
    rw [rightFrameVert_apply, leftFrameVert_apply, Manifold.verticalLiftComplex_apply,
      Manifold.verticalLiftComplex_apply]
    refine Prod.ext rfl ?_
    change (rightFrameVec b r (1 : G) : E) = (leftFrameVec b r (1 : G) : E)
    rw [rightFrameVec_apply, leftFrameVec_apply, mulRightInvariantVectorField_apply,
      GroupLieAlgebra.mulInvariantVectorField_apply]
    have hidR : (fun g : G ↦ g * (1 : G)) = id := funext fun g ↦ mul_one g
    have hidL : (fun g : G ↦ (1 : G) * g) = id := funext fun g ↦ one_mul g
    rw [hidR, hidL, mfderiv_id]
  let g : E → ℂ := fun u ↦ (((F₀ u) ^ 2 : ℝ) : ℂ)
  have hderiv_r (r : Fin n) :
      holoDirDeriv (rightFrameVert b r) (fun pt ↦ ((F pt) ^ 2 : ℂ)) ⟨(1 : G), v_alg⟩ =
        TauCeti.wirtingerDeriv g v (be r) := by
    have hcongr :
        holoDirDeriv (rightFrameVert b r) (fun pt ↦ ((F pt) ^ 2 : ℂ)) ⟨(1 : G), v_alg⟩ =
          holoDirDeriv (leftFrameVert b r) (fun pt ↦ (((F pt) ^ 2 : ℝ) : ℂ))
            ⟨(1 : G), v_alg⟩ := by
      simp_rw [Complex.ofReal_pow, holoDirDeriv_apply, hrv_eq_lv r]
    have hv_alg_ne : (⟨(1 : G), v_alg⟩ : TangentBundle 𝓘(ℂ, E) G).2 ≠ 0 :=
      fun h0 ↦ hv (by simpa [v_alg] using congrArg cast h0)
    rw [hcongr, holoDirDeriv_leftFrameVert_frameSqNorm b hF r hv_alg_ne]
    let T : (Fin n → ℂ) →L[ℂ] E := be.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hframe : frameSqNorm F b 1 = g ∘ T := funext fun u' ↦ by
      simp only [Function.comp_def, g, F₀, frameSqNorm_apply, T]
      rw [TauCeti.leftTrivializationMap_one]
      congr 2; refine congrArg (fun x ↦ F ⟨(1 : G), x⟩) (cast.injective ?_)
      rw [cast.apply_symm_apply]
      change cast (∑ i : Fin n, u' i • b i) = be.equivFun.symm u'
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul]; change u' i • cast (b i) = u' i • be i; simp [b]
    have hu_eq : (fun r' ↦ leftFrameCoord b r' ⟨(1 : G), v_alg⟩) = fun r' ↦ b.repr v_alg r' := by
      ext r'; rw [leftFrameCoord_apply, TauCeti.leftTrivializationInvMap_one]
    have hTu : T (fun r' ↦ leftFrameCoord b r' ⟨(1 : G), v_alg⟩) = v := by
      rw [hu_eq]
      change be.equivFun.symm (b.repr v_alg) = v
      rw [Module.Basis.equivFun_symm_apply]
      apply cast.symm.injective
      rw [map_sum]
      change ∑ i : Fin n, b.repr v_alg i • cast.symm (be i) = v_alg
      simpa [b] using b.sum_repr v_alg
    have hg_diff : DifferentiableAt ℝ g v := by
      have hcd : ContDiffAt ℝ ∞ F₀ v := hF₀.contDiffOn.contDiffAt (isOpen_ne.mem_nhds hv)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hcd.pow 2)).differentiableAt (by simp)
    rw [ComplexFinsler.partialW_apply, Pi.basisFun_apply]
    change TauCeti.wirtingerDeriv (frameSqNorm F b 1)
      (fun r' ↦ leftFrameCoord b r' ⟨(1 : G), v_alg⟩) (Pi.single r (1 : ℂ)) = _
    rw [hframe, ComplexFinsler.wirtingerDeriv_comp_holomorphic (hTu ▸ hg_diff) T.differentiableAt,
      T.fderiv, hTu]
    congr 1
    change be.equivFun.symm (Pi.single r (1 : ℂ)) = be r
    rw [Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply]
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have hwirt_b (p₀ : Fin n) : TauCeti.wirtingerDeriv g v (cast ⁅b p₀, v_alg⁆) = 0 := by
    have hsum := hwk_p p₀
    simp_rw [hrc_one, hderiv_r] at hsum
    have hlin : ∑ q : Fin n, ∑ r : Fin n,
        b.repr v_alg q * bracketCoeff b p₀ q r * TauCeti.wirtingerDeriv g v (be r) =
        TauCeti.wirtingerDeriv g v (cast ⁅b p₀, v_alg⁆) := by
      calc ∑ q : Fin n, ∑ r : Fin n,
            b.repr v_alg q * bracketCoeff b p₀ q r * TauCeti.wirtingerDeriv g v (be r)
        _ = ∑ q : Fin n, ∑ r : Fin n,
              TauCeti.wirtingerDeriv g v ((b.repr v_alg q * bracketCoeff b p₀ q r) • be r) := by
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [map_smul, smul_eq_mul]
        _ = TauCeti.wirtingerDeriv g v
              (∑ q : Fin n, ∑ r : Fin n, (b.repr v_alg q * bracketCoeff b p₀ q r) • be r) := by
            simp_rw [← map_sum]
        _ = TauCeti.wirtingerDeriv g v (cast ⁅b p₀, v_alg⁆) := by
            congr 1
            nth_rw 2 [← b.sum_repr v_alg]
            rw [lie_sum, map_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [lie_smul, ← sum_bracketCoeff_smul b p₀ q, Finset.smul_sum, map_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [map_smul, map_smul, smul_smul]; rfl
    exact hlin.symm.trans hsum
  have hwirt_X : TauCeti.wirtingerDeriv g v (cast ⁅X, v_alg⁆) = 0 := by
    nth_rw 1 [← b.sum_repr X]
    rw [sum_lie, map_sum, map_sum]
    refine Finset.sum_eq_zero fun p₀ _ ↦ ?_
    rw [smul_lie, map_smul, map_smul, hwirt_b p₀, smul_zero]
  let u_dir : E := cast ⁅X, v_alg⁆
  have hf_diff : DifferentiableAt ℝ (fun u : E ↦ (F₀ u) ^ 2) v :=
    ((hF₀.contDiffOn.contDiffAt (isOpen_ne.mem_nhds hv)).pow 2).differentiableAt (by simp)
  have hg_fd (d : E) :
      fderiv ℝ g v d = ((fderiv ℝ (fun u : E ↦ (F₀ u) ^ 2) v d : ℝ) : ℂ) := by
    have hg_eq : g = Complex.ofRealCLM ∘ (fun u : E ↦ (F₀ u) ^ 2) := rfl
    rw [hg_eq, fderiv_comp v Complex.ofRealCLM.differentiableAt hf_diff,
      Complex.ofRealCLM.fderiv]
    rfl
  have hwirt_X' : (2 : ℂ)⁻¹ *
      (fderiv ℝ g v u_dir - Complex.I * fderiv ℝ g v (Complex.I • u_dir)) = 0 := by
    simpa [TauCeti.wirtingerDeriv_apply, smul_eq_mul] using hwirt_X
  have h2 := congrArg (fun z : ℂ ↦ (2 * z).re) hwirt_X'
  rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul, mul_zero, Complex.zero_re] at h2
  rw [hg_fd u_dir, hg_fd (Complex.I • u_dir), Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at h2
  linarith

/-- A left-invariant complex Finsler metric on a finite-dimensional complex Lie group is weakly
Kähler if and only if the complex Lie algebra of $G$ is Abelian. -/
theorem isWeaklyKahler_iff_isLieAbelian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F) :
    ComplexFinsler.IsWeaklyKahler F ↔ IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E) G) :=
  ⟨isWeaklyKahler_imp_isLieAbelian hF,
    fun hAb ↦ ((isKahler_iff_isLieAbelian hF).mpr hAb).isWeaklyKahler⟩

/-- **Theorem 1.3 (`\label{main-thm-2}`)**: for a left-invariant complex Finsler metric $F$ on a
finite-dimensional complex Lie group $G$, the strongly Kähler, Kähler, and weakly Kähler
properties are all equivalent, and hold if and only if the complex Lie algebra $\mathfrak{g}$
of $G$ is Abelian. -/
theorem kahler_equivalences_of_isLeftInvariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {F : TangentBundle 𝓘(ℂ, E) G → ℝ} (hF : IsLeftInvariantComplexFinsler F) :
    (ComplexFinsler.IsStronglyKahler F ↔ ComplexFinsler.IsKahler F) ∧
      (ComplexFinsler.IsKahler F ↔ ComplexFinsler.IsWeaklyKahler F) ∧
      (ComplexFinsler.IsKahler F ↔ IsLieAbelian (GroupLieAlgebra 𝓘(ℂ, E) G)) :=
  ⟨(isKahler_iff_isStronglyKahler hF).symm,
    (isKahler_iff_isLieAbelian hF).trans (isWeaklyKahler_iff_isLieAbelian hF).symm,
    isKahler_iff_isLieAbelian hF⟩

end KahlerEquivalences

end Papers.arxiv_2512_19353

end
