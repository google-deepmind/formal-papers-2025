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
public import PaperLib.Geometry.Manifold.HolomorphicCompleteLift

import PaperLib.Geometry.Manifold.RealCompleteLift
import PaperLib.Geometry.Manifold.TangentJet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.RestrictScalars
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Invariant Frame Calculus and Lemma 3.4(4)–(6) for `arXiv:2512.19353`

Formalization of the remaining results of Section 3.2 of `arXiv:2512.19353` inside
`namespace Papers.arxiv_2512_19353`:
- Holomorphicity of the vertical frame vector fields `leftFrameVert` and `rightFrameVert`.
- General left-invariant annihilation `holoDirDeriv (Manifold.completeLift V) f p = 0` for
  right-invariant `V` and left-invariant `f`, plus projection formulas for vertical and complete
  lifts along `Bundle.TotalSpace.proj`.
- Directional derivatives of the invariant fiber coordinates `u^i` and `v^i` along vertical and
  complete lifts (Lemma 3.4(5)), frame transitions between `\widetilde{U}_i` and `\widetilde{V}_i`
  (Lemma 3.4(4)), and Lie brackets `[\widetilde{U}_i, \partial_{u^j}]`,
  `[\widetilde{U}_i, \partial_{v^j}]`, `[\widetilde{V}_i, \partial_{u^j}]`,
  `[\widetilde{V}_i, \partial_{v^j}]`, and `[\partial_{u^i}, \partial_{u^j}]` /
  `[\partial_{v^i}, \partial_{v^j}]` (Lemma 3.4(6)).

All declarations in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Bundle Complex Filter Function Manifold Set TauCeti Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2512_19353

section GeneralLifts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]

private lemma real_mfderiv_of_eq {f : G → G} {g : G}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f 1) (hfg : f 1 = g)
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    (tangentSpaceCastModel 𝓘(ℝ, E) g).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) g (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f 1 v)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f 1
        ((tangentSpaceCastModel 𝓘(ℝ, E) 1).symm (tangentSpaceCastModel 𝓘(ℂ, E) 1 v)) := by
  subst hfg; simpa only [TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv_apply,
    AddEquiv.apply_symm_apply] using hf.mfderiv_restrictScalarsSelf_apply ℝ
    ((RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E) (1 : G))).symm v)

private lemma realVectorField_mulRightInvariantVectorField [LieGroup 𝓘(ℂ, E) ∞ G]
    (v : GroupLieAlgebra 𝓘(ℂ, E) G) :
    Manifold.realVectorField (mulRightInvariantVectorField (I := 𝓘(ℂ, E)) (G := G) v) =
      mulRightInvariantVectorField (I := 𝓘(ℝ, E)) (G := G)
        ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).symm
          (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) v)) := funext fun g ↦ by
  rw [Manifold.realVectorField_apply, mulRightInvariantVectorField_apply,
    mulRightInvariantVectorField_apply]
  exact real_mfderiv_of_eq ((contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := g)).mdifferentiable
    (by simp) 1) (one_mul g) v

private lemma mvfderiv_eq_of_curveVelocity_eq {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {F' : M' → ℂ} {γ : ℝ → M'} {q : M'} {v : TangentSpace I' q}
    (h0 : γ 0 = q) (hF' : MDifferentiableAt I' 𝓘(ℝ, ℂ) F' q)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I' γ 0)
    (hc : F' ∘ γ = fun _ ↦ F' q) (hv : tangentSpaceCastModel I' (γ 0)
      (TauCeti.Manifold.curveVelocity I' γ 0) = tangentSpaceCastModel I' q v) :
    mvfderiv I' F' q v = 0 := by
  subst h0
  have h1 :=
    TauCeti.Manifold.hasDerivAt_comp_curve hF' (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  rw [(tangentSpaceCastModel I' (γ 0)).injective hv] at h1
  exact h1.unique (hc.symm ▸ hasDerivAt_const 0 (F' (γ 0)))

private lemma completeLiftReal_curve_deriv [CompleteSpace E] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
    {WR : ∀ x : G, TangentSpace 𝓘(ℝ, E) x} (hWR_inf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y ↦ (⟨y, WR y⟩ : TangentBundle 𝓘(ℝ, E) G)))
    (hWR_eq : WR = mulRightInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (WR 1))
    (q : TangentBundle 𝓘(ℝ, E) G) :
    ∃ γR : ℝ → TangentBundle 𝓘(ℝ, E) G, γR 0 = q ∧ MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent γR 0 ∧
      (∀ u : ℝ, ∃ g : G, γR u = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) q) ∧ tangentSpaceCastModel
        𝓘(ℝ, E).tangent (γR 0) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, E).tangent γR 0) =
        Manifold.completeLiftReal WR q := by
  have _ : ContinuousMul G := ⟨(contMDiff_mul 𝓘(ℝ, E) ∞).continuous⟩
  obtain ⟨c, hc0, hc_smooth, hc_vel⟩ := TauCeti.Manifold.exists_contMDiffAt_curveVelocity_eq
    (I := 𝓘(ℝ, E)) (n := ∞) (by simp) (1 : G) (WR 1) 0
  let γR : ℝ → TangentBundle 𝓘(ℝ, E) G := fun u ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (c u * ·) q
  have hγR_smooth : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent ∞ γR 0 :=
    ((contMDiff_tangentMap_mul_prod (I := 𝓘(ℝ, E)) (G := G) (m := ∞) (n := ∞)
      (by simp)).contMDiffAt.comp 0 (((contMDiff_tangentBundle_mk_zero (I := 𝓘(ℝ, E)) (M := G)
        (n := ∞) contMDiff_id).contMDiffAt.comp 0 hc_smooth).prodMk
        (contMDiffAt_const (c := q)))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
          by simp only [Function.comp_def, tangentMap_mul_prod_apply, map_zero, zero_add, γR]; rfl)
  let x₀ : G := q.1; let v₀ : E := q.2; let e := extChartAt 𝓘(ℝ, E) x₀
  let eT := extChartAt 𝓘(ℝ, E).tangent q; let Ψ : ℝ × E → E := fun tz ↦ e (c tz.1 * e.symm tz.2)
  have hes : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e x₀) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀).contMDiffAt
      (extChartAt_target_mem_nhds x₀)
  have hΨ_cd : ContDiffAt ℝ (minSmoothness ℝ 2) Ψ ((0 : ℝ), e x₀) := by
    have hmul := (contMDiff_mul 𝓘(ℝ, E) ∞).contMDiffAt.comp ((0 : ℝ), e x₀)
      ((hc_smooth.comp ((0 : ℝ), e x₀) contMDiffAt_fst).prodMk
        (hes.comp ((0 : ℝ), e x₀) contMDiffAt_snd))
    have he_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (c 0 * e.symm (e x₀)) := by
      rw [hc0, extChartAt_to_inv, one_mul]; exact contMDiffAt_extChartAt
    have hid : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ id ((0 : ℝ), e x₀) :=
      (contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst ((0 : ℝ), e x₀)).contMDiffAt.prodMk
        (contDiffAt_snd : ContDiffAt ℝ ∞ Prod.snd ((0 : ℝ), e x₀)).contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp (g := Ψ) (f := id) ((0 : ℝ), e x₀)
      (he_at.comp ((0 : ℝ), e x₀) hmul) hid)).of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hvel : ∀ᶠ z in 𝓝 (e x₀),
      HasDerivAt (fun u ↦ Ψ (u, z)) (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm WR z) 0 := by
    let vel := TauCeti.Manifold.curveVelocity 𝓘(ℝ, E) c 0
    have hc_mf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight vel) :=
      TauCeti.Manifold.hasMFDerivAt_curveVelocity (hc_smooth.mdifferentiableAt (by simp))
    have hvel_mf : ∀ᶠ x in 𝓝 x₀, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u ↦ c u * x) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (WR (c 0 * x))) := Filter.Eventually.of_forall fun x ↦ by
      have hRx := ((contMDiff_mul_right (I := 𝓘(ℝ, E)) (n := ∞) (a := x)).mdifferentiable
        (by simp) (c 0)).hasMFDerivAt
      have hWRx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x) (c 0) vel = WR (c 0 * x) := by
        rw [hc0, one_mul]; dsimp only [vel]; rw [hc_vel]
        conv_rhs => rw [hWR_eq, mulRightInvariantVectorField_apply]
        rfl
      have hcomp : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x) (c 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight vel) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (WR (c 0 * x)) :=
        ContinuousLinearMap.ext fun _ ↦ by simp [hWRx]
      exact (hRx.comp 0 hc_mf).congr_mfderiv hcomp
    simpa only [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] using
      TauCeti.eventually_hasDerivAt_extChartAt_family (I := 𝓘(ℝ, E))
        (Filter.Eventually.of_forall fun x ↦ by simp [hc0]) hvel_mf
  have heT_ev : (eT ∘ γR) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ (Ψ (u, e x₀), fderiv ℝ (fun z ↦ Ψ (u, z)) (e x₀) v₀) := by
    have hmem : ∀ᶠ u in 𝓝 (0 : ℝ), c u * x₀ ∈ (chartAt E x₀).source :=
      (hc_smooth.continuousAt.mul continuousAt_const).eventually
        ((chartAt E x₀).open_source.mem_nhds
          (by dsimp; rw [hc0, one_mul]; exact mem_chart_source E x₀))
    filter_upwards [hmem] with u hu
    refine Prod.ext (by simp [eT, γR, Ψ, e, x₀, tangentMap_proj]) ?_
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ (γR u)).2 = _
    rw [TangentBundle.trivializationAt_apply_tangentCoordChange]
    have hmul_u : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c u * ·) x₀ :=
      (contMDiff_mul_left (I := 𝓘(ℝ, E)) (n := ∞) (a := c u)).mdifferentiableAt (by simp)
    have hΨ_diff : DifferentiableAt ℝ (fun z ↦ Ψ (u, z)) (e x₀) :=
      ((by rw [extChartAt_to_inv]; exact mdifferentiableAt_extChartAt hu :
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (c u * e.symm (e x₀))).comp (e x₀)
          (hmul_u.comp_of_eq (e x₀) (hes.mdifferentiableAt (by simp))
            (extChartAt_to_inv x₀))).differentiableAt
    have he_nhds : e.source ∈ 𝓝 x₀ :=
      (isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)
    have hev_u : (e ∘ (c u * ·)) =ᶠ[𝓝 x₀] (fun z ↦ Ψ (u, z)) ∘ e := by
      filter_upwards [he_nhds] with y hy; simp [Ψ, e.left_inv hy]
    change (tangentCoordChange 𝓘(ℝ, E) (γR u).1 x₀ (γR u).1 (γR u).2 : E) = _
    rw [show (γR u).1 = c u * x₀ from rfl, ← mfderiv_chartAt_eq_tangentCoordChange hu]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (c u * x₀)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c u * ·) x₀ q.2) : E) = _
    rw [← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp x₀ (mdifferentiableAt_extChartAt hu) hmul_u, hev_u.mfderiv_eq,
      mfderiv_comp x₀ hΨ_diff.mdifferentiableAt
        (mdifferentiableAt_extChartAt (mem_chart_source E x₀)), ContinuousLinearMap.comp_apply,
      TauCeti.mfderiv_extChartAt_eq_id x₀]
    simp [mfderiv_eq_fderiv]; rfl
  have hprod : HasDerivAt (eT ∘ γR) (Manifold.completeLiftReal WR q : E × E) 0 := by
    have hslice := (hΨ_cd.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt hvel).clm_apply
      (hasDerivAt_const 0 v₀)
    simp only [map_zero, add_zero] at hslice
    have hW0 : (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm WR (e x₀) : E) = WR x₀ := by
      simpa only [ModelWithCorners.range_eq_univ, VectorField.mpullbackWithin_univ] using
        VectorField.mpullbackWithin_extChartAt_symm_self (I := 𝓘(ℝ, E)) WR x₀
    rw [Manifold.completeLiftReal_apply (hWR_inf.of_le (by simp)) q, ← hW0]
    exact HasDerivAt.congr_of_eventuallyEq (hvel.self_of_nhds.prodMk hslice) heT_ev
  have hγR_0 : γR 0 = q := by
    dsimp only [γR]
    rw [show ((c 0) * · : G → G) = id from funext fun x ↦ by simp [hc0], tangentMap_id]; rfl
  refine ⟨γR, hγR_0, hγR_smooth.mdifferentiableAt (by simp), fun u ↦ ⟨c u, rfl⟩, ?_⟩
  have hmd := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγR_smooth.mdifferentiableAt (by simp)))
  rw [show extChartAt 𝓘(ℝ, E).tangent (γR 0) ∘ γR = eT ∘ γR from by dsimp [eT]; rw [hγR_0]] at hmd
  exact hmd.unique hprod

private lemma mvfderiv_completeLift_eq_zero_of_isLeftInvariant [FiniteDimensional ℂ E]
    [LieGroup 𝓘(ℂ, E) ∞ G] {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    {p : TangentBundle 𝓘(ℂ, E) G}
    (hf_md : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f p)
    (hf_inv : ∀ (g : G) (q : TangentBundle 𝓘(ℂ, E) G),
      f (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (g * ·) q) = f q)
    {W : ∀ x : G, TangentSpace 𝓘(ℂ, E) x} (hW : IsRightInvariantVectorField W) :
    mvfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) f p
      ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
        (tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift W p))) = 0 := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  let WR := Manifold.realVectorField W
  have hWR_eq : WR = mulRightInvariantVectorField (I := 𝓘(ℝ, E)) (G := G) (WR 1) := by
    dsimp only [WR]; rw [(isRightInvariantVectorField_iff_eq_mulRightInvariant W).mp hW,
      Manifold.realVectorField_apply, mulRightInvariantVectorField_one]
    exact realVectorField_mulRightInvariantVectorField (W 1)
  let Φ := TangentBundle.restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) G
  let q : TangentBundle 𝓘(ℝ, E) G := Φ p
  obtain ⟨γR, hγR_0, hγR_md, hγR_left, hvel_γR⟩ := completeLiftReal_curve_deriv
    (Manifold.contMDiff_realVectorField (contMDiff_of_isRightInvariantVectorField hW)) hWR_eq q
  let F_R : TangentBundle 𝓘(ℝ, E) G → ℂ := fun r ↦ f (Φ.symm r)
  have hΦ_d : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (TangentBundle.contMDiff_restrictScalarsHomeomorph ℝ (𝕜' := ℂ) (E := E) G ∞).mdifferentiable
        (by simp) p
  have hΦs_d : MDifferentiableAt 𝓘(ℝ, E).tangent (𝓘(ℂ, E).tangent.restrictScalars ℝ) Φ.symm q := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (TangentBundle.contMDiff_restrictScalarsHomeomorph_symm ℝ (𝕜' := ℂ) (E := E) G ∞
        ).mdifferentiable (by simp) q
  have hFR_md : MDifferentiableAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℂ) F_R q :=
    hf_md.comp_of_eq q hΦs_d (Φ.symm_apply_apply p)
  have hconst_R : F_R ∘ γR = fun _ ↦ F_R q := funext fun u ↦ by
    obtain ⟨g, hg⟩ := hγR_left u
    have htm := TangentBundle.restrictScalarsHomeomorph_tangentMap ℝ p
      ((contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ∞) (a := g)).mdifferentiable (by simp) p.1)
    dsimp only [Function.comp_apply, F_R, q]
    rw [hg, ← htm, Φ.symm_apply_apply, Φ.symm_apply_apply, hf_inv g p]
  have hd_FR := mvfderiv_eq_of_curveVelocity_eq hγR_0 hFR_md hγR_md hconst_R hvel_γR
  rw [show f = F_R ∘ Φ from funext fun r ↦ by simp [F_R],
    mvfderiv_comp p (by simpa only [q] using hFR_md) hΦ_d, ContinuousLinearMap.comp_apply]
  have hev_chart : (extChartAt 𝓘(ℝ, E).tangent q ∘ Φ ∘
      (extChartAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm) =ᶠ[𝓝 (extChartAt
        (𝓘(ℂ, E).tangent.restrictScalars ℝ) p p)] id := by
    rw [ModelWithCorners.extChartAt_restrictScalars ℝ 𝓘(ℂ, E).tangent p]
    let eC := extChartAt 𝓘(ℂ, E).tangent p
    have ht : eC.target ∈ 𝓝 (eC p) := extChartAt_target_mem_nhds p
    filter_upwards [ht] with a ha
    have hr1 : (eC.symm a).1 ∈ (chartAt E p.1).source := by
      rw [← TangentBundle.mem_chart_source_iff, ← extChartAt_source (I := 𝓘(ℂ, E).tangent)]
      exact eC.map_target ha
    refine Prod.ext ?_ ?_
    · change extChartAt 𝓘(ℝ, E) q.1 (Φ (eC.symm a)).1 = a.1; dsimp only [q]
      rw [TangentBundle.restrictScalarsHomeomorph_proj,
        TangentBundle.restrictScalarsHomeomorph_proj]
      exact congrArg Prod.fst (eC.right_inv ha)
    · change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q.1 (Φ (eC.symm a))).2 = a.2; dsimp only [q]
      rw [TangentBundle.restrictScalarsHomeomorph_proj,
        TangentBundle.trivializationAt_restrictScalarsHomeomorph ℝ G p.1 (eC.symm a) hr1]
      exact congrArg Prod.snd (eC.right_inv ha)
  have hmf_Φ : (mfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p : E × E → E × E) =
      id := by
    have h := hΦ_d.mfderiv
    simp only [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ] at h
    change mfderiv _ _ Φ p = fderiv ℝ (extChartAt 𝓘(ℝ, E).tangent (Φ p) ∘ Φ ∘
      (extChartAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm) _ at h
    rw [h, hev_chart.fderiv_eq, fderiv_id]; rfl
  have hvec : mfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p
      ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
        (tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift W p))) =
      Manifold.completeLiftReal WR q := by
    change @Eq (E × E) _ _
    rw [show (mfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, E).tangent Φ p
        ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
          (tangentSpaceCastModel 𝓘(ℂ, E).tangent p (Manifold.completeLift W p))) : E × E) =
        (Manifold.completeLift W p : E × E) from by rw [hmf_Φ]; rfl]
    exact Manifold.completeLift_eq_completeLiftReal W p
  rw [hvec]; exact hd_FR

/-- **Left-invariant annihilation**: for a right-invariant $(1,0)$-vector field $V$ on $G$ and a
left-invariant function $f : T^{1,0}G \to \mathbb{C}$, $\widetilde{V}(f) = 0$. -/
theorem holoDirDeriv_completeLift_eq_zero_of_isLeftInvariant [FiniteDimensional ℂ E]
    [LieGroup 𝓘(ℂ, E) ∞ G] {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g}
    (hV : IsRightInvariantVectorField V) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    {p : TangentBundle 𝓘(ℂ, E) G}
    (hf_md : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ) f p)
    (hf_inv : ∀ (g : G) (q : TangentBundle 𝓘(ℂ, E) G),
      f (tangentMap 𝓘(ℂ, E) 𝓘(ℂ, E) (g * ·) q) = f q) :
    holoDirDeriv (Manifold.completeLift V) f p = 0 := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  have hsm :=
    (Manifold.completeLift_smul Complex.I (contMDiff_of_isRightInvariantVectorField hV) p).symm
  rw [holoDirDeriv_apply, mvfderiv_completeLift_eq_zero_of_isLeftInvariant hf_md hf_inv hV, hsm,
    mvfderiv_completeLift_eq_zero_of_isLeftInvariant hf_md hf_inv hV.smul_I, mul_zero, sub_self,
    mul_zero]

private lemma mdifferentiableAt_restrictScalars_of_holomorphic
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
    {f : M' → ℂ} {x : M'} (hf : MDifferentiableAt I' 𝓘(ℂ, ℂ) f x) :
    MDifferentiableAt (I'.restrictScalars ℝ) 𝓘(ℝ, ℂ) f x := by
  have hfC : DifferentiableAt ℂ (writtenInExtChartAt I' 𝓘(ℂ, ℂ) x f) (extChartAt I' x x) :=
    hf.differentiableWithinAt_writtenInExtChartAt.differentiableAt
      (by simp [ModelWithCorners.range_eq_univ])
  rw [mdifferentiableAt_iff]
  refine ⟨hf.continuousAt, ?_⟩
  simpa [writtenInExtChartAt, ModelWithCorners.range_eq_univ] using
    (hfC.restrictScalars ℝ).differentiableWithinAt

private lemma mfderiv_restrictScalars_proj_apply [LieGroup 𝓘(ℂ, E) ∞ G]
    (p : TangentBundle 𝓘(ℂ, E) G) (v : TangentSpace 𝓘(ℂ, E).tangent p) :
    MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) (𝓘(ℂ, E).restrictScalars ℝ)
        Bundle.TotalSpace.proj p ∧
      ((tangentSpaceCastModel (𝓘(ℂ, E).restrictScalars ℝ) p.1).symm
        (tangentSpaceCastModel 𝓘(ℂ, E) p.1
          (mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E) Bundle.TotalSpace.proj p v)) =
        mfderiv (𝓘(ℂ, E).tangent.restrictScalars ℝ) (𝓘(ℂ, E).restrictScalars ℝ)
          Bundle.TotalSpace.proj p
          ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
            (tangentSpaceCastModel 𝓘(ℂ, E).tangent p v))) := by
  have hproj_C : MDifferentiableAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E) Bundle.TotalSpace.proj p :=
    (contMDiffAt_proj (TangentSpace 𝓘(ℂ, E)) (n := ∞)).mdifferentiableAt (by simp)
  have hprojC : DifferentiableAt ℂ
      (writtenInExtChartAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E) p Bundle.TotalSpace.proj)
      (extChartAt 𝓘(ℂ, E).tangent p p) :=
    hproj_C.differentiableWithinAt_writtenInExtChartAt.differentiableAt (by simp)
  have hwr : writtenInExtChartAt (𝓘(ℂ, E).tangent.restrictScalars ℝ)
      (𝓘(ℂ, E).restrictScalars ℝ) p Bundle.TotalSpace.proj =
      writtenInExtChartAt 𝓘(ℂ, E).tangent 𝓘(ℂ, E) p Bundle.TotalSpace.proj := by
    ext u; simp [writtenInExtChartAt]
  have hproj_R : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ)
      (𝓘(ℂ, E).restrictScalars ℝ) Bundle.TotalSpace.proj p := by
    rw [mdifferentiableAt_iff]
    refine ⟨hproj_C.continuousAt, ?_⟩
    simpa [hwr, ModelWithCorners.range_eq_univ, ModelWithCorners.extChartAt_restrictScalars] using
      (hprojC.restrictScalars ℝ).differentiableWithinAt
  refine ⟨hproj_R, ?_⟩
  apply (tangentSpaceCastModel (𝓘(ℂ, E).restrictScalars ℝ) p.1).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h1 := DFunLike.congr_fun hproj_R.mfderiv
    ((tangentSpaceCastModel (𝓘(ℂ, E).tangent.restrictScalars ℝ) p).symm
      (tangentSpaceCastModel 𝓘(ℂ, E).tangent p v))
  have h2 := DFunLike.congr_fun hproj_C.mfderiv v
  simp only [ModelWithCorners.range_eq_univ, fderivWithin_univ] at h1 h2
  rw [hwr, ModelWithCorners.extChartAt_restrictScalars, hprojC.fderiv_restrictScalars ℝ] at h1
  exact (show _ = _ from h2).trans h1.symm

private lemma holoDirDeriv_comp_proj_of_mfderiv [LieGroup 𝓘(ℂ, E) ∞ G]
    (U : ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q)
    {f : G → ℂ} {p : TangentBundle 𝓘(ℂ, E) G}
    (hf : MDifferentiableAt (𝓘(ℂ, E).restrictScalars ℝ) 𝓘(ℝ, ℂ) f p.1)
    {v : TangentSpace 𝓘(ℂ, E) p.1}
    (hv : mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E) Bundle.TotalSpace.proj p (U p) = v) :
    holoDirDeriv U (f ∘ Bundle.TotalSpace.proj) p =
      (2 : ℂ)⁻¹ * (mvfderiv (𝓘(ℂ, E).restrictScalars ℝ) f p.1
          ((tangentSpaceCastModel (𝓘(ℂ, E).restrictScalars ℝ) p.1).symm
            (tangentSpaceCastModel 𝓘(ℂ, E) p.1 v)) -
        Complex.I * mvfderiv (𝓘(ℂ, E).restrictScalars ℝ) f p.1
          ((tangentSpaceCastModel (𝓘(ℂ, E).restrictScalars ℝ) p.1).symm
            (tangentSpaceCastModel 𝓘(ℂ, E) p.1 (Complex.I • v)))) := by
  have hI : mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E) Bundle.TotalSpace.proj p (Complex.I • U p) =
      Complex.I • v := by rw [map_smul, hv]
  have ⟨hproj_R1, hcast1⟩ := mfderiv_restrictScalars_proj_apply p (U p)
  have ⟨_, hcast2⟩ := mfderiv_restrictScalars_proj_apply p (Complex.I • U p)
  rw [hv] at hcast1; rw [hI] at hcast2
  rw [holoDirDeriv_apply, mvfderiv_comp p hf hproj_R1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hcast1, hcast2]

/-- Vertical lifts annihilate functions pulled back from the base manifold $G$. -/
theorem holoDirDeriv_verticalLift_comp_proj [LieGroup 𝓘(ℂ, E) ∞ G]
    (W : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) {f : G → ℂ} (p : TangentBundle 𝓘(ℂ, E) G)
    (hf : MDifferentiableAt (𝓘(ℂ, E).restrictScalars ℝ) 𝓘(ℝ, ℂ) f p.1) :
    holoDirDeriv (Manifold.verticalLiftComplex W) (f ∘ Bundle.TotalSpace.proj) p = 0 := by
  have hv : mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E) Bundle.TotalSpace.proj p
      (Manifold.verticalLiftComplex W p) = 0 := by
    apply (tangentSpaceCastModel 𝓘(ℂ, E) p.1).injective
    change (mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E) Bundle.TotalSpace.proj p
      (Manifold.verticalLiftComplex W p) : E) = 0
    rw [Manifold.mfderiv_proj_apply p (Manifold.verticalLiftComplex W p),
      Manifold.verticalLiftComplex_apply]
    rfl
  rw [holoDirDeriv_comp_proj_of_mfderiv (Manifold.verticalLiftComplex W) hf hv, smul_zero, map_zero,
    map_zero, map_zero, mul_zero, sub_self, mul_zero]

/-- For a holomorphic vector field $V$ on $G$, $\widetilde{V}(f \circ \pi)(p) = V(f)(p.1)$. -/
theorem holoDirDeriv_completeLift_comp_proj [FiniteDimensional ℂ E] [LieGroup 𝓘(ℂ, E) ∞ G]
    {V : ∀ g : G, TangentSpace 𝓘(ℂ, E) g}
    (hV : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E).tangent ∞
      (fun g ↦ (⟨g, V g⟩ : TangentBundle 𝓘(ℂ, E) G)))
    {f : G → ℂ} (p : TangentBundle 𝓘(ℂ, E) G)
    (hf : MDifferentiableAt (𝓘(ℂ, E).restrictScalars ℝ) 𝓘(ℝ, ℂ) f p.1) :
    holoDirDeriv (Manifold.completeLift V) (f ∘ Bundle.TotalSpace.proj) p =
      holoDirDeriv V f p.1 := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [holoDirDeriv_comp_proj_of_mfderiv (Manifold.completeLift V) hf
    (Manifold.mfderiv_proj_completeLift hV p), ← holoDirDeriv_apply]

private lemma holoDirDeriv_congr_vec {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M']
    {U : ∀ x : M', TangentSpace I' x} (V : ∀ x : M', TangentSpace I' x)
    {f : M' → ℂ} {x : M'} (h : U x = V x) :
    holoDirDeriv U f x = holoDirDeriv V f x := by
  simp only [holoDirDeriv_apply, h]

private lemma holoDirDeriv_add_vec {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M']
    (U V : ∀ x : M', TangentSpace I' x) (f : M' → ℂ) (x : M') :
    holoDirDeriv (fun y ↦ U y + V y) f x = holoDirDeriv U f x + holoDirDeriv V f x := by
  simp only [holoDirDeriv_apply, smul_add, map_add]
  ring

private lemma holoDirDeriv_smul_fun_vec {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M']
    (c : M' → ℂ) (V : ∀ x : M', TangentSpace I' x) (f : M' → ℂ) (x : M') :
    holoDirDeriv (fun y ↦ c y • V y) f x = c x * holoDirDeriv V f x :=
  (holoDirDeriv_congr_vec (fun y ↦ c x • V y) rfl).trans (holoDirDeriv_smul_vec (c x) V f x)

private lemma holoDirDeriv_sum_vec {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] {ι : Type*} (s : Finset ι)
    (V : ι → ∀ x : M', TangentSpace I' x) (f : M' → ℂ) (x : M') :
    holoDirDeriv (fun y ↦ ∑ i ∈ s, V i y) f x = ∑ i ∈ s, holoDirDeriv (V i) f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, holoDirDeriv_apply, smul_zero, map_zero, mul_zero, sub_self]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact holoDirDeriv_add_vec (V a) (fun y ↦ ∑ i ∈ s, V i y) f x

private lemma holoDirDeriv_sum {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'} [I'.Boundaryless]
    [TopologicalSpace M'] [ChartedSpace H' M'] {ι : Type*} (s : Finset ι)
    (V : ∀ x : M', TangentSpace I' x) (f : ι → M' → ℂ) (x : M')
    (hf : ∀ i ∈ s, MDifferentiableAt (I'.restrictScalars ℝ) 𝓘(ℝ, ℂ) (f i) x) :
    holoDirDeriv V (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, holoDirDeriv V (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using holoDirDeriv_const V 0 x
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MDifferentiableAt (I'.restrictScalars ℝ) 𝓘(ℝ, ℂ) (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_md : ∀ t : Finset ι,
        (∀ i ∈ t, MDifferentiableAt (I'.restrictScalars ℝ) 𝓘(ℝ, ℂ) (f i) x) →
        MDifferentiableAt (I'.restrictScalars ℝ) 𝓘(ℝ, ℂ) (fun y ↦ ∑ i ∈ t, f i y) x := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simpa using mdifferentiableAt_const
      | insert b u hb ihu =>
        simp only [Finset.sum_insert hb]
        exact (ht b (Finset.mem_insert_self b u)).add
          (ihu fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [holoDirDeriv_add V hfa (hsum_md s hfs), ih hfs]

end GeneralLifts

section Section32Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (GroupLieAlgebra 𝓘(ℂ, E) G))

/-- Each left-invariant vertical frame vector field $\partial_{u^i}$ is holomorphic on
$T^{1,0}G$. -/
theorem leftFrameVert_contMDiff (i : Fin n) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent ∞
      (fun p ↦ (⟨p, leftFrameVert b i p⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) G))) := by
  simpa only [leftFrameVert_def] using
    Manifold.contMDiff_verticalLiftComplex (leftFrameVec_contMDiff b i)

/-- Each right-invariant vertical frame vector field $\partial_{v^i}$ is holomorphic on
$T^{1,0}G$. -/
theorem rightFrameVert_contMDiff (i : Fin n) :
    ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent.tangent ∞
      (fun p ↦ (⟨p, rightFrameVert b i p⟩ :
        TangentBundle 𝓘(ℂ, E).tangent (TangentBundle 𝓘(ℂ, E) G))) := by
  simpa only [rightFrameVert_def] using
    Manifold.contMDiff_verticalLiftComplex (rightFrameVec_contMDiff b i)

private lemma holoDirDeriv_eq_deriv_of_curve
    (V : ∀ q : TangentBundle 𝓘(ℂ, E) G, TangentSpace 𝓘(ℂ, E).tangent q)
    {f : TangentBundle 𝓘(ℂ, E) G → ℂ} (hf : ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ∞ f)
    {γ : ℂ → TangentBundle 𝓘(ℂ, E) G} {q : TangentBundle 𝓘(ℂ, E) G}
    (h0 : γ 0 = q) (hγ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E).tangent γ 0)
    (hv : (TauCeti.Manifold.curveVelocity 𝓘(ℂ, E).tangent γ 0 : E × E) = (V q : E × E))
    {c : ℂ} (hc : HasDerivAt (f ∘ γ) c 0) :
    holoDirDeriv V f q = c := by
  subst h0
  have hv' : TauCeti.Manifold.curveVelocity 𝓘(ℂ, E).tangent γ 0 = V (γ 0) :=
    (tangentSpaceCastModel 𝓘(ℂ, E).tangent (γ 0)).injective hv
  rw [holoDirDeriv_eq_of_isHolomorphic V hf (γ 0), ← hv']
  exact (TauCeti.Manifold.hasDerivAt_comp_curve (hf.mdifferentiable (by simp) (γ 0))
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).unique hc

private lemma holoDirDeriv_verticalLift_of_fiber_line
    (W : ∀ g : G, TangentSpace 𝓘(ℂ, E) g) {f : TangentBundle 𝓘(ℂ, E) G → ℂ}
    (hf : ContMDiff 𝓘(ℂ, E).tangent 𝓘(ℂ, ℂ) ∞ f)
    (p : TangentBundle 𝓘(ℂ, E) G) {c : ℂ}
    (hlin : ∀ t : ℂ, f ⟨p.1, p.2 + t • W p.1⟩ = f p + t * c) :
    holoDirDeriv (Manifold.verticalLiftComplex W) f p = c := by
  let w₀ : E := W p.1
  let v₀ : E := p.2
  let line : ℂ → E := fun t ↦ v₀ + t • w₀
  let γ : ℂ → TangentBundle 𝓘(ℂ, E) G := TotalSpace.mk' E p.1 ∘ line
  have hγ_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E).tangent ∞ γ := fun t ↦ by
    refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_const, ?_⟩
    have htriv : (fun s : ℂ ↦ (trivializationAt E (TangentSpace 𝓘(ℂ, E)) (γ t).1 (γ s)).2) =
        line := by
      funext s
      change (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p.1 (γ s)).2 = line s
      rw [TangentBundle.trivializationAt_apply]
      exact tangentCoordChange_self (mem_extChartAt_source p.1)
    rw [htriv]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt
  have hγ_md : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E).tangent γ 0 :=
    hγ_smooth.mdifferentiable (by simp) 0
  have hγ0 : γ 0 = p := by
    rcases p with ⟨g, v⟩
    change TotalSpace.mk' E g (v₀ + (0 : ℂ) • w₀) = ⟨g, v⟩
    rw [zero_smul, add_zero]
  have hchart : extChartAt 𝓘(ℂ, E).tangent (γ 0) ∘ γ =
      fun t : ℂ ↦ (extChartAt 𝓘(ℂ, E) p.1 p.1, line t) := funext fun t ↦ by
    refine Prod.ext ?_ ?_
    · change extChartAt 𝓘(ℂ, E) (γ 0).1 p.1 = extChartAt 𝓘(ℂ, E) p.1 p.1; rw [hγ0]
    · change (trivializationAt E (TangentSpace 𝓘(ℂ, E)) (γ 0).1 (γ t)).2 = line t
      rw [hγ0, TangentBundle.trivializationAt_apply]
      exact tangentCoordChange_self (mem_extChartAt_source p.1)
  have hline : HasDerivAt line w₀ 0 := by
    change HasDerivAt (fun t : ℂ ↦ v₀ + id t • w₀) w₀ 0
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const w₀).const_add v₀
  have hlin_d : HasDerivAt (fun t : ℂ ↦ (extChartAt 𝓘(ℂ, E) p.1 p.1, line t))
      ((0 : E), w₀) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const (0 : ℂ) (extChartAt 𝓘(ℂ, E) p.1 p.1)) hline
  have hmd := TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)
  rw [hchart] at hmd
  have hv : (TauCeti.Manifold.curveVelocity 𝓘(ℂ, E).tangent γ 0 : E × E) =
      (Manifold.verticalLiftComplex W p : E × E) := by
    rw [Manifold.verticalLiftComplex_apply]
    exact hmd.unique hlin_d
  have hc : HasDerivAt (f ∘ γ) c 0 := by
    rw [show f ∘ γ = fun t : ℂ ↦ f p + t * c from funext hlin]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c).const_add (f p)
  exact holoDirDeriv_eq_deriv_of_curve (Manifold.verticalLiftComplex W) hf hγ0 hγ_md hv hc

/-- Directional derivative $\partial_{u^k}(u^i) = \delta^i_k$. -/
theorem holoDirDeriv_leftFrameVert_leftFrameCoord [FiniteDimensional ℂ E] (k i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (leftFrameVert b k) (leftFrameCoord b i) p = if i = k then 1 else 0 := by
  rw [leftFrameVert_def]
  refine holoDirDeriv_verticalLift_of_fiber_line (leftFrameVec b k)
    (leftFrameCoord_contMDiff b i) p fun t ↦ ?_
  have hL : (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G ⟨p.1, p.2 + t • leftFrameVec b k p.1⟩).2 =
      (TauCeti.leftTrivializationInvMap 𝓘(ℂ, E) G p).2 + t • b k := by
    rw [TauCeti.leftTrivializationInvMap_apply, TauCeti.leftTrivializationInvMap_def]
    dsimp only
    rw [map_add, map_smul, leftFrameVec_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
    rfl
  rw [leftFrameCoord_apply, leftFrameCoord_apply, hL, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

/-- Directional derivative $\partial_{v^k}(v^i) = \delta^i_k$. -/
theorem holoDirDeriv_rightFrameVert_rightFrameCoord [FiniteDimensional ℂ E] (k i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (rightFrameVert b k) (rightFrameCoord b i) p = if i = k then 1 else 0 := by
  rw [rightFrameVert_def]
  refine holoDirDeriv_verticalLift_of_fiber_line (rightFrameVec b k)
    (rightFrameCoord_contMDiff b i) p fun t ↦ ?_
  have hR : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 (rightFrameVec b k p.1) = b k := by
    rw [rightFrameVec_apply, mulRightInvariantVectorField_apply]
    have hmd1 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 :=
      (contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := p.1⁻¹)).mdifferentiable (by simp) _
    have hmd2 : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1) 1 :=
      (contMDiff_mul_right (I := 𝓘(ℂ, E)) (n := ∞) (a := p.1)).mdifferentiable (by simp) 1
    have hcomp := mfderiv_comp_apply_of_eq 1 hmd1 hmd2 (one_mul p.1) (b k)
    rw [show (· * p.1⁻¹) ∘ (· * p.1) = id from funext (mul_inv_cancel_right · p.1), mfderiv_id,
      ContinuousLinearMap.id_apply] at hcomp
    exact hcomp.symm
  let L : TangentSpace 𝓘(ℂ, E) p.1 →ₗ[ℂ] GroupLieAlgebra 𝓘(ℂ, E) G :=
    { toFun := fun v ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1 v
      map_add' := fun u v ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1).map_add u v
      map_smul' := fun c v ↦ (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (· * p.1⁻¹) p.1).map_smul c v }
  have hR_sum : L (p.2 + t • rightFrameVec b k p.1) = L p.2 + t • b k := by
    rw [map_add, map_smul, show L (rightFrameVec b k p.1) = b k from hR]
  rw [rightFrameCoord_apply, rightFrameCoord_apply]
  change b.repr (L (p.2 + t • rightFrameVec b k p.1)) i =
    b.repr (L p.2) i + t * if i = k then 1 else 0
  rw [hR_sum, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
    Finsupp.single_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

/-- Directional derivative $\partial_{u^k}(v^i) = \phi^i_k$. -/
theorem holoDirDeriv_leftFrameVert_rightFrameCoord [FiniteDimensional ℂ E] (k i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (leftFrameVert b k) (rightFrameCoord b i) p = adMat b p.1 i k := by
  have had_md (j : Fin n) : MDifferentiableAt (𝓘(ℂ, E).restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun g ↦ adMat b g i j) p.1 :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      ((adMat_contMDiff b i j).mdifferentiable (by simp) p.1)
  have hadT_md (j : Fin n) : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q : TangentBundle 𝓘(ℂ, E) G ↦ adMat b q.1 i j) p :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      (((adMat_contMDiff b i j).comp (contMDiff_proj (TangentSpace 𝓘(ℂ, E)))).mdifferentiable
        (by simp) p)
  have hu_md (j : Fin n) : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (leftFrameCoord b j) p :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      ((leftFrameCoord_contMDiff b j).mdifferentiable (by simp) p)
  rw [show rightFrameCoord b i = fun q ↦ ∑ j : Fin n, adMat b q.1 i j * leftFrameCoord b j q from
    funext (rightFrameCoord_eq_sum_leftFrameCoord b i)]
  rw [holoDirDeriv_sum Finset.univ (leftFrameVert b k)
    (fun j q ↦ adMat b q.1 i j * leftFrameCoord b j q) p fun j _ ↦ (hadT_md j).mul (hu_md j)]
  have hterm (j : Fin n) : holoDirDeriv (leftFrameVert b k)
      (fun q ↦ adMat b q.1 i j * leftFrameCoord b j q) p =
      adMat b p.1 i j * (if j = k then 1 else 0) := by
    rw [holoDirDeriv_mul (leftFrameVert b k) (hadT_md j) (hu_md j),
      holoDirDeriv_leftFrameVert_leftFrameCoord b k j p,
      show (fun q : TangentBundle 𝓘(ℂ, E) G ↦ adMat b q.1 i j) =
        (fun g ↦ adMat b g i j) ∘ Bundle.TotalSpace.proj from rfl,
      leftFrameVert_def, holoDirDeriv_verticalLift_comp_proj (leftFrameVec b k) p (had_md j),
      zero_mul, add_zero]
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Directional derivative $\partial_{v^k}(u^i) = \psi^i_k$. -/
theorem holoDirDeriv_rightFrameVert_leftFrameCoord [FiniteDimensional ℂ E] (k i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (rightFrameVert b k) (leftFrameCoord b i) p = adInvMat b p.1 i k := by
  have had_md (j : Fin n) : MDifferentiableAt (𝓘(ℂ, E).restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun g ↦ adInvMat b g i j) p.1 :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      ((adInvMat_contMDiff b i j).mdifferentiable (by simp) p.1)
  have hadT_md (j : Fin n) : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q : TangentBundle 𝓘(ℂ, E) G ↦ adInvMat b q.1 i j) p :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      (((adInvMat_contMDiff b i j).comp (contMDiff_proj (TangentSpace 𝓘(ℂ, E)))).mdifferentiable
        (by simp) p)
  have hv_md (j : Fin n) : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (rightFrameCoord b j) p :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      ((rightFrameCoord_contMDiff b j).mdifferentiable (by simp) p)
  rw [show leftFrameCoord b i = fun q ↦ ∑ j : Fin n, adInvMat b q.1 i j * rightFrameCoord b j q from
    funext (leftFrameCoord_eq_sum_rightFrameCoord b i)]
  rw [holoDirDeriv_sum Finset.univ (rightFrameVert b k)
    (fun j q ↦ adInvMat b q.1 i j * rightFrameCoord b j q) p fun j _ ↦ (hadT_md j).mul (hv_md j)]
  have hterm (j : Fin n) : holoDirDeriv (rightFrameVert b k)
      (fun q ↦ adInvMat b q.1 i j * rightFrameCoord b j q) p =
      adInvMat b p.1 i j * (if j = k then 1 else 0) := by
    rw [holoDirDeriv_mul (rightFrameVert b k) (hadT_md j) (hv_md j),
      holoDirDeriv_rightFrameVert_rightFrameCoord b k j p,
      show (fun q : TangentBundle 𝓘(ℂ, E) G ↦ adInvMat b q.1 i j) =
        (fun g ↦ adInvMat b g i j) ∘ Bundle.TotalSpace.proj from rfl,
      rightFrameVert_def, holoDirDeriv_verticalLift_comp_proj (rightFrameVec b k) p (had_md j),
      zero_mul, add_zero]
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Lemma 3.4(4)**: $\widetilde{V}_i = \sum_j \psi^j_i \widetilde{U}_j -
\sum_{l,k} c^k_{li} v^l \partial_{v^k}$. -/
theorem completeLift_rightFrameVec_eq [FiniteDimensional ℂ E] (i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    Manifold.completeLift (rightFrameVec b i) p =
      ∑ j : Fin n, adInvMat b p.1 j i • Manifold.completeLift (leftFrameVec b j) p -
        ∑ l : Fin n, ∑ k : Fin n,
          (bracketCoeff b l i k * rightFrameCoord b l p) • rightFrameVert b k p := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  have hV : rightFrameVec b i = fun g ↦ ∑ j : Fin n, adInvMat b g j i • leftFrameVec b j g :=
    funext (rightFrameVec_eq_sum_leftFrameVec b i)
  have hl4 := lemma4_completeLift_frame (leftFrameVec b) (leftFrameVec_contMDiff b)
    (leftFrameCoord b) (sum_leftFrameCoord_smul_leftFrameVec b) (fun j g ↦ adInvMat b g j i)
    (fun j ↦ adInvMat_contMDiff b j i) p
  rw [← hV] at hl4
  rw [hl4, sub_eq_add_neg]
  congr 1
  have hvert : ∑ k : Fin n, (∑ j : Fin n, leftFrameCoord b j p *
      holoDirDeriv (leftFrameVec b j) (fun g ↦ adInvMat b g k i) p.1) •
        Manifold.verticalLiftComplex (leftFrameVec b k) p =
      ∑ k : Fin n, (∑ l : Fin n, ∑ r : Fin n,
        rightFrameCoord b l p * adInvMat b p.1 k r * bracketCoeff b i l r) •
          leftFrameVert b k p := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← leftFrameVert_apply]
    refine congrArg (· • leftFrameVert b k p) ?_
    simp_rw [holoDirDeriv_leftFrameVec_adInvMat_eq₂ b _ i k p.1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [rightFrameCoord_eq_sum_leftFrameCoord b l p, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvert]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hstep : ∑ k : Fin n,
      (rightFrameCoord b l p * adInvMat b p.1 k r * bracketCoeff b i l r) •
        leftFrameVert b k p =
      (bracketCoeff b i l r * rightFrameCoord b l p) •
        (∑ k : Fin n, adInvMat b p.1 k r • leftFrameVert b k p) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
  rw [hstep, ← rightFrameVert_eq_sum_leftFrameVert b r p, bracketCoeff_antisymm b l i r, neg_mul,
    neg_smul]

/-- **Lemma 3.4(4)**: $\widetilde{U}_i = \sum_j \phi^j_i \widetilde{V}_j +
\sum_{l,k} c^k_{li} u^l \partial_{u^k}$. -/
theorem completeLift_leftFrameVec_eq [FiniteDimensional ℂ E] (i : Fin n)
    (p : TangentBundle 𝓘(ℂ, E) G) :
    Manifold.completeLift (leftFrameVec b i) p =
      ∑ j : Fin n, adMat b p.1 j i • Manifold.completeLift (rightFrameVec b j) p +
        ∑ l : Fin n, ∑ k : Fin n,
          (bracketCoeff b l i k * leftFrameCoord b l p) • leftFrameVert b k p := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  have hU : leftFrameVec b i = fun g ↦ ∑ j : Fin n, adMat b g j i • rightFrameVec b j g :=
    funext (leftFrameVec_eq_sum_rightFrameVec b i)
  have hl4 := lemma4_completeLift_frame (rightFrameVec b) (rightFrameVec_contMDiff b)
    (rightFrameCoord b) (sum_rightFrameCoord_smul_rightFrameVec b) (fun j g ↦ adMat b g j i)
    (fun j ↦ adMat_contMDiff b j i) p
  rw [← hU] at hl4
  rw [hl4]
  congr 1
  have hvert : ∑ k : Fin n, (∑ j : Fin n, rightFrameCoord b j p *
      holoDirDeriv (rightFrameVec b j) (fun g ↦ adMat b g k i) p.1) •
        Manifold.verticalLiftComplex (rightFrameVec b k) p =
      ∑ k : Fin n, (∑ l : Fin n, ∑ r : Fin n,
        adMat b p.1 k r * leftFrameCoord b l p * bracketCoeff b l i r) •
          rightFrameVert b k p := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← rightFrameVert_apply]
    refine congrArg (· • rightFrameVert b k p) ?_
    simp_rw [holoDirDeriv_rightFrameVec_adMat_eq₂ b _ i k p.1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [leftFrameCoord_eq_sum_rightFrameCoord b l p, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvert]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hstep : ∑ k : Fin n,
      (adMat b p.1 k r * leftFrameCoord b l p * bracketCoeff b l i r) •
        rightFrameVert b k p =
      (bracketCoeff b l i r * leftFrameCoord b l p) •
        (∑ k : Fin n, adMat b p.1 k r • rightFrameVert b k p) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
  rw [hstep, ← leftFrameVert_eq_sum_rightFrameVert b r p]

/-- **Lemma 3.4(5)**: $\widetilde{V}_j(u^i) = 0$. -/
theorem holoDirDeriv_completeLift_rightFrameVec_leftFrameCoord [FiniteDimensional ℂ E]
    (j i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (Manifold.completeLift (rightFrameVec b j)) (leftFrameCoord b i) p = 0 := by
  rw [rightFrameVec_def]
  refine holoDirDeriv_completeLift_eq_zero_of_isLeftInvariant
    (isRightInvariantVectorField_mulRightInvariantVectorField (b j))
    (mdifferentiableAt_restrictScalars_of_holomorphic
      ((leftFrameCoord_contMDiff b i).mdifferentiable (by simp) p))
    fun g q ↦ ?_
  simp only [leftFrameCoord_apply, TauCeti.leftTrivializationInvMap_tangentMap_mul_left]

/-- **Lemma 3.4(5)**: $\widetilde{V}_i(v^j) = -\sum_l c^j_{li} v^l$. -/
theorem holoDirDeriv_completeLift_rightFrameVec_rightFrameCoord [FiniteDimensional ℂ E]
    (i j : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (Manifold.completeLift (rightFrameVec b i)) (rightFrameCoord b j) p =
      - ∑ l : Fin n, bracketCoeff b l i j * rightFrameCoord b l p := by
  have had_md (k : Fin n) : MDifferentiableAt (𝓘(ℂ, E).restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun g ↦ adMat b g j k) p.1 :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      ((adMat_contMDiff b j k).mdifferentiable (by simp) p.1)
  have hadT_md (k : Fin n) : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (fun q : TangentBundle 𝓘(ℂ, E) G ↦ adMat b q.1 j k) p :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      (((adMat_contMDiff b j k).comp (contMDiff_proj (TangentSpace 𝓘(ℂ, E)))).mdifferentiable
        (by simp) p)
  have hu_md (k : Fin n) : MDifferentiableAt (𝓘(ℂ, E).tangent.restrictScalars ℝ) 𝓘(ℝ, ℂ)
      (leftFrameCoord b k) p :=
    mdifferentiableAt_restrictScalars_of_holomorphic
      ((leftFrameCoord_contMDiff b k).mdifferentiable (by simp) p)
  rw [show rightFrameCoord b j = fun q ↦ ∑ k : Fin n, adMat b q.1 j k * leftFrameCoord b k q from
    funext (rightFrameCoord_eq_sum_leftFrameCoord b j)]
  rw [holoDirDeriv_sum Finset.univ (Manifold.completeLift (rightFrameVec b i))
    (fun k q ↦ adMat b q.1 j k * leftFrameCoord b k q) p fun k _ ↦ (hadT_md k).mul (hu_md k)]
  have hterm (k : Fin n) : holoDirDeriv (Manifold.completeLift (rightFrameVec b i))
      (fun q ↦ adMat b q.1 j k * leftFrameCoord b k q) p =
      (∑ l : Fin n, adMat b p.1 l k * bracketCoeff b i l j) * leftFrameCoord b k p := by
    rw [holoDirDeriv_mul (Manifold.completeLift (rightFrameVec b i)) (hadT_md k) (hu_md k),
      holoDirDeriv_completeLift_rightFrameVec_leftFrameCoord b i k p, mul_zero, zero_add,
      show (fun q : TangentBundle 𝓘(ℂ, E) G ↦ adMat b q.1 j k) =
        (fun g ↦ adMat b g j k) ∘ Bundle.TotalSpace.proj from rfl,
      holoDirDeriv_completeLift_comp_proj (rightFrameVec_contMDiff b i) p (had_md k),
      holoDirDeriv_rightFrameVec_adMat_eq₁ b i k j p.1]
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rightFrameCoord_eq_sum_leftFrameCoord b l p, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bracketCoeff_antisymm b l i j]; ring

private lemma adMat_bracketCoeff_eq [FiniteDimensional ℂ E] (g : G) (s j i : Fin n) :
    ∑ m : Fin n, ∑ r : Fin n, adMat b g m s * adMat b g r j * bracketCoeff b m r i =
      ∑ k : Fin n, bracketCoeff b s j k * adMat b g i k := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let Ad := TauCeti.Lie.adjointContinuousLinearMap (I := 𝓘(ℂ, E)) (G := G)
  have hL : b.repr (Ad g ⁅b s, b j⁆) i = ∑ k : Fin n, bracketCoeff b s j k * adMat b g i k := by
    rw [← sum_bracketCoeff_smul b s j, map_sum, ← b.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, b.coord_apply, adMat_apply]
  have hR : b.repr ⁅Ad g (b s), Ad g (b j)⁆ i =
      ∑ m : Fin n, ∑ r : Fin n, adMat b g m s * adMat b g r j * bracketCoeff b m r i := by
    have hAd (a : Fin n) : Ad g (b a) = ∑ m : Fin n, adMat b g m a • b m := by
      simpa only [adMat_apply] using (b.sum_repr (Ad g (b a))).symm
    rw [hAd s, hAd j, sum_lie, ← b.coord_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_lie, lie_sum, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_smul, map_smul, smul_eq_mul, b.coord_apply, bracketCoeff_apply]; ring
  rw [← hL, ← hR, TauCeti.Lie.adjointContinuousLinearMap_lie]

/-- **Lemma 3.4(5)**: $\widetilde{U}_j(v^i) = 0$. -/
theorem holoDirDeriv_completeLift_leftFrameVec_rightFrameCoord [FiniteDimensional ℂ E]
    (j i : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (Manifold.completeLift (leftFrameVec b j)) (rightFrameCoord b i) p = 0 := by
  rw [holoDirDeriv_congr_vec
      (fun q ↦ ∑ r : Fin n, adMat b q.1 r j • Manifold.completeLift (rightFrameVec b r) q +
        ∑ l : Fin n, ∑ k : Fin n, (bracketCoeff b l j k * leftFrameCoord b l q) •
          leftFrameVert b k q)
      (completeLift_leftFrameVec_eq b j p), holoDirDeriv_add_vec, holoDirDeriv_sum_vec]
  simp only [holoDirDeriv_sum_vec, holoDirDeriv_smul_fun_vec,
    holoDirDeriv_completeLift_rightFrameVec_rightFrameCoord,
    holoDirDeriv_leftFrameVert_rightFrameCoord]
  have h1 : ∑ r : Fin n, adMat b p.1 r j *
      (- ∑ m : Fin n, bracketCoeff b m r i * rightFrameCoord b m p) =
      - ∑ s : Fin n, leftFrameCoord b s p *
        (∑ m : Fin n, ∑ r : Fin n,
          adMat b p.1 m s * adMat b p.1 r j * bracketCoeff b m r i) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.mul_sum, rightFrameCoord_eq_sum_leftFrameCoord b _ p, Finset.mul_sum]
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : ∑ s : Fin n, ∑ k : Fin n,
      bracketCoeff b s j k * leftFrameCoord b s p * adMat b p.1 i k =
      ∑ s : Fin n, leftFrameCoord b s p *
        (∑ k : Fin n, bracketCoeff b s j k * adMat b p.1 i k) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]
  simp_rw [adMat_bracketCoeff_eq b p.1 _ j i]
  exact neg_add_cancel _

/-- **Lemma 3.4(5)**: $\widetilde{U}_i(u^j) = \sum_l c^j_{li} u^l$. -/
theorem holoDirDeriv_completeLift_leftFrameVec_leftFrameCoord [FiniteDimensional ℂ E]
    (i j : Fin n) (p : TangentBundle 𝓘(ℂ, E) G) :
    holoDirDeriv (Manifold.completeLift (leftFrameVec b i)) (leftFrameCoord b j) p =
      ∑ l : Fin n, bracketCoeff b l i j * leftFrameCoord b l p := by
  rw [holoDirDeriv_congr_vec
      (fun q ↦ ∑ r : Fin n, adMat b q.1 r i • Manifold.completeLift (rightFrameVec b r) q +
        ∑ l : Fin n, ∑ k : Fin n, (bracketCoeff b l i k * leftFrameCoord b l q) •
          leftFrameVert b k q)
      (completeLift_leftFrameVec_eq b i p), holoDirDeriv_add_vec, holoDirDeriv_sum_vec]
  simp only [holoDirDeriv_sum_vec, holoDirDeriv_smul_fun_vec,
    holoDirDeriv_completeLift_rightFrameVec_leftFrameCoord, mul_zero, Finset.sum_const_zero,
    zero_add, holoDirDeriv_leftFrameVert_leftFrameCoord, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Lie bracket of left-invariant vertical frame fields: $[\partial_{u^i}, \partial_{u^j}] = 0$. -/
theorem mlieBracket_leftFrameVert (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (leftFrameVert b i) (leftFrameVert b j) = 0 := by
  simp only [leftFrameVert_def]
  exact Manifold.mlieBracket_verticalLiftComplex
    (leftFrameVec_contMDiff b i) (leftFrameVec_contMDiff b j)

/-- Lie bracket of right-invariant vertical frame fields: $[\partial_{v^i}, \partial_{v^j}] = 0$. -/
theorem mlieBracket_rightFrameVert (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (rightFrameVert b i) (rightFrameVert b j) = 0 := by
  simp only [rightFrameVert_def]
  exact Manifold.mlieBracket_verticalLiftComplex
    (rightFrameVec_contMDiff b i) (rightFrameVec_contMDiff b j)

/-- Lie bracket of mixed vertical frame fields: $[\partial_{u^i}, \partial_{v^j}] = 0$. -/
theorem mlieBracket_leftFrameVert_rightFrameVert (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (leftFrameVert b i) (rightFrameVert b j) = 0 := by
  simp only [leftFrameVert_def, rightFrameVert_def]
  exact Manifold.mlieBracket_verticalLiftComplex
    (leftFrameVec_contMDiff b i) (rightFrameVec_contMDiff b j)

/-- **Lemma 3.4(6)**: $[\widetilde{U}_i, \partial_{u^j}] = \sum_k c^k_{ij} \partial_{u^k}$. -/
theorem mlieBracket_completeLift_left_leftVert [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (Manifold.completeLift (leftFrameVec b i))
      (leftFrameVert b j) =
      fun p ↦ ∑ k : Fin n, bracketCoeff b i j k • leftFrameVert b k p := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [leftFrameVert_def,
    Manifold.mlieBracket_completeLift_verticalLiftComplex (leftFrameVec_contMDiff b i)
      (leftFrameVec_contMDiff b j), mlieBracket_leftFrameVec]
  funext p
  simp only [Manifold.verticalLiftComplex_apply, leftFrameVert_apply]
  refine Prod.ext ?_ ?_
  · change (0 : E) = (∑ k : Fin n, bracketCoeff b i j k • ((0 : E), leftFrameVec b k p.1)).1
    simp [Prod.fst_sum]
  · change ∑ k : Fin n, bracketCoeff b i j k • leftFrameVec b k p.1 =
      (∑ k : Fin n, bracketCoeff b i j k • ((0 : E), leftFrameVec b k p.1)).2
    simp [Prod.snd_sum]

/-- **Lemma 3.4(6)**: $[\widetilde{U}_i, \partial_{v^j}] = 0$. -/
theorem mlieBracket_completeLift_left_rightVert [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (Manifold.completeLift (leftFrameVec b i))
      (rightFrameVert b j) = 0 := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [rightFrameVert_def,
    Manifold.mlieBracket_completeLift_verticalLiftComplex (leftFrameVec_contMDiff b i)
      (rightFrameVec_contMDiff b j), mlieBracket_leftFrameVec_rightFrameVec]
  funext p; rfl

/-- **Lemma 3.4(6)**: $[\widetilde{V}_i, \partial_{u^j}] = 0$. -/
theorem mlieBracket_completeLift_right_leftVert [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (Manifold.completeLift (rightFrameVec b i))
      (leftFrameVert b j) = 0 := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [leftFrameVert_def,
    Manifold.mlieBracket_completeLift_verticalLiftComplex (rightFrameVec_contMDiff b i)
      (leftFrameVec_contMDiff b j), VectorField.mlieBracket_swap,
    mlieBracket_leftFrameVec_rightFrameVec, neg_zero]
  funext p; rfl

/-- **Lemma 3.4(6)**: $[\widetilde{V}_i, \partial_{v^j}] = -\sum_k c^k_{ij} \partial_{v^k}$. -/
theorem mlieBracket_completeLift_right_rightVert [FiniteDimensional ℂ E] (i j : Fin n) :
    VectorField.mlieBracket 𝓘(ℂ, E).tangent (Manifold.completeLift (rightFrameVec b i))
      (rightFrameVert b j) =
      fun p ↦ - ∑ k : Fin n, bracketCoeff b i j k • rightFrameVert b k p := by
  let _ : T2Space G := ModelWithCorners.t2Space_of_lieGroup (I := 𝓘(ℂ, E)) ∞
  rw [rightFrameVert_def,
    Manifold.mlieBracket_completeLift_verticalLiftComplex (rightFrameVec_contMDiff b i)
      (rightFrameVec_contMDiff b j), mlieBracket_rightFrameVec]
  funext p
  simp only [Manifold.verticalLiftComplex_apply, rightFrameVert_apply]
  refine Prod.ext ?_ ?_
  · change (0 : E) = (- ∑ k : Fin n, bracketCoeff b i j k • ((0 : E), rightFrameVec b k p.1)).1
    simp [Prod.fst_sum]
  · change - ∑ k : Fin n, bracketCoeff b i j k • rightFrameVec b k p.1 =
      (- ∑ k : Fin n, bracketCoeff b i j k • ((0 : E), rightFrameVec b k p.1)).2
    simp [Prod.snd_sum]

end Section32Frames

end Papers.arxiv_2512_19353

end
