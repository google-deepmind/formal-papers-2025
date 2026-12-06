module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "A $\mathcal
   C^\infty$-structure-based approach to traveling wave solutions of the gKdV equation",
   arXiv:2507.07112, https://arxiv.org/abs/2507.07112. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07112.CInfStructure

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Local Euclidean Differential Geometry Helpers for Stepwise Pfaffian Integration

This file provides local Frobenius flat-chart, implicit/level-set parametrization, matrix
inversion smoothness, $\psi$-related Lie bracket, pullback Frobenius, and 1D local inverse helpers
on Euclidean spaces `Fin n → ℝ`, supporting `Papers.arxiv_2507_07112.PfaffianIntegration`.

## Main declarations

* `Papers.arxiv_2507_07112.exists_firstIntegral_of_involutive_rank_lt`: local Frobenius first
  integral for any smooth involutive rank-$r$ distribution frame on an open subset of
  $\mathbb{R}^n$ with $r < n$.
* `Papers.arxiv_2507_07112.exists_levelSet_param_of_fderiv_ne_zero`: local $\mathcal{C}^\infty$
  immersion parametrizing a level set $\{I = I(q_0)\}$ when $dI(q_0) \neq 0$.
* `Papers.arxiv_2507_07112.contDiffOn_matrix_det`,
  `Papers.arxiv_2507_07112.contDiffOn_matrix_inv`,
  `Papers.arxiv_2507_07112.exists_clm_leftInverse`, and
  `Papers.arxiv_2507_07112.fderiv_lieBracket_of_related`: smooth matrix determinant and inversion,
  linear left inverses for injective differentials, and pushforward identity for $\psi$-related
  vector fields.
* `Papers.arxiv_2507_07112.exists_pullback_firstIntegral_of_involutive_rank_lt`: pullback of a
  smooth involutive rank-$r$ distribution frame along an immersion and existence of a local first
  integral when $r < n$.
* `Papers.arxiv_2507_07112.exists_local_inverse_of_deriv_ne_zero`: 1D local differentiable
  inverse theorem from nonvanishing derivative on an open interval/set.
* `Papers.arxiv_2507_07112.dFunc_apply_univ`,
  `Papers.arxiv_2507_07112.wedgeForm_one_one_eq_zero_iff`,
  `Papers.arxiv_2507_07112.levelSet`,
  `Papers.arxiv_2507_07112.fderiv_comp_eq_zero_of_eventuallyEq_const`,
  `Papers.arxiv_2507_07112.pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero`, and
  `Papers.arxiv_2507_07112.IsODESolutionOn.congr`: Euclidean $1$-form wedge/pullback criteria,
  level sets, and ODE solution congruence.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Function Module Bundle VectorField
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2507_07112

/-- Existence of a nonzero linear functional vanishing on a proper subspace of a finite-dimensional
real vector space. -/
private theorem exists_linearMap_ne_zero_le_ker {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W < Module.finrank ℝ E) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ W ≤ LinearMap.ker ℓ := by
  obtain ⟨T, hT⟩ := W.exists_isCompl
  have hsum : Module.finrank ℝ W + Module.finrank ℝ T = Module.finrank ℝ E := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq W T, hT.sup_eq_top, hT.inf_eq_bot,
      finrank_top, finrank_bot, add_zero]
  have hTpos : 0 < Module.finrank ℝ T := by omega
  have : Nontrivial T := Module.finrank_pos_iff.mp hTpos
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  let b := Module.Free.chooseBasis ℝ T
  have hne : b.repr t ≠ 0 := fun h ↦ ht (b.repr.injective (h.trans (map_zero b.repr).symm))
  have hex : ∃ i, b.repr t i ≠ 0 := by
    by_contra! hall; exact hne (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  let ψ : T →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
  refine ⟨ψ.comp (T.projectionOnto W hT.symm), fun h0 ↦ hi ?_, fun w hw ↦ ?_⟩
  · have h := DFunLike.congr_fun h0 (t : E)
    simpa [ψ, Submodule.projectionOnto_apply_left] using h
  · simp [LinearMap.mem_ker, Submodule.projectionOnto_apply_right hT.symm ⟨w, hw⟩]

/-- **Local Frobenius first integral for an involutive rank-$r$ distribution ($r < n$)**: around
any point $p_0 \in U$ of a smooth constant-rank-$r$ involutive distribution frame
$(Y_1, \ldots, Y_r)$ on an open set $U \subseteq \mathbb{R}^n$ with $r < n$, there exist an
open neighborhood $V \subseteq U$ of $p_0$ and a smooth function $I : \mathbb{R}^n \to \mathbb{R}$
on $V$ such that $dI(p) \neq 0$ and $dI(p)(Y_j(p)) = 0$ for all $p \in V$ and $j$. -/
theorem exists_firstIntegral_of_involutive_rank_lt {n r : ℕ}
    {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {Y : Fin r → (Fin n → ℝ) → (Fin n → ℝ)}
    (hY_frame : IsSmoothRankDistributionOn U Y)
    (hY_inv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, Fin n → ℝ) (spanDist Y) U)
    (hrn : r < n) {p₀ : Fin n → ℝ} (hp₀ : p₀ ∈ U) :
    ∃ (V : Set (Fin n → ℝ)) (I : (Fin n → ℝ) → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ I V ∧
        (∀ p ∈ V, fderiv ℝ I p ≠ 0) ∧
        ∀ p ∈ V, ∀ j : Fin r, fderiv ℝ I p (Y j p) = 0 := by
  classical
  let E := Fin n → ℝ
  let U₀ : TopologicalSpace.Opens E := ⟨U, hU⟩
  let x₀ : U₀ := ⟨p₀, hp₀⟩
  have hneU₀ : Nonempty U₀ := ⟨x₀⟩
  have hY_frame' : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ (spanDist Y) Y U := by
    rw [← isSmoothRankDistributionOn_def]
    exact hY_frame
  let e_chart : OpenPartialHomeomorph U₀ E := chartAt E x₀
  have he_eq : e_chart = U₀.openPartialHomeomorphSubtypeCoe hneU₀ := by
    change chartAt E x₀ = U₀.openPartialHomeomorphSubtypeCoe hneU₀
    rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
    exact OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (by ext; simp)
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U₀ E ω :=
    e_chart.toPartialDiffeomorphOfMemMaximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)
  have hΨ_src : Ψ.source = Set.univ := by
    rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source, he_eq,
      U₀.openPartialHomeomorphSubtypeCoe_source]
  have hΨ_tgt : Ψ.target = U := by
    rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_target, he_eq,
      U₀.openPartialHomeomorphSubtypeCoe_target]
    ext p
    rfl
  have hΨ_coe : (Ψ : U₀ → E) = Subtype.val := by
    funext x
    simp only [Ψ, OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_apply, he_eq]
    rfl
  have hΨ_symm_apply : ∀ (p : E) (hp : p ∈ U), (Ψ.symm : E → U₀) p = ⟨p, hp⟩ := fun p hp ↦ by
    apply Subtype.ext
    have hp_tgt : p ∈ Ψ.target := hΨ_tgt.symm ▸ hp
    have hrt := Ψ.right_inv hp_tgt
    rwa [hΨ_coe] at hrt
  let D_U : Π x : U₀, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun x ↦ (spanDist Y (Ψ x)).comap (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ Ψ.source x).toLinearMap
  let Y_U : Fin r → Π x : U₀, TangentSpace 𝓘(ℝ, E) x :=
    fun i ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ (Y i) Ψ.source
  have hdom : Ψ.source ∩ Ψ ⁻¹' U = Set.univ := by
    rw [hΨ_src, hΨ_coe]
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, x.2⟩⟩
  have hY_U_frame : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D_U Y_U Set.univ := by
    rw [← hdom]
    exact hY_frame'.comap_mfderivWithin Ψ (by simp)
  have hD_U : TauCeti.IsContMDiffDistribution 𝓘(ℝ, E) ∞ r D_U :=
    TauCeti.IsContMDiffDistribution.of_mem_nhds fun x ↦ ⟨Set.univ, Filter.univ_mem, Y_U, hY_U_frame⟩
  have hD_U_iff : ∀ (z : U₀) (v : TangentSpace 𝓘(ℝ, E) z),
      v ∈ D_U z ↔ (TauCeti.Manifold.tangentSpaceOpenEquiv z v : TangentSpace 𝓘(ℝ, E) (z : E)) ∈
        spanDist Y (z : E) := by
    intro z v
    simp only [D_U, Submodule.mem_comap, ContinuousLinearMap.coe_coe, hΨ_src, mfderivWithin_univ]
    have h1 : (Ψ : U₀ → E) = Subtype.val := hΨ_coe
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Ψ : U₀ → E) z v :
        TangentSpace 𝓘(ℝ, E) ((Ψ : U₀ → E) z)) ∈ spanDist Y ((Ψ : U₀ → E) z) ↔ _
    rw [h1, TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  have hY_inv_src : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) (spanDist Y) Ψ.symm.source := by
    change TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) (spanDist Y) Ψ.target
    rwa [hΨ_tgt]
  have hinv_U : TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E) D_U := by
    have hinv_all := Ψ.symm.isInvolutiveDistributionOn hY_inv_src (by simp)
      fun p hpU v ↦ by
        have hpU' : p ∈ U := by
          change p ∈ Ψ.target at hpU
          rwa [hΨ_tgt] at hpU
        rw [hΨ_symm_apply p hpU', hD_U_iff]
        have hcomp : (Subtype.val : U₀ → E) ∘ Ψ.symm =ᶠ[𝓝 p] id := by
          filter_upwards [hU.mem_nhds hpU'] with q hq
          change ((Ψ.symm : E → U₀) q : E) = q
          rw [hΨ_symm_apply q hq]
        have hd := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hcomp
        have hΨs_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ.symm p :=
          (Ψ.symm.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
            (Ψ.symm.open_source.mem_nhds hpU)
        have hchain := mfderiv_comp p (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) hΨs_md
        rw [hchain, TauCeti.Manifold.mfderiv_subtype_val, mfderiv_id] at hd
        have hval := DFunLike.congr_fun hd v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hval
        rw [Function.comp_apply, hΨ_symm_apply p hpU'] at hval
        change (TauCeti.Manifold.tangentSpaceOpenEquiv (⟨p, hpU'⟩ : U₀)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ.symm p v) : TangentSpace 𝓘(ℝ, E) p) = v at hval
        exact iff_of_eq (congr_arg (· ∈ spanDist Y p) hval.symm)
    have htgt : Ψ.symm.target = Set.univ := by
      change Ψ.source = Set.univ
      exact hΨ_src
    rw [htgt, TauCeti.isInvolutiveDistributionOn_univ] at hinv_all
    exact hinv_all
  obtain ⟨Φ, W, hΦ_src, hx₀_src, hW_dim, hΦ_smooth, hΦ_flat, hΦ_inj⟩ :=
    hinv_U.exists_flatChart_extend (m := (⊤ : ℕ∞)) (by simp) (n := (⊤ : ℕ∞ω)) (by simp) hD_U
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)) (x := x₀))
  obtain ⟨ℓ, hℓ_ne, hW_ker⟩ := exists_linearMap_ne_zero_le_ker W (by
    rw [hW_dim, Module.finrank_fin_fun]; exact hrn)
  let V : Set E := Subtype.val '' Φ.source
  let I : E → ℝ := fun p ↦ if hp : p ∈ U then ℓ (Φ ⟨p, hp⟩) else 0
  have hV_open : IsOpen V := hU.isOpenMap_subtype_val Φ.source hΦ_src
  have hp₀V : p₀ ∈ V := ⟨x₀, hx₀_src, rfl⟩
  have hVU : V ⊆ U := Subtype.coe_image_subset U Φ.source
  have hI_eq : ∀ z ∈ Φ.source, I (z : E) = ℓ.toContinuousLinearMap (Φ z) := fun z _ ↦ by
    simp [I]
  have hI_smooth : ContDiffOn ℝ ∞ I V := by
    have hΨ_V : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Ψ.symm : E → U₀) V :=
      (Ψ.symm.contMDiffOn.mono (by
        change V ⊆ Ψ.target
        rwa [hΨ_tgt])).of_le le_top
    have hcomp : ContDiffOn ℝ ∞ (fun p : E ↦ ℓ.toContinuousLinearMap (Φ (Ψ.symm p))) V := by
      refine contMDiffOn_iff_contDiffOn.mp ?_
      refine ℓ.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn
        (hΦ_smooth.comp hΨ_V ?_)
      rintro p ⟨z, hz, rfl⟩
      change (Ψ.symm : E → U₀) (z : E) ∈ Φ.source
      rw [hΨ_symm_apply (z : E) z.2]
      exact hz
    refine hcomp.congr fun p hpV ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hpV
    rw [hI_eq z hz, hΨ_symm_apply (z : E) z.2]
  have hfderiv_eq : ∀ (z : U₀) (hz : z ∈ Φ.source) (v : E),
      fderiv ℝ I (z : E) v = ℓ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v) := by
    intro z hz v
    have hev : I ∘ (Subtype.val : U₀ → E) =ᶠ[𝓝 z] ℓ.toContinuousLinearMap ∘ Φ := by
      filter_upwards [hΦ_src.mem_nhds hz] with w hw
      exact hI_eq w hw
    have h1 := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) hev
    have hΦd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z :=
      (hΦ_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (hΦ_src.mem_nhds hz)
    have hchain := mfderiv_comp z
      ((ℓ.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)) hΦd
    let v' : TangentSpace 𝓘(ℝ, E) z := v
    have hval := DFunLike.congr_fun h1 v'
    rw [hchain] at hval
    have hleft : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (I ∘ (Subtype.val : U₀ → E)) z v' = fderiv ℝ I (z : E) v := by
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply v']
      let v'' : TangentSpace 𝓘(ℝ, E) (z : E) := v
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) I (z : E) v'' = fderiv ℝ I (z : E) v
      rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv]
      rfl
    have hright : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ℓ.toContinuousLinearMap (Φ z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v') = ℓ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v') := by
      rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv, ℓ.toContinuousLinearMap.fderiv]
      rfl
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (I ∘ (Subtype.val : U₀ → E)) z v' =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ℓ.toContinuousLinearMap (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v') at hval
    rw [hleft, hright] at hval
    exact hval
  refine ⟨V, I, hV_open, hp₀V, hVU, hI_smooth, fun p hpV ↦ ?_, fun p hpV j ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hpV
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z).toLinearMap :=
      LinearMap.injective_iff_surjective.mp (hΦ_inj z hz)
    obtain ⟨w, hw⟩ : ∃ w : E, ℓ w ≠ 0 := by
      by_contra! h0; exact hℓ_ne (LinearMap.ext h0)
    obtain ⟨v, hv⟩ := hsurj w
    intro h0
    have hv0 : fderiv ℝ I (z : E) (v : E) = 0 :=
      (DFunLike.congr_fun h0 (v : E)).trans (zero_apply (x := (v : E)))
    have h1 : fderiv ℝ I (z : E) (v : E) = ℓ ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z).toLinearMap v) :=
      hfderiv_eq z hz (v : E)
    rw [h1, hv] at hv0
    exact hw hv0
  · obtain ⟨z, hz, rfl⟩ := hpV
    let u : TangentSpace 𝓘(ℝ, E) (z : E) := Y j (z : E)
    rw [hfderiv_eq z hz u]
    have hu' : (u : TangentSpace 𝓘(ℝ, E) z) ∈ D_U z :=
      (hD_U_iff z u).mpr
        ((TauCeti.Manifold.tangentSpaceOpenEquiv_apply z u).symm ▸ apply_mem_spanDist Y j (z : E))
    have hmap : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z u ∈ W := by
      rw [← hΦ_flat z hz]
      exact Submodule.mem_map_of_mem hu'
    exact hW_ker hmap

/-- **Local level-set parametrization (Steps 3, 6)**: if $I$ is $\mathcal{C}^\infty$ on an open
set $V \subseteq \mathbb{R}^{n+1}$ and $dI(q_0) \neq 0$ at $q_0 \in V$, then there exist an open
neighborhood $W \subseteq \mathbb{R}^n$ of $0$ and a $\mathcal{C}^\infty$ immersion
$\iota : W \to V$ with $\iota(0) = q_0$ and $I(\iota(r)) = I(q_0)$ for all $r \in W$. -/
theorem exists_levelSet_param_of_fderiv_ne_zero {n : ℕ}
    {V : Set (Fin (n + 1) → ℝ)} (hV : IsOpen V)
    {I : (Fin (n + 1) → ℝ) → ℝ} (hI : ContDiffOn ℝ ∞ I V)
    {q₀ : Fin (n + 1) → ℝ} (hq₀ : q₀ ∈ V) (hdI : fderiv ℝ I q₀ ≠ 0) :
    ∃ (W : Set (Fin n → ℝ)) (ι : (Fin n → ℝ) → (Fin (n + 1) → ℝ)),
      IsOpen W ∧ (0 : Fin n → ℝ) ∈ W ∧ ι 0 = q₀ ∧
        ContDiffOn ℝ ∞ ι W ∧ Set.MapsTo ι W V ∧
        (∀ r ∈ W, I (ι r) = I q₀) ∧
        ∀ r ∈ W, Function.Injective (fderiv ℝ ι r) := by
  classical
  have hj₀ : ∃ j₀ : Fin (n + 1), fderiv ℝ I q₀ (Pi.single j₀ 1) ≠ 0 := by
    by_contra! h0
    apply hdI
    ext v
    have hv : v = ∑ j : Fin (n + 1), v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, h0]
  obtain ⟨j₀, hj₀⟩ := hj₀
  let G : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun q ↦ Function.update q j₀ (I q)
  have hI_at : ContDiffAt ℝ ∞ I q₀ := hI.contDiffAt (hV.mem_nhds hq₀)
  have hG_smooth : ContDiffOn ℝ ∞ G V := by
    rw [contDiffOn_pi]
    intro k
    by_cases hk : k = j₀
    · subst hk
      simpa [G, Function.update_self] using hI
    · have heq : (fun q : Fin (n + 1) → ℝ ↦ G q k) = fun q ↦ q k := by
        ext q; simp [G, Function.update_of_ne hk]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k).contDiff.contDiffOn
  let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      if k = j₀ then fderiv ℝ I q₀
      else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k
  have hL_inj : Function.Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_ne : ∀ k ≠ j₀, v k = 0 := fun k hk ↦ by
      have h := congrFun hv k
      simpa [L, hk] using h
    have hv_eq : v = v j₀ • Pi.single j₀ (1 : ℝ) := by
      ext k
      by_cases hk : k = j₀
      · subst hk; simp
      · simp [hv_ne k hk, hk]
    have h0 : fderiv ℝ I q₀ v = 0 := by
      have h := congrFun hv j₀
      simpa [L] using h
    rw [hv_eq, map_smul, smul_eq_mul] at h0
    have hvj : v j₀ = 0 := (mul_eq_zero.mp h0).resolve_right hj₀
    rw [hvj, zero_smul] at hv_eq
    exact hv_eq
  have hL_surj : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hL_inj
  let eL : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  have heL_coe : (eL : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) = L := by
    ext v k; rfl
  have hG_strict : HasStrictFDerivAt G (eL : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) q₀ := by
    rw [heL_coe, hasStrictFDerivAt_pi]
    intro k
    by_cases hk : k = j₀
    · subst hk
      simpa [L, G] using hI_at.hasStrictFDerivAt (hI_at.differentiableAt (by simp)).hasFDerivAt
        (by simp)
    · have heq : (fun q : Fin (n + 1) → ℝ ↦ G q k) = fun q ↦ q k := by
        ext q; simp [G, Function.update_of_ne hk]
      rw [heq]
      simp only [hk, ↓reduceIte]
      convert (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k).hasStrictFDerivAt
        (x := q₀)
      rfl
  let φ := hG_strict.toOpenPartialHomeomorph G
  let r₀ : Fin n → ℝ := fun i ↦ q₀ (j₀.succAbove i)
  let embed : (Fin n → ℝ) → (Fin (n + 1) → ℝ) :=
    fun r ↦ Fin.insertNth j₀ (I q₀) (r + r₀)
  have hembed_zero : embed 0 = G q₀ := by
    ext k
    by_cases hk : k = j₀
    · subst hk; simp [embed, G]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      simp [embed, r₀, G]
  have hembed_cont : Continuous embed := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = j₀
    · subst hk; simp only [embed, Fin.insertNth_apply_same]; exact continuous_const
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [embed, Fin.insertNth_apply_succAbove, Pi.add_apply]
      exact (continuous_apply i).add continuous_const
  have hembed_smooth : ContDiff ℝ ∞ embed := by
    rw [contDiff_pi]
    intro k
    by_cases hk : k = j₀
    · subst hk; simp only [embed, Fin.insertNth_apply_same]; exact contDiff_const
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [embed, Fin.insertNth_apply_succAbove, Pi.add_apply]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.add
        contDiff_const
  let T : Set (Fin (n + 1) → ℝ) := φ.target ∩ φ.symm ⁻¹' V
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact Filter.inter_mem (φ.open_target.mem_nhds hy.1)
      ((φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hy.1)).preimage_mem_nhds
        (hV.mem_nhds hy.2))
  let W : Set (Fin n → ℝ) := embed ⁻¹' T
  have hW_open : IsOpen W := hT_open.preimage hembed_cont
  have h0_mem : (0 : Fin n → ℝ) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [hembed_zero]
      exact φ.map_source hG_strict.mem_toOpenPartialHomeomorph_source
    · change φ.symm (embed 0) ∈ V
      rw [hembed_zero]
      change φ.symm (φ q₀) ∈ V
      rw [φ.left_inv hG_strict.mem_toOpenPartialHomeomorph_source]
      exact hq₀
  let ι : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := φ.symm ∘ embed
  have hι_zero : ι 0 = q₀ := by
    change φ.symm (embed 0) = q₀
    rw [hembed_zero]
    exact φ.left_inv hG_strict.mem_toOpenPartialHomeomorph_source
  have hφsymm_smooth : ContDiffOn ℝ ∞ φ.symm T := by
    intro y hy
    exact (hG_strict.contDiffAt_toOpenPartialHomeomorph_symm hy.1
      (hG_smooth.contDiffAt (hV.mem_nhds hy.2))).contDiffWithinAt
  have hι_smooth : ContDiffOn ℝ ∞ ι W :=
    hφsymm_smooth.comp hembed_smooth.contDiffOn (fun _ hr ↦ hr)
  have hι_maps : Set.MapsTo ι W V := fun _ hr ↦ hr.2
  have hι_level : ∀ r ∈ W, I (ι r) = I q₀ := fun r hr ↦ by
    have hG_inv : G (ι r) = embed r := φ.right_inv hr.1
    have hcoord := congrFun hG_inv j₀
    simpa [G, embed] using hcoord
  have hι_inj : ∀ r ∈ W, Function.Injective (fderiv ℝ ι r) := by
    intro r hr
    have hev : G ∘ ι =ᶠ[𝓝 r] embed := by
      filter_upwards [hW_open.mem_nhds hr] with s hs
      exact φ.right_inv hs.1
    have hG_at : DifferentiableAt ℝ G (ι r) :=
      (hG_smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hr.2)
    have hι_at : DifferentiableAt ℝ ι r :=
      (hι_smooth.differentiableOn (by simp)).differentiableAt (hW_open.mem_nhds hr)
    have hchain := (hev.fderiv_eq).symm.trans (fderiv_comp r hG_at hι_at)
    let insertLM : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      { toFun := Fin.insertNth (α := fun _ ↦ ℝ) j₀ (0 : ℝ)
        map_add' := fun a b ↦ by
          ext k; by_cases hk : k = j₀
          · subst hk; simp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk; simp
        map_smul' := fun c a ↦ by
          ext k; by_cases hk : k = j₀
          · subst hk; simp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk; simp }
    let insertCLM : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := insertLM.toContinuousLinearMap
    have hembed_fderiv : fderiv ℝ embed r = insertCLM := by
      have heq : embed = fun x ↦ insertCLM x + Fin.insertNth j₀ (I q₀) r₀ := by
        ext x k
        by_cases hk : k = j₀
        · subst hk; simp [embed, insertCLM, insertLM]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [embed, insertCLM, insertLM]
      rw [heq]
      exact (insertCLM.hasFDerivAt.add_const _).fderiv
    intro u v huv
    have hcomp_eq : fderiv ℝ embed r u = fderiv ℝ embed r v := by
      rw [hchain]
      change fderiv ℝ G (ι r) (fderiv ℝ ι r u) = fderiv ℝ G (ι r) (fderiv ℝ ι r v)
      rw [huv]
    rw [hembed_fderiv] at hcomp_eq
    ext i
    have hi := congrFun hcomp_eq (j₀.succAbove i)
    simpa [insertCLM, insertLM] using hi
  exact ⟨W, ι, hW_open, h0_mem, hι_zero, hι_smooth, hι_maps, hι_level, hι_inj⟩

/-- Smoothness of the determinant of a matrix-valued map with smooth entries. -/
theorem contDiffOn_matrix_det {n m : ℕ} {U : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ A q i j) U) :
    ContDiffOn ℝ ∞ (fun q ↦ (A q).det) U := by
  have h : (fun q ↦ (A q).det) =
      fun q ↦ ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, A q (σ i) i := by
    ext q; rw [Matrix.det_apply']
  have hprod : ∀ σ : Equiv.Perm (Fin m),
      ContDiffOn ℝ ∞ (fun q ↦ ∏ i : Fin m, A q (σ i) i) U := fun σ ↦ by
    have hs : ∀ s : Finset (Fin m), ContDiffOn ℝ ∞ (fun q ↦ ∏ i ∈ s, A q (σ i) i) U := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using contDiffOn_const
      | insert a s ha ih =>
        have heq : (fun q ↦ ∏ i ∈ insert a s, A q (σ i) i) =
            fun q ↦ A q (σ a) a * ∏ i ∈ s, A q (σ i) i := by
          ext q; rw [Finset.prod_insert ha]
        rw [heq]; exact (hA (σ a) a).mul ih
    exact hs Finset.univ
  rw [h]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (hprod σ)

/-- Smoothness of the entrywise inverse of a smooth matrix-valued function with nonzero
determinant on `U`. -/
theorem contDiffOn_matrix_inv {n m : ℕ} {U : Set (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ A q i j) U)
    (hdet : ∀ q ∈ U, (A q).det ≠ 0) :
    ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ (A q)⁻¹ i j) U := by
  intro i j
  have hdet_cd : ContDiffOn ℝ ∞ (fun q ↦ (A q).det) U := contDiffOn_matrix_det hA
  have hadj : ContDiffOn ℝ ∞ (fun q ↦ (A q).adjugate i j) U := by
    have heq : (fun q ↦ (A q).adjugate i j) =
        fun q ↦ ((A q).updateRow j (Pi.single i (1 : ℝ))).det := by
      ext q; rw [Matrix.adjugate_apply]
    rw [heq]
    refine contDiffOn_matrix_det fun a b ↦ ?_
    by_cases ha : a = j
    · subst ha
      have hrow : (fun q ↦ (A q).updateRow a (Pi.single i (1 : ℝ)) a b) =
          fun _ ↦ (Pi.single (M := fun _ : Fin m ↦ ℝ) i (1 : ℝ) b) := by
        ext q; simp [Matrix.updateRow_self]
      rw [hrow]; exact contDiffOn_const
    · have hrow : (fun q ↦ (A q).updateRow j (Pi.single i (1 : ℝ)) a b) = fun q ↦ A q a b := by
        ext q; simp [Matrix.updateRow_ne ha]
      rw [hrow]; exact hA a b
  have hinv_eq : (fun q ↦ (A q)⁻¹ i j) = fun q ↦ (A q).det⁻¹ * (A q).adjugate i j := by
    ext q; simp [Matrix.inv_def]
  rw [hinv_eq]
  exact (hdet_cd.inv hdet).mul hadj

/-- Every injective continuous linear map `(Fin n → ℝ) →L[ℝ] (Fin m → ℝ)` admits a continuous linear
left inverse. -/
theorem exists_clm_leftInverse {n m : ℕ} (A : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (hA : Function.Injective A) :
    ∃ P : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ), P.comp A = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  obtain ⟨T, hT⟩ := (LinearMap.range A.toLinearMap).exists_isCompl
  let e := LinearEquiv.ofInjective A.toLinearMap hA
  let P : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    e.symm.toLinearMap.comp ((LinearMap.range A.toLinearMap).projectionOnto T hT)
  refine ⟨P.toContinuousLinearMap, ?_⟩
  ext v
  have hv := Submodule.projectionOnto_apply_left hT ⟨A v, LinearMap.mem_range_self _ v⟩
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', P,
    LinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [hv]
  exact congrFun (e.symm_apply_apply v) _

/-- If smooth vector fields `V₁, W₁` on an open set `W ⊆ ℝ^n` are `ψ`-related to smooth vector
fields `V₂, W₂` on an open set `U ⊆ ℝ^m`, then `[V₁, W₁]` is `ψ`-related to `[V₂, W₂]`. -/
theorem fderiv_lieBracket_of_related {n m : ℕ}
    {W : Set (Fin n → ℝ)} (hW : IsOpen W)
    {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → (Fin m → ℝ)} (hψ : ContDiffOn ℝ ∞ ψ W) (hψU : Set.MapsTo ψ W U)
    {V₁ W₁ : (Fin n → ℝ) → (Fin n → ℝ)} {V₂ W₂ : (Fin m → ℝ) → (Fin m → ℝ)}
    (hV₁ : ContDiffOn ℝ ∞ V₁ W) (hW₁ : ContDiffOn ℝ ∞ W₁ W)
    (hV₂ : ContDiffOn ℝ ∞ V₂ U) (hW₂ : ContDiffOn ℝ ∞ W₂ U)
    (hrelV : ∀ q ∈ W, fderiv ℝ ψ q (V₁ q) = V₂ (ψ q))
    (hrelW : ∀ q ∈ W, fderiv ℝ ψ q (W₁ q) = W₂ (ψ q))
    {q : Fin n → ℝ} (hq : q ∈ W) :
    fderiv ℝ ψ q (VectorField.lieBracket ℝ V₁ W₁ q) =
      VectorField.lieBracket ℝ V₂ W₂ (ψ q) := by
  have hψ_at : ContDiffAt ℝ ∞ ψ q := hψ.contDiffAt (hW.mem_nhds hq)
  have hDψ_at : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    (hψ_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  have hV₁_at : DifferentiableAt ℝ V₁ q :=
    (hV₁.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq)
  have hW₁_at : DifferentiableAt ℝ W₁ q :=
    (hW₁.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq)
  have hV₂_at : DifferentiableAt ℝ V₂ (ψ q) :=
    (hV₂.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hψU hq))
  have hW₂_at : DifferentiableAt ℝ W₂ (ψ q) :=
    (hW₂.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hψU hq))
  have h_chain_eq : ∀ {A₁ : (Fin n → ℝ) → (Fin n → ℝ)} {A₂ : (Fin m → ℝ) → (Fin m → ℝ)},
      DifferentiableAt ℝ A₁ q → DifferentiableAt ℝ A₂ (ψ q) →
      (∀ x ∈ W, fderiv ℝ ψ x (A₁ x) = A₂ (ψ x)) → ∀ u : Fin n → ℝ,
        fderiv ℝ (fderiv ℝ ψ) q u (A₁ q) + fderiv ℝ ψ q (fderiv ℝ A₁ q u) =
          fderiv ℝ A₂ (ψ q) (fderiv ℝ ψ q u) := by
    intro A₁ A₂ hA₁ hA₂ hrel u
    have hL := hDψ_at.hasFDerivAt.clm_apply hA₁.hasFDerivAt
    have hR := hA₂.hasFDerivAt.comp q (hψ_at.differentiableAt (by simp)).hasFDerivAt
    have hev : (fun x ↦ fderiv ℝ ψ x (A₁ x)) =ᶠ[𝓝 q] (fun x ↦ A₂ (ψ x)) :=
      Filter.eventually_of_mem (hW.mem_nhds hq) hrel
    have hfd : fderiv ℝ (fun x ↦ fderiv ℝ ψ x (A₁ x)) q = fderiv ℝ A₂ (ψ q) ∘SL fderiv ℝ ψ q :=
      hev.fderiv_eq.trans hR.fderiv
    rw [hL.fderiv] at hfd
    have hv := DFunLike.congr_fun hfd u
    simp only [add_apply, ContinuousLinearMap.comp_apply] at hv
    rw [add_comm]
    exact hv
  have h1 := h_chain_eq hW₁_at hW₂_at hrelW (V₁ q)
  have h2 := h_chain_eq hV₁_at hV₂_at hrelV (W₁ q)
  rw [hrelV q hq] at h1
  rw [hrelW q hq] at h2
  have hsymm : fderiv ℝ (fderiv ℝ ψ) q (V₁ q) (W₁ q) = fderiv ℝ (fderiv ℝ ψ) q (W₁ q) (V₁ q) :=
    hψ_at.isSymmSndFDerivAt (by simp) (V₁ q) (W₁ q)
  dsimp only [VectorField.lieBracket]
  rw [map_sub, ← h1, ← h2, hsymm]
  abel

/-- Pulling back a smooth involutive rank-`r` distribution frame `Y` on an open set `U ⊆ ℝ^m`
along a smooth immersion `ψ : W → U` (where `W ⊆ ℝ^n` is open and `r < n`) whose differential
range contains `Y j (ψ q)` at every `q ∈ W` yields an open neighborhood `V ⊆ W` of `q₀`, a
smooth function `I : (Fin n → ℝ) → ℝ` on `V` with `fderiv ℝ I q ≠ 0` on `V`, and a
`ψ`-related smooth rank-`r` distribution frame `Y_tilde` on `V` annihilating `dI`. -/
theorem exists_pullback_firstIntegral_of_involutive_rank_lt {n m r : ℕ}
    {W : Set (Fin n → ℝ)} (hW : IsOpen W)
    {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {ψ : (Fin n → ℝ) → (Fin m → ℝ)} (hψ : ContDiffOn ℝ ∞ ψ W)
    (hψU : Set.MapsTo ψ W U) (hψ_inj : ∀ q ∈ W, Function.Injective (fderiv ℝ ψ q))
    {Y : Fin r → (Fin m → ℝ) → (Fin m → ℝ)}
    (hY_frame : IsSmoothRankDistributionOn U Y)
    (hY_inv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, Fin m → ℝ) (spanDist Y) U)
    (hY_mem : ∀ q ∈ W, ∀ j : Fin r, Y j (ψ q) ∈ LinearMap.range (fderiv ℝ ψ q).toLinearMap)
    (hr : r < n) {q₀ : Fin n → ℝ} (hq₀ : q₀ ∈ W) :
    ∃ (V : Set (Fin n → ℝ)) (I : (Fin n → ℝ) → ℝ)
      (Y_tilde : Fin r → (Fin n → ℝ) → (Fin n → ℝ)),
      IsOpen V ∧ q₀ ∈ V ∧ V ⊆ W ∧ ContDiffOn ℝ ∞ I V ∧
        (∀ q ∈ V, fderiv ℝ I q ≠ 0) ∧
        IsSmoothRankDistributionOn V Y_tilde ∧
        (∀ q ∈ V, ∀ j : Fin r, fderiv ℝ ψ q (Y_tilde j q) = Y j (ψ q)) ∧
        (∀ q ∈ V, ∀ j : Fin r, fderiv ℝ I q (Y_tilde j q) = 0) := by
  classical
  obtain ⟨P, hP⟩ := exists_clm_leftInverse (fderiv ℝ ψ q₀) (hψ_inj q₀ hq₀)
  let F : (Fin n → ℝ) → (Fin n → ℝ) := P ∘ ψ
  have hF_smooth : ContDiffOn ℝ ∞ F W := P.contDiff.contDiffOn.comp hψ (Set.mapsTo_univ _ _)
  let M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun q i j ↦ fderiv ℝ F q (Pi.single j 1) i
  have hM_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ M q i j) W := fun i j ↦ by
    have hfd : ContDiffOn ℝ ∞ (fun q ↦ fderiv ℝ F q) W := by
      refine (hF_smooth.fderivWithin hW.uniqueDiffOn (m := (⊤ : ℕ∞)) (by simp)).congr ?_
      intro q hq
      exact (fderivWithin_of_isOpen hW hq).symm
    let evalCLM : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j (1 : ℝ)))
    exact evalCLM.contDiff.contDiffOn.comp hfd (Set.mapsTo_univ _ _)
  have hM_q₀ : M q₀ = 1 := by
    ext i j
    have hψ_at : DifferentiableAt ℝ ψ q₀ :=
      (hψ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq₀)
    have hF_fd : fderiv ℝ F q₀ = P.comp (fderiv ℝ ψ q₀) := by
      rw [show F = P ∘ ψ from rfl, fderiv_comp q₀ P.differentiableAt hψ_at, P.fderiv]
    simp only [M, hF_fd, hP, ContinuousLinearMap.id_apply, Matrix.one_apply, Pi.single_apply]
  have hdet_smooth : ContDiffOn ℝ ∞ (fun q ↦ (M q).det) W := contDiffOn_matrix_det hM_smooth
  let W' : Set (Fin n → ℝ) := W ∩ (fun q ↦ (M q).det) ⁻¹' {x : ℝ | x ≠ 0}
  have hW'_open : IsOpen W' := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have hcont : ContinuousAt (fun x ↦ (M x).det) q :=
      hdet_smooth.continuousOn.continuousAt (hW.mem_nhds hq.1)
    exact Filter.inter_mem (hW.mem_nhds hq.1) (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hq.2))
  have hq₀W' : q₀ ∈ W' := ⟨hq₀, by simp [hM_q₀]⟩
  have hW'W : W' ⊆ W := Set.inter_subset_left
  let Y_tilde : Fin r → (Fin n → ℝ) → (Fin n → ℝ) := fun j q ↦ (M q)⁻¹.mulVec (P (Y j (ψ q)))
  have hM_mulVec : ∀ q (v : Fin n → ℝ), (M q).mulVec v = fderiv ℝ F q v := fun q v ↦ by
    ext i
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, mul_comm]
  have hrel : ∀ q ∈ W', ∀ j : Fin r, fderiv ℝ ψ q (Y_tilde j q) = Y j (ψ q) := by
    intro q hq j
    obtain ⟨u, hu⟩ := hY_mem q hq.1 j
    have hu' : fderiv ℝ ψ q u = Y j (ψ q) := hu
    have hψ_at : DifferentiableAt ℝ ψ q :=
      (hψ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hq.1)
    have hF_fd : fderiv ℝ F q = P.comp (fderiv ℝ ψ q) := by
      rw [show F = P ∘ ψ from rfl, fderiv_comp q P.differentiableAt hψ_at, P.fderiv]
    have hMu : (M q).mulVec u = P (Y j (ψ q)) := by
      rw [hM_mulVec, hF_fd, ContinuousLinearMap.comp_apply, hu']
    have hMY : (M q).mulVec (Y_tilde j q) = P (Y j (ψ q)) := by
      simp only [Y_tilde, Matrix.mulVec_mulVec]
      rw [Matrix.mul_nonsing_inv (M q) (isUnit_iff_ne_zero.mpr hq.2), Matrix.one_mulVec]
    have hu_eq : u = Y_tilde j q := by
      have hdiff : (M q).mulVec (u - Y_tilde j q) = 0 := by
        rw [Matrix.mulVec_sub, hMu, hMY, sub_self]
      have hmul := congrArg ((M q)⁻¹.mulVec) hdiff
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (M q) (isUnit_iff_ne_zero.mpr hq.2),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact sub_eq_zero.mp hmul
    rw [← hu_eq]
    exact hu'
  have hMinv_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ (M q)⁻¹ i j) W' :=
    contDiffOn_matrix_inv (fun i j ↦ (hM_smooth i j).mono hW'W) fun _ hq ↦ hq.2
  have hYtilde_frame : IsSmoothRankDistributionOn W' Y_tilde := by
    rw [isSmoothRankDistributionOn_iff]
    refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
    · rw [contDiffOn_pi]
      intro i
      have heq : (fun q ↦ Y_tilde j q i) =
          fun q ↦ ∑ s : Fin n, (M q)⁻¹ i s * P (Y j (ψ q)) s := by
        ext q; simp [Y_tilde, Matrix.mulVec, dotProduct]
      rw [heq]
      refine ContDiffOn.sum fun s _ ↦ (hMinv_smooth i s).mul ?_
      have hY_cd : ContDiffOn ℝ ∞ (fun q ↦ P (Y j (ψ q))) W' :=
        P.contDiff.contDiffOn.comp ((hY_frame.contDiffOn j).comp (hψ.mono hW'W)
          (hψU.mono_left hW'W)) (Set.mapsTo_univ _ _)
      let projR : (Fin n → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) s
      exact projR.contDiff.contDiffOn.comp hY_cd (Set.mapsTo_univ _ _)
    · have hliY : LinearIndependent ℝ (fun j : Fin r ↦ Y j (ψ q)) :=
        hY_frame.linearIndependent (hψU hq.1)
      refine LinearIndependent.of_comp (fderiv ℝ ψ q).toLinearMap ?_
      convert hliY using 1
      ext j i
      exact congrFun (hrel q hq j) i
  have hYtilde_inv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, Fin n → ℝ)
      (spanDist Y_tilde) W' := by
    rw [isInvolutiveDistributionOn_iff_lieBracketWithin_mem hW'_open hYtilde_frame]
    intro a b q hq
    rw [VectorField.lieBracketWithin, fderivWithin_of_isOpen hW'_open hq,
      fderivWithin_of_isOpen hW'_open hq]
    have hrel_ab := fderiv_lieBracket_of_related hW'_open hU (hψ.mono hW'W) (hψU.mono_left hW'W)
      (hYtilde_frame.contDiffOn a) (hYtilde_frame.contDiffOn b)
      (hY_frame.contDiffOn a) (hY_frame.contDiffOn b)
      (fun q' hq' ↦ hrel q' hq' a) (fun q' hq' ↦ hrel q' hq' b) hq
    have hY_mem' : VectorField.lieBracket ℝ (Y a) (Y b) (ψ q) ∈ spanDist Y (ψ q) := by
      have hinv_mem := (isInvolutiveDistributionOn_iff_lieBracketWithin_mem hU hY_frame).mp hY_inv
        a b (ψ q) (hψU hq.1)
      simpa [VectorField.lieBracketWithin, fderivWithin_of_isOpen hU (hψU hq.1),
        VectorField.lieBracket] using hinv_mem
    have hspan_map : spanDist Y (ψ q) =
        Submodule.map (fderiv ℝ ψ q).toLinearMap (spanDist Y_tilde q) := by
      rw [spanDist_def, spanDist_def, Submodule.map_span]
      congr 1; ext w
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨Y_tilde j q, ⟨j, rfl⟩, hrel q hq j⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, (hrel q hq j).symm⟩
    rw [← hrel_ab, hspan_map] at hY_mem'
    obtain ⟨u, hu_mem, hu_eq⟩ := hY_mem'
    have hinj' : VectorField.lieBracket ℝ (Y_tilde a) (Y_tilde b) q = u :=
      hψ_inj q hq.1 hu_eq.symm
    have hmem : VectorField.lieBracket ℝ (Y_tilde a) (Y_tilde b) q ∈ spanDist Y_tilde q :=
      hinj' ▸ hu_mem
    exact hmem
  obtain ⟨V, I, hV_open, hq₀V, hVW', hI_smooth, hdI_ne, hYtilde_ker⟩ :=
    exists_firstIntegral_of_involutive_rank_lt hW'_open hYtilde_frame hYtilde_inv hr hq₀W'
  exact ⟨V, I, Y_tilde, hV_open, hq₀V, hVW'.trans hW'W, hI_smooth, hdI_ne,
    hYtilde_frame.mono hVW', fun q hq j ↦ hrel q (hVW' hq) j, hYtilde_ker⟩

private lemma exists_local_inverse_of_strictMonoOn {f : ℝ → ℝ} {a b s₀ : ℝ}
    (ha : a < s₀) (hb : s₀ < b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : ∀ s ∈ Ioo a b, HasDerivAt f (deriv f s) s)
    (hdf : ∀ s ∈ Ioo a b, deriv f s ≠ 0) (hf_mono : StrictMonoOn f (Icc a b)) :
    ∃ (J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen J ∧ f s₀ ∈ J ∧ Set.MapsTo τ J (Ioo a b) ∧ DifferentiableOn ℝ τ J ∧
        τ (f s₀) = s₀ ∧ ∀ z ∈ J, f (τ z) = z := by
  classical
  let J : Set ℝ := Ioo (f a) (f b)
  have hJ_open : IsOpen J := isOpen_Ioo
  have hab : a ≤ b := (ha.trans hb).le
  have hs₀J : f s₀ ∈ J :=
    ⟨hf_mono ⟨le_rfl, hab⟩ ⟨ha.le, hb.le⟩ ha, hf_mono ⟨ha.le, hb.le⟩ ⟨hab, le_rfl⟩ hb⟩
  have hex : ∀ z ∈ J, ∃ s ∈ Ioo a b, f s = z := by
    intro z hz
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      intermediate_value_Icc hab hf_cont ⟨hz.1.le, hz.2.le⟩
    refine ⟨s, ⟨lt_of_le_of_ne hs_mem.1 ?_, lt_of_le_of_ne hs_mem.2 ?_⟩, hs_eq⟩
    · rintro rfl; exact hz.1.ne hs_eq
    · rintro rfl; exact hz.2.ne hs_eq.symm
  let τ : ℝ → ℝ := fun z ↦ if hz : z ∈ J then Classical.choose (hex z hz) else s₀
  have hτ_maps : Set.MapsTo τ J (Ioo a b) := fun z hz ↦ by
    dsimp only [τ]; split_ifs; exact (Classical.choose_spec (hex z hz)).1
  have hτ_right : ∀ z ∈ J, f (τ z) = z := fun z hz ↦ by
    dsimp only [τ]; split_ifs; exact (Classical.choose_spec (hex z hz)).2
  have hτ_s₀ : τ (f s₀) = s₀ := by
    have hmem := hτ_maps hs₀J
    exact hf_mono.injOn ⟨hmem.1.le, hmem.2.le⟩ ⟨ha.le, hb.le⟩ (hτ_right _ hs₀J)
  have hτ_diff : DifferentiableOn ℝ τ J := by
    intro z hz
    have hs_mem : τ z ∈ Ioo a b := hτ_maps hz
    have hcont : ContinuousAt τ z := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      let ε' : ℝ := min (ε / 2) (min (τ z - a) (b - τ z))
      have hε' : 0 < ε' :=
        lt_min (half_pos hε) (lt_min (sub_pos.mpr hs_mem.1) (sub_pos.mpr hs_mem.2))
      have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
      have hε'2 : ε' ≤ τ z - a := (min_le_right _ _).trans (min_le_left _ _)
      have hε'3 : ε' ≤ b - τ z := (min_le_right _ _).trans (min_le_right _ _)
      let u : ℝ := τ z - ε' / 2
      let v : ℝ := τ z + ε' / 2
      have hau : a < u := by dsimp [u]; linarith
      have hvb : v < b := by dsimp [v]; linarith
      have hu_mem : u ∈ Icc a b := ⟨hau.le, by dsimp [u]; linarith [hs_mem.2]⟩
      have hv_mem : v ∈ Icc a b := ⟨by dsimp [v]; linarith [hs_mem.1], hvb.le⟩
      have hfu : f u < z := by
        rw [← hτ_right z hz]
        exact hf_mono hu_mem ⟨hs_mem.1.le, hs_mem.2.le⟩ (by dsimp [u]; linarith)
      have hfv : z < f v := by
        rw [← hτ_right z hz]
        exact hf_mono ⟨hs_mem.1.le, hs_mem.2.le⟩ hv_mem (by dsimp [v]; linarith)
      refine ⟨min (z - f u) (f v - z), lt_min (sub_pos.mpr hfu) (sub_pos.mpr hfv), fun {w} hw ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hw
      have hlo : min (z - f u) (f v - z) ≤ z - f u := min_le_left _ _
      have hhi : min (z - f u) (f v - z) ≤ f v - z := min_le_right _ _
      have hw_lo : f u < w := by linarith
      have hw_hi : w < f v := by linarith
      have hwJ : w ∈ J :=
        ⟨(hf_mono ⟨le_rfl, hab⟩ hu_mem hau).trans hw_lo,
          hw_hi.trans (hf_mono hv_mem ⟨hab, le_rfl⟩ hvb)⟩
      have hτw_mem : τ w ∈ Icc a b := ⟨(hτ_maps hwJ).1.le, (hτ_maps hwJ).2.le⟩
      have hlt_u : u < τ w := (hf_mono.lt_iff_lt hu_mem hτw_mem).mp (by rwa [hτ_right w hwJ])
      have hlt_v : τ w < v := (hf_mono.lt_iff_lt hτw_mem hv_mem).mp (by rwa [hτ_right w hwJ])
      rw [Real.dist_eq, abs_lt]
      dsimp [u, v] at hlt_u hlt_v
      constructor <;> linarith
    have hev : ∀ᶠ w in 𝓝 z, f (τ w) = w := Filter.eventually_of_mem (hJ_open.mem_nhds hz) hτ_right
    have hderiv := HasDerivAt.of_local_left_inverse hcont (hf_diff _ hs_mem) (hdf _ hs_mem) hev
    exact hderiv.differentiableAt.differentiableWithinAt
  exact ⟨J, τ, hJ_open, hs₀J, hτ_maps, hτ_diff, hτ_s₀, hτ_right⟩

/-- **1D local inverse theorem from nonvanishing derivative**: if $f : \mathbb{R} \to \mathbb{R}$
is differentiable on an open set $S \subseteq \mathbb{R}$ with $f'(s) \neq 0$ on $S$, then
around $s_0 \in S$ there exist an open neighborhood $J \subseteq \mathbb{R}$ of $f(s_0)$ and a
local inverse $\tau : J \to S$ differentiable on $J$ such that $\tau(f(s_0)) = s_0$ and
$f(\tau(z)) = z$ for all $z \in J$. -/
theorem exists_local_inverse_of_deriv_ne_zero {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hf : DifferentiableOn ℝ f S) {s₀ : ℝ} (hs₀ : s₀ ∈ S)
    (hdf : ∀ s ∈ S, deriv f s ≠ 0) :
    ∃ (J : Set ℝ) (τ : ℝ → ℝ),
      IsOpen J ∧ f s₀ ∈ J ∧ Set.MapsTo τ J S ∧ DifferentiableOn ℝ τ J ∧
        τ (f s₀) = s₀ ∧ ∀ z ∈ J, f (τ z) = z := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS s₀ hs₀
  let δ : ℝ := r / 2
  let a : ℝ := s₀ - δ
  let b : ℝ := s₀ + δ
  have ha : a < s₀ := by dsimp [a, δ]; linarith
  have hb : s₀ < b := by dsimp [b, δ]; linarith
  have hab_sub : Icc a b ⊆ S := fun s hs ↦ by
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b, δ] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn.mono hab_sub
  have hf_diff : ∀ s ∈ Ioo a b, HasDerivAt f (deriv f s) s := fun s hs ↦
    (hf.differentiableAt (hS.mem_nhds (hab_sub ⟨hs.1.le, hs.2.le⟩))).hasDerivAt
  have hdf_oo : ∀ s ∈ Ioo a b, deriv f s ≠ 0 := fun s hs ↦ hdf s (hab_sub ⟨hs.1.le, hs.2.le⟩)
  have hf_inj : Set.InjOn f (Icc a b) := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | rfl | hlt
    · obtain ⟨c, hc_oo, hc0⟩ := exists_deriv_eq_zero hlt
        (hf_cont.mono (Icc_subset_Icc hx.1 hy.2)) hxy
      exact absurd hc0 (hdf_oo c ⟨lt_of_le_of_lt hx.1 hc_oo.1, lt_of_lt_of_le hc_oo.2 hy.2⟩)
    · rfl
    · obtain ⟨c, hc_oo, hc0⟩ := exists_deriv_eq_zero hlt
        (hf_cont.mono (Icc_subset_Icc hy.1 hx.2)) hxy.symm
      exact absurd hc0 (hdf_oo c ⟨lt_of_le_of_lt hy.1 hc_oo.1, lt_of_lt_of_le hc_oo.2 hx.2⟩)
  have strictMono_of_lt : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) → Set.InjOn g (Icc a b) →
      g a < g b → StrictMonoOn g (Icc a b) := by
    intro g hg_cont hg_inj hgab x hx y hy hxy
    by_contra hle
    push Not at hle
    have hlt : g y < g x := lt_of_le_of_ne hle fun heq ↦ hxy.ne (hg_inj hx hy heq.symm)
    by_cases hga : g a < g x
    · by_cases hgay : g a < g y
      · obtain ⟨c, hc, hcg⟩ := intermediate_value_Icc hx.1
          (hg_cont.mono (Icc_subset_Icc le_rfl hx.2)) (⟨hgay.le, hlt.le⟩ : g y ∈ Icc (g a) (g x))
        have hcy := hg_inj (Icc_subset_Icc le_rfl hx.2 hc) hy hcg
        linarith [hc.2]
      · push Not at hgay
        obtain ⟨c, hc, hcg⟩ := intermediate_value_Icc hy.2
          (hg_cont.mono (Icc_subset_Icc hy.1 le_rfl)) (⟨hgay, hgab.le⟩ : g a ∈ Icc (g y) (g b))
        have hca := hg_inj (Icc_subset_Icc hy.1 le_rfl hc) ⟨le_rfl, (ha.trans hb).le⟩ hcg
        linarith [hc.1, hx.1]
    · push Not at hga
      obtain ⟨c, hc, hcg⟩ := intermediate_value_Icc hy.2 (hg_cont.mono (Icc_subset_Icc hy.1 le_rfl))
        (⟨hlt.le.trans hga, hgab.le⟩ : g a ∈ Icc (g y) (g b))
      have hca := hg_inj (Icc_subset_Icc hy.1 le_rfl hc) ⟨le_rfl, (ha.trans hb).le⟩ hcg
      linarith [hc.1, hx.1]
  rcases lt_or_gt_of_ne (fun heq ↦ (ha.trans hb).ne (hf_inj ⟨le_rfl, (ha.trans hb).le⟩
      ⟨(ha.trans hb).le, le_rfl⟩ heq)) with hlt | hgt
  · obtain ⟨J, τ, hJ, hs₀J, hτ_maps, hτ_diff, hτ_s₀, hτ_right⟩ :=
      exists_local_inverse_of_strictMonoOn ha hb hf_cont hf_diff hdf_oo
        (strictMono_of_lt hf_cont hf_inj hlt)
    exact ⟨J, τ, hJ, hs₀J, hτ_maps.mono_right (fun s hs ↦ hab_sub ⟨hs.1.le, hs.2.le⟩),
      hτ_diff, hτ_s₀, hτ_right⟩
  · have hnf_cont : ContinuousOn (-f) (Icc a b) := hf_cont.neg
    have hnf_inj : Set.InjOn (-f) (Icc a b) := fun x hx y hy hxy ↦
      hf_inj hx hy (neg_inj.mp hxy)
    have hnf_mono : StrictMonoOn (-f) (Icc a b) :=
      strictMono_of_lt hnf_cont hnf_inj (neg_lt_neg hgt)
    have hnf_diff : ∀ s ∈ Ioo a b, HasDerivAt (-f) (deriv (-f) s) s := fun s hs ↦ by
      have hd := (hf_diff s hs).neg
      rwa [← deriv.neg] at hd
    have hndf_oo : ∀ s ∈ Ioo a b, deriv (-f) s ≠ 0 := fun s hs ↦ by
      rw [deriv.neg, neg_ne_zero]; exact hdf_oo s hs
    obtain ⟨J', τ', hJ', hs₀J', hτ'_maps, hτ'_diff, hτ'_s₀, hτ'_right⟩ :=
      exists_local_inverse_of_strictMonoOn ha hb hnf_cont hnf_diff hndf_oo hnf_mono
    let J : Set ℝ := Neg.neg ⁻¹' J'
    let τ : ℝ → ℝ := fun z ↦ τ' (-z)
    have hJ_open : IsOpen J := hJ'.preimage continuous_neg
    refine ⟨J, τ, hJ_open, hs₀J', fun z hz ↦ hab_sub ⟨(hτ'_maps hz).1.le, (hτ'_maps hz).2.le⟩,
      ?_, hτ'_s₀, fun z hz ↦ ?_⟩
    · intro z hz
      exact ((hτ'_diff.differentiableAt (hJ'.mem_nhds hz)).comp z
        differentiableAt_id.neg).differentiableWithinAt
    · have h := hτ'_right (-z) hz
      dsimp only [Pi.neg_apply] at h
      exact neg_inj.mp h

/-- Evaluation of `dFunc f Set.univ` at `p` on a single tangent vector `v`. -/
theorem dFunc_apply_univ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (p v : Fin n → ℝ) :
    dFunc f Set.univ p ![v] = fderiv ℝ f p v := by
  rw [dFunc_apply, fderivWithin_univ]
  rfl

/-- **Wedge-zero criterion for $1$-forms**: if $\beta(p) \neq 0$, then
$(\alpha \wedge \beta)(p) = 0$ if and only if $\ker \beta(p) \subseteq \ker \alpha(p)$. -/
theorem wedgeForm_one_one_eq_zero_iff {n : ℕ} (α β : DiffForm n 1) (p : Fin n → ℝ)
    (hβ : β p ≠ 0) :
    wedgeForm α β p = 0 ↔ oneFormKer β p ≤ oneFormKer α p := by
  have hex : ∃ v₀ : Fin n → ℝ, β p ![v₀] ≠ 0 := by
    by_contra! hall
    apply hβ; ext w
    have hw : w = ![w 0] := by ext k; fin_cases k; rfl
    rw [hw]; exact hall (w 0)
  obtain ⟨v₀, hv₀⟩ := hex
  refine ⟨fun h v hv ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_oneFormKer_iff] at hv ⊢
    let v' : Fin n → ℝ := v
    have h0 : wedgeForm α β p ![v', v₀] = 0 := by simp [h]
    rw [wedgeForm_apply_one_one, hv, mul_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hv₀
  · ext u
    have hu : u = ![u 0, u 1] := by ext k; fin_cases k <;> rfl
    rw [hu]
    change wedgeForm α β p ![u 0, u 1] = 0
    rw [wedgeForm_apply_one_one]
    set v : Fin n → ℝ := u 0
    set w : Fin n → ℝ := u 1
    let z : TangentSpace 𝓘(ℝ, Fin n → ℝ) p := β p ![w] • v - β p ![v] • w
    have hz_mem : z ∈ oneFormKer β p := by
      rw [mem_oneFormKer_iff, ← oneFormToCLM_apply]
      simp only [map_sub, map_smul, smul_eq_mul, oneFormToCLM_apply]
      ring
    have hzα : α p ![z] = 0 := mem_oneFormKer_iff.mp (hle hz_mem)
    rw [← oneFormToCLM_apply] at hzα
    simp only [map_sub, map_smul, smul_eq_mul, oneFormToCLM_apply] at hzα
    linarith

/-- Level set $\Sigma_{(C)} = \{p \in \mathbb{R}^n \mid I(p) = C\}$ of a scalar function $I$. -/
def levelSet {n : ℕ} (I : (Fin n → ℝ) → ℝ) (C : ℝ) : Set (Fin n → ℝ) :=
  {p | I p = C}

/-- Unfolding formula for `levelSet`. -/
theorem levelSet_def {n : ℕ} (I : (Fin n → ℝ) → ℝ) (C : ℝ) :
    levelSet I C = {p | I p = C} := by rfl

/-- Membership in `levelSet I C` is equality `I p = C`. -/
@[simp, grind =]
theorem mem_levelSet_iff {n : ℕ} {I : (Fin n → ℝ) → ℝ} {C : ℝ} {p : Fin n → ℝ} :
    p ∈ levelSet I C ↔ I p = C := by rfl

/-- If $I \circ \iota$ is locally constant near $q$, then its Fréchet derivative at $q$ vanishes. -/
theorem fderiv_comp_eq_zero_of_eventuallyEq_const {k n : ℕ} {I : (Fin n → ℝ) → ℝ}
    {ι : (Fin k → ℝ) → (Fin n → ℝ)} {q : Fin k → ℝ} {C : ℝ}
    (hconst : ∀ᶠ r in 𝓝 q, I (ι r) = C) :
    fderiv ℝ (I ∘ ι) q = 0 :=
  (Filter.EventuallyEq.fderiv_eq hconst).trans (fderiv_const_apply C)

/-- **Pullback annihilation on level sets (Steps 3–4)**: if $dI(\iota(q)) \neq 0$,
$(dI \wedge \eta)(\iota(q)) = 0$, and $D(I \circ \iota)(q) = 0$ (for instance when $\iota$ maps a
neighborhood of $q$ into a level set $\{I = C\}$), then $(\iota^* \eta)(q) = 0$. -/
theorem pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero {k n : ℕ} {η : DiffForm n 1}
    {I : (Fin n → ℝ) → ℝ} {ι : (Fin k → ℝ) → (Fin n → ℝ)} {q : Fin k → ℝ}
    (hI : DifferentiableAt ℝ I (ι q)) (hι : DifferentiableAt ℝ ι q)
    (hcomp0 : fderiv ℝ (I ∘ ι) q = 0) (hdI : fderiv ℝ I (ι q) ≠ 0)
    (hwedge : wedgeForm (dFunc I Set.univ) η (ι q) = 0) :
    pullbackForm ι η q = 0 := by
  have hdI_form : dFunc I Set.univ (ι q) ≠ 0 := by
    intro h0
    apply hdI; ext v
    have hv : dFunc I Set.univ (ι q) ![v] = 0 := by simp [h0]
    rwa [dFunc_apply_univ] at hv
  have hwedge_symm : wedgeForm η (dFunc I Set.univ) (ι q) = 0 := by
    ext u
    have hu : u = ![u 0, u 1] := by ext r; fin_cases r <;> rfl
    have h0 : wedgeForm (dFunc I Set.univ) η (ι q) ![u 0, u 1] = 0 :=
      congrFun (congrArg DFunLike.coe hwedge) ![u 0, u 1]
    rw [hu]
    change wedgeForm η (dFunc I Set.univ) (ι q) ![u 0, u 1] = 0
    rw [wedgeForm_apply_one_one]
    rw [wedgeForm_apply_one_one] at h0
    linarith
  have hker := (wedgeForm_one_one_eq_zero_iff η (dFunc I Set.univ) (ι q) hdI_form).mp hwedge_symm
  ext u
  change pullbackForm ι η q u = 0
  rw [pullbackForm_apply]
  have hu : (fun i : Fin 1 ↦ fderiv ℝ ι q (u i)) = ![fderiv ℝ ι q (u 0)] := by
    ext r; fin_cases r; rfl
  rw [hu]
  let w0 : TangentSpace 𝓘(ℝ, Fin n → ℝ) (ι q) := fderiv ℝ ι q (u 0)
  have hw0 : w0 ∈ oneFormKer (dFunc I Set.univ) (ι q) := by
    rw [mem_oneFormKer_iff, dFunc_apply_univ]
    have hchain := fderiv_comp q hI hι
    have hval := DFunLike.congr_fun hchain (u 0)
    rw [ContinuousLinearMap.comp_apply] at hval
    rw [← hval, hcomp0, zero_apply]
  exact mem_oneFormKer_iff.mp (hker hw0)

/-- Congruence of `IsODESolutionOn` along functions agreeing on an open domain `J`. -/
theorem IsODESolutionOn.congr {m : ℕ} {φ : JetSpace m → ℝ} {U : Set (JetSpace m)}
    {y₁ y₂ : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hsol : IsODESolutionOn φ U y₁ J)
    (hy : Set.EqOn y₁ y₂ J) : IsODESolutionOn φ U y₂ J := by
  have hev : ∀ z ∈ J, y₁ =ᶠ[𝓝 z] y₂ := fun z hz ↦ hy.eventuallyEq_of_mem (hJ.mem_nhds hz)
  have hiter : ∀ (k : ℕ) {z : ℝ} (hz : z ∈ J),
      iteratedDerivWithin k y₁ J z = iteratedDerivWithin k y₂ J z := by
    intro k z hz
    rw [iteratedDerivWithin, iteratedDerivWithin, iteratedFDerivWithin_of_isOpen k hJ hz,
      iteratedFDerivWithin_of_isOpen k hJ hz]
    exact (hev z hz).iteratedDeriv_eq k
  have hprol : ∀ z ∈ J, jetProlong m y₁ J z = jetProlong m y₂ J z := by
    intro z hz; ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp
    · simp [hiter k.val hz]
  rw [isODESolutionOn_iff] at hsol ⊢
  refine ⟨hsol.1.congr hy.symm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← hprol z hz]; exact hsol.2.1 z hz
  · rw [← hiter m hz, ← hprol z hz]; exact hsol.2.2 z hz

attribute [nolint defsWithUnderscore] levelSet

end Papers.arxiv_2507_07112
