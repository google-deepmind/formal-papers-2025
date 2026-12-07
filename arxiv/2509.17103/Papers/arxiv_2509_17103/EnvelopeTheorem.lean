module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "Clarke Differentials and the
   Envelope Theorem in Dynamic Programming", arXiv:2509.17103v4, https://arxiv.org/abs/2509.17103v4,
   DOI: https://doi.org/10.23952/cot.2027.1. Original paper copyright (c) 2025 Yuhki Hosoya,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
public import PaperLib.Topology.Semicontinuity.BergeMaximum
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2509_17103.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Clarke Envelope Theorems in Deterministic Dynamic Programming

Formalization of Section 3.2 of Yuhki Hosoya, *Clarke Differentials and the Envelope Theorem in
Dynamic Programming* (`arXiv:2509.17103`, `sagara2.tex`):

1. **Weak-* Clarke envelope duality**: Hahn–Banach separation upgrading directional upper bounds
   into `VariationalAnalysis.weakStarClosure` convex-hull inclusions.
2. **Barrier neighborhood criterion** (`neighborhood_policy_subset_of_continuous_barrier`):
   sufficient condition for a neighborhood `W' ⊆ W` with `G(x) ≠ ∅` and `G(x) ⊆ Γ(x')` via Berge's
   Maximum Theorem and the tube lemma (restoring `UpperHemicontinuousAt Γ xBar`).
3. **General Clarke envelope theorem and differentiability corollaries**
   (`clarke_envelope_weakStarClosure_convexHull`, `clarke_envelope_of_singleton_closure_policyCorr`,
   `strongDeriv_and_hadamardDeriv_of_singleton_policyCorr`,
   `hadamardDeriv_mem_partialClarkeSubdiffX`): local Lipschitzness of `V̄`, directional and weak-*
   closed convex hull Clarke subdifferential bounds, singleton reduction, and strong/Hadamard
   differentiability.
4. **Benveniste–Scheinkman envelope theorem** (`concaveOn_valueFunctionReal_of_convex_graph`,
   `hasFDerivAt_of_concaveOn_ge_hasFDerivAt`, `contDiffOn_one_of_concaveOn_hasFDerivAt`,
   `benveniste_scheinkman_envelope`, `benveniste_scheinkman_envelope_euclidean`).
5. **Mordukhovich–Sagara bounded continuous case** (`valueFunctionReal_continuous_of_bounded`,
   `mordukhovich_sagara_envelope_hull`, `mordukhovich_sagara_envelope_singleton`): continuity of
   `V̄` via Bellman contraction on `BoundedContinuousFunction X ℝ` and Berge's Maximum Theorem.
6. **Sharpness counterexamples** (`thm2_thm3_multi_policy_counterexample`,
   `lem1_missing_uhc_counterexample`): standing-assumption-compliant counterexamples on `ℝ`.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2509_17103`:

- `DynamicProgramming.neighborhood_policy_subset_of_continuous_barrier`.
- `DynamicProgramming.clarke_envelope_weakStarClosure_convexHull`,
  `DynamicProgramming.clarke_envelope_of_singleton_closure_policyCorr`,
  `DynamicProgramming.strongDeriv_and_hadamardDeriv_of_singleton_policyCorr`,
  `DynamicProgramming.hadamardDeriv_mem_partialClarkeSubdiffX`.
- `DynamicProgramming.concaveOn_valueFunctionReal_of_convex_graph`,
  `DynamicProgramming.hasFDerivAt_of_concaveOn_ge_hasFDerivAt`,
  `DynamicProgramming.contDiffOn_one_of_concaveOn_hasFDerivAt`,
  `DynamicProgramming.benveniste_scheinkman_envelope`,
  `DynamicProgramming.benveniste_scheinkman_envelope_euclidean`.
- `DynamicProgramming.valueFunctionReal_continuous_of_bounded`,
  `DynamicProgramming.mordukhovich_sagara_envelope_hull`,
  `DynamicProgramming.mordukhovich_sagara_envelope_singleton`.
- `DynamicProgramming.thm2_thm3_multi_policy_counterexample`,
  `DynamicProgramming.lem1_missing_uhc_counterexample`.

## Source correspondence

- `sagara2.tex` (`arXiv:2509.17103`, Section 3.2):
  - `\label{thm1}` (lines 319–330): `concaveOn_valueFunctionReal_of_convex_graph`,
    `hasFDerivAt_of_concaveOn_ge_hasFDerivAt`, `contDiffOn_one_of_concaveOn_hasFDerivAt`,
    `benveniste_scheinkman_envelope`, `benveniste_scheinkman_envelope_euclidean`.
  - `\label{thm2}` (lines 335–346): `valueFunctionReal_continuous_of_bounded`,
    `mordukhovich_sagara_envelope_hull`, `mordukhovich_sagara_envelope_singleton`,
    `thm2_thm3_multi_policy_counterexample`.
  - `\label{thm3}` (lines 352–427): `clarke_envelope_weakStarClosure_convexHull`,
    `clarke_envelope_of_singleton_closure_policyCorr`, `thm2_thm3_multi_policy_counterexample`.
  - `\label{cor3}` (lines 443–466): `strongDeriv_and_hadamardDeriv_of_singleton_policyCorr`,
    `hadamardDeriv_mem_partialClarkeSubdiffX`.
  - `\label{lem1}` (lines 470–476): `neighborhood_policy_subset_of_continuous_barrier`,
    `lem1_missing_uhc_counterexample`.
  - Generalities: `CompleteSpace X` and `SeparableSpace X` are unused and omitted.

## Source notes

- **Multi-valued policy discrepancy in `\label{thm2}` and `\label{thm3}` (lines 344–345, 363–364,
  404–425 of `sagara2.tex`)**: in `\label{thm3}`, the limit `ȳ ∈ cl.G(x̄)` depends on `v`, so
  `∂°V̄(x̄) ⊆ ∂°_x w(x̄, ȳ)` can fail for all `ȳ ∈ cl.G(x̄)` (`w(x, y) = sin x * sin y`,
  `Γ(x) = [-1, 1]`, `δ = 1/2`, `thm2_thm3_multi_policy_counterexample`). The sharp conclusion is
  `∂°V̄(x̄) ⊆ cl_w*(conv ⋃_{ȳ ∈ cl.G(x̄)} ∂°_x w(x̄, ȳ))`, collapsing to `∂°_x w(x̄, ȳ)` when
  `closure (G x̄) = {ȳ}`.
- **Boundary closure note in `\label{thm3}` (lines 359–361, 416 of `sagara2.tex`)**: condition
  (iii) assumes regularity on `cl.G(x̄) ∩ W` while line 416 uses regularity at arbitrary
  `ȳ ∈ cl.G(x̄)`; the general theorem assumes `closure (G x̄) ⊆ W` (automatic when
  `closure (G x̄) = {ȳ}` and `G(x̄) ⊆ W`).
- **Proof sign inversion in `\label{cor3}` (lines 455–458 of `sagara2.tex`)**: negating
  `V̄(x̄) - V̄(x̄ + t_n v) ≤ w(x̄, y) - w(x̄ + t_n v, y)` flips `≤` to `≥`; evaluating at
  `x̄ - t • v` proves `D_H V̄(x̄) ∈ ∂°_x w(x̄, y)` without regularity of `w`.
- **Missing hemicontinuity in `\label{lem1}` (line 471 of `sagara2.tex`)**: Berge's Maximum
  Theorem (line 475) requires `UpperHemicontinuousAt Γ x̄`; without it, the conclusion fails
  (`lem1_missing_uhc_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2509_17103

noncomputable section

open Filter Set Metric Topology VariationalAnalysis
open scoped NNReal ContDiff

namespace DynamicProgramming

/-! ### Weak-* Closure and Clarke Envelope Duality -/

section WeakStarDuality

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_eval_strict_sep_of_notMem_weakStarClosure {S : Set (X →L[ℝ] ℝ)}
    (hS : Convex ℝ S) {p : X →L[ℝ] ℝ} (hp : p ∉ weakStarClosure S) :
    ∃ v : X, ∃ u : ℝ, (∀ q ∈ S, q v < u) ∧ u < p v := by
  let _ : LocallyConvexSpace ℝ (WeakDual ℝ X) := (WeakDual.withSeminorms ℝ X).toLocallyConvexSpace
  have hconv : Convex ℝ ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) :=
    hS.linear_preimage (WeakDual.toStrongDual (𝕜 := ℝ) (E := X)).toLinearMap
  have hp' : StrongDual.toWeakDual p ∉ closure ((WeakDual.toStrongDual (𝕜 := ℝ) (E := X)) ⁻¹' S) :=
    fun h ↦ hp (mem_weakStarClosure_iff.2 h)
  obtain ⟨Λ, u, hlt, hu⟩ :=
    geometric_hahn_banach_closed_point hconv.closure isClosed_closure hp'
  obtain ⟨v, hv⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ X) Λ
  refine ⟨v, u, fun q hq ↦ ?_, by rw [← hv] at hu; exact hu⟩
  have hq' := hlt (StrongDual.toWeakDual q) (subset_closure hq)
  rw [← hv] at hq'; exact hq'

omit [NormedSpace ℝ X] in
private lemma isLocallyLipschitzAt_slice_left {Y : Type*} [SeminormedAddCommGroup Y]
    {w : X × Y → ℝ} {x : X} {y : Y} (hw : IsLocallyLipschitzAt w (x, y)) :
    IsLocallyLipschitzAt (fun x' ↦ w (x', y)) x := by
  rcases hw with ⟨K, hK0, U, hU, hlip⟩
  obtain ⟨A, B, hAo, hxA, _, hyB, hAB⟩ := mem_nhds_prod_iff'.1 hU
  refine ⟨K, hK0, A, hAo.mem_nhds hxA, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have h1 := hlip (x₁, y) (hAB (mk_mem_prod hx₁ hyB)) (x₂, y) (hAB (mk_mem_prod hx₂ hyB))
  have hnorm : ‖(x₁, y) - (x₂, y)‖ = ‖x₁ - x₂‖ := by change max ‖x₁ - x₂‖ ‖y - y‖ = _; simp
  rwa [hnorm] at h1

private lemma clarkeSubdiff_subset_weakStarClosure_convexHull_of_dirDeriv_le {Y : Type*}
    {V : X → ℝ} {xBar : X} {K : Set Y} {w : X × Y → ℝ}
    (hw_lip : ∀ y ∈ K, IsLocallyLipschitzAt (fun x' ↦ w (x', y)) xBar)
    (hdir : ∀ v : X, ∃ y ∈ K, clarkeDirDeriv V xBar v ≤ partialClarkeDirDerivX w xBar y v) :
    clarkeSubdiff V xBar ⊆
      weakStarClosure (convexHull ℝ (⋃ y ∈ K, partialClarkeSubdiffX w xBar y)) := by
  intro p hp; by_contra hp_not
  set S : Set (X →L[ℝ] ℝ) := convexHull ℝ (⋃ y ∈ K, partialClarkeSubdiffX w xBar y)
  obtain ⟨v, u, hS_lt, hu_lt⟩ :=
    exists_eval_strict_sep_of_notMem_weakStarClosure (convex_convexHull ℝ _) hp_not
  obtain ⟨y, hyK, hVy⟩ := hdir v
  obtain ⟨L, hL⟩ := hw_lip y hyK
  obtain ⟨q, hq_sub, hq_eq⟩ := hL.exists_mem_clarkeSubdiff_apply_eq v
  have hqv : q v < u := hS_lt q (subset_convexHull ℝ _ (mem_biUnion hyK hq_sub))
  have hpv_le : p v ≤ q v :=
    EReal.coe_le_coe_iff.1 ((hp v).trans (hVy.trans (by rw [partialClarkeDirDerivX_def, ← hq_eq])))
  linarith

end WeakStarDuality

/-! ### Barrier Neighborhood Criterion -/

section BarrierLemma

private lemma continuousOn_bellmanObj_of_continuousOn {X : Type*} [TopologicalSpace X]
    {S : Set X} {Γ : X → Set X} {δ : ℝ} (hδ : 0 < δ) {w : X × X → EReal} {V : X → EReal}
    (hw : ContinuousOn w (correspondenceGraph S Γ)) (hV : ContinuousOn V (closure S))
    (hsub : ∀ x ∈ S, Γ x ⊆ closure S)
    (hw_top : ∀ p ∈ correspondenceGraph S Γ, w p ≠ ⊤)
    (hV_top : ∀ z ∈ closure S, V z ≠ ⊤) :
    ContinuousOn (bellmanObj δ w V) (correspondenceGraph S Γ) := by
  rw [bellmanObj_def]; intro p hp
  have hp2 : p.2 ∈ closure S := hsub p.1 hp.1 hp.2
  have hVp2 : ContinuousWithinAt (fun q : X × X ↦ V q.2) (correspondenceGraph S Γ) p :=
    (hV p.2 hp2).comp continuousWithinAt_snd fun q hq ↦ hsub q.1 hq.1 hq.2
  have hmul : ContinuousWithinAt (fun q : X × X ↦ ((δ : ℝ) : EReal) * V q.2)
      (correspondenceGraph S Γ) p :=
    ContinuousAt.comp_continuousWithinAt (g := fun z : EReal ↦ ((δ : ℝ) : EReal) * z)
      (f := fun q : X × X ↦ V q.2)
      ((EReal.continuousAt_mul (p := (((δ : ℝ) : EReal), V p.2))
        (.inl (EReal.coe_ne_zero.2 hδ.ne')) (.inl (EReal.coe_ne_zero.2 hδ.ne'))
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).comp
        (continuousAt_const.prodMk continuousAt_id)) hVp2
  have hadd : ContinuousAt (fun z : EReal × EReal ↦ z.1 + z.2)
      (w p, ((δ : ℝ) : EReal) * V p.2) :=
    EReal.continuousAt_add (Or.inl (hw_top p hp)) (Or.inr ((EReal.mul_ne_top _ _).2
      ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.2 hδ.le),
       .inl (EReal.coe_ne_top _), .inr (hV_top p.2 hp2)⟩))
  exact ContinuousAt.comp_continuousWithinAt (g := fun z : EReal × EReal ↦ z.1 + z.2)
    (f := fun q : X × X ↦ (w q, ((δ : ℝ) : EReal) * V q.2)) hadd ((hw p hp).prodMk hmul)

/-- Sufficient topological condition for a local policy-inclusion neighborhood: if `W` is open,
`Γ` maps `closure W` into `closure W`, is nonempty compact-valued on `W`, and is upper
hemicontinuous at `xBar ∈ W`, `w` and `V` are continuous without `+∞` values, `V` solves the
Bellman equation on `W`, and a continuous barrier `H : closure W × closure W → ℝ` satisfies
`H(x, y) ≤ 0 → y ∈ Γ x` and `H(xBar, yBar) < 0` for all `yBar ∈ bellmanArgmax Γ δ w V xBar`,
then there is an open neighborhood `W' ⊆ W` of `xBar` such that for all `x, x' ∈ W'`,
`bellmanArgmax Γ δ w V x` is nonempty and contained in `Γ x'`. -/
theorem neighborhood_policy_subset_of_continuous_barrier
    {X : Type*} [TopologicalSpace X] {W : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {V : X → EReal} {H : X × X → ℝ} {xBar : X}
    (hW_open : IsOpen W) (hxBar : xBar ∈ W)
    (hΓ_sub : ∀ z ∈ closure W, Γ z ⊆ closure W)
    (hΓ_ne : ∀ x ∈ W, (Γ x).Nonempty) (hΓ_cpt : ∀ x ∈ W, IsCompact (Γ x))
    (hΓ_uhc : UpperHemicontinuousAt Γ xBar) (hδ_pos : 0 < δ)
    (hw_ne_top : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hw_cont : ContinuousOn w (correspondenceGraph (closure W) Γ))
    (hV_ne_top : ∀ z ∈ closure W, V z ≠ ⊤) (hV_cont : ContinuousOn V (closure W))
    (hV_sol : ∀ x ∈ W, V x = bellmanRHS Γ δ w V x)
    (hH_cont : ContinuousOn H (closure W ×ˢ closure W))
    (hH_imp : ∀ x ∈ closure W, ∀ y ∈ closure W, H (x, y) ≤ 0 → y ∈ Γ x)
    (hH_neg : ∀ yBar ∈ bellmanArgmax Γ δ w V xBar, H (xBar, yBar) < 0) :
    ∃ W' ⊆ W, IsOpen W' ∧ xBar ∈ W' ∧
      ∀ x ∈ W', ∀ x' ∈ W',
        (bellmanArgmax Γ δ w V x).Nonempty ∧ bellmanArgmax Γ δ w V x ⊆ Γ x' := by
  have hgraph_sub : correspondenceGraph W Γ ⊆ correspondenceGraph (closure W) Γ :=
    fun p hp ↦ ⟨subset_closure hp.1, hp.2⟩
  have hobj_cont : ContinuousOn (bellmanObj δ w V) (correspondenceGraph W Γ) :=
    continuousOn_bellmanObj_of_continuousOn hδ_pos (hw_cont.mono hgraph_sub) hV_cont
      (fun x hx ↦ hΓ_sub x (subset_closure hx)) (fun p hp ↦ hw_ne_top p (hgraph_sub hp)) hV_ne_top
  have hslice_usc : ∀ x ∈ W, UpperSemicontinuousOn (fun y ↦ bellmanObj δ w V (x, y)) (Γ x) :=
    fun x hx ↦ hobj_cont.upperSemicontinuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩
  have hG_ne : ∀ x ∈ W, (bellmanArgmax Γ δ w V x).Nonempty := fun x hx ↦ by
    rw [bellmanArgmax_def]
    exact nonempty_erealCorrespondenceArgmax (hΓ_ne x hx) (hΓ_cpt x hx) (hslice_usc x hx)
  have hG_cpt : IsCompact (bellmanArgmax Γ δ w V xBar) := by
    rw [bellmanArgmax_def]
    exact isCompact_erealCorrespondenceArgmax (hΓ_cpt xBar hxBar) (hslice_usc xBar hxBar)
  have hval_lsc :
      LowerSemicontinuousWithinAt (erealCorrespondenceValue Γ (bellmanObj δ w V)) W xBar := by
    have hV_lsc : LowerSemicontinuousWithinAt V W xBar :=
      ((hV_cont.mono subset_closure) xBar hxBar).lowerSemicontinuousWithinAt
    intro a ha
    have ha' : a < V xBar := by rwa [hV_sol xBar hxBar, bellmanRHS_def]
    filter_upwards [hV_lsc a ha', eventually_nhdsWithin_of_forall fun x hx ↦
      (bellmanRHS_def Γ δ w V x ▸ hV_sol x hx)] with x hx hxeq
    rwa [← hxeq]
  have hG_uhc : UpperHemicontinuousWithinAt (bellmanArgmax Γ δ w V) W xBar := by
    have hfun : bellmanArgmax Γ δ w V = erealCorrespondenceArgmax Γ (bellmanObj δ w V) := by
      ext x y; rw [bellmanArgmax_def]
    rw [hfun]
    exact upperHemicontinuousWithinAt_erealCorrespondenceArgmax_of_lowerSemicontinuousWithinAt
      hxBar (hΓ_cpt xBar hxBar) (hΓ_uhc.upperHemicontinuousWithinAt W)
      hobj_cont.upperSemicontinuousOn hval_lsc
  have hpoint : ∀ y : bellmanArgmax Γ δ w V xBar,
      ∃ A : Set X, IsOpen A ∧ xBar ∈ A ∧ ∃ B : Set X, IsOpen B ∧ (y : X) ∈ B ∧
        ∀ x' ∈ A ∩ closure W, ∀ y' ∈ B ∩ closure W, H (x', y') < 0 := fun ⟨y, hy⟩ ↦ by
    have hy_cl : y ∈ closure W :=
      hΓ_sub xBar (subset_closure hxBar) (bellmanArgmax_subset _ _ _ _ _ hy)
    obtain ⟨A, B, hAo, hxA, hBo, hyB, hAB⟩ := mem_nhds_prod_iff'.1 (eventually_nhdsWithin_iff.1
      ((hH_cont (xBar, y) ⟨subset_closure hxBar, hy_cl⟩).eventually (gt_mem_nhds (hH_neg y hy))))
    exact ⟨A, hAo, hxA, B, hBo, hyB, fun x' hx' y' hy' ↦
      hAB (mk_mem_prod hx'.1 hy'.1) ⟨hx'.2, hy'.2⟩⟩
  choose A hAo hxA B hBo hyB hAB using hpoint
  obtain ⟨t, ht⟩ := hG_cpt.elim_finite_subcover (fun y : bellmanArgmax Γ δ w V xBar ↦ B y)
    (fun y ↦ hBo y) fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyB ⟨y, hy⟩⟩
  set U : Set X := ⋃ y ∈ t, B y
  obtain ⟨W₂, hW₂sub, hW₂o, hxW₂⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (hG_uhc.forall_isOpen U (isOpen_biUnion fun y _ ↦ hBo y) ht))
  refine ⟨W ∩ ((⋂ y ∈ t, A y) ∩ W₂), inter_subset_left,
    hW_open.inter ((isOpen_biInter_finset fun y _ ↦ hAo y).inter hW₂o),
    ⟨hxBar, mem_iInter₂.2 fun y _ ↦ hxA y, hxW₂⟩, fun x hx x' hx' ↦ ⟨hG_ne x hx.1, fun y hy ↦ ?_⟩⟩
  obtain ⟨z, hzt, hyBz⟩ := mem_iUnion₂.1 (hW₂sub hx.2.2 hx.1 hy)
  have hy_cl : y ∈ closure W := hΓ_sub x (subset_closure hx.1) (bellmanArgmax_subset _ _ _ _ _ hy)
  exact hH_imp x' (subset_closure hx'.1) y hy_cl
    (hAB z x' ⟨mem_iInter₂.1 hx'.2.1 z hzt, subset_closure hx'.1⟩ y ⟨hyBz, hy_cl⟩).le

end BarrierLemma

/-! ### General Clarke Envelope Theorem on Open Domains and Differentiability Corollaries -/

section OpenDomainEnvelope

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

omit [NormedSpace ℝ X] in
private lemma valueFunction_locallyLipschitz_on_nhds {W W' : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {xBar : X} (hΓ_cpt : IsCompact (Γ xBar)) (hδ_pos : 0 < δ)
    (hw_ne_top : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hW'_sub : W' ⊆ W) (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hinter : ∀ x ∈ W', ∀ x' ∈ W', (policyCorr W Γ δ w x ∩ Γ x').Nonempty)
    (hw_lip : ∀ y ∈ closure (policyCorr W Γ δ w xBar),
      (∀ᶠ p in 𝓝 (xBar, y), w p ≠ ⊥ ∧ w p ≠ ⊤) ∧
        IsLocallyLipschitzAt (fun p ↦ (w p).toReal) (xBar, y))
    (hG_uhc : UpperHemicontinuousAt (policyCorr W Γ δ w) xBar) :
    ∃ L > (0 : ℝ), ∃ W'' ⊆ W', IsOpen W'' ∧ xBar ∈ W'' ∧
      (∀ x ∈ W'', ∀ x' ∈ W'', ∀ y ∈ policyCorr W Γ δ w x,
        w (x', y) ≠ ⊥ ∧ w (x', y) ≠ ⊤) ∧
      IsLocallyLipschitzWithAt L (valueFunctionReal W Γ δ w) xBar := by
  have hK_cpt : IsCompact (closure (policyCorr W Γ δ w xBar)) :=
    hΓ_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal (policyCorr_subset W Γ δ w xBar) hΓ_cpt.isClosed)
  have hrect : ∀ y : closure (policyCorr W Γ δ w xBar),
      ∃ L_y : ℝ, 0 ≤ L_y ∧ ∃ A : Set X, IsOpen A ∧ xBar ∈ A ∧
        ∃ B : Set X, IsOpen B ∧ (y : X) ∈ B ∧ (∀ p ∈ A ×ˢ B, w p ≠ ⊥ ∧ w p ≠ ⊤) ∧
          (∀ p ∈ A ×ˢ B, ∀ q ∈ A ×ˢ B, |(w p).toReal - (w q).toReal| ≤ L_y * ‖p - q‖) := by
    rintro ⟨y, hy⟩
    obtain ⟨hfin_y, L_y, hLy0, U_y, hUy, hlip_y⟩ := hw_lip y hy
    obtain ⟨A, B, hAo, hxA, hBo, hyB, hAB⟩ := mem_nhds_prod_iff'.1 (inter_mem hUy hfin_y)
    exact ⟨L_y, hLy0, A, hAo, hxA, B, hBo, hyB,
      fun p hp ↦ (hAB hp).2, fun p hp q hq ↦ hlip_y p (hAB hp).1 q (hAB hq).1⟩
  choose L_y hLy0 A hAo hxA B hBo hyB hAB_fin hAB_lip using hrect
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover
    (fun y : closure (policyCorr W Γ δ w xBar) ↦ B y) (fun y ↦ hBo y)
    fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyB ⟨y, hy⟩⟩
  set U : Set X := ⋃ y ∈ t, B y
  obtain ⟨W_u, hWu_sub, hWu_o, hxWu⟩ := _root_.mem_nhds_iff.1
    (hG_uhc.forall_isOpen U (isOpen_biUnion fun y _ ↦ hBo y) (subset_closure.trans ht))
  set W'' : Set X := W' ∩ (⋂ y ∈ t, A y) ∩ W_u
  have hW''_sub : W'' ⊆ W' := inter_subset_left.trans inter_subset_left
  have hW''_o : IsOpen W'' := (hW'_open.inter (isOpen_biInter_finset fun y _ ↦ hAo y)).inter hWu_o
  have hxW'' : xBar ∈ W'' := ⟨⟨hxBar_W', mem_iInter₂.2 fun y _ ↦ hxA y⟩, hxWu⟩
  set L : ℝ := 1 + ∑ y ∈ t, L_y y
  have hL_pos : 0 < L := by
    have hsum : 0 ≤ ∑ y ∈ t, L_y y := Finset.sum_nonneg fun y _ ↦ hLy0 y; linarith
  have hfin_box : ∀ x ∈ W'', ∀ x' ∈ W'', ∀ y ∈ policyCorr W Γ δ w x,
      w (x', y) ≠ ⊥ ∧ w (x', y) ≠ ⊤ := fun x hx x' hx' y hy ↦ by
    obtain ⟨z, hzt, hyBz⟩ := mem_iUnion₂.1 (hWu_sub hx.2 hy)
    exact hAB_fin z (x', y) ⟨mem_iInter₂.1 hx'.1.2 z hzt, hyBz⟩
  have hone : ∀ x ∈ W'', ∀ x' ∈ W'',
      valueFunctionReal W Γ δ w x - valueFunctionReal W Γ δ w x' ≤ L * ‖x - x'‖ := by
    intro x hx x' hx'
    obtain ⟨y, hy_pol, hy_Γ⟩ := hinter x (hW''_sub hx) x' (hW''_sub hx')
    obtain ⟨z, hzt, hyBz⟩ := mem_iUnion₂.1 (hWu_sub hx.2 hy_pol)
    have hxW : x ∈ W := hW'_sub (hW''_sub hx); have hx'W : x' ∈ W := hW'_sub (hW''_sub hx')
    have hx'z : (x', y) ∈ A z ×ˢ B z := ⟨mem_iInter₂.1 hx'.1.2 z hzt, hyBz⟩
    have hsub := valueFunctionReal_sub_le_sub hδ_pos (subset_closure hxW) (subset_closure hx'W)
      (fun u hu ↦ hw_ne_top (x, u) ⟨subset_closure hxW, hu⟩) hy_pol hy_Γ
      (hV_fin x hxW).1 (hV_fin x hxW).2 (hV_fin x' hx'W).1 (hV_fin x' hx'W).2
      (hAB_fin z _ hx'z).1 (hAB_fin z _ hx'z).2
    have hlip := hAB_lip z (x, y) ⟨mem_iInter₂.1 hx.1.2 z hzt, hyBz⟩ (x', y) hx'z
    rw [show ‖(x, y) - (x', y)‖ = ‖x - x'‖ by change max ‖x - x'‖ ‖y - y‖ = _; simp] at hlip
    have hLz_le : L_y z ≤ L := by linarith [Finset.single_le_sum (fun u _ ↦ hLy0 u) hzt]
    exact hsub.trans ((le_abs_self _).trans
      (hlip.trans (mul_le_mul_of_nonneg_right hLz_le (norm_nonneg _))))
  exact ⟨L, hL_pos, W'', hW''_sub, hW''_o, hxW'', hfin_box, ⟨hL_pos.le, W'', hW''_o.mem_nhds hxW'',
    fun x hx x' hx' ↦ abs_sub_le_iff.2 ⟨hone x hx x' hx', norm_sub_rev x x' ▸ hone x' hx' x hx⟩⟩⟩

private lemma directional_clarke_envelope_bound {W W' : Set X} {Γ : X → Set X} {δ : ℝ}
    {w : X × X → EReal} {xBar : X} (hΓ_cpt : IsCompact (Γ xBar)) (hδ_pos : 0 < δ)
    (hw_ne_top : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hW'_sub : W' ⊆ W) (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hinter : ∀ x ∈ W', ∀ x' ∈ W', (policyCorr W Γ δ w x ∩ Γ x').Nonempty)
    (hw_lip : ∀ y ∈ closure (policyCorr W Γ δ w xBar),
      (∀ᶠ p in 𝓝 (xBar, y), w p ≠ ⊥ ∧ w p ≠ ⊤) ∧
        IsLocallyLipschitzAt (fun p ↦ (w p).toReal) (xBar, y))
    (hreg : ∀ yBar ∈ closure (policyCorr W Γ δ w xBar),
      IsClarkeRegularAt (fun p ↦ (w p).toReal) (xBar, yBar))
    (hG_uhc : UpperHemicontinuousAt (policyCorr W Γ δ w) xBar) :
    IsLocallyLipschitzAt (valueFunctionReal W Γ δ w) xBar ∧
      ∀ v : X, ∃ yBar ∈ closure (policyCorr W Γ δ w xBar),
        clarkeDirDeriv (valueFunctionReal W Γ δ w) xBar v ≤
          partialClarkeDirDerivX (fun p ↦ (w p).toReal) xBar yBar v := by
  obtain ⟨_, _, W'', hW''_sub, hW''_o, hxW'', hfin_box, hV_lip⟩ :=
    valueFunction_locallyLipschitz_on_nhds hΓ_cpt hδ_pos hw_ne_top hV_fin hW'_sub hW'_open
      hxBar_W' hinter hw_lip hG_uhc
  refine ⟨hV_lip.isLocallyLipschitzAt, fun v ↦ ?_⟩
  set V : X → ℝ := valueFunctionReal W Γ δ w
  set wReal : X × X → ℝ := fun p ↦ (w p).toReal
  set r : ℝ := (clarkeDirDeriv V xBar v).toReal
  have hr_eq : (r : EReal) = clarkeDirDeriv V xBar v := hV_lip.coe_toReal_clarkeDirDeriv v
  have hshift_mem : ∀ᶠ q : X × ℝ in 𝓝 xBar ×ˢ 𝓝[>] (0 : ℝ), q.1 + q.2 • v ∈ W'' := by
    have hcont : Continuous (fun q : X × ℝ ↦ q.1 + q.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun q : X × ℝ ↦ q.1 + q.2 • v) (𝓝 (xBar, (0 : ℝ))) (𝓝 xBar) := by
      simpa using hcont.tendsto (xBar, (0 : ℝ))
    exact (h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds) :
      Tendsto _ (𝓝 xBar ×ˢ 𝓝[>] (0 : ℝ)) _).eventually (hW''_o.mem_nhds hxW'')
  have hex_seq : ∀ n : ℕ, ∃ q : X × ℝ,
      q.1 ∈ W'' ∧ q.1 + q.2 • v ∈ W'' ∧ dist q.1 xBar < 1 / ((n : ℝ) + 1) ∧
        0 < q.2 ∧ q.2 < 1 / ((n : ℝ) + 1) ∧
        r - 1 / ((n : ℝ) + 1) < (V (q.1 + q.2 • v) - V q.1) / q.2 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hS_ev : ∀ᶠ q : X × ℝ in 𝓝 xBar ×ˢ 𝓝[>] (0 : ℝ),
        q.1 ∈ W'' ∧ q.1 + q.2 • v ∈ W'' ∧ dist q.1 xBar < 1 / ((n : ℝ) + 1) ∧
          0 < q.2 ∧ q.2 < 1 / ((n : ℝ) + 1) := by
      filter_upwards [tendsto_fst.eventually (inter_mem (hW''_o.mem_nhds hxW'')
        (Metric.ball_mem_nhds xBar hpos)), hshift_mem,
        tendsto_snd.eventually (Ioo_mem_nhdsGT hpos)] with q hq1 hqs hq2
      exact ⟨hq1.1, hqs, hq1.2, hq2.1, hq2.2⟩
    by_contra hnone; push Not at hnone
    have hle : clarkeDirDeriv V xBar v ≤ ((r - 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      rw [clarkeDirDeriv_def, Filter.limsup_eq]
      exact sInf_le (hS_ev.mono fun q hq ↦
        EReal.coe_le_coe_iff.2 (hnone q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2))
    rw [← hr_eq, EReal.coe_le_coe_iff] at hle; linarith
  choose q hq1 hq2 hqdist hqt0 hqt1 hqval using hex_seq
  let x : ℕ → X := fun n ↦ (q n).1; let t : ℕ → ℝ := fun n ↦ (q n).2
  let z : ℕ → X := fun n ↦ x n + t n • v
  have hx_lim : Tendsto x atTop (𝓝 xBar) := Metric.tendsto_nhds.2 fun ε hε ↦
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)).mono
      fun n hn ↦ (hqdist n).trans hn
  have ht_lim : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨squeeze_zero (fun n ↦ (hqt0 n).le) (fun n ↦ (hqt1 n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)), Eventually.of_forall hqt0⟩
  have hz_lim : Tendsto z atTop (𝓝 xBar) := by
    simpa using hx_lim.add ((ht_lim.mono_right nhdsWithin_le_nhds).smul_const v)
  choose y hy_pol hy_Γ using fun n ↦ hinter (z n) (hW''_sub (hq2 n)) (x n) (hW''_sub (hq1 n))
  obtain ⟨yBar, hyBar_cl, φ, hφ_mono, hy_lim⟩ :=
    exists_subseq_tendsto_closure_of_upperHemicontinuousAt hG_uhc
      (hΓ_cpt.of_isClosed_subset isClosed_closure
        (closure_minimal (policyCorr_subset W Γ δ w xBar) hΓ_cpt.isClosed)) hz_lim hy_pol
  refine ⟨yBar, hyBar_cl, ?_⟩
  have hdiff_le : ∀ k : ℕ, ((r - 1 / (((φ k : ℕ) : ℝ) + 1) : ℝ) : EReal) ≤
      (((wReal ((x (φ k), y (φ k)) + t (φ k) • (v, (0 : X))) -
        wReal (x (φ k), y (φ k))) / t (φ k) : ℝ) : EReal) := fun k ↦ by
    have hzW : z (φ k) ∈ W := hW'_sub (hW''_sub (hq2 (φ k)))
    have hxW : x (φ k) ∈ W := hW'_sub (hW''_sub (hq1 (φ k)))
    have hwf := hfin_box (z (φ k)) (hq2 (φ k)) (x (φ k)) (hq1 (φ k)) (y (φ k)) (hy_pol (φ k))
    have hsub := valueFunctionReal_sub_le_sub hδ_pos (subset_closure hzW) (subset_closure hxW)
      (fun u hu ↦ hw_ne_top (z (φ k), u) ⟨subset_closure hzW, hu⟩) (hy_pol (φ k)) (hy_Γ (φ k))
      (hV_fin _ hzW).1 (hV_fin _ hzW).2 (hV_fin _ hxW).1 (hV_fin _ hxW).2 hwf.1 hwf.2
    rw [EReal.coe_le_coe_iff, show (x (φ k), y (φ k)) + t (φ k) • (v, (0 : X)) =
      (z (φ k), y (φ k)) by ext <;> simp [z]]
    exact (hqval (φ k)).le.trans (div_le_div_of_nonneg_right hsub (hqt0 (φ k)).le)
  have hlhs_lim : Tendsto (fun k : ℕ ↦ ((r - 1 / (((φ k : ℕ) : ℝ) + 1) : ℝ) : EReal))
      atTop (𝓝 (clarkeDirDeriv V xBar v)) := by
    rw [← hr_eq]; refine (continuous_coe_real_ereal.tendsto r).comp ?_
    simpa using tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  have hmap_lim : Tendsto (fun k : ℕ ↦ ((x (φ k), y (φ k)), t (φ k))) atTop
      (𝓝 (xBar, yBar) ×ˢ 𝓝[>] (0 : ℝ)) := by
    have hxy : Tendsto (fun k : ℕ ↦ (x (φ k), y (φ k))) atTop (𝓝 (xBar, yBar)) := by
      rw [nhds_prod_eq]; exact (hx_lim.comp hφ_mono.tendsto_atTop).prodMk hy_lim
    exact hxy.prodMk (ht_lim.comp hφ_mono.tendsto_atTop)
  have hle_prod : clarkeDirDeriv V xBar v ≤ clarkeDirDeriv wReal (xBar, yBar) (v, (0 : X)) := by
    rw [← hlhs_lim.limsup_eq, clarkeDirDeriv_def]
    exact (Filter.limsup_le_limsup (Eventually.of_forall hdiff_le)).trans
      (limsup_comp_le_of_tendsto hmap_lim (fun p : (X × X) × ℝ ↦
        (((wReal (p.1 + p.2 • (v, (0 : X))) - wReal p.1) / p.2 : ℝ) : EReal)))
  rwa [← partialClarkeDirDerivX_eq_clarkeDirDeriv_prod (hreg yBar hyBar_cl) v] at hle_prod

/-- General Clarke envelope theorem on an open domain `W` in a real normed space `X`: under local
compactness of `Γ(xBar)`, policy-feasibility overlap on an open neighborhood `W' ⊆ W` of `xBar`,
local Lipschitzness of `w` near `(xBar, y)` for `y ∈ closure (G xBar)`, upper hemicontinuity of `G`
at `xBar`, `closure (G xBar) ⊆ W`, and joint Clarke regularity of `w` on `closure (G xBar) ∩ W`,
the value function `V̄` is locally Lipschitz at `xBar`, satisfies the directional envelope bound
`∀ v, ∃ yBar ∈ closure (G xBar), V̄°(xBar; v) ≤ w_{yBar}°(xBar; v)`, and satisfies the weak-*
closed convex hull inclusion
`∂°V̄(xBar) ⊆ weakStarClosure (convexHull ℝ (⋃ yBar ∈ closure (G xBar), ∂°_x w(xBar, yBar)))`. -/
theorem clarke_envelope_weakStarClosure_convexHull
    {W W' : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} {xBar : X} (hδ_pos : 0 < δ)
    (hw_ne_top : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hW'_sub : W' ⊆ W) (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hΓ_cpt : IsCompact (Γ xBar))
    (hinter : ∀ x ∈ W', ∀ x' ∈ W', (policyCorr W Γ δ w x ∩ Γ x').Nonempty)
    (hw_lip : ∀ y ∈ closure (policyCorr W Γ δ w xBar),
      (∀ᶠ p in 𝓝 (xBar, y), w p ≠ ⊥ ∧ w p ≠ ⊤) ∧
        IsLocallyLipschitzAt (fun p ↦ (w p).toReal) (xBar, y))
    (hreg : ∀ yBar ∈ closure (policyCorr W Γ δ w xBar) ∩ W,
      IsClarkeRegularAt (fun p ↦ (w p).toReal) (xBar, yBar))
    (hG_cl_sub : closure (policyCorr W Γ δ w xBar) ⊆ W)
    (hG_uhc : UpperHemicontinuousAt (policyCorr W Γ δ w) xBar) :
    IsLocallyLipschitzAt (valueFunctionReal W Γ δ w) xBar ∧
      (∀ v : X, ∃ yBar ∈ closure (policyCorr W Γ δ w xBar),
        clarkeDirDeriv (valueFunctionReal W Γ δ w) xBar v ≤
          partialClarkeDirDerivX (fun p ↦ (w p).toReal) xBar yBar v) ∧
      clarkeSubdiff (valueFunctionReal W Γ δ w) xBar ⊆
        weakStarClosure
          (convexHull ℝ
            (⋃ yBar ∈ closure (policyCorr W Γ δ w xBar),
              partialClarkeSubdiffX (fun p ↦ (w p).toReal) xBar yBar)) := by
  obtain ⟨hV_lip, hdir⟩ := directional_clarke_envelope_bound hΓ_cpt hδ_pos hw_ne_top hV_fin
    hW'_sub hW'_open hxBar_W' hinter hw_lip (fun y hy ↦ hreg y ⟨hy, hG_cl_sub hy⟩) hG_uhc
  exact ⟨hV_lip, hdir, clarkeSubdiff_subset_weakStarClosure_convexHull_of_dirDeriv_le
    (fun y hy ↦ isLocallyLipschitzAt_slice_left (hw_lip y hy).2) hdir⟩

/-- Single-policy Clarke envelope theorem on an open domain `W`: when
`closure (policyCorr W Γ δ w xBar) = {yBar}` is a singleton (in particular, whenever `G(xBar)` is
a singleton and closed), the value function `V̄` is locally Lipschitz at `xBar` and satisfies the
exact partial Clarke differential inclusion `∂°V̄(xBar) ⊆ ∂°_x w(xBar, yBar)`. -/
theorem clarke_envelope_of_singleton_closure_policyCorr
    {W W' : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} {xBar yBar : X} (hδ_pos : 0 < δ)
    (hw_ne_top : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hW'_sub : W' ⊆ W) (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hΓ_cpt : IsCompact (Γ xBar))
    (hinter : ∀ x ∈ W', ∀ x' ∈ W', (policyCorr W Γ δ w x ∩ Γ x').Nonempty)
    (hw_lip : ∀ y ∈ closure (policyCorr W Γ δ w xBar),
      (∀ᶠ p in 𝓝 (xBar, y), w p ≠ ⊥ ∧ w p ≠ ⊤) ∧
        IsLocallyLipschitzAt (fun p ↦ (w p).toReal) (xBar, y))
    (hreg : ∀ y ∈ closure (policyCorr W Γ δ w xBar) ∩ W,
      IsClarkeRegularAt (fun p ↦ (w p).toReal) (xBar, y))
    (hG_sub : policyCorr W Γ δ w xBar ⊆ W)
    (hG_uhc : UpperHemicontinuousAt (policyCorr W Γ δ w) xBar)
    (hG_sing : closure (policyCorr W Γ δ w xBar) = {yBar}) :
    IsLocallyLipschitzAt (valueFunctionReal W Γ δ w) xBar ∧
      clarkeSubdiff (valueFunctionReal W Γ δ w) xBar ⊆
        partialClarkeSubdiffX (fun p ↦ (w p).toReal) xBar yBar := by
  have hyBar_W : yBar ∈ W := by
    obtain ⟨y, hy_pol, _⟩ := hinter xBar hxBar_W' xBar hxBar_W'
    exact (mem_singleton_iff.1 (hG_sing ▸ subset_closure hy_pol)) ▸ hG_sub hy_pol
  obtain ⟨hV_lip, hdir, _⟩ := clarke_envelope_weakStarClosure_convexHull hδ_pos hw_ne_top hV_fin
    hW'_sub hW'_open hxBar_W' hΓ_cpt hinter hw_lip hreg
    (by rw [hG_sing]; exact singleton_subset_iff.2 hyBar_W) hG_uhc
  refine ⟨hV_lip, fun p hp v ↦ ?_⟩
  obtain ⟨y, hy_cl, hle⟩ := hdir v
  rw [hG_sing, mem_singleton_iff] at hy_cl
  exact (hp v).trans (hy_cl ▸ hle)

/-- Strong and Hadamard differentiability of the value function under single-policy Clarke envelope
conditions: if the hypotheses of `clarke_envelope_of_singleton_closure_policyCorr` hold with
`closure (G xBar) = {yBar}` and the slice `x ↦ (w (x, yBar)).toReal` has strong derivative `p` at
`xBar`, then `valueFunctionReal W Γ δ w` is both strongly differentiable and Hadamard
differentiable at `xBar` with derivative `p`. -/
theorem strongDeriv_and_hadamardDeriv_of_singleton_policyCorr
    {W W' : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} {xBar yBar : X} {p : X →L[ℝ] ℝ}
    (hδ_pos : 0 < δ) (hw_ne_top : ∀ q ∈ correspondenceGraph (closure W) Γ, w q ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hW'_sub : W' ⊆ W) (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hΓ_cpt : IsCompact (Γ xBar))
    (hinter : ∀ x ∈ W', ∀ x' ∈ W', (policyCorr W Γ δ w x ∩ Γ x').Nonempty)
    (hw_lip : ∀ y ∈ closure (policyCorr W Γ δ w xBar),
      (∀ᶠ q in 𝓝 (xBar, y), w q ≠ ⊥ ∧ w q ≠ ⊤) ∧
        IsLocallyLipschitzAt (fun q ↦ (w q).toReal) (xBar, y))
    (hreg : ∀ y ∈ closure (policyCorr W Γ δ w xBar) ∩ W,
      IsClarkeRegularAt (fun q ↦ (w q).toReal) (xBar, y))
    (hG_sub : policyCorr W Γ δ w xBar ⊆ W)
    (hG_uhc : UpperHemicontinuousAt (policyCorr W Γ δ w) xBar)
    (hG_sing : closure (policyCorr W Γ δ w xBar) = {yBar})
    (hstr : HasStrongDerivAt (fun x ↦ (w (x, yBar)).toReal) p xBar) :
    HasStrongDerivAt (valueFunctionReal W Γ δ w) p xBar ∧
      HasHadamardDerivAt (valueFunctionReal W Γ δ w) p xBar := by
  obtain ⟨hV_lip, hsub⟩ := clarke_envelope_of_singleton_closure_policyCorr hδ_pos hw_ne_top hV_fin
    hW'_sub hW'_open hxBar_W' hΓ_cpt hinter hw_lip hreg hG_sub hG_uhc hG_sing
  rw [partialClarkeSubdiffX_eq_singleton_of_hasStrongDerivAt hstr] at hsub
  obtain ⟨q, hq⟩ := hV_lip.nonempty_clarkeSubdiff
  have hV_str : HasStrongDerivAt (valueFunctionReal W Γ δ w) p xBar :=
    hV_lip.clarkeSubdiff_eq_singleton_iff_hasStrongDerivAt.1
      (Subset.antisymm hsub (singleton_subset_iff.2 ((mem_singleton_iff.1 (hsub hq)) ▸ hq)))
  exact ⟨hV_str, hV_lip.hasHadamardDerivAt_of_hasStrongDerivAt hV_str⟩

/-- Derivative inclusion for every locally feasible optimal policy choice: if `W' ⊆ W` is an open
neighborhood of `xBar`, `G(xBar) ⊆ Γ(x)` for all `x ∈ W'`, `y ∈ G(xBar)` with `w (x, y)` finite
near `xBar`, and `valueFunctionReal W Γ δ w` has Hadamard derivative `p` at `xBar`, then
`p ∈ partialClarkeSubdiffX (fun q ↦ (w q).toReal) xBar y`. (No Clarke regularity assumption on `w`
is required.) -/
theorem hadamardDeriv_mem_partialClarkeSubdiffX
    {W W' : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} {xBar y : X} {p : X →L[ℝ] ℝ}
    (hδ_pos : 0 < δ) (hw_ne_top : ∀ q ∈ correspondenceGraph (closure W) Γ, w q ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hW'_sub : W' ⊆ W) (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hG_feas : ∀ x ∈ W', policyCorr W Γ δ w xBar ⊆ Γ x)
    (hy_pol : y ∈ policyCorr W Γ δ w xBar)
    (hw_fin : ∀ᶠ x in 𝓝 xBar, w (x, y) ≠ ⊥ ∧ w (x, y) ≠ ⊤)
    (hH : HasHadamardDerivAt (valueFunctionReal W Γ δ w) p xBar) :
    p ∈ partialClarkeSubdiffX (fun q ↦ (w q).toReal) xBar y := by
  intro v
  set V : X → ℝ := valueFunctionReal W Γ δ w
  set wReal : X × X → ℝ := fun q ↦ (w q).toReal
  have hlhs_lim : Tendsto (fun t : ℝ ↦ (((V xBar - V (xBar - t • v)) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (p v : EReal)) := by
    have hneg := (hasGateauxDerivAt_real_iff.1 hH.hasGateauxDerivAt (-v)).neg
    rw [p.map_neg, neg_neg] at hneg
    refine (continuous_coe_real_ereal.tendsto (p v)).comp (hneg.congr fun t ↦ ?_)
    rw [smul_neg, ← sub_eq_add_neg]; ring
  have hline : Tendsto (fun t : ℝ ↦ xBar - t • v) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
    have hcont : Continuous (fun t : ℝ ↦ xBar - t • v) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have h0 : Tendsto (fun t : ℝ ↦ xBar - t • v) (𝓝 (0 : ℝ)) (𝓝 xBar) := by
      simpa using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (((V xBar - V (xBar - t • v)) / t : ℝ) : EReal) ≤
        (((wReal ((xBar - t • v) + t • v, y) - wReal (xBar - t • v, y)) / t : ℝ) : EReal) := by
    filter_upwards [hline.eventually (hW'_open.mem_nhds hxBar_W'), hline.eventually hw_fin,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htW' htw ht0
    have hxW : xBar ∈ W := hW'_sub hxBar_W'
    have hxtW : xBar - t • v ∈ W := hW'_sub htW'
    have hsub := valueFunctionReal_sub_le_sub hδ_pos (subset_closure hxW) (subset_closure hxtW)
      (fun u hu ↦ hw_ne_top (xBar, u) ⟨subset_closure hxW, hu⟩)
      hy_pol (hG_feas (xBar - t • v) htW' hy_pol)
      (hV_fin _ hxW).1 (hV_fin _ hxW).2 (hV_fin _ hxtW).1 (hV_fin _ hxtW).2 htw.1 htw.2
    rw [EReal.coe_le_coe_iff, sub_add_cancel]
    exact div_le_div_of_nonneg_right hsub ht0.le
  rw [clarkeDirDeriv_def, ← hlhs_lim.limsup_eq]
  exact (Filter.limsup_le_limsup hev_le).trans
    (limsup_comp_le_of_tendsto (hline.prodMk tendsto_id)
      (fun q : X × ℝ ↦ (((wReal (q.1 + q.2 • v, y) - wReal (q.1, y)) / q.2 : ℝ) : EReal)))

end OpenDomainEnvelope

/-! ### Benveniste–Scheinkman Envelope Theorem -/

section BenvenisteScheinkman

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma ereal_mul_add_of_nonneg {a : ℝ} (ha : 0 ≤ a) (u v : EReal) :
    ((a : ℝ) : EReal) * (u + v) = ((a : ℝ) : EReal) * u + ((a : ℝ) : EReal) * v := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · exact EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha_pos.le)
      (EReal.coe_ne_top a) u v

/-- Concavity of the real-valued value function on any convex subset `C` when the feasible graph
`correspondenceGraph (closure W) Γ` is convex, `w` is concave on that graph, `V̄` is finite on `C`,
and discounted partial sums converge along feasible paths starting in `C`. -/
theorem concaveOn_valueFunctionReal_of_convex_graph
    {W C : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} (hδ_pos : 0 < δ)
    (hT_conv : Convex ℝ (correspondenceGraph (closure W) Γ))
    (hw_conc : ∀ ⦃p⦄, p ∈ correspondenceGraph (closure W) Γ →
      ∀ ⦃q⦄, q ∈ correspondenceGraph (closure W) Γ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ((a : ℝ) : EReal) * w p + ((b : ℝ) : EReal) * w q ≤ w (a • p + b • q))
    (hC_conv : Convex ℝ C)
    (hV_fin : ∀ x ∈ C, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hconv : ∀ x ∈ C, ∀ π ∈ feasiblePaths W Γ x,
      ∃ L : EReal, Tendsto (discountedPartialSum δ w π) atTop (𝓝 L)) :
    ConcaveOn ℝ C (valueFunctionReal W Γ δ w) := by
  refine ⟨hC_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  set x : X := a • x₁ + b • x₂
  have hxC : x ∈ C := hC_conv hx₁ hx₂ ha hb hab
  have hpath_le : ∀ π₁ ∈ feasiblePaths W Γ x₁, ∀ π₂ ∈ feasiblePaths W Γ x₂,
      ((a : ℝ) : EReal) * discountedUtility δ w π₁ +
        ((b : ℝ) : EReal) * discountedUtility δ w π₂ ≤ valueFunction W Γ δ w x := by
    intro π₁ hπ₁ π₂ hπ₂
    let π : ℕ → X := fun t ↦ a • π₁ t + b • π₂ t
    have hπ_feas : π ∈ feasiblePaths W Γ x :=
      ⟨by simp [π, x, hπ₁.1, hπ₂.1],
        fun t ↦ (hT_conv (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ₁ t)
          (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ₂ t) ha hb hab).1,
        fun t ↦ (hT_conv (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ₁ t)
          (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ₂ t) ha hb hab).2⟩
    have hsum_le : ∀ N : ℕ, ((a : ℝ) : EReal) * discountedPartialSum δ w π₁ N +
        ((b : ℝ) : EReal) * discountedPartialSum δ w π₂ N ≤ discountedPartialSum δ w π N := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [discountedPartialSum_succ, discountedPartialSum_succ, discountedPartialSum_succ,
          ereal_mul_add_of_nonneg ha, ereal_mul_add_of_nonneg hb, add_add_add_comm]
        refine add_le_add ih ?_
        rw [stepReward_def, stepReward_def, stepReward_def, ← mul_assoc, ← mul_assoc,
          mul_comm ((a : ℝ) : EReal), mul_comm ((b : ℝ) : EReal), mul_assoc, mul_assoc,
          ← EReal.left_distrib_of_nonneg_of_ne_top
            (EReal.coe_nonneg.2 (pow_nonneg hδ_pos.le n)) (EReal.coe_ne_top _)]
        exact mul_le_mul_of_nonneg_left
          (hw_conc (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ₁ n)
            (pair_mem_correspondenceGraph_of_mem_feasiblePaths hπ₂ n) ha hb hab)
          (EReal.coe_nonneg.2 (pow_nonneg hδ_pos.le n))
    obtain ⟨L₁, hL₁⟩ := hconv x₁ hx₁ π₁ hπ₁; obtain ⟨L₂, hL₂⟩ := hconv x₂ hx₂ π₂ hπ₂
    have hU₁ : discountedUtility δ w π₁ = L₁ := discountedUtility_eq_of_tendsto hL₁
    have hU₂ : discountedUtility δ w π₂ = L₂ := discountedUtility_eq_of_tendsto hL₂
    have hmul_lim : ∀ {c : ℝ} {u : ℕ → EReal} {L : EReal}, 0 ≤ c → Tendsto u atTop (𝓝 L) →
        Tendsto (fun N ↦ ((c : ℝ) : EReal) * u N) atTop (𝓝 (((c : ℝ) : EReal) * L)) :=
      fun {c _ L} hc hu ↦ by
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · simp
        · exact ((EReal.continuousAt_mul (p := (((c : ℝ) : EReal), L))
            (.inl (EReal.coe_ne_zero.2 hc_pos.ne')) (.inl (EReal.coe_ne_zero.2 hc_pos.ne'))
            (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).comp
              (continuousAt_const.prodMk continuousAt_id)).tendsto.comp hu
    have htop1 : ((a : ℝ) : EReal) * L₁ ≠ ⊤ := (EReal.mul_ne_top _ _).2
      ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.2 ha), .inl (EReal.coe_ne_top _),
        .inr (ne_top_of_le_ne_top (hV_fin x₁ hx₁).2 (hU₁ ▸ discountedUtility_le_valueFunction hπ₁))⟩
    have htop2 : ((b : ℝ) : EReal) * L₂ ≠ ⊤ := (EReal.mul_ne_top _ _).2
      ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.2 hb), .inl (EReal.coe_ne_top _),
        .inr (ne_top_of_le_ne_top (hV_fin x₂ hx₂).2 (hU₂ ▸ discountedUtility_le_valueFunction hπ₂))⟩
    have hadd_lim := (EReal.continuousAt_add (Or.inl htop1) (Or.inr htop2)).tendsto.comp
      ((hmul_lim ha hL₁).prodMk_nhds (hmul_lim hb hL₂))
    rw [hU₁, hU₂, ← hadd_lim.limsup_eq]
    exact (Filter.limsup_le_limsup (Eventually.of_forall hsum_le)).trans
      (discountedUtility_le_valueFunction hπ_feas)
  have hex_eps : ∀ y ∈ C, ∀ ε > (0 : ℝ), ∃ π ∈ feasiblePaths W Γ y,
      ((valueFunctionReal W Γ δ w y - ε : ℝ) : EReal) < discountedUtility δ w π := by
    intro y hy ε hε; by_contra hnone; push Not at hnone
    have hle : valueFunction W Γ δ w y ≤ ((valueFunctionReal W Γ δ w y - ε : ℝ) : EReal) := by
      rw [valueFunction_def]; exact iSup₂_le hnone
    rw [← coe_valueFunctionReal_eq (hV_fin y hy).1 (hV_fin y hy).2, EReal.coe_le_coe_iff] at hle
    linarith
  change a * valueFunctionReal W Γ δ w x₁ + b * valueFunctionReal W Γ δ w x₂ ≤
    valueFunctionReal W Γ δ w x
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨π₁, hπ₁, hU₁⟩ := hex_eps x₁ hx₁ ε hε; obtain ⟨π₂, hπ₂, hU₂⟩ := hex_eps x₂ hx₂ ε hε
  have hcomb : ((a * (valueFunctionReal W Γ δ w x₁ - ε) +
      b * (valueFunctionReal W Γ δ w x₂ - ε) : ℝ) : EReal) ≤ valueFunction W Γ δ w x := by
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hU₁.le (EReal.coe_nonneg.2 ha))
      (mul_le_mul_of_nonneg_left hU₂.le (EReal.coe_nonneg.2 hb))).trans (hpath_le π₁ hπ₁ π₂ hπ₂)
  rw [← coe_valueFunctionReal_eq (hV_fin x hxC).1 (hV_fin x hxC).2, EReal.coe_le_coe_iff] at hcomb
  nlinarith

/-- Pointwise Benveniste–Scheinkman differentiability lemma in an arbitrary real normed space: if
`V : X → ℝ` is concave on an open set `U` containing `xBar`, and a supporting function `φ : X → ℝ`
satisfies `φ xBar = V xBar`, `∀ᶠ x in 𝓝 xBar, φ x ≤ V x`, and `HasFDerivAt φ L xBar`, then
`HasFDerivAt V L xBar`. -/
theorem hasFDerivAt_of_concaveOn_ge_hasFDerivAt
    {U : Set X} {V φ : X → ℝ} {L : X →L[ℝ] ℝ} {xBar : X}
    (hU : IsOpen U) (hxBar : xBar ∈ U) (hV : ConcaveOn ℝ U V)
    (hφ_eq : φ xBar = V xBar) (hφ_le : ∀ᶠ x in 𝓝 xBar, φ x ≤ V x)
    (hφ_deriv : HasFDerivAt φ L xBar) :
    HasFDerivAt V L xBar := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hxBar) hφ_le)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (hφ_deriv.isLittleO.bound hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx ↦ ?_⟩
  set h : X := x - xBar
  have hx_mem : x ∈ Metric.ball xBar r₁ := hx.trans_le (min_le_left _ _)
  have hxm_mem : xBar - h ∈ Metric.ball xBar r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact dist_eq_norm x xBar ▸ hx_mem
  have hxm_r2 : dist (xBar - h) xBar < r₂ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_eq_norm]
    exact hx.trans_le (min_le_right _ _)
  have hφx : φ x ≤ V x := (hball₁ hx_mem).2
  have hφxm : φ (xBar - h) ≤ V (xBar - h) := (hball₁ hxm_mem).2
  have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (xBar - h)) = xBar := by
    rw [← smul_add, show x + (xBar - h) = (2 : ℝ) • xBar by dsimp [h]; rw [two_smul]; abel,
      smul_smul]; norm_num
  have hconc := hV.2 (hball₁ hx_mem).1 (hball₁ hxm_mem).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hconc
  have hb1 : |φ x - φ xBar - L h| ≤ ε * ‖h‖ := by
    simpa [Real.norm_eq_abs, h] using hball₂ (hx.trans_le (min_le_right _ _))
  have hb2 : |φ (xBar - h) - φ xBar - L (-h)| ≤ ε * ‖h‖ := by
    have hb := hball₂ hxm_r2; rwa [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs] at hb
  rw [L.map_neg] at hb2; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(abs_le.1 hb1).1], by linarith [(abs_le.1 hb2).1]⟩

/-- Continuous differentiability of differentiable concave functions in finite dimensions: if `U`
is open in a finite-dimensional real normed space `X`, `V : X → ℝ` is concave on `U`, and `V` is
Fréchet differentiable at every point of `U`, then `ContDiffOn ℝ 1 V U`. -/
theorem contDiffOn_one_of_concaveOn_hasFDerivAt
    [FiniteDimensional ℝ X] {U : Set X} {V : X → ℝ}
    (hU : IsOpen U) (hV : ConcaveOn ℝ U V) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ V x) :
    ContDiffOn ℝ 1 V U := by
  have hg_cvx : ConvexOn ℝ U (-V) := hV.neg
  have hg_lip : LocallyLipschitzOn U (-V) := ConvexOn.locallyLipschitzOn hU hg_cvx
  have hg_cont : ContinuousOn (-V) U := hg_lip.continuousOn
  have hg_diff : ∀ x ∈ U, DifferentiableAt ℝ (-V) x := fun x hx ↦ (hdiff x hx).neg
  have hcont_g : ContinuousOn (fderiv ℝ (-V)) U := by
    intro x₀ hx₀
    rw [continuousWithinAt_iff_continuousAt (hU.mem_nhds hx₀)]
    change Tendsto (fderiv ℝ (-V)) (𝓝 x₀) (𝓝 (fderiv ℝ (-V) x₀))
    rw [tendsto_iff_seq_tendsto]; intro x hx_lim
    obtain ⟨L, hL0, W, hW, hWlip⟩ := isLocallyLipschitzAt_of_locallyLipschitzOn hU hg_lip hx₀
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx₀) hW)
    have hev_ball : ∀ᶠ n in atTop, x n ∈ Metric.ball x₀ r :=
      hx_lim.eventually (Metric.ball_mem_nhds x₀ hr)
    have hnorm_bound : ∀ y ∈ Metric.ball x₀ r,
        fderiv ℝ (-V) y ∈ Metric.closedBall (0 : X →L[ℝ] ℝ) L := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hlip_y : IsLocallyLipschitzWithAt L (-V) y :=
        ⟨hL0, Metric.ball x₀ r, Metric.isOpen_ball.mem_nhds hy,
          fun a ha b hb ↦ hWlip a (hball ha).2 b (hball hb).2⟩
      exact hlip_y.norm_le_of_mem_clarkeSubdiff
        (hasGateauxDerivAt_of_hasFDerivAt (hg_diff y (hball hy).1).hasFDerivAt).mem_clarkeSubdiff
    have hsub_lim : ∀ φ : ℕ → ℕ, StrictMono φ →
        ∀ p : X →L[ℝ] ℝ, Tendsto (fun k ↦ fderiv ℝ (-V) (x (φ k))) atTop (𝓝 p) →
        p = fderiv ℝ (-V) x₀ := by
      intro φ hφ p hp
      have hp_sub : p ∈ convexSubdiffOn U (-V) x₀ := by
        intro y hy
        have hle_k : ∀ᶠ k in atTop,
            fderiv ℝ (-V) (x (φ k)) (y - x (φ k)) ≤ (-V) y - (-V) (x (φ k)) := by
          filter_upwards [hφ.tendsto_atTop.eventually hev_ball] with k hk
          have hxkU : x (φ k) ∈ U := (hball hk).1
          have hxk_sub : fderiv ℝ (-V) (x (φ k)) ∈ convexSubdiffOn U (-V) (x (φ k)) := by
            rw [convexSubdiffOn_eq_clarkeSubdiff hU hg_lip hg_cvx hxkU]
            exact (hasGateauxDerivAt_of_hasFDerivAt
              (hg_diff (x (φ k)) hxkU).hasFDerivAt).mem_clarkeSubdiff
          exact hxk_sub y hy
        have hlim_lhs : Tendsto (fun k ↦ fderiv ℝ (-V) (x (φ k)) (y - x (φ k))) atTop
            (𝓝 (p (y - x₀))) := by
          have hpair : Tendsto (fun k ↦ (fderiv ℝ (-V) (x (φ k)), y - x (φ k))) atTop
              (𝓝 (p, y - x₀)) := by
            rw [nhds_prod_eq]
            simpa [Function.comp_def] using
              hp.prodMk ((tendsto_const_nhds (x := y)).sub (hx_lim.comp hφ.tendsto_atTop))
          exact isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp hpair
        have hlim_rhs : Tendsto (fun k ↦ (-V) y - (-V) (x (φ k))) atTop
            (𝓝 ((-V) y - (-V) x₀)) :=
          (tendsto_const_nhds (x := (-V) y)).sub (((hg_cont x₀ hx₀).continuousAt
            (hU.mem_nhds hx₀)).tendsto.comp (hx_lim.comp hφ.tendsto_atTop))
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_k
      have hdir : ∀ w : X, p w ≤ fderiv ℝ (-V) x₀ w := fun w ↦ by
        have hslope : Tendsto (fun t : ℝ ↦ ((-V) (x₀ + t • w) - (-V) x₀) / t) (𝓝[>] (0 : ℝ))
            (𝓝 (fderiv ℝ (-V) x₀ w)) := by
          simpa [smul_eq_mul, div_eq_inv_mul] using
            hasGateauxDerivAt_of_hasFDerivAt (hg_diff x₀ hx₀).hasFDerivAt w
        refine ge_of_tendsto hslope ?_
        have hcont_l : Continuous (fun t : ℝ ↦ x₀ + t • w) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have h0_l : Tendsto (fun t : ℝ ↦ x₀ + t • w) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
          simpa using hcont_l.tendsto 0
        filter_upwards [(h0_l.mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds hx₀),
          self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t htU ht0
        have hineq := mem_convexSubdiffOn_iff_add.1 hp_sub (t • w) htU
        rw [p.map_smul, smul_eq_mul] at hineq; exact (le_div_iff₀ ht0).2 (by linarith)
      ext w; have hw2 := hdir (-w); rw [p.map_neg, map_neg] at hw2; linarith [hdir w]
    by_contra hnot; rw [tendsto_atTop_nhds] at hnot; push Not at hnot
    obtain ⟨O, hO_mem, hOo, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop, fderiv ℝ (-V) (x n) ∉ O ∧ x n ∈ Metric.ball x₀ r := by
      rw [frequently_atTop]; obtain ⟨M, hM⟩ := eventually_atTop.1 hev_ball
      intro N; obtain ⟨n, hn, hno⟩ := hfreq (max N M)
      exact ⟨n, (le_max_left N M).trans hn, hno, hM n ((le_max_right N M).trans hn)⟩
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq'
    obtain ⟨p, _, ψ, hψ_mono, hp_lim⟩ :=
      (isCompact_closedBall (0 : X →L[ℝ] ℝ) L).tendsto_subseq fun k ↦ hnorm_bound _ (hφ_prop k).2
    rw [hsub_lim (φ ∘ ψ) (hφ_mono.comp hψ_mono) p hp_lim] at hp_lim
    obtain ⟨k, hk⟩ := (hp_lim.eventually (hOo.mem_nhds hO_mem)).exists
    exact (hφ_prop (ψ k)).1 hk
  have hcont_V : ContinuousOn (fderiv ℝ V) U := hcont_g.neg.congr fun x hx ↦ by
    change fderiv ℝ V x = -fderiv ℝ (-V) x
    rw [(hdiff x hx).hasFDerivAt.fderiv, (hdiff x hx).hasFDerivAt.neg.fderiv, neg_neg]
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun x hx ↦ (hdiff x hx).differentiableWithinAt, fun h ↦ absurd h (by simp),
    contDiffOn_zero.2 hcont_V⟩

/-- Benveniste–Scheinkman envelope theorem in a finite-dimensional real normed space: if `W` is
open, `T = correspondenceGraph (closure W) Γ` is convex, `w` is concave on `T` (with no `+∞`
values), real-valued and `C¹` on `interior T`, `V̄` is finite on `W`, discounted partial sums
converge along feasible paths starting in `W`, and every `x ∈ W` admits an interior optimal choice
`(x, y) ∈ interior T` with `y ∈ G(x)`, then `valueFunctionReal` is `C¹` on `W` and for every
`xBar ∈ W` and `yBar ∈ G(xBar)` with `(xBar, yBar) ∈ interior T`,
`HasFDerivAt (valueFunctionReal W Γ δ w) (fderiv ℝ (fun x ↦ (w (x, yBar)).toReal) xBar) xBar`. -/
theorem benveniste_scheinkman_envelope [FiniteDimensional ℝ X]
    {W : Set X} {Γ : X → Set X} {δ : ℝ} {w : X × X → EReal} (hW_open : IsOpen W) (hδ_pos : 0 < δ)
    (hw_ne_top : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hT_conv : Convex ℝ (correspondenceGraph (closure W) Γ))
    (hw_conc : ∀ ⦃p⦄, p ∈ correspondenceGraph (closure W) Γ →
      ∀ ⦃q⦄, q ∈ correspondenceGraph (closure W) Γ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ((a : ℝ) : EReal) * w p + ((b : ℝ) : EReal) * w q ≤ w (a • p + b • q))
    (hw_int_fin : ∀ p ∈ interior (correspondenceGraph (closure W) Γ), w p ≠ ⊥ ∧ w p ≠ ⊤)
    (hw_int_c1 : ContDiffOn ℝ 1 (fun p ↦ (w p).toReal)
      (interior (correspondenceGraph (closure W) Γ)))
    (hG_int : ∀ x ∈ W, ∃ y ∈ policyCorr W Γ δ w x,
      (x, y) ∈ interior (correspondenceGraph (closure W) Γ))
    (hconv : ∀ x ∈ W, ∀ π ∈ feasiblePaths W Γ x,
      ∃ L : EReal, Tendsto (discountedPartialSum δ w π) atTop (𝓝 L)) :
    ContDiffOn ℝ 1 (valueFunctionReal W Γ δ w) W ∧
      ∀ xBar ∈ W, ∀ yBar ∈ policyCorr W Γ δ w xBar,
        (xBar, yBar) ∈ interior (correspondenceGraph (closure W) Γ) →
          HasFDerivAt (valueFunctionReal W Γ δ w)
            (fderiv ℝ (fun x ↦ (w (x, yBar)).toReal) xBar) xBar := by
  set T : Set (X × X) := correspondenceGraph (closure W) Γ
  have hconc_ball : ∀ x₀ ∈ W, ∀ {r : ℝ}, Metric.ball x₀ r ⊆ W →
      ConcaveOn ℝ (Metric.ball x₀ r) (valueFunctionReal W Γ δ w) := fun x₀ _ r hballW ↦
    concaveOn_valueFunctionReal_of_convex_graph hδ_pos hT_conv hw_conc (convex_ball x₀ r)
      (fun x hx ↦ hV_fin x (hballW hx)) (fun x hx ↦ hconv x (hballW hx))
  have hpoint : ∀ xBar ∈ W, ∀ yBar ∈ policyCorr W Γ δ w xBar, (xBar, yBar) ∈ interior T →
      HasFDerivAt (valueFunctionReal W Γ δ w)
        (fderiv ℝ (fun x ↦ (w (x, yBar)).toReal) xBar) xBar := by
    intro xBar hxBar yBar hyBar hint
    obtain ⟨r, hr, hballW⟩ := Metric.isOpen_iff.1 hW_open xBar hxBar
    obtain ⟨A, B, hAo, hxA, _, hyB, hAB⟩ := mem_nhds_prod_iff'.1 (isOpen_interior.mem_nhds hint)
    let φ : X → ℝ := fun x ↦ (w (x, yBar)).toReal + δ * valueFunctionReal W Γ δ w yBar
    have hφ_eq : φ xBar = valueFunctionReal W Γ δ w xBar :=
      (valueFunctionReal_eq_add_of_mem_policyCorr hδ_pos (subset_closure hxBar)
        (fun u hu ↦ hw_ne_top (xBar, u) ⟨subset_closure hxBar, hu⟩)
        (hV_fin xBar hxBar).1 (hV_fin xBar hxBar).2 hyBar).symm
    obtain ⟨_, _, hy_bot, hy_top⟩ := reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ_pos
      (subset_closure hxBar) (fun u hu ↦ hw_ne_top (xBar, u) ⟨subset_closure hxBar, hu⟩)
      (hV_fin xBar hxBar).1 (hV_fin xBar hxBar).2 hyBar
    have hφ_le : ∀ᶠ x in 𝓝 xBar, φ x ≤ valueFunctionReal W Γ δ w x := by
      filter_upwards [inter_mem (hW_open.mem_nhds hxBar) (hAo.mem_nhds hxA)] with x ⟨hxW, hxA'⟩
      have hxy_int : (x, yBar) ∈ interior T := hAB (mk_mem_prod hxA' hyB)
      exact valueFunctionReal_ge_add_of_mem hδ_pos (subset_closure hxW) (interior_subset hxy_int).2
        (hw_int_fin _ hxy_int).1 (hw_int_fin _ hxy_int).2 hy_bot hy_top
        (hV_fin x hxW).1 (hV_fin x hxW).2
    have hdiff_slice : DifferentiableAt ℝ (fun x ↦ (w (x, yBar)).toReal) xBar :=
      DifferentiableAt.comp (f := fun x : X ↦ (x, yBar)) (g := fun p : X × X ↦ (w p).toReal) xBar
        ((hw_int_c1.contDiffAt (isOpen_interior.mem_nhds hint)).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const yBar))
    exact hasFDerivAt_of_concaveOn_ge_hasFDerivAt isOpen_ball (mem_ball_self hr)
      (hconc_ball xBar hxBar hballW) hφ_eq hφ_le
      (by simpa [φ] using hdiff_slice.hasFDerivAt.add_const (δ * valueFunctionReal W Γ δ w yBar))
  refine ⟨fun x₀ hx₀ ↦ ?_, hpoint⟩
  obtain ⟨r, hr, hballW⟩ := Metric.isOpen_iff.1 hW_open x₀ hx₀
  exact ((contDiffOn_one_of_concaveOn_hasFDerivAt isOpen_ball (hconc_ball x₀ hx₀ hballW) fun x hx ↦
    let ⟨y, hy_pol, hy_int⟩ := hG_int x (hballW hx)
    (hpoint x (hballW hx) y hy_pol hy_int).differentiableAt).contDiffAt
    (Metric.ball_mem_nhds x₀ hr)).contDiffWithinAt

/-- Euclidean-space specialization (`X = EuclideanSpace ℝ (Fin n)`) of the Benveniste–Scheinkman
envelope theorem. -/
theorem benveniste_scheinkman_envelope_euclidean {n : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin n))}
    {Γ : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {δ : ℝ} {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EReal}
    (hW_open : IsOpen W) (hδ_pos : 0 < δ)
    (hw_ne_top : ∀ p ∈ correspondenceGraph (closure W) Γ, w p ≠ ⊤)
    (hV_fin : ∀ x ∈ W, valueFunction W Γ δ w x ≠ ⊥ ∧ valueFunction W Γ δ w x ≠ ⊤)
    (hT_conv : Convex ℝ (correspondenceGraph (closure W) Γ))
    (hw_conc : ∀ ⦃p⦄, p ∈ correspondenceGraph (closure W) Γ →
      ∀ ⦃q⦄, q ∈ correspondenceGraph (closure W) Γ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ((a : ℝ) : EReal) * w p + ((b : ℝ) : EReal) * w q ≤ w (a • p + b • q))
    (hw_int_fin : ∀ p ∈ interior (correspondenceGraph (closure W) Γ), w p ≠ ⊥ ∧ w p ≠ ⊤)
    (hw_int_c1 : ContDiffOn ℝ 1 (fun p ↦ (w p).toReal)
      (interior (correspondenceGraph (closure W) Γ)))
    (hG_int : ∀ x ∈ W, ∃ y ∈ policyCorr W Γ δ w x,
      (x, y) ∈ interior (correspondenceGraph (closure W) Γ))
    (hconv : ∀ x ∈ W, ∀ π ∈ feasiblePaths W Γ x,
      ∃ L : EReal, Tendsto (discountedPartialSum δ w π) atTop (𝓝 L)) :
    ContDiffOn ℝ 1 (valueFunctionReal W Γ δ w) W ∧
      ∀ xBar ∈ W, ∀ yBar ∈ policyCorr W Γ δ w xBar,
        (xBar, yBar) ∈ interior (correspondenceGraph (closure W) Γ) →
          HasFDerivAt (valueFunctionReal W Γ δ w)
            (fderiv ℝ (fun x ↦ (w (x, yBar)).toReal) xBar) xBar :=
  benveniste_scheinkman_envelope hW_open hδ_pos hw_ne_top hV_fin hT_conv hw_conc hw_int_fin
    hw_int_c1 hG_int hconv

end BenvenisteScheinkman

/-! ### Bounded Continuous Models and Mordukhovich–Sagara Envelope Theorem -/

section BoundedContinuousModel

/-- Continuity of the real-valued value function in a bounded continuous model: if `Γ` is nonempty
compact-valued and both upper and lower hemicontinuous on `X`, `0 < δ < 1`, and `w : X × X → ℝ` is
continuous and uniformly bounded, then `valueFunctionReal Set.univ Γ δ (fun p ↦ (w p : EReal))` is
continuous on `X`. -/
theorem valueFunctionReal_continuous_of_bounded {X : Type*} [TopologicalSpace X]
    {Γ : X → Set X} {δ M : ℝ} {w : X × X → ℝ}
    (hΓ_ne : ∀ x, (Γ x).Nonempty) (hΓ_cpt : ∀ x, IsCompact (Γ x))
    (hΓ_uhc : UpperHemicontinuousOn Γ Set.univ) (hΓ_lhc : LowerHemicontinuousOn Γ Set.univ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hw_cont : Continuous w) (hw_bdd : ∀ p, |w p| ≤ M) :
    Continuous (valueFunctionReal Set.univ Γ δ (fun p ↦ (w p : EReal))) := by
  let wE : X × X → EReal := fun p ↦ (w p : EReal)
  set M' : ℝ := max M 0
  have hw_bdd' : ∀ p, |w p| ≤ M' := fun p ↦ (hw_bdd p).trans (le_max_left M 0)
  let φ : BoundedContinuousFunction X ℝ → X → X → ℝ := fun v x y ↦ w (x, y) + δ * v y
  have hφ_slice_cont : ∀ (v : BoundedContinuousFunction X ℝ) (x : X), Continuous (φ v x) :=
    fun v x ↦ (hw_cont.comp (continuous_const.prodMk continuous_id)).add
      (continuous_const.mul v.continuous)
  have bellmanCont : ∀ v : BoundedContinuousFunction X ℝ,
      Continuous (fun x ↦ correspondenceSup Γ (φ v) x) := fun v ↦
    continuousOn_univ.1 (continuousOn_correspondenceSup hΓ_uhc hΓ_lhc (fun x _ ↦ hΓ_cpt x)
      (fun x _ ↦ hΓ_ne x) (fun _ _ ↦ Set.subset_univ _)
      (hw_cont.add (continuous_const.mul (v.continuous.comp continuous_snd))).continuousOn)
  have bellmanArgmaxNe : ∀ (v : BoundedContinuousFunction X ℝ) (x : X),
      (correspondenceArgmax Γ (φ v) x).Nonempty := fun v x ↦
    nonempty_correspondenceArgmax_of_continuousOn (hΓ_cpt x) (hΓ_ne x)
      (hφ_slice_cont v x).continuousOn
  have bellmanBdd : ∀ (v : BoundedContinuousFunction X ℝ) (x : X),
      |correspondenceSup Γ (φ v) x| ≤ M' + δ * ‖v‖ := fun v x ↦ by
    obtain ⟨y, hy⟩ := bellmanArgmaxNe v x
    rw [← eq_correspondenceSup_of_mem_correspondenceArgmax (hΓ_cpt x)
      (hφ_slice_cont v x).continuousOn.upperSemicontinuousOn hy]
    calc |w (x, y) + δ * v y| ≤ |w (x, y)| + |δ * v y| := abs_add_le _ _
      _ = |w (x, y)| + δ * |v y| := by rw [abs_mul, abs_of_pos hδ_pos]
      _ ≤ M' + δ * ‖v‖ := add_le_add (hw_bdd' (x, y)) (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using v.norm_coe_le_norm y) hδ_pos.le)
  let T : BoundedContinuousFunction X ℝ → BoundedContinuousFunction X ℝ := fun v ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ correspondenceSup Γ (φ v) x, bellmanCont v⟩ (2 * (M' + δ * ‖v‖)) fun x y ↦ by
        rw [Real.dist_eq, ContinuousMap.coe_mk, abs_sub_le_iff]
        have h1 := abs_le.1 (bellmanBdd v x); have h2 := abs_le.1 (bellmanBdd v y)
        exact ⟨by linarith, by linarith⟩
  have hT_dist : ∀ u v : BoundedContinuousFunction X ℝ, dist (T u) (T v) ≤ δ * dist u v :=
    fun u v ↦ (BoundedContinuousFunction.dist_le (mul_nonneg hδ_pos.le dist_nonneg)).2 fun x ↦ by
      have hle : ∀ a b : BoundedContinuousFunction X ℝ, T a x - T b x ≤ δ * dist a b := fun a b ↦ by
        obtain ⟨y, hy⟩ := bellmanArgmaxNe a x; obtain ⟨z, hz⟩ := bellmanArgmaxNe b x
        have hTa : T a x = φ a x y :=
          (eq_correspondenceSup_of_mem_correspondenceArgmax (hΓ_cpt x)
            (hφ_slice_cont a x).continuousOn.upperSemicontinuousOn hy).symm
        have hTb : φ b x y ≤ T b x :=
          (hz.2 hy.1).trans_eq (eq_correspondenceSup_of_mem_correspondenceArgmax (hΓ_cpt x)
            (hφ_slice_cont b x).continuousOn.upperSemicontinuousOn hz)
        have hdiff : a y - b y ≤ dist a b := (le_abs_self _).trans
          (Real.dist_eq (a y) (b y) ▸ BoundedContinuousFunction.dist_coe_le_dist y)
        rw [hTa]; dsimp only [φ] at hTb ⊢; nlinarith
      rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨hle u v, by simpa [dist_comm] using hle v u⟩
  have hcontr : ContractingWith ⟨δ, hδ_pos.le⟩ T :=
    ⟨hδ_lt, LipschitzWith.of_dist_le_mul fun u v ↦ hT_dist u v⟩
  let vStar : BoundedContinuousFunction X ℝ := hcontr.fixedPoint T
  have hvStar_bell : ∀ x : X, (∃ y ∈ Γ x, vStar x = w (x, y) + δ * vStar y) ∧
      ∀ z ∈ Γ x, w (x, z) + δ * vStar z ≤ vStar x := fun x ↦ by
    obtain ⟨y, hy⟩ := bellmanArgmaxNe vStar x
    have hfix : correspondenceSup Γ (φ vStar) x = vStar x :=
      congrArg (fun f : BoundedContinuousFunction X ℝ ↦ f x) hcontr.fixedPoint_isFixedPt
    have hval : vStar x = w (x, y) + δ * vStar y := by
      rw [← hfix, ← eq_correspondenceSup_of_mem_correspondenceArgmax (hΓ_cpt x)
        (hφ_slice_cont vStar x).continuousOn.upperSemicontinuousOn hy]
    exact ⟨⟨y, hy.1, hval⟩, fun z hz ↦ hval ▸ hy.2 hz⟩
  have htail_and_sum : ∀ π : ℕ → X, Tendsto (fun N : ℕ ↦ δ ^ N * vStar (π N)) atTop (𝓝 0) ∧
      Summable (fun t : ℕ ↦ δ ^ t * w (π t, π (t + 1))) := fun π ↦
    ⟨squeeze_zero_norm (a := fun N : ℕ ↦ δ ^ N * ‖vStar‖) (fun N ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ_pos.le N)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using vStar.norm_coe_le_norm (π N)) (pow_nonneg hδ_pos.le N))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_pos.le hδ_lt).mul_const ‖vStar‖),
    Summable.of_norm_bounded ((hasSum_geometric_of_lt_one hδ_pos.le hδ_lt).summable.mul_left M')
      fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ_pos.le t), mul_comm (δ ^ t)]
        exact mul_le_mul_of_nonneg_right (hw_bdd' _) (pow_nonneg hδ_pos.le t)⟩
  have hvStar_eq : ∀ x : X, valueFunctionReal Set.univ Γ δ wE x = vStar x := fun x ↦ by
    have hV_le : valueFunction Set.univ Γ δ wE x ≤ (vStar x : EReal) := by
      rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
      have hpart_le : ∀ N : ℕ,
          (∑ t ∈ Finset.range N, δ ^ t * w (π t, π (t + 1))) + δ ^ N * vStar (π N) ≤ vStar x := by
        intro N; induction N with
        | zero => simp [hπ.1]
        | succ n ih =>
          rw [Finset.sum_range_succ, add_assoc]
          have hmul := mul_le_mul_of_nonneg_left
            ((hvStar_bell (π n)).2 (π (n + 1)) (hπ.2.2 n)) (pow_nonneg hδ_pos.le n)
          rw [pow_succ]; linarith
      obtain ⟨htail0, hsum⟩ := htail_and_sum π
      have hlim := hsum.hasSum.tendsto_sum_nat.add htail0; rw [add_zero] at hlim
      rw [discountedUtility_coe_eq_tsum hsum, EReal.coe_le_coe_iff]
      exact le_of_tendsto hlim (Eventually.of_forall hpart_le)
    have hV_ge : (vStar x : EReal) ≤ valueFunction Set.univ Γ δ wE x := by
      choose σ hσ_Γ hσ_eq using fun z : X ↦ (hvStar_bell z).1
      let π : ℕ → X := fun t ↦ σ^[t] x
      have hπ_feas : π ∈ feasiblePaths Set.univ Γ x :=
        ⟨rfl, fun _ ↦ by simp, fun t ↦ by
          change σ^[t + 1] x ∈ Γ (σ^[t] x); rw [Function.iterate_succ_apply']; exact hσ_Γ _⟩
      have hpart_eq : ∀ N : ℕ,
          (∑ t ∈ Finset.range N, δ ^ t * w (π t, π (t + 1))) + δ ^ N * vStar (π N) = vStar x := by
        intro N; induction N with
        | zero => simp [π]
        | succ n ih =>
          rw [Finset.sum_range_succ, add_assoc]
          have hstep : vStar (π n) = w (π n, π (n + 1)) + δ * vStar (π (n + 1)) := by
            rw [show π (n + 1) = σ (π n) from Function.iterate_succ_apply' σ n x]; exact hσ_eq _
          rw [hstep] at ih; rw [pow_succ]; linarith
      obtain ⟨htail0, hsum⟩ := htail_and_sum π
      have hlim := hsum.hasSum.tendsto_sum_nat.add htail0; rw [add_zero] at hlim
      refine le_trans ?_ (discountedUtility_le_valueFunction hπ_feas)
      rw [discountedUtility_coe_eq_tsum hsum,
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N ↦ (hpart_eq N).symm)]
    rw [valueFunctionReal_def, le_antisymm hV_le hV_ge, EReal.toReal_coe]
  exact vStar.continuous.congr fun x ↦ (hvStar_eq x).symm

section MordukhovichSagara

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma policyCorr_closed_and_uhc_of_bounded {Γ : X → Set X} {δ M : ℝ} {w : X × X → ℝ}
    (hΓ_ne : ∀ x, (Γ x).Nonempty) (hΓ_cpt : ∀ x, IsCompact (Γ x))
    (hΓ_uhc : UpperHemicontinuousOn Γ Set.univ) (hΓ_lhc : LowerHemicontinuousOn Γ Set.univ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hw_cont : Continuous w) (hw_bdd : ∀ p, |w p| ≤ M) :
    (∀ x : X, valueFunction Set.univ Γ δ (fun p ↦ (w p : EReal)) x ≠ ⊥ ∧
        valueFunction Set.univ Γ δ (fun p ↦ (w p : EReal)) x ≠ ⊤) ∧
      (∀ x : X, IsClosed (policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) x)) ∧
      UpperHemicontinuousOn (policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal))) Set.univ := by
  let wE : X × X → EReal := fun p ↦ (w p : EReal)
  have hV_fin : ∀ x : X, valueFunction Set.univ Γ δ wE x ≠ ⊥ ∧
      valueFunction Set.univ Γ δ wE x ≠ ⊤ := fun x ↦
    let h := valueFunction_ne_of_bounded hδ_pos.le hδ_lt
      (nonempty_feasiblePaths (fun _ _ _ _ ↦ by simp) (fun z _ ↦ hΓ_ne z) (by simp))
      (fun p _ ↦ hw_bdd p)
    ⟨h.1, h.2.1⟩
  have hV_contE : Continuous (valueFunction Set.univ Γ δ wE) :=
    (continuous_coe_real_ereal.comp (valueFunctionReal_continuous_of_bounded hΓ_ne hΓ_cpt hΓ_uhc
      hΓ_lhc hδ_pos hδ_lt hw_cont hw_bdd)).congr fun x ↦
      coe_valueFunctionReal_eq (hV_fin x).1 (hV_fin x).2
  have hobj_cont : ContinuousOn (bellmanObj δ wE (valueFunction Set.univ Γ δ wE))
      (correspondenceGraph Set.univ Γ) :=
    continuousOn_bellmanObj_of_continuousOn hδ_pos
      (continuous_coe_real_ereal.comp hw_cont).continuousOn hV_contE.continuousOn
      (fun _ _ _ _ ↦ by simp) (fun p _ ↦ EReal.coe_ne_top _) (fun z _ ↦ (hV_fin z).2)
  refine ⟨hV_fin, fun x ↦ ?_, ?_⟩
  · rw [policyCorr_def]
    exact (isCompact_erealCorrespondenceArgmax (hΓ_cpt x) (hobj_cont.upperSemicontinuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨mem_univ x, hy⟩)).isClosed
  · have hfun : policyCorr Set.univ Γ δ wE =
        erealCorrespondenceArgmax Γ (bellmanObj δ wE (valueFunction Set.univ Γ δ wE)) := by
      ext x y; rw [policyCorr_def]
    change UpperHemicontinuousOn (policyCorr Set.univ Γ δ wE) Set.univ
    rw [hfun]
    exact fun x hx ↦ upperHemicontinuousWithinAt_erealCorrespondenceArgmax hx (hΓ_cpt x)
      (hΓ_uhc x hx) (hΓ_lhc x hx) hobj_cont

/-- Mordukhovich–Sagara Clarke envelope theorem in a bounded continuous global model (general
multi-valued policy form): for `W = Set.univ`, `0 < δ < 1`, bounded continuous `w : X × X → ℝ`,
and nonempty compact-valued continuous `Γ`, local Lipschitzness of `w` near `(xBar, y)` for
`y ∈ G(xBar)`, local policy-inclusion `G(x) ⊆ Γ(x')` on `W'`, and joint Clarke regularity of `w`
on `{xBar} × G(xBar)` imply that `V̄` is locally Lipschitz at `xBar`, satisfies the directional
bound `∀ v, ∃ yBar ∈ G(xBar), V̄°(xBar; v) ≤ w_{yBar}°(xBar; v)`, and satisfies
`∂°V̄(xBar) ⊆ weakStarClosure (convexHull ℝ (⋃ yBar ∈ G(xBar), ∂°_x w(xBar, yBar)))`. -/
theorem mordukhovich_sagara_envelope_hull
    {Γ : X → Set X} {δ M : ℝ} {w : X × X → ℝ} {W' : Set X} {xBar : X}
    (hΓ_ne : ∀ x, (Γ x).Nonempty) (hΓ_cpt : ∀ x, IsCompact (Γ x))
    (hΓ_uhc : UpperHemicontinuousOn Γ Set.univ) (hΓ_lhc : LowerHemicontinuousOn Γ Set.univ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hw_cont : Continuous w) (hw_bdd : ∀ p, |w p| ≤ M)
    (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hG_feas : ∀ x ∈ W', ∀ x' ∈ W',
      (policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) x).Nonempty ∧
        policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) x ⊆ Γ x')
    (hw_lip : ∀ y ∈ policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar,
      IsLocallyLipschitzAt w (xBar, y))
    (hreg : ∀ yBar ∈ policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar,
      IsClarkeRegularAt w (xBar, yBar)) :
    IsLocallyLipschitzAt (valueFunctionReal Set.univ Γ δ (fun p ↦ (w p : EReal))) xBar ∧
      (∀ v : X, ∃ yBar ∈ policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar,
        clarkeDirDeriv (valueFunctionReal Set.univ Γ δ (fun p ↦ (w p : EReal))) xBar v ≤
          partialClarkeDirDerivX w xBar yBar v) ∧
      clarkeSubdiff (valueFunctionReal Set.univ Γ δ (fun p ↦ (w p : EReal))) xBar ⊆
        weakStarClosure (convexHull ℝ
          (⋃ yBar ∈ policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar,
            partialClarkeSubdiffX w xBar yBar)) := by
  let wE : X × X → EReal := fun p ↦ (w p : EReal)
  obtain ⟨hV_fin, hG_closed, hG_uhc_on⟩ :=
    policyCorr_closed_and_uhc_of_bounded hΓ_ne hΓ_cpt hΓ_uhc hΓ_lhc hδ_pos hδ_lt hw_cont hw_bdd
  have hcl_eq : closure (policyCorr Set.univ Γ δ wE xBar) = policyCorr Set.univ Γ δ wE xBar :=
    (hG_closed xBar).closure_eq
  have htoReal : (fun p : X × X ↦ (wE p).toReal) = w := by ext p; simp [wE]
  simpa [wE, hcl_eq, htoReal] using clarke_envelope_weakStarClosure_convexHull (W := Set.univ)
    (W' := W') (Γ := Γ) (δ := δ) (w := wE) (xBar := xBar) hδ_pos (fun p _ ↦ EReal.coe_ne_top _)
    (fun x _ ↦ hV_fin x) (subset_univ W') hW'_open hxBar_W' (hΓ_cpt xBar)
    (fun x hx x' hx' ↦ let ⟨⟨y, hy⟩, hsub⟩ := hG_feas x hx x' hx'; ⟨y, hy, hsub hy⟩)
    (fun y hy ↦ ⟨Eventually.of_forall fun p ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
      htoReal.symm ▸ hw_lip y (hcl_eq ▸ hy)⟩)
    (fun yBar hyBar ↦ htoReal.symm ▸ hreg yBar (by rwa [inter_univ, hcl_eq] at hyBar))
    (subset_univ _) (upperHemicontinuousWithinAt_univ_iff.1 (hG_uhc_on xBar (mem_univ xBar)))

/-- Single-policy Mordukhovich–Sagara Clarke envelope theorem: under the hypotheses of
`mordukhovich_sagara_envelope_hull`, if `policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar` is
the singleton `{yBar}`, then `V̄` is locally Lipschitz at `xBar` and
`clarkeSubdiff V̄ xBar ⊆ partialClarkeSubdiffX w xBar yBar`. -/
theorem mordukhovich_sagara_envelope_singleton
    {Γ : X → Set X} {δ M : ℝ} {w : X × X → ℝ} {W' : Set X} {xBar yBar : X}
    (hΓ_ne : ∀ x, (Γ x).Nonempty) (hΓ_cpt : ∀ x, IsCompact (Γ x))
    (hΓ_uhc : UpperHemicontinuousOn Γ Set.univ) (hΓ_lhc : LowerHemicontinuousOn Γ Set.univ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hw_cont : Continuous w) (hw_bdd : ∀ p, |w p| ≤ M)
    (hW'_open : IsOpen W') (hxBar_W' : xBar ∈ W')
    (hG_feas : ∀ x ∈ W', ∀ x' ∈ W',
      (policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) x).Nonempty ∧
        policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) x ⊆ Γ x')
    (hw_lip : ∀ y ∈ policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar,
      IsLocallyLipschitzAt w (xBar, y))
    (hreg : ∀ y ∈ policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar,
      IsClarkeRegularAt w (xBar, y))
    (hG_sing : policyCorr Set.univ Γ δ (fun p ↦ (w p : EReal)) xBar = {yBar}) :
    IsLocallyLipschitzAt (valueFunctionReal Set.univ Γ δ (fun p ↦ (w p : EReal))) xBar ∧
      clarkeSubdiff (valueFunctionReal Set.univ Γ δ (fun p ↦ (w p : EReal))) xBar ⊆
        partialClarkeSubdiffX w xBar yBar := by
  obtain ⟨hV_lip, hdir, _⟩ := mordukhovich_sagara_envelope_hull hΓ_ne hΓ_cpt hΓ_uhc hΓ_lhc
    hδ_pos hδ_lt hw_cont hw_bdd hW'_open hxBar_W' hG_feas hw_lip hreg
  refine ⟨hV_lip, fun p hp v ↦ ?_⟩
  obtain ⟨y, hy, hle⟩ := hdir v
  exact (hp v).trans ((mem_singleton_iff.1 (hG_sing ▸ hy)) ▸ hle)

end MordukhovichSagara

end BoundedContinuousModel

/-! ### Sharpness Counterexamples for Source Statement Discrepancies -/

section Counterexamples

private lemma sin_abs_le_sin_one {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : |Real.sin y| ≤ Real.sin 1 := by
  have h1_pi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy.2, h1_pi]))]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith [hy.2]⟩ ⟨by linarith, h1_pi⟩
      hy.2
  · have hpos :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -y) (by linarith [hy.1, h1_pi])
    rw [abs_of_nonpos (by rw [Real.sin_neg] at hpos; linarith), ← Real.sin_neg]
    exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hy.1], by linarith [hy.1]⟩
      ⟨by linarith, h1_pi⟩ (by linarith [hy.1])

private lemma sin_abs_eq_sin_one_iff {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    |Real.sin y| = Real.sin 1 ↔ y = -1 ∨ y = 1 := by
  have h1_pi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl <;> simp [Real.sin_neg, abs_of_pos hsin1_pos]⟩
  rcases le_or_gt 0 y with hy0 | hy0
  · right; rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy.2, h1_pi]))]
      at heq
    by_contra hne
    linarith [Real.strictMonoOn_sin ⟨by linarith, by linarith [hy.2]⟩ ⟨by linarith, h1_pi⟩
      (lt_of_le_of_ne hy.2 hne)]
  · left; have hpos :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -y) (by linarith [hy.1, h1_pi])
    rw [abs_of_nonpos (by rw [Real.sin_neg] at hpos; linarith), ← Real.sin_neg] at heq
    by_contra hne
    linarith [Real.strictMonoOn_sin (a := -y) (b := 1) ⟨by linarith [hy.1], by linarith [hy.1]⟩
      ⟨by linarith, h1_pi⟩ (lt_of_le_of_ne (by linarith [hy.1]) (fun h ↦ hne (by linarith)))]

/-- Counterexample demonstrating that without single-valuedness of `G(xBar)`, the single-policy
inclusion `∂°V̄(xBar) ⊆ ∂°_x w(xBar, yBar)` can fail for every `yBar ∈ closure (G xBar)` even
when all global bounded continuous hypotheses and all open-domain hypotheses hold: on `X = ℝ`,
`W = Set.univ`, `Γ x = [-1, 1]`, `δ = 1 / 2`, `w (x, y) = sin x * sin y`, we have
`V̄(x) = sin 1 * |sin x| + (sin 1) ^ 2` and `G(0) = {-1, 1}`, yet `∂°V̄(0)` contains both
`±(sin 1) • id` while `∂°_x w(0, ±1) = {±(sin 1) • id}`. -/
theorem thm2_thm3_multi_policy_counterexample :
    let Γ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1 * Real.sin p.2
    let wE : ℝ × ℝ → EReal := fun p ↦ (w p : EReal)
    (∀ x, (Γ x).Nonempty ∧ IsCompact (Γ x)) ∧
      UpperHemicontinuousOn Γ Set.univ ∧ LowerHemicontinuousOn Γ Set.univ ∧
      Continuous w ∧ (∀ p, |w p| ≤ 1) ∧
      (∀ p, IsLocallyLipschitzAt w p ∧ IsClarkeRegularAt w p) ∧
      (∀ x, valueFunctionReal Set.univ Γ (1 / 2) wE x =
        Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2) ∧
      policyCorr Set.univ Γ (1 / 2) wE 0 = {(-1 : ℝ), 1} ∧
      UpperHemicontinuousAt (policyCorr Set.univ Γ (1 / 2) wE) 0 ∧
      (∀ x, valueFunction Set.univ Γ (1 / 2) wE x ≠ ⊥ ∧
        valueFunction Set.univ Γ (1 / 2) wE x ≠ ⊤) ∧
      (∀ x x', (policyCorr Set.univ Γ (1 / 2) wE x).Nonempty ∧
        (policyCorr Set.univ Γ (1 / 2) wE x ∩ Γ x').Nonempty ∧
        policyCorr Set.univ Γ (1 / 2) wE x ⊆ Γ x') ∧
      closure (policyCorr Set.univ Γ (1 / 2) wE 0) ⊆ Set.univ ∧
      ¬ ∃ yBar ∈ closure (policyCorr Set.univ Γ (1 / 2) wE 0),
        clarkeSubdiff (valueFunctionReal Set.univ Γ (1 / 2) wE) 0 ⊆
          partialClarkeSubdiffX w 0 yBar := by
  intro Γ w wE
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hw_cont : Continuous w :=
    (Real.continuous_sin.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
  have hw_bdd : ∀ p, |w p| ≤ 1 := fun p ↦ by
    rw [show |w p| = |Real.sin p.1| * |Real.sin p.2| from abs_mul _ _, ← one_mul (1 : ℝ)]
    exact mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
  have hΓ_uhc : UpperHemicontinuousOn Γ Set.univ :=
    upperHemicontinuousOn_iff_forall_isOpen.2 fun _ _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have hΓ_lhc : LowerHemicontinuousOn Γ Set.univ :=
    lowerHemicontinuousOn_iff.2 fun _ _ ↦ lowerHemicontinuousWithinAt_iff.2
      fun _ _ h ↦ Eventually.of_forall fun _ ↦ h
  have hw_c1 : ContDiff ℝ 1 w :=
    (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  have hw_lip_reg : ∀ p : ℝ × ℝ, IsLocallyLipschitzAt w p ∧ IsClarkeRegularAt w p := fun p ↦
    ⟨locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hw_c1.locallyLipschitz p,
      (hasStrongDerivAt_of_hasStrictFDerivAt
        (hw_c1.hasStrictFDerivAt (x := p) one_ne_zero)).isClarkeRegularAt⟩
  have hgeom_half : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable
  have hsum_path : ∀ π : ℕ → ℝ, Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w (π t, π (t + 1))) :=
    fun π ↦ Summable.of_norm_bounded (hgeom_half.mul_left 1) fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_bdd _) (pow_nonneg (by norm_num) t)
  have hV_formula : ∀ x : ℝ, valueFunction Set.univ Γ (1 / 2) wE x =
      ((Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2 : ℝ) : EReal) := fun x ↦ by
    have hgeom_val : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.sin 1 ^ 2 = Real.sin 1 ^ 2 := by
      rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * Real.sin 1 ^ 2) = fun n : ℕ ↦
        (1 / 2 : ℝ) * Real.sin 1 ^ 2 * (1 / 2 : ℝ) ^ n from funext fun n ↦ by rw [pow_succ]; ring,
        tsum_mul_left, (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]; ring
    refine le_antisymm ?_ ?_
    · rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
      rw [discountedUtility_coe_eq_tsum (hsum_path π), EReal.coe_le_coe_iff]
      let g : ℕ → ℝ := fun t ↦ if t = 0 then Real.sin 1 * |Real.sin x|
        else (1 / 2 : ℝ) ^ t * Real.sin 1 ^ 2
      have hg_sum : Summable g := (summable_nat_add_iff 1).1 <| by
        simpa [g] using (summable_nat_add_iff 1).2 (hgeom_half.mul_right (Real.sin 1 ^ 2))
      have hg_tsum : ∑' t, g t = Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2 := by
        rw [hg_sum.tsum_eq_zero_add]
        simpa [g] using congrArg (Real.sin 1 * |Real.sin x| + ·) hgeom_val
      rw [← hg_tsum]; refine (hsum_path π).tsum_le_tsum (fun t ↦ ?_) hg_sum
      cases t with
      | zero =>
        simp only [pow_zero, one_mul, g, ↓reduceIte, w, hπ.1]
        calc Real.sin x * Real.sin (π 1) ≤ |Real.sin x * Real.sin (π 1)| := le_abs_self _
          _ = |Real.sin x| * |Real.sin (π 1)| := abs_mul _ _
          _ ≤ |Real.sin x| * Real.sin 1 :=
            mul_le_mul_of_nonneg_left (sin_abs_le_sin_one (hπ.2.2 0)) (abs_nonneg _)
          _ = Real.sin 1 * |Real.sin x| := mul_comm _ _
      | succ k =>
        simp only [g, Nat.succ_ne_zero, ↓reduceIte, w]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) (k + 1))
        calc Real.sin (π (k + 1)) * Real.sin (π (k + 2))
            ≤ |Real.sin (π (k + 1)) * Real.sin (π (k + 2))| := le_abs_self _
          _ = |Real.sin (π (k + 1))| * |Real.sin (π (k + 2))| := abs_mul _ _
          _ ≤ Real.sin 1 * Real.sin 1 := mul_le_mul (sin_abs_le_sin_one (hπ.2.2 k))
              (sin_abs_le_sin_one (hπ.2.2 (k + 1))) (abs_nonneg _) hsin1_pos.le
          _ = Real.sin 1 ^ 2 := (sq _).symm
    · let s : ℝ := if 0 ≤ Real.sin x then 1 else -1
      let π : ℕ → ℝ := fun t ↦ if t = 0 then x else s
      have hπ_feas : π ∈ feasiblePaths Set.univ Γ x := ⟨rfl, fun _ ↦ by simp, fun t ↦ by
        dsimp [π, Γ, s]; split_ifs <;> constructor <;> norm_num⟩
      have htsum_eq : ∑' t, (1 / 2 : ℝ) ^ t * w (π t, π (t + 1)) =
          Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2 := by
        rw [(hsum_path π).tsum_eq_zero_add]
        have h0 : (1 / 2 : ℝ) ^ 0 * w (π 0, π 1) = Real.sin 1 * |Real.sin x| := by
          simp only [pow_zero, one_mul, π, ↓reduceIte, one_ne_zero, w, s]
          split_ifs with hnn
          · rw [abs_of_nonneg hnn, mul_comm]
          · rw [abs_of_neg (lt_of_not_ge hnn), Real.sin_neg]; ring
        rw [h0, (show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * w (π (n + 1), π (n + 2))) =
          fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * Real.sin 1 ^ 2 from funext fun n ↦ by
            dsimp [π, w, s]; split_ifs <;> simp [Real.sin_neg, sq]), hgeom_val]
      rw [← htsum_eq, ← discountedUtility_coe_eq_tsum (hsum_path π)]
      exact discountedUtility_le_valueFunction hπ_feas
  have hV_real : ∀ x : ℝ, valueFunctionReal Set.univ Γ (1 / 2) wE x =
      Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2 := fun x ↦ by
    rw [valueFunctionReal_def, hV_formula x, EReal.toReal_coe]
  have hG0 : policyCorr Set.univ Γ (1 / 2) wE 0 = {(-1 : ℝ), 1} := by
    ext y
    rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (by simp) (fun _ _ ↦ EReal.coe_ne_top _),
      hV_formula 0, hV_formula y]
    simp only [Real.sin_zero, abs_zero, mul_zero, zero_add, wE, w, zero_mul, EReal.coe_zero,
      ← EReal.coe_mul, EReal.coe_eq_coe_iff, mem_insert_iff, mem_singleton_iff, Γ]
    exact ⟨fun ⟨hy, heq⟩ ↦ (sin_abs_eq_sin_one_iff hy).1 (by nlinarith), fun h ↦ by
      rcases h with rfl | rfl <;>
        [exact ⟨⟨le_rfl, by norm_num⟩, by simp [Real.sin_neg, abs_of_pos hsin1_pos]; ring⟩;
         exact ⟨⟨by norm_num, le_rfl⟩, by simp [abs_of_pos hsin1_pos]; ring⟩]⟩
  have hG_uhc0 : UpperHemicontinuousAt (policyCorr Set.univ Γ (1 / 2) wE) 0 :=
    upperHemicontinuousWithinAt_univ_iff.1 ((policyCorr_closed_and_uhc_of_bounded (Γ := Γ)
      (δ := 1 / 2) (M := 1) (w := w) (fun _ ↦ ⟨0, by norm_num, by norm_num⟩)
      (fun _ ↦ isCompact_Icc) hΓ_uhc hΓ_lhc (by norm_num) (by norm_num) hw_cont hw_bdd).2.2
      0 (mem_univ 0))
  have hG_ne_inter : ∀ x x', (policyCorr Set.univ Γ (1 / 2) wE x).Nonempty ∧
      (policyCorr Set.univ Γ (1 / 2) wE x ∩ Γ x').Nonempty ∧
      policyCorr Set.univ Γ (1 / 2) wE x ⊆ Γ x' := fun x _ ↦ by
    let s : ℝ := if 0 ≤ Real.sin x then 1 else -1
    have hs : s ∈ policyCorr Set.univ Γ (1 / 2) wE x := by
      rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (by simp) (fun _ _ ↦ EReal.coe_ne_top _),
        hV_formula x, hV_formula s]
      dsimp [s]; split_ifs with hnn <;> refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      · simp only [wE, w, abs_of_pos hsin1_pos, abs_of_nonneg hnn, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_eq_coe_iff]; ring
      · simp only [wE, w, Real.sin_neg, abs_neg, abs_of_pos hsin1_pos,
          abs_of_neg (lt_of_not_ge hnn), ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_eq_coe_iff]; ring
    exact ⟨⟨s, hs⟩, ⟨s, hs, policyCorr_subset Set.univ Γ (1 / 2) wE x hs⟩,
      policyCorr_subset Set.univ Γ (1 / 2) wE x⟩
  refine ⟨fun _ ↦ ⟨⟨0, by norm_num, by norm_num⟩, isCompact_Icc⟩, hΓ_uhc, hΓ_lhc, hw_cont, hw_bdd,
    hw_lip_reg, hV_real, hG0, hG_uhc0,
    fun x ↦ hV_formula x ▸ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, hG_ne_inter, subset_univ _,
    ?_⟩
  rintro ⟨yBar, hyBar, hsub⟩
  rw [hG0, (by simp : ({(-1 : ℝ), 1} : Set ℝ).Finite).isClosed.closure_eq] at hyBar
  have hmem_sub : ∀ s : ℝ, s = 1 ∨ s = -1 → (s * Real.sin 1) • ContinuousLinearMap.id ℝ ℝ ∈
      clarkeSubdiff (valueFunctionReal Set.univ Γ (1 / 2) wE) 0 := fun s hs v ↦ by
    rw [show valueFunctionReal Set.univ Γ (1 / 2) wE =
      fun x ↦ Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2 from funext hV_real]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (t * v)) v 0 := by
      simpa [Function.comp_def, Real.cos_zero] using (Real.hasDerivAt_sin (0 * v)).comp (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const v : HasDerivAt (fun t : ℝ ↦ t * v) v 0)
    have hsl : Tendsto (fun t : ℝ ↦ Real.sin (t * v) / t) (𝓝[>] (0 : ℝ)) (𝓝 v) :=
      ((hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left (nhdsWithin_mono (0 : ℝ)
        (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)).congr
        fun t ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    have hquot_lim : Tendsto (fun t : ℝ ↦
        (((Real.sin 1 * |Real.sin (0 + t • v)| + Real.sin 1 ^ 2 -
          (Real.sin 1 * |Real.sin 0| + Real.sin 1 ^ 2)) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sin 1 * |v| : ℝ) : EReal)) := by
      refine (continuous_coe_real_ereal.tendsto _).comp ((tendsto_const_nhds.mul
        (continuous_abs.continuousAt.tendsto.comp hsl)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      simp [smul_eq_mul, abs_div, abs_of_pos ht, mul_div_assoc]
    have hle_clarke : ((Real.sin 1 * |v| : ℝ) : EReal) ≤
        clarkeDirDeriv (fun x ↦ Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2) 0 v := by
      rw [clarkeDirDeriv_def, ← hquot_lim.limsup_eq]
      exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
        (fun q : ℝ × ℝ ↦ (((Real.sin 1 * |Real.sin (q.1 + q.2 • v)| + Real.sin 1 ^ 2 -
          (Real.sin 1 * |Real.sin q.1| + Real.sin 1 ^ 2)) / q.2 : ℝ) : EReal))
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hle_clarke
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rcases hs with rfl | rfl <;>
      [rw [one_mul]; rw [neg_one_mul, neg_mul, ← mul_neg]] <;>
      exact mul_le_mul_of_nonneg_left (by first | exact le_abs_self v | exact neg_le_abs v)
        hsin1_pos.le
  have hpart_sing : ∀ y : ℝ, partialClarkeSubdiffX w 0 y =
      {(Real.sin y) • ContinuousLinearMap.id ℝ ℝ} := fun y ↦ by
    have hder : HasStrictDerivAt (fun x : ℝ ↦ Real.sin x * Real.sin y) (Real.sin y) 0 := by
      simpa [Real.cos_zero] using (Real.hasStrictDerivAt_sin (0 : ℝ)).mul_const (Real.sin y)
    have hstr : HasStrictFDerivAt (fun x : ℝ ↦ w (x, y))
        ((Real.sin y) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      convert hder.hasStrictFDerivAt using 1; ext; simp
    exact partialClarkeSubdiffX_eq_singleton_of_hasStrongDerivAt
      (hasStrongDerivAt_of_hasStrictFDerivAt hstr)
  rw [hpart_sing yBar] at hsub
  rcases hyBar with rfl | rfl <;>
    [exact absurd (DFunLike.congr_fun (mem_singleton_iff.1 (hsub (hmem_sub 1 (.inl rfl)))) 1)
      (by simp [Real.sin_neg]; linarith);
     exact absurd (DFunLike.congr_fun (mem_singleton_iff.1 (hsub (hmem_sub (-1) (.inr rfl)))) 1)
      (by simp; linarith)]

/-- Counterexample demonstrating that omitting `UpperHemicontinuousAt Γ xBar` breaks the
neighborhood policy-inclusion lemma: on `W = (-2, 2)`, `Γ 0 = [-1/2, 1/2]`, `Γ x = [-1, 1]` for
`x ≠ 0`, `δ = 1 / 2`, `w (x, y) = y ^ 2 - |y|`, `V = 0` (which equals `valueFunction W Γ (1/2) w`),
and `H (x, y) = y ^ 2 - 1 / 4`, every other hypothesis holds at `xBar = 0`, yet `G(0) = {0}` and
`G(x) = {-1, 0, 1}` for `x ≠ 0`, so no open neighborhood `W' ⊆ W` of `0` satisfies
`∀ x ∈ W', ∀ x' ∈ W', G(x) ⊆ Γ(x')`. -/
theorem lem1_missing_uhc_counterexample :
    let W : Set ℝ := Ioo (-2) 2
    let Γ : ℝ → Set ℝ := fun x ↦ if x = 0 then Icc (-(1 / 2)) (1 / 2) else Icc (-1) 1
    let w : ℝ × ℝ → EReal := fun p ↦ ((p.2 ^ 2 - |p.2| : ℝ) : EReal)
    let V : ℝ → EReal := fun _ ↦ (0 : EReal)
    let H : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 - 1 / 4
    IsOpen W ∧ (0 : ℝ) ∈ W ∧
      (∀ z ∈ closure W, Γ z ⊆ closure W ∧ (Γ z).Nonempty ∧ IsCompact (Γ z)) ∧
      ContinuousOn w (correspondenceGraph (closure W) Γ) ∧
      ContinuousOn V (closure W) ∧ (∀ x ∈ W, V x ≠ ⊥ ∧ V x ≠ ⊤) ∧
      (∀ x ∈ closure W, V x = valueFunction W Γ (1 / 2) w x) ∧
      SolvesBellmanOn (closure W) Γ (1 / 2) w V ∧
      ContinuousOn H (closure W ×ˢ closure W) ∧
      (∀ x ∈ closure W, ∀ y ∈ closure W, H (x, y) ≤ 0 → y ∈ Γ x) ∧
      (∀ yBar ∈ bellmanArgmax Γ (1 / 2) w V 0, H (0, yBar) < 0) ∧
      ¬ ∃ W' ⊆ W, IsOpen W' ∧ (0 : ℝ) ∈ W' ∧
        ∀ x ∈ W', ∀ x' ∈ W', bellmanArgmax Γ (1 / 2) w V x ⊆ Γ x' := by
  intro W Γ w V H
  have hclW : closure W = Icc (-2 : ℝ) 2 := closure_Ioo (by norm_num)
  have hΓ_sub : ∀ x : ℝ, Γ x ⊆ Icc (-1 : ℝ) 1 := fun x y hy ↦ by
    dsimp [Γ] at hy; split_ifs at hy
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · exact hy
  have h0_mem : ∀ x : ℝ, (0 : ℝ) ∈ Γ x := fun x ↦ by
    dsimp [Γ]; split_ifs <;> constructor <;> norm_num
  have hw_nonpos : ∀ y ∈ Icc (-1 : ℝ) 1, y ^ 2 - |y| ≤ 0 := fun y hy ↦ by
    have habs : |y| ≤ 1 := abs_le.2 hy
    have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    nlinarith [abs_nonneg y]
  have hV_eq : ∀ x ∈ closure W, V x = valueFunction W Γ (1 / 2) w x := fun x hx ↦
    le_antisymm (by
      let π : ℕ → ℝ := fun t ↦ if t = 0 then x else 0
      have hπ_feas : π ∈ feasiblePaths W Γ x :=
        ⟨rfl, fun t ↦ if h0 : t = 0 then by simpa [π, h0] using hx
          else by rw [show π t = 0 by simp [π, h0], hclW]; constructor <;> norm_num,
          fun t ↦ by dsimp [π]; simpa using h0_mem (if t = 0 then x else 0)⟩
      have hut : discountedUtility (1 / 2) w π = 0 := by
        have hpart : discountedPartialSum (1 / 2) w π = fun _ ↦ (0 : EReal) := by
          ext N; rw [discountedPartialSum_def]
          exact Finset.sum_eq_zero fun t _ ↦ by
            rw [stepReward_def, show w (π t, π (t + 1)) = 0 by simp [π, w], mul_zero]
        rw [discountedUtility_def, hpart, Filter.limsup_const]
      exact (hut ▸ discountedUtility_le_valueFunction hπ_feas : (0 : EReal) ≤ _)) (by
      rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
      simpa [V] using discountedUtility_le_of_le_const (δ := 1 / 2) (M := 0) (w := w) (π := π)
        (by norm_num) (by norm_num)
        (fun t ↦ EReal.coe_le_coe_iff.2 (hw_nonpos _ (hΓ_sub _ (hπ.2.2 t)))))
  have hG0 : bellmanArgmax Γ (1 / 2) w V 0 = {0} := by
    ext y; rw [mem_bellmanArgmax_iff, mem_singleton_iff]
    refine ⟨fun ⟨hy, hmax⟩ ↦ ?_, ?_⟩
    · have hle := hmax 0 (h0_mem 0)
      simp only [bellmanObj_apply, w, V, sq, mul_zero, abs_zero, sub_self, add_zero,
        EReal.coe_zero] at hle
      have hleR : 0 ≤ y * y - |y| := EReal.coe_le_coe_iff.1 (by simpa using hle)
      have habs : |y| ≤ 1 / 2 := abs_le.2 (by simpa [Γ] using hy)
      exact abs_eq_zero.1 (by rw [← sq, ← sq_abs] at hleR; nlinarith [abs_nonneg y])
    · rintro rfl; refine ⟨h0_mem 0, fun z hz ↦ ?_⟩
      simp only [bellmanObj_apply, w, V, mul_zero, add_zero, EReal.coe_le_coe_iff]
      simpa using hw_nonpos z (hΓ_sub 0 hz)
  refine ⟨isOpen_Ioo, ⟨by norm_num, by norm_num⟩, fun z _ ↦ ⟨(hΓ_sub z).trans
      (by rw [hclW]; exact Icc_subset_Icc (by norm_num) (by norm_num)), ⟨0, h0_mem z⟩,
      by dsimp [Γ]; split_ifs <;> exact isCompact_Icc⟩,
    (continuous_coe_real_ereal.comp ((continuous_snd.pow 2).sub continuous_snd.abs)).continuousOn,
    continuousOn_const, fun _ _ ↦ ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩, hV_eq,
    fun x _ ↦ ⟨0, h0_mem x, by simp [V, w], fun z hz ↦ by
      simp only [bellmanObj_apply, w, V, mul_zero, add_zero]
      exact EReal.coe_le_coe_iff.2 (hw_nonpos z (hΓ_sub x hz))⟩,
    ((continuous_snd.pow 2).sub continuous_const).continuousOn, fun x _ y _ hH ↦ ?_,
    fun y hy ↦ by rw [hG0, mem_singleton_iff] at hy; subst hy; dsimp [H]; norm_num, ?_⟩
  · have hmem : y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := abs_le.1 (by
      have hsq : |y| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; dsimp [H] at hH; linarith
      nlinarith [abs_nonneg y])
    by_cases hx0 : x = 0
    · simpa [Γ, hx0] using hmem
    · simpa [Γ, hx0] using (⟨by linarith [hmem.1], by linarith [hmem.2]⟩ : y ∈ Icc (-1 : ℝ) 1)
  · rintro ⟨W', _, hW'_open, h0W', hsub⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW'_open 0 h0W'
    have hx_mem : r / 2 ∈ W' := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
    have h1_arg : (1 : ℝ) ∈ bellmanArgmax Γ (1 / 2) w V (r / 2) :=
      mem_bellmanArgmax_iff.2 ⟨by have hne : r / 2 ≠ 0 := (half_pos hr).ne'; simp [Γ, hne],
        fun z hz ↦ by
          simp only [bellmanObj_apply, w, V, mul_zero, add_zero, EReal.coe_le_coe_iff]
          linarith [hw_nonpos z (hΓ_sub (r / 2) hz), show (1 : ℝ) ^ 2 - |(1 : ℝ)| = 0 by norm_num]⟩
    have h1_in : (1 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      simpa [Γ] using hsub (r / 2) hx_mem 0 h0W' h1_arg
    norm_num at h1_in

end Counterexamples

end DynamicProgramming

end

end Papers.arxiv_2509_17103
