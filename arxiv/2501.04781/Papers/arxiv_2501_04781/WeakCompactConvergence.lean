/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Papers.arxiv_2501_04781.ApproxProjStability
import Papers.arxiv_2501_04781.WeakDerivCompact
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Mazur Convex-Hull Separation and Weak Normal-Cone Closure

Mazur convex-hull separation and weak cluster-point closure tools (`[Lemmas 2–3]{MR4822735}`)
used across Sections 4, 5, and 6 of Garrido–Lioi–Vilches (`arXiv:2501.04781`).

## Main declarations

- `Papers.arxiv_2501_04781.mem_target_add_F_of_mazur`
- `Papers.arxiv_2501_04781.clusterPt_mem_clarkeNormalCone_of_isUniformlyProxRegular`
- `Papers.arxiv_2501_04781.clusterPt_mem_clarkeNormalCone_of_isEquiUniformlySubsmooth`
- `Papers.arxiv_2501_04781.clusterPt_mem_clarkeGradSubdiff_infDist_of_fixed`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Sections 4, 5, and 6: Mazur convex-hull limit and normal-cone / Clarke-subdifferential
    closure (`[Lemmas 2–3]{MR4822735}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Mazur Convex-Hull Separation and Weak Normal-Cone Closure (`[Lemmas 2–3]{MR4822735}`) -/

section MazurNormalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuous_weakSpace_inner_left (z : H) :
    Continuous (fun q : WeakSpace ℝ H ↦ ⟪z, (toWeakSpace ℝ H).symm q⟫) :=
  WeakBilin.eval_continuous (topDualPairing ℝ H).flip (InnerProductSpace.toDual ℝ H z)

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let Φ' : StrongDual ℝ H :=
    { toLinearMap := Φ.toLinearMap.comp (InnerProductSpace.toDual ℝ H).toLinearMap
      cont := Φ.continuous.comp (InnerProductSpace.toDual ℝ H).continuous }
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Φ', ?_⟩
  ext ψ
  let y : H := (InnerProductSpace.toDual ℝ H).symm ψ
  have hy : InnerProductSpace.toDual ℝ H y = ψ := (InnerProductSpace.toDual ℝ H).apply_symm_apply ψ
  change ψ ((InnerProductSpace.toDual ℝ H).symm Φ') = Φ ψ
  rw [← hy, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    ← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  rfl

private lemma le_of_clusterPt_of_forall_gt {x : ℝ} {u : ℕ → ℝ}
    (hclust : ClusterPt x (Filter.map u atTop)) {c : ℝ} (hgt : ∀ m, c < u m) :
    c ≤ x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (Filter.frequently_map.mp (hclust.frequently
    (Filter.eventually_mem_set.mpr (Metric.ball_mem_nhds x hε)))).exists
  rw [Metric.mem_ball, Real.dist_eq] at hm
  linarith [hgt m, (abs_lt.mp hm).2]

private lemma clusterPt_mem_closedBall_of_norm_le
    {u : ℕ → H} {c : ℕ → ℝ} {c₀ : ℝ}
    (hu_le : ∀ k, ‖u k‖ ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {a₀ : H}
    (hclust : ClusterPt (toWeakSpace ℝ H a₀)
      (Filter.map (fun k ↦ toWeakSpace ℝ H (u k)) atTop)) :
    a₀ ∈ Metric.closedBall (0 : H) c₀ := by
  have hc₀_nn : 0 ≤ c₀ := ge_of_tendsto' hc_lim fun k ↦ (norm_nonneg (u k)).trans (hu_le k)
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases ha₀0 : a₀ = 0
  · subst ha₀0; simpa using hc₀_nn
  · have hpos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀0
    have hcl_in : ClusterPt ⟪a₀, a₀⟫
        (Filter.map (fun k ↦ ⟪a₀, u k⟫) atTop) := by
      have h1 := hclust.map (continuous_weakSpace_inner_left a₀).continuousAt tendsto_map
      rw [Filter.map_map] at h1
      simpa [Function.comp_def] using h1
    have hle_prod : ⟪a₀, a₀⟫ ≤ ‖a₀‖ * c₀ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε' : 0 < (ε / 2) / ‖a₀‖ := div_pos (half_pos hε) hpos
      have hev_c : ∀ᶠ k in atTop, c k ≤ c₀ + (ε / 2) / ‖a₀‖ := by
        have hc := hc_lim.eventually (Metric.ball_mem_nhds c₀ hε')
        filter_upwards [hc] with k hk
        rw [Real.dist_eq] at hk
        linarith [(abs_lt.mp hk).2]
      obtain ⟨k, hk_in, hk_c⟩ :=
        ((Filter.frequently_map.mp (hcl_in.frequently
          (Filter.eventually_mem_set.mpr
            (Metric.ball_mem_nhds ⟪a₀, a₀⟫ (half_pos hε))))).and_eventually
          hev_c).exists
      rw [Metric.mem_ball, Real.dist_eq] at hk_in
      have hcs : ⟪a₀, u k⟫ ≤ ‖a₀‖ * c k :=
        (real_inner_le_norm a₀ (u k)).trans (mul_le_mul_of_nonneg_left (hu_le k) hpos.le)
      have hmul : ‖a₀‖ * (c₀ + (ε / 2) / ‖a₀‖) = ‖a₀‖ * c₀ + ε / 2 := by field_simp [hpos.ne']
      have hmul_le : ‖a₀‖ * c k ≤ ‖a₀‖ * (c₀ + (ε / 2) / ‖a₀‖) :=
        mul_le_mul_of_nonneg_left hk_c hpos.le
      linarith [(abs_lt.mp hk_in).1]
    rw [real_inner_self_eq_norm_sq, sq] at hle_prod
    exact le_of_mul_le_mul_left hle_prod hpos

/-- **Mazur convex-hull limit lemma (`[Lemma 3]{MR4822735}`)**: if `dx k = a k + b k + e k`
with `a k ∈ closedBall 0 M_a` having all weak cluster points in a nonempty closed bounded convex
set `G_t`, `b k ∈ closedBall 0 (R k) ∩ F_t (w k)` (`R k → R₀`, `w k → x`, `F_t` weak-usc), and
`e k ∈ closedBall 0 (r k)` (`r k → 0`), then every point in
`⋂ m, closure (convexHull ℝ {dx k | k ≥ m})`
belongs to `G_t + (Metric.closedBall 0 R₀ ∩ F_t x)`. -/
theorem mem_target_add_F_of_mazur {G_t : Set H}
    (hG_ne : G_t.Nonempty) (hG_cl : IsClosed G_t) (hG_conv : Convex ℝ G_t)
    (hG_bdd : Bornology.IsBounded G_t)
    {F_t : H → Set H}
    (hF_cl : ∀ y : H, IsClosed (F_t y))
    (hF_conv : ∀ y : H, Convex ℝ (F_t y))
    (hF_usc : ∀ K : Set (WeakSpace ℝ H), IsClosed K →
      IsClosed {y : H | (F_t y ∩ (toWeakSpace ℝ H ⁻¹' K)).Nonempty})
    {x : H} {R₀ M_a : ℝ} (_hM_a : 0 ≤ M_a)
    (hR₀_ne : (Metric.closedBall (0 : H) R₀ ∩ F_t x).Nonempty)
    {a b e w : ℕ → H} {R r : ℕ → ℝ}
    (ha_bdd : ∀ k : ℕ, a k ∈ Metric.closedBall (0 : H) M_a)
    (hb_mem : ∀ k : ℕ, b k ∈ Metric.closedBall (0 : H) (R k) ∩ F_t (w k))
    (he_mem : ∀ k : ℕ, e k ∈ Metric.closedBall (0 : H) (r k))
    (hw_lim : Tendsto w atTop (𝓝 x))
    (hR_lim : Tendsto R atTop (𝓝 R₀))
    (hr_lim : Tendsto r atTop (𝓝 0))
    (ha_cluster : ∀ g₀ : H,
      ClusterPt (toWeakSpace ℝ H g₀) (Filter.map (fun k ↦ toWeakSpace ℝ H (a k)) atTop) →
        g₀ ∈ G_t)
    {v : H} (hv : ∀ m : ℕ, v ∈ closure (convexHull ℝ {y : H | ∃ k ≥ m, a k + b k + e k = y})) :
    v ∈ G_t + (Metric.closedBall (0 : H) R₀ ∩ F_t x) := by
  have _ := ‹CompleteSpace H›
  let B_t : Set H := Metric.closedBall (0 : H) R₀ ∩ F_t x
  have hB_cl : IsClosed B_t := isClosed_closedBall.inter (hF_cl x)
  have hB_conv : Convex ℝ B_t := (convex_closedBall (0 : H) R₀).inter (hF_conv x)
  have hB_bdd : Bornology.IsBounded B_t := isBounded_closedBall.subset Set.inter_subset_left
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    surjective_inclusionInDoubleDual_hilbert
  have hwG : IsCompact (toWeakSpace ℝ H '' G_t) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl hG_cl hG_conv hG_bdd
  have hwB : IsCompact (toWeakSpace ℝ H '' B_t) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl hB_cl hB_conv hB_bdd
  have hwsum_eq : toWeakSpace ℝ H '' (G_t + B_t) =
      (toWeakSpace ℝ H '' G_t) + (toWeakSpace ℝ H '' B_t) :=
    Set.image_add (toWeakSpace ℝ H).toAddMonoidHom
  have hwsum_comp : IsCompact (toWeakSpace ℝ H '' (G_t + B_t)) := by
    rw [hwsum_eq]
    exact hwG.add hwB
  have hsum_cl : IsClosed (G_t + B_t) := by
    have hpre : G_t + B_t = (toWeakSpace ℝ H) ⁻¹' (toWeakSpace ℝ H '' (G_t + B_t)) :=
      ((toWeakSpace ℝ H).injective.preimage_image (G_t + B_t)).symm
    rw [hpre]
    exact hwsum_comp.isClosed.preimage (map_continuous (toWeakSpaceCLM ℝ H))
  have hsum_conv : Convex ℝ (G_t + B_t) := hG_conv.add hB_conv
  by_contra hv_not
  obtain ⟨φ, α, hφ_lt, hα_lt⟩ := geometric_hahn_banach_closed_point hsum_conv hsum_cl hv_not
  let φW : WeakSpace ℝ H →L[ℝ] ℝ :=
    { toLinearMap := φ.toLinearMap.comp (toWeakSpace ℝ H).symm.toLinearMap
      cont := WeakBilin.eval_continuous (topDualPairing ℝ H).flip φ }
  have hsum_ne : (G_t + B_t).Nonempty := hG_ne.add hR₀_ne
  have hsum_img_comp : IsCompact (φ '' (G_t + B_t)) := by
    have heq : φ '' (G_t + B_t) = φW '' (toWeakSpace ℝ H '' (G_t + B_t)) := by
      ext r
      refine ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨toWeakSpace ℝ H x, ⟨x, hx, rfl⟩, hxr⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hxr⟩ ↦ ⟨x, hx, hxr⟩⟩
    rw [heq]
    exact hwsum_comp.image φW.continuous
  obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
    hsum_img_comp.exists_isMaxOn (hsum_ne.image φ) continuousOn_id
  obtain ⟨p_max, hp_max_mem, rfl⟩ := hz_max_mem
  have hsup_lt : φ p_max < φ v := (hφ_lt p_max hp_max_mem).trans hα_lt
  set δ : ℝ := (φ v - φ p_max) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨g_max, hg_max, b_max, hb_max, hp_eq⟩ := hp_max_mem
  change g_max + b_max = p_max at hp_eq
  have h_a_ev : ∀ᶠ k in atTop, φ (a k) ≤ φ g_max + δ / 3 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop
      (hnot.mono fun k hk ↦ not_le.mp hk)
    have ha_comp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) M_a) :=
      TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 M_a
    have hle_p : Filter.map (fun m ↦ toWeakSpace ℝ H (a (ψ m))) atTop ≤
        Filter.principal (toWeakSpace ℝ H '' Metric.closedBall (0 : H) M_a) :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun m ↦
        ⟨a (ψ m), ha_bdd (ψ m), rfl⟩))
    obtain ⟨wg₀, _, hclust_sub⟩ := ha_comp.exists_clusterPt hle_p
    let g₀ : H := (toWeakSpace ℝ H).symm wg₀
    have hwg₀ : toWeakSpace ℝ H g₀ = wg₀ := (toWeakSpace ℝ H).apply_symm_apply wg₀
    rw [← hwg₀] at hclust_sub
    have hclust_main : ClusterPt (toWeakSpace ℝ H g₀)
        (Filter.map (fun k ↦ toWeakSpace ℝ H (a k)) atTop) :=
      hclust_sub.mono (Filter.map_mono hψ_mono.tendsto_atTop)
    have hg₀_mem : g₀ ∈ G_t := ha_cluster g₀ hclust_main
    have hφg₀_le : φ g₀ ≤ φ g_max := by
      have hmem_sum : g₀ + b_max ∈ G_t + B_t := Set.add_mem_add hg₀_mem hb_max
      have hmax : φ (g₀ + b_max) ≤ φ p_max := hz_max (Set.mem_image_of_mem φ hmem_sum)
      rw [← hp_eq, map_add, map_add] at hmax
      linarith
    have hge : φ g_max + δ / 3 ≤ φ g₀ := by
      have hcont_at : ContinuousAt φW (toWeakSpace ℝ H g₀) := φW.continuous.continuousAt
      have hφ_clust : ClusterPt (φ g₀) (Filter.map (fun m ↦ φ (a (ψ m))) atTop) := by
        have h1 := hclust_sub.map hcont_at tendsto_map
        rw [Filter.map_map] at h1
        exact h1
      exact le_of_clusterPt_of_forall_gt hφ_clust hψ_gt
    linarith
  have h_b_ev : ∀ᶠ k in atTop, φ (b k) ≤ φ b_max + δ / 3 := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop
      (hnot.mono fun k hk ↦ not_le.mp hk)
    obtain ⟨N_R, hN_R⟩ := Metric.tendsto_atTop.mp (hR_lim.comp hψ_mono.tendsto_atTop) 1 zero_lt_one
    let R_up : ℝ := max 0 (R₀ + 1)
    have hb_bdd_sub : ∀ m ≥ N_R, b (ψ m) ∈ Metric.closedBall (0 : H) R_up := fun m hm ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 := (Metric.mem_closedBall.mp (hb_mem (ψ m)).1)
      rw [dist_zero_right] at h1
      have h2 := hN_R m hm
      dsimp only [Function.comp_apply] at h2
      rw [Real.dist_eq] at h2
      have h3 := (abs_lt.mp h2).2
      exact h1.trans (by dsimp [R_up]; linarith [le_max_right (0 : ℝ) (R₀ + 1)])
    have hb_comp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R_up) :=
      TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R_up
    have hle_p : Filter.map (fun m ↦ toWeakSpace ℝ H (b (ψ m))) atTop ≤
        Filter.principal (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R_up) :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
        (Filter.Eventually.mono (Filter.eventually_ge_atTop N_R)
          fun m hm ↦ ⟨b (ψ m), hb_bdd_sub m hm, rfl⟩))
    obtain ⟨wb₀, _, hclust_b⟩ := hb_comp.exists_clusterPt hle_p
    let b₀ : H := (toWeakSpace ℝ H).symm wb₀
    have hwb₀ : toWeakSpace ℝ H b₀ = wb₀ := (toWeakSpace ℝ H).apply_symm_apply wb₀
    rw [← hwb₀] at hclust_b
    have hb₀_ball : b₀ ∈ Metric.closedBall (0 : H) R₀ :=
      clusterPt_mem_closedBall_of_norm_le
        (fun m ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using (hb_mem (ψ m)).1)
        (hR_lim.comp hψ_mono.tendsto_atTop) hclust_b
    have hb₀_F : b₀ ∈ F_t x := by
      have hweak_clos : toWeakSpace ℝ H b₀ ∈ closure (toWeakSpace ℝ H '' F_t x) := by
        rw [mem_closure_iff_nhds]
        intro U hU
        obtain ⟨W, hW_mem, hW_cl, hWU⟩ := exists_mem_nhds_isClosed_subset hU
        have hfreq := Filter.frequently_map.mp
          (hclust_b.frequently (Filter.eventually_mem_set.mpr hW_mem))
        have hclosed_pre : IsClosed {y : H | (F_t y ∩ (toWeakSpace ℝ H ⁻¹' W)).Nonempty} :=
          hF_usc W hW_cl
        have hx_pre : x ∈ {y : H | (F_t y ∩ (toWeakSpace ℝ H ⁻¹' W)).Nonempty} := by
          by_contra hx_not
          have hev_compl : ∀ᶠ m in atTop,
              w (ψ m) ∈ {y : H | (F_t y ∩ (toWeakSpace ℝ H ⁻¹' W)).Nonempty}ᶜ :=
            (hw_lim.comp hψ_mono.tendsto_atTop).eventually
              (hclosed_pre.isOpen_compl.mem_nhds hx_not)
          obtain ⟨m, hmW, hm_not⟩ := (hfreq.and_eventually hev_compl).exists
          exact hm_not ⟨b (ψ m), (hb_mem (ψ m)).2, hmW⟩
        obtain ⟨z, hzF, hzW⟩ := hx_pre
        exact ⟨toWeakSpace ℝ H z, hWU hzW, ⟨z, hzF, rfl⟩⟩
      rw [← (hF_conv x).toWeakSpace_closure ℝ, (hF_cl x).closure_eq] at hweak_clos
      obtain ⟨z, hzF, hz_eq⟩ := hweak_clos
      rwa [(toWeakSpace ℝ H).injective hz_eq] at hzF
    have hφb₀_le : φ b₀ ≤ φ b_max := by
      have hmem_sum : g_max + b₀ ∈ G_t + B_t := Set.add_mem_add hg_max ⟨hb₀_ball, hb₀_F⟩
      have hmax : φ (g_max + b₀) ≤ φ p_max := hz_max (Set.mem_image_of_mem φ hmem_sum)
      rw [← hp_eq, map_add, map_add] at hmax
      linarith
    have hge : φ b_max + δ / 3 ≤ φ b₀ := by
      have hcont_at : ContinuousAt φW (toWeakSpace ℝ H b₀) := φW.continuous.continuousAt
      have hφ_clust : ClusterPt (φ b₀) (Filter.map (fun m ↦ φ (b (ψ m))) atTop) := by
        have h1 := hclust_b.map hcont_at tendsto_map
        rw [Filter.map_map] at h1
        exact h1
      exact le_of_clusterPt_of_forall_gt hφ_clust hψ_gt
    linarith
  have h_e_ev : ∀ᶠ k in atTop, φ (e k) ≤ δ / 3 := by
    have hlim_e : Tendsto (fun k ↦ φ (e k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k ↦ ‖φ‖ * r k) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · rw [Real.norm_eq_abs]
        have h1 : |φ (e k)| ≤ ‖φ‖ * ‖e k‖ := φ.le_opNorm (e k)
        have h2 : ‖e k‖ ≤ r k := by simpa [Metric.mem_closedBall, dist_zero_right] using he_mem k
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg φ))
      · simpa using tendsto_const_nhds.mul hr_lim
    have hev := hlim_e.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ / 3))
    filter_upwards [hev] with k hk
    rw [Real.dist_eq, sub_zero] at hk
    linarith [(abs_lt.mp hk).2]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_a_ev.and (h_b_ev.and h_e_ev))
  have hv_le : φ v ≤ φ p_max + δ := by
    have hv_N := hv N
    let H_N : Set H := {y : H | φ y ≤ φ p_max + δ}
    have hH_cl : IsClosed H_N := isClosed_le φ.continuous continuous_const
    have hH_conv : Convex ℝ H_N := by
      intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hsum
      dsimp [H_N, Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc c₁ * φ y₁ + c₂ * φ y₂
          ≤ c₁ * (φ p_max + δ) + c₂ * (φ p_max + δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hy₁ hc₁) (mul_le_mul_of_nonneg_left hy₂ hc₂)
        _ = (c₁ + c₂) * (φ p_max + δ) := by ring
        _ = φ p_max + δ := by rw [hsum, one_mul]
    have hsub : closure (convexHull ℝ {y : H | ∃ k ≥ N, a k + b k + e k = y}) ⊆ H_N := by
      refine hH_cl.closure_subset_iff.mpr (convexHull_min ?_ hH_conv)
      rintro _ ⟨k, hkN, rfl⟩
      obtain ⟨ha_k, hb_k, he_k⟩ := hN k hkN
      change φ (a k + b k + e k) ≤ φ p_max + δ
      rw [map_add, map_add, ← hp_eq, map_add]
      linarith
    exact hsub hv_N
  dsimp [δ] at hv_le
  linarith

section CompleteHilbert

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma mem_of_tendsto_hausdorffDist_of_mem
    {S : Set H} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    {S_seq : ℕ → Set H} (hS_fin : ∀ k, Metric.hausdorffEDist (S_seq k) S ≠ ⊤)
    (hS_lim : Tendsto (fun k ↦ Metric.hausdorffDist (S_seq k) S) atTop (𝓝 0))
    {u : ℕ → H} {x : H} (hu_mem : ∀ k, u k ∈ S_seq k) (hu_lim : Tendsto u atTop (𝓝 x)) :
    x ∈ S := by
  rw [← hS_cl.closure_eq, Metric.mem_closure_iff_infDist_zero hS_ne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  have h1 : ∀ k, Metric.infDist x S ≤
      ‖x - u k‖ + Metric.infDist (u k) (S_seq k) + Metric.hausdorffDist (S_seq k) S := by
    intro k
    have hlip : |Metric.infDist x S - Metric.infDist (u k) S| ≤ ‖x - u k‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using (Metric.lipschitz_infDist_pt S).dist_le_mul x (u k)
    have hhaus :=
      Metric.infDist_le_infDist_add_hausdorffDist (s := S_seq k) (t := S) (x := u k) (hS_fin k)
    linarith [(abs_le.mp hlip).2]
  have hlim_rhs : Tendsto (fun k ↦ ‖x - u k‖ + Metric.hausdorffDist (S_seq k) S) atTop (𝓝 0) := by
    have hux : Tendsto (fun k ↦ ‖x - u k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x ▸ tendsto_const_nhds.sub hu_lim)
    simpa using hux.add hS_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_rhs ε hε
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hN0
  have hd_uk : Metric.infDist (u N) (S_seq N) = 0 := Metric.infDist_zero_of_mem (hu_mem N)
  linarith [h1 N, (abs_lt.mp hN0).2]

private lemma clusterPt_mem_closedBall_of_unit_ball
    {g : ℕ → H} (hg_ball : ∀ k, g k ∈ Metric.closedBall (0 : H) 1)
    {c : ℕ → ℝ} {c₀ : ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {a₀ : H}
    (hclust : ClusterPt (toWeakSpace ℝ H a₀)
      (Filter.map (fun k ↦ toWeakSpace ℝ H ((-c k) • g k)) atTop)) :
    a₀ ∈ Metric.closedBall (0 : H) c₀ := by
  refine clusterPt_mem_closedBall_of_norm_le (fun k ↦ ?_) hc_lim hclust
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (hc_nn k)]
  have hgk_n : ‖g k‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball k
  nlinarith [hc_nn k]

private lemma eq_zero_of_clusterPt_of_unit_ball {g : ℕ → H}
    (hg_ball : ∀ k, g k ∈ Metric.closedBall (0 : H) 1)
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 0))
    {a₀ : H}
    (hclust : ClusterPt (toWeakSpace ℝ H a₀)
      (Filter.map (fun k ↦ toWeakSpace ℝ H ((-c k) • g k)) atTop)) :
    a₀ = 0 := by
  have ha₀_ball := clusterPt_mem_closedBall_of_unit_ball hg_ball hc_nn hc_lim hclust
  rw [Metric.mem_closedBall, dist_zero_right, norm_le_zero_iff] at ha₀_ball
  exact ha₀_ball

/-- Weak cluster-point closure for scaled proximal subgradients of `d_{S_k}` when `S_k` is
`ρ`-uniformly prox-regular (`0 < ρ`), `Haus(S_k, S) → 0`, and `u_k ∈ S_k` converges to `x`. -/
theorem clusterPt_mem_clarkeNormalCone_of_isUniformlyProxRegular {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Set H} (hS_ne : S.Nonempty) (hS_cl : IsClosed S)
    {S_seq : ℕ → Set H} (hS_seq_ne : ∀ k, (S_seq k).Nonempty)
    (hS_seq_upr : ∀ k, IsUniformlyProxRegular ρ (S_seq k))
    (hS_fin : ∀ k, Metric.hausdorffEDist (S_seq k) S ≠ ⊤)
    (hS_lim : Tendsto (fun k ↦ Metric.hausdorffDist (S_seq k) S) atTop (𝓝 0))
    {u g : ℕ → H} {x : H}
    (hu_mem : ∀ k, u k ∈ S_seq k)
    (hu_lim : Tendsto u atTop (𝓝 x))
    (hg_mem : ∀ k, g k ∈ proximalSubdiff (fun z ↦ Metric.infDist z (S_seq k)) (u k))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {a₀ : H}
    (hclust : ClusterPt (toWeakSpace ℝ H a₀)
      (Filter.map (fun k ↦ toWeakSpace ℝ H ((-c k) • g k)) atTop)) :
    a₀ ∈ (-c₀) • (VariationalAnalysis.clarkeNormalCone S x ∩ Metric.closedBall (0 : H) 1) := by
  have hxS : x ∈ S := mem_of_tendsto_hausdorffDist_of_mem hS_ne hS_cl hS_fin hS_lim hu_mem hu_lim
  have hc₀_nn : 0 ≤ c₀ := ge_of_tendsto' hc_lim hc_nn
  have hg_ball : ∀ k, g k ∈ Metric.closedBall (0 : H) 1 := fun k ↦ by
    have h := hg_mem k
    rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist (hu_mem k)] at h
    exact h.2
  rcases eq_or_lt_of_le hc₀_nn with rfl | hc₀_pos
  · have ha₀0 : a₀ = 0 := eq_zero_of_clusterPt_of_unit_ball hg_ball hc_nn hc_lim hclust
    subst ha₀0
    refine ⟨0, ⟨proximalNormalCone_subset_clarkeNormalCone S x
      (zero_mem_proximalNormalCone_iff.mpr hxS),
      Metric.mem_closedBall.mpr (by simp)⟩, by simp⟩
  · let g₀ : H := (-c₀)⁻¹ • a₀
    have hg₀_ball : g₀ ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_neg, abs_of_pos hc₀_pos, inv_mul_le_iff₀ hc₀_pos, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using
        clusterPt_mem_closedBall_of_unit_ball hg_ball hc_nn hc_lim hclust
    have ha₀_eq : (-c₀) • g₀ = a₀ := by
      dsimp [g₀]
      rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hc₀_pos.ne'), one_smul]
    have hg₀_prox : g₀ ∈ proximalNormalCone S x := by
      have hquad_x' : ∀ x' ∈ S, ⟪g₀, x' - x⟫ ≤ (1 / (2 * ρ.toReal)) * ‖x' - x‖ ^ 2 := by
        intro x' hx'
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let B_x' : ℝ := ‖x' - x‖ + 1
        have hB_x'_pos : 0 < B_x' := by dsimp [B_x']; positivity
        obtain ⟨r, hr_pos, hr_le, δ₁, hδ₁_pos, hδ₁_le⟩ :
            ∃ (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal r ≤ ρ) (δ₁ : ℝ) (_ : 0 < δ₁),
              (1 / (2 * r)) * (‖x' - x‖ + δ₁) ^ 2 + δ₁ ≤
                (1 / (2 * ρ.toReal)) * ‖x' - x‖ ^ 2 + ε / 3 := by
          rcases eq_top_or_lt_top ρ with rfl | hρ_top
          · let r : ℝ := max 1 ((3 * B_x' ^ 2) / ε)
            have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
            let δ₁ : ℝ := min 1 (ε / 6)
            have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
            refine ⟨r, hr_pos, le_top, δ₁, hδ₁_pos, ?_⟩
            simp only [ENNReal.toReal_top, mul_zero, div_zero, zero_mul, zero_add]
            have h1 : ‖x' - x‖ + δ₁ ≤ B_x' := by
              have : δ₁ ≤ 1 := min_le_left _ _
              dsimp [B_x']; linarith
            have h2 : (‖x' - x‖ + δ₁) ^ 2 ≤ B_x' ^ 2 :=
              (sq_le_sq₀ (by positivity) hB_x'_pos.le).mpr h1
            have h3 : (1 / (2 * r)) * B_x' ^ 2 ≤ ε / 6 := by
              have hr_ge : (3 * B_x' ^ 2) / ε ≤ r := le_max_right _ _
              rw [div_le_iff₀ hε] at hr_ge
              rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
              nlinarith
            have h4 : (1 / (2 * r)) * (‖x' - x‖ + δ₁) ^ 2 ≤ (1 / (2 * r)) * B_x' ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            have h5 : δ₁ ≤ ε / 6 := min_le_right _ _
            linarith
          · let r : ℝ := ρ.toReal
            have hr_pos : 0 < r := ENNReal.toReal_pos hρ.ne' hρ_top.ne
            let δ₁ : ℝ := min 1 (ε / (3 * (1 + (1 / (2 * r)) * (2 * B_x'))))
            have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
            refine ⟨r, hr_pos, (ENNReal.ofReal_toReal hρ_top.ne).le, δ₁, hδ₁_pos, ?_⟩
            have hδ₁_le1 : δ₁ ≤ 1 := min_le_left _ _
            have hδ₁_le2 : δ₁ ≤ ε / (3 * (1 + (1 / (2 * r)) * (2 * B_x'))) := min_le_right _ _
            have hsq_le : (‖x' - x‖ + δ₁) ^ 2 ≤ ‖x' - x‖ ^ 2 + 2 * B_x' * δ₁ := by
              have hsq1 : δ₁ ^ 2 ≤ 1 * δ₁ := by nlinarith
              have hexp : (‖x' - x‖ + δ₁) ^ 2 = ‖x' - x‖ ^ 2 + 2 * ‖x' - x‖ * δ₁ + δ₁ ^ 2 := by
                ring
              dsimp [B_x']
              nlinarith [norm_nonneg (x' - x)]
            have hmul_le : (1 / (2 * r)) * (‖x' - x‖ + δ₁) ^ 2 ≤
                (1 / (2 * r)) * (‖x' - x‖ ^ 2 + 2 * B_x' * δ₁) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
            have hrem : (1 + (1 / (2 * r)) * (2 * B_x')) * δ₁ ≤ ε / 3 := by
              rw [le_div_iff₀ (by positivity)] at hδ₁_le2
              linarith
            have h_eq_r : (1 / (2 * r)) * ‖x' - x‖ ^ 2 = (1 / (2 * ρ.toReal)) * ‖x' - x‖ ^ 2 := rfl
            nlinarith
        have hev_S : ∀ᶠ k in atTop, Metric.hausdorffDist (S_seq k) S < δ₁ / 4 := by
          have h1 := hS_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ₁ / 4))
          filter_upwards [h1] with k hk
          rw [Real.dist_eq, sub_zero] at hk
          exact (abs_lt.mp hk).2
        let A_x' : ℝ := (1 / (2 * ρ.toReal)) * ‖x' - x‖ ^ 2 + ε / 3
        have hA_x'_pos : 0 < A_x' := by dsimp [A_x']; positivity
        have hev_c : ∀ᶠ k in atTop, 0 < c k ∧ c k ≤ c₀ * (1 + ε / (3 * A_x')) := by
          have hc1 := hc_lim.eventually (Ioi_mem_nhds hc₀_pos)
          have hlt_up : c₀ < c₀ * (1 + ε / (3 * A_x')) := by
            nlinarith [div_pos hε (by positivity : 0 < 3 * A_x')]
          have hc2 := hc_lim.eventually (Iio_mem_nhds hlt_up)
          filter_upwards [hc1, hc2] with k h1 h2
          exact ⟨h1, h2.le⟩
        have hev_u : ∀ᶠ k in atTop, ‖u k - x‖ < δ₁ / 4 := by
          have hu_n : Tendsto (fun k ↦ ‖u k - x‖) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x ▸ hu_lim.sub tendsto_const_nhds)
          have h1 := hu_n.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ₁ / 4))
          filter_upwards [h1] with k hk
          rw [Real.dist_eq, sub_zero] at hk
          exact (abs_lt.mp hk).2
        have hev_cu : ∀ᶠ k in atTop, c k * ‖u k - x‖ < c₀ * (ε / 6) := by
          have hlim_cu : Tendsto (fun k ↦ c k * ‖u k - x‖) atTop (𝓝 0) := by
            have hu_n : Tendsto (fun k ↦ ‖u k - x‖) atTop (𝓝 0) :=
              tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x ▸ hu_lim.sub tendsto_const_nhds)
            simpa using hc_lim.mul hu_n
          have h1 := hlim_cu.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < c₀ * (ε / 6)))
          filter_upwards [h1] with k hk
          rw [Real.dist_eq, sub_zero] at hk
          exact (abs_lt.mp hk).2
        let W_a : Set (WeakSpace ℝ H) :=
          {q : WeakSpace ℝ H | |⟪a₀ - (toWeakSpace ℝ H).symm q, x' - x⟫| < c₀ * (ε / 6)}
        have hW_a_mem : W_a ∈ 𝓝 (toWeakSpace ℝ H a₀) := by
          have hcont_w : Continuous (fun q : WeakSpace ℝ H ↦
              |⟪a₀ - (toWeakSpace ℝ H).symm q, x' - x⟫|) := by
            have hlin : Continuous (fun q : WeakSpace ℝ H ↦
                ⟪x' - x, a₀⟫ - ⟪x' - x, (toWeakSpace ℝ H).symm q⟫) :=
              continuous_const.sub (continuous_weakSpace_inner_left (x' - x))
            refine hlin.norm.congr fun q ↦ ?_
            rw [Real.norm_eq_abs, ← inner_sub_right, real_inner_comm]
          have h0 : |⟪a₀ - (toWeakSpace ℝ H).symm (toWeakSpace ℝ H a₀), x' - x⟫| <
              c₀ * (ε / 6) := by
            simp [hc₀_pos, hε]
          exact hcont_w.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
        have hfreq_a :=
          Filter.frequently_map.mp (hclust.frequently (Filter.eventually_mem_set.mpr hW_a_mem))
        obtain ⟨k, hk_W, hk_S, ⟨hk_c, hk_c_up⟩, hk_u, hk_cu⟩ :=
          (hfreq_a.and_eventually (hev_S.and (hev_c.and (hev_u.and hev_cu)))).exists
        have hd_x'_Sk : Metric.infDist x' (S_seq k) < δ₁ / 2 := by
          have hhaus : Metric.infDist x' (S_seq k) ≤
              Metric.infDist x' S + Metric.hausdorffDist (S_seq k) S := by
            rw [Metric.hausdorffDist_comm]
            exact Metric.infDist_le_infDist_add_hausdorffDist (s := S) (t := S_seq k) (x := x')
              (by rw [Metric.hausdorffEDist_comm]; exact hS_fin k)
          rw [Metric.infDist_zero_of_mem hx', zero_add] at hhaus
          linarith
        obtain ⟨y_k, hy_k_mem, hy_k_dist⟩ := (Metric.infDist_lt_iff (hS_seq_ne k)).1 hd_x'_Sk
        rw [dist_eq_norm] at hy_k_dist
        have hgk_nc : g k ∈ proximalNormalCone (S_seq k) (u k) := by
          have h := hg_mem k
          rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist (hu_mem k)] at h
          exact h.1
        have hgk_n : ‖g k‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball k
        have hupr_k := (hS_seq_upr k).2 (u k) (hu_mem k) (g k) hgk_nc y_k hy_k_mem r hr_pos hr_le
        have hgk_yk : ⟪g k, y_k - u k⟫ ≤ (1 / (2 * r)) * ‖y_k - u k‖ ^ 2 :=
          hupr_k.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hgk_n (by positivity)) (sq_nonneg _))
        have hgk_x' : ⟪g k, x' - u k⟫ ≤ (1 / (2 * r)) * ‖y_k - u k‖ ^ 2 + δ₁ := by
          have hsplit : ⟪g k, x' - u k⟫ = ⟪g k, y_k - u k⟫ + ⟪g k, x' - y_k⟫ := by
            rw [← inner_add_right, sub_add_sub_cancel']
          have hcs : ⟪g k, x' - y_k⟫ ≤ δ₁ :=
            (real_inner_le_norm _ _).trans (by
              calc ‖g k‖ * ‖x' - y_k‖ ≤ 1 * (δ₁ / 2) :=
                    mul_le_mul hgk_n hy_k_dist.le (norm_nonneg _) zero_le_one
                _ ≤ δ₁ := by linarith)
          linarith
        have hnorm_diff : ‖y_k - u k‖ ≤ ‖x' - x‖ + δ₁ := by
          have htri : y_k - u k = (x' - x) - (x' - y_k) - (u k - x) := by abel
          calc ‖y_k - u k‖ = ‖(x' - x) - (x' - y_k) - (u k - x)‖ := by rw [htri]
            _ ≤ ‖(x' - x) - (x' - y_k)‖ + ‖u k - x‖ := norm_sub_le _ _
            _ ≤ ‖x' - x‖ + ‖x' - y_k‖ + ‖u k - x‖ := by gcongr; exact norm_sub_le _ _
            _ ≤ ‖x' - x‖ + δ₁ := by linarith
        have hsq_diff : (1 / (2 * r)) * ‖y_k - u k‖ ^ 2 + δ₁ ≤ A_x' := by
          have h1 : ‖y_k - u k‖ ^ 2 ≤ (‖x' - x‖ + δ₁) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_diff
          have h2 : (1 / (2 * r)) * ‖y_k - u k‖ ^ 2 ≤ (1 / (2 * r)) * (‖x' - x‖ + δ₁) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          dsimp [A_x']
          linarith
        have ha_diff : |⟪a₀, x' - x⟫ - ⟪(-c k) • g k, x' - x⟫| < c₀ * (ε / 6) := by
          rw [← inner_sub_left]
          simpa [W_a] using hk_W
        have hcu_diff : |⟪(-c k) • g k, u k - x⟫| < c₀ * (ε / 6) := by
          refine (abs_real_inner_le_norm _ _).trans_lt ?_
          rw [norm_smul, norm_neg, Real.norm_of_nonneg hk_c.le]
          calc c k * ‖g k‖ * ‖u k - x‖ ≤ c k * 1 * ‖u k - x‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hgk_n hk_c.le) (norm_nonneg _)
            _ = c k * ‖u k - x‖ := by ring
            _ < c₀ * (ε / 6) := hk_cu
        have h_ak_lower : ⟪(-c k) • g k, x' - u k⟫ - c₀ * (ε / 3) < ⟪a₀, x' - x⟫ := by
          have hsplit : ⟪(-c k) • g k, x' - x⟫ =
              ⟪(-c k) • g k, x' - u k⟫ + ⟪(-c k) • g k, u k - x⟫ := by
            rw [← inner_add_right, sub_add_sub_cancel]
          linarith [(abs_lt.mp ha_diff).1, (abs_lt.mp hcu_diff).1]
        have h_neg_ck : ⟪(-c k) • g k, x' - u k⟫ = (-c k) * ⟪g k, x' - u k⟫ :=
          real_inner_smul_left _ _ _
        have hg₀_inner : ⟪g₀, x' - x⟫ = (-c₀)⁻¹ * ⟪a₀, x' - x⟫ := by
          dsimp [g₀]; exact real_inner_smul_left _ _ _
        rw [hg₀_inner]
        have hmul1 : (-c₀)⁻¹ * ⟪(-c k) • g k, x' - u k⟫ = (c k / c₀) * ⟪g k, x' - u k⟫ := by
          rw [h_neg_ck]; field_simp [hc₀_pos.ne']
        have hmul2 : (-c₀)⁻¹ * (c₀ * (ε / 3)) = -(ε / 3) := by
          field_simp [hc₀_pos.ne']
        have hneg_upper :
            (-c₀)⁻¹ * ⟪a₀, x' - x⟫ ≤ (c k / c₀) * ⟪g k, x' - u k⟫ + ε / 3 := by
          have h1 := mul_le_mul_of_nonpos_left h_ak_lower.le
            (inv_nonpos.mpr (by linarith : -c₀ ≤ 0))
          have hrew3 : (-c₀)⁻¹ * (⟪(-c k) • g k, x' - u k⟫ - c₀ * (ε / 3)) =
              (c k / c₀) * ⟪g k, x' - u k⟫ + ε / 3 := by
            calc (-c₀)⁻¹ * (⟪(-c k) • g k, x' - u k⟫ - c₀ * (ε / 3))
                = (-c₀)⁻¹ * ⟪(-c k) • g k, x' - u k⟫ - (-c₀)⁻¹ * (c₀ * (ε / 3)) := by ring
              _ = (c k / c₀) * ⟪g k, x' - u k⟫ + ε / 3 := by rw [hmul1, hmul2]; ring
          linarith
        have hstep2 : (c k / c₀) * ⟪g k, x' - u k⟫ ≤ (c k / c₀) * A_x' :=
          mul_le_mul_of_nonneg_left (hgk_x'.trans hsq_diff) (by positivity)
        have hstep3 : (c k / c₀) * A_x' ≤ A_x' + ε / 3 := by
          have hratio : c k / c₀ ≤ 1 + ε / (3 * A_x') := (div_le_iff₀ hc₀_pos).mpr (by linarith)
          have hmulA : (c k / c₀) * A_x' ≤ (1 + ε / (3 * A_x')) * A_x' :=
            mul_le_mul_of_nonneg_right hratio hA_x'_pos.le
          have hcancel : (1 + ε / (3 * A_x')) * A_x' = A_x' + ε / 3 := by
            field_simp [hA_x'_pos.ne']
          linarith
        change (c k / c₀) * ⟪g k, x' - u k⟫ ≤
          (c k / c₀) * (1 / (2 * ρ.toReal) * ‖x' - x‖ ^ 2 + ε / 3) at hstep2
        change (c k / c₀) * (1 / (2 * ρ.toReal) * ‖x' - x‖ ^ 2 + ε / 3) ≤
          1 / (2 * ρ.toReal) * ‖x' - x‖ ^ 2 + ε / 3 + ε / 3 at hstep3
        linarith
      exact ⟨hxS, 1 / (2 * ρ.toReal), by positivity, 1, zero_lt_one, fun x' hx' ↦ hquad_x' x' hx'.1⟩
    exact ⟨g₀, ⟨proximalNormalCone_subset_clarkeNormalCone S x hg₀_prox, hg₀_ball⟩, ha₀_eq⟩

/-- Weak cluster-point closure for scaled proximal subgradients of `d_{C(t_k)}` when
`(C(t))_{t ∈ [0, T]}` is equi-uniformly subsmooth, `Haus(C(t_k), C(t)) → 0`, and
`u_k ∈ C(t_k)` converges to `x`. -/
theorem clusterPt_mem_clarkeNormalCone_of_isEquiUniformlySubsmooth {T : ℝ}
    {C : ℝ → Set H} (hC_sub : IsEquiUniformlySubsmooth (Set.Icc 0 T) C)
    {t : ℝ} (_ht : t ∈ Set.Icc 0 T) (hCt_ne : (C t).Nonempty) (hCt_cl : IsClosed (C t))
    {t_seq : ℕ → ℝ} (ht_seq_mem : ∀ k, t_seq k ∈ Set.Icc 0 T)
    (hC_seq_ne : ∀ k, (C (t_seq k)).Nonempty)
    (hC_fin : ∀ k, Metric.hausdorffEDist (C (t_seq k)) (C t) ≠ ⊤)
    (hC_lim : Tendsto (fun k ↦ Metric.hausdorffDist (C (t_seq k)) (C t)) atTop (𝓝 0))
    {u g : ℕ → H} {x : H}
    (hu_mem : ∀ k, u k ∈ C (t_seq k))
    (hu_lim : Tendsto u atTop (𝓝 x))
    (hg_mem : ∀ k, g k ∈ proximalSubdiff (fun z ↦ Metric.infDist z (C (t_seq k))) (u k))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {a₀ : H}
    (hclust : ClusterPt (toWeakSpace ℝ H a₀)
      (Filter.map (fun k ↦ toWeakSpace ℝ H ((-c k) • g k)) atTop)) :
    a₀ ∈ (-c₀) • (VariationalAnalysis.clarkeNormalCone (C t) x ∩ Metric.closedBall (0 : H) 1) := by
  have hxCt : x ∈ C t :=
    mem_of_tendsto_hausdorffDist_of_mem hCt_ne hCt_cl hC_fin hC_lim hu_mem hu_lim
  have hc₀_nn : 0 ≤ c₀ := ge_of_tendsto' hc_lim hc_nn
  have hg_ball : ∀ k, g k ∈ Metric.closedBall (0 : H) 1 := fun k ↦ by
    have h := hg_mem k
    rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist (hu_mem k)] at h
    exact h.2
  rcases eq_or_lt_of_le hc₀_nn with rfl | hc₀_pos
  · have ha₀0 : a₀ = 0 := eq_zero_of_clusterPt_of_unit_ball hg_ball hc_nn hc_lim hclust
    subst ha₀0
    refine ⟨0, ⟨proximalNormalCone_subset_clarkeNormalCone (C t) x
      (zero_mem_proximalNormalCone_iff.mpr hxCt),
      Metric.mem_closedBall.mpr (by simp)⟩, by simp⟩
  · let g₀ : H := (-c₀)⁻¹ • a₀
    have hg₀_ball : g₀ ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_neg, abs_of_pos hc₀_pos, inv_mul_le_iff₀ hc₀_pos, mul_one]
      simpa [Metric.mem_closedBall, dist_zero_right] using
        clusterPt_mem_closedBall_of_unit_ball hg_ball hc_nn hc_lim hclust
    have ha₀_eq : (-c₀) • g₀ = a₀ := by
      dsimp [g₀]
      rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hc₀_pos.ne'), one_smul]
    have hg₀_nc : g₀ ∈ VariationalAnalysis.clarkeNormalCone (C t) x := by
      rw [VariationalAnalysis.mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff]
      refine ⟨hxCt, fun h hh ↦ ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε₁ : 0 < ε / (2 * (‖h‖ + 1)) := by positivity
      obtain ⟨δ, hδ_pos, hsub_ineq⟩ := hC_sub.2 (ε / (2 * (‖h‖ + 1))) hε₁
      have hloc_y : ∀ y ∈ C t, ‖y - x‖ ≤ δ / 2 →
          ⟪g₀, y - x⟫ ≤ (ε / (2 * (‖h‖ + 1))) * ‖y - x‖ := by
        intro y hyCt hy_dist
        refine le_of_forall_pos_le_add fun η hη ↦ ?_
        let M_y : ℝ := (ε / (2 * (‖h‖ + 1))) * ‖y - x‖ + η / 3
        have hM_y_pos : 0 < M_y := by dsimp [M_y]; positivity
        let δ₂ : ℝ := min (δ / 4) (η / (6 * (1 + ε / (2 * (‖h‖ + 1)))))
        have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
        have hev_S : ∀ᶠ k in atTop, Metric.hausdorffDist (C (t_seq k)) (C t) < δ₂ / 2 := by
          have h1 := hC_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ₂ / 2))
          filter_upwards [h1] with k hk
          rw [Real.dist_eq, sub_zero] at hk
          exact (abs_lt.mp hk).2
        have hev_u : ∀ᶠ k in atTop, ‖u k - x‖ < δ₂ / 2 := by
          have hu_n : Tendsto (fun k ↦ ‖u k - x‖) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x ▸ hu_lim.sub tendsto_const_nhds)
          have h1 := hu_n.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ₂ / 2))
          filter_upwards [h1] with k hk
          rw [Real.dist_eq, sub_zero] at hk
          exact (abs_lt.mp hk).2
        have hev_c : ∀ᶠ k in atTop, 0 < c k ∧ c k ≤ c₀ * (1 + η / (3 * M_y)) := by
          have hc1 := hc_lim.eventually (Ioi_mem_nhds hc₀_pos)
          have hlt_up : c₀ < c₀ * (1 + η / (3 * M_y)) := by
            nlinarith [div_pos hη (by positivity : 0 < 3 * M_y)]
          have hc2 := hc_lim.eventually (Iio_mem_nhds hlt_up)
          filter_upwards [hc1, hc2] with k h1 h2
          exact ⟨h1, h2.le⟩
        have hev_cu : ∀ᶠ k in atTop, c k * ‖u k - x‖ < c₀ * (η / 6) := by
          have hlim_cu : Tendsto (fun k ↦ c k * ‖u k - x‖) atTop (𝓝 0) := by
            have hu_n : Tendsto (fun k ↦ ‖u k - x‖) atTop (𝓝 0) :=
              tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x ▸ hu_lim.sub tendsto_const_nhds)
            simpa using hc_lim.mul hu_n
          have h1 := hlim_cu.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < c₀ * (η / 6)))
          filter_upwards [h1] with k hk
          rw [Real.dist_eq, sub_zero] at hk
          exact (abs_lt.mp hk).2
        let W_a : Set (WeakSpace ℝ H) :=
          {q : WeakSpace ℝ H | |⟪a₀ - (toWeakSpace ℝ H).symm q, y - x⟫| < c₀ * (η / 6)}
        have hW_a_mem : W_a ∈ 𝓝 (toWeakSpace ℝ H a₀) := by
          have hcont_w : Continuous (fun q : WeakSpace ℝ H ↦
              |⟪a₀ - (toWeakSpace ℝ H).symm q, y - x⟫|) := by
            have hlin : Continuous (fun q : WeakSpace ℝ H ↦
                ⟪y - x, a₀⟫ - ⟪y - x, (toWeakSpace ℝ H).symm q⟫) :=
              continuous_const.sub (continuous_weakSpace_inner_left (y - x))
            refine hlin.norm.congr fun q ↦ ?_
            rw [Real.norm_eq_abs, ← inner_sub_right, real_inner_comm]
          have h0 : |⟪a₀ - (toWeakSpace ℝ H).symm (toWeakSpace ℝ H a₀), y - x⟫| <
              c₀ * (η / 6) := by
            simp [hc₀_pos, hη]
          exact hcont_w.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
        obtain ⟨k, hk_W, hk_S, hk_u, ⟨hk_c, hk_c_up⟩, hk_cu⟩ :=
          ((Filter.frequently_map.mp
          (hclust.frequently (Filter.eventually_mem_set.mpr hW_a_mem))).and_eventually
            (hev_S.and (hev_u.and (hev_c.and hev_cu)))).exists
        have hd_y_Ck : Metric.infDist y (C (t_seq k)) < δ₂ := by
          have hhaus : Metric.infDist y (C (t_seq k)) ≤
              Metric.infDist y (C t) + Metric.hausdorffDist (C (t_seq k)) (C t) := by
            rw [Metric.hausdorffDist_comm]
            exact Metric.infDist_le_infDist_add_hausdorffDist (s := C t) (t := C (t_seq k)) (x := y)
              (by rw [Metric.hausdorffEDist_comm]; exact hC_fin k)
          rw [Metric.infDist_zero_of_mem hyCt, zero_add] at hhaus
          linarith
        obtain ⟨w_k, hw_k_mem, hw_k_dist⟩ := (Metric.infDist_lt_iff (hC_seq_ne k)).1 hd_y_Ck
        rw [dist_eq_norm] at hw_k_dist
        have hwk_uk_dist : ‖w_k - u k‖ ≤ ‖y - x‖ + 2 * δ₂ := by
          have htri : w_k - u k = (y - x) - (y - w_k) - (u k - x) := by abel
          calc ‖w_k - u k‖ = ‖(y - x) - (y - w_k) - (u k - x)‖ := by rw [htri]
            _ ≤ ‖(y - x) - (y - w_k)‖ + ‖u k - x‖ := norm_sub_le _ _
            _ ≤ ‖y - x‖ + ‖y - w_k‖ + ‖u k - x‖ := by gcongr; exact norm_sub_le _ _
            _ ≤ ‖y - x‖ + 2 * δ₂ := by linarith
        have hwk_uk_le_δ : ‖u k - w_k‖ ≤ δ := by
          rw [norm_sub_rev]
          have : δ₂ ≤ δ / 4 := min_le_left _ _
          linarith
        have hgk_cone : g k ∈ VariationalAnalysis.clarkeNormalCone (C (t_seq k)) (u k) ∩
            Metric.closedBall 0 1 :=
          ⟨proximalSubdiff_infDist_subset_clarkeNormalCone (hu_mem k) (hg_mem k), hg_ball k⟩
        have h0_cone : (0 : H) ∈ VariationalAnalysis.clarkeNormalCone (C (t_seq k)) w_k ∩
            Metric.closedBall 0 1 :=
          ⟨proximalNormalCone_subset_clarkeNormalCone (C (t_seq k)) w_k
            (zero_mem_proximalNormalCone_iff.mpr hw_k_mem),
            Metric.mem_closedBall.mpr (by simp)⟩
        have hsub_k := hsub_ineq (t_seq k) (ht_seq_mem k) (u k) (hu_mem k) w_k hw_k_mem
          hwk_uk_le_δ (g k) hgk_cone 0 h0_cone
        rw [zero_sub, inner_neg_left] at hsub_k
        have hgk_n : ‖g k‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball k
        have hgk_y : ⟪g k, y - u k⟫ ≤ M_y := by
          have hsplit : ⟪g k, y - u k⟫ = ⟪g k, w_k - u k⟫ + ⟪g k, y - w_k⟫ := by
            rw [← inner_add_right, sub_add_sub_cancel']
          have hcs : ⟪g k, y - w_k⟫ ≤ δ₂ :=
            (real_inner_le_norm _ _).trans (by
              calc ‖g k‖ * ‖y - w_k‖ ≤ 1 * δ₂ :=
                    mul_le_mul hgk_n hw_k_dist.le (norm_nonneg _) zero_le_one
                _ = δ₂ := one_mul _)
          have hδ₂_le2 : δ₂ ≤ η / (6 * (1 + ε / (2 * (‖h‖ + 1)))) := min_le_right _ _
          have hrem : 2 * (1 + ε / (2 * (‖h‖ + 1))) * δ₂ ≤ η / 3 := by
            rw [le_div_iff₀ (by positivity)] at hδ₂_le2
            linarith
          have hprod_le : (ε / (2 * (‖h‖ + 1))) * ‖w_k - u k‖ ≤
              (ε / (2 * (‖h‖ + 1))) * (‖y - x‖ + 2 * δ₂) :=
            mul_le_mul_of_nonneg_left hwk_uk_dist (by positivity)
          dsimp [M_y]
          linarith [show (ε / (2 * (‖h‖ + 1))) * (‖y - x‖ + 2 * δ₂) + δ₂ ≤
            (ε / (2 * (‖h‖ + 1))) * ‖y - x‖ + 2 * (1 + ε / (2 * (‖h‖ + 1))) * δ₂ by nlinarith]
        have ha_diff : |⟪a₀, y - x⟫ - ⟪(-c k) • g k, y - x⟫| < c₀ * (η / 6) := by
          rw [← inner_sub_left]; simpa [W_a] using hk_W
        have hcu_diff : |⟪(-c k) • g k, u k - x⟫| < c₀ * (η / 6) := by
          refine (abs_real_inner_le_norm _ _).trans_lt ?_
          rw [norm_smul, norm_neg, Real.norm_of_nonneg hk_c.le]
          calc c k * ‖g k‖ * ‖u k - x‖ ≤ c k * 1 * ‖u k - x‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hgk_n hk_c.le) (norm_nonneg _)
            _ = c k * ‖u k - x‖ := by ring
            _ < c₀ * (η / 6) := hk_cu
        have h_ak_lower : ⟪(-c k) • g k, y - u k⟫ - c₀ * (η / 3) < ⟪a₀, y - x⟫ := by
          have hsplit : ⟪(-c k) • g k, y - x⟫ =
              ⟪(-c k) • g k, y - u k⟫ + ⟪(-c k) • g k, u k - x⟫ := by
            rw [← inner_add_right, sub_add_sub_cancel]
          linarith [(abs_lt.mp ha_diff).1, (abs_lt.mp hcu_diff).1]
        have h_neg_ck : ⟪(-c k) • g k, y - u k⟫ = (-c k) * ⟪g k, y - u k⟫ :=
          real_inner_smul_left _ _ _
        have hg₀_inner : ⟪g₀, y - x⟫ = (-c₀)⁻¹ * ⟪a₀, y - x⟫ := by
          dsimp [g₀]; exact real_inner_smul_left _ _ _
        rw [hg₀_inner]
        have hmul1 : (-c₀)⁻¹ * ⟪(-c k) • g k, y - u k⟫ = (c k / c₀) * ⟪g k, y - u k⟫ := by
          rw [h_neg_ck]; field_simp [hc₀_pos.ne']
        have hmul2 : (-c₀)⁻¹ * (c₀ * (η / 3)) = -(η / 3) := by field_simp [hc₀_pos.ne']
        have hneg_upper :
            (-c₀)⁻¹ * ⟪a₀, y - x⟫ ≤ (c k / c₀) * ⟪g k, y - u k⟫ + η / 3 := by
          have h1 := mul_le_mul_of_nonpos_left h_ak_lower.le
            (inv_nonpos.mpr (by linarith : -c₀ ≤ 0))
          have hrew3 : (-c₀)⁻¹ * (⟪(-c k) • g k, y - u k⟫ - c₀ * (η / 3)) =
              (c k / c₀) * ⟪g k, y - u k⟫ + η / 3 := by
            calc (-c₀)⁻¹ * (⟪(-c k) • g k, y - u k⟫ - c₀ * (η / 3))
                = (-c₀)⁻¹ * ⟪(-c k) • g k, y - u k⟫ - (-c₀)⁻¹ * (c₀ * (η / 3)) := by ring
              _ = (c k / c₀) * ⟪g k, y - u k⟫ + η / 3 := by rw [hmul1, hmul2]; ring
          linarith
        have hstep2 : (c k / c₀) * ⟪g k, y - u k⟫ ≤ (c k / c₀) * M_y :=
          mul_le_mul_of_nonneg_left hgk_y (by positivity)
        have hstep3 : (c k / c₀) * M_y ≤ M_y + η / 3 := by
          have hratio : c k / c₀ ≤ 1 + η / (3 * M_y) := (div_le_iff₀ hc₀_pos).mpr (by linarith)
          have hmulM : (c k / c₀) * M_y ≤ (1 + η / (3 * M_y)) * M_y :=
            mul_le_mul_of_nonneg_right hratio hM_y_pos.le
          have hcancel : (1 + η / (3 * M_y)) * M_y = M_y + η / 3 := by field_simp [hM_y_pos.ne']
          linarith
        simp only [M_y] at hstep2 hstep3
        linarith
      rw [VariationalAnalysis.mem_clarkeTangentCone_iff] at hh
      let δ₃ : ℝ := min (δ / (2 * (‖h‖ + 1))) (ε / (2 * (‖g₀‖ + 1) * (1 + ε / (2 * (‖h‖ + 1)))))
      have hδ₃_pos : 0 < δ₃ := by dsimp [δ₃]; positivity
      obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
        Filter.eventually_prod_iff.1 (hh.2 (min 1 δ₃) (lt_min zero_lt_one hδ₃_pos))
      have hQ' : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ Q s ∧ s < δ₃ :=
        Filter.eventually_and.2 ⟨eventually_nhdsWithin_of_forall fun _ hs ↦ hs,
          Filter.eventually_and.2 ⟨hQ, nhdsWithin_le_nhds (Iio_mem_nhds hδ₃_pos)⟩⟩
      obtain ⟨s, hs_pos, hsQ, hs_lt⟩ := hQ'.exists
      obtain ⟨w', hw'_norm, hxw'Ct⟩ := hPQ (mem_of_mem_nhdsWithin hxCt hP) hsQ
      have hw'_leδ₃ : ‖w' - h‖ < δ₃ := hw'_norm.trans_le (min_le_right _ _)
      have hw'_bound : ‖w'‖ ≤ ‖h‖ + 1 := by
        have : ‖w'‖ - ‖h‖ ≤ ‖w' - h‖ := norm_sub_norm_le w' h
        linarith [hw'_norm.trans_le (min_le_left _ _)]
      have hsw'_dist : ‖(x + s • w') - x‖ ≤ δ / 2 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hδ₃_le1 : δ₃ ≤ δ / (2 * (‖h‖ + 1)) := min_le_left _ _
        have hs_le : s ≤ δ / (2 * (‖h‖ + 1)) := hs_lt.le.trans hδ₃_le1
        calc s * ‖w'‖ ≤ (δ / (2 * (‖h‖ + 1))) * (‖h‖ + 1) :=
              mul_le_mul hs_le hw'_bound (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [show (‖h‖ + 1 : ℝ) ≠ 0 by positivity]
      have hy_ineq := hloc_y (x + s • w') hxw'Ct hsw'_dist
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hs_pos.le] at hy_ineq
      have hw'_inner : ⟪g₀, w'⟫ ≤ (ε / (2 * (‖h‖ + 1))) * ‖w'‖ := by
        have hmul_cancel : s * ⟪g₀, w'⟫ ≤ s * ((ε / (2 * (‖h‖ + 1))) * ‖w'‖) := by
          linarith [show (ε / (2 * (‖h‖ + 1))) * (s * ‖w'‖) =
            s * ((ε / (2 * (‖h‖ + 1))) * ‖w'‖) by ring]
        exact le_of_mul_le_mul_left hmul_cancel hs_pos
      have h_inner_diff : ⟪g₀, h⟫ - ⟪g₀, w'⟫ ≤ ε / 2 := by
        have hcs : ⟪g₀, h - w'⟫ ≤ ‖g₀‖ * ‖w' - h‖ := by
          rw [norm_sub_rev]; exact real_inner_le_norm _ _
        rw [inner_sub_right] at hcs
        have hδ₃_le2 : δ₃ ≤ ε / (2 * (‖g₀‖ + 1) * (1 + ε / (2 * (‖h‖ + 1)))) := min_le_right _ _
        have h1 : ‖g₀‖ * ‖w' - h‖ ≤ (‖g₀‖ + 1) * δ₃ :=
          mul_le_mul (by linarith) hw'_leδ₃.le (norm_nonneg _) (by positivity)
        have h2 : (‖g₀‖ + 1) * δ₃ ≤ ε / 2 := by
          have h3 : (‖g₀‖ + 1) * δ₃ ≤ (‖g₀‖ + 1) * (ε / (2 * (‖g₀‖ + 1) * 1)) := by
            refine mul_le_mul_of_nonneg_left (hδ₃_le2.trans ?_) (by positivity)
            exact div_le_div_of_nonneg_left hε.le (by positivity) (by
              have : 0 ≤ ε / (2 * (‖h‖ + 1)) := by positivity
              nlinarith [norm_nonneg g₀])
          calc (‖g₀‖ + 1) * δ₃ ≤ (‖g₀‖ + 1) * (ε / (2 * (‖g₀‖ + 1) * 1)) := h3
            _ = ε / 2 := by field_simp [show (‖g₀‖ + 1 : ℝ) ≠ 0 by positivity]
        linarith
      have hterm2 : (ε / (2 * (‖h‖ + 1))) * ‖w'‖ ≤ ε / 2 := by
        calc (ε / (2 * (‖h‖ + 1))) * ‖w'‖ ≤ (ε / (2 * (‖h‖ + 1))) * (‖h‖ + 1) :=
              mul_le_mul_of_nonneg_left hw'_bound (by positivity)
          _ = ε / 2 := by field_simp [show (‖h‖ + 1 : ℝ) ≠ 0 by positivity]
      linarith
    exact ⟨g₀, ⟨hg₀_nc, hg₀_ball⟩, ha₀_eq⟩

/-- Weak cluster-point closure for scaled Clarke subgradients of `d_S` for a fixed closed set
`S` (used in Section 6). -/
theorem clusterPt_mem_clarkeGradSubdiff_infDist_of_fixed
    {S : Set H} {x : H} (hxS : x ∈ S)
    {u g : ℕ → H}
    (hu_lim : Tendsto u atTop (𝓝 x))
    (hg_mem : ∀ k, g k ∈ VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z S) (u k))
    {c : ℕ → ℝ} {c₀ : ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_lim : Tendsto c atTop (𝓝 c₀))
    {a₀ : H}
    (hclust : ClusterPt (toWeakSpace ℝ H a₀)
      (Filter.map (fun k ↦ toWeakSpace ℝ H ((-c k) • g k)) atTop)) :
    a₀ ∈ (-c₀) • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x := by
  let f : H → ℝ := fun z ↦ Metric.infDist z S
  have hflip : ∀ y : H, VariationalAnalysis.IsLocallyLipschitzWithAt 1 f y := fun y ↦
    ⟨zero_le_one, Set.univ, univ_mem, fun z₁ _ z₂ _ ↦ by
      simpa [one_mul, dist_eq_norm, Real.dist_eq] using
        (Metric.lipschitz_infDist_pt S).dist_le_mul z₁ z₂⟩
  have hg_ball : ∀ k, g k ∈ Metric.closedBall (0 : H) 1 := fun k ↦
    Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (hflip (u k)).norm_le_of_mem_clarkeGradSubdiff (hg_mem k))
  have hc₀_nn : 0 ≤ c₀ := ge_of_tendsto' hc_lim hc_nn
  rcases eq_or_lt_of_le hc₀_nn with rfl | hc₀_pos
  · have ha₀0 : a₀ = 0 := eq_zero_of_clusterPt_of_unit_ball hg_ball hc_nn hc_lim hclust
    subst ha₀0
    have h0_min : IsLocalMin f x := Filter.Eventually.of_forall fun y ↦ by
      dsimp [f]; rw [Metric.infDist_zero_of_mem hxS]; exact Metric.infDist_nonneg
    exact ⟨0, VariationalAnalysis.zero_mem_clarkeGradSubdiff_of_isLocalMin h0_min, by simp⟩
  · let g₀ : H := (-c₀)⁻¹ • a₀
    have ha₀_eq : (-c₀) • g₀ = a₀ := by
      dsimp [g₀]
      rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hc₀_pos.ne'), one_smul]
    refine ⟨g₀, ?_, ha₀_eq⟩
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]
    intro d
    rw [← (hflip x).coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set L_d : ℝ := (VariationalAnalysis.clarkeDirDeriv f x d).toReal
    have hlt : VariationalAnalysis.clarkeDirDeriv f x d < ((L_d + ε / 3 : ℝ) : EReal) := by
      rw [← (hflip x).coe_toReal_clarkeDirDeriv d, EReal.coe_lt_coe_iff]
      linarith
    have hev_dir : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal) < ((L_d + ε / 3 : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hlt)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev_dir
    obtain ⟨r_p, hr_p_pos, hr_p_ball⟩ := Metric.mem_nhds_iff.1 hP
    have hev_u_ball : ∀ᶠ k in atTop, u k ∈ Metric.ball x (r_p / 2) :=
      hu_lim.eventually (Metric.ball_mem_nhds x (half_pos hr_p_pos))
    have hev_gk_d : ∀ᶠ k in atTop, ⟪g k, d⟫ ≤ L_d + ε / 3 := by
      filter_upwards [hev_u_ball] with k hk_u
      have hdir_uk : VariationalAnalysis.clarkeDirDeriv f (u k) d ≤
          ((L_d + ε / 3 : ℝ) : EReal) := by
        rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]
        refine sInf_le ?_
        have hprod_mem : Metric.ball (u k) (r_p / 2) ×ˢ {s | Q s} ∈ 𝓝 (u k) ×ˢ 𝓝[>] (0 : ℝ) :=
          Filter.prod_mem_prod (Metric.ball_mem_nhds (u k) (half_pos hr_p_pos)) hQ
        refine Filter.mem_of_superset hprod_mem ?_
        rintro ⟨y, s⟩ ⟨hy, hsQ⟩
        have hy_ball : y ∈ Metric.ball x r_p := by
          rw [Metric.mem_ball] at hy hk_u ⊢
          linarith [dist_triangle y (u k) x]
        exact (hPQ (hr_p_ball hy_ball) hsQ).le
      have hgk_in := (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp (hg_mem k)) d
      have hle_er : ((⟪g k, d⟫ : ℝ) : EReal) ≤ ((L_d + ε / 3 : ℝ) : EReal) :=
        hgk_in.trans hdir_uk
      exact EReal.coe_le_coe_iff.mp hle_er
    let M_d : ℝ := ‖d‖ + 1
    have hM_d_pos : 0 < M_d := by dsimp [M_d]; positivity
    have hev_c : ∀ᶠ k in atTop,
        0 < c k ∧ c₀ * (1 - ε / (3 * M_d)) ≤ c k ∧ c k ≤ c₀ * (1 + ε / (3 * M_d)) := by
      have hc1 := hc_lim.eventually (Ioi_mem_nhds hc₀_pos)
      have hlt_lo : c₀ * (1 - ε / (3 * M_d)) < c₀ := by
        nlinarith [div_pos hε (by positivity : 0 < 3 * M_d)]
      have hlt_up : c₀ < c₀ * (1 + ε / (3 * M_d)) := by
        nlinarith [div_pos hε (by positivity : 0 < 3 * M_d)]
      have hc2 := hc_lim.eventually (Ioi_mem_nhds hlt_lo)
      have hc3 := hc_lim.eventually (Iio_mem_nhds hlt_up)
      filter_upwards [hc1, hc2, hc3] with k h1 h2 h3
      exact ⟨h1, h2.le, h3.le⟩
    let W_a : Set (WeakSpace ℝ H) :=
      {q : WeakSpace ℝ H | |⟪a₀ - (toWeakSpace ℝ H).symm q, d⟫| < c₀ * (ε / 3)}
    have hW_a_mem : W_a ∈ 𝓝 (toWeakSpace ℝ H a₀) := by
      have hcont_w : Continuous (fun q : WeakSpace ℝ H ↦
          |⟪a₀ - (toWeakSpace ℝ H).symm q, d⟫|) := by
        have hlin : Continuous (fun q : WeakSpace ℝ H ↦
            ⟪d, a₀⟫ - ⟪d, (toWeakSpace ℝ H).symm q⟫) :=
          continuous_const.sub (continuous_weakSpace_inner_left d)
        refine hlin.norm.congr fun q ↦ ?_
        rw [Real.norm_eq_abs, ← inner_sub_right, real_inner_comm]
      have h0 : |⟪a₀ - (toWeakSpace ℝ H).symm (toWeakSpace ℝ H a₀), d⟫| < c₀ * (ε / 3) := by
        simp [hc₀_pos, hε]
      exact hcont_w.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
    obtain ⟨k, hk_W, hk_gk, ⟨hk_c, hk_c_lo, hk_c_up⟩⟩ :=
      ((Filter.frequently_map.mp
          (hclust.frequently (Filter.eventually_mem_set.mpr hW_a_mem))).and_eventually
        (hev_gk_d.and hev_c)).exists
    have ha_diff : |⟪a₀, d⟫ - ⟪(-c k) • g k, d⟫| < c₀ * (ε / 3) := by
      rw [← inner_sub_left]; simpa [W_a] using hk_W
    have h_ak_lower : ⟪(-c k) • g k, d⟫ - c₀ * (ε / 3) < ⟪a₀, d⟫ := by
      linarith [(abs_lt.mp ha_diff).1]
    have h_neg_ck : ⟪(-c k) • g k, d⟫ = (-c k) * ⟪g k, d⟫ := real_inner_smul_left _ _ _
    have hg₀_inner : ⟪g₀, d⟫ = (-c₀)⁻¹ * ⟪a₀, d⟫ := by
      dsimp [g₀]; exact real_inner_smul_left _ _ _
    rw [hg₀_inner]
    have hmul1 : (-c₀)⁻¹ * ⟪(-c k) • g k, d⟫ = (c k / c₀) * ⟪g k, d⟫ := by
      rw [h_neg_ck]; field_simp [hc₀_pos.ne']
    have hmul2 : (-c₀)⁻¹ * (c₀ * (ε / 3)) = -(ε / 3) := by field_simp [hc₀_pos.ne']
    have hneg_upper :
        (-c₀)⁻¹ * ⟪a₀, d⟫ ≤ (c k / c₀) * ⟪g k, d⟫ + ε / 3 := by
      have h1 := mul_le_mul_of_nonpos_left h_ak_lower.le
        (inv_nonpos.mpr (by linarith : -c₀ ≤ 0))
      have hrew3 : (-c₀)⁻¹ * (⟪(-c k) • g k, d⟫ - c₀ * (ε / 3)) =
          (c k / c₀) * ⟪g k, d⟫ + ε / 3 := by
        calc (-c₀)⁻¹ * (⟪(-c k) • g k, d⟫ - c₀ * (ε / 3))
            = (-c₀)⁻¹ * ⟪(-c k) • g k, d⟫ - (-c₀)⁻¹ * (c₀ * (ε / 3)) := by ring
          _ = (c k / c₀) * ⟪g k, d⟫ + ε / 3 := by rw [hmul1, hmul2]; ring
      linarith
    have hgk_abs_le : |⟪g k, d⟫| ≤ M_d := by
      have hgk_n : ‖g k‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball k
      refine (abs_real_inner_le_norm (g k) d).trans ?_
      dsimp [M_d]
      nlinarith [norm_nonneg d]
    have hratio_abs_le : |c k / c₀ - 1| ≤ ε / (3 * M_d) := by
      rw [abs_le]
      constructor
      · have h1 : 1 - ε / (3 * M_d) ≤ c k / c₀ := (le_div_iff₀ hc₀_pos).mpr (by linarith)
        linarith
      · have h2 : c k / c₀ ≤ 1 + ε / (3 * M_d) := (div_le_iff₀ hc₀_pos).mpr (by linarith)
        linarith
    have hdiff_ratio : (c k / c₀ - 1) * ⟪g k, d⟫ ≤ ε / 3 := by
      calc (c k / c₀ - 1) * ⟪g k, d⟫
          ≤ |(c k / c₀ - 1) * ⟪g k, d⟫| := le_abs_self _
        _ = |c k / c₀ - 1| * |⟪g k, d⟫| := abs_mul _ _
        _ ≤ (ε / (3 * M_d)) * M_d :=
              mul_le_mul hratio_abs_le hgk_abs_le (abs_nonneg _) (by positivity)
        _ = ε / 3 := by field_simp [hM_d_pos.ne']
    have hprod_split : (c k / c₀) * ⟪g k, d⟫ = ⟪g k, d⟫ + (c k / c₀ - 1) * ⟪g k, d⟫ := by
      ring
    linarith

end CompleteHilbert

end MazurNormalCone

end Papers.arxiv_2501_04781

