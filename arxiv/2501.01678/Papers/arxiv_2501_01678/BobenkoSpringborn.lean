/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyu Li, Zhigang Wang, "Combinatorial
   Calabi flow for ideal circle pattern", arXiv:2501.01678v2, https://arxiv.org/abs/2501.01678,
   DOI: https://doi.org/10.1007/s12220-025-01993-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01678.Preliminaries

import Papers.arxiv_2501_01678.RayAsymptotics
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Bobenko--Springborn Characterization of Ideal Circle Pattern Curvatures (Theorem A)

This module proves Theorem A (Bobenko--Springborn in Shengyu Li and Zhigang Wang,
*Combinatorial Calabi flow for ideal circle pattern*, `arXiv:2501.01678v2`) in both hyperbolic and
Euclidean background geometries, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01678.hyperIdealCurvatureU_injOn`,
  `Papers.arxiv_2501_01678.hyperIdealCurvature_injOn`,
  `Papers.arxiv_2501_01678.hyperIdealCurvature_mem_hyperAttainable`,
  `Papers.arxiv_2501_01678.existsUnique_u_hyperIdealCurvatureU_eq`,
  `Papers.arxiv_2501_01678.existsUnique_radius_hyperIdealCurvature_eq`,
  `Papers.arxiv_2501_01678.existsUnique_producesHyperIdealMetric`,
  `Papers.arxiv_2501_01678.mem_image_hyperIdealCurvature_iff`,
  `Papers.arxiv_2501_01678.hyperIdealCurvature_image_eq`.
* `Papers.arxiv_2501_01678.euclidIdealCurvatureU_eq_iff_exists_add_const`,
  `Papers.arxiv_2501_01678.euclidIdealCurvature_eq_iff_exists_pos_smul`,
  `Papers.arxiv_2501_01678.euclidIdealCurvatureU_injOn_hyperplane`,
  `Papers.arxiv_2501_01678.euclidIdealCurvature_mem_euclidAttainable`,
  `Papers.arxiv_2501_01678.existsUnique_u_euclidIdealCurvatureU_eq_on_hyperplane`,
  `Papers.arxiv_2501_01678.exists_radius_euclidIdealCurvature_eq`,
  `Papers.arxiv_2501_01678.existsUnique_radius_euclidIdealCurvature_eq_of_sum_log_eq`,
  `Papers.arxiv_2501_01678.exists_producesEuclidIdealMetric`,
  `Papers.arxiv_2501_01678.mem_image_euclidIdealCurvature_iff`,
  `Papers.arxiv_2501_01678.euclidIdealCurvature_image_eq`.
* `Papers.arxiv_2501_01678.bobenko_springborn`.

## Source correspondence

Read against `ideal-circle-pattern.tex` (`arXiv:2501.01678v2`):
* Section 1.2 (`Theorem A`, Eq. (1.1), Eq. (1.2), Eq. (1.3)):
  all declarations in this file.
-/

public section

namespace Papers.arxiv_2501_01678

open DiscreteConformal Filter Set
open scoped Topology

section Helpers

/-! ### 1. Coercivity and Variational Surjectivity -/

private lemma unbounded_of_deriv_tendsto_pos {g g' : ℝ → ℝ} {L C : ℝ}
    (hg_le : ∀ t ≥ 0, g t ≤ C) (hderiv : ∀ t ≥ 0, HasDerivAt g (g' t) t)
    (htend : Tendsto g' atTop (𝓝 L)) (hL : 0 < L) : False := by
  obtain ⟨T₀, hT₀⟩ :=
    eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (by linarith : L / 2 < L)))
  let T₁ := max T₀ 0
  have hT₁ : 0 ≤ T₁ := le_max_right _ _
  have hL2 : 0 < L / 2 := by linarith
  let t : ℝ := T₁ + (max (C - g T₁) 0 + 1) / (L / 2)
  have ht_gt : T₁ < t := by
    dsimp only [t]; linarith [div_pos (by positivity : 0 < max (C - g T₁) 0 + 1) hL2]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_gt
    (fun x hx ↦ (hderiv x (hT₁.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (hT₁.trans hx.1.le))
  have h1 : (L / 2) * (t - T₁) < g t - g T₁ := by
    have := hT₀ ξ ((le_max_left T₀ 0).trans hξ.1.le)
    have hmul : g' ξ * (t - T₁) = g t - g T₁ := by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr ht_gt).ne']
    nlinarith
  have h2 : (L / 2) * (t - T₁) = max (C - g T₁) 0 + 1 := by
    dsimp only [t]; field_simp [hL2.ne']; ring
  linarith [hg_le t (by linarith), le_max_left (C - g T₁) 0]

private lemma exists_unit_ray_le_of_unbounded_sublevel {V : Type*} [Fintype V]
    {Ω : Set (V → ℝ)} (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {Φ : (V → ℝ) → ℝ} (hΦ_conv : ConvexOn ℝ Ω Φ) (hΦ_cont : ContinuousOn Φ Ω)
    {u₀ : V → ℝ} (hu₀ : u₀ ∈ Ω)
    (hunb : ¬ Bornology.IsBounded {u ∈ Ω | Φ u ≤ Φ u₀}) :
    ∃ w : V → ℝ, ‖w‖ = 1 ∧ ∀ t ≥ (0 : ℝ), u₀ + t • w ∈ Ω ∧ Φ (u₀ + t • w) ≤ Φ u₀ := by
  let S : Set (V → ℝ) := {u ∈ Ω | Φ u ≤ Φ u₀}
  have hnot_ball : ∀ n : ℕ, ∃ u ∈ S, ((n : ℝ) + 1) < ‖u - u₀‖ := fun n ↦ by
    rw [Metric.isBounded_iff_subset_closedBall u₀] at hunb; push Not at hunb
    obtain ⟨u, huS, hu_n⟩ := Set.not_subset.mp (hunb ((n : ℝ) + 1))
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hu_n; exact ⟨u, huS, hu_n⟩
  let uSeq : ℕ → V → ℝ := fun n ↦ Classical.choose (hnot_ball n)
  have huSeq_mem : ∀ n : ℕ, uSeq n ∈ S := fun n ↦ (Classical.choose_spec (hnot_ball n)).1
  have huSeq_norm : ∀ n : ℕ, (n : ℝ) + 1 < ‖uSeq n - u₀‖ := fun n ↦
    (Classical.choose_spec (hnot_ball n)).2
  let vSeq : ℕ → V → ℝ := fun n ↦ ‖uSeq n - u₀‖⁻¹ • (uSeq n - u₀)
  have hvSeq_sphere : ∀ n : ℕ, vSeq n ∈ Metric.sphere (0 : V → ℝ) 1 := fun n ↦ by
    have hpos : 0 < ‖uSeq n - u₀‖ := lt_trans (by positivity) (huSeq_norm n)
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨w, hw_mem, φ, hφ_mono, hw_lim⟩ :=
    (isCompact_sphere (0 : V → ℝ) 1).tendsto_subseq hvSeq_sphere
  refine ⟨w, by simpa using hw_mem, fun t ht ↦ ?_⟩
  let y : ℕ → V → ℝ := fun n ↦ u₀ + t • vSeq (φ n)
  have hy_lim : Tendsto y atTop (𝓝 (u₀ + t • w)) := tendsto_const_nhds.add (hw_lim.const_smul t)
  have hev_n : ∀ᶠ n in atTop, t ≤ ‖uSeq (φ n) - u₀‖ := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hle : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn.trans (hφ_mono.id_le n)
    linarith [huSeq_norm (φ n)]
  have hev_comb : ∀ᶠ n in atTop,
      0 ≤ 1 - t / ‖uSeq (φ n) - u₀‖ ∧ 0 ≤ t / ‖uSeq (φ n) - u₀‖ ∧
        (1 - t / ‖uSeq (φ n) - u₀‖) + t / ‖uSeq (φ n) - u₀‖ = 1 ∧
        y n = (1 - t / ‖uSeq (φ n) - u₀‖) • u₀ + (t / ‖uSeq (φ n) - u₀‖) • uSeq (φ n) := by
    filter_upwards [hev_n] with n hn
    have hpos : 0 < ‖uSeq (φ n) - u₀‖ := lt_trans (by positivity) (huSeq_norm (φ n))
    refine ⟨sub_nonneg.mpr ((div_le_one hpos).mpr hn), div_nonneg ht hpos.le, by ring, ?_⟩
    ext i; simp only [y, vSeq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']; ring
  have hev_mem : ∀ᶠ n in atTop, y n ∈ Ω := by
    filter_upwards [hev_comb] with n ⟨h1, h2, h3, heq⟩
    rw [heq]; exact hΩ_conv hu₀ (huSeq_mem (φ n)).1 h1 h2 h3
  have hev_le : ∀ᶠ n in atTop, Φ (y n) ≤ Φ u₀ := by
    filter_upwards [hev_comb] with n ⟨h1, h2, h3, heq⟩
    rw [heq]
    have hc := hΦ_conv.2 hu₀ (huSeq_mem (φ n)).1 h1 h2 h3
    have hΦn := (huSeq_mem (φ n)).2
    rw [smul_eq_mul, smul_eq_mul] at hc; nlinarith
  have hmem : u₀ + t • w ∈ Ω := hΩ_closed.mem_of_tendsto hy_lim hev_mem
  exact ⟨hmem, le_of_tendsto ((hΦ_cont _ hmem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hy_lim hev_mem)) hev_le⟩

private lemma ray_layer_cake_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (k : V → ℝ)
    (K : (V → ℝ) → V → ℝ) (Φ : (V → ℝ) → ℝ) (u₀ w c : V → ℝ)
    (hray : ∀ t ≥ (0 : ℝ), Φ (u₀ + t • w) ≤ Φ u₀)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s ↦ Φ (u₀ + s • w))
      (∑ i : V, (k i - K (fun v ↦ u₀ v - t * c v) i) * c i) t)
    (hc_nn : ∀ i, 0 ≤ c i) (hc_pos : ∃ i, 0 < c i)
    (hsub : ∀ A : Finset V, A.Nonempty → (∀ i ∈ A, 0 < c i) → (∀ i ∈ A, ∀ j ∉ A, c j < c i) →
      (2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e < ∑ i ∈ A, k i) ∧
      Tendsto (fun t : ℝ ↦ ∑ i ∈ A, K (fun v ↦ u₀ v - t * c v) i) atTop
        (𝓝 (2 * Real.pi * (A.card : ℝ) -
          2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e))) :
    False := by
  obtain ⟨L, hL_ne, hL_prop, hL_sum⟩ := layer_cake_decomp c hc_nn hc_pos
  refine unbounded_of_deriv_tendsto_pos hray
    (fun t ht ↦ (hderiv t ht).congr_deriv (hL_sum _)) ?_
    (List.sum_pos _ (fun _ hx ↦ by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      obtain ⟨hp1, hp2, hpc, hpsep⟩ := hL_prop p hp
      exact mul_pos hp1 (sub_pos.mpr (hsub p.2 hp2 hpc hpsep).1))
      (mt List.map_eq_nil_iff.mp hL_ne))
  refine tendsto_list_sum L fun p hp ↦ ?_
  obtain ⟨_, hp2, hpc, hpsep⟩ := hL_prop p hp
  have hsub' : Tendsto (fun t : ℝ ↦ ∑ i ∈ p.2, (k i - K (fun v ↦ u₀ v - t * c v) i)) atTop
      (𝓝 (∑ i ∈ p.2, k i - (2 * Real.pi * (p.2.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ p.2), Θ e))) := by
    simpa [Finset.sum_sub_distrib] using
      tendsto_const_nhds (x := ∑ i ∈ p.2, k i) |>.sub (hsub p.2 hp2 hpc hpsep).2
  exact hsub'.const_mul p.1

private lemma exists_u_hyperIdealCurvatureU_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ)
    {k : V → ℝ} (hk : IsHyperAttainable T Θ k) :
    ∃ u ∈ hyperSurfaceUDom V, hyperIdealCurvatureU T Θ u = k := by
  have : Nonempty V := T.nonempty
  obtain ⟨hk_lt, hk_poly⟩ := isHyperAttainable_iff.mp hk
  have hcos : ∀ e ∈ T.edges, -1 < Real.cos (Θ e) ∧ Real.cos (Θ e) ≤ 1 := fun e he ↦
    ⟨(idealAngleCond_cosine_bounds hΘ e he).1, (idealAngleCond_cosine_bounds hΘ e he).2.le⟩
  have hS := idealAngleCond_isStructCond hΘ
  let η : Sym2 V → ℝ := fun e ↦ Real.cos (Θ e)
  let kmax : ℝ := Finset.univ.sup' Finset.univ_nonempty k
  have hkmax_lt : kmax < 2 * Real.pi := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty k
    change kmax = k i₀ at hi₀; rw [hi₀]; exact hk_lt i₀
  let η₀ : ℝ := (kmax / (2 * Real.pi) + 1) / 2
  have hη₀_lt : η₀ < 1 := by
    have := (div_lt_one (by positivity : 0 < 2 * Real.pi)).mpr hkmax_lt
    dsimp only [η₀]; linarith
  have hkmax_lt_η₀ : kmax < 2 * Real.pi * η₀ := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hη_eq : 2 * Real.pi * η₀ = (kmax + 2 * Real.pi) / 2 := by
      dsimp only [η₀]; field_simp [hpi]
    linarith
  let Mfn : V → ℝ := fun i ↦ Classical.choose (exists_radius_hyperIdealCurvature_gt hΘ i hη₀_lt)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty Mfn
  have hM_pos : 0 < M := lt_of_lt_of_le
    (Classical.choose_spec
      (exists_radius_hyperIdealCurvature_gt hΘ (Classical.arbitrary V) hη₀_lt)).1
    (Finset.le_sup' Mfn (Finset.mem_univ _))
  let δ : ℝ := -hyperUOfRadius (M + 1)
  have hδ_pos : 0 < δ := neg_pos.mpr (hyperUOfRadius_neg (by linarith))
  have hδ_gt : ∀ u ∈ hyperSurfaceUDom V, ∀ i : V, -δ ≤ u i →
      k i < hyperIdealCurvatureU T Θ u i := fun u hu i hui ↦ by
    have hr_gt : Mfn i < hyperSurfaceRadiusOfU u i := by
      have h1 : M + 1 = hyperRadiusOfU (-δ) := by
        dsimp only [δ]; rw [neg_neg, hyperRadiusOfU_hyperUOfRadius (by linarith)]
      have hmono : hyperRadiusOfU (-δ) ≤ hyperRadiusOfU (u i) := hui.eq_or_lt.elim
        (fun heq ↦ by rw [heq]) fun hlt ↦
          (strictMonoOn_hyperRadiusOfU (neg_lt_zero.mpr hδ_pos) (hu i) hlt).le
      rw [hyperSurfaceRadiusOfU_apply]; linarith [Finset.le_sup' Mfn (Finset.mem_univ i)]
    linarith [(Classical.choose_spec (exists_radius_hyperIdealCurvature_gt hΘ i hη₀_lt)).2
      u hu hr_gt, Finset.le_sup' k (Finset.mem_univ i)]
  let Ω : Set (V → ℝ) := {u : V → ℝ | ∀ i : V, u i ≤ -δ}
  have hΩ_sub : Ω ⊆ hyperSurfaceUDom V := fun _ hu i ↦
    lt_of_le_of_lt (hu i) (neg_lt_zero.mpr hδ_pos)
  have hΩ_closed : IsClosed Ω := by
    rw [show Ω = ⋂ i : V, {u : V → ℝ | u i ≤ -δ} by ext u; simp [Ω]]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  have hΩ_conv : Convex ℝ Ω := fun x hx y hy a b ha hb _ i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hb]
  let u₀ : V → ℝ := fun _ ↦ -2 * δ
  have hu₀_mem : u₀ ∈ Ω := fun _ ↦ by dsimp only [u₀]; linarith
  have hu₀_dom : u₀ ∈ hyperSurfaceUDom V := hΩ_sub hu₀_mem
  let Φ : (V → ℝ) → ℝ := hyperCalabiPotential T η k u₀
  have hΦ_conv : ConvexOn ℝ Ω Φ :=
    (strictConvexOn_hyperCalabiPotential hcos hS k hu₀_dom).convexOn.subset hΩ_sub hΩ_conv
  have hΦ_cont : ContinuousOn Φ Ω := fun u hu ↦
    (hasFDerivAt_hyperCalabiPotential hcos hS k hu₀_dom
      (hΩ_sub hu)).continuousAt.continuousWithinAt
  have hS_bdd : Bornology.IsBounded {u ∈ Ω | Φ u ≤ Φ u₀} := by
    by_contra hunb
    obtain ⟨w, hw_norm, hray⟩ := exists_unit_ray_le_of_unbounded_sublevel
      hΩ_closed hΩ_conv hΦ_conv hΦ_cont hu₀_mem hunb
    have hw_ne : w ≠ 0 := by intro h; simp [h] at hw_norm
    have hw_nonpos : ∀ i : V, w i ≤ 0 := fun i ↦ by
      by_contra hpos; rw [not_le] at hpos
      have ht_pos : 0 < (δ + 1) / w i := div_pos (by linarith) hpos
      have hmem := (hray ((δ + 1) / w i) ht_pos.le).1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₀] at hmem
      rw [mul_comm, div_mul_cancel₀ _ hpos.ne'] at hmem; linarith
    let c : V → ℝ := fun i ↦ -w i
    have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ neg_nonneg.mpr (hw_nonpos i)
    have hc_pos : ∃ i, 0 < c i := by
      by_contra! hall
      exact hw_ne (funext fun i ↦ le_antisymm (hw_nonpos i) (neg_nonpos.mp (hall i)))
    refine ray_layer_cake_contradiction T Θ k (hyperIdealCurvatureU T Θ) Φ u₀ w c
      (fun t ht ↦ (hray t ht).2) (fun t ht ↦ ?_) hc_nn hc_pos (fun A hA hcA hsep ↦ ⟨hk_poly A hA,
        tendsto_sum_idealCurvatureU_ray T Θ
          (fun f u a ↦ hyperAngle (fun _ ↦ 1) (triEdge (faceVerts f.1 (T.face_card f.1 f.2))
            (fun e ↦ Real.cos (Θ e))) (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) a)
          (hyperIdealCurvatureU T Θ) (fun u i ↦ by
            rw [hyperIdealCurvatureU_apply, hyperSurfaceCurvature_eq_sum_faces]
            simp only [show ∀ g : Fin 3 ↪ V, triVert g (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ 1 from
              fun g ↦ funext fun _ ↦ rfl]) A u₀ c
          (fun f _ ↦ hyper_face_term_tendsto_zero hΘ f A hu₀_dom hc_nn hcA hsep)⟩)
    have hline : HasDerivAt (fun s : ℝ ↦ u₀ + s • w) w t :=
      (((hasDerivAt_id' t).smul_const w).const_add u₀).congr_deriv (one_smul _ _)
    refine ((hasFDerivAt_hyperCalabiPotential hcos hS k hu₀_dom
      (hΩ_sub (hray t ht).1)).comp_hasDerivAt t hline).congr_deriv ?_
    simp only [hyperCurvatureForm_apply, hyperIdealCurvatureU_apply]
    rw [show u₀ + t • w = fun v ↦ u₀ v - t * c v from
      funext fun v ↦ by simp [c, sub_eq_add_neg]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c]; ring
  obtain ⟨u_star, hu_star_S, hminS⟩ := (Metric.isCompact_of_isClosed_isBounded
    (hΦ_cont.preimage_isClosed_of_isClosed hΩ_closed isClosed_Iic) hS_bdd).exists_isMinOn
    ⟨u₀, hu₀_mem, le_rfl⟩ (hΦ_cont.mono (fun _ hx ↦ hx.1))
  have hu_star_dom : u_star ∈ hyperSurfaceUDom V := hΩ_sub hu_star_S.1
  have hminΩ : IsMinOn Φ Ω u_star := fun u hu ↦
    if hle : Φ u ≤ Φ u₀ then hminS ⟨hu, hle⟩ else le_trans hu_star_S.2 (not_le.mp hle).le
  have hu_star_int : ∀ i : V, u_star i < -δ := fun i ↦ by
    by_contra hnot
    have heq : u_star i = -δ := le_antisymm (hu_star_S.1 i) (not_lt.mp hnot)
    have hgt : 0 < hyperIdealCurvatureU T Θ u_star i - k i :=
      sub_pos.mpr (hδ_gt u_star hu_star_dom i (le_of_eq heq.symm))
    let eᵢ : V → ℝ := Pi.single i (1 : ℝ)
    let γ : ℝ → V → ℝ := fun t ↦ u_star - t • eᵢ
    have hγ_mem : ∀ t ≥ (0 : ℝ), γ t ∈ Ω := fun t ht j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [γ, eᵢ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, mul_one, heq]; linarith
      · simp only [γ, eᵢ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hji, mul_zero, sub_zero]; exact hu_star_S.1 j
    have hγ_deriv :
        HasDerivAt (fun t ↦ Φ (γ t)) (-(hyperIdealCurvatureU T Θ u_star i - k i)) 0 := by
      have hline : HasDerivAt γ (-eᵢ) 0 := by
        rw [show γ = fun t : ℝ ↦ u_star + t • (-eᵢ) from funext fun t ↦ by
          ext j; simp [γ, sub_eq_add_neg]]
        exact (((hasDerivAt_id' 0).smul_const (-eᵢ)).const_add u_star).congr_deriv (one_smul _ _)
      have hfd : HasFDerivAt Φ (hyperCurvatureForm T η k u_star) (γ 0) := by
        simpa [Φ, η, γ] using hasFDerivAt_hyperCalabiPotential hcos hS k hu₀_dom hu_star_dom
      refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
      simp only [hyperCurvatureForm_apply, Pi.neg_apply, eᵢ, mul_neg]
      rw [Finset.sum_neg_distrib, Finset.sum_eq_single i]
      · dsimp only [η]; simp only [Pi.single_eq_same, mul_one, ← hyperIdealCurvatureU_apply]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    obtain ⟨t, ht_neg, ht_pos⟩ :=
      ((hγ_deriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds (neg_lt_zero.mpr hgt))).and
        self_mem_nhdsWithin).exists
    rw [smul_eq_mul, zero_add, show γ 0 = u_star by simp [γ]] at ht_neg
    have hdiff : Φ (γ t) - Φ u_star < 0 := (mul_neg_iff.mp ht_neg).elim
      (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ absurd h (inv_pos.mpr ht_pos).asymm)
    exact absurd (sub_nonneg.mpr (hminΩ (hγ_mem t ht_pos.le))) hdiff.not_ge
  let U_open : Set (V → ℝ) := {u : V → ℝ | ∀ i : V, u i < -δ}
  have hU_open : IsOpen U_open := by
    rw [show U_open = ⋂ i : V, {u : V → ℝ | u i < -δ} by ext u; simp [U_open]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
  have hloc : IsLocalMin Φ u_star :=
    eventually_nhds_iff.mpr ⟨U_open, fun u hu ↦ hminΩ fun i ↦ (hu i).le, hU_open, hu_star_int⟩
  have hfderiv0 := hloc.hasFDerivAt_eq_zero
    (hasFDerivAt_hyperCalabiPotential hcos hS k hu₀_dom hu_star_dom)
  refine ⟨u_star, hu_star_dom, funext fun i ↦ ?_⟩
  have heval := DFunLike.congr_fun hfderiv0 (Pi.single i (1 : ℝ))
  simp only [hyperCurvatureForm_apply, zero_apply] at heval
  rw [Finset.sum_eq_single i] at heval
  · simp only [Pi.single_eq_same, mul_one] at heval
    exact sub_eq_zero.mp (by simpa only [hyperIdealCurvatureU_apply] using heval)
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hni; exact absurd (Finset.mem_univ i) hni

private lemma exists_u_euclidIdealCurvatureU_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ)
    {k : V → ℝ} (hk : IsEuclidAttainable T Θ k) (d : ℝ) :
    ∃ u ∈ euclidHyperplane V d, euclidIdealCurvatureU T Θ u = k := by
  have : Nonempty V := T.nonempty
  obtain ⟨_, hk_poly⟩ := isEuclidAttainable_iff.mp hk
  have hcos : ∀ e ∈ T.edges, -1 < Real.cos (Θ e) ∧ Real.cos (Θ e) ≤ 1 := fun e he ↦
    ⟨(idealAngleCond_cosine_bounds hΘ e he).1, (idealAngleCond_cosine_bounds hΘ e he).2.le⟩
  have hS := idealAngleCond_isStructCond hΘ
  let η : Sym2 V → ℝ := fun e ↦ Real.cos (Θ e)
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let u₀ : V → ℝ := fun _ ↦ d / (Fintype.card V : ℝ)
  have hu₀_mem : u₀ ∈ euclidHyperplane V d := by
    rw [mem_euclidHyperplane_iff]; simp only [u₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
  let Φ : (V → ℝ) → ℝ := euclidCalabiPotential T η k 0
  have hΦ_conv : ConvexOn ℝ (euclidHyperplane V d) Φ := by
    rw [euclidHyperplane_def]
    exact (strictConvexOn_euclidCalabiPotential_on_hyperplane hcos hS k 0 d).convexOn
  have hΦ_cont : Continuous Φ :=
    (contDiff_euclidCalabiPotential hcos hS k 0 (n := 1)).continuous
  have hH_closed : IsClosed (euclidHyperplane V d) := by
    rw [euclidHyperplane_def]
    exact isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
  have hH_conv : Convex ℝ (euclidHyperplane V d) := fun x hx y hy a b _ _ hab ↦ by
    rw [mem_euclidHyperplane_iff] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx, hy]; linear_combination d * hab
  have hsum_eq_all : ∀ u : V → ℝ, ∑ i : V, (euclidIdealCurvatureU T Θ u i - k i) = 0 := fun u ↦ by
    have hk_sum := (hk_poly Finset.univ Finset.univ_nonempty).2.mpr rfl
    have hK_sum := (euclidSurfaceCurvature_polytope_ineq hΘ u Finset.univ_nonempty).2.mpr rfl
    simp_rw [Finset.sum_sub_distrib, euclidIdealCurvatureU_apply]; linarith
  have hS_bdd : Bornology.IsBounded {u ∈ euclidHyperplane V d | Φ u ≤ Φ u₀} := by
    by_contra hunb
    obtain ⟨w, hw_norm, hray⟩ := exists_unit_ray_le_of_unbounded_sublevel
      hH_closed hH_conv hΦ_conv hΦ_cont.continuousOn hu₀_mem hunb
    have hw_ne : w ≠ 0 := by intro h; simp [h] at hw_norm
    have hw_sum : ∑ i : V, w i = 0 := by
      have h1 := mem_euclidHyperplane_iff.mp (hray 1 zero_le_one).1
      have h0 := mem_euclidHyperplane_iff.mp hu₀_mem
      simp only [Pi.add_apply, one_smul, Finset.sum_add_distrib, h0] at h1; linarith
    let wmax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
    obtain ⟨imax', _, hmax_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    change wmax = w imax' at hmax_eq
    let c : V → ℝ := fun i ↦ wmax - w i
    have hc_nn : ∀ i, 0 ≤ c i := fun i ↦ sub_nonneg.mpr (Finset.le_sup' w (Finset.mem_univ i))
    have hc_imax' : c imax' = 0 := by simp [c, hmax_eq]
    have hc_pos : ∃ i, 0 < c i := by
      by_contra! hall
      have hw_const : ∀ i : V, w i = wmax := fun i ↦ le_antisymm
        (Finset.le_sup' w (Finset.mem_univ i))
        (by linarith [hall i, show c i = wmax - w i from rfl])
      have hsum_eq : (Fintype.card V : ℝ) * wmax = 0 := by
        calc (Fintype.card V : ℝ) * wmax = ∑ _i : V, wmax := by simp [nsmul_eq_mul]
          _ = ∑ i : V, w i := Finset.sum_congr rfl fun i _ ↦ (hw_const i).symm
          _ = 0 := hw_sum
      have hwmax0 := (mul_eq_zero.mp hsum_eq).resolve_left hcard_ne
      exact hw_ne (funext fun i ↦ (hw_const i).trans hwmax0)
    refine ray_layer_cake_contradiction T Θ k (euclidIdealCurvatureU T Θ) Φ u₀ w c
      (fun t ht ↦ (hray t ht).2) (fun t _ ↦ ?_) hc_nn hc_pos (fun A hA hcA hsep ↦ ?_)
    · have hline : HasDerivAt (fun s : ℝ ↦ u₀ + s • w) w t :=
        (((hasDerivAt_id' t).smul_const w).const_add u₀).congr_deriv (one_smul _ _)
      refine ((hasFDerivAt_euclidCalabiPotential hcos hS k 0 (u₀ + t • w)).comp_hasDerivAt t
        hline).congr_deriv ?_
      have hshift : euclidIdealCurvatureU T Θ (u₀ + t • w) =
          euclidIdealCurvatureU T Θ (fun v ↦ u₀ v - t * c v) := by
        rw [show (fun v : V ↦ u₀ v - t * c v) = fun v ↦ (u₀ + t • w) v + (-t * wmax) from
          funext fun v ↦ by simp [c]; ring, euclidIdealCurvatureU_add_const]
      have hconst : ∑ i : V, (euclidIdealCurvatureU T Θ (u₀ + t • w) i - k i) * wmax = 0 := by
        rw [← Finset.sum_mul, hsum_eq_all, zero_mul]
      simp only [euclidCurvatureForm_apply, ← euclidIdealCurvatureU_apply]
      rw [← hshift, ← sub_zero (∑ i : V, (euclidIdealCurvatureU T Θ (u₀ + t • w) i - k i) * w i),
        ← hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [c]; ring
    · have hne : A ≠ Finset.univ := fun huniv ↦ by
        linarith [hcA imax' (huniv ▸ Finset.mem_univ imax'), hc_imax']
      refine ⟨lt_of_le_of_ne (hk_poly A hA).1 ((hk_poly A hA).2.not.mpr hne),
        tendsto_sum_idealCurvatureU_ray T Θ
          (fun f u a ↦ euclidAngle (fun _ ↦ 1) (triEdge (faceVerts f.1 (T.face_card f.1 f.2))
            (fun e ↦ Real.cos (Θ e))) (triVert (faceVerts f.1 (T.face_card f.1 f.2)) u) a)
          (euclidIdealCurvatureU T Θ) (fun u i ↦ by
            rw [euclidIdealCurvatureU_apply, euclidSurfaceCurvature_eq_sum_faces]
            simp only [show ∀ g : Fin 3 ↪ V, triVert g (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ 1 from
              fun g ↦ funext fun _ ↦ rfl]) A u₀ c
          (fun f _ ↦ euclid_face_term_tendsto_zero hΘ f A u₀ hsep)⟩
  obtain ⟨u_star, hu_star_S, hminS⟩ := (Metric.isCompact_of_isClosed_isBounded
    (hH_closed.inter (isClosed_le hΦ_cont continuous_const)) hS_bdd).exists_isMinOn
    ⟨u₀, hu₀_mem, le_rfl⟩ hΦ_cont.continuousOn
  have hminH : IsMinOn Φ (euclidHyperplane V d) u_star := fun u hu ↦
    if hle : Φ u ≤ Φ u₀ then hminS ⟨hu, hle⟩ else le_trans hu_star_S.2 (not_le.mp hle).le
  let v : V → ℝ := fun i ↦ euclidIdealCurvatureU T Θ u_star i - k i
  have hv_sum : ∑ i : V, v i = 0 := hsum_eq_all u_star
  have hline_min : IsLocalMin (fun t : ℝ ↦ Φ (u_star + t • v)) 0 :=
    Eventually.of_forall fun t ↦ by
      change Φ (u_star + 0 • v) ≤ Φ (u_star + t • v)
      rw [zero_smul, add_zero]
      refine hminH (mem_euclidHyperplane_iff.mpr ?_)
      have hsum_v : ∑ i : V, (u_star i + t * v i) = ∑ i : V, u_star i + t * ∑ i : V, v i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum_v, hv_sum, mul_zero, add_zero]
        using mem_euclidHyperplane_iff.mp hu_star_S.1
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ Φ (u_star + t • v)) (∑ i : V, v i ^ 2) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ u_star + s • v) v 0 :=
      (((hasDerivAt_id' 0).smul_const v).const_add u_star).congr_deriv (one_smul _ _)
    have hfd : HasFDerivAt Φ (euclidCurvatureForm T η k u_star) (u_star + (0 : ℝ) • v) := by
      simpa [Φ, η] using hasFDerivAt_euclidCalabiPotential hcos hS k 0 u_star
    refine (hfd.comp_hasDerivAt 0 hline).congr_deriv ?_
    dsimp only [η]
    simp only [euclidCurvatureForm_apply, ← euclidIdealCurvatureU_apply, v, sq]
  have hsq_zero : ∑ i : V, v i ^ 2 = 0 := hline_min.hasDerivAt_eq_zero hline_deriv
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (v i))] at hsq_zero
  exact ⟨u_star, hu_star_S.1, funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    (hsq_zero i (Finset.mem_univ i)))⟩

end Helpers

/-! ### 2. Theorem A (Bobenko--Springborn): Hyperbolic Background Geometry -/

section HyperbolicTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Injectivity of the hyperbolic curvature map `hyperIdealCurvatureU T Θ` on
$\mathbb{R}_-^V = \mathrm{hyperSurfaceUDom}\;V$. -/
theorem hyperIdealCurvatureU_injOn {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    Set.InjOn (hyperIdealCurvatureU T Θ) (hyperSurfaceUDom V) := by
  intro u₁ hu₁ u₂ hu₂ heq
  simp only [hyperIdealCurvatureU_def] at heq
  exact hyperSurfaceCurvature_injective
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ) hu₁ hu₂ heq

/-- Injectivity of the hyperbolic curvature map `hyperIdealCurvature T Θ` on `RadiusDom V`
(Theorem A, part (i)). -/
theorem hyperIdealCurvature_injOn {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    Set.InjOn (hyperIdealCurvature T Θ) (RadiusDom V) := by
  intro r₁ hr₁ r₂ hr₂ heq
  have hr1 : ∀ i, 0 < r₁ i := mem_radiusDom_iff.mp hr₁
  have hr2 : ∀ i, 0 < r₂ i := mem_radiusDom_iff.mp hr₂
  rw [hyperIdealCurvature_def, hyperIdealCurvature_def] at heq
  have hu_eq : hyperSurfaceUOfRadius r₁ = hyperSurfaceUOfRadius r₂ :=
    hyperIdealCurvatureU_injOn hΘ (hyperSurfaceUOfRadius_mem hr1)
      (hyperSurfaceUOfRadius_mem hr2) heq
  have hr := congrArg hyperSurfaceRadiusOfU hu_eq
  rw [hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius hr1,
    hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius hr2] at hr
  exact hr

/-- Every curvature vector in the image of `RadiusDom V` under `hyperIdealCurvature T Θ` is
hyperbolic attainable (Eq. (1.1) and Eq. (1.2)). -/
theorem hyperIdealCurvature_mem_hyperAttainable {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {r : V → ℝ} (hr : r ∈ RadiusDom V) :
    IsHyperAttainable T Θ (hyperIdealCurvature T Θ r) := by
  have hu := hyperSurfaceUOfRadius_mem (mem_radiusDom_iff.mp hr)
  rw [isHyperAttainable_iff]
  refine ⟨fun i ↦ ?_, fun A hA ↦ ?_⟩
  · simpa [hyperIdealCurvature_apply, ← hyperIdealCurvatureU_apply] using
      hyperIdealCurvatureU_lt_two_pi hΘ hu i
  · simpa [hyperIdealCurvature_apply] using hyperSurfaceCurvature_polytope_ineq hΘ hu hA

/-- Existence and uniqueness in logarithmic coordinates for hyperbolic attainable curvatures. -/
theorem existsUnique_u_hyperIdealCurvatureU_eq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsHyperAttainable T Θ k) :
    ∃! u : V → ℝ, u ∈ hyperSurfaceUDom V ∧ hyperIdealCurvatureU T Θ u = k := by
  obtain ⟨u, hu, heq⟩ := exists_u_hyperIdealCurvatureU_eq hΘ hk
  exact ⟨u, ⟨hu, heq⟩, fun u' ⟨hu', heq'⟩ ↦
    hyperIdealCurvatureU_injOn hΘ hu' hu (heq'.trans heq.symm)⟩

/-- Existence and uniqueness in positive radius coordinates for hyperbolic attainable curvatures
(Theorem A, part (i)). -/
theorem existsUnique_radius_hyperIdealCurvature_eq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsHyperAttainable T Θ k) :
    ∃! r : V → ℝ, r ∈ RadiusDom V ∧ hyperIdealCurvature T Θ r = k := by
  obtain ⟨u, ⟨hu, heq⟩, huniq⟩ := existsUnique_u_hyperIdealCurvatureU_eq hΘ hk
  refine ⟨hyperSurfaceRadiusOfU u,
    ⟨mem_radiusDom_iff.mpr fun i ↦ hyperSurfaceRadiusOfU_pos hu i, ?_⟩, ?_⟩
  · simpa [hyperIdealCurvature_def, hyperSurfaceUOfRadius_hyperSurfaceRadiusOfU hu] using heq
  · intro r' ⟨hr', heq'⟩
    have hr'pos := mem_radiusDom_iff.mp hr'
    rw [hyperIdealCurvature_def] at heq'
    have hu' := huniq (hyperSurfaceUOfRadius r') ⟨hyperSurfaceUOfRadius_mem hr'pos, heq'⟩
    calc r' = hyperSurfaceRadiusOfU (hyperSurfaceUOfRadius r') :=
          (hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius hr'pos).symm
      _ = hyperSurfaceRadiusOfU u := congrArg hyperSurfaceRadiusOfU hu'

/-- Every hyperbolic attainable curvature vector is produced by a unique hyperbolic ideal circle
pattern metric via Thurston's construction. -/
theorem existsUnique_producesHyperIdealMetric {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsHyperAttainable T Θ k) :
    ∃! r : V → ℝ, ProducesHyperIdealMetric T Θ k r := by
  simp_rw [producesHyperIdealMetric_iff hΘ]
  exact existsUnique_radius_hyperIdealCurvature_eq hΘ hk

/-- Membership characterization of the image of `hyperIdealCurvature T Θ` on `RadiusDom V`
(Theorem A, part (i)). -/
theorem mem_image_hyperIdealCurvature_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} :
    k ∈ hyperIdealCurvature T Θ '' RadiusDom V ↔ IsHyperAttainable T Θ k := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact hyperIdealCurvature_mem_hyperAttainable hΘ hr
  · intro hk
    obtain ⟨r, ⟨hr, heq⟩, _⟩ := existsUnique_radius_hyperIdealCurvature_eq hΘ hk
    exact ⟨r, hr, heq⟩

/-- Image identity `hyperIdealCurvature T Θ '' RadiusDom V = {k | IsHyperAttainable T Θ k}`
(Theorem A, part (i)). -/
theorem hyperIdealCurvature_image_eq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    hyperIdealCurvature T Θ '' RadiusDom V = {k : V → ℝ | IsHyperAttainable T Θ k} :=
  Set.ext fun _ ↦ mem_image_hyperIdealCurvature_iff hΘ

end HyperbolicTheorem

/-! ### 3. Theorem A (Bobenko--Springborn): Euclidean Background Geometry -/

section EuclideanTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Injectivity up to uniform additive shift of `euclidIdealCurvatureU T Θ` on $\mathbb{R}^V$. -/
theorem euclidIdealCurvatureU_eq_iff_exists_add_const {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) (u₁ u₂ : V → ℝ) :
    euclidIdealCurvatureU T Θ u₁ = euclidIdealCurvatureU T Θ u₂ ↔
      ∃ c : ℝ, u₂ = fun i ↦ u₁ i + c := by
  simp only [euclidIdealCurvatureU_def]
  rw [euclidSurfaceCurvature_eq_iff_exists_add_const
    (fun e he ↦ ⟨(idealAngleCond_cosine_bounds hΘ e he).1,
      (idealAngleCond_cosine_bounds hΘ e he).2.le⟩)
    (idealAngleCond_isStructCond hΘ)]
  constructor
  · rintro ⟨c, hc⟩; exact ⟨-c, funext fun i ↦ by linarith [congrFun hc i]⟩
  · rintro ⟨c, hc⟩; exact ⟨-c, funext fun i ↦ by linarith [congrFun hc i]⟩

/-- Injectivity up to positive scaling of `euclidIdealCurvature T Θ` on `RadiusDom V`
(Theorem A, part (ii)). -/
theorem euclidIdealCurvature_eq_iff_exists_pos_smul {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {r₁ r₂ : V → ℝ} (hr₁ : r₁ ∈ RadiusDom V)
    (hr₂ : r₂ ∈ RadiusDom V) :
    euclidIdealCurvature T Θ r₁ = euclidIdealCurvature T Θ r₂ ↔
      ∃ c : ℝ, 0 < c ∧ r₂ = fun i ↦ c * r₁ i := by
  have hr1 := mem_radiusDom_iff.mp hr₁
  have hr2 := mem_radiusDom_iff.mp hr₂
  simp only [euclidIdealCurvature_def]
  rw [euclidIdealCurvatureU_eq_iff_exists_add_const hΘ]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨Real.exp c, Real.exp_pos c, funext fun i ↦ ?_⟩
    have hi := congrFun hc i
    simp only [euclidSurfaceUOfRadius_apply] at hi
    rw [← Real.exp_log (hr2 i), hi, Real.exp_add, Real.exp_log (hr1 i), mul_comm]
  · rintro ⟨c, hc, hr_eq⟩
    refine ⟨Real.log c, funext fun i ↦ ?_⟩
    simp only [euclidSurfaceUOfRadius_apply, hr_eq]
    rw [Real.log_mul hc.ne' (hr1 i).ne', add_comm]

/-- Injectivity of `euclidIdealCurvatureU T Θ` on each constant-sum hyperplane
`euclidHyperplane V d`. -/
theorem euclidIdealCurvatureU_injOn_hyperplane {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (d : ℝ) :
    Set.InjOn (euclidIdealCurvatureU T Θ) (euclidHyperplane V d) := by
  intro u₁ hu₁ u₂ hu₂ heq
  obtain ⟨c, rfl⟩ := (euclidIdealCurvatureU_eq_iff_exists_add_const hΘ u₁ u₂).mp heq
  have hsum1 := mem_euclidHyperplane_iff.mp hu₁
  have hsum2 := mem_euclidHyperplane_iff.mp hu₂
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hsum1] at hsum2
  have := T.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc0 : c = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hcard_ne
  ext i; simp [hc0]

/-- Every curvature vector in the image of `RadiusDom V` under `euclidIdealCurvature T Θ` is
Euclidean attainable (Eq. (1.1) and Eq. (1.3)). -/
theorem euclidIdealCurvature_mem_euclidAttainable {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {r : V → ℝ} (_hr : r ∈ RadiusDom V) :
    IsEuclidAttainable T Θ (euclidIdealCurvature T Θ r) := by
  rw [isEuclidAttainable_iff]
  refine ⟨fun i ↦ ?_, fun A hA ↦ ?_⟩
  · simpa [euclidIdealCurvature_apply, ← euclidIdealCurvatureU_apply] using
      euclidIdealCurvatureU_lt_two_pi hΘ (euclidSurfaceUOfRadius r) i
  · simpa [euclidIdealCurvature_apply] using
      euclidSurfaceCurvature_polytope_ineq hΘ (euclidSurfaceUOfRadius r) hA

/-- Existence and uniqueness on every constant-sum hyperplane `euclidHyperplane V d` for
Euclidean attainable curvatures. -/
theorem existsUnique_u_euclidIdealCurvatureU_eq_on_hyperplane {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsEuclidAttainable T Θ k)
    (d : ℝ) :
    ∃! u : V → ℝ, u ∈ euclidHyperplane V d ∧ euclidIdealCurvatureU T Θ u = k := by
  obtain ⟨u, hu, heq⟩ := exists_u_euclidIdealCurvatureU_eq hΘ hk d
  exact ⟨u, ⟨hu, heq⟩, fun u' ⟨hu', heq'⟩ ↦
    euclidIdealCurvatureU_injOn_hyperplane hΘ d hu' hu (heq'.trans heq.symm)⟩

/-- Existence of a positive radius vector realizing any Euclidean attainable curvature vector
(Theorem A, part (ii)). -/
theorem exists_radius_euclidIdealCurvature_eq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsEuclidAttainable T Θ k) :
    ∃ r ∈ RadiusDom V, euclidIdealCurvature T Θ r = k := by
  obtain ⟨u, _, heq⟩ := exists_u_euclidIdealCurvatureU_eq hΘ hk 0
  refine ⟨euclidSurfaceRadiusOfU u, mem_radiusDom_iff.mpr fun i ↦ euclidSurfaceRadiusOfU_pos u i,
    ?_⟩
  simpa [euclidIdealCurvature_def] using heq

/-- Existence and uniqueness of a positive radius vector with prescribed log-sum realizing any
Euclidean attainable curvature vector. -/
theorem existsUnique_radius_euclidIdealCurvature_eq_of_sum_log_eq {T : TriangulatedSurface V}
    {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsEuclidAttainable T Θ k)
    (d : ℝ) :
    ∃! r : V → ℝ, r ∈ RadiusDom V ∧ (∑ i : V, Real.log (r i) = d) ∧
      euclidIdealCurvature T Θ r = k := by
  obtain ⟨u, ⟨hu, heq⟩, huniq⟩ := existsUnique_u_euclidIdealCurvatureU_eq_on_hyperplane hΘ hk d
  refine ⟨euclidSurfaceRadiusOfU u,
    ⟨mem_radiusDom_iff.mpr fun i ↦ euclidSurfaceRadiusOfU_pos u i, ?_, ?_⟩, ?_⟩
  · simpa [euclidSurfaceRadiusOfU_apply, Real.log_exp] using mem_euclidHyperplane_iff.mp hu
  · simpa [euclidIdealCurvature_def] using heq
  · intro r' ⟨hr', hsum', heq'⟩
    rw [euclidIdealCurvature_def] at heq'
    have hu' := huniq (euclidSurfaceUOfRadius r') ⟨mem_euclidHyperplane_iff.mpr hsum', heq'⟩
    calc r' = euclidSurfaceRadiusOfU (euclidSurfaceUOfRadius r') :=
          (euclidSurfaceRadiusOfU_euclidSurfaceUOfRadius (mem_radiusDom_iff.mp hr')).symm
      _ = euclidSurfaceRadiusOfU u := congrArg euclidSurfaceRadiusOfU hu'

/-- Every Euclidean attainable curvature vector is produced by a Euclidean ideal circle pattern
metric via Thurston's construction. -/
theorem exists_producesEuclidIdealMetric {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} (hk : IsEuclidAttainable T Θ k) :
    ∃ r : V → ℝ, ProducesEuclidIdealMetric T Θ k r := by
  obtain ⟨r, hr, heq⟩ := exists_radius_euclidIdealCurvature_eq hΘ hk
  exact ⟨r, (producesEuclidIdealMetric_iff hΘ).mpr ⟨hr, heq⟩⟩

/-- Membership characterization of the image of `euclidIdealCurvature T Θ` on `RadiusDom V`
(Theorem A, part (ii)). -/
theorem mem_image_euclidIdealCurvature_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {k : V → ℝ} :
    k ∈ euclidIdealCurvature T Θ '' RadiusDom V ↔ IsEuclidAttainable T Θ k := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact euclidIdealCurvature_mem_euclidAttainable hΘ hr
  · intro hk
    obtain ⟨r, hr, heq⟩ := exists_radius_euclidIdealCurvature_eq hΘ hk
    exact ⟨r, hr, heq⟩

/-- Image identity `euclidIdealCurvature T Θ '' RadiusDom V = {k | IsEuclidAttainable T Θ k}`
(Theorem A, part (ii)). -/
theorem euclidIdealCurvature_image_eq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    euclidIdealCurvature T Θ '' RadiusDom V = {k : V → ℝ | IsEuclidAttainable T Θ k} :=
  Set.ext fun _ ↦ mem_image_euclidIdealCurvature_iff hΘ

end EuclideanTheorem

/-! ### 4. Combined Theorem A (Bobenko--Springborn) -/

section CombinedTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem A (Bobenko--Springborn)**: Under condition $\mathbf{(C1)}$ (`IsIdealAngleCond T Θ`):
1. In hyperbolic background geometry, `hyperIdealCurvature T Θ` is injective on `RadiusDom V`
   with image `{k : V → ℝ | IsHyperAttainable T Θ k}`.
2. In Euclidean background geometry, `euclidIdealCurvature T Θ` is injective up to positive
   scaling on `RadiusDom V` with image `{k : V → ℝ | IsEuclidAttainable T Θ k}`. -/
theorem bobenko_springborn {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    (Set.InjOn (hyperIdealCurvature T Θ) (RadiusDom V) ∧
      hyperIdealCurvature T Θ '' RadiusDom V = {k : V → ℝ | IsHyperAttainable T Θ k}) ∧
    ((∀ r₁ ∈ RadiusDom V, ∀ r₂ ∈ RadiusDom V,
        euclidIdealCurvature T Θ r₁ = euclidIdealCurvature T Θ r₂ ↔
          ∃ c : ℝ, 0 < c ∧ r₂ = fun i ↦ c * r₁ i) ∧
      euclidIdealCurvature T Θ '' RadiusDom V = {k : V → ℝ | IsEuclidAttainable T Θ k}) :=
  ⟨⟨hyperIdealCurvature_injOn hΘ, hyperIdealCurvature_image_eq hΘ⟩,
   ⟨fun _ hr₁ _ hr₂ ↦ euclidIdealCurvature_eq_iff_exists_pos_smul hΘ hr₁ hr₂,
    euclidIdealCurvature_image_eq hΘ⟩⟩

end CombinedTheorem

end Papers.arxiv_2501_01678
