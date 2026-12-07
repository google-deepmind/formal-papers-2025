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

import Papers.arxiv_2501_04781.ApproxProjection

/-!
# Uniform Prox-Regularity: Projections and Hypomonotonicity

Formalization of the first three equivalences in Proposition 2.2 of
Garrido–Lioi–Vilches (`arXiv:2501.04781`) in a complete real Hilbert space `H`:

1. **Unique nearest-point projection on `enlargement ρ S`**:
   `IsUniformlyProxRegular.existsUnique_mem_metricProjSet` and
   `IsUniformlyProxRegular.sub_nearestPointProj_mem_proximalNormalCone`.
2. **Lipschitz continuity of `Metric.nearestPointProj S` on `scaledEnlargement γ ρ S`
   (Prop. 2.2(b))**:
   `IsUniformlyProxRegular.lipschitzOnWith_nearestPointProj` and
   `isUniformlyProxRegular_iff_proj_lipschitz`.
3. **`(1 / ρ)`-hypomonotonicity of `N^P(S; ·) ∩ 𝔹` (Prop. 2.2(c))**:
   `isUniformlyProxRegular_iff_hypomonotone`.

## Main declarations

- `Papers.arxiv_2501_04781.IsUniformlyProxRegular.existsUnique_mem_metricProjSet`
- `Papers.arxiv_2501_04781.IsUniformlyProxRegular.sub_nearestPointProj_mem_proximalNormalCone`
- `Papers.arxiv_2501_04781.IsUniformlyProxRegular.lipschitzOnWith_nearestPointProj`
- `Papers.arxiv_2501_04781.isUniformlyProxRegular_iff_proj_lipschitz`
- `Papers.arxiv_2501_04781.isUniformlyProxRegular_iff_hypomonotone`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Proposition 2.2, assertions (a), (b), and (c).

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

section ProxRegularProjAndHypomonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma nonempty_of_mem_enlargement {ρ : ℝ≥0∞} {S : Set H} {u : H}
    (hu : u ∈ enlargement ρ S) : S.Nonempty := by
  by_contra hS
  rw [Set.not_nonempty_iff_eq_empty] at hS
  rw [mem_enlargement_iff, hS, Metric.infEDist_empty] at hu
  exact not_top_lt hu

omit [InnerProductSpace ℝ H] in
private lemma exists_lt_infDist_of_mem_enlargement {ρ : ℝ≥0∞} (hρ : 0 < ρ) {S : Set H} {u : H}
    (hu : u ∈ enlargement ρ S) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ρ ∧ Metric.infDist u S < r := by
  rcases eq_top_or_lt_top ρ with rfl | hρ_top
  · refine ⟨Metric.infDist u S + 1,
      add_pos_of_nonneg_of_pos Metric.infDist_nonneg zero_lt_one, le_top, lt_add_one _⟩
  · have hr_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top.ne
    have hof : ENNReal.ofReal ρ.toReal = ρ := ENNReal.ofReal_toReal hρ_top.ne
    refine ⟨ρ.toReal, hr_pos, hof.le, ?_⟩
    rw [← hof] at hu
    exact (mem_enlargement_ofReal_iff (nonempty_of_mem_enlargement hu) hr_pos).mp hu

private lemma sub_mem_proximalNormalCone_of_mem_metricProjSet {S : Set H} {x p : H}
    (hp : p ∈ Metric.metricProjSet S x) : x - p ∈ proximalNormalCone S p := by
  obtain ⟨hpS, hinner⟩ := Metric.mem_metricProjSet_iff_inner_le_norm_sq.mp hp
  rw [mem_proximalNormalCone_iff]
  refine ⟨hpS, 1 / 2, by norm_num, 1, zero_lt_one, fun q ⟨hqS, _⟩ ↦ ?_⟩
  linarith [hinner q hqS]

private lemma mem_metricProjSet_of_proximalNormalCone {S : Set H} {x v : H} (hx : x ∈ S)
    (hv : v ∈ proximalNormalCone S x) (hv_norm : ‖v‖ ≤ 1) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      x + t • v ∈ Metric.ball x t₀ ∧ Metric.metricProjSet S (x + t • v) = {x} := by
  obtain ⟨_, σ, hσ, η, hη, hbound⟩ := mem_proximalNormalCone_iff.mp hv
  refine ⟨min (η / 2) (1 / (2 * σ + 1)), by positivity, fun t ⟨ht_pos, ht_lt⟩ ↦ ?_⟩
  have ht_eta : t < η / 2 := lt_of_lt_of_le ht_lt (min_le_left _ _)
  have ht_sig : t < 1 / (2 * σ + 1) := lt_of_lt_of_le ht_lt (min_le_right _ _)
  have h2st : 2 * σ * t < 1 := by
    have hmul : t * (2 * σ + 1) < (1 / (2 * σ + 1)) * (2 * σ + 1) :=
      mul_lt_mul_of_pos_right ht_sig (by positivity)
    rw [one_div_mul_cancel (by positivity)] at hmul
    nlinarith
  have htv_le : t * ‖v‖ ≤ t :=
    (mul_le_mul_of_nonneg_left hv_norm ht_pos.le).trans_eq (mul_one t)
  refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    linarith
  · ext y
    rw [Set.mem_singleton_iff, Metric.mem_metricProjSet_iff_norm]
    refine ⟨fun ⟨hyS, hy_min⟩ ↦ ?_, fun hy_eq ↦ ?_⟩
    · by_contra hyx
      have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hx_le := hy_min x hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hx_le
      by_cases hy_ball : y ∈ Metric.ball x η
      · have hb := hbound y ⟨hyS, hy_ball⟩
        have hsq_id : ‖(x + t • v) - y‖ ^ 2 =
            ‖y - x‖ ^ 2 - 2 * t * ⟪v, y - x⟫ + t ^ 2 * ‖v‖ ^ 2 := by
          have hrew : (x + t • v) - y = t • v - (y - x) := by abel
          rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
            real_inner_smul_left]
          ring
        have hsq_le : ‖(x + t • v) - y‖ ^ 2 ≤ (t * ‖v‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hx_le
        have hpos_term : 0 < (1 - 2 * σ * t) * ‖y - x‖ ^ 2 :=
          mul_pos (by linarith) (sq_pos_of_pos hyx_pos)
        have : 2 * t * ⟪v, y - x⟫ ≤ 2 * σ * t * ‖y - x‖ ^ 2 := by
          have : 2 * t * ⟪v, y - x⟫ ≤ 2 * t * (σ * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          linarith
        linarith
      · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy_ball
        have htri : ‖y - x‖ ≤ ‖(x + t • v) - y‖ + ‖t • v‖ := by
          have hrew : y - x = t • v - ((x + t • v) - y) := by abel
          rw [hrew]
          exact (norm_sub_le (t • v) ((x + t • v) - y)).trans_eq (add_comm _ _)
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
        linarith
    · rw [hy_eq]
      refine ⟨hx, fun q hqS ↦ ?_⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      by_cases hq_ball : q ∈ Metric.ball x η
      · have hb := hbound q ⟨hqS, hq_ball⟩
        have hsq_id : ‖(x + t • v) - q‖ ^ 2 =
            ‖q - x‖ ^ 2 - 2 * t * ⟪v, q - x⟫ + t ^ 2 * ‖v‖ ^ 2 := by
          have hrew : (x + t • v) - q = t • v - (q - x) := by abel
          rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
            real_inner_smul_left]
          ring
        have hnonneg_term : 0 ≤ (1 - 2 * σ * t) * ‖q - x‖ ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg _)
        have : 2 * t * ⟪v, q - x⟫ ≤ 2 * σ * t * ‖q - x‖ ^ 2 := by
          have : 2 * t * ⟪v, q - x⟫ ≤ 2 * t * (σ * ‖q - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          linarith
        have hsq_ge : (t * ‖v‖) ^ 2 ≤ ‖(x + t • v) - q‖ ^ 2 := by linarith
        exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_ge
      · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hq_ball
        have htri : ‖q - x‖ ≤ ‖(x + t • v) - q‖ + ‖t • v‖ := by
          have hrew : q - x = t • v - ((x + t • v) - q) := by abel
          rw [hrew]
          exact (norm_sub_le (t • v) ((x + t • v) - q)).trans_eq (add_comm _ _)
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htri
        linarith

/-- On `enlargement ρ S` (`0 < ρ`), every `ρ`-uniformly prox-regular set in a complete Hilbert
space admits a unique nearest-point projection. -/
theorem IsUniformlyProxRegular.existsUnique_mem_metricProjSet [CompleteSpace H]
    {ρ : ℝ≥0∞} {S : Set H} (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ)
    {u : H} (hu : u ∈ enlargement ρ S) :
    ∃! z, z ∈ Metric.metricProjSet S u := by
  have hS_ne : S.Nonempty := nonempty_of_mem_enlargement hu
  obtain ⟨r, hr_pos, hr_le, hd_lt⟩ := exists_lt_infDist_of_mem_enlargement hρ hu
  have huniq : ∀ z₁ ∈ Metric.metricProjSet S u, ∀ z₂ ∈ Metric.metricProjSet S u, z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂
    obtain ⟨hz₁S, hd₁⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hz₁
    obtain ⟨hz₂S, hd₂⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hz₂
    rw [dist_eq_norm] at hd₁ hd₂
    have hn₁ := sub_mem_proximalNormalCone_of_mem_metricProjSet hz₁
    have hn₂ := sub_mem_proximalNormalCone_of_mem_metricProjSet hz₂
    have h1 := hS.2 z₁ hz₁S (u - z₁) hn₁ z₂ hz₂S r hr_pos hr_le
    have h2 := hS.2 z₂ hz₂S (u - z₂) hn₂ z₁ hz₁S r hr_pos hr_le
    rw [hd₁] at h1
    rw [hd₂, norm_sub_rev z₁ z₂] at h2
    have hsum : ⟪(u - z₁) - (u - z₂), z₂ - z₁⟫ ≤ (Metric.infDist u S / r) * ‖z₂ - z₁‖ ^ 2 := by
      have hid : ⟪(u - z₁) - (u - z₂), z₂ - z₁⟫ = ⟪u - z₁, z₂ - z₁⟫ + ⟪u - z₂, z₁ - z₂⟫ := by
        have : z₁ - z₂ = -(z₂ - z₁) := by abel
        rw [this, inner_neg_right, inner_sub_left]
        ring
      rw [hid]
      have hdiv : (Metric.infDist u S / (2 * r)) * ‖z₂ - z₁‖ ^ 2 +
          (Metric.infDist u S / (2 * r)) * ‖z₂ - z₁‖ ^ 2 =
          (Metric.infDist u S / r) * ‖z₂ - z₁‖ ^ 2 := by ring
      linarith
    have hdiff : (u - z₁) - (u - z₂) = z₂ - z₁ := by abel
    rw [hdiff, real_inner_self_eq_norm_sq] at hsum
    by_contra hne
    have hpos_sq : 0 < ‖z₂ - z₁‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    have hlt_one : Metric.infDist u S / r < 1 := (div_lt_one hr_pos).mpr hd_lt
    have hmul : (Metric.infDist u S / r) * ‖z₂ - z₁‖ ^ 2 < 1 * ‖z₂ - z₁‖ ^ 2 :=
      mul_lt_mul_of_pos_right hlt_one hpos_sq
    linarith
  have hθ_lt : Metric.infDist u S / r < 1 := (div_lt_one hr_pos).mpr hd_lt
  set θ : ℝ := (Metric.infDist u S / r + 1) / 2
  have hθ_lt_one : θ < 1 := by dsimp [θ]; linarith
  have hθ_gap : 0 < 1 - θ := by linarith
  have hex_seq : ∀ k : ℕ, ∃ v ∈ S, ∃ w : H,
      ‖u - v‖ ^ 2 < Metric.infDist u S ^ 2 + 2 / ((k : ℝ) + 1) ^ 2 ∧
      ‖w‖ ≤ Real.sqrt (2 / ((k : ℝ) + 1) ^ 3) ∧
      (u - v) - w ∈ proximalNormalCone S v := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hδk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hτk : (0 : ℝ) < 1 / ((k : ℝ) + 1) ^ 2 := by positivity
    obtain ⟨y₀, hy₀⟩ := approxProj_nonempty hS_ne hτk u
    rw [mem_approxProj_iff] at hy₀
    obtain ⟨v, hvS, y, _, _, hsum_sq, htsum_bound, hnorm_cone⟩ :=
      hilbert_borweinPreiss_variational hS_ne hS.1 u y₀ hy₀.1 hδk hτk
    have hsum_nonneg : 0 ≤ ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * (1 / ((k : ℝ) + 1)) * ‖v - y i‖ ^ 2 :=
      tsum_nonneg fun _ ↦ by positivity
    have hd_le : Metric.infDist u S ^ 2 ≤ ‖u - v‖ ^ 2 := by
      have h1 : Metric.infDist u S ≤ ‖u - v‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hvS
      exact (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr h1
    have h2tau : 2 * (1 / ((k : ℝ) + 1) ^ 2) = 2 / ((k : ℝ) + 1) ^ 2 := by ring
    have htsum_le : ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * (1 / ((k : ℝ) + 1)) * ‖v - y i‖ ^ 2 ≤
        2 / ((k : ℝ) + 1) ^ 2 := by linarith [hy₀.2, h2tau]
    have hw_bound := tsum_weighted_norm_le hδk (by positivity) hsum_sq htsum_le
    have hprod_eq : (1 / ((k : ℝ) + 1)) * (2 / ((k : ℝ) + 1) ^ 2) = 2 / ((k : ℝ) + 1) ^ 3 := by
      field_simp [hk_pos.ne']
    rw [hprod_eq] at hw_bound
    exact ⟨v, hvS, _, by linarith [hy₀.2, h2tau], hw_bound, hnorm_cone⟩
  choose v hvS w hv_lt hw_le hnorm_cone using hex_seq
  have hv_norm_tend : Tendsto (fun k ↦ ‖u - v k‖) atTop (𝓝 (Metric.infDist u S)) := by
    have hsq_tend : Tendsto (fun k ↦ ‖u - v k‖ ^ 2) atTop (𝓝 (Metric.infDist u S ^ 2)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k ↦ ?_)
        (fun k ↦ (hv_lt k).le)
      · have h0 : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact tendsto_const_nhds.div_atTop h1
        simpa using tendsto_const_nhds.add h0
      · have h1 : Metric.infDist u S ≤ ‖u - v k‖ := by
          rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (hvS k)
        exact (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr h1
    have hrt := hsq_tend.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq Metric.infDist_nonneg] using hrt
  have hw_tend : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ norm_nonneg _)
      hw_le
    have h0 : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 1) ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop h1
    simpa using h0.sqrt
  have hratio_tend :
      Tendsto (fun k ↦ ‖(u - v k) - w k‖ / r) atTop (𝓝 (Metric.infDist u S / r)) := by
    refine Tendsto.div_const ?_ r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hv_norm_tend.sub hw_tend) (by simpa using hv_norm_tend.add hw_tend)
      (fun k ↦ norm_sub_norm_le _ _) (fun k ↦ norm_sub_le _ _)
  have hev_theta : ∀ᶠ k in atTop, ‖(u - v k) - w k‖ / r ≤ θ :=
    hratio_tend.eventually (ge_mem_nhds (by dsimp [θ]; linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_theta
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hw_ev := hw_tend.eventually (gt_mem_nhds (mul_pos (half_pos hε) hθ_gap))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hw_ev
    refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hS.2 (v m) (hvS m) ((u - v m) - w m) (hnorm_cone m) (v n) (hvS n) r hr_pos hr_le
    have h2 := hS.2 (v n) (hvS n) ((u - v n) - w n) (hnorm_cone n) (v m) (hvS m) r hr_pos hr_le
    rw [norm_sub_rev (v m) (v n)] at h2
    have hsum_in : ⟪((u - v m) - w m) - ((u - v n) - w n), v n - v m⟫ ≤
        ((‖(u - v m) - w m‖ / r + ‖(u - v n) - w n‖ / r) / 2) * ‖v n - v m‖ ^ 2 := by
      have hid : ⟪((u - v m) - w m) - ((u - v n) - w n), v n - v m⟫ =
          ⟪(u - v m) - w m, v n - v m⟫ + ⟪(u - v n) - w n, v m - v n⟫ := by
        have : v m - v n = -(v n - v m) := by abel
        rw [this, inner_neg_right, inner_sub_left]
        ring
      rw [hid]
      have hdiv : (‖(u - v m) - w m‖ / (2 * r)) * ‖v n - v m‖ ^ 2 +
          (‖(u - v n) - w n‖ / (2 * r)) * ‖v n - v m‖ ^ 2 =
          ((‖(u - v m) - w m‖ / r + ‖(u - v n) - w n‖ / r) / 2) * ‖v n - v m‖ ^ 2 := by ring
      linarith
    have hrew : ((u - v m) - w m) - ((u - v n) - w n) = (v n - v m) - (w m - w n) := by abel
    rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq] at hsum_in
    have hwm_le := hN₀ m ((le_max_left _ _).trans hm)
    have hwn_le := hN₀ n ((le_max_left _ _).trans hn)
    have hquad_le : ((‖(u - v m) - w m‖ / r + ‖(u - v n) - w n‖ / r) / 2) * ‖v n - v m‖ ^ 2 ≤
        θ * ‖v n - v m‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hw_cs : ⟪w m - w n, v n - v m⟫ ≤ (‖w m‖ + ‖w n‖) * ‖v n - v m‖ :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
    have hnorm_sq_le : (1 - θ) * ‖v n - v m‖ ^ 2 ≤ (‖w m‖ + ‖w n‖) * ‖v n - v m‖ := by
      linarith
    by_cases hmn : v m = v n
    · simp [hmn, hε]
    · have hpos_d : 0 < ‖v n - v m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hmn))
      have hlin : (1 - θ) * ‖v n - v m‖ ≤ ‖w m‖ + ‖w n‖ := by
        have hmul : ‖v n - v m‖ * ((1 - θ) * ‖v n - v m‖) ≤ ‖v n - v m‖ * (‖w m‖ + ‖w n‖) := by
          linarith [show ‖v n - v m‖ * ((1 - θ) * ‖v n - v m‖) = (1 - θ) * ‖v n - v m‖ ^ 2 by ring]
        exact le_of_mul_le_mul_left hmul hpos_d
      have hwm_lt := hN₁ m ((le_max_right _ _).trans hm)
      have hwn_lt := hN₁ n ((le_max_right _ _).trans hn)
      rw [norm_sub_rev]
      have hmul_lt : (1 - θ) * ‖v n - v m‖ < (1 - θ) * ε := by linarith
      exact lt_of_mul_lt_mul_left hmul_lt hθ_gap.le
  obtain ⟨z, hz_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzS : z ∈ S := hS.1.mem_of_tendsto hz_tend (Eventually.of_forall hvS)
  have hz_dist : dist u z = Metric.infDist u S := by
    have hcont : Tendsto (fun k ↦ ‖u - v k‖) atTop (𝓝 ‖u - z‖) :=
      ((continuous_const.sub continuous_id).norm.tendsto z).comp hz_tend
    rw [dist_eq_norm]
    exact tendsto_nhds_unique hcont hv_norm_tend
  have hz_proj : z ∈ Metric.metricProjSet S u :=
    Metric.mem_metricProjSet_iff_dist_eq_infDist.mpr ⟨hzS, hz_dist⟩
  exact ⟨z, hz_proj, fun y hy ↦ huniq y hy z hz_proj⟩

/-- On `enlargement ρ S` (`0 < ρ`), `u - Metric.nearestPointProj S u` belongs to
`proximalNormalCone S (Metric.nearestPointProj S u)`. -/
theorem IsUniformlyProxRegular.sub_nearestPointProj_mem_proximalNormalCone [CompleteSpace H]
    {ρ : ℝ≥0∞} {S : Set H} (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ)
    {u : H} (hu : u ∈ enlargement ρ S) :
    u - Metric.nearestPointProj S u ∈ proximalNormalCone S (Metric.nearestPointProj S u) := by
  obtain ⟨z, hz, _⟩ := hS.existsUnique_mem_metricProjSet hρ hu
  exact sub_mem_proximalNormalCone_of_mem_metricProjSet
    (Metric.nearestPointProj_mem_metricProjSet ⟨z, hz⟩)

/-- Proposition 2.2 ((a) ⇒ (b)): for a `ρ`-uniformly prox-regular set `S` (`0 < ρ`) and
`γ ∈ (0, 1)`, `Metric.nearestPointProj S` is `(1 - γ)⁻¹`-Lipschitz on `scaledEnlargement γ ρ S`. -/
theorem IsUniformlyProxRegular.lipschitzOnWith_nearestPointProj [CompleteSpace H]
    {ρ : ℝ≥0∞} {S : Set H} (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    LipschitzOnWith (Real.toNNReal ((1 - γ)⁻¹)) (Metric.nearestPointProj S)
      (scaledEnlargement γ ρ S) := by
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u₁ hu₁ u₂ hu₂
  have hsub := scaledEnlargement_subset_enlargement S hγ.2 hρ
  obtain ⟨z₁, hz₁, _⟩ := hS.existsUnique_mem_metricProjSet hρ (hsub hu₁)
  obtain ⟨z₂, hz₂, _⟩ := hS.existsUnique_mem_metricProjSet hρ (hsub hu₂)
  set p₁ := Metric.nearestPointProj S u₁
  set p₂ := Metric.nearestPointProj S u₂
  have hp₁ : p₁ ∈ Metric.metricProjSet S u₁ := Metric.nearestPointProj_mem_metricProjSet ⟨z₁, hz₁⟩
  have hp₂ : p₂ ∈ Metric.metricProjSet S u₂ := Metric.nearestPointProj_mem_metricProjSet ⟨z₂, hz₂⟩
  obtain ⟨hp₁S, hd₁⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp₁
  obtain ⟨hp₂S, hd₂⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp₂
  simp only [dist_eq_norm] at hd₁ hd₂ ⊢
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h1γ_pos.le)]
  by_cases hp_eq : p₁ = p₂
  · rw [hp_eq, sub_self, norm_zero]
    positivity
  have hp_pos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_eq)
  have h_for_r : ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ ρ →
      ‖p₁ - p₂‖ ^ 2 ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ +
        ((Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * r)) * ‖p₁ - p₂‖ ^ 2 := by
    intro r hr hr_le
    have h1 := hS.2 p₁ hp₁S (u₁ - p₁) (sub_mem_proximalNormalCone_of_mem_metricProjSet hp₁)
      p₂ hp₂S r hr hr_le
    have h2 := hS.2 p₂ hp₂S (u₂ - p₂) (sub_mem_proximalNormalCone_of_mem_metricProjSet hp₂)
      p₁ hp₁S r hr hr_le
    rw [hd₁, norm_sub_rev p₂ p₁] at h1
    rw [hd₂] at h2
    have hid : ⟪(u₁ - p₁) - (u₂ - p₂), p₂ - p₁⟫ = ⟪u₁ - p₁, p₂ - p₁⟫ + ⟪u₂ - p₂, p₁ - p₂⟫ := by
      have : p₁ - p₂ = -(p₂ - p₁) := by abel
      rw [this, inner_neg_right, inner_sub_left]
      ring
    have hrew : ⟪(u₁ - p₁) - (u₂ - p₂), p₂ - p₁⟫ =
        ⟪u₁ - u₂, p₂ - p₁⟫ + ‖p₁ - p₂‖ ^ 2 := by
      have : (u₁ - p₁) - (u₂ - p₂) = (u₁ - u₂) - (p₁ - p₂) := by abel
      have hneg : p₂ - p₁ = -(p₁ - p₂) := by abel
      rw [this, inner_sub_left, hneg, inner_neg_right (p₁ - p₂) (p₁ - p₂),
        real_inner_self_eq_norm_sq]
      ring
    have hcs : -⟪u₁ - u₂, p₂ - p₁⟫ ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ := by
      have : -⟪u₁ - u₂, p₂ - p₁⟫ = ⟪u₁ - u₂, p₁ - p₂⟫ := by
        have : p₂ - p₁ = -(p₁ - p₂) := by abel
        rw [this, inner_neg_right, neg_neg]
      rw [this]
      exact real_inner_le_norm _ _
    linarith [show ((Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * r)) * ‖p₁ - p₂‖ ^ 2 =
      (Metric.infDist u₁ S / (2 * r)) * ‖p₁ - p₂‖ ^ 2 +
        (Metric.infDist u₂ S / (2 * r)) * ‖p₁ - p₂‖ ^ 2 by ring]
  have hgamma_quad : (1 - γ) * ‖p₁ - p₂‖ ^ 2 ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ := by
    rcases eq_top_or_lt_top ρ with rfl | hρ_top
    · set r : ℝ := max 1 ((Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * γ))
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h1 := h_for_r r hr_pos le_top
      have h2γ_pos : 0 < 2 * γ := mul_pos two_pos hγ.1
      have hdiv_le : (Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * r) ≤ γ := by
        have hr_ge : (Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * γ) ≤ r := le_max_right _ _
        have hmul : Metric.infDist u₁ S + Metric.infDist u₂ S ≤ 2 * γ * r := by
          have hd : ((Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * γ)) * (2 * γ) =
              Metric.infDist u₁ S + Metric.infDist u₂ S :=
            div_mul_cancel₀ _ h2γ_pos.ne'
          have h2γ := mul_le_mul_of_nonneg_right hr_ge h2γ_pos.le
          linarith [show r * (2 * γ) = 2 * γ * r by ring]
        rw [div_le_iff₀ (by positivity)]
        linarith [show γ * (2 * r) = 2 * γ * r by ring]
      have hmul_sq : ((Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * r)) * ‖p₁ - p₂‖ ^ 2 ≤
          γ * ‖p₁ - p₂‖ ^ 2 := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
      linarith
    · have hr_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top.ne
      have hof : ENNReal.ofReal ρ.toReal = ρ := ENNReal.ofReal_toReal hρ_top.ne
      have h1 := h_for_r ρ.toReal hr_pos hof.le
      rw [← hof] at hu₁ hu₂
      have hd₁_lt := (mem_scaledEnlargement_ofReal_iff ⟨p₁, hp₁S⟩ hγ.1 hr_pos).mp hu₁
      have hd₂_lt := (mem_scaledEnlargement_ofReal_iff ⟨p₂, hp₂S⟩ hγ.1 hr_pos).mp hu₂
      have hdiv_le : (Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * ρ.toReal) ≤ γ := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show γ * (2 * ρ.toReal) = 2 * (γ * ρ.toReal) by ring]
      have hmul_sq : ((Metric.infDist u₁ S + Metric.infDist u₂ S) / (2 * ρ.toReal)) *
          ‖p₁ - p₂‖ ^ 2 ≤ γ * ‖p₁ - p₂‖ ^ 2 := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
      linarith
  have hlin : (1 - γ) * ‖p₁ - p₂‖ ≤ ‖u₁ - u₂‖ := by
    have hmul : ‖p₁ - p₂‖ * ((1 - γ) * ‖p₁ - p₂‖) ≤ ‖p₁ - p₂‖ * ‖u₁ - u₂‖ := by
      linarith [show ‖p₁ - p₂‖ * ((1 - γ) * ‖p₁ - p₂‖) = (1 - γ) * ‖p₁ - p₂‖ ^ 2 by ring,
        show ‖p₁ - p₂‖ * ‖u₁ - u₂‖ = ‖u₁ - u₂‖ * ‖p₁ - p₂‖ by ring]
    exact le_of_mul_le_mul_left hmul hp_pos
  have hinv_mul : (1 - γ)⁻¹ * ((1 - γ) * ‖p₁ - p₂‖) ≤ (1 - γ)⁻¹ * ‖u₁ - u₂‖ :=
    mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr h1γ_pos.le)
  rwa [inv_mul_cancel_left₀ h1γ_pos.ne'] at hinv_mul

private lemma proj_lipschitz_imp_hypomonotone {ρ : ℝ≥0∞} (hρ : 0 < ρ) {S : Set H}
    (hb : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ u ∈ scaledEnlargement γ ρ S, ∃! z, z ∈ Metric.metricProjSet S u) ∧
      LipschitzOnWith (Real.toNNReal ((1 - γ)⁻¹)) (Metric.nearestPointProj S)
        (scaledEnlargement γ ρ S)) :
    ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -(1 / ρ.toReal) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫ := by
  intro x₁ hx₁ v₁ ⟨hv₁_cone, hv₁_ball⟩ x₂ hx₂ v₂ ⟨hv₂_cone, hv₂_ball⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv₁_ball hv₂_ball
  obtain ⟨t₁, ht₁_pos, ht₁_proj⟩ := mem_metricProjSet_of_proximalNormalCone hx₁ hv₁_cone hv₁_ball
  obtain ⟨t₂, ht₂_pos, ht₂_proj⟩ := mem_metricProjSet_of_proximalNormalCone hx₂ hv₂_cone hv₂_ball
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_with_t : ∀ t γ : ℝ, 0 < t → t < min t₁ t₂ → γ ∈ Set.Ioo (0 : ℝ) 1 →
      x₁ + t • v₁ ∈ scaledEnlargement γ ρ S → x₂ + t • v₂ ∈ scaledEnlargement γ ρ S →
      -(γ / t) * ‖x₁ - x₂‖ ^ 2 - (t / 2) * ‖v₁ - v₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫ := by
    intro t γ ht hlt hγ hu₁ hu₂
    obtain ⟨huniq_γ, hlip_γ⟩ := hb γ hγ
    obtain ⟨z₁, hz₁, _⟩ := huniq_γ (x₁ + t • v₁) hu₁
    obtain ⟨z₂, hz₂, _⟩ := huniq_γ (x₂ + t • v₂) hu₂
    have hp₁_eq : Metric.nearestPointProj S (x₁ + t • v₁) = x₁ := by
      have hp := Metric.nearestPointProj_mem_metricProjSet ⟨z₁, hz₁⟩
      rw [(ht₁_proj t ⟨ht, lt_of_lt_of_le hlt (min_le_left _ _)⟩).2, Set.mem_singleton_iff] at hp
      exact hp
    have hp₂_eq : Metric.nearestPointProj S (x₂ + t • v₂) = x₂ := by
      have hp := Metric.nearestPointProj_mem_metricProjSet ⟨z₂, hz₂⟩
      rw [(ht₂_proj t ⟨ht, lt_of_lt_of_le hlt (min_le_right _ _)⟩).2, Set.mem_singleton_iff] at hp
      exact hp
    have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
    have hdist := lipschitzOnWith_iff_dist_le_mul.mp hlip_γ _ hu₁ _ hu₂
    simp only [hp₁_eq, hp₂_eq, dist_eq_norm,
      Real.coe_toNNReal _ (inv_nonneg.mpr h1γ_pos.le)] at hdist
    have hmul : (1 - γ) * ‖x₁ - x₂‖ ≤ ‖(x₁ + t • v₁) - (x₂ + t • v₂)‖ := by
      have h1 := mul_le_mul_of_nonneg_left hdist h1γ_pos.le
      rwa [mul_inv_cancel_left₀ h1γ_pos.ne'] at h1
    have hsq : ((1 - γ) * ‖x₁ - x₂‖) ^ 2 ≤ ‖(x₁ + t • v₁) - (x₂ + t • v₂)‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hmul
    have hexp : ‖(x₁ + t • v₁) - (x₂ + t • v₂)‖ ^ 2 =
        ‖x₁ - x₂‖ ^ 2 + 2 * t * ⟪v₁ - v₂, x₁ - x₂⟫ + t ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
      have hrew : (x₁ + t • v₁) - (x₂ + t • v₂) = (x₁ - x₂) + t • (v₁ - v₂) := by module
      rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_right,
        real_inner_comm (x₁ - x₂) (v₁ - v₂)]
      ring
    have hquad : (-2 * γ) * ‖x₁ - x₂‖ ^ 2 ≤
        2 * t * ⟪v₁ - v₂, x₁ - x₂⟫ + t ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
      have hγ_sq : 0 ≤ γ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by positivity
      linarith [show ((1 - γ) * ‖x₁ - x₂‖) ^ 2 =
        ‖x₁ - x₂‖ ^ 2 - 2 * γ * ‖x₁ - x₂‖ ^ 2 + γ ^ 2 * ‖x₁ - x₂‖ ^ 2 by ring]
    have hdiv : (2 * t) * (-(γ / t) * ‖x₁ - x₂‖ ^ 2 - (t / 2) * ‖v₁ - v₂‖ ^ 2) ≤
        (2 * t) * ⟪v₁ - v₂, x₁ - x₂⟫ := by
      have hc : (2 * t) * (-(γ / t) * ‖x₁ - x₂‖ ^ 2 - (t / 2) * ‖v₁ - v₂‖ ^ 2) =
          (-2 * γ) * ‖x₁ - x₂‖ ^ 2 - t ^ 2 * ‖v₁ - v₂‖ ^ 2 := by
        have hd : (2 * t) * (γ / t) = 2 * γ := by field_simp [ht.ne']
        linear_combination -‖x₁ - x₂‖ ^ 2 * hd
      linarith
    exact le_of_mul_le_mul_left hdiv (by positivity)
  have hinf_le :
      ∀ (x v : H), x ∈ S → ‖v‖ ≤ 1 → ∀ t : ℝ, 0 < t → Metric.infDist (x + t • v) S ≤ t := by
    intro x v hx hv t ht
    calc Metric.infDist (x + t • v) S ≤ dist (x + t • v) x := Metric.infDist_le_dist_of_mem hx
      _ = t * ‖v‖ := by
          have hsub : (x + t • v) - x = t • v := by abel
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht.le]
      _ ≤ t := (mul_le_mul_of_nonneg_left hv ht.le).trans_eq (mul_one t)
  rcases eq_top_or_lt_top ρ with rfl | hρ_top
  · simp only [ENNReal.toReal_top, div_zero, neg_zero, zero_mul]
    let t : ℝ := min ((min t₁ t₂) / 2) (ε / (‖v₁ - v₂‖ ^ 2 + 1))
    have ht_pos : 0 < t := by dsimp [t]; positivity
    let γ : ℝ := min (1 / 2) ((ε / 2) * t / (‖x₁ - x₂‖ ^ 2 + 1))
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hγ_lt : γ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hu₁ : x₁ + t • v₁ ∈ scaledEnlargement γ ⊤ S := by
      rw [mem_scaledEnlargement_iff, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ_pos).ne']
      exact lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hx₁) (edist_lt_top _ _)
    have hu₂ : x₂ + t • v₂ ∈ scaledEnlargement γ ⊤ S := by
      rw [mem_scaledEnlargement_iff, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ_pos).ne']
      exact lt_of_le_of_lt (Metric.infEDist_le_edist_of_mem hx₂) (edist_lt_top _ _)
    have hbound := h_with_t t γ ht_pos
      ((min_le_left _ _).trans_lt (half_lt_self (by positivity))) ⟨hγ_pos, hγ_lt⟩ hu₁ hu₂
    have hterm1 : (γ / t) * ‖x₁ - x₂‖ ^ 2 ≤ ε / 2 := by
      have hγ_le : γ ≤ (ε / 2) * t / (‖x₁ - x₂‖ ^ 2 + 1) := min_le_right _ _
      have hdiv : γ / t ≤ (ε / 2) / (‖x₁ - x₂‖ ^ 2 + 1) := by
        rw [div_le_iff₀ ht_pos]
        calc γ ≤ (ε / 2) * t / (‖x₁ - x₂‖ ^ 2 + 1) := hγ_le
          _ = ((ε / 2) / (‖x₁ - x₂‖ ^ 2 + 1)) * t := by ring
      calc (γ / t) * ‖x₁ - x₂‖ ^ 2
          ≤ ((ε / 2) / (‖x₁ - x₂‖ ^ 2 + 1)) * (‖x₁ - x₂‖ ^ 2 + 1) := by gcongr; linarith
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    have hterm2 : (t / 2) * ‖v₁ - v₂‖ ^ 2 ≤ ε / 2 := by
      have ht_le : t ≤ ε / (‖v₁ - v₂‖ ^ 2 + 1) := min_le_right _ _
      calc (t / 2) * ‖v₁ - v₂‖ ^ 2
          ≤ ((ε / (‖v₁ - v₂‖ ^ 2 + 1)) / 2) * (‖v₁ - v₂‖ ^ 2 + 1) := by gcongr; linarith
        _ = ε / 2 := by
            have hd := div_mul_cancel₀ ε (by positivity : (‖v₁ - v₂‖ ^ 2 + 1 : ℝ) ≠ 0)
            linear_combination (1 / 2 : ℝ) * hd
    have hsub_eq : -(γ / t) * ‖x₁ - x₂‖ ^ 2 - (t / 2) * ‖v₁ - v₂‖ ^ 2 =
        -((γ / t) * ‖x₁ - x₂‖ ^ 2) - ((t / 2) * ‖v₁ - v₂‖ ^ 2) := by ring
    rw [hsub_eq] at hbound
    linarith
  · have hr_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top.ne
    have hof : ENNReal.ofReal ρ.toReal = ρ := ENNReal.ofReal_toReal hρ_top.ne
    let δ : ℝ := min 1 ((ε / 2) * ρ.toReal / (‖x₁ - x₂‖ ^ 2 + 1))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let t : ℝ := min (min ((min t₁ t₂) / 2) (ρ.toReal / (2 * (1 + δ))))
      (ε / (‖v₁ - v₂‖ ^ 2 + 1))
    have ht_pos : 0 < t := by dsimp [t]; positivity
    let γ : ℝ := (1 + δ) * t / ρ.toReal
    have hγ_pos : 0 < γ := by dsimp [γ]; positivity
    have hγ_lt : γ < 1 := by
      dsimp [γ]
      rw [div_lt_one hr_pos]
      have ht_le : t ≤ ρ.toReal / (2 * (1 + δ)) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left ht_le (by positivity : (0 : ℝ) ≤ 1 + δ)
      have hd := mul_div_cancel₀ ρ.toReal (by positivity : (2 * (1 + δ) : ℝ) ≠ 0)
      linarith [show (1 + δ) * (ρ.toReal / (2 * (1 + δ))) =
        (1 / 2) * ((2 * (1 + δ)) * (ρ.toReal / (2 * (1 + δ)))) by ring]
    have ht_lt_γr : t < γ * ρ.toReal := by
      dsimp [γ]
      rw [div_mul_cancel₀ _ hr_pos.ne']
      nlinarith
    have hu₁ : x₁ + t • v₁ ∈ scaledEnlargement γ ρ S := by
      rw [← hof, mem_scaledEnlargement_ofReal_iff ⟨x₁, hx₁⟩ hγ_pos hr_pos]
      exact (hinf_le x₁ v₁ hx₁ hv₁_ball t ht_pos).trans_lt ht_lt_γr
    have hu₂ : x₂ + t • v₂ ∈ scaledEnlargement γ ρ S := by
      rw [← hof, mem_scaledEnlargement_ofReal_iff ⟨x₂, hx₂⟩ hγ_pos hr_pos]
      exact (hinf_le x₂ v₂ hx₂ hv₂_ball t ht_pos).trans_lt ht_lt_γr
    have hbound := h_with_t t γ ht_pos
      (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (by positivity)))
      ⟨hγ_pos, hγ_lt⟩ hu₁ hu₂
    have hγt : γ / t = (1 + δ) / ρ.toReal := by
      dsimp [γ]; field_simp [ht_pos.ne', hr_pos.ne']
    have hterm1 : (δ / ρ.toReal) * ‖x₁ - x₂‖ ^ 2 ≤ ε / 2 := by
      have hδ_le : δ ≤ (ε / 2) * ρ.toReal / (‖x₁ - x₂‖ ^ 2 + 1) := min_le_right _ _
      have hdiv : δ / ρ.toReal ≤ (ε / 2) / (‖x₁ - x₂‖ ^ 2 + 1) := by
        rw [div_le_iff₀ hr_pos]
        calc δ ≤ (ε / 2) * ρ.toReal / (‖x₁ - x₂‖ ^ 2 + 1) := hδ_le
          _ = ((ε / 2) / (‖x₁ - x₂‖ ^ 2 + 1)) * ρ.toReal := by ring
      calc (δ / ρ.toReal) * ‖x₁ - x₂‖ ^ 2
          ≤ ((ε / 2) / (‖x₁ - x₂‖ ^ 2 + 1)) * (‖x₁ - x₂‖ ^ 2 + 1) := by gcongr; linarith
        _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
    have hterm2 : (t / 2) * ‖v₁ - v₂‖ ^ 2 ≤ ε / 2 := by
      have ht_le : t ≤ ε / (‖v₁ - v₂‖ ^ 2 + 1) := min_le_right _ _
      calc (t / 2) * ‖v₁ - v₂‖ ^ 2
          ≤ ((ε / (‖v₁ - v₂‖ ^ 2 + 1)) / 2) * (‖v₁ - v₂‖ ^ 2 + 1) := by gcongr; linarith
        _ = ε / 2 := by
            have hd := div_mul_cancel₀ ε (by positivity : (‖v₁ - v₂‖ ^ 2 + 1 : ℝ) ≠ 0)
            linear_combination (1 / 2 : ℝ) * hd
    rw [hγt] at hbound
    have hsplit : -((1 + δ) / ρ.toReal) * ‖x₁ - x₂‖ ^ 2 - (t / 2) * ‖v₁ - v₂‖ ^ 2 =
        -(1 / ρ.toReal) * ‖x₁ - x₂‖ ^ 2 - ((δ / ρ.toReal) * ‖x₁ - x₂‖ ^ 2) -
          ((t / 2) * ‖v₁ - v₂‖ ^ 2) := by ring
    rw [hsplit] at hbound
    linarith

private lemma hypomonotone_unit_proximal_ineq [CompleteSpace H] {S : Set H} (hS_cl : IsClosed S)
    {A : ℝ} (hA_nonneg : 0 ≤ A)
    (hc : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -A * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫)
    {x x' v₁ : H} (hx : x ∈ S) (hx' : x' ∈ S)
    (hv₁_mem : v₁ ∈ proximalNormalCone S x ∩ Metric.closedBall 0 1) (hv₁_norm : ‖v₁‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    2 * ⟪v₁, x' - x⟫ ≤ A * ‖x' - x‖ ^ 2 + ε := by
  set ε₁ : ℝ := ε / (2 * (‖x' - x‖ ^ 2 + 1))
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  by_cases hcase : 2 * ⟪v₁, x' - x⟫ ≤ (A + ε₁) * ‖x' - x‖ ^ 2
  · have hε₁_mul : ε₁ * ‖x' - x‖ ^ 2 ≤ ε := by
      dsimp [ε₁]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖x' - x‖]
    linarith [show (A + ε₁) * ‖x' - x‖ ^ 2 = A * ‖x' - x‖ ^ 2 + ε₁ * ‖x' - x‖ ^ 2 by ring]
  exfalso
  push Not at hcase
  set μ : ℝ := (A + ε₁) / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have h2μ : 2 * μ = A + ε₁ := by dsimp [μ]; ring
  set r₀ : ℝ := (2 * μ)⁻¹
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  set u : H := x + r₀ • v₁
  have hsq_id : ∀ y : H, ‖u - y‖ ^ 2 = r₀ ^ 2 - 2 * r₀ * ⟪v₁, y - x⟫ + ‖y - x‖ ^ 2 := by
    intro y
    have hrew : u - y = r₀ • v₁ - (y - x) := by dsimp [u]; abel
    rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr₀_pos.le, hv₁_norm, mul_one,
      real_inner_smul_left]
    ring
  have hux_sq : ‖u - x‖ ^ 2 = r₀ ^ 2 := by
    rw [hsq_id x]; simp
  have hux'_lt : ‖u - x'‖ ^ 2 < r₀ ^ 2 := by
    rw [hsq_id x']
    have hmul : 0 < r₀ * (2 * ⟪v₁, x' - x⟫ - (A + ε₁) * ‖x' - x‖ ^ 2) :=
      mul_pos hr₀_pos (by linarith only [hcase])
    have hcancel : r₀ * (A + ε₁) = 1 := by
      dsimp [r₀]; rw [← h2μ]; exact inv_mul_cancel₀ (by positivity)
    have hlin : r₀ ^ 2 - 2 * r₀ * ⟪v₁, x' - x⟫ + ‖x' - x‖ ^ 2 =
        r₀ ^ 2 - r₀ * (2 * ⟪v₁, x' - x⟫ - (A + ε₁) * ‖x' - x‖ ^ 2) +
          (1 - r₀ * (A + ε₁)) * ‖x' - x‖ ^ 2 := by ring
    rw [hcancel] at hlin
    linarith only [hmul, hlin]
  set Δ : ℝ := r₀ ^ 2 - ‖u - x'‖ ^ 2
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith only [hux'_lt]
  set M : ℝ := 2 * r₀ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set C₁ : ℝ := 6 * μ * (A + 1) * (M + 1) + 1
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  set η : ℝ := min (1 / 2) (min (Δ / 2) ((ε₁ * min 1 (Δ ^ 2)) / (128 * (r₀ + 1) ^ 2 * C₁ + 1)))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_Δ : η ≤ Δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_ε : η ≤ ε₁ / (2 * C₁) := by
    have h1 : η ≤ (ε₁ * min 1 (Δ ^ 2)) / (128 * (r₀ + 1) ^ 2 * C₁ + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (ε₁ * min 1 (Δ ^ 2)) / (128 * (r₀ + 1) ^ 2 * C₁ + 1) ≤ ε₁ / (2 * C₁) := by
      have hdenom : 2 * C₁ ≤ 128 * (r₀ + 1) ^ 2 * C₁ + 1 := by
        have hpos : 0 ≤ (128 * r₀ ^ 2 + 256 * r₀ + 126) * C₁ + 1 := by positivity
        linarith only [hpos, show 128 * (r₀ + 1) ^ 2 * C₁ + 1 =
          2 * C₁ + ((128 * r₀ ^ 2 + 256 * r₀ + 126) * C₁ + 1) by ring]
      calc (ε₁ * min 1 (Δ ^ 2)) / (128 * (r₀ + 1) ^ 2 * C₁ + 1)
          ≤ (ε₁ * 1) / (2 * C₁) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (min_le_left _ _) hε₁_pos.le)
              (by positivity) hdenom
        _ = ε₁ / (2 * C₁) := by ring
    exact h1.trans h2
  have hη_le_Δ_bound : η ≤ (ε₁ * Δ ^ 2) / (128 * r₀ ^ 2 * C₁ + 1) := by
    have h1 : η ≤ (ε₁ * min 1 (Δ ^ 2)) / (128 * (r₀ + 1) ^ 2 * C₁ + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hdenom : 128 * r₀ ^ 2 * C₁ + 1 ≤ 128 * (r₀ + 1) ^ 2 * C₁ + 1 := by
      have hpos : 0 ≤ (256 * r₀ + 128) * C₁ := by positivity
      linarith only [hpos, show 128 * (r₀ + 1) ^ 2 * C₁ + 1 =
        (128 * r₀ ^ 2 * C₁ + 1) + (256 * r₀ + 128) * C₁ by ring]
    have h2 : (ε₁ * min 1 (Δ ^ 2)) / (128 * (r₀ + 1) ^ 2 * C₁ + 1) ≤
        (ε₁ * Δ ^ 2) / (128 * r₀ ^ 2 * C₁ + 1) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (min_le_right _ _) hε₁_pos.le)
        (by positivity) hdenom
    exact h1.trans h2
  set τ : ℝ := η ^ 2
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  set δ : ℝ := η ^ 2 / (r₀ ^ 2 + 1)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨z, hzS, y, _, _, hsum_sq, htsum_bound, hnorm_cone⟩ :=
    hilbert_borweinPreiss_variational ⟨x', hx'⟩ hS_cl u x' hx' hδ_pos hτ_pos
  have hsum_nonneg : 0 ≤ ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have huz_sq : ‖u - z‖ ^ 2 ≤ r₀ ^ 2 + τ := by
    have : ‖u - x'‖ ^ 2 ≤ r₀ ^ 2 := by linarith only [hux'_lt]
    linarith only [htsum_bound, hsum_nonneg, this]
  have huz_le : ‖u - z‖ ≤ r₀ + η := by
    have h1 : r₀ ^ 2 + τ ≤ (r₀ + η) ^ 2 := by
      dsimp [τ]; nlinarith only [hr₀_pos, hη_pos]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (huz_sq.trans h1)
  have hzx_le_M : ‖z - x‖ ≤ M := by
    calc ‖z - x‖ ≤ ‖z - u‖ + ‖u - x‖ := norm_sub_le_norm_sub_add_norm_sub z u x
      _ = ‖u - z‖ + r₀ := by
          rw [norm_sub_rev z u]
          have : ‖u - x‖ = r₀ := by
            dsimp [u]; rw [add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg hr₀_pos.le, hv₁_norm, mul_one]
          rw [this]
      _ ≤ r₀ + η + r₀ := by linarith only [huz_le]
      _ ≤ M := by dsimp [M]; linarith only [hη_le_half]
  have htsum_le : ∑' i, (2 : ℝ)⁻¹ ^ (i + 1) * δ * ‖z - y i‖ ^ 2 ≤ r₀ ^ 2 + 1 := by
    have hτ_le1 : τ ≤ 1 := by dsimp [τ]; nlinarith only [hη_pos, hη_le_half]
    have hsq0 : 0 ≤ ‖u - z‖ ^ 2 := sq_nonneg _
    linarith only [htsum_bound, hux'_lt, hτ_le1, hsq0]
  set w := ∑' i, ((2 : ℝ)⁻¹ ^ (i + 1) * δ) • (z - y i)
  have hw_le : ‖w‖ ≤ η := by
    have hw0 := tsum_weighted_norm_le hδ_pos (by positivity) hsum_sq htsum_le
    have hprod : δ * (r₀ ^ 2 + 1) = η ^ 2 := by
      dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
    rw [hprod, Real.sqrt_sq hη_pos.le] at hw0
    exact hw0
  set c : ℝ := r₀ + 2 * η
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hζ_norm : ‖(u - z) - w‖ ≤ c := by
    calc ‖(u - z) - w‖ ≤ ‖u - z‖ + ‖w‖ := norm_sub_le (u - z) w
      _ ≤ (r₀ + η) + η := add_le_add huz_le hw_le
      _ = c := by dsimp [c]; ring
  have hv₂_mem : c⁻¹ • ((u - z) - w) ∈ proximalNormalCone S z ∩ Metric.closedBall 0 1 := by
    refine ⟨smul_mem_proximalNormalCone (inv_nonneg.mpr hc_pos.le) hnorm_cone, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
    calc c⁻¹ * ‖(u - z) - w‖ ≤ c⁻¹ * c :=
          mul_le_mul_of_nonneg_left hζ_norm (inv_nonneg.mpr hc_pos.le)
      _ = 1 := inv_mul_cancel₀ hc_pos.ne'
  have hhypo := hc x hx v₁ hv₁_mem z hzS (c⁻¹ • ((u - z) - w)) hv₂_mem
  have h2μc_pos : 0 < 2 * μ * c := by positivity
  have h2μc_sub : 2 * μ * c - 1 = 4 * μ * η := by
    have h2μr : 2 * μ * r₀ = 1 := by dsimp [r₀]; exact mul_inv_cancel₀ (by positivity)
    dsimp [c]; linear_combination h2μr
  have hmul : -(2 * μ * c * A) * ‖x - z‖ ^ 2 ≤
      (2 * μ * c - 1) * ⟪v₁, x - z⟫ - (2 * μ) * ‖x - z‖ ^ 2 + (2 * μ) * ⟪w, x - z⟫ := by
    have hm := mul_le_mul_of_nonneg_left hhypo h2μc_pos.le
    rw [inner_sub_left, mul_sub, real_inner_smul_left ((u - z) - w) (x - z) c⁻¹,
      show 2 * μ * c * (c⁻¹ * ⟪(u - z) - w, x - z⟫) = (2 * μ) * ⟪(u - z) - w, x - z⟫ by
        rw [← mul_assoc, mul_inv_cancel_right₀ hc_pos.ne']] at hm
    have hrew : (2 * μ) • ((u - z) - w) = (1 : ℝ) • v₁ + (2 * μ) • (x - z) - (2 * μ) • w := by
      have h2μr : 2 * μ * r₀ = 1 := by dsimp [r₀]; exact mul_inv_cancel₀ (by positivity)
      dsimp [u]
      rw [smul_sub, smul_sub, add_sub_assoc, smul_add, smul_smul, h2μr]
      module
    have hin : (2 * μ) * ⟪(u - z) - w, x - z⟫ =
        ⟪v₁, x - z⟫ + (2 * μ) * ‖x - z‖ ^ 2 - (2 * μ) * ⟪w, x - z⟫ := by
      rw [← real_inner_smul_left, hrew, inner_sub_left, inner_add_left, one_smul,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hin] at hm
    linarith only [hm,
      show 2 * μ * c * (-A * ‖x - z‖ ^ 2) = -(2 * μ * c * A) * ‖x - z‖ ^ 2 by ring,
      show 2 * μ * c * ⟪v₁, x - z⟫ - ⟪v₁, x - z⟫ = (2 * μ * c - 1) * ⟪v₁, x - z⟫ by ring]
  have hxz_le_M : ‖x - z‖ ≤ M := by rw [norm_sub_rev]; exact hzx_le_M
  have hv₁_in : (2 * μ * c - 1) * ⟪v₁, x - z⟫ ≤ (4 * μ * η) * M := by
    rw [h2μc_sub]
    have h1 : ⟪v₁, x - z⟫ ≤ M :=
      (real_inner_le_norm _ _).trans (by rw [hv₁_norm, one_mul]; exact hxz_le_M)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hw_in : (2 * μ) * ⟪w, x - z⟫ ≤ (2 * μ * η) * M := by
    have h1 : ⟪w, x - z⟫ ≤ η * M :=
      (real_inner_le_norm _ _).trans (mul_le_mul hw_le hxz_le_M (norm_nonneg _) hη_pos.le)
    calc (2 * μ) * ⟪w, x - z⟫ ≤ (2 * μ) * (η * M) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * μ * η) * M := by ring
  have hcoeff_ge : ε₁ / 2 ≤ 2 * μ - 2 * μ * c * A := by
    have hsplit : 2 * μ - 2 * μ * c * A = A + ε₁ - A - (2 * μ * c - 1) * A := by
      rw [h2μ]; ring
    rw [hsplit, h2μc_sub]
    have hA_err : (4 * μ * η) * A ≤ ε₁ / 2 := by
      have hA_le_C₁ : 4 * μ * A ≤ C₁ := by
        have hpos : 0 ≤ 6 * μ * (A * M + M + 1) + 2 * μ * A + 1 := by positivity
        dsimp [C₁]
        linarith only [hpos, show 6 * μ * (A + 1) * (M + 1) + 1 =
          4 * μ * A + (6 * μ * (A * M + M + 1) + 2 * μ * A + 1) by ring]
      calc (4 * μ * η) * A = η * (4 * μ * A) := by ring
        _ ≤ η * C₁ := mul_le_mul_of_nonneg_left hA_le_C₁ hη_pos.le
        _ ≤ (ε₁ / (2 * C₁)) * C₁ := mul_le_mul_of_nonneg_right hη_le_ε hC₁_pos.le
        _ = ε₁ / 2 := by field_simp [hC₁_pos.ne']
    linarith only [hA_err]
  have hxz_sq_le : (ε₁ / 2) * ‖x - z‖ ^ 2 ≤ η * C₁ := by
    have h1 : (ε₁ / 2) * ‖x - z‖ ^ 2 ≤ (2 * μ - 2 * μ * c * A) * ‖x - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_ge (sq_nonneg _)
    have h6M_le : 6 * μ * M ≤ C₁ := by
      have hpos : 0 ≤ 6 * μ * (A * M + A + 1) + 1 := by positivity
      dsimp [C₁]
      linarith only [hpos, show 6 * μ * (A + 1) * (M + 1) + 1 =
        6 * μ * M + (6 * μ * (A * M + A + 1) + 1) by ring]
    have h2 : (4 * μ * η) * M + (2 * μ * η) * M ≤ η * C₁ := by
      calc (4 * μ * η) * M + (2 * μ * η) * M = η * (6 * μ * M) := by ring
        _ ≤ η * C₁ := mul_le_mul_of_nonneg_left h6M_le hη_pos.le
    have h3 : (2 * μ - 2 * μ * c * A) * ‖x - z‖ ^ 2 ≤ (4 * μ * η) * M + (2 * μ * η) * M := by
      linarith only [hmul, hv₁_in, hw_in,
        show (2 * μ - 2 * μ * c * A) * ‖x - z‖ ^ 2 =
          (2 * μ) * ‖x - z‖ ^ 2 - (2 * μ * c * A) * ‖x - z‖ ^ 2 by ring]
    linarith only [h1, h2, h3]
  rw [hsq_id z] at htsum_bound
  have hzx_in_le : ⟪v₁, z - x⟫ ≤ ‖x - z‖ := by
    rw [← norm_sub_rev z x]
    exact (real_inner_le_norm _ _).trans (by rw [hv₁_norm, one_mul])
  have hτ_le : τ ≤ Δ / 2 := by
    calc τ = η * η := sq η
      _ ≤ 1 * (Δ / 2) := mul_le_mul (by linarith only [hη_le_half]) hη_le_Δ hη_pos.le zero_le_one
      _ = Δ / 2 := one_mul _
  have h2r_bound : 2 * r₀ * ⟪v₁, z - x⟫ ≤ Δ / 4 := by
    have hηC : η * (128 * r₀ ^ 2 * C₁ + 1) ≤ ε₁ * Δ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hη_le_Δ_bound
        (by positivity : 0 ≤ 128 * r₀ ^ 2 * C₁ + 1)
      rwa [div_mul_cancel₀ _ (by positivity)] at h1
    have hxz_sq_Δ : ‖x - z‖ ^ 2 ≤ (Δ / (8 * r₀)) ^ 2 := by
      have hmul_ε : (ε₁ / 2) * ‖x - z‖ ^ 2 ≤ (ε₁ / 2) * (Δ / (8 * r₀)) ^ 2 := by
        calc (ε₁ / 2) * ‖x - z‖ ^ 2 ≤ η * C₁ := hxz_sq_le
          _ = (1 / (128 * r₀ ^ 2)) * (η * (128 * r₀ ^ 2 * C₁)) := by
              have hr0_ne : r₀ ≠ 0 := hr₀_pos.ne'
              field_simp
          _ ≤ (1 / (128 * r₀ ^ 2)) * (η * (128 * r₀ ^ 2 * C₁ + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by linarith only) hη_pos.le) (by positivity)
          _ ≤ (1 / (128 * r₀ ^ 2)) * (ε₁ * Δ ^ 2) := mul_le_mul_of_nonneg_left hηC (by positivity)
          _ = (ε₁ / 2) * (Δ / (8 * r₀)) ^ 2 := by ring
      exact le_of_mul_le_mul_left hmul_ε (by positivity)
    have hxz_le_Δ : ‖x - z‖ ≤ Δ / (8 * r₀) :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hxz_sq_Δ
    calc 2 * r₀ * ⟪v₁, z - x⟫ ≤ 2 * r₀ * ‖x - z‖ :=
          mul_le_mul_of_nonneg_left hzx_in_le (by positivity)
      _ ≤ 2 * r₀ * (Δ / (8 * r₀)) := mul_le_mul_of_nonneg_left hxz_le_Δ (by positivity)
      _ = Δ / 4 := by
          have hr0_ne : r₀ ≠ 0 := hr₀_pos.ne'
          field_simp
          norm_num
  have hsq_nonneg : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
  dsimp [Δ] at h2r_bound hτ_le
  linarith only [htsum_bound, hsum_nonneg, h2r_bound, hτ_le, hsq_nonneg, hux'_lt]

/-- Helper proving `(1 / ρ)`-hypomonotonicity implies `ρ`-uniform prox-regularity. -/
theorem hypomonotone_imp_isUniformlyProxRegular [CompleteSpace H] {ρ : ℝ≥0∞} {S : Set H}
    (hS_cl : IsClosed S)
    (hc : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -(1 / ρ.toReal) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫) :
    IsUniformlyProxRegular ρ S := by
  refine ⟨hS_cl, fun x hx ζ hζ x' hx' r hr hr_le ↦ ?_⟩
  by_cases hζ0 : ζ = 0
  · simp [hζ0]
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  set v₁ : H := ‖ζ‖⁻¹ • ζ
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hζ_pos.le), inv_mul_cancel₀ hζ_pos.ne']
  have hv₁_mem : v₁ ∈ proximalNormalCone S x ∩ Metric.closedBall 0 1 :=
    ⟨smul_mem_proximalNormalCone (inv_nonneg.mpr hζ_pos.le) hζ,
      Metric.mem_closedBall.mpr (by rw [dist_zero_right, hv₁_norm])⟩
  have hunit_bound : ⟪v₁, x' - x⟫ ≤ (1 / (2 * ρ.toReal)) * ‖x' - x‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h2in := hypomonotone_unit_proximal_ineq hS_cl (by positivity) hc hx hx'
      hv₁_mem hv₁_norm (by positivity : 0 < 2 * ε)
    linarith [show (1 / ρ.toReal) * ‖x' - x‖ ^ 2 =
      2 * ((1 / (2 * ρ.toReal)) * ‖x' - x‖ ^ 2) by ring]
  have hρ_le_r : 1 / (2 * ρ.toReal) ≤ 1 / (2 * r) := by
    rcases eq_top_or_lt_top ρ with rfl | hρ_top
    · simp only [ENNReal.toReal_top, mul_zero, div_zero]
      positivity
    · have hr_toReal : r ≤ ρ.toReal := (ENNReal.ofReal_le_iff_le_toReal hρ_top.ne).mp hr_le
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hunit_r : ⟪v₁, x' - x⟫ ≤ (1 / (2 * r)) * ‖x' - x‖ ^ 2 :=
    hunit_bound.trans (mul_le_mul_of_nonneg_right hρ_le_r (sq_nonneg _))
  have hmul_ζ := mul_le_mul_of_nonneg_left hunit_r hζ_pos.le
  dsimp [v₁] at hmul_ζ
  rw [real_inner_smul_left, mul_inv_cancel_left₀ hζ_pos.ne'] at hmul_ζ
  calc ⟪ζ, x' - x⟫ ≤ ‖ζ‖ * ((1 / (2 * r)) * ‖x' - x‖ ^ 2) := hmul_ζ
    _ = (‖ζ‖ / (2 * r)) * ‖x' - x‖ ^ 2 := by ring

/-- Equivalence between `ρ`-uniform prox-regularity and single-valued `(1 - γ)⁻¹`-Lipschitz
nearest-point projection on `scaledEnlargement γ ρ S` for every `γ ∈ (0, 1)`. -/
theorem isUniformlyProxRegular_iff_proj_lipschitz [CompleteSpace H] {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Set H} (hS_cl : IsClosed S) :
    IsUniformlyProxRegular ρ S ↔
      ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ u ∈ scaledEnlargement γ ρ S, ∃! z, z ∈ Metric.metricProjSet S u) ∧
        LipschitzOnWith (Real.toNNReal ((1 - γ)⁻¹)) (Metric.nearestPointProj S)
          (scaledEnlargement γ ρ S) :=
  ⟨fun hS _γ hγ ↦
      ⟨fun _ hu ↦
        hS.existsUnique_mem_metricProjSet hρ (scaledEnlargement_subset_enlargement S hγ.2 hρ hu),
      hS.lipschitzOnWith_nearestPointProj hρ hγ⟩,
    fun hb ↦ hypomonotone_imp_isUniformlyProxRegular hS_cl (proj_lipschitz_imp_hypomonotone hρ hb)⟩

/-- Equivalence between `ρ`-uniform prox-regularity and `(1 / ρ)`-hypomonotonicity of
`proximalNormalCone S · ∩ Metric.closedBall 0 1`. -/
theorem isUniformlyProxRegular_iff_hypomonotone [CompleteSpace H] {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Set H} (hS_cl : IsClosed S) :
    IsUniformlyProxRegular ρ S ↔
      ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
        ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
          -(1 / ρ.toReal) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫ :=
  ⟨fun hS x₁ hx₁ v₁ ⟨hv₁_nc, hv₁_b⟩ x₂ hx₂ v₂ ⟨hv₂_nc, hv₂_b⟩ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hv₁_b hv₂_b
      have h_for_r : ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ ρ →
          -(1 / r) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫ := by
        intro r hr hr_le
        have h1 := hS.2 x₁ hx₁ v₁ hv₁_nc x₂ hx₂ r hr hr_le
        have h2 := hS.2 x₂ hx₂ v₂ hv₂_nc x₁ hx₁ r hr hr_le
        rw [norm_sub_rev x₂ x₁] at h1
        have h1' : ⟪v₁, x₂ - x₁⟫ ≤ (1 / (2 * r)) * ‖x₁ - x₂‖ ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hv₁_b (by positivity)) (sq_nonneg _))
        have h2' : ⟪v₂, x₁ - x₂⟫ ≤ (1 / (2 * r)) * ‖x₁ - x₂‖ ^ 2 :=
          h2.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hv₂_b (by positivity)) (sq_nonneg _))
        have hid : ⟪v₁ - v₂, x₁ - x₂⟫ = -⟪v₁, x₂ - x₁⟫ - ⟪v₂, x₁ - x₂⟫ := by
          have : x₂ - x₁ = -(x₁ - x₂) := by abel
          rw [this, inner_neg_right, inner_sub_left]
          ring
        linarith [show (1 / (2 * r)) * ‖x₁ - x₂‖ ^ 2 + (1 / (2 * r)) * ‖x₁ - x₂‖ ^ 2 =
          (1 / r) * ‖x₁ - x₂‖ ^ 2 by ring]
      rcases eq_top_or_lt_top ρ with rfl | hρ_top
      · simp only [ENNReal.toReal_top, div_zero, neg_zero, zero_mul]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        by_cases hxx : x₁ = x₂
        · simp [hxx, hε.le]
        · have hxx_pos : 0 < ‖x₁ - x₂‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxx))
          have h1 := h_for_r (‖x₁ - x₂‖ ^ 2 / ε) (by positivity) le_top
          have hcalc : (1 / (‖x₁ - x₂‖ ^ 2 / ε)) * ‖x₁ - x₂‖ ^ 2 = ε := by
            field_simp [hxx_pos.ne', hε.ne']
            exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxx))
          linarith
      · have hr_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top.ne
        exact h_for_r ρ.toReal hr_pos (ENNReal.ofReal_toReal hρ_top.ne).le,
    hypomonotone_imp_isUniformlyProxRegular hS_cl⟩

end ProxRegularProjAndHypomonotone

end Papers.arxiv_2501_04781
