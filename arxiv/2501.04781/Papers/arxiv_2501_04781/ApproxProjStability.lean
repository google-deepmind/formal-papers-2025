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
import Papers.arxiv_2501_04781.ProxRegular

/-!
# Proximal Subdifferential of Distance and Stability of $\varepsilon$-$\eta$ Projections

Formalization of Proposition 2.2(d) and Proposition 2.9(a)–(b) of Garrido–Lioi–Vilches
(`arXiv:2501.04781`) in a complete real Hilbert space `H`:

1. **Proposition 2.2(d)** (`IsUniformlyProxRegular.proximalSubdiff_infDist_ineq` and
   `proximalSubdiff_infDist_ineq_imp_isUniformlyProxRegular`): Equivalence between
   $\rho$-uniform prox-regularity of $S$ and the quadratic proximal subdifferential inequality
   for $d_S$ on $U_\rho^\gamma(S)$ ($\gamma \in (0, 1)$).
2. **Proposition 2.9(a)** (`tendsto_nearestPointProj_of_mem_approxProjEta`): Strong convergence
   $z_n \to \mathrm{proj}_S(x)$ when $x_n \to x \in U_\rho(S)$, $\varepsilon_n, \eta_n \to 0$,
   and $z_n \in \mathrm{proj}_S^{\varepsilon_n, \eta_n}(x_n)$.
3. **Proposition 2.9(b)** (`approxProjEta_quadratic_bound`): Quantitative quadratic stability
   estimate for $z_i \in \mathrm{proj}_S^{\varepsilon, \eta}(x_i)$ ($i = 1, 2$) on
   $U_\rho^\gamma(S)$.

## Main declarations

- `Papers.arxiv_2501_04781.IsUniformlyProxRegular.proximalSubdiff_infDist_ineq`
- `Papers.arxiv_2501_04781.proximalSubdiff_infDist_ineq_imp_isUniformlyProxRegular`
- `Papers.arxiv_2501_04781.tendsto_nearestPointProj_of_mem_approxProjEta`
- `Papers.arxiv_2501_04781.approxProjEta_quadratic_bound`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Proposition 2.2(d).
  - Proposition 2.9(a)–(b) (following Lemma 2.8).

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Proposition 2.2(d): Proximal Subdifferential of the Distance Function -/

section DistanceProximalSubdiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_le_one_of_mem_proximalSubdiff_infDist {S : Set H} {x v : H}
    (hv : v ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x) :
    ‖v‖ ≤ 1 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨σ, hσ, η, hη, hsub⟩ := hv
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set t : ℝ := min (1 / 2) (min (η / (2 * ‖v‖)) (ε / ((σ + 1) * ‖v‖ + 1)))
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hmem : x + t • v ∈ Metric.ball x η := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ η / (2 * ‖v‖) := (min_le_right _ _).trans (min_le_left _ _)
    calc t * ‖v‖ ≤ (η / (2 * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right ht_le hv_pos.le
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  have h1 := hsub (x + t • v) hmem
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg ht_pos.le] at h1
  have hlip : Metric.infDist (x + t • v) S - Metric.infDist x S ≤ t * ‖v‖ := by
    have htr := Metric.infDist_le_infDist_add_dist (x := x + t • v) (y := x) (s := S)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at htr
    linarith only [htr]
  have hmul_t : t * ‖v‖ ^ 2 ≤ t * (‖v‖ + σ * t * ‖v‖ ^ 2) := by
    have : t * ‖v‖ ^ 2 - σ * (t * ‖v‖) ^ 2 ≤ t * ‖v‖ := by linarith only [h1, hlip]
    linarith only [this, show σ * (t * ‖v‖) ^ 2 = t * (σ * t * ‖v‖ ^ 2) by ring]
  have hdiv_t : ‖v‖ ^ 2 ≤ ‖v‖ + σ * t * ‖v‖ ^ 2 := le_of_mul_le_mul_left hmul_t ht_pos
  have herr_le : σ * t * ‖v‖ ≤ ε := by
    have ht_le : t ≤ ε / ((σ + 1) * ‖v‖ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hden_pos : 0 < (σ + 1) * ‖v‖ + 1 := by positivity
    have hmul_den : t * ((σ + 1) * ‖v‖ + 1) ≤ ε := by
      calc t * ((σ + 1) * ‖v‖ + 1)
          ≤ (ε / ((σ + 1) * ‖v‖ + 1)) * ((σ + 1) * ‖v‖ + 1) :=
            mul_le_mul_of_nonneg_right ht_le hden_pos.le
        _ = ε := div_mul_cancel₀ _ hden_pos.ne'
    have hpos : 0 ≤ t * (‖v‖ + 1) := by positivity
    linarith only [hmul_den, hpos,
      show t * ((σ + 1) * ‖v‖ + 1) = σ * t * ‖v‖ + t * (‖v‖ + 1) by ring]
  have hmul_v : ‖v‖ * ‖v‖ ≤ ‖v‖ * (1 + ε) := by
    calc ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := (sq ‖v‖).symm
      _ ≤ ‖v‖ + σ * t * ‖v‖ ^ 2 := hdiv_t
      _ = ‖v‖ * (1 + σ * t * ‖v‖) := by ring
      _ ≤ ‖v‖ * (1 + ε) := mul_le_mul_of_nonneg_left (by linarith only [herr_le]) hv_pos.le
  exact le_of_mul_le_mul_left hmul_v hv_pos

private lemma mem_proximalNormalCone_nearestPointProj_of_mem_proximalSubdiff_infDist
    [CompleteSpace H] {ρ : ℝ≥0∞} {S : Set H} (hS : IsUniformlyProxRegular ρ S)
    (hρ : 0 < ρ) {x v : H} (hx : x ∈ enlargement ρ S)
    (hv : v ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x) :
    v ∈ proximalNormalCone S (Metric.nearestPointProj S x) ∩ Metric.closedBall 0 1 ∧
      ⟪v, x - Metric.nearestPointProj S x⟫ = Metric.infDist x S := by
  set p := Metric.nearestPointProj S x
  obtain ⟨z, hz, _⟩ := hS.existsUnique_mem_metricProjSet hρ hx
  have hp : p ∈ Metric.metricProjSet S x := Metric.nearestPointProj_mem_metricProjSet ⟨z, hz⟩
  obtain ⟨hpS, hxp_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp
  rw [dist_eq_norm] at hxp_dist
  by_cases hxS : x ∈ S
  · have hinf0 : Metric.infDist x S = 0 := Metric.infDist_zero_of_mem hxS
    have hpx : p = x := by
      have h0 : ‖x - p‖ = 0 := hxp_dist.trans hinf0
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    refine ⟨?_, ?_⟩
    · rw [hpx, proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hxS]
      exact hv
    · rw [hpx, sub_self, inner_zero_right, hinf0]
  have hd_pos : 0 < Metric.infDist x S := by
    rw [← hxp_dist]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxS (h ▸ hpS))
  have hxp_pos : 0 < ‖x - p‖ := hxp_dist.symm ▸ hd_pos
  have hv_norm_le : ‖v‖ ≤ 1 := norm_le_one_of_mem_proximalSubdiff_infDist hv
  obtain ⟨σ, hσ, η, hη, hsub⟩ := hv
  have hd_le_in : Metric.infDist x S ≤ ⟪v, x - p⟫ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set s : ℝ := min (1 / 2) (min (η / (2 * ‖x - p‖)) (ε / ((σ + 1) * ‖x - p‖ ^ 2 + 1)))
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hs_lt1 : s < 1 := by
      have : s ≤ 1 / 2 := min_le_left _ _
      linarith only [this]
    set y : H := x - s • (x - p)
    have hy_ball : y ∈ Metric.ball x η := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrew : y - x = -(s • (x - p)) := by dsimp [y]; abel
      rw [hrew, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hs_le : s ≤ η / (2 * ‖x - p‖) := (min_le_right _ _).trans (min_le_left _ _)
      calc s * ‖x - p‖
          ≤ (η / (2 * ‖x - p‖)) * ‖x - p‖ := mul_le_mul_of_nonneg_right hs_le hxp_pos.le
        _ = η / 2 := by field_simp
        _ < η := half_lt_self hη
    have hy_inf : Metric.infDist y S ≤ (1 - s) * Metric.infDist x S := by
      have hyp : y - p = (1 - s) • (x - p) := by dsimp [y]; module
      calc Metric.infDist y S ≤ dist y p := Metric.infDist_le_dist_of_mem hpS
        _ = ‖y - p‖ := dist_eq_norm y p
        _ = (1 - s) * ‖x - p‖ := by
            rw [hyp, norm_smul, Real.norm_of_nonneg (by linarith only [hs_lt1])]
        _ = (1 - s) * Metric.infDist x S := by rw [hxp_dist]
    have h1 := hsub y hy_ball
    have hyx : y - x = -(s • (x - p)) := by dsimp [y]; abel
    rw [hyx, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hs_pos.le] at h1
    have hmul_s : s * Metric.infDist x S ≤ s * (⟪v, x - p⟫ + σ * s * ‖x - p‖ ^ 2) := by
      have : Metric.infDist x S - s * ⟪v, x - p⟫ - σ * (s * ‖x - p‖) ^ 2 ≤
          (1 - s) * Metric.infDist x S := h1.trans hy_inf
      linarith only [this,
        show (1 - s) * Metric.infDist x S = Metric.infDist x S - s * Metric.infDist x S by ring,
        show σ * (s * ‖x - p‖) ^ 2 = s * (σ * s * ‖x - p‖ ^ 2) by ring]
    have hdiv_s : Metric.infDist x S ≤ ⟪v, x - p⟫ + σ * s * ‖x - p‖ ^ 2 :=
      le_of_mul_le_mul_left hmul_s hs_pos
    have herr_s : σ * s * ‖x - p‖ ^ 2 ≤ ε := by
      have hs_le : s ≤ ε / ((σ + 1) * ‖x - p‖ ^ 2 + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hden_pos : 0 < (σ + 1) * ‖x - p‖ ^ 2 + 1 := by positivity
      have hmul_den : s * ((σ + 1) * ‖x - p‖ ^ 2 + 1) ≤ ε := by
        calc s * ((σ + 1) * ‖x - p‖ ^ 2 + 1)
            ≤ (ε / ((σ + 1) * ‖x - p‖ ^ 2 + 1)) * ((σ + 1) * ‖x - p‖ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_right hs_le hden_pos.le
          _ = ε := div_mul_cancel₀ _ hden_pos.ne'
      have hpos : 0 ≤ s * (‖x - p‖ ^ 2 + 1) := by positivity
      linarith only [hmul_den, hpos,
        show s * ((σ + 1) * ‖x - p‖ ^ 2 + 1) = σ * s * ‖x - p‖ ^ 2 + s * (‖x - p‖ ^ 2 + 1) by ring]
    linarith only [hdiv_s, herr_s]
  have hin_le_d : ⟪v, x - p⟫ ≤ Metric.infDist x S := by
    calc ⟪v, x - p⟫ ≤ ‖v‖ * ‖x - p‖ := real_inner_le_norm _ _
      _ ≤ 1 * Metric.infDist x S :=
          mul_le_mul hv_norm_le hxp_dist.le (norm_nonneg _) zero_le_one
      _ = Metric.infDist x S := one_mul _
  have hin_eq : ⟪v, x - p⟫ = Metric.infDist x S := le_antisymm hin_le_d hd_le_in
  have hvec_eq : (Metric.infDist x S) • v = x - p := by
    have hsq_zero : ‖(Metric.infDist x S) • v - (x - p)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hd_pos.le, real_inner_smul_left,
        hin_eq, hxp_dist]
      have h1 : (Metric.infDist x S * ‖v‖) ^ 2 ≤ (Metric.infDist x S * 1) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr
          (mul_le_mul_of_nonneg_left hv_norm_le hd_pos.le)
      linarith only [h1,
        show (Metric.infDist x S * 1) ^ 2 - 2 * (Metric.infDist x S * Metric.infDist x S) +
          Metric.infDist x S ^ 2 = 0 by ring]
    have hnorm0 : ‖(Metric.infDist x S) • v - (x - p)‖ = 0 :=
      le_antisymm
        ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp
          (by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hsq_zero))
        (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hv_cone : v ∈ proximalNormalCone S p := by
    have hxp_cone : x - p ∈ proximalNormalCone S p :=
      hS.sub_nearestPointProj_mem_proximalNormalCone hρ hx
    have hv_eq : v = (Metric.infDist x S)⁻¹ • (x - p) := by
      rw [← hvec_eq, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
    rw [hv_eq]
    exact smul_mem_proximalNormalCone (inv_nonneg.mpr hd_pos.le) hxp_cone
  exact ⟨⟨hv_cone, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hv_norm_le)⟩, hin_eq⟩

/-- **Proposition 2.2(d) (`⟹`)** (`arXiv:2501.04781`): if `S` is nonempty and `ρ`-uniformly
prox-regular, then for all `γ ∈ (0, 1)`, `x, x' ∈ scaledEnlargement γ ρ S`, and
`v ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x`,
`⟪v, x' - x⟫ ≤ (1 / (2 * ρ.toReal * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2 +
Metric.infDist x' S - Metric.infDist x S`. -/
theorem IsUniformlyProxRegular.proximalSubdiff_infDist_ineq [CompleteSpace H]
    {ρ : ℝ≥0∞} {S : Set H} (hS : IsUniformlyProxRegular ρ S) (hS_ne : S.Nonempty)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) {x x' v : H}
    (hx : x ∈ scaledEnlargement γ ρ S) (hx' : x' ∈ scaledEnlargement γ ρ S)
    (hv : v ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x) :
    ⟪v, x' - x⟫ ≤
      (1 / (2 * ρ.toReal * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2 +
        Metric.infDist x' S - Metric.infDist x S := by
  have _ := hS_ne
  have hρ : 0 < ρ := by
    by_contra hρ0
    simp only [not_lt, nonpos_iff_eq_zero] at hρ0
    subst hρ0
    simp [scaledEnlargement_def] at hx
  have hx_en : x ∈ enlargement ρ S := scaledEnlargement_subset_enlargement S hγ.2 hρ hx
  have hx'_en : x' ∈ enlargement ρ S := scaledEnlargement_subset_enlargement S hγ.2 hρ hx'
  obtain ⟨hv_cone_ball, hvin⟩ :=
    mem_proximalNormalCone_nearestPointProj_of_mem_proximalSubdiff_infDist hS hρ hx_en hv
  obtain ⟨hv_cone, hv_ball⟩ := hv_cone_ball
  have hv_norm : ‖v‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hv_ball
  set p := Metric.nearestPointProj S x
  set p' := Metric.nearestPointProj S x'
  obtain ⟨z, hz, _⟩ := hS.existsUnique_mem_metricProjSet hρ hx_en
  obtain ⟨z', hz', _⟩ := hS.existsUnique_mem_metricProjSet hρ hx'_en
  have hp : p ∈ Metric.metricProjSet S x := Metric.nearestPointProj_mem_metricProjSet ⟨z, hz⟩
  have hp' : p' ∈ Metric.metricProjSet S x' := Metric.nearestPointProj_mem_metricProjSet ⟨z', hz'⟩
  obtain ⟨hpS, _⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp
  obtain ⟨hp'S, hx'p'_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp'
  rw [dist_eq_norm] at hx'p'_dist
  have hdecomp : ⟪v, x' - x⟫ = ⟪v, p' - p⟫ + ⟪v, x' - p'⟫ - ⟪v, x - p⟫ := by
    have : x' - x = (p' - p) + (x' - p') - (x - p) := by abel
    rw [this, inner_sub_right, inner_add_right]
  have hlip := (hS.lipschitzOnWith_nearestPointProj hρ hγ).dist_le_mul x' hx' x hx
  simp only [dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr (by linarith [hγ.2] : 0 ≤ 1 - γ))]
    at hlip
  have h1γ_pos : 0 < 1 - γ := by linarith only [hγ.2]
  have hpp'_sq : ‖p' - p‖ ^ 2 ≤ ((1 - γ)⁻¹ * ‖x' - x‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hlip
  have hterm1 : ⟪v, p' - p⟫ ≤ (1 / (2 * ρ.toReal * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2 := by
    rcases eq_top_or_lt_top ρ with rfl | hρ_top
    · simp only [ENNReal.toReal_top, mul_zero, div_zero, zero_mul]
      have hconv : ∀ r : ℝ, 0 < r → ⟪v, p' - p⟫ ≤ (‖v‖ / (2 * r)) * ‖p' - p‖ ^ 2 :=
        fun r hr ↦ hS.2 p hpS v hv_cone p' hp'S r hr le_top
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set r : ℝ := (‖v‖ * ‖p' - p‖ ^ 2 + 1) / (2 * ε)
      have hr : 0 < r := by dsimp [r]; positivity
      have hcr := hconv r hr
      have hmul_ε : (‖v‖ / (2 * r)) * ‖p' - p‖ ^ 2 ≤ ε := by
        dsimp [r]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hr_pos : 0 < (‖v‖ * ‖p' - p‖ ^ 2 + 1) / (2 * ε) := by positivity
        have hcancel : 2 * ((‖v‖ * ‖p' - p‖ ^ 2 + 1) / (2 * ε)) * ε =
            ‖v‖ * ‖p' - p‖ ^ 2 + 1 := by
          have hε_ne : ε ≠ 0 := hε.ne'
          field_simp
        linarith only [hcancel]
      linarith only [hcr, hmul_ε, zero_add ε]
    · have h0 := hS.2 p hpS v hv_cone p' hp'S ρ.toReal
        (ENNReal.toReal_pos hρ.ne' hρ_top.ne) (ENNReal.ofReal_toReal hρ_top.ne).le
      have h0' : ⟪v, p' - p⟫ ≤ (1 / (2 * ρ.toReal)) * ‖p' - p‖ ^ 2 := by
        calc ⟪v, p' - p⟫ ≤ (‖v‖ / (2 * ρ.toReal)) * ‖p' - p‖ ^ 2 := h0
          _ ≤ (1 / (2 * ρ.toReal)) * ‖p' - p‖ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hv_norm (by positivity)) (sq_nonneg _)
      calc ⟪v, p' - p⟫ ≤ (1 / (2 * ρ.toReal)) * ‖p' - p‖ ^ 2 := h0'
        _ ≤ (1 / (2 * ρ.toReal)) * ((1 - γ)⁻¹ * ‖x' - x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hpp'_sq (by positivity)
        _ = (1 / (2 * ρ.toReal * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2 := by
            have h1γ_ne : (1 - γ) ≠ 0 := h1γ_pos.ne'
            have hρ_ne : ρ.toReal ≠ 0 := (ENNReal.toReal_pos hρ.ne' hρ_top.ne).ne'
            field_simp
  have hterm2 : ⟪v, x' - p'⟫ ≤ Metric.infDist x' S := by
    calc ⟪v, x' - p'⟫ ≤ ‖v‖ * ‖x' - p'‖ := real_inner_le_norm _ _
      _ ≤ 1 * Metric.infDist x' S :=
          mul_le_mul hv_norm hx'p'_dist.le (norm_nonneg _) zero_le_one
      _ = Metric.infDist x' S := one_mul _
  linarith only [hdecomp, hterm1, hterm2, hvin]

/-- **Proposition 2.2(d) (`⟸`)** (`arXiv:2501.04781`): the quadratic proximal subdifferential
inequality for `Metric.infDist · S` on `scaledEnlargement γ ρ S` implies
`IsUniformlyProxRegular ρ S`. -/
theorem proximalSubdiff_infDist_ineq_imp_isUniformlyProxRegular {ρ : ℝ≥0∞} {S : Set H}
    (hS_cl : IsClosed S)
    (hd : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ scaledEnlargement γ ρ S,
      ∀ x' ∈ scaledEnlargement γ ρ S,
      ∀ v ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x,
        ⟪v, x' - x⟫ ≤
          (1 / (2 * ρ.toReal * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2 +
            Metric.infDist x' S - Metric.infDist x S) :
    IsUniformlyProxRegular ρ S := by
  refine ⟨hS_cl, fun x hx ζ hζ x' hx' r hr hr_le ↦ ?_⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) hr_le
  by_cases hζ0 : ζ = 0
  · simp [hζ0]
  have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
  set v : H := ‖ζ‖⁻¹ • ζ
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hζ_pos.le), inv_mul_cancel₀ hζ_pos.ne']
  have hv_sub : v ∈ proximalSubdiff (fun y ↦ Metric.infDist y S) x := by
    rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hx]
    exact ⟨smul_mem_proximalNormalCone (inv_nonneg.mpr hζ_pos.le) hζ,
      Metric.mem_closedBall.mpr (by rw [dist_zero_right, hv_norm])⟩
  have h_for_γ : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      ⟪v, x' - x⟫ ≤ (1 / (2 * ρ.toReal * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2 := by
    intro γ hγ
    have hx_sc : x ∈ scaledEnlargement γ ρ S := by
      rw [scaledEnlargement_def, Set.mem_ofPred_eq, Metric.infEDist_zero_of_mem hx]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hγ.1).ne' hρ.ne'
    have hx'_sc : x' ∈ scaledEnlargement γ ρ S := by
      rw [scaledEnlargement_def, Set.mem_ofPred_eq, Metric.infEDist_zero_of_mem hx']
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hγ.1).ne' hρ.ne'
    have h1 := hd γ hγ x hx_sc x' hx'_sc v hv_sub
    rw [Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hx'] at h1
    linarith only [h1]
  have hunit : ⟪v, x' - x⟫ ≤ (1 / (2 * ρ.toReal)) * ‖x' - x‖ ^ 2 := by
    rcases eq_top_or_lt_top ρ with rfl | hρ_top
    · have hhalf := h_for_γ (1 / 2) ⟨by norm_num, by norm_num⟩
      simpa only [ENNReal.toReal_top, mul_zero, zero_mul, div_zero, zero_mul] using hhalf
    · have hρ_real_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top.ne
      have hcont : ContinuousAt
          (fun γ : ℝ ↦ (1 / (2 * ρ.toReal * (1 - γ) ^ 2)) * ‖x' - x‖ ^ 2) 0 := by
        refine ContinuousAt.mul ?_ continuousAt_const
        refine continuousAt_const.div ?_ (by positivity)
        exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2)
      have hnhds : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun k ↦ ?_
        dsimp only [Function.comp_apply]
        push_cast
        ring
      have hseq : ∀ k : ℕ,
          ⟪v, x' - x⟫ ≤
            (1 / (2 * ρ.toReal * (1 - (1 / ((k : ℝ) + 2))) ^ 2)) * ‖x' - x‖ ^ 2 := fun k ↦
        h_for_γ (1 / ((k : ℝ) + 2))
          ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
      have hlim : ⟪v, x' - x⟫ ≤ (1 / (2 * ρ.toReal * (1 - (0 : ℝ)) ^ 2)) * ‖x' - x‖ ^ 2 :=
        ge_of_tendsto'
          (f := fun k : ℕ ↦ (1 / (2 * ρ.toReal * (1 - (1 / ((k : ℝ) + 2))) ^ 2)) * ‖x' - x‖ ^ 2)
          (hcont.tendsto.comp hnhds) hseq
      simpa only [sub_zero, one_pow, mul_one] using hlim
  have hρ_le_r : 1 / (2 * ρ.toReal) ≤ 1 / (2 * r) := by
    rcases eq_top_or_lt_top ρ with rfl | hρ_top
    · simp only [ENNReal.toReal_top, mul_zero, div_zero]; positivity
    · have hr_toReal : r ≤ ρ.toReal := (ENNReal.ofReal_le_iff_le_toReal hρ_top.ne).mp hr_le
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [hr_toReal])
  have hunit_r : ⟪v, x' - x⟫ ≤ (1 / (2 * r)) * ‖x' - x‖ ^ 2 :=
    hunit.trans (mul_le_mul_of_nonneg_right hρ_le_r (sq_nonneg _))
  have hmul_ζ := mul_le_mul_of_nonneg_left hunit_r hζ_pos.le
  dsimp [v] at hmul_ζ
  rw [real_inner_smul_left, mul_inv_cancel_left₀ hζ_pos.ne'] at hmul_ζ
  calc ⟪ζ, x' - x⟫ ≤ ‖ζ‖ * ((1 / (2 * r)) * ‖x' - x‖ ^ 2) := hmul_ζ
    _ = (‖ζ‖ / (2 * r)) * ‖x' - x‖ ^ 2 := by ring

end DistanceProximalSubdiff

/-! ### Proposition 2.9: Convergence and Stability of $\varepsilon$-$\eta$ Projections -/

section ApproxProjStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Proposition 2.9(a)** (`arXiv:2501.04781`): if `S` is `ρ`-uniformly prox-regular (`0 < ρ`),
`xSeq n → x ∈ enlargement ρ S`, `ε n → 0`, `η n → 0` (`ε n, η n > 0`), and
`zSeq n ∈ approxProjEta S (ε n) (η n) (xSeq n)` for all `n`, then
`zSeq n → Metric.nearestPointProj S x`. -/
theorem tendsto_nearestPointProj_of_mem_approxProjEta {ρ : ℝ≥0∞} {S : Set H}
    (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ)
    {x : H} (hx : x ∈ enlargement ρ S)
    {xSeq zSeq : ℕ → H} {ε η : ℕ → ℝ}
    (hx_lim : Tendsto xSeq atTop (𝓝 x))
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Tendsto η atTop (𝓝 0))
    (hz_mem : ∀ n, zSeq n ∈ approxProjEta S (ε n) (η n) (xSeq n)) :
    Tendsto zSeq atTop (𝓝 (Metric.nearestPointProj S x)) := by
  set p := Metric.nearestPointProj S x
  obtain ⟨z₀, hz₀, _⟩ := hS.existsUnique_mem_metricProjSet hρ hx
  have hp : p ∈ Metric.metricProjSet S x := Metric.nearestPointProj_mem_metricProjSet ⟨z₀, hz₀⟩
  obtain ⟨hpS, hxp_dist⟩ := Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hp
  rw [dist_eq_norm] at hxp_dist
  have hxp_cone : x - p ∈ proximalNormalCone S p :=
    hS.sub_nearestPointProj_mem_proximalNormalCone hρ hx
  -- Choose `sSeq n ∈ S` with `‖zSeq n - sSeq n‖ ≤ η n` via Proposition 2.7
  have hsplit_z : ∀ n, ∃ s ∈ S, ‖zSeq n - s‖ ≤ η n := by
    intro n
    have hsub := approxProjEta_subset_approxProj_add_closedBall (hε_pos n) (hη_pos n).le (xSeq n)
      (hz_mem n)
    obtain ⟨s, hs_ap, u, hu_ball, hzu⟩ := Set.mem_add.mp hsub
    refine ⟨s, hs_ap.1, ?_⟩
    have hzs : zSeq n - s = u := by rw [← hzu]; abel
    rw [hzs]
    simpa [dist_zero_right] using Metric.mem_closedBall.mp hu_ball
  choose sSeq hsSeqS hzs_le using hsplit_z
  -- Boundedness of `zSeq n - p`
  have hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ‖zSeq n - p‖ ≤ R := by
    obtain ⟨Rx, hRx⟩ := (hx_lim.cauchySeq.isBounded_range).exists_norm_le
    obtain ⟨Rε, hRε⟩ := (hε_lim.cauchySeq.isBounded_range).exists_norm_le
    have hRx_nonneg : 0 ≤ Rx := (norm_nonneg (xSeq 0)).trans (hRx (xSeq 0) ⟨0, rfl⟩)
    set R : ℝ := 2 * Rx + ‖x‖ + ‖p‖ + Metric.infDist x S + Real.sqrt (max Rε 0) + 1
    have hR_pos : 0 ≤ R := by
      have : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
      dsimp [R]; positivity
    refine ⟨R, hR_pos, fun n ↦ ?_⟩
    have hxn : ‖xSeq n‖ ≤ Rx := hRx (xSeq n) ⟨n, rfl⟩
    have hεn : ε n ≤ max Rε 0 := by
      have habs : ε n ≤ ‖ε n‖ := by rw [Real.norm_eq_abs]; exact le_abs_self (ε n)
      exact (habs.trans (hRε (ε n) ⟨n, rfl⟩)).trans (le_max_left _ _)
    have hzn_xn : ‖zSeq n - xSeq n‖ ^ 2 ≤ Metric.infDist (xSeq n) S ^ 2 + ε n := by
      obtain ⟨_, _, _, _, _, h1⟩ := mem_approxProjEta_iff.mp (hz_mem n)
      rw [norm_sub_rev] at h1
      exact h1.le
    have hinf_xn : Metric.infDist (xSeq n) S ≤ Metric.infDist x S + ‖xSeq n - x‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_infDist_add_dist (x := xSeq n) (y := x) (s := S)
    have hzn_xn_le : ‖zSeq n - xSeq n‖ ≤ Metric.infDist (xSeq n) S + Real.sqrt (max Rε 0) := by
      have h1 : Metric.infDist (xSeq n) S ^ 2 + ε n ≤
          (Metric.infDist (xSeq n) S + Real.sqrt (max Rε 0)) ^ 2 := by
        have hsq : Real.sqrt (max Rε 0) ^ 2 = max Rε 0 := Real.sq_sqrt (le_max_right _ _)
        have hpos : 0 ≤ 2 * Metric.infDist (xSeq n) S * Real.sqrt (max Rε 0) := by
          have : 0 ≤ Metric.infDist (xSeq n) S := Metric.infDist_nonneg
          positivity
        linarith only [hεn, hsq, hpos,
          show (Metric.infDist (xSeq n) S + Real.sqrt (max Rε 0)) ^ 2 =
            Metric.infDist (xSeq n) S ^ 2 + 2 * Metric.infDist (xSeq n) S * Real.sqrt (max Rε 0) +
              Real.sqrt (max Rε 0) ^ 2 by ring]
      have hrhs_nonneg : 0 ≤ Metric.infDist (xSeq n) S + Real.sqrt (max Rε 0) := by
        have : 0 ≤ Metric.infDist (xSeq n) S := Metric.infDist_nonneg
        positivity
      exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp (hzn_xn.trans h1)
    calc ‖zSeq n - p‖ ≤ ‖zSeq n - xSeq n‖ + ‖xSeq n‖ + ‖p‖ := by
          have htri1 : ‖zSeq n - p‖ ≤ ‖zSeq n - xSeq n‖ + ‖xSeq n - p‖ := by
            calc ‖zSeq n - p‖ = ‖(zSeq n - xSeq n) + (xSeq n - p)‖ := by congr 1; abel
              _ ≤ ‖zSeq n - xSeq n‖ + ‖xSeq n - p‖ := norm_add_le _ _
          have htri2 : ‖xSeq n - p‖ ≤ ‖xSeq n‖ + ‖p‖ := norm_sub_le (xSeq n) p
          linarith only [htri1, htri2]
      _ ≤ (Metric.infDist x S + (‖xSeq n‖ + ‖x‖) + Real.sqrt (max Rε 0)) + ‖xSeq n‖ + ‖p‖ := by
          have : ‖xSeq n - x‖ ≤ ‖xSeq n‖ + ‖x‖ := norm_sub_le _ _
          linarith only [hzn_xn_le, hinf_xn, this]
      _ ≤ R := by dsimp [R]; linarith only [hxn]
  obtain ⟨R, hR_nonneg, hzn_bdd⟩ := hbdd
  -- Coefficient `c := 1 - Metric.infDist x S / ρ.toReal > 0`
  have hc_pos : 0 < 1 - Metric.infDist x S / ρ.toReal := by
    rcases eq_top_or_lt_top ρ with rfl | hρ_top
    · simp
    · have hρ_real : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top.ne
      have hx_lt : Metric.infEDist x S < ρ := mem_enlargement_iff.mp hx
      have hfin : Metric.infEDist x S ≠ ⊤ := ne_top_of_lt hx_lt
      have hx_lt' : ENNReal.ofReal (Metric.infDist x S) < ρ := by
        change ENNReal.ofReal (Metric.infEDist x S).toReal < ρ
        rwa [ENNReal.ofReal_toReal hfin]
      have hd_lt : Metric.infDist x S < ρ.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal Metric.infDist_nonneg hρ_top.ne).mp hx_lt'
      rw [sub_pos, div_lt_one hρ_real]
      exact hd_lt
  -- Main quadratic estimate for `‖zSeq n - p‖ ^ 2`
  have hquad : ∀ n : ℕ,
      (1 - Metric.infDist x S / ρ.toReal) * ‖zSeq n - p‖ ^ 2 ≤
        ε n + (Metric.infDist x S / ρ.toReal) * (2 * η n * R + η n ^ 2) +
          2 * η n * Metric.infDist x S + 2 * R * ‖xSeq n - x‖ := by
    intro n
    have hid : ‖zSeq n - p‖ ^ 2 =
        ‖zSeq n - xSeq n‖ ^ 2 - ‖xSeq n - p‖ ^ 2 +
          2 * ⟪x - p, zSeq n - p⟫ + 2 * ⟪zSeq n - p, xSeq n - x⟫ := by
      have h1 : ‖zSeq n - xSeq n‖ ^ 2 =
          ‖zSeq n - p‖ ^ 2 - 2 * ⟪zSeq n - p, xSeq n - p⟫ + ‖xSeq n - p‖ ^ 2 := by
        have : zSeq n - xSeq n = (zSeq n - p) - (xSeq n - p) := by abel
        rw [this, norm_sub_sq_real]
      have h2 : ⟪zSeq n - p, xSeq n - p⟫ = ⟪x - p, zSeq n - p⟫ + ⟪zSeq n - p, xSeq n - x⟫ := by
        have : xSeq n - p = (x - p) + (xSeq n - x) := by abel
        rw [this, inner_add_right, real_inner_comm (zSeq n - p) (x - p)]
      linarith only [h1, h2]
    have hdiff_le_ε : ‖zSeq n - xSeq n‖ ^ 2 - ‖xSeq n - p‖ ^ 2 ≤ ε n := by
      have h1 : ‖zSeq n - xSeq n‖ ^ 2 ≤ Metric.infDist (xSeq n) S ^ 2 + ε n := by
        obtain ⟨_, _, _, _, _, hmem⟩ := mem_approxProjEta_iff.mp (hz_mem n)
        rw [norm_sub_rev] at hmem
        exact hmem.le
      have h2 : Metric.infDist (xSeq n) S ≤ ‖xSeq n - p‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpS
      have h3 : Metric.infDist (xSeq n) S ^ 2 ≤ ‖xSeq n - p‖ ^ 2 :=
        (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr h2
      linarith only [h1, h3]
    have hinner_split : 2 * ⟪x - p, zSeq n - p⟫ =
        2 * ⟪x - p, sSeq n - p⟫ + 2 * ⟪x - p, zSeq n - sSeq n⟫ := by
      have : zSeq n - p = (sSeq n - p) + (zSeq n - sSeq n) := by abel
      rw [this, inner_add_right]; ring
    have hprox_s : 2 * ⟪x - p, sSeq n - p⟫ ≤
        (Metric.infDist x S / ρ.toReal) * (‖zSeq n - p‖ ^ 2 + 2 * η n * R + η n ^ 2) := by
      have hηn_pos : 0 < η n := hη_pos n
      have hsn_p : ‖sSeq n - p‖ ≤ ‖zSeq n - p‖ + η n := by
        have htri : ‖sSeq n - p‖ ≤ ‖zSeq n - p‖ + ‖zSeq n - sSeq n‖ := by
          calc ‖sSeq n - p‖ = ‖(zSeq n - p) - (zSeq n - sSeq n)‖ := by congr 1; abel
            _ ≤ ‖zSeq n - p‖ + ‖zSeq n - sSeq n‖ := norm_sub_le _ _
        linarith only [htri, hzs_le n]
      have hsn_sq : ‖sSeq n - p‖ ^ 2 ≤ ‖zSeq n - p‖ ^ 2 + 2 * η n * R + η n ^ 2 := by
        have h1 : ‖sSeq n - p‖ ^ 2 ≤ (‖zSeq n - p‖ + η n) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsn_p
        have h2 : 2 * ‖zSeq n - p‖ * η n ≤ 2 * η n * R := by
          calc 2 * ‖zSeq n - p‖ * η n = (2 * η n) * ‖zSeq n - p‖ := by ring
            _ ≤ (2 * η n) * R := mul_le_mul_of_nonneg_left (hzn_bdd n) (by positivity)
            _ = 2 * η n * R := by ring
        have hsq_exp : (‖zSeq n - p‖ + η n) ^ 2 =
            ‖zSeq n - p‖ ^ 2 + 2 * ‖zSeq n - p‖ * η n + η n ^ 2 := by ring
        linarith only [h1, h2, hsq_exp]
      rcases eq_top_or_lt_top ρ with rfl | hρ_top
      · have h0 := hS.2 p hpS (x - p) hxp_cone (sSeq n) (hsSeqS n) 1 zero_lt_one le_top
        simp only [ENNReal.toReal_top, div_zero, zero_mul]
        -- For ρ = ⊤, ⟪x - p, sSeq n - p⟫ ≤ 0
        have hle0 : ⟪x - p, sSeq n - p⟫ ≤ 0 := by
          by_cases hxp0 : ‖x - p‖ = 0
          · have h1 := h0; rw [hxp0, zero_div, zero_mul] at h1; exact h1
          · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
            set r : ℝ := (‖x - p‖ * ‖sSeq n - p‖ ^ 2 + 1) / (2 * δ)
            have hr : 0 < r := by dsimp [r]; positivity
            have hcr := hS.2 p hpS (x - p) hxp_cone (sSeq n) (hsSeqS n) r hr le_top
            have hmul_δ : (‖x - p‖ / (2 * r)) * ‖sSeq n - p‖ ^ 2 ≤ δ := by
              dsimp [r]
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              have hcancel : δ * (2 * ((‖x - p‖ * ‖sSeq n - p‖ ^ 2 + 1) / (2 * δ))) =
                  ‖x - p‖ * ‖sSeq n - p‖ ^ 2 + 1 := by
                have hδ_ne : δ ≠ 0 := hδ.ne'
                field_simp
              rw [hcancel]
              linarith only
            linarith only [hcr, hmul_δ, zero_add δ]
        linarith only [hle0]
      · have h0 := hS.2 p hpS (x - p) hxp_cone (sSeq n) (hsSeqS n) ρ.toReal
          (ENNReal.toReal_pos hρ.ne' hρ_top.ne) (ENNReal.ofReal_toReal hρ_top.ne).le
        rw [hxp_dist] at h0
        have h2 : 2 * ⟪x - p, sSeq n - p⟫ ≤ (Metric.infDist x S / ρ.toReal) * ‖sSeq n - p‖ ^ 2 := by
          linarith only [h0,
            show 2 * ((Metric.infDist x S / (2 * ρ.toReal)) * ‖sSeq n - p‖ ^ 2) =
              (Metric.infDist x S / ρ.toReal) * ‖sSeq n - p‖ ^ 2 by ring]
        have hcoeff_nn : 0 ≤ Metric.infDist x S / ρ.toReal :=
          div_nonneg Metric.infDist_nonneg (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_left hsn_sq hcoeff_nn)
    have hcs1 : 2 * ⟪x - p, zSeq n - sSeq n⟫ ≤ 2 * η n * Metric.infDist x S := by
      have h1 : ⟪x - p, zSeq n - sSeq n⟫ ≤ Metric.infDist x S * η n :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul hxp_dist.le (hzs_le n) (norm_nonneg _) Metric.infDist_nonneg)
      linarith only [h1, show 2 * (Metric.infDist x S * η n) = 2 * η n * Metric.infDist x S by ring]
    have hcs2 : 2 * ⟪zSeq n - p, xSeq n - x⟫ ≤ 2 * R * ‖xSeq n - x‖ := by
      have h1 : ⟪zSeq n - p, xSeq n - x⟫ ≤ R * ‖xSeq n - x‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul (hzn_bdd n) le_rfl (norm_nonneg _) hR_nonneg)
      linarith only [h1, show 2 * (R * ‖xSeq n - x‖) = 2 * R * ‖xSeq n - x‖ by ring]
    linarith only [hid, hdiff_le_ε, hinner_split, hprox_s, hcs1, hcs2,
      show (1 - Metric.infDist x S / ρ.toReal) * ‖zSeq n - p‖ ^ 2 =
        ‖zSeq n - p‖ ^ 2 - (Metric.infDist x S / ρ.toReal) * ‖zSeq n - p‖ ^ 2 by ring,
      show (Metric.infDist x S / ρ.toReal) * (‖zSeq n - p‖ ^ 2 + 2 * η n * R + η n ^ 2) =
        (Metric.infDist x S / ρ.toReal) * ‖zSeq n - p‖ ^ 2 +
          (Metric.infDist x S / ρ.toReal) * (2 * η n * R + η n ^ 2) by ring]
  -- Squeeze `‖zSeq n - p‖ ^ 2 → 0`, hence `zSeq n → p`
  have hnorm_lim : Tendsto (fun n ↦ ‖zSeq n - p‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun n ↦ ‖zSeq n - p‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun n ↦
          (ε n + (Metric.infDist x S / ρ.toReal) * (2 * η n * R + η n ^ 2) +
            2 * η n * Metric.infDist x S + 2 * R * ‖xSeq n - x‖) /
          (1 - Metric.infDist x S / ρ.toReal))
        (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) ?_
      · rw [le_div_iff₀' hc_pos]
        exact hquad n
      · have hx_norm_lim : Tendsto (fun n ↦ ‖xSeq n - x‖) atTop (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (sub_self x ▸ hx_lim.sub tendsto_const_nhds)
        have hnum_lim : Tendsto (fun n ↦
            ε n + (Metric.infDist x S / ρ.toReal) * (2 * η n * R + η n ^ 2) +
              2 * η n * Metric.infDist x S + 2 * R * ‖xSeq n - x‖) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ (Metric.infDist x S / ρ.toReal) * (2 * η n * R + η n ^ 2))
              atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul
              (((tendsto_const_nhds.mul hη_lim).mul tendsto_const_nhds).add (hη_lim.pow 2))
          have h2 : Tendsto (fun n ↦ 2 * η n * Metric.infDist x S) atTop (𝓝 0) := by
            simpa using ((tendsto_const_nhds.mul hη_lim).mul tendsto_const_nhds)
          have h3 : Tendsto (fun n ↦ 2 * R * ‖xSeq n - x‖) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds.mul hx_norm_lim)
          simpa using ((hε_lim.add h1).add h2).add h3
        simpa using hnum_lim.div_const (1 - Metric.infDist x S / ρ.toReal)
    have hrt := hsq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Proposition 2.9(b)** (`arXiv:2501.04781`): quantitative quadratic stability estimate for
`z₁ ∈ approxProjEta S ε η x₁` and `z₂ ∈ approxProjEta S ε η x₂` when `S` is `ρ`-uniformly
prox-regular (`0 < ρ`) and `x₁, x₂ ∈ scaledEnlargement γ ρ S` (`γ ∈ (0, 1)`). -/
theorem approxProjEta_quadratic_bound {ρ : ℝ≥0∞} {S : Set H}
    (hS : IsUniformlyProxRegular ρ S) (hρ : 0 < ρ)
    {γ ε η : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε) (hη : 0 < η)
    {x₁ x₂ z₁ z₂ : H}
    (hx₁ : x₁ ∈ scaledEnlargement γ ρ S) (hx₂ : x₂ ∈ scaledEnlargement γ ρ S)
    (hz₁ : z₁ ∈ approxProjEta S ε η x₁) (hz₂ : z₂ ∈ approxProjEta S ε η x₂) :
    let α : ℝ := max (Metric.infDist x₁ S) (Metric.infDist x₂ S)
    let ε' : ℝ := ε + 2 * η * (α + Real.sqrt ε) + η ^ 2
    let digamma : ℝ :=
      α / ρ.toReal + 4 * Real.sqrt ε' * (1 + 1 / ρ.toReal) + 3 * η / 2 +
        ((4 * Real.sqrt ε' + α) / ρ.toReal) * (4 * Real.sqrt ε' + 2 * η)
    let M : ℝ :=
      ((4 * Real.sqrt ε' + α) / ρ.toReal) * (16 * Real.sqrt ε' + 16 * η + 4) +
        24 * Real.sqrt ε' + 20 * η + 11
    let N : ℝ :=
      ((4 * Real.sqrt ε' + α) / ρ.toReal) * (4 * η + 2) + 4 * η + 5
    (1 - digamma) * ‖z₁ - z₂‖ ^ 2 ≤
      (Real.sqrt ε' + η / 2) * ‖x₁ - x₂‖ ^ 2 + M * Real.sqrt ε' + N * η +
        ⟪x₁ - x₂, z₁ - z₂⟫ := by
  dsimp only
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    obtain ⟨_, hs_ap, _, _, _⟩ := Set.mem_add.mp
      (approxProjEta_subset_approxProj_add_closedBall (S := (∅ : Set H)) hε hη.le x₁ hz₁)
    exact hs_ap.1
  set α : ℝ := max (Metric.infDist x₁ S) (Metric.infDist x₂ S)
  have hα_nonneg : 0 ≤ α := le_max_of_le_left Metric.infDist_nonneg
  set ε' : ℝ := ε + 2 * η * (α + Real.sqrt ε) + η ^ 2
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  set sε' : ℝ := Real.sqrt ε'
  have hsε'_pos : 0 < sε' := Real.sqrt_pos.mpr hε'_pos
  have hsε'_sq : sε' ^ 2 = ε' := Real.sq_sqrt hε'_pos.le
  set denom : ℝ := 4 * sε' + α
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  -- Apply Lemma 2.8 (`exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta`) to `z₁, z₂`
  obtain ⟨v₁, hv₁_ap, hv₁_dist, a₁, ha₁_mem, err₁, herr₁_ball, hz₁_eq⟩ :=
    exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta hS_ne hS.1 x₁ hε hη.le hz₁
  obtain ⟨u₁, hu₁_sub, rfl⟩ := Set.mem_smul_set.mp ha₁_mem
  obtain ⟨v₂, hv₂_ap, hv₂_dist, a₂, ha₂_mem, err₂, herr₂_ball, hz₂_eq⟩ :=
    exists_approxProj_proximalSubdiff_infDist_of_mem_approxProjEta hS_ne hS.1 x₂ hε hη.le hz₂
  obtain ⟨u₂, hu₂_sub, rfl⟩ := Set.mem_smul_set.mp ha₂_mem
  have herr₁_norm :
      ‖err₁‖ ≤ 3 * Real.sqrt (ε + 2 * η * (Metric.infDist x₁ S + Real.sqrt ε) + η ^ 2) + η := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp herr₁_ball
  have herr₂_norm :
      ‖err₂‖ ≤ 3 * Real.sqrt (ε + 2 * η * (Metric.infDist x₂ S + Real.sqrt ε) + η ^ 2) + η := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp herr₂_ball
  set ε₁' : ℝ := ε + 2 * η * (Metric.infDist x₁ S + Real.sqrt ε) + η ^ 2
  set ε₂' : ℝ := ε + 2 * η * (Metric.infDist x₂ S + Real.sqrt ε) + η ^ 2
  have hε₁'_le : ε₁' ≤ ε' := by
    have hd1 : Metric.infDist x₁ S ≤ α := le_max_left _ _
    dsimp [ε₁', ε']; nlinarith only [hd1, hη]
  have hε₂'_le : ε₂' ≤ ε' := by
    have hd2 : Metric.infDist x₂ S ≤ α := le_max_right _ _
    dsimp [ε₂', ε']; nlinarith only [hd2, hη]
  have hsε₁'_le : Real.sqrt ε₁' ≤ sε' := Real.sqrt_le_sqrt hε₁'_le
  have hsε₂'_le : Real.sqrt ε₂' ≤ sε' := Real.sqrt_le_sqrt hε₂'_le
  have hzv₁_le : ‖z₁ - v₁‖ ≤ 2 * sε' + η := by
    have : ‖z₁ - v₁‖ ≤ 2 * Real.sqrt ε₁' + η := hv₁_dist.le
    linarith only [this, hsε₁'_le]
  have hzv₂_le : ‖z₂ - v₂‖ ≤ 2 * sε' + η := by
    have : ‖z₂ - v₂‖ ≤ 2 * Real.sqrt ε₂' + η := hv₂_dist.le
    linarith only [this, hsε₂'_le]
  -- Normalize `ζᵢ := (xᵢ - zᵢ - errᵢ) / (4 √ε' + α) ∈ N^P(S; vᵢ) ∩ B`
  set w₁ : H := x₁ - z₁ - err₁
  set w₂ : H := x₂ - z₂ - err₂
  have hw₁_eq : w₁ = (4 * Real.sqrt ε₁' + Metric.infDist x₁ S) • u₁ :=
    sub_eq_iff_eq_add.mpr hz₁_eq.symm
  have hw₂_eq : w₂ = (4 * Real.sqrt ε₂' + Metric.infDist x₂ S) • u₂ :=
    sub_eq_iff_eq_add.mpr hz₂_eq.symm
  have hw₁_cone : w₁ ∈ proximalNormalCone S v₁ := by
    rw [hw₁_eq]
    have hcoeff : 0 ≤ 4 * Real.sqrt ε₁' + Metric.infDist x₁ S := by
      have : 0 ≤ Metric.infDist x₁ S := Metric.infDist_nonneg
      positivity
    have hm1 : u₁ ∈ proximalNormalCone S v₁ ∩ Metric.closedBall 0 1 := by
      rw [proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hv₁_ap.1]
      exact hu₁_sub
    exact smul_mem_proximalNormalCone hcoeff hm1.1
  have hw₂_cone : w₂ ∈ proximalNormalCone S v₂ := by
    rw [hw₂_eq]
    have hcoeff : 0 ≤ 4 * Real.sqrt ε₂' + Metric.infDist x₂ S := by
      have : 0 ≤ Metric.infDist x₂ S := Metric.infDist_nonneg
      positivity
    have hm2 : u₂ ∈ proximalNormalCone S v₂ ∩ Metric.closedBall 0 1 := by
      rw [proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist hv₂_ap.1]
      exact hu₂_sub
    exact smul_mem_proximalNormalCone hcoeff hm2.1
  have hu₁_norm : ‖u₁‖ ≤ 1 := norm_le_one_of_mem_proximalSubdiff_infDist hu₁_sub
  have hu₂_norm : ‖u₂‖ ≤ 1 := norm_le_one_of_mem_proximalSubdiff_infDist hu₂_sub
  have hw₁_norm : ‖w₁‖ ≤ denom := by
    have hcoeff : 0 ≤ 4 * Real.sqrt ε₁' + Metric.infDist x₁ S := by
      have : 0 ≤ Metric.infDist x₁ S := Metric.infDist_nonneg
      positivity
    rw [hw₁_eq, norm_smul, Real.norm_of_nonneg hcoeff]
    have hd1 : Metric.infDist x₁ S ≤ α := le_max_left _ _
    calc (4 * Real.sqrt ε₁' + Metric.infDist x₁ S) * ‖u₁‖
        ≤ (4 * Real.sqrt ε₁' + Metric.infDist x₁ S) * 1 :=
          mul_le_mul_of_nonneg_left hu₁_norm hcoeff
      _ ≤ denom := by dsimp [denom]; linarith only [hsε₁'_le, hd1]
  have hw₂_norm : ‖w₂‖ ≤ denom := by
    have hcoeff : 0 ≤ 4 * Real.sqrt ε₂' + Metric.infDist x₂ S := by
      have : 0 ≤ Metric.infDist x₂ S := Metric.infDist_nonneg
      positivity
    rw [hw₂_eq, norm_smul, Real.norm_of_nonneg hcoeff]
    have hd2 : Metric.infDist x₂ S ≤ α := le_max_right _ _
    calc (4 * Real.sqrt ε₂' + Metric.infDist x₂ S) * ‖u₂‖
        ≤ (4 * Real.sqrt ε₂' + Metric.infDist x₂ S) * 1 :=
          mul_le_mul_of_nonneg_left hu₂_norm hcoeff
      _ ≤ denom := by dsimp [denom]; linarith only [hsε₂'_le, hd2]
  have hζ₁_mem : denom⁻¹ • w₁ ∈ proximalNormalCone S v₁ ∩ Metric.closedBall 0 1 := by
    refine ⟨smul_mem_proximalNormalCone (inv_nonneg.mpr hdenom_pos.le) hw₁_cone, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hdenom_pos.le)]
    calc denom⁻¹ * ‖w₁‖ ≤ denom⁻¹ * denom :=
          mul_le_mul_of_nonneg_left hw₁_norm (inv_nonneg.mpr hdenom_pos.le)
      _ = 1 := inv_mul_cancel₀ hdenom_pos.ne'
  have hζ₂_mem : denom⁻¹ • w₂ ∈ proximalNormalCone S v₂ ∩ Metric.closedBall 0 1 := by
    refine ⟨smul_mem_proximalNormalCone (inv_nonneg.mpr hdenom_pos.le) hw₂_cone, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hdenom_pos.le)]
    calc denom⁻¹ * ‖w₂‖ ≤ denom⁻¹ * denom :=
          mul_le_mul_of_nonneg_left hw₂_norm (inv_nonneg.mpr hdenom_pos.le)
      _ = 1 := inv_mul_cancel₀ hdenom_pos.ne'
  -- Hypomonotonicity `(2.2(c))` between `(v₁, denom⁻¹ • w₁)` and `(v₂, denom⁻¹ • w₂)`
  have hhypo := (isUniformlyProxRegular_iff_hypomonotone hρ hS.1).mp hS
    v₁ hv₁_ap.1 (denom⁻¹ • w₁) hζ₁_mem v₂ hv₂_ap.1 (denom⁻¹ • w₂) hζ₂_mem
  have hhypo_mul : -(denom / ρ.toReal) * ‖v₁ - v₂‖ ^ 2 ≤ ⟪w₁ - w₂, v₁ - v₂⟫ := by
    have hm := mul_le_mul_of_nonneg_left hhypo hdenom_pos.le
    rw [← smul_sub, real_inner_smul_left, mul_inv_cancel_left₀ hdenom_pos.ne'] at hm
    linarith only [hm,
      show denom * (-(1 / ρ.toReal) * ‖v₁ - v₂‖ ^ 2) = -(denom / ρ.toReal) * ‖v₁ - v₂‖ ^ 2 by ring]
  -- Bound `‖v₁ - v₂‖` and `‖v₁ - v₂‖ ^ 2`
  have hv₁v₂_le : ‖v₁ - v₂‖ ≤ 4 * sε' + 2 * η + ‖z₁ - z₂‖ := by
    have htri1 : ‖v₁ - v₂‖ ≤ ‖v₁ - z₁‖ + ‖z₁ - z₂‖ + ‖z₂ - v₂‖ := by
      have h1 : ‖v₁ - v₂‖ ≤ ‖(v₁ - z₁) + (z₁ - z₂)‖ + ‖z₂ - v₂‖ := by
        calc ‖v₁ - v₂‖ = ‖(v₁ - z₁) + (z₁ - z₂) + (z₂ - v₂)‖ := by congr 1; abel
          _ ≤ ‖(v₁ - z₁) + (z₁ - z₂)‖ + ‖z₂ - v₂‖ := norm_add_le _ _
      have h2 : ‖(v₁ - z₁) + (z₁ - z₂)‖ ≤ ‖v₁ - z₁‖ + ‖z₁ - z₂‖ := norm_add_le _ _
      linarith only [h1, h2]
    rw [norm_sub_rev v₁ z₁] at htri1
    linarith only [htri1, hzv₁_le, hzv₂_le]
  have hv₁v₂_sq : ‖v₁ - v₂‖ ^ 2 ≤
      16 * ε' + 16 * sε' * η + 4 * η ^ 2 + 4 * sε' + 2 * η +
        (1 + 4 * sε' + 2 * η) * ‖z₁ - z₂‖ ^ 2 := by
    have h1 : ‖v₁ - v₂‖ ^ 2 ≤ (4 * sε' + 2 * η + ‖z₁ - z₂‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hv₁v₂_le
    have h2 : 2 * ‖z₁ - z₂‖ ≤ 1 + ‖z₁ - z₂‖ ^ 2 := by
      have : 0 ≤ (‖z₁ - z₂‖ - 1) ^ 2 := sq_nonneg _
      linarith only [this, show (‖z₁ - z₂‖ - 1) ^ 2 = ‖z₁ - z₂‖ ^ 2 - 2 * ‖z₁ - z₂‖ + 1 by ring]
    have h3 : (4 * sε' + 2 * η) * (2 * ‖z₁ - z₂‖) ≤
        (4 * sε' + 2 * η) * (1 + ‖z₁ - z₂‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h1, h3, hsε'_sq,
      show (4 * sε' + 2 * η + ‖z₁ - z₂‖) ^ 2 =
        16 * sε' ^ 2 + 16 * sε' * η + 4 * η ^ 2 + (4 * sε' + 2 * η) * (2 * ‖z₁ - z₂‖) +
          ‖z₁ - z₂‖ ^ 2 by ring,
      show (4 * sε' + 2 * η) * (1 + ‖z₁ - z₂‖ ^ 2) + ‖z₁ - z₂‖ ^ 2 =
        4 * sε' + 2 * η + (1 + 4 * sε' + 2 * η) * ‖z₁ - z₂‖ ^ 2 by ring]
  -- Young-type bound `|⟪z, vᵢ - zᵢ⟫| ≤ (sε' + η / 2) * ‖z‖ ^ 2 / 2 + 2 * sε' + η`
  have hyoung : ∀ (z : H) (i : Fin 2),
      |⟪z, (if i = 0 then v₁ - z₁ else v₂ - z₂)⟫| ≤
        (sε' + η / 2) * (‖z‖ ^ 2 / 2) + 2 * sε' + η := by
    intro z i
    set dvec : H := if i = 0 then v₁ - z₁ else v₂ - z₂
    have hd_le : ‖dvec‖ ≤ 2 * sε' + η := by
      fin_cases i
      · dsimp [dvec]; rw [norm_sub_rev]; exact hzv₁_le
      · dsimp [dvec]; rw [norm_sub_rev]; exact hzv₂_le
    set τ : ℝ := sε' + η / 2
    have hτ_pos : 0 < τ := by dsimp [τ]; positivity
    have hcs : |⟪z, dvec⟫| ≤ ‖z‖ * ‖dvec‖ := abs_real_inner_le_norm z dvec
    have hamgm : ‖z‖ * ‖dvec‖ ≤ τ * (‖z‖ ^ 2 / 2) + ‖dvec‖ ^ 2 / (2 * τ) := by
      have hsq : 0 ≤ (τ * ‖z‖ - ‖dvec‖) ^ 2 := sq_nonneg _
      have hmul :
          (2 * τ) * (‖z‖ * ‖dvec‖) ≤ (2 * τ) * (τ * (‖z‖ ^ 2 / 2) + ‖dvec‖ ^ 2 / (2 * τ)) := by
        have hcancel : (2 * τ) * (‖dvec‖ ^ 2 / (2 * τ)) = ‖dvec‖ ^ 2 :=
          mul_div_cancel₀ _ (by positivity)
        linarith only [hsq, hcancel,
          show (τ * ‖z‖ - ‖dvec‖) ^ 2 =
            τ ^ 2 * ‖z‖ ^ 2 - (2 * τ) * (‖z‖ * ‖dvec‖) + ‖dvec‖ ^ 2 by ring,
          show (2 * τ) * (τ * (‖z‖ ^ 2 / 2)) = τ ^ 2 * ‖z‖ ^ 2 by ring]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have hdiv_d : ‖dvec‖ ^ 2 / (2 * τ) ≤ 2 * sε' + η := by
      have h1 : ‖dvec‖ ^ 2 ≤ (2 * sε' + η) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hd_le
      have h2 : (2 * sε' + η) ^ 2 = (2 * τ) * (2 * sε' + η) := by dsimp [τ]; ring
      rw [div_le_iff₀ (by positivity)]
      linarith only [h1, h2]
    linarith only [hcs, hamgm, hdiv_d]
  -- Upper bound on `⟪w₁ - w₂, v₁ - v₂⟫`
  have hw_diff_eq : w₁ - w₂ = (err₂ - err₁) + (x₁ - x₂) - (z₁ - z₂) := by
    dsimp [w₁, w₂]; abel
  have hb_term :
      ⟪err₂ - err₁, v₁ - v₂⟫ ≤
        24 * ε' + 20 * sε' * η + 4 * η ^ 2 + (6 * sε' + 2 * η) * ‖z₁ - z₂‖ := by
    have hb_norm : ‖err₂ - err₁‖ ≤ 6 * sε' + 2 * η := by
      have herr₁_le : ‖err₁‖ ≤ 3 * Real.sqrt ε₁' + η := herr₁_norm
      have herr₂_le : ‖err₂‖ ≤ 3 * Real.sqrt ε₂' + η := herr₂_norm
      calc ‖err₂ - err₁‖ ≤ ‖err₂‖ + ‖err₁‖ := norm_sub_le _ _
        _ ≤ (3 * Real.sqrt ε₂' + η) + (3 * Real.sqrt ε₁' + η) := add_le_add herr₂_le herr₁_le
        _ ≤ 6 * sε' + 2 * η := by linarith only [hsε₁'_le, hsε₂'_le]
    calc ⟪err₂ - err₁, v₁ - v₂⟫
        ≤ (6 * sε' + 2 * η) * ‖v₁ - v₂‖ :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb_norm (norm_nonneg _))
      _ ≤ (6 * sε' + 2 * η) * (4 * sε' + 2 * η + ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left hv₁v₂_le (by positivity)
      _ = 24 * ε' + 20 * sε' * η + 4 * η ^ 2 + (6 * sε' + 2 * η) * ‖z₁ - z₂‖ := by
          linear_combination 24 * hsε'_sq
  have hxz_decomp :
      ⟪x₁ - x₂, v₁ - v₂⟫ - ⟪z₁ - z₂, v₁ - v₂⟫ =
        ⟪x₁ - x₂, v₁ - z₁⟫ + ⟪x₁ - x₂, z₁ - z₂⟫ + ⟪x₁ - x₂, z₂ - v₂⟫ -
          ⟪z₁ - z₂, v₁ - z₁⟫ - ‖z₁ - z₂‖ ^ 2 - ⟪z₁ - z₂, z₂ - v₂⟫ := by
    have hv12 : v₁ - v₂ = (v₁ - z₁) + (z₁ - z₂) + (z₂ - v₂) := by abel
    rw [hv12, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq]
    ring
  have hy1 := (le_abs_self _).trans (hyoung (x₁ - x₂) 0)
  have hy2 := (neg_le_abs _).trans (hyoung (x₁ - x₂) 1)
  have hy3 := (neg_le_abs _).trans (hyoung (z₁ - z₂) 0)
  have hy4 := (le_abs_self _).trans (hyoung (z₁ - z₂) 1)
  simp only [ite_true, one_ne_zero, ite_false] at hy1 hy2 hy3 hy4
  have hy2' : ⟪x₁ - x₂, z₂ - v₂⟫ ≤ (sε' + η / 2) * (‖x₁ - x₂‖ ^ 2 / 2) + 2 * sε' + η := by
    have : z₂ - v₂ = -(v₂ - z₂) := by abel
    rw [this, inner_neg_right]; exact hy2
  have hy3' : -⟪z₁ - z₂, v₁ - z₁⟫ ≤ (sε' + η / 2) * (‖z₁ - z₂‖ ^ 2 / 2) + 2 * sε' + η := hy3
  have hy4' : -⟪z₁ - z₂, z₂ - v₂⟫ ≤ (sε' + η / 2) * (‖z₁ - z₂‖ ^ 2 / 2) + 2 * sε' + η := by
    have : z₂ - v₂ = -(v₂ - z₂) := by abel
    rw [this, inner_neg_right, neg_neg]; exact hy4
  have hlin_z : (6 * sε' + 2 * η) * ‖z₁ - z₂‖ ≤
      3 * sε' + η + (3 * sε' + η) * ‖z₁ - z₂‖ ^ 2 := by
    have h2 : 2 * ‖z₁ - z₂‖ ≤ 1 + ‖z₁ - z₂‖ ^ 2 := by
      have : 0 ≤ (‖z₁ - z₂‖ - 1) ^ 2 := sq_nonneg _
      linarith only [this, show (‖z₁ - z₂‖ - 1) ^ 2 = ‖z₁ - z₂‖ ^ 2 - 2 * ‖z₁ - z₂‖ + 1 by ring]
    have h3 : (3 * sε' + η) * (2 * ‖z₁ - z₂‖) ≤ (3 * sε' + η) * (1 + ‖z₁ - z₂‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h3,
      show (6 * sε' + 2 * η) * ‖z₁ - z₂‖ = (3 * sε' + η) * (2 * ‖z₁ - z₂‖) by ring,
      show (3 * sε' + η) * (1 + ‖z₁ - z₂‖ ^ 2) =
        3 * sε' + η + (3 * sε' + η) * ‖z₁ - z₂‖ ^ 2 by ring]
  have hw_upper : ⟪w₁ - w₂, v₁ - v₂⟫ ≤
      24 * ε' + 20 * sε' * η + 4 * η ^ 2 + 11 * sε' + 5 * η +
        (sε' + η / 2) * ‖x₁ - x₂‖ ^ 2 + ⟪x₁ - x₂, z₁ - z₂⟫ -
          (1 - 4 * sε' - 3 * η / 2) * ‖z₁ - z₂‖ ^ 2 := by
    rw [hw_diff_eq, inner_sub_left, inner_add_left]
    linarith only [hb_term, hxz_decomp, hy1, hy2', hy3', hy4', hlin_z,
      show ((sε' + η / 2) * (‖x₁ - x₂‖ ^ 2 / 2) + 2 * sε' + η) +
          ((sε' + η / 2) * (‖x₁ - x₂‖ ^ 2 / 2) + 2 * sε' + η) +
          ((sε' + η / 2) * (‖z₁ - z₂‖ ^ 2 / 2) + 2 * sε' + η) +
          ((sε' + η / 2) * (‖z₁ - z₂‖ ^ 2 / 2) + 2 * sε' + η) - ‖z₁ - z₂‖ ^ 2 +
          (3 * sε' + η + (3 * sε' + η) * ‖z₁ - z₂‖ ^ 2) =
        11 * sε' + 5 * η + (sε' + η / 2) * ‖x₁ - x₂‖ ^ 2 -
          (1 - 4 * sε' - 3 * η / 2) * ‖z₁ - z₂‖ ^ 2 by ring]
  have hrho_v : -(denom / ρ.toReal) *
      (16 * ε' + 16 * sε' * η + 4 * η ^ 2 + 4 * sε' + 2 * η +
        (1 + 4 * sε' + 2 * η) * ‖z₁ - z₂‖ ^ 2) ≤
      -(denom / ρ.toReal) * ‖v₁ - v₂‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hv₁v₂_sq (by positivity : 0 ≤ denom / ρ.toReal)
    linarith only [hm]
  -- Final algebraic rearrangement matching Proposition 2.9(b)
  have h_unused_hx :
      x₁ ∈ scaledEnlargement γ ρ S ∧ x₂ ∈ scaledEnlargement γ ρ S ∧ γ ∈ Set.Ioo 0 1 :=
    ⟨hx₁, hx₂, hγ⟩
  clear h_unused_hx
  have hε'_sub : ε' = sε' * sε' := by rw [← sq, hsε'_sq]
  have hη_sub : η ^ 2 = η * η := sq η
  rw [hε'_sub, hη_sub] at hw_upper hrho_v
  simp only [div_eq_mul_inv, one_mul] at hhypo_mul hw_upper hrho_v ⊢
  have h_lhs :
      (1 - (α * ρ.toReal⁻¹ + 4 * sε' * (1 + ρ.toReal⁻¹) + 3 * η * 2⁻¹ +
        ((4 * sε' + α) * ρ.toReal⁻¹) * (4 * sε' + 2 * η))) * ‖z₁ - z₂‖ ^ 2 =
      (1 - 4 * sε' - 3 * η * 2⁻¹) * ‖z₁ - z₂‖ ^ 2 -
        (denom * ρ.toReal⁻¹) * ((1 + 4 * sε' + 2 * η) * ‖z₁ - z₂‖ ^ 2) := by
    dsimp [denom]; ring
  have h_rhs :
      ((denom * ρ.toReal⁻¹) * (16 * sε' + 16 * η + 4) + 24 * sε' + 20 * η + 11) * sε' +
        ((denom * ρ.toReal⁻¹) * (4 * η + 2) + 4 * η + 5) * η =
      24 * (sε' * sε') + 20 * sε' * η + 4 * (η * η) + 11 * sε' + 5 * η +
        (denom * ρ.toReal⁻¹) *
          (16 * (sε' * sε') + 16 * sε' * η + 4 * (η * η) + 4 * sε' + 2 * η) := by
    dsimp [denom]; ring
  linarith only [hhypo_mul, hw_upper, hrho_v, h_lhs, h_rhs]

end ApproxProjStability

end Papers.arxiv_2501_04781
