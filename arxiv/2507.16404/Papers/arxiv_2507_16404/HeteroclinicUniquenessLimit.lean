module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Anglada Lloveras, M. Aguareles, E.
   Barrabés, "Analysis of travelling wave equations in sorption processes", arXiv:2507.16404
   (v3), https://arxiv.org/abs/2507.16404. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16404.HeteroclinicPersistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Global Uniqueness and Singular-Perturbation `O(Pe⁻¹)` Limit of Heteroclinic Waves

Formalization of the global uniqueness and singular-perturbation `Pe⁻¹ → 0⁺` convergence results
for the heteroclinic travelling-wave solutions of J. Anglada Lloveras, M. Aguareles, and E.
Barrabés, *Analysis of travelling-wave equations in sorption processes* (`arXiv:2507.16404v3`):

1. **Automatic trapping-lens confinement and global uniqueness (`Pe⁻¹ > 0`)**:
   - `mem_trappingLens_of_heteroclinic`: every heteroclinic solution `(F, G)` of `\eqref{eq:TW}`
     with `v = 1 / (q_e + Da)` and `(F, G) ∈ (0, 1) × (0, 1)` satisfies
     `G = coupledProfileG q_e Da PeInv F`, lies inside `InTrappingLens α q_e m n` everywhere on
     `ℝ`, and is strictly decreasing in both components (`StrictAnti F`, `StrictAnti G`);
   - `heteroclinic_eq_of_eq_half` and `existsUnique_heteroclinic_travellingWaveSystem`: global
     uniqueness (and unique existence) of the heteroclinic solution normalized by `F(0) = 1 / 2`;
   - `heteroclinic_unique_up_to_shift`: uniqueness of unnormalized heteroclinic solutions up to
     a unique spatial shift `η₀ ∈ ℝ`;
   - `existsUnique_heteroclinic_secondOrderTravellingWave`: unique existence for the second-order
     ODE `\eqref{eq:ODE2n}` with `\eqref{eq:BC_F}` and `F(0) = 1 / 2`.
2. **Uniform derivative bound and `O(Pe⁻¹)` convergence to leading order (`Pe⁻¹ → 0⁺`)**:
   - `heteroclinic_deriv_bound`: uniform derivative bound `-((q_e + Da) / q_e) < F'(η) < 0`
     independent of `Pe⁻¹ > 0`;
   - `heteroclinic_sub_leadingOrder_linear_bound`: explicit Grönwall pointwise error bound
     `|F(η) - F₀(η)| ≤ (C₀ + C₁ * |η|) * exp(L * |η|) * Pe⁻¹`;
   - `tendsto_uniform_heteroclinic_to_leadingOrder`: global uniform convergence
     `sup_{η ∈ ℝ} |F(η) - F₀(η)| → 0` as `Pe⁻¹ → 0⁺`;
   - `profileL2Error_le_mul_peInv`: linear `O(Pe⁻¹)` convergence `profileL2Error η_star F F₀ ≤
     C * Pe⁻¹` for the Section 4 truncated `L²` profile discrepancy `\eqref{eq:ePe}`.

## Main declarations

* `Papers.«arxiv-2507.16404».mem_trappingLens_of_heteroclinic`
* `Papers.«arxiv-2507.16404».heteroclinic_eq_of_eq_half`
* `Papers.«arxiv-2507.16404».existsUnique_heteroclinic_travellingWaveSystem`
* `Papers.«arxiv-2507.16404».heteroclinic_unique_up_to_shift`
* `Papers.«arxiv-2507.16404».existsUnique_heteroclinic_secondOrderTravellingWave`
* `Papers.«arxiv-2507.16404».heteroclinic_deriv_bound`
* `Papers.«arxiv-2507.16404».heteroclinic_sub_leadingOrder_linear_bound`
* `Papers.«arxiv-2507.16404».tendsto_uniform_heteroclinic_to_leadingOrder`
* `Papers.«arxiv-2507.16404».profileL2Error_le_mul_peInv`

## Source correspondence

- `main.tex` (`arXiv:2507.16404v3`), lines 204, 298, 562, 604,
  750, 752, `\eqref{eq:TW}`, `\eqref{eq:GF}`, `\eqref{eq:ODE2n}`, `\eqref{eq:BC_F}`, and
  `\eqref{eq:ePe}`.
-/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology intervalIntegral

namespace Papers.arxiv_2507_16404

section UniquenessAndLimit

/-! ### 1. Automatic Trapping-Lens Confinement and Global Uniqueness (`Pe⁻¹ > 0`) -/

private lemma nonpos_of_nonpos_of_deriv_neg {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hneg : ∀ x : ℝ, f x ≤ 0 → f' x < 0)
    {x₀ : ℝ} (hx₀ : f x₀ ≤ 0) : ∀ x : ℝ, x₀ ≤ x → f x ≤ 0 := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt
  intro x₁ hx₀₁
  by_contra hpos
  push Not at hpos
  let S : Set ℝ := Icc x₀ x₁ ∩ {x : ℝ | f x ≤ 0}
  have hS_comp : IsCompact S := isCompact_Icc.inter_right (isClosed_le hf_cont continuous_const)
  obtain ⟨x_last, hxl_mem, hxl_max⟩ :=
    hS_comp.exists_isMaxOn ⟨x₀, left_mem_Icc.mpr hx₀₁, hx₀⟩ continuous_id.continuousOn
  have hxl_lt : x_last < x₁ :=
    lt_of_le_of_ne hxl_mem.1.2 fun heq ↦ (heq ▸ hxl_mem.2).not_gt hpos
  have hf_xl : f x_last = 0 := by
    refine le_antisymm hxl_mem.2 ?_
    by_contra hlt0
    push Not at hlt0
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hxl_lt.le hf_cont.continuousOn
      ⟨hlt0.le, hpos.le⟩
    have hu_ne : u ≠ x_last := fun heq ↦ by linarith [heq ▸ hu_eq]
    exact (lt_of_le_of_ne hu_mem.1 hu_ne.symm).not_ge
      (hxl_max ⟨⟨hxl_mem.1.1.trans hu_mem.1, hu_mem.2⟩, hu_eq.le⟩)
  have hd_neg : f' x_last < 0 := hneg x_last hxl_mem.2
  have hsl := (hasDerivAt_iff_tendsto_slope.mp (hf x_last)).mono_left
    (nhdsWithin_mono x_last fun u (hu : u ∈ Ioi x_last) ↦ ne_of_gt hu)
  have hne : (𝓝[>] x_last).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨u, ⟨hsl_neg, hu_gt⟩, hu_lt⟩ :=
    (((hsl.eventually (Iio_mem_nhds hd_neg)).and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hxl_lt))).exists
  rw [slope_def_field, hf_xl, sub_zero] at hsl_neg
  have hfu_neg : f u < 0 :=
    (div_neg_iff.mp hsl_neg).resolve_left (fun h ↦ (sub_pos.mpr hu_gt).not_gt h.2) |>.1
  exact hu_gt.not_ge (hxl_max ⟨⟨hxl_mem.1.1.trans hu_gt.le, hu_lt.le⟩, hfu_neg.le⟩)

private lemma heteroclinic_system_derivs {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hq0 : 0 < q_e) (m n : ℕ) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G)
    (hBC : HasTravellingWaveAsymptotics F G 1 q_e 0 0) :
    G = coupledProfileG q_e Da PeInv F ∧
    (∀ η : ℝ, HasDerivAt F (1 / (PeInv * (q_e + Da)) * (q_e * F η - G η)) η) ∧
    (∀ η : ℝ, HasDerivAt G (-(q_e + Da) * lensPolyQ α m n (F η) (G η)) η) := by
  have hqDa : 0 < q_e + Da := by linarith
  obtain ⟨_, _, hF_top, hG_top, _, hF'_top⟩ := hBC
  have hG_eq : G = coupledProfileG q_e Da PeInv F :=
    eq_coupledProfileG_of_isTravellingWaveSystemSol hqDa.ne' m n hTW hF_top hG_top hF'_top
  refine ⟨hG_eq, fun η ↦ ?_, fun η ↦ ?_⟩
  · obtain ⟨hF1, _, _, _, _⟩ := hTW η
    have hGη : G η = q_e * F η - PeInv * (q_e + Da) * deriv F η := by
      rw [hG_eq, coupledProfileG_apply]
    have hd_eq : deriv F η = 1 / (PeInv * (q_e + Da)) * (q_e * F η - G η) := by
      rw [hGη]; field_simp [hPe.ne', hqDa.ne']; ring
    exact hd_eq ▸ hF1
  · obtain ⟨_, _, hG1, _, heq2⟩ := hTW η
    rw [travellingWaveSpeed_def] at heq2
    have hd_eq : deriv G η = -(q_e + Da) * lensPolyQ α m n (F η) (G η) := by
      rw [lensPolyQ_def]
      have hsc := congr_arg (fun z ↦ -(q_e + Da) * z) heq2
      have hlhs : -(q_e + Da) * (-(1 / (q_e + Da)) * deriv G η) = deriv G η := by
        field_simp [hqDa.ne']
      linarith
    exact hd_eq ▸ hG1

private lemma hasDerivAt_lensPolyQ_comp {F G : ℝ → ℝ} {F' G' : ℝ} (α : ℝ) (m n : ℕ) (η : ℝ)
    (hF : HasDerivAt F F' η) (hG : HasDerivAt G G' η) :
    HasDerivAt (fun s : ℝ ↦ lensPolyQ α m n (F s) (G s))
      (α * ((m : ℝ) * F η ^ (m - 1) * F') * (1 - G η) ^ n +
        α * F η ^ m * ((n : ℝ) * (1 - G η) ^ (n - 1) * (-G')) -
        (1 - α) * ((n : ℝ) * G η ^ (n - 1) * G')) η := by
  have hym : HasDerivAt (fun s : ℝ ↦ F s ^ m) ((m : ℝ) * F η ^ (m - 1) * F') η := by
    simpa [Function.comp_def] using (hasDerivAt_pow m (F η)).comp η hF
  have h1w : HasDerivAt (fun s : ℝ ↦ (1 - G s) ^ n)
      ((n : ℝ) * (1 - G η) ^ (n - 1) * (-G')) η := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - G s) (-G') η := by
      convert (hasDerivAt_const η (1 : ℝ)).sub hG using 1; ring
    simpa [Function.comp_def] using (hasDerivAt_pow n (1 - G η)).comp η hsub
  have hwn : HasDerivAt (fun s : ℝ ↦ G s ^ n) ((n : ℝ) * G η ^ (n - 1) * G') η := by
    simpa [Function.comp_def] using (hasDerivAt_pow n (G η)).comp η hG
  convert ((hym.const_mul α).mul h1w).sub (hwn.const_mul (1 - α)) using 1
  ext s; rw [lensPolyQ_def]; rfl

/-- **Automatic Trapping-Lens Confinement (`main.tex` line 298)**: for every `Pe⁻¹ > 0`, any
heteroclinic solution `(F, G)` of `\eqref{eq:TW}` with `v = 1 / (q_e + Da)` and
`(F, G) ∈ (0, 1) × (0, 1)` satisfies `G = coupledProfileG q_e Da PeInv F`, lies strictly inside
the planar trapping lens `InTrappingLens α q_e m n` for all `η ∈ ℝ`, and is strictly decreasing
in both components. -/
theorem mem_trappingLens_of_heteroclinic {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G)
    (hF_Ioo : ∀ η : ℝ, F η ∈ Ioo 0 1) (hG_Ioo : ∀ η : ℝ, G η ∈ Ioo 0 1)
    (hBC : HasTravellingWaveAsymptotics F G 1 q_e 0 0) :
    G = coupledProfileG q_e Da PeInv F ∧
    (∀ η : ℝ, InTrappingLens α q_e m n (F η, G η)) ∧
    StrictAnti F ∧
    StrictAnti G := by
  have hn : 1 ≤ n := hm.trans hmn
  have hqDa : 0 < q_e + Da := by linarith
  have hc1_pos : 0 < 1 / (PeInv * (q_e + Da)) := by positivity
  obtain ⟨hG_eq, hF_deriv, hG_deriv⟩ := heteroclinic_system_derivs hDa hPe hq0 m n hTW hBC
  obtain ⟨_, _, hF_top, hG_top, _, _⟩ := hBC
  have hG_lt_qe : ∀ η : ℝ, G η < q_e := by
    intro η₀
    by_contra hge
    push Not at hge
    have hstay : ∀ η : ℝ, η₀ ≤ η → q_e - G η ≤ 0 := by
      refine nonpos_of_nonpos_of_deriv_neg
        (f := fun η ↦ q_e - G η)
        (f' := fun η ↦ (q_e + Da) * lensPolyQ α m n (F η) (G η))
        (fun η ↦ ?_) (fun η hle ↦ ?_) (sub_nonpos.mpr hge)
      · convert (hasDerivAt_const η q_e).sub (hG_deriv η) using 1; ring
      · have hQ_neg : lensPolyQ α m n (F η) (G η) < 0 := by
          rcases eq_or_lt_of_le (sub_nonpos.mp hle) with heq | hlt
          · rw [← heq]
            exact lensPolyQ_neg_at_qe hα0 hα1 hq0 hq1 hm hsips (hF_Ioo η).1 (hF_Ioo η).2
          · exact (lensPolyQ_strictAnti_w hα0 hα1 hn (hF_Ioo η).1.le hq0.le
              (hG_Ioo η).2.le hlt).trans
              (lensPolyQ_neg_at_qe hα0 hα1 hq0 hq1 hm hsips (hF_Ioo η).1 (hF_Ioo η).2)
        exact mul_neg_of_pos_of_neg hqDa hQ_neg
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hG_top.eventually (Iio_mem_nhds hq0))
    have hlt1 := hN (max η₀ N) (le_max_right η₀ N)
    linarith [hstay (max η₀ N) (le_max_left η₀ N)]
  have hf1_pos : ∀ η : ℝ, 0 < G η - q_e * F η := by
    intro η₀
    by_contra hle
    push Not at hle
    have hstay : ∀ η : ℝ, η₀ ≤ η → G η - q_e * F η ≤ 0 := by
      refine nonpos_of_nonpos_of_deriv_neg
        (f := fun η ↦ G η - q_e * F η)
        (f' := fun η ↦ -(q_e + Da) * lensPolyQ α m n (F η) (G η) -
          q_e * (1 / (PeInv * (q_e + Da)) * (q_e * F η - G η)))
        (fun η ↦ (hG_deriv η).sub ((hF_deriv η).const_mul q_e))
        (fun η hle' ↦ ?_) hle
      have hG_le : G η ≤ q_e * F η := sub_nonpos.mp hle'
      have hqy_lt1 : q_e * F η ≤ 1 := by nlinarith [hq1, (hF_Ioo η).2]
      have hQ_pos : 0 < lensPolyQ α m n (F η) (G η) := by
        have hQ_qey : 0 < lensPolyQ α m n (F η) (q_e * F η) := by
          rw [lensPolyQ_at_qey m n hq0.ne']
          exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hq0 n))
            (leadingOrderPoly_neg_of_mem_Ioo hα0 hα1 hq0 hq1 hm hmn hsips
              (hF_Ioo η).1 (hF_Ioo η).2)
        rcases eq_or_lt_of_le hG_le with heq | hlt
        · rwa [heq]
        · exact hQ_qey.trans (lensPolyQ_strictAnti_w hα0 hα1 hn (hF_Ioo η).1.le
            (hG_Ioo η).1.le hqy_lt1 hlt)
      have ht1 : -(q_e + Da) * lensPolyQ α m n (F η) (G η) < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr hqDa) hQ_pos
      have ht2 : 0 ≤ q_e * (1 / (PeInv * (q_e + Da)) * (q_e * F η - G η)) :=
        mul_nonneg hq0.le (mul_nonneg hc1_pos.le (sub_nonneg.mpr hG_le))
      linarith
    have hF_mono : MonotoneOn F (Ici η₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici η₀)
        (continuous_iff_continuousAt.mpr fun η ↦ (hF_deriv η).continuousAt).continuousOn
        (fun η _ ↦ (hF_deriv η).differentiableAt.differentiableWithinAt) fun η hη ↦ ?_
      rw [(hF_deriv η).deriv]
      exact mul_nonneg hc1_pos.le (by linarith [hstay η (interior_subset hη)])
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hF_top.eventually (Iio_mem_nhds (hF_Ioo η₀).1))
    have hlt1 := hN (max η₀ N) (le_max_right η₀ N)
    have hle_F := hF_mono self_mem_Ici (le_max_left η₀ N) (le_max_left η₀ N)
    linarith
  have hf2_pos : ∀ η : ℝ, 0 < lensPolyQ α m n (F η) (G η) := by
    intro η₀
    by_contra hle
    push Not at hle
    have hstay : ∀ η : ℝ, η₀ ≤ η → lensPolyQ α m n (F η) (G η) ≤ 0 := by
      refine nonpos_of_nonpos_of_deriv_neg
        (fun η ↦ hasDerivAt_lensPolyQ_comp α m n η (hF_deriv η) (hG_deriv η))
        (fun η hQ_le ↦ ?_) hle
      have hv1_neg : 1 / (PeInv * (q_e + Da)) * (q_e * F η - G η) < 0 :=
        mul_neg_of_pos_of_neg hc1_pos (by linarith [hf1_pos η])
      have hv2_nonneg : 0 ≤ -(q_e + Da) * lensPolyQ α m n (F η) (G η) :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hqDa.le) hQ_le
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht1 : α * ((m : ℝ) * F η ^ (m - 1) *
          (1 / (PeInv * (q_e + Da)) * (q_e * F η - G η))) * (1 - G η) ^ n < 0 :=
        mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hα0
            (mul_neg_of_pos_of_neg (mul_pos hm_pos (pow_pos (hF_Ioo η).1 _)) hv1_neg))
          (pow_pos (by linarith [(hG_Ioo η).2]) n)
      have ht2 : α * F η ^ m * ((n : ℝ) * (1 - G η) ^ (n - 1) *
          (-(-(q_e + Da) * lensPolyQ α m n (F η) (G η)))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hα0.le (pow_nonneg (hF_Ioo η).1.le m))
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hn_pos.le (pow_nonneg (by linarith [(hG_Ioo η).2]) _))
            (neg_nonpos.mpr hv2_nonneg))
      have ht3 : 0 ≤ (1 - α) * ((n : ℝ) * G η ^ (n - 1) *
          (-(q_e + Da) * lensPolyQ α m n (F η) (G η))) :=
        mul_nonneg (by linarith)
          (mul_nonneg (mul_nonneg hn_pos.le (pow_nonneg (hG_Ioo η).1.le _)) hv2_nonneg)
      linarith
    have hG_mono : MonotoneOn G (Ici η₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici η₀)
        (continuous_iff_continuousAt.mpr fun η ↦ (hG_deriv η).continuousAt).continuousOn
        (fun η _ ↦ (hG_deriv η).differentiableAt.differentiableWithinAt) fun η hη ↦ ?_
      rw [(hG_deriv η).deriv]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hqDa.le)
        (hstay η (interior_subset hη))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hG_top.eventually (Iio_mem_nhds (hG_Ioo η₀).1))
    have hlt1 := hN (max η₀ N) (le_max_right η₀ N)
    have hle_G := hG_mono self_mem_Ici (le_max_left η₀ N) (le_max_left η₀ N)
    linarith
  have hall_lens : ∀ η : ℝ, InTrappingLens α q_e m n (F η, G η) := fun η ↦
    (inTrappingLens_iff α q_e m n (F η, G η)).mpr
      ⟨hF_Ioo η, ⟨(hG_Ioo η).1, hG_lt_qe η⟩, hf1_pos η, hf2_pos η⟩
  have hF_anti : StrictAnti F := by
    intro a b hab
    obtain ⟨ξ, _, hs⟩ := exists_deriv_eq_slope F hab
      (fun x _ ↦ (hF_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF_deriv x).differentiableAt.differentiableWithinAt)
    have hneg : deriv F ξ < 0 := by
      rw [(hF_deriv ξ).deriv]
      exact mul_neg_of_pos_of_neg hc1_pos (by linarith [hf1_pos ξ])
    rw [hs, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hneg
    linarith
  have hG_anti : StrictAnti G := by
    intro a b hab
    obtain ⟨ξ, _, hs⟩ := exists_deriv_eq_slope G hab
      (fun x _ ↦ (hG_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hG_deriv x).differentiableAt.differentiableWithinAt)
    have hneg : deriv G ξ < 0 := by
      rw [(hG_deriv ξ).deriv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hqDa) (hf2_pos ξ)
    rw [hs, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hneg
    linarith
  exact ⟨hG_eq, hall_lens, hF_anti, hG_anti⟩

private lemma exists_preimage_Ioo_of_strictAnti {F : ℝ → ℝ} (hcont : Continuous F)
    (hanti : StrictAnti F) (hbot : Tendsto F atBot (𝓝 1)) (htop : Tendsto F atTop (𝓝 0))
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : ∃ x : ℝ, F x = y := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hbot.eventually (Ioi_mem_nhds hy.2))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (htop.eventually (Iio_mem_nhds hy.1))
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have hle := hanti.antitone hlt.le
    linarith [ha a le_rfl, hb b le_rfl]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hab hcont.continuousOn
    ⟨(hb b le_rfl).le, (ha a le_rfl).le⟩
  exact ⟨x, hx⟩

private lemma eq_of_heteroclinic_G0_eq {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hq0 : 0 < q_e) (m n : ℕ) {F₁ G₁ F₂ G₂ : ℝ → ℝ}
    (hTW₁ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₁ G₁)
    (hF₁_0 : F₁ 0 = 1 / 2)
    (hF₁_Ioo : ∀ η : ℝ, F₁ η ∈ Ioo 0 1) (hG₁_Ioo : ∀ η : ℝ, G₁ η ∈ Ioo 0 1)
    (hBC₁ : HasTravellingWaveAsymptotics F₁ G₁ 1 q_e 0 0)
    (hTW₂ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₂ G₂)
    (hF₂_0 : F₂ 0 = 1 / 2)
    (hF₂_Ioo : ∀ η : ℝ, F₂ η ∈ Ioo 0 1) (hG₂_Ioo : ∀ η : ℝ, G₂ η ∈ Ioo 0 1)
    (hBC₂ : HasTravellingWaveAsymptotics F₂ G₂ 1 q_e 0 0)
    (hG0_eq : G₁ 0 = G₂ 0) :
    F₁ = F₂ ∧ G₁ = G₂ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_clampedPlanarField Da PeInv α q_e m n
  let V := clampedPlanarField Da PeInv α q_e m n
  have hsol_global : ∀ (F G : ℝ → ℝ),
      IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G →
      (∀ η : ℝ, F η ∈ Ioo 0 1) → (∀ η : ℝ, G η ∈ Ioo 0 1) →
      HasTravellingWaveAsymptotics F G 1 q_e 0 0 →
      (fun η : ℝ ↦ (F η, G η)) = ODE.globalSolution V hK (F 0, G 0) := by
    intro F G hTW hF_Ioo hG_Ioo hBC
    obtain ⟨_, hF_deriv, hG_deriv⟩ := heteroclinic_system_derivs hDa hPe hq0 m n hTW hBC
    refine ODE.eq_globalSolution V hK fun η ↦ ?_
    have hbox : (F η, G η).1 ∈ Icc (-1 : ℝ) 2 ∧ (F η, G η).2 ∈ Icc (-1 : ℝ) 2 :=
      ⟨⟨by linarith [(hF_Ioo η).1], by linarith [(hF_Ioo η).2]⟩,
       ⟨by linarith [(hG_Ioo η).1], by linarith [(hG_Ioo η).2]⟩⟩
    have hv : V (F η, G η) =
        (1 / (PeInv * (q_e + Da)) * (q_e * F η - G η),
          -(q_e + Da) * lensPolyQ α m n (F η) (G η)) := by
      dsimp only [V]
      rw [clampedPlanarField_def, clampBox_of_mem hbox.1 hbox.2, planarField_def, lensPolyQ_def]
      ext <;> ring
    exact hv ▸ (hF_deriv η).prodMk (hG_deriv η)
  have h1 := hsol_global F₁ G₁ hTW₁ hF₁_Ioo hG₁_Ioo hBC₁
  have h2 := hsol_global F₂ G₂ hTW₂ hF₂_Ioo hG₂_Ioo hBC₂
  have hinit : (F₁ 0, G₁ 0) = (F₂ 0, G₂ 0) := Prod.ext (hF₁_0.trans hF₂_0.symm) hG0_eq
  have hpair_eq : (fun η : ℝ ↦ (F₁ η, G₁ η)) = fun η : ℝ ↦ (F₂ η, G₂ η) := by
    rw [h1, h2, hinit]
  exact ⟨funext fun η ↦ congrArg Prod.fst (congrFun hpair_eq η),
    funext fun η ↦ congrArg Prod.snd (congrFun hpair_eq η)⟩

private lemma exists_inverse_graph_of_heteroclinic {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G)
    (hF0 : F 0 = 1 / 2) (hF_Ioo : ∀ η : ℝ, F η ∈ Ioo 0 1)
    (hG_Ioo : ∀ η : ℝ, G η ∈ Ioo 0 1)
    (hBC : HasTravellingWaveAsymptotics F G 1 q_e 0 0) :
    ∃ w : ℝ → ℝ,
      w (1 / 2) = G 0 ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, InTrappingLens α q_e m n (y, w y)) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt w
          (PeInv * (q_e + Da) ^ 2 * lensPolyQ α m n y (w y) / (w y - q_e * y)) y) ∧
      Tendsto w (𝓝[>] 0) (𝓝 0) := by
  have hqDa : 0 < q_e + Da := by linarith
  obtain ⟨_, hall_lens, hF_anti, _⟩ :=
    mem_trappingLens_of_heteroclinic hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
      hTW hF_Ioo hG_Ioo hBC
  obtain ⟨_, hF_deriv, hG_deriv⟩ := heteroclinic_system_derivs hDa hPe hq0 m n hTW hBC
  obtain ⟨hF_bot, _, hF_top, hG_top, _, _⟩ := hBC
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun η ↦ (hF_deriv η).continuousAt
  have hex : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, F x = y := fun y hy ↦
    exists_preimage_Ioo_of_strictAnti hF_cont hF_anti hF_bot hF_top hy
  let τ : ℝ → ℝ := fun y ↦ if hy : y ∈ Ioo (0 : ℝ) 1 then Classical.choose (hex y hy) else 0
  let w : ℝ → ℝ := fun y ↦ G (τ y)
  have hτ_inv : ∀ y ∈ Ioo (0 : ℝ) 1, F (τ y) = y := by
    intro y hy
    dsimp only [τ]
    split_ifs
    exact Classical.choose_spec (hex y hy)
  have hw_half : w (1 / 2) = G 0 := by
    have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hτ0 : τ (1 / 2) = 0 := hF_anti.injective ((hτ_inv (1 / 2) hmem).trans hF0.symm)
    dsimp only [w]
    rw [hτ0]
  have hw_lens : ∀ y ∈ Ioo (0 : ℝ) 1, InTrappingLens α q_e m n (y, w y) := by
    intro y hy
    have h := hall_lens (τ y)
    rwa [hτ_inv y hy] at h
  have hw_deriv : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt w
        (PeInv * (q_e + Da) ^ 2 * lensPolyQ α m n y (w y) / (w y - q_e * y)) y := by
    intro y hy
    set x := τ y
    have hτ_cont : ContinuousAt τ y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hlt1 : F (x + ε) < y := hτ_inv y hy ▸ hF_anti (by linarith)
      have hlt2 : y < F (x - ε) := hτ_inv y hy ▸ hF_anti (by linarith)
      refine ⟨min (y - F (x + ε)) (F (x - ε) - y), lt_min (by linarith) (by linarith), ?_⟩
      intro y' hy'
      rw [Real.dist_eq] at hy' ⊢
      have h1 : F (x + ε) < y' := by
        linarith [(abs_lt.mp hy').1, min_le_left (y - F (x + ε)) (F (x - ε) - y)]
      have h2 : y' < F (x - ε) := by
        linarith [(abs_lt.mp hy').2, min_le_right (y - F (x + ε)) (F (x - ε) - y)]
      have hy'_mem : y' ∈ Ioo (0 : ℝ) 1 :=
        ⟨(hF_Ioo (x + ε)).1.trans h1, h2.trans (hF_Ioo (x - ε)).2⟩
      rw [← hτ_inv y' hy'_mem] at h1 h2
      have hx1 : τ y' < x + ε := hF_anti.lt_iff_gt.mp h1
      have hx2 : x - ε < τ y' := hF_anti.lt_iff_gt.mp h2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hFx_deriv : HasDerivAt F (1 / (PeInv * (q_e + Da)) * (q_e * y - w y)) x := by
      have h := hF_deriv x; rwa [hτ_inv y hy] at h
    have hgap : 0 < w y - q_e * y := ((inTrappingLens_iff _ _ _ _ _).mp (hw_lens y hy)).2.2.1
    have hgap2 : q_e * y - w y ≠ 0 := by linarith
    have hF'_ne : 1 / (PeInv * (q_e + Da)) * (q_e * y - w y) ≠ 0 := by positivity
    have hτ_deriv : HasDerivAt τ (1 / (PeInv * (q_e + Da)) * (q_e * y - w y))⁻¹ y :=
      HasDerivAt.of_local_left_inverse hτ_cont hFx_deriv hF'_ne
        (eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) hτ_inv)
    have hGx_deriv : HasDerivAt G (-(q_e + Da) * lensPolyQ α m n y (w y)) x := by
      have h := hG_deriv x; rwa [hτ_inv y hy] at h
    have hcomp := hGx_deriv.comp y hτ_deriv
    have hval : (-(q_e + Da) * lensPolyQ α m n y (w y)) *
        (1 / (PeInv * (q_e + Da)) * (q_e * y - w y))⁻¹ =
        PeInv * (q_e + Da) ^ 2 * lensPolyQ α m n y (w y) / (w y - q_e * y) := by
      have hinv : (1 / (PeInv * (q_e + Da)) * (q_e * y - w y))⁻¹ =
          -(PeInv * (q_e + Da)) / (w y - q_e * y) := by
        field_simp [hPe.ne', hqDa.ne', hgap.ne', hgap2]
        ring
      rw [hinv]
      ring
    exact hval ▸ hcomp
  have hw_top : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have hτ_top : Tendsto τ (𝓝[>] 0) atTop := by
      rw [tendsto_atTop]
      intro M
      filter_upwards [Ioo_mem_nhdsGT (hF_Ioo M).1] with y hy
      have hy_mem : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans (hF_Ioo M).2⟩
      have hlt : F (τ y) < F M := (hτ_inv y hy_mem).symm ▸ hy.2
      exact (hF_anti.lt_iff_gt.mp hlt).le
    exact hG_top.comp hτ_top
  exact ⟨w, hw_half, hw_lens, hw_deriv, hw_top⟩

private lemma heteroclinic_G0_le {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) {F₁ G₁ F₂ G₂ : ℝ → ℝ}
    (hTW₁ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₁ G₁)
    (hF₁_0 : F₁ 0 = 1 / 2)
    (hF₁_Ioo : ∀ η : ℝ, F₁ η ∈ Ioo 0 1) (hG₁_Ioo : ∀ η : ℝ, G₁ η ∈ Ioo 0 1)
    (hBC₁ : HasTravellingWaveAsymptotics F₁ G₁ 1 q_e 0 0)
    (hTW₂ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₂ G₂)
    (hF₂_0 : F₂ 0 = 1 / 2)
    (hF₂_Ioo : ∀ η : ℝ, F₂ η ∈ Ioo 0 1) (hG₂_Ioo : ∀ η : ℝ, G₂ η ∈ Ioo 0 1)
    (hBC₂ : HasTravellingWaveAsymptotics F₂ G₂ 1 q_e 0 0) :
    G₁ 0 ≤ G₂ 0 := by
  have hn : 1 ≤ n := hm.trans hmn
  have hqDa : 0 < q_e + Da := by linarith
  obtain ⟨w₁, hw₁_half, hw₁_lens, hw₁_deriv, hw₁_top⟩ :=
    exists_inverse_graph_of_heteroclinic hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
      hTW₁ hF₁_0 hF₁_Ioo hG₁_Ioo hBC₁
  obtain ⟨w₂, hw₂_half, hw₂_lens, hw₂_deriv, hw₂_top⟩ :=
    exists_inverse_graph_of_heteroclinic hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
      hTW₂ hF₂_0 hF₂_Ioo hG₂_Ioo hBC₂
  by_contra hlt
  push Not at hlt
  let d : ℝ → ℝ := fun y ↦ w₁ y - w₂ y
  let d' : ℝ → ℝ := fun y ↦
    PeInv * (q_e + Da) ^ 2 * lensPolyQ α m n y (w₁ y) / (w₁ y - q_e * y) -
    PeInv * (q_e + Da) ^ 2 * lensPolyQ α m n y (w₂ y) / (w₂ y - q_e * y)
  have hd_deriv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt d (d' y) y := fun y hy ↦
    (hw₁_deriv y hy).sub (hw₂_deriv y hy)
  have hd_cont : ContinuousOn d (Ioo 0 1) := fun y hy ↦
    (hd_deriv y hy).continuousAt.continuousWithinAt
  have hd_half : 0 < d (1 / 2) := by
    dsimp only [d]; rw [hw₁_half, hw₂_half]; linarith
  have hd'_neg : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < d y → d' y < 0 := by
    intro y hy hdy
    have hin₁ := (inTrappingLens_iff _ _ _ _ _).mp (hw₁_lens y hy)
    have hin₂ := (inTrappingLens_iff _ _ _ _ _).mp (hw₂_lens y hy)
    have hw21 : w₂ y < w₁ y := sub_pos.mp hdy
    have hQ_lt : lensPolyQ α m n y (w₁ y) < lensPolyQ α m n y (w₂ y) :=
      lensPolyQ_strictAnti_w hα0 hα1 hn hy.1.le hin₂.2.1.1.le
        (hin₁.2.1.2.le.trans hq1.le) hw21
    have hD_lt : w₂ y - q_e * y < w₁ y - q_e * y := by linarith
    have hdiv1 : lensPolyQ α m n y (w₁ y) / (w₁ y - q_e * y) <
        lensPolyQ α m n y (w₂ y) / (w₁ y - q_e * y) :=
      div_lt_div_of_pos_right hQ_lt hin₁.2.2.1
    have hdiv2 : lensPolyQ α m n y (w₂ y) / (w₁ y - q_e * y) <
        lensPolyQ α m n y (w₂ y) / (w₂ y - q_e * y) :=
      div_lt_div_of_pos_left hin₂.2.2.2 hin₂.2.2.1 hD_lt
    have hfac : 0 < PeInv * (q_e + Da) ^ 2 := by positivity
    dsimp only [d']
    have hdiff : lensPolyQ α m n y (w₁ y) / (w₁ y - q_e * y) -
        lensPolyQ α m n y (w₂ y) / (w₂ y - q_e * y) < 0 := by linarith
    have hrew : PeInv * (q_e + Da) ^ 2 * lensPolyQ α m n y (w₁ y) / (w₁ y - q_e * y) -
        PeInv * (q_e + Da) ^ 2 * lensPolyQ α m n y (w₂ y) / (w₂ y - q_e * y) =
        PeInv * (q_e + Da) ^ 2 * (lensPolyQ α m n y (w₁ y) / (w₁ y - q_e * y) -
          lensPolyQ α m n y (w₂ y) / (w₂ y - q_e * y)) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg hfac hdiff
  have hd_pos_Ioc : ∀ y ∈ Ioc (0 : ℝ) (1 / 2), 0 < d y := by
    intro y₁ hy₁
    by_contra hle
    push Not at hle
    have hsub : Icc y₁ (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦
      ⟨hy₁.1.trans_le hy.1, hy.2.trans_lt (by norm_num)⟩
    have hd_cont_seg : ContinuousOn d (Icc y₁ (1 / 2)) := hd_cont.mono hsub
    let S : Set ℝ := Icc y₁ (1 / 2) ∩ {y : ℝ | d y ≤ 0}
    have hS_closed : IsClosed S :=
      hd_cont_seg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic : IsClosed (Iic (0 : ℝ)))
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
    obtain ⟨y_last, hyl_mem, hyl_max⟩ :=
      hS_comp.exists_isMaxOn ⟨y₁, left_mem_Icc.mpr hy₁.2, hle⟩ continuous_id.continuousOn
    have hyl_lt : y_last < 1 / 2 :=
      lt_of_le_of_ne hyl_mem.1.2 fun heq ↦ (heq ▸ hyl_mem.2).not_gt hd_half
    have hd_yl : d y_last = 0 := by
      refine le_antisymm hyl_mem.2 ?_
      by_contra hlt0
      push Not at hlt0
      obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hyl_lt.le
        (hd_cont.mono (fun y hy ↦ hsub ⟨hyl_mem.1.1.trans hy.1, hy.2⟩))
        ⟨hlt0.le, hd_half.le⟩
      have hu_ne : u ≠ y_last := fun heq ↦ by linarith [heq ▸ hu_eq]
      exact (lt_of_le_of_ne hu_mem.1 hu_ne.symm).not_ge
        (hyl_max ⟨⟨hyl_mem.1.1.trans hu_mem.1, hu_mem.2⟩, hu_eq.le⟩)
    have hsub_yl : Icc y_last (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦
      hsub ⟨hyl_mem.1.1.trans hy.1, hy.2⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope d hyl_lt
      (hd_cont.mono hsub_yl) fun y hy ↦
        (hd_deriv y (hsub_yl (Ioo_subset_Icc_self hy))).differentiableAt.differentiableWithinAt
    rw [(hd_deriv ξ (hsub_yl (Ioo_subset_Icc_self hξ_mem))).deriv] at hξ_eq
    have hξ_pos : 0 < d ξ := by
      by_contra hξ_le
      push Not at hξ_le
      exact hξ_mem.1.not_ge
        (hyl_max ⟨⟨hyl_mem.1.1.trans hξ_mem.1.le, hξ_mem.2.le⟩, hξ_le⟩)
    have hξ_deriv_neg : d' ξ < 0 := hd'_neg ξ (hsub_yl (Ioo_subset_Icc_self hξ_mem)) hξ_pos
    have hξ_deriv_pos : 0 < d' ξ := by
      rw [hξ_eq, hd_yl, sub_zero]
      exact div_pos hd_half (sub_pos.mpr hyl_lt)
    linarith
  have hd_gt_half : ∀ y ∈ Ioo (0 : ℝ) (1 / 2), d (1 / 2) < d y := by
    intro y hy
    have hsub : Icc y (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun z hz ↦
      ⟨hy.1.trans_le hz.1, hz.2.trans_lt (by norm_num)⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope d hy.2
      (hd_cont.mono hsub) fun z hz ↦
        (hd_deriv z (hsub (Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt
    rw [(hd_deriv ξ (hsub (Ioo_subset_Icc_self hξ_mem))).deriv] at hξ_eq
    have hξ_Ioc : ξ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hy.1.trans hξ_mem.1, hξ_mem.2.le⟩
    have hξ_neg : d' ξ < 0 := hd'_neg ξ (hsub (Ioo_subset_Icc_self hξ_mem)) (hd_pos_Ioc ξ hξ_Ioc)
    rw [hξ_eq, div_lt_iff₀ (sub_pos.mpr hy.2), zero_mul] at hξ_neg
    linarith
  have hd_top : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have h := hw₁_top.sub hw₂_top
    simpa [d] using h
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hle_zero : d (1 / 2) ≤ 0 := by
    refine ge_of_tendsto hd_top ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    exact (hd_gt_half y hy).le
  linarith

/-- **Global Uniqueness for Normalized Heteroclinic Travelling Waves (`main.tex` line 298)**:
for every `Pe⁻¹ > 0`, any two heteroclinic solutions `(F₁, G₁)` and `(F₂, G₂)` of `\eqref{eq:TW}`
with `v = 1 / (q_e + Da)`, `F₁(0) = F₂(0) = 1 / 2`, `(F_i, G_i) ∈ (0, 1) × (0, 1)`, and
`HasTravellingWaveAsymptotics F_i G_i 1 q_e 0 0` coincide identically on `ℝ`. -/
theorem heteroclinic_eq_of_eq_half {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) {F₁ G₁ F₂ G₂ : ℝ → ℝ}
    (hTW₁ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₁ G₁)
    (hF₁_0 : F₁ 0 = 1 / 2)
    (hF₁_Ioo : ∀ η : ℝ, F₁ η ∈ Ioo 0 1) (hG₁_Ioo : ∀ η : ℝ, G₁ η ∈ Ioo 0 1)
    (hBC₁ : HasTravellingWaveAsymptotics F₁ G₁ 1 q_e 0 0)
    (hTW₂ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₂ G₂)
    (hF₂_0 : F₂ 0 = 1 / 2)
    (hF₂_Ioo : ∀ η : ℝ, F₂ η ∈ Ioo 0 1) (hG₂_Ioo : ∀ η : ℝ, G₂ η ∈ Ioo 0 1)
    (hBC₂ : HasTravellingWaveAsymptotics F₂ G₂ 1 q_e 0 0) :
    F₁ = F₂ ∧ G₁ = G₂ := by
  have h12 : G₁ 0 ≤ G₂ 0 := heteroclinic_G0_le hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
    hTW₁ hF₁_0 hF₁_Ioo hG₁_Ioo hBC₁ hTW₂ hF₂_0 hF₂_Ioo hG₂_Ioo hBC₂
  have h21 : G₂ 0 ≤ G₁ 0 := heteroclinic_G0_le hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
    hTW₂ hF₂_0 hF₂_Ioo hG₂_Ioo hBC₂ hTW₁ hF₁_0 hF₁_Ioo hG₁_Ioo hBC₁
  exact eq_of_heteroclinic_G0_eq hDa hPe hq0 m n
    hTW₁ hF₁_0 hF₁_Ioo hG₁_Ioo hBC₁ hTW₂ hF₂_0 hF₂_Ioo hG₂_Ioo hBC₂ (le_antisymm h12 h21)

/-- **Unique Existence for the Normalized Coupled Heteroclinic System (`main.tex` line 298)**:
for all `1 ≤ m ≤ n`, `Da > 0`, `Pe⁻¹ > 0`, and `α, q_e ∈ (0, 1)` satisfying `\eqref{eq:G_inf}`,
there exists a unique pair `(F, G) : (ℝ → ℝ) × (ℝ → ℝ)` solving `\eqref{eq:TW}` with
`v = 1 / (q_e + Da)`, `F(0) = 1 / 2`, `(F(η), G(η)) ∈ (0, 1) × (0, 1)`, and
`HasTravellingWaveAsymptotics F G 1 q_e 0 0`. -/
theorem existsUnique_heteroclinic_travellingWaveSystem {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ),
      IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n p.1 p.2 ∧
      p.1 0 = 1 / 2 ∧
      (∀ η : ℝ, p.1 η ∈ Ioo 0 1) ∧
      (∀ η : ℝ, p.2 η ∈ Ioo 0 1) ∧
      HasTravellingWaveAsymptotics p.1 p.2 1 q_e 0 0 := by
  obtain ⟨F, G, hTW, _, hF0, hF_Ioo, hG_Ioo_qe, _, _, hBC⟩ :=
    exists_heteroclinic_travellingWaveSystem hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
  have hG_Ioo : ∀ η : ℝ, G η ∈ Ioo 0 1 := fun η ↦ ⟨(hG_Ioo_qe η).1, (hG_Ioo_qe η).2.trans hq1⟩
  refine ⟨(F, G), ⟨hTW, hF0, hF_Ioo, hG_Ioo, hBC⟩, ?_⟩
  rintro ⟨F', G'⟩ ⟨hTW', hF'0, hF'_Ioo, hG'_Ioo, hBC'⟩
  obtain ⟨hF_eq, hG_eq⟩ := heteroclinic_eq_of_eq_half hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
    hTW' hF'0 hF'_Ioo hG'_Ioo hBC' hTW hF0 hF_Ioo hG_Ioo hBC
  exact Prod.ext hF_eq hG_eq

private lemma isTravellingWaveSystemSol_shift {Da PeInv α v : ℝ} {m n : ℕ}
    {F G : ℝ → ℝ} (hTW : IsTravellingWaveSystemSol Da PeInv α v m n F G) (c : ℝ) :
    IsTravellingWaveSystemSol Da PeInv α v m n (fun η ↦ F (η + c)) (fun η ↦ G (η + c)) := by
  intro η
  obtain ⟨hF1, hF2, hG1, heq1, heq2⟩ := hTW (η + c)
  have hlin : HasDerivAt (fun s : ℝ ↦ s + c) 1 η := (hasDerivAt_id η).add_const c
  have hF1_s : HasDerivAt (fun s : ℝ ↦ F (s + c)) (deriv F (η + c)) η := by
    simpa [Function.comp_def, mul_one] using hF1.comp η hlin
  have hG1_s : HasDerivAt (fun s : ℝ ↦ G (s + c)) (deriv G (η + c)) η := by
    simpa [Function.comp_def, mul_one] using hG1.comp η hlin
  have hF'_eq : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ F (r + c)) s) = fun s ↦ deriv F (s + c) := by
    ext s
    have hs1 : HasDerivAt (fun r : ℝ ↦ F (r + c)) (deriv F (s + c)) s := by
      simpa [Function.comp_def, mul_one] using (hTW (s +
        c)).1.comp s ((hasDerivAt_id s).add_const c)
    exact hs1.deriv
  have hF2_s : HasDerivAt (fun s : ℝ ↦ deriv (fun r : ℝ ↦ F (r + c)) s)
      (deriv (deriv F) (η + c)) η := by
    rw [hF'_eq]
    simpa [Function.comp_def, mul_one] using hF2.comp η hlin
  refine ⟨hF1_s.deriv ▸ hF1_s, hF2_s.deriv ▸ hF2_s, hG1_s.deriv ▸ hG1_s, ?_, ?_⟩
  · rw [hF1_s.deriv, hF2_s.deriv, hG1_s.deriv]; exact heq1
  · rw [hG1_s.deriv]; exact heq2

private lemma hasTravellingWaveAsymptotics_shift {F G : ℝ → ℝ} {F₀ G₀ F_inf G_inf : ℝ}
    (hBC : HasTravellingWaveAsymptotics F G F₀ G₀ F_inf G_inf)
    (hF_deriv : ∀ η : ℝ, HasDerivAt F (deriv F η) η) (c : ℝ) :
    HasTravellingWaveAsymptotics (fun η ↦ F (η + c)) (fun η ↦ G (η + c))
      F₀ G₀ F_inf G_inf := by
  obtain ⟨hF_bot, hG_bot, hF_top, hG_top, hF'_bot, hF'_top⟩ := hBC
  have hadd_top : Tendsto (fun η : ℝ ↦ η + c) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hadd_bot : Tendsto (fun η : ℝ ↦ η + c) atBot atBot :=
    tendsto_id.atBot_add tendsto_const_nhds
  have hF'_eq : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ F (r + c)) s) = fun s ↦ deriv F (s + c) := by
    ext s
    have hs1 : HasDerivAt (fun r : ℝ ↦ F (r + c)) (deriv F (s + c)) s := by
      simpa [Function.comp_def, mul_one] using
        (hF_deriv (s + c)).comp s ((hasDerivAt_id s).add_const c)
    exact hs1.deriv
  refine ⟨hF_bot.comp hadd_bot, hG_bot.comp hadd_bot, hF_top.comp hadd_top, hG_top.comp hadd_top,
    ?_, ?_⟩
  · change Tendsto (fun s : ℝ ↦ deriv (fun r : ℝ ↦ F (r + c)) s) atBot (𝓝 0)
    rw [hF'_eq]; exact hF'_bot.comp hadd_bot
  · change Tendsto (fun s : ℝ ↦ deriv (fun r : ℝ ↦ F (r + c)) s) atTop (𝓝 0)
    rw [hF'_eq]; exact hF'_top.comp hadd_top

/-- **Translation Uniqueness of Unnormalized Heteroclinic Travelling Waves (`main.tex` line 298)**:
any two heteroclinic solutions `(F₁, G₁)` and `(F₂, G₂)` of `\eqref{eq:TW}` with
`v = 1 / (q_e + Da)`, `(F_i, G_i) ∈ (0, 1) × (0, 1)`, and
`HasTravellingWaveAsymptotics F_i G_i 1 q_e 0 0` differ by a unique translation `η₀ ∈ ℝ`:
`F₂(η) = F₁(η + η₀)` and `G₂(η) = G₁(η + η₀)`. -/
theorem heteroclinic_unique_up_to_shift {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) {F₁ G₁ F₂ G₂ : ℝ → ℝ}
    (hTW₁ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₁ G₁)
    (hF₁_Ioo : ∀ η : ℝ, F₁ η ∈ Ioo 0 1) (hG₁_Ioo : ∀ η : ℝ, G₁ η ∈ Ioo 0 1)
    (hBC₁ : HasTravellingWaveAsymptotics F₁ G₁ 1 q_e 0 0)
    (hTW₂ : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F₂ G₂)
    (hF₂_Ioo : ∀ η : ℝ, F₂ η ∈ Ioo 0 1) (hG₂_Ioo : ∀ η : ℝ, G₂ η ∈ Ioo 0 1)
    (hBC₂ : HasTravellingWaveAsymptotics F₂ G₂ 1 q_e 0 0) :
    ∃! η₀ : ℝ, ∀ η : ℝ, F₂ η = F₁ (η + η₀) ∧ G₂ η = G₁ (η + η₀) := by
  obtain ⟨_, _, hF₁_anti, _⟩ :=
    mem_trappingLens_of_heteroclinic hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
      hTW₁ hF₁_Ioo hG₁_Ioo hBC₁
  obtain ⟨_, _, hF₂_anti, _⟩ :=
    mem_trappingLens_of_heteroclinic hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
      hTW₂ hF₂_Ioo hG₂_Ioo hBC₂
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨c₁, hc₁⟩ := exists_preimage_Ioo_of_strictAnti
    (continuous_iff_continuousAt.mpr fun η ↦ (hTW₁ η).1.continuousAt) hF₁_anti
    hBC₁.1 hBC₁.2.2.1 hhalf
  obtain ⟨c₂, hc₂⟩ := exists_preimage_Ioo_of_strictAnti
    (continuous_iff_continuousAt.mpr fun η ↦ (hTW₂ η).1.continuousAt) hF₂_anti
    hBC₂.1 hBC₂.2.2.1 hhalf
  have hTW₁_s := isTravellingWaveSystemSol_shift hTW₁ c₁
  have hTW₂_s := isTravellingWaveSystemSol_shift hTW₂ c₂
  have hBC₁_s := hasTravellingWaveAsymptotics_shift hBC₁ (fun η ↦ (hTW₁ η).1) c₁
  have hBC₂_s := hasTravellingWaveAsymptotics_shift hBC₂ (fun η ↦ (hTW₂ η).1) c₂
  obtain ⟨hF_eq, hG_eq⟩ := heteroclinic_eq_of_eq_half hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
    hTW₁_s (by simpa using hc₁) (fun η ↦ hF₁_Ioo (η + c₁)) (fun η ↦ hG₁_Ioo (η + c₁)) hBC₁_s
    hTW₂_s (by simpa using hc₂) (fun η ↦ hF₂_Ioo (η + c₂)) (fun η ↦ hG₂_Ioo (η + c₂)) hBC₂_s
  refine ⟨c₁ - c₂, fun η ↦ ?_, fun η₀' hη₀' ↦ ?_⟩
  · have h1 := congrFun hF_eq (η - c₂)
    have h2 := congrFun hG_eq (η - c₂)
    have hr1 : η - c₂ + c₂ = η := sub_add_cancel η c₂
    have hr2 : η - c₂ + c₁ = η + (c₁ - c₂) := by ring
    rw [hr1, hr2] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · have h0 := (hη₀' 0).1
    have h1 := congrFun hF_eq (0 - c₂)
    have hr1 : (0 : ℝ) - c₂ + c₂ = 0 := sub_add_cancel 0 c₂
    have hr2 : (0 : ℝ) - c₂ + c₁ = 0 + (c₁ - c₂) := by ring
    rw [hr1, hr2] at h1
    have hinj := hF₁_anti.injective (h0.symm.trans h1.symm)
    linarith

/-- **Unique Existence for the Second-Order Heteroclinic ODE (`\eqref{eq:ODE2n}`, `main.tex` line
298)**: for all `1 ≤ m ≤ n`, `Da > 0`, `Pe⁻¹ > 0`, and `α, q_e ∈ (0, 1)` satisfying
`\eqref{eq:G_inf}`, there exists a unique function `F : ℝ → ℝ` solving `\eqref{eq:ODE2n}` with
`F(0) = 1 / 2`, `0 < F(η) < 1`, `0 < coupledProfileG q_e Da PeInv F η < 1`,
and `\eqref{eq:BC_F}`. -/
theorem existsUnique_heteroclinic_secondOrderTravellingWave {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) :
    ∃! F : ℝ → ℝ,
      IsSecondOrderTravellingWaveSol Da PeInv α q_e m n F ∧
      F 0 = 1 / 2 ∧
      (∀ η : ℝ, F η ∈ Ioo 0 1) ∧
      (∀ η : ℝ, coupledProfileG q_e Da PeInv F η ∈ Ioo 0 1) ∧
      Tendsto F atBot (𝓝 1) ∧
      Tendsto F atTop (𝓝 0) ∧
      Tendsto (deriv F) atBot (𝓝 0) ∧
      Tendsto (deriv F) atTop (𝓝 0) := by
  have hqDa : q_e + Da ≠ 0 := by linarith
  obtain ⟨F, G, hTW, hG_eq, hF0, hF_Ioo, hG_Ioo_qe, _, _, hBC⟩ :=
    exists_heteroclinic_travellingWaveSystem hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
  have hODE2 : IsSecondOrderTravellingWaveSol Da PeInv α q_e m n F :=
    (isTravellingWaveSystemSol_iff_isSecondOrderTravellingWaveSol hqDa m n F).mp (hG_eq ▸ hTW)
  have hG_Ioo : ∀ η : ℝ, coupledProfileG q_e Da PeInv F η ∈ Ioo 0 1 := by
    intro η
    rw [← hG_eq]
    exact ⟨(hG_Ioo_qe η).1, (hG_Ioo_qe η).2.trans hq1⟩
  obtain ⟨hF_bot, hG_bot, hF_top, hG_top, hF'_bot, hF'_top⟩ := hBC
  have hBC_G : HasTravellingWaveAsymptotics F (coupledProfileG q_e Da PeInv F) 1 q_e 0 0 :=
    hG_eq ▸ ⟨hF_bot, hG_bot, hF_top, hG_top, hF'_bot, hF'_top⟩
  refine ⟨F, ⟨hODE2, hF0, hF_Ioo, hG_Ioo, hF_bot, hF_top, hF'_bot, hF'_top⟩, ?_⟩
  rintro F' ⟨hODE2', hF'0, hF'_Ioo, hG'_Ioo, hF'_bot, hF'_top, hF''_bot, hF''_top⟩
  let G' := coupledProfileG q_e Da PeInv F'
  have hTW' : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F' G' :=
    (isTravellingWaveSystemSol_iff_isSecondOrderTravellingWaveSol hqDa m n F').mpr hODE2'
  have hG'_eq : G' = fun η ↦ q_e * F' η - PeInv * (q_e + Da) * deriv F' η :=
    funext fun η ↦ coupledProfileG_apply q_e Da PeInv F' η
  have hG'_bot : Tendsto G' atBot (𝓝 q_e) := by
    rw [hG'_eq]
    simpa using (hF'_bot.const_mul q_e).sub (hF''_bot.const_mul (PeInv * (q_e + Da)))
  have hG'_top : Tendsto G' atTop (𝓝 0) := by
    rw [hG'_eq]
    simpa using (hF'_top.const_mul q_e).sub (hF''_top.const_mul (PeInv * (q_e + Da)))
  have hBC' : HasTravellingWaveAsymptotics F' G' 1 q_e 0 0 :=
    ⟨hF'_bot, hG'_bot, hF'_top, hG'_top, hF''_bot, hF''_top⟩
  exact (heteroclinic_eq_of_eq_half hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
    hTW' hF'0 hF'_Ioo hG'_Ioo hBC'
    (hG_eq ▸ hTW) hF0 hF_Ioo hG_Ioo hBC_G).1

/-! ### 2. Uniform Derivative Bound and `O(Pe⁻¹)` Limit as `Pe⁻¹ → 0⁺` -/

/-- **Uniform Derivative Bound (`main.tex` line 562)**: for every `Pe⁻¹ > 0`, any heteroclinic
solution `(F, G)` of `\eqref{eq:TW}` with `v = 1 / (q_e + Da)` and `(F, G) ∈ (0, 1) × (0, 1)`
satisfies `-((q_e + Da) / q_e) < F'(η) < 0` uniformly in `η ∈ ℝ` and `Pe⁻¹ > 0`. -/
theorem heteroclinic_deriv_bound {Da PeInv α q_e : ℝ}
    (hDa : 0 < Da) (hPe : 0 < PeInv) (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hsips : nonDimSipsRelation α q_e n) {F G : ℝ → ℝ}
    (hTW : IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G)
    (hF_Ioo : ∀ η : ℝ, F η ∈ Ioo 0 1) (hG_Ioo : ∀ η : ℝ, G η ∈ Ioo 0 1)
    (hBC : HasTravellingWaveAsymptotics F G 1 q_e 0 0) :
    ∀ η : ℝ, -((q_e + Da) / q_e) < deriv F η ∧ deriv F η < 0 := by
  have hqDa : 0 < q_e + Da := by linarith
  have hc1_pos : 0 < 1 / (PeInv * (q_e + Da)) := by positivity
  obtain ⟨hG_eq, hall_lens, _, _⟩ :=
    mem_trappingLens_of_heteroclinic hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
      hTW hF_Ioo hG_Ioo hBC
  obtain ⟨_, hF_deriv, _⟩ := heteroclinic_system_derivs hDa hPe hq0 m n hTW hBC
  obtain ⟨_, _, _, _, hF'_bot, hF'_top⟩ := hBC
  let z : ℝ → ℝ := deriv F
  have hz_neg : ∀ η : ℝ, z η < 0 := by
    intro η
    have hgap : 0 < G η - q_e * F η := ((inTrappingLens_iff _ _ _ _ _).mp (hall_lens η)).2.2.1
    dsimp only [z]
    rw [(hF_deriv η).deriv]
    exact mul_neg_of_pos_of_neg hc1_pos (by linarith)
  have hz_cont : Continuous z :=
    continuous_iff_continuousAt.mpr fun η ↦ (hTW η).2.1.continuousAt
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.mp (hF'_top.eventually (Ioi_mem_nhds (by linarith [hz_neg 0] : z 0 / 2 < 0)))
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atBot.mp (hF'_bot.eventually (Ioi_mem_nhds (by linarith [hz_neg 0] : z 0 / 2 < 0)))
  let R : ℝ := max 0 (max R₁ (-R₂))
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R :=
    ⟨by linarith [le_max_left 0 (max R₁ (-R₂))], le_max_left 0 _⟩
  obtain ⟨η_min, _, hη_min_on⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hz_cont.continuousOn
  have hz_global_min : ∀ η : ℝ, z η_min ≤ z η := by
    intro η
    by_cases hmem : η ∈ Icc (-R) R
    · exact hη_min_on hmem
    · rw [mem_Icc, not_and_or, not_le, not_le] at hmem
      have hz0_neg : z 0 < 0 := hz_neg 0
      have hz_min_le0 : z η_min ≤ z 0 := hη_min_on h0_mem
      rcases hmem with hlt_negR | hgt_R
      · have hle_R₂ : η ≤ R₂ := by
          linarith [le_trans (le_max_right R₁ (-R₂)) (le_max_right 0 (max R₁ (-R₂)))]
        have hzR₂ : z 0 / 2 < z η := hR₂ η hle_R₂
        linarith
      · have hge_R₁ : R₁ ≤ η := by
          linarith [le_trans (le_max_left R₁ (-R₂)) (le_max_right 0 (max R₁ (-R₂)))]
        have hzR₁ : z 0 / 2 < z η := hR₁ η hge_R₁
        linarith
  have hz'_zero : deriv z η_min = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hz_global_min) (hTW η_min).2.1
  have hODE2 : IsSecondOrderTravellingWaveSol Da PeInv α q_e m n F :=
    (isTravellingWaveSystemSol_iff_isSecondOrderTravellingWaveSol hqDa.ne' m n F).mp (hG_eq ▸ hTW)
  obtain ⟨_, _, heq_ode⟩ := hODE2 η_min
  have hG_min : G η_min = q_e * F η_min - PeInv * (q_e + Da) * z η_min := by
    rw [hG_eq, coupledProfileG_apply]
  have hQ_eq : (q_e / (q_e + Da)) * z η_min + lensPolyQ α m n (F η_min) (G η_min) = 0 := by
    have h1G : 1 - G η_min = 1 - q_e * F η_min + PeInv * (q_e + Da) * z η_min := by
      rw [hG_min]; ring
    rw [lensPolyQ_def, h1G, hG_min]
    have hzz : deriv (deriv F) η_min = 0 := hz'_zero
    dsimp only [z]
    rw [hzz, mul_zero] at heq_ode
    linarith
  have hQ_lt_one : lensPolyQ α m n (F η_min) (G η_min) < 1 := by
    rw [lensPolyQ_def]
    have hy_mem := hF_Ioo η_min
    have hw_mem := hG_Ioo η_min
    have h1 : F η_min ^ m ≤ 1 := pow_le_one₀ hy_mem.1.le hy_mem.2.le
    have h2 : (1 - G η_min) ^ n ≤ 1 := pow_le_one₀ (by linarith [hw_mem.2]) (by linarith [hw_mem.1])
    have hterm1 : α * F η_min ^ m * (1 - G η_min) ^ n ≤ α := by
      calc α * F η_min ^ m * (1 - G η_min) ^ n
          ≤ α * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hα0.le) h2
            (pow_nonneg (by linarith [hw_mem.2]) n) (by positivity)
        _ = α := by ring
    have hterm2 : 0 ≤ (1 - α) * G η_min ^ n := mul_nonneg (by linarith) (pow_nonneg hw_mem.1.le n)
    linarith
  have hz_min_gt : -((q_e + Da) / q_e) < z η_min := by
    have hprod : -1 < (q_e / (q_e + Da)) * z η_min := by linarith
    have hq_fac : 0 < q_e / (q_e + Da) := div_pos hq0 hqDa
    have hdiv := (div_lt_iff₀' hq_fac).mpr hprod
    have hrew : -1 / (q_e / (q_e + Da)) = -((q_e + Da) / q_e) := by
      field_simp [hq0.ne', hqDa.ne']
    linarith
  intro η
  exact ⟨hz_min_gt.trans_le (hz_global_min η), hz_neg η⟩

private lemma pow_sub_bound_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b|
  | 0 => by simp
  | k + 1 => by
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    rw [hsplit]
    have h1 : |(a - b) * a ^ k| ≤ |a - b| := by
      rw [abs_mul, abs_pow, mul_comm]
      calc |a| ^ k * |a - b| ≤ 1 ^ k * |a - b| :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha k) (abs_nonneg _)
        _ = |a - b| := by simp
    have h2 : |b * (a ^ k - b ^ k)| ≤ (k : ℝ) * |a - b| := by
      rw [abs_mul]
      calc |b| * |a ^ k - b ^ k| ≤ 1 * ((k : ℝ) * |a - b|) :=
            mul_le_mul hb (pow_sub_bound_of_abs_le_one ha hb k) (abs_nonneg _) zero_le_one
        _ = (k : ℝ) * |a - b| := one_mul _
    calc |(a - b) * a ^ k + b * (a ^ k - b ^ k)|
        ≤ |(a - b) * a ^ k| + |b * (a ^ k - b ^ k)| := abs_add_le _ _
      _ ≤ |a - b| + (k : ℝ) * |a - b| := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma lensPolyQ_lipschitz_w {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m n : ℕ)
    {y w₁ w₂ : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hw₁ : w₁ ∈ Icc (0 : ℝ) 1) (hw₂ : w₂ ∈ Icc (0 : ℝ) 1) :
    |lensPolyQ α m n y w₁ - lensPolyQ α m n y w₂| ≤ (n : ℝ) * |w₁ - w₂| := by
  rw [lensPolyQ_def, lensPolyQ_def]
  have hrew : (α * y ^ m * (1 - w₁) ^ n - (1 - α) * w₁ ^ n) -
      (α * y ^ m * (1 - w₂) ^ n - (1 - α) * w₂ ^ n) =
      α * y ^ m * ((1 - w₁) ^ n - (1 - w₂) ^ n) - (1 - α) * (w₁ ^ n - w₂ ^ n) := by ring
  rw [hrew]
  have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hw₁_abs : |w₁| ≤ 1 := abs_le.mpr ⟨by linarith [hw₁.1], hw₁.2⟩
  have hw₂_abs : |w₂| ≤ 1 := abs_le.mpr ⟨by linarith [hw₂.1], hw₂.2⟩
  have h1w₁_abs : |1 - w₁| ≤ 1 := abs_le.mpr ⟨by linarith [hw₁.2], by linarith [hw₁.1]⟩
  have h1w₂_abs : |1 - w₂| ≤ 1 := abs_le.mpr ⟨by linarith [hw₂.2], by linarith [hw₂.1]⟩
  have hpow_w := pow_sub_bound_of_abs_le_one hw₁_abs hw₂_abs n
  have hpow_1w := pow_sub_bound_of_abs_le_one h1w₁_abs h1w₂_abs n
  have h1w_sub : |(1 - w₁) - (1 - w₂)| = |w₁ - w₂| := by
    have : (1 - w₁) - (1 - w₂) = -(w₁ - w₂) := by ring
    rw [this, abs_neg]
  rw [h1w_sub] at hpow_1w
  have hym_le : |y ^ m| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg y) hy_abs
  calc |α * y ^ m * ((1 - w₁) ^ n - (1 - w₂) ^ n) - (1 - α) * (w₁ ^ n - w₂ ^ n)|
      ≤ |α * y ^ m * ((1 - w₁) ^ n - (1 - w₂) ^ n)| + |(1 - α) * (w₁ ^ n - w₂ ^ n)| :=
        abs_sub _ _
    _ = α * |y ^ m| * |(1 - w₁) ^ n - (1 - w₂) ^ n| + (1 - α) * |w₁ ^ n - w₂ ^ n| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (by linarith : 0 < 1 - α)]
    _ ≤ α * 1 * ((n : ℝ) * |w₁ - w₂|) + (1 - α) * ((n : ℝ) * |w₁ - w₂|) := by gcongr
    _ = (n : ℝ) * |w₁ - w₂| := by ring

private lemma lensPolyQ_diag_lipschitz {α q_e : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q_e) (hq1 : q_e < 1) (m n : ℕ)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Icc (0 : ℝ) 1) :
    |lensPolyQ α m n y₁ (q_e * y₁) - lensPolyQ α m n y₂ (q_e * y₂)| ≤
      ((m : ℝ) + (n : ℝ)) * |y₁ - y₂| := by
  have hqy₁_Icc : q_e * y₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hq0.le hy₁.1, by nlinarith [hq1, hy₁.2]⟩
  have hqy₂_Icc : q_e * y₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hq0.le hy₂.1, by nlinarith [hq1, hy₂.2]⟩
  have hstep2 : |lensPolyQ α m n y₂ (q_e * y₁) - lensPolyQ α m n y₂ (q_e * y₂)| ≤
      (n : ℝ) * |y₁ - y₂| := by
    have h := lensPolyQ_lipschitz_w hα0 hα1 m n hy₂ hqy₁_Icc hqy₂_Icc
    have hqy_sub : |q_e * y₁ - q_e * y₂| ≤ |y₁ - y₂| := by
      rw [← mul_sub, abs_mul, abs_of_pos hq0]
      exact mul_le_of_le_one_left (abs_nonneg _) hq1.le
    exact h.trans (mul_le_mul_of_nonneg_left hqy_sub (Nat.cast_nonneg n))
  have hstep1 : |lensPolyQ α m n y₁ (q_e * y₁) - lensPolyQ α m n y₂ (q_e * y₁)| ≤
      (m : ℝ) * |y₁ - y₂| := by
    rw [lensPolyQ_def, lensPolyQ_def]
    have hrew : (α * y₁ ^ m * (1 - q_e * y₁) ^ n - (1 - α) * (q_e * y₁) ^ n) -
        (α * y₂ ^ m * (1 - q_e * y₁) ^ n - (1 - α) * (q_e * y₁) ^ n) =
        α * (y₁ ^ m - y₂ ^ m) * (1 - q_e * y₁) ^ n := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_pos hα0]
    have hy₁_abs : |y₁| ≤ 1 := abs_le.mpr ⟨by linarith [hy₁.1], hy₁.2⟩
    have hy₂_abs : |y₂| ≤ 1 := abs_le.mpr ⟨by linarith [hy₂.1], hy₂.2⟩
    have hpow_y := pow_sub_bound_of_abs_le_one hy₁_abs hy₂_abs m
    have h1qy_abs : |1 - q_e * y₁| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hqy₁_Icc.2], by linarith [hqy₁_Icc.1]⟩
    have h1qy_le : |(1 - q_e * y₁) ^ n| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1qy_abs
    calc α * |y₁ ^ m - y₂ ^ m| * |(1 - q_e * y₁) ^ n|
        ≤ 1 * ((m : ℝ) * |y₁ - y₂|) * 1 := by gcongr
      _ = (m : ℝ) * |y₁ - y₂| := by ring
  calc |lensPolyQ α m n y₁ (q_e * y₁) - lensPolyQ α m n y₂ (q_e * y₂)|
      ≤ |lensPolyQ α m n y₁ (q_e * y₁) - lensPolyQ α m n y₂ (q_e * y₁)| +
          |lensPolyQ α m n y₂ (q_e * y₁) - lensPolyQ α m n y₂ (q_e * y₂)| := abs_sub_le _ _ _
    _ ≤ (m : ℝ) * |y₁ - y₂| + (n : ℝ) * |y₁ - y₂| := add_le_add hstep1 hstep2
    _ = ((m : ℝ) + (n : ℝ)) * |y₁ - y₂| := by ring

private lemma leadingOrderSol_mem_Ioo {Da α q_e : ℝ} (c₀ : ℝ)
    (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hsips : nonDimSipsRelation α q_e n)
    (hc0 : 0 < c₀) (hc1 : c₀ < 1) {F₀ : ℝ → ℝ}
    (hF₀ : IsLeadingOrderSol Da α q_e m n F₀) (hF₀_0 : F₀ 0 = c₀) :
    ∀ η : ℝ, F₀ η ∈ Ioo 0 1 := by
  have hn : 1 ≤ n := hm.trans hmn
  obtain ⟨hanti, hbot, htop, _, _⟩ :=
    (prop1_iff hDa hα0 hα1 hq0 hq1 hm hn hsips hc0 hc1 hF₀ hF₀_0).mpr hmn
  intro η
  refine ⟨?_, ?_⟩
  · have hlt : F₀ (η + 1) < F₀ η := hanti (by linarith)
    have hge : 0 ≤ F₀ (η + 1) := by
      refine le_of_tendsto htop ?_
      rw [eventually_atTop]
      exact ⟨η + 1, fun t ht ↦ hanti.antitone ht⟩
    linarith
  · have hlt : F₀ η < F₀ (η - 1) := hanti (by linarith)
    have hle : F₀ (η - 1) ≤ 1 := by
      refine ge_of_tendsto hbot ?_
      rw [eventually_atBot]
      exact ⟨η - 1, fun t ht ↦ hanti.antitone ht⟩
    linarith

private lemma abs_le_gronwallBound_two_sided {h h' : ℝ → ℝ} {δ K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hh : ∀ t : ℝ, HasDerivAt h (h' t) t) (h0 : |h 0| ≤ δ)
    (hbound : ∀ t : ℝ, |h' t| ≤ K * |h t| + ε) (η : ℝ) :
    |h η| ≤ (δ + ε * |η|) * Real.exp (K * |η|) := by
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hgb_raw : |h η| ≤ gronwallBound δ K ε |η| := by
    rcases le_or_gt 0 η with hη_pos | hη_neg
    · rw [abs_of_nonneg hη_pos]
      have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
        hh_cont.continuousOn (fun t _ ↦ (hh t).hasDerivWithinAt)
        (by simpa [Real.norm_eq_abs] using h0)
        (fun t _ ↦ by simpa [Real.norm_eq_abs] using hbound t)
        η (right_mem_Icc.mpr hη_pos)
      simpa [Real.norm_eq_abs, sub_zero] using hgb
    · have hneg_pos : 0 ≤ -η := by linarith
      rw [abs_of_neg hη_neg]
      let h_rev : ℝ → ℝ := fun s ↦ h (-s)
      let h'_rev : ℝ → ℝ := fun s ↦ -h' (-s)
      have hh_rev : ∀ s : ℝ, HasDerivAt h_rev (h'_rev s) s := by
        intro s
        simpa [h_rev, h'_rev, Function.comp_def] using (hh (-s)).comp s (hasDerivAt_neg s)
      have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
        (hh_cont.comp continuous_neg).continuousOn
        (fun s _ ↦ (hh_rev s).hasDerivWithinAt)
        (by simpa [Real.norm_eq_abs, h_rev] using h0)
        (fun s _ ↦ by simpa [Real.norm_eq_abs, h_rev, h'_rev, abs_neg] using hbound (-s))
        (-η) (right_mem_Icc.mpr hneg_pos)
      simpa [Real.norm_eq_abs, h_rev, sub_zero] using hgb
  refine hgb_raw.trans ?_
  by_cases hK0 : K = 0
  · subst hK0; rw [gronwallBound_K0]; simp
  · rw [gronwallBound_of_K_ne_0 hK0]
    have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp_pos : 0 < Real.exp (K * |η|) := Real.exp_pos (K * |η|)
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * |η|))) hexp_pos.le
    have h1 : (-(K * |η|) + 1) * Real.exp (K * |η|) =
        Real.exp (K * |η|) - K * |η| * Real.exp (K * |η|) := by ring
    have h2 : Real.exp (-(K * |η|)) * Real.exp (K * |η|) = 1 := by
      rw [Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne']
    have hexp_sub : Real.exp (K * |η|) - 1 ≤ K * |η| * Real.exp (K * |η|) := by linarith
    have hterm : ε / K * (Real.exp (K * |η|) - 1) ≤ ε * |η| * Real.exp (K * |η|) := by
      calc ε / K * (Real.exp (K * |η|) - 1)
          ≤ ε / K * (K * |η| * Real.exp (K * |η|)) :=
            mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hε hK_pos.le)
        _ = ε * |η| * Real.exp (K * |η|) := by field_simp [hK_pos.ne']
    linarith

/-- **Pointwise Grönwall `O(Pe⁻¹)` Bound (`main.tex` line 562)**: there exist constants
`C₀, C₁, L ≥ 0` depending only on `(Da, α, q_e, m, n)` such that for every `Pe⁻¹ > 0`, every
heteroclinic solution `(F, G)` of `\eqref{eq:TW}` with `F(0) = 1 / 2`, and the leading-order
solution `F₀` with `F₀(0) = 1 / 2`,
`|F(η) - F₀(η)| ≤ (C₀ + C₁ * |η|) * exp(L * |η|) * Pe⁻¹` for all `η ∈ ℝ`. -/
theorem heteroclinic_sub_leadingOrder_linear_bound {Da α q_e : ℝ}
    (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hsips : nonDimSipsRelation α q_e n) :
    ∃ C₀ C₁ L : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ L ∧
      ∀ {PeInv : ℝ}, 0 < PeInv →
      ∀ {F G F₀ : ℝ → ℝ},
        IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G →
        F 0 = 1 / 2 → (∀ η : ℝ, F η ∈ Ioo 0 1) → (∀ η : ℝ, G η ∈ Ioo 0 1) →
        HasTravellingWaveAsymptotics F G 1 q_e 0 0 →
        IsLeadingOrderSol Da α q_e m n F₀ → F₀ 0 = 1 / 2 →
        ∀ η : ℝ, |F η - F₀ η| ≤ (C₀ + C₁ * |η|) * Real.exp (L * |η|) * PeInv := by
  have hqDa : 0 < q_e + Da := by linarith
  let δ_c : ℝ := (q_e + Da) ^ 2 / q_e ^ 2
  let L : ℝ := ((q_e + Da) / q_e) * ((m : ℝ) + (n : ℝ))
  let M : ℝ := ((q_e + Da) / q_e) *
    ((n : ℝ) * ((q_e + Da) ^ 2 / q_e) + ((m : ℝ) + (n : ℝ)) * ((q_e + Da) ^ 2 / q_e ^ 2))
  have hδ_nonneg : 0 ≤ δ_c := by positivity
  have hL_nonneg : 0 ≤ L := by positivity
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨2 * δ_c, M, L, by positivity, hM_nonneg, hL_nonneg, ?_⟩
  intro PeInv hPe F G F₀ hTW hF0 hF_Ioo hG_Ioo hBC hF₀ hF₀_0 η
  obtain ⟨hG_eq, hall_lens, _, _⟩ :=
    mem_trappingLens_of_heteroclinic hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips
      hTW hF_Ioo hG_Ioo hBC
  obtain ⟨_, _, hG_deriv⟩ := heteroclinic_system_derivs hDa hPe hq0 m n hTW hBC
  have hderiv_bd :=
    heteroclinic_deriv_bound hDa hPe hα0 hα1 hq0 hq1 hm hmn hsips hTW hF_Ioo hG_Ioo hBC
  have hF₀_Ioo :=
    leadingOrderSol_mem_Ioo (1 / 2 : ℝ) hDa hα0 hα1 hq0 hq1 hm hmn hsips
      (by norm_num) (by norm_num) hF₀ hF₀_0
  have hG_qF : ∀ t : ℝ, |G t - q_e * F t| ≤ ((q_e + Da) ^ 2 / q_e) * PeInv := by
    intro t
    have h1 : G t - q_e * F t = -PeInv * (q_e + Da) * deriv F t := by
      rw [hG_eq, coupledProfileG_apply]; ring
    have h2 : |deriv F t| ≤ (q_e + Da) / q_e := abs_le.mpr
      ⟨(hderiv_bd t).1.le, (hderiv_bd t).2.le.trans (by positivity)⟩
    rw [h1, abs_mul, abs_mul, abs_neg, abs_of_pos hPe, abs_of_pos hqDa]
    calc PeInv * (q_e + Da) * |deriv F t|
        ≤ PeInv * (q_e + Da) * ((q_e + Da) / q_e) := by gcongr
      _ = ((q_e + Da) ^ 2 / q_e) * PeInv := by ring
  let h : ℝ → ℝ := fun t ↦ G t / q_e - F₀ t
  have h_F_gap : ∀ t : ℝ, |h t - (F t - F₀ t)| ≤ δ_c * PeInv := by
    intro t
    have hrew : h t - (F t - F₀ t) = (G t - q_e * F t) / q_e := by
      dsimp only [h]; field_simp [hq0.ne']; ring
    rw [hrew, abs_div, abs_of_pos hq0]
    calc |G t - q_e * F t| / q_e
        ≤ ((q_e + Da) ^ 2 / q_e) * PeInv / q_e := by gcongr; exact hG_qF t
      _ = δ_c * PeInv := by dsimp only [δ_c]; ring
  have h0_bound : |h 0| ≤ δ_c * PeInv := by
    have heq : F 0 - F₀ 0 = 0 := by rw [hF0, hF₀_0, sub_self]
    have h0 := h_F_gap 0
    rwa [heq, sub_zero] at h0
  let h' : ℝ → ℝ := fun t ↦
    -((q_e + Da) / q_e) * (lensPolyQ α m n (F t) (G t) - lensPolyQ α m n (F₀ t) (q_e * F₀ t))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hG_div : HasDerivAt (fun s : ℝ ↦ G s / q_e)
        (-((q_e + Da) / q_e) * lensPolyQ α m n (F t) (G t)) t := by
      convert (hG_deriv t).div_const q_e using 1; ring
    have hF₀_d : HasDerivAt F₀ (-((q_e + Da) / q_e) * lensPolyQ α m n (F₀ t) (q_e * F₀ t)) t := by
      have hd := ((isLeadingOrderSol_iff_deriv_eq hDa hq0 m n F₀).mp hF₀) t
      have hq_pow : q_e ^ n / q_e = 1 / q_e ^ ((1 : ℤ) - (n : ℤ)) := by
        rw [eq_div_iff (zpow_ne_zero _ hq0.ne'), div_mul_eq_mul_div,
          div_eq_one_iff_eq hq0.ne', ← zpow_natCast q_e n, ← zpow_add₀ hq0.ne',
          add_sub_cancel, zpow_one]
      have hval : leadingOrderRHS Da α q_e m n (F₀ t) =
          -((q_e + Da) / q_e) * lensPolyQ α m n (F₀ t) (q_e * F₀ t) := by
        rw [leadingOrderRHS_def, lensPolyQ_at_qey m n hq0.ne']
        calc (q_e + Da) / q_e ^ ((1 : ℤ) - (n : ℤ)) * leadingOrderPoly α q_e m n (F₀ t)
            = (q_e + Da) * (1 / q_e ^ ((1 : ℤ) - (n : ℤ))) *
                leadingOrderPoly α q_e m n (F₀ t) := by ring
          _ = (q_e + Da) * (q_e ^ n / q_e) * leadingOrderPoly α q_e m n (F₀ t) := by rw [hq_pow]
          _ = -((q_e + Da) / q_e) * (-q_e ^ n * leadingOrderPoly α q_e m n (F₀ t)) := by ring
      exact hval ▸ hd
    convert hG_div.sub hF₀_d using 1
    dsimp only [h']; ring
  have hh'_bound : ∀ t : ℝ, |h' t| ≤ L * |h t| + M * PeInv := by
    intro t
    have hin := (inTrappingLens_iff _ _ _ _ _).mp (hall_lens t)
    have hFt_Icc : F t ∈ Icc (0 : ℝ) 1 := ⟨(hF_Ioo t).1.le, (hF_Ioo t).2.le⟩
    have hGt_Icc : G t ∈ Icc (0 : ℝ) 1 := ⟨hin.2.1.1.le, hin.2.1.2.le.trans hq1.le⟩
    have hqFt_Icc : q_e * F t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hq0.le (hF_Ioo t).1.le, by nlinarith [hq1, (hF_Ioo t).2]⟩
    have hF₀t_Icc : F₀ t ∈ Icc (0 : ℝ) 1 := ⟨(hF₀_Ioo t).1.le, (hF₀_Ioo t).2.le⟩
    have hQ1 := lensPolyQ_lipschitz_w hα0 hα1 m n hFt_Icc hGt_Icc hqFt_Icc
    have hQ2 := lensPolyQ_diag_lipschitz hα0 hα1 hq0 hq1 m n hFt_Icc hF₀t_Icc
    have htri_Q : |lensPolyQ α m n (F t) (G t) - lensPolyQ α m n (F₀ t) (q_e * F₀ t)| ≤
        (n : ℝ) * |G t - q_e * F t| + ((m : ℝ) + (n : ℝ)) * |F t - F₀ t| :=
      (abs_sub_le _ _ _).trans (add_le_add hQ1 hQ2)
    have hFt_F₀t : |F t - F₀ t| ≤ |h t| + δ_c * PeInv := by
      have hrew : F t - F₀ t = h t - (h t - (F t - F₀ t)) := by ring
      rw [hrew]
      calc |h t - (h t - (F t - F₀ t))|
          ≤ |h t| + |h t - (F t - F₀ t)| := abs_sub _ _
        _ ≤ |h t| + δ_c * PeInv := by gcongr; exact h_F_gap t
    have hfac : 0 < (q_e + Da) / q_e := div_pos hqDa hq0
    dsimp only [h']
    rw [abs_mul, abs_neg, abs_of_pos hfac]
    calc ((q_e + Da) / q_e) * |lensPolyQ α m n (F t) (G t) - lensPolyQ α m n (F₀ t) (q_e * F₀ t)|
        ≤ ((q_e + Da) / q_e) * ((n : ℝ) * |G t - q_e * F t| +
            ((m : ℝ) + (n : ℝ)) * |F t - F₀ t|) := mul_le_mul_of_nonneg_left htri_Q hfac.le
      _ ≤ ((q_e + Da) / q_e) * ((n : ℝ) * (((q_e + Da) ^ 2 / q_e) * PeInv) +
            ((m : ℝ) + (n : ℝ)) * (|h t| + δ_c * PeInv)) := by gcongr; exact hG_qF t
      _ = L * |h t| + M * PeInv := by dsimp only [L, M, δ_c]; ring
  have hh_exp := abs_le_gronwallBound_two_sided hL_nonneg (mul_nonneg hM_nonneg hPe.le)
    hh_deriv h0_bound hh'_bound η
  have hexp_ge1 : 1 ≤ Real.exp (L * |η|) := Real.one_le_exp (mul_nonneg hL_nonneg (abs_nonneg η))
  have hδ_exp : δ_c * PeInv ≤ δ_c * PeInv * Real.exp (L * |η|) :=
    le_mul_of_one_le_right (mul_nonneg hδ_nonneg hPe.le) hexp_ge1
  have hrew : F η - F₀ η = h η - (h η - (F η - F₀ η)) := by ring
  rw [hrew]
  calc |h η - (h η - (F η - F₀ η))|
      ≤ |h η| + |h η - (F η - F₀ η)| := abs_sub _ _
    _ ≤ (δ_c * PeInv + M * PeInv * |η|) * Real.exp (L * |η|) + δ_c * PeInv :=
        add_le_add hh_exp (h_F_gap η)
    _ ≤ (δ_c * PeInv + M * PeInv * |η|) * Real.exp (L * |η|) +
          δ_c * PeInv * Real.exp (L * |η|) := by gcongr
    _ = (2 * δ_c + M * |η|) * Real.exp (L * |η|) * PeInv := by ring

/-- **Global Uniform `O(Pe⁻¹)` Convergence (`main.tex` lines 204, 562, 750, 752)**: for every
`ε > 0`, there exists `δ > 0` such that for all `Pe⁻¹ ∈ (0, δ)`, the normalized heteroclinic
solution `(F, G)` of `\eqref{eq:TW}` with `F(0) = 1 / 2` satisfies `|F(η) - F₀(η)| < ε`
uniformly across all `η ∈ ℝ`. -/
theorem tendsto_uniform_heteroclinic_to_leadingOrder {Da α q_e : ℝ}
    (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hsips : nonDimSipsRelation α q_e n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {PeInv : ℝ}, PeInv ∈ Ioo 0 δ →
      ∀ {F G F₀ : ℝ → ℝ},
        IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G →
        F 0 = 1 / 2 → (∀ η : ℝ, F η ∈ Ioo 0 1) → (∀ η : ℝ, G η ∈ Ioo 0 1) →
        HasTravellingWaveAsymptotics F G 1 q_e 0 0 →
        IsLeadingOrderSol Da α q_e m n F₀ → F₀ 0 = 1 / 2 →
        ∀ η : ℝ, |F η - F₀ η| < ε := by
  have hn : 1 ≤ n := hm.trans hmn
  obtain ⟨C₀, C₁, L, hC₀, hC₁, hL, hbound⟩ :=
    heteroclinic_sub_leadingOrder_linear_bound hDa hα0 hα1 hq0 hq1 hm hmn hsips
  obtain ⟨F_can, ⟨hF_can_sol, hF_can_0⟩, hF_can_uniq⟩ :=
    existsUnique_leadingOrderIVP (c₀ := (1 / 2 : ℝ)) hDa (sub_ne_zero.mpr hα1.ne') hq0 hq1
      hm hn hsips (by norm_num) (by norm_num)
  obtain ⟨hF_can_anti, hF_can_bot, hF_can_top, _, _⟩ :=
    (prop1_iff hDa hα0 hα1 hq0 hq1 hm hn hsips (by norm_num) (by norm_num)
      hF_can_sol hF_can_0).mpr hmn
  have hF_can_Ioo :=
    leadingOrderSol_mem_Ioo (1 / 2 : ℝ) hDa hα0 hα1 hq0 hq1 hm hmn hsips
      (by norm_num) (by norm_num) hF_can_sol hF_can_0
  let ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  have h3ε' : 3 * ε' = ε := by dsimp only [ε']; ring
  obtain ⟨R_top, hR_top⟩ := eventually_atTop.mp (hF_can_top.eventually (Iio_mem_nhds hε'))
  obtain ⟨R_bot, hR_bot⟩ :=
    eventually_atBot.mp (hF_can_bot.eventually (Ioi_mem_nhds (by linarith : 1 - ε' < 1)))
  let R : ℝ := max 0 (max R_top (-R_bot))
  have hR_ge_top : R_top ≤ R := (le_max_left R_top (-R_bot)).trans (le_max_right 0 _)
  have hnegR_le_bot : -R ≤ R_bot := by
    have : -R_bot ≤ R := (le_max_right R_top (-R_bot)).trans (le_max_right 0 _)
    linarith
  have hF_can_R : F_can R < ε' := hR_top R hR_ge_top
  have hF_can_negR : 1 - ε' < F_can (-R) := hR_bot (-R) hnegR_le_bot
  let B : ℝ := (C₀ + C₁ * R) * Real.exp (L * R) + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨ε' / B, div_pos hε' hB_pos, ?_⟩
  intro PeInv hPe_mem F G F₀ hTW hF0 hF_Ioo hG_Ioo hBC hF₀ hF₀_0 η
  have hF₀_eq : F₀ = F_can := hF_can_uniq F₀ ⟨hF₀, hF₀_0⟩
  rw [hF₀_eq]
  obtain ⟨_, _, hF_anti, _⟩ :=
    mem_trappingLens_of_heteroclinic hDa hPe_mem.1 hα0 hα1 hq0 hq1 hm hmn hsips
      hTW hF_Ioo hG_Ioo hBC
  have hbox_bound : ∀ s ∈ Icc (-R) R, |F s - F_can s| < ε' := by
    intro s hs
    have habs_s : |s| ≤ R := abs_le.mpr hs
    have hpt := hbound hPe_mem.1 hTW hF0 hF_Ioo hG_Ioo hBC hF_can_sol hF_can_0 s
    have hmono_coeff : (C₀ + C₁ * |s|) * Real.exp (L * |s|) ≤ (C₀ + C₁ * R) * Real.exp (L * R) := by
      gcongr
    have hlt_B : (C₀ + C₁ * |s|) * Real.exp (L * |s|) < B := by linarith
    calc |F s - F_can s|
        ≤ (C₀ + C₁ * |s|) * Real.exp (L * |s|) * PeInv := hpt
      _ < B * (ε' / B) := mul_lt_mul'' hlt_B hPe_mem.2 (by positivity) hPe_mem.1.le
      _ = ε' := mul_div_cancel₀ ε' hB_pos.ne'
  rcases lt_trichotomy η (-R) with hlt_negR | rfl | hgt_negR
  · have hnegR_close := hbox_bound (-R) ⟨le_rfl, by linarith [le_max_left 0 (max R_top (-R_bot))]⟩
    have hF_negR_gt : 1 - 2 * ε' < F (-R) := by linarith [(abs_lt.mp hnegR_close).1, hF_can_negR]
    have hF_η_ge : F (-R) ≤ F η := hF_anti.antitone hlt_negR.le
    have hF_can_η_ge : F_can (-R) ≤ F_can η := hF_can_anti.antitone hlt_negR.le
    have hF_η_lt1 : F η < 1 := (hF_Ioo η).2
    have hF_can_η_lt1 : F_can η < 1 := (hF_can_Ioo η).2
    rw [abs_lt]; constructor <;> linarith
  · exact (hbox_bound (-R) ⟨le_rfl, by linarith [le_max_left 0 (max R_top (-R_bot))]⟩).trans
      (by linarith)
  · rcases le_or_gt η R with hle_R | hgt_R
    · exact (hbox_bound η ⟨hgt_negR.le, hle_R⟩).trans (by linarith)
    · have hR_close := hbox_bound R ⟨by linarith [le_max_left 0 (max R_top (-R_bot))], le_rfl⟩
      have hF_R_lt : F R < 2 * ε' := by linarith [(abs_lt.mp hR_close).2, hF_can_R]
      have hF_η_le : F η ≤ F R := hF_anti.antitone hgt_R.le
      have hF_can_η_le : F_can η ≤ F_can R := hF_can_anti.antitone hgt_R.le
      have hF_η_pos : 0 < F η := (hF_Ioo η).1
      have hF_can_η_pos : 0 < F_can η := (hF_can_Ioo η).1
      rw [abs_lt]; constructor <;> linarith

/-- **Section 4 Truncated `L²` Profile Error Bound (`\eqref{eq:ePe}`, `main.tex` line 604)**:
for every truncation radius `η_star ≥ 0`, there exists a constant `C ≥ 0` independent of
`Pe⁻¹ > 0` such that `profileL2Error η_star F F₀ ≤ C * Pe⁻¹` for every normalized heteroclinic
solution `(F, G)` of `\eqref{eq:TW}` and the leading-order solution `F₀`. -/
theorem profileL2Error_le_mul_peInv {Da α q_e : ℝ}
    (hDa : 0 < Da) (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q_e) (hq1 : q_e < 1)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hsips : nonDimSipsRelation α q_e n)
    (η_star : ℝ) (hη_star : 0 ≤ η_star) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {PeInv : ℝ}, 0 < PeInv →
      ∀ {F G F₀ : ℝ → ℝ},
        IsTravellingWaveSystemSol Da PeInv α (travellingWaveSpeed q_e Da) m n F G →
        F 0 = 1 / 2 → (∀ η : ℝ, F η ∈ Ioo 0 1) → (∀ η : ℝ, G η ∈ Ioo 0 1) →
        HasTravellingWaveAsymptotics F G 1 q_e 0 0 →
        IsLeadingOrderSol Da α q_e m n F₀ → F₀ 0 = 1 / 2 →
        profileL2Error η_star F F₀ ≤ C * PeInv := by
  obtain ⟨C₀, C₁, L, hC₀, hC₁, hL, hbound⟩ :=
    heteroclinic_sub_leadingOrder_linear_bound hDa hα0 hα1 hq0 hq1 hm hmn hsips
  let M_star : ℝ := (C₀ + C₁ * η_star) * Real.exp (L * η_star)
  have hM_star : 0 ≤ M_star := by positivity
  refine ⟨Real.sqrt (2 * η_star) * M_star, mul_nonneg (Real.sqrt_nonneg _) hM_star, ?_⟩
  intro PeInv hPe F G F₀ hTW hF0 hF_Ioo hG_Ioo hBC hF₀ hF₀_0
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun η ↦ (hTW η).1.continuousAt
  have hF₀_cont : Continuous F₀ :=
    continuous_iff_continuousAt.mpr fun η ↦ (hF₀ η).1.continuousAt
  have hint1 : IntervalIntegrable (fun η : ℝ ↦ (F η - F₀ η) ^ 2) volume (-η_star) η_star :=
    ((hF_cont.sub hF₀_cont).pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ (M_star * PeInv) ^ 2) volume (-η_star) η_star :=
    intervalIntegrable_const
  have hle : ∀ η ∈ Icc (-η_star) η_star, (F η - F₀ η) ^ 2 ≤ (M_star * PeInv) ^ 2 := by
    intro η hη
    have habs_le : |η| ≤ η_star := abs_le.mpr hη
    have hpt := hbound hPe hTW hF0 hF_Ioo hG_Ioo hBC hF₀ hF₀_0 η
    have hmono : (C₀ + C₁ * |η|) * Real.exp (L * |η|) ≤ M_star := by
      dsimp only [M_star]
      gcongr
    have hpt' : |F η - F₀ η| ≤ M_star * PeInv :=
      hpt.trans (mul_le_mul_of_nonneg_right hmono hPe.le)
    rw [← sq_abs (F η - F₀ η)]
    exact pow_le_pow_left₀ (abs_nonneg _) hpt' 2
  have hint_le : (∫ η in (-η_star)..η_star, (F η - F₀ η) ^ 2) ≤
      ∫ _ in (-η_star)..η_star, (M_star * PeInv) ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) hint1 hint2 hle
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show η_star - -η_star = 2 * η_star from by ring] at hint_le
  rw [profileL2Error_def]
  calc Real.sqrt (∫ η in (-η_star)..η_star, (F η - F₀ η) ^ 2)
      ≤ Real.sqrt ((2 * η_star) * (M_star * PeInv) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = Real.sqrt (2 * η_star) * Real.sqrt ((M_star * PeInv) ^ 2) :=
        Real.sqrt_mul (by linarith) _
    _ = Real.sqrt (2 * η_star) * (M_star * PeInv) := by
        rw [Real.sqrt_sq (mul_nonneg hM_star hPe.le)]
    _ = (Real.sqrt (2 * η_star) * M_star) * PeInv := by ring

end UniquenessAndLimit

end Papers.arxiv_2507_16404
