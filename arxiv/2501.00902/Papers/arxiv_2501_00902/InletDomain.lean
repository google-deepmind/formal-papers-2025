module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen,
   "Rational Approximation", arXiv:2501.00902, https://arxiv.org/abs/2501.00902.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.RationalMinimax.BranchPoint
public import PaperLib.Analysis.Complex.RationalMinimax.ConformalRate

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Topology.JordanCurve.Interval

/-!
# Nonconvex Inlet Bottleneck and Figure 6 Jordan Domain Witness

This module formalizes the conformal domain monotonicity and translation invariance properties of
normalized exterior conformal mappings, combines the rectangular inlet bottleneck with branch-point
and Heron/Padé square-root minimax bounds, and constructs an explicit nonconvex U-shaped polygonal
Jordan domain `Papers.arxiv_2501_00902.inletPolygonDomain` witnessing the polynomial vs. rational
approximation dichotomy for $f(z) = \sqrt{-z}$ (Figure 6 of Lloyd N. Trefethen,
*Rational Approximation*, arXiv:2501.00902). See `Papers.arxiv_2501_00902.SmoothInletDomain` for
an explicit $C^\infty$-smooth U-shaped Jordan domain witness `inletSmoothDomain`.

## Main declarations

* `Papers.arxiv_2501_00902.norm_exteriorConformalMap_anti`: domain monotonicity of
  `‖exteriorConformalMap D z‖`.
* `Papers.arxiv_2501_00902.isJordanDomain_image_add`,
  `Papers.arxiv_2501_00902.exteriorConformalMap_image_add`: translation invariance of Jordan
  domains and their exterior conformal mappings.
* `Papers.arxiv_2501_00902.ratBestError_sub_cpow_half_le`,
  `Papers.arxiv_2501_00902.polyBestError_le_of_sqrt_branch`,
  `Papers.arxiv_2501_00902.inlet_sqrt_bottleneck`: general inlet polynomial rate (upper bound
  and obstruction) and geometric Padé rational upper bound for square-root branch points inside an
  inlet.
* `Papers.arxiv_2501_00902.inletPolygonDomain`,
  `Papers.arxiv_2501_00902.inletPolygonDomain_def`,
  `Papers.arxiv_2501_00902.mem_inletPolygonDomain_iff`,
  `Papers.arxiv_2501_00902.isOpen_inletPolygonDomain`,
  `Papers.arxiv_2501_00902.isBounded_inletPolygonDomain`,
  `Papers.arxiv_2501_00902.closure_inletPolygonDomain`,
  `Papers.arxiv_2501_00902.isJordanCurve_frontier_inletPolygonDomain`,
  `Papers.arxiv_2501_00902.isJordanDomain_inletPolygonDomain`,
  `Papers.arxiv_2501_00902.not_convex_inletPolygonDomain`,
  `Papers.arxiv_2501_00902.closure_inletPolygonDomain_subset_neg_slitPlane`,
  `Papers.arxiv_2501_00902.ball_subset_inletPolygonDomain`,
  `Papers.arxiv_2501_00902.inletPolygonDomain_subset_closedBall`: explicit nonconvex U-shaped
  polygonal Jordan domain and its topological, geometric, and slit-plane properties.
* `Papers.arxiv_2501_00902.fig6_inlet_sqrt_neg_witness`,
  `Papers.arxiv_2501_00902.fig6_inlet_rate_tendsto_one`: witness for $f(z) = (-z)^{1/2}$ on
  `closure (inletPolygonDomain L w)` and proof that the polynomial convergence threshold tends to
  `1` as inlet length $L \to \infty$.
* `Papers.arxiv_2501_00902.inlet_superset_rate_bound`,
  `Papers.arxiv_2501_00902.inlet_superset_sqrt_obstruction`,
  `Papers.arxiv_2501_00902.inlet_superset_rate_tendsto_one`: corollaries transferring the inlet
  bottleneck to any Jordan domain containing `inletPolygonDomain L w` while avoiding `0` in its
  closure.

## Source correspondence

* Lloyd N. Trefethen, *Rational Approximation*, arXiv:2501.00902, Figure 6 and surrounding
  discussion of nonconvex domains with singularities in an inlet (`p.tex`, lines 141–160).

## Formalization Notes

None.
-/

public section

open Bornology Complex Filter Metric Polynomial Set Topology
open scoped Interval Real

namespace Papers.arxiv_2501_00902

/-! ### 1. Conformal Domain Monotonicity, Translation, and General Inlet Bottleneck -/

section MonotonicityAndTranslation

private lemma norm_exteriorConformalMap_ge_one {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z : ℂ} (hz : z ∈ Dᶜ) : 1 ≤ ‖exteriorConformalMap D z‖ := by
  simpa [mem_compl_iff, mem_ball_zero_iff] using (exteriorConformalMap_bijOn_compl hD).mapsTo hz

private lemma exteriorConformalMap_ne_zero {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z : ℂ} (hz : z ∈ Dᶜ) : exteriorConformalMap D z ≠ 0 := fun h0 ↦ by
  have h1 := norm_exteriorConformalMap_ge_one hD hz
  rw [h0, norm_zero] at h1
  linarith

private lemma one_lt_norm_exteriorConformalMap {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z : ℂ} (hz : z ∈ (closure D)ᶜ) : 1 < ‖exteriorConformalMap D z‖ := by
  simpa [mem_compl_iff, mem_closedBall_zero_iff] using
    (exteriorConformalMap_bijOn_compl_closure hD).mapsTo hz

/-- **Domain monotonicity of exterior conformal modulus**: if `D₁ ⊆ D₂` are planar Jordan domains,
then `‖exteriorConformalMap D₂ z‖ ≤ ‖exteriorConformalMap D₁ z‖` for all `z ∈ D₂ᶜ`. -/
theorem norm_exteriorConformalMap_anti {D₁ D₂ : Set ℂ}
    (hD₁ : TauCeti.IsJordanDomain D₁) (hD₂ : TauCeti.IsJordanDomain D₂)
    (hsub : D₁ ⊆ D₂) :
    ∀ z ∈ D₂ᶜ, ‖exteriorConformalMap D₂ z‖ ≤ ‖exteriorConformalMap D₁ z‖ := by
  let φ₁ := exteriorConformalMap D₁
  let φ₂ := exteriorConformalMap D₂
  have hc_sub : D₂ᶜ ⊆ D₁ᶜ := compl_subset_compl.mpr hsub
  have hcl_sub : (closure D₂)ᶜ ⊆ (closure D₁)ᶜ := compl_subset_compl.mpr (closure_mono hsub)
  have hcont : ContinuousOn (fun z ↦ φ₂ z / φ₁ z) D₂ᶜ :=
    (exteriorConformalMap_continuousOn hD₂).div
      ((exteriorConformalMap_continuousOn hD₁).mono hc_sub)
      fun z hz ↦ exteriorConformalMap_ne_zero hD₁ (hc_sub hz)
  have hdiff : DifferentiableOn ℂ (fun z ↦ φ₂ z / φ₁ z) (closure D₂)ᶜ :=
    (exteriorConformalMap_differentiableOn hD₂).div
      ((exteriorConformalMap_differentiableOn hD₁).mono hcl_sub)
      fun z hz ↦ exteriorConformalMap_ne_zero hD₁
        (hc_sub (compl_subset_compl.mpr subset_closure hz))
  have hbdd : IsBoundedUnder (· ≤ ·) (cobounded ℂ) fun z ↦ ‖φ₂ z / φ₁ z‖ := by
    obtain ⟨c₁, hc₁, hlim₁⟩ := exteriorConformalMap_tendsto_div_id hD₁
    obtain ⟨c₂, _, hlim₂⟩ := exteriorConformalMap_tendsto_div_id hD₂
    have hq_lim : Tendsto (fun z ↦ φ₂ z / φ₁ z) (cobounded ℂ) (𝓝 ((c₂ : ℂ) / (c₁ : ℂ))) := by
      refine (hlim₂.div hlim₁ (ofReal_ne_zero.mpr hc₁.ne')).congr' ?_
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp hz
      change exteriorConformalMap D₂ z / z / (exteriorConformalMap D₁ z / z) =
        exteriorConformalMap D₂ z / exteriorConformalMap D₁ z
      field_simp [hz0]
    exact hq_lim.norm.isBoundedUnder_le
  have hfront : ∀ z ∈ frontier D₂, ‖φ₂ z / φ₁ z‖ ≤ 1 := fun z hz ↦ by
    have hz_compl : z ∈ D₂ᶜ := by
      rw [frontier, hD₂.isOpen.interior_eq] at hz
      exact hz.2
    have h2 : ‖φ₂ z‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD₂).mapsTo hz)
    have h1 : 1 ≤ ‖φ₁ z‖ := norm_exteriorConformalMap_ge_one hD₁ (hc_sub hz_compl)
    rw [norm_div, h2]
    exact div_le_one_of_le₀ h1 (norm_nonneg _)
  have hbound := norm_le_of_forall_frontier_norm_le_exterior hD₂ hcont hdiff hbdd hfront
  intro z hz
  have h1_pos : 0 < ‖φ₁ z‖ :=
    lt_of_lt_of_le one_pos (norm_exteriorConformalMap_ge_one hD₁ (hc_sub hz))
  have hle := hbound z hz
  change ‖φ₂ z / φ₁ z‖ ≤ 1 at hle
  rwa [norm_div, div_le_one h1_pos] at hle

/-- Translating a planar Jordan domain `D` by `a : ℂ` yields a planar Jordan domain. -/
theorem isJordanDomain_image_add {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) (a : ℂ) :
    TauCeti.IsJordanDomain ((· + a) '' D) where
  isOpen := by
    rw [← Homeomorph.coe_addRight a]
    exact (Homeomorph.addRight a).isOpen_image.mpr hD.isOpen
  isConnected := hD.isConnected.image _ (continuous_id.add continuous_const).continuousOn
  isBounded := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hD.isBounded
    refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖a‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_add_le z a).trans (add_le_add (hR z hz) le_rfl)
  isJordanCurve_frontier := by
    rw [← Homeomorph.coe_addRight a, ← (Homeomorph.addRight a).image_frontier D,
      TauCeti.isJordanCurve_image_homeomorph_iff]
    exact hD.isJordanCurve_frontier

/-- **Translation invariance of exterior conformal mappings**: for any Jordan domain `D` and
`a : ℂ`, `exteriorConformalMap ((· + a) '' D) (z + a) = exteriorConformalMap D z` on `Dᶜ`. -/
theorem exteriorConformalMap_image_add {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) (a : ℂ) :
    ∀ z ∈ Dᶜ, exteriorConformalMap ((· + a) '' D) (z + a) = exteriorConformalMap D z := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight a
  let D' : Set ℂ := (· + a) '' D
  have hD' : TauCeti.IsJordanDomain D' := isJordanDomain_image_add hD a
  let φ : ℂ → ℂ := fun w ↦ exteriorConformalMap D (w - a)
  have hsub_compl : MapsTo (· - a) D'ᶜ Dᶜ := fun w hw hz ↦
    hw ⟨w - a, hz, sub_add_cancel w a⟩
  have hbij_compl_cl : BijOn (· - a) (closure D')ᶜ (closure D)ᶜ := by
    refine ⟨fun w hw hz ↦ hw ?_, (sub_left_injective (b := a)).injOn, fun z hz ↦ ?_⟩
    · rw [show D' = e '' D from rfl, ← e.image_closure D]
      exact ⟨w - a, hz, sub_add_cancel w a⟩
    · refine ⟨z + a, fun hcl ↦ hz ?_, add_sub_cancel_right z a⟩
      rw [show D' = e '' D from rfl, ← e.image_closure D] at hcl
      rcases hcl with ⟨u, hu, hu_eq⟩
      have hu_z : u = z := add_right_cancel hu_eq
      exact hu_z ▸ hu
  have hbij_front : BijOn (· - a) (frontier D') (frontier D) := by
    refine ⟨fun w hw ↦ ?_, (sub_left_injective (b := a)).injOn, fun z hz ↦ ?_⟩
    · rw [show D' = e '' D from rfl, ← e.image_frontier D] at hw
      rcases hw with ⟨u, hu, rfl⟩
      simpa [e] using hu
    · rw [show D' = e '' D from rfl, ← e.image_frontier D]
      exact ⟨z + a, ⟨z, hz, rfl⟩, add_sub_cancel_right z a⟩
  have hnorm : IsNormalizedExteriorConformal D' φ := by
    refine ⟨(exteriorConformalMap_differentiableOn hD).comp
      (differentiableOn_id.sub (differentiableOn_const a)) hbij_compl_cl.mapsTo,
      (exteriorConformalMap_continuousOn hD).comp
        (continuousOn_id.sub continuousOn_const) hsub_compl,
      (exteriorConformalMap_bijOn_compl_closure hD).comp hbij_compl_cl,
      (exteriorConformalMap_bijOn_frontier hD).comp hbij_front, ?_⟩
    obtain ⟨c, hc, hlim⟩ := exteriorConformalMap_tendsto_div_id hD
    refine ⟨c, hc, ?_⟩
    have hsub_cb : Tendsto (fun w : ℂ ↦ w - a) (cobounded ℂ) (cobounded ℂ) := by
      rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
      intro R _
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop (R + ‖a‖)] with
        w hw
      have htri : ‖w‖ ≤ ‖w - a‖ + ‖a‖ := by simpa using norm_add_le (w - a) a
      linarith
    have hratio : Tendsto (fun w : ℂ ↦ (w - a) / w) (cobounded ℂ) (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun w : ℂ ↦ 1 - a * w⁻¹) (cobounded ℂ) (𝓝 (1 - 0)) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv₀_cobounded.const_mul a)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop 0] with w hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp hw
      field_simp [hw0]
    have hprod : Tendsto (fun w ↦ φ w / w) (cobounded ℂ) (𝓝 ((c : ℂ) * 1)) := by
      refine ((hlim.comp hsub_cb).mul hratio).congr' ?_
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop ‖a‖] with w hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg a) hw)
      have hwa0 : w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; linarith
      dsimp only [Function.comp_def, φ]
      field_simp [hw0, hwa0]
    simpa [mul_one] using hprod
  have heq := eqOn_exteriorConformalMap hD' hnorm
  intro z hz
  have hza : z + a ∈ D'ᶜ := fun hz' ↦ by
    rcases hz' with ⟨u, hu, hu_eq⟩
    exact hz ((add_right_cancel hu_eq) ▸ hu)
  have hres := (heq hza).symm
  dsimp only [φ] at hres
  rwa [add_sub_cancel_right] at hres

end MonotonicityAndTranslation

section GeneralInletBottleneck

/-- Shifted Heron/Padé square-root rational approximation bound: on any compact `K : Set ℂ` such
that `-(z - z₀) ∈ slitPlane` for all `z ∈ K`, `ratBestError K n (fun z ↦ (-(z - z₀)) ^ (1/2 : ℂ))`
decays geometrically at rate `q ^ (2 * n)` with `q < 1`. -/
theorem ratBestError_sub_cpow_half_le {K : Set ℂ} (hK : IsCompact K) (z₀ : ℂ)
    (hK_slit : ∀ z ∈ K, -(z - z₀) ∈ slitPlane) :
    let q : ℝ := supNormOn K
      (fun z ↦ (1 - (-(z - z₀)) ^ (1 / 2 : ℂ)) / (1 + (-(z - z₀)) ^ (1 / 2 : ℂ)))
    q < 1 ∧ ∃ C₀ > (0 : ℝ), ∀ n : ℕ,
      ratBestError K n (fun z ↦ (-(z - z₀)) ^ (1 / 2 : ℂ)) ≤ C₀ * q ^ (2 * n) := by
  let K' : Set ℂ := (· - z₀) '' K
  have hK' : IsCompact K' := hK.image (continuous_id.sub continuous_const)
  have hK'_slit : K' ⊆ {w : ℂ | -w ∈ slitPlane} := by
    rintro _ ⟨z, hz, rfl⟩
    exact hK_slit z hz
  obtain ⟨hq', C₀, hC₀, hrate'⟩ := ratBestError_neg_cpow_half_le hK' hK'_slit
  have hq_eq :
      supNormOn K (fun z ↦ (1 - (-(z - z₀)) ^ (1 / 2 : ℂ)) / (1 + (-(z - z₀)) ^ (1 / 2 : ℂ))) =
        supNormOn K' (fun w ↦ (1 - (-w) ^ (1 / 2 : ℂ)) / (1 + (-w) ^ (1 / 2 : ℂ))) := by
    simp only [supNormOn_def, K', Set.image_image]
  rw [← hq_eq] at hq' hrate'
  refine ⟨hq', C₀, hC₀, fun n ↦ (?_ : ratBestError K n _ ≤ ratBestError K' n _).trans (hrate' n)⟩
  rw [ratBestError_def, ratBestError_def]
  refine le_csInf
    ⟨supNormOn K' (fun w ↦ (-w) ^ (1 / 2 : ℂ)), 0, 1, Nat.zero_le n, by simp,
      one_ne_zero, fun _ _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨p, q, hp, hq, hq0, hqK', rfl⟩
  let p₁ : ℂ[X] := p.comp (X - C z₀)
  let q₁ : ℂ[X] := q.comp (X - C z₀)
  have hdeg_lin : (X - C z₀ : ℂ[X]).natDegree ≤ 1 := (natDegree_X_sub_C z₀).le
  have hp₁ : p₁.natDegree ≤ n := natDegree_comp_le.trans (by nlinarith)
  have hq₁ : q₁.natDegree ≤ n := natDegree_comp_le.trans (by nlinarith)
  have hq₁0 : q₁ ≠ 0 := fun h0 ↦ by
    have hrec : q₁.comp (X + C z₀) = q := by
      dsimp only [q₁]
      rw [Polynomial.comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
    rw [h0, zero_comp] at hrec
    exact hq0 hrec.symm
  have hq₁K : ∀ z ∈ K, q₁.eval z ≠ 0 := fun z hz ↦ by
    simpa [q₁, eval_comp] using hqK' (z - z₀) ⟨z, hz, rfl⟩
  have hsup_eq : supNormOn K (fun z ↦ (-(z - z₀)) ^ (1 / 2 : ℂ) - p₁.eval z / q₁.eval z) =
      supNormOn K' (fun w ↦ (-w) ^ (1 / 2 : ℂ) - p.eval w / q.eval w) := by
    simp only [supNormOn_def, K', Set.image_image, p₁, q₁, eval_comp, eval_sub, eval_X, eval_C]
  rw [← hsup_eq]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, he⟩ ↦ he ▸ supNormOn_nonneg K _⟩
    ⟨p₁, q₁, hp₁, hq₁, hq₁0, hq₁K, rfl⟩

private lemma eqOn_or_eqOn_neg_of_sq_eq {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (closure D)) (hg : ContinuousOn g (closure D))
    (hg_ne : ∀ z ∈ closure D, g z ≠ 0) (hsq : ∀ z ∈ D, f z ^ 2 = g z ^ 2) :
    EqOn f g (closure D) ∨ EqOn f (fun z ↦ -g z) (closure D) := by
  have hsq_cl : ∀ z ∈ closure D, f z ^ 2 = g z ^ 2 := by
    intro z hz
    have hlim : Tendsto (fun w ↦ f w ^ 2 - g w ^ 2) (nhdsWithin z D) (𝓝 (f z ^ 2 - g z ^ 2)) :=
      ((hf.pow 2).sub (hg.pow 2) z hz).tendsto.mono_left (nhdsWithin_mono z subset_closure)
    have hzero : Tendsto (fun w ↦ f w ^ 2 - g w ^ 2) (nhdsWithin z D) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun w hw ↦ (sub_eq_zero.mpr (hsq w hw)).symm)
    have : (nhdsWithin z D).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)
  let h : ℂ → ℂ := fun z ↦ f z / g z
  have hh_cont : ContinuousOn h (closure D) := hf.div hg hg_ne
  have hh_sq : ∀ z ∈ closure D, h z = 1 ∨ h z = -1 := fun z hz ↦ by
    have h1 : h z ^ 2 = 1 := by
      dsimp only [h]
      rw [div_pow, hsq_cl z hz, div_self (pow_ne_zero 2 (hg_ne z hz))]
    exact sq_eq_one_iff.mp h1
  have hconn : IsPreconnected (h '' closure D) :=
    (hD.isConnected.closure.image h hh_cont).isPreconnected
  have hcover : h '' closure D ⊆ ball (1 : ℂ) 1 ∪ ball (-1 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hh_sq z hz with h1 | h1 <;> [left; right] <;> simp [h1]
  have hdisj : Disjoint (ball (1 : ℂ) 1) (ball (-1 : ℂ) 1) := by
    rw [Set.disjoint_iff]
    rintro w ⟨h1, h2⟩
    rw [mem_ball, dist_eq_norm] at h1 h2
    have htri : ‖(1 : ℂ) - (-1)‖ ≤ ‖w - 1‖ + ‖w - (-1)‖ := by
      calc ‖(1 : ℂ) - (-1)‖ = ‖(1 - w) + (w - (-1))‖ := by ring_nf
        _ ≤ ‖1 - w‖ + ‖w - (-1)‖ := norm_add_le _ _
        _ = ‖w - 1‖ + ‖w - (-1)‖ := by rw [norm_sub_rev]
    rw [show (1 : ℂ) - (-1) = 2 by ring, norm_ofNat] at htri
    linarith
  rcases hconn.subset_or_subset isOpen_ball isOpen_ball hdisj hcover with hpos | hneg
  · left
    intro z hz
    have h1 : h z ∈ ball (1 : ℂ) 1 := hpos ⟨z, hz, rfl⟩
    rcases hh_sq z hz with hval | hval
    · exact (div_eq_one_iff_eq (hg_ne z hz)).mp hval
    · exfalso
      rw [hval, mem_ball, dist_eq_norm, show (-1 : ℂ) - 1 = -2 by ring, norm_neg, norm_ofNat] at h1
      norm_num at h1
  · right
    intro z hz
    have h1 : h z ∈ ball (-1 : ℂ) 1 := hneg ⟨z, hz, rfl⟩
    rcases hh_sq z hz with hval | hval
    · exfalso
      rw [hval, mem_ball, dist_eq_norm, show (1 : ℂ) - (-1) = 2 by ring, norm_ofNat] at h1
      norm_num at h1
    · exact (div_eq_iff (hg_ne z hz)).mp hval |>.trans (neg_one_mul _)

private lemma polyBestError_eq_of_eqOn {K : Set ℂ} {n : ℕ} {f g : ℂ → ℂ} (hfg : EqOn f g K) :
    polyBestError K n f = polyBestError K n g := by
  simp only [polyBestError_def]
  congr 1
  ext x
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · exact supNormOn_congr fun z hz ↦ by rw [hfg hz]
  · exact supNormOn_congr fun z hz ↦ by rw [hfg hz]

private lemma ratBestError_eq_of_eqOn {K : Set ℂ} {n : ℕ} {f g : ℂ → ℂ} (hfg : EqOn f g K) :
    ratBestError K n f = ratBestError K n g := by
  simp only [ratBestError_def]
  congr 1
  ext x
  constructor <;> rintro ⟨p, q, hp, hq, hq0, hqK, rfl⟩ <;> refine ⟨p, q, hp, hq, hq0, hqK, ?_⟩
  · exact supNormOn_congr fun z hz ↦ by rw [hfg hz]
  · exact supNormOn_congr fun z hz ↦ by rw [hfg hz]

private lemma filledHull_jordanLevelDomain {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {r : ℝ} (hr : 1 < r) :
    TauCeti.filledHull (jordanLevelDomain D r) = jordanLevelDomain D r := by
  let U := jordanLevelDomain D r
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hcompl_eq : Uᶜ = exteriorConformalInv D '' (ball (0 : ℂ) r)ᶜ := by
    ext z
    simp only [U, mem_compl_iff, mem_jordanLevelDomain_iff, not_or, not_and, not_lt, mem_image]
    constructor
    · rintro ⟨hzD, hz_norm⟩
      refine ⟨exteriorConformalMap D z, ?_, ?_⟩
      · simpa [mem_compl_iff, mem_ball_zero_iff, not_lt] using hz_norm hzD
      · exact exteriorConformalInv_leftInvOn hD hzD
    · rintro ⟨w, hw, rfl⟩
      have hw1 : w ∈ (ball (0 : ℂ) 1)ᶜ := by
        simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hw ⊢
        linarith
      have hzD : exteriorConformalInv D w ∈ Dᶜ :=
        (exteriorConformalInv_bijOn_compl_ball hD).mapsTo hw1
      refine ⟨hzD, fun _ ↦ ?_⟩
      rw [exteriorConformalInv_rightInvOn hD hw1]
      simpa [mem_compl_iff, mem_ball_zero_iff, not_lt] using hw
  have hpre : IsPreconnected Uᶜ := by
    rw [hcompl_eq]
    have hconn_out : IsConnected ((closedBall (0 : ℂ) r)ᶜ : Set ℂ) := by
      rw [← TauCeti.jordanOutside_sphere 0 hr0.le]
      exact (TauCeti.isJordanCurve_sphere 0 hr0).isConnected_jordanOutside
    have hcl : closure ((closedBall (0 : ℂ) r)ᶜ : Set ℂ) = (ball (0 : ℂ) r)ᶜ := by
      refine subset_antisymm (isOpen_ball.isClosed_compl.closure_subset_iff.mpr
        (compl_subset_compl.mpr ball_subset_closedBall)) fun w hw ↦ ?_
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hw
      rcases lt_or_eq_of_le hw with hlt | heq
      · exact subset_closure (by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hlt)
      · have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
        rw [Metric.mem_closure_iff]
        intro ε hε
        let t : ℝ := 1 + ε / (2 * r)
        refine ⟨(t : ℂ) * w, ?_, ?_⟩
        · have ht1 : 1 < t := by dsimp [t]; linarith [div_pos hε (by positivity : 0 < 2 * r)]
          simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (zero_le_one.trans ht1.le), ← heq] using
            lt_mul_of_one_lt_left hr0 ht1
        · rw [dist_eq_norm, show w - (t : ℂ) * w = ((1 - t : ℝ) : ℂ) * w by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, ← heq]
          have h1t : |1 - t| = ε / (2 * r) := by
            dsimp [t]
            rw [show (1 : ℝ) - (1 + ε / (2 * r)) = -(ε / (2 * r)) by ring, abs_neg,
              abs_of_pos (by positivity)]
          rw [h1t]
          calc ε / (2 * r) * r = ε / 2 := by field_simp [hr0.ne']
            _ < ε := by linarith
    have hsub1 : ((ball (0 : ℂ) r)ᶜ : Set ℂ) ⊆ (ball (0 : ℂ) 1)ᶜ := fun w hw ↦ by
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hw ⊢
      linarith
    exact (hcl ▸ hconn_out.closure).isPreconnected.image _
      ((exteriorConformalInv_continuousOn hD).mono hsub1)
  have hunbdd : ¬ Bornology.IsBounded Uᶜ := by
    intro hb
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
    obtain ⟨c, hc, hlim⟩ := exteriorConformalMap_tendsto_div_id hD
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hD.isBounded
    have hev1 : ∀ᶠ z in cobounded ℂ, c / 2 ≤ ‖exteriorConformalMap D z / z‖ := by
      have hball_nhds : Metric.ball (c : ℂ) (c / 2) ∈ 𝓝 (c : ℂ) :=
        Metric.ball_mem_nhds _ (by positivity)
      filter_upwards [hlim.eventually hball_nhds] with z hz
      have h1 := norm_sub_norm_le (c : ℂ) (exteriorConformalMap D z / z)
      have h2 : ‖(c : ℂ) - exteriorConformalMap D z / z‖ < c / 2 := by
        rw [norm_sub_rev]
        simpa [dist_eq_norm] using hz
      have h3 : ‖(c : ℂ)‖ = c := by simp [hc.le]
      linarith
    let R_big : ℝ := max (max (R₀ + 1) (M + 1)) (2 * r / c + 1)
    have hR_big_pos : 0 < R_big := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    obtain ⟨z, hz_cob, hz_norm⟩ :=
      (hev1.and ((tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop R_big)).exists
    have hzD : z ∈ Dᶜ := fun hz ↦ by
      have := hR₀ z hz
      have : R₀ + 1 ≤ R_big := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hzr : r ≤ ‖exteriorConformalMap D z‖ := by
      have hz_pos : 0 < ‖z‖ := hR_big_pos.trans hz_norm
      have h2r : 2 * r / c < ‖z‖ := lt_of_le_of_lt
        (le_trans (by linarith) (le_max_right _ _)) hz_norm
      have hmul := mul_le_mul_of_nonneg_right hz_cob hz_pos.le
      rw [norm_div, div_mul_cancel₀ _ hz_pos.ne'] at hmul
      have : r < c / 2 * ‖z‖ := by
        calc r = c / 2 * (2 * r / c) := by field_simp [hc.ne']
          _ < c / 2 * ‖z‖ := by gcongr
      linarith
    have hzU : z ∈ Uᶜ := fun h ↦ by
      rcases h with h1 | ⟨_, h2⟩
      · exact hzD h1
      · linarith
    have hzM := hM z hzU
    have : M + 1 ≤ R_big := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  exact TauCeti.filledHull_eq_self hpre hunbdd

/-- **Conformal polynomial upper bound for square-root branches**: if `D` is a Jordan domain,
`z₀ ∈ (closure D)ᶜ`, and `f` is continuous on `closure D` satisfying `f z ^ 2 = -(z - z₀)` on `D`,
then `f` extends holomorphically to every level domain `jordanLevelDomain D r` with
`1 < r < ‖exteriorConformalMap D z₀‖`, yielding exponential polynomial convergence `O(r^(-n))`
for every `1 < r < ‖exteriorConformalMap D z₀‖`. -/
theorem polyBestError_le_of_sqrt_branch {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ (closure D)ᶜ) {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closure D))
    (hsq : ∀ z ∈ D, f z ^ 2 = -(z - z₀)) :
    ∀ r : ℝ, 1 < r → r < ‖exteriorConformalMap D z₀‖ →
      ∃ M > (0 : ℝ), ∀ n : ℕ, polyBestError (closure D) n f ≤ M * r ^ (-(n : ℤ)) := by
  intro r hr hrz₀
  let r' : ℝ := (r + ‖exteriorConformalMap D z₀‖) / 2
  have hr'_gt : r < r' := by dsimp [r']; linarith
  have hr'_gt1 : 1 < r' := hr.trans hr'_gt
  have hr'_lt : r' < ‖exteriorConformalMap D z₀‖ := by dsimp [r']; linarith
  let U : Set ℂ := jordanLevelDomain D r'
  have hUo : IsOpen U := isOpen_jordanLevelDomain hD r'
  have hU_hull : TauCeti.filledHull U ⊆ U := (filledHull_jordanLevelDomain hD hr'_gt1).subset
  have hz₀_not_U : z₀ ∉ U := by
    rintro (h1 | ⟨_, h2⟩)
    · exact hz₀ (subset_closure h1)
    · linarith
  have hg_diff : DifferentiableOn ℂ (fun z ↦ -(z - z₀)) U :=
    ((differentiable_id.sub_const z₀).neg).differentiableOn
  have hg_ne0 : (0 : ℂ) ∉ (fun z ↦ -(z - z₀)) '' U := by
    rintro ⟨z, hz, heq⟩
    have hz_eq : z = z₀ := by linear_combination -heq
    exact hz₀_not_U (hz_eq ▸ hz)
  obtain ⟨G, hG_diff, hG_sq⟩ :=
    TauCeti.Contour.exists_differentiableOn_pow_eq_of_filledHull_subset hUo hU_hull hg_diff hg_ne0
      (n := 2) two_ne_zero
  have hcl_sub : closure D ⊆ U := closure_subset_jordanLevelDomain hD hr'_gt1
  have hG_cont : ContinuousOn G (closure D) := hG_diff.continuousOn.mono hcl_sub
  have hG_ne : ∀ z ∈ closure D, G z ≠ 0 := fun z hz h0 ↦ by
    have hsq0 := hG_sq (hcl_sub hz)
    dsimp only at hsq0
    rw [h0, zero_pow two_ne_zero] at hsq0
    have hz_eq : z = z₀ := by linear_combination -hsq0.symm
    exact hz₀ (hz_eq ▸ hz)
  have hsq' : ∀ z ∈ D, f z ^ 2 = G z ^ 2 := fun z hz ↦ by
    rw [hsq z hz]
    exact (hG_sq (hcl_sub (subset_closure hz))).symm
  rcases eqOn_or_eqOn_neg_of_sq_eq hD hf_cont hG_cont hG_ne hsq' with hpos | hneg
  · have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hUo
    obtain ⟨M, hM, hrate⟩ :=
      polyBestError_le_geometric_of_jordanLevel hD hr'_gt1 hG_an r hr hr'_gt
    refine ⟨M, hM, fun n ↦ ?_⟩
    rw [polyBestError_eq_of_eqOn hpos]
    exact hrate n
  · have hG_an : AnalyticOnNhd ℂ (fun z ↦ -G z) U := (hG_diff.neg).analyticOnNhd hUo
    obtain ⟨M, hM, hrate⟩ :=
      polyBestError_le_geometric_of_jordanLevel hD hr'_gt1 hG_an r hr hr'_gt
    refine ⟨M, hM, fun n ↦ ?_⟩
    rw [polyBestError_eq_of_eqOn hneg]
    exact hrate n

/-- **General inlet bottleneck for square-root singularities**: for any planar Jordan domain `D`
enclosing an inlet `(0, L) × (-w, w) ⊆ (closure D)ᶜ` with walls `{0} × [-w, w] ⊆ frontier D` and
`[0, L] × {-w, w} ⊆ frontier D`, any branch point `z₀ ∈ (0, L) × (-w, w)`, and any continuous
function `f` on `closure D` satisfying `f z ^ 2 = -(z - z₀)` on `D`:
1. `1 < ‖exteriorConformalMap D z₀‖ ≤ R_inlet`.
2. Polynomial approximants converge exponentially at rate `O(r^(-n))` for every
   `1 < r < ‖exteriorConformalMap D z₀‖`.
3. No polynomial convergence rate `O(R^(-n))` can have
   `R > exp (√2 * M_L * cosh(π z₀.re/(4w)) * cos(π z₀.im/(4w)) / cosh(π L/(4w)))`.
4. When additionally `∀ z ∈ closure D, -(z - z₀) ∈ slitPlane`, type-`(n, n)` rational approximants
   to `f` itself achieve geometric convergence `O(q ^ (2 * n))` with `q < 1`. -/
theorem inlet_sqrt_bottleneck {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {L w : ℝ} (hL : 0 < L) (hw : 0 < w)
    (hR_sub : { z : ℂ | z.re ∈ Ioo 0 L ∧ z.im ∈ Ioo (-w) w } ⊆ (closure D)ᶜ)
    (hwall_left : { z : ℂ | z.re = 0 ∧ z.im ∈ Icc (-w) w } ⊆ frontier D)
    (hwall_horiz : { z : ℂ | z.re ∈ Icc 0 L ∧ (z.im = -w ∨ z.im = w) } ⊆ frontier D)
    {z₀ : ℂ} (hz₀ : z₀ ∈ { z : ℂ | z.re ∈ Ioo 0 L ∧ z.im ∈ Ioo (-w) w })
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closure D))
    (hsq : ∀ z ∈ D, f z ^ 2 = -(z - z₀)) :
    let M_L := max 0 (Real.log (supNormOn { z : ℂ | z.re = L ∧ z.im ∈ Icc (-w) w }
      (exteriorConformalMap D)))
    let R_inlet := Real.exp (Real.sqrt 2 * M_L *
      (Real.cosh (Real.pi * z₀.re / (4 * w)) * Real.cos (Real.pi * z₀.im / (4 * w))) /
      Real.cosh (Real.pi * L / (4 * w)))
    (1 < ‖exteriorConformalMap D z₀‖ ∧ ‖exteriorConformalMap D z₀‖ ≤ R_inlet) ∧
    (∀ r : ℝ, 1 < r → r < ‖exteriorConformalMap D z₀‖ →
      ∃ M > (0 : ℝ), ∀ n : ℕ, polyBestError (closure D) n f ≤ M * r ^ (-(n : ℤ))) ∧
    (∀ R : ℝ, R_inlet < R → ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
      polyBestError (closure D) n f ≤ M * R ^ (-(n : ℤ))) ∧
    ((∀ z ∈ closure D, -(z - z₀) ∈ slitPlane) →
      let q := supNormOn (closure D)
        (fun z ↦ (1 - (-(z - z₀)) ^ (1 / 2 : ℂ)) / (1 + (-(z - z₀)) ^ (1 / 2 : ℂ)))
      q < 1 ∧ ∃ C₀ > (0 : ℝ), ∀ n : ℕ,
        ratBestError (closure D) n f ≤ C₀ * q ^ (2 * n)) := by
  have hz₀_cl : z₀ ∈ (closure D)ᶜ := hR_sub hz₀
  have h1_lt : 1 < ‖exteriorConformalMap D z₀‖ := one_lt_norm_exteriorConformalMap hD hz₀_cl
  have h_inlet := norm_exteriorConformalMap_inlet_le hD hL hw hR_sub hwall_left hwall_horiz z₀ hz₀
  refine ⟨⟨h1_lt, h_inlet⟩, polyBestError_le_of_sqrt_branch hD hz₀_cl hf_cont hsq,
    fun R hR ↦ not_polyBestError_decay_faster_than_sqrt_branch hD hz₀_cl hf_cont hsq R
      (lt_of_le_of_lt h_inlet hR),
    fun hK_slit ↦ ?_⟩
  obtain ⟨hq, C₀, hC₀, hrate⟩ := ratBestError_sub_cpow_half_le hD.isCompact_closure z₀ hK_slit
  refine ⟨hq, C₀, hC₀, fun n ↦ ?_⟩
  let g : ℂ → ℂ := fun z ↦ (-(z - z₀)) ^ (1 / 2 : ℂ)
  have hg_cont : ContinuousOn g (closure D) :=
    ((continuous_id.sub continuous_const).neg.continuousOn).cpow_const fun z hz ↦ hK_slit z hz
  have hg_ne : ∀ z ∈ closure D, g z ≠ 0 := fun z hz ↦ by
    have hne : -(z - z₀) ≠ 0 := Complex.slitPlane_ne_zero (hK_slit z hz)
    dsimp only [g]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
  have hsq' : ∀ z ∈ D, f z ^ 2 = g z ^ 2 := fun z hz ↦ by
    have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
    rw [hsq z hz]
    dsimp only [g]
    rw [hhalf, cpow_ofNat_inv_pow]
  have hrat_eq : ratBestError (closure D) n f = ratBestError (closure D) n g := by
    rcases eqOn_or_eqOn_neg_of_sq_eq hD hf_cont hg_cont hg_ne hsq' with hpos | hneg
    · exact ratBestError_eq_of_eqOn hpos
    · rw [ratBestError_eq_of_eqOn hneg]
      have hsmul : (fun z ↦ -g z) = (-1 : ℂ) • g := by ext z; simp
      rw [hsmul, ratBestError_smul]
      simp
  rw [hrat_eq]
  exact hrate n

end GeneralInletBottleneck

/-! ### 2. Concrete Nonconvex U-Shaped Jordan Domain (`inletPolygonDomain`) -/

section InletPolygonDomain

/-- Concrete U-shaped nonconvex polygonal Jordan domain with inlet of length `L` and half-width
`w`: `(-2, L - 1) × (-2w, 2w) \ ([-1, ∞) × [-w, w])`. -/
@[expose, nolint defsWithUnderscore] def inletPolygonDomain (L w : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Ioo (-2) (L - 1) ∧ z.im ∈ Ioo (-2 * w) (2 * w) ∧
    ¬ (z.re ∈ Ici (-1) ∧ z.im ∈ Icc (-w) w)}

/-- Definitional formula for `inletPolygonDomain`. -/
theorem inletPolygonDomain_def (L w : ℝ) :
    inletPolygonDomain L w =
      {z : ℂ | z.re ∈ Ioo (-2) (L - 1) ∧ z.im ∈ Ioo (-2 * w) (2 * w) ∧
        ¬ (z.re ∈ Ici (-1) ∧ z.im ∈ Icc (-w) w)} :=
  rfl

/-- Membership characterization for `inletPolygonDomain`. -/
@[simp, grind =]
theorem mem_inletPolygonDomain_iff {L w : ℝ} {z : ℂ} :
    z ∈ inletPolygonDomain L w ↔
      z.re ∈ Ioo (-2) (L - 1) ∧ z.im ∈ Ioo (-2 * w) (2 * w) ∧
        ¬ (z.re ∈ Ici (-1) ∧ z.im ∈ Icc (-w) w) :=
  Iff.rfl

/-- `inletPolygonDomain L w` is open for all `L, w : ℝ`. -/
theorem isOpen_inletPolygonDomain (L w : ℝ) : IsOpen (inletPolygonDomain L w) := by
  have heq : inletPolygonDomain L w =
      (Complex.re ⁻¹' Ioo (-2) (L - 1)) ∩ (Complex.im ⁻¹' Ioo (-2 * w) (2 * w)) ∩
        ((Complex.re ⁻¹' Ici (-1)) ∩ (Complex.im ⁻¹' Icc (-w) w))ᶜ := by
    ext z
    simp only [mem_inletPolygonDomain_iff, mem_inter_iff, mem_preimage, mem_compl_iff]
    tauto
  rw [heq]
  exact ((isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)).inter
    ((isClosed_Ici.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)).isOpen_compl

/-- `inletPolygonDomain L w` is bounded for all `L, w : ℝ`. -/
theorem isBounded_inletPolygonDomain (L w : ℝ) :
    Bornology.IsBounded (inletPolygonDomain L w) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨max 2 |L - 1| + 2 * |w|, fun z hz ↦ ?_⟩
  rw [mem_inletPolygonDomain_iff] at hz
  have hre : |z.re| ≤ max 2 |L - 1| := abs_le.mpr
    ⟨by linarith [hz.1.1, le_max_left (2 : ℝ) |L - 1|],
      le_trans hz.1.2.le (le_trans (le_abs_self _) (le_max_right _ _))⟩
  have hw_abs := abs_le.mp (le_refl |w|)
  have him : |z.im| ≤ 2 * |w| := abs_le.mpr
    ⟨by linarith [hz.2.1.1, hw_abs.2], by linarith [hz.2.1.2, hw_abs.2]⟩
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre him)

private lemma closure_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    closure {z : ℂ | z.re ∈ Ioo a b ∧ z.im ∈ Ioo c d} =
      {z : ℂ | z.re ∈ Icc a b ∧ z.im ∈ Icc c d} := by
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  change closure (e ⁻¹' (Ioo a b ×ˢ Ioo c d)) = e ⁻¹' (Icc a b ×ˢ Icc c d)
  rw [← e.preimage_closure, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]

/-- Exact characterization of `closure (inletPolygonDomain L w)` for `1 < L` and `0 < w`. -/
theorem closure_inletPolygonDomain {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    closure (inletPolygonDomain L w) =
      {z : ℂ | z.re ∈ Icc (-2) (L - 1) ∧ z.im ∈ Icc (-2 * w) (2 * w) ∧
        ¬ (z.re ∈ Ioi (-1) ∧ z.im ∈ Ioo (-w) w)} := by
  let R₁ : Set ℂ := {z : ℂ | z.re ∈ Ioo (-2) (-1) ∧ z.im ∈ Ioo (-2 * w) (2 * w)}
  let R₂ : Set ℂ := {z : ℂ | z.re ∈ Ioo (-2) (L - 1) ∧ z.im ∈ Ioo (-2 * w) (-w)}
  let R₃ : Set ℂ := {z : ℂ | z.re ∈ Ioo (-2) (L - 1) ∧ z.im ∈ Ioo w (2 * w)}
  have hsplit : inletPolygonDomain L w = R₁ ∪ R₂ ∪ R₃ := by
    ext z
    simp only [mem_inletPolygonDomain_iff, mem_union, mem_ofPred_eq, mem_Ioo, mem_Ici, mem_Icc,
      R₁, R₂, R₃]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hnot⟩
      by_cases hx : z.re < -1
      · exact Or.inl (Or.inl ⟨⟨hx1, hx⟩, ⟨hy1, hy2⟩⟩)
      · push Not at hx
        have hy : z.im < -w ∨ w < z.im := by
          by_contra hneg
          push Not at hneg
          exact hnot ⟨hx, hneg.1, hneg.2⟩
        rcases hy with hy_bot | hy_top
        · exact Or.inl (Or.inr ⟨⟨hx1, hx2⟩, ⟨hy1, hy_bot⟩⟩)
        · exact Or.inr ⟨⟨hx1, hx2⟩, ⟨hy_top, hy2⟩⟩
    · rintro ((⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩) |
        ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩)
      · exact ⟨⟨hx1, by linarith⟩, ⟨hy1, hy2⟩, fun h ↦ by linarith [h.1]⟩
      · exact ⟨⟨hx1, hx2⟩, ⟨hy1, by linarith⟩, fun h ↦ by linarith [h.2.1]⟩
      · exact ⟨⟨hx1, hx2⟩, ⟨by linarith, hy2⟩, fun h ↦ by linarith [h.2.2]⟩
  rw [hsplit, closure_union, closure_union,
    closure_rect (by norm_num) (by linarith),
    closure_rect (by linarith) (by linarith),
    closure_rect (by linarith) (by linarith)]
  ext z
  simp only [mem_union, mem_ofPred_eq, mem_Icc, mem_Ioi, mem_Ioo]
  constructor
  · rintro ((⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩) |
      ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩)
    · exact ⟨⟨hx1, by linarith⟩, ⟨hy1, hy2⟩, fun h ↦ by linarith [h.1]⟩
    · exact ⟨⟨hx1, hx2⟩, ⟨hy1, by linarith⟩, fun h ↦ by linarith [h.2.1]⟩
    · exact ⟨⟨hx1, hx2⟩, ⟨by linarith, hy2⟩, fun h ↦ by linarith [h.2.2]⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hnot⟩
    by_cases hx : z.re ≤ -1
    · exact Or.inl (Or.inl ⟨⟨hx1, hx⟩, ⟨hy1, hy2⟩⟩)
    · push Not at hx
      have hy : z.im ≤ -w ∨ w ≤ z.im := by
        by_contra hneg
        push Not at hneg
        exact hnot ⟨hx, hneg.1, hneg.2⟩
      rcases hy with hy_bot | hy_top
      · exact Or.inl (Or.inr ⟨⟨hx1, hx2⟩, ⟨hy1, hy_bot⟩⟩)
      · exact Or.inr ⟨⟨hx1, hx2⟩, ⟨hy_top, hy2⟩⟩

private noncomputable def inletVertex (L w : ℝ) : ℕ → ℂ
  | 0 => ((-2 : ℝ) : ℂ) + ((2 * w : ℝ) : ℂ) * I
  | 1 => ((-2 : ℝ) : ℂ) + ((-2 * w : ℝ) : ℂ) * I
  | 2 => ((L - 1 : ℝ) : ℂ) + ((-2 * w : ℝ) : ℂ) * I
  | 3 => ((L - 1 : ℝ) : ℂ) + ((-w : ℝ) : ℂ) * I
  | 4 => ((-1 : ℝ) : ℂ) + ((-w : ℝ) : ℂ) * I
  | 5 => ((-1 : ℝ) : ℂ) + ((w : ℝ) : ℂ) * I
  | 6 => ((L - 1 : ℝ) : ℂ) + ((w : ℝ) : ℂ) * I
  | 7 => ((L - 1 : ℝ) : ℂ) + ((2 * w : ℝ) : ℂ) * I
  | _ => ((-2 : ℝ) : ℂ) + ((2 * w : ℝ) : ℂ) * I

private def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

private lemma clamp01_of_le_zero {s : ℝ} (hs : s ≤ 0) : clamp01 s = 0 := by
  simp [clamp01, min_eq_right (hs.trans zero_le_one), hs]

private lemma clamp01_of_one_le {s : ℝ} (hs : 1 ≤ s) : clamp01 s = 1 := by
  simp [clamp01, min_eq_left hs]

private lemma clamp01_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 0 1) : clamp01 s = s := by
  simp [clamp01, min_eq_right hs.2, max_eq_right hs.1]

private noncomputable def inletCurve (L w : ℝ) (t : ℝ) : ℂ :=
  inletVertex L w 0 +
    ∑ k ∈ Finset.range 8,
      (clamp01 (t - (k : ℝ)) : ℂ) * (inletVertex L w (k + 1) - inletVertex L w k)

private lemma continuous_inletCurve (L w : ℝ) : Continuous (inletCurve L w) := by
  unfold inletCurve clamp01
  fun_prop

private lemma inletCurve_zero (L w : ℝ) : inletCurve L w 0 = inletVertex L w 0 := by
  have hsum : ∑ k ∈ Finset.range 8,
      (clamp01 (0 - (k : ℝ)) : ℂ) * (inletVertex L w (k + 1) - inletVertex L w k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [clamp01_of_le_zero (by linarith [Nat.cast_nonneg (α := ℝ) k]),
      Complex.ofReal_zero, zero_mul]
  rw [inletCurve, hsum, add_zero]

private lemma inletCurve_eight (L w : ℝ) : inletCurve L w 8 = inletVertex L w 0 := by
  have hsum : ∑ k ∈ Finset.range 8,
      (clamp01 (8 - (k : ℝ)) : ℂ) * (inletVertex L w (k + 1) - inletVertex L w k) =
        inletVertex L w 8 - inletVertex L w 0 := by
    calc ∑ k ∈ Finset.range 8,
          (clamp01 (8 - (k : ℝ)) : ℂ) * (inletVertex L w (k + 1) - inletVertex L w k)
        = ∑ k ∈ Finset.range 8, (inletVertex L w (k + 1) - inletVertex L w k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk7 : k ≤ 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkr : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
          rw [clamp01_of_one_le (by linarith), Complex.ofReal_one, one_mul]
      _ = inletVertex L w 8 - inletVertex L w 0 :=
        Finset.sum_range_sub (fun k ↦ inletVertex L w k) 8
  rw [inletCurve, hsum]
  simp [inletVertex]

private lemma inletCurve_eq_on_Icc (L w : ℝ) {k : ℕ} (hk : k < 8) {t : ℝ}
    (ht : t ∈ Icc (k : ℝ) (k + 1)) :
    inletCurve L w t =
      inletVertex L w k + ((t - k : ℝ) : ℂ) * (inletVertex L w (k + 1) - inletVertex L w k) := by
  let term : ℕ → ℂ := fun j ↦
    (clamp01 (t - (j : ℝ)) : ℂ) * (inletVertex L w (j + 1) - inletVertex L w j)
  have hsplit : ∑ j ∈ Finset.range 8, term j =
      (∑ j ∈ Finset.range k, term j) + term k + ∑ j ∈ Finset.Ico (k + 1) 8, term j := by
    rw [← Finset.sum_range_add_sum_Ico term hk.le, Finset.sum_eq_sum_Ico_succ_bot hk, add_assoc]
  have hleft : ∑ j ∈ Finset.range k, term j = inletVertex L w k - inletVertex L w 0 := by
    calc ∑ j ∈ Finset.range k, term j
        = ∑ j ∈ Finset.range k, (inletVertex L w (j + 1) - inletVertex L w j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j + 1 ≤ k := Finset.mem_range.mp hj
          have h1 : (1 : ℝ) ≤ t - (j : ℝ) := by
            have hjr : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj_le
            linarith [ht.1]
          simp [term, clamp01_of_one_le h1]
      _ = inletVertex L w k - inletVertex L w 0 :=
        Finset.sum_range_sub (fun j ↦ inletVertex L w j) k
  have hmid : term k = ((t - k : ℝ) : ℂ) * (inletVertex L w (k + 1) - inletVertex L w k) := by
    dsimp only [term]
    rw [clamp01_of_mem_Icc ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr (by linarith [ht.2])⟩]
  have hright : ∑ j ∈ Finset.Ico (k + 1) 8, term j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hk_le : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have h0 : t - (j : ℝ) ≤ 0 := by
      have hjr : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hk_le
      linarith [ht.2]
    simp [term, clamp01_of_le_zero h0]
  change inletVertex L w 0 + ∑ j ∈ Finset.range 8, term j = _
  rw [hsplit, hleft, hmid, hright]
  ring

private lemma inletVertex_sub_ne_zero {L w : ℝ} (hL : 1 < L) (hw : 0 < w) {k : ℕ} (hk : k < 8) :
    inletVertex L w (k + 1) - inletVertex L w k ≠ 0 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro h0
  · have := congrArg Complex.im h0; simp [inletVertex] at this; linarith
  · have := congrArg Complex.re h0; simp [inletVertex] at this; linarith
  · have := congrArg Complex.im h0; simp [inletVertex] at this; linarith
  · have := congrArg Complex.re h0; simp [inletVertex] at this; linarith
  · have := congrArg Complex.im h0; simp [inletVertex] at this; linarith
  · have := congrArg Complex.re h0; simp [inletVertex] at this; linarith
  · have := congrArg Complex.im h0; simp [inletVertex] at this; linarith
  · have := congrArg Complex.re h0; simp [inletVertex] at this; linarith

private noncomputable def inletEdgeIndex (L w : ℝ) (z : ℂ) : ℕ :=
  if z.im = 2 * w ∧ -2 < z.re then 7
  else if z.re = -2 ∧ -2 * w < z.im then 0
  else if z.im = -2 * w ∧ z.re < L - 1 then 1
  else if z.re = L - 1 ∧ z.im < -w then 2
  else if z.im = -w ∧ -1 < z.re then 3
  else if z.re = -1 ∧ z.im < w then 4
  else if z.im = w ∧ z.re < L - 1 then 5
  else 6

private lemma inletEdgeIndex_inletCurve_eq {L w : ℝ} (hL : 1 < L) (hw : 0 < w)
    {k : ℕ} (hk : k < 8) {t : ℝ} (ht : t ∈ Ico (k : ℝ) (k + 1)) :
    inletEdgeIndex L w (inletCurve L w t) = k := by
  have hcur := inletCurve_eq_on_Icc L w hk ⟨ht.1, ht.2.le⟩
  have hre := congrArg Complex.re hcur
  have him := congrArg Complex.im hcur
  let s : ℝ := t - k
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1
  have hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (by simpa [add_comm] using ht.2)
  have hsw0 : 0 ≤ s * w := mul_nonneg hs0 hw.le
  have hsw1 : s * w < w := mul_lt_of_lt_one_left hw hs1
  have hsL0 : 0 ≤ s * L := mul_nonneg hs0 (by linarith)
  have hsL1 : s * L < L := mul_lt_of_lt_one_left (by linarith) hs1
  have hsL1_0 : 0 ≤ s * (L + 1) := mul_nonneg hs0 (by linarith)
  have hsL1_1 : s * (L + 1) < L + 1 := mul_lt_of_lt_one_left (by linarith) hs1
  have hcalc_re : (inletCurve L w t).re =
      (inletVertex L w k).re + s * ((inletVertex L w (k + 1)).re - (inletVertex L w k).re) := by
    rw [hre]
    simp [s]
  have hcalc_im : (inletCurve L w t).im =
      (inletVertex L w k).im + s * ((inletVertex L w (k + 1)).im - (inletVertex L w k).im) := by
    rw [him]
    simp [s]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inletVertex, add_re, add_im, mul_I_re, mul_I_im, ofReal_re,
      ofReal_im] at hcalc_re hcalc_im
  · have hre_eq : (inletCurve L w t).re = -2 := by linarith
    have him_lo : -2 * w < (inletCurve L w t).im := by linarith
    rw [inletEdgeIndex, ite_eq_right (by intro ⟨_, h⟩; linarith), ite_eq_left ⟨hre_eq, him_lo⟩]
  · have him_eq : (inletCurve L w t).im = -2 * w := by linarith
    have hre_hi : (inletCurve L w t).re < L - 1 := by linarith
    rw [inletEdgeIndex, ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨_, h⟩; linarith), ite_eq_left ⟨him_eq, hre_hi⟩]
  · have hre_eq : (inletCurve L w t).re = L - 1 := by linarith
    have him_hi : (inletCurve L w t).im < -w := by linarith
    rw [inletEdgeIndex, ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨_, h⟩; linarith),
      ite_eq_left ⟨hre_eq, him_hi⟩]
  · have him_eq : (inletCurve L w t).im = -w := by linarith
    have hre_lo : -1 < (inletCurve L w t).re := by linarith
    rw [inletEdgeIndex, ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨_, h⟩; linarith), ite_eq_left ⟨him_eq, hre_lo⟩]
  · have hre_eq : (inletCurve L w t).re = -1 := by linarith
    have him_hi : (inletCurve L w t).im < w := by linarith
    rw [inletEdgeIndex, ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨_, h⟩; linarith),
      ite_eq_left ⟨hre_eq, him_hi⟩]
  · have him_eq : (inletCurve L w t).im = w := by linarith
    have hre_hi : (inletCurve L w t).re < L - 1 := by linarith
    rw [inletEdgeIndex, ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨_, h⟩; linarith), ite_eq_left ⟨him_eq, hre_hi⟩]
  · have him_hi : (inletCurve L w t).im < 2 * w := by linarith
    have hre_lo : -2 < (inletCurve L w t).re := by linarith
    have him_lo1 : -2 * w < (inletCurve L w t).im := by linarith
    have him_lo2 : -w < (inletCurve L w t).im := by linarith
    have him_lo3 : w ≤ (inletCurve L w t).im := by linarith
    rw [inletEdgeIndex, ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨_, h⟩; linarith), ite_eq_right (by intro ⟨h, _⟩; linarith),
      ite_eq_right (by intro ⟨h, _⟩; linarith), ite_eq_right (by intro ⟨_, h⟩; linarith)]
  · have him_eq : (inletCurve L w t).im = 2 * w := by linarith
    have hre_lo : -2 < (inletCurve L w t).re := by linarith
    rw [inletEdgeIndex, ite_eq_left ⟨him_eq, hre_lo⟩]

private lemma injOn_inletCurve {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    InjOn (inletCurve L w) (Ico 0 8) := by
  intro s hs t ht heq
  let i := Nat.floor s
  let j := Nat.floor t
  have hi : i < 8 := Nat.floor_lt hs.1 |>.mpr (by simpa using hs.2)
  have hj : j < 8 := Nat.floor_lt ht.1 |>.mpr (by simpa using ht.2)
  have hsi : s ∈ Ico (i : ℝ) (i + 1) := ⟨Nat.floor_le hs.1, Nat.lt_floor_add_one s⟩
  have htj : t ∈ Ico (j : ℝ) (j + 1) := ⟨Nat.floor_le ht.1, Nat.lt_floor_add_one t⟩
  have hij : i = j := by
    rw [← inletEdgeIndex_inletCurve_eq hL hw hi hsi,
      ← inletEdgeIndex_inletCurve_eq hL hw hj htj, heq]
  rw [← hij] at htj
  rw [inletCurve_eq_on_Icc L w hi ⟨hsi.1, hsi.2.le⟩,
    inletCurve_eq_on_Icc L w hi ⟨htj.1, htj.2.le⟩] at heq
  have hmul := add_left_cancel heq
  have hcast : ((s - (i : ℝ) : ℝ) : ℂ) = ((t - (i : ℝ) : ℝ) : ℂ) :=
    mul_right_cancel₀ (inletVertex_sub_ne_zero hL hw hi) hmul
  linarith [Complex.ofReal_injective hcast]

private lemma inletCurve_mem_of_seg {L w : ℝ} {k : ℕ} (hk : k < 8) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (k : ℝ) + s ∈ Icc 0 8 ∧
      (inletCurve L w ((k : ℝ) + s)).re =
        (inletVertex L w k).re + s * ((inletVertex L w (k + 1)).re - (inletVertex L w k).re) ∧
      (inletCurve L w ((k : ℝ) + s)).im =
        (inletVertex L w k).im + s * ((inletVertex L w (k + 1)).im - (inletVertex L w k).im) := by
  have hmem : (k : ℝ) + s ∈ Icc (k : ℝ) (k + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h08 : (k : ℝ) + s ∈ Icc 0 8 := by
    have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast (by omega : k ≤ 7)
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k, hs.1], by linarith [hs.2]⟩
  have hcur := inletCurve_eq_on_Icc L w hk hmem
  have hre := congrArg Complex.re hcur
  have him := congrArg Complex.im hcur
  simp only [add_re, mul_re, ofReal_re, ofReal_im, sub_re, zero_mul, sub_zero, add_sub_cancel_left,
    add_im, mul_im, sub_im, add_zero] at hre him
  exact ⟨h08, hre, him⟩

private lemma inletCurve_mem_frontier_of_seg {L w : ℝ} (hL : 1 < L) (hw : 0 < w)
    {k : ℕ} (hk : k < 8) {t : ℝ} (ht : t ∈ Ico (k : ℝ) (k + 1)) :
    (inletCurve L w t).re ∈ Icc (-2) (L - 1) ∧
      (inletCurve L w t).im ∈ Icc (-2 * w) (2 * w) ∧
      ¬ ((inletCurve L w t).re ∈ Ioi (-1) ∧ (inletCurve L w t).im ∈ Ioo (-w) w) ∧
      inletCurve L w t ∉ inletPolygonDomain L w := by
  have hcur := inletCurve_eq_on_Icc L w hk ⟨ht.1, ht.2.le⟩
  have hre := congrArg Complex.re hcur
  have him := congrArg Complex.im hcur
  let s : ℝ := t - k
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1
  have hs1 : s ≤ 1 := sub_le_iff_le_add'.mpr (by simpa [add_comm] using ht.2.le)
  have hsw0 : 0 ≤ s * w := mul_nonneg hs0 hw.le
  have hsw1 : s * w ≤ w := mul_le_of_le_one_left hw.le hs1
  have hsL0 : 0 ≤ s * L := mul_nonneg hs0 (by linarith)
  have hsL1 : s * L ≤ L := mul_le_of_le_one_left (by linarith) hs1
  have hsL1_0 : 0 ≤ s * (L + 1) := mul_nonneg hs0 (by linarith)
  have hsL1_1 : s * (L + 1) ≤ L + 1 := mul_le_of_le_one_left (by linarith) hs1
  have hcalc_re : (inletCurve L w t).re =
      (inletVertex L w k).re + s * ((inletVertex L w (k + 1)).re - (inletVertex L w k).re) := by
    rw [hre]; simp [s]
  have hcalc_im : (inletCurve L w t).im =
      (inletVertex L w k).im + s * ((inletVertex L w (k + 1)).im - (inletVertex L w k).im) := by
    rw [him]; simp [s]
  simp only [mem_Icc, mem_Ioi, mem_Ioo, mem_inletPolygonDomain_iff, mem_Ici]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inletVertex, add_re, add_im, mul_I_re, mul_I_im,
      ofReal_re, ofReal_im] at hcalc_re hcalc_im
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.1],
      fun h ↦ by linarith [h.1.1]⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.1],
      fun h ↦ by linarith [h.2.1.1]⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.1],
      fun h ↦ by linarith [h.1.2]⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.1],
      fun h ↦ h.2.2 ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.1],
      fun h ↦ h.2.2 ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2],
      fun h ↦ h.2.2 ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2],
      fun h ↦ by linarith [h.1.2]⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2],
      fun h ↦ by linarith [h.2.1.2]⟩

private lemma inletCurve_image_eq_frontier {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    inletCurve L w '' Icc 0 8 = frontier (inletPolygonDomain L w) := by
  have hfront_eq : frontier (inletPolygonDomain L w) =
      closure (inletPolygonDomain L w) \ inletPolygonDomain L w :=
    (isOpen_inletPolygonDomain L w).frontier_eq
  rw [hfront_eq, closure_inletPolygonDomain hL hw]
  ext z
  simp only [mem_image, mem_Icc, Set.mem_sdiff, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hm : (inletCurve L w t).re ∈ Icc (-2) (L - 1) ∧
        (inletCurve L w t).im ∈ Icc (-2 * w) (2 * w) ∧
        ¬ ((inletCurve L w t).re ∈ Ioi (-1) ∧ (inletCurve L w t).im ∈ Ioo (-w) w) ∧
        inletCurve L w t ∉ inletPolygonDomain L w := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht8
      · rw [inletCurve_eight, ← inletCurve_zero]
        exact inletCurve_mem_frontier_of_seg hL hw (k := 0) (by omega) ⟨by norm_num, by norm_num⟩
      · let k := Nat.floor t
        have hk : k < 8 := Nat.floor_lt ht.1 |>.mpr ht8
        exact inletCurve_mem_frontier_of_seg hL hw hk ⟨Nat.floor_le ht.1, Nat.lt_floor_add_one t⟩
    simp only [mem_Icc, mem_Ioi, mem_Ioo, mem_inletPolygonDomain_iff, mem_Ici] at hm
    exact ⟨⟨hm.1, hm.2.1, hm.2.2.1⟩, hm.2.2.2⟩
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hnot_in⟩, hnotD⟩
    have put_seg : ∀ (k : ℕ) (hk : k < 8) (s : ℝ), s ∈ Icc 0 1 →
        (inletVertex L w k).re + s * ((inletVertex L w (k + 1)).re - (inletVertex L w k).re) =
          z.re →
        (inletVertex L w k).im + s * ((inletVertex L w (k + 1)).im - (inletVertex L w k).im) =
          z.im →
        ∃ t, (0 ≤ t ∧ t ≤ 8) ∧ inletCurve L w t = z := fun k hk s hs hre him ↦ by
      obtain ⟨h08, hc_re, hc_im⟩ := inletCurve_mem_of_seg hk hs
      exact ⟨(k : ℝ) + s, h08, Complex.ext (hc_re.trans hre) (hc_im.trans him)⟩
    by_cases hx_left : z.re = -2
    · refine put_seg 0 (by omega) ((2 * w - z.im) / (4 * w))
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        (by simp [inletVertex, hx_left]) (by simp [inletVertex]; field_simp [hw.ne']; ring)
    · by_cases hy_bot : z.im = -2 * w
      · refine put_seg 1 (by omega) ((z.re + 2) / (L + 1))
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          (by simp [inletVertex]; field_simp [(by linarith : L + 1 ≠ 0)]; ring)
          (by simp [inletVertex, hy_bot])
      · by_cases hy_top : z.im = 2 * w
        · refine put_seg 7 (by omega) ((L - 1 - z.re) / (L + 1))
            ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
            (by simp [inletVertex]; field_simp [(by linarith : L + 1 ≠ 0)]; ring)
            (by simp [inletVertex, hy_top])
        · by_cases hx_right : z.re = L - 1
          · have hy_out : z.im ≤ -w ∨ w ≤ z.im := by
              by_contra hneg
              push Not at hneg
              exact hnot_in ⟨by linarith, hneg.1, hneg.2⟩
            rcases hy_out with hy_le | hy_ge
            · refine put_seg 2 (by omega) ((z.im + 2 * w) / w)
                ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith)⟩
                (by simp [inletVertex, hx_right]) (by simp [inletVertex]; field_simp [hw.ne']; ring)
            · refine put_seg 6 (by omega) ((z.im - w) / w)
                ⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith)⟩
                (by simp [inletVertex, hx_right]) (by simp [inletVertex]; field_simp [hw.ne']; ring)
          · have hbox : -1 ≤ z.re ∧ -w ≤ z.im ∧ z.im ≤ w := by
              by_contra hneg
              exact hnotD ⟨⟨lt_of_le_of_ne hx1 (Ne.symm hx_left), lt_of_le_of_ne hx2 hx_right⟩,
                ⟨lt_of_le_of_ne hy1 (Ne.symm hy_bot), lt_of_le_of_ne hy2 hy_top⟩, hneg⟩
            by_cases hx_wall : z.re = -1
            · refine put_seg 4 (by omega) ((z.im + w) / (2 * w))
                ⟨div_nonneg (by linarith [hbox.2.1]) (by linarith),
                  (div_le_one (by linarith)).mpr (by linarith [hbox.2.2])⟩
                (by simp [inletVertex, hx_wall]) (by simp [inletVertex]; field_simp [hw.ne']; ring)
            · have hy_wall : z.im = -w ∨ z.im = w := by
                by_contra hneg
                push Not at hneg
                exact hnot_in ⟨lt_of_le_of_ne hbox.1 (Ne.symm hx_wall),
                  lt_of_le_of_ne hbox.2.1 (Ne.symm hneg.1),
                  lt_of_le_of_ne hbox.2.2 hneg.2⟩
              rcases hy_wall with hy_m | hy_p
              · refine put_seg 3 (by omega) ((L - 1 - z.re) / L)
                  ⟨div_nonneg (by linarith) (by linarith),
                    (div_le_one (by linarith)).mpr (by linarith [hbox.1])⟩
                  (by simp [inletVertex]; field_simp [(by linarith : L ≠ 0)]; ring)
                  (by simp [inletVertex, hy_m])
              · refine put_seg 5 (by omega) ((z.re + 1) / L)
                  ⟨div_nonneg (by linarith [hbox.1]) (by linarith),
                    (div_le_one (by linarith)).mpr (by linarith)⟩
                  (by simp [inletVertex]; field_simp [(by linarith : L ≠ 0)]; ring)
                  (by simp [inletVertex, hy_p])

/-- For `1 < L` and `0 < w`, `frontier (inletPolygonDomain L w)` is a Jordan curve. -/
theorem isJordanCurve_frontier_inletPolygonDomain {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    TauCeti.IsJordanCurve (frontier (inletPolygonDomain L w)) := by
  rw [← inletCurve_image_eq_frontier hL hw]
  exact TauCeti.isJordanCurve_image_Icc (by norm_num : (0 : ℝ) < 8)
    (continuous_inletCurve L w).continuousOn
    ((inletCurve_zero L w).trans (inletCurve_eight L w).symm)
    (injOn_inletCurve hL hw)

/-- For `1 < L` and `0 < w`, `inletPolygonDomain L w` is a planar Jordan domain. -/
theorem isJordanDomain_inletPolygonDomain {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    TauCeti.IsJordanDomain (inletPolygonDomain L w) :=
  have hJC := isJordanCurve_frontier_inletPolygonDomain hL hw
  ⟨isOpen_inletPolygonDomain L w,
    hJC.isConnected_of_isOpen_of_isBounded (isOpen_inletPolygonDomain L w)
      (isBounded_inletPolygonDomain L w),
    isBounded_inletPolygonDomain L w, hJC⟩

/-- `inletPolygonDomain L w` is nonconvex for `1 < L` and `0 < w`. -/
theorem not_convex_inletPolygonDomain {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    ¬ Convex ℝ (inletPolygonDomain L w) := by
  intro hconv
  let z_top : ℂ := ((3 / 2 * w : ℝ) : ℂ) * I
  let z_bot : ℂ := -(((3 / 2 * w : ℝ) : ℂ) * I)
  have hz_top : z_top ∈ inletPolygonDomain L w := by
    simp only [mem_inletPolygonDomain_iff, z_top, mul_I_re, ofReal_im, neg_zero, mul_I_im,
      ofReal_re, mem_Ioo, mem_Ici, mem_Icc]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.2]⟩
  have hz_bot : z_bot ∈ inletPolygonDomain L w := by
    simp only [mem_inletPolygonDomain_iff, z_bot, neg_re, mul_I_re, ofReal_im, neg_zero, neg_im,
      mul_I_im, ofReal_re, mem_Ioo, mem_Ici, mem_Icc]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.2.1]⟩
  have hmid : (1 / 2 : ℝ) • z_top + (1 / 2 : ℝ) • z_bot ∈ inletPolygonDomain L w :=
    hconv hz_top hz_bot (by norm_num) (by norm_num) (by norm_num)
  have hzero : (1 / 2 : ℝ) • z_top + (1 / 2 : ℝ) • z_bot = 0 := by
    simp [z_top, z_bot]
  rw [hzero, mem_inletPolygonDomain_iff] at hmid
  simp only [zero_re, zero_im, mem_Ioo, mem_Ici, mem_Icc] at hmid
  exact hmid.2.2 ⟨by norm_num, by linarith, by linarith⟩

/-- `closure (inletPolygonDomain L w)` lies inside `{z : ℂ | -z ∈ Complex.slitPlane}`, avoiding
the branch cut `[0, ∞)`. -/
theorem closure_inletPolygonDomain_subset_neg_slitPlane {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    closure (inletPolygonDomain L w) ⊆ {z : ℂ | -z ∈ slitPlane} := by
  rw [closure_inletPolygonDomain hL hw]
  intro z hz
  simp only [mem_ofPred_eq, mem_Icc, mem_Ioi, mem_Ioo] at hz
  rw [mem_ofPred_eq, mem_slitPlane_iff]
  by_cases hre : z.re < 0
  · exact Or.inl (by simpa using hre)
  · push Not at hre
    refine Or.inr ?_
    intro him
    have him0 : z.im = 0 := by simpa using him
    exact hz.2.2 ⟨by linarith, by rw [him0]; exact ⟨by linarith, hw⟩⟩

/-- Inner inscribed disk `ball (-3/2) (min (1/2) (2*w)) ⊆ inletPolygonDomain L w`. -/
theorem ball_subset_inletPolygonDomain {L w : ℝ} (hL : 1 < L) :
    ball (-3 / 2 : ℂ) (min (1 / 2) (2 * w)) ⊆ inletPolygonDomain L w := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hre_eq : (z - (-3 / 2 : ℂ)).re = z.re + 3 / 2 := by
    rw [show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by norm_num, sub_re, ofReal_re]
    ring
  have him_eq : (z - (-3 / 2 : ℂ)).im = z.im := by
    rw [show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by norm_num, sub_im, ofReal_im, sub_zero]
  have hre_abs : |z.re + 3 / 2| ≤ ‖z - (-3 / 2 : ℂ)‖ :=
    hre_eq ▸ Complex.abs_re_le_norm (z - (-3 / 2 : ℂ))
  have him_abs : |z.im| ≤ ‖z - (-3 / 2 : ℂ)‖ :=
    him_eq ▸ Complex.abs_im_le_norm (z - (-3 / 2 : ℂ))
  have hre_lt : |z.re + 3 / 2| < 1 / 2 :=
    lt_of_le_of_lt hre_abs (lt_of_lt_of_le hz (min_le_left _ _))
  have him_lt : |z.im| < 2 * w := lt_of_le_of_lt him_abs (lt_of_lt_of_le hz (min_le_right _ _))
  rcases abs_lt.mp hre_lt with ⟨h1, h2⟩
  rcases abs_lt.mp him_lt with ⟨h3, h4⟩
  rw [mem_inletPolygonDomain_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, h4⟩, fun h ↦ by linarith [Set.mem_Ici.mp h.1]⟩

/-- Outer enclosing disk `inletPolygonDomain L w ⊆ closedBall (-3/2) (L + 2*w + 1)`. -/
theorem inletPolygonDomain_subset_closedBall {L w : ℝ} (hL : 1 < L) :
    inletPolygonDomain L w ⊆ closedBall (-3 / 2 : ℂ) (L + 2 * w + 1) := by
  intro z hz
  rw [mem_inletPolygonDomain_iff] at hz
  rw [mem_closedBall, dist_eq_norm]
  have hre_eq : (z - (-3 / 2 : ℂ)).re = z.re + 3 / 2 := by
    rw [show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by norm_num, sub_re, ofReal_re]
    ring
  have him_eq : (z - (-3 / 2 : ℂ)).im = z.im := by
    rw [show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by norm_num, sub_im, ofReal_im, sub_zero]
  have hre : |z.re + 3 / 2| ≤ L + 1 / 2 := abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have him : |z.im| ≤ 2 * w := abs_le.mpr ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩
  calc ‖z - (-3 / 2 : ℂ)‖
      ≤ |z.re + 3 / 2| + |z.im| := by
        simpa [hre_eq, him_eq] using Complex.norm_le_abs_re_add_abs_im (z - (-3 / 2 : ℂ))
    _ ≤ L + 1 / 2 + 2 * w := add_le_add hre him
    _ ≤ L + 2 * w + 1 := by linarith

end InletPolygonDomain

/-! ### 3. Figure 6 Concrete Theorems and Superset Corollaries -/

section Figure6

private lemma inletPolygonDomain_add_one_inlet_walls {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    let D₁ : Set ℂ := (· + (1 : ℂ)) '' inletPolygonDomain L w
    {z : ℂ | z.re ∈ Ioo 0 L ∧ z.im ∈ Ioo (-w) w} ⊆ (closure D₁)ᶜ ∧
    {z : ℂ | z.re = 0 ∧ z.im ∈ Icc (-w) w} ⊆ frontier D₁ ∧
    {z : ℂ | z.re ∈ Icc 0 L ∧ (z.im = -w ∨ z.im = w)} ⊆ frontier D₁ := by
  let e : ℂ ≃ₜ ℂ := Homeomorph.addRight (1 : ℂ)
  let D : Set ℂ := inletPolygonDomain L w
  refine ⟨?_, ?_, ?_⟩
  · intro z hz hcl
    change z ∈ closure (e '' D) at hcl
    rw [← e.image_closure D] at hcl
    rcases hcl with ⟨u, hu, hu_eq⟩
    have hu_val : u = z - 1 := by simpa [e] using eq_sub_of_add_eq hu_eq
    rw [hu_val, closure_inletPolygonDomain hL hw] at hu
    simp only [mem_ofPred_eq, sub_re, one_re, sub_im, one_im, sub_zero, mem_Icc, mem_Ioi,
      mem_Ioo] at hu
    exact hu.2.2 ⟨by linarith [hz.1.1], hz.2⟩
  · intro z hz
    change z ∈ frontier (e '' D)
    rw [← e.image_frontier D]
    refine ⟨z - 1, ?_, by simp [e]⟩
    rw [(isOpen_inletPolygonDomain L w).frontier_eq, closure_inletPolygonDomain hL hw]
    simp only [Set.mem_sdiff, mem_ofPred_eq, sub_re, one_re, sub_im, one_im, sub_zero, mem_Icc,
      mem_Ioi, mem_Ioo, mem_inletPolygonDomain_iff, mem_Ici]
    have hzre : z.re = 0 := hz.1
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
      fun h ↦ by linarith [h.1]⟩, fun h ↦ h.2.2 ⟨by linarith, hz.2⟩⟩
  · intro z hz
    change z ∈ frontier (e '' D)
    rw [← e.image_frontier D]
    refine ⟨z - 1, ?_, by simp [e]⟩
    rw [(isOpen_inletPolygonDomain L w).frontier_eq, closure_inletPolygonDomain hL hw]
    simp only [Set.mem_sdiff, mem_ofPred_eq, sub_re, one_re, sub_im, one_im, sub_zero, mem_Icc,
      mem_Ioi, mem_Ioo, mem_inletPolygonDomain_iff, mem_Ici]
    refine ⟨⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ?_, ?_⟩, fun h ↦ h.2.2 ⟨?_, ?_⟩⟩
    · rcases hz.2 with h | h <;>
        [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩]
    · rcases hz.2 with h | h <;> intro h' <;> linarith [h'.2.1, h'.2.2]
    · linarith [hz.1.1]
    · rcases hz.2 with h | h <;>
        [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩]

private lemma supNormOn_inlet_mouth_le {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    let D₁ : Set ℂ := (· + (1 : ℂ)) '' inletPolygonDomain L w
    let S_L : Set ℂ := {z : ℂ | z.re = L ∧ z.im ∈ Icc (-w) w}
    0 < supNormOn S_L (exteriorConformalMap D₁) ∧
    supNormOn S_L (exteriorConformalMap D₁) ≤
      2 * (L + 2 * w + 1) / min (1 / 2) (2 * w) + 1 := by
  let D := inletPolygonDomain L w
  let D₁ : Set ℂ := (· + (1 : ℂ)) '' D
  let S_L : Set ℂ := {z : ℂ | z.re = L ∧ z.im ∈ Icc (-w) w}
  have hD : TauCeti.IsJordanDomain D := isJordanDomain_inletPolygonDomain hL hw
  have hD₁ : TauCeti.IsJordanDomain D₁ := isJordanDomain_image_add hD 1
  let r_D : ℝ := min (1 / 2) (2 * w)
  let R_D : ℝ := L + 2 * w + 1
  have hr_D : 0 < r_D := lt_min (by norm_num) (by linarith)
  let B_L : ℝ := 2 * R_D / r_D + 1
  have hB_L_pos : 0 ≤ B_L := by
    have : 0 ≤ 2 * R_D / r_D := by dsimp [R_D]; positivity
    dsimp [B_L]; linarith
  have hsup_pos : 0 < supNormOn S_L (exteriorConformalMap D₁) := by
    have hL_SL : (L : ℂ) ∈ S_L := ⟨Complex.ofReal_re L, by simp [Complex.ofReal_im, hw.le]⟩
    have hS_L_compl : S_L ⊆ D₁ᶜ := fun z' hz' hz'D₁ ↦ by
      rcases hz'D₁ with ⟨u, hu, hu_eq⟩
      have hu_re : u.re = L - 1 := by
        have := congrArg Complex.re hu_eq
        simp [hz'.1] at this
        linarith
      rw [mem_inletPolygonDomain_iff] at hu
      linarith [hu.1.2]
    have hS_L_cpct : IsCompact S_L := by
      let e₂ : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
      change IsCompact (e₂ ⁻¹' ({L} ×ˢ Icc (-w) w))
      exact e₂.isCompact_preimage.mpr (isCompact_singleton.prod isCompact_Icc)
    exact lt_of_lt_of_le zero_lt_one
      ((norm_exteriorConformalMap_ge_one hD₁ (hS_L_compl hL_SL)).trans
        (norm_le_supNormOn hS_L_cpct
          ((exteriorConformalMap_continuousOn hD₁).mono hS_L_compl) hL_SL))
  refine ⟨hsup_pos, supNormOn_le (fun z' hz' ↦ ?_) hB_L_pos⟩
  let z : ℂ := z' - 1
  have hz_Dc : z ∈ Dᶜ := by
    intro hzD
    rw [mem_inletPolygonDomain_iff] at hzD
    have hre : z.re = L - 1 := by simp [z, hz'.1]
    linarith [hzD.1.2]
  have hφ_eq : exteriorConformalMap D₁ z' = exteriorConformalMap D z := by
    have h := exteriorConformalMap_image_add hD 1 z hz_Dc
    rwa [(by simp [z] : z + 1 = z')] at h
  have hball := exteriorConformalMap_norm_le_of_ball hD hr_D
    (ball_subset_inletPolygonDomain hL) (inletPolygonDomain_subset_closedBall hL) z hz_Dc
  have hdist : ‖z - (-3 / 2 : ℂ)‖ ≤ R_D := by
    have hre_eq : (z - (-3 / 2 : ℂ)).re = z.re + 3 / 2 := by
      rw [show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by norm_num, sub_re, ofReal_re]
      ring
    have him_eq : (z - (-3 / 2 : ℂ)).im = z.im := by
      rw [show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by norm_num, sub_im, ofReal_im, sub_zero]
    have hre : |z.re + 3 / 2| ≤ L + 1 / 2 := by
      have : z.re = L - 1 := by simp [z, hz'.1]
      rw [this]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |z.im| ≤ w := abs_le.mpr ⟨by simpa [z] using hz'.2.1, by simpa [z] using hz'.2.2⟩
    calc ‖z - (-3 / 2 : ℂ)‖
        ≤ |z.re + 3 / 2| + |z.im| := by
          simpa [hre_eq, him_eq] using Complex.norm_le_abs_re_add_abs_im (z - (-3 / 2 : ℂ))
      _ ≤ L + 1 / 2 + w := add_le_add hre him
      _ ≤ R_D := by dsimp [R_D]; linarith
  rw [hφ_eq]
  calc ‖exteriorConformalMap D z‖
      ≤ ‖z - (-3 / 2 : ℂ)‖ / r_D + R_D / r_D + 1 := hball
    _ ≤ R_D / r_D + R_D / r_D + 1 := by gcongr
    _ = B_L := by dsimp [B_L]; ring

/-- On the closure of the nonconvex U-shaped Jordan domain `inletPolygonDomain L w` (`1 < L`,
`0 < w`), for `f(z) = (-z) ^ (1 / 2 : ℂ)`:
(a) type-`(n, n)` rational approximants achieve geometric convergence `O(q ^ (2 * n))` with `q < 1`;
(b) polynomial approximants converge exponentially at rate `O(r^(-n))` for every
    `1 < r < ‖exteriorConformalMap (inletPolygonDomain L w) 0‖`, and convergence at rate
    `O(R^(-n))` is strictly obstructed for every
    `R > ‖exteriorConformalMap (inletPolygonDomain L w) 0‖ > 1`;
(c) `‖exteriorConformalMap (inletPolygonDomain L w) 0‖` satisfies the explicit exponential inlet
    bound obtained by translating by `+1` and bounding the inlet mouth via
    `exteriorConformalMap_norm_le_of_ball`. -/
theorem fig6_inlet_sqrt_neg_witness {L w : ℝ} (hL : 1 < L) (hw : 0 < w) :
    let D := inletPolygonDomain L w
    let q := supNormOn (closure D)
      (fun z ↦ (1 - (-z) ^ (1 / 2 : ℂ)) / (1 + (-z) ^ (1 / 2 : ℂ)))
    (q < 1 ∧ ∃ C₀ > (0 : ℝ), ∀ n : ℕ,
      ratBestError (closure D) n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ C₀ * q ^ (2 * n)) ∧
    (1 < ‖exteriorConformalMap D 0‖ ∧
      (∀ r : ℝ, 1 < r → r < ‖exteriorConformalMap D 0‖ →
        ∃ M > (0 : ℝ), ∀ n : ℕ,
          polyBestError (closure D) n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ M * r ^ (-(n : ℤ))) ∧
      (∀ R : ℝ, ‖exteriorConformalMap D 0‖ < R →
        ¬ ∃ M > (0 : ℝ), ∀ n : ℕ,
          polyBestError (closure D) n (fun z ↦ (-z) ^ (1 / 2 : ℂ)) ≤ M * R ^ (-(n : ℤ)))) ∧
    ‖exteriorConformalMap D 0‖ ≤
      Real.exp (Real.sqrt 2 *
        Real.log (2 * (L + 2 * w + 1) / min (1 / 2) (2 * w) + 1) *
        Real.cosh (Real.pi / (4 * w)) / Real.cosh (Real.pi * L / (4 * w))) := by
  let D := inletPolygonDomain L w
  have hD : TauCeti.IsJordanDomain D := isJordanDomain_inletPolygonDomain hL hw
  have hK_slit : closure D ⊆ {z : ℂ | -z ∈ slitPlane} :=
    closure_inletPolygonDomain_subset_neg_slitPlane hL hw
  have h0_compl_cl : (0 : ℂ) ∈ (closure D)ᶜ := by
    rw [closure_inletPolygonDomain hL hw]
    intro h0
    simp only [mem_ofPred_eq, zero_re, zero_im, mem_Icc, mem_Ioi, mem_Ioo] at h0
    exact h0.2.2 ⟨by norm_num, by linarith, hw⟩
  have h1_lt : 1 < ‖exteriorConformalMap D 0‖ := one_lt_norm_exteriorConformalMap hD h0_compl_cl
  have hf_cont : ContinuousOn (fun z : ℂ ↦ (-z) ^ (1 / 2 : ℂ)) (closure D) :=
    continuous_neg.continuousOn.cpow_const fun z hz ↦ hK_slit hz
  have hsq : ∀ z ∈ D, ((-z) ^ (1 / 2 : ℂ)) ^ 2 = -(z - 0) := fun z _ ↦ by
    have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := one_div 2
    rw [hhalf, cpow_ofNat_inv_pow, sub_zero]
  refine ⟨ratBestError_neg_cpow_half_le hD.isCompact_closure hK_slit,
    ⟨h1_lt, polyBestError_le_of_sqrt_branch hD h0_compl_cl hf_cont hsq,
      not_polyBestError_decay_faster_than_sqrt_branch hD h0_compl_cl hf_cont hsq⟩, ?_⟩
  let D₁ : Set ℂ := (· + (1 : ℂ)) '' D
  have hD₁ : TauCeti.IsJordanDomain D₁ := isJordanDomain_image_add hD 1
  obtain ⟨hR_sub, hwall_left, hwall_horiz⟩ := inletPolygonDomain_add_one_inlet_walls hL hw
  have h1_inlet : (1 : ℂ) ∈ {z : ℂ | z.re ∈ Ioo 0 L ∧ z.im ∈ Ioo (-w) w} := by
    simp only [mem_ofPred_eq, one_re, one_im, mem_Ioo]
    exact ⟨⟨one_pos, hL⟩, ⟨by linarith, hw⟩⟩
  have hinlet := norm_exteriorConformalMap_inlet_le hD₁ (zero_lt_one.trans hL) hw hR_sub
    hwall_left hwall_horiz 1 h1_inlet
  have h0_Dc : (0 : ℂ) ∈ Dᶜ := compl_subset_compl.mpr subset_closure h0_compl_cl
  have h0_eq : exteriorConformalMap D 0 = exteriorConformalMap D₁ 1 := by
    have h := (exteriorConformalMap_image_add hD 1 0 h0_Dc).symm
    rwa [zero_add] at h
  rw [← h0_eq] at hinlet
  simp only [one_re, mul_one, one_im, mul_zero, zero_div, Real.cos_zero] at hinlet
  obtain ⟨hsup_pos, hsup_le⟩ := supNormOn_inlet_mouth_le hL hw
  let B_L : ℝ := 2 * (L + 2 * w + 1) / min (1 / 2) (2 * w) + 1
  have hB_L_gt : 1 < B_L := by
    have hr_pos : 0 < min (1 / 2) (2 * w) := lt_min (by norm_num) (by linarith)
    have hR_pos : 0 < L + 2 * w + 1 := by linarith
    have : 0 < 2 * (L + 2 * w + 1) / min (1 / 2) (2 * w) := div_pos (by linarith) hr_pos
    dsimp [B_L]; linarith
  have hML_le : max 0 (Real.log (supNormOn {z : ℂ | z.re = L ∧ z.im ∈ Icc (-w) w}
      (exteriorConformalMap D₁))) ≤ Real.log B_L :=
    max_le (Real.log_nonneg hB_L_gt.le) (Real.log_le_log hsup_pos hsup_le)
  refine hinlet.trans (Real.exp_le_exp.mpr ?_)
  have hcosh_pos : 0 < Real.cosh (Real.pi * L / (4 * w)) := Real.cosh_pos _
  have hfac := mul_le_mul_of_nonneg_left hML_le (Real.sqrt_nonneg 2)
  have hfac2 := mul_le_mul_of_nonneg_right hfac (Real.cosh_pos (Real.pi / (4 * w))).le
  have hdiv := div_le_div_of_nonneg_right hfac2 hcosh_pos.le
  dsimp only [B_L] at hdiv
  simpa only [mul_assoc] using hdiv

/-- As inlet length `L → ∞`, the polynomial convergence threshold
`‖exteriorConformalMap (inletPolygonDomain L w) 0‖` converges to `1`. -/
theorem fig6_inlet_rate_tendsto_one {w : ℝ} (hw : 0 < w) :
    Tendsto (fun L : ℝ ↦ ‖exteriorConformalMap (inletPolygonDomain L w) 0‖) atTop (𝓝 1) := by
  let r : ℝ := min (1 / 2) (2 * w)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  let κ : ℝ := Real.pi / (4 * w)
  have hκ : 0 < κ := by positivity
  let C_cosh : ℝ := Real.sqrt 2 * Real.cosh κ
  have hC_cosh : 0 ≤ C_cosh := mul_nonneg (Real.sqrt_nonneg 2) (Real.cosh_pos _).le
  let u : ℝ → ℝ := fun L ↦
    C_cosh * Real.log (2 * (L + 2 * w + 1) / r + 1) / Real.cosh (κ * L)
  let b : ℝ → ℝ := fun L ↦
    2 * C_cosh * (2 * (L + 2 * w + 1) / r) * Real.exp (-κ * L)
  have h_tend_exp : Tendsto (fun L : ℝ ↦ Real.exp (-κ * L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have h_tend_mul_exp : Tendsto (fun L : ℝ ↦ L * Real.exp (-κ * L)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hκ)).const_mul κ⁻¹
    rw [mul_zero] at h1
    refine h1.congr fun L ↦ ?_
    dsimp only [Function.comp_def, id_eq]
    rw [pow_one, neg_mul]
    field_simp [hκ.ne']
  have hb_eq : b = fun L : ℝ ↦
      (4 * C_cosh / r) * (L * Real.exp (-κ * L)) +
        (4 * C_cosh * (2 * w + 1) / r) * Real.exp (-κ * L) := by
    ext L
    dsimp only [b]
    ring
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    rw [hb_eq]
    simpa using (h_tend_mul_exp.const_mul (4 * C_cosh / r)).add
      (h_tend_exp.const_mul (4 * C_cosh * (2 * w + 1) / r))
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hb_tend
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
      have harg_ge : 1 ≤ 2 * (L + 2 * w + 1) / r + 1 := by
        have : 0 ≤ 2 * (L + 2 * w + 1) / r := by positivity
        linarith
      exact div_nonneg (mul_nonneg hC_cosh (Real.log_nonneg harg_ge)) (Real.cosh_pos _).le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
      have harg_pos : 0 < 2 * (L + 2 * w + 1) / r + 1 := by positivity
      have hlog : Real.log (2 * (L + 2 * w + 1) / r + 1) ≤ 2 * (L + 2 * w + 1) / r :=
        (Real.log_le_sub_one_of_pos harg_pos).trans (by linarith)
      have hcosh : Real.exp (κ * L) / 2 ≤ Real.cosh (κ * L) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-(κ * L))]
      have hexp_inv : (Real.cosh (κ * L))⁻¹ ≤ 2 * Real.exp (-κ * L) := by
        rw [show -κ * L = -(κ * L) by ring, Real.exp_neg,
          show 2 * (Real.exp (κ * L))⁻¹ = (Real.exp (κ * L) / 2)⁻¹ by rw [inv_div]; ring]
        exact inv_anti₀ (by positivity) hcosh
      calc u L = C_cosh * Real.log (2 * (L + 2 * w + 1) / r + 1) * (Real.cosh (κ * L))⁻¹ := by
            dsimp only [u]; rw [div_eq_mul_inv]
        _ ≤ C_cosh * (2 * (L + 2 * w + 1) / r) * (2 * Real.exp (-κ * L)) := by gcongr
        _ = b L := by dsimp only [b]; ring
  have hexp_u_tend : Tendsto (fun L : ℝ ↦ Real.exp (u L)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hu_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_u_tend ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    exact (fig6_inlet_sqrt_neg_witness hL hw).2.1.1.le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have hbd := (fig6_inlet_sqrt_neg_witness hL hw).2.2
    refine hbd.trans_eq (congrArg Real.exp ?_)
    dsimp only [u, C_cosh, κ, r]
    rw [show Real.pi / (4 * w) * L = Real.pi * L / (4 * w) by ring]
    ring

/-- **Superset inlet rate bound**: any Jordan domain `D` enclosing `inletPolygonDomain L w`
(`1 < L`, `0 < w`) while keeping `0 ∈ (closure D)ᶜ` inherits the explicit exponential inlet upper
bound on `‖exteriorConformalMap D 0‖ > 1`. -/
theorem inlet_superset_rate_bound {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {L w : ℝ} (hL : 1 < L) (hw : 0 < w)
    (hsub : inletPolygonDomain L w ⊆ D) (h0 : (0 : ℂ) ∈ (closure D)ᶜ) :
    1 < ‖exteriorConformalMap D 0‖ ∧
    ‖exteriorConformalMap D 0‖ ≤ ‖exteriorConformalMap (inletPolygonDomain L w) 0‖ ∧
    ‖exteriorConformalMap D 0‖ ≤
      Real.exp (Real.sqrt 2 *
        Real.log (2 * (L + 2 * w + 1) / min (1 / 2) (2 * w) + 1) *
        Real.cosh (Real.pi / (4 * w)) / Real.cosh (Real.pi * L / (4 * w))) := by
  have hanti := norm_exteriorConformalMap_anti (isJordanDomain_inletPolygonDomain hL hw) hD hsub
    0 (compl_subset_compl.mpr subset_closure h0)
  exact ⟨one_lt_norm_exteriorConformalMap hD h0, hanti,
    hanti.trans (fig6_inlet_sqrt_neg_witness hL hw).2.2⟩

/-- **Superset inlet polynomial obstruction**: for any Jordan domain `D` containing
`inletPolygonDomain L w` (`1 < L`, `0 < w`) with `0 ∈ (closure D)ᶜ` and any continuous function `f`
on `closure D` satisfying `f z ^ 2 = -z` on `D`, polynomial convergence at rate `O(R^(-n))` fails
above the explicit inlet threshold. -/
theorem inlet_superset_sqrt_obstruction {D : Set ℂ} (hD : TauCeti.IsJordanDomain D)
    {L w : ℝ} (hL : 1 < L) (hw : 0 < w)
    (hsub : inletPolygonDomain L w ⊆ D) (h0 : (0 : ℂ) ∈ (closure D)ᶜ)
    {f : ℂ → ℂ} (hf_cont : ContinuousOn f (closure D)) (hsq : ∀ z ∈ D, f z ^ 2 = -z) :
    ∀ R : ℝ,
      Real.exp (Real.sqrt 2 *
        Real.log (2 * (L + 2 * w + 1) / min (1 / 2) (2 * w) + 1) *
        Real.cosh (Real.pi / (4 * w)) / Real.cosh (Real.pi * L / (4 * w))) < R →
      ¬ ∃ M > (0 : ℝ), ∀ n : ℕ, polyBestError (closure D) n f ≤ M * R ^ (-(n : ℤ)) := by
  intro R hR
  have hbound := (inlet_superset_rate_bound hD hL hw hsub h0).2.2
  have hsq' : ∀ z ∈ D, f z ^ 2 = -(z - 0) := fun z hz ↦ by simpa using hsq z hz
  exact not_polyBestError_decay_faster_than_sqrt_branch hD h0 hf_cont hsq' R
    (lt_of_le_of_lt hbound hR)

/-- **Asymptotic superset inlet collapse**: for any family `D L` of Jordan domains eventually
containing `inletPolygonDomain L w` (`0 < w`) while keeping `0 ∈ (closure (D L))ᶜ`,
`‖exteriorConformalMap (D L) 0‖ → 1` as `L → ∞`. -/
theorem inlet_superset_rate_tendsto_one {w : ℝ} (hw : 0 < w) {D : ℝ → Set ℂ}
    (hD : ∀ᶠ L in atTop, TauCeti.IsJordanDomain (D L) ∧
      inletPolygonDomain L w ⊆ D L ∧ (0 : ℂ) ∈ (closure (D L))ᶜ) :
    Tendsto (fun L : ℝ ↦ ‖exteriorConformalMap (D L) 0‖) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (fig6_inlet_rate_tendsto_one hw) ?_ ?_
  · filter_upwards [hD, eventually_gt_atTop (1 : ℝ)] with L ⟨hDL, _, h0L⟩ _
    exact (one_lt_norm_exteriorConformalMap hDL h0L).le
  · filter_upwards [hD, eventually_gt_atTop (1 : ℝ)] with L ⟨hDL, hsubL, h0L⟩ hL
    exact (inlet_superset_rate_bound hDL hL hw hsubL h0L).2.1

end Figure6

end Papers.arxiv_2501_00902
