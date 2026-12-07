module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Jové, Mateo Mencía, "On the
   convergence of boundary points for hyperbolic inner functions", arXiv:2511.20502,
   https://arxiv.org/abs/2511.20502. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20502.TechnicalShrinking

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Almost-Sure Radial Boundary Convergence Rates for Hyperbolic Inner Functions

Formalizes Sections 4.3, 4.4, and Main Theorem A (`main.tex:95–98`, `354–473`) of
Anna Jové and Mateo Mencía, *"On the convergence of boundary points for hyperbolic inner
functions"* (`arXiv:2511.20502v2`).

## Main declarations

- `ae_eventually_mem_ball_iterate_innerRadialMap`: Section 4.3 upper rate bound, showing
  `(f^*)^n(ζ) ∈ D(p, α^{(1 - ε)n}) ∩ ∂𝔻` eventually for `Complex.unitCircleMeasure`-a.e. `ζ`.
- `ae_eventually_notMem_ball_iterate_innerRadialMap`: Section 4.4 lower rate bound, showing
  `(f^*)^n(ζ) ∉ D(p, α^{(1 + ε)n}) ∩ ∂𝔻` eventually for `Complex.unitCircleMeasure`-a.e. `ζ`.
- `theoremA`: Main Theorem A, establishing
  `(f^*)^n(ζ) ∈ A(p; α^{(1 + ε)n}, α^{(1 - ε)n}) ∩ ∂𝔻` eventually for
  `Complex.unitCircleMeasure`-almost every `ζ` and every `0 < ε < 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2511_20502

private lemma rpow_mul_nat_eq_pow {α : ℝ} (hα : 0 ≤ α) (c : ℝ) (n : ℕ) :
    α ^ (c * (n : ℝ)) = (α ^ c) ^ n := by
  rw [Real.rpow_mul hα, Real.rpow_natCast]

private lemma summable_rpow_mul_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {c : ℝ} (hc0 : 0 < c) :
    Summable (fun n : ℕ ↦ α ^ (c * (n : ℝ))) := by
  have hb0 : 0 ≤ α ^ c := Real.rpow_nonneg hα0.le c
  have hb1 : α ^ c < 1 := Real.rpow_lt_one hα0.le hα1 hc0
  simpa only [rpow_mul_nat_eq_pow hα0.le c] using summable_geometric_of_lt_one hb0 hb1

private lemma tendsto_rpow_mul_nat_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {c : ℝ} (hc0 : 0 < c) :
    Tendsto (fun n : ℕ ↦ α ^ (c * (n : ℝ))) atTop (𝓝 0) :=
  (summable_rpow_mul_nat hα0 hα1 hc0).tendsto_atTop_zero

private lemma summable_of_nonneg_of_eventually_le {a b : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hev : ∀ᶠ n : ℕ in atTop, a n ≤ b n) (hb : Summable b) : Summable a := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun k ↦ ha (k + N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    (hb.comp_injective (add_left_injective N))

/-- **Section 4.3 (`main.tex:354–419`)**: for a hyperbolic inner function `f` with Denjoy–Wolff
point `p ∈ ∂𝔻`, multiplier `α = boundaryDeriv f p ∈ (0, 1)`, and `0 < ε < 1`, we have
`(f^*)^n(ζ) ∈ D(p, α^{(1 - ε)n}) ∩ ∂𝔻` for all sufficiently large `n` and
`Complex.unitCircleMeasure`-almost every `ζ`. -/
theorem ae_eventually_mem_ball_iterate_innerRadialMap {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) (hf_inner : Complex.IsInnerFunction f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ζ ∂Complex.unitCircleMeasure, ∀ᶠ n : ℕ in atTop,
      (Complex.innerRadialMap f)^[n] ζ ∈
        unitCircleDiskCap p ((boundaryDeriv f p) ^ ((1 - ε) * (n : ℝ))) := by
  have hp : p ∈ Complex.unitCircleSet := hf.denjoyWolff_mem_unitCircleSet
  set α : ℝ := boundaryDeriv f p
  have hα0 : 0 < α := hf.boundaryDeriv_pos
  have hα1 : α < 1 := hf.boundaryDeriv_lt_one
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let r : ℕ → ℝ := fun n ↦ α ^ ((1 - ε) * (n : ℝ))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ Real.rpow_pos_of_pos hα0 _
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_rpow_mul_nat_zero hα0 hα1 h1ε
  obtain ⟨C, hC1, hC_ev⟩ := norm_iterate_zero_sub_denjoyWolff_bounds hf (half_pos hα0) (by linarith)
  have hC_pos : 0 < C := by linarith
  have hratio_bound : ∀ᶠ n : ℕ in atTop,
      ‖p - f^[n] 0‖ / r n ≤ C * α ^ (ε * (n : ℝ)) := by
    filter_upwards [hC_ev] with n hn
    have hlow : ‖p - f^[n] 0‖ ≤ C * α ^ n := by rw [norm_sub_rev]; exact hn.2
    have hsplit : α ^ n = α ^ ((1 - ε) * (n : ℝ)) * α ^ (ε * (n : ℝ)) := by
      rw [← Real.rpow_natCast α n, ← Real.rpow_add hα0]
      congr 1; ring
    calc ‖p - f^[n] 0‖ / r n
        ≤ (C * α ^ n) / α ^ ((1 - ε) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hlow (hr_pos n).le
      _ = C * α ^ (ε * (n : ℝ)) := by
          rw [hsplit]
          field_simp [(Real.rpow_pos_of_pos hα0 ((1 - ε) * (n : ℝ))).ne']
  have hratio : Tendsto (fun n : ℕ ↦ ‖p - f^[n] 0‖ / r n) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun n : ℕ ↦ C * α ^ (ε * (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_nat_zero hα0 hα1 hε0).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ by positivity) hratio_bound
  let J : ℕ → Set ℂ := fun n ↦ unitCircleDiskCap p (r n)
  let I : ℕ → Set ℂ := fun n ↦ moebiusAtOriginInv f n '' (Complex.unitCircleSet \ J n)
  let G : ℕ → ℂ → ℂ := fun n ↦ moebiusAtOriginInv f n ∘ f^[n]
  have hI_shrink : IsShrinkingTarget I :=
    isShrinkingTarget_moebius_preimage_compl_ball hf hr_pos hr_lim hratio
  obtain ⟨ψ, _, hp_eq⟩ := exists_mem_Ico_unitCircleParam_eq hp 0
  have hsum : Summable (fun n : ℕ ↦ arcLength (I n)) := by
    have hev_le : ∀ᶠ n : ℕ in atTop, arcLength (I n) ≤ (8 * π * C) * α ^ (ε * (n : ℝ)) := by
      have hr2_ev : ∀ᶠ n : ℕ in atTop, r n < 2 := by
        filter_upwards [Metric.tendsto_nhds.mp hr_lim 2 zero_lt_two] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hn
        exact hn
      have hlen_pi_ev : ∀ᶠ n : ℕ in atTop, arcLength (I n) ≤ π := by
        filter_upwards [Metric.tendsto_nhds.mp hI_shrink.2 π Real.pi_pos] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (arcLength_nonneg _)] at hn
        exact hn.le
      have hsmall_ev : ∀ᶠ n : ℕ in atTop, C * α ^ (ε * (n : ℝ)) ≤ 1 / 2 := by
        have hlim_rhs : Tendsto (fun n : ℕ ↦ C * α ^ (ε * (n : ℝ))) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_mul_nat_zero hα0 hα1 hε0).const_mul C
        filter_upwards [Metric.tendsto_nhds.mp hlim_rhs (1 / 2) (by norm_num)] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
        exact hn.le
      filter_upwards [hC_ev, hr2_ev, hlen_pi_ev, hsmall_ev] with n hn hr2 hlen_pi hsmall
      set δ : ℝ := halfChordAngle (r n)
      have hδ0 : 0 < δ := halfChordAngle_pos (hr_pos n)
      have hδpi : δ < π := halfChordAngle_lt_pi hr2
      set θ : ℝ := ψ + δ
      set φ : ℝ := ψ - δ + 2 * π
      have hθφ : θ < φ := by dsimp [θ, φ]; linarith
      have hφθ : φ < θ + 2 * π := by dsimp [θ, φ]; linarith
      have hJn_eq : Complex.unitCircleSet \ J n = closedCircleArc θ φ := by
        dsimp [J]; rw [← hp_eq]
        exact unitCircleSet_diff_unitCircleDiskCap_eq_closedCircleArc ψ (hr_pos n) hr2
      obtain ⟨_, _, _, _, _, _, hsin, hchord, _⟩ :=
        endpoints_of_moebius_preimage_closed hf.mapsTo n hθφ hφθ
      have hI_eq : I n = moebiusAtOriginInv f n '' closedCircleArc θ φ := by dsimp [I]; rw [hJn_eq]
      rw [← hI_eq] at hsin
      have hθ_dist : ‖Complex.unitCircleParam θ - p‖ = r n := by
        rw [← hp_eq]; exact norm_unitCircleParam_add_halfChordAngle_sub (hr_pos n) hr2
      have hφ_dist : ‖Complex.unitCircleParam φ - p‖ = r n := by
        have hper : Complex.unitCircleParam φ = Complex.unitCircleParam (ψ - δ) := by
          dsimp [φ]; exact unitCircleParam_periodic (ψ - δ)
        rw [hper, ← hp_eq]; exact norm_unitCircleParam_sub_halfChordAngle_sub (hr_pos n) hr2
      have hchord_diff : ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖ ≤ 2 * r n := by
        calc ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖
            ≤ ‖Complex.unitCircleParam φ - p‖ + ‖p - Complex.unitCircleParam θ‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ p _
          _ = 2 * r n := by rw [norm_sub_rev p, hφ_dist, hθ_dist]; ring
      have hfn0_norm : ‖f^[n] 0 - p‖ ≤ C * α ^ n := hn.2
      have h1z2_le : 1 - ‖f^[n] 0‖ ^ 2 ≤ 2 * C * α ^ n := by
        have hz1 : ‖f^[n] 0‖ < 1 :=
          mem_ball_zero_iff.mp (hf.mapsTo.iterate n (mem_ball_self one_pos))
        have htri : 1 - ‖f^[n] 0‖ ≤ ‖f^[n] 0 - p‖ := by
          have := norm_sub_norm_le p (f^[n] 0)
          rw [Complex.mem_unitCircleSet_iff.mp hp, norm_sub_rev] at this
          exact this
        have hfac : 1 - ‖f^[n] 0‖ ^ 2 = (1 + ‖f^[n] 0‖) * (1 - ‖f^[n] 0‖) := by ring
        nlinarith [norm_nonneg (f^[n] 0)]
      have hsplit : α ^ n = r n * α ^ (ε * (n : ℝ)) := by
        dsimp [r]
        rw [← Real.rpow_natCast α n, ← Real.rpow_add hα0]
        congr 1; ring
      have hC_rn : C * α ^ n ≤ r n / 2 := by
        rw [hsplit]
        calc C * (r n * α ^ (ε * (n : ℝ))) = r n * (C * α ^ (ε * (n : ℝ))) := by ring
          _ ≤ r n * (1 / 2) := mul_le_mul_of_nonneg_left hsmall (hr_pos n).le
          _ = r n / 2 := by ring
      have hden_ge : r n / 2 ≤ ‖f^[n] 0 - Complex.unitCircleParam θ‖ := by
        have htri : ‖Complex.unitCircleParam θ - p‖ - ‖f^[n] 0 - p‖ ≤
            ‖f^[n] 0 - Complex.unitCircleParam θ‖ := by
          have := norm_sub_norm_le (Complex.unitCircleParam θ - p) (f^[n] 0 - p)
          have heq : (Complex.unitCircleParam θ - p) - (f^[n] 0 - p) =
              -(f^[n] 0 - Complex.unitCircleParam θ) := by ring
          rwa [heq, norm_neg] at this
        linarith
      have hden_ge_φ : r n / 2 ≤ ‖f^[n] 0 - Complex.unitCircleParam φ‖ := by
        have htri : ‖Complex.unitCircleParam φ - p‖ - ‖f^[n] 0 - p‖ ≤
            ‖f^[n] 0 - Complex.unitCircleParam φ‖ := by
          have := norm_sub_norm_le (Complex.unitCircleParam φ - p) (f^[n] 0 - p)
          have heq : (Complex.unitCircleParam φ - p) - (f^[n] 0 - p) =
              -(f^[n] 0 - Complex.unitCircleParam φ) := by ring
          rwa [heq, norm_neg] at this
        linarith
      have hchord_le : 2 * Real.sin (arcLength (I n) / 2) ≤ (16 * C) * α ^ (ε * (n : ℝ)) := by
        rw [hsin, hchord]
        calc (1 - ‖f^[n] 0‖ ^ 2) * ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖ /
              (‖f^[n] 0 - Complex.unitCircleParam φ‖ * ‖f^[n] 0 - Complex.unitCircleParam θ‖)
            ≤ ((2 * C * α ^ n) * (2 * r n)) / ((r n / 2) * (r n / 2)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul h1z2_le hchord_diff (norm_nonneg _) (by positivity))
                (by positivity)
                (mul_le_mul hden_ge_φ hden_ge (by positivity) (norm_nonneg _))
          _ = (16 * C) * α ^ (ε * (n : ℝ)) := by
              rw [hsplit]
              field_simp [(hr_pos n).ne']
              ring
      calc arcLength (I n) ≤ π * Real.sin (arcLength (I n) / 2) :=
          arcLength_le_pi_mul_sin_half hlen_pi
        _ = (π / 2) * (2 * Real.sin (arcLength (I n) / 2)) := by ring
        _ ≤ (π / 2) * ((16 * C) * α ^ (ε * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hchord_le (by positivity)
        _ = (8 * π * C) * α ^ (ε * (n : ℝ)) := by ring
    exact summable_of_nonneg_of_eventually_le (fun _ ↦ arcLength_nonneg _) hev_le
      ((summable_rpow_mul_nat hα0 hα1 hε0).mul_left (8 * π * C))
  have hno_hit := ae_not_hitsTarget_of_summable
    (fun n ↦ (differentiableOn_moebiusAtOriginInv hf.mapsTo n).comp
      (hf.differentiableOn.iterate hf.mapsTo n) (fun z hz ↦ hf.mapsTo.iterate n hz))
    (fun n ↦ (mapsTo_ball_moebiusAtOriginInv hf.mapsTo n).comp (hf.mapsTo.iterate n))
    (fun n ↦ by simp [moebiusAtOriginInv_def]) hI_shrink hsum
  have hcomp_ae : ∀ᵐ ζ ∂Complex.unitCircleMeasure, ∀ n : ℕ,
      Complex.innerRadialMap (G n) ζ =
        moebiusAtOriginInv f n ((Complex.innerRadialMap f)^[n] ζ) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_innerRadialMap_moebiusAtOriginInv_comp hf.mapsTo n (hf_inner.iterate n),
      hf_inner.ae_innerRadialMap_iterate n] with ζ h1 h2
    simp only [G, Function.comp_apply] at h1 ⊢
    rw [h1, h2]
  filter_upwards [hno_hit, hcomp_ae, hf_inner.ae_forall_iterate_mem_unitCircleSet] with
    ζ hζ_no hζ_comp hζ_circle
  rw [hitsTarget_def, not_frequently] at hζ_no
  filter_upwards [hζ_no] with n hn_not
  rw [hζ_comp n] at hn_not
  by_contra hnotJ
  exact hn_not ⟨(Complex.innerRadialMap f)^[n] ζ, ⟨(hζ_circle n).1, hnotJ⟩, rfl⟩

/-- **Section 4.4 (`main.tex:420–473`)**: for a hyperbolic inner function `f` with Denjoy–Wolff
point `p ∈ ∂𝔻`, multiplier `α = boundaryDeriv f p ∈ (0, 1)`, and `0 < ε`, we have
`(f^*)^n(ζ) ∉ D(p, α^{(1 + ε)n}) ∩ ∂𝔻` for all sufficiently large `n` and
`Complex.unitCircleMeasure`-almost every `ζ`. -/
theorem ae_eventually_notMem_ball_iterate_innerRadialMap {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) (hf_inner : Complex.IsInnerFunction f)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᵐ ζ ∂Complex.unitCircleMeasure, ∀ᶠ n : ℕ in atTop,
      (Complex.innerRadialMap f)^[n] ζ ∉
        unitCircleDiskCap p ((boundaryDeriv f p) ^ ((1 + ε) * (n : ℝ))) := by
  have hp : p ∈ Complex.unitCircleSet := hf.denjoyWolff_mem_unitCircleSet
  set α : ℝ := boundaryDeriv f p
  have hα0 : 0 < α := hf.boundaryDeriv_pos
  have hα1 : α < 1 := hf.boundaryDeriv_lt_one
  let r : ℕ → ℝ := fun n ↦ α ^ ((1 + ε) * (n : ℝ))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ Real.rpow_pos_of_pos hα0 _
  have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_rpow_mul_nat_zero hα0 hα1 (by linarith)
  set α_low : ℝ := α ^ (1 + ε / 3)
  have hα_low_pos : 0 < α_low := Real.rpow_pos_of_pos hα0 _
  have hα_low_lt : α_low < α := by
    have h1 : α ^ (1 + ε / 3) < α ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hα0 hα1 (by linarith)
    simpa [α_low] using h1
  set δ_low : ℝ := α - α_low
  obtain ⟨C₁, hC₁1, hC₁_ev⟩ := norm_iterate_zero_sub_denjoyWolff_bounds hf
    (sub_pos.mpr hα_low_lt) (by linarith)
  obtain ⟨C₂, hC₂1, hC₂_ev⟩ := norm_iterate_zero_sub_denjoyWolff_bounds hf
    (half_pos hα0) (by linarith)
  have hC₁_pos : 0 < C₁ := by linarith
  have hC₂_pos : 0 < C₂ := by linarith
  have hlow_rpow : ∀ᶠ n : ℕ in atTop,
      (1 / C₁) * α ^ ((1 + ε / 3) * (n : ℝ)) ≤ ‖p - f^[n] 0‖ := by
    filter_upwards [hC₁_ev] with n hn
    have hsub : α - δ_low = α_low := by dsimp [δ_low]; ring
    have hpow : α_low ^ n = α ^ ((1 + ε / 3) * (n : ℝ)) := by
      dsimp [α_low]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    rw [norm_sub_rev, ← hpow, ← hsub]
    exact hn.1
  have hratio_bound : ∀ᶠ n : ℕ in atTop,
      r n / ‖p - f^[n] 0‖ ≤ C₁ * α ^ ((2 * ε / 3) * (n : ℝ)) := by
    filter_upwards [hlow_rpow] with n hn
    have hden_pos : 0 < (1 / C₁) * α ^ ((1 + ε / 3) * (n : ℝ)) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hα0 _)
    have hsplit : r n = α ^ ((1 + ε / 3) * (n : ℝ)) * α ^ ((2 * ε / 3) * (n : ℝ)) := by
      dsimp [r]
      rw [← Real.rpow_add hα0]
      congr 1; ring
    calc r n / ‖p - f^[n] 0‖
        ≤ r n / ((1 / C₁) * α ^ ((1 + ε / 3) * (n : ℝ))) :=
          div_le_div_of_nonneg_left (hr_pos n).le hden_pos hn
      _ = C₁ * α ^ ((2 * ε / 3) * (n : ℝ)) := by
          rw [hsplit]
          field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos hα0 ((1 + ε / 3) * (n : ℝ))).ne']
  have hratio : Tendsto (fun n : ℕ ↦ r n / ‖p - f^[n] 0‖) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun n : ℕ ↦ C₁ * α ^ ((2 * ε / 3) * (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_nat_zero hα0 hα1 (by positivity)).const_mul C₁
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ by positivity) hratio_bound
  let J : ℕ → Set ℂ := fun n ↦ unitCircleDiskCap p (r n)
  let I : ℕ → Set ℂ := fun n ↦ moebiusAtOriginInv f n '' J n
  let G : ℕ → ℂ → ℂ := fun n ↦ moebiusAtOriginInv f n ∘ f^[n]
  have hI_shrink : IsShrinkingTarget I :=
    isShrinkingTarget_moebius_preimage_ball hf hr_pos hr_lim hratio
  obtain ⟨ψ, _, hp_eq⟩ := exists_mem_Ico_unitCircleParam_eq hp 0
  have hsum : Summable (fun n : ℕ ↦ arcLength (I n)) := by
    have hev_le : ∀ᶠ n : ℕ in atTop,
        arcLength (I n) ≤ (8 * π * C₂ * C₁ ^ 2) * α ^ ((ε / 3) * (n : ℝ)) := by
      have hr2_ev : ∀ᶠ n : ℕ in atTop, r n < 2 := by
        filter_upwards [Metric.tendsto_nhds.mp hr_lim 2 zero_lt_two] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hn
        exact hn
      have hlen_pi_ev : ∀ᶠ n : ℕ in atTop, arcLength (I n) ≤ π := by
        filter_upwards [Metric.tendsto_nhds.mp hI_shrink.2 π Real.pi_pos] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (arcLength_nonneg _)] at hn
        exact hn.le
      have hsmall_ev : ∀ᶠ n : ℕ in atTop,
          C₁ * α ^ ((2 * ε / 3) * (n : ℝ)) ≤ 1 / 2 := by
        have hlim_rhs : Tendsto (fun n : ℕ ↦ C₁ * α ^ ((2 * ε / 3) * (n : ℝ))) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_mul_nat_zero hα0 hα1 (by positivity)).const_mul C₁
        filter_upwards [Metric.tendsto_nhds.mp hlim_rhs (1 / 2) (by norm_num)] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
        exact hn.le
      filter_upwards [hlow_rpow, hC₂_ev, hr2_ev, hlen_pi_ev, hsmall_ev] with
        n hlow_n hC₂_n hr2 hlen_pi hsmall
      set δ : ℝ := halfChordAngle (r n)
      have hδ0 : 0 < δ := halfChordAngle_pos (hr_pos n)
      have hδpi : δ < π := halfChordAngle_lt_pi hr2
      set θ : ℝ := ψ - δ
      set φ : ℝ := ψ + δ
      have hθφ : θ < φ := by dsimp [θ, φ]; linarith
      have hφθ : φ < θ + 2 * π := by dsimp [θ, φ]; linarith
      have hJn_eq : J n = openCircleArc θ φ := by
        dsimp [J]; rw [← hp_eq]; exact unitCircleDiskCap_eq_openCircleArc ψ (hr_pos n) hr2
      obtain ⟨_, hsin, hchord⟩ :=
        two_mul_sin_half_arcLength_preimage_moebiusAtOrigin hf.mapsTo n hθφ hφθ
      have hI_eq : I n = moebiusAtOriginInv f n '' openCircleArc θ φ := by dsimp [I]; rw [hJn_eq]
      rw [← hI_eq] at hsin
      have hθ_dist : ‖Complex.unitCircleParam θ - p‖ = r n := by
        rw [← hp_eq]; exact norm_unitCircleParam_sub_halfChordAngle_sub (hr_pos n) hr2
      have hφ_dist : ‖Complex.unitCircleParam φ - p‖ = r n := by
        rw [← hp_eq]; exact norm_unitCircleParam_add_halfChordAngle_sub (hr_pos n) hr2
      have hchord_diff : ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖ ≤ 2 * r n := by
        calc ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖
            ≤ ‖Complex.unitCircleParam φ - p‖ + ‖p - Complex.unitCircleParam θ‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ p _
          _ = 2 * r n := by rw [norm_sub_rev p, hφ_dist, hθ_dist]; ring
      have h1z2_le : 1 - ‖f^[n] 0‖ ^ 2 ≤ 2 * C₂ * α ^ n := by
        have hz1 : ‖f^[n] 0‖ < 1 :=
          mem_ball_zero_iff.mp (hf.mapsTo.iterate n (mem_ball_self one_pos))
        have htri : 1 - ‖f^[n] 0‖ ≤ ‖f^[n] 0 - p‖ := by
          have := norm_sub_norm_le p (f^[n] 0)
          rw [Complex.mem_unitCircleSet_iff.mp hp, norm_sub_rev] at this
          exact this
        have hfac : 1 - ‖f^[n] 0‖ ^ 2 = (1 + ‖f^[n] 0‖) * (1 - ‖f^[n] 0‖) := by ring
        have hup := hC₂_n.2
        nlinarith [norm_nonneg (f^[n] 0)]
      set L : ℝ := (1 / C₁) * α ^ ((1 + ε / 3) * (n : ℝ))
      have hL_pos : 0 < L := mul_pos (by positivity) (Real.rpow_pos_of_pos hα0 _)
      have hsplit_r : r n = (C₁ * L) * α ^ ((2 * ε / 3) * (n : ℝ)) := by
        dsimp [r, L]
        have hC1_ne : C₁ ≠ 0 := hC₁_pos.ne'
        have hexp : (1 + ε) * (n : ℝ) =
            (1 + ε / 3) * (n : ℝ) + (2 * ε / 3) * (n : ℝ) := by ring
        rw [hexp, Real.rpow_add hα0]
        field_simp [hC1_ne]
      have hr_le_L2 : r n ≤ L / 2 := by
        rw [hsplit_r]
        calc (C₁ * L) * α ^ ((2 * ε / 3) * (n : ℝ))
            = L * (C₁ * α ^ ((2 * ε / 3) * (n : ℝ))) := by ring
          _ ≤ L * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hL_pos.le
          _ = L / 2 := by ring
      have hden_ge : L / 2 ≤ ‖f^[n] 0 - Complex.unitCircleParam θ‖ := by
        have htri : ‖p - f^[n] 0‖ - ‖Complex.unitCircleParam θ - p‖ ≤
            ‖f^[n] 0 - Complex.unitCircleParam θ‖ := by
          have := norm_sub_norm_le (p - f^[n] 0) (p - Complex.unitCircleParam θ)
          rw [norm_sub_rev p (Complex.unitCircleParam θ)] at this
          have heq : (p - f^[n] 0) - (p - Complex.unitCircleParam θ) =
              -(f^[n] 0 - Complex.unitCircleParam θ) := by ring
          rwa [heq, norm_neg] at this
        linarith
      have hden_ge_φ : L / 2 ≤ ‖f^[n] 0 - Complex.unitCircleParam φ‖ := by
        have htri : ‖p - f^[n] 0‖ - ‖Complex.unitCircleParam φ - p‖ ≤
            ‖f^[n] 0 - Complex.unitCircleParam φ‖ := by
          have := norm_sub_norm_le (p - f^[n] 0) (p - Complex.unitCircleParam φ)
          rw [norm_sub_rev p (Complex.unitCircleParam φ)] at this
          have heq : (p - f^[n] 0) - (p - Complex.unitCircleParam φ) =
              -(f^[n] 0 - Complex.unitCircleParam φ) := by ring
          rwa [heq, norm_neg] at this
        linarith
      have hnum_exp : α ^ n * r n =
          (C₁ ^ 2 * L ^ 2) * α ^ ((ε / 3) * (n : ℝ)) := by
        dsimp [r, L]
        rw [← Real.rpow_natCast α n, ← Real.rpow_add hα0]
        have hC1_ne : C₁ ≠ 0 := hC₁_pos.ne'
        have hexp : (n : ℝ) + (1 + ε) * (n : ℝ) =
            ((1 + ε / 3) * (n : ℝ) + (1 + ε / 3) * (n : ℝ)) + (ε / 3) * (n : ℝ) := by ring
        rw [hexp, Real.rpow_add hα0, Real.rpow_add hα0]
        field_simp [hC1_ne]
      have hchord_le : 2 * Real.sin (arcLength (I n) / 2) ≤
          (16 * C₂ * C₁ ^ 2) * α ^ ((ε / 3) * (n : ℝ)) := by
        rw [hsin, hchord]
        calc (1 - ‖f^[n] 0‖ ^ 2) * ‖Complex.unitCircleParam φ - Complex.unitCircleParam θ‖ /
              (‖f^[n] 0 - Complex.unitCircleParam φ‖ * ‖f^[n] 0 - Complex.unitCircleParam θ‖)
            ≤ ((2 * C₂ * α ^ n) * (2 * r n)) / ((L / 2) * (L / 2)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul h1z2_le hchord_diff (norm_nonneg _) (by positivity))
                (by positivity)
                (mul_le_mul hden_ge_φ hden_ge (by positivity) (norm_nonneg _))
          _ = (16 * C₂ * (α ^ n * r n)) / L ^ 2 := by ring
          _ = (16 * C₂ * C₁ ^ 2) * α ^ ((ε / 3) * (n : ℝ)) := by
              rw [hnum_exp]
              field_simp [hL_pos.ne']
      calc arcLength (I n) ≤ π * Real.sin (arcLength (I n) / 2) :=
          arcLength_le_pi_mul_sin_half hlen_pi
        _ = (π / 2) * (2 * Real.sin (arcLength (I n) / 2)) := by ring
        _ ≤ (π / 2) * ((16 * C₂ * C₁ ^ 2) * α ^ ((ε / 3) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hchord_le (by positivity)
        _ = (8 * π * C₂ * C₁ ^ 2) * α ^ ((ε / 3) * (n : ℝ)) := by ring
    exact summable_of_nonneg_of_eventually_le (fun _ ↦ arcLength_nonneg _) hev_le
      ((summable_rpow_mul_nat hα0 hα1 (by positivity)).mul_left (8 * π * C₂ * C₁ ^ 2))
  have hno_hit := ae_not_hitsTarget_of_summable
    (fun n ↦ (differentiableOn_moebiusAtOriginInv hf.mapsTo n).comp
      (hf.differentiableOn.iterate hf.mapsTo n) (fun z hz ↦ hf.mapsTo.iterate n hz))
    (fun n ↦ (mapsTo_ball_moebiusAtOriginInv hf.mapsTo n).comp (hf.mapsTo.iterate n))
    (fun n ↦ by simp [moebiusAtOriginInv_def]) hI_shrink hsum
  have hcomp_ae : ∀ᵐ ζ ∂Complex.unitCircleMeasure, ∀ n : ℕ,
      Complex.innerRadialMap (G n) ζ =
        moebiusAtOriginInv f n ((Complex.innerRadialMap f)^[n] ζ) := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_innerRadialMap_moebiusAtOriginInv_comp hf.mapsTo n (hf_inner.iterate n),
      hf_inner.ae_innerRadialMap_iterate n] with ζ h1 h2
    simp only [G, Function.comp_apply] at h1 ⊢
    rw [h1, h2]
  filter_upwards [hno_hit, hcomp_ae] with ζ hζ_no hζ_comp
  rw [hitsTarget_def, not_frequently] at hζ_no
  filter_upwards [hζ_no] with n hn_not hmemJ
  rw [hζ_comp n] at hn_not
  exact hn_not ⟨(Complex.innerRadialMap f)^[n] ζ, hmemJ, rfl⟩

/-- **Main Theorem A** (`arXiv:2511.20502v2`, Section 1, `main.tex:96–98`): let
`f : 𝔻 → 𝔻` be a hyperbolic inner function with Denjoy–Wolff point `p ∈ ∂𝔻`, and let
`α = boundaryDeriv f p ∈ (0, 1)`. Then for all `0 < ε < 1`,
`(f^*)^n(ζ) ∈ A(p; α^{(1 + ε)n}, α^{(1 - ε)n}) ∩ ∂𝔻` for all sufficiently large `n` and
`Complex.unitCircleMeasure`-almost every `ζ ∈ ∂𝔻`. -/
theorem theoremA {f : ℂ → ℂ} {p : ℂ}
    (hf : IsHyperbolic f p) (hf_inner : Complex.IsInnerFunction f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ζ ∂Complex.unitCircleMeasure, ∀ᶠ n : ℕ in atTop,
      (Complex.innerRadialMap f)^[n] ζ ∈
        openAnnulus p ((boundaryDeriv f p) ^ ((1 + ε) * (n : ℝ)))
          ((boundaryDeriv f p) ^ ((1 - ε) * (n : ℝ))) ∩ Complex.unitCircleSet := by
  set α : ℝ := boundaryDeriv f p
  have hα0 : 0 < α := hf.boundaryDeriv_pos
  have hα1 : α < 1 := hf.boundaryDeriv_lt_one
  have hup := ae_eventually_mem_ball_iterate_innerRadialMap hf hf_inner hε0 hε1
  have hlow := ae_eventually_notMem_ball_iterate_innerRadialMap hf hf_inner (half_pos hε0)
  filter_upwards [hup, hlow] with ζ hζ_up hζ_low
  filter_upwards [hζ_up, hζ_low, eventually_ge_atTop 1] with n hn_up hn_low hn
  refine ⟨⟨?_, by simpa [Metric.mem_ball, dist_eq_norm] using hn_up.1⟩, hn_up.2⟩
  have hge : α ^ ((1 + ε / 2) * (n : ℝ)) ≤ ‖(Complex.innerRadialMap f)^[n] ζ - p‖ := by
    by_contra hlt
    push Not at hlt
    exact hn_low ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hlt, hn_up.2⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstrict : α ^ ((1 + ε) * (n : ℝ)) < α ^ ((1 + ε / 2) * (n : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_gt hα0 hα1 (by nlinarith)
  exact hstrict.trans_le hge

end Papers.arxiv_2511_20502
