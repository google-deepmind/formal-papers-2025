module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanan Zhao, Qiaoli Dong, Yufei Zhao,
   Chunlin Wu, "A fast iterative thresholding and support-and-scale shrinking algorithm (fits3)
   for non-lipschitz group sparse optimization (i): the case of least-squares fidelity",
   arXiv:2501.04491v1, https://arxiv.org/abs/2501.04491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04491.Regularizer

/-!
# Sharp Lower Bound Theory and Group Support Inclusion

This module establishes the sharp groupwise lower bound theory for nonzero groups of local
minimizers of the non-convex non-Lipschitz least-squares group-sparse objective `objective`
(`FITS³`), together with its `ℓ_{p, q}` specialization, group support inclusion corollary, and a
compiling counterexample demonstrating the exponent-placement discrepancy in the source `p > 2`
formula.

## Main declarations

* `Papers.arxiv_2501_04491.lowerBoundKappa`,
  `Papers.arxiv_2501_04491.lowerBoundKappa_def`,
  `Papers.arxiv_2501_04491.lowerBoundKappa_of_le_two`,
  `Papers.arxiv_2501_04491.lowerBoundKappa_of_two_lt`,
  `Papers.arxiv_2501_04491.lowerBoundKappa_pos`.
* `Papers.arxiv_2501_04491.lower_bound_theory`,
  `Papers.arxiv_2501_04491.lowerBoundKappa_rpow`,
  `Papers.arxiv_2501_04491.lowerBoundKappa_rpow_of_le_two`,
  `Papers.arxiv_2501_04491.lowerBoundKappa_rpow_of_two_lt`,
  `Papers.arxiv_2501_04491.lower_bound_theory_rpow`,
  `Papers.arxiv_2501_04491.groupSupport_subset_of_dist_lt_lowerBoundKappa`,
  `Papers.arxiv_2501_04491.groupSupport_subset_of_lpNorm_sub_lt_lowerBoundKappa`.
* `Papers.arxiv_2501_04491.sourceLowerBoundKappaGtTwo`,
  `Papers.arxiv_2501_04491.sourceLowerBoundKappaGtTwo_def`,
  `Papers.arxiv_2501_04491.exists_counterexample_source_lowerBound_gt_two`.

## Source correspondence

Anchored to `FITS3-group.tex` (`arXiv:2501.04491v1`, submitted
2025-01-08):

* Theorem 1 (`FITS3-group.tex`, lines 507–524, sharp repaired formula):
  `lowerBoundKappa`, `lower_bound_theory`, `lowerBoundKappa_rpow`, `lower_bound_theory_rpow`.
* Group support inclusion corollary (lines 529–534):
  `groupSupport_subset_of_dist_lt_lowerBoundKappa`,
  `groupSupport_subset_of_lpNorm_sub_lt_lowerBoundKappa`.
* Source `p > 2` formula (`FITS3-group.tex`, line 514) and counterexample:
  `sourceLowerBoundKappaGtTwo`, `exists_counterexample_source_lowerBound_gt_two`.

## Formalization Notes

* `FITS3-group.tex:514` (Theorem 1, case `p > 2`): the stated formula writes
  `(ψ'')⁻¹(-‖A‖₂² / (α (#gᵢ)^{1 - 2/p}))` with `(#gᵢ)^{1 - 2/p}` in the denominator instead of
  the numerator `(ψ'')⁻¹(-‖A‖₂² (#gᵢ)^{1 - 2/p} / α)`. Theorem
  `exists_counterexample_source_lowerBound_gt_two` constructs a concrete instance (`m = 1 < n = 4`,
  `r = 1`, `A = [1, 1, 1, 1]`, `p = 4`, `ψ(t) = √t`, `α = 1`, `x*` constant with `‖x*‖₄ = 1/9`)
  violating the stated `p > 2` formula (`1 / 9 < 1 / 4`) while satisfying `lower_bound_theory`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2501_04491

/-! ### Second-Derivative Necessary Condition and Radial Scaling Helpers -/

section LowerBoundHelpers

private lemma second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {t₀ d₂ : ℝ}
    (hmin : IsLocalMin f t₀) (hf_ev : ∀ᶠ t in 𝓝 t₀, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' d₂ t₀) : 0 ≤ d₂ := by
  by_contra hlt; push Not at hlt
  have hf0 : f' t₀ = 0 := hmin.hasDerivAt_eq_zero hf_ev.self_of_nhds
  have hslope : Tendsto (slope f' t₀) (𝓝[>] t₀) (𝓝 d₂) :=
    hf'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t₀)
  have hf'_neg : ∀ᶠ t in 𝓝[>] t₀, f' t < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hlt), eventually_mem_nhdsWithin] with t ht hgt
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul, sub_lt_zero] at ht
    linarith
  obtain ⟨δ₁, hδ₁, hball_diff⟩ := Metric.eventually_nhds_iff.mp hf_ev
  obtain ⟨δ₂, hδ₂, hball_min⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨δ₃, hδ₃, hball_neg⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf'_neg)
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let b := t₀ + δ / 2
  have ht0b : t₀ < b := by dsimp [b]; linarith
  have hdist_mem : ∀ {x : ℝ}, t₀ ≤ x → x ≤ b → dist x t₀ < δ := fun hx1 hx2 ↦ by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx1)]
    have hb_eq : b - t₀ = δ / 2 := by dsimp [b]; ring
    linarith
  have hfb_ge : f t₀ ≤ f b :=
    hball_min (lt_of_lt_of_le (hdist_mem ht0b.le le_rfl) (min_le_of_right_le (min_le_left _ _)))
  have hcont : ContinuousOn f (Icc t₀ b) := fun t ht ↦
    (hball_diff (lt_of_lt_of_le (hdist_mem ht.1 ht.2) (min_le_left _ _))).continuousAt
      |>.continuousWithinAt
  have hdiff : ∀ t ∈ Ioo t₀ b, HasDerivAt f (f' t) t := fun t ht ↦
    hball_diff (lt_of_lt_of_le (hdist_mem ht.1.le ht.2.le) (min_le_left _ _))
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' ht0b hcont hdiff
  have hfc_neg : f' c < 0 := hball_neg
    (lt_of_lt_of_le (hdist_mem hc_mem.1.le hc_mem.2.le)
      (min_le_of_right_le (min_le_right _ _))) hc_mem.1
  have hslope_nonneg : 0 ≤ (f b - f t₀) / (b - t₀) :=
    div_nonneg (sub_nonneg.mpr hfb_ge) (sub_pos.mpr ht0b).le
  linarith

private lemma groupLpNorm_eq_of_restrictGroup_eq {n r : ℕ} (G : GroupPartition n r)
    (p : ℝ) {x y : EuclideanSpace ℝ (Fin n)} {k : Fin r}
    (h : G.restrictGroup k x = G.restrictGroup k y) :
    groupLpNorm G p x k = groupLpNorm G p y k := by
  rw [groupLpNorm_def, groupLpNorm_def]; congr 1; ext j
  simpa only [G.restrictGroup_apply] using congr_arg (fun u : EuclideanSpace ℝ (G.group k) ↦ u j) h

private lemma groupLpNorm_eq_mul_of_restrictGroup_eq_smul {n r : ℕ} (G : GroupPartition n r)
    {p : ℝ} (hp : 0 < p) {x y : EuclideanSpace ℝ (Fin n)} {k : Fin r} {t : ℝ}
    (ht : 0 < t) (h : G.restrictGroup k y = t • G.restrictGroup k x) :
    groupLpNorm G p y k = t * groupLpNorm G p x k := by
  have heq : (fun j : G.group k ↦ y j.1) = t • (fun j : G.group k ↦ x j.1) := by
    ext j
    have hv := congr_arg (fun u : EuclideanSpace ℝ (G.group k) ↦ u j) h
    simpa only [G.restrictGroup_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using hv
  rw [groupLpNorm_def, groupLpNorm_def, heq, lpNorm_smul hp, abs_of_pos ht]

private lemma groupLpNorm_le_lpNorm {n r : ℕ} (G : GroupPartition n r) {p : ℝ} (hp : 0 < p)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin r) :
    groupLpNorm G p w i ≤ lpNorm p (fun j : Fin n ↦ w j) := by
  have hpow : groupLpNorm G p w i ^ p ≤ lpNorm p (fun j : Fin n ↦ w j) ^ p := by
    rw [groupLpNorm_rpow G hp w i, lpNorm_rpow hp]
    exact Finset.sum_le_univ_sum_of_nonneg (fun j ↦ Real.rpow_nonneg (abs_nonneg (w j)) p)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (groupLpNorm_nonneg G p w i) p) hpow
    (one_div_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul (groupLpNorm_nonneg G p w i), ← Real.rpow_mul (lpNorm_nonneg p _),
    mul_one_div_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h1

end LowerBoundHelpers

/-! ### Sharp Lower Bound Constant and Theorem 1 -/

section LowerBoundTheory

/-- Sharp groupwise lower bound constant `κ_i` for nonzero groups of local minimizers of
`objective G A b α p ψ`. For `1 ≤ p ≤ 2`, `κ_i = (ψ'')⁻¹(-‖A‖₂² / α)`; for `p > 2`,
`κ_i = (ψ'')⁻¹(-‖A‖₂² (#g_i)^{1 - 2/p} / α)`. -/
def lowerBoundKappa {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (α p : ℝ) (ψ : ℝ → ℝ) (i : Fin r) : ℝ :=
  if p ≤ 2 then regDeriv2Inv ψ (-(opNorm A ^ 2) / α)
  else regDeriv2Inv ψ (-(opNorm A ^ 2 * ((G.group i).card : ℝ) ^ (1 - 2 / p)) / α)

/-- Definitional unfolding of `lowerBoundKappa`. -/
theorem lowerBoundKappa_def {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (α p : ℝ) (ψ : ℝ → ℝ) (i : Fin r) :
    lowerBoundKappa G A α p ψ i =
      if p ≤ 2 then regDeriv2Inv ψ (-(opNorm A ^ 2) / α)
      else regDeriv2Inv ψ (-(opNorm A ^ 2 * ((G.group i).card : ℝ) ^ (1 - 2 / p)) / α) := by rfl

/-- Evaluation of `lowerBoundKappa` for `p ≤ 2`. -/
theorem lowerBoundKappa_of_le_two {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) {p : ℝ} (hp : p ≤ 2) (ψ : ℝ → ℝ) (i : Fin r) :
    lowerBoundKappa G A α p ψ i = regDeriv2Inv ψ (-(opNorm A ^ 2) / α) := by
  rw [lowerBoundKappa_def G, ite_eq_left hp]

/-- Evaluation of `lowerBoundKappa` for `2 < p`. -/
theorem lowerBoundKappa_of_two_lt {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) {p : ℝ} (hp : 2 < p) (ψ : ℝ → ℝ) (i : Fin r) :
    lowerBoundKappa G A α p ψ i =
      regDeriv2Inv ψ (-(opNorm A ^ 2 * ((G.group i).card : ℝ) ^ (1 - 2 / p)) / α) := by
  rw [lowerBoundKappa_def G, ite_eq_right (not_le_of_gt hp)]

/-- Strict positivity `0 < lowerBoundKappa G A α p ψ i` when `A ≠ 0`, `0 < α`, and
`IsRegularizer ψ`. -/
theorem lowerBoundKappa_pos {m n r : ℕ} (G : GroupPartition n r) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) {α : ℝ} (hα : 0 < α) (p : ℝ) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ) (i : Fin r) :
    0 < lowerBoundKappa G A α p ψ i := by
  have hA_pos : 0 < opNorm A := opNorm_pos_of_ne_zero hA
  rcases le_or_gt p 2 with hp | hp
  · rw [lowerBoundKappa_of_le_two G A α hp ψ i]
    exact regDeriv2Inv_pos hψ (div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hA_pos 2)) hα)
  · rw [lowerBoundKappa_of_two_lt G A α hp ψ i]
    have hcard : (0 : ℝ) < ((G.group i).card : ℝ) := Nat.cast_pos.mpr (G.card_pos i)
    have hnum : 0 < opNorm A ^ 2 * ((G.group i).card : ℝ) ^ (1 - 2 / p) :=
      mul_pos (pow_pos hA_pos 2) (Real.rpow_pos_of_pos hcard _)
    exact regDeriv2Inv_pos hψ (div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hα)

/-- Sharp groupwise lower bound theory for local minimizers of `objective G A b α p ψ`: if
`0 < α`, `1 ≤ p`, `IsRegularizer ψ`, and `xStar` is a local minimizer of
`objective G A b α p ψ`, then every nonzero group `G.restrictGroup i xStar ≠ 0` satisfies
`lowerBoundKappa G A α p ψ i ≤ groupLpNorm G p xStar i`. -/
theorem lower_bound_theory {m n r : ℕ} (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (ψ : ℝ → ℝ)
    (hψ : IsRegularizer ψ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (objective G A b α p ψ) xStar) (i : Fin r)
    (hi : G.restrictGroup i xStar ≠ 0) :
    lowerBoundKappa G A α p ψ i ≤ groupLpNorm G p xStar i := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let v : EuclideanSpace ℝ (Fin n) := G.zeroOutside {i} xStar
  let s₀ : ℝ := groupLpNorm G p xStar i
  have hs₀_pos : 0 < s₀ := (groupLpNorm_pos_iff G hp_pos).mpr hi
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ xStar + (t - 1) • v
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hmin_h : IsLocalMin (objective G A b α p ψ ∘ γ) 1 :=
    IsLocalMin.comp_continuous (g := γ) (b := 1) (by simpa [γ] using hmin) hγ_cont.continuousAt
  let C : ℝ := ∑ k ∈ Finset.univ.erase i, ψ (groupLpNorm G p xStar k)
  let w : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin xStar - b
  let Av : EuclideanSpace ℝ (Fin m) := A.toEuclideanLin v
  let h : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖w + (t - 1) • Av‖ ^ 2 + α * (ψ (t * s₀) + C)
  have h_eq_pos : ∀ {t : ℝ}, 0 < t → (objective G A b α p ψ ∘ γ) t = h t := fun {t} ht ↦ by
    simp only [Function.comp_apply, objective_def, h]
    have hlin : A.toEuclideanLin (γ t) - b = w + (t - 1) • Av := by
      dsimp [γ, w, Av]; rw [map_add, map_smul]; abel
    have hsum : ∑ k : Fin r, ψ (groupLpNorm G p (γ t) k) = ψ (t * s₀) + C := by
      classical
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · have hi_eq : G.restrictGroup i (γ t) = t • G.restrictGroup i xStar := by
          dsimp [γ, v]
          rw [G.restrictGroup_add, G.restrictGroup_smul,
            G.restrictGroup_zeroOutside_of_mem (Finset.mem_singleton_self i)]
          ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [groupLpNorm_eq_mul_of_restrictGroup_eq_smul G hp_pos ht hi_eq]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ∉ ({i} : Finset (Fin r)) := by
          simpa [Finset.mem_singleton] using (Finset.mem_erase.mp hk).1
        have hk_eq : G.restrictGroup k (γ t) = G.restrictGroup k xStar := by
          dsimp [γ, v]
          rw [G.restrictGroup_add, G.restrictGroup_smul,
            G.restrictGroup_zeroOutside_of_notMem hki, smul_zero, add_zero]
        rw [groupLpNorm_eq_of_restrictGroup_eq G p hk_eq]
    rw [hlin, hsum]
  have hmin_h' : IsLocalMin h 1 := hmin_h.congr <| by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht using h_eq_pos ht
  let h' : ℝ → ℝ := fun t ↦ ⟪w + (t - 1) • Av, Av⟫ + α * (s₀ * deriv ψ (t * s₀))
  have hcurve : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ w + (u - 1) • Av) Av t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    simpa using (hsub.smul_const Av).const_add w
  have hh_ev : ∀ᶠ t in 𝓝 1, HasDerivAt h (h' t) t := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    have hfid : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * ‖w + (u - 1) • Av‖ ^ 2)
        ⟪w + (t - 1) • Av, Av⟫ t := by
      convert (hcurve t).norm_sq.const_mul (1 / 2 : ℝ) using 1; ring
    have hψ_at : HasDerivAt ψ (deriv ψ (t * s₀)) (t * s₀) :=
      (hψ.differentiableAt (mul_pos ht hs₀_pos)).hasDerivAt
    have hcomp : HasDerivAt (fun u : ℝ ↦ ψ (u * s₀)) (deriv ψ (t * s₀) * s₀) t :=
      hψ_at.comp t (by simpa using (hasDerivAt_id t).mul_const s₀)
    have hreg : HasDerivAt (fun u : ℝ ↦ α * (ψ (u * s₀) + C))
        (α * (s₀ * deriv ψ (t * s₀))) t := by
      convert (hcomp.add_const C).const_mul α using 1; ring
    exact hfid.add hreg
  let d₂ : ℝ := ‖Av‖ ^ 2 + α * (s₀ ^ 2 * deriv (deriv ψ) s₀)
  have hh' : HasDerivAt h' d₂ 1 := by
    have hinner : HasDerivAt (fun u : ℝ ↦ ⟪w + (u - 1) • Av, Av⟫) (‖Av‖ ^ 2) 1 := by
      simpa [real_inner_self_eq_norm_sq] using (hcurve 1).inner ℝ (hasDerivAt_const 1 Av)
    have hmul : HasDerivAt (fun u : ℝ ↦ u * s₀) s₀ 1 := by
      simpa using (hasDerivAt_id 1).mul_const s₀
    have hψ2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) (1 * s₀)) (1 * s₀) :=
      (hψ.differentiableAt_deriv (by simpa using hs₀_pos)).hasDerivAt
    have hderiv_ψ : HasDerivAt (fun u : ℝ ↦ deriv ψ (u * s₀)) (deriv (deriv ψ) s₀ * s₀) 1 := by
      have hc := hψ2.comp (1 : ℝ) hmul
      rw [one_mul] at hc
      exact hc
    have hreg2 : HasDerivAt (fun u : ℝ ↦ α * (s₀ * deriv ψ (u * s₀)))
        (α * (s₀ ^ 2 * deriv (deriv ψ) s₀)) 1 := by
      convert ((hderiv_ψ.const_mul s₀).const_mul α) using 1; ring
    exact hinner.add hreg2
  have hd₂_nonneg : 0 ≤ d₂ := second_deriv_nonneg_of_isLocalMin hmin_h' hh_ev hh'
  have hnorm_v : ‖v‖ = ‖G.restrictGroup i xStar‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), G.norm_sq_eq_sum_group,
      Finset.sum_eq_single i]
    · rw [G.restrictGroup_zeroOutside_of_mem (Finset.mem_singleton_self i) xStar]
    · intro k _ hki
      have hknot : k ∉ ({i} : Finset (Fin r)) := by simpa [Finset.mem_singleton] using hki
      rw [G.restrictGroup_zeroOutside_of_notMem hknot, norm_zero]; norm_num
    · exact fun hi_mem ↦ absurd (Finset.mem_univ i) hi_mem
  have hAv_le : ‖Av‖ ^ 2 ≤ opNorm A ^ 2 * ‖G.restrictGroup i xStar‖ ^ 2 := by
    have hAv2 := pow_le_pow_left₀ (norm_nonneg Av) (norm_toEuclideanLin_le A v) 2
    rw [hnorm_v, mul_pow] at hAv2; exact hAv2
  have hfinish : ∀ c : ℝ, ‖Av‖ ^ 2 ≤ c * s₀ ^ 2 →
      regDeriv2Inv ψ (-c / α) ≤ groupLpNorm G p xStar i := fun c hAv_sq ↦ by
    have h_ineq : -c / α ≤ deriv (deriv ψ) s₀ := by
      rw [div_le_iff₀ hα]
      have h1 : -c * s₀ ^ 2 ≤ deriv (deriv ψ) s₀ * α * s₀ ^ 2 := by
        dsimp [d₂] at hd₂_nonneg; linarith
      exact le_of_mul_le_mul_right h1 (pow_pos hs₀_pos 2)
    exact regDeriv2Inv_le_of_le_deriv2 hs₀_pos h_ineq
  rcases le_or_gt p 2 with hp2 | hp2
  · rw [lowerBoundKappa_of_le_two G A α hp2 ψ i]
    have hnorm_le : ‖G.restrictGroup i xStar‖ ≤ s₀ := by
      rw [← groupLpNorm_two_eq G xStar i]; dsimp [s₀]
      rw [groupLpNorm_def, groupLpNorm_def]
      exact lpNorm_le_of_le hp_pos hp2 (fun j : G.group i ↦ xStar j.1)
    exact hfinish (opNorm A ^ 2) <| le_trans hAv_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) (sq_nonneg _))
  · rw [lowerBoundKappa_of_two_lt G A α hp2 ψ i]
    have hcard : (Fintype.card (G.group i) : ℝ) = ((G.group i).card : ℝ) :=
      congr_arg Nat.cast (Fintype.card_coe (G.group i))
    have hhold : ‖G.restrictGroup i xStar‖ ≤ ((G.group i).card : ℝ) ^ (1 / 2 - 1 / p) * s₀ := by
      rw [← groupLpNorm_two_eq G xStar i]; dsimp [s₀]
      rw [groupLpNorm_def, groupLpNorm_def, ← hcard]
      exact lpNorm_le_card_rpow_mul (γ₁ := 2) (γ₂ := p) (by norm_num) hp2.le _
    have hhold_sq : ‖G.restrictGroup i xStar‖ ^ 2 ≤
        ((G.group i).card : ℝ) ^ (1 - 2 / p) * s₀ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hhold 2
      have hrpow_sq : (((G.group i).card : ℝ) ^ (1 / 2 - 1 / p)) ^ 2 =
          ((G.group i).card : ℝ) ^ (1 - 2 / p) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      rwa [mul_pow, hrpow_sq] at hpow
    exact hfinish (opNorm A ^ 2 * ((G.group i).card : ℝ) ^ (1 - 2 / p)) <| le_trans hAv_le <| by
      calc opNorm A ^ 2 * ‖G.restrictGroup i xStar‖ ^ 2
          ≤ opNorm A ^ 2 * (((G.group i).card : ℝ) ^ (1 - 2 / p) * s₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hhold_sq (sq_nonneg _)
        _ = opNorm A ^ 2 * ((G.group i).card : ℝ) ^ (1 - 2 / p) * s₀ ^ 2 := by ring

end LowerBoundTheory

/-! ### Specialization to `ψ(t) = t ^ q` and Group Support Inclusion -/

section RpowAndSupport

private lemma deriv2_rpow_eq {q t : ℝ} :
    deriv (deriv (fun s : ℝ ↦ s ^ q)) t = q * (q - 1) * t ^ (q - 2) := by
  rw [Real.deriv_rpow_const' q, deriv_const_mul_field, Real.deriv_rpow_const]
  rw [show q - 1 - 1 = q - 2 by ring, mul_assoc]

private lemma regDeriv2Inv_rpow_neg {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    regDeriv2Inv (fun t : ℝ ↦ t ^ q) (-c) = (q * (1 - q) / c) ^ (1 / (2 - q)) := by
  have h2q : 0 < 2 - q := by linarith
  have hbase : 0 < q * (1 - q) / c := div_pos (mul_pos hq0 (by linarith)) hc
  let tStar : ℝ := (q * (1 - q) / c) ^ (1 / (2 - q))
  have htStar : 0 < tStar := Real.rpow_pos_of_pos hbase _
  have hmono : StrictMonoOn (deriv (deriv fun t : ℝ ↦ t ^ q)) (Set.Ioi 0) := fun a ha b hb hab ↦ by
    rw [deriv2_rpow_eq, deriv2_rpow_eq]
    exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg ha hab (by linarith))
      (mul_neg_of_pos_of_neg hq0 (by linarith))
  have hval : deriv (deriv (fun t : ℝ ↦ t ^ q)) tStar = -c := by
    rw [deriv2_rpow_eq]; dsimp [tStar]; rw [← Real.rpow_mul hbase.le]
    rw [show (1 / (2 - q)) * (q - 2) = -1 by field_simp [h2q.ne']; ring,
      Real.rpow_neg_one, inv_div]
    field_simp [hq0.ne', (sub_ne_zero.mpr hq1.ne).symm, hc.ne']; ring
  simpa only [hval] using regDeriv2Inv_apply_eq hmono htStar

/-- Explicit closed form of `lowerBoundKappa G A α p (fun t ↦ t ^ q) i` for `0 < q < 1`,
`A ≠ 0`, and `0 < α`. -/
theorem lowerBoundKappa_rpow {m n r : ℕ} (G : GroupPartition n r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {α p q : ℝ} (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (i : Fin r) :
    lowerBoundKappa G A α p (fun t ↦ t ^ q) i =
      if p ≤ 2 then
        (α * q * (1 - q) / opNorm A ^ 2) ^ (1 / (2 - q))
      else
        (α * q * (1 - q) / (((G.group i).card : ℝ) ^ (1 - 2 / p) * opNorm A ^ 2)) ^
          (1 / (2 - q)) := by
  have hA_pos : 0 < opNorm A := opNorm_pos_of_ne_zero hA
  split_ifs with hp
  · rw [lowerBoundKappa_of_le_two G A α hp _ i, neg_div,
      regDeriv2Inv_rpow_neg hq0 hq1 (div_pos (pow_pos hA_pos 2) hα)]
    congr 1; field_simp [hα.ne', hA_pos.ne']
  · rw [lowerBoundKappa_of_two_lt G A α (lt_of_not_ge hp) _ i, neg_div]
    have hcard : (0 : ℝ) < ((G.group i).card : ℝ) := Nat.cast_pos.mpr (G.card_pos i)
    rw [regDeriv2Inv_rpow_neg hq0 hq1
      (div_pos (mul_pos (pow_pos hA_pos 2) (Real.rpow_pos_of_pos hcard _)) hα)]
    congr 1; have hne := (Real.rpow_pos_of_pos hcard (1 - 2 / p)).ne'
    field_simp [hα.ne', hA_pos.ne', hne]

/-- Closed form of `lowerBoundKappa` for `ψ(t) = t ^ q` (`0 < q < 1`) when `p ≤ 2`. -/
theorem lowerBoundKappa_rpow_of_le_two {m n r : ℕ} (G : GroupPartition n r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {α p q : ℝ} (hα : 0 < α)
    (hp : p ≤ 2) (hq0 : 0 < q) (hq1 : q < 1) (i : Fin r) :
    lowerBoundKappa G A α p (fun t ↦ t ^ q) i =
      (α * q * (1 - q) / opNorm A ^ 2) ^ (1 / (2 - q)) := by
  rw [lowerBoundKappa_rpow G hA hα hq0 hq1 i, ite_eq_left hp]

/-- Closed form of `lowerBoundKappa` for `ψ(t) = t ^ q` (`0 < q < 1`) when `2 < p`. -/
theorem lowerBoundKappa_rpow_of_two_lt {m n r : ℕ} (G : GroupPartition n r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {α p q : ℝ} (hα : 0 < α)
    (hp : 2 < p) (hq0 : 0 < q) (hq1 : q < 1) (i : Fin r) :
    lowerBoundKappa G A α p (fun t ↦ t ^ q) i =
      (α * q * (1 - q) / (((G.group i).card : ℝ) ^ (1 - 2 / p) * opNorm A ^ 2)) ^
        (1 / (2 - q)) := by
  rw [lowerBoundKappa_rpow G hA hα hq0 hq1 i, ite_eq_right (not_le_of_gt hp)]

/-- Specialization of `lower_bound_theory` to the `ℓ₂`–`ℓ_{p, q}` objective with `0 < q < 1`. -/
theorem lower_bound_theory_rpow {m n r : ℕ} (G : GroupPartition n r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    {α p q : ℝ} (hα : 0 < α) (hp : 1 ≤ p) (hq0 : 0 < q) (hq1 : q < 1)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (objective G A b α p (fun t ↦ t ^ q)) xStar) (i : Fin r)
    (hi : G.restrictGroup i xStar ≠ 0) :
    (if p ≤ 2 then
      (α * q * (1 - q) / opNorm A ^ 2) ^ (1 / (2 - q))
    else
      (α * q * (1 - q) / (((G.group i).card : ℝ) ^ (1 - 2 / p) * opNorm A ^ 2)) ^
        (1 / (2 - q))) ≤ groupLpNorm G p xStar i := by
  rw [← lowerBoundKappa_rpow G hA hα hq0 hq1 i]
  exact lower_bound_theory G A b hα hp (fun t ↦ t ^ q) (isRegularizer_rpow hq0 hq1) hmin i hi

/-- Group support inclusion corollary: if `xStar` is a local minimizer of `objective G A b α p ψ`
and every group difference `groupLpNorm G p (xStar - x) i` is strictly smaller than
`lowerBoundKappa G A α p ψ i`, then `groupSupport G xStar ⊆ groupSupport G x`. -/
theorem groupSupport_subset_of_dist_lt_lowerBoundKappa {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ}
    (hα : 0 < α) (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ)
    {xStar x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (objective G A b α p ψ) xStar)
    (hclose : ∀ i : Fin r, groupLpNorm G p (xStar - x) i < lowerBoundKappa G A α p ψ i) :
    groupSupport G xStar ⊆ groupSupport G x := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  intro i hiStar; rw [mem_groupSupport_iff] at hiStar ⊢
  by_contra hzero
  have hnx : groupLpNorm G p x i = 0 := (groupLpNorm_eq_zero_iff G hp_pos).mpr hzero
  have htri : groupLpNorm G p xStar i ≤ groupLpNorm G p (xStar - x) i + groupLpNorm G p x i := by
    simpa [sub_add_cancel] using groupLpNorm_add_le G hp (xStar - x) x i
  have hge := lower_bound_theory G A b hα hp ψ hψ hmin i hiStar
  linarith [hclose i]

/-- Group support inclusion corollary stated with the ambient `ℓ_p` distance
`lpNorm p (fun j ↦ (xStar - x) j) < lowerBoundKappa G A α p ψ i`. -/
theorem groupSupport_subset_of_lpNorm_sub_lt_lowerBoundKappa {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {α p : ℝ}
    (hα : 0 < α) (hp : 1 ≤ p) (ψ : ℝ → ℝ) (hψ : IsRegularizer ψ)
    {xStar x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (objective G A b α p ψ) xStar)
    (hclose : ∀ i : Fin r,
      lpNorm p (fun j : Fin n ↦ (xStar - x) j) < lowerBoundKappa G A α p ψ i) :
    groupSupport G xStar ⊆ groupSupport G x :=
  groupSupport_subset_of_dist_lt_lowerBoundKappa G A b hα hp ψ hψ hmin fun i ↦
    lt_of_le_of_lt (groupLpNorm_le_lpNorm G (lt_of_lt_of_le zero_lt_one hp) (xStar - x) i)
      (hclose i)

end RpowAndSupport

/-! ### Counterexample to the Source `p > 2` Formula (`FITS3-group.tex`, line 514) -/

section CounterexampleGtTwo

/-- The source paper's stated `p > 2` lower bound formula (`FITS3-group.tex`, line 514), which
places `(#gᵢ)^{1 - 2/p}` in the denominator rather than the numerator. -/
def sourceLowerBoundKappaGtTwo {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (α p : ℝ) (ψ : ℝ → ℝ) (i : Fin r) : ℝ :=
  regDeriv2Inv ψ (-(opNorm A ^ 2) / (α * ((G.group i).card : ℝ) ^ (1 - 2 / p)))

/-- Definitional unfolding of `sourceLowerBoundKappaGtTwo`. -/
theorem sourceLowerBoundKappaGtTwo_def {m n r : ℕ} (G : GroupPartition n r)
    (A : Matrix (Fin m) (Fin n) ℝ) (α p : ℝ) (ψ : ℝ → ℝ) (i : Fin r) :
    sourceLowerBoundKappaGtTwo G A α p ψ i =
      regDeriv2Inv ψ (-(opNorm A ^ 2) / (α * ((G.group i).card : ℝ) ^ (1 - 2 / p))) := by rfl

private lemma fin4_sum_rpow_four_ge (x : EuclideanSpace ℝ (Fin 4)) :
    (∑ j : Fin 4, x j) ^ 4 ≤ 64 * ∑ j : Fin 4, |x j| ^ (4 : ℝ) := by
  have hx : ∑ j : Fin 4, x j = x 0 + x 1 + x 2 + x 3 := by simp only [Fin.sum_univ_four]
  have hx2 : ∑ j : Fin 4, x j ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    simp only [Fin.sum_univ_four]
  have hx4 : ∑ j : Fin 4, x j ^ 4 = x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4 := by
    simp only [Fin.sum_univ_four]
  have h1 : (∑ j : Fin 4, x j) ^ 2 ≤ 4 * ∑ j : Fin 4, x j ^ 2 := by
    rw [hx, hx2]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 3),
      sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3)]
  have h2 : (∑ j : Fin 4, x j ^ 2) ^ 2 ≤ 4 * ∑ j : Fin 4, x j ^ 4 := by
    rw [hx2, hx4]
    nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), sq_nonneg (x 0 ^ 2 - x 2 ^ 2),
      sq_nonneg (x 0 ^ 2 - x 3 ^ 2), sq_nonneg (x 1 ^ 2 - x 2 ^ 2),
      sq_nonneg (x 1 ^ 2 - x 3 ^ 2), sq_nonneg (x 2 ^ 2 - x 3 ^ 2)]
  have h4 : (∑ j : Fin 4, x j) ^ 4 ≤ 64 * ∑ j : Fin 4, x j ^ 4 :=
    calc (∑ j : Fin 4, x j) ^ 4 = ((∑ j : Fin 4, x j) ^ 2) ^ 2 := by ring
      _ ≤ (4 * ∑ j : Fin 4, x j ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 16 * (∑ j : Fin 4, x j ^ 2) ^ 2 := by ring
      _ ≤ 16 * (4 * ∑ j : Fin 4, x j ^ 4) := by linarith
      _ = 64 * ∑ j : Fin 4, x j ^ 4 := by ring
  have hrpow : ∑ j : Fin 4, |x j| ^ (4 : ℝ) = ∑ j : Fin 4, x j ^ 4 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |x j| ^ 4 = (|x j| ^ 2) ^ 2 by ring, sq_abs]; ring
  rwa [hrpow]

private lemma oneDim_counterexample_min {s : ℝ} (hs_lo : (1 / 10 : ℝ) < s) (hs_hi : s < 1) :
    (1 / 2 : ℝ) * (2 * √2 * (1 / 9 : ℝ) - 43 / (36 * √2)) ^ 2 + √(1 / 9 : ℝ) ≤
      (1 / 2 : ℝ) * (2 * √2 * s - 43 / (36 * √2)) ^ 2 + √s := by
  let b0 : ℝ := 43 / (36 * √2)
  let f : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (2 * √2 * u - b0) ^ 2 + u ^ (1 / 2 : ℝ)
  let f' : ℝ → ℝ := fun u ↦ 2 * √2 * (2 * √2 * u - b0) + (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))
  let f'' : ℝ → ℝ := fun u ↦ 8 - (1 / 4 : ℝ) * u ^ (-(3 / 2 : ℝ))
  have hsqrt2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hf_hasDeriv : ∀ u ∈ Ioo (1 / 10 : ℝ) 1,
      HasDerivWithinAt f (f' u) (Ioo (1 / 10) 1) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (2 * √2 * t - b0) ^ 2)
        (2 * √2 * (2 * √2 * u - b0)) u := by
      have ha : HasDerivAt (fun t ↦ 2 * √2 * t - b0) (2 * √2) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 * √2)).sub_const b0
      convert ((ha.pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
    have h2 : HasDerivAt (fun t ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) u := by
      convert Real.hasDerivAt_rpow_const (x := u) (p := 1 / 2)
        (Or.inl (by linarith [hu.1] : u ≠ 0)) using 2; norm_num
    exact (h1.add h2).hasDerivWithinAt
  have hf'_hasDeriv : ∀ u ∈ Ioo (1 / 10 : ℝ) 1,
      HasDerivWithinAt f' (f'' u) (Ioo (1 / 10) 1) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun t ↦ 2 * √2 * (2 * √2 * t - b0)) 8 u := by
      have ha : HasDerivAt (fun t ↦ 2 * √2 * t - b0) (2 * √2) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 * √2)).sub_const b0
      convert (ha.const_mul (2 * √2)) using 1
      calc (8 : ℝ) = 4 * √2 ^ 2 := by rw [hsqrt2]; norm_num
        _ = 2 * √2 * (2 * √2) := by ring
    have h2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)))
        (-(1 / 4 : ℝ) * u ^ (-(3 / 2 : ℝ))) u := by
      convert (Real.hasDerivAt_rpow_const (x := u) (p := -(1 / 2))
        (Or.inl (by linarith [hu.1] : u ≠ 0))).const_mul (1 / 2 : ℝ) using 1
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
    convert (h1.add h2).hasDerivWithinAt using 1; ring
  have hf''_nonneg : ∀ u ∈ Ioo (1 / 10 : ℝ) 1, 0 ≤ f'' u := fun u hu ↦ by
    have hu_pos : 0 < u := by linarith [hu.1]
    have hsq_cmp : (1 / 32 : ℝ) ^ 2 < ((1 / 10 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((1 / 10 : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hpos2 : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have h32 : (1 / 32 : ℝ) < u ^ (3 / 2 : ℝ) :=
      lt_trans (by nlinarith) (Real.rpow_lt_rpow (by norm_num) hu.1 (by norm_num))
    have hinv : u ^ (-(3 / 2 : ℝ)) < 32 := by
      rw [Real.rpow_neg hu_pos.le, inv_lt_comm₀ (Real.rpow_pos_of_pos hu_pos _) (by norm_num)]
      simpa using h32
    dsimp [f'']; linarith
  have hconv : ConvexOn ℝ (Ioo (1 / 10 : ℝ) 1) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo _ _)
      (fun u hu ↦ (hf_hasDeriv u hu).continuousWithinAt)
      (by simpa only [isOpen_Ioo.interior_eq] using hf_hasDeriv)
      (by simpa only [isOpen_Ioo.interior_eq] using hf'_hasDeriv)
      (by simpa only [isOpen_Ioo.interior_eq] using hf''_nonneg)
  have hf'_zero : derivWithin f (Ioi (1 / 9 : ℝ)) (1 / 9 : ℝ) = 0 := by
    have h19 : (1 / 9 : ℝ) ∈ Ioo (1 / 10 : ℝ) 1 := by constructor <;> norm_num
    have hderiv_19 := (hf_hasDeriv (1 / 9) h19).hasDerivAt (Ioo_mem_nhds h19.1 h19.2)
    rw [hderiv_19.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
    dsimp [f', b0]
    have h9 : ((1 / 9 : ℝ)) ^ (-(1 / 2 : ℝ)) = 3 := by
      rw [Real.rpow_neg (by norm_num), one_div, show (9⁻¹ : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hsqrt2_ne : √2 ≠ 0 := by positivity
    rw [h9]
    calc 2 * √2 * (2 * √2 * (1 / 9) - 43 / (36 * √2)) + 1 / 2 * 3
        = 4 * √2 ^ 2 * (1 / 9) - 2 * √2 * (43 / (36 * √2)) + 3 / 2 := by ring
      _ = 4 * 2 * (1 / 9) - 43 / 18 + 3 / 2 := by
          rw [hsqrt2]; congr 2; field_simp [hsqrt2_ne]; ring
      _ = 0 := by norm_num
  have hle := (hconv.isMinOn_of_rightDeriv_eq_zero
    (by rw [isOpen_Ioo.interior_eq]; constructor <;> norm_num) hf'_zero) ⟨hs_lo, hs_hi⟩
  dsimp [f, b0] at hle
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hle

/-- Compiling counterexample to the source paper's stated `p > 2` lower bound formula
(`FITS3-group.tex`, line 514): constructs `m = 1 < n = 4`, `r = 1`, `G = uniform 1 4`,
`A = [1, 1, 1, 1]`, `b ≠ 0`, `α = 1`, `p = 4`, `ψ(t) = √t`, and a local minimizer `xStar` with
nonzero group `G.restrictGroup 0 xStar ≠ 0` such that
`groupLpNorm G p xStar 0 < sourceLowerBoundKappaGtTwo G A α p ψ 0` (`1 / 9 < 1 / 4`), while
`lower_bound_theory` holds with `lowerBoundKappa G A α p ψ 0 = (1 / 32) ^ (2 / 3) < 1 / 9`. -/
theorem exists_counterexample_source_lowerBound_gt_two :
    ∃ (m n r : ℕ) (G : GroupPartition n r) (A : Matrix (Fin m) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin m)) (α p : ℝ) (ψ : ℝ → ℝ)
      (xStar : EuclideanSpace ℝ (Fin n)) (i : Fin r),
      m < n ∧ A ≠ 0 ∧ b ≠ 0 ∧ 0 < α ∧ 2 < p ∧ IsRegularizer ψ ∧
      IsLocalMin (objective G A b α p ψ) xStar ∧
      G.restrictGroup i xStar ≠ 0 ∧
      groupLpNorm G p xStar i < sourceLowerBoundKappaGtTwo G A α p ψ i := by
  let G : GroupPartition 4 1 := GroupPartition.uniform 1 4 (by omega)
  let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (43 / (36 * √2))
  let α : ℝ := 1
  let p : ℝ := 4
  let ψ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
  let xStar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ : Fin 4 ↦ 1 / (9 * √2))
  have hsqrt2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < √2 := by positivity
  have hG0 : G.group 0 = Finset.univ := by
    ext j; rw [G.mem_group_iff_groupOf_eq]; simp [Fin.eq_zero]
  have hA0 : ∀ x : EuclideanSpace ℝ (Fin 4), A.toEuclideanLin x 0 = ∑ j : Fin 4, x j := fun x ↦ by
    change Matrix.toLpLin 2 2 A x 0 = ∑ j : Fin 4, x j
    rw [Matrix.toLpLin_apply]; simp [A, Matrix.mulVec, dotProduct]
  have hnorm_xStar : groupLpNorm G p xStar 0 = 1 / 9 := by
    have hpow : groupLpNorm G p xStar 0 ^ (4 : ℝ) = (1 / 9 : ℝ) ^ (4 : ℝ) := by
      rw [groupLpNorm_rpow G (by norm_num : (0 : ℝ) < 4) xStar 0, hG0]
      simp only [xStar, Fin.sum_univ_four]
      change |1 / (9 * √2)| ^ (4 : ℝ) + |1 / (9 * √2)| ^ (4 : ℝ) +
          |1 / (9 * √2)| ^ (4 : ℝ) + |1 / (9 * √2)| ^ (4 : ℝ) = (1 / 9 : ℝ) ^ (4 : ℝ)
      rw [abs_of_nonneg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast,
        show (1 / (9 * √2)) ^ 4 = 1 / (9 ^ 4 * (√2 ^ 2) ^ 2) by ring, hsqrt2]; ring
    have hrt := congr_arg (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) hpow
    rwa [← Real.rpow_mul (groupLpNorm_nonneg G p xStar 0), ← Real.rpow_mul (by norm_num),
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hrt
  refine ⟨1, 4, 1, G, A, b, α, p, ψ, xStar, 0, by omega, ?_, ?_, by norm_num [α],
    by norm_num [p], isRegularizer_rpow (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · intro h0; have h00 := congr_fun (congr_fun h0 0) 0; simp [A] at h00
  · intro h0; have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp only [b, PiLp.zero_apply, PiLp.single_apply, ite_true] at hval
    linarith [show (0 : ℝ) < 43 / (36 * √2) by positivity]
  · have h_m_xStar : (∑ j : Fin 4, xStar j) / 4 = 1 / (9 * √2) := by
      simp only [xStar, Fin.sum_univ_four]; ring
    have h_m_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 4) ↦ (∑ j : Fin 4, x j) / 4) := by
      refine Continuous.div_const ?_ 4
      simp_rw [Fin.sum_univ_four]
      exact (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).add
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).add
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)).add (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3)
    have hs_xStar : √2 * ((∑ j : Fin 4, xStar j) / 4) = 1 / 9 := by
      rw [h_m_xStar]; field_simp [hsqrt2_pos.ne']
    have h_ev_s : ∀ᶠ x in 𝓝 xStar, √2 * ((∑ j : Fin 4, x j) / 4) ∈ Ioo (1 / 10 : ℝ) 1 := by
      refine (continuous_const.mul h_m_cont).continuousAt.eventually (Ioo_mem_nhds ?_ ?_)
      · change 1 / 10 < √2 * ((∑ j : Fin 4, xStar j) / 4); rw [hs_xStar]; norm_num
      · change √2 * ((∑ j : Fin 4, xStar j) / 4) < 1; rw [hs_xStar]; norm_num
    have hAx : ∀ x : EuclideanSpace ℝ (Fin 4), ‖A.toEuclideanLin x - b‖ ^ 2 =
        (2 * √2 * (√2 * ((∑ j : Fin 4, x j) / 4)) - 43 / (36 * √2)) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, hA0 x,
        show b 0 = 43 / (36 * √2) by simp [b]]
      congr 1
      calc (∑ j : Fin 4, x j) - 43 / (36 * √2)
          = 2 * √2 ^ 2 * ((∑ j : Fin 4, x j) / 4) - 43 / (36 * √2) := by rw [hsqrt2]; ring
        _ = 2 * √2 * (√2 * ((∑ j : Fin 4, x j) / 4)) - 43 / (36 * √2) := by ring
    have hobj_xStar : objective G A b α p ψ xStar =
        (1 / 2 : ℝ) * (2 * √2 * (1 / 9 : ℝ) - 43 / (36 * √2)) ^ 2 + √(1 / 9 : ℝ) := by
      rw [objective_def, Fin.sum_univ_one, hAx xStar, hs_xStar, hnorm_xStar]
      dsimp [α, ψ]; rw [one_mul, ← Real.sqrt_eq_rpow]
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [h_ev_s] with x hx
    let s : ℝ := √2 * ((∑ j : Fin 4, x j) / 4)
    have hs_pos : 0 < s := by have hlo : (1 / 10 : ℝ) < s := hx.1; linarith
    have hs_le_norm : s ≤ groupLpNorm G p x 0 := by
      have hpow : s ^ (4 : ℝ) ≤ groupLpNorm G p x 0 ^ (4 : ℝ) := by
        rw [groupLpNorm_rpow G (by norm_num : (0 : ℝ) < 4) x 0, hG0,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hs4 : s ^ 4 = ((∑ j : Fin 4, x j) ^ 4) / 64 := by
          dsimp [s]; rw [show (√2 * ((∑ j : Fin 4, x j) / 4)) ^ 4 =
            (√2 ^ 2) ^ 2 * (∑ j : Fin 4, x j) ^ 4 / 256 by ring, hsqrt2]; ring
        rw [hs4, div_le_iff₀ (by norm_num : (0 : ℝ) < 64)]
        have hf4 := fin4_sum_rpow_four_ge x
        dsimp [p]; linarith
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hs_pos.le 4) hpow
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul hs_pos.le, ← Real.rpow_mul (groupLpNorm_nonneg G p x 0),
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hr
    have hψ_le : √s ≤ ψ (groupLpNorm G p x 0) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hs_pos.le hs_le_norm (by norm_num)
    have hobj_ge : (1 / 2 : ℝ) * (2 * √2 * s - 43 / (36 * √2)) ^ 2 + √s ≤
        objective G A b α p ψ x := by
      rw [objective_def, Fin.sum_univ_one, hAx x]; dsimp [α]; rw [one_mul]
      exact add_le_add_right hψ_le _
    exact le_trans (hobj_xStar.le.trans (oneDim_counterexample_min hx.1 hx.2)) hobj_ge
  · intro h0
    have hmem : (0 : Fin 4) ∈ G.group 0 := by rw [hG0]; exact Finset.mem_univ 0
    have hval := congr_arg (fun u : EuclideanSpace ℝ (G.group 0) ↦ u ⟨0, hmem⟩) h0
    rw [G.restrictGroup_apply] at hval; change (1 / (9 * √2) : ℝ) = 0 at hval
    linarith [show (0 : ℝ) < 1 / (9 * √2) by positivity]
  · have hcard : (G.group 0).card = 4 := by rw [hG0, Finset.card_univ, Fintype.card_fin]
    have hcard_rpow : ((G.group 0).card : ℝ) ^ (1 - 2 / p) = 2 := by
      rw [hcard]; dsimp [p]
      rw [show (1 : ℝ) - 2 / 4 = 1 / 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
    have hopNorm : opNorm A = 2 := by
      have hle : opNorm A ≤ 2 := by
        rw [opNorm_def, ContinuousLinearMap.opNorm_le_iff (by norm_num)]
        intro x
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        have hx0 := hA0 x; rw [Fin.sum_univ_four] at hx0
        change (A.toEuclideanLin x 0) ^ 2 ≤ (2 * ‖x‖) ^ 2
        rw [hx0, mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
        nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 0 - x 3),
          sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3), sq_nonneg (x 2 - x 3)]
      have hge : 2 ≤ opNorm A := by
        let e : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))
        have he_norm : ‖e‖ = 2 := by
          rw [EuclideanSpace.norm_eq]; simp [e, show (4 : ℝ) = 2 ^ 2 by norm_num]
        have hAe_norm : ‖A.toEuclideanLin e‖ = 4 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
          have he0 := hA0 e; simp only [e, Fin.sum_univ_four] at he0
          rw [Real.norm_eq_abs, sq_abs, he0, show (1 + 1 + 1 + 1 : ℝ) ^ 2 = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        have hbound := norm_toEuclideanLin_le A e
        rw [he_norm, hAe_norm] at hbound; linarith
      linarith
    have hsrc : sourceLowerBoundKappaGtTwo G A α p ψ 0 = 1 / 4 := by
      rw [sourceLowerBoundKappaGtTwo_def, hopNorm, hcard_rpow]
      dsimp [α, ψ]; rw [show -((2 : ℝ) ^ 2) / (1 * 2) = -(2 : ℝ) by norm_num,
        regDeriv2Inv_rpow_neg (q := 1 / 2) (c := 2) (by norm_num) (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) * (1 - 1 / 2) / 2 = (1 / 2 : ℝ) ^ 3 by norm_num,
        show (1 : ℝ) / (2 - 1 / 2) = 2 / 3 by norm_num,
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hnorm_xStar, hsrc]; norm_num

end CounterexampleGtTwo

end Papers.arxiv_2501_04491
