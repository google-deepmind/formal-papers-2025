module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Huber, "Convergence of Ray- and
   Pixel-Driven Discretization Frameworks in the Strong Operator Topology", arXiv:2503.03069,
   https://arxiv.org/abs/2503.03069v1, DOI: https://doi.org/10.3934/ipi.2026007. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03069.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Intersection Length, Exactness on Pixel Spans, and Ray-Driven Weight Sums

This module establishes the geometric and analytic properties of the ray-driven discretization
weights under standard Lean axioms: closed-form Hausdorff intersection length on pixel squares,
pointwise and almost-everywhere identities for `radonFn` on `pixelBasis` and `pixelProjection`,
active horizontal pixel count bounds, and spatial/detector ray-driven weight sums.

## Main declarations

- **Intersection length and pixel basis**: `hausdorffMeasure_radonLine_inter_pixelSquare_lt_top`,
  `hausdorffMeasure_radonLine_inter_frontier_pixelSquare_lt_top`,
  `rayWeight_eq_intersection_length`, `LimitedAngleGrid.rayWeight_eq_intersection_length`,
  `integrableOn_pixelBasis_radonLine`, `radonFn_pixelBasis_eq`,
  `radonFn_pixelBasis_ae_eq_indicator`.
- **Exactness on pixel projections**: `radonFn_pixelProjection_eq`,
  `rayRadonCubeFn_eq_on_sinogramCell`, `rayRadonCubeFn_eq_radonFn_pixelProjection`,
  `rayRadonFn_eq_on_sinogramCell`, `rayRadonFn_eq_radonFn_pixelProjection`,
  `sparseRayRadonFn_eq_radonFn_pixelProjection`.
- **Active pixel count and weight sums**: `card_activeForwardPixels_rayWeight_le_two`,
  `sum_rayWeight_pixelCenter_le`, `integral_rayWeight`, `sum_rayWeight_detectorCenter_mem_Icc`,
  `sum_rayWeight_detectorCenter_mem_Icc_general`.

## Source correspondence

From `balanced_resolutions.tex`:
`\label{Lemma_weight_as_intersection_length}`, `\label{equ_lemma_intersectionlength}`,
`\label{remark_using_hausdorff_ae}`, `\label{Lemma_weight_length}`, `\label{equ_lemma_exact_on_U}`,
`\label{section_numerics}`, `\label{Lemma_sums_weights}`, `\label{equ_lemma_ray_sum_x}`,
`\label{equ_lemma_ray_sum_p}`.
-/

public section

namespace Papers.arxiv_2503_03069

open MeasureTheory InnerProductSpace Real Function
open scoped ENNReal NNReal

section CenteredSquareIntersection

private lemma rayWeight_of_lt_rayLowerS {δx φ t : ℝ} (h : |t| < rayLowerS δx φ) :
    rayWeight δx φ t = (1 / δx) * rayKappa φ := by
  classical rw [rayWeight_apply]; dsimp only; rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

private lemma rayWeight_of_mem_Ico {δx φ t : ℝ} (h1 : rayLowerS δx φ ≤ |t|)
    (h2 : |t| < rayUpperS δx φ) :
    rayWeight δx φ t = (1 / δx) * ((rayUpperS δx φ - |t|) / (δx * |Real.cos φ * Real.sin φ|)) := by
  classical rw [rayWeight_apply]; split_ifs <;> linarith

private lemma rayWeight_of_isHalfPiMultiple_eq {δx φ t : ℝ} (hδ : 0 ≤ δx)
    (hφ : isHalfPiMultiple φ) (ht : |t| = rayUpperS δx φ) :
    rayWeight δx φ t = (1 / δx) * (1 / 2) := by
  have hle := (rayLowerS_le_rayUpperS hδ φ).2.1
  classical rw [rayWeight_apply]; split_ifs with c1 c2 c3
  · linarith
  · linarith
  · rfl
  · exact absurd ⟨hφ, ht⟩ c3

private lemma isHalfPiMultiple_cases {φ : ℝ} (hφ : isHalfPiMultiple φ) :
    (Real.cos φ = 0 ∧ |Real.sin φ| = 1) ∨ (Real.sin φ = 0 ∧ |Real.cos φ| = 1) := by
  have hsq := Real.cos_sq_add_sin_sq φ
  rcases (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).mp hφ with hc | hs
  · exact Or.inl ⟨hc, (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [hc] at hsq; simpa [sq_abs] using hsq)⟩
  · exact Or.inr ⟨hs, (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      (by rw [hs] at hsq; simpa [sq_abs] using hsq)⟩

private lemma rayUpperS_of_isHalfPiMultiple {δx φ : ℝ} (hφ : isHalfPiMultiple φ) :
    rayUpperS δx φ = δx / 2 := by
  rw [rayUpperS_def]; rcases isHalfPiMultiple_cases hφ with ⟨hc, hs⟩ | ⟨hs, hc⟩ <;> simp [hc, hs]

private lemma rayLowerS_of_isHalfPiMultiple {δx φ : ℝ} (hφ : isHalfPiMultiple φ) :
    rayLowerS δx φ = δx / 2 := by
  have hsum := rayUpperS_add_rayLowerS δx φ
  have hkap := rayKappa_of_isHalfPiMultiple hφ
  rw [rayKappa_def, inv_eq_one] at hkap
  rw [hkap, mul_one, rayUpperS_of_isHalfPiMultiple hφ] at hsum; linarith

private def centeredSquare (δx : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z.ofLp 0 ∈ Set.Icc (-(δx / 2)) (δx / 2) ∧ z.ofLp 1 ∈ Set.Icc (-(δx / 2)) (δx / 2)}

private noncomputable def planeHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun x := (x.ofLp 0, x.ofLp 1)
  invFun p := WithLp.toLp 2 fun | 0 => p.1 | 1 => p.2
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i; exacts [continuous_fst, continuous_snd]

private lemma frontier_centeredSquare {δx : ℝ} (hδ : 0 < δx) :
    frontier (centeredSquare δx) =
      {z : EuclideanSpace ℝ (Fin 2) |
        (z.ofLp 0 ∈ Set.Icc (-(δx / 2)) (δx / 2) ∧ z.ofLp 1 ∈ ({-(δx / 2), δx / 2} : Set ℝ)) ∨
        (z.ofLp 0 ∈ ({-(δx / 2), δx / 2} : Set ℝ) ∧ z.ofLp 1 ∈ Set.Icc (-(δx / 2)) (δx / 2))} := by
  have hpre : centeredSquare δx =
      planeHomeo ⁻¹' (Set.Icc (-(δx / 2)) (δx / 2) ×ˢ Set.Icc (-(δx / 2)) (δx / 2)) := by
    ext z; simp only [centeredSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod]
    change _ ↔ (z.ofLp 0 ∈ _ ∧ z.ofLp 1 ∈ _); tauto
  rw [hpre, ← planeHomeo.preimage_frontier, frontier_prod_eq, closure_Icc,
    frontier_Icc (by linarith : -(δx / 2) ≤ δx / 2)]
  ext z; simp [planeHomeo]

private lemma mem_pair_neg_half_iff {δx x : ℝ} (hδ : 0 < δx) :
    x ∈ ({-(δx / 2), δx / 2} : Set ℝ) ↔ |x| = δx / 2 := by
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, abs_eq (by positivity), or_comm]

private lemma axis_volume_centeredSquare {δx φ s : ℝ} (hδ : 0 < δx) (hφ : isHalfPiMultiple φ) :
    volume {t : ℝ | radonLineParam φ s t ∈ centeredSquare δx} =
        (if |s| ≤ δx / 2 then ENNReal.ofReal δx else 0) ∧
      volume {t : ℝ | radonLineParam φ s t ∈ frontier (centeredSquare δx)} =
        (if |s| = δx / 2 then ENNReal.ofReal δx else 0) := by
  have h1 : {t : ℝ | radonLineParam φ s t ∈ centeredSquare δx} =
      if |s| ≤ δx / 2 then Set.Icc (-(δx / 2)) (δx / 2) else ∅ := by
    ext t; simp only [Set.mem_ofPred_eq, centeredSquare, radonLineParam_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, radonDir_ofLp_zero, radonDir_ofLp_one, radonPerp_ofLp_zero,
      radonPerp_ofLp_one, Set.mem_Icc, ← abs_le]
    have hiff : (|s * Real.cos φ + t * -Real.sin φ| ≤ δx / 2 ∧
        |s * Real.sin φ + t * Real.cos φ| ≤ δx / 2) ↔ (|s| ≤ δx / 2 ∧ |t| ≤ δx / 2) := by
      rcases isHalfPiMultiple_cases hφ with ⟨hc, hs⟩ | ⟨hs, hc⟩
      · simp only [hc, hs, mul_zero, add_zero, zero_add, mul_neg, abs_neg, abs_mul, mul_one]; tauto
      · simp only [hc, hs, mul_zero, add_zero, zero_add, neg_zero, abs_mul, mul_one]
    rw [hiff]; split_ifs with hs_le
    · rw [Set.mem_Icc, ← abs_le]
      exact ⟨fun h ↦ h.2, fun ht ↦ ⟨hs_le, ht⟩⟩
    · simp [hs_le]
  have h2 : {t : ℝ | radonLineParam φ s t ∈ frontier (centeredSquare δx)} =
      if |s| < δx / 2 then {-(δx / 2), δx / 2}
      else if |s| = δx / 2 then Set.Icc (-(δx / 2)) (δx / 2) else ∅ := by
    ext t; rw [Set.mem_ofPred_eq, frontier_centeredSquare hδ, Set.mem_ofPred_eq]
    simp only [mem_pair_neg_half_iff hδ, Set.mem_Icc, ← abs_le, radonLineParam_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, radonDir_ofLp_zero, radonDir_ofLp_one,
      radonPerp_ofLp_zero, radonPerp_ofLp_one]
    have hiff : ((|s * Real.cos φ + t * -Real.sin φ| ≤ δx / 2 ∧
          |s * Real.sin φ + t * Real.cos φ| = δx / 2) ∨
        (|s * Real.cos φ + t * -Real.sin φ| = δx / 2 ∧
          |s * Real.sin φ + t * Real.cos φ| ≤ δx / 2)) ↔
        ((|s| ≤ δx / 2 ∧ |t| = δx / 2) ∨ (|s| = δx / 2 ∧ |t| ≤ δx / 2)) := by
      rcases isHalfPiMultiple_cases hφ with ⟨hc, hs⟩ | ⟨hs, hc⟩
      · simp only [hc, hs, mul_zero, add_zero, zero_add, mul_neg, abs_neg, abs_mul, mul_one]; tauto
      · simp only [hc, hs, mul_zero, add_zero, zero_add, neg_zero, abs_mul, mul_one]
    rw [hiff]; split_ifs with hlt heq
    · rw [mem_pair_neg_half_iff hδ]
      exact ⟨fun h ↦ h.elim (fun a ↦ a.2) (fun b ↦ absurd b.1 hlt.ne), fun ht ↦ Or.inl ⟨hlt.le, ht⟩⟩
    · rw [Set.mem_Icc, ← abs_le]
      exact ⟨fun h ↦ h.elim (fun a ↦ a.2.le) (fun b ↦ b.2), fun ht ↦ Or.inr ⟨heq, ht⟩⟩
    · simp only [Set.mem_empty_iff_false, iff_false, not_or, not_and]
      have hgt : δx / 2 < |s| := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      exact ⟨fun hle _ ↦ not_le_of_gt hgt hle, fun heq' _ ↦ heq heq'⟩
  rw [h1, h2]
  refine ⟨by split_ifs <;> simp [Real.volume_Icc, show δx / 2 - -(δx / 2) = δx by ring], ?_⟩
  by_cases hlt : |s| < δx / 2
  · rw [ite_eq_left hlt, ite_eq_right hlt.ne]
    exact (Set.toFinite _).measure_zero volume
  · rw [ite_eq_right hlt]
    split_ifs <;> simp [Real.volume_Icc, show δx / 2 - -(δx / 2) = δx by ring]

private lemma nonaxis_frontier_centeredSquare_null {δx φ s : ℝ} (hδ : 0 < δx)
    (hφ : ¬ isHalfPiMultiple φ) :
    volume {t : ℝ | radonLineParam φ s t ∈ frontier (centeredSquare δx)} = 0 := by
  have hcs := (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).not.mp hφ
  push Not at hcs; rcases hcs with ⟨hc, hs⟩
  let F : Set ℝ := {(s * Real.cos φ + δx / 2) / Real.sin φ,
    (s * Real.cos φ - δx / 2) / Real.sin φ, (-(δx / 2) - s * Real.sin φ) / Real.cos φ,
    (δx / 2 - s * Real.sin φ) / Real.cos φ}
  refine measure_mono_null (fun t ht ↦ ?_) ((Set.toFinite F).measure_zero volume)
  rw [Set.mem_ofPred_eq, frontier_centeredSquare hδ, Set.mem_ofPred_eq] at ht
  simp only [radonLineParam_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    radonDir_ofLp_zero, radonDir_ofLp_one, radonPerp_ofLp_zero, radonPerp_ofLp_one,
    Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases ht with ⟨_, h1 | h1⟩ | ⟨h0 | h0, _⟩
  · exact Or.inr (Or.inr (Or.inl (eq_div_of_mul_eq hc (by linarith))))
  · exact Or.inr (Or.inr (Or.inr (eq_div_of_mul_eq hc (by linarith))))
  · exact Or.inl (eq_div_of_mul_eq hs (by linarith))
  · exact Or.inr (Or.inl (eq_div_of_mul_eq hs (by linarith)))

private lemma min_add_sub_max_sub (c₀ c₁ r₀ r₁ : ℝ) :
    min (c₀ + r₀) (c₁ + r₁) - max (c₀ - r₀) (c₁ - r₁) = (r₀ + r₁) - max |c₀ - c₁| |r₀ - r₁| := by
  rcases le_total (c₀ + r₀) (c₁ + r₁) with h1 | h1 <;>
    rcases le_total (c₀ - r₀) (c₁ - r₁) with h2 | h2
  · rw [min_eq_left h1, max_eq_right h2, abs_of_nonpos (by linarith [abs_nonneg (r₀ - r₁)]),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
  · rw [min_eq_left h1, max_eq_left h2, abs_of_nonpos (by linarith : r₀ - r₁ ≤ 0),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
  · rw [min_eq_right h1, max_eq_right h2, abs_of_nonneg (by linarith : 0 ≤ r₀ - r₁),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
  · rw [min_eq_right h1, max_eq_left h2, abs_of_nonneg (by linarith [abs_nonneg (r₀ - r₁)]),
      max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring

private lemma nonaxis_preimage_centeredSquare {δx φ s : ℝ} (hφ : ¬ isHalfPiMultiple φ) :
    let c₀ := s * Real.cos φ / Real.sin φ; let r₀ := δx / (2 * |Real.sin φ|)
    let c₁ := -(s * Real.sin φ / Real.cos φ); let r₁ := δx / (2 * |Real.cos φ|)
    {t : ℝ | radonLineParam φ s t ∈ centeredSquare δx} =
      Set.Icc (max (c₀ - r₀) (c₁ - r₁)) (min (c₀ + r₀) (c₁ + r₁)) := by
  have hcs := (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).not.mp hφ
  push Not at hcs; rcases hcs with ⟨hc, hs⟩
  intro c₀ r₀ c₁ r₁; rw [← Set.Icc_inter_Icc]; ext t
  simp only [Set.mem_ofPred_eq, centeredSquare, radonLineParam_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, radonDir_ofLp_zero, radonDir_ofLp_one, radonPerp_ofLp_zero,
    radonPerp_ofLp_one, Set.mem_inter_iff, Set.mem_Icc]
  have h0 : (-(δx / 2) ≤ s * Real.cos φ + t * -Real.sin φ ∧
      s * Real.cos φ + t * -Real.sin φ ≤ δx / 2) ↔ c₀ - r₀ ≤ t ∧ t ≤ c₀ + r₀ := by
    rw [← abs_le, show s * Real.cos φ + t * -Real.sin φ = -(t - c₀) * Real.sin φ by
        simp [c₀]; field_simp; ring,
      abs_mul, abs_neg, ← le_div_iff₀ (abs_pos.mpr hs),
      show (δx / 2) / |Real.sin φ| = r₀ by simp [r₀]; ring, abs_le]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h1 : (-(δx / 2) ≤ s * Real.sin φ + t * Real.cos φ ∧
      s * Real.sin φ + t * Real.cos φ ≤ δx / 2) ↔ c₁ - r₁ ≤ t ∧ t ≤ c₁ + r₁ := by
    rw [← abs_le, show s * Real.sin φ + t * Real.cos φ = (t - c₁) * Real.cos φ by
        simp [c₁]; field_simp; ring,
      abs_mul, ← le_div_iff₀ (abs_pos.mpr hc),
      show (δx / 2) / |Real.cos φ| = r₁ by simp [r₁]; ring, abs_le]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  exact and_congr h0 h1

private lemma centeredSquare_lt_top {δx : ℝ} (hδ : 0 < δx) (φ s : ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (radonLine φ s ∩ centeredSquare δx) < ⊤ ∧
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ frontier (centeredSquare δx)) < ⊤ := by
  rw [hausdorffMeasure_radonLine_inter, hausdorffMeasure_radonLine_inter]
  by_cases hφ : isHalfPiMultiple φ
  · rw [(axis_volume_centeredSquare hδ hφ).1, (axis_volume_centeredSquare hδ hφ).2]
    exact ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩
  · rw [nonaxis_preimage_centeredSquare hφ, nonaxis_frontier_centeredSquare_null hδ hφ,
      Real.volume_Icc]
    exact ⟨ENNReal.ofReal_lt_top, ENNReal.zero_lt_top⟩

private lemma rayWeight_eq_centeredSquare_length {δx : ℝ} (hδ : 0 < δx) (φ s : ℝ) :
    δx ^ 2 * rayWeight δx φ s =
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ centeredSquare δx)).toReal -
      (1 / 2) * ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ frontier (centeredSquare δx))).toReal := by
  rw [hausdorffMeasure_radonLine_inter, hausdorffMeasure_radonLine_inter]
  by_cases hφ : isHalfPiMultiple φ
  · have hup := rayUpperS_of_isHalfPiMultiple (δx := δx) hφ
    have hlow := rayLowerS_of_isHalfPiMultiple (δx := δx) hφ
    rw [(axis_volume_centeredSquare hδ hφ).1, (axis_volume_centeredSquare hδ hφ).2]
    rcases lt_trichotomy |s| (δx / 2) with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne, ENNReal.toReal_ofReal hδ.le,
        ENNReal.toReal_zero, rayWeight_of_lt_rayLowerS (hlow.symm ▸ hlt),
        rayKappa_of_isHalfPiMultiple hφ]; field_simp; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq.le h, ite_eq_left_iff.mpr fun h ↦ absurd heq h,
        ENNReal.toReal_ofReal hδ.le, rayWeight_of_isHalfPiMultiple_eq hδ.le hφ (hup.symm ▸ heq)]
      field_simp; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt),
        ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne', ENNReal.toReal_zero,
        rayWeight_eq_zero_of_gt_rayUpperS hδ φ s (hup.symm ▸ hgt)]; ring
  · rw [nonaxis_preimage_centeredSquare hφ, nonaxis_frontier_centeredSquare_null hδ hφ,
      ENNReal.toReal_zero, mul_zero, sub_zero, Real.volume_Icc, min_add_sub_max_sub]
    have hcs := (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).not.mp hφ
    push Not at hcs; rcases hcs with ⟨hc, hs⟩
    have hca : 0 < |Real.cos φ| := abs_pos.mpr hc; have hsa : 0 < |Real.sin φ| := abs_pos.mpr hs
    let P := |Real.cos φ * Real.sin φ|
    have hP : 0 < P := abs_pos.mpr (mul_ne_zero hc hs)
    have hP_eq : P = |Real.cos φ| * |Real.sin φ| := abs_mul _ _
    have hc_diff : |s * Real.cos φ / Real.sin φ - -(s * Real.sin φ / Real.cos φ)| = |s| / P := by
      rw [show s * Real.cos φ / Real.sin φ - -(s * Real.sin φ / Real.cos φ) =
          s * (Real.cos φ ^ 2 + Real.sin φ ^ 2) / (Real.cos φ * Real.sin φ) by field_simp; ring,
        Real.cos_sq_add_sin_sq, mul_one, abs_div]
    have hr_sum : δx / (2 * |Real.sin φ|) + δx / (2 * |Real.cos φ|) = rayUpperS δx φ / P := by
      rw [rayUpperS_def, hP_eq]; field_simp
    have hr_diff : |δx / (2 * |Real.sin φ|) - δx / (2 * |Real.cos φ|)| = rayLowerS δx φ / P := by
      rw [show δx / (2 * |Real.sin φ|) - δx / (2 * |Real.cos φ|) =
          ((δx / 2) * (|Real.cos φ| - |Real.sin φ|)) / P by rw [hP_eq]; field_simp,
        abs_div, abs_mul, abs_of_pos (by positivity : 0 < δx / 2), abs_of_pos hP, rayLowerS_def]
    have hmax_div : max (|s| / P) (rayLowerS δx φ / P) = max |s| (rayLowerS δx φ) / P := by
      rcases le_total |s| (rayLowerS δx φ) with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hP.le)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hP.le)]
    rw [hc_diff, hr_sum, hr_diff, hmax_div, ← sub_div]
    by_cases h1 : |s| < rayLowerS δx φ
    · rw [max_eq_right h1.le, rayUpperS_sub_rayLowerS, rayWeight_of_lt_rayLowerS h1,
        ENNReal.toReal_ofReal (by positivity), rayKappa_def, hP_eq]
      rcases le_total |Real.cos φ| |Real.sin φ| with hm | hm
      · rw [min_eq_left hm, max_eq_right hm]; field_simp
      · rw [min_eq_right hm, max_eq_left hm]; field_simp
    · by_cases h2 : |s| < rayUpperS δx φ
      · rw [max_eq_left (not_lt.mp h1), rayWeight_of_mem_Ico (not_lt.mp h1) h2,
          ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr h2.le) hP.le)]
        simp only [P]; field_simp
      · have hge : rayUpperS δx φ ≤ |s| := not_lt.mp h2
        rw [max_eq_left (not_lt.mp h1),
          ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hP.le),
          ENNReal.toReal_zero,
          rayWeight_eq_zero_of_ge_rayUpperS_of_not_isHalfPiMultiple hδ hφ s hge, mul_zero]

end CenteredSquareIntersection

section PixelSquareIntersection

private lemma translate_pixelSquare_eq (nx : ℕ) (i j : Fin nx) :
    (pixelCenter nx i j + ·) '' centeredSquare (gridStep nx) = pixelSquare nx i j := by
  ext x; simp only [Set.mem_image, centeredSquare, Set.mem_ofPred_eq, mem_pixelSquare_iff]
  refine ⟨?_, fun ⟨h0, h1⟩ ↦ ⟨x - pixelCenter nx i j, ?_, add_sub_cancel _ _⟩⟩
  · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
    simp only [PiLp.add_apply, pixelCenter_ofLp_zero, pixelCenter_ofLp_one,
      Set.mem_Icc] at hz0 hz1 ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [PiLp.sub_apply, pixelCenter_ofLp_zero, pixelCenter_ofLp_one, Set.mem_Icc] at h0 h1 ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma hausdorffMeasure_radonLine_inter_pixelSquare_eq (nx : ℕ) (i j : Fin nx) (φ s : ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (radonLine φ s ∩ pixelSquare nx i j) =
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ (s - ⟪pixelCenter nx i j, radonDir φ⟫_ℝ) ∩ centeredSquare (gridStep nx)) ∧
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ frontier (pixelSquare nx i j)) =
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ (s - ⟪pixelCenter nx i j, radonDir φ⟫_ℝ) ∩
          frontier (centeredSquare (gridStep nx))) := by
  let c := pixelCenter nx i j
  have hiso : Isometry (c + ·) := Isometry.of_dist_eq fun x y ↦ dist_add_left c x y
  have hinj : Function.Injective (c + ·) := add_right_injective c
  have hline : (c + ·) '' radonLine φ (s - ⟪c, radonDir φ⟫_ℝ) = radonLine φ s := by
    ext x; simp only [Set.mem_image, mem_radonLine_iff]
    refine ⟨?_, fun hx ↦ ⟨x - c, by rw [inner_sub_left, hx], add_sub_cancel _ _⟩⟩
    rintro ⟨z, hz, rfl⟩; rw [inner_add_left, hz]; ring
  have hfr : (c + ·) '' frontier (centeredSquare (gridStep nx)) = frontier (pixelSquare nx i j) :=
    translate_pixelSquare_eq nx i j ▸ (Homeomorph.addLeft c).image_frontier _
  exact ⟨by rw [← hline, ← translate_pixelSquare_eq nx i j, ← Set.image_inter hinj,
      hiso.hausdorffMeasure_image (Or.inl zero_le_one)],
    by rw [← hline, ← hfr, ← Set.image_inter hinj,
      hiso.hausdorffMeasure_image (Or.inl zero_le_one)]⟩

/-- Finiteness of the $1$-dimensional Hausdorff measure of $L_{\phi, s} \cap X_{ij}$. -/
theorem hausdorffMeasure_radonLine_inter_pixelSquare_lt_top {nx : ℕ} (hnx : 0 < nx)
    (i j : Fin nx) (φ s : ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (radonLine φ s ∩ pixelSquare nx i j) < ⊤ :=
  (hausdorffMeasure_radonLine_inter_pixelSquare_eq nx i j φ s).1 ▸
    (centeredSquare_lt_top (gridStep_pos hnx) φ _).1

/-- Finiteness of the $1$-dimensional Hausdorff measure of $L_{\phi, s} \cap \partial X_{ij}$. -/
theorem hausdorffMeasure_radonLine_inter_frontier_pixelSquare_lt_top {nx : ℕ} (hnx : 0 < nx)
    (i j : Fin nx) (φ s : ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
      (radonLine φ s ∩ frontier (pixelSquare nx i j)) < ⊤ :=
  (hausdorffMeasure_radonLine_inter_pixelSquare_eq nx i j φ s).2 ▸
    (centeredSquare_lt_top (gridStep_pos hnx) φ _).2

/-- Closed-form identity expressing $\delta_x^2 \omega^{\mathrm{rd}}_{\delta_x}(\phi, x_{ij}\cdot
\vartheta_\phi - s)$ as the intersection length $\mathcal{H}^1(L_{\phi, s} \cap X_{ij}) -
\frac{1}{2} \mathcal{H}^1(L_{\phi, s} \cap \partial X_{ij})$. -/
theorem rayWeight_eq_intersection_length {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) (φ s : ℝ) :
    gridStep nx ^ 2 * rayWeight (gridStep nx) φ (⟪pixelCenter nx i j, radonDir φ⟫_ℝ - s) =
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ pixelSquare nx i j)).toReal -
      (1 / 2) * ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ frontier (pixelSquare nx i j))).toReal := by
  rw [show ⟪pixelCenter nx i j, radonDir φ⟫_ℝ - s = -(s - ⟪pixelCenter nx i j, radonDir φ⟫_ℝ) by
      ring, rayWeight_neg, (hausdorffMeasure_radonLine_inter_pixelSquare_eq nx i j φ s).1,
    (hausdorffMeasure_radonLine_inter_pixelSquare_eq nx i j φ s).2]
  exact rayWeight_eq_centeredSquare_length (gridStep_pos hnx) φ _

/-- Grid specialization of `rayWeight_eq_intersection_length` for `G : LimitedAngleGrid a b`. -/
theorem LimitedAngleGrid.rayWeight_eq_intersection_length {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (φ s : ℝ) :
    G.deltaX ^ 2 * rayWeight G.deltaX φ (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - s) =
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ pixelSquare G.nx i j)).toReal -
      (1 / 2) * ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2)))
        (radonLine φ s ∩ frontier (pixelSquare G.nx i j))).toReal :=
  LimitedAngleGrid.deltaX_def G ▸
    Papers.arxiv_2503_03069.rayWeight_eq_intersection_length G.nx_pos i j φ s

private lemma integrable_indicator_radonLine {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) {φ s : ℝ}
    (hfin : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (radonLine φ s ∩ S) < ⊤) :
    Integrable (Set.indicator S (1 : EuclideanSpace ℝ (Fin 2) → ℝ))
      ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (radonLine φ s)) := by
  change Integrable (Set.indicator S (fun _ ↦ (1 : ℝ))) _
  refine (integrable_indicator_iff hS).mpr (integrableOn_const (hs := ?_))
  rw [Measure.restrict_apply hS, Set.inter_comm]; exact hfin.ne

/-- Integrability of the spatial pixel basis function $u_{ij}$ along every Radon line $L_{\phi, s}$
with respect to $1$-dimensional Hausdorff measure. -/
theorem integrableOn_pixelBasis_radonLine {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) (φ s : ℝ) :
    IntegrableOn (pixelBasis nx i j) (radonLine φ s)
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) := by
  rw [IntegrableOn, pixelBasis_def]
  exact (integrable_indicator_radonLine (measurableSet_pixelSquare nx i j)
    (hausdorffMeasure_radonLine_inter_pixelSquare_lt_top hnx i j φ s)).sub
    ((integrable_indicator_radonLine isClosed_frontier.measurableSet
      (hausdorffMeasure_radonLine_inter_frontier_pixelSquare_lt_top hnx i j φ s)).smul (1 / 2 : ℝ))

/-- Pointwise evaluation of the continuous Radon transform on $u_{ij}$. -/
theorem radonFn_pixelBasis_eq {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) (φ s : ℝ) :
    radonFn (pixelBasis nx i j) φ s =
      gridStep nx ^ 2 * rayWeight (gridStep nx) φ (⟪pixelCenter nx i j, radonDir φ⟫_ℝ - s) := by
  have h1 := integrable_indicator_radonLine (measurableSet_pixelSquare nx i j)
    (hausdorffMeasure_radonLine_inter_pixelSquare_lt_top hnx i j φ s)
  have h2 := integrable_indicator_radonLine isClosed_frontier.measurableSet
    (hausdorffMeasure_radonLine_inter_frontier_pixelSquare_lt_top hnx i j φ s)
  rw [radonFn_apply, pixelBasis_def, Pi.sub_def, integral_sub h1 (h2.smul (1 / 2 : ℝ)),
    Pi.smul_def, integral_smul, smul_eq_mul]
  change (∫ x in radonLine φ s, Set.indicator (pixelSquare nx i j) (fun _ ↦ (1 : ℝ)) x ∂μH[1]) -
    (1 / 2) * (∫ x in radonLine φ s,
      Set.indicator (frontier (pixelSquare nx i j)) (fun _ ↦ (1 : ℝ)) x ∂μH[1]) = _
  rw [integral_indicator (measurableSet_pixelSquare nx i j),
    integral_indicator isClosed_frontier.measurableSet, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, Measure.real_def, Measure.real_def,
    Measure.restrict_apply (measurableSet_pixelSquare nx i j),
    Measure.restrict_apply isClosed_frontier.measurableSet, Set.inter_comm (pixelSquare nx i j),
    Set.inter_comm (frontier (pixelSquare nx i j)),
    ← rayWeight_eq_intersection_length hnx i j φ s]

/-- Almost-everywhere agreement $\mathcal{R} u_{ij} = \mathcal{R} \chi_{X_{ij}}$ on
$\mathbb{R} \times \mathbb{R}$ (since non-axis-aligned lines meet $\partial X_{ij}$ in a
$\mathcal{H}^1$-null set). -/
theorem radonFn_pixelBasis_ae_eq_indicator {nx : ℕ} (hnx : 0 < nx) (i j : Fin nx) :
    (fun ps : ℝ × ℝ ↦ radonFn (pixelBasis nx i j) ps.1 ps.2) =ᵐ[volume]
      (fun ps : ℝ × ℝ ↦ radonFn (Set.indicator (pixelSquare nx i j) 1) ps.1 ps.2) := by
  have hae : ∀ᵐ ps : ℝ × ℝ ∂volume, ¬ isHalfPiMultiple ps.1 := by
    rw [ae_iff]
    refine measure_mono_null (t := (Set.range fun k : ℤ ↦ (k : ℝ) * (Real.pi / 2)) ×ˢ Set.univ)
      (fun ⟨φ, s⟩ h ↦ ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_not, isHalfPiMultiple_iff] at h
      rcases h with ⟨k, hk⟩; exact ⟨⟨k, hk.symm⟩, trivial⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod,
        (Set.countable_range _).measure_zero volume, zero_mul]
  filter_upwards [hae] with ⟨φ, s⟩ hφ
  rw [radonFn_apply, radonFn_apply]; refine integral_congr_ae ?_
  have hfr_zero : ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (radonLine φ s))
      (frontier (pixelSquare nx i j)) = 0 := by
    rw [Measure.restrict_apply isClosed_frontier.measurableSet, Set.inter_comm,
      (hausdorffMeasure_radonLine_inter_pixelSquare_eq nx i j φ s).2,
      hausdorffMeasure_radonLine_inter]
    exact nonaxis_frontier_centeredSquare_null (gridStep_pos hnx) hφ
  have hae_line : ∀ᵐ x ∂((μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (radonLine φ s)),
      x ∉ frontier (pixelSquare nx i j) := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hfr_zero
  filter_upwards [hae_line] with x hx; simp [pixelBasis_apply, Set.indicator_of_notMem hx]

end PixelSquareIntersection

section ExactnessOnPixelProjection

/-- Pointwise evaluation of the continuous Radon transform on the piecewise-constant pixel
projection $f_\delta = \mathrm{pixelProjection}\;N_x\;f$. -/
theorem radonFn_pixelProjection_eq {nx : ℕ} (hnx : 0 < nx)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ s : ℝ) :
    radonFn (pixelProjection nx f) φ s =
      ∑ i : Fin nx, ∑ j : Fin nx,
        rayWeight (gridStep nx) φ (⟪pixelCenter nx i j, radonDir φ⟫_ℝ - s) *
          ∫ y in pixelSquare nx i j, f y := by
  have hδ_ne : gridStep nx ≠ 0 := (gridStep_pos hnx).ne'
  have hint : ∀ i j : Fin nx,
      Integrable (fun x ↦ ((1 / gridStep nx ^ 2) * ∫ y in pixelSquare nx i j, f y) *
        pixelBasis nx i j x)
        ((μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (radonLine φ s)) := fun i j ↦
    (integrableOn_pixelBasis_radonLine hnx i j φ s).integrable.const_mul _
  rw [radonFn_apply]; simp only [pixelProjection_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← radonFn_apply, radonFn_pixelBasis_eq hnx i j φ s]; field_simp

private lemma convRadonCubeFn_eq_on_sinogramCell {a b : ℝ} (G : LimitedAngleGrid a b)
    (ω : ℝ → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {p : Fin G.ns}
    {φ s : ℝ} (hmem : (φ, s) ∈ G.sinogramCell q p) :
    convRadonCubeFn G ω f (φ, s) =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx,
        ω (G.phi q) (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
          ∫ x in pixelSquare G.nx i j, f x := by
  rw [convRadonCubeFn_apply]
  have hterm : ∀ (q' : Fin G.nphi) (p' : Fin G.ns),
      G.sinogramBasis q' p' (φ, s) = if (q', p') = (q, p) then 1 else 0 := fun q' p' ↦ by
    rw [LimitedAngleGrid.sinogramBasis_apply]
    by_cases heq : (q', p') = (q, p)
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; simp [Set.indicator_of_mem hmem]
    · simp [heq, Set.indicator_of_notMem fun hmem' ↦
        (G.pairwise_disjoint_sinogramCell heq).le_bot ⟨hmem', hmem⟩]
  simp_rw [hterm]
  rw [Finset.sum_eq_single q (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun hq ↦ absurd (Finset.mem_univ q) hq),
    Finset.sum_eq_single p (fun _ _ hne ↦ by simp [hne])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp

/-- Cube-domain exactness of `rayRadonCubeFn` on a sinogram cell $\Phi_q \times S_p$. -/
theorem rayRadonCubeFn_eq_on_sinogramCell {a b : ℝ} (G : LimitedAngleGrid a b)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {p : Fin G.ns} {φ s : ℝ}
    (hmem : (φ, s) ∈ G.sinogramCell q p) :
    rayRadonCubeFn G f (φ, s) =
      rayRadonCubeFn G (pixelProjection G.nx f) (G.phi q, G.detectorCenter p) ∧
    rayRadonCubeFn G (pixelProjection G.nx f) (G.phi q, G.detectorCenter p) =
      radonFn (pixelProjection G.nx f) (G.phi q) (G.detectorCenter p) := by
  have hctr : (G.phi q, G.detectorCenter p) ∈ G.sinogramCell q p := by
    rw [LimitedAngleGrid.mem_sinogramCell_iff, LimitedAngleGrid.mem_detectorCell_iff]
    exact ⟨G.phi_mem_angleCell q, by linarith [G.deltaS_pos], by linarith [G.deltaS_pos]⟩
  have h1 : rayRadonCubeFn G f (φ, s) = ∑ i : Fin G.nx, ∑ j : Fin G.nx,
      rayWeight G.deltaX (G.phi q)
        (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
        ∫ x in pixelSquare G.nx i j, f x :=
    rayRadonCubeFn_apply G f (φ, s) ▸
      convRadonCubeFn_eq_on_sinogramCell G (rayWeight G.deltaX) f hmem
  have h2 : rayRadonCubeFn G (pixelProjection G.nx f) (G.phi q, G.detectorCenter p) =
      ∑ i : Fin G.nx, ∑ j : Fin G.nx, rayWeight G.deltaX (G.phi q)
        (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p) *
        ∫ x in pixelSquare G.nx i j, f x := by
    rw [rayRadonCubeFn_apply, convRadonCubeFn_eq_on_sinogramCell G (rayWeight G.deltaX)
      (pixelProjection G.nx f) hctr]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [setIntegral_pixelProjection_eq G.nx_pos i j]
  exact ⟨h1.trans h2.symm, by rw [h2, radonFn_pixelProjection_eq G.nx_pos f,
    LimitedAngleGrid.deltaX_def]⟩

/-- On any sinogram cell $\Phi_q \times S_p$, `rayRadonCubeFn G f (φ, s)` coincides with the exact
Radon transform of `pixelProjection G.nx f` at $(\phi_q, s_p)$. -/
theorem rayRadonCubeFn_eq_radonFn_pixelProjection {a b : ℝ} (G : LimitedAngleGrid a b)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {p : Fin G.ns} {φ s : ℝ}
    (hmem : (φ, s) ∈ G.sinogramCell q p) :
    rayRadonCubeFn G f (φ, s) =
      radonFn (pixelProjection G.nx f) (G.phi q) (G.detectorCenter p) :=
  (rayRadonCubeFn_eq_on_sinogramCell G f hmem).1.trans
    (rayRadonCubeFn_eq_on_sinogramCell G f hmem).2

/-- Exactness of the ray-driven Radon transform `rayRadonFn` on sinogram cells via the pixel
projection $f_\delta = \mathrm{pixelProjection}\;N_x\;(\chi_\Omega f)$. -/
theorem rayRadonFn_eq_on_sinogramCell {a b : ℝ} (G : LimitedAngleGrid a b)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {p : Fin G.ns} {φ s : ℝ}
    (hmem : (φ, s) ∈ G.sinogramCell q p) :
    rayRadonFn G f (φ, s) =
      rayRadonCubeFn G (pixelProjection G.nx (Set.indicator radonSpatialDomain f))
        (G.phi q, G.detectorCenter p) ∧
    rayRadonCubeFn G (pixelProjection G.nx (Set.indicator radonSpatialDomain f))
        (G.phi q, G.detectorCenter p) =
      radonFn (pixelProjection G.nx (Set.indicator radonSpatialDomain f))
        (G.phi q) (G.detectorCenter p) := by
  rw [rayRadonFn_apply, convRadonFn_apply, ← rayRadonCubeFn_apply]
  exact rayRadonCubeFn_eq_on_sinogramCell G (Set.indicator radonSpatialDomain f) hmem

/-- On any sinogram cell $\Phi_q \times S_p$, `rayRadonFn G f (φ, s)` equals the exact continuous
Radon transform of `pixelProjection G.nx (Set.indicator radonSpatialDomain f)` at $(\phi_q, s_p)$.
-/
theorem rayRadonFn_eq_radonFn_pixelProjection {a b : ℝ} (G : LimitedAngleGrid a b)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {q : Fin G.nphi} {p : Fin G.ns} {φ s : ℝ}
    (hmem : (φ, s) ∈ G.sinogramCell q p) :
    rayRadonFn G f (φ, s) =
      radonFn (pixelProjection G.nx (Set.indicator radonSpatialDomain f))
        (G.phi q) (G.detectorCenter p) :=
  (rayRadonFn_eq_on_sinogramCell G f hmem).1.trans (rayRadonFn_eq_on_sinogramCell G f hmem).2

/-- Sparse-angle exactness: for $s \in S_p \cap (-1, 1)$, `sparseRayRadonFn G f (F.phi q, s)`
coincides with the continuous Radon transform of `pixelProjection` at $(\phi_q, s_p)$. -/
theorem sparseRayRadonFn_eq_radonFn_pixelProjection {F : SparseAngleSet}
    (G : SparseAngleGrid F) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (q : Fin F.nphi)
    {p : Fin G.ns} {s : ℝ} (hs : s ∈ G.toSinogramGrid.detectorCell p ∩ Set.Ioo (-1) 1) :
    sparseRayRadonFn G f (F.phi q, s) =
      radonFn (pixelProjection G.nx (Set.indicator radonSpatialDomain f))
        (F.phi q) (G.toSinogramGrid.detectorCenter p) := by
  rw [sparseRayRadonFn_apply, sparseConvRadonFn_apply]
  have hterm : ∀ (q' : Fin F.nphi) (p' : Fin G.ns),
      Set.indicator ({F.phi q'} ×ˢ (G.toSinogramGrid.detectorCell p' ∩ Set.Ioo (-1) 1))
        (1 : ℝ × ℝ → ℝ) (F.phi q, s) = if (q', p') = (q, p) then 1 else 0 := fun q' p' ↦ by
    by_cases heq : (q', p') = (q, p)
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      have hm : (F.phi q', s) ∈
          ({F.phi q'} : Set ℝ) ×ˢ (G.toSinogramGrid.detectorCell p' ∩ Set.Ioo (-1) 1) :=
        ⟨rfl, hs⟩
      simp [Set.indicator_of_mem hm]
    · have hnot : (F.phi q, s) ∉
          {F.phi q'} ×ˢ (G.toSinogramGrid.detectorCell p' ∩ Set.Ioo (-1) 1) := by
        rintro ⟨hq_eq, hs'⟩
        have hq' : q' = q := F.phi_strictMono.injective hq_eq.symm; subst hq'
        exact (G.toSinogramGrid.pairwise_disjoint_detectorCell fun hp' ↦ heq (Prod.ext rfl hp')
          ).le_bot ⟨hs'.1, hs.1⟩
      simp [heq, Set.indicator_of_notMem hnot]
  simp_rw [hterm]
  rw [Finset.sum_eq_single q (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun hq ↦ absurd (Finset.mem_univ q) hq),
    Finset.sum_eq_single p (fun _ _ hne ↦ by simp [hne])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
  simp only [↓reduceIte, one_mul, radonFn_pixelProjection_eq G.nx_pos
    (Set.indicator radonSpatialDomain f) (F.phi q) (G.toSinogramGrid.detectorCenter p),
    LimitedAngleGrid.deltaX_def, SparseAngleGrid.toSinogramGrid_nx]

end ExactnessOnPixelProjection

section ActiveForwardPixelsBound

private lemma card_finset_le_two_of_gap {n : ℕ} {S : Finset (Fin n)}
    (hgap : ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ < i₂ → i₂.1 ≤ i₁.1 + 1) : S.card ≤ 2 := by
  by_contra hgt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i₁ := S.min' hne; let i₂ := S.max' hne
  have hsub : S.image Fin.val ⊆ Finset.Icc i₁.1 i₂.1 := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  have hlen : 3 ≤ i₂.1 + 1 - i₁.1 := by
    calc 3 ≤ S.card := by omega
      _ = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.Icc i₁.1 i₂.1).card := Finset.card_le_card hsub
      _ = i₂.1 + 1 - i₁.1 := Nat.card_Icc i₁.1 i₂.1
  have := hgap i₁ (S.min'_mem hne) i₂ (S.max'_mem hne) (by change i₁.1 < i₂.1; omega); omega

/-- When $|\cos\phi_q| > 1/\sqrt{2}$, the active horizontal pixel set
`activeForwardPixels G (rayWeight G.deltaX) q p j` has cardinality at most $2$. -/
theorem card_activeForwardPixels_rayWeight_le_two {a b : ℝ} (G : LimitedAngleGrid a b)
    (q : Fin G.nphi) (p : Fin G.ns) (j : Fin G.nx)
    (hcos : 1 / Real.sqrt 2 < |Real.cos (G.phi q)|) :
    (activeForwardPixels G (rayWeight G.deltaX) q p j).card ≤ 2 := by
  let φ := G.phi q; have hδ : 0 < G.deltaX := G.deltaX_pos
  have hsin_lt_cos : |Real.sin φ| < |Real.cos φ| := by
    have hsq := (sq_lt_sq₀ (by positivity) (abs_nonneg _)).mpr hcos
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    have hsum : |Real.cos φ| ^ 2 + |Real.sin φ| ^ 2 = 1 := by simp [sq_abs, Real.cos_sq_add_sin_sq]
    exact (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by linarith)
  refine card_finset_le_two_of_gap fun i₁ hi₁ i₂ hi₂ hlt ↦ ?_
  by_contra hgap
  have hdiff_real : (2 : ℝ) ≤ (i₂.1 : ℝ) - (i₁.1 : ℝ) := by
    linarith [show (i₁.1 : ℝ) + 2 ≤ i₂.1 by exact_mod_cast (by omega : i₁.1 + 2 ≤ i₂.1)]
  have hmem_le : ∀ i ∈ activeForwardPixels G (rayWeight G.deltaX) q p j,
      |⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - G.detectorCenter p| ≤ rayUpperS G.deltaX φ := by
    intro i hi; by_contra hgt
    exact (mem_activeForwardPixels_iff G (rayWeight G.deltaX) q p j i).mp hi
      (rayWeight_eq_zero_of_gt_rayUpperS hδ φ _ (not_le.mp hgt))
  have hb₁ := hmem_le i₁ hi₁; have hb₂ := hmem_le i₂ hi₂
  have hinner_diff : ⟪pixelCenter G.nx i₂ j, radonDir φ⟫_ℝ -
      ⟪pixelCenter G.nx i₁ j, radonDir φ⟫_ℝ =
      ((i₂.1 : ℝ) - (i₁.1 : ℝ)) * G.deltaX * Real.cos φ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, pixelCenter_ofLp_zero, pixelCenter_ofLp_one, radonDir_ofLp_zero,
      radonDir_ofLp_one, RCLike.inner_apply, conj_trivial, gridCenter_def,
      ← LimitedAngleGrid.deltaX_def]; ring
  have hlow_abs : 2 * G.deltaX * |Real.cos φ| ≤
      |⟪pixelCenter G.nx i₂ j, radonDir φ⟫_ℝ - ⟪pixelCenter G.nx i₁ j, radonDir φ⟫_ℝ| := by
    rw [hinner_diff, abs_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ (i₂.1 : ℝ) - (i₁.1 : ℝ)), abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff_real hδ.le) (abs_nonneg _)
  have hup_abs : |⟪pixelCenter G.nx i₂ j, radonDir φ⟫_ℝ -
      ⟪pixelCenter G.nx i₁ j, radonDir φ⟫_ℝ| ≤ 2 * rayUpperS G.deltaX φ := by
    rw [show ⟪pixelCenter G.nx i₂ j, radonDir φ⟫_ℝ - ⟪pixelCenter G.nx i₁ j, radonDir φ⟫_ℝ =
      (⟪pixelCenter G.nx i₂ j, radonDir φ⟫_ℝ - G.detectorCenter p) -
      (⟪pixelCenter G.nx i₁ j, radonDir φ⟫_ℝ - G.detectorCenter p) by ring]
    linarith [abs_sub (⟪pixelCenter G.nx i₂ j, radonDir φ⟫_ℝ - G.detectorCenter p)
      (⟪pixelCenter G.nx i₁ j, radonDir φ⟫_ℝ - G.detectorCenter p)]
  rw [rayUpperS_def] at hup_abs; nlinarith

end ActiveForwardPixelsBound

section RayWeightSums

private lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private noncomputable def box1D (nx : ℕ) (k : Fin nx) (v : ℝ) : ℝ :=
  if v ∈ Set.Ioo (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2) then 1
  else if v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2)
    then 1 / 2 else 0

private lemma sum_box1D_le_one {nx : ℕ} (hnx : 0 < nx) (v : ℝ) :
    0 ≤ ∑ k : Fin nx, box1D nx k v ∧ ∑ k : Fin nx, box1D nx k v ≤ 1 := by
  classical
  have hδ : 0 < gridStep nx := gridStep_pos hnx
  have hnn : ∀ k : Fin nx, 0 ≤ box1D nx k v := fun k ↦ by dsimp [box1D]; split_ifs <;> norm_num
  refine ⟨Finset.sum_nonneg fun k _ ↦ hnn k, ?_⟩
  have hsep : ∀ {k₁ k₂ : Fin nx}, k₁ < k₂ →
      gridCenter nx k₁ + gridStep nx / 2 ≤ gridCenter nx k₂ - gridStep nx / 2 := by
    intro k₁ k₂ hlt; rw [gridCenter_add_half, gridCenter_sub_half]
    nlinarith [show (k₁.1 : ℝ) + 1 ≤ k₂.1 by exact_mod_cast hlt]
  by_cases hex : ∃ k₀ : Fin nx,
      v ∈ Set.Ioo (gridCenter nx k₀ - gridStep nx / 2) (gridCenter nx k₀ + gridStep nx / 2)
  · rcases hex with ⟨k₀, hk₀⟩
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    · dsimp [box1D]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
    · have hnot_cc : v ∉ Set.Icc (gridCenter nx k - gridStep nx / 2)
          (gridCenter nx k + gridStep nx / 2) := fun hm ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [hsep hlt, hm.2, hk₀.1]
        · linarith [hsep hgt, hk₀.2, hm.1]
      dsimp [box1D]
      rw [ite_eq_right (fun h ↦ hnot_cc (Set.Ioo_subset_Icc_self h)), ite_eq_right hnot_cc]
  · push Not at hex
    have hrew : ∀ k : Fin nx, box1D nx k v =
        if v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2)
          then (1 / 2 : ℝ) else 0 := fun k ↦ by
      dsimp [box1D]; exact ite_eq_right (hex k)
    simp_rw [hrew, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun k : Fin nx ↦
        v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2)
          (gridCenter nx k + gridStep nx / 2)).card ≤ 2 :=
      card_finset_le_two_of_gap fun k₁ hk₁ k₂ hk₂ hlt ↦ by
        by_contra hgt
        have h2 : (k₁.1 : ℝ) + 2 ≤ k₂.1 := by exact_mod_cast (by omega : k₁.1 + 2 ≤ k₂.1)
        rcases Set.mem_Icc.mp (Finset.mem_filter.mp hk₁).2 with ⟨_, m₁r⟩
        rcases Set.mem_Icc.mp (Finset.mem_filter.mp hk₂).2 with ⟨m₂l, _⟩
        rw [gridCenter_add_half] at m₁r; rw [gridCenter_sub_half] at m₂l; nlinarith
    nlinarith [show ((Finset.univ.filter _).card : ℝ) ≤ 2 by exact_mod_cast hcard]

private noncomputable def gridNodes (nx : ℕ) : Set ℝ :=
  Set.range fun m : Fin (nx + 1) ↦ (m.1 : ℝ) * gridStep nx - 1

private lemma pixelBasis_eq_box1D_mul {nx : ℕ} (i j : Fin nx) {x : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ (x.ofLp 0 ∈ gridNodes nx ∧ x.ofLp 1 ∈ gridNodes nx)) :
    pixelBasis nx i j x = box1D nx i (x.ofLp 0) * box1D nx j (x.ofLp 1) := by
  have hend : ∀ (k : Fin nx) {v : ℝ},
      v ∈ Set.Icc (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2) →
      v ∉ Set.Ioo (gridCenter nx k - gridStep nx / 2) (gridCenter nx k + gridStep nx / 2) →
      v ∈ gridNodes nx := fun k {v} hcc hoo ↦ by
    rcases eq_or_lt_of_le hcc.1 with heq | hlt
    · exact ⟨⟨k.1, by omega⟩, by dsimp; linarith [gridCenter_sub_half k]⟩
    · have heq : v = gridCenter nx k + gridStep nx / 2 :=
        le_antisymm hcc.2 (not_lt.mp fun hlt2 ↦ hoo ⟨hlt, hlt2⟩)
      exact ⟨⟨k.1 + 1, by omega⟩, by dsimp; push_cast; linarith [gridCenter_add_half k]⟩
  by_cases hmem : x ∈ pixelSquare nx i j
  · rcases (mem_pixelSquare_iff nx i j x).mp hmem with ⟨h0, h1⟩
    by_cases hint : x ∈ interior (pixelSquare nx i j)
    · rw [pixelBasis_of_mem_interior nx i j hint]
      rw [interior_pixelSquare, Set.mem_ofPred_eq] at hint
      dsimp [box1D]
      rw [ite_eq_left hint.1, ite_eq_left hint.2, mul_one]
    · have hfr : x ∈ frontier (pixelSquare nx i j) :=
        ⟨(isClosed_pixelSquare nx i j).closure_eq.symm ▸ hmem, hint⟩
      rw [pixelBasis_of_mem_frontier nx i j hfr]
      rw [interior_pixelSquare, Set.mem_ofPred_eq, not_and_or] at hint
      dsimp [box1D]
      by_cases hi0 : x.ofLp 0 ∈ Set.Ioo (gridCenter nx i - gridStep nx / 2)
          (gridCenter nx i + gridStep nx / 2)
      · have hi1 : x.ofLp 1 ∉ Set.Ioo (gridCenter nx j - gridStep nx / 2)
            (gridCenter nx j + gridStep nx / 2) := hint.resolve_left (not_not.mpr hi0)
        rw [ite_eq_left hi0, ite_eq_right hi1, ite_eq_left h1, one_mul]
      · have hi1 : x.ofLp 1 ∈ Set.Ioo (gridCenter nx j - gridStep nx / 2)
            (gridCenter nx j + gridStep nx / 2) :=
          by_contra fun hi1 ↦ hnc ⟨hend i h0 hi0, hend j h1 hi1⟩
        rw [ite_eq_right hi0, ite_eq_left h0, ite_eq_left hi1, mul_one]
  · rw [pixelBasis_of_notMem nx i j hmem]
    rw [mem_pixelSquare_iff, not_and_or] at hmem
    rcases hmem with h0 | h1
    · dsimp [box1D]
      rw [ite_eq_right (fun h ↦ h0 (Set.Ioo_subset_Icc_self h)), ite_eq_right h0, zero_mul]
    · dsimp [box1D]
      have h1_oo : x.ofLp 1 ∉ Set.Ioo (gridCenter nx j - gridStep nx / 2)
          (gridCenter nx j + gridStep nx / 2) := fun h ↦ h1 (Set.Ioo_subset_Ico_self.trans
            Set.Ico_subset_Icc_self h)
      rw [ite_eq_right h1_oo, ite_eq_right h1, mul_zero]

/-- Spatial pixel sum bound $\sum_{i, j} \omega^{\mathrm{rd}}_{\delta_x}(\phi_q,
x_{ij}\cdot\vartheta_q - s_p) \le \sqrt{8} / \delta_x^2$. -/
theorem sum_rayWeight_pixelCenter_le {a b : ℝ} (G : LimitedAngleGrid a b)
    (q : Fin G.nphi) (p : Fin G.ns) :
    (∑ i : Fin G.nx, ∑ j : Fin G.nx,
      rayWeight G.deltaX (G.phi q)
        (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) ≤
      Real.sqrt 8 / G.deltaX ^ 2 := by
  set φ := G.phi q; set s := G.detectorCenter p
  rw [le_div_iff₀ (sq_pos_of_pos G.deltaX_pos), mul_comm _ (G.deltaX ^ 2), Finset.mul_sum]
  have hrew_ij : ∀ i j : Fin G.nx,
      G.deltaX ^ 2 * rayWeight G.deltaX φ (⟪pixelCenter G.nx i j, radonDir φ⟫_ℝ - s) =
        ∫ x in radonLine φ s, pixelBasis G.nx i j x ∂μH[1] := fun i j ↦ by
    rw [LimitedAngleGrid.deltaX_def, ← radonFn_pixelBasis_eq G.nx_pos i j φ s, radonFn_apply]
  simp_rw [Finset.mul_sum, hrew_ij]
  let μ := (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (radonLine φ s)
  have hint_b : ∀ i j : Fin G.nx, Integrable (pixelBasis G.nx i j) μ := fun i j ↦
    integrableOn_pixelBasis_radonLine G.nx_pos i j φ s
  have hcube_eq : radonUnitCube = centeredSquare 2 := by
    ext x; simp [radonUnitCube_def, centeredSquare]
  have hmeas_cube : MeasurableSet radonUnitCube := by
    rw [radonUnitCube_def]
    exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).measurableSet.inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)).measurableSet
  have hint_cube : Integrable (Set.indicator radonUnitCube
      (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) μ :=
    integrable_indicator_radonLine hmeas_cube
      (hcube_eq ▸ (centeredSquare_lt_top (by norm_num : (0 : ℝ) < 2) φ s).1)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := planeHomeo ⁻¹' (gridNodes G.nx ×ˢ gridNodes G.nx)
  have hgn : (gridNodes G.nx).Finite := by rw [gridNodes]; exact Set.finite_range _
  have hC_fin : C.Finite := (hgn.prod hgn).preimage planeHomeo.injective.injOn
  have hae_not : ∀ᵐ x ∂μ, x ∉ C := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    rw [Measure.restrict_apply hC_fin.measurableSet, Set.inter_comm,
      hausdorffMeasure_radonLine_inter]
    exact (hC_fin.preimage (isometry_radonLineParam φ s).injective.injOn).measure_zero volume
  have hae_le : (fun x ↦ ∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x) ≤ᵐ[μ]
      Set.indicator radonUnitCube 1 := by
    filter_upwards [hae_not] with x hx
    by_cases hcube : x ∈ radonUnitCube
    · rw [Set.indicator_of_mem hcube, Pi.one_apply]
      have hnc : ¬ (x.ofLp 0 ∈ gridNodes G.nx ∧ x.ofLp 1 ∈ gridNodes G.nx) := hx
      simp_rw [pixelBasis_eq_box1D_mul _ _ hnc, ← Finset.sum_mul_sum]
      nlinarith [(sum_box1D_le_one G.nx_pos (x.ofLp 0)).1,
        (sum_box1D_le_one G.nx_pos (x.ofLp 0)).2,
        (sum_box1D_le_one G.nx_pos (x.ofLp 1)).1,
        (sum_box1D_le_one G.nx_pos (x.ofLp 1)).2]
    · rw [Set.indicator_of_notMem hcube, Finset.sum_eq_zero]
      intro i _; exact Finset.sum_eq_zero fun j _ ↦ pixelBasis_of_notMem G.nx i j fun hm ↦
        hcube (iUnion_pixelSquare G.nx_pos ▸ Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hm⟩⟩)
  rw [show (∑ i : Fin G.nx, ∑ j : Fin G.nx, ∫ x, pixelBasis G.nx i j x ∂μ) =
      ∫ x, (∑ i : Fin G.nx, ∑ j : Fin G.nx, pixelBasis G.nx i j x) ∂μ by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_b i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_b i j).symm]
  refine (integral_mono_ae (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_b i j) hint_cube hae_le).trans ?_
  change (∫ x, Set.indicator radonUnitCube (fun _ ↦ (1 : ℝ)) x ∂μ) ≤ Real.sqrt 8
  rw [integral_indicator hmeas_cube, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Measure.restrict_apply hmeas_cube, Set.inter_comm, hcube_eq]
  by_cases hφ : isHalfPiMultiple φ
  · rw [hausdorffMeasure_radonLine_inter, (axis_volume_centeredSquare (by norm_num) hφ).1]
    have h2 : (2 : ℝ) ≤ Real.sqrt 8 := by
      rw [sqrt_eight_eq]; nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
    split_ifs <;> simp [h2]
  · have heq := rayWeight_eq_centeredSquare_length (by norm_num : (0 : ℝ) < 2) φ s
    rw [hausdorffMeasure_radonLine_inter φ s (frontier (centeredSquare 2)),
      nonaxis_frontier_centeredSquare_null (by norm_num : (0 : ℝ) < 2) hφ,
      ENNReal.toReal_zero, mul_zero, sub_zero] at heq
    rw [← heq, sqrt_eight_eq]; linarith [rayWeight_le_sqrt_two_div (by norm_num : (0 : ℝ) < 2) φ s]

private lemma integrable_tent {r : ℝ} : Integrable (fun t : ℝ ↦ max (r - |t|) 0) volume := by
  have hcont : Continuous (fun t : ℝ ↦ max (r - |t|) 0) :=
    (continuous_const.sub continuous_abs).max continuous_const
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) fun t ht ↦ ?_)
  by_contra hnot; rw [Set.mem_Icc, not_and_or] at hnot
  have hzero : max (r - |t|) 0 = 0 :=
    max_eq_right (hnot.elim (fun h ↦ by linarith [neg_le_abs t])
      (fun h ↦ by linarith [le_abs_self t]))
  exact ht hzero

private lemma integral_tent {r : ℝ} (hr : 0 ≤ r) : (∫ t : ℝ, max (r - |t|) 0) = r ^ 2 := by
  have hsupp : ∀ t ∉ Set.Icc (-r) r, max (r - |t|) 0 = 0 := fun t ht ↦ by
    rw [Set.mem_Icc, not_and_or] at ht
    exact max_eq_right (ht.elim (fun h ↦ by linarith [neg_le_abs t])
      (fun h ↦ by linarith [le_abs_self t]))
  have hcont : Continuous (fun t : ℝ ↦ max (r - |t|) 0) :=
    (continuous_const.sub continuous_abs).max continuous_const
  have heven : (∫ t in (-r)..0, max (r - |t|) 0) = ∫ t in (0 : ℝ)..r, max (r - |t|) 0 := by
    simpa [abs_neg] using intervalIntegral.integral_comp_neg (a := -r) (b := 0)
      (fun t ↦ max (r - |t|) 0)
  have hright : (∫ t in (0 : ℝ)..r, max (r - |t|) 0) = ∫ t in (0 : ℝ)..r, (r - t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hr, Set.mem_Icc] at ht; rw [abs_of_nonneg ht.1, max_eq_left (by linarith)]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ r * x - x ^ 2 / 2) (r - t) t := fun t _ ↦
    (((hasDerivAt_id t).const_mul r).sub
      (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))).congr_deriv (by ring)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-r) 0) (hcont.intervalIntegrable 0 r),
    heven, hright, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]; ring

private lemma rayWeight_eq_tent_diff_of_not_isHalfPiMultiple {δx φ : ℝ} (hδ : 0 < δx)
    (hφ : ¬ isHalfPiMultiple φ) (t : ℝ) :
    rayWeight δx φ t = (1 / (δx ^ 2 * |Real.cos φ * Real.sin φ|)) *
      (max (rayUpperS δx φ - |t|) 0 - max (rayLowerS δx φ - |t|) 0) := by
  have hcs := (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).not.mp hφ
  push Not at hcs; rcases hcs with ⟨hc, hs⟩
  have hca : 0 < |Real.cos φ| := abs_pos.mpr hc; have hsa : 0 < |Real.sin φ| := abs_pos.mpr hs
  have hord := rayLowerS_le_rayUpperS hδ.le φ
  by_cases h1 : |t| < rayLowerS δx φ
  · rw [rayWeight_of_lt_rayLowerS h1,
      max_eq_left (sub_nonneg.mpr (h1.le.trans hord.2.1)),
      max_eq_left (sub_nonneg.mpr h1.le),
      show rayUpperS δx φ - |t| - (rayLowerS δx φ - |t|) = δx * min |Real.cos φ| |Real.sin φ| by
        linarith [rayUpperS_sub_rayLowerS δx φ], abs_mul, rayKappa_def]
    rcases le_total |Real.cos φ| |Real.sin φ| with hm | hm
    · rw [min_eq_left hm, max_eq_right hm]; field_simp
    · rw [min_eq_right hm, max_eq_left hm]; field_simp
  · by_cases h2 : |t| < rayUpperS δx φ
    · rw [rayWeight_of_mem_Ico (not_lt.mp h1) h2, max_eq_left (sub_nonneg.mpr h2.le),
        max_eq_right (sub_nonpos.mpr (not_lt.mp h1)), sub_zero]; field_simp
    · have hge : rayUpperS δx φ ≤ |t| := not_lt.mp h2
      rw [rayWeight_eq_zero_of_ge_rayUpperS_of_not_isHalfPiMultiple hδ hφ t hge,
        max_eq_right (sub_nonpos.mpr hge), max_eq_right (sub_nonpos.mpr (hord.2.1.trans hge)),
        sub_self, mul_zero]

private lemma rayWeight_ae_eq_indicator_of_isHalfPiMultiple {δx φ : ℝ} (hδ : 0 < δx)
    (hφ : isHalfPiMultiple φ) :
    rayWeight δx φ =ᵐ[volume] Set.indicator (Set.Ioo (-(δx / 2)) (δx / 2)) (fun _ ↦ 1 / δx) := by
  have hae_not : ∀ᵐ t : ℝ ∂volume, t ∉ ({-(δx / 2), δx / 2} : Set ℝ) := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using (Set.toFinite _).measure_zero volume
  have hup := rayUpperS_of_isHalfPiMultiple (δx := δx) hφ
  have hlow := rayLowerS_of_isHalfPiMultiple (δx := δx) hφ
  filter_upwards [hae_not] with t ht
  have hne_abs : |t| ≠ δx / 2 := fun heq ↦ ht ((mem_pair_neg_half_iff hδ).mpr heq)
  by_cases hlt : |t| < δx / 2
  · rw [Set.indicator_of_mem (by rw [Set.mem_Ioo]; exact abs_lt.mp hlt),
      rayWeight_of_lt_rayLowerS (hlow.symm ▸ hlt), rayKappa_of_isHalfPiMultiple hφ, mul_one]
  · have hgt : δx / 2 < |t| := lt_of_le_of_ne (not_lt.mp hlt) hne_abs.symm
    rw [Set.indicator_of_notMem (fun hm ↦ by rw [Set.mem_Ioo, ← abs_lt] at hm; linarith),
      rayWeight_eq_zero_of_gt_rayUpperS hδ φ t (hup.symm ▸ hgt)]

private lemma integrable_rayWeight {δx : ℝ} (hδ : 0 < δx) (φ : ℝ) :
    Integrable (rayWeight δx φ) volume := by
  by_cases hφ : isHalfPiMultiple φ
  · refine ((integrable_indicator_iff (f := fun _ ↦ 1 / δx) measurableSet_Ioo).mpr
      (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))).congr
      (rayWeight_ae_eq_indicator_of_isHalfPiMultiple hδ hφ).symm
  · rw [funext (rayWeight_eq_tent_diff_of_not_isHalfPiMultiple hδ hφ)]
    exact (integrable_tent.sub integrable_tent).const_mul _

/-- For every $0 < \delta_x$ and $\phi \in \mathbb{R}$, the ray-driven weight kernel has unit
$1$-dimensional integral $\int_{\mathbb{R}} \omega^{\mathrm{rd}}_{\delta_x}(\phi, t)\,dt = 1$. -/
theorem integral_rayWeight {δx : ℝ} (hδ : 0 < δx) (φ : ℝ) :
    ∫ t : ℝ, rayWeight δx φ t = 1 := by
  by_cases hφ : isHalfPiMultiple φ
  · rw [integral_congr_ae (rayWeight_ae_eq_indicator_of_isHalfPiMultiple hδ hφ),
      integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioo, show δx / 2 - -(δx / 2) = δx by ring, ENNReal.toReal_ofReal hδ.le]
    field_simp
  · have hcs := (isHalfPiMultiple_iff_cos_eq_zero_or_sin_eq_zero φ).not.mp hφ
    push Not at hcs; rcases hcs with ⟨hc, hs⟩
    have hP : |Real.cos φ * Real.sin φ| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hc hs)
    have hord := rayLowerS_le_rayUpperS hδ.le φ
    rw [funext (rayWeight_eq_tent_diff_of_not_isHalfPiMultiple hδ hφ), integral_const_mul,
      integral_sub integrable_tent integrable_tent,
      integral_tent (hord.1.trans hord.2.1), integral_tent hord.1]
    have hsq_diff : rayUpperS δx φ ^ 2 - rayLowerS δx φ ^ 2 =
        δx ^ 2 * |Real.cos φ * Real.sin φ| := by
      rw [show rayUpperS δx φ ^ 2 - rayLowerS δx φ ^ 2 =
          (rayUpperS δx φ - rayLowerS δx φ) * (rayUpperS δx φ + rayLowerS δx φ) by ring,
        rayUpperS_sub_rayLowerS, rayUpperS_add_rayLowerS, abs_mul]
      rcases le_total |Real.cos φ| |Real.sin φ| with hm | hm
      · rw [min_eq_left hm, max_eq_right hm]; ring
      · rw [min_eq_right hm, max_eq_left hm]; ring
    rw [hsq_diff]; field_simp

private lemma riemann_sum_rayWeight_approx {δx h : ℝ} (hδ : 0 < δx) (hh : 0 < h)
    (φ t₀ : ℝ) (K : ℕ) :
    let M : ℕ := max K (Nat.floor ((|t₀| + δx / Real.sqrt 2) / h) + 1)
    |(∑ n ∈ Finset.range (2 * M), rayWeight δx φ ((t₀ - (M : ℝ) * h) + (n : ℝ) * h)) - 1 / h| ≤
      Real.sqrt 8 / δx := by
  intro M; let R := δx / Real.sqrt 2; let B := Real.sqrt 2 / δx
  let a : ℕ → ℝ := fun n ↦ (t₀ - (M : ℝ) * h) + (n : ℝ) * h
  have hM_rad : |t₀| + R < (M : ℝ) * h :=
    (div_lt_iff₀ hh).mp ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast le_max_right K _))
  have ha0_neg : a 0 < -R := by
    simp only [a, CharP.cast_eq_zero, zero_mul, add_zero]; linarith [le_abs_self t₀]
  have ha2M_pos : R < a (2 * M) := by
    simp only [a, Nat.cast_mul, Nat.cast_ofNat]; linarith [neg_abs_le t₀]
  have hR_pos : 0 < R := by positivity
  have hint_g : Integrable (rayWeight δx φ) volume := integrable_rayWeight hδ φ
  have ha_step : ∀ n : ℕ, a (n + 1) - a n = h := fun n ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hint_eq : (∑ n ∈ Finset.range (2 * M), ∫ t in a n..a (n + 1), rayWeight δx φ t) = 1 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun n _ ↦ hint_g.intervalIntegrable,
      intervalIntegral.integral_of_le (by linarith : a 0 ≤ a (2 * M)),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [Set.mem_Icc, not_and_or] at ht
        exact rayWeight_eq_zero_of_gt_div_sqrt_two hδ φ t
          (ht.elim (fun h1 ↦ by linarith [neg_le_abs t]) (fun h2 ↦ by linarith [le_abs_self t])),
      integral_rayWeight hδ φ]
  let n₀ : ℕ := Nat.floor (-(a 0) / h)
  have hn₀_lt : n₀ < 2 * M := by
    have hlt_real : (n₀ : ℝ) < ((2 * M : ℕ) : ℝ) :=
      (Nat.floor_le (a := -(a 0) / h) (div_nonneg (by linarith) hh.le)).trans_lt
        ((div_lt_iff₀ hh).mpr (by simp only [a, CharP.cast_eq_zero, zero_mul, add_zero,
          Nat.cast_mul, Nat.cast_ofNat] at ha2M_pos ⊢; linarith))
    exact_mod_cast hlt_real
  have han₀_nonpos : a n₀ ≤ 0 := by
    have hfl := (le_div_iff₀ hh).mp
      (Nat.floor_le (a := -(a 0) / h) (div_nonneg (by linarith) hh.le))
    change (n₀ : ℝ) * h ≤ -(a 0) at hfl
    linarith [show a n₀ = a 0 + (n₀ : ℝ) * h by simp [a]]
  have han₀_succ_pos : 0 < a (n₀ + 1) := by
    have hfl := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (-(a 0) / h))
    change -(a 0) < ((n₀ : ℝ) + 1) * h at hfl
    linarith [show a (n₀ + 1) = a 0 + ((n₀ : ℝ) + 1) * h by simp [a]]
  let D : ℕ → ℝ := fun n ↦ (∫ t in a n..a (n + 1), rayWeight δx φ t) - h * rayWeight δx φ (a n)
  have hbnd : ∀ (n : ℕ) (c₁ c₂ : ℝ),
      (∀ t ∈ Set.Icc (a n) (a (n + 1)), c₁ ≤ rayWeight δx φ t ∧ rayWeight δx φ t ≤ c₂) →
      h * c₁ - h * rayWeight δx φ (a n) ≤ D n ∧ D n ≤ h * c₂ - h * rayWeight δx φ (a n) := by
    intro n c₁ c₂ hm
    have h1 := intervalIntegral.integral_mono_on (by linarith [ha_step n]) intervalIntegrable_const
      hint_g.intervalIntegrable fun t ht ↦ (hm t ht).1
    have h2 := intervalIntegral.integral_mono_on (by linarith [ha_step n]) hint_g.intervalIntegrable
      intervalIntegrable_const fun t ht ↦ (hm t ht).2
    rw [intervalIntegral.integral_const, ha_step n, smul_eq_mul] at h1 h2
    exact ⟨by dsimp [D]; linarith, by dsimp [D]; linarith⟩
  have hanti := antitoneOn_rayWeight_Ici hδ φ
  have hD_left : ∀ n ∈ Finset.Ico 0 n₀,
      0 ≤ D n ∧ D n ≤ h * rayWeight δx φ (a (n + 1)) - h * rayWeight δx φ (a n) := by
    intro n hn; rw [Finset.mem_Ico] at hn
    have hn1_le : a (n + 1) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right (show ((n + 1 : ℕ) : ℝ) ≤ n₀ by exact_mod_cast hn.2) hh.le
      simp only [a] at han₀_nonpos ⊢; linarith
    simpa only [sub_self] using hbnd n (rayWeight δx φ (a n)) (rayWeight δx φ (a (n + 1)))
      fun t ⟨ht1, ht2⟩ ↦
        ⟨by rw [← rayWeight_neg δx φ (a n), ← rayWeight_neg δx φ t]
            exact hanti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
              (by linarith),
         by rw [← rayWeight_neg δx φ t, ← rayWeight_neg δx φ (a (n + 1))]
            exact hanti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
              (by linarith)⟩
  have hD_mid : -(h * rayWeight δx φ (a n₀)) ≤ D n₀ ∧ D n₀ ≤ h * B - h * rayWeight δx φ (a n₀) :=
    by simpa only [mul_zero, zero_sub] using hbnd n₀ 0 B
         fun t _ ↦ ⟨rayWeight_nonneg hδ φ t, rayWeight_le_sqrt_two_div hδ φ t⟩
  have hD_right : ∀ n ∈ Finset.Ico (n₀ + 1) (2 * M),
      h * rayWeight δx φ (a (n + 1)) - h * rayWeight δx φ (a n) ≤ D n ∧ D n ≤ 0 := by
    intro n hn; rw [Finset.mem_Ico] at hn
    have han_pos : 0 ≤ a n := by
      have := mul_le_mul_of_nonneg_right (show ((n₀ + 1 : ℕ) : ℝ) ≤ n by exact_mod_cast hn.1) hh.le
      simp only [a] at han₀_succ_pos ⊢; linarith
    simpa only [sub_self] using hbnd n (rayWeight δx φ (a (n + 1))) (rayWeight δx φ (a n))
      fun t ⟨ht1, ht2⟩ ↦
        ⟨hanti (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) ht2,
         hanti (Set.mem_Ici.mpr han_pos) (Set.mem_Ici.mpr (by linarith)) ht1⟩
  have hsum_left_low : 0 ≤ ∑ n ∈ Finset.Ico 0 n₀, D n :=
    Finset.sum_nonneg fun n hn ↦ (hD_left n hn).1
  have hsum_left_high : ∑ n ∈ Finset.Ico 0 n₀, D n ≤ h * rayWeight δx φ (a n₀) := by
    have hle := Finset.sum_le_sum fun n hn ↦ (hD_left n hn).2
    rw [Nat.Ico_zero_eq_range, Finset.sum_range_sub (fun n ↦ h * rayWeight δx φ (a n)) n₀,
      ← Nat.Ico_zero_eq_range] at hle
    linarith [mul_nonneg hh.le (rayWeight_nonneg hδ φ (a 0))]
  have hsum_right_high : ∑ n ∈ Finset.Ico (n₀ + 1) (2 * M), D n ≤ 0 :=
    Finset.sum_nonpos fun n hn ↦ (hD_right n hn).2
  have hsum_right_low : -h * B ≤ ∑ n ∈ Finset.Ico (n₀ + 1) (2 * M), D n := by
    have hle := Finset.sum_le_sum fun n hn ↦ (hD_right n hn).1
    rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hn₀_lt),
      Finset.sum_range_sub (fun n ↦ h * rayWeight δx φ (a n)),
      Finset.sum_range_sub (fun n ↦ h * rayWeight δx φ (a n))] at hle
    linarith [mul_nonneg hh.le (rayWeight_nonneg hδ φ (a (2 * M))),
      mul_le_mul_of_nonneg_left (rayWeight_le_sqrt_two_div hδ φ (a (n₀ + 1))) hh.le]
  have hsplit : ∑ n ∈ Finset.range (2 * M), D n =
      (∑ n ∈ Finset.Ico 0 n₀, D n) + D n₀ + ∑ n ∈ Finset.Ico (n₀ + 1) (2 * M), D n := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive D (Nat.zero_le (n₀ + 1)) (Nat.succ_le_of_lt hn₀_lt),
      ← Finset.sum_Ico_consecutive D (Nat.zero_le n₀) (Nat.le_succ n₀),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hD_eval : ∑ n ∈ Finset.range (2 * M), D n =
      1 - h * ∑ n ∈ Finset.range (2 * M), rayWeight δx φ (a n) := by
    simp only [D, Finset.sum_sub_distrib, hint_eq, ← Finset.mul_sum]
  have habs_mul : |h * (∑ n ∈ Finset.range (2 * M), rayWeight δx φ (a n)) - 1| ≤ 2 * h * B :=
    abs_le.mpr ⟨by linarith [mul_nonneg hh.le (show 0 ≤ B by positivity)],
      by linarith [mul_le_mul_of_nonneg_left (rayWeight_le_sqrt_two_div hδ φ (a n₀)) hh.le]⟩
  refine (mul_le_mul_iff_left₀ hh).mp ?_
  rw [show |(∑ n ∈ Finset.range (2 * M), rayWeight δx φ (a n)) - 1 / h| * h =
      |((∑ n ∈ Finset.range (2 * M), rayWeight δx φ (a n)) - 1 / h) * h| by
        rw [abs_mul, abs_of_pos hh],
    show ((∑ n ∈ Finset.range (2 * M), rayWeight δx φ (a n)) - 1 / h) * h =
      h * (∑ n ∈ Finset.range (2 * M), rayWeight δx φ (a n)) - 1 by field_simp, sqrt_eight_eq]
  exact habs_mul.trans_eq (by simp only [B]; ring)

private lemma sum_rayWeight_detector_eq_Ico {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) (M : ℕ) :
    let d := ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ
    let t₀ := G.detectorCenter ⟨0, G.ns_pos⟩ - d
    (∑ p : Fin G.ns, rayWeight G.deltaX (G.phi q) (d - G.detectorCenter p)) =
      ∑ n ∈ Finset.Ico M (M + G.ns),
        rayWeight G.deltaX (G.phi q) ((t₀ - (M : ℝ) * G.deltaS) + (n : ℝ) * G.deltaS) := by
  intro d t₀
  refine Finset.sum_bij (fun (p : Fin G.ns) _ ↦ M + p.1)
    (fun p _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right M p.1, Nat.add_lt_add_left p.2 M⟩)
    (fun p₁ _ p₂ _ heq ↦ Fin.ext (Nat.add_left_cancel heq))
    (fun n hn ↦ ⟨⟨n - M, by rw [Finset.mem_Ico] at hn; omega⟩, Finset.mem_univ _,
      by dsimp only; rw [Finset.mem_Ico] at hn; omega⟩) fun p _ ↦ ?_
  rw [show d - G.detectorCenter p = -(G.detectorCenter p - d) by ring, rayWeight_neg,
    G.detectorCenter_eq_first_add p]
  exact congrArg (rayWeight G.deltaX (G.phi q)) (by simp only [t₀, Nat.cast_add]; ring)

/-- Detector sum bound in the interior regime $|x_{ij}\cdot\vartheta_q| \le 1 - \delta_x/\sqrt{2}$.
-/
theorem sum_rayWeight_detectorCenter_mem_Icc {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi)
    (hinner : |⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ| ≤ 1 - G.deltaX / Real.sqrt 2) :
    (∑ p : Fin G.ns,
      rayWeight G.deltaX (G.phi q)
        (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) ∈
      Set.Icc (1 / G.deltaS - Real.sqrt 8 / G.deltaX)
        (1 / G.deltaS + Real.sqrt 8 / G.deltaX) := by
  let d := ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ
  let t₀ := G.detectorCenter ⟨0, G.ns_pos⟩ - d
  let M : ℕ := max G.ns (Nat.floor ((|t₀| + G.deltaX / Real.sqrt 2) / G.deltaS) + 1)
  have hM_ns : G.ns ≤ M := le_max_left _ _
  have habs := abs_le.mp (riemann_sum_rayWeight_approx G.deltaX_pos G.deltaS_pos (G.phi q) t₀ G.ns)
  have hns_mul : (G.ns : ℝ) * G.deltaS = 2 := by
    rw [LimitedAngleGrid.deltaS_def, gridStep_def,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr G.ns_pos).ne']
  have hd_bounds := abs_le.mp hinner
  have hsub_eq : (∑ n ∈ Finset.Ico M (M + G.ns),
        rayWeight G.deltaX (G.phi q) ((t₀ - (M : ℝ) * G.deltaS) + (n : ℝ) * G.deltaS)) =
      ∑ n ∈ Finset.range (2 * M),
        rayWeight G.deltaX (G.phi q) ((t₀ - (M : ℝ) * G.deltaS) + (n : ℝ) * G.deltaS) := by
    refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr
      (by rw [Finset.mem_Ico] at hn; omega)) fun n hn hnot ↦ ?_
    rw [Finset.mem_Ico, not_and_or] at hnot
    refine rayWeight_eq_zero_of_gt_div_sqrt_two G.deltaX_pos (G.phi q) _ ?_
    have ht₀_eq : t₀ = -1 + G.deltaS / 2 - d := by simp only [t₀, G.detectorCenter_zero]
    rw [show (t₀ - (M : ℝ) * G.deltaS) + (n : ℝ) * G.deltaS =
      -1 + G.deltaS / 2 - d + ((n : ℝ) - (M : ℝ)) * G.deltaS by rw [← ht₀_eq]; ring]
    rcases hnot with hlt | hge
    · have hn_le : (n : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (not_le.mp hlt)
      have := mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) - (M : ℝ) ≤ -1) G.deltaS_pos.le
      linarith [G.deltaS_pos,
        neg_le_abs (-1 + G.deltaS / 2 - d + ((n : ℝ) - (M : ℝ)) * G.deltaS)]
    · have hn_ge : (G.ns : ℝ) ≤ (n : ℝ) - (M : ℝ) := by
        linarith [show (M : ℝ) + G.ns ≤ n by exact_mod_cast (not_lt.mp hge)]
      have := mul_le_mul_of_nonneg_right hn_ge G.deltaS_pos.le
      linarith [G.deltaS_pos,
        le_abs_self (-1 + G.deltaS / 2 - d + ((n : ℝ) - (M : ℝ)) * G.deltaS)]
  rw [sum_rayWeight_detector_eq_Ico G i j q M, hsub_eq, Set.mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- General detector sum bound $0 \le \sum_p \omega^{\mathrm{rd}}_{\delta_x}(\phi_q,
x_{ij}\cdot\vartheta_q - s_p) \le \frac{1}{\delta_s} + \frac{\sqrt{8}}{\delta_x}$. -/
theorem sum_rayWeight_detectorCenter_mem_Icc_general {a b : ℝ} (G : LimitedAngleGrid a b)
    (i j : Fin G.nx) (q : Fin G.nphi) :
    (∑ p : Fin G.ns,
      rayWeight G.deltaX (G.phi q)
        (⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ - G.detectorCenter p)) ∈
      Set.Icc 0 (1 / G.deltaS + Real.sqrt 8 / G.deltaX) := by
  let d := ⟪pixelCenter G.nx i j, radonDir (G.phi q)⟫_ℝ
  let t₀ := G.detectorCenter ⟨0, G.ns_pos⟩ - d
  let M : ℕ := max G.ns (Nat.floor ((|t₀| + G.deltaX / Real.sqrt 2) / G.deltaS) + 1)
  have hM_ns : G.ns ≤ M := le_max_left _ _
  have happrox := abs_le.mp
    (riemann_sum_rayWeight_approx G.deltaX_pos G.deltaS_pos (G.phi q) t₀ G.ns)
  rw [Set.mem_Icc]
  refine ⟨Finset.sum_nonneg fun p _ ↦ rayWeight_nonneg G.deltaX_pos (G.phi q) _, ?_⟩
  rw [sum_rayWeight_detector_eq_Ico G i j q M]
  have hle : (∑ n ∈ Finset.Ico M (M + G.ns),
        rayWeight G.deltaX (G.phi q) ((t₀ - (M : ℝ) * G.deltaS) + (n : ℝ) * G.deltaS)) ≤
      ∑ n ∈ Finset.range (2 * M),
        rayWeight G.deltaX (G.phi q) ((t₀ - (M : ℝ) * G.deltaS) + (n : ℝ) * G.deltaS) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hn; omega))
      fun n _ _ ↦ rayWeight_nonneg G.deltaX_pos (G.phi q) _
  linarith [happrox.2]

end RayWeightSums

end Papers.arxiv_2503_03069
