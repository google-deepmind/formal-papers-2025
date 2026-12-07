module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2510_00121.Defs

import Mathlib.Topology.Compactness.CountablyCompact
import Papers.arxiv_2510_00121.OperatorMonotone

/-!
# Metrizability, Compactness, and Convexity of Positive Operator Monotone Functions

Formalization of Section 4.3 ("Metrizability, Compactness, and Convexity of Positive Operator
Monotone functions", lines 887–968) of Curt Healey's review of Löwner's theorem
(`arXiv:2510.00121v2`), establishing:

* Right-hand limits `f(0+)` and Barry Simon's growth and local Lipschitz bounds for positive
  operator monotone functions on `(0, ∞)` (`OperatorMonotone.rightLimitZero`,
  `OperatorMonotone.le_and_le_mul_div_of_lt`, `OperatorMonotone.min_le_of_map_one`,
  `OperatorMonotone.le_add_one_of_map_one`, `OperatorMonotone.sub_nonneg_and_le_one_add_inv_mul`).
* The pointwise evaluation seminorm neighborhood basis `V(f₀ : |τ_{x₁}|, …, |τ_{x_n}|; ε)` for the
  locally convex product topology on `ℝ → ℝ` (`OperatorMonotone.pointwiseBasicNhds`,
  `OperatorMonotone.pointwiseFinNhds`, `OperatorMonotone.hasBasis_nhds_pointwiseFinNhds`).
* Both the zero-extended ambient model `OperatorMonotone.posOpMonotoneNormalizedSet` (`P₁ ⊆ ℝ → ℝ`)
  and the intrinsic positive half-line model `OperatorMonotone.posOpMonotoneNormalizedIoi`
  (`P₁ ⊆ Set.Ioi (0 : ℝ) → ℝ`), linked by a continuous linear embedding and homeomorphism
  `OperatorMonotone.posOpMonotoneNormalizedHomeomorph`.
* Convexity, closedness, compactness, sequential compactness, second countability, regularity,
  metrizability, and `BorelSpace` instances on `P₁`, preparing `P₁` for Choquet's theorem in
  Section 4.4.

## Main declarations

* `OperatorMonotone.rightLimitZero`, `OperatorMonotone.tendsto_nhdsGT_zero_rightLimitZero`,
  `OperatorMonotone.exists_nonneg_tendsto_nhdsGT_zero`: right-hand limit `f(0+) ∈ [0, ∞)` of a
  positive operator monotone function on `(0, ∞)`.
* `OperatorMonotone.le_and_le_mul_div_of_lt`, `OperatorMonotone.le_mul_div_of_le`,
  `OperatorMonotone.min_le_of_map_one`, `OperatorMonotone.le_max_of_map_one`,
  `OperatorMonotone.le_add_one_of_map_one`, `OperatorMonotone.sub_nonneg_and_le_one_add_inv_mul`,
  `OperatorMonotone.abs_sub_le_of_map_one`: Barry Simon's bounds on positive and normalized
  positive operator monotone functions.
* `OperatorMonotone.pointwiseBasicNhds`, `OperatorMonotone.pointwiseFinNhds`,
  `OperatorMonotone.hasBasis_nhds_pointwiseBasicNhds`,
  `OperatorMonotone.hasBasis_nhds_pointwiseFinNhds`: pointwise evaluation neighborhood bases on
  `ℝ → ℝ`.
* `OperatorMonotone.posOpMonotoneNormalizedSet`, `OperatorMonotone.posOpMonotoneNormalizedIoi`,
  `OperatorMonotone.extendIoiZeroCLM`, `OperatorMonotone.restrictIoiCLM`,
  `OperatorMonotone.posOpMonotoneNormalizedHomeomorph`: normalized positive operator monotone sets
  and their topological identification.
* `OperatorMonotone.convex_posOpMonotoneNormalizedSet`,
  `OperatorMonotone.isClosed_posOpMonotoneNormalizedSet`,
  `OperatorMonotone.isCompact_posOpMonotoneNormalizedSet`,
  `OperatorMonotone.ratEval`, `OperatorMonotone.isClosedEmbedding_ratEval`,
  `OperatorMonotone.instSecondCountableTopologyPosOpMonotoneNormalizedSet`,
  `OperatorMonotone.regularSpace_posOpMonotoneNormalizedSet`,
  `OperatorMonotone.instMetrizableSpacePosOpMonotoneNormalizedSet`,
  `OperatorMonotone.instBorelSpacePosOpMonotoneNormalizedSet`,
  `OperatorMonotone.metrizable_isCompact_convex_posOpMonotoneNormalizedSet`: convexity,
  compactness, metrizability, and Borel structure of `P₁`.

## Source correspondence

Read against Section 4.3 (`loewner_theorem_review.tex`, lines 887–968, `arXiv:2510.00121v2`):
* `\eqref{locally-convex-neighbourhoods}` (lines 888–893):
  `OperatorMonotone.pointwiseBasicNhds`, `OperatorMonotone.pointwiseFinNhds`,
  `OperatorMonotone.hasBasis_nhds_pointwiseFinNhds`.
* `\label{barry-simon-operator-monotone-function-properties}` (lines 896–922):
  `OperatorMonotone.exists_nonneg_tendsto_nhdsGT_zero`,
  `OperatorMonotone.le_and_le_mul_div_of_lt`, `OperatorMonotone.le_add_one_of_map_one`,
  `OperatorMonotone.sub_nonneg_and_le_one_add_inv_mul`.
* Metrizability theorem (lines 924–951):
  `OperatorMonotone.instSecondCountableTopologyPosOpMonotoneNormalizedSet`,
  `OperatorMonotone.regularSpace_posOpMonotoneNormalizedSet`,
  `OperatorMonotone.metrizableSpace_posOpMonotoneNormalizedSet`.
* Compactness lemma (lines 954–959):
  `OperatorMonotone.isCompact_posOpMonotoneNormalizedSet`,
  `OperatorMonotone.mem_posOpMonotoneNormalizedSet_of_tendsto`.
* `\label{operator-monotone-functions-can-use-choquet-theory}` (lines 962–968):
  `OperatorMonotone.metrizable_isCompact_convex_posOpMonotoneNormalizedSet`,
  `OperatorMonotone.metrizable_isCompact_convex_posOpMonotoneNormalizedIoi`,
  `OperatorMonotone.instBorelSpacePosOpMonotoneNormalizedSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

open Filter Set Topology

universe u

/-! ### Right-Hand Limit `f(0+)` and Barry Simon's Bounds -/

section BarrySimonBounds

/-- The right-hand limit candidate `f(0+) = inf_{t > 0} f(t)` of `f : ℝ → ℝ` at `0`. -/
noncomputable def rightLimitZero (f : ℝ → ℝ) : ℝ :=
  sInf (f '' Ioi 0)

/-- Definitional unfolding of `OperatorMonotone.rightLimitZero`. -/
theorem rightLimitZero_def (f : ℝ → ℝ) : rightLimitZero f = sInf (f '' Ioi 0) := rfl

private lemma bddBelow_image_Ioi_of_mapsTo_Ici {f : ℝ → ℝ} (hf_nn : MapsTo f (Ioi 0) (Ici 0)) :
    BddBelow (f '' Ioi 0) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hf_nn hx⟩

/-- If `f` maps `(0, ∞)` into `[0, ∞)`, then `0 ≤ rightLimitZero f`. -/
theorem rightLimitZero_nonneg_of_mapsTo_Ici {f : ℝ → ℝ} (hf_nn : MapsTo f (Ioi 0) (Ici 0)) :
    0 ≤ rightLimitZero f := by
  rw [rightLimitZero_def]
  exact le_csInf (nonempty_Ioi.image f) (by rintro _ ⟨x, hx, rfl⟩; exact hf_nn hx)

/-- If `f` maps `(0, ∞)` into `(0, ∞)`, then `0 ≤ rightLimitZero f`. -/
theorem rightLimitZero_nonneg {f : ℝ → ℝ} (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    0 ≤ rightLimitZero f :=
  rightLimitZero_nonneg_of_mapsTo_Ici fun _ hx ↦ (hf_pos hx).le

/-- If `f` maps `(0, ∞)` into `[0, ∞)`, then `rightLimitZero f ≤ f t` for every `t > 0`. -/
theorem rightLimitZero_le_of_mapsTo_Ici {f : ℝ → ℝ} (hf_nn : MapsTo f (Ioi 0) (Ici 0)) {t : ℝ}
    (ht : 0 < t) : rightLimitZero f ≤ f t := by
  rw [rightLimitZero_def]
  exact csInf_le (bddBelow_image_Ioi_of_mapsTo_Ici hf_nn) (mem_image_of_mem f ht)

/-- If `f` maps `(0, ∞)` into `(0, ∞)`, then `rightLimitZero f ≤ f t` for every `t > 0`. -/
theorem rightLimitZero_le {f : ℝ → ℝ} (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    rightLimitZero f ≤ f t :=
  rightLimitZero_le_of_mapsTo_Ici (fun _ hx ↦ (hf_pos hx).le) ht

/-- Every nonnegative operator monotone function on `(0, ∞)` tends to `rightLimitZero f` as
`x → 0+`. -/
theorem tendsto_nhdsGT_zero_rightLimitZero_of_mapsTo_Ici {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_nn : MapsTo f (Ioi 0) (Ici 0)) :
    Tendsto f (𝓝[>] 0) (𝓝 (rightLimitZero f)) := by
  rw [rightLimitZero_def]
  exact ((hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one).tendsto_nhdsGT
    (bddBelow_image_Ioi_of_mapsTo_Ici hf_nn)

/-- Every positive operator monotone function on `(0, ∞)` tends to `rightLimitZero f` as
`x → 0+`. -/
theorem tendsto_nhdsGT_zero_rightLimitZero {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) : Tendsto f (𝓝[>] 0) (𝓝 (rightLimitZero f)) :=
  tendsto_nhdsGT_zero_rightLimitZero_of_mapsTo_Ici hf fun _ hx ↦ (hf_pos hx).le

/-- Every positive operator monotone function `f` on `(0, ∞)` admits a nonnegative right-hand limit
`x₀ ≥ 0` as `x → 0+`. -/
theorem exists_nonneg_tendsto_nhdsGT_zero {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) :
    ∃ x₀ ≥ 0, Tendsto f (𝓝[>] 0) (𝓝 x₀) :=
  ⟨rightLimitZero f, rightLimitZero_nonneg hf_pos, tendsto_nhdsGT_zero_rightLimitZero hf hf_pos⟩

/-- Concavity secant bound from `(0, f(0+))` through `(t, f t)`: for a positive operator monotone
function `f` on `(0, ∞)` and `0 < t ≤ s`, `f s ≤ (f t - rightLimitZero f) * s / t +
rightLimitZero f`. -/
theorem le_sub_rightLimitZero_mul_div_add {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    f s ≤ (f t - rightLimitZero f) * s / t + rightLimitZero f := by
  rcases hts.eq_or_lt with rfl | hts_lt
  · have ht0 : t ≠ 0 := ht.ne'
    have h_eq : (f t - rightLimitZero f) * t / t + rightLimitZero f = f t := by field_simp; ring
    exact h_eq.ge
  · have hs : 0 < s := ht.trans hts_lt
    have hconc : ConcaveOn ℝ (Ioi 0) f :=
      (hf.isOperatorMonotoneOrderOn (2 * 1)).concaveOn_Ioi zero_lt_one
    have hstep : ∀ u ∈ Ioo 0 t, f s - f t ≤ (f t - f u) / (t - u) * (s - t) := by
      intro u ⟨hu0, hut⟩
      have hslope := hconc.slope_anti_adjacent (x := u) (y := t) (z := s) hu0 hs hut hts_lt
      exact (div_le_iff₀ (sub_pos.mpr hts_lt)).mp hslope
    have htend_sub : Tendsto (fun u : ℝ ↦ t - u) (𝓝[>] 0) (𝓝 t) := by
      have hc : Tendsto (fun u : ℝ ↦ t - u) (𝓝 0) (𝓝 (t - 0)) :=
        continuousAt_const.sub continuousAt_id
      rw [sub_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have htend_rhs : Tendsto (fun u : ℝ ↦ (f t - f u) / (t - u) * (s - t)) (𝓝[>] 0)
        (𝓝 ((f t - rightLimitZero f) / t * (s - t))) :=
      (((tendsto_const_nhds.sub (tendsto_nhdsGT_zero_rightLimitZero hf hf_pos)).div
        htend_sub ht.ne').mul tendsto_const_nhds)
    have hlim : f s - f t ≤ (f t - rightLimitZero f) / t * (s - t) :=
      ge_of_tendsto htend_rhs (eventually_of_mem (Ioo_mem_nhdsGT ht) hstep)
    have ht0 : t ≠ 0 := ht.ne'
    have hident : (f t - rightLimitZero f) / t * (s - t) + f t =
        (f t - rightLimitZero f) * s / t + rightLimitZero f := by
      field_simp; ring
    linarith

/-- For any positive operator monotone function `f` on `(0, ∞)` and `0 < t ≤ s`,
`f s ≤ f t * s / t`. -/
theorem le_mul_div_of_le {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    f s ≤ f t * s / t := by
  have h1 := le_sub_rightLimitZero_mul_div_add hf hf_pos ht hts
  have h0 : 0 ≤ rightLimitZero f := rightLimitZero_nonneg hf_pos
  have hdiff : 0 ≤ rightLimitZero f * (s - t) / t :=
    div_nonneg (mul_nonneg h0 (sub_nonneg.mpr hts)) ht.le
  have ht0 : t ≠ 0 := ht.ne'
  have hident : f t * s / t - ((f t - rightLimitZero f) * s / t + rightLimitZero f) =
      rightLimitZero f * (s - t) / t := by
    field_simp; ring
  linarith

/-- **Barry Simon's inequality, Part (I)**: if `f` is operator monotone on `(0, ∞)`, maps `(0, ∞)`
into `(0, ∞)`, and `0 < t < s`, then `0 < f t ≤ f s ≤ f t * s / t`. -/
theorem le_and_le_mul_div_of_lt {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    0 < f t ∧ f t ≤ f s ∧ f s ≤ f t * s / t :=
  ⟨hf_pos ht, ((hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one) ht (ht.trans hts) hts.le,
    le_mul_div_of_le hf hf_pos ht hts.le⟩

/-- Non-strict version of Barry Simon's Part (I): for `0 < t ≤ s`,
`0 < f t ∧ f t ≤ f s ∧ f s ≤ f t * s / t`. -/
theorem le_and_le_mul_div_of_le {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    0 < f t ∧ f t ≤ f s ∧ f s ≤ f t * s / t :=
  ⟨hf_pos ht, ((hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one) ht (ht.trans_le hts) hts,
    le_mul_div_of_le hf hf_pos ht hts⟩

/-- Sharp lower bound for normalized positive operator monotone functions: if `f 1 = 1`, then
`min t 1 ≤ f t` for every `t > 0`. -/
theorem min_le_of_map_one {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1) {t : ℝ} (ht : 0 < t) :
    min t 1 ≤ f t := by
  rcases le_total t 1 with ht1 | h1t
  · rw [min_eq_left ht1]
    have h := le_mul_div_of_le hf hf_pos ht ht1
    rw [hf1, mul_one] at h
    simpa using (le_div_iff₀ ht).mp h
  · rw [min_eq_right h1t, ← hf1]
    exact ((hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one) zero_lt_one ht h1t

/-- Sharp upper bound for normalized positive operator monotone functions: if `f 1 = 1`, then
`f t ≤ max t 1` for every `t > 0`. -/
theorem le_max_of_map_one {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1) {t : ℝ} (ht : 0 < t) :
    f t ≤ max t 1 := by
  rcases le_total t 1 with ht1 | h1t
  · rw [max_eq_right ht1, ← hf1]
    exact ((hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one) ht zero_lt_one ht1
  · rw [max_eq_left h1t]
    have h := le_mul_div_of_le hf hf_pos zero_lt_one h1t
    simpa [hf1] using h

/-- Two-sided interval enclosure for normalized positive operator monotone functions: if `f 1 = 1`,
then `f t ∈ [min t 1, max t 1]` for every `t > 0`. -/
theorem mem_Icc_min_max_of_map_one {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1) {t : ℝ} (ht : 0 < t) :
    f t ∈ Icc (min t 1) (max t 1) :=
  ⟨min_le_of_map_one hf hf_pos hf1 ht, le_max_of_map_one hf hf_pos hf1 ht⟩

/-- **Barry Simon's inequality, Part (II)**: if `f` is operator monotone on `(0, ∞)`, maps `(0, ∞)`
into `(0, ∞)`, and satisfies `f 1 = 1`, then `f t ≤ t + 1` for every `t > 0`. -/
theorem le_add_one_of_map_one {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1) {t : ℝ} (ht : 0 < t) :
    f t ≤ t + 1 :=
  (le_max_of_map_one hf hf_pos hf1 ht).trans (max_le (by linarith) (by linarith))

/-- Non-strict version of Barry Simon's Part (III): if `f 1 = 1` and `0 < t ≤ s`, then
`0 ≤ f s - f t ≤ (1 + t⁻¹) * (s - t)`. -/
theorem sub_nonneg_and_le_one_add_inv_mul_of_le {f : ℝ → ℝ}
    (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f) (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1)
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    0 ≤ f s - f t ∧ f s - f t ≤ (1 + t⁻¹) * (s - t) := by
  have hs : 0 < s := ht.trans_le hts
  have hmono := ((hf.isOperatorMonotoneOrderOn 1).monotoneOn zero_lt_one) ht hs hts
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  have h1 := le_mul_div_of_le hf hf_pos ht hts
  have h2 := le_add_one_of_map_one hf hf_pos hf1 ht
  have ht0 : t ≠ 0 := ht.ne'
  have hsub1 : f s - f t ≤ f t / t * (s - t) := by
    have hident : f t * s / t - f t = f t / t * (s - t) := by field_simp
    linarith
  have hdiv : f t / t ≤ 1 + t⁻¹ := by
    calc
      f t / t ≤ (t + 1) / t := div_le_div_of_nonneg_right h2 ht.le
      _ = 1 + t⁻¹ := by rw [add_div, div_self ht0, one_div]
  exact hsub1.trans (mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hts))

/-- **Barry Simon's inequality, Part (III)**: if `f` is operator monotone on `(0, ∞)`, maps `(0, ∞)`
into `(0, ∞)`, satisfies `f 1 = 1`, and `0 < t < s`, then
`0 ≤ f s - f t ≤ (1 + t⁻¹) * (s - t)`. -/
theorem sub_nonneg_and_le_one_add_inv_mul {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1) {t s : ℝ} (ht : 0 < t) (hts : t < s) :
    0 ≤ f s - f t ∧ f s - f t ≤ (1 + t⁻¹) * (s - t) :=
  sub_nonneg_and_le_one_add_inv_mul_of_le hf hf_pos hf1 ht hts.le

/-- One-sided absolute difference bound for normalized positive operator monotone functions: for
`0 < t ≤ s`, `|f s - f t| ≤ (1 + t⁻¹) * (s - t)`. -/
theorem abs_sub_le_one_add_inv_mul_of_le {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    |f s - f t| ≤ (1 + t⁻¹) * (s - t) := by
  obtain ⟨hnn, hle⟩ := sub_nonneg_and_le_one_add_inv_mul_of_le hf hf_pos hf1 ht hts
  rwa [abs_of_nonneg hnn]

/-- Symmetric local Lipschitz bound for normalized positive operator monotone functions: for all
`t > 0` and `s > 0`, `|f s - f t| ≤ (1 + (min t s)⁻¹) * |s - t|`. -/
theorem abs_sub_le_of_map_one {f : ℝ → ℝ} (hf : IsOperatorMonotoneOn.{u} (Ioi 0) f)
    (hf_pos : MapsTo f (Ioi 0) (Ioi 0)) (hf1 : f 1 = 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    |f s - f t| ≤ (1 + (min t s)⁻¹) * |s - t| := by
  rcases le_total t s with hts | hst
  · rw [min_eq_left hts, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact abs_sub_le_one_add_inv_mul_of_le hf hf_pos hf1 ht hts
  · rw [min_eq_right hst, abs_sub_comm (f s) (f t), abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_sub_le_one_add_inv_mul_of_le hf hf_pos hf1 hs hst

end BarrySimonBounds

/-! ### Pointwise Evaluation Seminorm Neighborhoods on `ℝ → ℝ` -/

section PointwiseNeighborhoods

/-- Basic pointwise evaluation neighborhood around `f₀ : ℝ → ℝ` over a finite set `xs : Finset ℝ`
of evaluation points and radius `ε : ℝ`. -/
def pointwiseBasicNhds (f₀ : ℝ → ℝ) (xs : Finset ℝ) (ε : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∀ x ∈ xs, |f x - f₀ x| < ε}

/-- Definitional unfolding of `OperatorMonotone.pointwiseBasicNhds`. -/
theorem pointwiseBasicNhds_def (f₀ : ℝ → ℝ) (xs : Finset ℝ) (ε : ℝ) :
    pointwiseBasicNhds f₀ xs ε = {f : ℝ → ℝ | ∀ x ∈ xs, |f x - f₀ x| < ε} := rfl

@[simp, grind =]
theorem mem_pointwiseBasicNhds_iff {f₀ f : ℝ → ℝ} {xs : Finset ℝ} {ε : ℝ} :
    f ∈ pointwiseBasicNhds f₀ xs ε ↔ ∀ x ∈ xs, |f x - f₀ x| < ε := Iff.rfl

/-- Basic pointwise evaluation neighborhood `V(f₀ : |τ_{x₁}|, …, |τ_{x_n}|; ε)` around `f₀ : ℝ → ℝ`
at finite tuple `x : Fin n → ℝ` of evaluation points and radius `ε : ℝ`. -/
def pointwiseFinNhds (f₀ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∀ i : Fin n, |f (x i) - f₀ (x i)| < ε}

/-- Definitional unfolding of `OperatorMonotone.pointwiseFinNhds`. -/
theorem pointwiseFinNhds_def (f₀ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) :
    pointwiseFinNhds f₀ x ε = {f : ℝ → ℝ | ∀ i : Fin n, |f (x i) - f₀ (x i)| < ε} := rfl

@[simp, grind =]
theorem mem_pointwiseFinNhds_iff {f₀ f : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ} {ε : ℝ} :
    f ∈ pointwiseFinNhds f₀ x ε ↔ ∀ i : Fin n, |f (x i) - f₀ (x i)| < ε := Iff.rfl

/-- `pointwiseFinNhds f₀ x ε` coincides with `pointwiseBasicNhds f₀` over the finset image of `x`.
-/
theorem pointwiseFinNhds_eq_pointwiseBasicNhds (f₀ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) :
    pointwiseFinNhds f₀ x ε = pointwiseBasicNhds f₀ (Finset.univ.image x) ε := by
  ext f
  simp

/-- Center membership `f₀ ∈ pointwiseBasicNhds f₀ xs ε` for `ε > 0`. -/
theorem self_mem_pointwiseBasicNhds (f₀ : ℝ → ℝ) (xs : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    f₀ ∈ pointwiseBasicNhds f₀ xs ε := fun _ _ ↦ by
  simpa using hε

/-- Center membership `f₀ ∈ pointwiseFinNhds f₀ x ε` for `ε > 0`. -/
theorem self_mem_pointwiseFinNhds (f₀ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    f₀ ∈ pointwiseFinNhds f₀ x ε := fun _ ↦ by
  simpa using hε

/-- Every `pointwiseBasicNhds f₀ xs ε` is open in the product topology on `ℝ → ℝ`. -/
theorem isOpen_pointwiseBasicNhds (f₀ : ℝ → ℝ) (xs : Finset ℝ) (ε : ℝ) :
    IsOpen (pointwiseBasicNhds f₀ xs ε) := by
  have heq : pointwiseBasicNhds f₀ xs ε =
      ⋂ x ∈ xs, (fun f : ℝ → ℝ ↦ f x) ⁻¹' Metric.ball (f₀ x) ε := by
    ext f
    simp [Real.dist_eq]
  rw [heq]
  exact isOpen_biInter_finset fun x _ ↦ Metric.isOpen_ball.preimage (continuous_apply x)

/-- Every `pointwiseFinNhds f₀ x ε` is open in the product topology on `ℝ → ℝ`. -/
theorem isOpen_pointwiseFinNhds (f₀ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) :
    IsOpen (pointwiseFinNhds f₀ x ε) := by
  rw [pointwiseFinNhds_eq_pointwiseBasicNhds]
  exact isOpen_pointwiseBasicNhds f₀ _ ε

/-- Every `pointwiseBasicNhds f₀ xs ε` is convex in `ℝ → ℝ`. -/
theorem convex_pointwiseBasicNhds (f₀ : ℝ → ℝ) (xs : Finset ℝ) (ε : ℝ) :
    Convex ℝ (pointwiseBasicNhds f₀ xs ε) := by
  intro f hf g hg a b ha hb hab x hx
  rcases le_or_gt ε 0 with hε | hε
  · linarith [abs_nonneg (f x - f₀ x), hf x hx]
  · calc
      |(a • f + b • g) x - f₀ x| = |a * (f x - f₀ x) + b * (g x - f₀ x)| := by
        congr 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination f₀ x * hab
      _ ≤ |a * (f x - f₀ x)| + |b * (g x - f₀ x)| := abs_add_le _ _
      _ = a * |f x - f₀ x| + b * |g x - f₀ x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * ε + b * ε := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hg x hx
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hf x hx) ha_pos)
            (mul_le_mul_of_nonneg_left (hg x hx).le hb)
      _ = ε := by rw [← add_mul, hab, one_mul]

/-- Every `pointwiseFinNhds f₀ x ε` is convex in `ℝ → ℝ`. -/
theorem convex_pointwiseFinNhds (f₀ : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) :
    Convex ℝ (pointwiseFinNhds f₀ x ε) := by
  rw [pointwiseFinNhds_eq_pointwiseBasicNhds]
  exact convex_pointwiseBasicNhds f₀ _ ε

/-- The product topology on `ℝ → ℝ` has neighborhood basis at `f₀` given by
`pointwiseBasicNhds f₀ xs ε` over finite sets `xs : Finset ℝ` and radii `ε > 0`. -/
theorem hasBasis_nhds_pointwiseBasicNhds (f₀ : ℝ → ℝ) :
    (𝓝 f₀).HasBasis (fun p : Finset ℝ × ℝ ↦ 0 < p.2)
      (fun p ↦ pointwiseBasicNhds f₀ p.1 p.2) := by
  rw [Filter.hasBasis_iff]
  intro S
  constructor
  · intro hS
    rw [nhds_pi, Filter.mem_pi'] at hS
    obtain ⟨xs, t, ht, hsub⟩ := hS
    have hball : ∀ x ∈ xs, ∃ r > 0, Metric.ball (f₀ x) r ⊆ t x := fun x hx ↦
      Metric.mem_nhds_iff.mp (ht x)
    choose r hr_pos hr_sub using hball
    rcases xs.eq_empty_or_nonempty with rfl | hne
    · refine ⟨(∅, 1), zero_lt_one, fun f _ ↦ hsub ?_⟩
      simp
    · let ε : ℝ := xs.inf' hne fun x ↦ if hx : x ∈ xs then r x hx else 1
      have hε : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun x hx ↦ by simpa [hx] using hr_pos x hx
      refine ⟨(xs, ε), hε, fun f hf ↦ hsub fun x hx ↦ hr_sub x hx ?_⟩
      have hle : ε ≤ r x hx :=
        (Finset.inf'_le (f := fun y ↦ if hy : y ∈ xs then r y hy else 1) hx).trans_eq
          (dite_eq_left hx)
      rw [Metric.mem_ball, Real.dist_eq]
      exact (hf x hx).trans_le hle
  · rintro ⟨⟨xs, ε⟩, hε, hsub⟩
    exact Filter.mem_of_superset
      ((isOpen_pointwiseBasicNhds f₀ xs ε).mem_nhds (self_mem_pointwiseBasicNhds f₀ xs hε)) hsub

/-- The product topology on `ℝ → ℝ` has neighborhood basis at every `f₀ : ℝ → ℝ` given by the
pointwise evaluation seminorm neighborhoods `V(f₀ : |τ_{x₁}|, …, |τ_{x_n}|; ε)`. -/
theorem hasBasis_nhds_pointwiseFinNhds (f₀ : ℝ → ℝ) :
    (𝓝 f₀).HasBasis (fun p : (Σ n : ℕ, Fin n → ℝ) × ℝ ↦ 0 < p.2)
      (fun p ↦ pointwiseFinNhds f₀ p.1.2 p.2) := by
  rw [Filter.hasBasis_iff]
  intro S
  rw [(hasBasis_nhds_pointwiseBasicNhds f₀).mem_iff]
  constructor
  · rintro ⟨⟨xs, ε⟩, hε, hsub⟩
    let e : Fin xs.card ≃ xs := xs.equivFin.symm
    let x : Fin xs.card → ℝ := fun i ↦ (e i).1
    refine ⟨⟨⟨xs.card, x⟩, ε⟩, hε, fun f hf ↦ hsub fun y hy ↦ ?_⟩
    simpa [x] using hf (e.symm ⟨y, hy⟩)
  · rintro ⟨⟨⟨n, x⟩, ε⟩, hε, hsub⟩
    refine ⟨(Finset.univ.image x, ε), hε, ?_⟩
    rwa [← pointwiseFinNhds_eq_pointwiseBasicNhds]

end PointwiseNeighborhoods

/-! ### Normalized Positive Operator Monotone Sets (`P₁` on `ℝ → ℝ` and on `(0, ∞) → ℝ`) -/

section NormalizedSet

/-- The normalized positive operator monotone set `P₁ ⊆ ℝ → ℝ`, consisting of functions
`f : ℝ → ℝ` that are operator monotone on `(0, ∞)`, map `(0, ∞)` into `(0, ∞)`, satisfy `f 1 = 1`,
and vanish identically on `(-∞, 0]`. -/
def posOpMonotoneNormalizedSet : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | IsOperatorMonotoneOn.{0} (Ioi 0) f ∧
    MapsTo f (Ioi 0) (Ioi 0) ∧ f 1 = 1 ∧ ∀ x ≤ 0, f x = 0}

/-- Definitional unfolding of `OperatorMonotone.posOpMonotoneNormalizedSet`. -/
theorem posOpMonotoneNormalizedSet_def :
    posOpMonotoneNormalizedSet =
      {f : ℝ → ℝ | IsOperatorMonotoneOn.{0} (Ioi 0) f ∧
        MapsTo f (Ioi 0) (Ioi 0) ∧ f 1 = 1 ∧ ∀ x ≤ 0, f x = 0} :=
  rfl

@[simp, grind =]
theorem mem_posOpMonotoneNormalizedSet_iff {f : ℝ → ℝ} :
    f ∈ posOpMonotoneNormalizedSet ↔
      IsOperatorMonotoneOn.{0} (Ioi 0) f ∧
        MapsTo f (Ioi 0) (Ioi 0) ∧ f 1 = 1 ∧ ∀ x ≤ 0, f x = 0 :=
  Iff.rfl

/-- Universe-polymorphic membership characterization of `posOpMonotoneNormalizedSet`: operator
monotonicity on `(0, ∞)` at universe `0` is equivalent to operator monotonicity at any universe
`u`. -/
theorem mem_posOpMonotoneNormalizedSet_iff_univ {f : ℝ → ℝ} :
    f ∈ posOpMonotoneNormalizedSet ↔
      IsOperatorMonotoneOn.{u} (Ioi 0) f ∧
        MapsTo f (Ioi 0) (Ioi 0) ∧ f 1 = 1 ∧ ∀ x ≤ 0, f x = 0 := by
  rw [mem_posOpMonotoneNormalizedSet_iff,
    isOperatorMonotoneOn_iff_zero_of_isOpen_convex.{u} isOpen_Ioi (convex_Ioi 0)]

/-- Every `f ∈ posOpMonotoneNormalizedSet` is operator monotone on `(0, ∞)` across `C⋆`-algebras in
any universe `u`. -/
theorem isOperatorMonotoneOn_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) : IsOperatorMonotoneOn.{u} (Ioi 0) f :=
  (isOperatorMonotoneOn_iff_zero_of_isOpen_convex.{u} isOpen_Ioi (convex_Ioi 0)).mpr hf.1

/-- Every `f ∈ posOpMonotoneNormalizedSet` maps `(0, ∞)` into `(0, ∞)`. -/
theorem mapsTo_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) : MapsTo f (Ioi 0) (Ioi 0) :=
  hf.2.1

/-- Strict positivity on `(0, ∞)` for `f ∈ posOpMonotoneNormalizedSet`. -/
theorem pos_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) {x : ℝ} (hx : 0 < x) : 0 < f x :=
  hf.2.1 hx

/-- Normalization `f 1 = 1` for `f ∈ posOpMonotoneNormalizedSet`. -/
theorem apply_one_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) : f 1 = 1 :=
  hf.2.2.1

/-- Zero-extension condition `f x = 0` for `x ≤ 0` and `f ∈ posOpMonotoneNormalizedSet`. -/
theorem apply_eq_zero_of_mem_posOpMonotoneNormalizedSet {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) {x : ℝ} (hx : x ≤ 0) : f x = 0 :=
  hf.2.2.2 x hx

/-- The zero-extended constant-`1` function on `(0, ∞)` belongs to `posOpMonotoneNormalizedSet`. -/
theorem const_one_mem_posOpMonotoneNormalizedSet :
    (fun x : ℝ ↦ if 0 < x then (1 : ℝ) else 0) ∈ posOpMonotoneNormalizedSet := by
  refine ⟨(isOperatorMonotoneOn_const (Ioi 0) 1).congr fun x (hx : 0 < x) ↦ ?_,
    fun x (hx : 0 < x) ↦ ?_, by simp, fun x hx ↦ ite_eq_right (not_lt.mpr hx)⟩
  · simp [hx]
  · simp [hx]

/-- The zero-extended identity function on `(0, ∞)` belongs to `posOpMonotoneNormalizedSet`. -/
theorem id_mem_posOpMonotoneNormalizedSet :
    (fun x : ℝ ↦ if 0 < x then x else 0) ∈ posOpMonotoneNormalizedSet := by
  refine ⟨(isOperatorMonotoneOn_id (Ioi 0)).congr fun x (hx : 0 < x) ↦ ?_,
    fun x (hx : 0 < x) ↦ ?_, by simp, fun x hx ↦ ite_eq_right (not_lt.mpr hx)⟩
  · simp [hx]
  · simp [hx]

/-- `posOpMonotoneNormalizedSet` is nonempty. -/
theorem nonempty_posOpMonotoneNormalizedSet : posOpMonotoneNormalizedSet.Nonempty :=
  ⟨_, const_one_mem_posOpMonotoneNormalizedSet⟩

/-- `posOpMonotoneNormalizedSet` contains at least two distinct functions. -/
theorem nontrivial_posOpMonotoneNormalizedSet : posOpMonotoneNormalizedSet.Nontrivial := by
  refine ⟨_, const_one_mem_posOpMonotoneNormalizedSet, _, id_mem_posOpMonotoneNormalizedSet, ?_⟩
  intro h
  have h2 := congr_fun h 2
  norm_num at h2

/-- Canonical zero-extension of a function `g : Ioi (0 : ℝ) → ℝ` on the positive half-line to
`ℝ → ℝ`, equal to `g ⟨x, hx⟩` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def extendIoiZero (g : Ioi (0 : ℝ) → ℝ) (x : ℝ) : ℝ :=
  if hx : 0 < x then g ⟨x, hx⟩ else 0

/-- Definitional unfolding of `OperatorMonotone.extendIoiZero`. -/
theorem extendIoiZero_def (g : Ioi (0 : ℝ) → ℝ) (x : ℝ) :
    extendIoiZero g x = if hx : 0 < x then g ⟨x, hx⟩ else 0 := rfl

@[simp, grind =]
theorem extendIoiZero_coe (g : Ioi (0 : ℝ) → ℝ) (x : Ioi (0 : ℝ)) :
    extendIoiZero g x.1 = g x := dite_eq_left x.2

/-- Evaluation of `extendIoiZero g` at `x > 0`. -/
theorem extendIoiZero_of_pos (g : Ioi (0 : ℝ) → ℝ) {x : ℝ} (hx : 0 < x) :
    extendIoiZero g x = g ⟨x, hx⟩ := dite_eq_left hx

/-- Evaluation of `extendIoiZero g` at `x ≤ 0`. -/
theorem extendIoiZero_of_nonpos (g : Ioi (0 : ℝ) → ℝ) {x : ℝ} (hx : x ≤ 0) :
    extendIoiZero g x = 0 := dite_eq_right (not_lt.mpr hx)

/-- Continuous linear zero-extension operator `(Ioi (0 : ℝ) → ℝ) →L[ℝ] (ℝ → ℝ)`. -/
noncomputable def extendIoiZeroCLM : (Ioi (0 : ℝ) → ℝ) →L[ℝ] (ℝ → ℝ) where
  toFun := extendIoiZero
  map_add' f g := by
    ext x; by_cases hx : 0 < x <;> simp [extendIoiZero_def, hx]
  map_smul' c f := by
    ext x; by_cases hx : 0 < x <;> simp [extendIoiZero_def, hx]
  cont := continuous_pi fun x ↦ by
    by_cases hx : 0 < x
    · simpa [extendIoiZero_def, hx] using continuous_apply (⟨x, hx⟩ : Ioi (0 : ℝ))
    · simpa [extendIoiZero_def, hx] using continuous_const

/-- Definitional unfolding of `OperatorMonotone.extendIoiZeroCLM`. -/
theorem extendIoiZeroCLM_def (g : Ioi (0 : ℝ) → ℝ) :
    extendIoiZeroCLM g = extendIoiZero g :=
  rfl

@[simp, grind =]
theorem extendIoiZeroCLM_apply (g : Ioi (0 : ℝ) → ℝ) (x : ℝ) :
    extendIoiZeroCLM g x = extendIoiZero g x :=
  rfl

/-- Continuous linear restriction operator `(ℝ → ℝ) →L[ℝ] (Ioi (0 : ℝ) → ℝ)` onto the positive
half-line. -/
def restrictIoiCLM : (ℝ → ℝ) →L[ℝ] (Ioi (0 : ℝ) → ℝ) where
  toFun f x := f x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun x ↦ continuous_apply x.1

/-- Definitional unfolding of `OperatorMonotone.restrictIoiCLM`. -/
theorem restrictIoiCLM_def (f : ℝ → ℝ) (x : Ioi (0 : ℝ)) :
    restrictIoiCLM f x = f x.1 :=
  rfl

@[simp, grind =]
theorem restrictIoiCLM_apply (f : ℝ → ℝ) (x : Ioi (0 : ℝ)) :
    restrictIoiCLM f x = f x.1 :=
  rfl

@[simp, grind =]
theorem restrictIoiCLM_extendIoiZeroCLM (g : Ioi (0 : ℝ) → ℝ) :
    restrictIoiCLM (extendIoiZeroCLM g) = g := by
  ext x
  simp

/-- Intrinsic positive half-line model of `P₁` inside `Ioi (0 : ℝ) → ℝ`, consisting of functions
`g : Ioi (0 : ℝ) → ℝ` that are operator monotone on `(0, ∞)`, strictly positive everywhere on
`(0, ∞)`, and normalized by `g ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 1`. -/
def posOpMonotoneNormalizedIoi : Set (Ioi (0 : ℝ) → ℝ) :=
  {g : Ioi (0 : ℝ) → ℝ | IsOperatorMonotoneOn.{0} (Ioi 0) (extendIoiZero g) ∧
    (∀ x : Ioi (0 : ℝ), 0 < g x) ∧ g ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 1}

/-- Definitional unfolding of `OperatorMonotone.posOpMonotoneNormalizedIoi`. -/
theorem posOpMonotoneNormalizedIoi_def :
    posOpMonotoneNormalizedIoi =
      {g : Ioi (0 : ℝ) → ℝ | IsOperatorMonotoneOn.{0} (Ioi 0) (extendIoiZero g) ∧
        (∀ x : Ioi (0 : ℝ), 0 < g x) ∧ g ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 1} :=
  rfl

@[simp, grind =]
theorem mem_posOpMonotoneNormalizedIoi_iff {g : Ioi (0 : ℝ) → ℝ} :
    g ∈ posOpMonotoneNormalizedIoi ↔
      IsOperatorMonotoneOn.{0} (Ioi 0) (extendIoiZero g) ∧
        (∀ x : Ioi (0 : ℝ), 0 < g x) ∧ g ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 1 :=
  Iff.rfl

/-- Extension-independent characterization of `posOpMonotoneNormalizedIoi`: `g` belongs to
`posOpMonotoneNormalizedIoi` iff `g` is strictly positive on `(0, ∞)`,
`g ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 1`, and every extension `h : ℝ → ℝ` of `g` off `(0, ∞)` satisfies
`IsOperatorMonotoneOn.{u} (Ioi 0) h`. -/
theorem mem_posOpMonotoneNormalizedIoi_iff_forall_ext {g : Ioi (0 : ℝ) → ℝ} :
    g ∈ posOpMonotoneNormalizedIoi ↔
      (∀ h : ℝ → ℝ, (∀ x : Ioi (0 : ℝ), h x.1 = g x) → IsOperatorMonotoneOn.{u} (Ioi 0) h) ∧
        (∀ x : Ioi (0 : ℝ), 0 < g x) ∧ g ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 1 := by
  rw [mem_posOpMonotoneNormalizedIoi_iff,
    ← isOperatorMonotoneOn_iff_zero_of_isOpen_convex.{u} isOpen_Ioi (convex_Ioi 0)]
  refine and_congr_left' ⟨fun hg h hh ↦ hg.congr fun x hx ↦ ?_, fun H ↦ H _ fun x ↦ ?_⟩
  · rw [extendIoiZero_of_pos g hx, ← hh ⟨x, hx⟩]
  · exact extendIoiZero_coe g x

/-- `extendIoiZeroCLM g` belongs to `posOpMonotoneNormalizedSet` iff `g` belongs to
`posOpMonotoneNormalizedIoi`. -/
theorem extendIoiZeroCLM_mem_posOpMonotoneNormalizedSet_iff {g : Ioi (0 : ℝ) → ℝ} :
    extendIoiZeroCLM g ∈ posOpMonotoneNormalizedSet ↔ g ∈ posOpMonotoneNormalizedIoi := by
  rw [mem_posOpMonotoneNormalizedSet_iff, mem_posOpMonotoneNormalizedIoi_iff]
  refine ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, fun x ↦ ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ?_, ?_, ?_⟩⟩
  · simpa using h2 x.2
  · simpa [extendIoiZero_of_pos g zero_lt_one] using h3
  · intro x hx
    simpa [extendIoiZero_of_pos g hx] using h2 ⟨x, hx⟩
  · simpa [extendIoiZero_of_pos g zero_lt_one] using h3
  · intro x hx
    exact extendIoiZero_of_nonpos g hx

/-- Restricting any `f ∈ posOpMonotoneNormalizedSet` to `(0, ∞)` lands in
`posOpMonotoneNormalizedIoi`. -/
theorem restrictIoiCLM_mem_posOpMonotoneNormalizedIoi {f : ℝ → ℝ}
    (hf : f ∈ posOpMonotoneNormalizedSet) : restrictIoiCLM f ∈ posOpMonotoneNormalizedIoi := by
  have hext : extendIoiZero (restrictIoiCLM f) = f := by
    ext x
    by_cases hx : 0 < x
    · simp [extendIoiZero_of_pos _ hx]
    · rw [extendIoiZero_of_nonpos _ (not_lt.mp hx), hf.2.2.2 x (not_lt.mp hx)]
  exact ⟨hext.symm ▸ hf.1, fun x ↦ hf.2.1 x.2, hf.2.2.1⟩

/-- `posOpMonotoneNormalizedIoi` is nonempty. -/
theorem nonempty_posOpMonotoneNormalizedIoi : posOpMonotoneNormalizedIoi.Nonempty :=
  ⟨restrictIoiCLM (fun x : ℝ ↦ if 0 < x then 1 else 0),
    restrictIoiCLM_mem_posOpMonotoneNormalizedIoi const_one_mem_posOpMonotoneNormalizedSet⟩

/-- Image identity `extendIoiZeroCLM '' posOpMonotoneNormalizedIoi = posOpMonotoneNormalizedSet`. -/
theorem image_extendIoiZeroCLM_posOpMonotoneNormalizedIoi :
    extendIoiZeroCLM '' posOpMonotoneNormalizedIoi = posOpMonotoneNormalizedSet := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact extendIoiZeroCLM_mem_posOpMonotoneNormalizedSet_iff.mpr hg
  · intro hf
    refine ⟨restrictIoiCLM f, restrictIoiCLM_mem_posOpMonotoneNormalizedIoi hf, ?_⟩
    ext x
    by_cases hx : 0 < x
    · simp [extendIoiZero_of_pos _ hx]
    · rw [extendIoiZeroCLM_apply, extendIoiZero_of_nonpos _ (not_lt.mp hx),
        hf.2.2.2 x (not_lt.mp hx)]

/-- Image identity `restrictIoiCLM '' posOpMonotoneNormalizedSet = posOpMonotoneNormalizedIoi`. -/
theorem image_restrictIoiCLM_posOpMonotoneNormalizedSet :
    restrictIoiCLM '' posOpMonotoneNormalizedSet = posOpMonotoneNormalizedIoi := by
  ext g
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact restrictIoiCLM_mem_posOpMonotoneNormalizedIoi hf
  · intro hg
    exact ⟨extendIoiZeroCLM g,
      extendIoiZeroCLM_mem_posOpMonotoneNormalizedSet_iff.mpr hg,
      restrictIoiCLM_extendIoiZeroCLM g⟩

/-- Canonical homeomorphism between the intrinsic half-line space `↥posOpMonotoneNormalizedIoi` and
the zero-extended space `↥posOpMonotoneNormalizedSet` induced by `extendIoiZeroCLM` and
`restrictIoiCLM`. -/
noncomputable def posOpMonotoneNormalizedHomeomorph :
    ↥posOpMonotoneNormalizedIoi ≃ₜ ↥posOpMonotoneNormalizedSet where
  toFun g := ⟨extendIoiZeroCLM g.1,
    extendIoiZeroCLM_mem_posOpMonotoneNormalizedSet_iff.mpr g.2⟩
  invFun f := ⟨restrictIoiCLM f.1, restrictIoiCLM_mem_posOpMonotoneNormalizedIoi f.2⟩
  left_inv g := Subtype.ext (restrictIoiCLM_extendIoiZeroCLM g.1)
  right_inv f := Subtype.ext <| by
    ext x
    change extendIoiZero (restrictIoiCLM f.1) x = f.1 x
    by_cases hx : 0 < x
    · simp [extendIoiZero_of_pos _ hx]
    · rw [extendIoiZero_of_nonpos _ (not_lt.mp hx), f.2.2.2.2 x (not_lt.mp hx)]
  continuous_toFun :=
    (extendIoiZeroCLM.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (restrictIoiCLM.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem posOpMonotoneNormalizedHomeomorph_apply (g : ↥posOpMonotoneNormalizedIoi) :
    (posOpMonotoneNormalizedHomeomorph g : ℝ → ℝ) = extendIoiZeroCLM g.1 :=
  rfl

@[simp, grind =]
theorem posOpMonotoneNormalizedHomeomorph_symm_apply (f : ↥posOpMonotoneNormalizedSet) :
    (posOpMonotoneNormalizedHomeomorph.symm f : Ioi (0 : ℝ) → ℝ) = restrictIoiCLM f.1 :=
  rfl

end NormalizedSet

/-! ### Convexity, Compactness, Metrizability, and Borel Structure of `P₁` -/

section TopologyAndChoquet

/-- `posOpMonotoneNormalizedSet` is a convex subset of `ℝ → ℝ`. -/
theorem convex_posOpMonotoneNormalizedSet : Convex ℝ posOpMonotoneNormalizedSet := by
  intro f hf g hg a b ha hb hab
  refine ⟨(hf.1.smul ha).add isOpen_Ioi (hg.1.smul hb), fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · change 0 < a * f x + b * g x
    have hfx : 0 < f x := hf.2.1 hx
    have hgx : 0 < g x := hg.2.1 hx
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hgx
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hfx) (mul_nonneg hb hgx.le)
  · simp [hf.2.2.1, hg.2.2.1, hab]
  · simp [hf.2.2.2 x hx, hg.2.2.2 x hx]

/-- `posOpMonotoneNormalizedIoi` is a convex subset of `Ioi (0 : ℝ) → ℝ`. -/
theorem convex_posOpMonotoneNormalizedIoi : Convex ℝ posOpMonotoneNormalizedIoi := by
  rw [← image_restrictIoiCLM_posOpMonotoneNormalizedSet]
  exact convex_posOpMonotoneNormalizedSet.linear_image restrictIoiCLM.toLinearMap

/-- `posOpMonotoneNormalizedSet` is closed in the product topology on `ℝ → ℝ`. -/
theorem isClosed_posOpMonotoneNormalizedSet : IsClosed posOpMonotoneNormalizedSet := by
  rw [isClosed_iff_clusterPt]
  intro f hf_cl
  let l : Filter (ℝ → ℝ) := 𝓝 f ⊓ 𝓟 posOpMonotoneNormalizedSet
  have : l.NeBot := hf_cl
  have hmem : posOpMonotoneNormalizedSet ∈ l :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have htend : ∀ x : ℝ, Tendsto (fun g : ℝ → ℝ ↦ g x) l (𝓝 (f x)) := fun x ↦
    (continuous_apply x).continuousAt.tendsto.mono_left inf_le_left
  refine ⟨isOperatorMonotoneOn_of_tendsto isOpen_Ioi (convex_Ioi 0)
      (Filter.eventually_of_mem hmem fun g hg ↦ hg.1) (fun t _ ↦ htend t),
    fun t (ht : 0 < t) ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · have hmin : min t 1 ≤ f t :=
      ge_of_tendsto (htend t) (Filter.eventually_of_mem hmem fun g hg ↦
        min_le_of_map_one hg.1 hg.2.1 hg.2.2.1 ht)
    exact (lt_min ht zero_lt_one).trans_le hmin
  · exact tendsto_nhds_unique (htend 1)
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem hmem fun g hg ↦ hg.2.2.1.symm))
  · exact tendsto_nhds_unique (htend x)
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem hmem fun g hg ↦ (hg.2.2.2 x hx).symm))

/-- Pointwise limits of sequences in `posOpMonotoneNormalizedSet` remain in
`posOpMonotoneNormalizedSet`. -/
theorem mem_posOpMonotoneNormalizedSet_of_tendsto {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n : ℕ, F n ∈ posOpMonotoneNormalizedSet)
    (hlim : ∀ x : ℝ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    f ∈ posOpMonotoneNormalizedSet :=
  isClosed_posOpMonotoneNormalizedSet.mem_of_tendsto (tendsto_pi_nhds.mpr hlim)
    (Filter.Eventually.of_forall hF)

/-- `posOpMonotoneNormalizedSet` is compact in the product topology on `ℝ → ℝ`. -/
theorem isCompact_posOpMonotoneNormalizedSet : IsCompact posOpMonotoneNormalizedSet := by
  let box : Set (ℝ → ℝ) := univ.pi fun x : ℝ ↦ if 0 < x then Icc (min x 1) (x + 1) else Icc 0 0
  have hbox : IsCompact box := isCompact_univ_pi fun x ↦ by
    split_ifs <;> exact isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_posOpMonotoneNormalizedSet fun f hf x _ ↦ ?_
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte, mem_Icc]
    exact ⟨min_le_of_map_one hf.1 hf.2.1 hf.2.2.1 hx,
      le_add_one_of_map_one hf.1 hf.2.1 hf.2.2.1 hx⟩
  · simp [hx, hf.2.2.2 x (not_lt.mp hx)]

/-- Subtype compactness instance for `↥posOpMonotoneNormalizedSet`. -/
instance instCompactSpacePosOpMonotoneNormalizedSet : CompactSpace ↥posOpMonotoneNormalizedSet :=
  isCompact_iff_compactSpace.mp isCompact_posOpMonotoneNormalizedSet

/-- `posOpMonotoneNormalizedIoi` is compact in the product topology on `Ioi (0 : ℝ) → ℝ`. -/
theorem isCompact_posOpMonotoneNormalizedIoi : IsCompact posOpMonotoneNormalizedIoi := by
  rw [← image_restrictIoiCLM_posOpMonotoneNormalizedSet]
  exact isCompact_posOpMonotoneNormalizedSet.image restrictIoiCLM.continuous

/-- `posOpMonotoneNormalizedIoi` is closed in `Ioi (0 : ℝ) → ℝ`. -/
theorem isClosed_posOpMonotoneNormalizedIoi : IsClosed posOpMonotoneNormalizedIoi :=
  isCompact_posOpMonotoneNormalizedIoi.isClosed

/-- Subtype compactness instance for `↥posOpMonotoneNormalizedIoi`. -/
instance instCompactSpacePosOpMonotoneNormalizedIoi : CompactSpace ↥posOpMonotoneNormalizedIoi :=
  isCompact_iff_compactSpace.mp isCompact_posOpMonotoneNormalizedIoi

/-- Restriction of a normalized positive operator monotone function `f ∈ posOpMonotoneNormalizedSet`
to positive rational numbers `q ∈ {q : ℚ // 0 < q}`. -/
def ratEval (f : ↥posOpMonotoneNormalizedSet) (q : {q : ℚ // 0 < q}) : ℝ :=
  f.1 (q.1 : ℝ)

/-- Definitional unfolding of `OperatorMonotone.ratEval`. -/
theorem ratEval_def (f : ↥posOpMonotoneNormalizedSet) (q : {q : ℚ // 0 < q}) :
    ratEval f q = f.1 (q.1 : ℝ) :=
  rfl

@[simp, grind =]
theorem ratEval_apply (f : ↥posOpMonotoneNormalizedSet) (q : {q : ℚ // 0 < q}) :
    ratEval f q = f.1 (q.1 : ℝ) :=
  rfl

/-- Positive-rational evaluation `ratEval` is continuous. -/
theorem continuous_ratEval : Continuous ratEval :=
  continuous_pi fun q ↦ (continuous_apply (q.1 : ℝ)).comp continuous_subtype_val

/-- Positive-rational evaluation `ratEval` is injective on `↥posOpMonotoneNormalizedSet`. -/
theorem injective_ratEval : Function.Injective ratEval := by
  intro f g hfg
  ext x
  by_cases hx : 0 < x
  · refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    have h1x : 0 < 1 + x⁻¹ := by positivity
    have hstep_pos : 0 < (ε / 2) / (1 + x⁻¹) := div_pos (half_pos hε) h1x
    obtain ⟨p, hxp, hp_lt⟩ := exists_rat_btwn (lt_add_of_pos_right x hstep_pos)
    have hp_pos : 0 < p := Rat.cast_pos.mp (hx.trans hxp)
    have hfp_gp : f.1 (p : ℝ) = g.1 (p : ℝ) := congr_fun hfg ⟨p, hp_pos⟩
    have hdiff_lt : (1 + x⁻¹) * ((p : ℝ) - x) < ε / 2 := by
      have hsub : (p : ℝ) - x < (ε / 2) / (1 + x⁻¹) := by linarith
      calc
        (1 + x⁻¹) * ((p : ℝ) - x) < (1 + x⁻¹) * ((ε / 2) / (1 + x⁻¹)) :=
          mul_lt_mul_of_pos_left hsub h1x
        _ = ε / 2 := mul_div_cancel₀ _ h1x.ne'
    have hbf := (sub_nonneg_and_le_one_add_inv_mul f.2.1 f.2.2.1 f.2.2.2.1 hx hxp)
    have hbg := (sub_nonneg_and_le_one_add_inv_mul g.2.1 g.2.2.1 g.2.2.2.1 hx hxp)
    calc
      |f.1 x - g.1 x| = |(g.1 (p : ℝ) - g.1 x) - (f.1 (p : ℝ) - f.1 x)| := by
        rw [hfp_gp]; ring_nf
      _ ≤ |g.1 (p : ℝ) - g.1 x| + |f.1 (p : ℝ) - f.1 x| := abs_sub _ _
      _ = (g.1 (p : ℝ) - g.1 x) + (f.1 (p : ℝ) - f.1 x) := by
        rw [abs_of_nonneg hbg.1, abs_of_nonneg hbf.1]
      _ ≤ ε := by linarith [hbf.2, hbg.2]
  · rw [f.2.2.2.2 x (not_lt.mp hx), g.2.2.2.2 x (not_lt.mp hx)]

/-- `ratEval` embeds `↥posOpMonotoneNormalizedSet` as a closed subspace of `{q : ℚ // 0 < q} → ℝ`.
-/
theorem isClosedEmbedding_ratEval : Topology.IsClosedEmbedding ratEval :=
  continuous_ratEval.isClosedEmbedding injective_ratEval

/-- `↥posOpMonotoneNormalizedSet` has a second-countable subspace topology. -/
instance instSecondCountableTopologyPosOpMonotoneNormalizedSet :
    SecondCountableTopology ↥posOpMonotoneNormalizedSet :=
  isClosedEmbedding_ratEval.isEmbedding.secondCountableTopology

/-- `↥posOpMonotoneNormalizedSet` is a regular topological space. -/
theorem regularSpace_posOpMonotoneNormalizedSet : RegularSpace ↥posOpMonotoneNormalizedSet :=
  inferInstance

/-- `↥posOpMonotoneNormalizedSet` is metrizable in the subspace topology inherited from `ℝ → ℝ`. -/
instance instMetrizableSpacePosOpMonotoneNormalizedSet :
    TopologicalSpace.MetrizableSpace ↥posOpMonotoneNormalizedSet :=
  isClosedEmbedding_ratEval.isEmbedding.metrizableSpace

/-- Theorem export of metrizability for `↥posOpMonotoneNormalizedSet`. -/
theorem metrizableSpace_posOpMonotoneNormalizedSet :
    TopologicalSpace.MetrizableSpace ↥posOpMonotoneNormalizedSet :=
  inferInstance

/-- `posOpMonotoneNormalizedSet` is sequentially compact in `ℝ → ℝ`. -/
theorem isSeqCompact_posOpMonotoneNormalizedSet : IsSeqCompact posOpMonotoneNormalizedSet :=
  isSeqCompact_iff_seqCompactSpace.mpr inferInstance

/-- The subtype measurable space on `↥posOpMonotoneNormalizedSet` inherited from the product
`σ`-algebra on `ℝ → ℝ` coincides with its Borel `σ`-algebra `borel ↥posOpMonotoneNormalizedSet`. -/
instance instBorelSpacePosOpMonotoneNormalizedSet : BorelSpace ↥posOpMonotoneNormalizedSet where
  measurable_eq := by
    refine le_antisymm ?_ ?_
    · rw [borel_comap]
      exact MeasurableSpace.comap_mono pi_le_borel_pi
    · have hmeas : Measurable ratEval :=
        Measurable.of_eval fun q : {q : ℚ // 0 < q} ↦
          (measurable_pi_apply (q.1 : ℝ)).comp measurable_subtype_coe
      have hborel : borel ↥posOpMonotoneNormalizedSet =
          MeasurableSpace.comap ratEval (borel ({q : ℚ // 0 < q} → ℝ)) := by
        rw [← borel_comap, ← isClosedEmbedding_ratEval.isInducing.eq_induced]
      rw [hborel, ← (Pi.borelSpace : BorelSpace ({q : ℚ // 0 < q} → ℝ)).measurable_eq]
      exact hmeas.comap_le

/-- `↥posOpMonotoneNormalizedIoi` has a second-countable subspace topology. -/
instance instSecondCountableTopologyPosOpMonotoneNormalizedIoi :
    SecondCountableTopology ↥posOpMonotoneNormalizedIoi :=
  posOpMonotoneNormalizedHomeomorph.isEmbedding.secondCountableTopology

/-- `↥posOpMonotoneNormalizedIoi` is a regular topological space. -/
theorem regularSpace_posOpMonotoneNormalizedIoi : RegularSpace ↥posOpMonotoneNormalizedIoi :=
  inferInstance

/-- `↥posOpMonotoneNormalizedIoi` is metrizable in the subspace topology inherited from
`Ioi (0 : ℝ) → ℝ`. -/
instance instMetrizableSpacePosOpMonotoneNormalizedIoi :
    TopologicalSpace.MetrizableSpace ↥posOpMonotoneNormalizedIoi :=
  posOpMonotoneNormalizedHomeomorph.isEmbedding.metrizableSpace

/-- Theorem export of metrizability for `↥posOpMonotoneNormalizedIoi`. -/
theorem metrizableSpace_posOpMonotoneNormalizedIoi :
    TopologicalSpace.MetrizableSpace ↥posOpMonotoneNormalizedIoi :=
  inferInstance

/-- `posOpMonotoneNormalizedIoi` is sequentially compact in `Ioi (0 : ℝ) → ℝ`. -/
theorem isSeqCompact_posOpMonotoneNormalizedIoi : IsSeqCompact posOpMonotoneNormalizedIoi :=
  isSeqCompact_iff_seqCompactSpace.mpr inferInstance

/-- The subtype measurable space on `↥posOpMonotoneNormalizedIoi` inherited from the product
`σ`-algebra on `Ioi (0 : ℝ) → ℝ` coincides with its Borel `σ`-algebra. -/
instance instBorelSpacePosOpMonotoneNormalizedIoi : BorelSpace ↥posOpMonotoneNormalizedIoi where
  measurable_eq := by
    refine le_antisymm ?_ ?_
    · rw [borel_comap]
      exact MeasurableSpace.comap_mono pi_le_borel_pi
    · let ratEvalIoi : ↥posOpMonotoneNormalizedIoi → ({q : ℚ // 0 < q} → ℝ) :=
        ratEval ∘ posOpMonotoneNormalizedHomeomorph
      have hmeas : Measurable ratEvalIoi :=
        Measurable.of_eval fun q : {q : ℚ // 0 < q} ↦ by
          have hq : 0 < (q.1 : ℝ) := Rat.cast_pos.mpr q.2
          have heq : (fun f : ↥posOpMonotoneNormalizedIoi ↦ ratEvalIoi f q) =
              fun f ↦ f.1 ⟨(q.1 : ℝ), mem_Ioi.mpr hq⟩ := by
            ext f
            exact extendIoiZero_of_pos f.1 hq
          rw [heq]
          exact (measurable_pi_apply _).comp measurable_subtype_coe
      have hind : Topology.IsInducing ratEvalIoi :=
        isClosedEmbedding_ratEval.isInducing.comp posOpMonotoneNormalizedHomeomorph.isInducing
      have hborel : borel ↥posOpMonotoneNormalizedIoi =
          MeasurableSpace.comap ratEvalIoi (borel ({q : ℚ // 0 < q} → ℝ)) := by
        rw [← borel_comap, ← hind.eq_induced]
      rw [hborel, ← (Pi.borelSpace : BorelSpace ({q : ℚ // 0 < q} → ℝ)).measurable_eq]
      exact hmeas.comap_le

/-- **Metrizability, compactness, and convexity of `P₁` in `ℝ → ℝ`**: the set
`posOpMonotoneNormalizedSet` of normalized positive operator monotone functions is metrizable,
compact, and convex in the subspace topology inherited from `ℝ → ℝ`, whose neighborhood basis at
each `f₀ : ℝ → ℝ` consists of the pointwise evaluation neighborhoods `pointwiseFinNhds f₀ x ε`. -/
theorem metrizable_isCompact_convex_posOpMonotoneNormalizedSet :
    TopologicalSpace.MetrizableSpace ↥posOpMonotoneNormalizedSet ∧
      IsCompact posOpMonotoneNormalizedSet ∧
      Convex ℝ posOpMonotoneNormalizedSet ∧
      ∀ f₀ : ℝ → ℝ, (𝓝 f₀).HasBasis (fun p : (Σ n : ℕ, Fin n → ℝ) × ℝ ↦ 0 < p.2)
        (fun p ↦ pointwiseFinNhds f₀ p.1.2 p.2) :=
  ⟨metrizableSpace_posOpMonotoneNormalizedSet, isCompact_posOpMonotoneNormalizedSet,
    convex_posOpMonotoneNormalizedSet, hasBasis_nhds_pointwiseFinNhds⟩

/-- **Metrizability, compactness, and convexity of `P₁` on `(0, ∞)`**: the intrinsic half-line set
`posOpMonotoneNormalizedIoi` is metrizable, compact, and convex in `Ioi (0 : ℝ) → ℝ`. -/
theorem metrizable_isCompact_convex_posOpMonotoneNormalizedIoi :
    TopologicalSpace.MetrizableSpace ↥posOpMonotoneNormalizedIoi ∧
      IsCompact posOpMonotoneNormalizedIoi ∧
      Convex ℝ posOpMonotoneNormalizedIoi :=
  ⟨metrizableSpace_posOpMonotoneNormalizedIoi, isCompact_posOpMonotoneNormalizedIoi,
    convex_posOpMonotoneNormalizedIoi⟩

end TopologyAndChoquet

end OperatorMonotone

end Papers.arxiv_2510_00121
