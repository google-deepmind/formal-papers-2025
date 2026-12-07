module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Djameleddine Belgoumri, Mohamed
   Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal, "Rolling Ball Optimizer: Learning by
   ironing out loss landscape wrinkles", arXiv:2505.19527 (v3),
   https://arxiv.org/abs/2505.19527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19527.Basic

/-!
# Upper Offset Functions and Hemisphere Supremum Representations

This module defines the upper offset function `φ_ρ(θ)` of a landscape `φ : ℝ^d → ℝ` and establishes
its hemisphere-supremum representations, boundedness criteria, upper/lower bounds, and additive
constant equivariance for `arXiv:2505.19527v3` under standard Lean axioms.

## Main declarations

- `upperOffset`: upper offset function `φ_ρ(θ) = sup {y ∈ ℝ | ∃ θ', ‖θ' - θ‖² + (y - φ(θ'))² < ρ²}`.
- `upperOffset_eq_sSup_sqrt`, `upperOffset_eq_sSup_add_sqrt`: equivalence with the open-ball
  hemisphere supremum `sup_{‖θ' - θ‖ < ρ} (φ(θ') + √(ρ² - ‖θ' - θ‖²))` and its shift-parameter form.
- `add_sqrt_le_upperOffset`, `upperOffset_le_add_radius`, `add_radius_le_upperOffset`: upper and
  lower bounds on `upperOffset`.
- `upperOffset_const`, `upperOffset_add_const`: closed form on constants and vertical-shift
  equivariance.

## Source correspondence

- `analysis.tex`: `\label{eq:upper-offset-function}`
  (`\label{sub:ironing}`).
- `proofs.tex`: `\label{eq:upper-offset-function-2}`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_19527

section UpperOffset

variable {d : ℕ}

/-- The upper offset function `φ_ρ(θ)`:
`sup {y ∈ ℝ | ∃ θ' ∈ ℝ^d, ‖θ' - θ‖² + (y - φ(θ'))² < ρ²}`. -/
noncomputable def upperOffset (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2}

/-- Definitional unfolding of `upperOffset`. -/
theorem upperOffset_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    upperOffset φ ρ θ =
      sSup {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d),
        ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2} :=
  rfl

/-- Membership in the admissible height set of `upperOffset φ ρ θ` (for `ρ > 0`) is equivalent to
`(θ, y) ∈ Metric.thickening ρ (graph φ)`. -/
theorem mem_upperOffset_support_iff {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {θ : EuclideanSpace ℝ (Fin d)} {y : ℝ} :
    y ∈ {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2} ↔
      graphPt d θ y ∈ Metric.thickening ρ (graph φ) := by
  simp only [Set.mem_ofPred_eq, Metric.mem_thickening_iff]
  constructor
  · rintro ⟨θ', hlt⟩
    refine ⟨graphPt d θ' (φ θ'), graphPt_self_mem_graph φ θ', ?_⟩
    rw [dist_eq_norm, ← graphPt_sub]
    have hnormsq : ‖graphPt d (θ - θ') (y - φ θ')‖ ^ 2 < ρ ^ 2 := by
      rw [norm_sq_graphPt, norm_sub_rev]
      exact hlt
    nlinarith [norm_nonneg (graphPt d (θ - θ') (y - φ θ'))]
  · rintro ⟨p, hp, hdist⟩
    refine ⟨paramProj d p, ?_⟩
    have hp_eq : p = graphPt d (paramProj d p) (φ (paramProj d p)) := by
      conv_lhs => rw [← graphPt_paramProj_heightProj p, mem_graph_iff.mp hp]
    rw [hp_eq, dist_eq_norm, ← graphPt_sub] at hdist
    have hsq : ‖graphPt d (θ - paramProj d p) (y - φ (paramProj d p))‖ ^ 2 < ρ ^ 2 := by
      nlinarith [norm_nonneg (graphPt d (θ - paramProj d p) (y - φ (paramProj d p)))]
    rw [norm_sq_graphPt, norm_sub_rev] at hsq
    exact hsq

/-- Nonemptiness of the admissible height set defining `upperOffset` when `ρ > 0`. -/
theorem upperOffset_set_nonempty {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2}.Nonempty :=
  ⟨φ θ, θ, by simpa using sq_pos_of_pos hρ⟩

/-- Upper boundedness of the admissible height set when `φ` is globally bounded above. -/
theorem upperOffset_set_bddAbove {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ M : ℝ}
    (hρ : 0 ≤ ρ) (hM : ∀ θ', φ θ' ≤ M) (θ : EuclideanSpace ℝ (Fin d)) :
    BddAbove
      {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2} := by
  refine ⟨M + ρ, ?_⟩
  rintro y ⟨θ', hlt⟩
  have hysq : (y - φ θ') ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg ‖θ' - θ‖]
  have hy : y - φ θ' < ρ := by nlinarith
  linarith [hM θ']

/-- Local upper boundedness of the admissible height set whenever `φ` is bounded above on
`Metric.ball θ ρ`. -/
theorem upperOffset_set_bddAbove_of_bddAboveOn {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {ρ M : ℝ}
    (hρ : 0 ≤ ρ) (hM : ∀ θ' ∈ Metric.ball θ ρ, φ θ' ≤ M) :
    BddAbove
      {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2} := by
  refine ⟨M + ρ, ?_⟩
  rintro y ⟨θ', hlt⟩
  have hball : θ' ∈ Metric.ball θ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnormsq : ‖θ' - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg (y - φ θ')]
    nlinarith [norm_nonneg (θ' - θ)]
  have hysq : (y - φ θ') ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg ‖θ' - θ‖]
  have hy : y - φ θ' < ρ := by nlinarith
  linarith [hM θ' hball]

/-- Any continuous function `φ : ℝ^d → ℝ` is bounded above on `Metric.ball θ ρ`, so the height
set in `upperOffset φ ρ θ` is bounded above without assuming global boundedness of `φ`. -/
theorem upperOffset_set_bddAbove_of_continuous {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : EuclideanSpace ℝ (Fin d)) :
    BddAbove
      {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2} := by
  have hcpt : IsCompact (Metric.closedBall θ ρ) := isCompact_closedBall θ ρ
  rcases hcpt.bddAbove_image hφ.continuousOn with ⟨M, hM⟩
  refine upperOffset_set_bddAbove_of_bddAboveOn hρ fun θ' hθ' ↦ hM ?_
  exact ⟨θ', Metric.ball_subset_closedBall hθ', rfl⟩

/-- Hemisphere supremum formula for `upperOffset`:
`φ_ρ(θ) = sup {φ(θ') + √(ρ² - ‖θ' - θ‖²) | ‖θ' - θ‖ < ρ}`. -/
theorem upperOffset_eq_sSup_sqrt {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (θ : EuclideanSpace ℝ (Fin d))
    (hbdd : BddAbove
      {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2}) :
    upperOffset φ ρ θ =
      sSup {z : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d),
        ‖θ' - θ‖ < ρ ∧ z = φ θ' + Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2)} := by
  set S₁ :=
    {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2}
  set S₂ :=
    {z : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d),
      ‖θ' - θ‖ < ρ ∧ z = φ θ' + Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2)}
  have hS₁_ne : S₁.Nonempty := upperOffset_set_nonempty hρ θ
  have hS₂_ne : S₂.Nonempty := ⟨φ θ + Real.sqrt (ρ ^ 2 - ‖θ - θ‖ ^ 2), θ, by simpa, rfl⟩
  have hS₂_bdd : BddAbove S₂ := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨θ', hθ', rfl⟩
    have hr_pos : 0 < ρ ^ 2 - ‖θ' - θ‖ ^ 2 := by
      have : ‖θ' - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (θ' - θ)]
      linarith
    have hsqrt_pos : 0 < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) := Real.sqrt_pos.mpr hr_pos
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ := min (ε / 2) (Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hsqrt_pos)
    have hδ_lt : δ < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) :=
      (min_le_right _ _).trans_lt (half_lt_self hsqrt_pos)
    set y := φ θ' + (Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ)
    have hy_mem : y ∈ S₁ := by
      refine ⟨θ', ?_⟩
      have hdiff_nonneg : 0 ≤ Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ := sub_nonneg.mpr hδ_lt.le
      have hdiff_lt : Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) :=
        sub_lt_self _ hδ_pos
      have hsq_lt : (y - φ θ') ^ 2 < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) ^ 2 := by
        have hy_sub : y - φ θ' = Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ := by ring
        rw [hy_sub]
        nlinarith
      rw [Real.sq_sqrt hr_pos.le] at hsq_lt
      linarith
    have hyB : y ≤ B := hB hy_mem
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le hS₁_ne ?_
    rintro y ⟨θ', hlt⟩
    have hnorm_lt : ‖θ' - θ‖ < ρ := by
      have : ‖θ' - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg (y - φ θ')]
      nlinarith [norm_nonneg (θ' - θ)]
    have hr_nonneg : 0 ≤ ρ ^ 2 - ‖θ' - θ‖ ^ 2 := by
      have : ‖θ' - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg (y - φ θ')]
      linarith
    have hysq : (y - φ θ') ^ 2 < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) ^ 2 := by
      rw [Real.sq_sqrt hr_nonneg]
      linarith
    have hy_le : y ≤ φ θ' + Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) := Real.sqrt_nonneg _
      nlinarith
    exact hy_le.trans (le_csSup hS₂_bdd ⟨θ', hnorm_lt, rfl⟩)
  · refine csSup_le hS₂_ne ?_
    rintro _ ⟨θ', hθ', rfl⟩
    have hr_pos : 0 < ρ ^ 2 - ‖θ' - θ‖ ^ 2 := by
      have : ‖θ' - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (θ' - θ)]
      linarith
    have hsqrt_pos : 0 < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) := Real.sqrt_pos.mpr hr_pos
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ := min (ε / 2) (Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hsqrt_pos)
    have hδ_lt : δ < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) :=
      (min_le_right _ _).trans_lt (half_lt_self hsqrt_pos)
    set y := φ θ' + (Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ)
    have hy_mem : y ∈ S₁ := by
      refine ⟨θ', ?_⟩
      have hdiff_nonneg : 0 ≤ Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ := sub_nonneg.mpr hδ_lt.le
      have hdiff_lt : Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) :=
        sub_lt_self _ hδ_pos
      have hsq_lt : (y - φ θ') ^ 2 < Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) ^ 2 := by
        have hy_sub : y - φ θ' = Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) - δ := by ring
        rw [hy_sub]
        nlinarith
      rw [Real.sq_sqrt hr_pos.le] at hsq_lt
      linarith
    have hyle : y ≤ upperOffset φ ρ θ := le_csSup hbdd hy_mem
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith

/-- Shift-parameter hemisphere supremum formula for `upperOffset`:
`φ_ρ(θ) = sup {φ(θ + s) + √(ρ² - ‖s‖²) | ‖s‖ < ρ}`. -/
theorem upperOffset_eq_sSup_add_sqrt {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (θ : EuclideanSpace ℝ (Fin d))
    (hbdd : BddAbove
      {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2}) :
    upperOffset φ ρ θ =
      sSup {z : ℝ | ∃ s : EuclideanSpace ℝ (Fin d),
        ‖s‖ < ρ ∧ z = φ (θ + s) + Real.sqrt (ρ ^ 2 - ‖s‖ ^ 2)} := by
  rw [upperOffset_eq_sSup_sqrt hρ θ hbdd]
  congr 1
  ext z
  constructor
  · rintro ⟨θ', hθ', rfl⟩
    exact ⟨θ' - θ, hθ', by simp⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨θ + s, by simpa using hs, by simp⟩

/-- Lower bound on `upperOffset`: for any `θ'` with `‖θ' - θ‖ < ρ`,
`φ(θ') + √(ρ² - ‖θ' - θ‖²) ≤ φ_ρ(θ)`. -/
theorem add_sqrt_le_upperOffset {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hdist : ‖θ' - θ‖ < ρ)
    (hbdd : BddAbove
      {y : ℝ | ∃ θ'' : EuclideanSpace ℝ (Fin d), ‖θ'' - θ‖ ^ 2 + (y - φ θ'') ^ 2 < ρ ^ 2}) :
    φ θ' + Real.sqrt (ρ ^ 2 - ‖θ' - θ‖ ^ 2) ≤ upperOffset φ ρ θ := by
  rw [upperOffset_eq_sSup_sqrt hρ θ hbdd]
  refine le_csSup ?_ ⟨θ', hdist, rfl⟩
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨B, ?_⟩
  rintro _ ⟨θ'', hθ'', rfl⟩
  have hr_pos : 0 < ρ ^ 2 - ‖θ'' - θ‖ ^ 2 := by
    have : ‖θ'' - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (θ'' - θ)]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) := Real.sqrt_pos.mpr hr_pos
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ := min (ε / 2) (Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hsqrt_pos)
  have hδ_lt : δ < Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) :=
    (min_le_right _ _).trans_lt (half_lt_self hsqrt_pos)
  set y := φ θ'' + (Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) - δ)
  have hy_mem : y ∈ {y : ℝ | ∃ u, ‖u - θ‖ ^ 2 + (y - φ u) ^ 2 < ρ ^ 2} := by
    refine ⟨θ'', ?_⟩
    have hy_sub : y - φ θ'' = Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) - δ := by ring
    rw [hy_sub]
    have hdiff_nonneg : 0 ≤ Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) - δ := sub_nonneg.mpr hδ_lt.le
    have hdiff_lt : Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) - δ < Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) :=
      sub_lt_self _ hδ_pos
    have hsq_lt :
        (Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) - δ) ^ 2 < Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) ^ 2 := by
      nlinarith
    rw [Real.sq_sqrt hr_pos.le] at hsq_lt
    linarith
  have hyB : y ≤ B := hB hy_mem
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  linarith

/-- Global upper bound on `upperOffset`: if `φ ≤ M`, then `φ_ρ(θ) ≤ M + ρ`. -/
theorem upperOffset_le_add_radius {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : ∀ θ', φ θ' ≤ M) (θ : EuclideanSpace ℝ (Fin d)) :
    upperOffset φ ρ θ ≤ M + ρ := by
  refine csSup_le (upperOffset_set_nonempty hρ θ) ?_
  rintro y ⟨θ', hlt⟩
  have hysq : (y - φ θ') ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg ‖θ' - θ‖]
  have hy : y - φ θ' < ρ := by nlinarith
  linarith [hM θ']

/-- Pointwise lower bound on `upperOffset`: `φ(θ) + ρ ≤ φ_ρ(θ)` whenever the height set is
bounded above. -/
theorem add_radius_le_upperOffset {φ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (θ : EuclideanSpace ℝ (Fin d))
    (hbdd : BddAbove
      {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d), ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2}) :
    φ θ + ρ ≤ upperOffset φ ρ θ := by
  have h := add_sqrt_le_upperOffset hρ (θ' := θ) (by simpa using hρ) hbdd
  simpa [Real.sqrt_sq hρ.le] using h

/-- Exact value of `upperOffset` on a constant function `c` for `ρ > 0`. -/
theorem upperOffset_const (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    upperOffset (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ρ = fun _ ↦ ρ + c := by
  ext θ
  have hbd :=
    upperOffset_set_bddAbove hρ.le (fun _ : EuclideanSpace ℝ (Fin d) ↦ le_rfl (a := c)) θ
  linarith [add_radius_le_upperOffset hρ θ hbd,
    upperOffset_le_add_radius hρ (fun _ : EuclideanSpace ℝ (Fin d) ↦ le_rfl (a := c)) θ]

/-- Vertical translation equivariance of `upperOffset`: shifting a continuous function `f` by `c`
shifts `upperOffset f ρ` by `c`. -/
theorem upperOffset_add_const {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (θ : EuclideanSpace ℝ (Fin d)) :
    upperOffset (fun θ' ↦ f θ' + c) ρ θ = upperOffset f ρ θ + c := by
  have hg : Continuous (fun θ' ↦ f θ' + c) := hf.add continuous_const
  have hbd_f := upperOffset_set_bddAbove_of_continuous hf hρ.le θ
  have hbd_g := upperOffset_set_bddAbove_of_continuous hg hρ.le θ
  refine le_antisymm ?_ ?_
  · refine csSup_le (upperOffset_set_nonempty (φ := fun θ' ↦ f θ' + c) hρ θ) fun y ⟨θ', hlt⟩ ↦ ?_
    have hyc : y - c ≤ upperOffset f ρ θ :=
      le_csSup hbd_f ⟨θ', by rw [show y - c - f θ' = y - (f θ' + c) by ring]; exact hlt⟩
    linarith
  · have hle : upperOffset f ρ θ ≤ upperOffset (fun θ' ↦ f θ' + c) ρ θ - c :=
      csSup_le (upperOffset_set_nonempty (φ := f) hρ θ) fun z ⟨θ', hlt⟩ ↦ by
        have hzc : z + c ≤ upperOffset (fun θ' ↦ f θ' + c) ρ θ :=
          le_csSup hbd_g ⟨θ', by rw [show z + c - (f θ' + c) = z - f θ' by ring]; exact hlt⟩
        linarith
    linarith

end UpperOffset

end Papers.arxiv_2505_19527
