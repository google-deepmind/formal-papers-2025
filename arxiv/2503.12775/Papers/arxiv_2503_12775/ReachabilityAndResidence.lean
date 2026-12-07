module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Narimatsu, Tomoki Yamagami, "A
   study of the Antlion Random Walk", arXiv:2503.12775v3, https://arxiv.org/abs/2503.12775v3, DOI:
   https://doi.org/10.1088/1742-5468/ae0560. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2503_12775.Defs

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Antlion Random Walk: Reachability, Phase Transition, and Residence Time (`arXiv:2503.12775`)

Formalization of Sections 3.3 and 3.4 of Akihiro Narimatsu and Tomoki Yamagami,
*A study of the Antlion Random Walk* (`00_paper_antlion.tex`),
including the corrected parameter hypotheses `0 < (p : ℝ)` and `(p : ℝ) < 1`, explicit `p = 0`
counterexamples documenting the boundary omission, upper and lower reachability bounds, the
reachability phase transition at `α = 1 / 2`, and the binomial law of the positive-side residence
time together with a sharpness witness for `α > 1 / 2`.

## Main declarations

- **Boundary counterexamples at `p = 0`**:
  `ProbabilityTheory.erratum_supinf_endpoint_p_zero`,
  `ProbabilityTheory.erratum_phase_p_zero`.
- **Upper and lower bounds**:
  `ProbabilityTheory.arw_isArwUpperBound`,
  `ProbabilityTheory.arw_isArwLowerBound`,
  `ProbabilityTheory.arw_upperBound_unique`,
  `ProbabilityTheory.arw_lowerBound_unique`,
  `ProbabilityTheory.prp_supinf`.
- **Reachability phase transition**:
  `ProbabilityTheory.thm_phase_lt_half`,
  `ProbabilityTheory.thm_phase_ge_half`,
  `ProbabilityTheory.thm_phase`.
- **Positive-side residence time**:
  `ProbabilityTheory.prp_positive_of_geom`,
  `ProbabilityTheory.prp_positive_le_half`,
  `ProbabilityTheory.prp_positive`,
  `ProbabilityTheory.prp_positive_gt_half_counterexample`.

## Source correspondence

Specification file: `00_paper_antlion.tex`:
- Section 3.3 (`\label{analyses:prp:supinf}`):
  `ProbabilityTheory.arw_isArwUpperBound`, `ProbabilityTheory.arw_isArwLowerBound`,
  `ProbabilityTheory.arw_upperBound_unique`, `ProbabilityTheory.arw_lowerBound_unique`,
  `ProbabilityTheory.prp_supinf`.
- Section 3.3 (`\label{thm:phase}`):
  `ProbabilityTheory.thm_phase_lt_half`, `ProbabilityTheory.thm_phase_ge_half`,
  `ProbabilityTheory.thm_phase`.
- Section 3.4 (`\label{prp:positive}`):
  `ProbabilityTheory.prp_positive_of_geom`, `ProbabilityTheory.prp_positive_le_half`,
  `ProbabilityTheory.prp_positive`, `ProbabilityTheory.prp_positive_gt_half_counterexample`.

-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal unitInterval

namespace Papers.arxiv_2503_12775

namespace ProbabilityTheory

/-! ### 1. Boundary Counterexamples at `p = 0` -/

section ErratumZeroBoundary

private lemma arwPathSum_const_one_nonneg {α : ℝ} (hα₀ : 0 ≤ α) (t : ℕ) :
    0 ≤ arwPathSum α t (fun _ ↦ 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [arwPathSum_succ]
    exact add_nonneg (mul_nonneg hα₀ ih) zero_le_one

private lemma IsAntlionRandomWalk.ae_nonneg_of_p_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ}
    (h : IsAntlionRandomWalk P X ξ α 0) (hα₀ : 0 ≤ α) (t : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ X t ω := by
  have hstep : ∀ s : ℕ+, ∀ᵐ ω ∂P, ξ s ω = 1 := by
    intro s
    have hl : HasLaw (ξ s) (Measure.dirac (1 : ℝ)) P := by
      simpa using h.hasLaw_step s
    exact hl.ae_eq_of_dirac
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  rw [h.eq_arwPathSum t ω]
  have hcongr : arwPathSum α t (fun s ↦ ξ s ω) = arwPathSum α t (fun _ ↦ 1) := by
    refine arwPathSum_congr fun s hs ↦ ?_
    exact hω ⟨s, (Finset.mem_Icc.mp hs).1⟩
  rw [hcongr]
  exact arwPathSum_const_one_nonneg hα₀ t

private lemma IsAntlionRandomWalk.not_isArwReachable_of_p_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ}
    (h : IsAntlionRandomWalk P X ξ α 0) (hα₀ : 0 ≤ α) {x : ℝ} (hx : x < 0) :
    ¬ IsArwReachable P X x := by
  intro hreach
  rw [isArwReachable_iff] at hreach
  obtain ⟨t, _, ht_pos⟩ := hreach (-x) (neg_pos.mpr hx)
  have hae : ∀ᵐ ω ∂P, ¬ (|X t ω - x| < -x) := by
    filter_upwards [h.ae_nonneg_of_p_zero hα₀ t] with ω hω hlt
    have h2 : X t ω - x < -x := (abs_lt.mp hlt).2
    linarith
  have hzero : P {ω | |X t ω - x| < -x} = 0 := by
    simpa only [not_not] using ae_iff.mp hae
  exact ht_pos.ne' hzero

/-- At `p = 0`, for any `0 < α < 1`, the negative endpoint `-1 / (1 - α)` is neither reachable nor
a lower bound of the canonical Antlion Random Walk. -/
theorem erratum_supinf_endpoint_p_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ IsArwReachable (arwSeqMeasure 0) (canonArwWalk α) (-1 / (1 - α)) ∧
      ¬ IsArwLowerBound (arwSeqMeasure 0) (canonArwWalk α) (-1 / (1 - α)) := by
  have hwalk := isAntlionRandomWalk_canonArwWalk α 0
  have hneg : -1 / (1 - α) < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hα₁)
  have hnreach : ¬ IsArwReachable (arwSeqMeasure 0) (canonArwWalk α) (-1 / (1 - α)) :=
    hwalk.not_isArwReachable_of_p_zero hα₀.le hneg
  refine ⟨hnreach, fun hlb ↦ hnreach (isArwLowerBound_iff.mp hlb).2⟩

/-- At `α = 1 / 2` and `p = 0`, the point `-1` lies in `[-1 / (1 - α), 1 / (1 - α)]` yet is not
reachable by the canonical Antlion Random Walk. -/
theorem erratum_phase_p_zero :
    (-1 : ℝ) ∈ Set.Icc (-1 / (1 - (1 / 2 : ℝ))) (1 / (1 - (1 / 2 : ℝ))) ∧
      ¬ IsArwReachable (arwSeqMeasure 0) (canonArwWalk (1 / 2)) (-1) := by
  refine ⟨?_, ?_⟩
  · norm_num
  · exact (isAntlionRandomWalk_canonArwWalk (1 / 2) 0).not_isArwReachable_of_p_zero
      (by norm_num) (by norm_num)

end ErratumZeroBoundary

/-! ### 2. Upper and Lower Bounds -/

section UpperLowerBounds

private lemma IsAntlionRandomWalk.prob_steps_prefix_pos_of_cond {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) {η : ℕ → ℝ}
    (hη : ∀ s ∈ Finset.Icc 1 t, (η s = -1 ∧ 0 < (p : ℝ)) ∨ (η s = 1 ∧ (p : ℝ) < 1)) :
    0 < P {ω | ∀ s ∈ Finset.Icc 1 t, ξ s ω = η s} := by
  have hmem : ∀ s ∈ Finset.Icc 1 t, η s = -1 ∨ η s = 1 :=
    fun s hs ↦ (hη s hs).elim (fun h1 ↦ Or.inl h1.1) (fun h1 ↦ Or.inr h1.1)
  rw [h.prob_steps_prefix_eq_of_mem t hmem, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro s hs
  rw [← pos_iff_ne_zero]
  rcases hη s hs with ⟨hval, hp₀⟩ | ⟨hval, hp₁⟩
  · rw [hval, ite_eq_left rfl]
    exact ENNReal.ofReal_pos.mpr hp₀
  · rw [hval, ite_eq_right (by norm_num)]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp₁)

private lemma IsAntlionRandomWalk.upperBound_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) {b₁ b₂ : ℝ}
    (hb₁ : IsArwUpperBound P X b₁) (hb₂ : IsArwUpperBound P X b₂) :
    b₁ ≤ b₂ := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  by_contra hlt
  push Not at hlt
  obtain ⟨t, _, ht_pos⟩ := (isArwUpperBound_iff.mp hb₁).2 (b₁ - b₂) (sub_pos.mpr hlt)
  have hle_one : P {ω | X t ω ≤ b₂} = 1 := (isArwUpperBound_iff.mp hb₂).1 t
  have hnull_meas : NullMeasurableSet {ω | X t ω ≤ b₂} P :=
    (h.aemeasurable_walk t).nullMeasurable measurableSet_Iic
  have hcompl : P {ω | X t ω ≤ b₂}ᶜ = 0 := by
    have hadd := measure_compl₀ hnull_meas (measure_ne_top P _)
    rw [hle_one, measure_univ, tsub_self] at hadd
    exact hadd
  have hsub : {ω | |X t ω - b₁| < b₁ - b₂} ⊆ {ω | X t ω ≤ b₂}ᶜ := by
    intro ω hω hle
    dsimp only [Set.mem_ofPred_eq] at hω hle
    have h1 : -(b₁ - b₂) < X t ω - b₁ := (abs_lt.mp hω).1
    linarith
  have hzero : P {ω | |X t ω - b₁| < b₁ - b₂} = 0 := measure_mono_null hsub hcompl
  exact ht_pos.ne' hzero

private lemma IsAntlionRandomWalk.lowerBound_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) {b₁ b₂ : ℝ}
    (hb₁ : IsArwLowerBound P X b₁) (hb₂ : IsArwLowerBound P X b₂) :
    b₁ ≤ b₂ := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  by_contra hlt
  push Not at hlt
  obtain ⟨t, _, ht_pos⟩ := (isArwLowerBound_iff.mp hb₂).2 (b₁ - b₂) (sub_pos.mpr hlt)
  have hle_one : P {ω | b₁ ≤ X t ω} = 1 := (isArwLowerBound_iff.mp hb₁).1 t
  have hnull_meas : NullMeasurableSet {ω | b₁ ≤ X t ω} P :=
    (h.aemeasurable_walk t).nullMeasurable measurableSet_Ici
  have hcompl : P {ω | b₁ ≤ X t ω}ᶜ = 0 := by
    have hadd := measure_compl₀ hnull_meas (measure_ne_top P _)
    rw [hle_one, measure_univ, tsub_self] at hadd
    exact hadd
  have hsub : {ω | |X t ω - b₂| < b₁ - b₂} ⊆ {ω | b₁ ≤ X t ω}ᶜ := by
    intro ω hω hle
    dsimp only [Set.mem_ofPred_eq] at hω hle
    have h2 : X t ω - b₂ < b₁ - b₂ := (abs_lt.mp hω).2
    linarith
  have hzero : P {ω | |X t ω - b₂| < b₁ - b₂} = 0 := measure_mono_null hsub hcompl
  exact ht_pos.ne' hzero

/-- When `0 ≤ α < 1` and `(p : ℝ) < 1`, `1 / (1 - α)` is an upper bound of an Antlion Random
Walk. -/
theorem arw_isArwUpperBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hp₁ : (p : ℝ) < 1) :
    IsArwUpperBound P X (1 / (1 - α)) := by
  rw [isArwUpperBound_iff]
  refine ⟨fun t ↦ h.prob_walk_le_eq_one_of_ae ?_, ?_⟩
  · filter_upwards [h.ae_abs_walk_le hα₀ hα₁ t] with ω hω
    have h1a : 0 < 1 - α := sub_pos.mpr hα₁
    have hgeom : (1 - α ^ t) / (1 - α) ≤ 1 / (1 - α) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα₀ t)) h1a.le
    exact ((le_abs_self (X t ω)).trans hω).trans hgeom
  · rw [isArwReachable_iff]
    intro ε hε
    have h1a : 0 < 1 - α := sub_pos.mpr hα₁
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos h1a hε) hα₁
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    have hpow : α ^ (n + 1) < (1 - α) * ε :=
      (pow_le_pow_of_le_one hα₀ hα₁.le (Nat.le_succ n)).trans_lt hn
    have hE_pos : 0 < P {ω | ∀ s ∈ Finset.Icc 1 (n + 1), ξ s ω = 1} :=
      h.prob_steps_prefix_pos_of_cond (n + 1) fun _ _ ↦ Or.inr ⟨rfl, hp₁⟩
    refine lt_of_lt_of_le hE_pos (measure_mono fun ω hω ↦ ?_)
    dsimp only [Set.mem_ofPred_eq]
    have hX : X (n + 1) ω = (1 - α ^ (n + 1)) / (1 - α) := by
      rw [h.eq_arwPathSum, arwPathSum_congr hω, arwPathSum_const_one hα₁.ne]
    rw [hX]
    have hsub : (1 - α ^ (n + 1)) / (1 - α) - 1 / (1 - α) = -(α ^ (n + 1) / (1 - α)) := by
      field_simp [h1a.ne']
      ring
    rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (pow_nonneg hα₀ _) h1a.le)]
    exact (div_lt_iff₀ h1a).mpr (by simpa [mul_comm] using hpow)

/-- When `0 ≤ α < 1` and `0 < (p : ℝ)`, `-1 / (1 - α)` is a lower bound of an Antlion Random
Walk. -/
theorem arw_isArwLowerBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hp₀ : 0 < (p : ℝ)) :
    IsArwLowerBound P X (-1 / (1 - α)) := by
  rw [isArwLowerBound_iff]
  refine ⟨fun t ↦ h.prob_le_walk_eq_one_of_ae ?_, ?_⟩
  · filter_upwards [h.ae_abs_walk_le hα₀ hα₁ t] with ω hω
    have h1a : 0 < 1 - α := sub_pos.mpr hα₁
    have hgeom : (1 - α ^ t) / (1 - α) ≤ 1 / (1 - α) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα₀ t)) h1a.le
    have hneg : -((1 - α ^ t) / (1 - α)) ≤ X t ω := (abs_le.mp hω).1
    have hneg' : -1 / (1 - α) = -(1 / (1 - α)) := by ring
    linarith
  · rw [isArwReachable_iff]
    intro ε hε
    have h1a : 0 < 1 - α := sub_pos.mpr hα₁
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos h1a hε) hα₁
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    have hpow : α ^ (n + 1) < (1 - α) * ε :=
      (pow_le_pow_of_le_one hα₀ hα₁.le (Nat.le_succ n)).trans_lt hn
    have hE_pos : 0 < P {ω | ∀ s ∈ Finset.Icc 1 (n + 1), ξ s ω = -1} :=
      h.prob_steps_prefix_pos_of_cond (n + 1) fun _ _ ↦ Or.inl ⟨rfl, hp₀⟩
    refine lt_of_lt_of_le hE_pos (measure_mono fun ω hω ↦ ?_)
    dsimp only [Set.mem_ofPred_eq]
    have hX : X (n + 1) ω = -((1 - α ^ (n + 1)) / (1 - α)) := by
      rw [h.eq_arwPathSum, arwPathSum_congr hω]
      change arwPathSum α (n + 1) (fun _ ↦ -(1 : ℝ)) = -((1 - α ^ (n + 1)) / (1 - α))
      rw [arwPathSum_neg, arwPathSum_const_one hα₁.ne]
    rw [hX]
    have hsub : -((1 - α ^ (n + 1)) / (1 - α)) - (-1 / (1 - α)) = α ^ (n + 1) / (1 - α) := by
      field_simp [h1a.ne']
      ring
    rw [hsub, abs_of_nonneg (div_nonneg (pow_nonneg hα₀ _) h1a.le)]
    exact (div_lt_iff₀ h1a).mpr (by simpa [mul_comm] using hpow)

/-- Uniqueness of the upper bound of an Antlion Random Walk when `0 ≤ α < 1` and `(p : ℝ) < 1`. -/
theorem arw_upperBound_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hp₁ : (p : ℝ) < 1)
    {b : ℝ} (hb : IsArwUpperBound P X b) :
    b = 1 / (1 - α) :=
  le_antisymm (h.upperBound_le hb (arw_isArwUpperBound h hα₀ hα₁ hp₁))
    (h.upperBound_le (arw_isArwUpperBound h hα₀ hα₁ hp₁) hb)

/-- Uniqueness of the lower bound of an Antlion Random Walk when `0 ≤ α < 1` and `0 < (p : ℝ)`. -/
theorem arw_lowerBound_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hp₀ : 0 < (p : ℝ))
    {b : ℝ} (hb : IsArwLowerBound P X b) :
    b = -1 / (1 - α) :=
  le_antisymm (h.lowerBound_le hb (arw_isArwLowerBound h hα₀ hα₁ hp₀))
    (h.lowerBound_le (arw_isArwLowerBound h hα₀ hα₁ hp₀) hb)

/-- For `0 ≤ α < 1` and `0 < (p : ℝ) < 1`, the Antlion Random Walk has unique upper bound
`1 / (1 - α)` and unique lower bound `-1 / (1 - α)`. -/
theorem prp_supinf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    IsArwUpperBound P X (1 / (1 - α)) ∧
      IsArwLowerBound P X (-1 / (1 - α)) ∧
      (∀ b, IsArwUpperBound P X b → b = 1 / (1 - α)) ∧
      (∀ b, IsArwLowerBound P X b → b = -1 / (1 - α)) :=
  ⟨arw_isArwUpperBound h hα₀ hα₁ hp₁,
    arw_isArwLowerBound h hα₀ hα₁ hp₀,
    fun _ hb ↦ arw_upperBound_unique h hα₀ hα₁ hp₁ hb,
    fun _ hb ↦ arw_lowerBound_unique h hα₀ hα₁ hp₀ hb⟩

end UpperLowerBounds

/-! ### 3. Reachability Phase Transition -/

section PhaseTransition

/-- For `0 ≤ α < 1 / 2`, there exists a point in `[-1 / (1 - α), 1 / (1 - α)]` that is not
reachable by the Antlion Random Walk. -/
theorem thm_phase_lt_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) :
    ∃ r ∈ Set.Icc (-1 / (1 - α)) (1 / (1 - α)), ¬ IsArwReachable P X r := by
  let r : ℝ := (1 - 2 * α) / (2 * (1 - α))
  have h1a : 0 < 1 - α := by linarith
  have h12a : 0 < 1 - 2 * α := by linarith
  have hr_pos : 0 < r := div_pos h12a (by linarith)
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · have hneg : -1 / (1 - α) < 0 := div_neg_of_neg_of_pos (by norm_num) h1a
    exact hneg.le.trans hr_pos.le
  · rw [div_le_div_iff₀ (by linarith) h1a]
    nlinarith
  · intro hreach
    rw [isArwReachable_iff] at hreach
    obtain ⟨t, ht_pos, hprob_pos⟩ := hreach r hr_pos
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
    have hae : ∀ᵐ ω ∂P, ¬ (|X (n + 1) ω - r| < r) := by
      filter_upwards [h.ae_abs_walk_le hα₀ (by linarith) n,
        h.ae_step_mem ⟨n + 1, Nat.succ_pos n⟩] with ω hω hξ hlt
      have hgeom : (1 - α ^ n) / (1 - α) ≤ 1 / (1 - α) :=
        div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα₀ n)) h1a.le
      have hX_bnd : -1 / (1 - α) ≤ X n ω ∧ X n ω ≤ 1 / (1 - α) := by
        have habs := abs_le.mp (hω.trans hgeom)
        refine ⟨?_, habs.2⟩
        linarith [show -1 / (1 - α) = -(1 / (1 - α)) by ring]
      have haX : -(α / (1 - α)) ≤ α * X n ω ∧ α * X n ω ≤ α / (1 - α) := by
        constructor
        · calc
            -(α / (1 - α)) = α * (-1 / (1 - α)) := by ring
            _ ≤ α * X n ω := mul_le_mul_of_nonneg_left hX_bnd.1 hα₀
        · calc
            α * X n ω ≤ α * (1 / (1 - α)) := mul_le_mul_of_nonneg_left hX_bnd.2 hα₀
            _ = α / (1 - α) := by ring
      have hrec : X (n + 1) ω = α * X n ω + ξ (n + 1) ω := h.step_recurrence n ω
      have h2r : (1 - 2 * α) / (1 - α) = 2 * r := by
        dsimp [r]
        field_simp [h1a.ne']
      rcases hξ with hneg1 | hpos1
      · have hup : X (n + 1) ω ≤ -2 * r := by
          have hcalc : α / (1 - α) - 1 = -((1 - 2 * α) / (1 - α)) := by
            field_simp [h1a.ne']
            ring
          rw [show ξ (n + 1) ω = -1 from hneg1] at hrec
          linarith [h2r]
        have h1 : -r < X (n + 1) ω - r := (abs_lt.mp hlt).1
        linarith
      · have hlo : 2 * r ≤ X (n + 1) ω := by
          have hcalc : 1 - α / (1 - α) = (1 - 2 * α) / (1 - α) := by
            field_simp [h1a.ne']
            ring
          rw [show ξ (n + 1) ω = 1 from hpos1] at hrec
          linarith [h2r]
        have h2 : X (n + 1) ω - r < r := (abs_lt.mp hlt).2
        linarith
    have hzero : P {ω | |X (n + 1) ω - r| < r} = 0 := by
      simpa only [not_not] using ae_iff.mp hae
    exact hprob_pos.ne' hzero

private lemma exists_arwPathSum_approx {α : ℝ} (hα₀ : 1 / 2 ≤ α) (hα₁ : α < 1) (T : ℕ) :
    ∀ r ∈ Set.Icc (-1 / (1 - α)) (1 / (1 - α)),
      ∃ η : ℕ → ℝ, (∀ s ∈ Finset.Icc 1 T, η s = -1 ∨ η s = 1) ∧
        |r - arwPathSum α T η| ≤ α ^ T / (1 - α) := by
  have hα_pos : 0 < α := by linarith
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  induction T with
  | zero =>
    intro r hr
    refine ⟨fun _ ↦ 1, fun s hs ↦ by simp at hs, ?_⟩
    rw [arwPathSum_zero, sub_zero, pow_zero]
    refine abs_le.mpr ⟨?_, hr.2⟩
    linarith [hr.1, show -(1 / (1 - α)) = -1 / (1 - α) by ring]
  | succ T ih =>
    intro r hr
    let step : ℝ := if 0 ≤ r then 1 else -1
    let r' : ℝ := (r - step) / α
    have hstep_mem : step = -1 ∨ step = 1 := by
      by_cases hr0 : 0 ≤ r <;> simp [step, hr0]
    have hr'_mem : r' ∈ Set.Icc (-1 / (1 - α)) (1 / (1 - α)) := by
      dsimp [r', step]
      split_ifs with hr0
      · constructor
        · rw [le_div_iff₀ hα_pos]
          have hmul : -1 / (1 - α) * α = -(α / (1 - α)) := by ring
          have hineq : -(α / (1 - α)) ≤ -1 := neg_le_neg (by rw [le_div_iff₀ h1a]; linarith)
          linarith
        · rw [div_le_iff₀ hα_pos]
          have hsub : 1 / (1 - α) * α = 1 / (1 - α) - 1 := by
            field_simp [h1a.ne']
            ring
          linarith [hr.2]
      · constructor
        · rw [le_div_iff₀ hα_pos]
          have hsub : -1 / (1 - α) * α = -1 / (1 - α) + 1 := by
            field_simp [h1a.ne']
            ring
          linarith [hr.1]
        · rw [div_le_iff₀ hα_pos]
          have hineq : 1 ≤ 1 / (1 - α) * α := by
            rw [mul_comm, ← mul_div_assoc, mul_one, le_div_iff₀ h1a]
            linarith
          linarith
    obtain ⟨η', hη', happrox⟩ := ih r' hr'_mem
    refine ⟨fun s ↦ if s = T + 1 then step else η' s, ?_, ?_⟩
    · intro s hs
      by_cases hst : s = T + 1
      · simp [hst, hstep_mem]
      · have hsT : s ∈ Finset.Icc 1 T := by
          simp only [Finset.mem_Icc] at hs ⊢
          omega
        simpa [hst] using hη' s hsT
    · have hcongr : arwPathSum α T (fun s ↦ if s = T + 1 then step else η' s) =
          arwPathSum α T η' := by
        refine arwPathSum_congr fun s hs ↦ ?_
        have hs_ne : s ≠ T + 1 := by
          have := (Finset.mem_Icc.mp hs).2
          omega
        simp [hs_ne]
      rw [arwPathSum_succ, hcongr]
      simp only [↓reduceIte]
      have hr_eq : r = α * r' + step := by
        dsimp [r']
        field_simp [hα_pos.ne']
        ring
      have hdiff : r - (α * arwPathSum α T η' + step) = α * (r' - arwPathSum α T η') := by
        rw [hr_eq]
        ring
      rw [hdiff, abs_mul, abs_of_pos hα_pos, pow_succ', mul_div_assoc]
      exact mul_le_mul_of_nonneg_left happrox hα_pos.le

/-- When `1 / 2 ≤ α < 1` and `0 < (p : ℝ) < 1`, every point in `[-1 / (1 - α), 1 / (1 - α)]` is
reachable by the Antlion Random Walk. -/
theorem thm_phase_ge_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 1 / 2 ≤ α) (hα₁ : α < 1)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ r ∈ Set.Icc (-1 / (1 - α)) (1 / (1 - α)), IsArwReachable P X r := by
  intro r hr
  rw [isArwReachable_iff]
  intro ε hε
  have h1a : 0 < 1 - α := sub_pos.mpr hα₁
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos h1a hε) hα₁
  let T : ℕ := n + 1
  have hα_nonneg : 0 ≤ α := by linarith
  have hpow : α ^ T < (1 - α) * ε :=
    (pow_le_pow_of_le_one hα_nonneg hα₁.le (Nat.le_succ n)).trans_lt hn
  obtain ⟨η, hη, happrox⟩ := exists_arwPathSum_approx hα₀ hα₁ T r hr
  have hbound : α ^ T / (1 - α) < ε := (div_lt_iff₀ h1a).mpr (by simpa [mul_comm] using hpow)
  refine ⟨T, Nat.succ_pos n, ?_⟩
  have hE_pos : 0 < P {ω | ∀ s ∈ Finset.Icc 1 T, ξ s ω = η s} :=
    h.prob_steps_prefix_pos hp₀ hp₁ T hη
  refine lt_of_lt_of_le hE_pos (measure_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq]
  have hX : X T ω = arwPathSum α T η := by
    rw [h.eq_arwPathSum, arwPathSum_congr hω]
  rw [hX, abs_sub_comm]
  exact happrox.trans_lt hbound

/-- Phase transition for Antlion Random Walk reachability across `α = 1 / 2` when `0 ≤ α < 1` and
`0 < (p : ℝ) < 1`: for `α < 1 / 2` some point in `[-1 / (1 - α), 1 / (1 - α)]` is unreachable,
whereas for `1 / 2 ≤ α` every point in `[-1 / (1 - α), 1 / (1 - α)]` is reachable. -/
theorem thm_phase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    (α < 1 / 2 → ∃ r ∈ Set.Icc (-1 / (1 - α)) (1 / (1 - α)), ¬ IsArwReachable P X r) ∧
      (1 / 2 ≤ α → ∀ r ∈ Set.Icc (-1 / (1 - α)) (1 / (1 - α)), IsArwReachable P X r) :=
  ⟨fun hlt ↦ thm_phase_lt_half h hα₀ hlt, fun hge ↦ thm_phase_ge_half h hge hα₁ hp₀ hp₁⟩

end PhaseTransition

/-! ### 4. Positive-Side Residence Time -/

section PositiveResidence

private lemma hasLaw_ind_bernoulli (p : unitInterval) :
    HasLaw (fun x : ℝ ↦ if x = 1 then (1 : ℕ) else 0) Ber((1 : ℕ), 0, σ p) Ber((-1 : ℝ), 1, p) := by
  have hmeas : Measurable (fun x : ℝ ↦ if x = 1 then (1 : ℕ) else 0) :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [map_bernoulliMeasure]
  have hneg : (if (-1 : ℝ) = 1 then (1 : ℕ) else 0) = 0 := ite_eq_right (by norm_num)
  have hpos : (if (1 : ℝ) = 1 then (1 : ℕ) else 0) = 1 := ite_eq_left rfl
  rw [hneg, hpos, bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

/-- When `0 ≤ α < 1` and `0 < α ^ t - 2 * α + 1`, the positive-side residence time
`arwPosResidenceTime X t` has law `binomial t (σ p)`. -/
theorem prp_positive_of_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {t : ℕ} (hgeom : 0 < α ^ t - 2 * α + 1) :
    HasLaw (arwPosResidenceTime X t) (binomial t (σ p)) P := by
  let ind : ℝ → ℕ := fun x ↦ if x = 1 then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
  let g : Fin t → ℕ+ := fun s ↦ ⟨s.1 + 1, Nat.succ_pos s.1⟩
  have hg_inj : Function.Injective g :=
    fun a b hab ↦ Fin.ext (Nat.succ.inj (congrArg (fun x : ℕ+ ↦ (x : ℕ)) hab))
  let Y : Fin t → Ω → ℕ := fun s ω ↦ ind (ξ (g s) ω)
  have hindep : iIndepFun Y P :=
    (h.indep_steps.precomp hg_inj).comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hY_law : ∀ s : Fin t, HasLaw (Y s) Ber((1 : ℕ), 0, σ p) P :=
    fun s ↦ (hasLaw_ind_bernoulli p).fun_comp (h.hasLaw_step (g s))
  have hsum_law : HasLaw (fun ω ↦ ∑ s : Fin t, Y s ω) (binomial t (σ p)) P := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hY_law
  have hae_walk : ∀ᵐ ω ∂P, ∀ m : ℕ, |X m ω| ≤ (1 - α ^ m) / (1 - α) :=
    ae_all_iff.mpr fun m ↦ h.ae_abs_walk_le hα₀ hα₁ m
  have hae_eq :
      (fun ω ↦ arwPosResidenceTime X t ω) =ᵐ[P] fun ω ↦ ∑ s : Fin t, Y s ω := by
    filter_upwards [hae_walk, h.ae_forall_steps_mem] with ω hω_walk hω_step
    rw [arwPosResidenceTime_eq_sum]
    have hsum_eq : (∑ s : Fin t, Y s ω) = ∑ s ∈ Finset.Icc 1 t, ind (ξ s ω) := by
      refine Finset.sum_bij (fun s _ ↦ s.1 + 1) ?_ ?_ ?_ ?_
      · intro s _
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos s.1, s.isLt⟩
      · intro a _ b _ hab
        exact Fin.ext (Nat.succ.inj hab)
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hb.1⟩
      · intro _ _
        rfl
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    have h1a : 0 < 1 - α := sub_pos.mpr hα₁
    have hpow_le : α ^ t ≤ α ^ s := pow_le_pow_of_le_one hα₀ hα₁.le hst
    have hs_geom : 0 < α ^ s - 2 * α + 1 := by linarith
    have hm_eq : (s - 1) + 1 = s := Nat.sub_add_cancel hs1
    have hrec : X s ω = α * X (s - 1) ω + ξ s ω := by
      simpa [hm_eq] using h.step_recurrence (s - 1) ω
    have hprev := abs_le.mp (hω_walk (s - 1))
    have hαs : α * α ^ (s - 1) = α ^ s := by
      rw [mul_comm, ← pow_succ, hm_eq]
    have hstep_mem : ξ s ω = -1 ∨ ξ s ω = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω_step ⟨s, hs1⟩
    rcases hstep_mem with hneg1 | hpos1
    · have hup : X s ω < 0 := by
        have h1 : α * X (s - 1) ω ≤ α * ((1 - α ^ (s - 1)) / (1 - α)) :=
          mul_le_mul_of_nonneg_left hprev.2 hα₀
        have hid : α * ((1 - α ^ (s - 1)) / (1 - α)) - 1 = -(α ^ s - 2 * α + 1) / (1 - α) := by
          field_simp [h1a.ne']
          rw [mul_sub, mul_one, hαs]
          ring
        have hneg_rhs : -(α ^ s - 2 * α + 1) / (1 - α) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr hs_geom) h1a
        linarith
      have hn0 : ¬ (0 ≤ X s ω) := not_le.mpr hup
      have hn1 : ξ s ω ≠ 1 := by rw [hneg1]; norm_num
      simp [ind, hn0, hn1]
    · have hlo : 0 < X s ω := by
        have h1 : α * (-((1 - α ^ (s - 1)) / (1 - α))) ≤ α * X (s - 1) ω :=
          mul_le_mul_of_nonneg_left hprev.1 hα₀
        have hid : α * (-((1 - α ^ (s - 1)) / (1 - α))) + 1 = (α ^ s - 2 * α + 1) / (1 - α) := by
          field_simp [h1a.ne']
          rw [mul_sub, mul_one, hαs]
          ring
        have hpos_rhs : 0 < (α ^ s - 2 * α + 1) / (1 - α) := div_pos hs_geom h1a
        linarith
      have h0 : 0 ≤ X s ω := hlo.le
      simp [ind, h0, hpos1]
  exact hsum_law.congr hae_eq

/-- When `0 < α ≤ 1 / 2`, the positive-side residence time `arwPosResidenceTime X t` has law
`binomial t (σ p)` for every `t : ℕ`. -/
theorem prp_positive_le_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 < α) (hα₁ : α ≤ 1 / 2) (t : ℕ) :
    HasLaw (arwPosResidenceTime X t) (binomial t (σ p)) P := by
  have hgeom : 0 < α ^ t - 2 * α + 1 := by
    have hpow : 0 < α ^ t := pow_pos hα₀ t
    linarith
  exact prp_positive_of_geom h hα₀.le (by linarith) hgeom

/-- Positive-side residence time law: when `0 < α < 1` and either `α ≤ 1 / 2` or
`0 < α ^ t - 2 * α + 1`, `arwPosResidenceTime X t` has law `binomial t (σ p)`. -/
theorem prp_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 < α) (hα₁ : α < 1) (t : ℕ)
    (hcond : α ≤ 1 / 2 ∨ 0 < α ^ t - 2 * α + 1) :
    HasLaw (arwPosResidenceTime X t) (binomial t (σ p)) P := by
  rcases hcond with hle | hgeom
  · exact prp_positive_le_half h hα₀ hle t
  · exact prp_positive_of_geom h hα₀.le hα₁ hgeom

/-- Sharpness witness for `α > 1 / 2`: at `α = 3 / 4`, `p = 1 / 2`, and `t = 3` (where
`(3 / 4) ^ 3 - 2 * (3 / 4) + 1 = -5 / 64 < 0`), `arwPosResidenceTime (canonArwWalk (3 / 4)) 3`
does not follow `binomial 3 (σ p)`. -/
theorem prp_positive_gt_half_counterexample :
    ¬ HasLaw (arwPosResidenceTime (canonArwWalk (3 / 4)) 3)
        (binomial 3 (σ ⟨1 / 2, by norm_num⟩))
        (arwSeqMeasure ⟨1 / 2, by norm_num⟩) := by
  intro hlaw
  let p0 : unitInterval := ⟨1 / 2, by norm_num⟩
  have hwalk := isAntlionRandomWalk_canonArwWalk (3 / 4) p0
  let η1 : ℕ → ℝ := fun _ ↦ 1
  let η2 : ℕ → ℝ := fun s ↦ if s = 3 then -1 else 1
  let E1 : Set (ℕ → ℝ) := {ω | ∀ s ∈ Finset.Icc 1 3, canonArwStep s ω = η1 s}
  let E2 : Set (ℕ → ℝ) := {ω | ∀ s ∈ Finset.Icc 1 3, canonArwStep s ω = η2 s}
  have hdisj : Disjoint E1 E2 := by
    rw [Set.disjoint_left]
    intro ω hω1 hω2
    have h1 := hω1 3 (by simp)
    have h2 := hω2 3 (by simp)
    have h12 : (1 : ℝ) = -1 := by
      simpa [η1, η2] using h1.symm.trans h2
    norm_num at h12
  have hE2_meas : MeasurableSet E2 := by
    have heq : E2 = ⋂ s ∈ Finset.Icc 1 3, (canonArwStep s) ⁻¹' {η2 s} := by
      ext ω
      simp [E2]
    rw [heq]
    refine MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 3)) fun s _ ↦ ?_
    have hm : Measurable (canonArwStep s) := by
      rw [canonArwStep_def]
      exact measurable_pi_apply s
    exact hm (measurableSet_singleton _)
  have hE1_prob : arwSeqMeasure p0 E1 = (2⁻¹ : ℝ≥0∞) ^ 3 :=
    hwalk.prob_steps_prefix_eq_half (by norm_num) 3 fun _ _ ↦ Or.inr rfl
  have hE2_prob : arwSeqMeasure p0 E2 = (2⁻¹ : ℝ≥0∞) ^ 3 := by
    refine hwalk.prob_steps_prefix_eq_half (by norm_num) 3 fun s _ ↦ ?_
    by_cases hs : s = 3 <;> simp [η2, hs]
  have hunion_prob : arwSeqMeasure p0 (E1 ∪ E2) = (2⁻¹ : ℝ≥0∞) ^ 3 + (2⁻¹ : ℝ≥0∞) ^ 3 := by
    rw [measure_union hdisj hE2_meas, hE1_prob, hE2_prob]
  have hsub : E1 ∪ E2 ⊆ {ω | arwPosResidenceTime (canonArwWalk (3 / 4)) 3 ω = 3} := by
    intro ω hω
    have hge_one : ∀ η : ℕ → ℝ, (∀ s ∈ Finset.Icc 1 3, canonArwStep s ω = η s) →
        η 1 = 1 → η 2 = 1 → (η 3 = 1 ∨ η 3 = -1) →
        arwPosResidenceTime (canonArwWalk (3 / 4)) 3 ω = 3 := by
      intro η hη h1 h2 h3
      have hw1 : canonArwWalk (3 / 4) 1 ω = 1 := by
        rw [canonArwWalk_succ, canonArwWalk_zero, hη 1 (by simp), h1]
        norm_num
      have hw2 : canonArwWalk (3 / 4) 2 ω = 7 / 4 := by
        rw [canonArwWalk_succ, hw1, hη 2 (by simp), h2]
        norm_num
      have hw3 : 0 ≤ canonArwWalk (3 / 4) 3 ω := by
        rw [canonArwWalk_succ, hw2, hη 3 (by simp)]
        rcases h3 with h3p | h3n
        · rw [h3p]; norm_num
        · rw [h3n]; norm_num
      have hres : arwPosResidenceTime (canonArwWalk (3 / 4)) 3 ω =
          ((Finset.Icc 1 3).filter fun _ ↦ True).card := by
        refine arwPosResidenceTime_congr (canonArwWalk (3 / 4)) fun s hs ↦ ?_
        have hs' : s = 1 ∨ s = 2 ∨ s = 3 := by
          simp only [Finset.mem_Icc] at hs
          omega
        rcases hs' with rfl | rfl | rfl
        · exact iff_true_intro (by linarith)
        · exact iff_true_intro (by linarith)
        · exact iff_true_intro hw3
      rw [hres]
      simp
    rcases hω with hω1 | hω2
    · exact hge_one η1 hω1 rfl rfl (Or.inl rfl)
    · exact hge_one η2 hω2 (by simp [η2]) (by simp [η2]) (Or.inr (by simp [η2]))
  have hle_meas :
      (2⁻¹ : ℝ≥0∞) ^ 3 + (2⁻¹ : ℝ≥0∞) ^ 3 ≤
        arwSeqMeasure p0 {ω | arwPosResidenceTime (canonArwWalk (3 / 4)) 3 ω = 3} := by
    rw [← hunion_prob]
    exact measure_mono hsub
  have heq_bin :
      arwSeqMeasure p0 {ω | arwPosResidenceTime (canonArwWalk (3 / 4)) 3 ω = 3} =
        binomial 3 (σ p0) {3} :=
    hlaw.measure_eq (measurableSet_singleton 3)
  rw [heq_bin, binomial_singleton] at hle_meas
  have hσ : (σ p0 : ℝ) = 1 / 2 := by
    norm_num [p0]
  have hrhs : ((Nat.choose 3 3 : ℝ) * (σ p0 : ℝ) ^ 3 * (1 - (σ p0 : ℝ)) ^ (3 - 3)) = 1 / 8 := by
    rw [hσ]
    norm_num
  rw [hrhs] at hle_meas
  have hlhs : (2⁻¹ : ℝ≥0∞) ^ 3 + (2⁻¹ : ℝ≥0∞) ^ 3 = ENNReal.ofReal (1 / 4) := by
    have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h2inv, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  rw [hlhs] at hle_meas
  have hreal : (1 / 4 : ℝ) ≤ 1 / 8 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle_meas
  norm_num at hreal

end PositiveResidence

end ProbabilityTheory

end Papers.arxiv_2503_12775
