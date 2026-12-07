module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Acero, Isabel Molina, J. Miguel
   Marín, "Small Area Estimation of General Indicators in Off-Census Years", arXiv:2510.10812
   (v2), https://arxiv.org/abs/2510.10812. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2510_10812.DesignVariance

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.Probability.StrongLaw

/-!
# Parametric Bootstrap Total MSE Estimation and Strong-Law Convergence

Formalization of the two-sample parametric bootstrap procedure (Section 5, Steps 1–5), Monte Carlo
bootstrap total MSE estimators, concrete Nested Error Regression bootstrap instantiation with
shared area random effects across the large and small survey samples, and Strong Law of Large
Numbers almost-sure Monte Carlo convergence as `B → ∞` of William Acero, Isabel Molina, and
J. Miguel Marín, *"Small Area Estimation of General Indicators in Off-Census Years"*
(`arXiv:2510.10812v2`), under standard Lean axioms.

## Main declarations

* Exact parametric bootstrap total MSE estimators (`pbMSENaive`, `pbMSECorrected`,
  `pbMSECorrected_eq_totalMSEEstimator`, `pbMSECorrectedPos`, `pbMSENaive_nonneg`,
  `pbMSECorrectedPos_nonneg`, `pbMSECorrected_le_pbMSECorrectedPos`).
* Monte Carlo `B`-replicate bootstrap total MSE estimators and finite-`B` unbiasedness
  (`mcMSENaive`, `mcMSECorrected`, `mcMSECorrectedPos`, `mcMSENaive_nonneg`, `mcMSENaive_pos`,
  `mcMSECorrectedPos_nonneg`, `mcMSECorrectedPos_pos_iff`, `mcMSECorrectedPos_pos`,
  `mcMSECorrected_le_mcMSECorrectedPos`, `integral_mcMSENaive_eq`, `integral_mcMSECorrected_eq`,
  `integral_mcMSECorrected_pi_eq`).
* Concrete coupled two-sample NER bootstrap carrier sharing bootstrap area effects `u^*` across
  `s_d'` and `s_d` (`nerBootstrapAreaMeasure`, `isAreaNERModel_nerBootstrapLarge`,
  `isAreaNERModel_nerBootstrapSmall`, `indepFun_nerBootstrapErrors`,
  `integral_mcMSECorrected_nerBootstrap_mean_eq`).
* Strong Law of Large Numbers almost-sure Monte Carlo convergence as `B → ∞` on
  `Measure.infinitePi` (`ae_tendsto_mcMSENaive`, `ae_tendsto_mcMSECorrected`,
  `ae_tendsto_mcMSECorrectedPos_of_ne_zero`, `ae_tendsto_mcMSECorrectedPos_of_pos`,
  `ae_tendsto_mcMSENaive_nerBootstrap_mean`, `ae_tendsto_mcMSECorrected_nerBootstrap_mean`,
  `ae_tendsto_mcMSECorrectedPos_nerBootstrap_mean`). The unproved triple-limit remark
  `(B, D, n_d') → ∞` on line 552 of Section 5 is a heuristic prose remark in the source.

## Source correspondence

Source file: `Survey_Methodology.tex` (`arXiv:2510.10812v2`).

* Section 5 (`\label{sec:Bootstrap}`, Steps 1–5, lines 485–553): `pbMSENaive`,
  `pbMSECorrected`, `pbMSECorrectedPos`, `mcMSENaive`, `mcMSECorrected`, `mcMSECorrectedPos`,
  `nerBootstrapAreaMeasure`, `isAreaNERModel_nerBootstrapLarge`,
  `isAreaNERModel_nerBootstrapSmall`, `indepFun_nerBootstrapErrors`, `integral_mcMSENaive_eq`,
  `integral_mcMSECorrected_eq`, `integral_mcMSECorrected_pi_eq`,
  `integral_mcMSECorrected_nerBootstrap_mean_eq`, `ae_tendsto_mcMSENaive`,
  `ae_tendsto_mcMSECorrected`, `ae_tendsto_mcMSECorrectedPos_of_ne_zero`,
  `ae_tendsto_mcMSECorrectedPos_of_pos`, `ae_tendsto_mcMSENaive_nerBootstrap_mean`,
  `ae_tendsto_mcMSECorrected_nerBootstrap_mean`,
  `ae_tendsto_mcMSECorrectedPos_nerBootstrap_mean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10812

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

/-! ### 1. Exact and Monte Carlo parametric bootstrap total MSE estimators -/

section ParametricBootstrap

/-- Exact parametric bootstrap naive total MSE estimator `E_{y^*}[(sebStar - deltaPrimeStar)^2]`. -/
noncomputable def pbMSENaive {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar : Ω_star → ℝ) : ℝ :=
  ∫ ω, (sebStar ω - deltaPrimeStar ω) ^ 2 ∂P_boot

/-- Definitional unfolding of `pbMSENaive`. -/
theorem pbMSENaive_def {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar : Ω_star → ℝ) :
    pbMSENaive P_boot sebStar deltaPrimeStar =
      ∫ ω, (sebStar ω - deltaPrimeStar ω) ^ 2 ∂P_boot := by rfl

/-- `pbMSENaive` vanishes when `sebStar = deltaPrimeStar`. -/
@[simp, grind =]
theorem pbMSENaive_self {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (f : Ω_star → ℝ) : pbMSENaive P_boot f f = 0 := by
  simp [pbMSENaive_def]

/-- `pbMSENaive` is always nonnegative. -/
theorem pbMSENaive_nonneg {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar : Ω_star → ℝ) :
    0 ≤ pbMSENaive P_boot sebStar deltaPrimeStar := by
  rw [pbMSENaive_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact parametric bootstrap bias-corrected total MSE estimator
`pbMSENaive + E_{y^*}[2 * covEstStar - varEstStar]`. -/
noncomputable def pbMSECorrected {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ) : ℝ :=
  pbMSENaive P_boot sebStar deltaPrimeStar + ∫ ω, (2 * covEstStar ω - varEstStar ω) ∂P_boot

/-- Definitional unfolding of `pbMSECorrected`. -/
theorem pbMSECorrected_def {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ) :
    pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar =
      pbMSENaive P_boot sebStar deltaPrimeStar +
        ∫ ω, (2 * covEstStar ω - varEstStar ω) ∂P_boot := by rfl

/-- `pbMSECorrected` is the specialization of `totalMSEEstimator` to `hatEy g = ∫ g ∂P_boot`. -/
theorem pbMSECorrected_eq_totalMSEEstimator {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ) :
    pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar =
      totalMSEEstimator (fun g ↦ ∫ ω, g ω ∂P_boot) sebStar deltaPrimeStar covEstStar varEstStar :=
  by rw [pbMSECorrected_def, pbMSENaive_def, totalMSEEstimator_def]

/-- Positivity-truncated parametric bootstrap total MSE estimator: retains `pbMSECorrected` when
nonnegative and falls back to `pbMSENaive` when `pbMSECorrected < 0`. -/
noncomputable def pbMSECorrectedPos {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ) : ℝ :=
  if 0 ≤ pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar then
    pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar
  else pbMSENaive P_boot sebStar deltaPrimeStar

/-- Definitional unfolding of `pbMSECorrectedPos`. -/
theorem pbMSECorrectedPos_def {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ) :
    pbMSECorrectedPos P_boot sebStar deltaPrimeStar covEstStar varEstStar =
      if 0 ≤ pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar then
        pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar
      else pbMSENaive P_boot sebStar deltaPrimeStar := by rfl

/-- When `0 ≤ pbMSECorrected`, `pbMSECorrectedPos` equals `pbMSECorrected`. -/
theorem pbMSECorrectedPos_of_nonneg {Ω_star : Type*} [MeasurableSpace Ω_star]
    {P_boot : Measure Ω_star} {sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ}
    (h : 0 ≤ pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar) :
    pbMSECorrectedPos P_boot sebStar deltaPrimeStar covEstStar varEstStar =
      pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- When `pbMSECorrected < 0`, `pbMSECorrectedPos` falls back to `pbMSENaive`. -/
theorem pbMSECorrectedPos_of_neg {Ω_star : Type*} [MeasurableSpace Ω_star]
    {P_boot : Measure Ω_star} {sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ}
    (h : pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar < 0) :
    pbMSECorrectedPos P_boot sebStar deltaPrimeStar covEstStar varEstStar =
      pbMSENaive P_boot sebStar deltaPrimeStar :=
  ite_eq_right_iff.mpr fun hge ↦ absurd hge h.not_ge

/-- `pbMSECorrectedPos` is always nonnegative. -/
theorem pbMSECorrectedPos_nonneg {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ) :
    0 ≤ pbMSECorrectedPos P_boot sebStar deltaPrimeStar covEstStar varEstStar := by
  rw [pbMSECorrectedPos_def]; split_ifs with h
  · exact h
  · exact pbMSENaive_nonneg P_boot sebStar deltaPrimeStar

/-- `pbMSECorrectedPos` dominates `pbMSECorrected`. -/
theorem pbMSECorrected_le_pbMSECorrectedPos {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) (sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ) :
    pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar ≤
      pbMSECorrectedPos P_boot sebStar deltaPrimeStar covEstStar varEstStar := by
  rw [pbMSECorrectedPos_def]; split_ifs with h
  · exact le_rfl
  · exact (lt_of_not_ge h).le.trans (pbMSENaive_nonneg P_boot sebStar deltaPrimeStar)

/-- Monte Carlo `B`-replicate naive bootstrap MSE estimator
`B⁻¹ ∑ b, (sebRep b - deltaPrimeRep b)^2`. -/
noncomputable def mcMSENaive (B : ℕ) (sebRep deltaPrimeRep : Fin B → ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B, (sebRep b - deltaPrimeRep b) ^ 2

/-- Definitional unfolding of `mcMSENaive`. -/
theorem mcMSENaive_def (B : ℕ) (sebRep deltaPrimeRep : Fin B → ℝ) :
    mcMSENaive B sebRep deltaPrimeRep =
      (B : ℝ)⁻¹ * ∑ b : Fin B, (sebRep b - deltaPrimeRep b) ^ 2 := by rfl

/-- `mcMSENaive` vanishes when `sebRep = deltaPrimeRep`. -/
@[simp, grind =]
theorem mcMSENaive_self (B : ℕ) (f : Fin B → ℝ) : mcMSENaive B f f = 0 := by simp [mcMSENaive_def]

/-- `mcMSENaive` is always nonnegative. -/
theorem mcMSENaive_nonneg (B : ℕ) (sebRep deltaPrimeRep : Fin B → ℝ) :
    0 ≤ mcMSENaive B sebRep deltaPrimeRep := by
  rw [mcMSENaive_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `mcMSENaive` is strictly positive whenever at least one bootstrap replicate has
`sebRep b ≠ deltaPrimeRep b`. -/
theorem mcMSENaive_pos {B : ℕ} {sebRep deltaPrimeRep : Fin B → ℝ}
    (h : ∃ b : Fin B, sebRep b ≠ deltaPrimeRep b) :
    0 < mcMSENaive B sebRep deltaPrimeRep := by
  rcases h with ⟨b₀, hb₀⟩; rw [mcMSENaive_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr b₀.pos))
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨b₀, Finset.mem_univ b₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hb₀)⟩)

/-- Monte Carlo `B`-replicate corrected bootstrap total MSE estimator
`mcMSENaive + B⁻¹ ∑ b, (2 * covRep b - varRep b)`. -/
noncomputable def mcMSECorrected (B : ℕ) (sebRep deltaPrimeRep covRep varRep : Fin B → ℝ) : ℝ :=
  mcMSENaive B sebRep deltaPrimeRep + (B : ℝ)⁻¹ * ∑ b : Fin B, (2 * covRep b - varRep b)

/-- Definitional unfolding of `mcMSECorrected`. -/
theorem mcMSECorrected_def (B : ℕ) (sebRep deltaPrimeRep covRep varRep : Fin B → ℝ) :
    mcMSECorrected B sebRep deltaPrimeRep covRep varRep =
      mcMSENaive B sebRep deltaPrimeRep +
        (B : ℝ)⁻¹ * ∑ b : Fin B, (2 * covRep b - varRep b) := by rfl

/-- Monte Carlo `B`-replicate positivity-truncated corrected total MSE estimator: retains
`mcMSECorrected` when nonnegative and falls back to `mcMSENaive` otherwise. -/
noncomputable def mcMSECorrectedPos (B : ℕ) (sebRep deltaPrimeRep covRep varRep : Fin B → ℝ) : ℝ :=
  if 0 ≤ mcMSECorrected B sebRep deltaPrimeRep covRep varRep then
    mcMSECorrected B sebRep deltaPrimeRep covRep varRep
  else mcMSENaive B sebRep deltaPrimeRep

/-- Definitional unfolding of `mcMSECorrectedPos`. -/
theorem mcMSECorrectedPos_def (B : ℕ) (sebRep deltaPrimeRep covRep varRep : Fin B → ℝ) :
    mcMSECorrectedPos B sebRep deltaPrimeRep covRep varRep =
      if 0 ≤ mcMSECorrected B sebRep deltaPrimeRep covRep varRep then
        mcMSECorrected B sebRep deltaPrimeRep covRep varRep
      else mcMSENaive B sebRep deltaPrimeRep := by rfl

/-- When `0 ≤ mcMSECorrected`, `mcMSECorrectedPos` agrees with `mcMSECorrected`. -/
theorem mcMSECorrectedPos_of_nonneg {B : ℕ} {sebRep deltaPrimeRep covRep varRep : Fin B → ℝ}
    (h : 0 ≤ mcMSECorrected B sebRep deltaPrimeRep covRep varRep) :
    mcMSECorrectedPos B sebRep deltaPrimeRep covRep varRep =
      mcMSECorrected B sebRep deltaPrimeRep covRep varRep :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- When `mcMSECorrected < 0`, `mcMSECorrectedPos` falls back to `mcMSENaive`. -/
theorem mcMSECorrectedPos_of_neg {B : ℕ} {sebRep deltaPrimeRep covRep varRep : Fin B → ℝ}
    (h : mcMSECorrected B sebRep deltaPrimeRep covRep varRep < 0) :
    mcMSECorrectedPos B sebRep deltaPrimeRep covRep varRep =
      mcMSENaive B sebRep deltaPrimeRep :=
  ite_eq_right_iff.mpr fun hge ↦ absurd hge h.not_ge

/-- `mcMSECorrectedPos` is always nonnegative. -/
theorem mcMSECorrectedPos_nonneg (B : ℕ) (sebRep deltaPrimeRep covRep varRep : Fin B → ℝ) :
    0 ≤ mcMSECorrectedPos B sebRep deltaPrimeRep covRep varRep := by
  rw [mcMSECorrectedPos_def]; split_ifs with h
  · exact h
  · exact mcMSENaive_nonneg B sebRep deltaPrimeRep

/-- `mcMSECorrectedPos` dominates `mcMSECorrected`. -/
theorem mcMSECorrected_le_mcMSECorrectedPos (B : ℕ)
    (sebRep deltaPrimeRep covRep varRep : Fin B → ℝ) :
    mcMSECorrected B sebRep deltaPrimeRep covRep varRep ≤
      mcMSECorrectedPos B sebRep deltaPrimeRep covRep varRep := by
  rw [mcMSECorrectedPos_def]; split_ifs with h
  · exact le_rfl
  · exact (lt_of_not_ge h).le.trans (mcMSENaive_nonneg B sebRep deltaPrimeRep)

/-- Exact characterization of strict positivity `0 < mcMSECorrectedPos`. -/
theorem mcMSECorrectedPos_pos_iff (B : ℕ) (sebRep deltaPrimeRep covRep varRep : Fin B → ℝ) :
    0 < mcMSECorrectedPos B sebRep deltaPrimeRep covRep varRep ↔
      0 < mcMSECorrected B sebRep deltaPrimeRep covRep varRep ∨
        (mcMSECorrected B sebRep deltaPrimeRep covRep varRep < 0 ∧
          ∃ b : Fin B, sebRep b ≠ deltaPrimeRep b) := by
  rw [mcMSECorrectedPos_def]; split_ifs with h
  · exact ⟨Or.inl, fun h' ↦ h'.elim id fun ⟨hneg, _⟩ ↦ absurd hneg h.not_gt⟩
  · have hneg : mcMSECorrected B sebRep deltaPrimeRep covRep varRep < 0 := lt_of_not_ge h
    refine ⟨fun hna ↦ Or.inr ⟨hneg, ?_⟩,
      fun h' ↦ h'.elim (fun hp ↦ absurd hp.le h) fun ⟨_, hex⟩ ↦ mcMSENaive_pos hex⟩
    by_contra h_all; push Not at h_all
    rw [funext h_all, mcMSENaive_self] at hna; exact lt_irrefl 0 hna

/-- Whenever `∃ b, sebRep b ≠ deltaPrimeRep b` and `mcMSECorrected ≠ 0`,
`mcMSECorrectedPos` is strictly positive. -/
theorem mcMSECorrectedPos_pos {B : ℕ} {sebRep deltaPrimeRep covRep varRep : Fin B → ℝ}
    (hex : ∃ b : Fin B, sebRep b ≠ deltaPrimeRep b)
    (hne : mcMSECorrected B sebRep deltaPrimeRep covRep varRep ≠ 0) :
    0 < mcMSECorrectedPos B sebRep deltaPrimeRep covRep varRep := by
  rw [mcMSECorrectedPos_pos_iff]
  exact (lt_or_gt_of_ne hne).elim (fun hneg ↦ Or.inr ⟨hneg, hex⟩) Or.inl

/-- Monte Carlo unbiasedness of `mcMSENaive` for `pbMSENaive` whenever `0 < B` and each replicate
`rep b` has marginal bootstrap law `P_boot`. -/
theorem integral_mcMSENaive_eq {Ω_mc Ω_star : Type*} [MeasurableSpace Ω_mc] [MeasurableSpace Ω_star]
    {P_mc : Measure Ω_mc} {P_boot : Measure Ω_star} {B : ℕ} (hB : 0 < B)
    {rep : Fin B → Ω_mc → Ω_star} (hLaw : ∀ b : Fin B, HasLaw (rep b) P_boot P_mc)
    {sebStar deltaPrimeStar : Ω_star → ℝ}
    (hint : Integrable (fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2) P_boot) :
    ∫ ω, mcMSENaive B (fun b ↦ sebStar (rep b ω)) (fun b ↦ deltaPrimeStar (rep b ω)) ∂P_mc =
      pbMSENaive P_boot sebStar deltaPrimeStar := by
  let g : Ω_star → ℝ := fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2
  have hrep_eq : ∀ b : Fin B, ∫ ω, g (rep b ω) ∂P_mc = pbMSENaive P_boot sebStar deltaPrimeStar :=
    fun b ↦ (hLaw b).integral_comp hint.aestronglyMeasurable
  simp_rw [mcMSENaive_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun b _ ↦ (hLaw b).integrable_fun_comp hint,
    Finset.sum_congr rfl fun b _ ↦ hrep_eq b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.ne'), one_mul]

/-- Monte Carlo unbiasedness of `mcMSECorrected` for `pbMSECorrected` whenever `0 < B` and each
replicate `rep b` has marginal bootstrap law `P_boot`. -/
theorem integral_mcMSECorrected_eq {Ω_mc Ω_star : Type*}
    [MeasurableSpace Ω_mc] [MeasurableSpace Ω_star]
    {P_mc : Measure Ω_mc} {P_boot : Measure Ω_star} {B : ℕ} (hB : 0 < B)
    {rep : Fin B → Ω_mc → Ω_star} (hLaw : ∀ b : Fin B, HasLaw (rep b) P_boot P_mc)
    {sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ}
    (hint_na : Integrable (fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2) P_boot)
    (hint_corr : Integrable (fun z ↦ 2 * covEstStar z - varEstStar z) P_boot) :
    ∫ ω,
        mcMSECorrected B (fun b ↦ sebStar (rep b ω)) (fun b ↦ deltaPrimeStar (rep b ω))
          (fun b ↦ covEstStar (rep b ω)) (fun b ↦ varEstStar (rep b ω)) ∂P_mc =
      pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar := by
  let g_c : Ω_star → ℝ := fun z ↦ 2 * covEstStar z - varEstStar z
  have hna_int : Integrable
      (fun ω ↦ mcMSENaive B (fun b ↦ sebStar (rep b ω)) (fun b ↦ deltaPrimeStar (rep b ω))) P_mc :=
    by
      simp_rw [mcMSENaive_def]
      exact (integrable_finsetSum Finset.univ fun b _ ↦
        (hLaw b).integrable_fun_comp hint_na).const_mul _
  have hc_int : Integrable (fun ω ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, g_c (rep b ω)) P_mc :=
    (integrable_finsetSum Finset.univ fun b _ ↦ (hLaw b).integrable_fun_comp hint_corr).const_mul _
  have hrep_c : ∀ b : Fin B, ∫ ω, g_c (rep b ω) ∂P_mc = ∫ z, g_c z ∂P_boot :=
    fun b ↦ (hLaw b).integral_comp hint_corr.aestronglyMeasurable
  simp_rw [mcMSECorrected_def]
  rw [integral_add hna_int hc_int, integral_mcMSENaive_eq hB hLaw hint_na, integral_const_mul,
    integral_finsetSum Finset.univ fun b _ ↦ (hLaw b).integrable_fun_comp hint_corr,
    Finset.sum_congr rfl fun b _ ↦ hrep_c b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.ne'), one_mul,
    pbMSECorrected_def]

/-- Concrete i.i.d. product-measure specialization of `integral_mcMSECorrected_eq` on
`Measure.pi (fun _ : Fin B ↦ P_boot)`. -/
theorem integral_mcMSECorrected_pi_eq {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) [IsProbabilityMeasure P_boot] {B : ℕ} (hB : 0 < B)
    {sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ}
    (hint_na : Integrable (fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2) P_boot)
    (hint_corr : Integrable (fun z ↦ 2 * covEstStar z - varEstStar z) P_boot) :
    ∫ ω,
        mcMSECorrected B (fun b ↦ sebStar (ω b)) (fun b ↦ deltaPrimeStar (ω b))
          (fun b ↦ covEstStar (ω b)) (fun b ↦ varEstStar (ω b))
          ∂(Measure.pi fun _ : Fin B ↦ P_boot) =
      pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar :=
  integral_mcMSECorrected_eq hB
    (fun b ↦ (measurePreserving_eval (fun _ : Fin B ↦ P_boot) b).hasLaw) hint_na hint_corr

end ParametricBootstrap

/-! ### 2. Coupled two-sample NER bootstrap carrier (Steps 2–4) -/

section CoupledNERBootstrap

/-- Coupled single-area Gaussian bootstrap probability measure on
`ℝ × ((Fin N → ℝ) × (Fin N → ℝ))` generating a shared bootstrap area random effect `u^*` together
with independent unit error vectors `e'^*` (for the large survey `s_d'`) and `e^*` (for the primary
survey `s_d`). -/
noncomputable def nerBootstrapAreaMeasure (N : ℕ) (σuSqHat σeSqHat : ℝ) :
    Measure (ℝ × ((Fin N → ℝ) × (Fin N → ℝ))) :=
  (gaussianReal 0 σuSqHat.toNNReal).prod
    ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSqHat.toNNReal).prod
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSqHat.toNNReal))

/-- Definitional unfolding of `nerBootstrapAreaMeasure`. -/
theorem nerBootstrapAreaMeasure_def (N : ℕ) (σuSqHat σeSqHat : ℝ) :
    nerBootstrapAreaMeasure N σuSqHat σeSqHat =
      (gaussianReal 0 σuSqHat.toNNReal).prod
        ((Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSqHat.toNNReal).prod
          (Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSqHat.toNNReal)) := by rfl

/-- `nerBootstrapAreaMeasure` is a probability measure. -/
theorem isProbabilityMeasure_nerBootstrapAreaMeasure (N : ℕ) (σuSqHat σeSqHat : ℝ) :
    IsProbabilityMeasure (nerBootstrapAreaMeasure N σuSqHat σeSqHat) := by
  rw [nerBootstrapAreaMeasure_def]; infer_instance

private lemma measurePreserving_nerBootstrapLarge (N : ℕ) (σuSqHat σeSqHat : ℝ) :
    MeasurePreserving (fun ω : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ (ω.1, ω.2.1))
      (nerBootstrapAreaMeasure N σuSqHat σeSqHat) (nerProductMeasure N σuSqHat σeSqHat) := by
  rw [nerBootstrapAreaMeasure_def, nerProductMeasure_def]
  let μu := gaussianReal 0 σuSqHat.toNNReal
  let μe := Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSqHat.toNNReal
  exact (MeasurePreserving.id μu).prod (measurePreserving_fst (μ := μe) (ν := μe))

private lemma measurePreserving_nerBootstrapSmall (N : ℕ) (σuSqHat σeSqHat : ℝ) :
    MeasurePreserving (fun ω : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ (ω.1, ω.2.2))
      (nerBootstrapAreaMeasure N σuSqHat σeSqHat) (nerProductMeasure N σuSqHat σeSqHat) := by
  rw [nerBootstrapAreaMeasure_def, nerProductMeasure_def]
  let μu := gaussianReal 0 σuSqHat.toNNReal
  let μe := Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSqHat.toNNReal
  exact (MeasurePreserving.id μu).prod (measurePreserving_snd (μ := μe) (ν := μe))

/-- The large-survey bootstrap responses `y'^*_i(ω) = x_i^t βHat + ω.1 + ω.2.1 i` satisfy
`IsAreaNERModel` under `nerBootstrapAreaMeasure` with area effect `u^*(ω) = ω.1`. -/
theorem isAreaNERModel_nerBootstrapLarge {N p : ℕ} (x : Fin N → Fin p → ℝ) (βHat : Fin p → ℝ)
    {σuSqHat σeSqHat : ℝ} (hσu : 0 < σuSqHat) (hσe : 0 < σeSqHat) :
    IsAreaNERModel (nerBootstrapAreaMeasure N σuSqHat σeSqHat) x βHat σuSqHat σeSqHat
      (fun ω ↦ ω.1) (fun i ω ↦ ω.2.1 i) (fun i ω ↦ x i ⬝ᵥ βHat + ω.1 + ω.2.1 i) := by
  have hbase := isAreaNERModel_nerProductMeasure x βHat hσu hσe
  have mp := measurePreserving_nerBootstrapLarge N σuSqHat σeSqHat
  refine
    { σu_pos := hσu
      σe_pos := hσe
      model_eq := fun _ _ ↦ rfl
      u_law := hbase.u_law.comp mp.hasLaw
      e_law := fun i ↦ (hbase.e_law i).comp mp.hasLaw
      indep_ue := ?_ }
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ o ∈ S,
      (Option.elim o (fun ω : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω.1)
        (fun i ω ↦ ω.2.1 i)) ⁻¹' sets o) =
      (fun ω : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ (ω.1, ω.2.1)) ⁻¹'
        (⋂ o ∈ S, (Option.elim o (fun q : ℝ × (Fin N → ℝ) ↦ q.1)
          (fun i q ↦ q.2 i)) ⁻¹' sets o) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]; refine forall₂_congr fun o _ ↦ ?_
    cases o <;> rfl
  have hm_inter : MeasurableSet (⋂ o ∈ S,
      (Option.elim o (fun q : ℝ × (Fin N → ℝ) ↦ q.1) (fun i q ↦ q.2 i)) ⁻¹' sets o) :=
    MeasurableSet.biInter S.countable_toSet fun o ho ↦ by
      cases o with
      | none => exact measurable_fst (hsets none ho)
      | some i => exact ((measurable_pi_apply i).comp measurable_snd) (hsets (some i) ho)
  rw [hpre, mp.measure_preimage hm_inter.nullMeasurableSet,
    hbase.indep_ue.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun o ho ↦ ?_
  symm
  cases o with
  | none => exact mp.measure_preimage (measurable_fst (hsets none ho)).nullMeasurableSet
  | some i =>
      exact mp.measure_preimage
        (((measurable_pi_apply i).comp measurable_snd) (hsets (some i) ho)).nullMeasurableSet

/-- The small-survey bootstrap responses `y^*_i(ω) = x_i^t βHat + ω.1 + ω.2.2 i` share the same
bootstrap area effect `u^*(ω) = ω.1` and satisfy `IsAreaNERModel` under
`nerBootstrapAreaMeasure`. -/
theorem isAreaNERModel_nerBootstrapSmall {N p : ℕ} (x : Fin N → Fin p → ℝ) (βHat : Fin p → ℝ)
    {σuSqHat σeSqHat : ℝ} (hσu : 0 < σuSqHat) (hσe : 0 < σeSqHat) :
    IsAreaNERModel (nerBootstrapAreaMeasure N σuSqHat σeSqHat) x βHat σuSqHat σeSqHat
      (fun ω ↦ ω.1) (fun i ω ↦ ω.2.2 i) (fun i ω ↦ x i ⬝ᵥ βHat + ω.1 + ω.2.2 i) := by
  have hbase := isAreaNERModel_nerProductMeasure x βHat hσu hσe
  have mp := measurePreserving_nerBootstrapSmall N σuSqHat σeSqHat
  refine
    { σu_pos := hσu
      σe_pos := hσe
      model_eq := fun _ _ ↦ rfl
      u_law := hbase.u_law.comp mp.hasLaw
      e_law := fun i ↦ (hbase.e_law i).comp mp.hasLaw
      indep_ue := ?_ }
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ o ∈ S,
      (Option.elim o (fun ω : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω.1)
        (fun i ω ↦ ω.2.2 i)) ⁻¹' sets o) =
      (fun ω : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ (ω.1, ω.2.2)) ⁻¹'
        (⋂ o ∈ S, (Option.elim o (fun q : ℝ × (Fin N → ℝ) ↦ q.1)
          (fun i q ↦ q.2 i)) ⁻¹' sets o) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]; refine forall₂_congr fun o _ ↦ ?_
    cases o <;> rfl
  have hm_inter : MeasurableSet (⋂ o ∈ S,
      (Option.elim o (fun q : ℝ × (Fin N → ℝ) ↦ q.1) (fun i q ↦ q.2 i)) ⁻¹' sets o) :=
    MeasurableSet.biInter S.countable_toSet fun o ho ↦ by
      cases o with
      | none => exact measurable_fst (hsets none ho)
      | some i => exact ((measurable_pi_apply i).comp measurable_snd) (hsets (some i) ho)
  rw [hpre, mp.measure_preimage hm_inter.nullMeasurableSet,
    hbase.indep_ue.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun o ho ↦ ?_
  symm
  cases o with
  | none => exact mp.measure_preimage (measurable_fst (hsets none ho)).nullMeasurableSet
  | some i =>
      exact mp.measure_preimage
        (((measurable_pi_apply i).comp measurable_snd) (hsets (some i) ho)).nullMeasurableSet

/-- The large-survey unit errors `ω.2.1` and small-survey unit errors `ω.2.2` are independent
under `nerBootstrapAreaMeasure`. -/
theorem indepFun_nerBootstrapErrors (N : ℕ) (σuSqHat σeSqHat : ℝ) :
    (fun ω : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) ↦ ω.2.1) ⟂ᵢ[nerBootstrapAreaMeasure N σuSqHat σeSqHat]
      (fun ω ↦ ω.2.2) := by
  have : IsProbabilityMeasure (nerBootstrapAreaMeasure N σuSqHat σeSqHat) :=
    isProbabilityMeasure_nerBootstrapAreaMeasure N σuSqHat σeSqHat
  let μu := gaussianReal 0 σuSqHat.toNNReal
  let μe := Measure.pi fun _ : Fin N ↦ gaussianReal 0 σeSqHat.toNNReal
  refine indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop) |>.mpr ?_
  have mp2 : MeasurePreserving (@Prod.snd ℝ ((Fin N → ℝ) × (Fin N → ℝ)))
      (nerBootstrapAreaMeasure N σuSqHat σeSqHat) (μe.prod μe) :=
    measurePreserving_snd (μ := μu) (ν := μe.prod μe)
  have hfst : (nerBootstrapAreaMeasure N σuSqHat σeSqHat).map (fun ω ↦ ω.2.1) = μe :=
    ((measurePreserving_fst (μ := μe) (ν := μe)).comp mp2).map_eq
  have hsnd : (nerBootstrapAreaMeasure N σuSqHat σeSqHat).map (fun ω ↦ ω.2.2) = μe :=
    ((measurePreserving_snd (μ := μe) (ν := μe)).comp mp2).map_eq
  rw [hfst, hsnd]; exact mp2.map_eq

/-- Coupled large-survey bootstrap population response vector
`y'^*_i(z) = x_i ⬝ᵥ βHat + z.1 + z.2.1 i` sharing area effect `z.1`. -/
def nerBootstrapLargeY {N p : ℕ} (x : Fin N → Fin p → ℝ) (βHat : Fin p → ℝ)
    (z : ℝ × ((Fin N → ℝ) × (Fin N → ℝ))) (i : Fin N) : ℝ :=
  x i ⬝ᵥ βHat + z.1 + z.2.1 i

/-- Coordinate evaluation of `nerBootstrapLargeY`. -/
@[simp, grind =]
theorem nerBootstrapLargeY_apply {N p : ℕ} (x : Fin N → Fin p → ℝ) (βHat : Fin p → ℝ)
    (z : ℝ × ((Fin N → ℝ) × (Fin N → ℝ))) (i : Fin N) :
    nerBootstrapLargeY x βHat z i = x i ⬝ᵥ βHat + z.1 + z.2.1 i := by rfl

/-- Coupled primary-survey bootstrap population response vector
`y^*_i(z) = x_i ⬝ᵥ βHat + z.1 + z.2.2 i` sharing area effect `z.1`. -/
def nerBootstrapSmallY {N p : ℕ} (x : Fin N → Fin p → ℝ) (βHat : Fin p → ℝ)
    (z : ℝ × ((Fin N → ℝ) × (Fin N → ℝ))) (i : Fin N) : ℝ :=
  x i ⬝ᵥ βHat + z.1 + z.2.2 i

/-- Coordinate evaluation of `nerBootstrapSmallY`. -/
@[simp, grind =]
theorem nerBootstrapSmallY_apply {N p : ℕ} (x : Fin N → Fin p → ℝ) (βHat : Fin p → ℝ)
    (z : ℝ × ((Fin N → ℝ) × (Fin N → ℝ))) (i : Fin N) :
    nerBootstrapSmallY x βHat z i = x i ⬝ᵥ βHat + z.1 + z.2.2 i := by rfl

/-- Bootstrap unit-level empirical best linear predictor vector built from the primary-sample
mean of `nerBootstrapSmallY`. -/
noncomputable def nerBootstrapUnitEB {N p : ℕ} (s : Finset (Fin N)) (x : Fin N → Fin p → ℝ)
    (βHat : Fin p → ℝ) (γHat : ℝ) (z : ℝ × ((Fin N → ℝ) × (Fin N → ℝ))) (i : Fin N) : ℝ :=
  nerUnitMeanPred (x i) (sampleCovariateMean s x)
    (sampleMean s (nerBootstrapSmallY x βHat z)) βHat γHat

/-- Coordinate evaluation of `nerBootstrapUnitEB`. -/
@[simp, grind =]
theorem nerBootstrapUnitEB_apply {N p : ℕ} (s : Finset (Fin N)) (x : Fin N → Fin p → ℝ)
    (βHat : Fin p → ℝ) (γHat : ℝ) (z : ℝ × ((Fin N → ℝ) × (Fin N → ℝ))) (i : Fin N) :
    nerBootstrapUnitEB s x βHat γHat z i =
      nerUnitMeanPred (x i) (sampleCovariateMean s x)
        (sampleMean s (nerBootstrapSmallY x βHat z)) βHat γHat := by rfl

private lemma nerBootstrap_integrable_mean_terms {Ω' : Type*} [MeasurableSpace Ω']
    {N p : ℕ} (P_s' : Measure Ω') (S' : Ω' → Finset (Fin N)) (ω' : Ω')
    (w : Fin N → ℝ) (s : Finset (Fin N)) (x : Fin N → Fin p → ℝ)
    (βHat : Fin p → ℝ) {σuSqHat σeSqHat : ℝ} (hσu : 0 < σuSqHat) (hσe : 0 < σeSqHat)
    (γHat : ℝ) :
    Integrable (fun z ↦
        (surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat z) -
          surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat z)) ^ 2)
        (nerBootstrapAreaMeasure N σuSqHat σeSqHat) ∧
      Integrable (fun z ↦
        2 * sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat z)
              (nerBootstrapLargeY x βHat z) ω' -
          sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat z) ω')
        (nerBootstrapAreaMeasure N σuSqHat σeSqHat) := by
  let P_boot := nerBootstrapAreaMeasure N σuSqHat σeSqHat
  have : IsProbabilityMeasure P_boot :=
    isProbabilityMeasure_nerBootstrapAreaMeasure N σuSqHat σeSqHat
  have hL := isAreaNERModel_nerBootstrapLarge x βHat hσu hσe
  have hS := isAreaNERModel_nerBootstrapSmall x βHat hσu hσe
  have hyL_mem : ∀ i : Fin N, MemLp (fun z ↦ nerBootstrapLargeY x βHat z i) 2 P_boot := hL.y_memLp
  have huEB_mem : ∀ i : Fin N, MemLp (fun z ↦ nerBootstrapUnitEB s x βHat γHat z i) 2 P_boot :=
    fun i ↦ by
      have hsm : MemLp (fun z ↦ sampleMean s (nerBootstrapSmallY x βHat z)) 2 P_boot := by
        have hf : (fun z ↦ sampleMean s (nerBootstrapSmallY x βHat z)) =
            (s.card : ℝ)⁻¹ • ∑ k ∈ s, fun z ↦ nerBootstrapSmallY x βHat z k := by
          ext z; simp [sampleMean_def]
        rw [hf]; exact (memLp_finsetSum' s fun k _ ↦ hS.y_memLp k).const_smul _
      have heq : (fun z ↦ nerBootstrapUnitEB s x βHat γHat z i) =
          fun z ↦ x i ⬝ᵥ βHat + γHat * (sampleMean s (nerBootstrapSmallY x βHat z) -
            sampleCovariateMean s x ⬝ᵥ βHat) :=
        funext fun _ ↦ nerUnitMeanPred_def _ _ _ _ _
      rw [heq]; exact (memLp_const _).add ((hsm.sub (memLp_const _)).const_smul γHat)
  have hseb_mem : MemLp (fun z ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat z))
      2 P_boot := by
    have heq : (fun z ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat z)) =
        (surveyWeightsTotal w (S' ω'))⁻¹ •
          ∑ i ∈ S' ω', w i • fun z ↦ nerBootstrapUnitEB s x βHat γHat z i := by
      ext z; simp [surveyEB_def, surveyBestPredictor_def, Finset.sum_apply]
    rw [heq]
    exact (memLp_finsetSum' (S' ω') fun i _ ↦ (huEB_mem i).const_smul (w i)).const_smul _
  have hdp_mem : MemLp (fun z ↦
      surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat z)) 2 P_boot := by
    have heq : (fun z ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat z)) =
        (surveyWeightsTotal w (S' ω'))⁻¹ •
          ∑ i ∈ S' ω', w i • fun z ↦ nerBootstrapLargeY x βHat z i := by
      ext z; simp [surveyExpansionIndicator_def, surveyBestPredictor_def, Finset.sum_apply]
    rw [heq]
    exact (memLp_finsetSum' (S' ω') fun i _ ↦ (hyL_mem i).const_smul (w i)).const_smul _
  have hcov_int : ∀ (f g : ℝ × ((Fin N → ℝ) × (Fin N → ℝ)) → Fin N → ℝ),
      (∀ i, MemLp (fun z ↦ f z i) 2 P_boot) → (∀ i, MemLp (fun z ↦ g z i) 2 P_boot) →
      Integrable (fun z ↦ sebDesignCovEst P_s' S' (f z) (g z) ω') P_boot := by
    intro f g hf hg
    let c : Fin N → Fin N → ℝ := fun i j ↦
      ((secondOrderInclusionProb P_s' S' i j -
          inclusionProb P_s' S' i * inclusionProb P_s' S' j) /
        secondOrderInclusionProb P_s' S' i j) /
        (inclusionProb P_s' S' i * inclusionProb P_s' S' j)
    have heq : (fun z ↦ sebDesignCovEst P_s' S' (f z) (g z) ω') =
        fun z ↦ ((Fintype.card (Fin N) : ℝ) ^ 2)⁻¹ *
          ∑ i ∈ S' ω', ∑ j ∈ S' ω', c i j * (f z i * g z j) := by
      ext z; rw [sebDesignCovEst_eq_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
    rw [heq]
    refine (integrable_finsetSum (S' ω') fun i _ ↦
      integrable_finsetSum (S' ω') fun j _ ↦ ?_).const_mul _
    exact ((hf i).integrable_mul (hg j)).const_mul (c i j)
  refine ⟨(hseb_mem.sub hdp_mem).integrable_sq, ?_⟩
  simp_rw [sebDesignVarEst_eq_sebDesignCovEst]
  exact ((hcov_int (nerBootstrapUnitEB s x βHat γHat) (nerBootstrapLargeY x βHat)
    huEB_mem hyL_mem).const_mul 2).sub
    (hcov_int (nerBootstrapLargeY x βHat) (nerBootstrapLargeY x βHat) hyL_mem hyL_mem)

/-- Concrete Monte Carlo unbiasedness theorem on `nerBootstrapAreaMeasure`: for any area size `N`,
primary sample `s`, realized auxiliary sample `S' ω'`, and fitted NER parameters
`(βHat, σuSqHat > 0, σeSqHat > 0)`, the `B`-replicate Monte Carlo estimator `mcMSECorrected`
built from `surveyEB`, `surveyExpansionIndicator`, `sebDesignCovEst`, and `sebDesignVarEst` on
coupled bootstrap populations `(nerBootstrapLargeY, nerBootstrapSmallY)` has exact expectation
`pbMSECorrected`. -/
theorem integral_mcMSECorrected_nerBootstrap_mean_eq {Ω' : Type*} [MeasurableSpace Ω']
    {N p B : ℕ} (hB : 0 < B) (P_s' : Measure Ω') (S' : Ω' → Finset (Fin N)) (ω' : Ω')
    (w : Fin N → ℝ) (s : Finset (Fin N)) (x : Fin N → Fin p → ℝ)
    (βHat : Fin p → ℝ) {σuSqHat σeSqHat : ℝ} (hσu : 0 < σuSqHat) (hσe : 0 < σeSqHat)
    (γHat : ℝ) :
    ∫ ω,
        mcMSECorrected B
          (fun b ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat (ω b)))
          (fun b ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat (ω b)))
          (fun b ↦ sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat (ω b))
            (nerBootstrapLargeY x βHat (ω b)) ω')
          (fun b ↦ sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat (ω b)) ω')
          ∂(Measure.pi fun _ : Fin B ↦ nerBootstrapAreaMeasure N σuSqHat σeSqHat) =
      pbMSECorrected (nerBootstrapAreaMeasure N σuSqHat σeSqHat)
        (fun z ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat z))
        (fun z ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat z))
        (fun z ↦ sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat z)
          (nerBootstrapLargeY x βHat z) ω')
        (fun z ↦ sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat z) ω') := by
  have : IsProbabilityMeasure (nerBootstrapAreaMeasure N σuSqHat σeSqHat) :=
    isProbabilityMeasure_nerBootstrapAreaMeasure N σuSqHat σeSqHat
  obtain ⟨hsq, hcorr⟩ :=
    nerBootstrap_integrable_mean_terms P_s' S' ω' w s x βHat hσu hσe γHat
  exact integral_mcMSECorrected_pi_eq
    (nerBootstrapAreaMeasure N σuSqHat σeSqHat) hB hsq hcorr

end CoupledNERBootstrap

/-! ### 3. Strong Law of Large Numbers convergence of Monte Carlo bootstrap estimators -/

section BootstrapStrongLaw

/-- Strong Law of Large Numbers almost-sure convergence of `mcMSENaive B` to `pbMSENaive` as
`B → ∞` along i.i.d. bootstrap replicates drawn from `Measure.infinitePi fun _ : ℕ ↦ P_boot`. -/
theorem ae_tendsto_mcMSENaive {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) [IsProbabilityMeasure P_boot]
    {sebStar deltaPrimeStar : Ω_star → ℝ}
    (hsq : Integrable (fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2) P_boot) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P_boot),
      Tendsto (fun B : ℕ ↦
        mcMSENaive B (fun b : Fin B ↦ sebStar (ω b)) (fun b : Fin B ↦ deltaPrimeStar (ω b)))
        atTop (nhds (pbMSENaive P_boot sebStar deltaPrimeStar)) := by
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi P_boot hsq] with ω hω
  rw [pbMSENaive_def]
  refine hω.congr fun B ↦ ?_
  rw [smul_eq_mul, mcMSENaive_def,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (sebStar (ω i) - deltaPrimeStar (ω i)) ^ 2) B]

/-- Strong Law of Large Numbers almost-sure convergence of `mcMSECorrected B` to
`pbMSECorrected` as `B → ∞` along i.i.d. bootstrap replicates drawn from
`Measure.infinitePi fun _ : ℕ ↦ P_boot`. -/
theorem ae_tendsto_mcMSECorrected {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) [IsProbabilityMeasure P_boot]
    {sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ}
    (hsq : Integrable (fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2) P_boot)
    (hcorr : Integrable (fun z ↦ 2 * covEstStar z - varEstStar z) P_boot) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P_boot),
      Tendsto (fun B : ℕ ↦
        mcMSECorrected B (fun b : Fin B ↦ sebStar (ω b)) (fun b : Fin B ↦ deltaPrimeStar (ω b))
          (fun b : Fin B ↦ covEstStar (ω b)) (fun b : Fin B ↦ varEstStar (ω b)))
        atTop (nhds (pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar)) := by
  filter_upwards [ae_tendsto_mcMSENaive P_boot hsq,
    TauCeti.Probability.strong_law_ae_infinitePi P_boot hcorr] with ω hna hc
  rw [pbMSECorrected_def]
  refine (hna.add hc).congr fun B ↦ ?_
  rw [smul_eq_mul, mcMSECorrected_def,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ 2 * covEstStar (ω i) - varEstStar (ω i)) B]

/-- Strong Law of Large Numbers almost-sure convergence of the positivity-truncated estimator
`mcMSECorrectedPos B` to `pbMSECorrectedPos` as `B → ∞` whenever `pbMSECorrected ≠ 0`. -/
theorem ae_tendsto_mcMSECorrectedPos_of_ne_zero {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) [IsProbabilityMeasure P_boot]
    {sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ}
    (hsq : Integrable (fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2) P_boot)
    (hcorr : Integrable (fun z ↦ 2 * covEstStar z - varEstStar z) P_boot)
    (hne : pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P_boot),
      Tendsto (fun B : ℕ ↦
        mcMSECorrectedPos B (fun b : Fin B ↦ sebStar (ω b)) (fun b : Fin B ↦ deltaPrimeStar (ω b))
          (fun b : Fin B ↦ covEstStar (ω b)) (fun b : Fin B ↦ varEstStar (ω b)))
        atTop (nhds (pbMSECorrectedPos P_boot sebStar deltaPrimeStar covEstStar varEstStar)) := by
  filter_upwards [ae_tendsto_mcMSENaive P_boot hsq,
    ae_tendsto_mcMSECorrected P_boot hsq hcorr] with ω hna htc
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [pbMSECorrectedPos_of_neg hneg]
    refine hna.congr' ?_
    filter_upwards [htc.eventually (isOpen_Iio.mem_nhds hneg)] with B hB
    exact (mcMSECorrectedPos_of_neg hB).symm
  · rw [pbMSECorrectedPos_of_nonneg hpos.le]
    refine htc.congr' ?_
    filter_upwards [htc.eventually (isOpen_Ioi.mem_nhds hpos)] with B hB
    exact (mcMSECorrectedPos_of_nonneg hB.le).symm

/-- Strong Law of Large Numbers almost-sure convergence of `mcMSECorrectedPos B` to
`pbMSECorrected` as `B → ∞` whenever `0 < pbMSECorrected`. -/
theorem ae_tendsto_mcMSECorrectedPos_of_pos {Ω_star : Type*} [MeasurableSpace Ω_star]
    (P_boot : Measure Ω_star) [IsProbabilityMeasure P_boot]
    {sebStar deltaPrimeStar covEstStar varEstStar : Ω_star → ℝ}
    (hsq : Integrable (fun z ↦ (sebStar z - deltaPrimeStar z) ^ 2) P_boot)
    (hcorr : Integrable (fun z ↦ 2 * covEstStar z - varEstStar z) P_boot)
    (hpos : 0 < pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P_boot),
      Tendsto (fun B : ℕ ↦
        mcMSECorrectedPos B (fun b : Fin B ↦ sebStar (ω b)) (fun b : Fin B ↦ deltaPrimeStar (ω b))
          (fun b : Fin B ↦ covEstStar (ω b)) (fun b : Fin B ↦ varEstStar (ω b)))
        atTop (nhds (pbMSECorrected P_boot sebStar deltaPrimeStar covEstStar varEstStar)) := by
  rw [← pbMSECorrectedPos_of_nonneg hpos.le]
  exact ae_tendsto_mcMSECorrectedPos_of_ne_zero P_boot hsq hcorr hpos.ne'

/-- Concrete Strong Law of Large Numbers convergence of `mcMSENaive B` on `nerBootstrapAreaMeasure`
as `B → ∞`, discharging all Gaussian moment hypotheses internally from `0 < σuSqHat` and
`0 < σeSqHat`. -/
theorem ae_tendsto_mcMSENaive_nerBootstrap_mean {N p : ℕ}
    (w : Fin N → ℝ) (s s' : Finset (Fin N)) (x : Fin N → Fin p → ℝ)
    (βHat : Fin p → ℝ) {σuSqHat σeSqHat : ℝ} (hσu : 0 < σuSqHat) (hσe : 0 < σeSqHat)
    (γHat : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ nerBootstrapAreaMeasure N σuSqHat σeSqHat),
      Tendsto (fun B : ℕ ↦
        mcMSENaive B
          (fun b ↦ surveyEB w s' (nerBootstrapUnitEB s x βHat γHat (ω b)))
          (fun b ↦ surveyExpansionIndicator w s' id (nerBootstrapLargeY x βHat (ω b))))
        atTop (nhds (pbMSENaive (nerBootstrapAreaMeasure N σuSqHat σeSqHat)
          (fun z ↦ surveyEB w s' (nerBootstrapUnitEB s x βHat γHat z))
          (fun z ↦ surveyExpansionIndicator w s' id (nerBootstrapLargeY x βHat z)))) := by
  have : IsProbabilityMeasure (nerBootstrapAreaMeasure N σuSqHat σeSqHat) :=
    isProbabilityMeasure_nerBootstrapAreaMeasure N σuSqHat σeSqHat
  have hsq : Integrable (fun z ↦
      (surveyEB w s' (nerBootstrapUnitEB s x βHat γHat z) -
        surveyExpansionIndicator w s' id (nerBootstrapLargeY x βHat z)) ^ 2)
      (nerBootstrapAreaMeasure N σuSqHat σeSqHat) :=
    (nerBootstrap_integrable_mean_terms (Measure.dirac s') id s' w s x βHat hσu hσe γHat).1
  exact (ae_tendsto_mcMSENaive (nerBootstrapAreaMeasure N σuSqHat σeSqHat) hsq).mono
    fun _ hω ↦ hω

/-- Concrete Strong Law of Large Numbers convergence of `mcMSECorrected B` on
`nerBootstrapAreaMeasure` as `B → ∞`, discharging all Gaussian moment hypotheses internally from
`0 < σuSqHat` and `0 < σeSqHat`. -/
theorem ae_tendsto_mcMSECorrected_nerBootstrap_mean {Ω' : Type*} [MeasurableSpace Ω']
    {N p : ℕ} (P_s' : Measure Ω') (S' : Ω' → Finset (Fin N)) (ω' : Ω')
    (w : Fin N → ℝ) (s : Finset (Fin N)) (x : Fin N → Fin p → ℝ)
    (βHat : Fin p → ℝ) {σuSqHat σeSqHat : ℝ} (hσu : 0 < σuSqHat) (hσe : 0 < σeSqHat)
    (γHat : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ nerBootstrapAreaMeasure N σuSqHat σeSqHat),
      Tendsto (fun B : ℕ ↦
        mcMSECorrected B
          (fun b ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat (ω b)))
          (fun b ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat (ω b)))
          (fun b ↦ sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat (ω b))
            (nerBootstrapLargeY x βHat (ω b)) ω')
          (fun b ↦ sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat (ω b)) ω'))
        atTop (nhds (pbMSECorrected (nerBootstrapAreaMeasure N σuSqHat σeSqHat)
          (fun z ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat z))
          (fun z ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat z))
          (fun z ↦ sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat z)
            (nerBootstrapLargeY x βHat z) ω')
          (fun z ↦ sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat z) ω'))) := by
  have : IsProbabilityMeasure (nerBootstrapAreaMeasure N σuSqHat σeSqHat) :=
    isProbabilityMeasure_nerBootstrapAreaMeasure N σuSqHat σeSqHat
  obtain ⟨hsq, hcorr⟩ :=
    nerBootstrap_integrable_mean_terms P_s' S' ω' w s x βHat hσu hσe γHat
  exact (ae_tendsto_mcMSECorrected
    (nerBootstrapAreaMeasure N σuSqHat σeSqHat) hsq hcorr).mono fun _ hω ↦ hω

/-- Concrete Strong Law of Large Numbers convergence of `mcMSECorrectedPos B` on
`nerBootstrapAreaMeasure` as `B → ∞` whenever `pbMSECorrected ≠ 0`. -/
theorem ae_tendsto_mcMSECorrectedPos_nerBootstrap_mean {Ω' : Type*} [MeasurableSpace Ω']
    {N p : ℕ} (P_s' : Measure Ω') (S' : Ω' → Finset (Fin N)) (ω' : Ω')
    (w : Fin N → ℝ) (s : Finset (Fin N)) (x : Fin N → Fin p → ℝ)
    (βHat : Fin p → ℝ) {σuSqHat σeSqHat : ℝ} (hσu : 0 < σuSqHat) (hσe : 0 < σeSqHat)
    (γHat : ℝ)
    (hne : pbMSECorrected (nerBootstrapAreaMeasure N σuSqHat σeSqHat)
      (fun z ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat z))
      (fun z ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat z))
      (fun z ↦ sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat z)
        (nerBootstrapLargeY x βHat z) ω')
      (fun z ↦ sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat z) ω') ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ nerBootstrapAreaMeasure N σuSqHat σeSqHat),
      Tendsto (fun B : ℕ ↦
        mcMSECorrectedPos B
          (fun b ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat (ω b)))
          (fun b ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat (ω b)))
          (fun b ↦ sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat (ω b))
            (nerBootstrapLargeY x βHat (ω b)) ω')
          (fun b ↦ sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat (ω b)) ω'))
        atTop (nhds (pbMSECorrectedPos (nerBootstrapAreaMeasure N σuSqHat σeSqHat)
          (fun z ↦ surveyEB w (S' ω') (nerBootstrapUnitEB s x βHat γHat z))
          (fun z ↦ surveyExpansionIndicator w (S' ω') id (nerBootstrapLargeY x βHat z))
          (fun z ↦ sebDesignCovEst P_s' S' (nerBootstrapUnitEB s x βHat γHat z)
            (nerBootstrapLargeY x βHat z) ω')
          (fun z ↦ sebDesignVarEst P_s' S' (nerBootstrapLargeY x βHat z) ω'))) := by
  have : IsProbabilityMeasure (nerBootstrapAreaMeasure N σuSqHat σeSqHat) :=
    isProbabilityMeasure_nerBootstrapAreaMeasure N σuSqHat σeSqHat
  obtain ⟨hsq, hcorr⟩ :=
    nerBootstrap_integrable_mean_terms P_s' S' ω' w s x βHat hσu hσe γHat
  exact (ae_tendsto_mcMSECorrectedPos_of_ne_zero
    (nerBootstrapAreaMeasure N σuSqHat σeSqHat) hsq hcorr hne).mono fun _ hω ↦ hω

end BootstrapStrongLaw

end Papers.arxiv_2510_10812
