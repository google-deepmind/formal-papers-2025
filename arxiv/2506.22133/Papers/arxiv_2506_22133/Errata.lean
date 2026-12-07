module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_22133.CondorcetFive
public import Papers.arxiv_2506_22133.Defs
public import Papers.arxiv_2506_22133.DeltaBounds
public import Papers.arxiv_2506_22133.LindahlExistence
public import Papers.arxiv_2506_22133.LowerBound
public import Papers.arxiv_2506_22133.ScaledLindahlRounding
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Source Discrepancies and Intended-Domain Non-Vacuity Witnesses

This module proves compiling counterexamples on canonical carriers satisfying the paper's standing
assumptions for three discrepancies in Song, Nguyen, and Lin, *A few good choices*
(`arXiv:2506.22133v2`), together with an intended-domain Condorcet-cycle non-vacuity witness,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.22133».integral_add_integral_cdf_eq_one`,
  `not_exists_literal_thresholdDist_cond2`, `not_exists_literal_thresholdDist_cond3`:
  counterexamples to the literal CDF evaluation $F(1 - \beta) = 1 - \varepsilon$ and expectation
  condition $\int_0^1 F(x)\,dx \le \beta$ in `condorcet.tex:62-69`.
- `Papers.«arxiv-2506.22133».counterexample_strict_tCover_deviating`: counterexample on a valid
  $2$-SLEO showing that the literal strict $t$-covering definition in `generalized.tex:211-224`
  (`def:t-cover`) is incompatible with `claim:deviating_people`, whereas repaired weak covering
  (`IsTCovered`) succeeds on the same equilibrium.
- `Papers.«arxiv-2506.22133».stepBudget_tau_eq_one_nonterminating`,
  `counterexample_algorithm_size_bound`: non-termination of `alg:iterative` at $\tau = 1$ and a
  valid execution trace exceeding the stated `f1Bound` when $\tau > 1 + \gamma t$
  (`generalized.tex:349-397`, `appendix.tex:373-380`).
- `Papers.«arxiv-2506.22133».cyclePref`, `Papers.«arxiv-2506.22133».nonvacuity_condorcet_cycle`:
  concrete 3-voter, 6-candidate Condorcet-cycle election with no Condorcet winner of size 1 and a
  5-candidate Condorcet winning set.
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

open MeasureTheory ProbabilityTheory Set

/-! ### Erratum 1: Literal threshold distribution conditions (`condorcet.tex:62-69`) -/

section ThresholdDistErrata

/-- Integration-by-parts / Fubini identity for any probability measure $\mu$ supported a.e. on
$[0, 1]$: $\mathbb{E}[\mu] + \int_0^1 F_\mu(x)\,dx = 1$. -/
theorem integral_add_integral_cdf_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1) :
    (∫ b, b ∂μ) + (∫ x in (0 : ℝ)..1, ProbabilityTheory.cdf μ x) = 1 := by
  let f : ℝ → ℝ → ℝ := fun x b ↦ if b ≤ x then 1 else 0
  have hmeas_set : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hf_meas : Measurable (Function.uncurry f) := by
    change Measurable fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then (1 : ℝ) else 0
    exact Measurable.ite hmeas_set measurable_const measurable_const
  let ν : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Set.uIoc_of_le zero_le_one, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hprod_fin : IsFiniteMeasure (ν.prod μ) := inferInstance
  have hf_int : Integrable (Function.uncurry f) (ν.prod μ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Function.uncurry, f]
        split_ifs <;> norm_num)
  have hswap : ∫ x in (0 : ℝ)..1, (∫ b, f x b ∂μ) = ∫ b, (∫ x in (0 : ℝ)..1, f x b) ∂μ :=
    MeasureTheory.intervalIntegral_integral_swap hf_int
  have hlhs : ∫ x in (0 : ℝ)..1, (∫ b, f x b ∂μ) =
      ∫ x in (0 : ℝ)..1, ProbabilityTheory.cdf μ x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have heq : f x = (Set.Iic x).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext b
      simp [f, Set.indicator_apply]
    rw [heq, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one,
      ProbabilityTheory.cdf_eq_real]
  have hinner : ∀ b ∈ Set.Icc (0 : ℝ) 1, (∫ x in (0 : ℝ)..1, f x b) = 1 - b := by
    intro b hb
    have hfx_meas : Measurable (fun x : ℝ ↦ f x b) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    have hint0b : IntervalIntegrable (fun x ↦ f x b) volume 0 b := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        hfx_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [f]
      split_ifs <;> norm_num
    have hintb1 : IntervalIntegrable (fun x ↦ f x b) volume b 1 := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        hfx_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [f]
      split_ifs <;> norm_num
    have h0b : ∫ x in (0 : ℝ)..b, f x b = 0 := by
      have hcongr : ∫ x in (0 : ℝ)..b, f x b = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hb.1 fun x hx ↦ ?_
        have hlt : ¬ b ≤ x := not_le_of_gt hx.2
        simp [f, hlt]
      rw [hcongr, intervalIntegral.integral_const, smul_zero]
    have hb1 : ∫ x in b..1, f x b = 1 - b := by
      have hcongr : ∫ x in b..1, f x b = ∫ _ in b..1, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hb.2 fun x hx ↦ ?_
        have hle : b ≤ x := le_of_lt hx.1
        simp [f, hle]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0b hintb1, h0b, hb1, zero_add]
  have hrhs : ∫ b, (∫ x in (0 : ℝ)..1, f x b) ∂μ = 1 - ∫ b, b ∂μ := by
    have hcongr : (fun b ↦ ∫ x in (0 : ℝ)..1, f x b) =ᵐ[μ] (fun b ↦ (1 : ℝ) - b) := by
      filter_upwards [hμ_supp] with b hb
      exact hinner b hb
    have hint_id : Integrable (fun b : ℝ ↦ b) μ := integrable_id_of_ae_mem_Icc hμ_supp
    rw [integral_congr_ae hcongr, integral_sub (integrable_const (1 : ℝ)) hint_id,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  rw [hlhs, hrhs] at hswap
  linarith

/-- For $\beta = 1/3$ and $\varepsilon = 1/10$, no probability measure with continuous CDF can
simultaneously satisfy the literal CDF condition $F_\mu(1 - \beta) = 1 - \varepsilon$ and
$\mu([1 - \varepsilon, \infty)) = \beta$ (`condorcet.tex:66`). -/
theorem not_exists_literal_thresholdDist_cond2 :
    ¬ ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      Continuous (ProbabilityTheory.cdf μ) ∧
      ProbabilityTheory.cdf μ (1 - (1 / 3 : ℝ)) = 1 - (1 / 10 : ℝ) ∧
      μ.real (Set.Ici (1 - (1 / 10 : ℝ))) = (1 / 3 : ℝ) := by
  rintro ⟨μ, hprob, hcont, hcdf, htail⟩
  have htail_eq : μ.real (Set.Ici (1 - (1 / 10 : ℝ))) =
      1 - ProbabilityTheory.cdf μ (1 - (1 / 10 : ℝ)) :=
    measureReal_Ici_eq_one_sub_cdf hcont _
  have hcdf_right : ProbabilityTheory.cdf μ (1 - (1 / 10 : ℝ)) = 2 / 3 := by linarith
  have hmono : ProbabilityTheory.cdf μ (1 - (1 / 3 : ℝ)) ≤
      ProbabilityTheory.cdf μ (1 - (1 / 10 : ℝ)) :=
    ProbabilityTheory.monotone_cdf μ (by norm_num)
  linarith

/-- For $\beta = 1/3$, no probability measure supported a.e. on $[0, 1]$ with continuous CDF can
simultaneously satisfy $\mathbb{E}[\mu] \le \beta$ and $\int_0^1 F_\mu(x)\,dx \le \beta$
(`condorcet.tex:67`). -/
theorem not_exists_literal_thresholdDist_cond3 :
    ¬ ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      (∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1) ∧
      Continuous (ProbabilityTheory.cdf μ) ∧
      ∫ b, b ∂μ ≤ (1 / 3 : ℝ) ∧
      ∫ x in (0 : ℝ)..1, ProbabilityTheory.cdf μ x ≤ (1 / 3 : ℝ) := by
  rintro ⟨μ, hprob, hsupp, _, hint1, hint2⟩
  have hid := integral_add_integral_cdf_eq_one hsupp
  linarith

end ThresholdDistErrata

/-! ### Erratum 2: Strict $t$-covering vs. `claim:deviating_people` (`generalized.tex:211-224`) -/

section StrictTCoverErrata

private noncomputable def strictTCoverPrices : Unit → WithBot (Fin 3) → ℝ :=
  fun _ z ↦ WithBot.recBotCoe 0
    (fun a : Fin 3 ↦ if a.val = 0 then 0 else if a.val = 1 then 1 / 2 else 3 / 4) z

private lemma strictTCoverPrices_bot (v : Unit) : strictTCoverPrices v ⊥ = 0 := rfl

private lemma strictTCoverPrices_coe (v : Unit) (a : Fin 3) :
    strictTCoverPrices v (a : WithBot (Fin 3)) =
      if a.val = 0 then 0 else if a.val = 1 then 1 / 2 else 3 / 4 := rfl

private noncomputable def strictTCoverDemand : Unit → WithBot (Fin 3) → ℝ :=
  fun _ z ↦ WithBot.recBotCoe 0
    (fun a : Fin 3 ↦ if a.val = 0 then 0 else 1 / 2) z

private lemma strictTCoverDemand_bot (v : Unit) : strictTCoverDemand v ⊥ = 0 := rfl

private lemma strictTCoverDemand_coe (v : Unit) (a : Fin 3) :
    strictTCoverDemand v (a : WithBot (Fin 3)) = if a.val = 0 then 0 else 1 / 2 := rfl

private def strictTCoverAlloc : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1

private lemma cdf_uniformHalf_eval {q : ℝ} :
    ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure (1 - 1 / 2 : ℝ) 1) q =
      if q ≤ 1 / 2 then 0 else if 1 ≤ q then 1 else 2 * q - 1 := by
  rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num : (1 - 1 / 2 : ℝ) < 1)]
  have hrew : (q - (1 - 1 / 2 : ℝ)) / (1 - (1 - 1 / 2 : ℝ)) = 2 * q - 1 := by ring
  rw [hrew]
  split_ifs <;> linarith

private lemma strictTCover_randomDemand (z : WithBot (Fin 3)) :
    randomDemandProb (fun _ : Unit ↦ (inferInstance : LinearOrder (Fin 3)))
      (TauCeti.Probability.uniformMeasure (1 - 1 / 2 : ℝ) 1)
      () (strictTCoverPrices ()) z = strictTCoverDemand () z := by
  let pref : Unit → LinearOrder (Fin 3) := fun _ ↦ inferInstance
  let μ := TauCeti.Probability.uniformMeasure (1 - 1 / 2 : ℝ) 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_income (by norm_num)
  have hsupp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_uniform_income (by norm_num)
  have hcont : Continuous (ProbabilityTheory.cdf μ) :=
    continuous_cdf_uniform_income (by norm_num)
  have hbot : strictTCoverPrices () ⊥ = 0 := rfl
  cases z with
  | bot =>
    rw [randomDemandProb_eq_inf'_cdf pref hsupp hcont hbot
      (S := strictlyPreferredFinset pref () ⊥) (fun _ ↦ mem_strictlyPreferredFinset_iff)
      ⟨((0 : Fin 3) : WithBot (Fin 3)),
        mem_strictlyPreferredFinset_iff.mpr (prefersExt_coe_bot 0)⟩]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ le_max_left _ _)
    refine (Finset.inf'_le (fun y ↦ max 0 (ProbabilityTheory.cdf μ (strictTCoverPrices () y) -
      ProbabilityTheory.cdf μ (strictTCoverPrices () ⊥)))
      (mem_strictlyPreferredFinset_iff.mpr (prefersExt_coe_bot (0 : Fin 3)))).trans ?_
    have hp0 : strictTCoverPrices () ((0 : Fin 3) : WithBot (Fin 3)) = 0 := rfl
    have hpbot : strictTCoverPrices () ⊥ = 0 := rfl
    have hdbot : strictTCoverDemand () ⊥ = 0 := rfl
    rw [hp0, hpbot, hdbot]
    norm_num
  | coe a =>
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · have h01 : prefersExt pref () ((1 : Fin 3) : WithBot (Fin 3))
          ((0 : Fin 3) : WithBot (Fin 3)) :=
        prefersExt_coe_coe.mpr (by rw [prefers_iff]; decide)
      rw [randomDemandProb_eq_inf'_cdf pref hsupp hcont hbot
        (S := strictlyPreferredFinset pref () ((0 : Fin 3) : WithBot (Fin 3)))
        (fun _ ↦ mem_strictlyPreferredFinset_iff)
        ⟨((1 : Fin 3) : WithBot (Fin 3)), mem_strictlyPreferredFinset_iff.mpr h01⟩]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ le_max_left _ _)
      refine (Finset.inf'_le (fun y ↦ max 0 (ProbabilityTheory.cdf μ (strictTCoverPrices () y) -
        ProbabilityTheory.cdf μ (strictTCoverPrices () ((0 : Fin 3) : WithBot (Fin 3)))))
        (mem_strictlyPreferredFinset_iff.mpr h01)).trans ?_
      have hp1 : strictTCoverPrices () ((1 : Fin 3) : WithBot (Fin 3)) = 1 / 2 := rfl
      have hp0 : strictTCoverPrices () ((0 : Fin 3) : WithBot (Fin 3)) = 0 := rfl
      have hd0 : strictTCoverDemand () ((0 : Fin 3) : WithBot (Fin 3)) = 0 := rfl
      rw [hp1, hp0, hd0]
      dsimp only [μ]
      rw [cdf_uniformHalf_eval, cdf_uniformHalf_eval]
      norm_num
    · have hS : ∀ y : WithBot (Fin 3),
          y ∈ ({((2 : Fin 3) : WithBot (Fin 3))} : Finset (WithBot (Fin 3))) ↔
            prefersExt pref () y ((1 : Fin 3) : WithBot (Fin 3)) := by
        intro y
        cases y with
        | bot => simp
        | coe y =>
          rw [Finset.mem_singleton, WithBot.coe_eq_coe, prefersExt_coe_coe, prefers_iff]
          fin_cases y <;> decide
      rw [randomDemandProb_eq_inf'_cdf pref hsupp hcont hbot hS (Finset.singleton_nonempty _),
        Finset.inf'_singleton]
      have hp2 : strictTCoverPrices () ((2 : Fin 3) : WithBot (Fin 3)) = 3 / 4 := rfl
      have hp1 : strictTCoverPrices () ((1 : Fin 3) : WithBot (Fin 3)) = 1 / 2 := rfl
      have hd1 : strictTCoverDemand () ((1 : Fin 3) : WithBot (Fin 3)) = 1 / 2 := rfl
      rw [hp2, hp1, hd1]
      dsimp only [μ]
      rw [cdf_uniformHalf_eval, cdf_uniformHalf_eval]
      split_ifs <;> first | linarith | norm_num
    · have htop : ∀ y : WithBot (Fin 3),
          ¬ prefersExt pref () y ((2 : Fin 3) : WithBot (Fin 3)) := by
        intro y
        cases y with
        | bot => exact not_prefersExt_bot _
        | coe y =>
          rw [prefersExt_coe_coe, prefers_iff]
          fin_cases y <;> decide
      rw [randomDemandProb_eq_one_sub_cdf pref hsupp hcont hbot htop]
      have hp2 : strictTCoverPrices () ((2 : Fin 3) : WithBot (Fin 3)) = 3 / 4 := rfl
      have hd2 : strictTCoverDemand () ((2 : Fin 3) : WithBot (Fin 3)) = 1 / 2 := rfl
      rw [hp2, hd2]
      dsimp only [μ]
      rw [cdf_uniformHalf_eval]
      split_ifs <;> linarith

/-- Counterexample to `claim:deviating_people` (`generalized.tex:217-224`) under the literal
strict $t$-covering definition `IsStrictTCovered` (`def:t-cover`, `generalized.tex:212`): on a
valid $2$-SLEO with $t = 2$, $\gamma = 1$, $B = 2$, $\varepsilon = 1/2$, no committee of `Fin 3`
strictly $2$-covers the voter, whereas `C₀ = {1, 2}` satisfies the repaired weak covering bound
`IsTCovered`. -/
theorem counterexample_strict_tCover_deviating :
    let pref : Unit → LinearOrder (Fin 3) := fun _ ↦ inferInstance
    let C₀ : Finset (Fin 3) := {1, 2}
    ∃ (x : Unit → WithBot (Fin 3) → ℝ) (y : Fin 3 → ℝ) (p : Unit → WithBot (Fin 3) → ℝ),
      (p () (2 : Fin 3) = 3 / 4 ∧ p () (1 : Fin 3) = 1 / 2 ∧
        p () (0 : Fin 3) = 0 ∧ p () ⊥ = 0) ∧
      (x () (2 : Fin 3) = 1 / 2 ∧ x () (1 : Fin 3) = 1 / 2 ∧
        x () (0 : Fin 3) = 0 ∧ x () ⊥ = 0) ∧
      (y 2 = 1 ∧ y 1 = 1 ∧ y 0 = 0) ∧
      IsScaledLEO pref (TauCeti.Probability.uniformMeasure (1 - 1 / 2) 1)
        2 (1 * (2 : ℕ)) x y p ∧
      boundaryCandidate pref () (p ()) (1 / 2) = ((1 : Fin 3) : WithBot (Fin 3)) ∧
      (∀ C : Finset (Fin 3),
        omega 1 2 * (Fintype.card Unit : ℝ) <
          (Set.ncard {v : Unit | ¬ IsStrictTCovered pref p (1 / 2) 2 C v} : ℝ)) ∧
      (C₀.card = 2 ∧ (∀ a : Fin 3, y a = 1 → a ∈ C₀) ∧
        (Set.ncard {v : Unit | ¬ IsTCovered pref p (1 / 2) 2 C₀ v} : ℝ) = 0 ∧
        (Set.ncard {v : Unit | ¬ IsTCovered pref p (1 / 2) 2 C₀ v} : ℝ) ≤
          omega 1 2 * (Fintype.card Unit : ℝ)) := by
  intro pref C₀
  have hbd : boundaryCandidate pref () (strictTCoverPrices ()) (1 / 2) =
      ((1 : Fin 3) : WithBot (Fin 3)) := by
    rw [boundaryCandidate_def]
    refine (voterDemand_eq_iff (pref := pref) (v := ())
      (by rw [strictTCoverPrices_bot]; norm_num)).mpr ⟨?_, fun z hz ↦ ?_⟩
    · rw [strictTCoverPrices_coe]
      norm_num
    · cases z with
      | bot => exact (not_prefersExt_bot _ hz).elim
      | coe a =>
        rw [prefersExt_coe_coe, prefers_iff] at hz
        rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
        · exact absurd hz (by decide)
        · exact absurd hz (by decide)
        · rw [strictTCoverPrices_coe]
          norm_num
  refine ⟨strictTCoverDemand, strictTCoverAlloc, strictTCoverPrices,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, hbd, ?_, ?_⟩
  · rw [isScaledLEO_def]
    refine ⟨?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro v z
      cases z with
      | bot => rw [strictTCoverPrices_bot]; norm_num
      | coe a =>
        rw [strictTCoverPrices_coe]
        split_ifs <;> norm_num
    · intro v z
      cases z with
      | bot => rw [strictTCoverDemand_bot]; norm_num
      | coe a =>
        rw [strictTCoverDemand_coe]
        split_ifs <;> norm_num
    · intro a
      fin_cases a <;> simp [strictTCoverAlloc]
    · intro _ z
      exact (strictTCover_randomDemand z).symm
    · intro v a
      rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · have hd : strictTCoverDemand v ((0 : Fin 3) : WithBot (Fin 3)) = 0 := rfl
        have ha : strictTCoverAlloc 0 = 0 := rfl
        rw [hd, ha]
        norm_num
      · have hd : strictTCoverDemand v ((1 : Fin 3) : WithBot (Fin 3)) = 1 / 2 := rfl
        have ha : strictTCoverAlloc 1 = 1 := rfl
        rw [hd, ha]
        norm_num
      · have hd : strictTCoverDemand v ((2 : Fin 3) : WithBot (Fin 3)) = 1 / 2 := rfl
        have ha : strictTCoverAlloc 2 = 1 := rfl
        rw [hd, ha]
        norm_num
    · rw [mem_scaledProducerOptimal_iff, mem_scaledProducerFeasible_iff]
      refine ⟨⟨fun a ↦ ?_, ?_⟩, fun z hz ↦ ?_⟩
      · fin_cases a <;> simp [strictTCoverAlloc]
      · norm_num [Fin.sum_univ_three, strictTCoverAlloc]
      · rw [mem_scaledProducerFeasible_iff] at hz
        rw [producerRevenue_def, producerRevenue_def, Fin.sum_univ_three, Fin.sum_univ_three]
        simp_rw [Fintype.sum_unique]
        have hp0 : strictTCoverPrices () ((0 : Fin 3) : WithBot (Fin 3)) = 0 := rfl
        have hp1 : strictTCoverPrices () ((1 : Fin 3) : WithBot (Fin 3)) = 1 / 2 := rfl
        have hp2 : strictTCoverPrices () ((2 : Fin 3) : WithBot (Fin 3)) = 3 / 4 := rfl
        have hy0 : strictTCoverAlloc 0 = 0 := rfl
        have hy1 : strictTCoverAlloc 1 = 1 := rfl
        have hy2 : strictTCoverAlloc 2 = 1 := rfl
        have hu : (default : Unit) = () := rfl
        rw [hu, hp0, hp1, hp2, hy0, hy1, hy2]
        have hz1 : z 1 ≤ 1 := (hz.1 1).2
        have hz2 : z 2 ≤ 1 := (hz.1 2).2
        linarith
  · intro C
    have hnot_cov : ¬ IsStrictTCovered pref strictTCoverPrices (1 / 2) 2 C () := by
      rw [isStrictTCovered_def, hbd]
      have hsub : {c : Fin 3 | c ∈ C ∧ prefersExt pref () (c : WithBot (Fin 3))
          ((1 : Fin 3) : WithBot (Fin 3))} ⊆ ({2} : Set (Fin 3)) := by
        intro c ⟨_, hc⟩
        rw [prefersExt_coe_coe, prefers_iff] at hc
        fin_cases c <;> simp at hc ⊢
      have hle : Set.ncard {c : Fin 3 | c ∈ C ∧ prefersExt pref () (c : WithBot (Fin 3))
          ((1 : Fin 3) : WithBot (Fin 3))} ≤ 1 := by
        calc
          Set.ncard _ ≤ Set.ncard ({2} : Set (Fin 3)) :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton (2 : Fin 3)
      omega
    have huniv : {v : Unit | ¬ IsStrictTCovered pref strictTCoverPrices (1 / 2) 2 C v} =
        Set.univ := by
      ext ⟨⟩
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ hnot_cov⟩
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_unit, Nat.cast_one,
      mul_one]
    exact omega_lt_one le_rfl (by decide)
  · have hcov : IsTCovered pref strictTCoverPrices (1 / 2) 2 C₀ () := by
      rw [isTCovered_iff, hbd]
      have hset : {c : Fin 3 | c ∈ C₀ ∧ prefersExtLe pref () (c : WithBot (Fin 3))
          ((1 : Fin 3) : WithBot (Fin 3))} = (C₀ : Set (Fin 3)) := by
        ext c
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, and_iff_left_iff_imp]
        intro hc
        rw [prefersExtLe_coe_coe, prefersLe_iff]
        fin_cases c <;> simp [C₀] at hc ⊢
      rw [hset, Set.ncard_coe_finset]
      decide
    have hempty : {v : Unit | ¬ IsTCovered pref strictTCoverPrices (1 / 2) 2 C₀ v} = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact hcov
    have hncard0 : (Set.ncard {v : Unit | ¬ IsTCovered pref strictTCoverPrices (1 / 2) 2 C₀ v} :
        ℝ) = 0 := by
      rw [hempty, Set.ncard_empty, Nat.cast_zero]
    refine ⟨by decide, fun a ha ↦ ?_, hncard0, ?_⟩
    · fin_cases a <;> simp [strictTCoverAlloc, C₀] at ha ⊢
    · rw [hncard0, Fintype.card_unit, Nat.cast_one, mul_one]
      exact (omega_pos le_rfl (by decide)).le

end StrictTCoverErrata

/-! ### Erratum 3: Iterative algorithm termination and size bound (`generalized.tex:349-397`) -/

section IterativeAlgorithmErrata

/-- At $\tau = 1$, the round budget $B_i$ remains constant at $B_0 \ge \gamma t$ for all $i$,
so the stopping condition $B_i < \gamma t$ in `alg:iterative` never triggers
(`generalized.tex:355`, `appendix.tex:373-380`). -/
theorem stepBudget_tau_eq_one_nonterminating {α γ : ℝ} {t : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hγ : 1 ≤ γ) (i : ℕ) :
    γ * (t : ℝ) ≤ stepBudget α γ 1 t i := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hω_pos : 0 < omega γ t := omega_pos hγ ht
  have hω_lt : omega γ t < 1 := omega_lt_one hγ ht
  have hden_pos : 0 < 1 - omega γ t := sub_pos.mpr hω_lt
  have hinv_ge : 1 ≤ 1 / (1 - omega γ t) := (one_le_div hden_pos).mpr (by linarith)
  have ht_le : (t : ℝ) ≤ (t : ℝ) / α := (le_div_iff₀ hα0).mpr (by nlinarith)
  rw [stepBudget_def, one_pow, div_one, initialBudget_def, mul_one]
  have hprod1 : (t : ℝ) ≤ (1 / (1 - omega γ t)) * ((t : ℝ) / α) := by
    calc
      (t : ℝ) ≤ 1 * ((t : ℝ) / α) := by rw [one_mul]; exact ht_le
      _ ≤ (1 / (1 - omega γ t)) * ((t : ℝ) / α) :=
        mul_le_mul_of_nonneg_right hinv_ge (by positivity)
  calc
    γ * (t : ℝ) ≤ γ * ((1 / (1 - omega γ t)) * ((t : ℝ) / α)) :=
      mul_le_mul_of_nonneg_left hprod1 (by linarith)
    _ = γ * (1 / (1 - omega γ t)) * ((t : ℝ) / α) := by ring

private noncomputable def algPrices : Unit → WithBot (Fin 45) → ℝ :=
  fun _ z ↦ WithBot.recBotCoe 0
    (fun a ↦ if 5 ≤ a.val then 1 / 2 + ((a.val : ℝ) - 5) / 80 else 0) z

private lemma algPrices_bot (v : Unit) : algPrices v ⊥ = 0 := rfl

private lemma algPrices_coe (v : Unit) (a : Fin 45) :
    algPrices v (a : WithBot (Fin 45)) =
      if 5 ≤ a.val then 1 / 2 + ((a.val : ℝ) - 5) / 80 else 0 := rfl

private noncomputable def algDemand : Unit → WithBot (Fin 45) → ℝ :=
  fun _ z ↦ WithBot.recBotCoe 0 (fun a ↦ if 5 ≤ a.val then 1 / 40 else 0) z

private lemma algDemand_bot (v : Unit) : algDemand v ⊥ = 0 := rfl

private lemma algDemand_coe (v : Unit) (a : Fin 45) :
    algDemand v (a : WithBot (Fin 45)) = if 5 ≤ a.val then 1 / 40 else 0 := rfl

private noncomputable def algAlloc (B₀ : ℝ) (a : Fin 45) : ℝ :=
  if 5 ≤ a.val then 1 else if a.val = 4 then B₀ - 40 else 0

private lemma omega_20_2_mul_1000_lt : omega 20 2 * 1000 < 1 / 1000000 := by
  rw [omega_eq (by norm_num : (1 : ℝ) ≤ 20) (by decide)]
  have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp39 : (40000000000 : ℝ) < Real.exp 39 := by
    have hpow : (2 : ℝ) ^ 39 < (Real.exp 1) ^ 39 := by gcongr
    have hnum : (40000000000 : ℝ) < (2 : ℝ) ^ 39 := by norm_num
    have he39 : Real.exp 39 = (Real.exp 1) ^ 39 := by simp [← Real.exp_nat_mul]
    linarith
  have hcalc :
      Real.exp (-((20 : ℝ) * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1)) *
          ((20 : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) * 1000 =
        40000 / Real.exp 39 := by
    rw [show -((20 : ℝ) * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) + 1) = -39 by norm_num,
      show ((20 : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ (2 - 1) = (40 : ℝ) by norm_num,
      Real.exp_neg]
    ring
  rw [hcalc, div_lt_div_iff₀ (Real.exp_pos 39) (by norm_num)]
  linarith

private lemma alg_randomDemand (z : WithBot (Fin 45)) :
    randomDemandProb (fun _ : Unit ↦ (inferInstance : LinearOrder (Fin 45)))
      (TauCeti.Probability.uniformMeasure (1 - 1 / 2 : ℝ) 1)
      () (algPrices ()) z = algDemand () z := by
  let pref : Unit → LinearOrder (Fin 45) := fun _ ↦ inferInstance
  let μ := TauCeti.Probability.uniformMeasure (1 - 1 / 2 : ℝ) 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniform_income (by norm_num)
  have hsupp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_uniform_income (by norm_num)
  have hcont : Continuous (ProbabilityTheory.cdf μ) :=
    continuous_cdf_uniform_income (by norm_num)
  have hbot : algPrices () ⊥ = 0 := rfl
  cases z with
  | bot =>
    rw [randomDemandProb_eq_inf'_cdf pref hsupp hcont hbot
      (S := strictlyPreferredFinset pref () ⊥) (fun _ ↦ mem_strictlyPreferredFinset_iff)
      ⟨((0 : Fin 45) : WithBot (Fin 45)),
        mem_strictlyPreferredFinset_iff.mpr (prefersExt_coe_bot 0)⟩]
    have hp0 : algPrices () ((0 : Fin 45) : WithBot (Fin 45)) = 0 := rfl
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ le_max_left _ _)
    refine (Finset.inf'_le (fun y ↦ max 0 (ProbabilityTheory.cdf μ (algPrices () y) -
      ProbabilityTheory.cdf μ (algPrices () ⊥)))
      (mem_strictlyPreferredFinset_iff.mpr (prefersExt_coe_bot (0 : Fin 45)))).trans ?_
    rw [hp0, algPrices_bot, algDemand_bot]
    norm_num
  | coe a =>
    by_cases ha5 : a.val < 5
    · have ha_lt5 : a < (5 : Fin 45) := Fin.lt_def.mpr ha5
      have hnot5 : ¬ 5 ≤ a.val := by omega
      rw [algDemand_coe, ite_eq_right_iff.mpr (fun h ↦ (hnot5 h).elim)]
      rw [randomDemandProb_eq_inf'_cdf pref hsupp hcont hbot
        (S := strictlyPreferredFinset pref () (a : WithBot (Fin 45)))
        (fun _ ↦ mem_strictlyPreferredFinset_iff)
        ⟨((5 : Fin 45) : WithBot (Fin 45)),
          mem_strictlyPreferredFinset_iff.mpr (prefersExt_coe_coe.mpr ha_lt5)⟩]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ _ ↦ le_max_left _ _)
      refine (Finset.inf'_le (fun y ↦ max 0 (ProbabilityTheory.cdf μ (algPrices () y) -
        ProbabilityTheory.cdf μ (algPrices () (a : WithBot (Fin 45)))))
        (mem_strictlyPreferredFinset_iff.mpr (prefersExt_coe_coe.mpr ha_lt5))).trans ?_
      have hp5 : algPrices () ((5 : Fin 45) : WithBot (Fin 45)) = 1 / 2 := by
        rw [algPrices_coe]
        norm_num
      have hpa : algPrices () (a : WithBot (Fin 45)) = 0 := by
        rw [algPrices_coe, ite_eq_right_iff.mpr (fun h ↦ (hnot5 h).elim)]
      rw [hp5, hpa]
      dsimp only [μ]
      rw [cdf_uniformHalf_eval, cdf_uniformHalf_eval]
      norm_num
    · have ha_ge5 : 5 ≤ a.val := by omega
      by_cases ha44 : a.val = 44
      · have htop : ∀ y : WithBot (Fin 45), ¬ prefersExt pref () y (a : WithBot (Fin 45)) := by
          intro y
          cases y with
          | bot => exact not_prefersExt_bot _
          | coe y =>
            rw [prefersExt_coe_coe, prefers_iff]
            intro hlt
            have := y.isLt
            have hlt' : a.val < y.val := Fin.lt_def.mp hlt
            omega
        rw [randomDemandProb_eq_one_sub_cdf pref hsupp hcont hbot htop]
        have hpa : algPrices () (a : WithBot (Fin 45)) = 79 / 80 := by
          rw [algPrices_coe, ite_eq_left_iff.mpr (fun h ↦ (h ha_ge5).elim), ha44]
          norm_num
        have hda : algDemand () (a : WithBot (Fin 45)) = 1 / 40 := by
          rw [algDemand_coe, ite_eq_left_iff.mpr (fun h ↦ (h ha_ge5).elim)]
        rw [hpa, hda, cdf_uniformHalf_eval]
        split_ifs <;> linarith
      · have ha_lt44 : a.val < 44 := by have := a.isLt; omega
        let a' : Fin 45 := ⟨a.val + 1, by omega⟩
        have ha_lt_a' : prefersExt pref () (a' : WithBot (Fin 45)) (a : WithBot (Fin 45)) := by
          rw [prefersExt_coe_coe, prefers_iff]
          exact Fin.lt_def.mpr (Nat.lt_succ_self a.val)
        have hmin_y : ∀ y ∈ strictlyPreferredFinset pref () (a : WithBot (Fin 45)),
            algPrices () (a' : WithBot (Fin 45)) ≤ algPrices () y := by
          intro y hy
          rw [mem_strictlyPreferredFinset_iff] at hy
          cases y with
          | bot => exact (not_prefersExt_bot _ hy).elim
          | coe b =>
            rw [prefersExt_coe_coe, prefers_iff] at hy
            have hlt : a.val < b.val := Fin.lt_def.mp hy
            have ha'5 : 5 ≤ a'.val := by dsimp [a']; omega
            have hb5 : 5 ≤ b.val := by omega
            simp only [algPrices_coe, ha'5, hb5, ↓reduceIte]
            have hleR : ((a'.val : ℝ)) ≤ (b.val : ℝ) := by
              exact_mod_cast (by dsimp [a']; omega : a'.val ≤ b.val)
            linarith
        rw [randomDemandProb_eq_inf'_cdf pref hsupp hcont hbot
          (S := strictlyPreferredFinset pref () (a : WithBot (Fin 45)))
          (fun _ ↦ mem_strictlyPreferredFinset_iff)
          ⟨(a' : WithBot (Fin 45)), mem_strictlyPreferredFinset_iff.mpr ha_lt_a'⟩]
        have hinf_eq : (strictlyPreferredFinset pref () (a : WithBot (Fin 45))).inf'
            ⟨(a' : WithBot (Fin 45)), mem_strictlyPreferredFinset_iff.mpr ha_lt_a'⟩
            (fun y ↦ max 0 (ProbabilityTheory.cdf μ (algPrices () y) -
              ProbabilityTheory.cdf μ (algPrices () (a : WithBot (Fin 45))))) =
            max 0 (ProbabilityTheory.cdf μ (algPrices () (a' : WithBot (Fin 45))) -
              ProbabilityTheory.cdf μ (algPrices () (a : WithBot (Fin 45)))) := by
          refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy ↦ max_le_max_left 0 ?_)
          · exact Finset.inf'_le _ (mem_strictlyPreferredFinset_iff.mpr ha_lt_a')
          · exact sub_le_sub_right (ProbabilityTheory.monotone_cdf μ (hmin_y y hy)) _
        rw [hinf_eq]
        have ha'5 : 5 ≤ a'.val := by dsimp [a']; omega
        have haR1 : (5 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha_ge5
        have haR2 : (a.val : ℝ) ≤ 43 := by exact_mod_cast (by omega : a.val ≤ 43)
        have ha'R : (a'.val : ℝ) = (a.val : ℝ) + 1 := by
          dsimp [a']; push_cast; ring
        have hcdf_a : ProbabilityTheory.cdf μ (algPrices () (a : WithBot (Fin 45))) =
            ((a.val : ℝ) - 5) / 40 := by
          rw [algPrices_coe, ite_eq_left_iff.mpr (fun h ↦ (h ha_ge5).elim), cdf_uniformHalf_eval]
          split_ifs <;> linarith
        have hcdf_a' : ProbabilityTheory.cdf μ (algPrices () (a' : WithBot (Fin 45))) =
            ((a.val : ℝ) + 1 - 5) / 40 := by
          rw [algPrices_coe, ite_eq_left_iff.mpr (fun h ↦ (h ha'5).elim), cdf_uniformHalf_eval]
          split_ifs <;> linarith
        have hda : algDemand () (a : WithBot (Fin 45)) = 1 / 40 := by
          rw [algDemand_coe, ite_eq_left_iff.mpr (fun h ↦ (h ha_ge5).elim)]
        rw [hcdf_a, hcdf_a', hda]
        have hdiff : ((a.val : ℝ) + 1 - 5) / 40 - ((a.val : ℝ) - 5) / 40 = 1 / 40 := by ring
        rw [hdiff, max_eq_right (by norm_num)]

/-- Counterexample to the literal size bound of `clm:algorithm-correctness`
(`generalized.tex:380`, `appendix.tex:373-380`) when $\tau > 1 + \gamma t$: for $t = 2$,
$\gamma = 20$, $\tau = 1000$, $\alpha = 1$, $\varepsilon = 1/2$ on a 1-voter, 45-candidate
election, `iterativeSteps = 1`, `f1Bound 1 2 20 1000 < 41`, yet a valid `IterativeRoundingTrace`
outputs a 41-candidate committee. -/
theorem counterexample_algorithm_size_bound :
    1 ≤ (20 : ℝ) ∧ 1 < (1000 : ℝ) ∧ omega 20 2 * 1000 < 1 ∧
    iterativeSteps 1 20 1000 2 = 1 ∧
    f1Bound 1 2 20 1000 < 41 ∧
    ∃ tr : IterativeRoundingTrace
        (fun _ : Unit ↦ (inferInstance : LinearOrder (Fin 45))) 1 20 1000 (1 / 2) 2,
      tr.outputCommittee.card = 41 ∧ f1Bound 1 2 20 1000 < (tr.outputCommittee.card : ℝ) := by
  let pref : Unit → LinearOrder (Fin 45) := fun _ ↦ inferInstance
  have hω_pos : 0 < omega 20 2 := omega_pos (by norm_num) (by decide)
  have hωτ_lt_small : omega 20 2 * 1000 < 1 / 1000000 := omega_20_2_mul_1000_lt
  have hωτ_lt1 : omega 20 2 * 1000 < 1 := by linarith
  have hden_pos : 0 < 1 - omega 20 2 * 1000 := sub_pos.mpr hωτ_lt1
  have hden_gt : 999999 / 1000000 < 1 - omega 20 2 * 1000 := by linarith
  have hden_lt : 1 - omega 20 2 * 1000 < 1 := by linarith
  have hinv_gt : 1 < 1 / (1 - omega 20 2 * 1000) := (one_lt_div hden_pos).mpr hden_lt
  have hinv_lt2 : 1 / (1 - omega 20 2 * 1000) < 2 := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hinv_le : 1 / (1 - omega 20 2 * 1000) < 1000000 / 999999 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hratio : initialBudget 1 20 1000 2 / ((20 : ℝ) * (2 : ℕ)) =
      1 / (1 - omega 20 2 * 1000) := by
    rw [initialBudget_div_scale (by decide) (by norm_num), mul_one]
  have hlog_pos : 0 < Real.logb 1000 (1 / (1 - omega 20 2 * 1000)) :=
    Real.logb_pos (by norm_num) hinv_gt
  have hlog_lt_half : Real.logb 1000 (1 / (1 - omega 20 2 * 1000)) < 1 / 2 := by
    have hlt_rpow : 1 / (1 - omega 20 2 * 1000) < (1000 : ℝ) ^ (1 / 2 : ℝ) := by
      have h2 : (2 : ℝ) < (1000 : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : ((2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) < (1000 : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
          norm_num
        rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hsq
        have hmul : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rwa [hmul, Real.rpow_one] at hsq
      exact hinv_lt2.trans h2
    exact (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr hlt_rpow
  have hsteps : iterativeSteps 1 20 1000 2 = 1 := by
    rw [iterativeSteps_def, hratio]
    have hfl : Nat.floor (Real.logb 1000 (1 / (1 - omega 20 2 * 1000))) = 0 :=
      Nat.floor_eq_zero.mpr (by linarith)
    rw [hfl]
  have hf1 : f1Bound 1 2 20 1000 < 41 := by
    rw [f1Bound_def, div_one, mul_one]
    have hfirst : ((20 : ℝ) * 1000 / (1000 - 1)) * (1 / (1 - omega 20 2 * 1000)) *
        ((2 : ℕ) : ℝ) < 40.1 := by
      have hcoef : (20 : ℝ) * 1000 / (1000 - 1) * ((2 : ℕ) : ℝ) = 40000 / 999 := by norm_num
      nlinarith
    linarith
  let B₀ : ℝ := stepBudget 1 20 1000 2 0
  have hB₀_eq : B₀ = initialBudget 1 20 1000 2 := by
    rw [show B₀ = stepBudget 1 20 1000 2 0 from rfl, stepBudget_def, pow_zero, div_one]
  have hB₀_gt40 : 40 < B₀ := by
    rw [hB₀_eq, initialBudget_def, div_one]
    nlinarith
  have hB₀_lt41 : B₀ < 41 := by
    rw [hB₀_eq, initialBudget_def, div_one]
    nlinarith
  let C₀ : Finset (Fin 45) := Finset.univ.filter fun a : Fin 45 ↦ 4 ≤ a.val
  have hC₀_card : C₀.card = 41 := by decide
  let V_seq : ℕ → Finset Unit := fun i ↦ if i = 0 then Finset.univ else ∅
  let C_seq : ℕ → Finset (Fin 45) := fun _ ↦ C₀
  let x_seq : ℕ → Unit → WithBot (Fin 45) → ℝ := fun _ ↦ algDemand
  let y_seq : ℕ → Fin 45 → ℝ := fun _ ↦ algAlloc B₀
  let p_seq : ℕ → Unit → WithBot (Fin 45) → ℝ := fun _ ↦ algPrices
  have hbd_alg : boundaryCandidate pref () (algPrices ()) (1 / 2) =
      ((5 : Fin 45) : WithBot (Fin 45)) := by
    rw [boundaryCandidate_def]
    refine (voterDemand_eq_iff (pref := pref) (v := ())
      (by norm_num [algPrices_bot])).mpr ⟨?_, fun z hz ↦ ?_⟩
    · norm_num [algPrices_coe]
    · cases z with
      | bot => exact (not_prefersExt_bot _ hz).elim
      | coe b =>
        rw [prefersExt_coe_coe, prefers_iff] at hz
        have hlt : 5 < b.val := Fin.lt_def.mp hz
        have hb5 : 5 ≤ b.val := by omega
        have hbR : (5 : ℝ) < (b.val : ℝ) := by exact_mod_cast hlt
        simp only [algPrices_coe, hb5, ↓reduceIte]
        linarith
  have hcov0 : IsTCovered pref (p_seq 0) (1 / 2) 2 (C_seq 0) () := by
    rw [isTCovered_iff, hbd_alg]
    have hsub : (({(5 : Fin 45), (6 : Fin 45)} : Finset (Fin 45)) : Set (Fin 45)) ⊆
        {c : Fin 45 | c ∈ C₀ ∧ prefersExtLe pref () (c : WithBot (Fin 45))
          ((5 : Fin 45) : WithBot (Fin 45))} := by
      intro c hc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
          prefersExtLe_coe_coe.mpr (by simp [prefersLe_iff])⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
          prefersExtLe_coe_coe.mpr (by simp [prefersLe_iff])⟩
    have hfin : {c : Fin 45 | c ∈ C₀ ∧ prefersExtLe pref () (c : WithBot (Fin 45))
        ((5 : Fin 45) : WithBot (Fin 45))}.Finite := C₀.finite_toSet.subset fun _ h ↦ h.1
    calc
      2 = Set.ncard (({(5 : Fin 45), (6 : Fin 45)} : Finset (Fin 45)) : Set (Fin 45)) := by
            rw [Set.ncard_coe_finset]; decide
      _ ≤ _ := Set.ncard_le_ncard hsub hfin
  have hsleo0 : IsScaledLEO (fun v : ↥(V_seq 0) ↦ pref v.1)
      (TauCeti.Probability.uniformMeasure (1 - 1 / 2) 1)
      (stepBudget 1 20 1000 2 0) ((20 : ℝ) * (2 : ℕ))
      (fun v ↦ x_seq 0 v.1) (y_seq 0) (fun v ↦ p_seq 0 v.1) := by
    rw [isScaledLEO_def]
    refine ⟨?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro v z
      cases z with
      | bot => simp [p_seq, algPrices_bot]
      | coe a =>
        simp only [p_seq, algPrices_coe]
        split_ifs with ha5
        · have ha_le : (a.val : ℝ) ≤ 44 := by exact_mod_cast (by omega : a.val ≤ 44)
          have ha_ge : (5 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha5
          constructor <;> linarith
        · norm_num
    · intro v z
      cases z with
      | bot => simp [x_seq, algDemand_bot]
      | coe a =>
        simp only [x_seq, algDemand_coe]
        split_ifs <;> norm_num
    · intro a
      dsimp only [y_seq, algAlloc]
      split_ifs <;> constructor <;> linarith
    · intro v z
      have hv : v.1 = () := Subsingleton.elim v.1 ()
      rw [hv]
      exact (alg_randomDemand z).symm
    · intro v a
      simp only [x_seq, y_seq, p_seq, algDemand_coe, algAlloc, algPrices_coe]
      split_ifs with h5 h4
      · constructor <;> norm_num
      · exact ⟨by linarith, fun _ ↦ rfl⟩
      · exact ⟨by norm_num, fun _ ↦ rfl⟩
    · rw [mem_scaledProducerOptimal_iff, mem_scaledProducerFeasible_iff]
      have hsum_y : ∑ a : Fin 45, algAlloc B₀ a = B₀ := by
        have hsplit : ∀ a : Fin 45, algAlloc B₀ a =
            (if 5 ≤ a.val then (1 : ℝ) else 0) + (if a.val = 4 then B₀ - 40 else 0) := by
          intro a
          dsimp only [algAlloc]
          split_ifs with h5 h4
          · have : False := by omega
            exact this.elim
          · ring
          · ring
          · ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hsum1 : ∑ a : Fin 45, (if 5 ≤ a.val then (1 : ℝ) else 0) = 40 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard40 : (Finset.univ.filter fun a : Fin 45 ↦ 5 ≤ a.val).card = 40 := by decide
          rw [hcard40]
          norm_num
        have hsum2 : ∑ a : Fin 45, (if a.val = 4 then B₀ - 40 else 0) = B₀ - 40 := by
          rw [Finset.sum_eq_single (4 : Fin 45)]
          · simp
          · intro b _ hb
            have hne : b.val ≠ 4 := fun h ↦ hb (Fin.ext h)
            simp [hne]
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        rw [hsum1, hsum2]
        ring
      refine ⟨⟨fun a ↦ ?_, hsum_y⟩, fun z hz ↦ ?_⟩
      · dsimp only [y_seq, algAlloc]
        split_ifs <;> constructor <;> linarith
      · rw [mem_scaledProducerFeasible_iff] at hz
        rw [producerRevenue_def, producerRevenue_def]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hsub_eq : (∑ v : ↥(V_seq 0), p_seq 0 v.1 (a : WithBot (Fin 45))) =
            algPrices () (a : WithBot (Fin 45)) := by
          simp [V_seq, p_seq]
        rw [hsub_eq]
        simp only [algPrices_coe, y_seq, algAlloc]
        split_ifs with ha5 ha4
        · have hge : 0 ≤ 1 / 2 + ((a.val : ℝ) - 5) / 80 := by
            have : (5 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha5
            linarith
          exact mul_le_mul_of_nonneg_left (hz.1 a).2 hge
        · simp
        · simp
  let tr : IterativeRoundingTrace pref 1 20 1000 (1 / 2) 2 :=
    { V_seq := V_seq
      C_seq := C_seq
      x_seq := x_seq
      y_seq := y_seq
      p_seq := p_seq
      V_zero := rfl
      sleo := fun i hi ↦ by
        have hi0 : i = 0 := by rw [hsteps] at hi; omega
        subst hi0
        exact hsleo0
      card_ge := fun i hi ↦ by
        have hi0 : i = 0 := by rw [hsteps] at hi; omega
        subst hi0
        simp [C_seq, hC₀_card]
      card_le := fun i hi ↦ by
        have hi0 : i = 0 := by rw [hsteps] at hi; omega
        subst hi0
        have hceil : Nat.ceil (stepBudget 1 20 1000 2 0) = 41 := by
          have h1 : B₀ ≤ 41 := hB₀_lt41.le
          have h2 : (40 : ℝ) < B₀ := hB₀_gt40
          change Nat.ceil B₀ = 41
          have hle : Nat.ceil B₀ ≤ 41 := Nat.ceil_le.mpr (by exact_mod_cast h1)
          have hgt : 40 < Nat.ceil B₀ := Nat.lt_ceil.mpr (by exact_mod_cast h2)
          omega
        simp [C_seq, hC₀_card, hceil]
      sat_mem := fun i hi a ha ↦ by
        have hi0 : i = 0 := by rw [hsteps] at hi; omega
        subst hi0
        dsimp only [y_seq, algAlloc] at ha
        split_ifs at ha with ha5 ha4
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        · linarith
        · norm_num at ha
      uncovered_le := fun i hi ↦ by
        have hi0 : i = 0 := by rw [hsteps] at hi; omega
        subst hi0
        have hcard1 : (V_seq 1).card = 0 := by simp [V_seq]
        rw [zero_add, hcard1, Nat.cast_zero]
        positivity
      V_succ := fun i hi v ↦ by
        have hi0 : i = 0 := by rw [hsteps] at hi; omega
        subst hi0
        have hv : v = () := Subsingleton.elim v ()
        subst hv
        have hmem1 : () ∉ V_seq 1 := by simp [V_seq]
        have hmem0 : () ∈ V_seq 0 := by simp [V_seq]
        simp only [hmem1, hmem0, true_and, false_iff, not_not]
        exact hcov0 }
  have hout : tr.outputCommittee = C₀ := by
    ext a
    simp [IterativeRoundingTrace.mem_outputCommittee_iff, hsteps, tr, C_seq]
  have htr_card : tr.outputCommittee.card = 41 := by
    rw [hout, hC₀_card]
  refine ⟨by norm_num, by norm_num, hωτ_lt1, hsteps, hf1, tr, htr_card, ?_⟩
  rw [htr_card]
  exact_mod_cast hf1

end IterativeAlgorithmErrata

/-! ### Intended-domain joint non-vacuity (`condorcet.tex:55-57`) -/

section NonVacuity

/-- Three-voter, six-candidate Condorcet-cycle preference profile:
- Voter 0: $0 \succ 1 \succ 2 \succ 3 \succ 4 \succ 5$
- Voter 1: $2 \succ 3 \succ 4 \succ 5 \succ 0 \succ 1$
- Voter 2: $4 \succ 5 \succ 0 \succ 1 \succ 2 \succ 3$. -/
@[instance_reducible]
def cyclePref (v : Fin 3) : LinearOrder (Fin 6) :=
  LinearOrder.lift'
    (fun a : Fin 6 ↦ OrderDual.toDual (a - ⟨2 * v.val, by omega⟩ : Fin 6))
    (fun _ _ h ↦ sub_left_inj.mp (OrderDual.toDual_inj.mp h))

/-- Explicit characterization of strict preference under `cyclePref`. -/
lemma prefers_cyclePref_iff {v : Fin 3} {a b : Fin 6} :
    prefers cyclePref v a b ↔ a - ⟨2 * v.val, by omega⟩ < b - ⟨2 * v.val, by omega⟩ := by
  rw [prefers_iff]
  rfl

/-- Intended-domain joint non-vacuity witness for five-candidate Condorcet winning sets:
in the 3-voter, 6-candidate Condorcet-cycle election `cyclePref`, no singleton committee is a
Condorcet winning set, while `exists_five_condorcet_winning_set_card_eq` yields a 5-candidate
Condorcet winning set. -/
theorem nonvacuity_condorcet_cycle :
    (∀ a : Fin 6, ¬ IsCondorcetWinningSet cyclePref {a}) ∧
      ∃ C : Finset (Fin 6), C.card = 5 ∧ IsCondorcetWinningSet cyclePref C := by
  refine ⟨fun a hwin ↦ ?_, exists_five_condorcet_winning_set_card_eq cyclePref (by decide)⟩
  rw [isCondorcetWinningSet_iff, isAlphaUndominated_iff_real] at hwin
  have hne : a - 1 ∉ ({a} : Finset (Fin 6)) := by
    rw [Finset.mem_singleton]
    fin_cases a <;> decide
  have hbound := hwin (a - 1) hne
  have hset : {v : Fin 3 | prefersAll cyclePref v (a - 1) {a}} =
      ↑(Finset.univ.filter fun v : Fin 3 ↦
        (a - 1 - ⟨2 * v.val, by omega⟩ : Fin 6) < a - ⟨2 * v.val, by omega⟩) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      prefersAll_iff, Finset.mem_singleton, forall_eq]
    exact prefers_cyclePref_iff
  have hge2 : 2 ≤ Set.ncard {v : Fin 3 | prefersAll cyclePref v (a - 1) {a}} := by
    rw [hset, Set.ncard_coe_finset]
    fin_cases a <;> decide
  have hge2R : (2 : ℝ) ≤ (Set.ncard {v : Fin 3 | prefersAll cyclePref v (a - 1) {a}} : ℝ) := by
    exact_mod_cast hge2
  have hcardV : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hcardV] at hbound
  linarith

end NonVacuity

end Papers.arxiv_2506_22133
