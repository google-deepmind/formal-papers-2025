module

/-
Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulin Aubert, Etienne Chevalier, Vathana
   Ly Vath, "Option market making with hedging-induced market impact", arXiv:2511.02518 (v2),
   https://arxiv.org/abs/2511.02518, DOI: https://doi.org/10.1080/1350486X.2026.2671725.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02518.Strategies
public import TauCeti.Probability.Process.Predictable.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reduction by Cash Additivity and Compensated Option Martingale (Prop. 2.1)

Formalization of Proposition 2.1 (`\label{PROP:reduction_by_cash_additivity}`) from Paulin Aubert,
Etienne Chevalier, and Vathana Ly Vath, *Option market making with hedging-induced market impact*
(`main.tex`, `arXiv:2511.02518v2`, §2.3.3), establishing initial-cash
separation for `controlledObjective` and `fullValueFun`, as well as the general predictable
  compensated option-arrival martingale identity
  (`lintegral_processCountingIntegral_eq_of_isStochasticIntensity`,
  `integral_processCountingIntegral_eq_setIntegral_Ioc`,
  `controlledObjective_eq_add_reducedObjective`, `fullValueFun_eq_add_reducedValueFun`) reducing
  `fullValueFun` (`ṽ`) to `x + reducedValueFun` (`x + v`) for arbitrary admissible predictable
  quotes under `(ℱ, μ)`-stochastic intensities (`IsStochasticIntensity`).

## Main declarations

- **Cash additivity**: `objectiveWithInitialCash`, `objectiveWithInitialCash_eq_add`,
  `reduction_by_cash_additivity`, `reduction_by_cash_additivity_sSup`,
  `compensated_cash_objective_expectation_eq`, `controlledObjective_eq_add`, `fullValueFun_eq_add`.
- **Compensated option martingale & Proposition 2.1**:
  `lintegral_processCountingIntegral_eq_of_isStochasticIntensity`,
  `integral_processCountingIntegral_eq_setIntegral_Ioc`,
  `controlledObjective_eq_add_reducedObjective`,
  `fullValueFun_eq_add_reducedValueFun`.

## Source correspondence

- `\label{EQN:objective_function}`, `\label{PROP:reduction_by_cash_additivity}`,
  `\label{EQN:market_making_value_function}` (`main.tex` Proposition 2.1, lines 514–532):
  all declarations in this module.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02518

/-! ### Proposition 2.1: Cash additivity and compensated option-arrival martingales (§2.3.3) -/

section CashAdditivityReduction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expected objective `J_γ = 𝔼[x + Y]` (`\label{EQN:objective_function}`, `main.tex` Eq. 14). -/
def objectiveWithInitialCash (μ : Measure Ω) (x : ℝ) (Y : Ω → ℝ) : ℝ := ∫ ω, (x + Y ω) ∂μ

/-- Function-level unfolding of `objectiveWithInitialCash`. -/
theorem objectiveWithInitialCash_def (μ : Measure Ω) (x : ℝ) :
    objectiveWithInitialCash μ x = fun Y ↦ ∫ ω, (x + Y ω) ∂μ := by rfl

/-- Pointwise evaluation of `objectiveWithInitialCash`. -/
@[simp, grind =]
theorem objectiveWithInitialCash_apply (μ : Measure Ω) (x : ℝ) (Y : Ω → ℝ) :
    objectiveWithInitialCash μ x Y = ∫ ω, (x + Y ω) ∂μ := by rfl

/-- Cash-additivity identity `𝔼[x + Y] = x + 𝔼[Y]` (`main.tex` Proposition 2.1). -/
theorem objectiveWithInitialCash_eq_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℝ) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    objectiveWithInitialCash μ x Y = x + ∫ ω, Y ω ∂μ := by
  rw [objectiveWithInitialCash_apply, integral_add (integrable_const x) hY, integral_const,
    probReal_univ, one_smul]

/-- Proposition 2.1 (`\label{PROP:reduction_by_cash_additivity}`, `main.tex` lines 514–532). -/
theorem reduction_by_cash_additivity (μ : Measure Ω) [IsProbabilityMeasure μ] (x : ℝ)
    (𝒮 : Set (Ω → ℝ)) (h𝒮_ne : 𝒮.Nonempty) (h𝒮_int : ∀ Y ∈ 𝒮, Integrable Y μ)
    (h𝒮_bdd : BddAbove ((fun Y ↦ ∫ ω, Y ω ∂μ) '' 𝒮)) :
    (⨆ Y : 𝒮, objectiveWithInitialCash μ x Y.1) = x + (⨆ Y : 𝒮, ∫ ω, Y.1 ω ∂μ) := by
  have : Nonempty 𝒮 := h𝒮_ne.to_subtype
  have hcongr : (fun Y : 𝒮 ↦ objectiveWithInitialCash μ x Y.1) =
      fun Y : 𝒮 ↦ x + ∫ ω, Y.1 ω ∂μ := by
    ext Y; exact objectiveWithInitialCash_eq_add μ x (h𝒮_int Y.1 Y.2)
  have hbdd_range : BddAbove (range fun Y : 𝒮 ↦ ∫ ω, Y.1 ω ∂μ) := by
    rcases h𝒮_bdd with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨Y, rfl⟩; exact hM ⟨Y.1, Y.2, rfl⟩⟩
  have hbdd_add : BddAbove (range fun Y : 𝒮 ↦ x + ∫ ω, Y.1 ω ∂μ) := by
    rcases hbdd_range with ⟨M, hM⟩
    exact ⟨x + M, by rintro _ ⟨Z, rfl⟩; exact add_le_add_right (hM ⟨Z, rfl⟩) x⟩
  rw [hcongr]
  refine le_antisymm (ciSup_le fun Y ↦ add_le_add_right (le_ciSup hbdd_range Y) x) ?_
  have hle : (⨆ Y : 𝒮, ∫ ω, Y.1 ω ∂μ) ≤ (⨆ Y : 𝒮, (x + ∫ ω, Y.1 ω ∂μ)) - x :=
    ciSup_le fun Y ↦ le_sub_iff_add_le'.mpr
      (le_ciSup (f := fun Y : 𝒮 ↦ x + ∫ ω, Y.1 ω ∂μ) hbdd_add Y)
  linarith

/-- Set-supremum (`sSup`) form of Proposition 2.1 (`\label{PROP:reduction_by_cash_additivity}`). -/
theorem reduction_by_cash_additivity_sSup (μ : Measure Ω) [IsProbabilityMeasure μ] (x : ℝ)
    (𝒮 : Set (Ω → ℝ)) (h𝒮_ne : 𝒮.Nonempty) (h𝒮_int : ∀ Y ∈ 𝒮, Integrable Y μ)
    (h𝒮_bdd : BddAbove ((fun Y ↦ ∫ ω, Y ω ∂μ) '' 𝒮)) :
    sSup (objectiveWithInitialCash μ x '' 𝒮) = x + sSup ((fun Y ↦ ∫ ω, Y ω ∂μ) '' 𝒮) := by
  rw [sSup_image', sSup_image']; exact reduction_by_cash_additivity μ x 𝒮 h𝒮_ne h𝒮_int h𝒮_bdd

/-- Compensated option-arrival martingale expectation identity (`main.tex` lines 523–532). -/
theorem compensated_cash_objective_expectation_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℝ) {X optionFlowIntegral optionMartingale underlyingImpulseCash pen L : Ω → ℝ}
    (hX : ∀ ω, X ω = x + optionFlowIntegral ω + optionMartingale ω + underlyingImpulseCash ω)
    (hFlow : Integrable optionFlowIntegral μ) (hMart : Integrable optionMartingale μ)
    (hMart_zero : ∫ ω, optionMartingale ω ∂μ = 0) (hImp : Integrable underlyingImpulseCash μ)
    (hPen : Integrable pen μ) (hL : Integrable L μ) :
    ∫ ω, (X ω + L ω - pen ω) ∂μ =
      x + ∫ ω, (optionFlowIntegral ω + underlyingImpulseCash ω - pen ω + L ω) ∂μ := by
  let Y : Ω → ℝ := fun ω ↦ optionFlowIntegral ω + underlyingImpulseCash ω - pen ω + L ω
  have hY : Integrable Y μ := ((hFlow.add hImp).sub hPen).add hL
  have hpoint : (fun ω ↦ X ω + L ω - pen ω) = fun ω ↦ (x + Y ω) + optionMartingale ω := by
    ext ω; dsimp [Y]; rw [hX ω]; ring
  have hxY : Integrable (fun ω ↦ x + Y ω) μ := (integrable_const x).add hY
  rw [hpoint, integral_add hxY hMart, hMart_zero, add_zero, ← objectiveWithInitialCash_apply,
    objectiveWithInitialCash_eq_add μ x hY]

/-- Initial-cash separation `controlledObjective x = x + controlledObjective 0`. -/
theorem controlledObjective_eq_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fB fA φ : ℝ → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) (t T : ℝ)
    (hint : Integrable (fun ω ↦ controlledPathPayoff fB fA φ g h 0 c q i (τb γ) (τa γ)
      (P γ) (S γ) (E γ) (Nb γ) (Na γ) γ t T ω) μ) :
    controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T =
      x + controlledObjective μ fB fA φ g h 0 c q i τb τa P S E Nb Na γ t T := by
  rw [controlledObjective_apply, controlledObjective_apply]
  have hcongr : (fun ω ↦ controlledPathPayoff fB fA φ g h x c q i (τb γ) (τa γ) (P γ) (S γ)
      (E γ) (Nb γ) (Na γ) γ t T ω) = fun ω ↦ x + controlledPathPayoff fB fA φ g h 0 c q i
        (τb γ) (τa γ) (P γ) (S γ) (E γ) (Nb γ) (Na γ) γ t T ω :=
    funext fun ω ↦ controlledPathPayoff_eq_add fB fA φ g h x c q i (τb γ) (τa γ) (P γ) (S γ)
      (E γ) (Nb γ) (Na γ) γ t T ω
  rw [hcongr, ← objectiveWithInitialCash_apply, objectiveWithInitialCash_eq_add μ x hint]

/-- Cash-additivity on `fullValueFun`: `ṽ(t, x, q, i, e) = x + ṽ(t, 0, q, i, e)`. -/
theorem fullValueFun_eq_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fB fA φ : ℝ → ℝ) (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (𝒜 : Set (OptionUnderlyingStrategy Ω)) (t T : ℝ) (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_int : ∀ γ ∈ 𝒜, Integrable (fun ω ↦ controlledPathPayoff fB fA φ g h 0 c q i
      (τb γ) (τa γ) (P γ) (S γ) (E γ) (Nb γ) (Na γ) γ t T ω) μ)
    (h𝒜_bdd : BddAbove ((fun γ ↦ controlledObjective μ fB fA φ g h 0 c q i
      τb τa P S E Nb Na γ t T) '' 𝒜)) :
    fullValueFun μ fB fA φ g h x c q i τb τa P S E Nb Na 𝒜 t T =
      x + fullValueFun μ fB fA φ g h 0 c q i τb τa P S E Nb Na 𝒜 t T := by
  let φ0 : OptionUnderlyingStrategy Ω → Ω → ℝ := fun γ ω ↦
    controlledPathPayoff fB fA φ g h 0 c q i (τb γ) (τa γ) (P γ) (S γ) (E γ) (Nb γ) (Na γ)
      γ t T ω
  let 𝒮 : Set (Ω → ℝ) := φ0 '' 𝒜
  have h𝒮_ne : 𝒮.Nonempty := h𝒜_ne.image φ0
  have h𝒮_int : ∀ Y ∈ 𝒮, Integrable Y μ := by
    rintro Y ⟨γ, hγ, rfl⟩; exact h𝒜_int γ hγ
  have himg : ((fun Y ↦ ∫ ω, Y ω ∂μ) '' 𝒮) =
      ((fun γ ↦ controlledObjective μ fB fA φ g h 0 c q i
        τb τa P S E Nb Na γ t T) '' 𝒜) := by
    ext y; simp [𝒮, φ0, controlledObjective_apply]
  have himgx : (objectiveWithInitialCash μ x '' 𝒮) =
      ((fun γ ↦ controlledObjective μ fB fA φ g h x c q i
        τb τa P S E Nb Na γ t T) '' 𝒜) := by
    ext y; constructor
    · rintro ⟨Y, ⟨γ, hγ, rfl⟩, rfl⟩
      refine ⟨γ, hγ, ?_⟩
      simp only [objectiveWithInitialCash_apply, controlledObjective_apply]
      exact integral_congr_ae (ae_of_all μ fun ω ↦ by
        dsimp only [φ0]
        exact controlledPathPayoff_eq_add fB fA φ g h x c q i (τb γ) (τa γ) (P γ) (S γ) (E γ)
          (Nb γ) (Na γ) γ t T ω)
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨φ0 γ, ⟨γ, hγ, rfl⟩, ?_⟩
      simp only [objectiveWithInitialCash_apply, controlledObjective_apply]
      exact integral_congr_ae (ae_of_all μ fun ω ↦ by
        dsimp only [φ0]
        exact (controlledPathPayoff_eq_add fB fA φ g h x c q i (τb γ) (τa γ) (P γ) (S γ) (E γ)
          (Nb γ) (Na γ) γ t T ω).symm)
  rw [fullValueFun_apply, fullValueFun_apply, ← himgx, ← himg]
  exact reduction_by_cash_additivity_sSup μ x 𝒮 h𝒮_ne h𝒮_int (himg ▸ h𝒜_bdd)

private lemma measurable_jumpTime_of_isStochasticIntensity
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {μ : Measure Ω} {N r : ℝ → Ω → ℝ}
    {τ : ℕ → Ω → ℝ} (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω))
    (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω) (k : ℕ) :
    Measurable (τ k) := by
  refine measurable_of_Iic fun s ↦ ?_
  by_cases hs : 0 ≤ s
  · have hpre : τ k ⁻¹' Iic s = {ω | (k : ℝ) + 1 ≤ N s ω} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, hN s hs ω,
        seqCountingProcess_eq_epochCount (hτ ω) s]
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le,
        add_one_le_epochCount_iff (hτ ω) k s]
    rw [hpre]
    have hNm : Measurable (N s) := (hr.stronglyAdapted_process s).measurable.mono (ℱ.le s) le_rfl
    exact measurableSet_le measurable_const hNm
  · have hpre : τ k ⁻¹' Iic s = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact (not_le.mp hs).trans_le ((hτ ω).nonneg k)
    rw [hpre]
    exact MeasurableSet.empty

omit [MeasurableSpace Ω] in
private lemma sum_indicator_setIntegral_Ioc_eq {N : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ}
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω))
    (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ω : Ω) :
    (∑' j : ℕ, if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (N b ω - N a ω) := by
  obtain ⟨M, hM⟩ := (hτ ω).exists_forall_gt b
  have hMa : ∀ j ≥ M, a < τ j ω := fun j hj ↦ lt_of_le_of_lt hab (hM j hj)
  have htsum : (∑' j : ℕ, if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ≥0∞) else 0) =
      ∑ j ∈ Finset.range M, if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ≥0∞) else 0 := by
    refine tsum_eq_sum fun j hj ↦ ?_
    have hlt := hM j (not_lt.mp (Finset.mem_range.not.mp hj))
    simp [hlt.not_ge]
  have hNb : N b ω = ∑ j ∈ Finset.range M, if τ j ω ≤ b then (1 : ℝ) else 0 := by
    rw [hN b (ha.trans hab) ω, seqCountingProcess_eq_sum_range_of_gt hM]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hle : τ j ω ≤ b <;> simp [Set.indicator, hle]
  have hNa : N a ω = ∑ j ∈ Finset.range M, if τ j ω ≤ a then (1 : ℝ) else 0 := by
    rw [hN a ha ω, seqCountingProcess_eq_sum_range_of_gt hMa]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hle : τ j ω ≤ a <;> simp [Set.indicator, hle]
  have hdiff_real : N b ω - N a ω =
      ∑ j ∈ Finset.range M, if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ) else 0 := by
    rw [hNb, hNa, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hja : τ j ω ≤ a
    · have hjb : τ j ω ≤ b := hja.trans hab
      simp [hja, hjb, hja.not_gt]
    · have ha_lt : a < τ j ω := lt_of_not_ge hja
      by_cases hjb : τ j ω ≤ b <;> simp [hja, hjb, ha_lt]
  have hsum_cast : ENNReal.ofReal
      (∑ j ∈ Finset.range M, if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range M, if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ≥0∞) else 0 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [htsum, hdiff_real, hsum_cast]

/-- Predictable Doléans–Dade / compensated counting measure identity: for any non-negative
`(filtrationNNReal ℱ).IsPredictable` process `(t, ω) ↦ H t ω`,
`𝔼[∫⁻ ... ∑_{t < τ_j ≤ T} H(τ_j)] = 𝔼[∫_{(t, T]} H(u) max(r(u), 0) du]`. -/
theorem lintegral_processCountingIntegral_eq_of_isStochasticIntensity
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω))
    (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω)
    (hrm : AEStronglyMeasurable (Function.uncurry r) ((volume.restrict (Ioc t T)).prod μ))
    {H : ℝ → Ω → ℝ}
    (hH_pred : (filtrationNNReal ℱ).IsPredictable (fun s : ℝ≥0 ↦ H (s : ℝ)))
    (hH_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ H u ω) :
    ∫⁻ ω, ENNReal.ofReal (processCountingIntegral H τ t T ω) ∂μ =
      ∫⁻ ω, (∫⁻ u in Ioc t T, ENNReal.ofReal (H u ω * r u ω)) ∂μ := by
  have hm_le : (filtrationNNReal ℱ).predictable ≤
      (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    (filtrationNNReal ℱ).predictable_le_prod
  let τMap (j : ℕ) (ω : Ω) : ℝ≥0 × Ω := (Real.toNNReal (τ j ω), ω)
  have hτ_meas : ∀ j : ℕ, Measurable (τ j) :=
    fun j ↦ measurable_jumpTime_of_isStochasticIntensity hr hτ hN j
  have hτMap_meas : ∀ j : ℕ, Measurable (τMap j) := fun j ↦
    (hτ_meas j).real_toNNReal.prodMk measurable_id
  let μJumpRaw : ℕ → Measure (ℝ≥0 × Ω) := fun j ↦
    (μ.restrict {ω | t < τ j ω ∧ τ j ω ≤ T}).map (τMap j)
  let μCountRaw : Measure (ℝ≥0 × Ω) := Measure.sum μJumpRaw
  let μCount : @Measure (ℝ≥0 × Ω) (filtrationNNReal ℱ).predictable := μCountRaw.trim hm_le
  let rTil : ℝ × Ω → ℝ := hrm.mk (Function.uncurry r)
  have hrTil_m : Measurable rTil := hrm.measurable_mk
  let νBase : Measure (ℝ × Ω) := (volume.restrict (Ioc t T)).prod μ
  let dens : ℝ × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (max (rTil p) 0)
  have hdens_m : Measurable dens :=
    ENNReal.measurable_ofReal.comp (hrTil_m.max measurable_const)
  let toNN : ℝ × Ω → ℝ≥0 × Ω := fun p ↦ (Real.toNNReal p.1, p.2)
  have htoNN_m : Measurable toNN := measurable_fst.real_toNNReal.prodMk measurable_snd
  let μIntRaw : Measure (ℝ≥0 × Ω) := (νBase.withDensity dens).map toNN
  let μInt : @Measure (ℝ≥0 × Ω) (filtrationNNReal ℱ).predictable := μIntRaw.trim hm_le
  have hrTil_eq : rTil =ᵐ[νBase] Function.uncurry r := hrm.ae_eq_mk.symm
  have hae_nonneg : ∀ᵐ p ∂νBase, 0 ≤ rTil p := by
    have hnonneg_rTil : ∀ᵐ u ∂volume.restrict (Ioc t T), ∀ᵐ ω ∂μ, 0 ≤ rTil (u, ω) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        Measure.ae_ae_of_ae_prod hrTil_eq] with u hu hEq
      filter_upwards [hEq] with ω hω
      rw [hω, Function.uncurry_apply_pair]
      exact hr.nonneg (ht.trans hu.1.le) ω
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_le measurable_const hrTil_m)).mpr hnonneg_rTil
  have hdens_eq : ∀ᵐ p ∂νBase, dens p = ENNReal.ofReal (r p.1 p.2) := by
    filter_upwards [hrTil_eq, hae_nonneg] with p hEq hnn
    have hEq' : rTil p = r p.1 p.2 := hEq
    have hnn' : 0 ≤ r p.1 p.2 := by linarith
    simp [dens, hEq']
  have hCount_elem : ∀ s ∈ (filtrationNNReal ℱ).elementarySets, μCount s = μInt s := by
    intro s hs
    have hs_pred : @MeasurableSet (ℝ≥0 × Ω) (filtrationNNReal ℱ).predictable s :=
      (filtrationNNReal ℱ).measurableSet_predictable_of_mem_elementarySets hs
    have hs_prod : MeasurableSet s := hm_le s hs_pred
    rw [trim_measurableSet_eq hm_le hs_pred, trim_measurableSet_eq hm_le hs_pred]
    rw [Filtration.mem_elementarySets_iff] at hs
    rcases hs with ⟨A, hA, rfl⟩ | ⟨s₁, s₂, A, hA, rfl⟩
    · have hbot0 : ({(⊥ : ℝ≥0)} ×ˢ A : Set (ℝ≥0 × Ω)) = {(0 : ℝ≥0)} ×ˢ A := rfl
      rw [hbot0]
      have hs0_prod : MeasurableSet ({(0 : ℝ≥0)} ×ˢ A) := hbot0 ▸ hs_prod
      have hCount_bot : μCountRaw ({(0 : ℝ≥0)} ×ˢ A) = 0 := by
        rw [Measure.sum_apply _ hs0_prod, tsum_eq_zero_iff]
        intro j
        rw [Measure.map_apply (hτMap_meas j) hs0_prod,
          Measure.restrict_apply ((hτMap_meas j) hs0_prod)]
        have hinter : (τMap j ⁻¹' ({(0 : ℝ≥0)} ×ˢ A)) ∩ {ω | t < τ j ω ∧ τ j ω ≤ T} = ∅ := by
          ext ω
          simp only [mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_ofPred_eq,
            mem_empty_iff_false, iff_false, not_and, τMap]
          rintro ⟨h0, _⟩ _ hgt
          have hτ0_nn : Real.toNNReal (τ j ω) = 0 := h0
          have hτ0 : τ j ω = 0 := by
            have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hτ0_nn
            simpa [Real.coe_toNNReal _ ((hτ ω).nonneg j)] using hcoe
          linarith [ht, hτ0, hgt]
        rw [hinter, measure_empty]
      have hInt_bot : μIntRaw ({(0 : ℝ≥0)} ×ˢ A) = 0 := by
        rw [Measure.map_apply htoNN_m hs0_prod, withDensity_apply _ (htoNN_m hs0_prod)]
        have hsub : toNN ⁻¹' ({(0 : ℝ≥0)} ×ˢ A) ⊆ {p : ℝ × Ω | p.1 ≤ 0} := by
          intro p hp
          simp only [mem_preimage, mem_prod, mem_singleton_iff, toNN] at hp
          exact Real.toNNReal_eq_zero.mp hp.1
        have hnull : νBase (toNN ⁻¹' ({(0 : ℝ≥0)} ×ˢ A)) = 0 := by
          refine measure_mono_null hsub ?_
          have heq : {p : ℝ × Ω | p.1 ≤ 0} = Iic (0 : ℝ) ×ˢ (univ : Set Ω) := by
            ext ⟨u, ω⟩; simp
          have hinter0 : Iic (0 : ℝ) ∩ Ioc t T = ∅ := by
            ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
            intro ⟨h1, h2, _⟩; linarith
          rw [heq, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic,
            hinter0, measure_empty, zero_mul]
        rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
      exact hCount_bot.trans hInt_bot.symm
    · have hA_m : MeasurableSet A := (filtrationNNReal ℱ).le s₁ A hA
      let a : ℝ := max t (s₁ : ℝ)
      let b : ℝ := max a (min T (s₂ : ℝ))
      have ha0 : 0 ≤ a := le_max_of_le_left ht
      have hab : a ≤ b := le_max_left _ _
      have ha_ge_s1 : (s₁ : ℝ) ≤ a := le_max_right _ _
      have hA_Fa : MeasurableSet[ℱ a] A := ℱ.mono ha_ge_s1 A hA
      have hIoc_inter : (Ioc s₁ s₂) ∩ {u : ℝ≥0 | t < (u : ℝ) ∧ (u : ℝ) ≤ T} =
          {u : ℝ≥0 | a < (u : ℝ) ∧ (u : ℝ) ≤ b} := by
        ext u
        simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq, a, b, ← NNReal.coe_lt_coe,
          ← NNReal.coe_le_coe]
        constructor
        · rintro ⟨⟨h1, h2⟩, ht_u, hu_T⟩
          have ha_u : max t (s₁ : ℝ) < (u : ℝ) := max_lt ht_u h1
          have hm_u : (u : ℝ) ≤ min T (s₂ : ℝ) := le_min hu_T h2
          exact ⟨ha_u, hm_u.trans (le_max_right _ _)⟩
        · rintro ⟨ha_u, hb_u⟩
          have ht_u : t < (u : ℝ) := lt_of_le_of_lt (le_max_left _ _) ha_u
          have hs1_u : (s₁ : ℝ) < (u : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha_u
          have hu_min : (u : ℝ) ≤ min T (s₂ : ℝ) := by
            rcases le_total (max t (s₁ : ℝ)) (min T (s₂ : ℝ)) with hle | hgt
            · rwa [max_eq_right hle] at hb_u
            · exact absurd (hb_u.trans (max_eq_left hgt).le) ha_u.not_ge
          exact ⟨⟨hs1_u, hu_min.trans (min_le_right _ _)⟩, ht_u, hu_min.trans (min_le_left _ _)⟩
      have hCount_rhs : μCountRaw (Ioc s₁ s₂ ×ˢ A) =
          ∫⁻ ω in A, ENNReal.ofReal (N b ω - N a ω) ∂μ := by
        rw [Measure.sum_apply _ hs_prod]
        have hterm : ∀ j : ℕ, μJumpRaw j (Ioc s₁ s₂ ×ˢ A) =
            ∫⁻ ω in A, (if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ≥0∞) else 0) ∂μ := by
          intro j
          rw [Measure.map_apply (hτMap_meas j) hs_prod,
            Measure.restrict_apply ((hτMap_meas j) hs_prod)]
          have hpre : τMap j ⁻¹' (Ioc s₁ s₂ ×ˢ A) ∩ {ω | t < τ j ω ∧ τ j ω ≤ T} =
              A ∩ {ω | a < τ j ω ∧ τ j ω ≤ b} := by
            ext ω
            have hcond :
                (Real.toNNReal (τ j ω) ∈ Ioc s₁ s₂ ∧ t < τ j ω ∧ τ j ω ≤ T) ↔
                a < τ j ω ∧ τ j ω ≤ b := by
              have hmem := Set.ext_iff.mp hIoc_inter (Real.toNNReal (τ j ω))
              simp only [mem_inter_iff, mem_ofPred_eq,
                Real.coe_toNNReal _ ((hτ ω).nonneg j)] at hmem
              exact hmem
            simp only [mem_inter_iff, mem_preimage, mem_prod, mem_ofPred_eq, τMap]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h2, hcond.mp ⟨h1, h3⟩⟩,
              fun ⟨h2, h3⟩ ↦ let ⟨h1, h4⟩ := hcond.mpr h3; ⟨⟨h1, h2⟩, h4⟩⟩
          have hset_m : MeasurableSet {ω | a < τ j ω ∧ τ j ω ≤ b} :=
            (hτ_meas j) (measurableSet_Ioc : MeasurableSet (Ioc a b))
          rw [hpre, setLIntegral_congr_fun hA_m
            (fun ω _ ↦ (by
              by_cases h : a < τ j ω ∧ τ j ω ≤ b
              · simp [Set.indicator, h]
              · simp [Set.indicator, h] :
              (if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ≥0∞) else 0) =
                {ω' | a < τ j ω' ∧ τ j ω' ≤ b}.indicator (1 : Ω → ℝ≥0∞) ω))]
          rw [lintegral_indicator_one hset_m, Measure.restrict_apply hset_m, inter_comm]
        simp_rw [hterm]
        have hsum_m : ∀ j : ℕ, AEMeasurable
            (fun ω ↦ if a < τ j ω ∧ τ j ω ≤ b then (1 : ℝ≥0∞) else 0) (μ.restrict A) := by
          intro j
          have hset_m : MeasurableSet {ω | a < τ j ω ∧ τ j ω ≤ b} :=
            (hτ_meas j) (measurableSet_Ioc : MeasurableSet (Ioc a b))
          exact (measurable_const.ite hset_m measurable_const).aemeasurable
        rw [← lintegral_tsum hsum_m]
        exact lintegral_congr fun ω ↦ sum_indicator_setIntegral_Ioc_eq hτ hN ha0 hab ω
      have hCount_eq_real : μCountRaw (Ioc s₁ s₂ ×ˢ A) =
          ENNReal.ofReal (∫ ω in A, (N b ω - N a ω) ∂μ) := by
        rw [hCount_rhs]
        have hint : IntegrableOn (fun ω ↦ N b ω - N a ω) A μ := (hr.integrable_sub a b).integrableOn
        have hnn : 0 ≤ᵐ[μ.restrict A] fun ω ↦ N b ω - N a ω := by
          refine ae_of_all _ fun ω ↦ ?_
          change 0 ≤ N b ω - N a ω
          rw [hN b (ha0.trans hab) ω, hN a ha0 ω,
            seqCountingProcess_eq_epochCount (hτ ω) b, seqCountingProcess_eq_epochCount (hτ ω) a]
          exact sub_nonneg.mpr (Nat.cast_le.mpr (epochCount_mono (hτ ω) hab))
        exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      have hmart_set : ∫ ω in A, (N b ω - N a ω) ∂μ =
          ∫ ω in A, (∫ u in Ioc a b, r u ω) ∂μ := by
        have hmart := hr.martingale_compensatedCount.setIntegral_eq hab hA_Fa
        have hI : (fun ω ↦ N b ω - N a ω) =
            (fun ω ↦ (compensatedCount N r b ω - compensatedCount N r a ω) +
              ∫ u in Ioc a b, r u ω) := by
          ext ω
          simp only [compensatedCount_apply]
          have hΛ := integratedIntensity_sub_eq_setIntegral_Ioc ha0 hab
            (hr.integrableOn_Ioc (ha0.trans hab) ω)
          linarith
        have hc_int : IntegrableOn (fun ω ↦ compensatedCount N r b ω - compensatedCount N r a ω)
            A μ :=
          ((hr.martingale_compensatedCount.integrable b).sub
            (hr.martingale_compensatedCount.integrable a)).integrableOn
        have hr_int : IntegrableOn (fun ω ↦ ∫ u in Ioc a b, r u ω) A μ :=
          (hr.integrable_setIntegral_Ioc ha0 hab).integrableOn
        rw [hI, integral_add hc_int hr_int,
          integral_sub (hr.martingale_compensatedCount.integrable b).integrableOn
            (hr.martingale_compensatedCount.integrable a).integrableOn,
          hmart, sub_self, zero_add]
      have hsub_Ioc : Ioc a b ⊆ Ioc t T := by
        intro u ⟨hu1, hu2⟩
        have ht_u : t < u := lt_of_le_of_lt (le_max_left _ _) hu1
        have hu_nn : 0 ≤ u := ht.trans ht_u.le
        have hcond : (Real.toNNReal u) ∈ {v : ℝ≥0 | a < (v : ℝ) ∧ (v : ℝ) ≤ b} := by
          simp only [mem_ofPred_eq, Real.coe_toNNReal _ hu_nn]
          exact ⟨hu1, hu2⟩
        rw [← hIoc_inter] at hcond
        have hu_lt := hcond.2.1
        have hu_le := hcond.2.2
        simp only [Real.coe_toNNReal _ hu_nn] at hu_lt hu_le
        exact ⟨hu_lt, hu_le⟩
      have hint_set : μIntRaw (Ioc s₁ s₂ ×ˢ A) =
          ENNReal.ofReal (∫ ω in A, (∫ u in Ioc a b, r u ω) ∂μ) := by
        rw [Measure.map_apply htoNN_m hs_prod, withDensity_apply _ (htoNN_m hs_prod)]
        have hpre_sub : toNN ⁻¹' (Ioc s₁ s₂ ×ˢ A) ∩ (Ioc t T ×ˢ (univ : Set Ω)) =
            Ioc a b ×ˢ A := by
          ext ⟨u, ω⟩
          simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_univ, and_true, toNN]
          constructor
          · rintro ⟨⟨⟨h1, h2⟩, hAω⟩, ht_u, hu_T⟩
            have hu_nn : (0 : ℝ) ≤ u := ht.trans ht_u.le
            have h1' : (s₁ : ℝ) < u := by
              have hval : (s₁ : ℝ) < (Real.toNNReal u : ℝ) := h1
              rwa [Real.coe_toNNReal _ hu_nn] at hval
            have h2' : u ≤ (s₂ : ℝ) := by
              have hval : (Real.toNNReal u : ℝ) ≤ (s₂ : ℝ) := h2
              rwa [Real.coe_toNNReal _ hu_nn] at hval
            have hcond : (Real.toNNReal u) ∈
                Ioc s₁ s₂ ∩ {v : ℝ≥0 | t < (v : ℝ) ∧ (v : ℝ) ≤ T} := by
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · exact NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal _ hu_nn] using h1')
              · exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ hu_nn] using h2')
              · simpa [Real.coe_toNNReal _ hu_nn] using ⟨ht_u, hu_T⟩
            rw [hIoc_inter] at hcond
            simp only [mem_ofPred_eq, Real.coe_toNNReal _ hu_nn] at hcond
            exact ⟨hcond, hAω⟩
          · rintro ⟨⟨ha_u, hu_b⟩, hAω⟩
            have ht_u : t < u := lt_of_le_of_lt (le_max_left _ _) ha_u
            have hu_nn : 0 ≤ u := ht.trans ht_u.le
            have hcond : Real.toNNReal u ∈ {v : ℝ≥0 | a < (v : ℝ) ∧ (v : ℝ) ≤ b} := by
              simp only [mem_ofPred_eq, Real.coe_toNNReal _ hu_nn]
              exact ⟨ha_u, hu_b⟩
            rw [← hIoc_inter] at hcond
            rcases hcond with ⟨⟨hs1, hs2⟩, htu, huT⟩
            simp only [Real.coe_toNNReal _ hu_nn] at htu huT
            exact ⟨⟨⟨hs1, hs2⟩, hAω⟩, htu, huT⟩
        have hrestrict_eq : νBase.restrict (toNN ⁻¹' (Ioc s₁ s₂ ×ˢ A)) =
            (volume.restrict (Ioc a b)).prod (μ.restrict A) := by
          have hν_res : νBase = νBase.restrict (Ioc t T ×ˢ (univ : Set Ω)) := by
            have heq : νBase.restrict (Ioc t T ×ˢ (univ : Set Ω)) =
                ((volume.restrict (Ioc t T)).restrict (Ioc t T)).prod (μ.restrict univ) := by
              dsimp only [νBase]
              rw [Measure.prod_restrict]
            rw [heq, Measure.restrict_restrict measurableSet_Ioc, inter_self, Measure.restrict_univ]
          rw [hν_res, Measure.restrict_restrict (htoNN_m hs_prod), hpre_sub]
          have hprod_res : νBase.restrict (Ioc a b ×ˢ A) =
              ((volume.restrict (Ioc t T)).restrict (Ioc a b)).prod (μ.restrict A) := by
            dsimp only [νBase]
            rw [Measure.prod_restrict]
          rw [hprod_res, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_Ioc]
        have hdens_sub : ∀ᵐ p ∂((volume.restrict (Ioc a b)).prod (μ.restrict A)),
            dens p = ENNReal.ofReal (r p.1 p.2) := by
          have hle_ν : (volume.restrict (Ioc a b)).prod (μ.restrict A) ≤ νBase :=
            Measure.prod_mono (Measure.restrict_mono hsub_Ioc le_rfl) Measure.restrict_le_self
          exact ae_mono hle_ν hdens_eq
        have hr_slice : ∀ ω, ∫⁻ u in Ioc a b, ENNReal.ofReal (r u ω) =
            ENNReal.ofReal (∫ u in Ioc a b, r u ω) := fun ω ↦ by
          refine (ofReal_integral_eq_lintegral_ofReal (hr.integrableOn_Ioc_of_nonneg ha0 hab ω)
            ?_).symm
          exact (ae_restrict_iff' measurableSet_Ioc).mpr
            (ae_of_all _ fun u hu ↦ hr.nonneg (ha0.trans hu.1.le) ω)
        have hint_ab : ∫⁻ p in toNN ⁻¹' (Ioc s₁ s₂ ×ˢ A), dens p ∂νBase =
            ∫⁻ ω in A, ENNReal.ofReal (∫ u in Ioc a b, r u ω) ∂μ := by
          have hdens_eq_all : (fun p : ℝ × Ω ↦ dens p) =ᵐ[νBase]
              fun p ↦ ENNReal.ofReal (r p.1 p.2) := hdens_eq
          have hle_ν : (volume.restrict (Ioc a b)).prod (μ.restrict A) ≤ νBase :=
            Measure.prod_mono (Measure.restrict_mono hsub_Ioc le_rfl) Measure.restrict_le_self
          have hdens_sub' : (fun p : ℝ × Ω ↦ dens p) =ᵐ[(volume.restrict (Ioc a b)).prod
              (μ.restrict A)] fun p ↦ ENNReal.ofReal (r p.1 p.2) :=
            ae_mono hle_ν hdens_eq_all
          have hRHS_eq_lint : ∫⁻ p in toNN ⁻¹' (Ioc s₁ s₂ ×ˢ A), dens p ∂νBase =
              ∫⁻ p, ENNReal.ofReal (r p.1 p.2)
                ∂((volume.restrict (Ioc a b)).prod (μ.restrict A)) := by
            rw [hrestrict_eq]
            exact lintegral_congr_ae hdens_sub'
          have hswap_lint : ∫⁻ p, ENNReal.ofReal (r p.1 p.2)
                ∂((volume.restrict (Ioc a b)).prod (μ.restrict A)) =
              ∫⁻ ω in A, (∫⁻ u in Ioc a b, ENNReal.ofReal (r u ω)) ∂μ := by
            have hae_m : AEMeasurable (fun p : ℝ × Ω ↦ ENNReal.ofReal (r p.1 p.2))
                ((volume.restrict (Ioc a b)).prod (μ.restrict A)) :=
              ⟨dens, hdens_m, hdens_sub'.symm⟩
            exact lintegral_prod_symm (fun p : ℝ × Ω ↦ ENNReal.ofReal (r p.1 p.2)) hae_m
          rw [hRHS_eq_lint, hswap_lint]
          exact lintegral_congr fun ω ↦ hr_slice ω
        have hint_real : ∫⁻ ω in A, ENNReal.ofReal (∫ u in Ioc a b, r u ω) ∂μ =
            ENNReal.ofReal (∫ ω in A, (∫ u in Ioc a b, r u ω) ∂μ) := by
          have hnn : 0 ≤ᵐ[μ.restrict A] fun ω ↦ ∫ u in Ioc a b, r u ω :=
            ae_of_all _ fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun u hu ↦
              hr.nonneg (ha0.trans hu.1.le) ω
          exact (ofReal_integral_eq_lintegral_ofReal
            (hr.integrable_setIntegral_Ioc ha0 hab).integrableOn hnn).symm
        exact hint_ab.trans hint_real
      rw [hCount_eq_real, hmart_set, hint_set]
  let B : ℕ → Set (ℝ≥0 × Ω)
    | 0 => {(⊥ : ℝ≥0)} ×ˢ univ
    | n + 1 => Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ univ
  have h1B : ⋃ n, B n = univ := by
    ext ⟨s, ω⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hs : s = 0
    · refine ⟨0, ?_⟩
      change s ∈ {(⊥ : ℝ≥0)} ∧ ω ∈ univ
      exact ⟨mem_singleton_iff.mpr (by simpa using hs), trivial⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (s : ℝ)
      refine ⟨n + 1, ?_⟩
      simp only [B, mem_prod, mem_Ioc, mem_univ, and_true]
      exact ⟨pos_iff_ne_zero.mpr hs,
        NNReal.coe_le_coe.mp (le_trans hn.le (Nat.cast_le.mpr (Nat.le_refl n)))⟩
  have h2B : ∀ n, B n ∈ (filtrationNNReal ℱ).elementarySets := by
    intro n
    cases n with
    | zero => exact (filtrationNNReal ℱ).singleton_bot_prod_mem_elementarySets MeasurableSet.univ
    | succ n =>
      exact (filtrationNNReal ℱ).Ioc_prod_mem_elementarySets (0 : ℝ≥0) (n : ℝ≥0) MeasurableSet.univ
  have hμB : ∀ n, μCount (B n) ≠ ∞ := by
    intro n
    have hBn_pred : @MeasurableSet (ℝ≥0 × Ω) (filtrationNNReal ℱ).predictable (B n) :=
      (filtrationNNReal ℱ).measurableSet_predictable_of_mem_elementarySets (h2B n)
    rw [trim_measurableSet_eq hm_le hBn_pred]
    cases n with
    | zero =>
      have hB0_prod : MeasurableSet (B 0) := hm_le _ hBn_pred
      rw [Measure.sum_apply _ hB0_prod]
      have h0 : ∀ j, μJumpRaw j (B 0) = 0 := fun j ↦ by
        rw [Measure.map_apply (hτMap_meas j) hB0_prod,
          Measure.restrict_apply ((hτMap_meas j) hB0_prod)]
        have hinter : (τMap j ⁻¹' B 0) ∩ {ω | t < τ j ω ∧ τ j ω ≤ T} = ∅ := by
          ext ω
          simp only [B, mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff, mem_univ,
            and_true, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, τMap]
          intro h0 hgt
          have hτ0_nn : Real.toNNReal (τ j ω) = 0 := by simpa using h0
          have hτ0 : τ j ω = 0 := by
            have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hτ0_nn
            simpa [Real.coe_toNNReal _ ((hτ ω).nonneg j)] using hcoe
          linarith [ht, hτ0, hgt]
        rw [hinter, measure_empty]
      simp [h0]
    | succ n =>
      have hBn_prod : MeasurableSet (B (n + 1)) := hm_le _ hBn_pred
      rw [Measure.sum_apply _ hBn_prod]
      have hle_univ : ∀ j, μJumpRaw j (B (n + 1)) ≤
          μ {ω | t < τ j ω ∧ τ j ω ≤ T} := fun j ↦ by
        rw [Measure.map_apply (hτMap_meas j) hBn_prod,
          Measure.restrict_apply ((hτMap_meas j) hBn_prod)]
        exact measure_mono inter_subset_right
      have hsum_eq : (∑' j : ℕ, μ {ω | t < τ j ω ∧ τ j ω ≤ T}) =
          ∫⁻ ω, ENNReal.ofReal (N T ω - N t ω) ∂μ := by
        have hterm : ∀ j : ℕ, μ {ω | t < τ j ω ∧ τ j ω ≤ T} =
            ∫⁻ ω, (if t < τ j ω ∧ τ j ω ≤ T then (1 : ℝ≥0∞) else 0) ∂μ := by
          intro j
          have hset_m : MeasurableSet {ω | t < τ j ω ∧ τ j ω ≤ T} :=
            (hτ_meas j) (measurableSet_Ioc : MeasurableSet (Ioc t T))
          rw [← lintegral_indicator_one hset_m]
          refine lintegral_congr fun ω ↦ ?_
          by_cases h : t < τ j ω ∧ τ j ω ≤ T <;> simp [Set.indicator, h]
        simp_rw [hterm]
        have hsum_m : ∀ j : ℕ, AEMeasurable
            (fun ω ↦ if t < τ j ω ∧ τ j ω ≤ T then (1 : ℝ≥0∞) else 0) μ := fun j ↦ by
          have hset_m : MeasurableSet {ω | t < τ j ω ∧ τ j ω ≤ T} :=
            (hτ_meas j) (measurableSet_Ioc : MeasurableSet (Ioc t T))
          exact (measurable_const.ite hset_m measurable_const).aemeasurable
        rw [← lintegral_tsum hsum_m]
        exact lintegral_congr fun ω ↦ sum_indicator_setIntegral_Ioc_eq hτ hN ht htT ω
      have hfin_int : ∫⁻ ω, ENNReal.ofReal (N T ω - N t ω) ∂μ < ∞ := by
        have hint : Integrable (fun ω ↦ N T ω - N t ω) μ := hr.integrable_sub t T
        have hnn : 0 ≤ᵐ[μ] fun ω ↦ N T ω - N t ω := by
          refine ae_of_all _ fun ω ↦ ?_
          change 0 ≤ N T ω - N t ω
          rw [hN T (ht.trans htT) ω, hN t ht ω, seqCountingProcess_eq_epochCount (hτ ω) T,
            seqCountingProcess_eq_epochCount (hτ ω) t]
          exact sub_nonneg.mpr (Nat.cast_le.mpr (epochCount_mono (hτ ω) htT))
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
        exact ENNReal.ofReal_lt_top
      exact ((tsum_le_tsum hle_univ).trans_eq hsum_eq).trans_lt hfin_int |>.ne
  have hCount_eq_Int : μCount = μInt :=
    Measure.ext_of_generateFrom_of_iUnion (filtrationNNReal ℱ).elementarySets B
      (filtrationNNReal ℱ).predictable_eq_generateFrom_elementarySets
      (filtrationNNReal ℱ).isPiSystem_elementarySets h1B h2B hμB hCount_elem
  let HPos : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦
    if t < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ T then ENNReal.ofReal (H (p.1 : ℝ) p.2) else 0
  have hHPos_m : Measurable[(filtrationNNReal ℱ).predictable] HPos := by
    have hH_m : Measurable[(filtrationNNReal ℱ).predictable]
        (fun p : ℝ≥0 × Ω ↦ H (p.1 : ℝ) p.2) := hH_pred
    have hf_m : Measurable[(filtrationNNReal ℱ).predictable]
        (fun p : ℝ≥0 × Ω ↦ (p.1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (filtrationNNReal ℱ).measurable_fst_predictable
    have hset : @MeasurableSet (ℝ≥0 × Ω) (filtrationNNReal ℱ).predictable
        {p : ℝ≥0 × Ω | t < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ T} :=
      hf_m (measurableSet_Ioc : MeasurableSet (Ioc t T))
    exact (ENNReal.measurable_ofReal.comp hH_m).ite hset measurable_const
  have hlin_eq : ∫⁻ p, HPos p ∂μCount = ∫⁻ p, HPos p ∂μInt := by rw [hCount_eq_Int]
  have hLHS : ∫⁻ p, HPos p ∂μCount =
      ∫⁻ ω, ENNReal.ofReal (processCountingIntegral H τ t T ω) ∂μ := by
    rw [lintegral_trim hm_le hHPos_m, lintegral_sum_measure]
    have hterm : ∀ j : ℕ, ∫⁻ p, HPos p ∂μJumpRaw j =
        ∫⁻ ω, (if t < τ j ω ∧ τ j ω ≤ T then ENNReal.ofReal (H (τ j ω) ω) else 0) ∂μ := by
      intro j
      have hHPos_prod_m : Measurable HPos := hHPos_m.mono hm_le le_rfl
      rw [lintegral_map hHPos_prod_m (hτMap_meas j)]
      have hset_m : MeasurableSet {ω | t < τ j ω ∧ τ j ω ≤ T} :=
        (hτ_meas j) (measurableSet_Ioc : MeasurableSet (Ioc t T))
      rw [← lintegral_indicator hset_m]
      refine lintegral_congr fun ω ↦ ?_
      have hτ_val : (Real.toNNReal (τ j ω) : ℝ) = τ j ω :=
        Real.coe_toNNReal _ ((hτ ω).nonneg j)
      by_cases h : t < τ j ω ∧ τ j ω ≤ T
      · rw [Set.indicator_of_mem h]
        dsimp only [HPos, τMap]
        rw [hτ_val, ite_eq_left_iff.mpr fun hneg ↦ absurd h hneg]
      · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos h]
    simp_rw [hterm]
    have hsum_m : ∀ j : ℕ, AEMeasurable
        (fun ω ↦ if t < τ j ω ∧ τ j ω ≤ T then ENNReal.ofReal (H (τ j ω) ω) else 0) μ := by
      intro j
      have hH_prod : Measurable (Function.uncurry (fun s : ℝ≥0 ↦ H (s : ℝ))) :=
        hH_pred.mono hm_le le_rfl
      have hHj : Measurable (fun ω ↦ H (τ j ω) ω) := by
        have heq : (fun ω ↦ H (τ j ω) ω) =
            (Function.uncurry fun s : ℝ≥0 ↦ H (s : ℝ)) ∘ τMap j := by
          ext ω
          simp [τMap, Real.coe_toNNReal _ ((hτ ω).nonneg j)]
        rw [heq]
        exact hH_prod.comp (hτMap_meas j)
      have hset_m : MeasurableSet {ω | t < τ j ω ∧ τ j ω ≤ T} :=
        (hτ_meas j) (measurableSet_Ioc : MeasurableSet (Ioc t T))
      exact ((ENNReal.measurable_ofReal.comp hHj).ite hset_m measurable_const).aemeasurable
    rw [← lintegral_tsum hsum_m]
    refine lintegral_congr fun ω ↦ ?_
    obtain ⟨M, hM⟩ := (hτ ω).exists_forall_gt T
    rw [processCountingIntegral_eq_sum_range_of_gt H hM]
    have htsum : (∑' j : ℕ, if t < τ j ω ∧ τ j ω ≤ T then ENNReal.ofReal (H (τ j ω) ω) else 0) =
        ∑ j ∈ Finset.range M,
          if t < τ j ω ∧ τ j ω ≤ T then ENNReal.ofReal (H (τ j ω) ω) else 0 := by
      refine tsum_eq_sum fun j hj ↦ ?_
      have hlt := hM j (not_lt.mp (Finset.mem_range.not.mp hj))
      simp [hlt.not_ge]
    rw [htsum, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
      split_ifs with h
      · exact hH_nn _ h ω
      · exact le_rfl)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hRHS : ∫⁻ p, HPos p ∂μInt =
      ∫⁻ ω, (∫⁻ u in Ioc t T, ENNReal.ofReal (H u ω * r u ω)) ∂μ := by
    have hHPos_prod_m : Measurable HPos := hHPos_m.mono hm_le le_rfl
    have hcomp_m : Measurable (HPos ∘ toNN) := hHPos_prod_m.comp htoNN_m
    rw [lintegral_trim hm_le hHPos_m, lintegral_map hHPos_prod_m htoNN_m]
    change ∫⁻ p, (HPos ∘ toNN) p ∂(νBase.withDensity dens) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀' hdens_m.aemeasurable hcomp_m.aemeasurable]
    have hprod_eq : (fun p : ℝ × Ω ↦ (dens * (HPos ∘ toNN)) p) =ᵐ[νBase]
        fun p : ℝ × Ω ↦ ENNReal.ofReal (H p.1 p.2 * r p.1 p.2) := by
      have hIoc_mem : ∀ᵐ p ∂νBase, p.1 ∈ Ioc t T :=
        (Measure.ae_prod_iff_ae_ae
          (measurable_fst (measurableSet_Ioc : MeasurableSet (Ioc t T)))).mpr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact ae_of_all _ fun _ ↦ hu)
      filter_upwards [hrTil_eq, hae_nonneg, hIoc_mem] with p hEq hnn hp_Ioc
      have hp_nn : 0 ≤ p.1 := ht.trans hp_Ioc.1.le
      have hEq' : rTil p = r p.1 p.2 := hEq
      have hr_nn_p : 0 ≤ r p.1 p.2 := by linarith
      have hp_toNN : (Real.toNNReal p.1 : ℝ) = p.1 := Real.coe_toNNReal _ hp_nn
      simp only [Pi.mul_apply, Function.comp_apply, dens, HPos, toNN, hEq',
        max_eq_left hr_nn_p, hp_toNN, hp_Ioc.1, hp_Ioc.2, and_self, ↓reduceIte]
      rw [← ENNReal.ofReal_mul hr_nn_p, mul_comm]
    rw [lintegral_congr_ae hprod_eq]
    have hprod_m : AEStronglyMeasurable (fun p : ℝ × Ω ↦ ENNReal.ofReal (H p.1 p.2 * r p.1 p.2))
        νBase :=
      ⟨fun p ↦ dens p * (HPos ∘ toNN) p, (hdens_m.mul hcomp_m).stronglyMeasurable, hprod_eq.symm⟩
    exact lintegral_prod_symm _ hprod_m.aemeasurable
  exact hLHS.symm.trans (hlin_eq.trans hRHS)

/-- Real-valued Doléans–Dade / compensated counting expectation identity on `(t, T]`:
if `H` is non-negative and `(filtrationNNReal ℱ).IsPredictable`, `u ↦ H u ω * r u ω` is
integrable on `(t, T]` for `μ`-a.e. `ω`, and `ω ↦ ∫_{(t, T]} H(u, ω) r(u, ω) du` is
`μ`-integrable, then `processCountingIntegral H τ t T` is `μ`-integrable and has expectation
equal to `∫ ω, ∫ u in Ioc t T, H u ω * r u ω ∂μ`. -/
theorem integral_processCountingIntegral_eq_setIntegral_Ioc
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N r : ℝ → Ω → ℝ} {τ : ℕ → Ω → ℝ} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : IsStochasticIntensity ℱ μ N r)
    (hτ : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τ n ω))
    (hN : ∀ s ≥ 0, ∀ ω, N s ω = seqCountingProcess τ s ω)
    (hrm : AEStronglyMeasurable (Function.uncurry r) ((volume.restrict (Ioc t T)).prod μ))
    {H : ℝ → Ω → ℝ}
    (hH_pred : (filtrationNNReal ℱ).IsPredictable (fun s : ℝ≥0 ↦ H (s : ℝ)))
    (hH_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ H u ω)
    (hH_path : ∀ᵐ ω ∂μ, IntegrableOn (fun u ↦ H u ω * r u ω) (Ioc t T))
    (hInt_rhs : Integrable (fun ω ↦ ∫ u in Ioc t T, H u ω * r u ω) μ) :
    Integrable (processCountingIntegral H τ t T) μ ∧
      ∫ ω, processCountingIntegral H τ t T ω ∂μ =
        ∫ ω, (∫ u in Ioc t T, H u ω * r u ω) ∂μ := by
  have hm_le : (filtrationNNReal ℱ).predictable ≤
      (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    (filtrationNNReal ℱ).predictable_le_prod
  have hH_prod : Measurable (Function.uncurry (fun s : ℝ≥0 ↦ H (s : ℝ))) :=
    hH_pred.mono hm_le le_rfl
  have hτ_meas : ∀ j : ℕ, Measurable (τ j) :=
    fun j ↦ measurable_jumpTime_of_isStochasticIntensity hr hτ hN j
  have hτMap_meas : ∀ j : ℕ, Measurable (fun ω ↦ (Real.toNNReal (τ j ω), ω) : Ω → ℝ≥0 × Ω) :=
    fun j ↦ (hτ_meas j).real_toNNReal.prodMk measurable_id
  have hH_meas : Measurable (processCountingIntegral H τ t T) := by
    have hlim : Tendsto (fun M ω ↦ ∑ j ∈ Finset.range M,
        if t < τ j ω ∧ τ j ω ≤ T then H (τ j ω) ω else 0) atTop
        (𝓝 (processCountingIntegral H τ t T)) := by
      refine tendsto_pi_nhds.mpr fun ω ↦ ?_
      obtain ⟨M, hM⟩ := (hτ ω).exists_forall_gt T
      exact tendsto_atTop_of_eventually_const (i₀ := M) fun K hK ↦
        (processCountingIntegral_eq_sum_range_of_gt H fun j hj ↦ hM j (hK.trans hj)).symm
    refine measurable_of_tendsto_metrizable' atTop
      (fun M ↦ Finset.measurable_sum _ fun j _ ↦ ?_) hlim
    have hset_m : MeasurableSet {ω | t < τ j ω ∧ τ j ω ≤ T} :=
      (hτ_meas j) (measurableSet_Ioc : MeasurableSet (Ioc t T))
    have heq : (fun ω ↦ H (τ j ω) ω) =
        (Function.uncurry fun s : ℝ≥0 ↦ H (s : ℝ)) ∘ fun ω ↦ (Real.toNNReal (τ j ω), ω) := by
      ext ω
      simp [Real.coe_toNNReal _ ((hτ ω).nonneg j)]
    exact (heq ▸ hH_prod.comp (hτMap_meas j)).ite hset_m measurable_const
  have hLHS_nn : 0 ≤ᵐ[μ] processCountingIntegral H τ t T :=
    ae_of_all _ fun ω ↦ processCountingIntegral_nonneg τ fun u hu1 hu2 ↦ hH_nn u ⟨hu1, hu2⟩ ω
  have hRHS_nn : 0 ≤ᵐ[μ] fun ω ↦ ∫ u in Ioc t T, H u ω * r u ω :=
    ae_of_all _ fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg (hH_nn u hu ω) (hr.nonneg (ht.trans hu.1.le) ω)
  have hRHS_slice_eq : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (∫ u in Ioc t T, H u ω * r u ω) =
        ∫⁻ u in Ioc t T, ENNReal.ofReal (H u ω * r u ω) := by
    filter_upwards [hH_path] with ω hω_int
    refine ofReal_integral_eq_lintegral_ofReal hω_int ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun u hu ↦ mul_nonneg (hH_nn u hu ω) (hr.nonneg (ht.trans hu.1.le) ω))
  have h_lin : ∫⁻ ω, ENNReal.ofReal (processCountingIntegral H τ t T ω) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (∫ u in Ioc t T, H u ω * r u ω) ∂μ := by
    refine (lintegral_processCountingIntegral_eq_of_isStochasticIntensity ht htT hr hτ hN hrm
      hH_pred hH_nn).trans ?_
    exact lintegral_congr_ae (hRHS_slice_eq.mono fun _ h ↦ h.symm)
  have h_fin : ∫⁻ ω, ‖processCountingIntegral H τ t T ω‖ₑ ∂μ < ∞ := by
    have hnorm_eq : (fun ω ↦ ‖processCountingIntegral H τ t T ω‖ₑ) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal (processCountingIntegral H τ t T ω) := by
      filter_upwards [hLHS_nn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
    rw [lintegral_congr_ae hnorm_eq, h_lin, ← ofReal_integral_eq_lintegral_ofReal hInt_rhs hRHS_nn]
    exact ENNReal.ofReal_lt_top
  have hLHS_int : Integrable (processCountingIntegral H τ t T) μ :=
    ⟨hH_meas.aestronglyMeasurable, h_fin⟩
  have h_ofReal_eq : ENNReal.ofReal (∫ ω, processCountingIntegral H τ t T ω ∂μ) =
      ENNReal.ofReal (∫ ω, (∫ u in Ioc t T, H u ω * r u ω) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hLHS_int hLHS_nn, h_lin,
      ← ofReal_integral_eq_lintegral_ofReal hInt_rhs hRHS_nn]
  have hI1_nn : 0 ≤ ∫ ω, processCountingIntegral H τ t T ω ∂μ :=
    integral_nonneg_of_ae hLHS_nn
  have hI2_nn : 0 ≤ ∫ ω, (∫ u in Ioc t T, H u ω * r u ω) ∂μ :=
    integral_nonneg_of_ae hRHS_nn
  exact ⟨hLHS_int, (ENNReal.ofReal_eq_ofReal_iff hI1_nn hI2_nn).mp h_ofReal_eq⟩

/-- Proposition 2.1 at fixed admissible strategy `γ` (`\label{PROP:reduction_by_cash_additivity}`,
`main.tex` lines 514–532): for any admissible strategy `γ` with `L¹` option-arrival reward flows,
`controlledObjective ... = x + reducedObjective ...`. -/
theorem controlledObjective_eq_add_reducedObjective
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (γ : OptionUnderlyingStrategy Ω) {t T p s : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hγ : IsAdmissibleStrategy ℱ μ fB fA T p s q γ)
    (hrB : IsStochasticIntensity ℱ μ (Nb γ)
      fun u ω ↦ lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
    (hrA : IsStochasticIntensity ℱ μ (Na γ)
      fun u ω ↦ lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
    (hτb : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τb γ n ω))
    (hτa : ∀ ω, IsOrderlyJumpSeq (fun n ↦ τa γ n ω))
    (hNb : ∀ u ≥ 0, ∀ ω, Nb γ u ω = seqCountingProcess (τb γ) u ω)
    (hNa : ∀ u ≥ 0, ∀ ω, Na γ u ω = seqCountingProcess (τa γ) u ω)
    (hrmB : AEStronglyMeasurable
      (Function.uncurry fun u ω ↦ lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
      ((volume.restrict (Ioc t T)).prod μ))
    (hrmA : AEStronglyMeasurable
      (Function.uncurry fun u ω ↦ lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
      ((volume.restrict (Ioc t T)).prod μ))
    (hPathB : ∀ᵐ ω ∂μ, IntegrableOn
      (fun u ↦ γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) (Ioc t T))
    (hPathA : ∀ᵐ ω ∂μ, IntegrableOn
      (fun u ↦ γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) (Ioc t T))
    (hIntB : Integrable
      (fun ω ↦ ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) μ)
    (hIntA : Integrable
      (fun ω ↦ ∫ u in Ioc t T, γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) μ)
    (hImp : Integrable (underlyingImpulseCash fB fA c (P γ) (S γ) γ t T) μ)
    (hLiq : Integrable (fun ω ↦ liquidationValue fB fA φ
      (underlyingInventoryProcess q γ t T ω) (optionInventoryInt i (Nb γ) (Na γ) t T ω)
      (P γ T ω) (S γ T ω)) μ)
    (hPen : Integrable (fun ω ↦ ∫ u in Ioc t T,
      g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E γ u ω) +
      h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E γ u ω)) μ) :
    controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T =
      x + reducedObjective μ fB fA φ lamB lamA g h c q i P S E Nb Na γ t T := by
  rcases isAdmissibleStrategy_iff.mp hγ with ⟨hα_pred, hβ_pred, _⟩
  have hα_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ γ.alpha u ω := fun u hu ω ↦
    (hγ.quotes_nonneg (ht.trans hu.1.le) ω).2
  have hβ_nn : ∀ u ∈ Ioc t T, ∀ ω, 0 ≤ γ.beta u ω := fun u hu ω ↦
    (hγ.quotes_nonneg (ht.trans hu.1.le) ω).1
  obtain ⟨hCA_int, hCA_eq⟩ := integral_processCountingIntegral_eq_setIntegral_Ioc ht htT hrA hτa
    hNa hrmA hα_pred hα_nn hPathA hIntA
  obtain ⟨hCB_int, hCB_eq⟩ := integral_processCountingIntegral_eq_setIntegral_Ioc ht htT hrB hτb
    hNb hrmB hβ_pred hβ_nn hPathB hIntB
  have hOpt_int : Integrable (optionCashFlow γ.alpha γ.beta (τb γ) (τa γ) t T) μ :=
    (show optionCashFlow γ.alpha γ.beta (τb γ) (τa γ) t T =
      processCountingIntegral γ.alpha (τa γ) t T -
        processCountingIntegral γ.beta (τb γ) t T from
      optionCashFlow_def _ _ _ _ _ _) ▸ hCA_int.sub hCB_int
  let Y : Ω → ℝ := fun ω ↦
    (∫ u in Ioc t T, (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω) -
      γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))) +
    underlyingImpulseCash fB fA c (P γ) (S γ) γ t T ω +
    liquidationValue fB fA φ (underlyingInventoryProcess q γ t T ω)
      (optionInventoryInt i (Nb γ) (Na γ) t T ω) (P γ T ω) (S γ T ω) -
    ∫ u in Ioc t T, (g u (underlyingInventoryProcess q γ t u ω)
      (optionInventoryInt i (Nb γ) (Na γ) t u ω) (E γ u ω) +
      h u (underlyingInventoryProcess q γ t u ω)
        (optionInventoryInt i (Nb γ) (Na γ) t u ω) (E γ u ω))
  have hFlow_int : Integrable (fun ω ↦ ∫ u in Ioc t T,
      (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω) -
        γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))) μ := by
    have hcongr : (fun ω ↦ ∫ u in Ioc t T,
        (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω) -
          γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))) =ᵐ[μ]
        (fun ω ↦ (∫ u in Ioc t T,
          γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) -
          ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) := by
      filter_upwards [hPathA, hPathB] with ω hA hB
      exact integral_sub hA hB
    exact (hIntA.sub hIntB).congr hcongr.symm
  have hFlow_eq : ∫ ω, optionCashFlow γ.alpha γ.beta (τb γ) (τa γ) t T ω ∂μ =
      ∫ ω, (∫ u in Ioc t T, (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω) -
        γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))) ∂μ := by
    have hcongr : (fun ω ↦ ∫ u in Ioc t T,
        (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω) -
          γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))) =ᵐ[μ]
        (fun ω ↦ (∫ u in Ioc t T,
          γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) -
          ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) := by
      filter_upwards [hPathA, hPathB] with ω hA hB
      exact integral_sub hA hB
    rw [integral_congr_ae hcongr, integral_sub hIntA hIntB, ← hCA_eq, ← hCB_eq,
      ← integral_sub hCA_int hCB_int]
    exact integral_congr_ae (ae_of_all μ fun ω ↦ optionCashFlow_apply _ _ _ _ _ _ _)
  let M : Ω → ℝ := fun ω ↦ optionCashFlow γ.alpha γ.beta (τb γ) (τa γ) t T ω -
    ∫ u in Ioc t T, (γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω) -
      γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
  have hM_int : Integrable M μ := hOpt_int.sub hFlow_int
  have hM_zero : ∫ ω, M ω ∂μ = 0 := by
    simp only [M]
    rw [integral_sub hOpt_int hFlow_int, hFlow_eq, sub_self]
  have hcongr_ctrl : controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T =
      ∫ ω, ((x + Y ω) + M ω) ∂μ := by
    rw [controlledObjective_apply]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [controlledPathPayoff_apply, cashProcess_apply, Y, M]
    ring
  have hY_int : Integrable Y μ := ((hFlow_int.add hImp).add hLiq).sub hPen
  have hxY_int : Integrable (fun ω ↦ x + Y ω) μ := (integrable_const x).add hY_int
  rw [hcongr_ctrl, integral_add (f := fun ω ↦ x + Y ω) hxY_int hM_int, hM_zero, add_zero,
    integral_add (integrable_const x) hY_int, integral_const, probReal_univ, one_smul,
    reducedObjective_apply]
  congr 2
  ext ω
  exact (reducedPathPayoff_apply fB fA φ lamB lamA g h c q i (P γ) (S γ) (E γ) (Nb γ) (Na γ)
    γ t T ω).symm

/-- Proposition 2.1 (`\label{PROP:reduction_by_cash_additivity}`, `main.tex` lines 514–532):
supremum value-function identity `ṽ(t, x, q, i, e) = x + v(t, q, i, e)` over any non-empty
admissible family `𝒜` satisfying stochastic-intensity and integrability conditions, with no
oracle callback. -/
theorem fullValueFun_eq_add_reducedValueFun
    {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fB fA φ : ℝ → ℝ) (lamB lamA : ℝ → ℝ → ℝ → MarketState → ℝ)
    (g h : ℝ → ℝ → ℤ → MarketState → ℝ) (x c q : ℝ) (i : ℤ)
    (τb τa : OptionUnderlyingStrategy Ω → ℕ → Ω → ℝ)
    (P S : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (E : OptionUnderlyingStrategy Ω → ℝ → Ω → MarketState)
    (Nb Na : OptionUnderlyingStrategy Ω → ℝ → Ω → ℝ)
    (𝒜 : Set (OptionUnderlyingStrategy Ω)) {t T p s : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_adm : ∀ γ ∈ 𝒜, IsAdmissibleStrategy ℱ μ fB fA T p s q γ)
    (h𝒜_rB : ∀ γ ∈ 𝒜, IsStochasticIntensity ℱ μ (Nb γ)
      fun u ω ↦ lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
    (h𝒜_rA : ∀ γ ∈ 𝒜, IsStochasticIntensity ℱ μ (Na γ)
      fun u ω ↦ lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
    (h𝒜_τb : ∀ γ ∈ 𝒜, ∀ ω, IsOrderlyJumpSeq (fun n ↦ τb γ n ω))
    (h𝒜_τa : ∀ γ ∈ 𝒜, ∀ ω, IsOrderlyJumpSeq (fun n ↦ τa γ n ω))
    (h𝒜_Nb : ∀ γ ∈ 𝒜, ∀ u ≥ 0, ∀ ω, Nb γ u ω = seqCountingProcess (τb γ) u ω)
    (h𝒜_Na : ∀ γ ∈ 𝒜, ∀ u ≥ 0, ∀ ω, Na γ u ω = seqCountingProcess (τa γ) u ω)
    (h𝒜_rmB : ∀ γ ∈ 𝒜, AEStronglyMeasurable
      (Function.uncurry fun u ω ↦ lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
      ((volume.restrict (Ioc t T)).prod μ))
    (h𝒜_rmA : ∀ γ ∈ 𝒜, AEStronglyMeasurable
      (Function.uncurry fun u ω ↦ lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω))
      ((volume.restrict (Ioc t T)).prod μ))
    (h𝒜_pathB : ∀ γ ∈ 𝒜, ∀ᵐ ω ∂μ, IntegrableOn
      (fun u ↦ γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) (Ioc t T))
    (h𝒜_pathA : ∀ γ ∈ 𝒜, ∀ᵐ ω ∂μ, IntegrableOn
      (fun u ↦ γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) (Ioc t T))
    (h𝒜_intB : ∀ γ ∈ 𝒜, Integrable
      (fun ω ↦ ∫ u in Ioc t T, γ.beta u ω * lamB u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) μ)
    (h𝒜_intA : ∀ γ ∈ 𝒜, Integrable
      (fun ω ↦ ∫ u in Ioc t T, γ.alpha u ω * lamA u (γ.alpha u ω) (γ.beta u ω) (E γ u ω)) μ)
    (h𝒜_imp : ∀ γ ∈ 𝒜, Integrable (underlyingImpulseCash fB fA c (P γ) (S γ) γ t T) μ)
    (h𝒜_liq : ∀ γ ∈ 𝒜, Integrable (fun ω ↦ liquidationValue fB fA φ
      (underlyingInventoryProcess q γ t T ω) (optionInventoryInt i (Nb γ) (Na γ) t T ω)
      (P γ T ω) (S γ T ω)) μ)
    (h𝒜_pen : ∀ γ ∈ 𝒜, Integrable (fun ω ↦ ∫ u in Ioc t T,
      g u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E γ u ω) +
      h u (underlyingInventoryProcess q γ t u ω) (optionInventoryInt i (Nb γ) (Na γ) t u ω)
        (E γ u ω)) μ)
    (h𝒜_bdd : BddAbove ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i
      P S E Nb Na γ t T) '' 𝒜)) :
    fullValueFun μ fB fA φ g h x c q i τb τa P S E Nb Na 𝒜 t T =
      x + reducedValueFun μ fB fA φ lamB lamA g h c q i P S E Nb Na 𝒜 t T := by
  have hpt : ∀ γ ∈ 𝒜,
      controlledObjective μ fB fA φ g h x c q i τb τa P S E Nb Na γ t T =
        x + reducedObjective μ fB fA φ lamB lamA g h c q i P S E Nb Na γ t T := fun γ hγ ↦
    controlledObjective_eq_add_reducedObjective μ fB fA φ lamB lamA g h x c q i τb τa P S E Nb Na
      γ ht htT (h𝒜_adm γ hγ) (h𝒜_rB γ hγ) (h𝒜_rA γ hγ) (h𝒜_τb γ hγ) (h𝒜_τa γ hγ)
      (h𝒜_Nb γ hγ) (h𝒜_Na γ hγ) (h𝒜_rmB γ hγ) (h𝒜_rmA γ hγ) (h𝒜_pathB γ hγ) (h𝒜_pathA γ hγ)
      (h𝒜_intB γ hγ) (h𝒜_intA γ hγ) (h𝒜_imp γ hγ) (h𝒜_liq γ hγ) (h𝒜_pen γ hγ)
  rw [fullValueFun_apply, reducedValueFun_apply]
  have hne : ((fun γ ↦ controlledObjective μ fB fA φ g h x c q i
      τb τa P S E Nb Na γ t T) '' 𝒜).Nonempty := h𝒜_ne.image _
  have hne' : ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i
      P S E Nb Na γ t T) '' 𝒜).Nonempty := h𝒜_ne.image _
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro y ⟨γ, hγ, rfl⟩
    dsimp only
    rw [hpt γ hγ]
    exact add_le_add_right (le_csSup h𝒜_bdd ⟨γ, hγ, rfl⟩) x
  · have hbdd_ctrl : BddAbove ((fun γ ↦ controlledObjective μ fB fA φ g h x c q i
        τb τa P S E Nb Na γ t T) '' 𝒜) := by
      rcases h𝒜_bdd with ⟨M, hM⟩
      refine ⟨x + M, ?_⟩
      rintro y ⟨γ, hγ, rfl⟩
      dsimp only
      rw [hpt γ hγ]
      exact add_le_add_right (hM ⟨γ, hγ, rfl⟩) x
    have hle_sub : sSup ((fun γ ↦ reducedObjective μ fB fA φ lamB lamA g h c q i
        P S E Nb Na γ t T) '' 𝒜) ≤
        sSup ((fun γ ↦ controlledObjective μ fB fA φ g h x c q i
          τb τa P S E Nb Na γ t T) '' 𝒜) - x := by
      refine csSup_le hne' ?_
      rintro y ⟨γ, hγ, rfl⟩
      dsimp only
      refine le_sub_iff_add_le'.mpr ?_
      rw [← hpt γ hγ]
      exact le_csSup hbdd_ctrl ⟨γ, hγ, rfl⟩
    linarith

end CashAdditivityReduction

end Papers.arxiv_2511_02518

