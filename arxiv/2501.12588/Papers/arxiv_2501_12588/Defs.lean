module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Narayan Ravi, Ilan Shomorony,
   "Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation",
   arXiv:2501.12588 (v3), https://arxiv.org/abs/2501.12588. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.GroupTesting
public import PaperLib.Probability.MarkovChain.TwoState
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Problem Setting and Two-Stage Block-Item Scheme (`arXiv:2501.12588v3`)

Formalization of the Markovian group testing model, achievable testing rates, and two-stage
randomized block-item testing and per-item decoding scheme from Aditya Narayan Ravi and
Ilan Shomorony, *"Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation"*
(`arXiv:2501.12588v3`, Section II and Section IV-A).

## Main declarations

- **Markovian infection parameters and law**: `markovAlpha`, `markovAlphaUnit`,
  `markovAlpha_pos_of_lt`, `markovAlpha_lt_one_eventually`, `coe_markovAlphaUnit_eq_eventually`,
  `markovStationaryQ`, `markovAsymptoticQ`, `isLittleO_mul_markovAsymptoticQ_rpow`,
  `markovInfectionPMF`, `toMeasure_markovInfectionPMF`.
- **Achievable rates and minimal group testing rate**: `IsAchievableRate`,
  `IsPerItemAchievableRate`, `IsPerItemAchievableRate.isAchievableRate`,
  `isAchievableRate_iff_stationaryQ`, `isAchievableRate_iff_random`, `minGroupTestingRate`,
  `minPerItemGroupTestingRate`, `minGroupTestingRate_le`.
- **Two-stage block-item testing scheme**: `blockInfectionProb`, `isBlockInfected`,
  `prob_isBlockInfected_twoStatePrefixPMF`, `combineBlockItem`, `twoStageRowPMF`,
  `twoStageMatrixPMF`, `map_eval_twoStageRowPMF`, `map_col_twoStageMatrixPMF`, `twoStageDecoder`,
  `isPerItemDecoder_twoStageDecoder`.
- **Non-vacuity witnesses**: `exists_nontrivial_markovGroupTesting_setup`,
  `exists_nontrivial_twoStageDecoder_witness`.

## Source correspondence

- **Section II (`Problem_Statement/problemstatement.tex`)**:
  - Stationary 2-state Markov infection model with `p_{0,1} = \alpha_n = k' \log_2 n / n`,
    `p_{1,0} = \beta`, stationary probability `q_n = \alpha_n / (\alpha_n + \beta)`, very-sparse
    scaling `n q_n = o(n^\theta)`, and asymptotic scaling
    `q_n = k \log_2 n / n` (`k = k' / \beta`): `markovAlpha`, `markovAlphaUnit`,
    `markovStationaryQ`, `markovAsymptoticQ`, `isLittleO_mul_markovAsymptoticQ_rpow`,
    `markovInfectionPMF`, `toMeasure_markovInfectionPMF`.
  - Definition 1 (achievable testing rate `\tau` and minimal group testing rate `\tau^*`):
    `IsAchievableRate`, `IsPerItemAchievableRate`, `isAchievableRate_iff_stationaryQ`,
    `isAchievableRate_iff_random`, `minGroupTestingRate`, `minPerItemGroupTestingRate`.
- **Section IV-A & IV-B (`Proof_of_thm_1/proof.tex`)**:
  - Block infection indicator `V_j` and probability `\tilde{q} = 1 - (1 - q)(1 - \alpha)^{C -
    1}`: `blockInfectionProb`, `isBlockInfected`,
    `prob_isBlockInfected_twoStatePrefixPMF`.
  - Two-stage block-item test matrix generation `X_{ij} = W_\ell Z_j` for `j \in B_\ell`:
    `combineBlockItem`, `twoStageRowPMF`, `twoStageMatrixPMF`, `twoStageMatrixPMF_apply`,
    `map_eval_twoStageRowPMF`, `map_col_twoStageMatrixPMF`.
  - Two-stage per-item threshold decoder (`\tilde{u}_i` COMP screening followed by test-count
    threshold `X_i \ge p_1 p_2 (1 - \varepsilon) T`): `twoStageDecoder`,
    `isPerItemDecoder_twoStageDecoder`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2501_12588

/-! ### Markovian infection parameters and law -/

section MarkovModel

/-- Markov infection transition rate `\alpha_n = k' \log_2 n / n` from uninfected (`false`) to
infected (`true`). -/
def markovAlpha (k' : ℝ) (n : ℕ) : ℝ := k' * Real.logb 2 n / n

/-- Definitional unfolding of `markovAlpha`. -/
lemma markovAlpha_def (k' : ℝ) (n : ℕ) :
    markovAlpha k' n = k' * Real.logb 2 n / n := by rfl

/-- At `n = 0`, `markovAlpha k' 0 = 0`. -/
@[simp]
lemma markovAlpha_zero (k' : ℝ) : markovAlpha k' 0 = 0 := by simp [markovAlpha]

/-- At `n = 1`, `markovAlpha k' 1 = 0`. -/
@[simp]
lemma markovAlpha_one (k' : ℝ) : markovAlpha k' 1 = 0 := by simp [markovAlpha]

/-- Nonnegativity of `markovAlpha k' n` when `0 ≤ k'`. -/
lemma markovAlpha_nonneg {k' : ℝ} (hk' : 0 ≤ k') (n : ℕ) : 0 ≤ markovAlpha k' n := by
  rw [markovAlpha_def]
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  positivity

/-- Positivity of `markovAlpha k' n` when `0 < k'` and `1 < n`. -/
theorem markovAlpha_pos_of_lt {k' : ℝ} (hk' : 0 < k') {n : ℕ} (hn : 1 < n) :
    0 < markovAlpha k' n := by
  rw [markovAlpha_def]
  have hlog : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  positivity

/-- Asymptotic vanishing `markovAlpha k' n → 0` as `n → ∞`. -/
theorem tendsto_markovAlpha_atTop (k' : ℝ) :
    Tendsto (markovAlpha k') atTop (nhds 0) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    hlog_div.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ (k' / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (nhds ((k' / Real.log 2) * 0)) := hnat.const_mul (k' / Real.log 2)
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [markovAlpha_def, Real.logb]
  ring

/-- For any `k' : ℝ`, `markovAlpha k' n < 1` for all sufficiently large `n`. -/
theorem markovAlpha_lt_one_eventually (k' : ℝ) :
    ∀ᶠ n : ℕ in atTop, markovAlpha k' n < 1 :=
  (tendsto_markovAlpha_atTop k').eventually_lt_const zero_lt_one

/-- Clamped unit-interval transition probability `markovAlphaUnit k' n : unitInterval`. -/
def markovAlphaUnit (k' : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (markovAlpha k' n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional unfolding of `markovAlphaUnit`. -/
lemma markovAlphaUnit_def (k' : ℝ) (n : ℕ) :
    markovAlphaUnit k' n =
      ⟨max 0 (min 1 (markovAlpha k' n)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ :=
  by rfl

/-- Real coercion of `markovAlphaUnit k' n`. -/
@[simp]
lemma coe_markovAlphaUnit (k' : ℝ) (n : ℕ) :
    (markovAlphaUnit k' n : ℝ) = max 0 (min 1 (markovAlpha k' n)) := by rfl

/-- When `0 ≤ markovAlpha k' n ≤ 1`, `(markovAlphaUnit k' n : ℝ) = markovAlpha k' n`. -/
lemma coe_markovAlphaUnit_eq_of_bounds {k' : ℝ} {n : ℕ} (h0 : 0 ≤ markovAlpha k' n)
    (h1 : markovAlpha k' n ≤ 1) : (markovAlphaUnit k' n : ℝ) = markovAlpha k' n := by
  rw [coe_markovAlphaUnit, min_eq_right h1, max_eq_right h0]

/-- When `0 < k'`, `(markovAlphaUnit k' n : ℝ) = markovAlpha k' n` for all sufficiently large `n`.
-/
theorem coe_markovAlphaUnit_eq_eventually {k' : ℝ} (hk' : 0 < k') :
    ∀ᶠ n : ℕ in atTop, (markovAlphaUnit k' n : ℝ) = markovAlpha k' n := by
  filter_upwards [eventually_gt_atTop 1, markovAlpha_lt_one_eventually k'] with n hn hlt
  exact coe_markovAlphaUnit_eq_of_bounds (markovAlpha_pos_of_lt hk' hn).le hlt.le

/-- Stationary infection probability `q = \alpha / (\alpha + \beta)` of the two-state Markov
chain. -/
def markovStationaryQ (α β : ℝ) : ℝ := α / (α + β)

/-- Definitional unfolding of `markovStationaryQ`. -/
lemma markovStationaryQ_def (α β : ℝ) : markovStationaryQ α β = α / (α + β) := by rfl

/-- `markovStationaryQ` coincides with `ProbabilityTheory.twoStateStatProb`. -/
lemma markovStationaryQ_eq_twoStateStatProb (α β : ℝ) :
    markovStationaryQ α β = ProbabilityTheory.twoStateStatProb α β :=
  (ProbabilityTheory.twoStateStatProb_def α β).symm

/-- Nonnegativity of `markovStationaryQ α β` when `0 ≤ α` and `0 ≤ β`. -/
lemma markovStationaryQ_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ markovStationaryQ α β := by
  rw [markovStationaryQ_eq_twoStateStatProb]
  exact ProbabilityTheory.twoStateStatProb_nonneg hα hβ

/-- Positivity of `markovStationaryQ α β` when `0 < α` and `0 ≤ β`. -/
lemma markovStationaryQ_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    0 < markovStationaryQ α β :=
  div_pos hα (add_pos_of_pos_of_nonneg hα hβ)

/-- Strict upper bound `markovStationaryQ α β < 1` when `0 ≤ α` and `0 < β`. -/
lemma markovStationaryQ_lt_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    markovStationaryQ α β < 1 :=
  (div_lt_one (add_pos_of_nonneg_of_pos hα hβ)).mpr (lt_add_of_pos_right α hβ)

/-- Asymptotic infection probability `q_n = k \log_2 n / n` (`k = k' / \beta`) in the very sparse
regime. -/
def markovAsymptoticQ (k : ℝ) (n : ℕ) : ℝ := k * Real.logb 2 n / n

/-- Definitional unfolding of `markovAsymptoticQ`. -/
lemma markovAsymptoticQ_def (k : ℝ) (n : ℕ) :
    markovAsymptoticQ k n = k * Real.logb 2 n / n := by rfl

/-- `markovAsymptoticQ` coincides algebraically with `markovAlpha`. -/
lemma markovAsymptoticQ_eq_markovAlpha (k : ℝ) (n : ℕ) :
    markovAsymptoticQ k n = markovAlpha k n := by rfl

/-- Positivity of `markovAsymptoticQ k n` when `0 < k` and `1 < n`. -/
lemma markovAsymptoticQ_pos_of_lt {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 < n) :
    0 < markovAsymptoticQ k n :=
  markovAlpha_pos_of_lt hk hn

/-- Very-sparse scaling condition (`\label{eq:scaling}`, Section II): for every `k : ℝ` and every
exponent `θ > 0`, `n * markovAsymptoticQ k n = o(n ^ θ)` as `n → ∞`. -/
theorem isLittleO_mul_markovAsymptoticQ_rpow (k : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (fun n : ℕ ↦ (n : ℝ) * markovAsymptoticQ k n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ θ) := by
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ θ) :=
    (isLittleO_log_rpow_atTop hθ).comp_tendsto tendsto_natCast_atTop_atTop
  have hconst : (fun n : ℕ ↦ (k / Real.log 2) * Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ θ) := hlog.const_mul_left (k / Real.log 2)
  refine hconst.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [markovAsymptoticQ_def, Real.logb]
  field_simp [hn0]

/-- Exact ratio between `markovStationaryQ (markovAlpha k' n) β` and `markovAsymptoticQ (k' / β) n`
for `n > 1` when `k' ≠ 0` and `0 < β`. -/
lemma markovStationaryQ_div_markovAsymptoticQ {k' β : ℝ} (hk' : k' ≠ 0) (hβ : 0 < β)
    {n : ℕ} (hn : 1 < n) :
    markovStationaryQ (markovAlpha k' n) β / markovAsymptoticQ (k' / β) n =
      β / (markovAlpha k' n + β) := by
  have hlog : Real.logb 2 (n : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [markovStationaryQ_def, markovAsymptoticQ_def, markovAlpha_def]
  field_simp

/-- The ratio `markovStationaryQ (markovAlpha k' n) β / markovAsymptoticQ (k' / β) n` converges to
`1` as `n → ∞` when `k' ≠ 0` and `0 < β`. -/
theorem tendsto_markovStationaryQ_div_markovAsymptoticQ {k' β : ℝ} (hk' : k' ≠ 0) (hβ : 0 < β) :
    Tendsto
      (fun n : ℕ ↦ markovStationaryQ (markovAlpha k' n) β / markovAsymptoticQ (k' / β) n)
      atTop (nhds 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ β / (markovAlpha k' n + β)) atTop (nhds (β / (0 + β))) :=
    tendsto_const_nhds.div ((tendsto_markovAlpha_atTop k').add tendsto_const_nhds)
      (by simpa using hβ.ne')
  rw [zero_add, div_self hβ.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact (markovStationaryQ_div_markovAsymptoticQ hk' hβ hn).symm

/-- Stationary two-state Markov infection `PMF` on `Fin n → Bool` with `false ↦ true` rate
`markovAlphaUnit k' n` and `true ↦ false` rate `β`. -/
def markovInfectionPMF (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ)) (n : ℕ) :
    PMF (Fin n → Bool) :=
  ProbabilityTheory.twoStatePrefixPMF (markovAlphaUnit k' n) β
    (ProbabilityTheory.twoStateStatPMF (markovAlphaUnit k' n) β
      (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ))
    n

/-- Definitional unfolding of `markovInfectionPMF`. -/
lemma markovInfectionPMF_def (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ)) (n : ℕ) :
    markovInfectionPMF k' β hβ n =
      ProbabilityTheory.twoStatePrefixPMF (markovAlphaUnit k' n) β
        (ProbabilityTheory.twoStateStatPMF (markovAlphaUnit k' n) β
          (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ))
        n := by rfl

/-- The measure induced by `markovInfectionPMF k' β hβ n` equals the length-`n` prefix marginal
of the stationary two-state Markov chain path law `markovChainLaw`. -/
theorem toMeasure_markovInfectionPMF (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ)) (n : ℕ) :
    (markovInfectionPMF k' β hβ n).toMeasure =
      (markovChainLaw
        (ProbabilityTheory.twoStateStatPMF (markovAlphaUnit k' n) β
          (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ)).toMeasure
        (ProbabilityTheory.twoStateKernel (markovAlphaUnit k' n) β)).map
        (fun ω (i : Fin n) ↦ ω i.1) :=
  ProbabilityTheory.toMeasure_twoStatePrefixPMF (markovAlphaUnit k' n) β _ n

end MarkovModel

/-! ### Achievable rates and minimal group testing rate -/

section AchievableRates

/-- A testing rate `τ : ℝ` is achievable if there exist test counts `T n`, test matrices
`X n : Fin (T n) → Fin n → Bool`, and decoders `g n` such that
`T n / (n * markovAsymptoticQ (k' / β) n * log₂ n) → τ` and the decoding error probability tends to
`0` as `n → ∞`. -/
def IsAchievableRate (k' : ℝ) (β : unitInterval) (τ : ℝ) : Prop :=
  ∃ (T : ℕ → ℕ)
    (X : ∀ n : ℕ, Fin (T n) → Fin n → Bool)
    (g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool)),
    Tendsto
      (fun n : ℕ ↦
        (T n : ℝ) / ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n))
      atTop (nhds τ) ∧
    ∀ hβ : 0 < (β : ℝ),
      Tendsto
        (fun n : ℕ ↦
          InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X n) (g n))
        atTop (nhds 0)

/-- Definitional unfolding of `IsAchievableRate`. -/
lemma isAchievableRate_def (k' : ℝ) (β : unitInterval) (τ : ℝ) :
    IsAchievableRate k' β τ =
      (∃ (T : ℕ → ℕ)
        (X : ∀ n : ℕ, Fin (T n) → Fin n → Bool)
        (g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool)),
        Tendsto
          (fun n : ℕ ↦
            (T n : ℝ) / ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n))
          atTop (nhds τ) ∧
        ∀ hβ : 0 < (β : ℝ),
          Tendsto
            (fun n : ℕ ↦
              InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X n) (g n))
            atTop (nhds 0)) := by rfl

/-- A testing rate `τ : ℝ` is per-item achievable if it is achieved by a sequence of per-item
(column-local) decoders `g n`. -/
def IsPerItemAchievableRate (k' : ℝ) (β : unitInterval) (τ : ℝ) : Prop :=
  ∃ (T : ℕ → ℕ)
    (X : ∀ n : ℕ, Fin (T n) → Fin n → Bool)
    (g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool)),
    (∀ n : ℕ, InformationTheory.IsPerItemDecoder (g n)) ∧
    Tendsto
      (fun n : ℕ ↦
        (T n : ℝ) / ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n))
      atTop (nhds τ) ∧
    ∀ hβ : 0 < (β : ℝ),
      Tendsto
        (fun n : ℕ ↦
          InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X n) (g n))
        atTop (nhds 0)

/-- Definitional unfolding of `IsPerItemAchievableRate`. -/
lemma isPerItemAchievableRate_def (k' : ℝ) (β : unitInterval) (τ : ℝ) :
    IsPerItemAchievableRate k' β τ =
      (∃ (T : ℕ → ℕ)
        (X : ∀ n : ℕ, Fin (T n) → Fin n → Bool)
        (g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool)),
        (∀ n : ℕ, InformationTheory.IsPerItemDecoder (g n)) ∧
        Tendsto
          (fun n : ℕ ↦
            (T n : ℝ) / ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n))
          atTop (nhds τ) ∧
        ∀ hβ : 0 < (β : ℝ),
          Tendsto
            (fun n : ℕ ↦
              InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X n) (g n))
            atTop (nhds 0)) := by rfl

/-- Every per-item achievable rate is achievable. -/
theorem IsPerItemAchievableRate.isAchievableRate {k' : ℝ} {β : unitInterval} {τ : ℝ}
    (h : IsPerItemAchievableRate k' β τ) : IsAchievableRate k' β τ :=
  let ⟨T, X, g, _, hT, herr⟩ := h
  ⟨T, X, g, hT, herr⟩

/-- Equivalence of deterministic rate achievability with randomized test-matrix ensemble
achievability when `0 < (β : ℝ)`. -/
theorem isAchievableRate_iff_random {k' : ℝ} {β : unitInterval} (hβ : 0 < (β : ℝ)) (τ : ℝ) :
    IsAchievableRate k' β τ ↔
      ∃ (T : ℕ → ℕ)
        (ν : ∀ n : ℕ, PMF (Fin (T n) → Fin n → Bool))
        (g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool)),
        Tendsto
          (fun n : ℕ ↦
            (T n : ℝ) / ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n))
          atTop (nhds τ) ∧
        Tendsto
          (fun n : ℕ ↦
            InformationTheory.randomGroupTestErrorProb (markovInfectionPMF k' β hβ n) (ν n) (g n))
          atTop (nhds 0) := by
  refine ⟨fun ⟨T, X, g, hT, herr⟩ ↦ ⟨T, fun n ↦ PMF.pure (X n), g, hT, ?_⟩,
    fun ⟨T, ν, g, hT, herr⟩ ↦ ?_⟩
  · simpa using herr hβ
  · have hex : ∀ n : ℕ, ∃ Xn : Fin (T n) → Fin n → Bool,
        InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) Xn (g n) ≤
          InformationTheory.randomGroupTestErrorProb (markovInfectionPMF k' β hβ n) (ν n) (g n) :=
      fun n ↦ InformationTheory.exists_deterministic_groupTestMatrix _ (ν n) (g n) le_rfl
    choose X hX using hex
    refine ⟨T, X, g, hT, fun hβ' ↦ ?_⟩
    have hsub : Subsingleton (0 < (β : ℝ)) := inferInstance
    rw [hsub.elim hβ' hβ]
    exact squeeze_zero
      (fun n ↦ InformationTheory.groupTestErrorProb_nonneg _ (X n) (g n)) hX herr

private lemma tendsto_div_asymptoticQ_iff_stationaryQ {k' β : ℝ} (hk' : 0 < k') (hβ : 0 < β)
    (T : ℕ → ℕ) (τ : ℝ) :
    Tendsto
        (fun n : ℕ ↦ (T n : ℝ) / ((n : ℝ) * markovAsymptoticQ (k' / β) n * Real.logb 2 n))
        atTop (nhds τ) ↔
      Tendsto
        (fun n : ℕ ↦
          (T n : ℝ) / ((n : ℝ) * markovStationaryQ (markovAlpha k' n) β * Real.logb 2 n))
        atTop (nhds τ) := by
  have hratio := tendsto_markovStationaryQ_div_markovAsymptoticQ hk'.ne' hβ
  have hinv : Tendsto
      (fun n : ℕ ↦ markovAsymptoticQ (k' / β) n / markovStationaryQ (markovAlpha k' n) β)
      atTop (nhds 1) := by
    simpa [one_div, inv_div] using hratio.inv₀ one_ne_zero
  have hnonzero : ∀ n : ℕ, 1 < n →
      (n : ℝ) ≠ 0 ∧ Real.logb 2 (n : ℝ) ≠ 0 ∧
        markovAsymptoticQ (k' / β) n ≠ 0 ∧ markovStationaryQ (markovAlpha k' n) β ≠ 0 := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog : Real.logb 2 (n : ℝ) ≠ 0 :=
      (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
    have hasym : markovAsymptoticQ (k' / β) n ≠ 0 :=
      (markovAsymptoticQ_pos_of_lt (div_pos hk' hβ) hn).ne'
    have hstat : markovStationaryQ (markovAlpha k' n) β ≠ 0 :=
      (markovStationaryQ_pos (markovAlpha_pos_of_lt hk' hn) hβ.le).ne'
    exact ⟨hn0, hlog, hasym, hstat⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hprod := h.mul hinv
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    obtain ⟨hn0, hlog, hasym, hstat⟩ := hnonzero n hn
    field_simp
  · have hprod := h.mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    obtain ⟨hn0, hlog, hasym, hstat⟩ := hnonzero n hn
    field_simp

/-- When `0 < k'` and `0 < (β : ℝ)`, rate achievability normalized by `markovAsymptoticQ` is
equivalent to rate achievability normalized by the exact stationary infection probability
`markovStationaryQ (markovAlpha k' n) β`. -/
theorem isAchievableRate_iff_stationaryQ {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (τ : ℝ) :
    IsAchievableRate k' β τ ↔
      ∃ (T : ℕ → ℕ)
        (X : ∀ n : ℕ, Fin (T n) → Fin n → Bool)
        (g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool)),
        Tendsto
          (fun n : ℕ ↦
            (T n : ℝ) / ((n : ℝ) * markovStationaryQ (markovAlpha k' n) β * Real.logb 2 n))
          atTop (nhds τ) ∧
        ∀ hβ' : 0 < (β : ℝ),
          Tendsto
            (fun n : ℕ ↦
              InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ' n) (X n) (g n))
            atTop (nhds 0) := by
  simp only [isAchievableRate_def, tendsto_div_asymptoticQ_iff_stationaryQ hk' hβ]

/-- Per-item rate achievability normalized by `markovStationaryQ (markovAlpha k' n) β`. -/
theorem isPerItemAchievableRate_iff_stationaryQ {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (τ : ℝ) :
    IsPerItemAchievableRate k' β τ ↔
      ∃ (T : ℕ → ℕ)
        (X : ∀ n : ℕ, Fin (T n) → Fin n → Bool)
        (g : ∀ n : ℕ, (Fin (T n) → Fin n → Bool) → (Fin (T n) → Bool) → (Fin n → Bool)),
        (∀ n : ℕ, InformationTheory.IsPerItemDecoder (g n)) ∧
        Tendsto
          (fun n : ℕ ↦
            (T n : ℝ) / ((n : ℝ) * markovStationaryQ (markovAlpha k' n) β * Real.logb 2 n))
          atTop (nhds τ) ∧
        ∀ hβ' : 0 < (β : ℝ),
          Tendsto
            (fun n : ℕ ↦
              InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ' n) (X n) (g n))
            atTop (nhds 0) := by
  simp only [isPerItemAchievableRate_def, tendsto_div_asymptoticQ_iff_stationaryQ hk' hβ]

/-- Every achievable rate is nonnegative when `0 ≤ k'` and `0 < (β : ℝ)`. -/
lemma isAchievableRate_nonneg {k' : ℝ} (hk' : 0 ≤ k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {τ : ℝ} (hτ : IsAchievableRate k' β τ) : 0 ≤ τ := by
  obtain ⟨T, _, _, hT, _⟩ := hτ
  refine ge_of_tendsto hT (Eventually.of_forall fun n ↦ ?_)
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hq : 0 ≤ markovAsymptoticQ (k' / (β : ℝ)) n :=
    markovAlpha_nonneg (div_nonneg hk' hβ.le) n
  positivity

/-- The set of achievable rates is bounded below by `0` when `0 ≤ k'` and `0 < (β : ℝ)`. -/
lemma bddBelow_isAchievableRate {k' : ℝ} (hk' : 0 ≤ k') {β : unitInterval} (hβ : 0 < (β : ℝ)) :
    BddBelow {τ : ℝ | IsAchievableRate k' β τ} :=
  ⟨0, fun _ hτ ↦ isAchievableRate_nonneg hk' hβ hτ⟩

/-- The set of per-item achievable rates is bounded below by `0` when `0 ≤ k'` and `0 < (β : ℝ)`.
-/
lemma bddBelow_isPerItemAchievableRate {k' : ℝ} (hk' : 0 ≤ k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) :
    BddBelow {τ : ℝ | IsPerItemAchievableRate k' β τ} :=
  ⟨0, fun _ hτ ↦ isAchievableRate_nonneg hk' hβ hτ.isAchievableRate⟩

/-- Minimal group testing rate `\tau^* = \inf \{\tau : \text{IsAchievableRate } k'\,\beta\,\tau\}`.
-/
def minGroupTestingRate (k' : ℝ) (β : unitInterval) : ℝ :=
  sInf {τ : ℝ | IsAchievableRate k' β τ}

/-- Definitional unfolding of `minGroupTestingRate`. -/
lemma minGroupTestingRate_def (k' : ℝ) (β : unitInterval) :
    minGroupTestingRate k' β = sInf {τ : ℝ | IsAchievableRate k' β τ} := by rfl

/-- Minimal per-item group testing rate
`\inf \{\tau : \text{IsPerItemAchievableRate } k'\,\beta\,\tau\}`. -/
def minPerItemGroupTestingRate (k' : ℝ) (β : unitInterval) : ℝ :=
  sInf {τ : ℝ | IsPerItemAchievableRate k' β τ}

/-- Definitional unfolding of `minPerItemGroupTestingRate`. -/
lemma minPerItemGroupTestingRate_def (k' : ℝ) (β : unitInterval) :
    minPerItemGroupTestingRate k' β = sInf {τ : ℝ | IsPerItemAchievableRate k' β τ} := by rfl

/-- Any achievable rate `τ` upper-bounds `minGroupTestingRate k' β` when `0 ≤ k'` and
`0 < (β : ℝ)`. -/
theorem minGroupTestingRate_le {k' : ℝ} (hk' : 0 ≤ k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {τ : ℝ} (hτ : IsAchievableRate k' β τ) : minGroupTestingRate k' β ≤ τ :=
  csInf_le (bddBelow_isAchievableRate hk' hβ) hτ

/-- Any per-item achievable rate `τ` upper-bounds `minPerItemGroupTestingRate k' β` when `0 ≤ k'`
and `0 < (β : ℝ)`. -/
theorem minPerItemGroupTestingRate_le {k' : ℝ} (hk' : 0 ≤ k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {τ : ℝ} (hτ : IsPerItemAchievableRate k' β τ) :
    minPerItemGroupTestingRate k' β ≤ τ :=
  csInf_le (bddBelow_isPerItemAchievableRate hk' hβ) hτ

/-- `minGroupTestingRate k' β ≤ minPerItemGroupTestingRate k' β` whenever the per-item achievable
rate set is nonempty. -/
theorem minGroupTestingRate_le_minPerItemGroupTestingRate {k' : ℝ} (hk' : 0 ≤ k')
    {β : unitInterval} (hβ : 0 < (β : ℝ))
    (hne : {τ : ℝ | IsPerItemAchievableRate k' β τ}.Nonempty) :
    minGroupTestingRate k' β ≤ minPerItemGroupTestingRate k' β :=
  csInf_le_csInf (bddBelow_isAchievableRate hk' hβ) hne fun _ hτ ↦ hτ.isAchievableRate

end AchievableRates

/-! ### Two-stage block-item testing scheme -/

section TwoStageScheme

/-- Stationary probability `\tilde{q} = 1 - (1 - q)(1 - \alpha)^{C - 1}` that a contiguous
block of `C` items contains at least one infected item. -/
def blockInfectionProb (q α : ℝ) (C : ℕ) : ℝ := 1 - (1 - q) * (1 - α) ^ (C - 1)

/-- Definitional unfolding of `blockInfectionProb`. -/
lemma blockInfectionProb_def (q α : ℝ) (C : ℕ) :
    blockInfectionProb q α C = 1 - (1 - q) * (1 - α) ^ (C - 1) := by rfl

/-- For unit block size `C = 1`, `blockInfectionProb q α 1 = q`. -/
@[simp]
lemma blockInfectionProb_one (q α : ℝ) : blockInfectionProb q α 1 = q := by
  simp [blockInfectionProb]

/-- Successor formula `blockInfectionProb q α (C + 1) = 1 - (1 - q) * (1 - α) ^ C`. -/
lemma blockInfectionProb_succ (q α : ℝ) (C : ℕ) :
    blockInfectionProb q α (C + 1) = 1 - (1 - q) * (1 - α) ^ C := by rfl

/-- Nonnegativity of `blockInfectionProb q α C` when `0 ≤ q`, `0 ≤ α`, and `α ≤ 1`. -/
lemma blockInfectionProb_nonneg {q α : ℝ} (hq : 0 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (C : ℕ) :
    0 ≤ blockInfectionProb q α C := by
  rw [blockInfectionProb_def, sub_nonneg]
  have hpow0 : 0 ≤ (1 - α) ^ (C - 1) := pow_nonneg (sub_nonneg.2 hα1) _
  have hpow1 : (1 - α) ^ (C - 1) ≤ 1 := pow_le_one₀ (sub_nonneg.2 hα1) (by linarith)
  rcases le_total q 1 with hq1 | hq1
  · exact (mul_le_of_le_one_left hpow0 (by linarith)).trans hpow1
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow0).trans zero_le_one

/-- Upper bound `blockInfectionProb q α C ≤ 1` when `q ≤ 1` and `α ≤ 1`. -/
lemma blockInfectionProb_le_one {q α : ℝ} (hq : q ≤ 1) (hα : α ≤ 1) (C : ℕ) :
    blockInfectionProb q α C ≤ 1 := by
  rw [blockInfectionProb_def, sub_le_self_iff]
  exact mul_nonneg (sub_nonneg.2 hq) (pow_nonneg (sub_nonneg.2 hα) _)

/-- Strict positivity `0 < blockInfectionProb q α C` when `0 ≤ q < 1`, `0 ≤ α ≤ 1`, and
either `0 < q` or (`1 < C` and `0 < α`). -/
lemma blockInfectionProb_pos {q α : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {C : ℕ} (hpos : 0 < q ∨ (1 < C ∧ 0 < α)) :
    0 < blockInfectionProb q α C := by
  rw [blockInfectionProb_def, sub_pos]
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
  rcases hpos with hq_pos | ⟨hC1, hα_pos⟩
  · have hpow : (1 - α) ^ (C - 1) ≤ 1 := pow_le_one₀ h1α (by linarith)
    nlinarith
  · have hpow_lt : (1 - α) ^ (C - 1) < 1 :=
      pow_lt_one₀ h1α (sub_lt_self 1 hα_pos) (by omega)
    nlinarith

/-- Strict upper bound `blockInfectionProb q α C < 1` when `q < 1` and `α < 1`. -/
lemma blockInfectionProb_lt_one {q α : ℝ} (hq : q < 1) (hα : α < 1) (C : ℕ) :
    blockInfectionProb q α C < 1 := by
  rw [blockInfectionProb_def, sub_lt_self_iff]
  exact mul_pos (sub_pos.2 hq) (pow_pos (sub_pos.2 hα) _)

/-- Indicator `V_ℓ ∈ Bool` of whether block `ℓ : Fin m` of size `C` contains at least one infected
item in `u : Fin (m * C) → Bool`. -/
def isBlockInfected (m C : ℕ) (u : Fin (m * C) → Bool) (ℓ : Fin m) : Bool :=
  decide (∃ r : Fin C, u ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩ = true)

/-- Definitional unfolding of `isBlockInfected`. -/
lemma isBlockInfected_def (m C : ℕ) (u : Fin (m * C) → Bool) (ℓ : Fin m) :
    isBlockInfected m C u ℓ =
      decide (∃ r : Fin C, u ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩ = true) := by rfl

/-- `isBlockInfected m C u ℓ = true` iff some offset `r : Fin C` in block `ℓ` is infected. -/
@[simp, grind =]
lemma isBlockInfected_eq_true_iff (m C : ℕ) (u : Fin (m * C) → Bool) (ℓ : Fin m) :
    isBlockInfected m C u ℓ = true ↔
      ∃ r : Fin C, u ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩ = true := by
  rw [isBlockInfected_def, decide_eq_true_iff]

/-- `isBlockInfected m C u ℓ = false` iff every offset `r : Fin C` in block `ℓ` is uninfected. -/
@[simp, grind =]
lemma isBlockInfected_eq_false_iff (m C : ℕ) (u : Fin (m * C) → Bool) (ℓ : Fin m) :
    isBlockInfected m C u ℓ = false ↔
      ∀ r : Fin C, u ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩ = false := by
  simp [isBlockInfected_def]

/-- Exact stationary block infection probability: for `0 < C` and any block
`ℓ : Fin m`, the probability under `twoStatePrefixPMF α β (twoStateStatPMF α β h) (m * C)` that
block `ℓ` is infected equals `blockInfectionProb (twoStateStatProb α β) α C`. -/
theorem prob_isBlockInfected_twoStatePrefixPMF (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) {m C : ℕ} (hC : 0 < C) (ℓ : Fin m) :
    ((ProbabilityTheory.twoStatePrefixPMF α β
        (ProbabilityTheory.twoStateStatPMF α β h) (m * C)).toMeasure).real
      {u : Fin (m * C) → Bool | isBlockInfected m C u ℓ = true} =
      blockInfectionProb (ProbabilityTheory.twoStateStatProb α β) (α : ℝ) C := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hC.ne'
  set P := markovChainLaw (ProbabilityTheory.twoStateStatPMF α β h).toMeasure
    (ProbabilityTheory.twoStateKernel α β)
  have hmp : MeasurePreserving ((shift Bool)^[ℓ.1 * (c + 1)]) P P :=
    (ProbabilityTheory.measurePreserving_shift_twoStateMarkov α β h).iterate (ℓ.1 * (c + 1))
  let projN : (ℕ → Bool) → (Fin (m * (c + 1)) → Bool) := fun ω i ↦ ω i.1
  let projC : (ℕ → Bool) → (Fin (c + 1) → Bool) := fun ω r ↦ ω r.1
  have hprojN : Measurable projN := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  have hprojC : Measurable projC := measurable_pi_iff.2 fun r ↦ measurable_pi_apply r.1
  let E : Set (Fin (m * (c + 1)) → Bool) := {u | isBlockInfected m (c + 1) u ℓ = false}
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hpre : projN ⁻¹' E = (shift Bool)^[ℓ.1 * (c + 1)] ⁻¹' (projC ⁻¹' {fun _ ↦ false}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, isBlockInfected_eq_false_iff,
      Set.mem_singleton_iff, funext_iff, projN, projC, shift_iterate_apply]
    exact forall_congr' fun r ↦ by rw [Nat.add_comm]
  have hfalse : ((ProbabilityTheory.twoStatePrefixPMF α β
        (ProbabilityTheory.twoStateStatPMF α β h) (m * (c + 1))).toMeasure).real E =
      (1 - ProbabilityTheory.twoStateStatProb α β) * (1 - (α : ℝ)) ^ c := by
    rw [ProbabilityTheory.toMeasure_twoStatePrefixPMF, Measure.real,
      Measure.map_apply hprojN hE, hpre,
      hmp.measure_preimage (hprojC (measurableSet_singleton _)).nullMeasurableSet,
      ← Measure.map_apply hprojC (measurableSet_singleton _),
      ← ProbabilityTheory.toMeasure_twoStatePrefixPMF,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ProbabilityTheory.twoStatePrefixPMF_succ]
    simp [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.2 (ProbabilityTheory.twoStateStatProb_le_one α.2.1 β.2.1)),
      ENNReal.toReal_ofReal (sub_nonneg.2 α.2.2)]
  have hcompl : {u : Fin (m * (c + 1)) → Bool | isBlockInfected m (c + 1) u ℓ = true} = Eᶜ := by
    ext u; simp [E]
  have hadd := measureReal_add_measureReal_compl
    (μ := (ProbabilityTheory.twoStatePrefixPMF α β
      (ProbabilityTheory.twoStateStatPMF α β h) (m * (c + 1))).toMeasure) hE
  rw [probReal_univ] at hadd
  rw [hcompl, blockInfectionProb_succ]
  linarith

/-- Combine coarse block indicators `w : Fin m → Bool` and fine item indicators
`z : Fin (m * C) → Bool` into a single test row `X_j = w_{⌊j / C⌋} ∧ z_j`. -/
def combineBlockItem (m C : ℕ) (hC : 0 < C) (w : Fin m → Bool) (z : Fin (m * C) → Bool) :
    Fin (m * C) → Bool :=
  fun j ↦ w ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩ && z j

/-- Definitional unfolding of `combineBlockItem`. -/
lemma combineBlockItem_def (m C : ℕ) (hC : 0 < C) (w : Fin m → Bool)
    (z : Fin (m * C) → Bool) :
    combineBlockItem m C hC w z =
      fun j ↦ w ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩ && z j := by rfl

/-- Pointwise evaluation of `combineBlockItem`. -/
@[simp, grind =]
lemma combineBlockItem_apply (m C : ℕ) (hC : 0 < C) (w : Fin m → Bool)
    (z : Fin (m * C) → Bool) (j : Fin (m * C)) :
    combineBlockItem m C hC w z j =
      (w ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩ && z j) := by rfl

/-- Block-coordinate evaluation of `combineBlockItem` at block `ℓ : Fin m` and offset
`r : Fin C`. -/
lemma combineBlockItem_block_index (m C : ℕ) (hC : 0 < C) (w : Fin m → Bool)
    (z : Fin (m * C) → Bool) (ℓ : Fin m) (r : Fin C) :
    combineBlockItem m C hC w z ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩ =
      (w ℓ && z ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩) := by
  have hidx : (⟨(ℓ.1 * C + r.1) / C,
      (Nat.div_lt_iff_lt_mul hC).mpr (by nlinarith [ℓ.2, r.2])⟩ : Fin m) = ℓ := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm ℓ.1 C, Nat.mul_add_div hC, Nat.div_eq_of_lt r.2, add_zero]
  rw [combineBlockItem_apply, hidx]

/-- Single-row `PMF` of the two-stage block-item randomized test design with `m` blocks of size
`C`, coarse block selection probability `p₁`, and fine item selection probability `p₂`. -/
def twoStageRowPMF (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval) :
    PMF (Fin (m * C) → Bool) :=
  (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).bind fun w ↦
    (PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).map fun z ↦
      combineBlockItem m C hC w z

/-- Definitional unfolding of `twoStageRowPMF`. -/
lemma twoStageRowPMF_def (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval) :
    twoStageRowPMF m C hC p₁ p₂ =
      (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).bind fun w ↦
        (PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).map fun z ↦
          combineBlockItem m C hC w z := by rfl

/-- Test-matrix `PMF` on `Fin T → Fin (m * C) → Bool` with `T` i.i.d. rows distributed according
to `twoStageRowPMF m C hC p₁ p₂`. -/
def twoStageMatrixPMF (m C T : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval) :
    PMF (Fin T → Fin (m * C) → Bool) :=
  PMF.iidPMF T (twoStageRowPMF m C hC p₁ p₂)

/-- Definitional unfolding of `twoStageMatrixPMF`. -/
lemma twoStageMatrixPMF_def (m C T : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval) :
    twoStageMatrixPMF m C T hC p₁ p₂ =
      PMF.iidPMF T (twoStageRowPMF m C hC p₁ p₂) := by rfl

/-- Product formula for the probability mass of a test matrix `X` under `twoStageMatrixPMF`. -/
theorem twoStageMatrixPMF_apply (m C T : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval)
    (X : Fin T → Fin (m * C) → Bool) :
    twoStageMatrixPMF m C T hC p₁ p₂ X =
      ∏ t : Fin T, twoStageRowPMF m C hC p₁ p₂ (X t) :=
  PMF.iidPMF_apply T (twoStageRowPMF m C hC p₁ p₂) X

/-- Single-coordinate marginal of `twoStageRowPMF m C hC p₁ p₂` is `Bernoulli(p₁ * p₂)`. -/
theorem map_eval_twoStageRowPMF (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval)
    (j : Fin (m * C)) :
    (twoStageRowPMF m C hC p₁ p₂).map (fun row ↦ row j) =
      ProbabilityTheory.boolPMF
        ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
          (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩ := by
  let ℓ : Fin m := ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩
  rw [twoStageRowPMF_def, PMF.map_bind]
  have hinner : ∀ w : Fin m → Bool,
      ((PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).map
        (combineBlockItem m C hC w)).map (fun row ↦ row j) =
      (ProbabilityTheory.boolPMF p₂).map (fun b₂ ↦ w ℓ && b₂) := fun w ↦ by
    rw [PMF.map_comp]
    have hcomp : ((fun row : Fin (m * C) → Bool ↦ row j) ∘ combineBlockItem m C hC w) =
        (fun b₂ : Bool ↦ w ℓ && b₂) ∘ (fun z : Fin (m * C) → Bool ↦ z j) := by rfl
    rw [hcomp, ← PMF.map_comp, PMF.map_eval_iidPMF]
  simp_rw [hinner]
  have houter : ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).bind fun w : Fin m → Bool ↦
      (ProbabilityTheory.boolPMF p₂).map (fun b₂ ↦ w ℓ && b₂)) =
      (ProbabilityTheory.boolPMF p₁).bind fun b₁ : Bool ↦
        (ProbabilityTheory.boolPMF p₂).map (fun b₂ ↦ b₁ && b₂) := by
    conv_rhs => rw [← PMF.map_eval_iidPMF (ProbabilityTheory.boolPMF p₁) ℓ, PMF.bind_map]
    rfl
  rw [houter]
  ext b
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases b
  · simp only [ProbabilityTheory.boolPMF_false, ProbabilityTheory.boolPMF_true, PMF.map_apply,
      tsum_fintype, Fintype.sum_bool, Bool.true_and, Bool.false_and, ↓reduceIte,
      Bool.false_eq_true, zero_add]
    rw [← ENNReal.ofReal_add p₂.2.1 (sub_nonneg.2 p₂.2.2), add_sub_cancel, ENNReal.ofReal_one,
      mul_one, ← ENNReal.ofReal_mul p₁.2.1,
      ← ENNReal.ofReal_add (mul_nonneg p₁.2.1 (sub_nonneg.2 p₂.2.2)) (sub_nonneg.2 p₁.2.2)]
    congr 1
    ring
  · simp only [ProbabilityTheory.boolPMF_false, ProbabilityTheory.boolPMF_true, PMF.map_apply,
      tsum_fintype, Fintype.sum_bool, Bool.true_and, Bool.false_and,
      Bool.true_eq_false, ↓reduceIte, add_zero, mul_zero]
    rw [← ENNReal.ofReal_mul p₁.2.1]

/-- Column marginal of `twoStageMatrixPMF m C T hC p₁ p₂` at item `j : Fin (m * C)` is
`PMF.iidPMF T (boolPMF (p₁ * p₂))`. -/
theorem map_col_twoStageMatrixPMF (m C T : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval)
    (j : Fin (m * C)) :
    (twoStageMatrixPMF m C T hC p₁ p₂).map (fun X t ↦ X t j) =
      PMF.iidPMF T (ProbabilityTheory.boolPMF
        ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
          (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩) := by
  rw [twoStageMatrixPMF_def, ← map_eval_twoStageRowPMF m C hC p₁ p₂ j]
  induction T with
  | zero =>
    rw [PMF.iidPMF_zero, PMF.iidPMF_zero, PMF.pure_map]
    congr 1; ext t; exact t.elim0
  | succ T ih =>
    rw [PMF.iidPMF_succ, PMF.iidPMF_succ, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun r ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    congr 1; funext X; ext t
    cases t using Fin.cases <;> rfl

/-- Two-stage per-item decoder: first applies COMP initial screening `compScreen X y i`
(`\tilde{u}_i = 1` iff no test containing `i` returned `false`), and then checks whether the
total number of tests containing item `i` (`itemTestCount X i`) meets the threshold
`(p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ)`. -/
def twoStageDecoder (p₁ p₂ : unitInterval) (ε : ℝ) {T n : ℕ}
    (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) : Bool :=
  InformationTheory.compScreen X y i &&
    decide ((p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
      (InformationTheory.itemTestCount X i : ℝ))

/-- Definitional unfolding of `twoStageDecoder`. -/
lemma twoStageDecoder_def (p₁ p₂ : unitInterval) (ε : ℝ) {T n : ℕ}
    (X : Fin T → Fin n → Bool) (y : Fin T → Bool) :
    twoStageDecoder p₁ p₂ ε X y = fun i ↦
      InformationTheory.compScreen X y i &&
        decide ((p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
          (InformationTheory.itemTestCount X i : ℝ)) := by rfl

/-- Pointwise evaluation of `twoStageDecoder`. -/
lemma twoStageDecoder_apply (p₁ p₂ : unitInterval) (ε : ℝ) {T n : ℕ}
    (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) :
    twoStageDecoder p₁ p₂ ε X y i =
      (InformationTheory.compScreen X y i &&
        decide ((p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
          (InformationTheory.itemTestCount X i : ℝ))) := by rfl

/-- Characterization of `twoStageDecoder p₁ p₂ ε X y i = true`: item `i` passes COMP screening
and participates in at least `p₁ * p₂ * (1 - ε) * T` tests. -/
@[simp, grind =]
theorem twoStageDecoder_eq_true_iff (p₁ p₂ : unitInterval) (ε : ℝ) {T n : ℕ}
    (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) :
    twoStageDecoder p₁ p₂ ε X y i = true ↔
      InformationTheory.compScreen X y i = true ∧
        (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
          (InformationTheory.itemTestCount X i : ℝ) := by
  simp only [twoStageDecoder_apply, Bool.and_eq_true, decide_eq_true_eq]

/-- Characterization of `twoStageDecoder p₁ p₂ ε X y i = false`. -/
@[simp, grind =]
theorem twoStageDecoder_eq_false_iff (p₁ p₂ : unitInterval) (ε : ℝ) {T n : ℕ}
    (X : Fin T → Fin n → Bool) (y : Fin T → Bool) (i : Fin n) :
    twoStageDecoder p₁ p₂ ε X y i = false ↔
      InformationTheory.compScreen X y i = false ∨
        (InformationTheory.itemTestCount X i : ℝ) <
          (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) := by
  simp only [twoStageDecoder_apply, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]

/-- `twoStageDecoder p₁ p₂ ε` is a per-item (column-local) decoder. -/
theorem isPerItemDecoder_twoStageDecoder (p₁ p₂ : unitInterval) (ε : ℝ) {T n : ℕ} :
    InformationTheory.IsPerItemDecoder (twoStageDecoder p₁ p₂ ε (T := T) (n := n)) := by
  rw [InformationTheory.isPerItemDecoder_iff]
  intro X₁ X₂ y i hX
  have hcomp : InformationTheory.compScreen X₁ y i = InformationTheory.compScreen X₂ y i :=
    (InformationTheory.isPerItemDecoder_iff.mp InformationTheory.isPerItemDecoder_compScreen)
      X₁ X₂ y i hX
  have hcnt : InformationTheory.itemTestCount X₁ i = InformationTheory.itemTestCount X₂ i := by
    simp only [InformationTheory.itemTestCount_def]
    congr 2
    ext t
    simp [hX t]
  simp only [twoStageDecoder_apply, hcomp, hcnt]

/-- On noiseless pooled outcomes `groupTestOutcome X u`, an infected item `i` (`u i = true`)
always passes COMP screening, so `twoStageDecoder` decodes `i` as `true` iff `itemTestCount X i`
meets the threshold `p₁ * p₂ * (1 - ε) * T`. -/
theorem twoStageDecoder_groupTestOutcome_of_infected_iff (p₁ p₂ : unitInterval) (ε : ℝ)
    {T n : ℕ} (X : Fin T → Fin n → Bool) (u : Fin n → Bool) {i : Fin n} (hu : u i = true) :
    twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = true ↔
      (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
        (InformationTheory.itemTestCount X i : ℝ) := by
  rw [twoStageDecoder_eq_true_iff,
    InformationTheory.compScreen_groupTestOutcome_of_infected X u hu]
  simp

end TwoStageScheme

/-! ### Joint intended-domain non-vacuity witnesses -/

section Witnesses

/-- Joint intended-domain non-vacuity witness for the Markovian group testing model:
with `k' = 1`, `β = 1 / 2`, `C = 4`, and `n = 16`, we have `α_n = 1 / 4 ∈ (0, 1)`,
`(markovAlphaUnit k' n : ℝ) = α_n`, stationary infection probability `q_n = 1 / 3 ∈ (0, 1)`,
block infection probability `\tilde{q} = 23 / 32 ∈ (0, 1)`, and `markovInfectionPMF k' β hβ n`
is the prefix marginal of the stationary invariant two-state Markov chain law. -/
theorem exists_nontrivial_markovGroupTesting_setup :
    ∃ (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ)) (C n : ℕ),
      0 < k' ∧ 1 < C ∧ C < n ∧ C ∣ n ∧
      0 < markovAlpha k' n ∧ markovAlpha k' n < 1 ∧
      (markovAlphaUnit k' n : ℝ) = markovAlpha k' n ∧
      0 < markovStationaryQ (markovAlpha k' n) β ∧
      markovStationaryQ (markovAlpha k' n) β < 1 ∧
      0 < blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C ∧
      blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C < 1 ∧
      (ProbabilityTheory.twoStateKernel (markovAlphaUnit k' n) β).Invariant
        (ProbabilityTheory.twoStateStatPMF (markovAlphaUnit k' n) β
          (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ)).toMeasure ∧
      (markovInfectionPMF k' β hβ n).toMeasure =
        (markovChainLaw
          (ProbabilityTheory.twoStateStatPMF (markovAlphaUnit k' n) β
            (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ)).toMeasure
          (ProbabilityTheory.twoStateKernel (markovAlphaUnit k' n) β)).map
          (fun ω (i : Fin n) ↦ ω i.1) := by
  let k' : ℝ := 1
  let β : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hβ : 0 < (β : ℝ) := by norm_num [β]
  let C : ℕ := 4
  let n : ℕ := 16
  have hlog : Real.logb 2 (n : ℝ) = 4 := by
    rw [show (n : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num [n], Real.logb_pow]
    simp
  have hα : markovAlpha k' n = 1 / 4 := by
    rw [markovAlpha_def, hlog]
    norm_num [k', n]
  have hα_unit : (markovAlphaUnit k' n : ℝ) = 1 / 4 := by
    rw [coe_markovAlphaUnit_eq_of_bounds (by rw [hα]; norm_num) (by rw [hα]; norm_num), hα]
  have hq : markovStationaryQ (markovAlpha k' n) β = 1 / 3 := by
    rw [markovStationaryQ_def, hα]
    norm_num [β]
  have hqc : blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C =
      23 / 32 := by
    rw [blockInfectionProb_def, hq, hα]
    norm_num [C]
  refine ⟨k', β, hβ, C, n, by norm_num [k'], by norm_num [C], by norm_num [C, n],
    by norm_num [C, n], by rw [hα]; norm_num, by rw [hα]; norm_num,
    by rw [hα_unit, hα], by rw [hq]; norm_num, by rw [hq]; norm_num,
    by rw [hqc]; norm_num, by rw [hqc]; norm_num,
    ProbabilityTheory.invariant_twoStateKernel (markovAlphaUnit k' n) β
      (add_pos_of_nonneg_of_pos (markovAlphaUnit k' n).2.1 hβ),
    toMeasure_markovInfectionPMF k' β hβ n⟩

/-- Non-vacuity witness for the two-stage block-item decoder: with `m = 4` blocks of size `C = 4`
(`n = 16` items) and `T = 4` block-indicator tests, `twoStageDecoder` is a per-item decoder
distinguishing an infected item from an uninfected item. -/
theorem exists_nontrivial_twoStageDecoder_witness :
    ∃ (p₁ p₂ : unitInterval) (ε : ℝ) (T m C : ℕ) (hm : 0 < m) (hC : 0 < C),
      0 < (p₁ : ℝ) ∧ (p₁ : ℝ) < 1 ∧ 0 < (p₂ : ℝ) ∧ (p₂ : ℝ) < 1 ∧ 0 < ε ∧ ε < 1 ∧
      InformationTheory.IsPerItemDecoder (twoStageDecoder p₁ p₂ ε (T := T) (n := m * C)) ∧
      ∃ (X : Fin T → Fin (m * C) → Bool) (u : Fin (m * C) → Bool),
        u ⟨0, Nat.mul_pos hm hC⟩ = true ∧
        u ⟨m * C - 1, Nat.sub_lt (Nat.mul_pos hm hC) Nat.one_pos⟩ = false ∧
        twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u)
          ⟨0, Nat.mul_pos hm hC⟩ = true ∧
        twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u)
          ⟨m * C - 1, Nat.sub_lt (Nat.mul_pos hm hC) Nat.one_pos⟩ = false := by
  let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ε : ℝ := 1 / 2
  have hm : (0 : ℕ) < 4 := by decide
  have hC : (0 : ℕ) < 4 := by decide
  let w : Fin 4 → Fin 4 → Bool := fun t ℓ ↦ decide (t.1 = ℓ.1)
  let z : Fin (4 * 4) → Bool := fun _ ↦ true
  let X : Fin 4 → Fin (4 * 4) → Bool := fun t ↦ combineBlockItem 4 4 hC (w t) z
  let u : Fin (4 * 4) → Bool := fun j ↦ decide (j.1 < 4)
  have hu0 : u ⟨0, Nat.mul_pos hm hC⟩ = true := by rfl
  have hu15 : u ⟨4 * 4 - 1, Nat.sub_lt (Nat.mul_pos hm hC) Nat.one_pos⟩ = false := by rfl
  have hcnt0 : InformationTheory.itemTestCount X ⟨0, Nat.mul_pos hm hC⟩ = 1 := by
    rw [InformationTheory.itemTestCount_def, Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ 0, by simp [X, w, z]⟩, fun t ht ↦ ?_⟩⟩
    have ht' : decide (t.1 = 0) = true := by
      simpa [X, w, z] using (Finset.mem_filter.mp ht).2
    exact Fin.ext (of_decide_eq_true ht')
  have hcomp15 : InformationTheory.compScreen X (InformationTheory.groupTestOutcome X u)
      ⟨4 * 4 - 1, Nat.sub_lt (Nat.mul_pos hm hC) Nat.one_pos⟩ = false := by
    rw [InformationTheory.compScreen_eq_false_iff]
    refine ⟨3, by simp [X, w, z], ?_⟩
    rw [InformationTheory.groupTestOutcome_eq_false_iff]
    intro j hj
    have hj4 : j.1 < 4 := of_decide_eq_true hj
    have hdiv : j.1 / 4 = 0 := Nat.div_eq_of_lt hj4
    simp [X, w, z, hdiv]
  refine ⟨p₁, p₂, ε, 4, 4, 4, hm, hC, by norm_num [p₁], by norm_num [p₁], by norm_num [p₂],
    by norm_num [p₂], by norm_num [ε], by norm_num [ε],
    isPerItemDecoder_twoStageDecoder p₁ p₂ ε, X, u, hu0, hu15, ?_, ?_⟩
  · rw [twoStageDecoder_groupTestOutcome_of_infected_iff p₁ p₂ ε X u hu0, hcnt0]
    norm_num [p₁, p₂, ε]
  · rw [twoStageDecoder_eq_false_iff]
    exact Or.inl hcomp15

end Witnesses

end Papers.arxiv_2501_12588

end
