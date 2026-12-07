module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2511_12093.MarketModel

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Numerical Non-Concave Utility Example

Formalizes Example `\ref{numex}` and Figure `\ref{numfig}` from Section 2 of Lóránt Nagy and
Miklós Rásonyi, *"On the utility problem in a market where price impact is transient"*
(`arXiv:2511.12093v2`).

## Main declarations

* `Papers.arxiv_2511_12093.logistic`, `Papers.arxiv_2511_12093.numexUtility`,
  `Papers.arxiv_2511_12093.continuous_numexUtility`,
  `Papers.arxiv_2511_12093.strictMono_numexUtility`,
  `Papers.arxiv_2511_12093.tendsto_numexUtility_atBot`,
  `Papers.arxiv_2511_12093.bddAbove_range_numexUtility`,
  `Papers.arxiv_2511_12093.not_concaveOn_numexUtility`: the shifted logistic utility function
  $u(x) = x$ for $x \le 0$ and $u(x) = (\sigma(x - 5) - \sigma(-5)) / (1 - \sigma(-5))$ for
  $x > 0$, satisfying all regularity and growth assumptions while failing concavity.
* `Papers.arxiv_2511_12093.numexMeasure`, `Papers.arxiv_2511_12093.numexFiltration`,
  `Papers.arxiv_2511_12093.numexMarket`,
  `Papers.arxiv_2511_12093.hasDepthLowerBound_numexMarket`,
  `Papers.arxiv_2511_12093.isAdmissibleUtility_numexMarket`: four-period transient-impact market
  with independent $\mathrm{Bernoulli}(0.77)$ price steps $\varepsilon_t \in \{-1, 1\}$, constant
  resilience $r_t = 0.01$, depth vector $(10, 10, 15, 5)$, and $\zeta_0 = B = P_0 = 0$.
* `Papers.arxiv_2511_12093.numexGrid`, `Papers.arxiv_2511_12093.numexGridValue₀`,
  `Papers.arxiv_2511_12093.numexTestStrategy`,
  `Papers.arxiv_2511_12093.numexUtility_le_numexGridValue₀`,
  `Papers.arxiv_2511_12093.numexUtility_four_lt_numexGridValue₀_four`: backward dynamic
  programming value function on an equidistant grid on $[-4, 4]$ and an explicit liquidating
  strategy witnessing strictly positive expected cash and strictly higher expected utility than
  inaction.

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 2:
* `\label{numex}` (lines 382–414): `logistic`, `numexUtility`, `not_concaveOn_numexUtility`,
  `numexMeasure`, `numexFiltration`, `numexStep`, `numexPrice`, `numexResilience`, `numexDepth`,
  `numexMarket`, `hasDepthLowerBound_numexMarket`, `isAdmissibleUtility_numexMarket`, `numexGrid`,
  `numexDP3`, `numexDP2`, `numexDP1`, `numexGridValue₀`.
* `\label{numfig}` (lines 417–427): `numexUtility_le_numexGridValue₀`,
  `monotone_numexGridValue₀`, `numexGridValue₀_lt_one`, `numexTestStrategy`,
  `integral_cashAccount_numexTestStrategy_gt_one`, `numexUtility_four_lt_numexGridValue₀_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Logistic Sigmoid and Non-Concave Utility Function -/

section UtilityDefinition

/-- Standard logistic sigmoid function $\sigma(x) = 1 / (1 + e^{-x})$. -/
noncomputable def logistic (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

/-- Definitional unfolding of `logistic`. -/
theorem logistic_def : logistic = fun x ↦ 1 / (1 + Real.exp (-x)) := by
  rfl

/-- Pointwise evaluation of `logistic`. -/
theorem logistic_apply (x : ℝ) : logistic x = 1 / (1 + Real.exp (-x)) := by
  rfl

/-- The logistic sigmoid is strictly positive everywhere. -/
theorem logistic_pos (x : ℝ) : 0 < logistic x := by
  rw [logistic_apply]
  positivity

/-- The logistic sigmoid is strictly less than `1` everywhere. -/
theorem logistic_lt_one (x : ℝ) : logistic x < 1 := by
  rw [logistic_apply]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  rw [div_lt_one (by linarith)]
  linarith

/-- Symmetry identity $\sigma(-x) + \sigma(x) = 1$. -/
theorem logistic_neg_add_logistic (x : ℝ) : logistic (-x) + logistic x = 1 := by
  rw [logistic_apply, logistic_apply, neg_neg, Real.exp_neg]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  field_simp
  ring

/-- The logistic sigmoid is strictly increasing on `ℝ`. -/
theorem strictMono_logistic : StrictMono logistic := by
  intro a b hab
  rw [logistic_apply, logistic_apply]
  have ha : 0 < 1 + Real.exp (-a) := by positivity
  have hb : 0 < 1 + Real.exp (-b) := by positivity
  refine one_div_lt_one_div_of_lt hb ?_
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]

/-- The logistic sigmoid is continuous on `ℝ`. -/
theorem continuous_logistic : Continuous logistic := by
  rw [logistic_def]
  refine continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg)) ?_
  intro x
  positivity

/-- Shifted and normalized logistic utility function `u(x)` from Example `\ref{numex}`:
`u(x) = x` for `x ≤ 0` and `u(x) = (σ(x - 5) - σ(-5)) / (1 - σ(-5))` for `x > 0`. -/
noncomputable def numexUtility (x : ℝ) : ℝ :=
  if x ≤ 0 then x else (logistic (x - 5) - logistic (-5)) / (1 - logistic (-5))

/-- Definitional unfolding of `numexUtility`. -/
theorem numexUtility_def :
    numexUtility = fun x ↦
      if x ≤ 0 then x else (logistic (x - 5) - logistic (-5)) / (1 - logistic (-5)) := by
  rfl

/-- Pointwise evaluation of `numexUtility`. -/
theorem numexUtility_apply (x : ℝ) :
    numexUtility x =
      if x ≤ 0 then x else (logistic (x - 5) - logistic (-5)) / (1 - logistic (-5)) := by
  rfl

/-- Evaluation of `numexUtility` on nonpositive wealth `x ≤ 0`. -/
@[simp]
theorem numexUtility_of_nonpos {x : ℝ} (hx : x ≤ 0) : numexUtility x = x := by
  rw [numexUtility_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `numexUtility` on strictly positive wealth `0 < x`. -/
@[simp]
theorem numexUtility_of_pos {x : ℝ} (hx : 0 < x) :
    numexUtility x = (logistic (x - 5) - logistic (-5)) / (1 - logistic (-5)) := by
  rw [numexUtility_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- Normalization `numexUtility 0 = 0`. -/
theorem numexUtility_zero : numexUtility 0 = 0 :=
  numexUtility_of_nonpos le_rfl

/-- Continuity of `numexUtility` on `ℝ`. -/
theorem continuous_numexUtility : Continuous numexUtility := by
  rw [numexUtility_def]
  refine Continuous.if_le continuous_id ?_ continuous_id continuous_const ?_
  · exact ((continuous_logistic.comp (continuous_id.sub continuous_const)).sub
      continuous_const).div_const _
  · intro x hx
    simp [hx]

/-- Strict monotonicity of `numexUtility` on `ℝ`. -/
theorem strictMono_numexUtility : StrictMono numexUtility := by
  intro a b hab
  have hden : 0 < 1 - logistic (-5) := sub_pos.mpr (logistic_lt_one (-5))
  rcases le_or_gt b 0 with hb | hb
  · rw [numexUtility_of_nonpos (hab.le.trans hb), numexUtility_of_nonpos hb]
    exact hab
  · rcases le_or_gt a 0 with ha | ha
    · rw [numexUtility_of_nonpos ha, numexUtility_of_pos hb]
      have hnum : 0 < logistic (b - 5) - logistic (-5) :=
        sub_pos.mpr (strictMono_logistic (by linarith))
      exact lt_of_le_of_lt ha (div_pos hnum hden)
    · rw [numexUtility_of_pos ha, numexUtility_of_pos hb]
      refine div_lt_div_of_pos_right ?_ hden
      exact sub_lt_sub_right (strictMono_logistic (by linarith)) _

/-- Monotonicity of `numexUtility` on `ℝ`. -/
theorem monotone_numexUtility : Monotone numexUtility :=
  strictMono_numexUtility.monotone

/-- Asymptotic divergence `numexUtility x → -∞` as `x → -∞`. -/
theorem tendsto_numexUtility_atBot : Tendsto numexUtility atBot atBot := by
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  exact (numexUtility_of_nonpos hx).symm

/-- Strict upper bound `numexUtility x < 1` for all `x : ℝ`. -/
theorem numexUtility_lt_one (x : ℝ) : numexUtility x < 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [numexUtility_of_nonpos hx]
    linarith
  · rw [numexUtility_of_pos hx]
    have hden : 0 < 1 - logistic (-5) := sub_pos.mpr (logistic_lt_one (-5))
    rw [div_lt_one hden]
    linarith [logistic_lt_one (x - 5)]

/-- `numexUtility` is bounded from above on `ℝ`. -/
theorem bddAbove_range_numexUtility : BddAbove (Set.range numexUtility) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (numexUtility_lt_one x).le

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma exp_tenth_lt : Real.exp (1 / 10) < 10 / 9 := by
  have h1 : (9 / 10 : ℝ) < Real.exp (-(1 / 10)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 10 : ℝ) ≠ 0)]
  rw [Real.exp_neg] at h1
  have hmul : (9 / 10 : ℝ) * Real.exp (1 / 10) < 1 := by
    have := mul_lt_mul_of_pos_right h1 (Real.exp_pos (1 / 10))
    rwa [inv_mul_cancel₀ (Real.exp_ne_zero _)] at this
  linarith

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h3 : Real.exp 1 = (Real.exp (1 / 10)) ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc Real.exp 1 = (Real.exp (1 / 10)) ^ 10 := h3
    _ < (10 / 9 : ℝ) ^ 10 := pow_lt_pow_left₀ exp_tenth_lt (Real.exp_pos _).le (by norm_num)
    _ < 3 := by norm_num

/-- `numexUtility` fails global concavity on `ℝ` (witnessed on `[0, 4]` at midpoint `2`). -/
theorem not_concaveOn_numexUtility : ¬ConcaveOn ℝ Set.univ numexUtility := by
  intro hconc
  have hmid := hconc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (4 : ℝ) = 2 := by
    simp only [smul_eq_mul]
    norm_num
  rw [harg] at hmid
  simp only [smul_eq_mul, numexUtility_zero,
    numexUtility_of_pos (by norm_num : (0 : ℝ) < 2),
    numexUtility_of_pos (by norm_num : (0 : ℝ) < 4)] at hmid
  norm_num at hmid
  have hden : 0 < 1 - logistic (-5) := sub_pos.mpr (logistic_lt_one (-5))
  have hmid' := mul_le_mul_of_nonneg_right hmid hden.le
  rw [mul_assoc, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne'] at hmid'
  rw [logistic_apply (-1), logistic_apply (-3), logistic_apply (-5)] at hmid'
  simp only [neg_neg] at hmid'
  set e : ℝ := Real.exp 1
  have he2 : 2 < e := two_lt_exp_one
  have he3_eq : Real.exp 3 = e ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he5_eq : Real.exp 5 = e ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he3_eq, he5_eq] at hmid'
  have hd1 : 0 < 1 + e := by positivity
  have hd3 : 0 < 1 + e ^ 3 := by positivity
  have hd5 : 0 < 1 + e ^ 5 := by positivity
  have hpoly :
      (1 + e ^ 3) * ((1 + e ^ 5) + (1 + e)) ≤ 2 * (1 + e) * (1 + e ^ 5) := by
    have hmid2 : 1 / (1 + e) - 1 / (1 + e ^ 5) ≤ 2 * (1 / (1 + e ^ 3) - 1 / (1 + e ^ 5)) := by
      linarith
    have h1 : 1 / (1 + e) + 1 / (1 + e ^ 5) ≤ 2 / (1 + e ^ 3) := by
      linarith [show 2 / (1 + e ^ 3) = 2 * (1 / (1 + e ^ 3)) by ring]
    have h2 :
        (1 / (1 + e) + 1 / (1 + e ^ 5)) * ((1 + e) * (1 + e ^ 3) * (1 + e ^ 5)) ≤
          (2 / (1 + e ^ 3)) * ((1 + e) * (1 + e ^ 3) * (1 + e ^ 5)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h_lhs :
        (1 / (1 + e) + 1 / (1 + e ^ 5)) * ((1 + e) * (1 + e ^ 3) * (1 + e ^ 5)) =
          (1 + e ^ 3) * ((1 + e ^ 5) + (1 + e)) := by
      field_simp
    have h_rhs :
        (2 / (1 + e ^ 3)) * ((1 + e) * (1 + e ^ 3) * (1 + e ^ 5)) =
          2 * (1 + e) * (1 + e ^ 5) := by
      field_simp
    linarith
  have hdiff :
      (1 + e ^ 3) * ((1 + e ^ 5) + (1 + e)) - 2 * (1 + e) * (1 + e ^ 5) =
        e ^ 6 * (e ^ 2 - 2) - e ^ 5 + e ^ 4 + 2 * e ^ 3 - e := by
    ring
  have he_sq : 2 < e ^ 2 - 2 := by nlinarith
  have he6 : 0 < e ^ 6 := by positivity
  have hterm1 : 2 * e ^ 6 < e ^ 6 * (e ^ 2 - 2) := by nlinarith
  have hterm2 : e ^ 5 < 2 * e ^ 6 := by
    have : e ^ 5 * 1 < e ^ 5 * (2 * e) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith [show e ^ 5 * (2 * e) = 2 * e ^ 6 by ring]
  have hterm3 : e < 2 * e ^ 3 := by nlinarith
  have hterm4 : 0 < e ^ 4 := by positivity
  linarith

end UtilityDefinition

/-! ### 2. Four-Period Bernoulli Transient Impact Market -/

section BernoulliMarket

/-- Single-period Bernoulli step distribution with success probability `77 / 100`. -/
noncomputable def numexStepMeasure : Measure Bool :=
  (77 / 100 : ℝ≥0∞) • Measure.dirac true + (23 / 100 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `numexStepMeasure`. -/
theorem numexStepMeasure_def :
    numexStepMeasure =
      (77 / 100 : ℝ≥0∞) • Measure.dirac true + (23 / 100 : ℝ≥0∞) • Measure.dirac false := by
  rfl

/-- `numexStepMeasure` is a probability measure. -/
instance instIsProbabilityMeasureNumexStepMeasure : IsProbabilityMeasure numexStepMeasure where
  measure_univ := by
    rw [numexStepMeasure_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    simp only [smul_eq_mul, mul_one]
    rw [show (77 / 100 : ℝ≥0∞) = ((77 / 100 : ℝ≥0) : ℝ≥0∞) by simp,
      show (23 / 100 : ℝ≥0∞) = ((23 / 100 : ℝ≥0) : ℝ≥0∞) by simp,
      ← ENNReal.coe_add, show (77 / 100 + 23 / 100 : ℝ≥0) = 1 by norm_num, ENNReal.coe_one]

/-- Four-period product probability measure on `Fin 4 → Bool`. -/
noncomputable def numexMeasure : Measure (Fin 4 → Bool) :=
  Measure.pi fun _ : Fin 4 ↦ numexStepMeasure

/-- Definitional unfolding of `numexMeasure`. -/
theorem numexMeasure_def :
    numexMeasure = Measure.pi fun _ : Fin 4 ↦ numexStepMeasure := by
  rfl

/-- `numexMeasure` is a probability measure. -/
instance instIsProbabilityMeasureNumexMeasure : IsProbabilityMeasure numexMeasure := by
  rw [numexMeasure_def]
  infer_instance

private lemma numexStepMeasure_singleton_true : numexStepMeasure {true} = 77 / 100 := by
  rw [numexStepMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]
  norm_num

private lemma numexStepMeasure_singleton_false : numexStepMeasure {false} = 23 / 100 := by
  rw [numexStepMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton false)]
  norm_num

private lemma numexStepMeasure_real_singleton (b : Bool) :
    numexStepMeasure.real {b} = if b then 77 / 100 else 23 / 100 := by
  cases b
  · simp [Measure.real, numexStepMeasure_singleton_false]
  · simp [Measure.real, numexStepMeasure_singleton_true]

/-- Prefix projection onto the first `min t 4` Bernoulli coordinates. -/
def numexPrefix (t : ℕ) (ω : Fin 4 → Bool) : Fin (min t 4) → Bool :=
  fun j ↦ ω ⟨j.1, lt_of_lt_of_le j.isLt (min_le_right t 4)⟩

/-- Definitional unfolding of `numexPrefix`. -/
theorem numexPrefix_def (t : ℕ) (ω : Fin 4 → Bool) (j : Fin (min t 4)) :
    numexPrefix t ω j = ω ⟨j.1, lt_of_lt_of_le j.isLt (min_le_right t 4)⟩ := by
  rfl

private lemma measurable_numexPrefix (t : ℕ) : Measurable (numexPrefix t) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-- Natural coordinate filtration on `Fin 4 → Bool` with `ℱ 0 = ⊥` and `ℱ t` generated by
the first `min t 4` step outcomes. -/
def numexFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4 → Bool)) where
  seq t := MeasurableSpace.pi.comap (numexPrefix t)
  mono' t₁ t₂ hle := by
    let r : (Fin (min t₂ 4) → Bool) → (Fin (min t₁ 4) → Bool) :=
      fun v j ↦ v ⟨j.1, lt_of_lt_of_le j.isLt
        (le_min (le_trans (min_le_left _ _) hle) (min_le_right _ _))⟩
    have h_comp : numexPrefix t₁ = r ∘ numexPrefix t₂ := rfl
    have h_meas : Measurable r := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    dsimp only
    rw [h_comp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono h_meas.comap_le
  le' t := (measurable_numexPrefix t).comap_le

/-- Evaluation of `numexFiltration` at time `t`. -/
theorem numexFiltration_apply (t : ℕ) :
    numexFiltration t = MeasurableSpace.pi.comap (numexPrefix t) := by
  rfl

/-- At time `0`, `numexFiltration 0` is the bottom `σ`-algebra `⊥`. -/
theorem numexFiltration_zero : numexFiltration 0 = ⊥ := by
  rw [numexFiltration_apply]
  refine le_antisymm ?_ bot_le
  rintro s ⟨u, _, rfl⟩
  have h_sub : Subsingleton (Fin (min 0 4) → Bool) :=
    ⟨fun _ _ ↦ funext fun j ↦ absurd j.isLt (by simp)⟩
  rcases u.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact @MeasurableSet.empty _ ⊥
  · have h_univ : u = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ (h_sub.elim y x) ▸ hx
    rw [h_univ]
    exact @MeasurableSet.univ _ ⊥

/-- `numexFiltration 0` is `numexMeasure`-trivial. -/
theorem isTrivialSigmaAlgebra_numexFiltration_zero :
    IsTrivialSigmaAlgebra numexMeasure (numexFiltration 0) := by
  rw [isTrivialSigmaAlgebra_iff, numexFiltration_zero]
  intro s hs
  rw [MeasurableSpace.measurableSet_bot_iff] at hs
  rcases hs with rfl | rfl
  · exact Or.inl measure_empty
  · exact Or.inr measure_univ

/-- Rademacher price increment $\varepsilon_{i+1}(\omega) \in \{-1, 1\}$ for `i : Fin 4`. -/
def numexStep (i : Fin 4) (ω : Fin 4 → Bool) : ℝ :=
  if ω i then 1 else -1

/-- Definitional unfolding of `numexStep`. -/
theorem numexStep_def : numexStep = fun i ω ↦ if ω i then 1 else -1 := by
  rfl

/-- Pointwise evaluation of `numexStep`. -/
@[simp]
theorem numexStep_apply (i : Fin 4) (ω : Fin 4 → Bool) :
    numexStep i ω = if ω i then 1 else -1 := by
  rfl

/-- Probability `numexMeasure {ω | numexStep i ω = 1} = 77 / 100`. -/
theorem numexMeasure_step_eq_one (i : Fin 4) :
    numexMeasure {ω | numexStep i ω = 1} = 77 / 100 := by
  have hpre :
      {ω : Fin 4 → Bool | numexStep i ω = 1} = (Function.eval i) ⁻¹' ({true} : Set Bool) := by
    ext ω
    cases h : ω i <;> simp [numexStep_apply, h]; norm_num
  rw [hpre, numexMeasure_def,
    (measurePreserving_eval (fun _ : Fin 4 ↦ numexStepMeasure) i).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet,
    numexStepMeasure_singleton_true]

/-- Probability `numexMeasure {ω | numexStep i ω = -1} = 23 / 100`. -/
theorem numexMeasure_step_eq_neg_one (i : Fin 4) :
    numexMeasure {ω | numexStep i ω = -1} = 23 / 100 := by
  have hpre :
      {ω : Fin 4 → Bool | numexStep i ω = -1} = (Function.eval i) ⁻¹' ({false} : Set Bool) := by
    ext ω
    cases h : ω i <;> simp [numexStep_apply, h]; norm_num
  rw [hpre, numexMeasure_def,
    (measurePreserving_eval (fun _ : Fin 4 ↦ numexStepMeasure) i).measure_preimage
      (measurableSet_singleton false).nullMeasurableSet,
    numexStepMeasure_singleton_false]

/-- Mid-price process $P_t(\omega) = \sum_{j < t} \varepsilon_{j+1}(\omega)$ with $P_0 = 0$. -/
def numexPrice (t : ℕ) (ω : Fin 4 → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.1 < t), numexStep i ω

/-- Definitional unfolding of `numexPrice`. -/
theorem numexPrice_def (t : ℕ) (ω : Fin 4 → Bool) :
    numexPrice t ω = ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.1 < t), numexStep i ω := by
  rfl

/-- Initial mid-price $P_0 = 0$. -/
@[simp]
theorem numexPrice_zero (ω : Fin 4 → Bool) : numexPrice 0 ω = 0 := by
  simp [numexPrice_def]

/-- One-step price recurrence $P_{t+1} = P_t + \varepsilon_{t+1}$ for $t < 4$. -/
theorem numexPrice_succ_of_lt {t : ℕ} (ht : t < 4) (ω : Fin 4 → Bool) :
    numexPrice (t + 1) ω = numexPrice t ω + numexStep ⟨t, ht⟩ ω := by
  simp only [numexPrice_def]
  have hfilt :
      Finset.univ.filter (fun i : Fin 4 ↦ i.1 < t + 1) =
        insert ⟨t, ht⟩ (Finset.univ.filter (fun i : Fin 4 ↦ i.1 < t)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Mid-price at time `1`: `P₁ = ε₁`. -/
@[simp]
theorem numexPrice_one (ω : Fin 4 → Bool) : numexPrice 1 ω = numexStep 0 ω := by
  rw [numexPrice_succ_of_lt (by decide : 0 < 4), numexPrice_zero, zero_add]
  rfl

/-- Mid-price at time `2`: `P₂ = ε₁ + ε₂`. -/
@[simp]
theorem numexPrice_two (ω : Fin 4 → Bool) : numexPrice 2 ω = numexStep 0 ω + numexStep 1 ω := by
  rw [numexPrice_succ_of_lt (by decide : 1 < 4), numexPrice_one]
  rfl

/-- Mid-price at time `3`: `P₃ = ε₁ + ε₂ + ε₃`. -/
@[simp]
theorem numexPrice_three (ω : Fin 4 → Bool) :
    numexPrice 3 ω = numexStep 0 ω + numexStep 1 ω + numexStep 2 ω := by
  rw [numexPrice_succ_of_lt (by decide : 2 < 4), numexPrice_two]
  rfl

/-- Mid-price at time `4`: `P₄ = ε₁ + ε₂ + ε₃ + ε₄`. -/
@[simp]
theorem numexPrice_four (ω : Fin 4 → Bool) :
    numexPrice 4 ω = numexStep 0 ω + numexStep 1 ω + numexStep 2 ω + numexStep 3 ω := by
  rw [numexPrice_succ_of_lt (by decide : 3 < 4), numexPrice_three]
  rfl

private lemma measurable_numexPrice_adapted (t : ℕ) :
    Measurable[numexFiltration t] (numexPrice t) := by
  have h_eq : numexPrice t =
      (fun v : Fin (min t 4) → Bool ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.1 < t),
          if h : i.1 < min t 4 then (if v ⟨i.1, h⟩ then (1 : ℝ) else -1) else 0) ∘
      numexPrefix t := by
    ext ω
    simp only [Function.comp_apply, numexPrice_def, numexPrefix_def, numexStep_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i.1 < t := (Finset.mem_filter.mp hi).2
    have hmin : i.1 < min t 4 := lt_min hi_lt i.isLt
    simp [hmin]
  rw [h_eq, numexFiltration_apply]
  exact measurable_of_countable _ |>.comp (measurable_iff_comap_le.mpr le_rfl)

/-- Constant resilience process $r_t = 0.01 = 1 / 100$. -/
noncomputable def numexResilience (_ : ℕ) (_ : Fin 4 → Bool) : ℝ :=
  1 / 100

/-- Definitional unfolding of `numexResilience`. -/
theorem numexResilience_def : numexResilience = fun _ _ ↦ 1 / 100 := by
  rfl

/-- Pointwise evaluation of `numexResilience`. -/
@[simp]
theorem numexResilience_apply (t : ℕ) (ω : Fin 4 → Bool) : numexResilience t ω = 1 / 100 := by
  rfl

/-- Market depth process $(\delta_1, \delta_2, \delta_3, \delta_4) = (10, 10, 15, 5)$. -/
def numexDepth (t : ℕ) (_ : Fin 4 → Bool) : ℝ :=
  if t = 3 then 15 else if t = 4 then 5 else 10

/-- Definitional unfolding of `numexDepth`. -/
theorem numexDepth_def :
    numexDepth = fun t _ ↦ if t = 3 then 15 else if t = 4 then 5 else 10 := by
  rfl

/-- Pointwise evaluation of `numexDepth`. -/
@[simp]
theorem numexDepth_apply (t : ℕ) (ω : Fin 4 → Bool) :
    numexDepth t ω = if t = 3 then 15 else if t = 4 then 5 else 10 := by
  rfl

private lemma five_le_numexDepth (t : ℕ) (ω : Fin 4 → Bool) : 5 ≤ numexDepth t ω := by
  rw [numexDepth_apply]
  split_ifs <;> norm_num

/-- Four-period Bernoulli transient impact market of Example `\ref{numex}`. -/
noncomputable def numexMarket : TransientMarket numexMeasure numexFiltration where
  T := 4
  two_le_T := by decide
  price := numexPrice
  price_adapted t _ := measurable_numexPrice_adapted t
  resilience := numexResilience
  resilience_adapted _ _ := measurable_const
  resilience_nonneg _ _ _ := by norm_num [numexResilience_apply]
  depth := numexDepth
  depth_adapted _ _ _ := measurable_const
  depth_pos t _ _ ω := lt_of_lt_of_le (by norm_num) (five_le_numexDepth t ω)
  initSpread := 0
  initSpread_nonneg := le_rfl
  obligation := 0
  obligation_measurable := measurable_const

/-- `numexMarket` satisfies `HasDepthLowerBound` with threshold $\delta = 5$. -/
theorem hasDepthLowerBound_numexMarket : HasDepthLowerBound numexMarket := by
  rw [hasDepthLowerBound_iff]
  exact ⟨5, by norm_num, fun t _ _ ↦ Eventually.of_forall (five_le_numexDepth t)⟩

/-- `numexUtility` satisfies `IsAdmissibleUtility` on `numexMarket`. -/
theorem isAdmissibleUtility_numexMarket : IsAdmissibleUtility numexMarket numexUtility := by
  rw [isAdmissibleUtility_iff]
  exact ⟨monotone_numexUtility, continuous_numexUtility, tendsto_numexUtility_atBot,
    bddAbove_range_numexUtility, fun _ _ _ _ _ _ ↦ Integrable.of_finite⟩

end BernoulliMarket

/-! ### 3. Equidistant Grid Dynamic Programming and Trading Gain -/

section GridDynamicProgramming

/-- `k`-th point of the `(2 * N + 1)`-point equidistant grid on `[-4, 4]`. -/
noncomputable def numexGridPoint (N k : ℕ) : ℝ :=
  -4 + 8 * (k : ℝ) / (2 * (N : ℝ))

/-- Definitional unfolding of `numexGridPoint`. -/
theorem numexGridPoint_def (N k : ℕ) :
    numexGridPoint N k = -4 + 8 * (k : ℝ) / (2 * (N : ℝ)) := by
  rfl

/-- Equidistant grid $\Gamma_N \subset [-4, 4]$ of mesh $4 / N$ for $N \ge 1$. -/
noncomputable def numexGrid (N : ℕ) : Finset ℝ :=
  (Finset.range (2 * N + 1)).image (numexGridPoint N)

/-- Definitional unfolding of `numexGrid`. -/
theorem numexGrid_def (N : ℕ) :
    numexGrid N = (Finset.range (2 * N + 1)).image (numexGridPoint N) := by
  rfl

/-- For `N ≥ 1`, `numexGrid N` is nonempty. -/
theorem numexGrid_nonempty {N : ℕ} (_hN : 1 ≤ N) : (numexGrid N).Nonempty := by
  rw [numexGrid_def]
  exact Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (by omega)⟩ _

/-- Zero belongs to `numexGrid N` for every `N ≥ 1`. -/
theorem zero_mem_numexGrid {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) ∈ numexGrid N := by
  rw [numexGrid_def]
  refine Finset.mem_image.mpr ⟨N, Finset.mem_range.mpr (by omega), ?_⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [numexGridPoint_def]
  field_simp
  ring

/-- Every point of `numexGrid N` lies in `[-4, 4]` when `N ≥ 1`. -/
theorem mem_numexGrid_subset_Icc {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : h ∈ numexGrid N) :
    h ∈ Set.Icc (-4 : ℝ) 4 := by
  rw [numexGrid_def, Finset.mem_image] at hh
  obtain ⟨k, hk, rfl⟩ := hh
  rw [Finset.mem_range] at hk
  have hk_le : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * N)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [Set.mem_Icc, numexGridPoint_def]
  constructor
  · have : 0 ≤ 8 * (k : ℝ) / (2 * (N : ℝ)) := by positivity
    linarith
  · have : 8 * (k : ℝ) / (2 * (N : ℝ)) ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- `1` belongs to the unit-spaced grid `numexGrid 4` on `[-4, 4]`. -/
theorem one_mem_numexGrid_four : (1 : ℝ) ∈ numexGrid 4 := by
  rw [numexGrid_def]
  refine Finset.mem_image.mpr ⟨5, Finset.mem_range.mpr (by decide), ?_⟩
  norm_num [numexGridPoint_def]

/-- `-1` belongs to the unit-spaced grid `numexGrid 4` on `[-4, 4]`. -/
theorem neg_one_mem_numexGrid_four : (-1 : ℝ) ∈ numexGrid 4 := by
  rw [numexGrid_def]
  refine Finset.mem_image.mpr ⟨3, Finset.mem_range.mpr (by decide), ?_⟩
  norm_num [numexGridPoint_def]

/-- Backward dynamic programming value $\tilde{G}_3(\omega, x, h_1, h_2, h_3)$ at date `3` with
enforced liquidation $h_4 = -h_1 - h_2 - h_3$. -/
noncomputable def numexDP3 (ω : Fin 4 → Bool) (x h₁ h₂ h₃ : ℝ) : ℝ :=
  (77 / 100 : ℝ) *
      numexUtility (x + innovation numexMarket 3 (Function.update ω 3 true)
        ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)]) +
    (23 / 100 : ℝ) *
      numexUtility (x + innovation numexMarket 3 (Function.update ω 3 false)
        ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)])

/-- Backward dynamic programming value $\tilde{G}^{(N)}_2(\omega, x, h_1, h_2)$ maximizing over
$h_3 \in \Gamma_N$. -/
noncomputable def numexDP2 (N : ℕ) (ω : Fin 4 → Bool) (x h₁ h₂ : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    (numexGrid N).sup' (numexGrid_nonempty hN) fun h₃ ↦
      (77 / 100 : ℝ) *
          numexDP3 (Function.update ω 2 true)
            (x + innovation numexMarket 2 (Function.update ω 2 true) ![h₁, h₂, h₃]) h₁ h₂ h₃ +
        (23 / 100 : ℝ) *
          numexDP3 (Function.update ω 2 false)
            (x + innovation numexMarket 2 (Function.update ω 2 false) ![h₁, h₂, h₃]) h₁ h₂ h₃
  else 0

/-- Backward dynamic programming value $\tilde{G}^{(N)}_1(\omega, x, h_1)$ maximizing over
$h_2 \in \Gamma_N$. -/
noncomputable def numexDP1 (N : ℕ) (ω : Fin 4 → Bool) (x h₁ : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    (numexGrid N).sup' (numexGrid_nonempty hN) fun h₂ ↦
      (77 / 100 : ℝ) *
          numexDP2 N (Function.update ω 1 true)
            (x + innovation numexMarket 1 (Function.update ω 1 true) ![h₁, h₂]) h₁ h₂ +
        (23 / 100 : ℝ) *
          numexDP2 N (Function.update ω 1 false)
            (x + innovation numexMarket 1 (Function.update ω 1 false) ![h₁, h₂]) h₁ h₂
  else 0

/-- Initial grid indirect utility $\tilde{G}^{(N)}_0(z)$ maximizing over $h_1 \in \Gamma_N$. -/
noncomputable def numexGridValue₀ (N : ℕ) (z : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    (numexGrid N).sup' (numexGrid_nonempty hN) fun h₁ ↦
      (77 / 100 : ℝ) *
          numexDP1 N (fun _ : Fin 4 ↦ true)
            (z + innovation numexMarket 0 (fun _ : Fin 4 ↦ true) ![h₁]) h₁ +
        (23 / 100 : ℝ) *
          numexDP1 N (fun _ : Fin 4 ↦ false)
            (z + innovation numexMarket 0 (fun _ : Fin 4 ↦ false) ![h₁]) h₁
  else 0

private lemma numexDP3_mono_x (ω : Fin 4 → Bool) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h₁ h₂ h₃ : ℝ) :
    numexDP3 ω x₁ h₁ h₂ h₃ ≤ numexDP3 ω x₂ h₁ h₂ h₃ := by
  unfold numexDP3
  gcongr
  · exact monotone_numexUtility (by linarith)
  · exact monotone_numexUtility (by linarith)

private lemma numexDP2_mono_x (N : ℕ) (ω : Fin 4 → Bool) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h₁ h₂ : ℝ) :
    numexDP2 N ω x₁ h₁ h₂ ≤ numexDP2 N ω x₂ h₁ h₂ := by
  unfold numexDP2
  split_ifs with hN
  · refine Finset.sup'_le _ _ fun h₃ hh₃ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' _ hh₃)
    gcongr
    · exact numexDP3_mono_x _ (by linarith) h₁ h₂ h₃
    · exact numexDP3_mono_x _ (by linarith) h₁ h₂ h₃
  · exact le_rfl

private lemma numexDP1_mono_x (N : ℕ) (ω : Fin 4 → Bool) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (h₁ : ℝ) :
    numexDP1 N ω x₁ h₁ ≤ numexDP1 N ω x₂ h₁ := by
  unfold numexDP1
  split_ifs with hN
  · refine Finset.sup'_le _ _ fun h₂ hh₂ ↦ ?_
    refine le_trans ?_ (Finset.le_sup' _ hh₂)
    gcongr
    · exact numexDP2_mono_x N _ (by linarith) h₁ h₂
    · exact numexDP2_mono_x N _ (by linarith) h₁ h₂
  · exact le_rfl

/-- `numexGridValue₀ N` is nondecreasing in initial capital `z`. -/
theorem monotone_numexGridValue₀ {N : ℕ} (_hN : 1 ≤ N) : Monotone (numexGridValue₀ N) := by
  intro z₁ z₂ hz
  unfold numexGridValue₀
  split_ifs
  refine Finset.sup'_le _ _ fun h₁ hh₁ ↦ ?_
  refine le_trans ?_ (Finset.le_sup' _ hh₁)
  gcongr
  · exact numexDP1_mono_x N _ (by linarith) h₁
  · exact numexDP1_mono_x N _ (by linarith) h₁

private lemma numexDP3_lt_one (ω : Fin 4 → Bool) (x h₁ h₂ h₃ : ℝ) :
    numexDP3 ω x h₁ h₂ h₃ < 1 := by
  unfold numexDP3
  have ht := numexUtility_lt_one
    (x + innovation numexMarket 3 (Function.update ω 3 true) ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)])
  have hf := numexUtility_lt_one
    (x + innovation numexMarket 3 (Function.update ω 3 false) ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)])
  linarith

private lemma numexDP2_lt_one {N : ℕ} (hN : 1 ≤ N) (ω : Fin 4 → Bool) (x h₁ h₂ : ℝ) :
    numexDP2 N ω x h₁ h₂ < 1 := by
  rw [numexDP2]
  simp only [hN, ↓reduceDIte, Finset.sup'_lt_iff]
  intro h₃ _
  have ht := numexDP3_lt_one (Function.update ω 2 true)
    (x + innovation numexMarket 2 (Function.update ω 2 true) ![h₁, h₂, h₃]) h₁ h₂ h₃
  have hf := numexDP3_lt_one (Function.update ω 2 false)
    (x + innovation numexMarket 2 (Function.update ω 2 false) ![h₁, h₂, h₃]) h₁ h₂ h₃
  linarith

private lemma numexDP1_lt_one {N : ℕ} (hN : 1 ≤ N) (ω : Fin 4 → Bool) (x h₁ : ℝ) :
    numexDP1 N ω x h₁ < 1 := by
  rw [numexDP1]
  simp only [hN, ↓reduceDIte, Finset.sup'_lt_iff]
  intro h₂ _
  have ht := numexDP2_lt_one hN (Function.update ω 1 true)
    (x + innovation numexMarket 1 (Function.update ω 1 true) ![h₁, h₂]) h₁ h₂
  have hf := numexDP2_lt_one hN (Function.update ω 1 false)
    (x + innovation numexMarket 1 (Function.update ω 1 false) ![h₁, h₂]) h₁ h₂
  linarith

/-- Strict upper bound `numexGridValue₀ N z < 1` for every `N ≥ 1` and `z : ℝ`. -/
theorem numexGridValue₀_lt_one {N : ℕ} (hN : 1 ≤ N) (z : ℝ) : numexGridValue₀ N z < 1 := by
  rw [numexGridValue₀]
  simp only [hN, ↓reduceDIte, Finset.sup'_lt_iff]
  intro h₁ _
  have ht := numexDP1_lt_one hN (fun _ : Fin 4 ↦ true)
    (z + innovation numexMarket 0 (fun _ : Fin 4 ↦ true) ![h₁]) h₁
  have hf := numexDP1_lt_one hN (fun _ : Fin 4 ↦ false)
    (z + innovation numexMarket 0 (fun _ : Fin 4 ↦ false) ![h₁]) h₁
  linarith

/-- Deterministic liquidating increment sequence `(h₁, h₂, h₃, -(h₁ + h₂ + h₃))`. -/
def numexDetInc (h₁ h₂ h₃ : ℝ) : ℕ → (Fin 4 → Bool) → ℝ
  | 1, _ => h₁
  | 2, _ => h₂
  | 3, _ => h₃
  | 4, _ => -(h₁ + h₂ + h₃)
  | _, _ => 0

/-- Deterministic liquidating strategy generated by increments `(h₁, h₂, h₃, -(h₁ + h₂ + h₃))`. -/
def numexDetStrategy (h₁ h₂ h₃ : ℝ) : ℕ → (Fin 4 → Bool) → ℝ :=
  strategyFromIncrements (numexDetInc h₁ h₂ h₃)

/-- Every `numexDetStrategy h₁ h₂ h₃` belongs to `𝒜₀` on `numexMarket`. -/
theorem isLiquidatingStrategy_numexDetStrategy (h₁ h₂ h₃ : ℝ) :
    IsLiquidatingStrategy numexMarket (numexDetStrategy h₁ h₂ h₃) := by
  refine isLiquidatingStrategy_strategyFromIncrements numexMarket
    (fun t _ _ ↦ ?_) (fun ω ↦ ?_)
  · have h_const :
        numexDetInc h₁ h₂ h₃ t = fun _ ↦ numexDetInc h₁ h₂ h₃ t (fun _ ↦ false) := by
      ext ω
      match t with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | 4 => rfl
      | n + 5 => rfl
    rw [h_const]
    exact measurable_const
  · change -(h₁ + h₂ + h₃) = -∑ j ∈ Finset.Icc 1 3, numexDetInc h₁ h₂ h₃ j ω
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    simp [numexDetInc, add_assoc]

private lemma numexMeasure_real_singleton (ω : Fin 4 → Bool) :
    numexMeasure.real {ω} = ∏ i : Fin 4, numexStepMeasure.real {ω i} := by
  rw [Measure.real, numexMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

private lemma innovation_zero_congr (ω₁ ω₂ : Fin 4 → Bool) (h0 : ω₁ 0 = ω₂ 0) (v : Fin 1 → ℝ) :
    innovation numexMarket 0 ω₁ v = innovation numexMarket 0 ω₂ v := by
  simp [innovation_def, discount_def, numexMarket, numexPrice_one, numexResilience_apply,
    numexStep_apply, h0]

private lemma innovation_one_congr (ω₁ ω₂ : Fin 4 → Bool) (h0 : ω₁ 0 = ω₂ 0) (h1 : ω₁ 1 = ω₂ 1)
    (v : Fin 2 → ℝ) :
    innovation numexMarket 1 ω₁ v = innovation numexMarket 1 ω₂ v := by
  simp [innovation_def, discount_def, numexMarket, numexPrice_two, numexResilience_apply,
    numexStep_apply, h0, h1]

private lemma innovation_two_congr (ω₁ ω₂ : Fin 4 → Bool) (h0 : ω₁ 0 = ω₂ 0) (h1 : ω₁ 1 = ω₂ 1)
    (h2 : ω₁ 2 = ω₂ 2) (v : Fin 3 → ℝ) :
    innovation numexMarket 2 ω₁ v = innovation numexMarket 2 ω₂ v := by
  simp [innovation_def, discount_def, numexMarket, numexPrice_three, numexResilience_apply,
    numexStep_apply, h0, h1, h2]

private lemma numexDP3_congr (ω₁ ω₂ : Fin 4 → Bool)
    (h0 : ω₁ 0 = ω₂ 0) (h1 : ω₁ 1 = ω₂ 1) (h2 : ω₁ 2 = ω₂ 2) (x h₁ h₂ h₃ : ℝ) :
    numexDP3 ω₁ x h₁ h₂ h₃ = numexDP3 ω₂ x h₁ h₂ h₃ := by
  have hi3 : ∀ b : Bool,
      innovation numexMarket 3 (Function.update ω₁ 3 b) ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)] =
        innovation numexMarket 3 (Function.update ω₂ 3 b) ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)] := by
    intro b
    simp [innovation_def, discount_def, numexMarket, numexPrice_four, numexResilience_apply,
      numexStep_apply, h0, h1, h2]
  simp only [numexDP3, hi3]

private lemma numexDP2_congr (N : ℕ) (ω₁ ω₂ : Fin 4 → Bool)
    (h0 : ω₁ 0 = ω₂ 0) (h1 : ω₁ 1 = ω₂ 1) (x h₁ h₂ : ℝ) :
    numexDP2 N ω₁ x h₁ h₂ = numexDP2 N ω₂ x h₁ h₂ := by
  simp only [numexDP2]
  split_ifs with hN
  · congr 1 with h₃
    have hu0 : ∀ b : Bool, Function.update ω₁ 2 b 0 = Function.update ω₂ 2 b 0 := fun b ↦ by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h0]
    have hu1 : ∀ b : Bool, Function.update ω₁ 2 b 1 = Function.update ω₂ 2 b 1 := fun b ↦ by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h1]
    have hi2 : ∀ b : Bool,
        innovation numexMarket 2 (Function.update ω₁ 2 b) ![h₁, h₂, h₃] =
          innovation numexMarket 2 (Function.update ω₂ 2 b) ![h₁, h₂, h₃] := fun b ↦
      innovation_two_congr (Function.update ω₁ 2 b) (Function.update ω₂ 2 b) (hu0 b) (hu1 b) rfl _
    have hd3 : ∀ b : Bool, ∀ y : ℝ,
        numexDP3 (Function.update ω₁ 2 b) y h₁ h₂ h₃ =
          numexDP3 (Function.update ω₂ 2 b) y h₁ h₂ h₃ := fun b y ↦
      numexDP3_congr (Function.update ω₁ 2 b) (Function.update ω₂ 2 b) (hu0 b) (hu1 b) rfl
        y h₁ h₂ h₃
    simp only [hi2, hd3]
  · rfl

private lemma numexDP1_congr (N : ℕ) (ω₁ ω₂ : Fin 4 → Bool)
    (h0 : ω₁ 0 = ω₂ 0) (x h₁ : ℝ) :
    numexDP1 N ω₁ x h₁ = numexDP1 N ω₂ x h₁ := by
  simp only [numexDP1]
  split_ifs with hN
  · congr 1 with h₂
    have hu0 : ∀ b : Bool, Function.update ω₁ 1 b 0 = Function.update ω₂ 1 b 0 := fun b ↦ by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h0]
    have hi1 : ∀ b : Bool,
        innovation numexMarket 1 (Function.update ω₁ 1 b) ![h₁, h₂] =
          innovation numexMarket 1 (Function.update ω₂ 1 b) ![h₁, h₂] := fun b ↦
      innovation_one_congr (Function.update ω₁ 1 b) (Function.update ω₂ 1 b) (hu0 b) rfl _
    have hd2 : ∀ b : Bool, ∀ y : ℝ,
        numexDP2 N (Function.update ω₁ 1 b) y h₁ h₂ =
          numexDP2 N (Function.update ω₂ 1 b) y h₁ h₂ := fun b y ↦
      numexDP2_congr N (Function.update ω₁ 1 b) (Function.update ω₂ 1 b) (hu0 b) rfl y h₁ h₂
    simp only [hi1, hd2]
  · rfl

private lemma cashAccount_numexDetStrategy_four (h₁ h₂ h₃ : ℝ) (ω : Fin 4 → Bool) :
    cashAccount numexMarket (numexDetStrategy h₁ h₂ h₃) 4 ω =
      innovation numexMarket 0 ω ![h₁] +
        innovation numexMarket 1 ω ![h₁, h₂] +
        innovation numexMarket 2 ω ![h₁, h₂, h₃] +
        innovation numexMarket 3 ω ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)] := by
  rw [cashAccount_eq_sum_innovation, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hv0 : (fun j : Fin 1 ↦ strategyIncrement (numexDetStrategy h₁ h₂ h₃) ((j : ℕ) + 1) ω) =
      ![h₁] := by
    ext j
    rw [numexDetStrategy, strategyIncrement_strategyFromIncrements_of_pos _ (Nat.le_add_left 1 _)]
    fin_cases j
    rfl
  have hv1 : (fun j : Fin 2 ↦ strategyIncrement (numexDetStrategy h₁ h₂ h₃) ((j : ℕ) + 1) ω) =
      ![h₁, h₂] := by
    ext j
    rw [numexDetStrategy, strategyIncrement_strategyFromIncrements_of_pos _ (Nat.le_add_left 1 _)]
    fin_cases j <;> rfl
  have hv2 : (fun j : Fin 3 ↦ strategyIncrement (numexDetStrategy h₁ h₂ h₃) ((j : ℕ) + 1) ω) =
      ![h₁, h₂, h₃] := by
    ext j
    rw [numexDetStrategy, strategyIncrement_strategyFromIncrements_of_pos _ (Nat.le_add_left 1 _)]
    fin_cases j <;> rfl
  have hv3 : (fun j : Fin 4 ↦ strategyIncrement (numexDetStrategy h₁ h₂ h₃) ((j : ℕ) + 1) ω) =
      ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)] := by
    ext j
    rw [numexDetStrategy, strategyIncrement_strategyFromIncrements_of_pos _ (Nat.le_add_left 1 _)]
    fin_cases j <;> rfl
  rw [hv0, hv1, hv2, hv3]

private def mkOmega (b₀ b₁ b₂ b₃ : Bool) : Fin 4 → Bool :=
  ![b₀, b₁, b₂, b₃]

private lemma sum_univ_fin4_bool (f : (Fin 4 → Bool) → ℝ) :
    ∑ ω : Fin 4 → Bool, f ω =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool, f (mkOmega b₀ b₁ b₂ b₃) := by
  let e : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun p ↦ mkOmega p.1 p.2.1 p.2.2.1 p.2.2.2
      invFun := fun ω ↦ (ω 0, ω 1, ω 2, ω 3)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ω ↦ by
        ext i
        fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Single-step drift $\mathbb{E}[\varepsilon_{i+1}] = 54 / 100$. -/
theorem integral_numexStep (i : Fin 4) :
    ∫ ω, numexStep i ω ∂numexMeasure = 54 / 100 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, numexMeasure_real_singleton, sum_univ_fin4_bool, Fin.prod_univ_four]
  fin_cases i <;>
    simp [mkOmega, numexStep_apply,
      numexStepMeasure_real_singleton true, numexStepMeasure_real_singleton false] <;>
    norm_num

/-- Every grid-valued deterministic liquidating strategy has expected utility bounded above by
`numexGridValue₀ N z`. -/
theorem integral_utility_numexDetStrategy_le_numexGridValue₀ {N : ℕ} (hN : 1 ≤ N)
    {h₁ h₂ h₃ : ℝ} (hh₁ : h₁ ∈ numexGrid N) (hh₂ : h₂ ∈ numexGrid N) (hh₃ : h₃ ∈ numexGrid N)
    (z : ℝ) :
    ∫ ω, numexUtility (z + cashAccount numexMarket (numexDetStrategy h₁ h₂ h₃) 4 ω)
        ∂numexMeasure ≤ numexGridValue₀ N z := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, numexMeasure_real_singleton, sum_univ_fin4_bool]
  have h_inner : ∀ b₀ b₁ b₂ : Bool,
      (∑ b₃ : Bool,
        (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ b₃ i}) *
          numexUtility
            (z + cashAccount numexMarket (numexDetStrategy h₁ h₂ h₃) 4 (mkOmega b₀ b₁ b₂ b₃))) =
      numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} * numexStepMeasure.real {b₂} *
        numexDP3 (mkOmega b₀ b₁ b₂ true)
          (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
            innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
            innovation numexMarket 2 (mkOmega b₀ b₁ b₂ true) ![h₁, h₂, h₃]) h₁ h₂ h₃ := by
    intro b₀ b₁ b₂
    rw [Fintype.sum_bool]
    have hp_t :
        (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ true i}) =
          numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} *
            numexStepMeasure.real {b₂} * (77 / 100) := by
      rw [Fin.prod_univ_four]
      simp [mkOmega, numexStepMeasure_real_singleton true, mul_assoc]
    have hp_f :
        (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ false i}) =
          numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} *
            numexStepMeasure.real {b₂} * (23 / 100) := by
      rw [Fin.prod_univ_four]
      simp [mkOmega, numexStepMeasure_real_singleton false, mul_assoc]
    have hc_t :
        z + cashAccount numexMarket (numexDetStrategy h₁ h₂ h₃) 4 (mkOmega b₀ b₁ b₂ true) =
          (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
            innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
            innovation numexMarket 2 (mkOmega b₀ b₁ b₂ true) ![h₁, h₂, h₃]) +
          innovation numexMarket 3 (Function.update (mkOmega b₀ b₁ b₂ true) 3 true)
            ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)] := by
      rw [cashAccount_numexDetStrategy_four,
        innovation_zero_congr (mkOmega b₀ b₁ b₂ true) (mkOmega b₀ true true true) rfl,
        innovation_one_congr (mkOmega b₀ b₁ b₂ true) (mkOmega b₀ b₁ true true) rfl rfl]
      have hupd : Function.update (mkOmega b₀ b₁ b₂ true) 3 true = mkOmega b₀ b₁ b₂ true := by
        ext i; fin_cases i <;> rfl
      rw [hupd]
      ring
    have hc_f :
        z + cashAccount numexMarket (numexDetStrategy h₁ h₂ h₃) 4 (mkOmega b₀ b₁ b₂ false) =
          (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
            innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
            innovation numexMarket 2 (mkOmega b₀ b₁ b₂ true) ![h₁, h₂, h₃]) +
          innovation numexMarket 3 (Function.update (mkOmega b₀ b₁ b₂ true) 3 false)
            ![h₁, h₂, h₃, -(h₁ + h₂ + h₃)] := by
      rw [cashAccount_numexDetStrategy_four,
        innovation_zero_congr (mkOmega b₀ b₁ b₂ false) (mkOmega b₀ true true true) rfl,
        innovation_one_congr (mkOmega b₀ b₁ b₂ false) (mkOmega b₀ b₁ true true) rfl rfl,
        innovation_two_congr (mkOmega b₀ b₁ b₂ false) (mkOmega b₀ b₁ b₂ true) rfl rfl rfl]
      have hupd : Function.update (mkOmega b₀ b₁ b₂ true) 3 false = mkOmega b₀ b₁ b₂ false := by
        ext i; fin_cases i <;> rfl
      rw [hupd]
      ring
    rw [hp_t, hp_f, hc_t, hc_f, numexDP3]
    ring
  simp_rw [h_inner]
  have h_step2 : ∀ b₀ b₁ : Bool,
      (∑ b₂ : Bool,
        numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} * numexStepMeasure.real {b₂} *
          numexDP3 (mkOmega b₀ b₁ b₂ true)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
              innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
              innovation numexMarket 2 (mkOmega b₀ b₁ b₂ true) ![h₁, h₂, h₃]) h₁ h₂ h₃) ≤
      numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} *
        numexDP2 N (mkOmega b₀ b₁ true true)
          (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
            innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂]) h₁ h₂ := by
    intro b₀ b₁
    rw [Fintype.sum_bool, numexStepMeasure_real_singleton true,
      numexStepMeasure_real_singleton false, numexDP2]
    simp only [hN, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    have hsup := Finset.le_sup' (fun h₃' ↦
      (77 / 100 : ℝ) *
          numexDP3 (Function.update (mkOmega b₀ b₁ true true) 2 true)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
              innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
              innovation numexMarket 2 (Function.update (mkOmega b₀ b₁ true true) 2 true)
                ![h₁, h₂, h₃']) h₁ h₂ h₃' +
        (23 / 100 : ℝ) *
          numexDP3 (Function.update (mkOmega b₀ b₁ true true) 2 false)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
              innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
              innovation numexMarket 2 (Function.update (mkOmega b₀ b₁ true true) 2 false)
                ![h₁, h₂, h₃']) h₁ h₂ h₃') hh₃
    have hu_t : Function.update (mkOmega b₀ b₁ true true) 2 true = mkOmega b₀ b₁ true true := by
      ext i; fin_cases i <;> rfl
    have hu_f :
        Function.update (mkOmega b₀ b₁ true true) 2 false = mkOmega b₀ b₁ false true := by
      ext i; fin_cases i <;> rfl
    simp only [hu_t, hu_f] at hsup ⊢
    have hp_nn : 0 ≤ numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} := by
      cases b₀ <;> cases b₁ <;>
        simp [numexStepMeasure_real_singleton true, numexStepMeasure_real_singleton false] <;>
        norm_num
    have hmul := mul_le_mul_of_nonneg_left hsup hp_nn
    simp only [mul_add, mul_assoc] at hmul ⊢
    linarith
  have h_step1 : ∀ b₀ : Bool,
      (∑ b₁ : Bool, ∑ b₂ : Bool,
        numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} * numexStepMeasure.real {b₂} *
          numexDP3 (mkOmega b₀ b₁ b₂ true)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
              innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
              innovation numexMarket 2 (mkOmega b₀ b₁ b₂ true) ![h₁, h₂, h₃]) h₁ h₂ h₃) ≤
      numexStepMeasure.real {b₀} *
        numexDP1 N (mkOmega b₀ true true true)
          (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁]) h₁ := by
    intro b₀
    have hsum1 :
        (∑ b₁ : Bool, ∑ b₂ : Bool,
          numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} * numexStepMeasure.real {b₂} *
            numexDP3 (mkOmega b₀ b₁ b₂ true)
              (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
                innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
                innovation numexMarket 2 (mkOmega b₀ b₁ b₂ true) ![h₁, h₂, h₃]) h₁ h₂ h₃) ≤
        ∑ b₁ : Bool,
          numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} *
            numexDP2 N (mkOmega b₀ b₁ true true)
              (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
                innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂]) h₁ h₂ :=
      Finset.sum_le_sum fun b₁ _ ↦ h_step2 b₀ b₁
    refine hsum1.trans ?_
    rw [Fintype.sum_bool, numexStepMeasure_real_singleton true,
      numexStepMeasure_real_singleton false, numexDP1]
    simp only [hN, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
    have hsup := Finset.le_sup' (fun h₂' ↦
      (77 / 100 : ℝ) *
          numexDP2 N (Function.update (mkOmega b₀ true true true) 1 true)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
              innovation numexMarket 1 (Function.update (mkOmega b₀ true true true) 1 true)
                ![h₁, h₂']) h₁ h₂' +
        (23 / 100 : ℝ) *
          numexDP2 N (Function.update (mkOmega b₀ true true true) 1 false)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
              innovation numexMarket 1 (Function.update (mkOmega b₀ true true true) 1 false)
                ![h₁, h₂']) h₁ h₂') hh₂
    have hu_t :
        Function.update (mkOmega b₀ true true true) 1 true = mkOmega b₀ true true true := by
      ext i; fin_cases i <;> rfl
    have hu_f :
        Function.update (mkOmega b₀ true true true) 1 false = mkOmega b₀ false true true := by
      ext i; fin_cases i <;> rfl
    simp only [hu_t, hu_f] at hsup ⊢
    have hp_nn : 0 ≤ numexStepMeasure.real {b₀} := by
      cases b₀ <;>
        simp [numexStepMeasure_real_singleton true, numexStepMeasure_real_singleton false] <;>
        norm_num
    have hmul := mul_le_mul_of_nonneg_left hsup hp_nn
    simp only [mul_add, mul_assoc] at hmul ⊢
    linarith
  have hsum0 :
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} * numexStepMeasure.real {b₂} *
          numexDP3 (mkOmega b₀ b₁ b₂ true)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁] +
              innovation numexMarket 1 (mkOmega b₀ b₁ true true) ![h₁, h₂] +
              innovation numexMarket 2 (mkOmega b₀ b₁ b₂ true) ![h₁, h₂, h₃]) h₁ h₂ h₃) ≤
      ∑ b₀ : Bool,
        numexStepMeasure.real {b₀} *
          numexDP1 N (mkOmega b₀ true true true)
            (z + innovation numexMarket 0 (mkOmega b₀ true true true) ![h₁]) h₁ :=
    Finset.sum_le_sum fun b₀ _ ↦ h_step1 b₀
  refine hsum0.trans ?_
  rw [Fintype.sum_bool, numexStepMeasure_real_singleton true,
    numexStepMeasure_real_singleton false, numexGridValue₀]
  simp only [hN, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
  have hsup := Finset.le_sup' (fun h₁' ↦
    (77 / 100 : ℝ) *
        numexDP1 N (fun _ : Fin 4 ↦ true)
          (z + innovation numexMarket 0 (fun _ : Fin 4 ↦ true) ![h₁']) h₁' +
      (23 / 100 : ℝ) *
        numexDP1 N (fun _ : Fin 4 ↦ false)
          (z + innovation numexMarket 0 (fun _ : Fin 4 ↦ false) ![h₁']) h₁') hh₁
  have hwt : mkOmega true true true true = fun _ : Fin 4 ↦ true := by
    ext i; fin_cases i <;> rfl
  have hwf_dp :
      numexDP1 N (mkOmega false true true true)
          (z + innovation numexMarket 0 (mkOmega false true true true) ![h₁]) h₁ =
        numexDP1 N (fun _ : Fin 4 ↦ false)
          (z + innovation numexMarket 0 (fun _ : Fin 4 ↦ false) ![h₁]) h₁ := by
    rw [innovation_zero_congr (mkOmega false true true true) (fun _ : Fin 4 ↦ false) rfl]
    exact numexDP1_congr N (mkOmega false true true true) (fun _ : Fin 4 ↦ false) rfl _ _
  rw [hwt, hwf_dp]
  linarith

/-- The grid indirect utility dominates direct utility `numexUtility z ≤ numexGridValue₀ N z`
for all `N ≥ 1` and `z : ℝ`. -/
theorem numexUtility_le_numexGridValue₀ {N : ℕ} (hN : 1 ≤ N) (z : ℝ) :
    numexUtility z ≤ numexGridValue₀ N z := by
  have h0 := zero_mem_numexGrid hN
  have h_le := integral_utility_numexDetStrategy_le_numexGridValue₀ hN h0 h0 h0 z
  have h_zero_strat : numexDetStrategy 0 0 0 = 0 := by
    ext t ω
    simp only [numexDetStrategy, strategyFromIncrements_def, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => simp [numexDetInc]
    | n + 5 => rfl
  rw [h_zero_strat] at h_le
  simp only [cashAccount_zero_strategy, add_zero, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at h_le
  exact h_le

/-- Concrete liquidating test strategy buying `1` unit at `t = 1` and selling `1` unit at
`t = 4` (with `H₁ = 1, H₂ = 0, H₃ = 0, H₄ = -1`). -/
def numexTestStrategy : ℕ → (Fin 4 → Bool) → ℝ :=
  numexDetStrategy 1 0 0

/-- `numexTestStrategy` is an admissible liquidating strategy on `numexMarket`. -/
theorem isLiquidatingStrategy_numexTestStrategy :
    IsLiquidatingStrategy numexMarket numexTestStrategy :=
  isLiquidatingStrategy_numexDetStrategy 1 0 0

/-- Exact terminal cash account of `numexTestStrategy`. -/
theorem cashAccount_numexTestStrategy_four (ω : Fin 4 → Bool) :
    cashAccount numexMarket numexTestStrategy 4 ω =
      numexStep 1 ω + numexStep 2 ω + numexStep 3 ω -
        (3 / 10 + Real.exp (-(3 / 100)) / 10) := by
  rw [numexTestStrategy, cashAccount_numexDetStrategy_four]
  have h0 : innovation numexMarket 0 ω ![1] = -numexPrice 1 ω - 1 / 10 := by
    simp [innovation_def, discount_def, numexMarket, numexResilience_apply, numexDepth_apply]
  have h1 : innovation numexMarket 1 ω ![1, 0] = 0 := by
    simp [innovation_def]
  have h2 : innovation numexMarket 2 ω ![1, 0, 0] = 0 := by
    simp [innovation_def]
  have h3 : innovation numexMarket 3 ω ![1, 0, 0, -(1 + 0 + 0)] =
      numexPrice 4 ω - (Real.exp (-(3 / 100)) / 10 + 1 / 5) := by
    simp only [innovation_def, discount_def, numexMarket, numexResilience_apply, numexDepth_apply]
    rw [Fin.sum_univ_four]
    norm_num
  rw [h0, h1, h2, h3, numexPrice_one, numexPrice_four]
  ring

/-- Pathwise lower bound on the terminal cash account of `numexTestStrategy`. -/
theorem cashAccount_numexTestStrategy_four_ge (ω : Fin 4 → Bool) :
    numexStep 1 ω + numexStep 2 ω + numexStep 3 ω - 2 / 5 ≤
      cashAccount numexMarket numexTestStrategy 4 ω := by
  rw [cashAccount_numexTestStrategy_four]
  have hexp : Real.exp (-(3 / 100 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

/-- `numexTestStrategy` generates strictly positive expected terminal cash (`> 1 > 0`). -/
theorem integral_cashAccount_numexTestStrategy_gt_one :
    1 < ∫ ω, cashAccount numexMarket numexTestStrategy 4 ω ∂numexMeasure := by
  have h_le :
      ∫ ω, (numexStep 1 ω + numexStep 2 ω + numexStep 3 ω - 2 / 5) ∂numexMeasure ≤
        ∫ ω, cashAccount numexMarket numexTestStrategy 4 ω ∂numexMeasure :=
    integral_mono Integrable.of_finite Integrable.of_finite cashAccount_numexTestStrategy_four_ge
  have hint1 : Integrable (fun ω ↦ numexStep 1 ω + numexStep 2 ω + numexStep 3 ω) numexMeasure :=
    Integrable.of_finite
  have hint2 : Integrable (fun ω ↦ numexStep 1 ω + numexStep 2 ω) numexMeasure :=
    Integrable.of_finite
  rw [integral_sub hint1 (integrable_const _),
    integral_add hint2 Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_numexStep 1, integral_numexStep 2, integral_numexStep 3] at h_le
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h_le
  linarith

private lemma numexUtility_four_lt_third : numexUtility 4 < 1 / 3 := by
  rw [numexUtility_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hden : 0 < 1 - logistic (-5) := sub_pos.mpr (logistic_lt_one (-5))
  have hpos : 0 < logistic (-5) := logistic_pos (-5)
  have hsig : logistic (4 - 5) < 1 / 3 := by
    rw [logistic_apply]
    have harg : -(4 - 5 : ℝ) = 1 := by norm_num
    rw [harg]
    have he : 2 < Real.exp 1 := two_lt_exp_one
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  rw [div_lt_iff₀ hden]
  linarith

private lemma logistic_neg_five_lt : logistic (-5) < 1 / 33 := by
  rw [logistic_apply, neg_neg]
  have he5_eq : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he5 : (32 : ℝ) < Real.exp 5 := by
    rw [he5_eq]
    have hpow : (2 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

private lemma third_lt_numexUtility_of_ge_four_six {x : ℝ} (hx : 23 / 5 ≤ x) :
    1 / 3 < numexUtility x := by
  have hx_pos : 0 < x := by linarith
  rw [numexUtility_of_pos hx_pos]
  have hden : 0 < 1 - logistic (-5) := sub_pos.mpr (logistic_lt_one (-5))
  have hexp_two_fifths : Real.exp (2 / 5) < 8 / 5 := by
    have h4 : Real.exp (2 / 5) = (Real.exp (1 / 10)) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    calc Real.exp (2 / 5) = (Real.exp (1 / 10)) ^ 4 := h4
      _ < (10 / 9 : ℝ) ^ 4 := pow_lt_pow_left₀ exp_tenth_lt (Real.exp_pos _).le (by norm_num)
      _ < 8 / 5 := by norm_num
  have hsig_hi : 5 / 13 < logistic (x - 5) := by
    rw [logistic_apply]
    have hexp_le : Real.exp (-(x - 5)) < 8 / 5 := by
      calc Real.exp (-(x - 5)) ≤ Real.exp (2 / 5) := Real.exp_le_exp.mpr (by linarith)
        _ < 8 / 5 := hexp_two_fifths
    have h13 : (5 / 13 : ℝ) = 1 / (1 + 8 / 5) := by norm_num
    rw [h13]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hsig_lo := logistic_neg_five_lt
  rw [lt_div_iff₀ hden]
  linarith

private lemma seven_tenths_lt_numexUtility_of_ge_six_six {x : ℝ} (hx : 33 / 5 ≤ x) :
    7 / 10 < numexUtility x := by
  have hx_pos : 0 < x := by linarith
  rw [numexUtility_of_pos hx_pos]
  have hden : 0 < 1 - logistic (-5) := sub_pos.mpr (logistic_lt_one (-5))
  have h3_lt : (3 : ℝ) < Real.exp (8 / 5) := by
    by_contra hle
    push Not at hle
    have hpow5 : (Real.exp (8 / 5)) ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le hle 5
    have h8_eq : (Real.exp (8 / 5)) ^ 5 = (Real.exp 1) ^ 8 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have hpow8 : (2 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num)
    rw [h8_eq] at hpow5
    linarith [show (3 : ℝ) ^ 5 = 243 by norm_num, show (2 : ℝ) ^ 8 = 256 by norm_num]
  have hsig_hi : 3 / 4 < logistic (x - 5) := by
    rw [logistic_apply]
    have hexp_inv : (Real.exp (8 / 5))⁻¹ < 1 / 3 := by
      have hmul := mul_lt_mul_of_pos_right h3_lt (inv_pos.mpr (Real.exp_pos (8 / 5)))
      rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at hmul
      linarith
    have hexp_le : Real.exp (-(x - 5)) < 1 / 3 := by
      calc Real.exp (-(x - 5)) ≤ Real.exp (-(8 / 5)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (8 / 5))⁻¹ := Real.exp_neg (8 / 5)
        _ < 1 / 3 := hexp_inv
    have h34 : (3 / 4 : ℝ) = 1 / (1 + 1 / 3) := by norm_num
    rw [h34]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hsig_lo := logistic_neg_five_lt
  rw [lt_div_iff₀ hden]
  linarith

/-- At initial capital `z = 4`, `numexTestStrategy` strictly outperforms inaction in expected
utility. -/
theorem integral_utility_numexTestStrategy_four_gt :
    numexUtility 4 <
      ∫ ω, numexUtility (4 + cashAccount numexMarket numexTestStrategy 4 ω) ∂numexMeasure := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, numexMeasure_real_singleton, sum_univ_fin4_bool]
  have h_pos_all : ∀ ω : Fin 4 → Bool,
      0 < numexUtility (4 + cashAccount numexMarket numexTestStrategy 4 ω) := by
    intro ω
    have hca := cashAccount_numexTestStrategy_four_ge ω
    have hs1 : -1 ≤ numexStep 1 ω := by rw [numexStep_apply]; split_ifs <;> norm_num
    have hs2 : -1 ≤ numexStep 2 ω := by rw [numexStep_apply]; split_ifs <;> norm_num
    have hs3 : -1 ≤ numexStep 3 ω := by rw [numexStep_apply]; split_ifs <;> norm_num
    rw [← numexUtility_zero]
    exact strictMono_numexUtility (by linarith)
  have h_two_true : ∀ b₀ b₁ b₂ b₃ : Bool, (b₁ = true ∧ b₂ = true) →
      1 / 3 <
        numexUtility
          (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ b₁ b₂ b₃)) := by
    rintro b₀ _ _ b₃ ⟨rfl, rfl⟩
    refine third_lt_numexUtility_of_ge_four_six ?_
    have hca := cashAccount_numexTestStrategy_four_ge (mkOmega b₀ true true b₃)
    have hs3 : -1 ≤ numexStep 3 (mkOmega b₀ true true b₃) := by
      cases b₃ <;> simp [mkOmega, numexStep_apply]
    have hs1 : numexStep 1 (mkOmega b₀ true true b₃) = 1 := rfl
    have hs2 : numexStep 2 (mkOmega b₀ true true b₃) = 1 := rfl
    linarith
  have h_tft : ∀ b₀ : Bool,
      1 / 3 <
        numexUtility
          (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true false true)) := by
    intro b₀
    refine third_lt_numexUtility_of_ge_four_six ?_
    have hca := cashAccount_numexTestStrategy_four_ge (mkOmega b₀ true false true)
    have hs1 : numexStep 1 (mkOmega b₀ true false true) = 1 := rfl
    have hs2 : numexStep 2 (mkOmega b₀ true false true) = -1 := rfl
    have hs3 : numexStep 3 (mkOmega b₀ true false true) = 1 := rfl
    linarith
  have h_ttt : ∀ b₀ : Bool,
      7 / 10 <
        numexUtility
          (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true true true)) := by
    intro b₀
    refine seven_tenths_lt_numexUtility_of_ge_six_six ?_
    have hca := cashAccount_numexTestStrategy_four_ge (mkOmega b₀ true true true)
    have hs1 : numexStep 1 (mkOmega b₀ true true true) = 1 := rfl
    have hs2 : numexStep 2 (mkOmega b₀ true true true) = 1 := rfl
    have hs3 : numexStep 3 (mkOmega b₀ true true true) = 1 := rfl
    linarith
  set c : ℝ :=
    (77 / 100 : ℝ) ^ 3 * (7 / 10) + 2 * (77 / 100) ^ 2 * (23 / 100) * (1 / 3)
  have h_b0 : ∀ b₀ : Bool,
      numexStepMeasure.real {b₀} * c ≤
        ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ b₃ i}) *
            numexUtility
              (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ b₁ b₂ b₃)) := by
    intro b₀
    simp only [Fintype.sum_bool]
    have hp0_nn : 0 ≤ numexStepMeasure.real {b₀} := by
      rw [numexStepMeasure_real_singleton]
      split_ifs <;> norm_num
    have hprob : ∀ b₁ b₂ b₃ : Bool,
        (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ b₃ i}) =
          numexStepMeasure.real {b₀} * numexStepMeasure.real {b₁} *
            numexStepMeasure.real {b₂} * numexStepMeasure.real {b₃} := by
      intro b₁ b₂ b₃
      rw [Fin.prod_univ_four]
      simp [mkOmega, mul_assoc]
    have h_ge_ttt :
        numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 3 * (7 / 10)) ≤
          (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ true true true i}) *
            numexUtility
              (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true true true)) := by
      rw [hprob, numexStepMeasure_real_singleton true]
      simp only [↓reduceIte]
      have hmul :
          numexStepMeasure.real {b₀} * (77 / 100) * (77 / 100) * (77 / 100) * (7 / 10) ≤
            numexStepMeasure.real {b₀} * (77 / 100) * (77 / 100) * (77 / 100) *
              numexUtility
                (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true true true)) :=
        mul_le_mul_of_nonneg_left (h_ttt b₀).le (by positivity)
      linarith [show numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 3 * (7 / 10)) =
        numexStepMeasure.real {b₀} * (77 / 100) * (77 / 100) * (77 / 100) * (7 / 10) by ring]
    have h_ge_ttf :
        numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 2 * (23 / 100) * (1 / 3)) ≤
          (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ true true false i}) *
            numexUtility
              (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true true false)) := by
      rw [hprob, numexStepMeasure_real_singleton true, numexStepMeasure_real_singleton false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hmul :
          numexStepMeasure.real {b₀} * (77 / 100) * (77 / 100) * (23 / 100) * (1 / 3) ≤
            numexStepMeasure.real {b₀} * (77 / 100) * (77 / 100) * (23 / 100) *
              numexUtility
                (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true true false)) :=
        mul_le_mul_of_nonneg_left (h_two_true b₀ true true false ⟨rfl, rfl⟩).le (by positivity)
      linarith [show numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 2 * (23 / 100) * (1 / 3)) =
        numexStepMeasure.real {b₀} * (77 / 100) * (77 / 100) * (23 / 100) * (1 / 3) by ring]
    have h_ge_tft :
        numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 2 * (23 / 100) * (1 / 3)) ≤
          (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ true false true i}) *
            numexUtility
              (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true false true)) := by
      rw [hprob, numexStepMeasure_real_singleton true, numexStepMeasure_real_singleton false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hmul :
          numexStepMeasure.real {b₀} * (77 / 100) * (23 / 100) * (77 / 100) * (1 / 3) ≤
            numexStepMeasure.real {b₀} * (77 / 100) * (23 / 100) * (77 / 100) *
              numexUtility
                (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ true false true)) :=
        mul_le_mul_of_nonneg_left (h_tft b₀).le (by positivity)
      linarith [show numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 2 * (23 / 100) * (1 / 3)) =
        numexStepMeasure.real {b₀} * (77 / 100) * (23 / 100) * (77 / 100) * (1 / 3) by ring]
    have h_rest_nn : ∀ b₁ b₂ b₃ : Bool,
        0 ≤ (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ b₃ i}) *
          numexUtility
            (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ b₁ b₂ b₃)) := by
      intro b₁ b₂ b₃
      refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (h_pos_all _).le
      rw [numexStepMeasure_real_singleton]
      split_ifs <;> norm_num
    have hc_eq :
        numexStepMeasure.real {b₀} * c =
          numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 3 * (7 / 10)) +
            numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 2 * (23 / 100) * (1 / 3)) +
            numexStepMeasure.real {b₀} * ((77 / 100 : ℝ) ^ 2 * (23 / 100) * (1 / 3)) := by
      simp only [c]
      ring
    rw [hc_eq]
    linarith [h_rest_nn true false false, h_rest_nn false true true, h_rest_nn false true false,
      h_rest_nn false false true, h_rest_nn false false false]
  have h_sum_ge :
      c ≤
        ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ b₃ i}) *
            numexUtility
              (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ b₁ b₂ b₃)) := by
    have h_outer :
        (∑ b₀ : Bool, numexStepMeasure.real {b₀} * c) ≤
          ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
            (∏ i : Fin 4, numexStepMeasure.real {mkOmega b₀ b₁ b₂ b₃ i}) *
              numexUtility
                (4 + cashAccount numexMarket numexTestStrategy 4 (mkOmega b₀ b₁ b₂ b₃)) :=
      Finset.sum_le_sum fun b₀ _ ↦ h_b0 b₀
    have h_id : (∑ b₀ : Bool, numexStepMeasure.real {b₀} * c) = c := by
      simp only [Fintype.sum_bool, numexStepMeasure_real_singleton true,
        numexStepMeasure_real_singleton false]
      norm_num
    linarith
  have h_num : (1 / 3 : ℝ) < c := by
    simp only [c]
    norm_num
  calc numexUtility 4 < 1 / 3 := numexUtility_four_lt_third
    _ < c := h_num
    _ ≤ _ := h_sum_ge

/-- On the unit-spaced grid `numexGrid 4` on `[-4, 4]`, the dynamic programming indirect utility
at `z = 4` strictly exceeds direct utility: `numexUtility 4 < numexGridValue₀ 4 4`. -/
theorem numexUtility_four_lt_numexGridValue₀_four :
    numexUtility 4 < numexGridValue₀ 4 4 := by
  have h1 := one_mem_numexGrid_four
  have h0 := zero_mem_numexGrid (by decide : 1 ≤ 4)
  exact lt_of_lt_of_le integral_utility_numexTestStrategy_four_gt
    (integral_utility_numexDetStrategy_le_numexGridValue₀ (by decide : 1 ≤ 4) h1 h0 h0 4)

end GridDynamicProgramming

end Papers.arxiv_2511_12093
