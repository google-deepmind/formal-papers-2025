module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Camellini, Wissam Ghantous,
   Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z.
   Yildirim, "On a Roll Again: Analysis of a Dice Removal Game", arXiv:2512.12262,
   https://arxiv.org/abs/2512.12262v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2512_12262.InitialConsiderations
public import Papers.arxiv_2512_12262.SeriesAndGeneratingFunctions

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Subsequent Throws: Order Statistics of Shifted Geometric Laws

This module formalizes Section 3 ("Subsequent Throws") of Camellini, Ghantous, Lanocita,
Mangiapanello, Miller, Tresch, and Yildirim, *On a Roll Again: Analysis of a Dice Removal Game*
(`arXiv:2512.12262v3`). All proofs are carried out in Lean with standard axioms.

Modeling each `s`-faced die individually, the elimination turn `Z i` of die `i` follows the
shifted geometric distribution `Geom(1 / s)` on `{1, 2, ...}`, which we formalize as
`shiftedGeometricMeasure (diceSuccessProb s)` on `ℕ` and its pushforward `shiftedGeometricRealLaw s`
on `ℝ`. The total duration `Y_n^s` is then `maxThrow Z`, the maximum of `n` i.i.d. copies of this
law. We prove the cumulative distribution function, the probability mass function (both in an
unfactored polynomial form valid for all `s ≥ 1` and in the paper's factored form for `1 < s`),
square-integrability (`MemLp 2`), and the exact alternating binomial formulas for the expected
value, second moment, and variance, connecting directly to `nonRecExpectedValueFormula`,
`nonRecSecondMomentFormula`, and `nonRecVarianceFormula` from `SeriesAndGeneratingFunctions`.

## Main declarations

* `Papers.arxiv_2512_12262.shiftedGeometricMeasure`,
  `Papers.arxiv_2512_12262.shiftedGeometricRealLaw`: shifted geometric distribution on
  `{1, 2, ...}` and its real-valued law for an `s`-faced die, with full CDF, `MemLp 2`, mean
  `s`, second moment `s ^ 2 * (2 - 1 / s)`, and variance `s * (s - 1)` API.
* `Papers.arxiv_2512_12262.vecMax`, `Papers.arxiv_2512_12262.maxThrow`: maximum of a finite
  family of real random variables, with measurability, continuity, monotonicity, and norm/square
  bounds.
* `Papers.arxiv_2512_12262.canonicalGeomSpace`, `Papers.arxiv_2512_12262.canonicalGeomVars`:
  canonical product probability space witnessing an i.i.d. family with law
  `shiftedGeometricRealLaw s`.
* `Papers.arxiv_2512_12262.cdf_maxThrow`,
  `Papers.arxiv_2512_12262.measureReal_maxThrow_le_nat`,
  `Papers.arxiv_2512_12262.measureReal_maxThrow_eq_unfactored`,
  `Papers.arxiv_2512_12262.measureReal_maxThrow_eq`: cumulative distribution function and
  probability mass function of `maxThrow Z`, plus the `s = n = 1` boundary counterexample
  `prop_nonRecDistrib_boundary_s_eq_one`.
* `Papers.arxiv_2512_12262.integrable_maxThrow`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow`,
  `Papers.arxiv_2512_12262.expectedValue_maxThrow_eq_formula`: integrability and exact expected
  value of `maxThrow Z` (both for arbitrary `0 < s` and under `0 < n ≤ s`).
* `Papers.arxiv_2512_12262.memLp_maxThrow`, `Papers.arxiv_2512_12262.evariance_maxThrow_lt_top`,
  `Papers.arxiv_2512_12262.secondMoment_maxThrow`, `Papers.arxiv_2512_12262.variance_maxThrow`:
  finite variance, second moment, and exact variance of `maxThrow Z`.

## Source correspondence

* Section 3, Section 3.1: `shiftedGeometricMeasure`,
  `shiftedGeometricRealLaw`, `vecMax`, `maxThrow`.
* Equation (3.2): `cdf_maxThrow`, `measureReal_maxThrow_le_nat`.
* Proposition 3.1, Equation (3.1):
  `measureReal_maxThrow_eq_unfactored`, `measureReal_maxThrow_eq`,
  `prop_nonRecDistrib_boundary_s_eq_one`.
* Section 3.2, Theorem 3.2, Equation (3.3): `integrable_maxThrow`, `expectedValue_maxThrow`,
  `expectedValue_maxThrow_eq_formula`.
* Section 3.3, Theorem 3.3, Equation (3.4), Equation (3.5): `memLp_maxThrow`,
  `evariance_maxThrow_lt_top`, `secondMoment_maxThrow`, `secondMoment_maxThrow_eq_formula`,
  `variance_maxThrow`, `variance_maxThrow_eq_formula`.

## Formalization Notes

* In Proposition 3.1, Equation (3.1) (`\label{NonRecDistrib}`,
  `arXiv:2512.12262v3`), the statement assumes $s \ge n > 0$ and writes the probability mass
  $\mathbb{P}(Y_n^s = y)$ with the factor $(1 / q^k - 1)$ where $q = 1 - 1/s$. At the boundary
  case $s = n = 1$, every assumption of Proposition 3.1 holds, yet $q = 0$, so the denominator
  $q^k = 0$ vanishes and Lean's totalized expression gives $0$ at $y = 1$ whereas the true mass
  is $\mathbb{P}(Y_1^1 = 1) = 1$ (`prop_nonRecDistrib_boundary_s_eq_one`). Under the extra
  hypothesis $1 < s$ and $1 \le y$, Equation (3.1) holds verbatim (`measureReal_maxThrow_eq`);
  moreover, the unfactored polynomial expression $q^{(y-1)k} - q^{yk}$ from the preceding line
  of the paper's proof holds for all $s \ge n > 0$ and $y \ge 1$, including $s = 1$
  (`measureReal_maxThrow_eq_unfactored`).
-/

public section

namespace Papers.arxiv_2512_12262

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

/-! ### Shifted geometric distribution on `{1, 2, ...}` and real die-turn law -/

/-- The shifted geometric distribution on `ℕ` supported on `{1, 2, ...}`, modeling the turn number
of the first success in independent Bernoulli trials with success probability `p : unitInterval`. -/
noncomputable def shiftedGeometricMeasure (p : unitInterval) : Measure ℕ :=
  (geometricMeasure p).map (· + 1)

/-- Unfolding equation for `shiftedGeometricMeasure`. -/
theorem shiftedGeometricMeasure_def (p : unitInterval) :
    shiftedGeometricMeasure p = (geometricMeasure p).map (· + 1) := by
  rfl

/-- For every success probability `p : unitInterval`, `shiftedGeometricMeasure p` is a probability
measure. -/
instance instIsProbabilityMeasureShiftedGeometricMeasure (p : unitInterval) :
    IsProbabilityMeasure (shiftedGeometricMeasure p) := by
  rw [shiftedGeometricMeasure_def]
  infer_instance

/-- The shifted geometric measure assigns zero mass to `{0}`. -/
@[simp]
theorem shiftedGeometricMeasure_real_zero (p : unitInterval) :
    (shiftedGeometricMeasure p).real {0} = 0 := by
  rw [shiftedGeometricMeasure_def, map_measureReal_apply Measurable.of_discrete (.singleton 0)]
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' ({0} : Set ℕ) = ∅ := by
    ext n; simp
  rw [hpre, measureReal_empty]

/-- For nonzero success probability `p ≠ 0`, the shifted geometric measure assigns probability
`(1 - p) ^ m * p` to `{m + 1}`. -/
theorem shiftedGeometricMeasure_real_succ {p : unitInterval} (hp : p ≠ 0) (m : ℕ) :
    (shiftedGeometricMeasure p).real {m + 1} = (1 - (p : ℝ)) ^ m * (p : ℝ) := by
  rw [shiftedGeometricMeasure_def,
    map_measureReal_apply Measurable.of_discrete (.singleton (m + 1))]
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' ({m + 1} : Set ℕ) = {m} := by
    ext n; simp
  rw [hpre, geometricMeasure_real_singleton hp m]

/-- For nonzero success probability `p ≠ 0` and any positive integer `y ≥ 1`, the shifted geometric
measure assigns probability `(1 - p) ^ (y - 1) * p` to `{y}`. -/
theorem shiftedGeometricMeasure_real_singleton_of_pos {p : unitInterval} (hp : p ≠ 0) {y : ℕ}
    (hy : 1 ≤ y) :
    (shiftedGeometricMeasure p).real {y} = (1 - (p : ℝ)) ^ (y - 1) * (p : ℝ) := by
  conv_lhs => rw [← Nat.sub_add_cancel hy]
  exact shiftedGeometricMeasure_real_succ hp (y - 1)

/-- Cumulative distribution mass of `shiftedGeometricMeasure p` up to `y : ℕ` for `p ≠ 0`:
`(shiftedGeometricMeasure p).real {k | k ≤ y} = 1 - (1 - p) ^ y`. -/
theorem shiftedGeometricMeasure_real_Iic {p : unitInterval} (hp : p ≠ 0) (y : ℕ) :
    (shiftedGeometricMeasure p).real {k | k ≤ y} = 1 - (1 - (p : ℝ)) ^ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · have hzero : {k : ℕ | k ≤ 0} = {0} := by ext k; simp
    rw [hzero, shiftedGeometricMeasure_real_zero, pow_zero, sub_self]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    rw [shiftedGeometricMeasure_def,
      map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' {k : ℕ | k ≤ m + 1} = {k : ℕ | k ≤ m} := by
      ext k; simp
    rw [hpre, TauCeti.Probability.geometricMeasure_real_Iic hp m]

/-- At `p = 1`, the shifted geometric measure is concentrated at `1`. -/
@[simp]
theorem shiftedGeometricMeasure_one :
    shiftedGeometricMeasure (1 : unitInterval) = Measure.dirac 1 := by
  rw [shiftedGeometricMeasure_def, TauCeti.Probability.geometricMeasure_one,
    Measure.map_dirac' Measurable.of_discrete]

/-- Real-valued probability law of the elimination turn of a single `s`-faced die, defined by
casting `shiftedGeometricMeasure (diceSuccessProb s)` from `ℕ` to `ℝ`. -/
noncomputable def shiftedGeometricRealLaw (s : ℕ) : Measure ℝ :=
  (shiftedGeometricMeasure (diceSuccessProb s)).map (Nat.cast : ℕ → ℝ)

/-- Unfolding equation for `shiftedGeometricRealLaw`. -/
theorem shiftedGeometricRealLaw_def (s : ℕ) :
    shiftedGeometricRealLaw s =
      (shiftedGeometricMeasure (diceSuccessProb s)).map (Nat.cast : ℕ → ℝ) := by
  rfl

/-- For every `s : ℕ`, `shiftedGeometricRealLaw s` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureShiftedGeometricRealLaw (s : ℕ) :
    IsProbabilityMeasure (shiftedGeometricRealLaw s) := by
  rw [shiftedGeometricRealLaw_def]
  infer_instance

/-- At `s = 1`, the real die-turn law is the Dirac point mass at `1`. -/
@[simp]
theorem shiftedGeometricRealLaw_one :
    shiftedGeometricRealLaw 1 = Measure.dirac (1 : ℝ) := by
  rw [shiftedGeometricRealLaw_def, diceSuccessProb_one, shiftedGeometricMeasure_one,
    Measure.map_dirac' Measurable.of_discrete, Nat.cast_one]

/-- For `0 < s`, the cumulative distribution function of `shiftedGeometricRealLaw s` vanishes
strictly below `1`. -/
theorem cdf_shiftedGeometricRealLaw_of_lt_one {s : ℕ} (hs : 0 < s) {y : ℝ} (hy : y < 1) :
    ProbabilityTheory.cdf (shiftedGeometricRealLaw s) y = 0 := by
  rw [shiftedGeometricRealLaw_def]
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact Measure.cdf_map_natCast_of_neg _ hy0
  · have hfloor : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
    rw [Measure.cdf_map_natCast _ hy0, hfloor]
    have hIic : (Set.Iic 0 : Set ℕ) = {k : ℕ | k ≤ 0} := rfl
    rw [hIic, shiftedGeometricMeasure_real_Iic (diceSuccessProb_ne_zero hs) 0]
    simp

/-- For `0 < s` and `1 ≤ y`, the cumulative distribution function of `shiftedGeometricRealLaw s`
at `y` equals `1 - (1 - s⁻¹) ^ ⌊y⌋₊`. -/
theorem cdf_shiftedGeometricRealLaw_of_one_le {s : ℕ} (hs : 0 < s) {y : ℝ} (hy : 1 ≤ y) :
    ProbabilityTheory.cdf (shiftedGeometricRealLaw s) y =
      1 - (1 - (s : ℝ)⁻¹) ^ ⌊y⌋₊ := by
  rw [shiftedGeometricRealLaw_def, Measure.cdf_map_natCast _ (by linarith)]
  have hIic : (Set.Iic ⌊y⌋₊ : Set ℕ) = {k : ℕ | k ≤ ⌊y⌋₊} := rfl
  rw [hIic, shiftedGeometricMeasure_real_Iic (diceSuccessProb_ne_zero hs) ⌊y⌋₊,
    coe_diceSuccessProb hs]

/-- At every natural number `y : ℕ` (including `y = 0`), the cumulative distribution function of
`shiftedGeometricRealLaw s` (`0 < s`) equals `1 - (1 - s⁻¹) ^ y`. -/
theorem cdf_shiftedGeometricRealLaw_nat {s : ℕ} (hs : 0 < s) (y : ℕ) :
    ProbabilityTheory.cdf (shiftedGeometricRealLaw s) (y : ℝ) =
      1 - (1 - (s : ℝ)⁻¹) ^ y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [cdf_shiftedGeometricRealLaw_of_lt_one hs]
  · rw [cdf_shiftedGeometricRealLaw_of_one_le hs (by exact_mod_cast hy), Nat.floor_natCast]

/-- For `0 < s`, the identity function is square-integrable (`MemLp id 2`) under
`shiftedGeometricRealLaw s`. -/
theorem memLp_id_shiftedGeometricRealLaw {s : ℕ} (hs : 0 < s) :
    MemLp id 2 (shiftedGeometricRealLaw s) := by
  have hp : diceSuccessProb s ≠ 0 := diceSuccessProb_ne_zero hs
  have hlaw : shiftedGeometricRealLaw s =
      (geometricMeasure (diceSuccessProb s)).map (fun n : ℕ ↦ (n : ℝ) + 1) := by
    rw [shiftedGeometricRealLaw_def, shiftedGeometricMeasure_def,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1; funext n; simp
  rw [hlaw, memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable]
  have hcast : MemLp (Nat.cast : ℕ → ℝ) 2 (geometricMeasure (diceSuccessProb s)) := by
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable,
      integrable_geometricMeasure_iff hp]
    have hq : |1 - (diceSuccessProb s : ℝ)| < 1 := by
      have hpos := diceSuccessProb_pos hs
      have hle : (diceSuccessProb s : ℝ) ≤ 1 := (diceSuccessProb s).2.2
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine ((summable_sq_mul_pow_of_abs_lt_one hq).mul_left
      (diceSuccessProb s : ℝ)).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    ring
  have hadd := hcast.add (memLp_const (1 : ℝ))
  convert hadd using 1
  funext n
  simp

/-- Any random variable with law `shiftedGeometricRealLaw s` (`0 < s`) is square-integrable. -/
theorem memLp_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ} (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) :
    MemLp Z 2 P :=
  hZ.memLp (memLp_id_shiftedGeometricRealLaw hs)

/-- Any random variable with law `shiftedGeometricRealLaw s` (`0 < s`) is integrable. -/
theorem integrable_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) : Integrable Z P := by
  have := hZ.isProbabilityMeasure
  exact (memLp_of_hasLaw_shiftedGeometricRealLaw hs hZ).integrable one_le_two

/-- Any random variable with law `shiftedGeometricRealLaw s` (`0 < s`) has square-integrable
square. -/
theorem integrable_sq_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P :=
  (memLp_two_iff_integrable_sq
    (memLp_of_hasLaw_shiftedGeometricRealLaw hs hZ).aestronglyMeasurable).1
    (memLp_of_hasLaw_shiftedGeometricRealLaw hs hZ)

/-- Any random variable with law `shiftedGeometricRealLaw s` (`0 < s`) almost surely takes
values in positive natural numbers `{1, 2, ...}`. -/
theorem ae_nat_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ} (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ Z ω = (k : ℝ) := by
  let S : Set ℝ := Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))
  have hS_meas : MeasurableSet S := (Set.countable_range _).measurableSet
  have hlaw_ae : ∀ᵐ x ∂(shiftedGeometricRealLaw s), x ∈ S := by
    rw [ae_iff]
    change (shiftedGeometricRealLaw s) Sᶜ = 0
    rw [shiftedGeometricRealLaw_def, shiftedGeometricMeasure_def,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete hS_meas.compl,
      geometricMeasure_eq (diceSuccessProb_ne_zero hs)]
    have hpre : ((Nat.cast : ℕ → ℝ) ∘ (· + 1)) ⁻¹' Sᶜ = ∅ := by
      ext n; simp [S]
    rw [hpre, measure_empty]
  have hZ_ae : ∀ᵐ ω ∂P, Z ω ∈ S := by
    rw [← hZ.map_eq] at hlaw_ae
    exact ae_of_ae_map hZ.aemeasurable hlaw_ae
  refine hZ_ae.mono fun ω ⟨n, hn⟩ ↦ ?_
  exact ⟨n + 1, Nat.succ_pos n, hn.symm⟩

/-- Any random variable with law `shiftedGeometricRealLaw s` (`0 < s`) is almost surely at least
`1`. -/
theorem ae_one_le_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) : ∀ᵐ ω ∂P, 1 ≤ Z ω := by
  refine (ae_nat_of_hasLaw_shiftedGeometricRealLaw hs hZ).mono fun ω ⟨k, hk, hω⟩ ↦ ?_
  rw [hω]; exact_mod_cast hk

/-- Expected value of a random variable with law `shiftedGeometricRealLaw s` (`0 < s`) is `s`. -/
theorem integral_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) : P[Z] = (s : ℝ) := by
  have hlaw : shiftedGeometricRealLaw s =
      (geometricMeasure (diceSuccessProb s)).map (fun n : ℕ ↦ (n : ℝ) + 1) := by
    rw [shiftedGeometricRealLaw_def, shiftedGeometricMeasure_def,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1; funext n; simp
  rw [hZ.integral_eq, hlaw,
    integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable
      continuous_id.aestronglyMeasurable]
  have hint_cast : Integrable (Nat.cast : ℕ → ℝ) (geometricMeasure (diceSuccessProb s)) :=
    TauCeti.Probability.integrable_cast_geometricMeasure
  rw [integral_add hint_cast (integrable_const (1 : ℝ)), integral_const, probReal_univ, one_smul]
  have hcast_eq : ∫ n : ℕ, (n : ℝ) ∂geometricMeasure (diceSuccessProb s) =
      ∫ x : ℝ, x ∂((geometricMeasure (diceSuccessProb s)).map (Nat.cast : ℕ → ℝ)) := by
    rw [integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable
      continuous_id.aestronglyMeasurable]
  rw [hcast_eq, TauCeti.Probability.integral_id_map_cast_geometricMeasure,
    coe_diceSuccessProb hs]
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  field_simp [hs_ne]
  ring

/-- Variance of a random variable with law `shiftedGeometricRealLaw s` (`0 < s`) is
`s * (s - 1)`. -/
theorem variance_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.variance Z P = (s : ℝ) * ((s : ℝ) - 1) := by
  have hcont : Continuous (fun x : ℝ ↦ x + 1) := continuous_id.add continuous_const
  have hlaw : shiftedGeometricRealLaw s =
      ((geometricMeasure (diceSuccessProb s)).map (Nat.cast : ℕ → ℝ)).map
        (fun x : ℝ ↦ x + 1) := by
    rw [shiftedGeometricRealLaw_def, shiftedGeometricMeasure_def,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map hcont.measurable Measurable.of_discrete]
    congr 1; funext n; simp
  rw [hZ.variance_eq, hlaw,
    variance_map aemeasurable_id hcont.measurable.aemeasurable, Function.id_comp]
  have hadd : Var[fun x : ℝ ↦ x + 1;
      (geometricMeasure (diceSuccessProb s)).map (Nat.cast : ℕ → ℝ)] =
      Var[id; (geometricMeasure (diceSuccessProb s)).map (Nat.cast : ℕ → ℝ)] :=
    variance_add_const aestronglyMeasurable_id 1
  rw [hadd, TauCeti.Probability.variance_id_map_cast_geometricMeasure, coe_diceSuccessProb hs]
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  field_simp [hs_ne]

/-- Second moment of a random variable with law `shiftedGeometricRealLaw s` (`0 < s`) is
`s ^ 2 * (2 - 1 / s)`. -/
theorem integral_sq_of_hasLaw_shiftedGeometricRealLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} (hs : 0 < s) {Z : Ω → ℝ}
    (hZ : HasLaw Z (shiftedGeometricRealLaw s) P) :
    P[fun ω ↦ (Z ω) ^ 2] = (s : ℝ) ^ 2 * (2 - 1 / (s : ℝ)) := by
  have hprob : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmem : MemLp Z 2 P := memLp_of_hasLaw_shiftedGeometricRealLaw hs hZ
  have hvar := variance_eq_sub hmem
  rw [variance_of_hasLaw_shiftedGeometricRealLaw hs hZ,
    integral_of_hasLaw_shiftedGeometricRealLaw hs hZ] at hvar
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hsq : P[fun ω ↦ (Z ω) ^ 2] = (s : ℝ) * ((s : ℝ) - 1) + (s : ℝ) ^ 2 := by
    change P[Z ^ 2] = _; linarith
  rw [hsq]
  field_simp [hs_ne]
  ring

/-! ### Maximum of `n` random variables (`vecMax` and `maxThrow`) -/

/-- Maximum entry of a finite real vector `x : Fin n → ℝ`, totalized to `0` when `n = 0`. -/
noncomputable def vecMax {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ x else 0

/-- Unfolding equation for `vecMax`. -/
theorem vecMax_def {n : ℕ} (x : Fin n → ℝ) :
    vecMax x = if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ x else 0 := by
  rfl

/-- For the empty vector (`n = 0`), `vecMax` is `0`. -/
@[simp]
theorem vecMax_zero (x : Fin 0 → ℝ) : vecMax x = 0 := by
  simp [vecMax_def]

/-- When `0 < n`, `vecMax x` equals `Finset.univ.sup'` over `Fin n`. -/
theorem vecMax_eq_sup' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    vecMax x = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  simp [vecMax_def, hn]

/-- Every coordinate of `x : Fin n → ℝ` is bounded above by `vecMax x`. -/
theorem le_vecMax {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : x i ≤ vecMax x := by
  rw [vecMax_eq_sup' i.pos]
  exact Finset.le_sup' x (Finset.mem_univ i)

/-- For `0 < n`, `vecMax x ≤ c` if and only if `x i ≤ c` for every coordinate `i : Fin n`. -/
theorem vecMax_le_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {c : ℝ} :
    vecMax x ≤ c ↔ ∀ i : Fin n, x i ≤ c := by
  rw [vecMax_eq_sup' hn]
  exact ⟨fun h i ↦ (Finset.le_sup' x (Finset.mem_univ i)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- When `0 < n`, the maximum `vecMax x` is attained at some coordinate `i : Fin n`. -/
theorem exists_eq_vecMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = vecMax x := by
  rw [vecMax_eq_sup' hn]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  exact ⟨i, hi.symm⟩

private theorem continuous_finset_sup' {n : ℕ} :
    ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
      Continuous (fun x : Fin n → ℝ ↦ s.sup' hs (fun i ↦ x i)) := by
  classical
  intro s
  induction s using Finset.induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | insert a s has ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using continuous_apply a
      · have hfun : (fun x : Fin n → ℝ ↦
            (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ x i)) =
            fun x ↦ max (x a) (s.sup' hs' (fun i ↦ x i)) := by
          ext x; rw [Finset.sup'_insert]
        rw [hfun]
        exact (continuous_apply a).max (ih hs')

/-- The maximum map `vecMax : (Fin n → ℝ) → ℝ` is continuous for every `n`. -/
theorem continuous_vecMax (n : ℕ) : Continuous (vecMax (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (vecMax (n := 0)) = fun _ ↦ 0 := funext vecMax_zero
    rw [h0]
    exact continuous_const
  · have hn_eq : (vecMax (n := n)) =
        fun x ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := funext (vecMax_eq_sup' hn)
    rw [hn_eq]
    exact continuous_finset_sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- The maximum map `vecMax : (Fin n → ℝ) → ℝ` is measurable for every `n`. -/
theorem measurable_vecMax (n : ℕ) : Measurable (vecMax (n := n)) :=
  (continuous_vecMax n).measurable

/-- The maximum map `vecMax : (Fin n → ℝ) → ℝ` is monotone in the pointwise order. -/
theorem monotone_vecMax (n : ℕ) : Monotone (vecMax (n := n)) := by
  intro x y hxy
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [vecMax_le_iff hn]
    intro i
    exact (hxy i).trans (le_vecMax y i)

/-- If all coordinates of `x : Fin n → ℝ` are nonnegative, then `0 ≤ vecMax x`. -/
theorem nonneg_vecMax_of_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ vecMax x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (hx ⟨0, hn⟩).trans (le_vecMax x ⟨0, hn⟩)

/-- For a nonnegative vector `x : Fin n → ℝ`, `vecMax x ≤ ∑ i : Fin n, x i`. -/
theorem vecMax_le_sum_of_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    vecMax x ≤ ∑ i : Fin n, x i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_vecMax hn x
    rw [← hi]
    exact Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)

/-- For `0 < n` and nonnegative coordinates `0 ≤ x i`,
`(vecMax x) ^ 2 = vecMax (fun i ↦ (x i) ^ 2)`. -/
theorem sq_vecMax_of_nonneg {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (vecMax x) ^ 2 = vecMax (fun i ↦ (x i) ^ 2) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eq_vecMax hn x
    rw [← hi]
    exact le_vecMax (fun j ↦ (x j) ^ 2) i
  · rw [vecMax_le_iff hn]
    intro i
    exact pow_le_pow_left₀ (hx i) (le_vecMax x i) 2

/-- Pointwise maximum `Y_n^s(ω) = max_{i} Z_i(ω)` of `n` random variables `Z : Fin n → Ω → ℝ`. -/
noncomputable def maxThrow {Ω : Type*} {n : ℕ} (Z : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  vecMax (fun i ↦ Z i ω)

/-- Unfolding equation for `maxThrow`. -/
theorem maxThrow_def {Ω : Type*} {n : ℕ} (Z : Fin n → Ω → ℝ) :
    maxThrow Z = fun ω ↦ vecMax (fun i ↦ Z i ω) := by
  rfl

/-- Pointwise evaluation of `maxThrow`. -/
@[simp]
theorem maxThrow_apply {Ω : Type*} {n : ℕ} (Z : Fin n → Ω → ℝ) (ω : Ω) :
    maxThrow Z ω = vecMax (fun i ↦ Z i ω) := by
  rfl

/-- Every coordinate random variable `Z i` is pointwise bounded above by `maxThrow Z`. -/
theorem le_maxThrow {Ω : Type*} {n : ℕ} (Z : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    Z i ω ≤ maxThrow Z ω :=
  le_vecMax (fun j ↦ Z j ω) i

/-- If every coordinate `Z i` is a.e. measurable with respect to `P`, then `maxThrow Z` is a.e.
measurable with respect to `P`. -/
theorem aemeasurable_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Z : Fin n → Ω → ℝ} (hZ : ∀ i, AEMeasurable (Z i) P) :
    AEMeasurable (maxThrow Z) P :=
  (measurable_vecMax n).aemeasurable.comp_aemeasurable (aemeasurable_pi_iff.mpr hZ)

/-! ### Canonical i.i.d. product probability space witness -/

/-- Canonical product probability space
`(Fin n → ℝ, Measure.pi (fun _ ↦ shiftedGeometricRealLaw s))` carrying `n` i.i.d. shifted
geometric random variables for `s`-faced dice. -/
noncomputable def canonicalGeomSpace (n s : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ shiftedGeometricRealLaw s)

/-- Unfolding equation for `canonicalGeomSpace`. -/
theorem canonicalGeomSpace_def (n s : ℕ) :
    canonicalGeomSpace n s = Measure.pi (fun _ : Fin n ↦ shiftedGeometricRealLaw s) := by
  rfl

/-- `canonicalGeomSpace n s` is a probability measure for all `n` and `s`. -/
instance instIsProbabilityMeasureCanonicalGeomSpace (n s : ℕ) :
    IsProbabilityMeasure (canonicalGeomSpace n s) := by
  rw [canonicalGeomSpace_def]
  infer_instance

/-- Coordinate random variables `ω ↦ ω i` on `canonicalGeomSpace n s`. -/
def canonicalGeomVars (n : ℕ) (i : Fin n) (ω : Fin n → ℝ) : ℝ := ω i

/-- Unfolding equation for `canonicalGeomVars`. -/
theorem canonicalGeomVars_def (n : ℕ) (i : Fin n) (ω : Fin n → ℝ) :
    canonicalGeomVars n i ω = ω i := by
  rfl

/-- Pointwise evaluation of `canonicalGeomVars`. -/
@[simp]
theorem canonicalGeomVars_apply (n : ℕ) (i : Fin n) (ω : Fin n → ℝ) :
    canonicalGeomVars n i ω = ω i := by
  rfl

/-- The coordinate variables `canonicalGeomVars n` are mutually independent under
`canonicalGeomSpace n s`. -/
theorem iIndepFun_canonicalGeomVars (n s : ℕ) :
    iIndepFun (canonicalGeomVars n) (canonicalGeomSpace n s) := by
  change iIndepFun (fun i (ω : Fin n → ℝ) ↦ ω i)
    (Measure.pi fun _ : Fin n ↦ shiftedGeometricRealLaw s)
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Each coordinate variable `canonicalGeomVars n i` has law `shiftedGeometricRealLaw s` under
`canonicalGeomSpace n s`. -/
theorem hasLaw_canonicalGeomVars (n s : ℕ) (i : Fin n) :
    HasLaw (canonicalGeomVars n i) (shiftedGeometricRealLaw s) (canonicalGeomSpace n s) := by
  change HasLaw (Function.eval i) (shiftedGeometricRealLaw s)
    (Measure.pi fun _ : Fin n ↦ shiftedGeometricRealLaw s)
  exact (measurePreserving_eval (fun _ : Fin n ↦ shiftedGeometricRealLaw s) i).hasLaw

/-! ### Section 3.1: Cumulative distribution and probability mass function of `maxThrow` -/

/-- Almost everywhere, `maxThrow Z` takes values in `{1, 2, ...}` whenever `0 < n`, `0 < s`,
and every `Z i` has law `shiftedGeometricRealLaw s`. -/
theorem ae_nat_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n s : ℕ}
    (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, 1 ≤ k ∧ maxThrow Z ω = (k : ℝ) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, ∃ k : ℕ, 1 ≤ k ∧ Z i ω = (k : ℝ) :=
    ae_all_iff.2 fun i ↦ ae_nat_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  refine hall.mono fun ω hω ↦ ?_
  obtain ⟨i, hi⟩ := exists_eq_vecMax hn (fun j ↦ Z j ω)
  rcases hω i with ⟨k, hk, hZk⟩
  exact ⟨k, hk, by simpa [maxThrow_apply, ← hi] using hZk⟩

/-- Almost everywhere, `0 ≤ maxThrow Z` whenever `0 < s` and every `Z i` has law
`shiftedGeometricRealLaw s`. -/
theorem ae_nonneg_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n s : ℕ}
    (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ∀ᵐ ω ∂P, 0 ≤ maxThrow Z ω := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ Z i ω :=
    ae_all_iff.2 fun i ↦ ae_one_le_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  refine hall.mono fun ω hω ↦ ?_
  exact nonneg_vecMax_of_nonneg fun i ↦ (by linarith [hω i] : 0 ≤ Z i ω)

/-- Cumulative distribution function of `maxThrow Z` for arbitrary `0 < n` and `0 < s`. -/
theorem cdf_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) (y : ℝ) :
    ProbabilityTheory.cdf (P.map (maxThrow Z)) y =
      if y < 1 then 0 else (1 - (1 - (s : ℝ)⁻¹) ^ ⌊y⌋₊) ^ n := by
  have hm_max : AEMeasurable (maxThrow Z) P :=
    aemeasurable_maxThrow fun i ↦ (hZ i).aemeasurable
  rw [ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply_of_aemeasurable hm_max measurableSet_Iic]
  have hpre : maxThrow Z ⁻¹' Set.Iic y =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), Z i ⁻¹' Set.Iic y := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, maxThrow_apply, vecMax_le_iff hn, Set.mem_iInter,
      Finset.mem_univ, true_implies]
  have hinter : P (⋂ i ∈ (Finset.univ : Finset (Fin n)), Z i ⁻¹' Set.Iic y) =
      ∏ i : Fin n, P (Z i ⁻¹' Set.Iic y) :=
    hindep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_Iic)
  have hreal : P.real (maxThrow Z ⁻¹' Set.Iic y) =
      ∏ i : Fin n, P.real (Z i ⁻¹' Set.Iic y) := by
    rw [hpre, measureReal_def, hinter, ENNReal.toReal_prod]
    rfl
  rw [hreal]
  have hfactor : ∀ i : Fin n, P.real (Z i ⁻¹' Set.Iic y) =
      ProbabilityTheory.cdf (shiftedGeometricRealLaw s) y := fun i ↦ by
    rw [ProbabilityTheory.cdf_eq_real]
    exact (hZ i).measureReal_eq measurableSet_Iic
  simp_rw [hfactor, Finset.prod_const, Finset.card_fin]
  split_ifs with hy
  · rw [cdf_shiftedGeometricRealLaw_of_lt_one hs hy, zero_pow hn.ne']
  · rw [cdf_shiftedGeometricRealLaw_of_one_le hs (not_lt.mp hy)]

/-- Cumulative distribution function of `maxThrow Z` under the game assumption `0 < n ≤ s`. -/
theorem cdf_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) (y : ℝ) :
    ProbabilityTheory.cdf (P.map (maxThrow Z)) y =
      if y < 1 then 0 else (1 - (1 - (s : ℝ)⁻¹) ^ ⌊y⌋₊) ^ n :=
  cdf_maxThrow_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ y

/-- Natural-cutoff tail bound `P.real {ω | maxThrow Z ω ≤ y} = (1 - (1 - s⁻¹) ^ y) ^ n` for all
`y : ℕ` (including `y = 0`), `0 < n`, and `0 < s`. -/
theorem measureReal_maxThrow_le_nat_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) (y : ℕ) :
    P.real {ω | maxThrow Z ω ≤ (y : ℝ)} = (1 - (1 - (s : ℝ)⁻¹) ^ y) ^ n := by
  have hm_max : AEMeasurable (maxThrow Z) P :=
    aemeasurable_maxThrow fun i ↦ (hZ i).aemeasurable
  have hset : {ω | maxThrow Z ω ≤ (y : ℝ)} = maxThrow Z ⁻¹' Set.Iic (y : ℝ) := rfl
  have hcdf : P.real (maxThrow Z ⁻¹' Set.Iic (y : ℝ)) =
      ProbabilityTheory.cdf (P.map (maxThrow Z)) (y : ℝ) := by
    rw [ProbabilityTheory.cdf_eq_real,
      map_measureReal_apply_of_aemeasurable hm_max measurableSet_Iic]
  rw [hset, hcdf, cdf_maxThrow_of_pos hn hs hindep hZ (y : ℝ)]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [hn.ne']
  · have hy1 : ¬ ((y : ℝ) < 1) := not_lt.mpr (Nat.one_le_cast.mpr hy)
    split_ifs
    rw [Nat.floor_natCast]

/-- Natural-cutoff cumulative probability `P.real {ω | maxThrow Z ω ≤ y}` under `0 < n ≤ s`. -/
theorem measureReal_maxThrow_le_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) (y : ℕ) :
    P.real {ω | maxThrow Z ω ≤ (y : ℝ)} = (1 - (1 - (s : ℝ)⁻¹) ^ y) ^ n :=
  measureReal_maxThrow_le_nat_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ y

private theorem one_sub_one_sub_pow_eq_sum_Icc (r : ℝ) (n : ℕ) :
    1 - (1 - r) ^ n =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * r ^ k := by
  have hexp : (1 - r) ^ n = ((-r) + 1) ^ n := by ring
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hexp, add_pow, hrange, Finset.sum_insert (by simp)]
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  suffices hsum :
      (∑ k ∈ Finset.Icc 1 n, (-r) ^ k * (n.choose k : ℝ)) =
        -(∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * r ^ k) by
    linarith
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg : (-r) ^ k = (-1 : ℝ) ^ k * r ^ k := by rw [← mul_pow, neg_one_mul]
  rw [hneg, pow_succ (-1 : ℝ) k]; ring

private theorem ae_mem_range_succ_map_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ∀ᵐ x ∂(P.map (maxThrow Z)), x ∈ Set.range (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) := by
  let S : Set ℝ := Set.range (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ))
  have hS_meas : MeasurableSet S := (Set.countable_range _).measurableSet
  have hm_max : AEMeasurable (maxThrow Z) P :=
    aemeasurable_maxThrow fun i ↦ (hZ i).aemeasurable
  rw [ae_iff]
  change (P.map (maxThrow Z)) Sᶜ = 0
  rw [Measure.map_apply_of_aemeasurable hm_max hS_meas.compl]
  change P {ω | maxThrow Z ω ∉ S} = 0
  rw [← ae_iff]
  refine (ae_nat_maxThrow_of_pos hn hs hZ).mono fun ω ⟨k, hk, hω⟩ ↦ ?_
  exact ⟨k - 1, by dsimp [S]; rw [Nat.sub_add_cancel hk, hω]⟩

private theorem map_maxThrow_eq_sum_dirac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P.map (maxThrow Z) =
      Measure.sum (fun m : ℕ ↦
        (P.map (maxThrow Z)) {((m + 1 : ℕ) : ℝ)} • Measure.dirac ((m + 1 : ℕ) : ℝ)) := by
  ext B hB
  rw [Measure.sum_apply _ hB]
  have hS_ae : ∀ᵐ x ∂(P.map (maxThrow Z)), x ∈ Set.range (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) :=
    ae_mem_range_succ_map_maxThrow hn hs hZ
  have hB_ae : B =ᵐ[P.map (maxThrow Z)] ⋃ m : ℕ, B ∩ {((m + 1 : ℕ) : ℝ)} := by
    filter_upwards [hS_ae] with x hx
    rcases hx with ⟨m, rfl⟩
    simp
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint (B ∩ {((i + 1 : ℕ) : ℝ)}) (B ∩ {((j + 1 : ℕ) : ℝ)}) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hij (Nat.succ_injective (Nat.cast_injective (hx1.2.symm.trans hx2.2)))
  rw [measure_congr hB_ae,
    measure_iUnion hdisj fun m ↦ hB.inter (measurableSet_singleton _)]
  refine tsum_congr fun m ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
  by_cases hm : ((m + 1 : ℕ) : ℝ) ∈ B
  · have hinter : B ∩ {((m + 1 : ℕ) : ℝ)} = {((m + 1 : ℕ) : ℝ)} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hm)
    rw [hinter, Set.indicator_of_mem hm, Pi.one_apply, mul_one]
  · have hinter : B ∩ {((m + 1 : ℕ) : ℝ)} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, rfl⟩
      exact hm h1
    rw [hinter, Set.indicator_of_notMem hm, mul_zero, measure_empty]

/-- Unfactored probability mass formula for `maxThrow Z` at `y ≥ 1`, valid for all `0 < n` and
`0 < s` (including `s = 1` where `q = 1 - 1 / s = 0`). -/
theorem measureReal_maxThrow_eq_unfactored_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P)
    {y : ℕ} (hy : 1 ≤ y) :
    P.real {ω | maxThrow Z ω = (y : ℝ)} =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((1 - (s : ℝ)⁻¹) ^ ((y - 1) * k) - (1 - (s : ℝ)⁻¹) ^ (y * k)) := by
  have hm_max : AEMeasurable (maxThrow Z) P :=
    aemeasurable_maxThrow fun i ↦ (hZ i).aemeasurable
  have hmap_sing : P.real {ω | maxThrow Z ω = (y : ℝ)} =
      (P.map (maxThrow Z)).real {(y : ℝ)} := by
    have hpre : {ω | maxThrow Z ω = (y : ℝ)} = maxThrow Z ⁻¹' {(y : ℝ)} := rfl
    rw [hpre, map_measureReal_apply_of_aemeasurable hm_max (measurableSet_singleton _)]
  have h_ae : ({(y : ℝ)} : Set ℝ) =ᵐ[P.map (maxThrow Z)]
      Set.Iic (y : ℝ) \ Set.Iic (((y - 1 : ℕ) : ℝ)) := by
    filter_upwards [ae_mem_range_succ_map_maxThrow hn hs hZ] with x hx
    rcases hx with ⟨m, rfl⟩
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iic, Nat.cast_inj, Nat.cast_le]
    omega
  have hsub : Set.Iic (((y - 1 : ℕ) : ℝ)) ⊆ Set.Iic (y : ℝ) :=
    Set.Iic_subset_Iic.mpr (by exact_mod_cast Nat.sub_le y 1)
  have h1 : (P.map (maxThrow Z)).real (Set.Iic (y : ℝ)) =
      P.real {ω | maxThrow Z ω ≤ (y : ℝ)} := by
    rw [map_measureReal_apply_of_aemeasurable hm_max measurableSet_Iic]
    rfl
  have h0 : (P.map (maxThrow Z)).real (Set.Iic ((y - 1 : ℕ) : ℝ)) =
      P.real {ω | maxThrow Z ω ≤ ((y - 1 : ℕ) : ℝ)} := by
    rw [map_measureReal_apply_of_aemeasurable hm_max measurableSet_Iic]
    rfl
  rw [hmap_sing, measureReal_congr h_ae, measureReal_sdiff hsub measurableSet_Iic, h1, h0,
    measureReal_maxThrow_le_nat_of_pos hn hs hindep hZ y,
    measureReal_maxThrow_le_nat_of_pos hn hs hindep hZ (y - 1)]
  set q : ℝ := 1 - (s : ℝ)⁻¹
  have hdiff : (1 - q ^ y) ^ n - (1 - q ^ (y - 1)) ^ n =
      (1 - (1 - q ^ (y - 1)) ^ n) - (1 - (1 - q ^ y) ^ n) := by ring
  rw [hdiff, one_sub_one_sub_pow_eq_sum_Icc (q ^ (y - 1)) n,
    one_sub_one_sub_pow_eq_sum_Icc (q ^ y) n, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, ← pow_mul]
  ring

/-- Unfactored probability mass formula for `maxThrow Z` at `y ≥ 1` under `0 < n ≤ s` (valid
including `s = 1`). -/
theorem measureReal_maxThrow_eq_unfactored {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P)
    {y : ℕ} (hy : 1 ≤ y) :
    P.real {ω | maxThrow Z ω = (y : ℝ)} =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((1 - (s : ℝ)⁻¹) ^ ((y - 1) * k) - (1 - (s : ℝ)⁻¹) ^ (y * k)) :=
  measureReal_maxThrow_eq_unfactored_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ hy

private theorem factor_unfactored_diff {s y k : ℕ} (hs : 1 < s) (hy : 1 ≤ y) :
    (1 - (s : ℝ)⁻¹) ^ ((y - 1) * k) - (1 - (s : ℝ)⁻¹) ^ (y * k) =
      (1 - (s : ℝ)⁻¹) ^ (y * k) * (1 / (1 - (s : ℝ)⁻¹) ^ k - 1) := by
  set q : ℝ := 1 - (s : ℝ)⁻¹
  have hq0 : 0 < q := by
    have hlt : (s : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hs)
    dsimp [q]; linarith
  have hqk_ne : q ^ k ≠ 0 := pow_ne_zero k hq0.ne'
  have hyk : y * k = (y - 1) * k + k := by
    calc
      y * k = ((y - 1) + 1) * k := by rw [Nat.sub_add_cancel hy]
      _ = (y - 1) * k + k := by ring
  rw [hyk, pow_add]
  field_simp [hqk_ne]

/-- Factored probability mass formula for `maxThrow Z` at `y ≥ 1` for arbitrary `0 < n` and
`1 < s` (where `q = 1 - s⁻¹ > 0`). -/
theorem measureReal_maxThrow_eq_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 1 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P)
    {y : ℕ} (hy : 1 ≤ y) :
    P.real {ω | maxThrow Z ω = (y : ℝ)} =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 - (s : ℝ)⁻¹) ^ (y * k) *
          (1 / (1 - (s : ℝ)⁻¹) ^ k - 1) := by
  rw [measureReal_maxThrow_eq_unfactored_of_pos hn (lt_trans zero_lt_one hs) hindep hZ hy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [factor_unfactored_diff hs hy]
  ring

/-- Factored probability mass formula for `maxThrow Z` at `y ≥ 1` under `0 < n ≤ s` and
`1 < s`. -/
theorem measureReal_maxThrow_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) (hs : 1 < s)
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) {y : ℕ} (hy : 1 ≤ y) :
    P.real {ω | maxThrow Z ω = (y : ℝ)} =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 - (s : ℝ)⁻¹) ^ (y * k) *
          (1 / (1 - (s : ℝ)⁻¹) ^ k - 1) := by
  rw [measureReal_maxThrow_eq_unfactored hn hns hindep hZ hy]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [factor_unfactored_diff hs hy]
  ring

/-- Boundary counterexample at `s = n = 1`, `y = 1` on
`(canonicalGeomSpace 1 1, canonicalGeomVars 1)`: all standing hypotheses `0 < n ≤ s` hold, yet
`q = 1 - 1⁻¹ = 0` makes the factored denominator `q ^ 1` vanish so the totalized factored sum
evaluates to `0`, whereas the actual probability
`(canonicalGeomSpace 1 1).real {ω | maxThrow (canonicalGeomVars 1) ω = 1}` equals `1`. -/
theorem prop_nonRecDistrib_boundary_s_eq_one :
    (0 < (1 : ℕ) ∧ (1 : ℕ) ≤ 1) ∧
      (1 - (1 : ℝ)⁻¹) ^ 1 = 0 ∧
      (canonicalGeomSpace 1 1).real {ω | maxThrow (canonicalGeomVars 1) ω = (1 : ℝ)} = 1 ∧
      ∑ k ∈ Finset.Icc 1 1,
        ((1 : ℕ).choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 - (1 : ℝ)⁻¹) ^ (1 * k) *
          (1 / (1 - (1 : ℝ)⁻¹) ^ k - 1) = 0 := by
  refine ⟨⟨one_pos, le_rfl⟩, by norm_num, ?_, by simp⟩
  simpa using measureReal_maxThrow_eq_unfactored one_pos le_rfl (iIndepFun_canonicalGeomVars 1 1)
    (hasLaw_canonicalGeomVars 1 1) (y := 1) le_rfl

/-! ### Integrability, `MemLp 2`, and Sections 3.2–3.3 moments of `maxThrow` -/

/-- For any `0 < s`, `maxThrow Z` belongs to `L²(P)` whenever each `Z i` has law
`shiftedGeometricRealLaw s` (without requiring `n ≤ s` or independence). -/
theorem memLp_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n s : ℕ}
    (hs : 0 < s) {Z : Fin n → Ω → ℝ} (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    MemLp (maxThrow Z) 2 P := by
  have hm : AEStronglyMeasurable (maxThrow Z) P :=
    (aemeasurable_maxThrow fun i ↦ (hZ i).aemeasurable).aestronglyMeasurable
  have hsum : MemLp (fun ω ↦ ∑ i : Fin n, Z i ω) 2 P := by
    have h := memLp_finsetSum' Finset.univ
      fun i _ ↦ memLp_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
    convert h using 1; ext ω; simp
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, 1 ≤ Z i ω :=
    ae_all_iff.2 fun i ↦ ae_one_le_of_hasLaw_shiftedGeometricRealLaw hs (hZ i)
  refine hsum.mono' hm ?_
  filter_upwards [hall] with ω hω
  have h0 : ∀ i : Fin n, 0 ≤ Z i ω := fun i ↦ by linarith [hω i]
  have hmax_nonneg : 0 ≤ maxThrow Z ω := nonneg_vecMax_of_nonneg h0
  rw [Real.norm_of_nonneg hmax_nonneg]
  exact vecMax_le_sum_of_nonneg h0

private theorem summable_succ_sq_mul_geom_diff {n s : ℕ} (hs : 0 < s) :
    Summable fun m : ℕ ↦
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((1 - (s : ℝ)⁻¹) ^ (m * k) - (1 - (s : ℝ)⁻¹) ^ ((m + 1) * k)) *
        ((m + 1 : ℕ) : ℝ) ^ 2 := by
  refine summable_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  set q : ℝ := 1 - (s : ℝ)⁻¹
  have hq0 : 0 ≤ q := by
    have hle : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
    dsimp [q]; linarith
  have hq1 : q < 1 := by
    have hpos : (0 : ℝ) < (s : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hs)
    dsimp [q]; linarith
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0 hq1 (Nat.pos_iff_ne_zero.mp hk1)
  have hqk_abs : |q ^ k| < 1 := by rwa [abs_of_nonneg hqk0]
  have hs0 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * (q ^ k) ^ m := by
    have h1 := summable_sq_mul_pow_of_abs_lt_one hqk_abs
    have h2 := (summable_mul_pow_of_abs_lt_one hqk_abs).mul_left (2 : ℝ)
    have h3 := summable_geometric_of_lt_one hqk0 hqk1
    refine ((h1.add h2).add h3).congr fun m ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hs1 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * (q ^ k) ^ (m + 1) :=
    (summable_sq_mul_pow_of_abs_lt_one hqk_abs).comp_injective Nat.succ_injective
  refine ((hs0.sub hs1).mul_left ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1))).congr fun m ↦ ?_
  rw [← pow_mul, ← pow_mul, mul_comm k m, mul_comm k (m + 1)]
  ring

/-- Under `0 < n ≤ s` and i.i.d. `shiftedGeometricRealLaw s`, `maxThrow Z` belongs to `L²(P)`. -/
theorem memLp_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    MemLp (maxThrow Z) 2 P := by
  have hs : 0 < s := lt_of_lt_of_le hn hns
  have hm_max : AEMeasurable (maxThrow Z) P :=
    aemeasurable_maxThrow fun i ↦ (hZ i).aemeasurable
  have hlaw : HasLaw (maxThrow Z) (P.map (maxThrow Z)) P := hasLaw_map hm_max
  refine hlaw.memLp ?_
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id,
    map_maxThrow_eq_sum_dirac hn hs hZ,
    integrable_sum_dirac_iff fun _ ↦ measure_ne_top _ _]
  refine (summable_succ_sq_mul_geom_diff (n := n) hs).congr fun m ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← measureReal_def,
    map_measureReal_apply_of_aemeasurable hm_max (measurableSet_singleton _)]
  have hpre : maxThrow Z ⁻¹' {((m + 1 : ℕ) : ℝ)} =
      {ω | maxThrow Z ω = ((m + 1 : ℕ) : ℝ)} := rfl
  simp only [id_eq]
  rw [hpre, measureReal_maxThrow_eq_unfactored hn hns hindep hZ (Nat.succ_pos m), Finset.sum_mul]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_right]

/-- For any `0 < s`, `maxThrow Z` is integrable whenever each `Z i` has law
`shiftedGeometricRealLaw s`. -/
theorem integrable_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n s : ℕ}
    (hs : 0 < s) {Z : Fin n → Ω → ℝ} (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    Integrable (maxThrow Z) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : maxThrow Z = fun _ ↦ (0 : ℝ) := by ext ω; simp
    rw [hzero]
    exact integrable_zero _ _ _
  · have := (hZ ⟨0, hn⟩).isProbabilityMeasure
    exact (memLp_maxThrow_of_pos hs hZ).integrable one_le_two

/-- Under `0 < n ≤ s` and i.i.d. `shiftedGeometricRealLaw s`, `maxThrow Z` is integrable. -/
theorem integrable_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    Integrable (maxThrow Z) P :=
  (memLp_maxThrow hn hns hindep hZ).integrable one_le_two

/-- For any `0 < s`, `(maxThrow Z) ^ 2` is integrable whenever each `Z i` has law
`shiftedGeometricRealLaw s`. -/
theorem integrable_sq_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n s : ℕ}
    (hs : 0 < s) {Z : Fin n → Ω → ℝ} (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    Integrable (fun ω ↦ (maxThrow Z ω) ^ 2) P :=
  (memLp_two_iff_integrable_sq (memLp_maxThrow_of_pos hs hZ).aestronglyMeasurable).1
    (memLp_maxThrow_of_pos hs hZ)

/-- Under `0 < n ≤ s` and i.i.d. `shiftedGeometricRealLaw s`, `(maxThrow Z) ^ 2` is integrable. -/
theorem integrable_sq_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    Integrable (fun ω ↦ (maxThrow Z ω) ^ 2) P :=
  (memLp_two_iff_integrable_sq
    (memLp_maxThrow hn hns hindep hZ).aestronglyMeasurable).1
    (memLp_maxThrow hn hns hindep hZ)

/-- For any `0 < s`, the extended variance `evariance (maxThrow Z) P` is finite. -/
theorem evariance_maxThrow_lt_top_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.evariance (maxThrow Z) P < ⊤ :=
  evariance_lt_top (memLp_maxThrow_of_pos hs hZ)

/-- Under `0 < n ≤ s` and i.i.d. `shiftedGeometricRealLaw s`, the extended variance
`evariance (maxThrow Z) P` is finite. -/
theorem evariance_maxThrow_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.evariance (maxThrow Z) P < ⊤ :=
  evariance_lt_top (memLp_maxThrow hn hns hindep hZ)

private theorem ae_maxThrow_eq_one_of_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw 1) P) :
    maxThrow Z =ᵐ[P] fun _ ↦ (1 : ℝ) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, Z i ω = 1 :=
    ae_all_iff.2 fun i ↦ by
      have hi := hZ i
      rw [shiftedGeometricRealLaw_one] at hi
      exact hi.ae_eq_of_dirac
  refine hall.mono fun ω hω ↦ ?_
  obtain ⟨i, hi⟩ := exists_eq_vecMax hn (fun j ↦ Z j ω)
  rw [maxThrow_apply, ← hi, hω i]

private theorem integral_comp_maxThrow_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) {g : ℝ → ℝ}
    (hg_meas : Continuous g) (hg_int : Integrable (fun ω ↦ g (maxThrow Z ω)) P) :
    P[fun ω ↦ g (maxThrow Z ω)] =
      ∑' m : ℕ, P.real {ω | maxThrow Z ω = ((m + 1 : ℕ) : ℝ)} * g ((m + 1 : ℕ) : ℝ) := by
  have hm_max : AEMeasurable (maxThrow Z) P :=
    aemeasurable_maxThrow fun i ↦ (hZ i).aemeasurable
  let S : Set ℝ := Set.range (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ))
  have hS_meas : MeasurableSet S := (Set.countable_range _).measurableSet
  have hg_ν : Integrable g (P.map (maxThrow Z)) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hm_max).mpr hg_int
  have hmap_int : P[fun ω ↦ g (maxThrow Z ω)] = ∫ x, g x ∂(P.map (maxThrow Z)) :=
    (integral_map hm_max hg_meas.aestronglyMeasurable).symm
  have hind_ae : S.indicator g =ᵐ[P.map (maxThrow Z)] g :=
    (ae_mem_range_succ_map_maxThrow hn hs hZ).mono fun x hx ↦ Set.indicator_of_mem hx g
  rw [hmap_int, ← integral_congr_ae hind_ae, integral_indicator hS_meas,
    setIntegral_countable g (Set.countable_range _) hg_ν.integrableOn]
  let e : ℕ ≃ S := Equiv.ofInjective (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ))
    fun a b h ↦ Nat.succ_injective (Nat.cast_injective h)
  rw [← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  change (P.map (maxThrow Z)).real {((m + 1 : ℕ) : ℝ)} • g ((m + 1 : ℕ) : ℝ) = _
  rw [smul_eq_mul, map_measureReal_apply_of_aemeasurable hm_max (measurableSet_singleton _)]
  rfl

/-- Alternating binomial expected value identity for `maxThrow Z`, valid for all `0 < n` and
`0 < s` (without requiring `n ≤ s`). -/
theorem expectedValue_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / (1 - (1 - (s : ℝ)⁻¹) ^ k)) := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs1
  · have h_ae := ae_maxThrow_eq_one_of_one hn hZ
    rw [integral_congr_ae h_ae, integral_const, probReal_univ, one_smul,
      ← nonRecExpectedValueFormula_def, Nat.cast_one, inv_one,
      nonRecExpectedValueFormula_at_one hn]
  · have hint : Integrable (maxThrow Z) P := integrable_maxThrow_of_pos hs hZ
    have htsum := integral_comp_maxThrow_eq_tsum hn hs hZ continuous_id hint
    change P[fun ω ↦ id (maxThrow Z ω)] = _
    rw [htsum]
    set q : ℝ := 1 - (s : ℝ)⁻¹
    have hq0 : 0 < q := by
      have hlt : (s : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hs1)
      dsimp [q]; linarith
    have hq1 : q < 1 := by
      have hpos : (0 : ℝ) < (s : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hs)
      dsimp [q]; linarith
    have hterm : ∀ m : ℕ,
        P.real {ω | maxThrow Z ω = ((m + 1 : ℕ) : ℝ)} * id ((m + 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 n,
            ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / q ^ k - 1)) *
              (((m + 1 : ℕ) : ℝ) * (q ^ k) ^ (m + 1)) := fun m ↦ by
      rw [measureReal_maxThrow_eq_of_pos hn hs1 hindep hZ (Nat.succ_pos m), id_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [q]
      rw [← pow_mul, mul_comm k (m + 1)]
      ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hqk0 : 0 < q ^ k := pow_pos hq0 k
      have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hk1)
      have hqk_abs : |q ^ k| < 1 := by rwa [abs_of_pos hqk0]
      have hden : 1 - q ^ k ≠ 0 := by linarith
      rw [tsum_mul_left, tsum_succ_mul_pow_of_abs_lt_one hqk_abs]
      field_simp [hqk0.ne', hden]
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hqk0 : 0 < q ^ k := pow_pos hq0 k
      have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hk1)
      have hqk_abs : |q ^ k| < 1 := by rwa [abs_of_pos hqk0]
      exact ((summable_mul_pow_of_abs_lt_one hqk_abs).comp_injective
        Nat.succ_injective).mul_left _

/-- Expected value of `maxThrow Z` written in terms of `nonRecExpectedValueFormula`, valid for
all `0 < n` and `0 < s`. -/
theorem expectedValue_maxThrow_eq_formula_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] = nonRecExpectedValueFormula n (s : ℝ)⁻¹ := by
  rw [expectedValue_maxThrow_of_pos hn hs hindep hZ, nonRecExpectedValueFormula_def]

/-- Alternating binomial expected value identity for `maxThrow Z` under `0 < n ≤ s`. -/
theorem expectedValue_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / (1 - (1 - (s : ℝ)⁻¹) ^ k)) :=
  expectedValue_maxThrow_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ

/-- Expected value of `maxThrow Z` equals `nonRecExpectedValueFormula n (s : ℝ)⁻¹` under
`0 < n ≤ s`. -/
theorem expectedValue_maxThrow_eq_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[maxThrow Z] = nonRecExpectedValueFormula n (s : ℝ)⁻¹ :=
  expectedValue_maxThrow_eq_formula_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ

/-- Second moment identity for `maxThrow Z`, valid for all `0 < n` and `0 < s` (without
requiring `n ≤ s`). -/
theorem secondMoment_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[fun ω ↦ (maxThrow Z ω) ^ 2] =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((1 + (1 - (s : ℝ)⁻¹) ^ k) / (1 - (1 - (s : ℝ)⁻¹) ^ k) ^ 2) := by
  rcases Nat.eq_or_lt_of_le hs with rfl | hs1
  · have h_ae : (fun ω ↦ (maxThrow Z ω) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      (ae_maxThrow_eq_one_of_one hn hZ).mono fun ω hω ↦ by dsimp only; rw [hω]; norm_num
    rw [integral_congr_ae h_ae, integral_const, probReal_univ, one_smul,
      ← nonRecSecondMomentFormula_def, Nat.cast_one, inv_one,
      nonRecSecondMomentFormula_at_one hn]
  · have hsq_int : Integrable (fun ω ↦ (maxThrow Z ω) ^ 2) P :=
      integrable_sq_maxThrow_of_pos hs hZ
    have htsum := integral_comp_maxThrow_eq_tsum hn hs hZ (continuous_pow 2) hsq_int
    rw [htsum]
    set q : ℝ := 1 - (s : ℝ)⁻¹
    have hq0 : 0 < q := by
      have hlt : (s : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hs1)
      dsimp [q]; linarith
    have hq1 : q < 1 := by
      have hpos : (0 : ℝ) < (s : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hs)
      dsimp [q]; linarith
    have hterm : ∀ m : ℕ,
        P.real {ω | maxThrow Z ω = ((m + 1 : ℕ) : ℝ)} * ((m + 1 : ℕ) : ℝ) ^ 2 =
          ∑ k ∈ Finset.Icc 1 n,
            ((n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) * (1 / q ^ k - 1)) *
              (((m + 1 : ℕ) : ℝ) ^ 2 * (q ^ k) ^ (m + 1)) := fun m ↦ by
      rw [measureReal_maxThrow_eq_of_pos hn hs1 hindep hZ (Nat.succ_pos m), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [q]
      rw [← pow_mul, mul_comm k (m + 1)]
      ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hqk0 : 0 < q ^ k := pow_pos hq0 k
      have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hk1)
      have hqk_abs : |q ^ k| < 1 := by rwa [abs_of_pos hqk0]
      have hden : 1 - q ^ k ≠ 0 := by linarith
      rw [tsum_mul_left, tsum_succ_sq_mul_pow_of_abs_lt_one hqk_abs]
      field_simp [hqk0.ne', hden]
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hqk0 : 0 < q ^ k := pow_pos hq0 k
      have hqk1 : q ^ k < 1 := pow_lt_one₀ hq0.le hq1 (Nat.pos_iff_ne_zero.mp hk1)
      have hqk_abs : |q ^ k| < 1 := by rwa [abs_of_pos hqk0]
      exact ((summable_sq_mul_pow_of_abs_lt_one hqk_abs).comp_injective
        Nat.succ_injective).mul_left _

/-- Second moment of `maxThrow Z` written in terms of `nonRecSecondMomentFormula`, valid for all
`0 < n` and `0 < s`. -/
theorem secondMoment_maxThrow_eq_formula_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[fun ω ↦ (maxThrow Z ω) ^ 2] = nonRecSecondMomentFormula n (s : ℝ)⁻¹ := by
  rw [secondMoment_maxThrow_of_pos hn hs hindep hZ, nonRecSecondMomentFormula_def]

/-- Alternating binomial second moment identity for `maxThrow Z` under `0 < n ≤ s`. -/
theorem secondMoment_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[fun ω ↦ (maxThrow Z ω) ^ 2] =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((1 + (1 - (s : ℝ)⁻¹) ^ k) / (1 - (1 - (s : ℝ)⁻¹) ^ k) ^ 2) :=
  secondMoment_maxThrow_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ

/-- Second moment of `maxThrow Z` equals `nonRecSecondMomentFormula n (s : ℝ)⁻¹` under
`0 < n ≤ s`. -/
theorem secondMoment_maxThrow_eq_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    P[fun ω ↦ (maxThrow Z ω) ^ 2] = nonRecSecondMomentFormula n (s : ℝ)⁻¹ :=
  secondMoment_maxThrow_eq_formula_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ

/-- Alternating binomial variance identity for `maxThrow Z`, valid for all `0 < n` and `0 < s`
(without requiring `n ≤ s`). -/
theorem variance_maxThrow_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.variance (maxThrow Z) P =
      (∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((1 + (1 - (s : ℝ)⁻¹) ^ k) / (1 - (1 - (s : ℝ)⁻¹) ^ k) ^ 2)) -
        (P[maxThrow Z]) ^ 2 := by
  rw [variance_eq_sub (memLp_maxThrow_of_pos hs hZ)]
  change P[fun ω ↦ (maxThrow Z ω) ^ 2] - (P[maxThrow Z]) ^ 2 = _
  rw [secondMoment_maxThrow_of_pos hn hs hindep hZ]

/-- Variance of `maxThrow Z` written in terms of `nonRecVarianceFormula`, valid for all `0 < n`
and `0 < s`. -/
theorem variance_maxThrow_eq_formula_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.variance (maxThrow Z) P = nonRecVarianceFormula n (s : ℝ)⁻¹ := by
  rw [variance_maxThrow_of_pos hn hs hindep hZ, expectedValue_maxThrow_eq_formula_of_pos hn hs
    hindep hZ, ← nonRecSecondMomentFormula_def, nonRecVarianceFormula_def]

/-- Alternating binomial variance identity for `maxThrow Z` under `0 < n ≤ s`. -/
theorem variance_maxThrow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.variance (maxThrow Z) P =
      (∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (-1 : ℝ) ^ (k + 1) *
          ((1 + (1 - (s : ℝ)⁻¹) ^ k) / (1 - (1 - (s : ℝ)⁻¹) ^ k) ^ 2)) -
        (P[maxThrow Z]) ^ 2 :=
  variance_maxThrow_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ

/-- Variance of `maxThrow Z` equals `nonRecVarianceFormula n (s : ℝ)⁻¹` under `0 < n ≤ s`. -/
theorem variance_maxThrow_eq_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) {Z : Fin n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (shiftedGeometricRealLaw s) P) :
    ProbabilityTheory.variance (maxThrow Z) P = nonRecVarianceFormula n (s : ℝ)⁻¹ :=
  variance_maxThrow_eq_formula_of_pos hn (lt_of_lt_of_le hn hns) hindep hZ

end Papers.arxiv_2512_12262
