module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Unbiased Stochastic Quantization and Coordinate-Wise QSGD Quantizer

This module formalizes the unbiased layer-quantization assumption and the stochastic `s`-level
quantizer on `EuclideanSpace ℝ (Fin d)` for `arXiv:2505.08145v2` under standard Lean axioms.

Layer-wise unbiased quantization with relative variance parameter `q_n` is canonically represented
on `EuclideanSpace ℝ (Fin d)` by `Optimization.IsUnbiasedCompressor` from
`PaperLib.Optimization.Compression.Unbiased`. For concrete experiments and implementation, we
construct the coordinate-wise uniform probability space `(0, 1]^d`, the `s`-level stochastic
rounding level `qsgdLevel`, rounding probability `qsgdProb`, coordinate factor `qsgdZeta`, and
vector quantizer `qsgdQuantizer`, and prove joint strong measurability, exact coordinate and vector
error variance formulas, the `Optimization.IsUnbiasedCompressor` certificate with variance bound
`d / (4 * s ^ 2)`, strict antitonicity in `s`, sharpness of the bound, scalar homogeneity
`qsgdQuantizer_smul`, and weighted finite-index unbiased-compressor variance lemmas.

## Main declarations

* `Papers.arxiv_2505_08145.unitIntervalMeasure`, `qsgdMeasure`: uniform probability measure on
  `(0, 1]` and its `d`-fold product measure on `Fin d → ℝ`.
* `Papers.arxiv_2505_08145.qsgdLevel`, `qsgdProb`, `qsgdCoordSign`, `qsgdZeta`: quantization
  bin index, Bernoulli rounding probability, coordinate sign, and stochastic coordinate factor with
  exact Bernoulli law, expectation, and variance on `unitIntervalMeasure`.
* `Papers.arxiv_2505_08145.qsgdQuantizer`, `stronglyMeasurable_uncurry_qsgdQuantizer`,
  `qsgdVarianceBound`, `integral_norm_qsgdQuantizer_sub_sq_eq`,
  `isUnbiasedCompressor_qsgdQuantizer`, `qsgdVarianceBound_strictAnti`,
  `not_isUnbiasedCompressor_qsgdQuantizer_four_one_of_lt`, `qsgdQuantizer_smul`: `s`-level
  stochastic vector quantizer, joint strong measurability, exact error variance,
  `Optimization.IsUnbiasedCompressor` certificate, strict decrease of the variance bound in `s`,
  tightness on `ℝ^4`, and real scalar homogeneity.
* `Papers.arxiv_2505_08145.IsUnbiasedCompressor.memLp_pi_error`,
  `IsUnbiasedCompressor.integral_pi_error_eq_zero`,
  `IsUnbiasedCompressor.integral_pi_inner_error_eq_zero`,
  `IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_eq`,
  `IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_le`,
  `IsUnbiasedCompressor.memLp_prod_pi_sum_smul_sub`,
  `IsUnbiasedCompressor.memLp_prod_pi_add_sum_smul`,
  `IsUnbiasedCompressor.integral_prod_pi_inner_sum_smul_sub_eq_zero`,
  `IsUnbiasedCompressor.integral_prod_pi_norm_add_sum_smul_sub_sq_le`: weighted finite-index
  unbiased-compressor orthogonality, $L^2$ lifting, and variance bounds on product measures.

## Source correspondence

* Section III.B (`Quantization`, Assumption 1, Eqs. 12–13): `Optimization.IsUnbiasedCompressor`
  (re-exported from `PaperLib.Optimization.Compression.Unbiased`).
* Section III.B (`Example for Quantizer`, Eqs. 14–15): `unitIntervalMeasure`, `qsgdMeasure`,
  `qsgdLevel`, `qsgdLevel_lt`, `div_le_self_of_mem_Icc`, `le_succ_div_of_mem_Icc`, `qsgdProb`,
  `qsgdProb_mem_Icc`, `qsgdCoordSign`, `qsgdZeta`, `measureReal_qsgdZeta_eq_succ_div`,
  `measureReal_qsgdZeta_eq_div`, `integral_qsgdZeta`, `integral_qsgdZeta_sub_sq`,
  `integral_qsgdZeta_sub_sq_le`, `qsgdQuantizer`, `stronglyMeasurable_uncurry_qsgdQuantizer`,
  `qsgdVarianceBound`, `integral_norm_qsgdQuantizer_sub_sq_eq`,
  `isUnbiasedCompressor_qsgdQuantizer`, `qsgdVarianceBound_strictAnti`.
* Appendix A (Eq. 42 scalar homogeneity and weighted multi-node error variance):
  `qsgdQuantizer_smul`, `IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_le`,
  `IsUnbiasedCompressor.integral_prod_pi_norm_add_sum_smul_sub_sq_le`.

## Formalization notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2505_08145

/-! ### Uniform Measure on `(0, 1]` and Coordinate Product Measure -/

/-- Lebesgue measure restricted to the half-open unit interval `(0, 1]`, serving as the canonical
single-coordinate uniform randomness source for stochastic rounding. -/
@[expose]
noncomputable def unitIntervalMeasure : Measure ℝ :=
  Measure.restrict volume (Set.Ioc (0 : ℝ) 1)

/-- Definitional unfolding of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = Measure.restrict volume (Set.Ioc (0 : ℝ) 1) :=
  rfl

theorem unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one]

/-- `unitIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure :=
  ⟨unitIntervalMeasure_univ⟩

/-- Under `unitIntervalMeasure`, the cumulative event `(-∞, p]` has measure `ENNReal.ofReal p`
whenever `p ≤ 1`. -/
theorem unitIntervalMeasure_Iic {p : ℝ} (hp : p ≤ 1) :
    unitIntervalMeasure (Set.Iic p) = ENNReal.ofReal p := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨hxp, h0x, _⟩ ↦ ⟨h0x, hxp⟩, fun ⟨h0x, hxp⟩ ↦ ⟨hxp, h0x, hxp.trans hp⟩⟩
  rw [hinter, Real.volume_Ioc, sub_zero]

/-- Under `unitIntervalMeasure`, the real-valued measure of `(-∞, p]` equals `p` for every
`p ∈ [0, 1]`. -/
theorem unitIntervalMeasure_real_Iic {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real (Set.Iic p) = p := by
  rw [measureReal_def, unitIntervalMeasure_Iic hp.2, ENNReal.toReal_ofReal hp.1]

/-- Under `unitIntervalMeasure`, the upper tail `(p, ∞)` has measure `ENNReal.ofReal (1 - p)` for
every `p ∈ [0, 1]`. -/
theorem unitIntervalMeasure_Ioi {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure (Set.Ioi p) = ENNReal.ofReal (1 - p) := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioi]
  have hinter : Set.Ioi p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc p 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨hpx, _, hx1⟩ ↦ ⟨hpx, hx1⟩, fun ⟨hpx, hx1⟩ ↦ ⟨hpx, hp.1.trans_lt hpx, hx1⟩⟩
  rw [hinter, Real.volume_Ioc]

/-- Under `unitIntervalMeasure`, the real-valued measure of `(p, ∞)` equals `1 - p` for every
`p ∈ [0, 1]`. -/
theorem unitIntervalMeasure_real_Ioi {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real (Set.Ioi p) = 1 - p := by
  rw [measureReal_def, unitIntervalMeasure_Ioi hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

/-- Expectation of a threshold step function `u ↦ if u ≤ p then c₁ else c₂` under
`unitIntervalMeasure` for `p ∈ [0, 1]`. -/
theorem integral_unitIntervalMeasure_ite_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (c₁ c₂ : ℝ) :
    ∫ u, (if u ≤ p then c₁ else c₂) ∂unitIntervalMeasure = p * c₁ + (1 - p) * c₂ := by
  have hdecomp : (fun u : ℝ ↦ if u ≤ p then c₁ else c₂) =
      fun u ↦ (Set.Iic p).indicator (fun _ ↦ c₁) u + (Set.Ioi p).indicator (fun _ ↦ c₂) u := by
    ext u
    by_cases hup : u ≤ p
    · have hnot : u ∉ Set.Ioi p := not_lt.mpr hup
      simp [Set.mem_Iic.mpr hup, hup, hnot]
    · have hgt : u ∈ Set.Ioi p := lt_of_not_ge hup
      simp [Set.mem_Iic, hup, hgt]
  have hint₁ : Integrable ((Set.Iic p).indicator fun _ : ℝ ↦ c₁) unitIntervalMeasure :=
    (integrable_const c₁).indicator measurableSet_Iic
  have hint₂ : Integrable ((Set.Ioi p).indicator fun _ : ℝ ↦ c₂) unitIntervalMeasure :=
    (integrable_const c₂).indicator measurableSet_Ioi
  rw [hdecomp, integral_add hint₁ hint₂, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, setIntegral_const, setIntegral_const,
    unitIntervalMeasure_real_Iic hp, unitIntervalMeasure_real_Ioi hp, smul_eq_mul, smul_eq_mul]

/-- Product probability measure on `Fin d → ℝ` with independent `unitIntervalMeasure` coordinates,
driving coordinate-wise stochastic rounding in `ℝ^d`. -/
@[expose]
noncomputable def qsgdMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ unitIntervalMeasure

/-- Definitional unfolding of `qsgdMeasure`. -/
theorem qsgdMeasure_def (d : ℕ) :
    qsgdMeasure d = Measure.pi fun _ : Fin d ↦ unitIntervalMeasure :=
  rfl

/-- `qsgdMeasure d` is a probability measure on `Fin d → ℝ` for every dimension `d`. -/
instance instIsProbabilityMeasureQsgdMeasure (d : ℕ) : IsProbabilityMeasure (qsgdMeasure d) := by
  rw [qsgdMeasure_def]
  infer_instance

/-! ### Stochastic QSGD Level, Rounding Probability, Sign, and Coordinate Factor -/

/-- Quantization bin index `l = min ⌊s * a⌋₊ (s - 1)` associated with level count `s` and
normalized magnitude `a`. Clamping at `s - 1` keeps `l < s` even at the upper endpoint `a = 1`. -/
@[expose]
noncomputable def qsgdLevel (s : ℕ) (a : ℝ) : ℕ :=
  min ⌊(s : ℝ) * a⌋₊ (s - 1)

/-- Definitional unfolding of `qsgdLevel`. -/
theorem qsgdLevel_def (s : ℕ) (a : ℝ) :
    qsgdLevel s a = min ⌊(s : ℝ) * a⌋₊ (s - 1) :=
  rfl

@[simp]
theorem qsgdLevel_zero_right (s : ℕ) : qsgdLevel s 0 = 0 := by
  simp [qsgdLevel_def]

@[simp]
theorem qsgdLevel_one_right (s : ℕ) : qsgdLevel s 1 = s - 1 := by
  rw [qsgdLevel_def, mul_one, Nat.floor_natCast]
  exact min_eq_right (Nat.sub_le s 1)

/-- For any positive number of quantization levels `0 < s`, the bin index `qsgdLevel s a` lies
strictly below `s`. -/
theorem qsgdLevel_lt {s : ℕ} (hs : 0 < s) (a : ℝ) : qsgdLevel s a < s :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hs zero_lt_one)

/-- Lower bin-interval bound `(qsgdLevel s a : ℝ) / s ≤ a` for `0 < s` and `a ∈ [0, 1]`. -/
theorem div_le_self_of_mem_Icc {s : ℕ} {a : ℝ} (hs : 0 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (qsgdLevel s a : ℝ) / (s : ℝ) ≤ a := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  rw [div_le_iff₀ hs_pos, mul_comm]
  have hmin : (qsgdLevel s a : ℝ) ≤ (⌊(s : ℝ) * a⌋₊ : ℝ) := by
    exact_mod_cast min_le_left ⌊(s : ℝ) * a⌋₊ (s - 1)
  exact hmin.trans (Nat.floor_le (mul_nonneg (Nat.cast_nonneg s) ha.1))

/-- Upper bin-interval bound `a ≤ (qsgdLevel s a + 1) / s` for `0 < s` and `a ∈ [0, 1]`. -/
theorem le_succ_div_of_mem_Icc {s : ℕ} {a : ℝ} (hs : 0 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    a ≤ ((qsgdLevel s a : ℝ) + 1) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ hs_pos, mul_comm, qsgdLevel_def]
  rcases le_total ⌊(s : ℝ) * a⌋₊ (s - 1) with hle | hge
  · rw [min_eq_left hle]
    exact (Nat.lt_floor_add_one ((s : ℝ) * a)).le
  · rw [min_eq_right hge]
    have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hs
    rw [hcast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg s) ha.2

/-- Fractional position `q(a, s) = s * a - qsgdLevel s a` inside the quantization bin, governing
the probability of rounding up to `(l + 1) / s`. -/
@[expose]
noncomputable def qsgdProb (s : ℕ) (a : ℝ) : ℝ :=
  (s : ℝ) * a - (qsgdLevel s a : ℝ)

/-- Definitional unfolding of `qsgdProb`. -/
theorem qsgdProb_def (s : ℕ) (a : ℝ) :
    qsgdProb s a = (s : ℝ) * a - (qsgdLevel s a : ℝ) :=
  rfl

@[simp]
theorem qsgdProb_zero_right (s : ℕ) : qsgdProb s 0 = 0 := by
  simp [qsgdProb_def]

@[simp]
theorem qsgdProb_one_right {s : ℕ} (hs : 0 < s) : qsgdProb s 1 = 1 := by
  rw [qsgdProb_def, mul_one, qsgdLevel_one_right s]
  have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hs
  linarith

/-- For `0 < s` and `a ∈ [0, 1]`, the rounding probability `qsgdProb s a` lies in `[0, 1]`. -/
theorem qsgdProb_mem_Icc {s : ℕ} {a : ℝ} (hs : 0 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    qsgdProb s a ∈ Set.Icc (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hlo := (div_le_iff₀ hs_pos).mp (div_le_self_of_mem_Icc hs ha)
  have hhi := (le_div_iff₀ hs_pos).mp (le_succ_div_of_mem_Icc hs ha)
  rw [qsgdProb_def]
  exact ⟨by linarith, by linarith⟩

/-- Exact reconstruction of `a` from the lower grid point `qsgdLevel s a / s` and fractional
offset `qsgdProb s a / s` whenever `0 < s`. -/
theorem qsgdLevel_div_add_qsgdProb_div {s : ℕ} (hs : 0 < s) (a : ℝ) :
    (qsgdLevel s a : ℝ) / (s : ℝ) + qsgdProb s a / (s : ℝ) = a := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [qsgdProb_def]
  field_simp [hs_ne]
  ring

/-- Real-valued coordinate sign map returning `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
@[expose]
noncomputable def qsgdCoordSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `qsgdCoordSign`. -/
theorem qsgdCoordSign_def (x : ℝ) :
    qsgdCoordSign x = if 0 < x then 1 else if x < 0 then -1 else 0 :=
  rfl

@[simp]
theorem qsgdCoordSign_zero : qsgdCoordSign 0 = 0 := by
  simp [qsgdCoordSign_def]

theorem qsgdCoordSign_of_pos {x : ℝ} (hx : 0 < x) : qsgdCoordSign x = 1 := by
  simp [qsgdCoordSign_def, hx]

theorem qsgdCoordSign_of_neg {x : ℝ} (hx : x < 0) : qsgdCoordSign x = -1 := by
  have hnot : ¬ (0 < x) := not_lt.mpr hx.le
  simp [qsgdCoordSign_def, hnot, hx]

/-- Polar decomposition `qsgdCoordSign x * |x| = x` for every real scalar `x`. -/
@[simp]
theorem qsgdCoordSign_mul_abs (x : ℝ) : qsgdCoordSign x * |x| = x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [qsgdCoordSign_of_pos hx, one_mul, abs_of_pos hx]
  · simp
  · rw [qsgdCoordSign_of_neg hx, abs_of_neg hx]
    ring

/-- The coordinate sign `qsgdCoordSign x` has absolute value at most `1`. -/
theorem abs_qsgdCoordSign_le_one (x : ℝ) : |qsgdCoordSign x| ≤ 1 := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · simp [qsgdCoordSign_of_pos hx]
  · simp
  · simp [qsgdCoordSign_of_neg hx]

/-- For every nonzero real `x`, `(qsgdCoordSign x) ^ 2 = 1`. -/
theorem sq_qsgdCoordSign_eq_one {x : ℝ} (hx : x ≠ 0) : qsgdCoordSign x ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · norm_num [qsgdCoordSign_of_neg hneg]
  · norm_num [qsgdCoordSign_of_pos hpos]

/-- Stochastic coordinate quantization factor `ζ_i`, rounding up to `(l + 1) / s` when
`u_i ≤ qsgdProb s a` and down to `l / s` otherwise. -/
@[expose]
noncomputable def qsgdZeta (s : ℕ) (u_i : ℝ) (a : ℝ) : ℝ :=
  if u_i ≤ qsgdProb s a then ((qsgdLevel s a : ℝ) + 1) / (s : ℝ)
  else (qsgdLevel s a : ℝ) / (s : ℝ)

/-- Definitional unfolding of `qsgdZeta`. -/
theorem qsgdZeta_def (s : ℕ) (u_i : ℝ) (a : ℝ) :
    qsgdZeta s u_i a =
      if u_i ≤ qsgdProb s a then ((qsgdLevel s a : ℝ) + 1) / (s : ℝ)
      else (qsgdLevel s a : ℝ) / (s : ℝ) :=
  rfl

/-- For `0 < s`, every realization of `qsgdZeta s u_i a` lies in `[0, 1]`. -/
theorem qsgdZeta_mem_Icc {s : ℕ} (hs : 0 < s) (u_i a : ℝ) :
    qsgdZeta s u_i a ∈ Set.Icc (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hlt : qsgdLevel s a + 1 ≤ s := Nat.succ_le_of_lt (qsgdLevel_lt hs a)
  have hhi_succ : ((qsgdLevel s a : ℝ) + 1) / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs_pos]
    exact_mod_cast hlt
  have hhi_base : (qsgdLevel s a : ℝ) / (s : ℝ) ≤ 1 := by
    refine le_trans ?_ hhi_succ
    exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
  rw [qsgdZeta_def]
  split_ifs
  · exact ⟨div_nonneg (by positivity) hs_pos.le, hhi_succ⟩
  · exact ⟨div_nonneg (Nat.cast_nonneg _) hs_pos.le, hhi_base⟩

/-! ### Exact Bernoulli Law, Unbiasedness, and Variance of `qsgdZeta` -/

/-- Under `unitIntervalMeasure`, `qsgdZeta s u a` takes the upper grid value `(l + 1) / s` with
exact probability `qsgdProb s a` for every `0 < s` and `a ∈ [0, 1]`. -/
theorem measureReal_qsgdZeta_eq_succ_div {s : ℕ} {a : ℝ} (hs : 0 < s)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real
        {u | qsgdZeta s u a = ((qsgdLevel s a : ℝ) + 1) / (s : ℝ)} =
      qsgdProb s a := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hneq : (qsgdLevel s a : ℝ) / (s : ℝ) ≠ ((qsgdLevel s a : ℝ) + 1) / (s : ℝ) := by
    intro heq
    have hmul := congrArg (· * (s : ℝ)) heq
    simp only [div_mul_cancel₀ _ hs_ne] at hmul
    linarith
  have hset : {u | qsgdZeta s u a = ((qsgdLevel s a : ℝ) + 1) / (s : ℝ)} =
      Set.Iic (qsgdProb s a) := by
    ext u
    simp only [Set.mem_ofPred_eq, qsgdZeta_def, Set.mem_Iic]
    split_ifs with hle
    · simp [hle]
    · simp [hle, hneq]
  rw [hset, unitIntervalMeasure_real_Iic (qsgdProb_mem_Icc hs ha)]

/-- Under `unitIntervalMeasure`, `qsgdZeta s u a` takes the lower grid value `l / s` with exact
probability `1 - qsgdProb s a` for every `0 < s` and `a ∈ [0, 1]`. -/
theorem measureReal_qsgdZeta_eq_div {s : ℕ} {a : ℝ} (hs : 0 < s)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real {u | qsgdZeta s u a = (qsgdLevel s a : ℝ) / (s : ℝ)} =
      1 - qsgdProb s a := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hneq : ((qsgdLevel s a : ℝ) + 1) / (s : ℝ) ≠ (qsgdLevel s a : ℝ) / (s : ℝ) := by
    intro heq
    have hmul := congrArg (· * (s : ℝ)) heq
    simp only [div_mul_cancel₀ _ hs_ne] at hmul
    linarith
  have hset : {u | qsgdZeta s u a = (qsgdLevel s a : ℝ) / (s : ℝ)} =
      Set.Ioi (qsgdProb s a) := by
    ext u
    simp only [Set.mem_ofPred_eq, qsgdZeta_def, Set.mem_Ioi]
    split_ifs with hle
    · simp [not_lt.mpr hle, hneq]
    · simp [lt_of_not_ge hle]
  rw [hset, unitIntervalMeasure_real_Ioi (qsgdProb_mem_Icc hs ha)]

/-- Coordinate unbiasedness: for `0 < s` and `a ∈ [0, 1]`, the expectation of `qsgdZeta s u a`
under `unitIntervalMeasure` equals `a`. -/
theorem integral_qsgdZeta {s : ℕ} {a : ℝ} (hs : 0 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, qsgdZeta s u a ∂unitIntervalMeasure = a := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  simp_rw [qsgdZeta_def]
  rw [integral_unitIntervalMeasure_ite_le (qsgdProb_mem_Icc hs ha), qsgdProb_def]
  field_simp [hs_ne]
  ring

/-- Exact Bernoulli variance of `qsgdZeta s u a` under `unitIntervalMeasure` for `0 < s` and
`a ∈ [0, 1]`. -/
theorem integral_qsgdZeta_sub_sq {s : ℕ} {a : ℝ} (hs : 0 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, (qsgdZeta s u a - a) ^ 2 ∂unitIntervalMeasure =
      qsgdProb s a * (1 - qsgdProb s a) / (s : ℝ) ^ 2 := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hpt : ∀ u : ℝ, (qsgdZeta s u a - a) ^ 2 =
      if u ≤ qsgdProb s a then (((qsgdLevel s a : ℝ) + 1) / (s : ℝ) - a) ^ 2
      else ((qsgdLevel s a : ℝ) / (s : ℝ) - a) ^ 2 := by
    intro u
    rw [qsgdZeta_def]
    split_ifs <;> rfl
  simp_rw [hpt]
  rw [integral_unitIntervalMeasure_ite_le (qsgdProb_mem_Icc hs ha)]
  have hdiff1 : ((qsgdLevel s a : ℝ) + 1) / (s : ℝ) - a = (1 - qsgdProb s a) / (s : ℝ) := by
    rw [qsgdProb_def]
    field_simp [hs_ne]
    ring
  have hdiff2 : (qsgdLevel s a : ℝ) / (s : ℝ) - a = -(qsgdProb s a) / (s : ℝ) := by
    rw [qsgdProb_def]
    field_simp [hs_ne]
    ring
  rw [hdiff1, hdiff2]
  field_simp [hs_ne]
  ring

/-- Uniform coordinate variance bound `∫ (qsgdZeta s u a - a)^2 ≤ 1 / (4 * s^2)` for `0 < s` and
`a ∈ [0, 1]`, attained when `qsgdProb s a = 1 / 2`. -/
theorem integral_qsgdZeta_sub_sq_le {s : ℕ} {a : ℝ} (hs : 0 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, (qsgdZeta s u a - a) ^ 2 ∂unitIntervalMeasure ≤ 1 / (4 * (s : ℝ) ^ 2) := by
  rw [integral_qsgdZeta_sub_sq hs ha]
  have hp : qsgdProb s a * (1 - qsgdProb s a) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (qsgdProb s a - 1 / 2)]
  have hle : qsgdProb s a * (1 - qsgdProb s a) / (s : ℝ) ^ 2 ≤ (1 / 4 : ℝ) / (s : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hp (sq_nonneg (s : ℝ))
  refine hle.trans_eq ?_
  ring

/-! ### Stochastic Vector Quantizer on `EuclideanSpace ℝ (Fin d)` -/

/-- Coordinate-wise `s`-level stochastic quantizer `Q_s : (Fin d → ℝ) → ℝ^d → ℝ^d`, mapping `x`
under uniform coordinate noise `u` to the vector with `i`-th coordinate
`qsgdCoordSign (x_i) * ‖x‖ * qsgdZeta s u_i (|x_i| / ‖x‖)`. -/
@[expose]
noncomputable def qsgdQuantizer {d : ℕ} (s : ℕ) (u : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    qsgdCoordSign (x i) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖)

/-- Definitional unfolding of `qsgdQuantizer`. -/
theorem qsgdQuantizer_def {d : ℕ} (s : ℕ) (u : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    qsgdQuantizer s u x =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
        qsgdCoordSign (x i) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖) :=
  rfl

@[simp]
theorem qsgdQuantizer_apply {d : ℕ} (s : ℕ) (u : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    qsgdQuantizer s u x i = qsgdCoordSign (x i) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖) :=
  rfl

@[simp]
theorem qsgdQuantizer_zero {d : ℕ} (s : ℕ) (u : Fin d → ℝ) :
    qsgdQuantizer s u (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

private lemma abs_coord_div_norm_mem_Icc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i| / ‖x‖ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (abs_nonneg _) (norm_nonneg x), ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [div_le_one hpos]
    have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs] using
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i))
    nlinarith [abs_nonneg (x i)]

private lemma coord_eq_sign_mul_norm_mul_ratio {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    x i = qsgdCoordSign (x i) * ‖x‖ * (|x i| / ‖x‖) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    calc
      x i = qsgdCoordSign (x i) * |x i| := (qsgdCoordSign_mul_abs (x i)).symm
      _ = qsgdCoordSign (x i) * ‖x‖ * (|x i| / ‖x‖) := by
          field_simp [hne]

private lemma measurable_qsgdCoordSign : Measurable qsgdCoordSign := by
  unfold qsgdCoordSign
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma measurable_qsgdLevel (s : ℕ) : Measurable (qsgdLevel s) := by
  unfold qsgdLevel
  have hfl : Measurable fun a : ℝ ↦ ⌊(s : ℝ) * a⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  exact hfl.min measurable_const

private lemma measurable_qsgdProb (s : ℕ) : Measurable (qsgdProb s) := by
  unfold qsgdProb
  exact (measurable_const.mul measurable_id).sub
    (measurable_from_top.comp (measurable_qsgdLevel s))

private lemma measurable_uncurry_qsgdZeta (s : ℕ) :
    Measurable (Function.uncurry (qsgdZeta s)) := by
  have hcond : MeasurableSet {q : ℝ × ℝ | q.1 ≤ qsgdProb s q.2} :=
    measurableSet_le measurable_fst ((measurable_qsgdProb s).comp measurable_snd)
  have hlvl : Measurable fun q : ℝ × ℝ ↦ (qsgdLevel s q.2 : ℝ) :=
    measurable_from_top.comp ((measurable_qsgdLevel s).comp measurable_snd)
  exact Measurable.ite hcond ((hlvl.add measurable_const).div measurable_const)
    (hlvl.div measurable_const)

/-- Joint strong measurability of `(u, x) ↦ qsgdQuantizer s u x` on
`(Fin d → ℝ) × EuclideanSpace ℝ (Fin d)`, enabling product-measure Fubini lifting over random
model updates. -/
theorem stronglyMeasurable_uncurry_qsgdQuantizer (d s : ℕ) :
    StronglyMeasurable (Function.uncurry (qsgdQuantizer (d := d) s)) := by
  refine Measurable.stronglyMeasurable ?_
  have hcoord : ∀ i : Fin d,
      Measurable fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        qsgdCoordSign (p.2 i) * ‖p.2‖ * qsgdZeta s (p.1 i) (|p.2 i| / ‖p.2‖) := by
    intro i
    have hxi : Measurable fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.2 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd
    have hui : Measurable fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ p.1 i :=
      (measurable_pi_apply i).comp measurable_fst
    have hnorm : Measurable fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ ‖p.2‖ :=
      continuous_norm.measurable.comp measurable_snd
    have hratio : Measurable fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ |p.2 i| / ‖p.2‖ :=
      (continuous_abs.measurable.comp hxi).div hnorm
    have hzeta : Measurable fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        qsgdZeta s (p.1 i) (|p.2 i| / ‖p.2‖) :=
      (measurable_uncurry_qsgdZeta s).comp (hui.prodMk hratio)
    exact ((measurable_qsgdCoordSign.comp hxi).mul hnorm).mul hzeta
  have hpi : Measurable fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin d ↦ qsgdCoordSign (p.2 i) * ‖p.2‖ * qsgdZeta s (p.1 i) (|p.2 i| / ‖p.2‖) :=
    measurable_pi_iff.mpr hcoord
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hpi

/-- Strong measurability of `u ↦ qsgdQuantizer s u x` for every fixed vector `x`. -/
theorem stronglyMeasurable_qsgdQuantizer {d : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (fun u : Fin d → ℝ ↦ qsgdQuantizer s u x) :=
  (stronglyMeasurable_uncurry_qsgdQuantizer d s).comp_measurable
    (measurable_id.prodMk measurable_const)

private lemma memLp_qsgdQuantizer {d s : ℕ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun u : Fin d → ℝ ↦ qsgdQuantizer s u x) 2 (qsgdMeasure d) := by
  refine MemLp.of_bound (stronglyMeasurable_qsgdQuantizer s x).aestronglyMeasurable
    (Real.sqrt d * ‖x‖) (ae_of_all _ fun u ↦ ?_)
  have hsq : ‖qsgdQuantizer s u x‖ ^ 2 ≤ (Real.sqrt d * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, ‖qsgdQuantizer s u x i‖ ^ 2
        ≤ ∑ _ : Fin d, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, qsgdQuantizer_apply]
          have hzeta := qsgdZeta_mem_Icc hs (u i) (|x i| / ‖x‖)
          have habs : |qsgdCoordSign (x i) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖)| ≤ ‖x‖ := by
            rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg x), abs_of_nonneg hzeta.1]
            calc
              |qsgdCoordSign (x i)| * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖)
                ≤ 1 * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (abs_qsgdCoordSign_le_one (x i)) (norm_nonneg x))
                    hzeta.1
              _ ≤ 1 * ‖x‖ * 1 :=
                  mul_le_mul_of_nonneg_left hzeta.2 (by positivity)
              _ = ‖x‖ := by ring
          nlinarith [abs_nonneg (qsgdCoordSign (x i) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖)),
            sq_abs (qsgdCoordSign (x i) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖))]
      _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
  nlinarith [norm_nonneg (qsgdQuantizer s u x),
    mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg x)]

/-! ### Unbiased Compressor Certificate, Variance Monotonicity, and Tightness -/

/-- Relative error-variance upper bound `q = d / (4 * s ^ 2)` of the `s`-level stochastic
quantizer on `ℝ^d`. -/
@[expose]
noncomputable def qsgdVarianceBound (d s : ℕ) : ℝ :=
  (d : ℝ) / (4 * (s : ℝ) ^ 2)

/-- Definitional unfolding of `qsgdVarianceBound`. -/
theorem qsgdVarianceBound_def (d s : ℕ) :
    qsgdVarianceBound d s = (d : ℝ) / (4 * (s : ℝ) ^ 2) :=
  rfl

/-- `qsgdVarianceBound d s` is nonnegative for all `d` and `s`. -/
theorem qsgdVarianceBound_nonneg (d s : ℕ) : 0 ≤ qsgdVarianceBound d s := by
  rw [qsgdVarianceBound_def]
  positivity

/-- For `0 < d` and `0 < s`, `qsgdVarianceBound d s` is strictly positive. -/
theorem qsgdVarianceBound_pos {d s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    0 < qsgdVarianceBound d s := by
  rw [qsgdVarianceBound_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  positivity

/-- Exact closed-form mean-squared quantization error of `qsgdQuantizer` on `ℝ^d` for `0 < s`. -/
theorem integral_norm_qsgdQuantizer_sub_sq_eq (d : ℕ) {s : ℕ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u, ‖qsgdQuantizer s u x - x‖ ^ 2 ∂(qsgdMeasure d) =
      (‖x‖ ^ 2 / (s : ℝ) ^ 2) *
        ∑ i : Fin d, qsgdProb s (|x i| / ‖x‖) * (1 - qsgdProb s (|x i| / ‖x‖)) := by
  have hsub_mem : MemLp (fun u : Fin d → ℝ ↦ qsgdQuantizer s u x - x) 2 (qsgdMeasure d) :=
    (memLp_qsgdQuantizer hs x).sub (memLp_const x)
  have hcoord_int : ∀ i : Fin d,
      Integrable (fun u : Fin d → ℝ ↦ ‖(qsgdQuantizer s u x - x) i‖ ^ 2) (qsgdMeasure d) := by
    intro i
    have hproj : MemLp (fun u : Fin d → ℝ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
        (qsgdQuantizer s u x - x)) 2 (qsgdMeasure d) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hsub_mem
    exact (memLp_two_iff_integrable_sq_norm hproj.aestronglyMeasurable).mp hproj
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt : ∀ u : Fin d → ℝ,
      ‖(qsgdQuantizer s u x - x) i‖ ^ 2 =
        qsgdCoordSign (x i) ^ 2 * ‖x‖ ^ 2 *
          (qsgdZeta s (u i) (|x i| / ‖x‖) - |x i| / ‖x‖) ^ 2 := by
    intro u
    have hdiff : (qsgdQuantizer s u x - x) i =
        qsgdCoordSign (x i) * ‖x‖ * (qsgdZeta s (u i) (|x i| / ‖x‖) - |x i| / ‖x‖) := by
      change qsgdQuantizer s u x i - x i = _
      rw [qsgdQuantizer_apply]
      conv_lhs => rhs; rw [coord_eq_sign_mul_norm_mul_ratio x i]
      ring
    rw [Real.norm_eq_abs, sq_abs, hdiff]
    ring
  simp_rw [hpt]
  have hf_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (qsgdZeta s t (|x i| / ‖x‖) - |x i| / ‖x‖) ^ 2) unitIntervalMeasure := by
    have hm : Measurable fun t : ℝ ↦ (qsgdZeta s t (|x i| / ‖x‖) - |x i| / ‖x‖) ^ 2 :=
      (((measurable_uncurry_qsgdZeta s).comp (measurable_id.prodMk measurable_const)).sub
        measurable_const).pow_const 2
    exact hm.stronglyMeasurable.aestronglyMeasurable
  rw [integral_const_mul, qsgdMeasure_def,
    integral_comp_eval (X := fun _ : Fin d ↦ ℝ) (i := i)
      (f := fun t : ℝ ↦ (qsgdZeta s t (|x i| / ‖x‖) - |x i| / ‖x‖) ^ 2) hf_meas,
    integral_qsgdZeta_sub_sq hs (abs_coord_div_norm_mem_Icc x i)]
  by_cases hxi : x i = 0
  · simp [hxi]
  · rw [sq_qsgdCoordSign_eq_one hxi, one_mul, EuclideanSpace.norm_sq_eq]
    ring

/-- For every dimension `d` and positive level count `0 < s`, `qsgdQuantizer s` is an unbiased
compressor on `EuclideanSpace ℝ (Fin d)` under `qsgdMeasure d` with relative variance parameter
`qsgdVarianceBound d s = d / (4 * s ^ 2)`. -/
theorem isUnbiasedCompressor_qsgdQuantizer (d : ℕ) {s : ℕ} (hs : 0 < s) :
    Optimization.IsUnbiasedCompressor (qsgdQuantizer (d := d) s) (qsgdMeasure d)
      (qsgdVarianceBound d s) := by
  refine ⟨fun x ↦ memLp_qsgdQuantizer hs x, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hint : Integrable (fun u : Fin d → ℝ ↦ qsgdQuantizer s u x) (qsgdMeasure d) :=
      (memLp_qsgdQuantizer hs x).integrable one_le_two
    ext i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ u, qsgdQuantizer s u x ∂(qsgdMeasure d)) = x i
    rw [← hproj]
    change ∫ u : Fin d → ℝ, qsgdQuantizer s u x i ∂(qsgdMeasure d) = x i
    simp_rw [qsgdQuantizer_apply]
    have hzeta_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ qsgdZeta s t (|x i| / ‖x‖)) unitIntervalMeasure :=
      ((measurable_uncurry_qsgdZeta s).comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable
    rw [integral_const_mul, qsgdMeasure_def,
      integral_comp_eval (X := fun _ : Fin d ↦ ℝ) (i := i)
        (f := fun t : ℝ ↦ qsgdZeta s t (|x i| / ‖x‖)) hzeta_meas,
      integral_qsgdZeta hs (abs_coord_div_norm_mem_Icc x i),
      ← coord_eq_sign_mul_norm_mul_ratio x i]
  · rw [integral_norm_qsgdQuantizer_sub_sq_eq d hs x, qsgdVarianceBound_def]
    calc
      (‖x‖ ^ 2 / (s : ℝ) ^ 2) *
          ∑ i : Fin d, qsgdProb s (|x i| / ‖x‖) * (1 - qsgdProb s (|x i| / ‖x‖))
        ≤ (‖x‖ ^ 2 / (s : ℝ) ^ 2) * ∑ _ : Fin d, (1 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
          refine Finset.sum_le_sum fun i _ ↦ ?_
          nlinarith [sq_nonneg (qsgdProb s (|x i| / ‖x‖) - 1 / 2)]
      _ = (d : ℝ) / (4 * (s : ℝ) ^ 2) * ‖x‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Strict antitonicity of `qsgdVarianceBound d s` in the number of quantization levels `s`:
for `0 < d` and `0 < s₁ < s₂`, increasing the level count strictly decreases the variance bound. -/
theorem qsgdVarianceBound_strictAnti {d s₁ s₂ : ℕ} (hd : 0 < d) (hs₁ : 0 < s₁)
    (hs : s₁ < s₂) :
    qsgdVarianceBound d s₂ < qsgdVarianceBound d s₁ := by
  rw [qsgdVarianceBound_def, qsgdVarianceBound_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hs₁_pos : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs_lt : (s₁ : ℝ) < s₂ := Nat.cast_lt.mpr hs
  have hden₁ : 0 < 4 * (s₁ : ℝ) ^ 2 := by positivity
  have hden_lt : 4 * (s₁ : ℝ) ^ 2 < 4 * (s₂ : ℝ) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left hd_pos hden₁ hden_lt

/-- Weak antitonicity of `qsgdVarianceBound d s` for `0 < s₁ ≤ s₂`. -/
theorem qsgdVarianceBound_le_of_le {d s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    qsgdVarianceBound d s₂ ≤ qsgdVarianceBound d s₁ := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [qsgdVarianceBound_def]
    · exact (qsgdVarianceBound_strictAnti hd hs₁ hlt).le

/-- Sharpness of `qsgdVarianceBound` on `ℝ^4` at `s = 1`: `qsgdQuantizer 1` is not an unbiased
`q`-compressor for any `q < qsgdVarianceBound 4 1`, because the all-ones vector attains relative
error variance equal to `qsgdVarianceBound 4 1 = 1`. -/
theorem not_isUnbiasedCompressor_qsgdQuantizer_four_one_of_lt {q : ℝ}
    (hq : q < qsgdVarianceBound 4 1) :
    ¬ Optimization.IsUnbiasedCompressor (qsgdQuantizer (d := 4) 1) (qsgdMeasure 4) q := by
  intro hC
  let x : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun _ ↦ 1
  have hx_coord : ∀ i : Fin 4, x i = 1 := fun _ ↦ rfl
  have hx_norm_sq : ‖x‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hx_coord]
  have hx_norm : ‖x‖ = 2 := by
    nlinarith [norm_nonneg x]
  have hprob : ∀ i : Fin 4, qsgdProb 1 (|x i| / ‖x‖) = 1 / 2 := by
    intro i
    rw [hx_coord i, abs_one, hx_norm, qsgdProb_def, qsgdLevel_def]
    norm_num
  have hvar := integral_norm_qsgdQuantizer_sub_sq_eq 4 zero_lt_one x
  simp only [hprob, hx_norm_sq, Nat.cast_one] at hvar
  have hle := hC.integral_norm_sub_sq_le x
  rw [hvar, hx_norm_sq] at hle
  rw [qsgdVarianceBound_def] at hq
  norm_num at hle hq
  linarith

private lemma qsgdCoordSign_mul_abs_eq (c y : ℝ) :
    qsgdCoordSign (c * y) * |c| = c * qsgdCoordSign y := by
  rcases lt_trichotomy 0 c with hc | rfl | hc
  · rw [abs_of_pos hc]
    rcases lt_trichotomy 0 y with hy | rfl | hy
    · rw [qsgdCoordSign_of_pos (mul_pos hc hy), qsgdCoordSign_of_pos hy, one_mul, mul_one]
    · simp
    · rw [qsgdCoordSign_of_neg (mul_neg_of_pos_of_neg hc hy), qsgdCoordSign_of_neg hy]
      ring
  · simp
  · rw [abs_of_neg hc]
    rcases lt_trichotomy 0 y with hy | rfl | hy
    · rw [qsgdCoordSign_of_neg (mul_neg_of_neg_of_pos hc hy), qsgdCoordSign_of_pos hy]
      ring
    · simp
    · rw [qsgdCoordSign_of_pos (mul_pos_of_neg_of_neg hc hy), qsgdCoordSign_of_neg hy]
      ring

/-- Real scalar homogeneity of `qsgdQuantizer` on `EuclideanSpace ℝ (Fin d)` for every `c : ℝ`. -/
theorem qsgdQuantizer_smul {d s : ℕ} (u : Fin d → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    qsgdQuantizer s u (c • x) = c • qsgdQuantizer s u x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · ext i
    change qsgdQuantizer s u (c • x) i = c * qsgdQuantizer s u x i
    rw [qsgdQuantizer_apply, qsgdQuantizer_apply]
    have hxi : (c • x) i = c * x i := rfl
    have hnorm : ‖c • x‖ = |c| * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    have hratio : |c * x i| / (|c| * ‖x‖) = |x i| / ‖x‖ := by
      rw [abs_mul]
      exact mul_div_mul_left (|x i|) ‖x‖ (abs_ne_zero.mpr hc)
    rw [hxi, hnorm, hratio]
    have hsign := qsgdCoordSign_mul_abs_eq c (x i)
    calc
      qsgdCoordSign (c * x i) * (|c| * ‖x‖) * qsgdZeta s (u i) (|x i| / ‖x‖)
        = (qsgdCoordSign (c * x i) * |c|) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖) := by ring
      _ = (c * qsgdCoordSign (x i)) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖) := by rw [hsign]
      _ = c * (qsgdCoordSign (x i) * ‖x‖ * qsgdZeta s (u i) (|x i| / ‖x‖)) := by ring

/-! ### Weighted Finite-Index Unbiased Compressor Lemmas -/

section WeightedUnbiasedCompressor

open ProbabilityTheory
open scoped InnerProductSpace

private lemma integrable_inner_two {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ν : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) ν :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

/-- On the finite-index product space `μ^ι`, the `i`-th node's compression error
`ξ ↦ C (ξ i) u - u` lies in `L^2(μ^ι)`. -/
theorem IsUnbiasedCompressor.memLp_pi_error
    {Ξ ι H : Type*} [MeasurableSpace Ξ] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} [IsProbabilityMeasure μ]
    (hC : Optimization.IsUnbiasedCompressor C μ α) (i : ι) (u : H) :
    MemLp (fun ξ : ι → Ξ ↦ C (ξ i) u - u) 2 (Measure.pi fun _ : ι ↦ μ) :=
  (hC.memLp_sub u).comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ μ) i)

/-- On the finite-index product space `μ^ι`, each node's compression error has zero mean. -/
theorem IsUnbiasedCompressor.integral_pi_error_eq_zero
    {Ξ ι H : Type*} [MeasurableSpace Ξ] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} [IsProbabilityMeasure μ]
    (hC : Optimization.IsUnbiasedCompressor C μ α) (i : ι) (u : H) :
    ∫ ξ : ι → Ξ, (C (ξ i) u - u) ∂(Measure.pi fun _ : ι ↦ μ) = 0 :=
  (integral_comp_eval (X := fun _ : ι ↦ Ξ) (f := fun x ↦ C x u - u)
    (hC.memLp_sub u).aestronglyMeasurable).trans (hC.integral_sub_eq_zero u)

/-- Cross-node orthogonality of independent compression errors on the product space `μ^ι` for
distinct indices `i ≠ j`. -/
theorem IsUnbiasedCompressor.integral_pi_inner_error_eq_zero
    {Ξ ι H : Type*} [MeasurableSpace Ξ] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} [IsProbabilityMeasure μ]
    (hC : Optimization.IsUnbiasedCompressor C μ α) {i j : ι} (hij : i ≠ j) (u₁ u₂ : H) :
    ∫ ξ : ι → Ξ, ⟪C (ξ i) u₁ - u₁, C (ξ j) u₂ - u₂⟫_ℝ ∂(Measure.pi fun _ : ι ↦ μ) = 0 := by
  let P_nodes : Measure (ι → Ξ) := Measure.pi fun _ : ι ↦ μ
  have hind : (fun ξ : ι → Ξ ↦ ξ i) ⟂ᵢ[P_nodes] (fun ξ ↦ ξ j) :=
    (iIndepFun_pi (μ := fun _ : ι ↦ μ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hij
  have hint_eval (u : H) (k : ι) :
      Integrable (fun x ↦ C x u - u) (P_nodes.map (Function.eval k)) := by
    rw [(measurePreserving_eval (fun _ : ι ↦ μ) k).map_eq]
    exact hC.integrable_sub u
  have hbilin := hind.integral_bilin_comp_comp
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    (hint_eval u₁ i) (hint_eval u₂ j) (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
  dsimp only [P_nodes] at hbilin
  simp only [innerSL_apply_apply ℝ] at hbilin
  rw [hbilin, IsUnbiasedCompressor.integral_pi_error_eq_zero hC i u₁,
    IsUnbiasedCompressor.integral_pi_error_eq_zero hC j u₂, inner_zero_left]

/-- Exact variance decomposition for a finitely weighted sum of independent unbiased compression
errors on the product space `μ^ι`. -/
theorem IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_eq
    {Ξ ι H : Type*} [MeasurableSpace Ξ] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} [IsProbabilityMeasure μ]
    (hC : Optimization.IsUnbiasedCompressor C μ α)
    (S : Finset ι) (wt : ι → ℝ) (v : ι → H) :
    ∫ ξ : ι → Ξ, ‖∑ i ∈ S, wt i • (C (ξ i) (v i) - v i)‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ μ) =
      ∑ i ∈ S, wt i ^ 2 * ∫ ξ, ‖C ξ (v i) - v i‖ ^ 2 ∂μ := by
  let P_nodes : Measure (ι → Ξ) := Measure.pi fun _ : ι ↦ μ
  have herr_mem : ∀ i : ι, MemLp (fun ξ : ι → Ξ ↦ C (ξ i) (v i) - v i) 2 P_nodes :=
    fun i ↦ IsUnbiasedCompressor.memLp_pi_error hC i (v i)
  have hinner_int : ∀ i j : ι,
      Integrable
        (fun ξ : ι → Ξ ↦ (wt i * wt j) * ⟪C (ξ i) (v i) - v i, C (ξ j) (v j) - v j⟫_ℝ)
        P_nodes :=
    fun i j ↦ (integrable_inner_two (herr_mem i) (herr_mem j)).const_mul (wt i * wt j)
  have hnorm_eq : ∀ ξ : ι → Ξ,
      ‖∑ i ∈ S, wt i • (C (ξ i) (v i) - v i)‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S,
          (wt i * wt j) * ⟪C (ξ i) (v i) - v i, C (ξ j) (v j) - v j⟫_ℝ := by
    intro ξ
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, mul_assoc]
  simp_rw [hnorm_eq]
  rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum S fun j _ ↦ hinner_int i j]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum S fun j _ ↦ hinner_int i j, Finset.sum_eq_single_of_mem i hi]
  · rw [integral_const_mul, ← sq]
    simp_rw [real_inner_self_eq_norm_sq]
    congr 1
    exact integral_comp_eval (X := fun _ : ι ↦ Ξ) (f := fun x ↦ ‖C x (v i) - v i‖ ^ 2)
      ((hC.memLp_sub (v i)).aestronglyMeasurable.norm.pow 2)
  · intro j _ hji
    rw [integral_const_mul, IsUnbiasedCompressor.integral_pi_inner_error_eq_zero hC hji.symm
      (v i) (v j), mul_zero]

/-- Variance bound for a finitely weighted sum of independent unbiased compression errors on
`μ^ι`. -/
theorem IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_le
    {Ξ ι H : Type*} [MeasurableSpace Ξ] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} [IsProbabilityMeasure μ]
    (hC : Optimization.IsUnbiasedCompressor C μ α)
    (S : Finset ι) (wt : ι → ℝ) (v : ι → H) :
    ∫ ξ : ι → Ξ, ‖∑ i ∈ S, wt i • (C (ξ i) (v i) - v i)‖ ^ 2 ∂(Measure.pi fun _ : ι ↦ μ) ≤
      α * ∑ i ∈ S, wt i ^ 2 * ‖v i‖ ^ 2 := by
  rw [IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_eq hC S wt v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := mul_le_mul_of_nonneg_left (hC.integral_norm_sub_sq_le (v i)) (sq_nonneg (wt i))
  exact hle.trans_eq (by ring)

/-- Product-`L^2` membership of a finitely weighted sum of compression errors on `P₀ ⊗ μ^ι`. -/
theorem IsUnbiasedCompressor.memLp_prod_pi_sum_smul_sub
    {Ξ ι Ω₀ H : Type*} [MeasurableSpace Ξ] [Fintype ι] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
    [IsProbabilityMeasure μ] (hC : Optimization.IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    (S : Finset ι) (wt : ι → ℝ) {v : ι → Ω₀ → H} (hv : ∀ i ∈ S, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (ι → Ξ) ↦ ∑ i ∈ S, wt i • (C (p.2 i) (v i p.1) - v i p.1))
      2 (P₀.prod (Measure.pi fun _ : ι ↦ μ)) := by
  let P_nodes : Measure (ι → Ξ) := Measure.pi fun _ : ι ↦ μ
  have hterm : ∀ i ∈ S,
      MemLp (fun p : Ω₀ × (ι → Ξ) ↦ wt i • (C (p.2 i) (v i p.1) - v i p.1)) 2
        (P₀.prod P_nodes) := by
    intro i hi
    have hmp : MeasurePreserving (Prod.map id (Function.eval i))
        (P₀.prod P_nodes) (P₀.prod μ) :=
      (MeasurePreserving.id P₀).prod (measurePreserving_eval (fun _ : ι ↦ μ) i)
    exact ((hC.memLp_prod_comp_sub hC_meas (hv i hi)).comp_measurePreserving hmp).const_smul
      (wt i)
  exact memLp_finsetSum S hterm

/-- Product-`L^2` membership of `u ω + ∑ i ∈ S, wt i • C (ξ i) (v i ω)` on `P₀ ⊗ μ^ι`. -/
theorem IsUnbiasedCompressor.memLp_prod_pi_add_sum_smul
    {Ξ ι Ω₀ H : Type*} [MeasurableSpace Ξ] [Fintype ι] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
    [IsProbabilityMeasure μ] (hC : Optimization.IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    (S : Finset ι) (wt : ι → ℝ) {u : Ω₀ → H} {v : ι → Ω₀ → H}
    (hu : MemLp u 2 P₀) (hv : ∀ i ∈ S, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (ι → Ξ) ↦ u p.1 + ∑ i ∈ S, wt i • C (p.2 i) (v i p.1))
      2 (P₀.prod (Measure.pi fun _ : ι ↦ μ)) := by
  let P_nodes : Measure (ι → Ξ) := Measure.pi fun _ : ι ↦ μ
  have hterm : ∀ i ∈ S,
      MemLp (fun p : Ω₀ × (ι → Ξ) ↦ wt i • C (p.2 i) (v i p.1)) 2 (P₀.prod P_nodes) := by
    intro i hi
    have hmp : MeasurePreserving (Prod.map id (Function.eval i))
        (P₀.prod P_nodes) (P₀.prod μ) :=
      (MeasurePreserving.id P₀).prod (measurePreserving_eval (fun _ : ι ↦ μ) i)
    exact ((hC.memLp_prod_comp hC_meas (hv i hi)).comp_measurePreserving hmp).const_smul (wt i)
  exact (hu.comp_fst P_nodes).add (memLp_finsetSum S hterm)

/-- Orthogonality of any `L^2(P₀)` vector `w` against a finitely weighted sum of independent
unbiased compression errors on `P₀ ⊗ μ^ι`. -/
theorem IsUnbiasedCompressor.integral_prod_pi_inner_sum_smul_sub_eq_zero
    {Ξ ι Ω₀ H : Type*} [MeasurableSpace Ξ] [Fintype ι] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
    [IsProbabilityMeasure μ] (hC : Optimization.IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    (S : Finset ι) (wt : ι → ℝ) {w : Ω₀ → H} {v : ι → Ω₀ → H}
    (hw : MemLp w 2 P₀) (hv : ∀ i ∈ S, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (ι → Ξ),
        ⟪w p.1, ∑ i ∈ S, wt i • (C (p.2 i) (v i p.1) - v i p.1)⟫_ℝ
      ∂(P₀.prod (Measure.pi fun _ : ι ↦ μ)) = 0 := by
  let P_nodes : Measure (ι → Ξ) := Measure.pi fun _ : ι ↦ μ
  have hsum_mem := IsUnbiasedCompressor.memLp_prod_pi_sum_smul_sub hC hC_meas S wt hv
  have hint : Integrable (fun p : Ω₀ × (ι → Ξ) ↦
      ⟪w p.1, ∑ i ∈ S, wt i • (C (p.2 i) (v i p.1) - v i p.1)⟫_ℝ) (P₀.prod P_nodes) :=
    integrable_inner_two (hw.comp_fst P_nodes) hsum_mem
  rw [integral_prod _ hint]
  have hinner_zero : ∀ ω : Ω₀,
      ∫ ξ : ι → Ξ, ⟪w ω, ∑ i ∈ S, wt i • (C (ξ i) (v i ω) - v i ω)⟫_ℝ ∂P_nodes = 0 := by
    intro ω
    have hξ_int : ∀ i ∈ S,
        Integrable (fun ξ : ι → Ξ ↦ wt i • (C (ξ i) (v i ω) - v i ω)) P_nodes :=
      fun i _ ↦ ((IsUnbiasedCompressor.memLp_pi_error hC i (v i ω)).integrable one_le_two).smul
        (wt i)
    rw [integral_inner (integrable_finsetSum S hξ_int) (w ω), integral_finsetSum S hξ_int]
    have hsum_zero :
        (∑ i ∈ S, ∫ ξ : ι → Ξ, wt i • (C (ξ i) (v i ω) - v i ω) ∂P_nodes) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_smul, IsUnbiasedCompressor.integral_pi_error_eq_zero hC i (v i ω), smul_zero]
    rw [hsum_zero, inner_zero_right]
  simp_rw [hinner_zero, integral_zero]

/-- Lifted second-moment variance bound on `P₀ ⊗ μ^ι` for an `L^2(P₀)` base vector perturbed by
a finitely weighted sum of independent unbiased compression errors. -/
theorem IsUnbiasedCompressor.integral_prod_pi_norm_add_sum_smul_sub_sq_le
    {Ξ ι Ω₀ H : Type*} [MeasurableSpace Ξ] [Fintype ι] [MeasurableSpace Ω₀]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
    [IsProbabilityMeasure μ] (hC : Optimization.IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    (S : Finset ι) (wt : ι → ℝ) {u : Ω₀ → H} {v : ι → Ω₀ → H}
    (hu : MemLp u 2 P₀) (hv : ∀ i ∈ S, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (ι → Ξ),
        ‖u p.1 + ∑ i ∈ S, wt i • (C (p.2 i) (v i p.1) - v i p.1)‖ ^ 2
      ∂(P₀.prod (Measure.pi fun _ : ι ↦ μ)) ≤
      ∫ ω, ‖u ω‖ ^ 2 ∂P₀ + α * ∑ i ∈ S, wt i ^ 2 * ∫ ω, ‖v i ω‖ ^ 2 ∂P₀ := by
  let P_nodes : Measure (ι → Ξ) := Measure.pi fun _ : ι ↦ μ
  let Δ : Ω₀ × (ι → Ξ) → H :=
    fun p ↦ ∑ i ∈ S, wt i • (C (p.2 i) (v i p.1) - v i p.1)
  have hu_fst_mem : MemLp (fun p : Ω₀ × (ι → Ξ) ↦ u p.1) 2 (P₀.prod P_nodes) :=
    hu.comp_fst P_nodes
  have hΔ_mem : MemLp Δ 2 (P₀.prod P_nodes) :=
    IsUnbiasedCompressor.memLp_prod_pi_sum_smul_sub hC hC_meas S wt hv
  have hint1 : Integrable (fun p : Ω₀ × (ι → Ξ) ↦ ‖u p.1‖ ^ 2) (P₀.prod P_nodes) :=
    (memLp_two_iff_integrable_sq_norm hu_fst_mem.aestronglyMeasurable).mp hu_fst_mem
  have hint2 : Integrable (fun p : Ω₀ × (ι → Ξ) ↦ 2 * ⟪u p.1, Δ p⟫_ℝ) (P₀.prod P_nodes) :=
    (integrable_inner_two hu_fst_mem hΔ_mem).const_mul 2
  have hint3 : Integrable (fun p : Ω₀ × (ι → Ξ) ↦ ‖Δ p‖ ^ 2) (P₀.prod P_nodes) :=
    (memLp_two_iff_integrable_sq_norm hΔ_mem.aestronglyMeasurable).mp hΔ_mem
  have hexpand : ∀ p : Ω₀ × (ι → Ξ),
      ‖u p.1 + Δ p‖ ^ 2 = ‖u p.1‖ ^ 2 + 2 * ⟪u p.1, Δ p⟫_ℝ + ‖Δ p‖ ^ 2 :=
    fun p ↦ norm_add_sq_real (u p.1) (Δ p)
  have hu_eq : ∫ p : Ω₀ × (ι → Ξ), ‖u p.1‖ ^ 2 ∂(P₀.prod P_nodes) = ∫ ω, ‖u ω‖ ^ 2 ∂P₀ := by
    rw [integral_fun_fst (fun ω ↦ ‖u ω‖ ^ 2), probReal_univ, one_smul]
  have hcross_eq : ∫ p : Ω₀ × (ι → Ξ), 2 * ⟪u p.1, Δ p⟫_ℝ ∂(P₀.prod P_nodes) = 0 := by
    rw [integral_const_mul,
      IsUnbiasedCompressor.integral_prod_pi_inner_sum_smul_sub_eq_zero hC hC_meas S wt hu hv,
      mul_zero]
  have hv_sq : ∀ i ∈ S, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) P₀ := fun i hi ↦
    (memLp_two_iff_integrable_sq_norm (hv i hi).aestronglyMeasurable).mp (hv i hi)
  have hbound_int : Integrable (fun ω ↦ α * ∑ i ∈ S, wt i ^ 2 * ‖v i ω‖ ^ 2) P₀ :=
    (integrable_finsetSum S fun i hi ↦ (hv_sq i hi).const_mul (wt i ^ 2)).const_mul α
  have hvar_le :
      ∫ p : Ω₀ × (ι → Ξ), ‖Δ p‖ ^ 2 ∂(P₀.prod P_nodes) ≤
        α * ∑ i ∈ S, wt i ^ 2 * ∫ ω, ‖v i ω‖ ^ 2 ∂P₀ := by
    rw [integral_prod _ hint3]
    calc
      ∫ ω, (∫ ξ : ι → Ξ, ‖Δ (ω, ξ)‖ ^ 2 ∂P_nodes) ∂P₀
        ≤ ∫ ω, (α * ∑ i ∈ S, wt i ^ 2 * ‖v i ω‖ ^ 2) ∂P₀ :=
          integral_mono hint3.integral_prod_left hbound_int fun ω ↦
            IsUnbiasedCompressor.integral_pi_norm_sum_smul_sub_sq_le hC S wt fun i ↦ v i ω
      _ = α * ∑ i ∈ S, wt i ^ 2 * ∫ ω, ‖v i ω‖ ^ 2 ∂P₀ := by
          rw [integral_const_mul,
            integral_finsetSum S fun i hi ↦ (hv_sq i hi).const_mul (wt i ^ 2)]
          simp_rw [integral_const_mul]
  change ∫ p, ‖u p.1 + Δ p‖ ^ 2 ∂(P₀.prod P_nodes) ≤ _
  simp_rw [hexpand]
  rw [integral_add (f := fun p ↦ ‖u p.1‖ ^ 2 + 2 * ⟪u p.1, Δ p⟫_ℝ)
    (g := fun p ↦ ‖Δ p‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2, hu_eq, hcross_eq, add_zero]
  linarith

end WeightedUnbiasedCompressor

end Papers.arxiv_2505_08145
