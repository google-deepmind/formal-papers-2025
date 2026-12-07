module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat
public import Papers.arxiv_2506_14062.Model
public import Papers.arxiv_2506_14062.InterLevel
public import Papers.arxiv_2506_14062.IntraLevel
public import Papers.arxiv_2506_14062.ShiftPolicy
public import Papers.arxiv_2506_14062.BulkSampling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Stage Exact EBUS Sampling, Stopped Execution Work, and Binade Bridge

This module formalizes the combined two-stage Exact BUcket Sampling (EBUS) distribution, coupled
stopped execution trace, worst-case constant expected sampling work, pre-sample lazy shift
restoration, and canonical floating-point binade bridge for Hafner and Meligrana
(`arXiv:2506.14062v2`) in Lean with standard Lean axioms.

## Main declarations

- Binade bridge: `NormalizedWeight.isBinaryFloat`, `NormalizedWeight.binadeExponent_realVal`,
  `PositiveBinaryFloat.isBinaryFloat`, `PositiveBinaryFloat.realVal_injective`,
  `PositiveBinaryFloat.ieeeBias_eq_exponentBias`, `PositiveBinaryFloat.isFiniteBinaryFloat`,
  `PositiveBinaryFloat.isFiniteBinaryFloat_binary64`, `exists_normalizedWeight_realVal_iff`,
  `existsUnique_normalizedWeight_realVal_iff`, `existsUnique_positiveBinaryFloat_realVal_iff`.
- Two-stage exactness: `nonempty_of_activeCount_pos`,
  `levelSigSum_pos_of_mem_support_interLevelPMF`,
  `one_le_slotCount_of_mem_support_interLevelPMF`, `ebusSamplePMF`, `ebusSamplePMF_toReal_apply`,
  `ebusSamplePMF_apply`, `ebusSamplePMF_congr`, `ebusSamplePMF_toMeasure_eq_categoricalMeasure`.
- Coupled trace and expected work: `EBUSSampleTrace`, `EBUSSampleTrace.work`,
  `defaultIntraRetryTrace`, `ebusSampleTracePMF`, `mem_support_interLevelTracePMF_outcome_some`,
  `ebusSampleTraceDecode`, `map_decode_ebusSampleTracePMF`, `ebusGoodShiftWorkBound`,
  `summable_work_ebusSampleTracePMF`, `ebusSampleTracePMF_expected_work_le`.
- Pre-sample shift restoration: `preSampleShift`, `preSampleShift_guarantees`,
  `ieee64_ebusGoodShiftWorkBound_lt`, `exists_combinedSampler_nontrivial_witness`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Section 3.1: finite-precision weight normalization and binade representation.
  - Section 3.3 (`thm:global-shift-adjustments`, `thm:max-updated-levels`) & Section 3.5
    (`thm:main-guarantee`): exactness of combined inter-level and intra-level sampling, pre-sample
    lazy shift restoration, and $O(1)$ worst-case expected sampling work.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_14062

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### Canonical Bridge to `FloatingPoint.IsBinaryFloat` and `FloatingPoint.binadeExponent` -/

section BinadeBridge

/-- Every normalized weight `w : NormalizedWeight fmt` represents a `fmt.b`-bit binary float. -/
theorem NormalizedWeight.isBinaryFloat {fmt : FloatFormat} (w : NormalizedWeight fmt) :
    FloatingPoint.IsBinaryFloat fmt.b w.realVal := by
  rw [FloatingPoint.isBinaryFloat_iff]
  refine Or.inr ⟨w.exp + (fmt.b : ℤ) - 1, (w.sig : ℤ), by simpa using w.sig_ge,
    by simpa using w.sig_lt, ?_⟩
  rw [w.realVal_def, Int.cast_natCast]; congr 2; ring

/-- The floating-point binade exponent of `w.realVal` equals `(fmt.b : ℤ) - 1 + w.exp`. -/
theorem NormalizedWeight.binadeExponent_realVal {fmt : FloatFormat} (w : NormalizedWeight fmt) :
    FloatingPoint.binadeExponent w.realVal = (fmt.b : ℤ) - 1 + w.exp := by
  rw [FloatingPoint.binadeExponent_eq_iff w.realVal_pos.ne', abs_of_pos w.realVal_pos]
  exact ⟨w.realVal_bounds.1, w.realVal_bounds.2.trans_eq (by congr 1; ring)⟩

/-- Every `PositiveBinaryFloat prec expWidth` represents a `prec`-bit binary float. -/
theorem PositiveBinaryFloat.isBinaryFloat {prec expWidth : ℕ} (hprec : 1 ≤ prec)
    (hexp : 2 ≤ expWidth) (x : PositiveBinaryFloat prec expWidth) :
    FloatingPoint.IsBinaryFloat prec x.realVal := by
  rw [← x.normalize_realVal hprec hexp le_rfl]
  exact (x.normalize hprec hexp le_rfl).isBinaryFloat

/-- The IEEE exponent bias `ieeeBias fmt.expBits` agrees with `fmt.exponentBias`. -/
theorem PositiveBinaryFloat.ieeeBias_eq_exponentBias (fmt : FloatingPoint.BinaryFormat) :
    ieeeBias fmt.expBits = fmt.exponentBias := by
  rw [ieeeBias_def, FloatingPoint.BinaryFormat.exponentBias_def]

/-- Every `PositiveBinaryFloat fmt.precision fmt.expBits` with `2 ≤ fmt.expBits` represents a
finite IEEE-754 binary floating-point value in `fmt`. -/
theorem PositiveBinaryFloat.isFiniteBinaryFloat (fmt : FloatingPoint.BinaryFormat)
    (hExp : 2 ≤ fmt.expBits) (x : PositiveBinaryFloat fmt.precision fmt.expBits) :
    FloatingPoint.IsFiniteBinaryFloat fmt x.realVal := by
  rw [FloatingPoint.isFiniteBinaryFloat_iff]
  have hprec : fmt.precision - 1 = fmt.fracBits := by
    rw [FloatingPoint.BinaryFormat.precision_def]; omega
  by_cases hsub : x.biasedExp.val = 0
  · refine Or.inr (Or.inr ⟨(x.mantissa.val : ℤ), ?_, ?_, ?_⟩)
    · rw [Int.natAbs_natCast]; exact x.subnormal_pos hsub
    · rw [Int.natAbs_natCast, ← hprec]; exact x.mantissa.isLt
    · rw [x.realVal_of_subnormal hsub, Int.cast_natCast, ← hprec,
        FloatingPoint.BinaryFormat.minNormalExponent_def, ieeeBias_def]
      congr 2; ring
  · refine Or.inr (Or.inl ⟨(x.biasedExp.val : ℤ) - ieeeBias fmt.expBits,
      ((2 ^ fmt.fracBits + x.mantissa.val : ℕ) : ℤ), ?_, ?_, ?_, ?_, ?_⟩)
    · have hexp_pos : 1 ≤ x.biasedExp.val := Nat.pos_of_ne_zero hsub
      rw [FloatingPoint.BinaryFormat.minNormalExponent_def, ieeeBias_def]
      omega
    · have hexp_lt : x.biasedExp.val < 2 ^ fmt.expBits - 1 := x.exp_lt
      have hpow2 : 2 ^ fmt.expBits = 2 * 2 ^ (fmt.expBits - 1) := by
        calc 2 ^ fmt.expBits = 2 ^ ((fmt.expBits - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (fmt.expBits - 1) := by ring
      have hexp_pos1 : 1 ≤ 2 ^ (fmt.expBits - 1) := Nat.one_le_pow _ _ (by norm_num)
      have hexp_le_nat : x.biasedExp.val + 2 ≤ 2 * 2 ^ (fmt.expBits - 1) := by omega
      have hexp_le : (x.biasedExp.val : ℤ) + 2 ≤ 2 * ((2 ^ (fmt.expBits - 1) : ℕ) : ℤ) := by
        exact_mod_cast hexp_le_nat
      rw [FloatingPoint.BinaryFormat.maxNormalExponent_def, ieeeBias_def]
      push_cast at hexp_le ⊢
      omega
    · rw [Int.natAbs_natCast]; exact Nat.le_add_right _ _
    · rw [Int.natAbs_natCast, ← hprec, pow_succ]
      have hmant : x.mantissa.val < 2 ^ (fmt.precision - 1) := x.mantissa.isLt
      omega
    · rw [x.realVal_of_normal hsub, Int.cast_natCast, ← hprec]

/-- Every `PositiveBinaryFloat 53 11` represents a finite IEEE-754 `binary64Format` float. -/
theorem PositiveBinaryFloat.isFiniteBinaryFloat_binary64 (x : PositiveBinaryFloat 53 11) :
    FloatingPoint.IsFiniteBinaryFloat FloatingPoint.binary64Format x.realVal :=
  PositiveBinaryFloat.isFiniteBinaryFloat FloatingPoint.binary64Format (by decide) x

/-- Distinct `PositiveBinaryFloat prec expWidth` encodings represent distinct positive real
values whenever `1 ≤ prec`. -/
theorem PositiveBinaryFloat.realVal_injective {prec expWidth : ℕ} (hprec : 1 ≤ prec) :
    Function.Injective (PositiveBinaryFloat.realVal (prec := prec) (expWidth := expWidth)) := by
  have sub_lt : ∀ z : PositiveBinaryFloat prec expWidth, z.biasedExp.val = 0 →
      z.realVal < (2 : ℝ) ^ (1 - ieeeBias expWidth) := by
    intro z hz
    rw [z.realVal_of_subnormal hz]
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) := by
      positivity
    have hmant_lt : (z.mantissa.val : ℝ) < (2 : ℝ) ^ ((prec - 1 : ℕ) : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast z.mantissa.isLt
    calc (z.mantissa.val : ℝ) * (2 : ℝ) ^ (1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ))
        < (2 : ℝ) ^ ((prec - 1 : ℕ) : ℤ) *
            (2 : ℝ) ^ (1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) :=
          mul_lt_mul_of_pos_right hmant_lt hpow_pos
      _ = (2 : ℝ) ^ (1 - ieeeBias expWidth) := by rw [← zpow_add₀ h2ne]; congr 1; ring
  have norm_bounds : ∀ z : PositiveBinaryFloat prec expWidth, z.biasedExp.val ≠ 0 →
      (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth) ≤ z.realVal ∧
        z.realVal < (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth + 1) := by
    intro z hz
    rw [z.realVal_of_normal hz]
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hpow_pos : (0 : ℝ) <
        (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) := by
      positivity
    have hsig_ge : (2 : ℝ) ^ ((prec - 1 : ℕ) : ℤ) ≤
        ((2 ^ (prec - 1) + z.mantissa.val : ℕ) : ℝ) := by
      rw [zpow_natCast]; exact_mod_cast Nat.le_add_right (2 ^ (prec - 1)) z.mantissa.val
    have hsig_lt_nat : 2 ^ (prec - 1) + z.mantissa.val < 2 ^ prec := by
      have hpow : 2 ^ prec = 2 ^ (prec - 1) + 2 ^ (prec - 1) := by
        calc 2 ^ prec = 2 ^ ((prec - 1) + 1) := by congr 1; omega
        _ = 2 ^ (prec - 1) + 2 ^ (prec - 1) := by ring
      have := z.mantissa.isLt; omega
    have hsig_lt : ((2 ^ (prec - 1) + z.mantissa.val : ℕ) : ℝ) < (2 : ℝ) ^ (prec : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast hsig_lt_nat
    constructor
    · calc (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth)
          = (2 : ℝ) ^ ((prec - 1 : ℕ) : ℤ) *
              (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ h2ne]; congr 1; ring
      _ ≤ ((2 ^ (prec - 1) + z.mantissa.val : ℕ) : ℝ) *
            (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right hsig_ge hpow_pos.le
    · calc ((2 ^ (prec - 1) + z.mantissa.val : ℕ) : ℝ) *
            (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ))
          < (2 : ℝ) ^ (prec : ℤ) *
              (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) :=
            mul_lt_mul_of_pos_right hsig_lt hpow_pos
      _ = (2 : ℝ) ^ ((z.biasedExp.val : ℤ) - ieeeBias expWidth + 1) := by
            rw [← zpow_add₀ h2ne]; congr 1; omega
  intro x y hxy
  by_cases hx : x.biasedExp.val = 0 <;> by_cases hy : y.biasedExp.val = 0
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) := by
      positivity
    rw [x.realVal_of_subnormal hx, y.realVal_of_subnormal hy] at hxy
    have hmant : x.mantissa.val = y.mantissa.val :=
      Nat.cast_injective (mul_right_cancel₀ h2pos.ne' hxy)
    ext <;> [exact hx.trans hy.symm; exact hmant]
  · have hy_pos : (1 : ℤ) ≤ y.biasedExp.val := by exact_mod_cast Nat.pos_of_ne_zero hy
    have h1 := sub_lt x hx
    have h2 := (norm_bounds y hy).1
    have h3 : (2 : ℝ) ^ (1 - ieeeBias expWidth) ≤
        (2 : ℝ) ^ ((y.biasedExp.val : ℤ) - ieeeBias expWidth) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · have hx_pos : (1 : ℤ) ≤ x.biasedExp.val := by exact_mod_cast Nat.pos_of_ne_zero hx
    have h1 := sub_lt y hy
    have h2 := (norm_bounds x hx).1
    have h3 : (2 : ℝ) ^ (1 - ieeeBias expWidth) ≤
        (2 : ℝ) ^ ((x.biasedExp.val : ℤ) - ieeeBias expWidth) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · have hbx : FloatingPoint.binadeExponent x.realVal = (x.biasedExp.val : ℤ) - ieeeBias expWidth :=
      (FloatingPoint.binadeExponent_eq_iff x.realVal_pos.ne').mpr
        (by rw [abs_of_pos x.realVal_pos]; exact norm_bounds x hx)
    have hby : FloatingPoint.binadeExponent y.realVal = (y.biasedExp.val : ℤ) - ieeeBias expWidth :=
      (FloatingPoint.binadeExponent_eq_iff y.realVal_pos.ne').mpr
        (by rw [abs_of_pos y.realVal_pos]; exact norm_bounds y hy)
    have hexp_eq : x.biasedExp.val = y.biasedExp.val := by
      have h := congrArg FloatingPoint.binadeExponent hxy
      rw [hbx, hby] at h
      omega
    have h2pos : (0 : ℝ) <
        (2 : ℝ) ^ ((y.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) := by
      positivity
    rw [x.realVal_of_normal hx, y.realVal_of_normal hy, hexp_eq] at hxy
    have hmant_sum : 2 ^ (prec - 1) + x.mantissa.val = 2 ^ (prec - 1) + y.mantissa.val :=
      Nat.cast_injective (mul_right_cancel₀ h2pos.ne' hxy)
    ext <;> omega

/-- Two-way characterization of positive finite IEEE-754 binary floats via
`PositiveBinaryFloat`. -/
theorem existsUnique_positiveBinaryFloat_realVal_iff (fmt : FloatingPoint.BinaryFormat)
    (hExp : 2 ≤ fmt.expBits) (x : ℝ) :
    (∃! p : PositiveBinaryFloat fmt.precision fmt.expBits, p.realVal = x) ↔
      0 < x ∧ FloatingPoint.IsFiniteBinaryFloat fmt x := by
  constructor
  · rintro ⟨p, rfl, _⟩
    exact ⟨p.realVal_pos, PositiveBinaryFloat.isFiniteBinaryFloat fmt hExp p⟩
  · rintro ⟨hx_pos, hfin⟩
    suffices hex : ∃ p : PositiveBinaryFloat fmt.precision fmt.expBits, p.realVal = x by
      obtain ⟨p, hp⟩ := hex
      exact ⟨p, hp, fun q hq ↦
        PositiveBinaryFloat.realVal_injective fmt.one_le_precision (hq.trans hp.symm)⟩
    have hprec : fmt.precision - 1 = fmt.fracBits := by
      rw [FloatingPoint.BinaryFormat.precision_def]; omega
    have hexp_pow : 4 ≤ 2 ^ fmt.expBits := by
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ fmt.expBits := Nat.pow_le_pow_right (by norm_num) hExp
    rcases (FloatingPoint.isFiniteBinaryFloat_iff fmt x).mp hfin with
      rfl | ⟨e, m, he_lo, he_hi, hm_lo, hm_hi, hx_eq⟩ | ⟨m, hm_lo, hm_hi, hx_eq⟩
    · exact False.elim (lt_irrefl (0 : ℝ) hx_pos)
    · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e - (fmt.fracBits : ℤ)) := by positivity
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
        by_contra hle; push Not at hle
        linarith [hx_eq ▸ mul_nonpos_of_nonpos_of_nonneg hle hpow_pos.le]
      have hm_nat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by exact_mod_cast hm_pos_r.le)
      have hm_abs : (m.natAbs : ℝ) = (m : ℝ) := by rw [← Int.cast_natCast, hm_nat]
      have hpow2_z : ((2 ^ fmt.expBits - 1 : ℕ) : ℤ) = 2 * (2 ^ (fmt.expBits - 1) : ℤ) - 1 := by
        have h1 : 1 ≤ 2 ^ fmt.expBits := by omega
        have hpow2 : 2 ^ fmt.expBits = 2 * 2 ^ (fmt.expBits - 1) := by
          calc 2 ^ fmt.expBits = 2 ^ ((fmt.expBits - 1) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (fmt.expBits - 1) := by ring
        rw [Nat.cast_sub h1, hpow2]; push_cast; ring
      have hmin_def := FloatingPoint.BinaryFormat.minNormalExponent_def fmt
      have hmax_def := FloatingPoint.BinaryFormat.maxNormalExponent_def fmt
      have hbias_def := ieeeBias_def fmt.expBits
      let be : ℕ := (e + ieeeBias fmt.expBits).toNat
      have hbe_cast : (be : ℤ) = e + ieeeBias fmt.expBits := Int.toNat_of_nonneg (by omega)
      have hbe_lt_z : (be : ℤ) < ((2 ^ fmt.expBits - 1 : ℕ) : ℤ) := by omega
      have hbe_lt : be < 2 ^ fmt.expBits - 1 := by exact_mod_cast hbe_lt_z
      have hbe_pos : 1 ≤ be := by
        have : (1 : ℤ) ≤ (be : ℤ) := by omega
        exact_mod_cast this
      have hmant_lt : m.natAbs - 2 ^ fmt.fracBits < 2 ^ (fmt.precision - 1) := by
        rw [hprec]; have := hm_hi; rw [pow_succ, mul_two] at this; omega
      let p : PositiveBinaryFloat fmt.precision fmt.expBits :=
        { biasedExp := ⟨be, by omega⟩
          mantissa := ⟨m.natAbs - 2 ^ fmt.fracBits, hmant_lt⟩
          exp_lt := hbe_lt
          subnormal_pos := fun h0 ↦ by dsimp at h0; omega }
      refine ⟨p, ?_⟩
      rw [p.realVal_of_normal (by dsimp [p]; omega)]
      have hsum : 2 ^ (fmt.precision - 1) + p.mantissa.val = m.natAbs := by
        dsimp [p]; rw [hprec]; omega
      rw [hsum, hm_abs]
      have hexp_eq : (p.biasedExp.val : ℤ) - ieeeBias fmt.expBits -
          ((fmt.precision - 1 : ℕ) : ℤ) = e - (fmt.fracBits : ℤ) := by
        dsimp [p]; rw [hbe_cast, hprec]; ring
      rw [hexp_eq, hx_eq]
    · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (fmt.minNormalExponent - (fmt.fracBits : ℤ)) := by
        positivity
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
        by_contra hle; push Not at hle
        linarith [hx_eq ▸ mul_nonpos_of_nonpos_of_nonneg hle hpow_pos.le]
      have hm_nat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by exact_mod_cast hm_pos_r.le)
      have hm_abs : (m.natAbs : ℝ) = (m : ℝ) := by rw [← Int.cast_natCast, hm_nat]
      let p : PositiveBinaryFloat fmt.precision fmt.expBits :=
        { biasedExp := ⟨0, Nat.pow_pos (by norm_num)⟩
          mantissa := ⟨m.natAbs, by rw [hprec]; exact hm_hi⟩
          exp_lt := by dsimp; omega
          subnormal_pos := fun _ ↦ hm_lo }
      refine ⟨p, ?_⟩
      rw [p.realVal_of_subnormal rfl]
      have hmant_eq : (p.mantissa.val : ℝ) = (m : ℝ) := by dsimp [p]; exact hm_abs
      have hexp_eq : 1 - ieeeBias fmt.expBits - ((fmt.precision - 1 : ℕ) : ℤ) =
          fmt.minNormalExponent - (fmt.fracBits : ℤ) := by
        rw [FloatingPoint.BinaryFormat.minNormalExponent_def, ieeeBias_def, hprec]; ring
      rw [hmant_eq, hexp_eq, hx_eq]

/-- Two-way characterization of positive real numbers representable as `NormalizedWeight fmt`. -/
theorem exists_normalizedWeight_realVal_iff (fmt : FloatFormat) (x : ℝ) :
    (∃ w : NormalizedWeight fmt, w.realVal = x) ↔
      0 < x ∧ FloatingPoint.IsBinaryFloat fmt.b x ∧
        fmt.eMin + (fmt.b : ℤ) - 1 ≤ FloatingPoint.binadeExponent x ∧
        FloatingPoint.binadeExponent x < fmt.eMax + (fmt.b : ℤ) - 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.realVal_pos, w.isBinaryFloat, ?_, ?_⟩
    · rw [w.binadeExponent_realVal, w.exp_def]; have := fmt.eMin_le_levelExp w.level; omega
    · rw [w.binadeExponent_realVal, w.exp_def, fmt.eMax_def]
      have := fmt.levelExp_lt_eMax w.level; omega
  · rintro ⟨hx_pos, hbf, hlo, hhi⟩
    rcases (FloatingPoint.isBinaryFloat_iff fmt.b x).mp hbf with rfl | ⟨e, m, hm_ge, hm_lt, hx_eq⟩
    · exact False.elim (lt_irrefl (0 : ℝ) hx_pos)
    · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (fmt.b : ℤ)) := by positivity
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
        by_contra hle; push Not at hle
        linarith [hx_eq ▸ mul_nonpos_of_nonpos_of_nonneg hle hpow_pos.le]
      have hm_nat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (by exact_mod_cast hm_pos_r.le)
      have hm_abs : (m.natAbs : ℝ) = (m : ℝ) := by rw [← Int.cast_natCast, hm_nat]
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hb1 : ((fmt.b - 1 : ℕ) : ℤ) = (fmt.b : ℤ) - 1 := by have := fmt.hb; omega
      have hx_ge : (2 : ℝ) ^ e ≤ x := by
        have hlo_m : ((2 ^ (fmt.b - 1) : ℕ) : ℝ) ≤ (m : ℝ) := hm_abs ▸ by exact_mod_cast hm_ge
        have hpow_e : (2 : ℝ) ^ e = ((2 ^ (fmt.b - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (e + 1 - fmt.b) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hb1, ← zpow_add₀ h2ne]; congr 1; ring
        rw [hpow_e, hx_eq]; exact mul_le_mul_of_nonneg_right hlo_m hpow_pos.le
      have hx_lt : x < (2 : ℝ) ^ (e + 1) := by
        have hhi_m : (m : ℝ) < ((2 ^ fmt.b : ℕ) : ℝ) := hm_abs ▸ by exact_mod_cast hm_lt
        have hpow_e1 : ((2 ^ fmt.b : ℕ) : ℝ) * (2 : ℝ) ^ (e + 1 - fmt.b) = (2 : ℝ) ^ (e + 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ h2ne]; congr 1; ring
        rw [hx_eq, ← hpow_e1]; exact mul_lt_mul_of_pos_right hhi_m hpow_pos
      have he_eq : FloatingPoint.binadeExponent x = e :=
        (FloatingPoint.binadeExponent_eq_iff hx_pos.ne').mpr
          (by rw [abs_of_pos hx_pos]; exact ⟨hx_ge, hx_lt⟩)
      rw [he_eq] at hlo hhi; rw [fmt.eMax_def] at hhi
      obtain ⟨i, hi⟩ := fmt.exists_levelExp_eq (ℓ := e + 1 - (fmt.b : ℤ)) (by omega) (by omega)
      exact ⟨⟨i, m.natAbs, hm_ge, hm_lt⟩, by
        rw [NormalizedWeight.realVal_def, NormalizedWeight.exp_def, hi, hm_abs, hx_eq]⟩

/-- Unique representability version of `exists_normalizedWeight_realVal_iff`. -/
theorem existsUnique_normalizedWeight_realVal_iff (fmt : FloatFormat) (x : ℝ) :
    (∃! w : NormalizedWeight fmt, w.realVal = x) ↔
      0 < x ∧ FloatingPoint.IsBinaryFloat fmt.b x ∧
        fmt.eMin + (fmt.b : ℤ) - 1 ≤ FloatingPoint.binadeExponent x ∧
        FloatingPoint.binadeExponent x < fmt.eMax + (fmt.b : ℤ) - 1 := by
  rw [← exists_normalizedWeight_realVal_iff]
  exact ⟨fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, hw, fun w' hw' ↦ NormalizedWeight.realVal_injective (hw'.trans hw.symm)⟩⟩

end BinadeBridge

/-! ### Two-Stage Exact EBUS Sampling Distribution -/

section TwoStageExactness

/-- Any weight configuration with `0 < activeCount weights` has a nonempty index type `ι`. -/
theorem nonempty_of_activeCount_pos {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) : Nonempty ι :=
  let ⟨j, _⟩ := Finset.card_pos.mp (activeCount_def weights ▸ hne); ⟨j⟩

/-- Every level `i` in `(interLevelPMF fmt weights G hne).support` has positive `levelSigSum`. -/
theorem levelSigSum_pos_of_mem_support_interLevelPMF {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    {i : Fin fmt.N} (hi : i ∈ (interLevelPMF fmt weights G hne).support) :
    0 < levelSigSum weights (fmt.levelExp i) := by
  rw [PMF.mem_support_iff] at hi; by_contra hle
  have h0 : levelSigSum weights (fmt.levelExp i) = 0 := by omega
  apply hi; rw [interLevelPMF_apply, levelExactWeight_def, h0]; simp

/-- Every level `i` in `(interLevelPMF fmt weights G hne).support` has `1 ≤ slotCount i`. -/
theorem one_le_slotCount_of_mem_support_interLevelPMF {fmt : FloatFormat} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    {i : Fin fmt.N} (hi : i ∈ (interLevelPMF fmt weights G hne).support) : 1 ≤ slotCount i := by
  obtain ⟨j, hj⟩ := (levelActiveItems_nonempty_iff_levelSigSum_pos weights (fmt.levelExp i)).mpr
    (levelSigSum_pos_of_mem_support_interLevelPMF weights G hne hi)
  exact Nat.succ_le_of_lt ((ords i).symm ⟨j, hj⟩).pos

/-- Combined two-stage EBUS output distribution on `ι`: draws a level `i` from `interLevelPMF`
and then samples an item from level `i` via `intraLevelItemPMF` using slot bijection `ords i`. -/
noncomputable def ebusSamplePMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    PMF ι :=
  (interLevelPMF fmt weights G hne).bind fun i ↦
    if hi : 1 ≤ slotCount i then intraLevelItemPMF weights (fmt.levelExp i) (ords i) hi
    else PMF.pure (Classical.choice (nonempty_of_activeCount_pos weights hne))

/-- Unfolding formula for `ebusSamplePMF`. -/
theorem ebusSamplePMF_def (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    ebusSamplePMF fmt weights G hne slotCount ords = (interLevelPMF fmt weights G hne).bind fun i ↦
      if hi : 1 ≤ slotCount i then intraLevelItemPMF weights (fmt.levelExp i) (ords i) hi
      else PMF.pure (Classical.choice (nonempty_of_activeCount_pos weights hne)) := by rfl

/-- Exactness of two-stage EBUS sampling: every item `j : ι` is sampled with real probability
`itemRealWeight (weights j) / totalRawWeight weights`. -/
theorem ebusSamplePMF_toReal_apply (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    (j : ι) : (ebusSamplePMF fmt weights G hne slotCount ords j).toReal =
      itemRealWeight (weights j) / totalRawWeight weights := by
  classical
  let K : Fin fmt.N → PMF ι := fun i ↦
    if hi : 1 ≤ slotCount i then intraLevelItemPMF weights (fmt.levelExp i) (ords i) hi
    else PMF.pure (Classical.choice (nonempty_of_activeCount_pos weights hne))
  rw [show ebusSamplePMF fmt weights G hne slotCount ords j =
      ∑ i : Fin fmt.N, interLevelPMF fmt weights G hne i * K i j by
      rw [ebusSamplePMF_def, PMF.bind_apply, tsum_fintype],
    ENNReal.toReal_sum fun i _ ↦
      ENNReal.mul_ne_top ((interLevelPMF fmt weights G hne).apply_ne_top i) ((K i).apply_ne_top j)]
  have hterm : ∀ i : Fin fmt.N, (interLevelPMF fmt weights G hne i * K i j).toReal =
      if j ∈ levelActiveItems weights (fmt.levelExp i) then
        itemRealWeight (weights j) / totalRawWeight weights else 0 := fun i ↦ by
    rw [ENNReal.toReal_mul]
    by_cases hsupp : i ∈ (interLevelPMF fmt weights G hne).support
    · have hi := one_le_slotCount_of_mem_support_interLevelPMF weights G hne slotCount ords hsupp
      have hK : K i = intraLevelItemPMF weights (fmt.levelExp i) (ords i) hi :=
        dite_eq_left_of_eq_true (eq_true hi)
      have hsig_pos := levelSigSum_pos_of_mem_support_interLevelPMF weights G hne hsupp
      have hW_ne : levelExactWeight weights (fmt.levelExp i) ≠ 0 := by
        rw [levelExactWeight_def]; positivity
      rw [hK, interLevelPMF_toReal_apply, intraLevelItemPMF_apply_toReal]
      split_ifs with hj
      · rw [div_mul_div_comm, mul_comm (levelExactWeight weights (fmt.levelExp i)),
          mul_div_mul_right _ _ hW_ne]
      · simp
    · have hzero := ((interLevelPMF fmt weights G hne).apply_eq_zero_iff i).mpr hsupp
      have hj_not : j ∉ levelActiveItems weights (fmt.levelExp i) := fun hj ↦ by
        have hsig_pos :=
          (levelActiveItems_nonempty_iff_levelSigSum_pos weights (fmt.levelExp i)).mp ⟨j, hj⟩
        have hpos : 0 < (interLevelPMF fmt weights G hne i).toReal := by
          rw [interLevelPMF_toReal_apply]
          exact div_pos (by rw [levelExactWeight_def]; positivity)
            (totalRawWeight_pos_of_activeCount_pos weights hne)
        rw [hzero, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
      rw [hzero, ENNReal.toReal_zero, zero_mul,
        ite_eq_right_iff.mpr fun hj ↦ False.elim (hj_not hj)]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  cases hw : weights j with
  | none =>
    rw [itemRealWeight_none, zero_div]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hj ↦ ?_
    obtain ⟨_, hw', _⟩ := (mem_levelActiveItems_iff weights (fmt.levelExp i) j).mp hj
    exact nomatch hw.symm.trans hw'
  | some w =>
    rw [Finset.sum_eq_single w.level]
    · have hj_mem := (mem_levelActiveItems_iff weights (fmt.levelExp w.level) j).mpr
        ⟨w, hw, NormalizedWeight.exp_def w⟩
      rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hj_mem)]
    · intro i _ hi_ne; refine ite_eq_right_iff.mpr fun hj ↦ ?_
      obtain ⟨w', hw', hexp⟩ := (mem_levelActiveItems_iff weights (fmt.levelExp i) j).mp hj
      obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
      exact False.elim
        (hi_ne (fmt.levelExp_injective (hexp.symm.trans (NormalizedWeight.exp_def w'))))
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ w.level))

/-- Exact `ℝ≥0∞` output probability of `ebusSamplePMF` at item `j : ι`. -/
@[simp]
theorem ebusSamplePMF_apply (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    (j : ι) : ebusSamplePMF fmt weights G hne slotCount ords j =
      ENNReal.ofReal (itemRealWeight (weights j) / totalRawWeight weights) := by
  rw [← ENNReal.ofReal_toReal ((ebusSamplePMF fmt weights G hne slotCount ords).apply_ne_top j),
    ebusSamplePMF_toReal_apply]

/-- The output distribution `ebusSamplePMF` is invariant to `G`, `slotCount`, and `ords`. -/
theorem ebusSamplePMF_congr (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G₁ G₂ : ℤ)
    (hne₁ hne₂ : 0 < activeCount weights) (slotCount₁ slotCount₂ : Fin fmt.N → ℕ)
    (ords₁ : ∀ i, Fin (slotCount₁ i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    (ords₂ : ∀ i, Fin (slotCount₂ i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    ebusSamplePMF fmt weights G₁ hne₁ slotCount₁ ords₁ =
      ebusSamplePMF fmt weights G₂ hne₂ slotCount₂ ords₂ := by
  ext j; rw [ebusSamplePMF_apply, ebusSamplePMF_apply]

/-- Measure-theoretic exactness bridge to `categoricalMeasure (scalarWeightSimplex weights hne)`. -/
theorem ebusSamplePMF_toMeasure_eq_categoricalMeasure (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) (hne : 0 < activeCount weights) (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    (ebusSamplePMF fmt weights G hne slotCount ords).toMeasure =
      categoricalMeasure (scalarWeightSimplex weights hne) :=
  (categoricalMeasure_scalarWeightSimplex_eq_toMeasure weights hne
    (ebusSamplePMF fmt weights G hne slotCount ords)
    (ebusSamplePMF_toReal_apply fmt weights G hne slotCount ords)).symm

end TwoStageExactness

/-! ### Coupled Two-Stage Stopped Execution Trace and Expected Sampling Work -/

section CoupledTraceAndWork

/-- Coupled two-stage stopped execution trace of one EBUS sample. -/
structure EBUSSampleTrace (fmt : FloatFormat) (slotCount : Fin fmt.N → ℕ) where
  /-- Stopped execution trace of the inter-level rejection sampler. -/
  interTrace : PMF.RetryTrace (InterLevelRoundOutcome fmt.N)
  /-- Stopped execution trace of the intra-level rejection sampler on the selected level. -/
  intraTrace : PMF.RetryTrace
    (Fin (intraLevelProposalBound (slotCount (interTrace.2.2.outcome.getD ⟨0, fmt.hN⟩))) ×
      Fin (2 ^ fmt.b))

/-- Total elementary operations executed across both stages of an `EBUSSampleTrace`. -/
def EBUSSampleTrace.work {fmt : FloatFormat} {slotCount : Fin fmt.N → ℕ}
    (tr : EBUSSampleTrace fmt slotCount) : ℝ :=
  PMF.traceCost (fun r ↦ (r.scannedLevels : ℝ) + (r.digitSteps : ℝ)) tr.interTrace +
    (PMF.traceLength tr.intraTrace : ℝ)

/-- Unfolding formula for `EBUSSampleTrace.work`. -/
theorem EBUSSampleTrace.work_def {fmt : FloatFormat} {slotCount : Fin fmt.N → ℕ}
    (tr : EBUSSampleTrace fmt slotCount) :
    tr.work = PMF.traceCost (fun r ↦ (r.scannedLevels : ℝ) + (r.digitSteps : ℝ)) tr.interTrace +
      (PMF.traceLength tr.intraTrace : ℝ) := by rfl

/-- Total elementary work `tr.work` is nonnegative for every `EBUSSampleTrace`. -/
theorem EBUSSampleTrace.work_nonneg {fmt : FloatFormat} {slotCount : Fin fmt.N → ℕ}
    (tr : EBUSSampleTrace fmt slotCount) : 0 ≤ tr.work := by
  rw [EBUSSampleTrace.work_def]
  exact add_nonneg (PMF.traceCost_nonneg
    (fun r ↦ add_nonneg (Nat.cast_nonneg r.scannedLevels) (Nat.cast_nonneg r.digitSteps))
    tr.interTrace) (Nat.cast_nonneg _)

/-- Canonical fallback intra-level trace used on the zero-probability branch `slotCount i = 0`. -/
def defaultIntraRetryTrace (b m : ℕ) :
    PMF.RetryTrace (Fin (intraLevelProposalBound m) × Fin (2 ^ b)) :=
  ⟨0, (Fin.elim0, (⟨0, one_le_intraLevelProposalBound m⟩, ⟨0, Nat.two_pow_pos b⟩))⟩

/-- Unfolding formula for `defaultIntraRetryTrace`. -/
theorem defaultIntraRetryTrace_def (b m : ℕ) : defaultIntraRetryTrace b m =
    ⟨0, (Fin.elim0, (⟨0, one_le_intraLevelProposalBound m⟩, ⟨0, Nat.two_pow_pos b⟩))⟩ := by rfl

/-- Coupled stopped execution trace distribution of a complete two-stage EBUS sample. -/
noncomputable def ebusSampleTracePMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    PMF (EBUSSampleTrace fmt slotCount) :=
  (interLevelTracePMF fmt weights G hne).bind fun t₁ ↦
    let i : Fin fmt.N := t₁.2.2.outcome.getD ⟨0, fmt.hN⟩
    if hi : 1 ≤ slotCount i then
      (intraLevelItemTracePMF weights (fmt.levelExp i) (ords i) hi).map (EBUSSampleTrace.mk t₁)
    else PMF.pure ⟨t₁, defaultIntraRetryTrace fmt.b (slotCount i)⟩

/-- Unfolding formula for `ebusSampleTracePMF`. -/
theorem ebusSampleTracePMF_def (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    ebusSampleTracePMF fmt weights G hne slotCount ords =
      (interLevelTracePMF fmt weights G hne).bind fun t₁ ↦
        let i : Fin fmt.N := t₁.2.2.outcome.getD ⟨0, fmt.hN⟩
        if hi : 1 ≤ slotCount i then
          (intraLevelItemTracePMF weights (fmt.levelExp i) (ords i) hi).map (EBUSSampleTrace.mk t₁)
        else PMF.pure ⟨t₁, defaultIntraRetryTrace fmt.b (slotCount i)⟩ := by rfl

/-- Every trace `t₁` in `(interLevelTracePMF fmt weights G hne).support` terminates with
`t₁.2.2.outcome = some i` for `i ∈ (interLevelPMF fmt weights G hne).support` and
`1 ≤ slotCount i`. -/
theorem mem_support_interLevelTracePMF_outcome_some (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    {t₁ : PMF.RetryTrace (InterLevelRoundOutcome fmt.N)}
    (ht₁ : t₁ ∈ (interLevelTracePMF fmt weights G hne).support) :
    ∃ i ∈ (interLevelPMF fmt weights G hne).support,
      t₁.2.2.outcome = some i ∧ 1 ≤ slotCount i := by
  obtain ⟨i, hi_eq⟩ := Option.isSome_iff_exists.mp
    ((PMF.mem_support_retryTracePMF_iff _ _ _ t₁).mp
      (interLevelTracePMF_def fmt weights G hne ▸ ht₁)).2.1
  have hi_supp : i ∈ (interLevelPMF fmt weights G hne).support := by
    rw [← map_getD_outcome_traceAccept_interLevelTracePMF fmt weights G hne,
      PMF.mem_support_map_iff]; exact ⟨t₁, ht₁, by simp [hi_eq]⟩
  exact ⟨i, hi_supp, hi_eq,
    one_le_slotCount_of_mem_support_interLevelPMF weights G hne slotCount ords hi_supp⟩

/-- Deterministic decoder extracting the sampled item in `ι` from an `EBUSSampleTrace`. -/
noncomputable def ebusSampleTraceDecode (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    (hne : 0 < activeCount weights) (tr : EBUSSampleTrace fmt slotCount) : ι :=
  let i : Fin fmt.N := tr.interTrace.2.2.outcome.getD ⟨0, fmt.hN⟩
  if hi : 1 ≤ slotCount i then
    ((ords i) ((intraLevelDecode fmt.b (slotCount i)
      (levelSlotSig weights (fmt.levelExp i) (ords i)) tr.intraTrace.2.2).getD ⟨0, hi⟩)).1
  else Classical.choice (nonempty_of_activeCount_pos weights hne)

/-- Unfolding formula for `ebusSampleTraceDecode`. -/
theorem ebusSampleTraceDecode_def (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})
    (hne : 0 < activeCount weights) (tr : EBUSSampleTrace fmt slotCount) :
    ebusSampleTraceDecode fmt weights slotCount ords hne tr =
      let i : Fin fmt.N := tr.interTrace.2.2.outcome.getD ⟨0, fmt.hN⟩
      if hi : 1 ≤ slotCount i then
        ((ords i) ((intraLevelDecode fmt.b (slotCount i)
          (levelSlotSig weights (fmt.levelExp i) (ords i)) tr.intraTrace.2.2).getD ⟨0, hi⟩)).1
      else Classical.choice (nonempty_of_activeCount_pos weights hne) := by rfl

/-- Marginal exactness of `ebusSampleTracePMF` under `ebusSampleTraceDecode`. -/
theorem map_decode_ebusSampleTracePMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    (ebusSampleTracePMF fmt weights G hne slotCount ords).map
      (ebusSampleTraceDecode fmt weights slotCount ords hne) =
        ebusSamplePMF fmt weights G hne slotCount ords := by
  let K : Fin fmt.N → PMF ι := fun i ↦
    if hi : 1 ≤ slotCount i then intraLevelItemPMF weights (fmt.levelExp i) (ords i) hi
    else PMF.pure (Classical.choice (nonempty_of_activeCount_pos weights hne))
  rw [ebusSampleTracePMF_def, PMF.map_bind]
  have hinner : ∀ t₁ : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
      (let i := t₁.2.2.outcome.getD ⟨0, fmt.hN⟩
       if hi : 1 ≤ slotCount i then
         (intraLevelItemTracePMF weights (fmt.levelExp i) (ords i) hi).map (EBUSSampleTrace.mk t₁)
       else PMF.pure ⟨t₁, defaultIntraRetryTrace fmt.b (slotCount i)⟩).map
        (ebusSampleTraceDecode fmt weights slotCount ords hne) =
      K (t₁.2.2.outcome.getD ⟨0, fmt.hN⟩) := fun t₁ ↦ by
    set i : Fin fmt.N := t₁.2.2.outcome.getD ⟨0, fmt.hN⟩
    dsimp only [K]; split_ifs with hi
    · rw [PMF.map_comp, show (ebusSampleTraceDecode fmt weights slotCount ords hne ∘
          EBUSSampleTrace.mk t₁) = fun t₂ ↦ ((ords i) ((intraLevelDecode fmt.b (slotCount i)
            (levelSlotSig weights (fmt.levelExp i) (ords i)) t₂.2.2).getD ⟨0, hi⟩)).1 from
          funext fun t₂ ↦ (ebusSampleTraceDecode_def fmt weights slotCount ords hne ⟨t₁, t₂⟩).trans
            (dite_eq_left_of_eq_true (eq_true hi)), intraLevelItemTracePMF_map_decode_eq]
    · rw [PMF.pure_map]; congr 1; rw [ebusSampleTraceDecode_def]
      exact dite_eq_right_of_eq_false (eq_false hi)
  simp_rw [hinner]
  rw [ebusSamplePMF_def, ← map_getD_outcome_traceAccept_interLevelTracePMF fmt weights G hne,
    PMF.bind_map]; rfl

/-- Closed-form worst-case expected sampling work bound for a safe and good shift. -/
noncomputable def ebusGoodShiftWorkBound (fmt : FloatFormat) (K : ℕ) : ℝ :=
  (2 * (fmt.b : ℝ) * (2 ^ K : ℝ) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2 + 2 * (fmt.N : ℝ)) /
      ((2 ^ K : ℝ) - (fmt.N : ℝ)) + 4

/-- Unfolding formula for `ebusGoodShiftWorkBound`. -/
theorem ebusGoodShiftWorkBound_def (fmt : FloatFormat) (K : ℕ) : ebusGoodShiftWorkBound fmt K =
    (2 * (fmt.b : ℝ) * (2 ^ K : ℝ) + ((fmt.N : ℝ) * ((fmt.N : ℝ) + 1)) / 2 + 2 * (fmt.N : ℝ)) /
      ((2 ^ K : ℝ) - (fmt.N : ℝ)) + 4 := by rfl

section WorkHelpers

private lemma tsum_bind_ennreal_local {α β : Type*} (μ : PMF α) (K : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' y : β, (μ.bind K) y * f y = ∑' x : α, μ x * ∑' y : β, K x y * f y := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]; exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left

private lemma tsum_map_ennreal_local {α β : Type*} (μ : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' y : β, (μ.map g) y * f y = ∑' x : α, μ x * f (g x) := by
  rw [← PMF.bind_pure_comp, tsum_bind_ennreal_local]
  exact tsum_congr fun x ↦ congrArg (μ x * ·) (by classical rw [tsum_eq_single (g x)] <;> simp_all)

private lemma pmf_mul_ofReal_eq_local {α : Type*} (μ : PMF α) (x : ℝ) (a : α) :
    μ a * ENNReal.ofReal x = ENNReal.ofReal ((μ a).toReal * x) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal (μ.apply_ne_top a)]
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]

variable (fmt : FloatFormat) {ι : Type*} [Fintype ι]
  (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
  (slotCount : Fin fmt.N → ℕ)
  (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)})

private lemma summable_interLevelWork :
    Summable (fun t₁ : PMF.RetryTrace (InterLevelRoundOutcome fmt.N) ↦
      (interLevelTracePMF fmt weights G hne t₁).toReal *
        PMF.traceCost (fun r ↦ (r.scannedLevels : ℝ) + (r.digitSteps : ℝ)) t₁) := by
  let round := interLevelRoundPMF fmt weights G hne
  let C : ℝ := (fmt.N : ℝ) + (ProbabilityTheory.dyadicMinDigits fmt.b (G + fmt.eMin) : ℝ)
  rw [interLevelTracePMF_def]
  refine PMF.summable_traceCost_retryTracePMF round InterLevelRoundOutcome.outcome
    (interLevelRound_map_outcome_none_lt_one fmt weights G hne)
    (fun r ↦ add_nonneg (Nat.cast_nonneg r.scannedLevels) (Nat.cast_nonneg r.digitSteps))
    (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (fun r ↦ ?_) ((ENNReal.summable_toReal round.tsum_coe_ne_top).mul_right C))
  by_cases hr : r ∈ round.support
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (Nat.cast_le.mpr (mem_support_interLevelRoundPMF_scannedLevels_bounds fmt weights G hne hr).2)
      (Nat.cast_le.mpr (mem_support_interLevelRoundPMF_digitSteps_le fmt weights G hne hr)))
      ENNReal.toReal_nonneg
  · simp [(round.apply_eq_zero_iff r).mpr hr]

private lemma summable_and_tsum_work_ebusSampleTracePMF_le :
    Summable (fun tr : EBUSSampleTrace fmt slotCount ↦
      (ebusSampleTracePMF fmt weights G hne slotCount ords tr).toReal * tr.work) ∧
    ∑' tr : EBUSSampleTrace fmt slotCount,
        (ebusSampleTracePMF fmt weights G hne slotCount ords tr).toReal * tr.work ≤
      (∑' t₁ : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
        (interLevelTracePMF fmt weights G hne t₁).toReal *
          PMF.traceCost (fun r ↦ (r.scannedLevels : ℝ) + (r.digitSteps : ℝ)) t₁) + 4 := by
  set μ := ebusSampleTracePMF fmt weights G hne slotCount ords
  let c := fun t₁ : PMF.RetryTrace (InterLevelRoundOutcome fmt.N) ↦
    PMF.traceCost (fun r ↦ (r.scannedLevels : ℝ) + (r.digitSteps : ℝ)) t₁
  have hc_nn : ∀ t₁, 0 ≤ c t₁ := fun t₁ ↦ PMF.traceCost_nonneg
    (fun r ↦ add_nonneg (Nat.cast_nonneg r.scannedLevels) (Nat.cast_nonneg r.digitSteps)) t₁
  have hinner : ∀ t₁ : PMF.RetryTrace (InterLevelRoundOutcome fmt.N),
      ∑' tr : EBUSSampleTrace fmt slotCount,
        (let i := t₁.2.2.outcome.getD ⟨0, fmt.hN⟩
         if hi : 1 ≤ slotCount i then
           (intraLevelItemTracePMF weights (fmt.levelExp i) (ords i) hi).map (EBUSSampleTrace.mk t₁)
         else PMF.pure ⟨t₁, defaultIntraRetryTrace fmt.b (slotCount i)⟩) tr *
          ENNReal.ofReal tr.work ≤ ENNReal.ofReal (c t₁ + 4) := fun t₁ ↦ by
    set i : Fin fmt.N := t₁.2.2.outcome.getD ⟨0, fmt.hN⟩
    dsimp only; split_ifs with hi
    · set ν := intraLevelItemTracePMF weights (fmt.levelExp i) (ords i) hi
      rw [tsum_map_ennreal_local]
      simp_rw [fun t₂ ↦ show ν t₂ * ENNReal.ofReal (EBUSSampleTrace.mk t₁ t₂).work =
          ν t₂ * ENNReal.ofReal (c t₁) + ν t₂ * ENNReal.ofReal (PMF.traceLength t₂ : ℝ) by
        rw [EBUSSampleTrace.work_def, ENNReal.ofReal_add (hc_nn t₁) (Nat.cast_nonneg _), mul_add]]
      rw [tsum_add, ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
      have hsum_len : Summable (fun t₂ ↦ (ν t₂).toReal * (PMF.traceLength t₂ : ℝ)) :=
        (PMF.summable_traceLength_retryTracePMF (intraLevelRoundPMF fmt.b (slotCount i) hi)
          (intraLevelDecode fmt.b (slotCount i) (levelSlotSig weights (fmt.levelExp i) (ords i)))
          (intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b (slotCount i) fmt.hb hi
            (levelSlotSig weights (fmt.levelExp i) (ords i))
            (levelSlotSig_normalized weights (fmt.levelExp i) (ords i)))).congr fun t₂ ↦ by
          dsimp only [ν]; rw [intraLevelItemTracePMF_def, intraLevelTracePMF_def,
            PMF.traceLength_def]; push_cast; rfl
      simp_rw [fun t₂ ↦ pmf_mul_ofReal_eq_local ν (PMF.traceLength t₂ : ℝ) t₂]
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) hsum_len,
        ENNReal.ofReal_add (hc_nn t₁) (by norm_num)]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (intraLevelItemTracePMF_expected_iterations_le_four weights (fmt.levelExp i) (ords i) hi))
    · classical
      set d : EBUSSampleTrace fmt slotCount := ⟨t₁, defaultIntraRetryTrace fmt.b (slotCount i)⟩
      rw [tsum_eq_single d (fun tr htr ↦ by simp [PMF.pure_apply, htr])]
      simp only [PMF.pure_apply, ↓reduceIte, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_; rw [EBUSSampleTrace.work_def]
      change c t₁ + (PMF.traceLength (defaultIntraRetryTrace fmt.b (slotCount i)) : ℝ) ≤ c t₁ + 4
      rw [defaultIntraRetryTrace_def, PMF.traceLength_mk]; push_cast; linarith
  have henn : ∑' tr : EBUSSampleTrace fmt slotCount, μ tr * ENNReal.ofReal tr.work ≤
      ENNReal.ofReal ((∑' t₁, (interLevelTracePMF fmt weights G hne t₁).toReal * c t₁) + 4) := by
    rw [show μ = _ from ebusSampleTracePMF_def fmt weights G hne slotCount ords,
      tsum_bind_ennreal_local]
    refine (tsum_le_tsum fun t₁ ↦ mul_le_mul_of_nonneg_left (hinner t₁) zero_le).trans_eq ?_
    simp_rw [fun t₁ ↦ ENNReal.ofReal_add (hc_nn t₁) (by norm_num : (0 : ℝ) ≤ 4), mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, (interLevelTracePMF fmt weights G hne).tsum_coe, one_mul]
    simp_rw [fun t₁ ↦ pmf_mul_ofReal_eq_local (interLevelTracePMF fmt weights G hne) (c t₁) t₁]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t₁ ↦ mul_nonneg ENNReal.toReal_nonneg (hc_nn t₁))
        (summable_interLevelWork fmt weights G hne),
      ENNReal.ofReal_add (tsum_nonneg fun t₁ ↦ mul_nonneg ENNReal.toReal_nonneg (hc_nn t₁))
        (by norm_num)]
  have hpt : (fun tr : EBUSSampleTrace fmt slotCount ↦ (μ tr).toReal * tr.work) =
      fun tr ↦ (μ tr * ENNReal.ofReal tr.work).toReal :=
    funext fun tr ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal tr.work_nonneg]
  refine ⟨(ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn)).congr
    fun tr ↦ (congrFun hpt tr).symm, ?_⟩
  rw [hpt, ← ENNReal.tsum_toReal_eq fun tr ↦
    ENNReal.mul_ne_top (μ.apply_ne_top tr) ENNReal.ofReal_ne_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq (ENNReal.toReal_ofReal
    (add_nonneg (tsum_nonneg fun t₁ ↦ mul_nonneg ENNReal.toReal_nonneg (hc_nn t₁)) (by norm_num)))

end WorkHelpers

/-- Expected total work `tr.work` is summable under `ebusSampleTracePMF` for every shift `G`. -/
theorem summable_work_ebusSampleTracePMF (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) (hne : 0 < activeCount weights)
    (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    Summable (fun tr : EBUSSampleTrace fmt slotCount ↦
      (ebusSampleTracePMF fmt weights G hne slotCount ords tr).toReal * tr.work) :=
  (summable_and_tsum_work_ebusSampleTracePMF_le fmt weights G hne slotCount ords).1

/-- Worst-case constant expected sampling work for a safe and good shift. -/
theorem ebusSampleTracePMF_expected_work_le (fmt : FloatFormat) {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight fmt)) (K : ℕ) (G : ℤ)
    (hne : 0 < activeCount weights) (hact : activeCount weights < 2 ^ fmt.b)
    (hsafe : IsSafeShift fmt weights G) (hgood : IsGoodShift fmt K weights G)
    (hNK : fmt.N < 2 ^ K) (slotCount : Fin fmt.N → ℕ)
    (ords : ∀ i, Fin (slotCount i) ≃ {j : ι // j ∈ levelActiveItems weights (fmt.levelExp i)}) :
    ∑' tr : EBUSSampleTrace fmt slotCount,
        (ebusSampleTracePMF fmt weights G hne slotCount ords tr).toReal * tr.work ≤
      ebusGoodShiftWorkBound fmt K := by
  rw [ebusGoodShiftWorkBound_def]
  exact (summable_and_tsum_work_ebusSampleTracePMF_le fmt weights G hne slotCount ords).2.trans
    (add_le_add (interLevelTracePMF_expected_work_le fmt weights K G hne hact hsafe hgood hNK)
      le_rfl)

end CoupledTraceAndWork

/-! ### Pre-Sample Lazy Shift Restoration and End-to-End Sampling Guarantees -/

section PreSampleRestoration

/-- Pre-sample global shift selector: keeps `G` if `2 ^ S.K ≤ totalApproxWeight weights G`,
and otherwise restores a strongly good shift via `lazyIncreaseShift S weights hne`. -/
noncomputable def preSampleShift (S : ShiftSchedule) {eMin : ℤ} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin))) (G : ℤ)
    (hne : 0 < activeCount weights) : ℤ :=
  if 2 ^ S.K ≤ totalApproxWeight weights G then G else lazyIncreaseShift S weights hne

/-- Unfolding formula for `preSampleShift`. -/
theorem preSampleShift_def (S : ShiftSchedule) {eMin : ℤ} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin))) (G : ℤ)
    (hne : 0 < activeCount weights) : preSampleShift S weights G hne =
      if 2 ^ S.K ≤ totalApproxWeight weights G then G else lazyIncreaseShift S weights hne := by rfl

/-- End-to-end pre-sample shift guarantees: `preSampleShift S weights G hne` produces a safe and
good shift, modifies at most `2 * S.b` approximate level summaries, and bounds total expected
sampling work (including summary repairs). -/
theorem preSampleShift_guarantees (S : ShiftSchedule) {eMin : ℤ} {ι : Type*} [Fintype ι]
    (weights : ι → Option (NormalizedWeight (S.toFloatFormat eMin))) (G : ℤ)
    (hne : 0 < activeCount weights) (hact : activeCount weights < 2 ^ S.b)
    (hsafe : IsSafeShift (S.toFloatFormat eMin) weights G)
    (slotCount : Fin (S.toFloatFormat eMin).N → ℕ)
    (ords : ∀ i : Fin (S.toFloatFormat eMin).N, Fin (slotCount i) ≃
      {j : ι // j ∈ levelActiveItems weights ((S.toFloatFormat eMin).levelExp i)}) :
    let G' := preSampleShift S weights G hne
    let changedSummaries := (Finset.univ.filter fun i : Fin S.N ↦
      approxLevelWeight weights G ((S.toFloatFormat eMin).levelExp i) ≠
        approxLevelWeight weights G' ((S.toFloatFormat eMin).levelExp i)).card
    IsSafeShift (S.toFloatFormat eMin) weights G' ∧
      IsGoodShift (S.toFloatFormat eMin) S.K weights G' ∧ changedSummaries ≤ 2 * S.b ∧
      (changedSummaries : ℝ) + ∑' tr : EBUSSampleTrace (S.toFloatFormat eMin) slotCount,
          (ebusSampleTracePMF (S.toFloatFormat eMin) weights G' hne slotCount ords tr).toReal *
            tr.work ≤
        2 * (S.b : ℝ) + ebusGoodShiftWorkBound (S.toFloatFormat eMin) S.K := by
  set G' := preSampleShift S weights G hne
  have hsg : IsSafeShift (S.toFloatFormat eMin) weights G' ∧
      IsGoodShift (S.toFloatFormat eMin) S.K weights G' := by
    dsimp only [G']; rw [preSampleShift_def]; split_ifs with hgood
    · exact ⟨hsafe, (isGoodShift_iff S.K weights G).mpr hgood⟩
    · obtain ⟨hs, hstrong⟩ := lazyIncreaseShift_isSafe_and_isStronglyGood S weights hne hact.le
      exact ⟨hs, hstrong.isGoodShift (le_trans S.hKL₀ S.hL₀L)⟩
  have hcard := card_approxLevelWeight_ne_of_safe_pair weights hact hsafe hsg.1
  exact ⟨hsg.1, hsg.2, hcard, add_le_add (by exact_mod_cast hcard)
    (ebusSampleTracePMF_expected_work_le (S.toFloatFormat eMin) weights S.K G' hne hact
      hsg.1 hsg.2 S.N_lt_two_pow_K slotCount ords)⟩

end PreSampleRestoration

/-! ### Concrete IEEE-64 Expected-Work Bound and Non-Vacuity Witness -/

section Witness

/-- For `ieee64ShiftSchedule` (`b = 64`, `N = 2098`, `K = 32`), the closed-form expected sampling
work bound `ebusGoodShiftWorkBound ieee64FloatFormat ieee64ShiftSchedule.K` is `< 133`. -/
theorem ieee64_ebusGoodShiftWorkBound_lt :
    ebusGoodShiftWorkBound ieee64FloatFormat ieee64ShiftSchedule.K < 133 := by
  rw [ebusGoodShiftWorkBound_def, ieee64FloatFormat_b, ieee64FloatFormat_N, ieee64ShiftSchedule_K]
  norm_num

private noncomputable def combW (lv s : ℕ) (hlv : lv < 2098) (hs1 : 2 ^ 63 ≤ s) (hs2 : s < 2 ^ 64) :
    NormalizedWeight (ieee64ShiftSchedule.toFloatFormat (-1137)) where
  level := ⟨lv, by rw [ieee64ShiftSchedule.toFloatFormat_N, ieee64ShiftSchedule_N]; exact hlv⟩
  sig := s
  sig_ge := by rw [ieee64ShiftSchedule.toFloatFormat_b, ieee64ShiftSchedule_b]; exact hs1
  sig_lt := by rw [ieee64ShiftSchedule.toFloatFormat_b, ieee64ShiftSchedule_b]; exact hs2

private noncomputable def combWeights (j : Fin 3) :
    Option (NormalizedWeight (ieee64ShiftSchedule.toFloatFormat (-1137))) :=
  if j = 0 then some (combW 1 (2 ^ 63) (by norm_num) le_rfl (by norm_num))
  else if j = 1 then some (combW 1 (3 * 2 ^ 62) (by norm_num) (by norm_num) (by norm_num))
  else some (combW 0 (2 ^ 63) (by norm_num) le_rfl (by norm_num))

/-- Concrete IEEE-64 witness on `Fin 3` across two distinct exponent levels starting from a safe
non-good shift `G = 0`: verifies the `IsBinaryFloat 64` bridge, non-trivial lazy shift
restoration, exact output probabilities under `ebusSamplePMF`, and total expected work `< 261`. -/
theorem exists_combinedSampler_nontrivial_witness :
    let fmt := ieee64ShiftSchedule.toFloatFormat (-1137)
    ∃ (weights : Fin 3 → Option (NormalizedWeight fmt)) (G : ℤ)
      (hne : 0 < activeCount weights) (slotCount : Fin fmt.N → ℕ)
      (ords : ∀ i, Fin (slotCount i) ≃
        {j : Fin 3 // j ∈ levelActiveItems weights (fmt.levelExp i)}),
      activeCount weights = 3 ∧
      (∀ j : Fin 3, FloatingPoint.IsBinaryFloat fmt.b (itemRealWeight (weights j))) ∧
      IsSafeShift fmt weights G ∧ ¬ IsGoodShift fmt ieee64ShiftSchedule.K weights G ∧
      IsSafeShift fmt weights (preSampleShift ieee64ShiftSchedule weights G hne) ∧
      IsGoodShift fmt ieee64ShiftSchedule.K weights
        (preSampleShift ieee64ShiftSchedule weights G hne) ∧
      (∀ j : Fin 3, (ebusSamplePMF fmt weights (preSampleShift ieee64ShiftSchedule weights G hne)
          hne slotCount ords j).toReal = itemRealWeight (weights j) / totalRawWeight weights) ∧
      ((Finset.univ.filter fun i : Fin ieee64ShiftSchedule.N ↦
          approxLevelWeight weights G (fmt.levelExp i) ≠
            approxLevelWeight weights (preSampleShift ieee64ShiftSchedule weights G hne)
              (fmt.levelExp i)).card : ℝ) +
        ∑' tr : EBUSSampleTrace fmt slotCount,
          (ebusSampleTracePMF fmt weights (preSampleShift ieee64ShiftSchedule weights G hne)
            hne slotCount ords tr).toReal * tr.work < 261 := by
  set fmt := ieee64ShiftSchedule.toFloatFormat (-1137)
  have hN1 : 1 < fmt.N := by
    rw [ieee64ShiftSchedule.toFloatFormat_N, ieee64ShiftSchedule_N]; norm_num
  have hN0 : 0 < fmt.N := by
    rw [ieee64ShiftSchedule.toFloatFormat_N, ieee64ShiftSchedule_N]; norm_num
  have hcard : activeCount combWeights = 3 := by
    rw [activeCount_def, show (Finset.univ.filter fun j : Fin 3 ↦ (combWeights j).isSome) =
      Finset.univ by ext j; fin_cases j <;> simp [combWeights], Finset.card_fin]
  have hne : 0 < activeCount combWeights := by omega
  have hact : activeCount combWeights < 2 ^ ieee64ShiftSchedule.b := by
    rw [hcard, ieee64ShiftSchedule_b]; norm_num
  let slotCount : Fin fmt.N → ℕ := fun i ↦ (levelActiveItems combWeights (fmt.levelExp i)).card
  let ords : ∀ i, Fin (slotCount i) ≃
      {j : Fin 3 // j ∈ levelActiveItems combWeights (fmt.levelExp i)} :=
    fun i ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hss : ∀ i : Fin fmt.N, levelSigSum combWeights (fmt.levelExp i) =
      if i.val = 1 then 5 * 2 ^ 62 else if i.val = 0 then 2 ^ 63 else 0 := fun i ↦ by
    rw [levelSigSum_def, Fin.sum_univ_three]; dsimp only [combWeights, Fin.isValue]
    simp only [↓reduceIte, Fin.reduceEq, itemLevelSig_some, NormalizedWeight.exp_def]
    change (if fmt.levelExp ⟨1, hN1⟩ = fmt.levelExp i then 2 ^ 63 else 0) +
      (if fmt.levelExp ⟨1, hN1⟩ = fmt.levelExp i then 3 * 2 ^ 62 else 0) +
      (if fmt.levelExp ⟨0, hN0⟩ = fmt.levelExp i then 2 ^ 63 else 0) = _
    simp only [FloatFormat.levelExp_inj, Fin.ext_iff]; split_ifs <;> omega
  have hA_unit : ∀ i : Fin fmt.N, i.val ≤ 1 →
      approxLevelWeight combWeights 0 (fmt.levelExp i) = 1 := fun i hi ↦ by
    have hlt : fmt.levelExp i < unitBucketThreshold fmt 0 (activeCount combWeights) := by
      rw [unitBucketThreshold_def, FloatFormat.levelExp_def, ieee64ShiftSchedule.toFloatFormat_eMin,
        ieee64ShiftSchedule.toFloatFormat_b, ieee64ShiftSchedule_b, hcard,
        show Nat.log 2 3 = 1 by decide]; omega
    rw [approxLevelWeight_eq_unit_of_lt_threshold combWeights hne 0 _ hlt, hss]; split_ifs <;> omega
  have hA_tot : totalApproxWeight combWeights 0 = 2 := by
    rw [totalApproxWeight_def]
    let S0 : Finset (Fin fmt.N) := {⟨0, hN0⟩, ⟨1, hN1⟩}
    rw [← Finset.sum_subset (Finset.subset_univ S0) (fun i _ hi ↦ by
        simp only [S0, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rw [approxLevelWeight_eq_zero_iff, hss]
        simp [show i.val ≠ 1 from fun h ↦ hi.2 (Fin.ext h),
          show i.val ≠ 0 from fun h ↦ hi.1 (Fin.ext h)]),
      Finset.sum_pair (by intro h; apply_fun Fin.val at h; norm_num at h),
      hA_unit _ (by norm_num), hA_unit _ (by norm_num)]
  have hsafe0 : IsSafeShift fmt combWeights 0 := by
    rw [isSafeShift_iff, hA_tot, ieee64ShiftSchedule.toFloatFormat_b, ieee64ShiftSchedule_b]
    norm_num
  have hnot_good0 : ¬ IsGoodShift fmt ieee64ShiftSchedule.K combWeights 0 := by
    rw [isGoodShift_iff, hA_tot, ieee64ShiftSchedule_K]; norm_num
  obtain ⟨hsafe', hgood', _, hwork_le⟩ :=
    preSampleShift_guarantees ieee64ShiftSchedule combWeights 0 hne hact hsafe0 slotCount ords
  use combWeights, 0, hne, slotCount, ords
  refine ⟨hcard, ?_, hsafe0, hnot_good0, hsafe', hgood',
    fun j ↦ ebusSamplePMF_toReal_apply _ _ _ _ _ _ j, ?_⟩
  · intro j; cases hw : combWeights j with
    | none => fin_cases j <;> simp [combWeights] at hw
    | some w => exact w.isBinaryFloat
  · refine lt_of_le_of_lt hwork_le ?_
    rw [← ieee64FloatFormat_eMin, ieee64ShiftSchedule_toFloatFormat, ieee64ShiftSchedule_b]
    push_cast; linarith [ieee64_ebusGoodShiftWorkBound_lt]

end Witness

end Papers.arxiv_2506_14062
