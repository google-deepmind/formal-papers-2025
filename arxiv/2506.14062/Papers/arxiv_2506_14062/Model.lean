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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Finite-Precision Weights, Level Summaries, and Global Shift Parameters

This module formalizes the finite-precision representation of positive weights, IEEE binary
floating-point normalization, exact and approximate exponent-level summaries, global shift
predicates, coarse mass estimation, and policy parameter admissibility for the Exact BUcket
Sampling (EBUS) algorithm of Hafner and Meligrana (`arXiv:2506.14062v2`).

## Main declarations

- `FloatFormat`, `FloatFormat.eMax`, `FloatFormat.levelExp`, `FloatFormat.levelIdxOfExp`,
  `NormalizedWeight`, `NormalizedWeight.exp`, `NormalizedWeight.realVal`,
  `NormalizedWeight.realVal_pos`, `NormalizedWeight.realVal_injective`.
- `ieeeBias`, `PositiveBinaryFloat`, `PositiveBinaryFloat.realVal`, `ieeeFloatFormat`,
  `PositiveBinaryFloat.normalize`, `PositiveBinaryFloat.normalize_realVal`,
  `ieee64FloatFormat`, `ieee64FloatFormat_N`.
- `activeCount`, `itemLevelSig`, `itemRealWeight`, `levelSigSum`, `levelExactWeight`,
  `approxLevelWeight`, `totalApproxWeight`, `totalExactMass`, `totalRawWeight`,
  `nonemptyLevelIndices`, `nonemptyLevelCount`, `totalRawWeight_eq_sum_items`,
  `totalExactMass_eq_mul_two_zpow`, `totalApproxWeight_sub_nonempty_le_totalExactMass`,
  `totalApproxWeight_sub_N_le_totalExactMass`, `totalExactMass_le_totalApproxWeight`.
- `IsSafeShift`, `IsGoodShift`, `IsStronglyGoodShift`, `IsStronglyGoodShift.isGoodShift`,
  `topNonemptyLevelIdx?`, `topNonemptyLevelIdx`, `topNonemptyLevelExp`, `tailNormalizedMass`,
  `coarseUpperPart`, `coarseEstimator`, `unitBucketThreshold`, `upperHalfThreshold`,
  `unitBucketThreshold_eq_floor_logb`.
- `ShiftSchedule`, `ShiftSchedule.toFloatFormat`, `ShiftSchedule.N_lt_two_pow_K`,
  `ShiftSchedule.b_add_ten_mul_two_pow_L_lt`, `ShiftSchedule.two_pow_K_add_delta_add_N_le`,
  `ShiftSchedule.two_pow_R_add_one_le`, `ShiftSchedule.six_le_b`, `ieee64ShiftSchedule`,
  `exists_nontrivial_ieee64_sampler_witness`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Section 3.1 (normalized significands, exponent bucketing, IEEE-64 level counts, exact
    significand sums $SS_\ell$, exact level weights $W_\ell$, approximate bucket sizes $A_\ell$,
    total approximate mass $A$, total exact mass $M$).
  - Section 3.3 (`def:safe-good-shifts`, `lem:coarse-estimator` definitions $Y_\lambda$, $H_r$,
    $E$, `thm:global-shift-adjustments` parameter constraints and IEEE-64 instantiation, and
    unit-bucket threshold $\theta(G, z)$).
  - Appendix B (`lem:upper-half-recomputation` upper-half threshold $\eta(G)$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators

/-! ### Floating-Point Format and Normalized Weights -/

/-- A fixed-precision binary floating-point format with `b`-bit normalized significands,
`N` contiguous exponent levels starting at `eMin`, and nondegeneracy `1 ≤ b` and `1 ≤ N`. -/
@[ext]
structure FloatFormat where
  /-- Word / normalized-significand bit width `b ≥ 1`. -/
  b : ℕ
  /-- Number of normalized exponent levels `N ≥ 1`. -/
  N : ℕ
  /-- Minimum normalized exponent `eMin`. -/
  eMin : ℤ
  /-- Word size is at least `1`. -/
  hb : 1 ≤ b
  /-- At least one exponent level exists. -/
  hN : 1 ≤ N

namespace FloatFormat

/-- Exclusive upper exponent bound `eMin + N`. -/
def eMax (fmt : FloatFormat) : ℤ := fmt.eMin + (fmt.N : ℤ)

/-- Unfolding formula for `FloatFormat.eMax`. -/
lemma eMax_def (fmt : FloatFormat) : fmt.eMax = fmt.eMin + (fmt.N : ℤ) := rfl

/-- Integer exponent corresponding to level index `i : Fin fmt.N`. -/
def levelExp (fmt : FloatFormat) (i : Fin fmt.N) : ℤ := fmt.eMin + (i : ℤ)

/-- Unfolding formula for `FloatFormat.levelExp`. -/
lemma levelExp_def (fmt : FloatFormat) (i : Fin fmt.N) :
    fmt.levelExp i = fmt.eMin + (i : ℤ) := rfl

/-- Every level exponent is at least `fmt.eMin`. -/
lemma eMin_le_levelExp (fmt : FloatFormat) (i : Fin fmt.N) : fmt.eMin ≤ fmt.levelExp i := by
  dsimp [levelExp]; omega

/-- Every level exponent is strictly below `fmt.eMin + fmt.N`. -/
lemma levelExp_lt_eMax (fmt : FloatFormat) (i : Fin fmt.N) :
    fmt.levelExp i < fmt.eMin + (fmt.N : ℤ) := by
  dsimp [levelExp]; omega

/-- `FloatFormat.levelExp` is strictly monotone in the level index. -/
lemma levelExp_strictMono (fmt : FloatFormat) : StrictMono fmt.levelExp := by
  intro _ _ hij; dsimp [levelExp]; omega

/-- `FloatFormat.levelExp` is injective. -/
lemma levelExp_injective (fmt : FloatFormat) : Function.Injective fmt.levelExp :=
  fmt.levelExp_strictMono.injective

/-- Injectivity equivalence for `FloatFormat.levelExp`. -/
@[simp, grind =]
lemma levelExp_inj (fmt : FloatFormat) (i j : Fin fmt.N) :
    fmt.levelExp i = fmt.levelExp j ↔ i = j :=
  fmt.levelExp_injective.eq_iff

/-- Monotonicity equivalence for `FloatFormat.levelExp`. -/
@[simp, grind =]
lemma levelExp_le_iff (fmt : FloatFormat) (i j : Fin fmt.N) :
    fmt.levelExp i ≤ fmt.levelExp j ↔ i ≤ j :=
  fmt.levelExp_strictMono.le_iff_le

/-- Strict monotonicity equivalence for `FloatFormat.levelExp`. -/
@[simp, grind =]
lemma levelExp_lt_iff (fmt : FloatFormat) (i j : Fin fmt.N) :
    fmt.levelExp i < fmt.levelExp j ↔ i < j :=
  fmt.levelExp_strictMono.lt_iff_lt

/-- Every integer exponent in `[fmt.eMin, fmt.eMin + fmt.N)` is realized by a level index. -/
lemma exists_levelExp_eq (fmt : FloatFormat) {ℓ : ℤ}
    (h1 : fmt.eMin ≤ ℓ) (h2 : ℓ < fmt.eMin + (fmt.N : ℤ)) :
    ∃ i : Fin fmt.N, fmt.levelExp i = ℓ :=
  ⟨⟨(ℓ - fmt.eMin).toNat, by omega⟩, by dsimp [levelExp]; omega⟩

/-- Inverse lookup from an integer exponent `ℓ` to `Option (Fin fmt.N)`. -/
def levelIdxOfExp (fmt : FloatFormat) (ℓ : ℤ) : Option (Fin fmt.N) :=
  if h : fmt.eMin ≤ ℓ ∧ ℓ < fmt.eMin + (fmt.N : ℤ) then
    some ⟨(ℓ - fmt.eMin).toNat, by omega⟩
  else
    none

/-- Lookup on `fmt.levelExp i` recovers `some i`. -/
@[simp, grind =]
lemma levelIdxOfExp_levelExp (fmt : FloatFormat) (i : Fin fmt.N) :
    fmt.levelIdxOfExp (fmt.levelExp i) = some i := by
  dsimp [levelIdxOfExp]
  split_ifs with h
  · congr 1; ext; dsimp [levelExp]; omega
  · exact False.elim (h ⟨fmt.eMin_le_levelExp i, fmt.levelExp_lt_eMax i⟩)

/-- Characterization of when `fmt.levelIdxOfExp ℓ = some i`. -/
lemma levelIdxOfExp_eq_some_iff (fmt : FloatFormat) (ℓ : ℤ) (i : Fin fmt.N) :
    fmt.levelIdxOfExp ℓ = some i ↔ fmt.levelExp i = ℓ := by
  constructor
  · intro h
    dsimp [levelIdxOfExp] at h
    split_ifs at h with hrange
    simp only [Option.some.injEq] at h
    subst h; dsimp [levelExp]; omega
  · intro h; subst h; exact fmt.levelIdxOfExp_levelExp i

end FloatFormat

/-- A positive finite-precision normalized weight in format `fmt`: a level index `level`
together with an integer significand `sig ∈ [2 ^ (fmt.b - 1), 2 ^ fmt.b)`. -/
@[ext]
structure NormalizedWeight (fmt : FloatFormat) where
  /-- Level index corresponding to the normalized exponent. -/
  level : Fin fmt.N
  /-- Normalized integer significand in `[2 ^ (fmt.b - 1), 2 ^ fmt.b)`. -/
  sig : ℕ
  /-- Lower normalization bound `2 ^ (fmt.b - 1) ≤ sig`. -/
  sig_ge : 2 ^ (fmt.b - 1) ≤ sig
  /-- Upper normalization bound `sig < 2 ^ fmt.b`. -/
  sig_lt : sig < 2 ^ fmt.b

namespace NormalizedWeight

/-- Normalized integer exponent `fmt.levelExp w.level`. -/
def exp {fmt : FloatFormat} (w : NormalizedWeight fmt) : ℤ := fmt.levelExp w.level

lemma exp_def {fmt : FloatFormat} (w : NormalizedWeight fmt) : w.exp = fmt.levelExp w.level := rfl

/-- Exact positive real value `w.sig * 2 ^ w.exp` represented by `w`. -/
noncomputable def realVal {fmt : FloatFormat} (w : NormalizedWeight fmt) : ℝ :=
  (w.sig : ℝ) * (2 : ℝ) ^ w.exp

lemma realVal_def {fmt : FloatFormat} (w : NormalizedWeight fmt) :
    w.realVal = (w.sig : ℝ) * (2 : ℝ) ^ w.exp := rfl

/-- Every normalized weight has strictly positive integer significand. -/
lemma sig_pos {fmt : FloatFormat} (w : NormalizedWeight fmt) : 0 < w.sig :=
  lt_of_lt_of_le (Nat.pow_pos (by norm_num)) w.sig_ge

/-- Every normalized weight has strictly positive real value. -/
lemma realVal_pos {fmt : FloatFormat} (w : NormalizedWeight fmt) : 0 < w.realVal := by
  dsimp [realVal]; have := w.sig_pos; positivity

/-- Every normalized weight has nonnegative real value. -/
lemma realVal_nonneg {fmt : FloatFormat} (w : NormalizedWeight fmt) : 0 ≤ w.realVal :=
  w.realVal_pos.le

/-- Binade bounds for a normalized weight: `2 ^ (b - 1 + exp) ≤ realVal < 2 ^ (b + exp)`. -/
lemma realVal_bounds {fmt : FloatFormat} (w : NormalizedWeight fmt) :
    (2 : ℝ) ^ ((fmt.b : ℤ) - 1 + w.exp) ≤ w.realVal ∧
      w.realVal < (2 : ℝ) ^ ((fmt.b : ℤ) + w.exp) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow : (0 : ℝ) < (2 : ℝ) ^ w.exp := by positivity
  have hlo : ((2 ^ (fmt.b - 1) : ℕ) : ℝ) ≤ (w.sig : ℝ) := by exact_mod_cast w.sig_ge
  have hhi : (w.sig : ℝ) < ((2 ^ fmt.b : ℕ) : ℝ) := by exact_mod_cast w.sig_lt
  have hb1 : ((fmt.b - 1 : ℕ) : ℤ) = (fmt.b : ℤ) - 1 := by have := fmt.hb; omega
  constructor
  · calc (2 : ℝ) ^ ((fmt.b : ℤ) - 1 + w.exp)
        = (2 : ℝ) ^ ((fmt.b - 1 : ℕ) : ℤ) * (2 : ℝ) ^ w.exp := by rw [hb1, zpow_add₀ h2ne]
    _ = ((2 ^ (fmt.b - 1) : ℕ) : ℝ) * (2 : ℝ) ^ w.exp := by simp
    _ ≤ (w.sig : ℝ) * (2 : ℝ) ^ w.exp := mul_le_mul_of_nonneg_right hlo hpow.le
  · calc (w.sig : ℝ) * (2 : ℝ) ^ w.exp
        < ((2 ^ fmt.b : ℕ) : ℝ) * (2 : ℝ) ^ w.exp := mul_lt_mul_of_pos_right hhi hpow
    _ = (2 : ℝ) ^ (fmt.b : ℤ) * (2 : ℝ) ^ w.exp := by simp
    _ = (2 : ℝ) ^ ((fmt.b : ℤ) + w.exp) := (zpow_add₀ h2ne _ _).symm

/-- Strictly smaller level implies strictly smaller real value. -/
lemma realVal_lt_of_level_lt {fmt : FloatFormat} {w₁ w₂ : NormalizedWeight fmt}
    (hlt : w₁.level < w₂.level) : w₁.realVal < w₂.realVal := by
  have hexp : w₁.exp + 1 ≤ w₂.exp := by
    dsimp [exp]; have := (fmt.levelExp_lt_iff _ _).mpr hlt; omega
  have hmid : (2 : ℝ) ^ ((fmt.b : ℤ) + w₁.exp) ≤ (2 : ℝ) ^ ((fmt.b : ℤ) - 1 + w₂.exp) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith [(realVal_bounds w₁).2, (realVal_bounds w₂).1]

/-- Two normalized weights with the same real value are identical. -/
lemma realVal_injective {fmt : FloatFormat} :
    Function.Injective (realVal : NormalizedWeight fmt → ℝ) := by
  intro w₁ w₂ hval
  have hlevel : w₁.level = w₂.level := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hval (ne_of_lt (realVal_lt_of_level_lt hlt))
    · exact absurd hval.symm (ne_of_lt (realVal_lt_of_level_lt hgt))
  have hsig_real : (w₁.sig : ℝ) = (w₂.sig : ℝ) := by
    dsimp [realVal] at hval; have hexp : w₁.exp = w₂.exp := by simp [exp, hlevel]
    rw [hexp] at hval; exact mul_right_cancel₀ (by positivity) hval
  ext
  · exact congrArg Fin.val hlevel
  · exact Nat.cast_injective hsig_real

end NormalizedWeight

/-! ### Genuine IEEE Binary Floating-Point Embedding -/

/-- Standard IEEE exponent bias `2 ^ (expWidth - 1) - 1`. -/
def ieeeBias (expWidth : ℕ) : ℤ := (2 ^ (expWidth - 1) : ℤ) - 1

lemma ieeeBias_def (expWidth : ℕ) : ieeeBias expWidth = (2 ^ (expWidth - 1) : ℤ) - 1 := rfl

/-- Positive finite IEEE binary floating-point number with precision `prec` (including the implicit
leading bit) and exponent field width `expWidth`. -/
@[ext]
structure PositiveBinaryFloat (prec expWidth : ℕ) where
  /-- Biased exponent field `< 2 ^ expWidth - 1` (excluding `Inf`/`NaN`). -/
  biasedExp : Fin (2 ^ expWidth)
  /-- Trailing mantissa field of `prec - 1` bits. -/
  mantissa : Fin (2 ^ (prec - 1))
  /-- Finite bound excluding `Inf` and `NaN` encodings. -/
  exp_lt : biasedExp.val < 2 ^ expWidth - 1
  /-- Subnormal representations (`biasedExp = 0`) have positive mantissa. -/
  subnormal_pos : biasedExp.val = 0 → 0 < mantissa.val

namespace PositiveBinaryFloat

/-- Predicate indicating whether a positive IEEE binary float is subnormal. -/
def isSubnormal {prec expWidth : ℕ} (x : PositiveBinaryFloat prec expWidth) : Prop :=
  x.biasedExp.val = 0

/-- Predicate indicating whether a positive IEEE binary float is normal. -/
def isNormal {prec expWidth : ℕ} (x : PositiveBinaryFloat prec expWidth) : Prop :=
  x.biasedExp.val ≠ 0

/-- Exact positive real value of an IEEE binary float `x`. -/
noncomputable def realVal {prec expWidth : ℕ} (x : PositiveBinaryFloat prec expWidth) : ℝ :=
  if x.biasedExp.val = 0 then
    (x.mantissa.val : ℝ) * (2 : ℝ) ^ (1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ))
  else
    ((2 ^ (prec - 1) + x.mantissa.val : ℕ) : ℝ) *
      (2 : ℝ) ^ ((x.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ))

/-- Unfolding formula for `PositiveBinaryFloat.realVal` on subnormal numbers. -/
lemma realVal_of_subnormal {prec expWidth : ℕ} (x : PositiveBinaryFloat prec expWidth)
    (hx : x.biasedExp.val = 0) :
    x.realVal =
      (x.mantissa.val : ℝ) * (2 : ℝ) ^ (1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) := by
  dsimp [realVal]; split_ifs; rfl

/-- Unfolding formula for `PositiveBinaryFloat.realVal` on normal numbers. -/
lemma realVal_of_normal {prec expWidth : ℕ} (x : PositiveBinaryFloat prec expWidth)
    (hx : x.biasedExp.val ≠ 0) :
    x.realVal =
      ((2 ^ (prec - 1) + x.mantissa.val : ℕ) : ℝ) *
        (2 : ℝ) ^ ((x.biasedExp.val : ℤ) - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ)) := by
  dsimp [realVal]; split_ifs with h
  · exact False.elim (hx h)
  · rfl

/-- Every `PositiveBinaryFloat` represents a strictly positive real value. -/
lemma realVal_pos {prec expWidth : ℕ} (x : PositiveBinaryFloat prec expWidth) :
    0 < x.realVal := by
  dsimp [realVal]; split_ifs with h
  · have := x.subnormal_pos h; positivity
  · positivity

end PositiveBinaryFloat

/-- Normalized `FloatFormat` hosting all positive finite `PositiveBinaryFloat prec expWidth`
values inside `b`-bit normalized words (`1 ≤ prec`, `2 ≤ expWidth`, `prec ≤ b`). -/
def ieeeFloatFormat (prec expWidth b : ℕ) (hprec : 1 ≤ prec) (hexp : 2 ≤ expWidth)
    (hb : prec ≤ b) : FloatFormat where
  b := b
  N := (2 ^ expWidth - 2) + (prec - 1)
  eMin := 1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ) - ((b - 1 : ℕ) : ℤ)
  hb := le_trans hprec hb
  hN := by
    have h4 : 4 ≤ 2 ^ expWidth :=
      calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ expWidth := Nat.pow_le_pow_right (by norm_num) hexp
    omega

lemma ieeeFloatFormat_N (prec expWidth b : ℕ) (hprec : 1 ≤ prec) (hexp : 2 ≤ expWidth)
    (hb : prec ≤ b) :
    (ieeeFloatFormat prec expWidth b hprec hexp hb).N = (2 ^ expWidth - 2) + (prec - 1) := rfl

lemma ieeeFloatFormat_eMin (prec expWidth b : ℕ) (hprec : 1 ≤ prec) (hexp : 2 ≤ expWidth)
    (hb : prec ≤ b) :
    (ieeeFloatFormat prec expWidth b hprec hexp hb).eMin =
      1 - ieeeBias expWidth - ((prec - 1 : ℕ) : ℤ) - ((b - 1 : ℕ) : ℤ) := rfl

namespace PositiveBinaryFloat

lemma log_mantissa_lt {prec : ℕ} {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < 2 ^ (prec - 1)) :
    Nat.log 2 m < prec - 1 :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp
    (lt_of_le_of_lt (Nat.pow_log_le_self 2 (Nat.ne_of_gt hm_pos)) hm_lt)

/-- Exact normalization embedding from `PositiveBinaryFloat prec expWidth` into
`NormalizedWeight (ieeeFloatFormat prec expWidth b hprec hexp hb)`. -/
def normalize {prec expWidth b : ℕ} (hprec : 1 ≤ prec) (hexp : 2 ≤ expWidth)
    (hb : prec ≤ b) (x : PositiveBinaryFloat prec expWidth) :
    NormalizedWeight (ieeeFloatFormat prec expWidth b hprec hexp hb) :=
  if hsub : x.biasedExp.val = 0 then
    let k := Nat.log 2 x.mantissa.val
    have hm_pos : 0 < x.mantissa.val := x.subnormal_pos hsub
    have hk_lt : k < prec - 1 := log_mantissa_lt hm_pos x.mantissa.isLt
    have hpow_le : 2 ^ k ≤ x.mantissa.val := Nat.pow_log_le_self 2 (Nat.ne_of_gt hm_pos)
    have hpow_lt : x.mantissa.val < 2 ^ (k + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) x.mantissa.val
    { level := ⟨k, by dsimp [ieeeFloatFormat]; omega⟩
      sig := x.mantissa.val * 2 ^ ((b - 1) - k)
      sig_ge := by
        dsimp [ieeeFloatFormat]
        have hpow_eq : 2 ^ (b - 1) = 2 ^ k * 2 ^ ((b - 1) - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_eq]; exact Nat.mul_le_mul_right _ hpow_le
      sig_lt := by
        dsimp [ieeeFloatFormat]
        have hpow_eq : 2 ^ b = 2 ^ (k + 1) * 2 ^ ((b - 1) - k) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_right hpow_lt (Nat.pow_pos (by norm_num)) }
  else
    have hexp_pos : 1 ≤ x.biasedExp.val := Nat.pos_of_ne_zero hsub
    have hexp_lt : x.biasedExp.val < 2 ^ expWidth - 1 := x.exp_lt
    have hm_lt : x.mantissa.val < 2 ^ (prec - 1) := x.mantissa.isLt
    { level := ⟨(prec - 1) + (x.biasedExp.val - 1), by dsimp [ieeeFloatFormat]; omega⟩
      sig := (2 ^ (prec - 1) + x.mantissa.val) * 2 ^ (b - prec)
      sig_ge := by
        dsimp [ieeeFloatFormat]
        have hpow_eq : 2 ^ (b - 1) = 2 ^ (prec - 1) * 2 ^ (b - prec) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_eq]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      sig_lt := by
        dsimp [ieeeFloatFormat]
        have hsum_lt : 2 ^ (prec - 1) + x.mantissa.val < 2 ^ prec := by
          have : 2 ^ prec = 2 ^ (prec - 1) + 2 ^ (prec - 1) := by
            calc 2 ^ prec = 2 ^ ((prec - 1) + 1) := by congr 1; omega
            _ = 2 ^ (prec - 1) + 2 ^ (prec - 1) := by ring
          omega
        have hpow_eq : 2 ^ b = 2 ^ prec * 2 ^ (b - prec) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_eq]; exact Nat.mul_lt_mul_of_pos_right hsum_lt (Nat.pow_pos (by norm_num)) }

/-- Normalization preserves exact real value for every `PositiveBinaryFloat`. -/
@[simp, grind =]
theorem normalize_realVal {prec expWidth b : ℕ} (hprec : 1 ≤ prec) (hexp : 2 ≤ expWidth)
    (hb : prec ≤ b) (x : PositiveBinaryFloat prec expWidth) :
    (x.normalize hprec hexp hb).realVal = x.realVal := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  dsimp [NormalizedWeight.realVal, NormalizedWeight.exp, FloatFormat.levelExp, normalize]
  split_ifs with hsub
  · have hm_pos : 0 < x.mantissa.val := x.subnormal_pos hsub
    have hk_lt : Nat.log 2 x.mantissa.val < prec - 1 := log_mantissa_lt hm_pos x.mantissa.isLt
    rw [realVal_of_subnormal x hsub]; push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) ((b - 1) - Nat.log 2 x.mantissa.val), ← zpow_add₀ h2ne]
    congr 2; dsimp [ieeeFloatFormat]; omega
  · have hexp_pos : 1 ≤ x.biasedExp.val := Nat.pos_of_ne_zero hsub
    rw [realVal_of_normal x hsub]; push_cast
    rw [mul_assoc, ← zpow_natCast (2 : ℝ) (b - prec), ← zpow_add₀ h2ne]
    congr 2; dsimp [ieeeFloatFormat]; omega

end PositiveBinaryFloat

/-- IEEE 754 binary64 floating-point normalized format (`prec = 53`, `expWidth = 11`, `b = 64`). -/
def ieee64FloatFormat : FloatFormat :=
  ieeeFloatFormat 53 11 64 (by norm_num) (by norm_num) (by norm_num)

/-- IEEE 754 binary64 has `2098` normalized exponent levels (`2046` normal + `52` subnormal). -/
@[simp] theorem ieee64FloatFormat_N : ieee64FloatFormat.N = 2098 := by
  norm_num [ieee64FloatFormat, ieeeFloatFormat]

@[simp] theorem ieee64FloatFormat_b : ieee64FloatFormat.b = 64 := rfl

@[simp] theorem ieee64FloatFormat_eMin : ieee64FloatFormat.eMin = -1137 := by
  norm_num [ieee64FloatFormat, ieeeFloatFormat, ieeeBias]

/-! ### Weight Configurations, Exact Sums, and Approximate Level Summaries -/

section WeightSummaries

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- Number of active (positive-weight) items `z = |{j : w_j > 0}|`. -/
def activeCount (weights : ι → Option (NormalizedWeight fmt)) : ℕ :=
  (Finset.univ.filter fun j ↦ (weights j).isSome).card

lemma activeCount_def (weights : ι → Option (NormalizedWeight fmt)) :
    activeCount weights = (Finset.univ.filter fun j ↦ (weights j).isSome).card := rfl

/-- Normalized significand contribution of a single optional weight to level `ℓ`. -/
def itemLevelSig (nw : Option (NormalizedWeight fmt)) (ℓ : ℤ) : ℕ :=
  match nw with | none => 0 | some w => if w.exp = ℓ then w.sig else 0

@[simp] lemma itemLevelSig_none (ℓ : ℤ) : itemLevelSig (fmt := fmt) none ℓ = 0 := rfl
@[simp] lemma itemLevelSig_some (w : NormalizedWeight fmt) (ℓ : ℤ) :
    itemLevelSig (some w) ℓ = if w.exp = ℓ then w.sig else 0 := rfl

/-- Real value of a single optional weight (`0` for `none`). -/
noncomputable def itemRealWeight (nw : Option (NormalizedWeight fmt)) : ℝ :=
  match nw with | none => 0 | some w => w.realVal

@[simp] lemma itemRealWeight_none : itemRealWeight (fmt := fmt) none = 0 := rfl
@[simp] lemma itemRealWeight_some (w : NormalizedWeight fmt) :
    itemRealWeight (some w) = w.realVal := rfl

lemma itemRealWeight_nonneg (nw : Option (NormalizedWeight fmt)) : 0 ≤ itemRealWeight nw := by
  cases nw with | none => simp | some w => exact w.realVal_nonneg

/-- Exact significand sum `SS_ℓ` of all weights at normalized exponent `ℓ`. -/
def levelSigSum (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) : ℕ :=
  ∑ j : ι, itemLevelSig (weights j) ℓ

lemma levelSigSum_def (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) :
    levelSigSum weights ℓ = ∑ j : ι, itemLevelSig (weights j) ℓ := rfl

/-- Exact real weight `W_ℓ = SS_ℓ * 2 ^ ℓ` at exponent `ℓ`. -/
noncomputable def levelExactWeight (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) : ℝ :=
  (levelSigSum weights ℓ : ℝ) * (2 : ℝ) ^ ℓ

lemma levelExactWeight_def (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) :
    levelExactWeight weights ℓ = (levelSigSum weights ℓ : ℝ) * (2 : ℝ) ^ ℓ := rfl

/-- Every level strictly below `fmt.eMin` has zero significand sum. -/
lemma levelSigSum_eq_zero_of_lt_eMin (weights : ι → Option (NormalizedWeight fmt)) {ℓ : ℤ}
    (hℓ : ℓ < fmt.eMin) : levelSigSum weights ℓ = 0 := by
  apply Finset.sum_eq_zero; intro j _
  cases hw : weights j with
  | none => simp
  | some w =>
    simp only [itemLevelSig_some]; split_ifs with h
    · have hmin := fmt.eMin_le_levelExp w.level
      rw [← NormalizedWeight.exp_def w, h] at hmin; omega
    · rfl

/-- Every level at or above `fmt.eMin + fmt.N` has zero significand sum. -/
lemma levelSigSum_eq_zero_of_ge_eMax (weights : ι → Option (NormalizedWeight fmt)) {ℓ : ℤ}
    (hℓ : fmt.eMin + (fmt.N : ℤ) ≤ ℓ) : levelSigSum weights ℓ = 0 := by
  apply Finset.sum_eq_zero; intro j _
  cases hw : weights j with
  | none => simp
  | some w =>
    simp only [itemLevelSig_some]; split_ifs with h
    · have hmax := fmt.levelExp_lt_eMax w.level
      rw [← NormalizedWeight.exp_def w, h] at hmax; omega
    · rfl

/-- Level bounds for a nonempty level: `2 ^ (b - 1) ≤ SS_ℓ` and `SS_ℓ < activeCount * 2 ^ b`. -/
lemma levelSigSum_nonempty_bounds (weights : ι → Option (NormalizedWeight fmt)) {ℓ : ℤ}
    (hne : 0 < levelSigSum weights ℓ) :
    2 ^ (fmt.b - 1) ≤ levelSigSum weights ℓ ∧
      levelSigSum weights ℓ < activeCount weights * 2 ^ fmt.b := by
  have hex : ∃ j : ι, itemLevelSig (weights j) ℓ ≠ 0 := by
    by_contra h; push Not at h
    have : levelSigSum weights ℓ = 0 := Finset.sum_eq_zero fun j _ ↦ h j
    omega
  obtain ⟨j₀, hj₀⟩ := hex
  have hlo : 2 ^ (fmt.b - 1) ≤ levelSigSum weights ℓ := by
    cases hw : weights j₀ with
    | none => simp [hw] at hj₀
    | some w =>
      simp only [hw, itemLevelSig_some] at hj₀
      split_ifs at hj₀ with heq
      · calc 2 ^ (fmt.b - 1) ≤ w.sig := w.sig_ge
        _ = itemLevelSig (weights j₀) ℓ := by simp [hw, heq]
        _ ≤ ∑ j : ι, itemLevelSig (weights j) ℓ :=
              Finset.single_le_sum (f := fun j ↦ itemLevelSig (weights j) ℓ)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      · exact False.elim (hj₀ rfl)
  have hsub : ∀ j : ι, itemLevelSig (weights j) ℓ ≤
      if (weights j).isSome then 2 ^ fmt.b - 1 else 0 := by
    intro j
    cases hw : weights j with
    | none => simp
    | some w =>
      simp only [Option.isSome_some, ↓reduceIte, itemLevelSig_some]
      split_ifs <;> [exact Nat.le_pred_of_lt w.sig_lt; exact Nat.zero_le _]
  have hact_pos : 0 < activeCount weights := by
    refine Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    cases hw : weights j₀ with | none => simp [hw] at hj₀ | some _ => simp
  have h2b : 1 ≤ 2 ^ fmt.b := Nat.pow_pos (by norm_num)
  have hsum_le : levelSigSum weights ℓ ≤ activeCount weights * (2 ^ fmt.b - 1) := by
    calc levelSigSum weights ℓ
        ≤ ∑ j : ι, (if (weights j).isSome then 2 ^ fmt.b - 1 else 0) :=
            Finset.sum_le_sum fun j _ ↦ hsub j
    _ = activeCount weights * (2 ^ fmt.b - 1) := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
  exact ⟨hlo, lt_of_le_of_lt hsum_le (Nat.mul_lt_mul_of_pos_left (by omega) hact_pos)⟩

/-- `2 ^ (b - 1) ≤ SS_ℓ` whenever `0 < SS_ℓ`. -/
lemma levelSigSum_nonempty_ge (weights : ι → Option (NormalizedWeight fmt)) {ℓ : ℤ}
    (hne : 0 < levelSigSum weights ℓ) : 2 ^ (fmt.b - 1) ≤ levelSigSum weights ℓ :=
  (levelSigSum_nonempty_bounds weights hne).1

/-- `SS_ℓ < activeCount weights * 2 ^ b` whenever `0 < SS_ℓ`. -/
lemma levelSigSum_lt_activeCount_mul (weights : ι → Option (NormalizedWeight fmt)) {ℓ : ℤ}
    (hne : 0 < levelSigSum weights ℓ) :
    levelSigSum weights ℓ < activeCount weights * 2 ^ fmt.b :=
  (levelSigSum_nonempty_bounds weights hne).2

/-- Global bound `SS_ℓ ≤ activeCount weights * 2 ^ b` holding even when `SS_ℓ = 0`. -/
lemma levelSigSum_le_activeCount_mul (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) :
    levelSigSum weights ℓ ≤ activeCount weights * 2 ^ fmt.b := by
  by_cases h : 0 < levelSigSum weights ℓ
  · exact (levelSigSum_lt_activeCount_mul weights h).le
  · have h0 : levelSigSum weights ℓ = 0 := by omega
    rw [h0]; exact Nat.zero_le _

/-- `levelExactWeight` at exponent `ℓ` scaled by `2 ^ G`. -/
lemma levelExactWeight_mul_two_zpow (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    levelExactWeight weights ℓ * (2 : ℝ) ^ G =
      (levelSigSum weights ℓ : ℝ) * (2 : ℝ) ^ (ℓ + G) := by
  dsimp [levelExactWeight]; rw [mul_assoc, ← zpow_add₀ (by norm_num)]

/-- Nonnegativity of `levelExactWeight`. -/
lemma levelExactWeight_nonneg (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) :
    0 ≤ levelExactWeight weights ℓ := by
  dsimp [levelExactWeight]; positivity

/-- Nonnegativity of the floor `⌊W_ℓ * 2 ^ G⌋` (so `Int.toNat` incurs zero truncation). -/
lemma floor_levelExactWeight_mul_nonneg (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    0 ≤ ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G⌋ := by
  refine Int.floor_nonneg.mpr ?_
  have := levelExactWeight_nonneg weights ℓ; positivity

/-- Approximate level weight `A_ℓ(G) = 0` when `SS_ℓ = 0`, and `⌊W_ℓ * 2 ^ G⌋ + 1` otherwise. -/
noncomputable def approxLevelWeight (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) : ℕ :=
  if levelSigSum weights ℓ = 0 then 0
  else Int.toNat ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G⌋ + 1

lemma approxLevelWeight_def (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    approxLevelWeight weights G ℓ =
      if levelSigSum weights ℓ = 0 then 0
      else Int.toNat ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G⌋ + 1 := rfl

@[simp]
lemma approxLevelWeight_eq_zero_of_sigSum_zero
    {weights : ι → Option (NormalizedWeight fmt)} {ℓ : ℤ} (G : ℤ)
    (h0 : levelSigSum weights ℓ = 0) : approxLevelWeight weights G ℓ = 0 := by
  dsimp [approxLevelWeight]; split_ifs; rfl

lemma approxLevelWeight_eq_of_sigSum_pos
    {weights : ι → Option (NormalizedWeight fmt)} {ℓ : ℤ} (G : ℤ)
    (hpos : 0 < levelSigSum weights ℓ) :
    approxLevelWeight weights G ℓ = Int.toNat ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G⌋ + 1 := by
  dsimp [approxLevelWeight]; split_ifs with h
  · omega
  · rfl

@[simp]
lemma approxLevelWeight_eq_zero_iff (weights : ι → Option (NormalizedWeight fmt)) (G ℓ : ℤ) :
    approxLevelWeight weights G ℓ = 0 ↔ levelSigSum weights ℓ = 0 := by
  dsimp [approxLevelWeight]; split_ifs with h <;> simp [h]

/-- Exact integer-floor representation of `approxLevelWeight` at a nonempty level. -/
lemma approxLevelWeight_cast_int_of_pos
    {weights : ι → Option (NormalizedWeight fmt)} {ℓ : ℤ} (G : ℤ)
    (hpos : 0 < levelSigSum weights ℓ) :
    (approxLevelWeight weights G ℓ : ℤ) = ⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G⌋ + 1 := by
  rw [approxLevelWeight_eq_of_sigSum_pos G hpos]
  push_cast
  rw [Int.toNat_of_nonneg (floor_levelExactWeight_mul_nonneg weights G ℓ)]

/-- Exact real-valued floor representation of `approxLevelWeight` at a nonempty level. -/
lemma approxLevelWeight_cast_real_of_pos
    {weights : ι → Option (NormalizedWeight fmt)} {ℓ : ℤ} (G : ℤ)
    (hpos : 0 < levelSigSum weights ℓ) :
    (approxLevelWeight weights G ℓ : ℝ) =
      (⌊levelExactWeight weights ℓ * (2 : ℝ) ^ G⌋ : ℝ) + 1 := by
  exact_mod_cast approxLevelWeight_cast_int_of_pos G hpos

/-- Upper and lower bounds relating `A_ℓ(G)` and `W_ℓ * 2 ^ G` for a nonempty level. -/
lemma approxLevelWeight_bounds_of_pos
    {weights : ι → Option (NormalizedWeight fmt)} {ℓ : ℤ} (G : ℤ)
    (hpos : 0 < levelSigSum weights ℓ) :
    (approxLevelWeight weights G ℓ : ℝ) - 1 ≤ levelExactWeight weights ℓ * (2 : ℝ) ^ G ∧
      levelExactWeight weights ℓ * (2 : ℝ) ^ G < (approxLevelWeight weights G ℓ : ℝ) := by
  rw [approxLevelWeight_cast_real_of_pos G hpos]
  exact ⟨by linarith [Int.floor_le (levelExactWeight weights ℓ * (2 : ℝ) ^ G)],
    Int.lt_floor_add_one _⟩

/-- For every level `ℓ` and shift `G`, `W_ℓ * 2 ^ G ≤ A_ℓ(G)`. -/
lemma levelExactWeight_mul_le_approxLevelWeight (weights : ι → Option (NormalizedWeight fmt))
    (G ℓ : ℤ) :
    levelExactWeight weights ℓ * (2 : ℝ) ^ G ≤ (approxLevelWeight weights G ℓ : ℝ) := by
  by_cases h : levelSigSum weights ℓ = 0
  · simp [levelExactWeight, h]
  · exact (approxLevelWeight_bounds_of_pos G (Nat.pos_of_ne_zero h)).2.le

/-- Total approximate mass `A(G) = ∑ i, A_{levelExp i}(G)`. -/
noncomputable def totalApproxWeight (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) : ℕ :=
  ∑ i : Fin fmt.N, approxLevelWeight weights G (fmt.levelExp i)

lemma totalApproxWeight_def (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    totalApproxWeight weights G = ∑ i : Fin fmt.N, approxLevelWeight weights G (fmt.levelExp i) :=
  rfl

/-- Total exact scaled mass `M(G) = ∑ i, W_{levelExp i} * 2 ^ G`. -/
noncomputable def totalExactMass (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) : ℝ :=
  ∑ i : Fin fmt.N, levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G

lemma totalExactMass_def (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    totalExactMass weights G =
      ∑ i : Fin fmt.N, levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G := rfl

/-- Total unshifted exact weight `∑ i, W_{levelExp i}`. -/
noncomputable def totalRawWeight (weights : ι → Option (NormalizedWeight fmt)) : ℝ :=
  ∑ i : Fin fmt.N, levelExactWeight weights (fmt.levelExp i)

lemma totalRawWeight_def (weights : ι → Option (NormalizedWeight fmt)) :
    totalRawWeight weights = ∑ i : Fin fmt.N, levelExactWeight weights (fmt.levelExp i) := rfl

/-- Nonnegativity of `totalExactMass`. -/
lemma totalExactMass_nonneg (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    0 ≤ totalExactMass weights G := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have := levelExactWeight_nonneg weights (fmt.levelExp i); positivity

/-- Nonnegativity of `totalRawWeight`. -/
lemma totalRawWeight_nonneg (weights : ι → Option (NormalizedWeight fmt)) :
    0 ≤ totalRawWeight weights :=
  Finset.sum_nonneg fun i _ ↦ levelExactWeight_nonneg weights (fmt.levelExp i)

/-- `totalRawWeight` equals the sum of individual item weights. -/
theorem totalRawWeight_eq_sum_items (weights : ι → Option (NormalizedWeight fmt)) :
    totalRawWeight weights = ∑ j : ι, itemRealWeight (weights j) := by
  dsimp [totalRawWeight, levelExactWeight, levelSigSum]
  simp_rw [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hw : weights j with
  | none => simp
  | some w =>
    simp only [itemRealWeight_some, NormalizedWeight.realVal_def, NormalizedWeight.exp_def,
      itemLevelSig_some]
    rw [Finset.sum_eq_single w.level]
    · simp
    · intro _ _ hi; simp [hi.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- `totalExactMass weights G = totalRawWeight weights * 2 ^ G`. -/
theorem totalExactMass_eq_mul_two_zpow (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    totalExactMass weights G = totalRawWeight weights * (2 : ℝ) ^ G := by
  dsimp [totalExactMass, totalRawWeight]; rw [← Finset.sum_mul]

/-- Finset of nonempty level indices. -/
def nonemptyLevelIndices (weights : ι → Option (NormalizedWeight fmt)) : Finset (Fin fmt.N) :=
  Finset.univ.filter fun i ↦ 0 < levelSigSum weights (fmt.levelExp i)

lemma nonemptyLevelIndices_def (weights : ι → Option (NormalizedWeight fmt)) :
    nonemptyLevelIndices weights =
      Finset.univ.filter fun i ↦ 0 < levelSigSum weights (fmt.levelExp i) := rfl

/-- Number of nonempty levels `m`. -/
def nonemptyLevelCount (weights : ι → Option (NormalizedWeight fmt)) : ℕ :=
  (nonemptyLevelIndices weights).card

lemma nonemptyLevelCount_def (weights : ι → Option (NormalizedWeight fmt)) :
    nonemptyLevelCount weights = (nonemptyLevelIndices weights).card := rfl

@[simp, grind =]
lemma mem_nonemptyLevelIndices_iff (weights : ι → Option (NormalizedWeight fmt))
    (i : Fin fmt.N) :
    i ∈ nonemptyLevelIndices weights ↔ 0 < levelSigSum weights (fmt.levelExp i) := by
  simp [nonemptyLevelIndices]

/-- `nonemptyLevelCount` is at most `fmt.N`. -/
lemma nonemptyLevelCount_le_N (weights : ι → Option (NormalizedWeight fmt)) :
    nonemptyLevelCount weights ≤ fmt.N := by
  calc (nonemptyLevelIndices weights).card
      ≤ (Finset.univ : Finset (Fin fmt.N)).card := Finset.card_filter_le _ _
  _ = fmt.N := Finset.card_fin fmt.N

/-- A sampler has positive active count iff it has at least one nonempty level. -/
lemma activeCount_pos_iff_nonemptyLevelIndices_nonempty
    (weights : ι → Option (NormalizedWeight fmt)) :
    0 < activeCount weights ↔ (nonemptyLevelIndices weights).Nonempty := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h; rw [Finset.mem_filter] at hj
    cases hw : weights j with
    | none => simp [hw] at hj
    | some w =>
      refine ⟨w.level, (mem_nonemptyLevelIndices_iff weights w.level).mpr ?_⟩
      have hws : 0 < w.sig := w.sig_pos
      have hle : w.sig ≤ levelSigSum weights (fmt.levelExp w.level) := by
        calc w.sig = itemLevelSig (weights j) (fmt.levelExp w.level) := by
              simp [hw, NormalizedWeight.exp]
        _ ≤ ∑ k : ι, itemLevelSig (weights k) (fmt.levelExp w.level) :=
              Finset.single_le_sum (f := fun k ↦ itemLevelSig (weights k) (fmt.levelExp w.level))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
  · intro ⟨i, hi⟩
    rw [mem_nonemptyLevelIndices_iff] at hi
    have hne : ∃ j : ι, itemLevelSig (weights j) (fmt.levelExp i) ≠ 0 := by
      by_contra h0; push Not at h0
      have : levelSigSum weights (fmt.levelExp i) = 0 := Finset.sum_eq_zero fun j _ ↦ h0 j
      omega
    obtain ⟨j, hj⟩ := hne
    refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    cases hw : weights j with | none => simp [hw] at hj | some _ => simp

/-- Exact level-wise bounds summed over nonempty levels: `A(G) - m ≤ M(G)`. -/
theorem totalApproxWeight_sub_nonempty_le_totalExactMass
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    (totalApproxWeight weights G : ℝ) - (nonemptyLevelCount weights : ℝ) ≤
      totalExactMass weights G := by
  have hA : (totalApproxWeight weights G : ℝ) =
      ∑ i ∈ nonemptyLevelIndices weights, (approxLevelWeight weights G (fmt.levelExp i) : ℝ) := by
    dsimp [totalApproxWeight, nonemptyLevelIndices]; push_cast
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i _ hi; rw [Finset.mem_filter, not_and_or] at hi
    rcases hi with h | h
    · exact False.elim (h (Finset.mem_univ _))
    · have : levelSigSum weights (fmt.levelExp i) = 0 := by omega
      simp [this]
  have hm : (nonemptyLevelCount weights : ℝ) = ∑ _i ∈ nonemptyLevelIndices weights, (1 : ℝ) := by
    simp [nonemptyLevelCount]
  have hM : ∑ i ∈ nonemptyLevelIndices weights,
      levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G ≤ totalExactMass weights G := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ ?_
    have := levelExactWeight_nonneg weights (fmt.levelExp i); positivity
  rw [hA, hm, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) hM
  rw [mem_nonemptyLevelIndices_iff] at hi
  exact (approxLevelWeight_bounds_of_pos G hi).1

/-- Total approximate weight bounds `M(G) ≤ A(G)`. -/
theorem totalExactMass_le_totalApproxWeight
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    totalExactMass weights G ≤ (totalApproxWeight weights G : ℝ) := by
  dsimp [totalExactMass, totalApproxWeight]; push_cast
  exact Finset.sum_le_sum fun _ _ ↦ levelExactWeight_mul_le_approxLevelWeight weights G _

/-- Total approximate weight bounds `A(G) - N ≤ M(G)`. -/
theorem totalApproxWeight_sub_N_le_totalExactMass
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    (totalApproxWeight weights G : ℝ) - (fmt.N : ℝ) ≤ totalExactMass weights G := by
  have hm : (nonemptyLevelCount weights : ℝ) ≤ (fmt.N : ℝ) :=
    Nat.cast_le.mpr (nonemptyLevelCount_le_N weights)
  linarith [totalApproxWeight_sub_nonempty_le_totalExactMass weights G]

/-- Monotonicity of `approxLevelWeight` in the global shift `G`. -/
lemma approxLevelWeight_mono_shift (weights : ι → Option (NormalizedWeight fmt))
    {G₁ G₂ : ℤ} (hG : G₁ ≤ G₂) (ℓ : ℤ) :
    approxLevelWeight weights G₁ ℓ ≤ approxLevelWeight weights G₂ ℓ := by
  by_cases h0 : levelSigSum weights ℓ = 0
  · simp [h0]
  · have hpos := Nat.pos_of_ne_zero h0
    rw [approxLevelWeight_eq_of_sigSum_pos G₁ hpos, approxLevelWeight_eq_of_sigSum_pos G₂ hpos]
    apply Nat.succ_le_succ
    have hfl := Int.floor_mono (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hG) (levelExactWeight_nonneg weights ℓ))
    omega

/-- Monotonicity of `totalApproxWeight` in the global shift `G`. -/
lemma totalApproxWeight_mono_shift (weights : ι → Option (NormalizedWeight fmt))
    {G₁ G₂ : ℤ} (hG : G₁ ≤ G₂) :
    totalApproxWeight weights G₁ ≤ totalApproxWeight weights G₂ :=
  Finset.sum_le_sum fun i _ ↦ approxLevelWeight_mono_shift weights hG (fmt.levelExp i)

/-- Monotonicity of `approxLevelWeight` under levelwise significand domination. -/
lemma approxLevelWeight_mono_of_levelSigSum_le
    {weights₁ weights₂ : ι → Option (NormalizedWeight fmt)}
    {ℓ : ℤ} (hss : levelSigSum weights₁ ℓ ≤ levelSigSum weights₂ ℓ) (G : ℤ) :
    approxLevelWeight weights₁ G ℓ ≤ approxLevelWeight weights₂ G ℓ := by
  by_cases h0 : levelSigSum weights₁ ℓ = 0
  · simp [h0]
  · have hpos₁ := Nat.pos_of_ne_zero h0
    have hpos₂ : 0 < levelSigSum weights₂ ℓ := lt_of_lt_of_le hpos₁ hss
    rw [approxLevelWeight_eq_of_sigSum_pos G hpos₁, approxLevelWeight_eq_of_sigSum_pos G hpos₂]
    apply Nat.succ_le_succ
    have hcast : (levelSigSum weights₁ ℓ : ℝ) ≤ (levelSigSum weights₂ ℓ : ℝ) := by
      exact_mod_cast hss
    have hpow : 0 ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ G := by positivity
    have hmul : levelExactWeight weights₁ ℓ * (2 : ℝ) ^ G ≤
        levelExactWeight weights₂ ℓ * (2 : ℝ) ^ G := by
      dsimp [levelExactWeight]; rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcast hpow
    have hfl := Int.floor_mono hmul
    omega

/-- Monotonicity of `totalApproxWeight` under levelwise significand domination. -/
lemma totalApproxWeight_mono_of_levelSigSum_le
    {weights₁ weights₂ : ι → Option (NormalizedWeight fmt)}
    (hss : ∀ i : Fin fmt.N, levelSigSum weights₁ (fmt.levelExp i) ≤
      levelSigSum weights₂ (fmt.levelExp i)) (G : ℤ) :
    totalApproxWeight weights₁ G ≤ totalApproxWeight weights₂ G :=
  Finset.sum_le_sum fun i _ ↦ approxLevelWeight_mono_of_levelSigSum_le (hss i) G

/-- Deleting item `j` (`Function.update weights j none`) weakly decreases every level sum. -/
lemma levelSigSum_erase_le [DecidableEq ι] (weights : ι → Option (NormalizedWeight fmt))
    (j : ι) (ℓ : ℤ) :
    levelSigSum (Function.update weights j none) ℓ ≤ levelSigSum weights ℓ := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- Deleting item `j` weakly decreases `totalApproxWeight`. -/
lemma totalApproxWeight_erase_le [DecidableEq ι] (weights : ι → Option (NormalizedWeight fmt))
    (j : ι) (G : ℤ) :
    totalApproxWeight (Function.update weights j none) G ≤ totalApproxWeight weights G :=
  totalApproxWeight_mono_of_levelSigSum_le (fun _ ↦ levelSigSum_erase_le weights j _) G

/-- Inserting into an empty slot `weights j = none` weakly increases every level sum. -/
lemma levelSigSum_le_insert [DecidableEq ι] (weights : ι → Option (NormalizedWeight fmt))
    (j : ι) (hj : weights j = none) (nw : NormalizedWeight fmt) (ℓ : ℤ) :
    levelSigSum weights ℓ ≤ levelSigSum (Function.update weights j (some nw)) ℓ := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k = j
  · subst hk; simp [hj]
  · simp [Function.update_of_ne hk]

/-- Inserting into an empty slot weakly increases `totalApproxWeight`. -/
lemma totalApproxWeight_le_insert [DecidableEq ι] (weights : ι → Option (NormalizedWeight fmt))
    (j : ι) (hj : weights j = none) (nw : NormalizedWeight fmt) (G : ℤ) :
    totalApproxWeight weights G ≤ totalApproxWeight (Function.update weights j (some nw)) G :=
  totalApproxWeight_mono_of_levelSigSum_le (fun _ ↦ levelSigSum_le_insert weights j hj nw _) G

end WeightSummaries

/-! ### Safe, Good, and Strongly Good Shifts; Estimators and Thresholds -/

section ShiftsAndThresholds

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- A global shift `G` is safe if `A(G) < 2 ^ b`, so `A(G)` fits in a `b`-bit machine word. -/
def IsSafeShift (fmt : FloatFormat) (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    Prop :=
  totalApproxWeight weights G < 2 ^ fmt.b

lemma isSafeShift_def (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    IsSafeShift fmt weights G = (totalApproxWeight weights G < 2 ^ fmt.b) := rfl

@[simp, grind =]
lemma isSafeShift_iff (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    IsSafeShift fmt weights G ↔ totalApproxWeight weights G < 2 ^ fmt.b := Iff.rfl

/-- A global shift `G` is good for parameter `K` if `2 ^ K ≤ A(G)`. -/
def IsGoodShift (fmt : FloatFormat) (K : ℕ) (weights : ι → Option (NormalizedWeight fmt))
    (G : ℤ) : Prop :=
  2 ^ K ≤ totalApproxWeight weights G

lemma isGoodShift_def (K : ℕ) (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    IsGoodShift fmt K weights G = (2 ^ K ≤ totalApproxWeight weights G) := rfl

@[simp, grind =]
lemma isGoodShift_iff (K : ℕ) (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    IsGoodShift fmt K weights G ↔ 2 ^ K ≤ totalApproxWeight weights G := Iff.rfl

/-- A global shift `G` is strongly good for parameter `L` if `2 ^ L ≤ A(G)`. -/
def IsStronglyGoodShift (fmt : FloatFormat) (L : ℕ)
    (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) : Prop :=
  2 ^ L ≤ totalApproxWeight weights G

lemma isStronglyGoodShift_def (L : ℕ) (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    IsStronglyGoodShift fmt L weights G = (2 ^ L ≤ totalApproxWeight weights G) := rfl

@[simp, grind =]
lemma isStronglyGoodShift_iff (L : ℕ) (weights : ι → Option (NormalizedWeight fmt)) (G : ℤ) :
    IsStronglyGoodShift fmt L weights G ↔ 2 ^ L ≤ totalApproxWeight weights G := Iff.rfl

/-- Every strongly good shift (`L`) is good (`K`) whenever `K ≤ L`. -/
lemma IsStronglyGoodShift.isGoodShift {K L : ℕ}
    {weights : ι → Option (NormalizedWeight fmt)} {G : ℤ}
    (hKL : K ≤ L) (h : IsStronglyGoodShift fmt L weights G) :
    IsGoodShift fmt K weights G :=
  le_trans (Nat.pow_le_pow_right (by norm_num) hKL) h

/-- Decreasing a safe shift preserves safety. -/
lemma IsSafeShift.mono_shift {weights : ι → Option (NormalizedWeight fmt)} {G₁ G₂ : ℤ}
    (hG : G₁ ≤ G₂) (h : IsSafeShift fmt weights G₂) : IsSafeShift fmt weights G₁ :=
  lt_of_le_of_lt (totalApproxWeight_mono_shift weights hG) h

/-- Increasing a good shift preserves goodness. -/
lemma IsGoodShift.mono_shift {K : ℕ} {weights : ι → Option (NormalizedWeight fmt)}
    {G₁ G₂ : ℤ} (hG : G₁ ≤ G₂) (h : IsGoodShift fmt K weights G₁) :
    IsGoodShift fmt K weights G₂ :=
  le_trans h (totalApproxWeight_mono_shift weights hG)

/-- Decreasing level sums preserves safety of `G`. -/
lemma IsSafeShift.mono_levelSigSum {weights₁ weights₂ : ι → Option (NormalizedWeight fmt)}
    {G : ℤ} (hss : ∀ i : Fin fmt.N, levelSigSum weights₁ (fmt.levelExp i) ≤
      levelSigSum weights₂ (fmt.levelExp i))
    (h : IsSafeShift fmt weights₂ G) : IsSafeShift fmt weights₁ G :=
  lt_of_le_of_lt (totalApproxWeight_mono_of_levelSigSum_le hss G) h

/-- Optional top nonempty level index. -/
def topNonemptyLevelIdx? (weights : ι → Option (NormalizedWeight fmt)) : Option (Fin fmt.N) :=
  if h : (nonemptyLevelIndices weights).Nonempty then
    some ((nonemptyLevelIndices weights).max' h)
  else none

/-- Top nonempty level index `λ` for a nonempty sampler (`0 < activeCount weights`). -/
def topNonemptyLevelIdx (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) : Fin fmt.N :=
  (nonemptyLevelIndices weights).max'
    ((activeCount_pos_iff_nonemptyLevelIndices_nonempty weights).mp hne)

lemma topNonemptyLevelIdx_def (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) :
    topNonemptyLevelIdx weights hne = (nonemptyLevelIndices weights).max'
      ((activeCount_pos_iff_nonemptyLevelIndices_nonempty weights).mp hne) := rfl

/-- Top nonempty level exponent `λ` for a nonempty sampler (`0 < activeCount weights`). -/
def topNonemptyLevelExp (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) : ℤ :=
  fmt.levelExp (topNonemptyLevelIdx weights hne)

lemma topNonemptyLevelExp_def (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) :
    topNonemptyLevelExp weights hne = fmt.levelExp (topNonemptyLevelIdx weights hne) := rfl

/-- `topNonemptyLevelIdx?` agrees with `some (topNonemptyLevelIdx weights hne)` when nonempty. -/
lemma topNonemptyLevelIdx?_eq_some (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) :
    topNonemptyLevelIdx? weights = some (topNonemptyLevelIdx weights hne) := by
  dsimp [topNonemptyLevelIdx?, topNonemptyLevelIdx]; split_ifs with h
  · rfl
  · exact False.elim (h ((activeCount_pos_iff_nonemptyLevelIndices_nonempty weights).mp hne))

/-- `topNonemptyLevelIdx` is itself a nonempty level. -/
lemma levelSigSum_topNonemptyLevelExp_pos (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) :
    0 < levelSigSum weights (topNonemptyLevelExp weights hne) := by
  have hmem : topNonemptyLevelIdx weights hne ∈ nonemptyLevelIndices weights := Finset.max'_mem _ _
  simpa [topNonemptyLevelExp] using hmem

/-- `2 ^ (b - 1) ≤ SS_λ` at the top nonempty level. -/
lemma two_pow_pred_le_levelSigSum_topNonemptyLevelExp
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) :
    2 ^ (fmt.b - 1) ≤ levelSigSum weights (topNonemptyLevelExp weights hne) :=
  levelSigSum_nonempty_ge weights (levelSigSum_topNonemptyLevelExp_pos weights hne)

/-- Every level strictly above `topNonemptyLevelExp` has zero significand sum. -/
lemma levelSigSum_eq_zero_of_topNonemptyLevelExp_lt
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights)
    {ℓ : ℤ} (hℓ : topNonemptyLevelExp weights hne < ℓ) :
    levelSigSum weights ℓ = 0 := by
  by_cases hmax : fmt.eMin + (fmt.N : ℤ) ≤ ℓ
  · exact levelSigSum_eq_zero_of_ge_eMax weights hmax
  · have hmin : fmt.eMin ≤ ℓ := by
      have := fmt.eMin_le_levelExp (topNonemptyLevelIdx weights hne)
      dsimp [topNonemptyLevelExp] at hℓ; omega
    obtain ⟨i, rfl⟩ := fmt.exists_levelExp_eq hmin (not_le.mp hmax)
    have hlt_idx := (fmt.levelExp_lt_iff _ _).mp hℓ
    by_contra h0
    have hle := Finset.le_max' (nonemptyLevelIndices weights) i
      ((mem_nonemptyLevelIndices_iff weights i).mpr (Nat.pos_of_ne_zero h0))
    exact (not_le_of_gt hlt_idx) hle

/-- Every nonempty level index is at most `topNonemptyLevelIdx`. -/
lemma le_topNonemptyLevelIdx_of_pos (weights : ι → Option (NormalizedWeight fmt))
    (hne : 0 < activeCount weights) {i : Fin fmt.N}
    (hi : 0 < levelSigSum weights (fmt.levelExp i)) :
    i ≤ topNonemptyLevelIdx weights hne :=
  Finset.le_max' _ _ ((mem_nonemptyLevelIndices_iff weights i).mpr hi)

/-- Tail normalized mass `Y_λ = ∑' r : ℕ, SS_{λ - r} * 2 ^ (-r + 1 - b)`. -/
noncomputable def tailNormalizedMass (weights : ι → Option (NormalizedWeight fmt))
    (lam : ℤ) : ℝ :=
  ∑' r : ℕ, (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ))

/-- For `lam < fmt.eMin + fmt.N`, all terms with `r ≥ fmt.N` in `Y_λ` vanish, so `tsum` reduces to
`Finset.range fmt.N`. -/
lemma tailNormalizedMass_eq_sum_range (weights : ι → Option (NormalizedWeight fmt))
    {lam : ℤ} (hlam : lam < fmt.eMin + (fmt.N : ℤ)) :
    tailNormalizedMass weights lam =
      ∑ r ∈ Finset.range fmt.N,
        (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ)) := by
  dsimp [tailNormalizedMass]
  refine tsum_eq_sum fun r hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr
  have hlt : lam - (r : ℤ) < fmt.eMin := by omega
  simp [levelSigSum_eq_zero_of_lt_eMin weights hlt]

/-- `M(G) = 2 ^ (G + λ + b - 1) * Y_λ` when `λ = topNonemptyLevelExp weights hne`. -/
theorem totalExactMass_eq_mul_tailNormalizedMass
    (weights : ι → Option (NormalizedWeight fmt)) (hne : 0 < activeCount weights) (G : ℤ) :
    totalExactMass weights G =
      (2 : ℝ) ^ (G + topNonemptyLevelExp weights hne + (fmt.b : ℤ) - 1) *
        tailNormalizedMass weights (topNonemptyLevelExp weights hne) := by
  set idx := topNonemptyLevelIdx weights hne
  set lam := topNonemptyLevelExp weights hne
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hlam_lt : lam < fmt.eMin + (fmt.N : ℤ) := fmt.levelExp_lt_eMax idx
  rw [tailNormalizedMass_eq_sum_range weights hlam_lt, Finset.mul_sum]
  have hsplit : ∑ r ∈ Finset.range fmt.N,
        (2 : ℝ) ^ (G + lam + (fmt.b : ℤ) - 1) *
          ((levelSigSum weights (lam - (r : ℤ)) : ℝ) *
            (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ))) =
      ∑ r ∈ Finset.range (idx.val + 1),
        (levelSigSum weights (lam - (r : ℤ)) : ℝ) * (2 : ℝ) ^ (lam - (r : ℤ) + G) := by
    have hsub : ∑ r ∈ Finset.range fmt.N,
          (2 : ℝ) ^ (G + lam + (fmt.b : ℤ) - 1) *
            ((levelSigSum weights (lam - (r : ℤ)) : ℝ) *
              (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ))) =
        ∑ r ∈ Finset.range (idx.val + 1),
          (2 : ℝ) ^ (G + lam + (fmt.b : ℤ) - 1) *
            ((levelSigSum weights (lam - (r : ℤ)) : ℝ) *
              (2 : ℝ) ^ (-(r : ℤ) + 1 - (fmt.b : ℤ))) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
      intro r _ hr_not; rw [Finset.mem_range] at hr_not
      have hlt : lam - (r : ℤ) < fmt.eMin := by
        dsimp [lam, topNonemptyLevelExp, FloatFormat.levelExp]; omega
      simp [levelSigSum_eq_zero_of_lt_eMin weights hlt]
    rw [hsub]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_left_comm, ← zpow_add₀ h2ne]; congr 2; omega
  rw [hsplit]
  dsimp [totalExactMass]
  have hM_sub :
      ∑ i : Fin fmt.N, levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G =
        ∑ i ∈ Finset.univ.filter (fun i : Fin fmt.N ↦ i ≤ idx),
          levelExactWeight weights (fmt.levelExp i) * (2 : ℝ) ^ G := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i _ hi; rw [Finset.mem_filter, not_and_or] at hi
    rcases hi with h | h
    · exact False.elim (h (Finset.mem_univ _))
    · have hgt : lam < fmt.levelExp i := (fmt.levelExp_lt_iff _ _).mpr (not_le.mp h)
      simp [levelExactWeight, levelSigSum_eq_zero_of_topNonemptyLevelExp_lt weights hne hgt]
  rw [hM_sub]
  refine Finset.sum_bij (fun (i : Fin fmt.N) _ ↦ idx.val - i.val) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; have := hi.2; omega
  · intro i hi j hj hij
    rw [Finset.mem_filter] at hi hj; ext; have := hi.2; have := hj.2; omega
  · intro r hr; rw [Finset.mem_range] at hr
    exact ⟨⟨idx.val - r, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change idx.val - r ≤ idx.val; omega⟩,
      by dsimp; omega⟩
  · intro i hi; rw [Finset.mem_filter] at hi; have := hi.2
    have hexp : lam - ((idx.val - i.val : ℕ) : ℤ) = fmt.levelExp i := by
      dsimp [lam, topNonemptyLevelExp, FloatFormat.levelExp]; omega
    rw [hexp, levelExactWeight_mul_two_zpow]

/-- Coarse upper-half word `H_r = ⌊SS_{λ - r} / 2 ^ b⌋` as an exact natural-number quotient. -/
def coarseUpperPart (weights : ι → Option (NormalizedWeight fmt)) (lam : ℤ) (r : ℕ) : ℕ :=
  levelSigSum weights (lam - (r : ℤ)) / 2 ^ fmt.b

lemma coarseUpperPart_def (weights : ι → Option (NormalizedWeight fmt)) (lam : ℤ) (r : ℕ) :
    coarseUpperPart weights lam r = levelSigSum weights (lam - (r : ℤ)) / 2 ^ fmt.b := rfl

private lemma nat_div_pow_cast_int_eq_floor (a m : ℕ) :
    ((a / 2 ^ m : ℕ) : ℤ) = ⌊(a : ℝ) * (2 : ℝ) ^ (-(m : ℤ))⌋ := by
  symm; rw [Int.floor_eq_iff]
  have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ (-(m : ℤ)) = (((2 ^ m : ℕ) : ℝ))⁻¹ := by
    rw [zpow_neg, zpow_natCast]; simp
  rw [hpow, ← div_eq_mul_inv]
  have hmod_real : (a : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((a / 2 ^ m : ℕ) : ℝ) + ((a % 2 ^ m : ℕ) : ℝ) :=
    by exact_mod_cast (Nat.div_add_mod a (2 ^ m)).symm
  have hrem_nonneg : (0 : ℝ) ≤ ((a % 2 ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem_lt_real : ((a % 2 ^ m : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.mod_lt _ (Nat.pow_pos (by norm_num))
  have hq : (((a / 2 ^ m : ℕ) : ℤ) : ℝ) = ((a / 2 ^ m : ℕ) : ℝ) := Int.cast_natCast _
  exact ⟨by rw [le_div_iff₀ hpos, hq]; linarith, by rw [div_lt_iff₀ hpos, hq]; linarith⟩

/-- Exact floor characterization of `coarseUpperPart` over `ℝ`. -/
lemma coarseUpperPart_cast_int_eq_floor (weights : ι → Option (NormalizedWeight fmt))
    (lam : ℤ) (r : ℕ) :
    (coarseUpperPart weights lam r : ℤ) =
      ⌊(levelSigSum weights (lam - (r : ℤ)) : ℝ) / ((2 ^ fmt.b : ℕ) : ℝ)⌋ := by
  have h := nat_div_pow_cast_int_eq_floor (levelSigSum weights (lam - (r : ℤ))) fmt.b
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at h
  simpa [coarseUpperPart] using h

/-- Coarse estimator `E = ∑_{r=0}^b ⌊H_r * 2 ^ (-r + 1)⌋` as an exact natural-number sum. -/
def coarseEstimator (weights : ι → Option (NormalizedWeight fmt)) (lam : ℤ) : ℕ :=
  ∑ r ∈ Finset.range (fmt.b + 1),
    if r = 0 then 2 * coarseUpperPart weights lam 0
    else coarseUpperPart weights lam r / 2 ^ (r - 1)

lemma coarseEstimator_def (weights : ι → Option (NormalizedWeight fmt)) (lam : ℤ) :
    coarseEstimator weights lam =
      ∑ r ∈ Finset.range (fmt.b + 1),
        if r = 0 then 2 * coarseUpperPart weights lam 0
        else coarseUpperPart weights lam r / 2 ^ (r - 1) := rfl

/-- Exact real-floor summation identity for `coarseEstimator`. -/
lemma coarseEstimator_cast_real_eq_sum_floor
    (weights : ι → Option (NormalizedWeight fmt)) (lam : ℤ) :
    (coarseEstimator weights lam : ℝ) =
      ∑ r ∈ Finset.range (fmt.b + 1),
        (⌊(coarseUpperPart weights lam r : ℝ) * (2 : ℝ) ^ (-(r : ℤ) + 1)⌋ : ℝ) := by
  dsimp [coarseEstimator]; push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r = 0
  · subst hr; simp only [↓reduceIte, CharP.cast_eq_zero, neg_zero, zero_add, zpow_one]
    have hmul : (coarseUpperPart weights lam 0 : ℝ) * 2 =
        ((2 * coarseUpperPart weights lam 0 : ℕ) : ℝ) := by push_cast; ring
    rw [hmul, Int.floor_natCast]; push_cast; ring
  · have hcast_exp : -(r : ℤ) + 1 = -((r - 1 : ℕ) : ℤ) := by omega
    simp only [hr, ↓reduceIte, hcast_exp]
    have h := congrArg (Int.cast (R := ℝ))
      (nat_div_pow_cast_int_eq_floor (coarseUpperPart weights lam r) (r - 1))
    simpa only [Int.cast_natCast] using h

/-- Unit-bucket threshold `θ(G, z) = -b - G - ⌊log₂ z⌋`. -/
def unitBucketThreshold (fmt : FloatFormat) (G : ℤ) (z : ℕ) : ℤ :=
  -(fmt.b : ℤ) - G - (Nat.log 2 z : ℤ)

lemma unitBucketThreshold_def (fmt : FloatFormat) (G : ℤ) (z : ℕ) :
    unitBucketThreshold fmt G z = -(fmt.b : ℤ) - G - (Nat.log 2 z : ℤ) := rfl

/-- Upper-half recomputation threshold `η(G) = -b - G`. -/
def upperHalfThreshold (fmt : FloatFormat) (G : ℤ) : ℤ := -(fmt.b : ℤ) - G

lemma upperHalfThreshold_def (fmt : FloatFormat) (G : ℤ) :
    upperHalfThreshold fmt G = -(fmt.b : ℤ) - G := rfl

/-- `θ(G, z) ≤ η(G)` for every `z`. -/
lemma unitBucketThreshold_le_upperHalfThreshold (fmt : FloatFormat) (G : ℤ) (z : ℕ) :
    unitBucketThreshold fmt G z ≤ upperHalfThreshold fmt G := by
  dsimp [unitBucketThreshold, upperHalfThreshold]; omega

/-- Minimum of `θ(G, z)` and `θ(G', z)` equals `θ(max G G', z)`. -/
lemma min_unitBucketThreshold_eq (fmt : FloatFormat) (G G' : ℤ) (z : ℕ) :
    min (unitBucketThreshold fmt G z) (unitBucketThreshold fmt G' z) =
      unitBucketThreshold fmt (max G G') z := by
  dsimp [unitBucketThreshold]; omega

/-- For `1 ≤ z`, `unitBucketThreshold fmt G z` agrees with `-b - G - ⌊Real.logb 2 z⌋`. -/
theorem unitBucketThreshold_eq_floor_logb (fmt : FloatFormat) (G : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    unitBucketThreshold fmt G z = -(fmt.b : ℤ) - G - ⌊Real.logb 2 (z : ℝ)⌋ := by
  dsimp [unitBucketThreshold]; congr 1; symm; rw [Int.floor_eq_iff]
  have h1 : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hpow_le_r : (2 : ℝ) ^ (Nat.log 2 z : ℕ) ≤ (z : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlt_pow_r : (z : ℝ) < (2 : ℝ) ^ (Nat.log 2 z + 1 : ℕ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) z
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  constructor
  · calc ((Nat.log 2 z : ℤ) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 z : ℕ)) := by rw [Real.logb_pow]; simp
    _ ≤ Real.logb 2 (z : ℝ) := Real.logb_le_logb_of_le h1 (by positivity) hpow_le_r
  · calc Real.logb 2 (z : ℝ)
        < Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 z + 1 : ℕ)) := Real.logb_lt_logb h1 hz_pos hlt_pow_r
    _ = ((Nat.log 2 z : ℤ) : ℝ) + 1 := by rw [Real.logb_pow]; simp

end ShiftsAndThresholds

/-! ### Global Shift Policy Parameters and IEEE-64 Instantiation -/

/-- Admissible global-shift policy parameters `(b, N, K, Δ, R, L₀, L)` satisfying the
constraints required by the global-shift policy. -/
@[ext]
structure ShiftSchedule where
  /-- Word / normalized-significand bit width `b`. -/
  b : ℕ
  /-- Number of normalized exponent levels `N`. -/
  N : ℕ
  /-- Goodness exponent threshold `K`. -/
  K : ℕ
  /-- Global-overflow downward shift step `Δ`. -/
  Δ : ℕ
  /-- Bucket-overflow target exponent `R`. -/
  R : ℕ
  /-- Initialization target exponent `L₀`. -/
  L₀ : ℕ
  /-- Strong-goodness target exponent `L`. -/
  L : ℕ
  /-- Word width `b ≥ 1`. -/
  hb : 1 ≤ b
  /-- At least one level `N ≥ 1`. -/
  hN : 1 ≤ N
  /-- Global-overflow shift step `Δ ≥ 2`. -/
  hΔ : 2 ≤ Δ
  /-- Lower bound `K + Δ ≤ R`. -/
  hR_ge : K + Δ ≤ R
  /-- Upper bound `R + 2 < b`. -/
  hR_lt : R + 2 < b
  /-- Level-count bound `log₂ N < K`. -/
  hN_lt : Real.logb 2 (N : ℝ) < (K : ℝ)
  /-- Ordering `K ≤ L₀`. -/
  hKL₀ : K ≤ L₀
  /-- Ordering `L₀ ≤ L`. -/
  hL₀L : L₀ ≤ L
  /-- Upper bound `L < b - log₂(b + 10)`. -/
  hL_lt : (L : ℝ) < (b : ℝ) - Real.logb 2 ((b : ℝ) + 10)

namespace ShiftSchedule

/-- Format induced by `p : ShiftSchedule` and a minimum normalized exponent `eMin`. -/
def toFloatFormat (p : ShiftSchedule) (eMin : ℤ) : FloatFormat where
  b := p.b
  N := p.N
  eMin := eMin
  hb := p.hb
  hN := p.hN

@[simp] lemma toFloatFormat_b (p : ShiftSchedule) (eMin : ℤ) : (p.toFloatFormat eMin).b = p.b := rfl
@[simp] lemma toFloatFormat_N (p : ShiftSchedule) (eMin : ℤ) : (p.toFloatFormat eMin).N = p.N := rfl
@[simp] lemma toFloatFormat_eMin (p : ShiftSchedule) (eMin : ℤ) :
    (p.toFloatFormat eMin).eMin = eMin := rfl

/-- From `1 ≤ N` and `log₂ N < K`, we have `1 ≤ K`. -/
lemma one_le_K (p : ShiftSchedule) : 1 ≤ p.K := by
  have hN1 : (1 : ℝ) ≤ (p.N : ℝ) := by exact_mod_cast p.hN
  have hlog : 0 ≤ Real.logb 2 (p.N : ℝ) := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hN1
    simpa using this
  have hK_pos : (0 : ℝ) < (p.K : ℝ) := lt_of_le_of_lt hlog p.hN_lt
  exact Nat.pos_of_ne_zero (by exact_mod_cast hK_pos.ne')

/-- The parameter constraints force `6 ≤ b`. -/
lemma six_le_b (p : ShiftSchedule) : 6 ≤ p.b := by
  have := p.one_le_K; have := p.hΔ; have := p.hR_ge; have := p.hR_lt; omega

/-- Strict bound `N < 2 ^ K` implied by `log₂ N < K`. -/
lemma N_lt_two_pow_K (p : ShiftSchedule) : p.N < 2 ^ p.K := by
  have h1 : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hlog_lt : Real.logb 2 (p.N : ℝ) < Real.logb 2 ((2 ^ p.K : ℕ) : ℝ) := by
    push_cast; rw [Real.logb_pow]
    simp only [Nat.one_lt_ofNat, Real.logb_self_eq_one, mul_one]; exact p.hN_lt
  have hlt_real : (p.N : ℝ) < ((2 ^ p.K : ℕ) : ℝ) := by
    by_contra hle; push Not at hle
    exact (not_lt_of_ge (Real.logb_le_logb_of_le h1 (by positivity) hle)) hlog_lt
  exact_mod_cast hlt_real

/-- Inequality `(b + 10) * 2 ^ L < 2 ^ b` implied by `L < b - log₂(b + 10)`. -/
lemma b_add_ten_mul_two_pow_L_lt (p : ShiftSchedule) : (p.b + 10) * 2 ^ p.L < 2 ^ p.b := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb10_pos : (0 : ℝ) < (p.b : ℝ) + 10 := by positivity
  have hsum_lt : (p.L : ℝ) + Real.logb 2 ((p.b : ℝ) + 10) < (p.b : ℝ) := by linarith [p.hL_lt]
  have hmul : (p.L : ℝ) * Real.log 2 + Real.log ((p.b : ℝ) + 10) < (p.b : ℝ) * Real.log 2 := by
    have h1' : ((p.L : ℝ) + Real.log ((p.b : ℝ) + 10) / Real.log 2) * Real.log 2 <
        (p.b : ℝ) * Real.log 2 := by
      rw [Real.logb] at hsum_lt; exact mul_lt_mul_of_pos_right hsum_lt hlog2_pos
    rwa [add_mul, div_mul_cancel₀ _ hlog2_pos.ne'] at h1'
  have hlog_prod : Real.log (((p.b : ℝ) + 10) * (2 : ℝ) ^ (p.L : ℕ)) <
      Real.log ((2 : ℝ) ^ (p.b : ℕ)) := by
    rw [Real.log_mul hb10_pos.ne' (by positivity), Real.log_pow, Real.log_pow]; linarith
  have hexp_lt := Real.exp_lt_exp.mpr hlog_prod
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp_lt
  exact_mod_cast hexp_lt

/-- `2 ^ (R + 1) ≤ 2 ^ (b - 2)` from `R + 2 < b`. -/
lemma two_pow_R_add_one_le (p : ShiftSchedule) : 2 ^ (p.R + 1) ≤ 2 ^ (p.b - 2) :=
  Nat.pow_le_pow_right (by norm_num) (by have := p.hR_lt; omega)

/-- `2 ^ (K + Δ) + 2 ^ K ≤ 2 ^ b`. -/
lemma two_pow_K_add_delta_add_two_pow_K_le (p : ShiftSchedule) :
    2 ^ (p.K + p.Δ) + 2 ^ p.K ≤ 2 ^ p.b := by
  have h1 : p.K + p.Δ ≤ p.b - 3 := by have := p.hR_ge; have := p.hR_lt; omega
  have h2 : p.K ≤ p.b - 3 := by have := p.hΔ; omega
  have h6 : 6 ≤ p.b := p.six_le_b
  calc 2 ^ (p.K + p.Δ) + 2 ^ p.K
      ≤ 2 ^ (p.b - 3) + 2 ^ (p.b - 3) :=
        Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) h1)
          (Nat.pow_le_pow_right (by norm_num) h2)
  _ = 2 ^ ((p.b - 3) + 1) := by ring
  _ ≤ 2 ^ p.b := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- `2 ^ (K + Δ) + N ≤ 2 ^ b` used in global-overflow goodness. -/
lemma two_pow_K_add_delta_add_N_le (p : ShiftSchedule) : 2 ^ (p.K + p.Δ) + p.N ≤ 2 ^ p.b :=
  le_trans (Nat.add_le_add_left p.N_lt_two_pow_K.le _) p.two_pow_K_add_delta_add_two_pow_K_le

/-- `2 ^ (L + 1) < 2 ^ b`. -/
lemma two_pow_L_add_one_lt (p : ShiftSchedule) : 2 ^ (p.L + 1) < 2 ^ p.b := by
  calc 2 ^ (p.L + 1) = 2 * 2 ^ p.L := by ring
  _ < (p.b + 10) * 2 ^ p.L :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by norm_num))
  _ < 2 ^ p.b := p.b_add_ten_mul_two_pow_L_lt

/-- `2 ^ (L₀ + 1) + 1 ≤ 2 ^ b` used in initialization safety. -/
lemma two_pow_L₀_add_one_add_one_le (p : ShiftSchedule) : 2 ^ (p.L₀ + 1) + 1 ≤ 2 ^ p.b :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right p.hL₀L 1))
    p.two_pow_L_add_one_lt

/-- `L < b`. -/
lemma L_lt_b (p : ShiftSchedule) : p.L < p.b := by
  have hpow : 2 ^ p.L < 2 ^ p.b :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) p.two_pow_L_add_one_lt
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow

end ShiftSchedule

/-- Concrete IEEE-64 policy parameters `(b=64, N=2098, K=32, Δ=16, R=48, L₀=39, L=46)`. -/
noncomputable def ieee64ShiftSchedule : ShiftSchedule where
  b := 64; N := 2098; K := 32; Δ := 16; R := 48; L₀ := 39; L := 46
  hb := by norm_num
  hN := by norm_num
  hΔ := by norm_num
  hR_ge := by norm_num
  hR_lt := by norm_num
  hN_lt := by
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : (2098 : ℝ) < (2 : ℝ) ^ (32 : ℕ))
    rw [Real.logb_pow] at hlog
    simp only [Nat.one_lt_ofNat, Real.logb_self_eq_one, mul_one, Nat.cast_ofNat] at hlog ⊢
    exact hlog
  hKL₀ := by norm_num
  hL₀L := by norm_num
  hL_lt := by
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : (64 : ℝ) + 10 < (2 : ℝ) ^ (7 : ℕ))
    rw [Real.logb_pow] at hlog
    simp only [Nat.one_lt_ofNat, Real.logb_self_eq_one, mul_one, Nat.cast_ofNat] at hlog ⊢
    linarith

lemma ieee64ShiftSchedule_toFloatFormat :
    ieee64ShiftSchedule.toFloatFormat ieee64FloatFormat.eMin = ieee64FloatFormat := by
  ext <;> simp [ieee64ShiftSchedule, ieee64FloatFormat, ieeeFloatFormat]

@[simp] lemma ieee64ShiftSchedule_b : ieee64ShiftSchedule.b = 64 := rfl
@[simp] lemma ieee64ShiftSchedule_N : ieee64ShiftSchedule.N = 2098 := rfl
@[simp] lemma ieee64ShiftSchedule_K : ieee64ShiftSchedule.K = 32 := rfl
@[simp] lemma ieee64ShiftSchedule_Δ : ieee64ShiftSchedule.Δ = 16 := rfl
@[simp] lemma ieee64ShiftSchedule_R : ieee64ShiftSchedule.R = 48 := rfl
@[simp] lemma ieee64ShiftSchedule_L₀ : ieee64ShiftSchedule.L₀ = 39 := rfl
@[simp] lemma ieee64ShiftSchedule_L : ieee64ShiftSchedule.L = 46 := rfl

/-! ### Non-Degenerate Intended-Domain Witness (IEEE-64) -/

private def ieee64WitnessFloat0 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1023, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩
private def ieee64WitnessFloat1 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1023, by decide⟩, ⟨2 ^ 51, by decide⟩, by decide, by decide⟩
private def ieee64WitnessFloat2 : PositiveBinaryFloat 53 11 :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide⟩

private def normalize64 (x : PositiveBinaryFloat 53 11) : NormalizedWeight ieee64FloatFormat :=
  x.normalize (by norm_num) (by norm_num) (by norm_num)

private def ieee64WitnessWeights : Fin 3 → Option (NormalizedWeight ieee64FloatFormat)
  | 0 => some (normalize64 ieee64WitnessFloat0)
  | 1 => some (normalize64 ieee64WitnessFloat1)
  | 2 => some (normalize64 ieee64WitnessFloat2)

private lemma ieee64WitnessFloat0_level :
    (normalize64 ieee64WitnessFloat0).level = ⟨1074, by decide⟩ := rfl
private lemma ieee64WitnessFloat1_level :
    (normalize64 ieee64WitnessFloat1).level = ⟨1074, by decide⟩ := rfl
private lemma ieee64WitnessFloat2_level :
    (normalize64 ieee64WitnessFloat2).level = ⟨0, by decide⟩ := by ext; decide
private lemma ieee64WitnessFloat0_sig : (normalize64 ieee64WitnessFloat0).sig = 2 ^ 63 := rfl
private lemma ieee64WitnessFloat1_sig : (normalize64 ieee64WitnessFloat1).sig = 3 * 2 ^ 62 := rfl
private lemma ieee64WitnessFloat2_sig : (normalize64 ieee64WitnessFloat2).sig = 2 ^ 63 := by decide

private lemma ieee64Witness_levelSigSum (i : Fin ieee64FloatFormat.N) :
    levelSigSum ieee64WitnessWeights (ieee64FloatFormat.levelExp i) =
      if i.val = 1074 then 5 * 2 ^ 62 else if i.val = 0 then 2 ^ 63 else 0 := by
  dsimp [levelSigSum, Fin.sum_univ_three, itemLevelSig]
  change itemLevelSig (some (normalize64 ieee64WitnessFloat0)) (ieee64FloatFormat.levelExp i) +
      (itemLevelSig (some (normalize64 ieee64WitnessFloat1)) (ieee64FloatFormat.levelExp i) +
        itemLevelSig (some (normalize64 ieee64WitnessFloat2)) (ieee64FloatFormat.levelExp i)) = _
  simp only [itemLevelSig_some, NormalizedWeight.exp_def, ieee64WitnessFloat0_level,
    ieee64WitnessFloat1_level, ieee64WitnessFloat2_level, ieee64WitnessFloat0_sig,
    ieee64WitnessFloat1_sig, ieee64WitnessFloat2_sig, FloatFormat.levelExp_inj, Fin.ext_iff]
  split_ifs <;> omega

/-- Concrete non-degenerate IEEE-64 sampler witness on `Fin 3` mixing two normal
`PositiveBinaryFloat 53 11` weights (`1.0` and `1.5`, accumulated in level `-63`) and one
subnormal weight (`2 ^ (-1074)` in level `-1137`), together with a shift `G = 46` that is
simultaneously safe, good for `K = 32`, and strongly good for `L = 46` under
`ieee64ShiftSchedule`. -/
theorem exists_nontrivial_ieee64_sampler_witness :
    ∃ (weights : Fin 3 → Option (NormalizedWeight ieee64FloatFormat)) (G : ℤ),
      activeCount weights = 3 ∧ nonemptyLevelCount weights = 2 ∧
      IsSafeShift ieee64FloatFormat weights G ∧
      IsGoodShift ieee64FloatFormat ieee64ShiftSchedule.K weights G ∧
      IsStronglyGoodShift ieee64FloatFormat ieee64ShiftSchedule.L weights G := by
  refine ⟨ieee64WitnessWeights, 46, by decide, ?_, ?_⟩
  · dsimp [nonemptyLevelCount, nonemptyLevelIndices]
    have hfilt : (Finset.univ.filter fun i : Fin ieee64FloatFormat.N ↦
          0 < levelSigSum ieee64WitnessWeights (ieee64FloatFormat.levelExp i)) =
        {⟨0, by decide⟩, ⟨1074, by decide⟩} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, ieee64Witness_levelSigSum i]
      simp only [Fin.ext_iff]
      refine ⟨fun ⟨_, hi⟩ ↦ by split_ifs at hi <;> [right; left; exfalso] <;> omega,
        fun hi ↦ ⟨Finset.mem_univ _, by rcases hi with h | h <;> simp [h]⟩⟩
    rw [hfilt, Finset.card_pair (by intro h; apply_fun Fin.val at h; norm_num at h)]
  · have hexp1 : ieee64FloatFormat.levelExp ⟨1074, by decide⟩ = -63 := by
      dsimp [FloatFormat.levelExp]; rw [ieee64FloatFormat_eMin]; norm_num
    have hexp0 : ieee64FloatFormat.levelExp ⟨0, by decide⟩ = -1137 := by
      dsimp [FloatFormat.levelExp]; rw [ieee64FloatFormat_eMin]; norm_num
    have hA_1074 : approxLevelWeight ieee64WitnessWeights 46 (-63) = 5 * 2 ^ 45 + 1 := by
      rw [← hexp1,
        approxLevelWeight_eq_of_sigSum_pos 46 (by rw [ieee64Witness_levelSigSum]; norm_num)]
      have hmass : levelExactWeight ieee64WitnessWeights (-63) * (2 : ℝ) ^ (46 : ℤ) =
          ((5 * 2 ^ 45 : ℕ) : ℝ) := by
        dsimp [levelExactWeight]; rw [← hexp1, ieee64Witness_levelSigSum]
        simp only [↓reduceIte]; rw [hexp1, mul_assoc, ← zpow_add₀ (by norm_num)]
        have h2 : (2 : ℝ) ^ (-63 + 46 : ℤ) = ((2 ^ 17 : ℕ) : ℝ)⁻¹ := by norm_num
        rw [h2]; push_cast; norm_num
      rw [hexp1, hmass, Int.floor_natCast]; simp
    have hA_0 : approxLevelWeight ieee64WitnessWeights 46 (-1137) = 1 := by
      rw [← hexp0,
        approxLevelWeight_eq_of_sigSum_pos 46 (by rw [ieee64Witness_levelSigSum]; norm_num)]
      have hfl0 : ⌊levelExactWeight ieee64WitnessWeights (-1137) * (2 : ℝ) ^ (46 : ℤ)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]; dsimp [levelExactWeight]
        rw [← hexp0, ieee64Witness_levelSigSum]; simp only [OfNat.zero_ne_ofNat, ↓reduceIte]
        rw [hexp0, mul_assoc, ← zpow_add₀ (by norm_num)]
        have h63 : (9223372036854775808 : ℝ) = (2 : ℝ) ^ (63 : ℕ) := by norm_num
        have h1 : (2 : ℝ) ^ (63 : ℕ) * (2 : ℝ) ^ (-1091 : ℤ) < 1 := by
          rw [← zpow_natCast (2 : ℝ) 63, ← zpow_add₀ (by norm_num)]
          exact zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
        exact ⟨by positivity, by push_cast; rw [h63]; exact h1⟩
      rw [hexp0, hfl0]; simp
    have hA_tot : totalApproxWeight ieee64WitnessWeights 46 = 5 * 2 ^ 45 + 2 := by
      dsimp [totalApproxWeight]
      let S0 : Finset (Fin ieee64FloatFormat.N) := {⟨0, by decide⟩, ⟨1074, by decide⟩}
      calc ∑ i : Fin ieee64FloatFormat.N,
            approxLevelWeight ieee64WitnessWeights 46 (ieee64FloatFormat.levelExp i)
          = ∑ i ∈ S0, approxLevelWeight ieee64WitnessWeights 46 (ieee64FloatFormat.levelExp i) := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro i _ hi; simp only [S0, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rw [approxLevelWeight_eq_zero_iff, ieee64Witness_levelSigSum]
            simp [show i.val ≠ 1074 from fun h ↦ hi.2 (Fin.ext h),
              show i.val ≠ 0 from fun h ↦ hi.1 (Fin.ext h)]
      _ = approxLevelWeight ieee64WitnessWeights 46 (ieee64FloatFormat.levelExp ⟨0, by decide⟩) +
          approxLevelWeight ieee64WitnessWeights 46
            (ieee64FloatFormat.levelExp ⟨1074, by decide⟩) :=
            Finset.sum_pair (by intro h; apply_fun Fin.val at h; norm_num at h)
      _ = 5 * 2 ^ 45 + 2 := by rw [hexp0, hexp1, hA_0, hA_1074]; ring
    exact ⟨by rw [isSafeShift_iff, hA_tot, ieee64FloatFormat_b]; norm_num,
      by rw [isGoodShift_iff, hA_tot, ieee64ShiftSchedule_K]; norm_num,
      by rw [isStronglyGoodShift_iff, hA_tot, ieee64ShiftSchedule_L]; norm_num⟩

end Papers.arxiv_2506_14062
