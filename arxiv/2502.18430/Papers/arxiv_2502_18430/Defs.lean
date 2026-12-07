module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayder Tirmazi, "Random Number Generation
   from Pulsars", arXiv:2502.18430 (v2), https://arxiv.org/abs/2502.18430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.Defs
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.UniversalHash

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Cryptographic Definitions and Pulsar Timing Source Assumption (`arXiv:2502.18430v2`)

Measure-theoretic and combinatorial definitions for random-number extraction from pulsar timing
variations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), instantiated
over the canonical primitives of `Mathlib` and `PaperLib`.

## Main declarations

- `BitString`, `card_bitString`, `gf2EquivBitString`, `gf2EquivBitString_def`: binary strings
  `{0, 1}^n` and their identification with `GF(2^n)`.
- `rvStatisticalDistance`, `rvStatisticalDistance_eq_half_sum`, `rvStatisticalDistance_nonneg`,
  `rvStatisticalDistance_self`, `rvStatisticalDistance_comm`, `rvStatisticalDistance_triangle`,
  `rvStatisticalDistance_le_one`: statistical distance between discrete random variables.
- `IsEpsClosePMF`, `IsEpsClose` (`refl`, `symm`, `mono`, `trans_add`): `ε`-closeness.
- `rvMinEntropy`, `rvMinEntropy_eq_neg_logb_sup`, `rvMinEntropy_nonneg`,
  `rvMinEntropy_le_logb_card`, `rvMinEntropyPerBit`, `rvMinEntropyPerBit_mem_Icc`,
  `rvMinEntropyPerBit_const`, `rvMinEntropyPerBit_uniform`: min-entropy and per-bit range.
- `IsKSourceRV`, `isKSourceRV_iff`, `isKSourceRV_iff_forall_prob_le`, `IsKSourceRV.mono`: weak
  `k`-sources.
- `IsPulsarTimingSource`, `IsPulsarTimingSource.two_le_card`,
  `IsPulsarTimingSource.not_ae_eq_const`: pulsar timing variation entropy source assumption.
- `IsRandomnessExtractor`, `isRandomnessExtractor_iff_isStrongSeededExtractor`: strong seeded
  extractor predicate and equivalence with `InformationTheory.IsStrongSeededExtractor`.
- `IsBitstringUniversalHash`, `isBitstringUniversalHash_iff_prob_le`: universal hash families.

## Source correspondence

In `sn-article.tex`:
- Line 367: bitstrings `{0, 1}^n` and `GF(2^n)` (`BitString`, `gf2EquivBitString`).
- Lines 369-371 (Definition 1): `rvStatisticalDistance`, `rvStatisticalDistance_eq_half_sum`.
- Lines 373-378 (Definition 2): `IsEpsClosePMF`, `IsEpsClose`.
- Lines 380-385 (`\label{def:min-entropy}`, Definition 3) and lines 240, 260 (per-bit `[0, 1]`):
  `rvMinEntropy`, `rvMinEntropy_eq_neg_logb_sup`, `rvMinEntropyPerBit`,
  `rvMinEntropyPerBit_mem_Icc`, `rvMinEntropyPerBit_const`, `rvMinEntropyPerBit_uniform`.
- Lines 387-389 (`\label{def:ksource}`, Definition 4): `IsKSourceRV`,
  `isKSourceRV_iff_forall_prob_le`.
- Lines 393-395 (`\label{as:pulsar}`, Assumption 1): `IsPulsarTimingSource`,
  `IsPulsarTimingSource.two_le_card`, `IsPulsarTimingSource.not_ae_eq_const`.
- Lines 399-401 (Definition 5): `IsRandomnessExtractor`,
  `isRandomnessExtractor_iff_isStrongSeededExtractor`.
- Lines 405-410 (Definition 6): `IsBitstringUniversalHash`,
  `isBitstringUniversalHash_iff_prob_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_18430

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory PaperLib

/-! ### Bitstrings and binary Galois fields -/

section BitStrings

/-- The finite type `{0, 1}^n` of `n`-bit binary strings. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- Cardinality of the space of `n`-bit strings: `|{0, 1}^n| = 2 ^ n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by simp

/-- Canonical equivalence identifying elements of `GF(2^n)` (`n ≠ 0`) with `BitString n`. -/
def gf2EquivBitString (n : ℕ) (hn : n ≠ 0) : GaloisField 2 n ≃ BitString n :=
  InformationTheory.galoisFieldTwoEquivFunBool n hn

/-- Definitional unfolding of `gf2EquivBitString`. -/
lemma gf2EquivBitString_def (n : ℕ) (hn : n ≠ 0) :
    gf2EquivBitString n hn = InformationTheory.galoisFieldTwoEquivFunBool n hn := by rfl

end BitStrings

/-! ### Statistical distance and ε-closeness -/

section StatisticalDistance

variable {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
  [MeasurableSingletonClass U]

/-- Statistical (total-variation) distance between two a.e. measurable random variables
`X` and `Y` taking values in a finite measurable singleton space `U` under probability measure
`P`. -/
def rvStatisticalDistance (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) : ℝ :=
  Computability.statisticalDistance
    (InformationTheory.rvPMF P X hX) (InformationTheory.rvPMF P Y hY)

/-- Definitional unfolding of `rvStatisticalDistance`. -/
lemma rvStatisticalDistance_def (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    rvStatisticalDistance P X Y hX hY =
      Computability.statisticalDistance
        (InformationTheory.rvPMF P X hX) (InformationTheory.rvPMF P Y hY) := by rfl

/-- Exact point-mass sum formula for statistical distance between random variables:
`rvStatisticalDistance P X Y hX hY =`
`(1 / 2) * ∑ u : U, |P.real (X ⁻¹' {u}) - P.real (Y ⁻¹' {u})|`. -/
theorem rvStatisticalDistance_eq_half_sum (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    rvStatisticalDistance P X Y hX hY =
      (1 / 2 : ℝ) * ∑ u : U, |P.real (X ⁻¹' {u}) - P.real (Y ⁻¹' {u})| := by
  rw [rvStatisticalDistance_def, Computability.statisticalDistance_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [InformationTheory.rvPMF_apply, InformationTheory.rvPMF_apply, Measure.real, Measure.real]

/-- Statistical distance between random variables is nonnegative. -/
theorem rvStatisticalDistance_nonneg (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    0 ≤ rvStatisticalDistance P X Y hX hY :=
  Computability.statisticalDistance_nonneg _ _

/-- Statistical distance from a random variable to itself vanishes. -/
@[simp]
theorem rvStatisticalDistance_self (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    rvStatisticalDistance P X X hX hX = 0 :=
  Computability.statisticalDistance_self _

/-- Statistical distance between random variables is symmetric. -/
theorem rvStatisticalDistance_comm (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    rvStatisticalDistance P X Y hX hY = rvStatisticalDistance P Y X hY hX :=
  Computability.statisticalDistance_comm _ _

/-- Statistical distance between random variables satisfies the triangle inequality. -/
theorem rvStatisticalDistance_triangle (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y Z : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    rvStatisticalDistance P X Z hX hZ ≤
      rvStatisticalDistance P X Y hX hY + rvStatisticalDistance P Y Z hY hZ :=
  Computability.statisticalDistance_triangle _ _ _

/-- Statistical distance between random variables is at most `1`. -/
theorem rvStatisticalDistance_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    rvStatisticalDistance P X Y hX hY ≤ 1 :=
  Computability.statisticalDistance_le_one _ _

end StatisticalDistance

section EpsClose

/-- Two probability mass functions `p` and `q` on a finite type `U` are `ε`-close if their
statistical distance is at most `ε`. -/
def IsEpsClosePMF {U : Type*} [Fintype U] (ε : ℝ) (p q : PMF U) : Prop :=
  Computability.statisticalDistance p q ≤ ε

/-- Definitional unfolding of `IsEpsClosePMF`. -/
lemma isEpsClosePMF_def {U : Type*} [Fintype U] (ε : ℝ) (p q : PMF U) :
    IsEpsClosePMF ε p q = (Computability.statisticalDistance p q ≤ ε) := by rfl

/-- Equivalence characterization of `IsEpsClosePMF`. -/
@[simp, grind =]
lemma isEpsClosePMF_iff {U : Type*} [Fintype U] (ε : ℝ) (p q : PMF U) :
    IsEpsClosePMF ε p q ↔ Computability.statisticalDistance p q ≤ ε := by rfl

/-- Reflexivity of `IsEpsClosePMF` for `0 ≤ ε`. -/
theorem IsEpsClosePMF.refl {U : Type*} [Fintype U] {ε : ℝ} (hε : 0 ≤ ε) (p : PMF U) :
    IsEpsClosePMF ε p p := by simpa [isEpsClosePMF_iff] using hε

/-- Symmetry of `IsEpsClosePMF`. -/
theorem IsEpsClosePMF.symm {U : Type*} [Fintype U] {ε : ℝ} {p q : PMF U}
    (h : IsEpsClosePMF ε p q) : IsEpsClosePMF ε q p := by
  rwa [isEpsClosePMF_iff, Computability.statisticalDistance_comm]

/-- Monotonicity of `IsEpsClosePMF` in the tolerance `ε`. -/
theorem IsEpsClosePMF.mono {U : Type*} [Fintype U] {ε₁ ε₂ : ℝ} {p q : PMF U}
    (h : IsEpsClosePMF ε₁ p q) (hε : ε₁ ≤ ε₂) : IsEpsClosePMF ε₂ p q := h.trans hε

/-- Additive triangle inequality for `IsEpsClosePMF`. -/
theorem IsEpsClosePMF.trans_add {U : Type*} [Fintype U] {ε₁ ε₂ : ℝ} {p q r : PMF U}
    (h₁ : IsEpsClosePMF ε₁ p q) (h₂ : IsEpsClosePMF ε₂ q r) :
    IsEpsClosePMF (ε₁ + ε₂) p r :=
  (Computability.statisticalDistance_triangle p q r).trans (add_le_add h₁ h₂)

/-- Two random variables `X` and `Y` into a finite measurable singleton space `U` are `ε`-close
under probability measure `P` if `rvStatisticalDistance P X Y hX hY ≤ ε`. -/
def IsEpsClose {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (ε : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) : Prop :=
  rvStatisticalDistance P X Y hX hY ≤ ε

/-- Definitional unfolding of `IsEpsClose`. -/
lemma isEpsClose_def {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (ε : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IsEpsClose ε P X Y hX hY = (rvStatisticalDistance P X Y hX hY ≤ ε) := by rfl

/-- Equivalence characterization of `IsEpsClose`. -/
@[simp, grind =]
lemma isEpsClose_iff {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (ε : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IsEpsClose ε P X Y hX hY ↔ rvStatisticalDistance P X Y hX hY ≤ ε := by rfl

/-- Reformulation of `IsEpsClose` in terms of `IsEpsClosePMF` of the induced laws. -/
theorem isEpsClose_iff_pmf {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] (ε : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → U) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IsEpsClose ε P X Y hX hY ↔
      IsEpsClosePMF ε (InformationTheory.rvPMF P X hX) (InformationTheory.rvPMF P Y hY) := by
  rfl

/-- Reflexivity of `IsEpsClose` for `0 ≤ ε`. -/
theorem IsEpsClose.refl {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {ε : ℝ} (hε : 0 ≤ ε) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    IsEpsClose ε P X X hX hX := by simpa [isEpsClose_iff] using hε

/-- Symmetry of `IsEpsClose`. -/
theorem IsEpsClose.symm {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {ε : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → U} {hX : AEMeasurable X P} {hY : AEMeasurable Y P}
    (h : IsEpsClose ε P X Y hX hY) : IsEpsClose ε P Y X hY hX := by
  rwa [isEpsClose_iff, rvStatisticalDistance_comm]

/-- Monotonicity of `IsEpsClose` in the tolerance `ε`. -/
theorem IsEpsClose.mono {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {ε₁ ε₂ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → U} {hX : AEMeasurable X P} {hY : AEMeasurable Y P}
    (h : IsEpsClose ε₁ P X Y hX hY) (hε : ε₁ ≤ ε₂) : IsEpsClose ε₂ P X Y hX hY := h.trans hε

/-- Additive triangle inequality for `IsEpsClose`. -/
theorem IsEpsClose.trans_add {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {ε₁ ε₂ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : Ω → U} {hX : AEMeasurable X P} {hY : AEMeasurable Y P} {hZ : AEMeasurable Z P}
    (h₁ : IsEpsClose ε₁ P X Y hX hY) (h₂ : IsEpsClose ε₂ P Y Z hY hZ) :
    IsEpsClose (ε₁ + ε₂) P X Z hX hZ :=
  (rvStatisticalDistance_triangle P X Y Z hX hY hZ).trans (add_le_add h₁ h₂)

end EpsClose

/-! ### Min-entropy and k-sources -/

section MinEntropy

variable {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U] [MeasurableSpace U]
  [MeasurableSingletonClass U]

/-- Base-2 min-entropy of an a.e. measurable random variable `X : Ω → U` under probability
measure `P`, measured in bits. -/
def rvMinEntropy (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) : ℝ :=
  InformationTheory.minEntropyBits P X hX

/-- Definitional unfolding of `rvMinEntropy`. -/
lemma rvMinEntropy_def (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    rvMinEntropy P X hX = InformationTheory.minEntropyBits P X hX := by rfl

/-- Exact supremum formula for min-entropy:
`rvMinEntropy P X hX =`
`-Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty fun u ↦ P.real (X ⁻¹' {u}))`. -/
theorem rvMinEntropy_eq_neg_logb_sup (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    rvMinEntropy P X hX =
      -Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ P.real (X ⁻¹' {u})) := by
  rw [rvMinEntropy_def, InformationTheory.minEntropyBits_def,
    InformationTheory.pmfMinEntropyBits_def, InformationTheory.pmfMaxProb_def]
  simp_rw [InformationTheory.rvPMF_apply, Measure.real]

/-- Min-entropy of a random variable on a finite nonempty space is nonnegative. -/
theorem rvMinEntropy_nonneg (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    0 ≤ rvMinEntropy P X hX := by
  rw [rvMinEntropy_def, InformationTheory.minEntropyBits_def]
  exact InformationTheory.pmfMinEntropyBits_nonneg _

/-- Min-entropy of a random variable on `U` is at most `log₂ |U|`. -/
theorem rvMinEntropy_le_logb_card (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    rvMinEntropy P X hX ≤ Real.logb 2 (Fintype.card U) := by
  rw [rvMinEntropy_def, InformationTheory.minEntropyBits_def]
  exact InformationTheory.pmfMinEntropyBits_le_logb_card _

/-- Per-bit min-entropy `H_∞(X) / n` (in bits per bit) of an `n`-bit random variable
`X : Ω → BitString n`. -/
def rvMinEntropyPerBit {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → BitString n) (hX : AEMeasurable X P) : ℝ :=
  rvMinEntropy P X hX / (n : ℝ)

/-- Definitional unfolding of `rvMinEntropyPerBit`. -/
lemma rvMinEntropyPerBit_def {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → BitString n) (hX : AEMeasurable X P) :
    rvMinEntropyPerBit P X hX = rvMinEntropy P X hX / (n : ℝ) := by rfl

/-- For any positive bit-length `n`, the per-bit min-entropy of any `n`-bit random variable lies
in the closed interval `[0, 1]`. -/
theorem rvMinEntropyPerBit_mem_Icc {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → BitString n) (hX : AEMeasurable X P) (hn : 0 < n) :
    rvMinEntropyPerBit P X hX ∈ Set.Icc 0 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨div_nonneg (rvMinEntropy_nonneg P X hX) hn_pos.le, ?_⟩
  rw [rvMinEntropyPerBit_def, div_le_one hn_pos]
  calc
    rvMinEntropy P X hX ≤ Real.logb 2 (Fintype.card (BitString n)) :=
      rvMinEntropy_le_logb_card P X hX
    _ = Real.logb 2 ((2 : ℝ) ^ n) := by rw [card_bitString, Nat.cast_pow, Nat.cast_ofNat]
    _ = (n : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma rvPMF_const_eq_pure {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (c : BitString n) (hX : AEMeasurable (fun _ : Ω ↦ c) P) :
    InformationTheory.rvPMF P (fun _ ↦ c) hX = PMF.pure c := by
  ext u
  rw [InformationTheory.rvPMF_apply, PMF.pure_apply]
  by_cases hu : u = c
  · subst hu; simp [Set.preimage_const_of_mem]
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' {u} = ∅ := by ext ω; simp [Ne.symm hu]
    simp [hpre, hu]

/-- The per-bit min-entropy of a constant `n`-bit random variable vanishes. -/
theorem rvMinEntropyPerBit_const {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (c : BitString n) (hX : AEMeasurable (fun _ : Ω ↦ c) P) :
    rvMinEntropyPerBit P (fun _ ↦ c) hX = 0 := by
  rw [rvMinEntropyPerBit_def, rvMinEntropy_def, InformationTheory.minEntropyBits_def,
    rvPMF_const_eq_pure P c hX, InformationTheory.pmfMinEntropyBits_pure, zero_div]

/-- For `0 < n`, the per-bit min-entropy of a uniformly distributed `n`-bit random variable equals
`1` bit per bit. -/
theorem rvMinEntropyPerBit_uniform {n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → BitString n) (hX : AEMeasurable X P) (hn : 0 < n)
    (hunif : InformationTheory.rvPMF P X hX = PMF.uniformFintype (BitString n)) :
    rvMinEntropyPerBit P X hX = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rvMinEntropyPerBit_def, rvMinEntropy_def, InformationTheory.minEntropyBits_def, hunif,
    InformationTheory.pmfMinEntropyBits_uniformFintype, card_bitString, Nat.cast_pow,
    Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    div_self hn_ne]

end MinEntropy

section KSourceAndPulsarAssumption

variable {Ω U : Type*} [MeasurableSpace Ω] [Fintype U] [Nonempty U] [MeasurableSpace U]
  [MeasurableSingletonClass U]

/-- A random variable `X : Ω → U` under probability measure `P` is a `k`-source if its base-2
min-entropy is at least `k`. -/
def IsKSourceRV (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) : Prop :=
  InformationTheory.IsRVMinEntropySource k P X hX

/-- Definitional unfolding of `IsKSourceRV`. -/
lemma isKSourceRV_def (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    IsKSourceRV k P X hX = InformationTheory.IsRVMinEntropySource k P X hX := by rfl

/-- Characterization of `IsKSourceRV`: `X` is a `k`-source iff `k ≤ rvMinEntropy P X hX`. -/
@[simp, grind =]
lemma isKSourceRV_iff (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    IsKSourceRV k P X hX ↔ k ≤ rvMinEntropy P X hX := by
  rw [isKSourceRV_def, InformationTheory.isRVMinEntropySource_iff, rvMinEntropy_def]

/-- Pointwise probability characterization of `IsKSourceRV`: `X` is a `k`-source if and only if
every outcome `u : U` occurs with probability at most `2 ^ (-k)`. -/
theorem isKSourceRV_iff_forall_prob_le (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (hX : AEMeasurable X P) :
    IsKSourceRV k P X hX ↔ ∀ u : U, P.real (X ⁻¹' {u}) ≤ (2 : ℝ) ^ (-k) := by
  rw [isKSourceRV_def, InformationTheory.isRVMinEntropySource_def,
    InformationTheory.isMinEntropySource_iff_forall_le]
  refine forall_congr' fun u ↦ ?_
  rw [InformationTheory.rvPMF_apply, Measure.real]

/-- Monotonicity of `IsKSourceRV`: any `k₂`-source is also a `k₁`-source whenever `k₁ ≤ k₂`. -/
theorem IsKSourceRV.mono {k₁ k₂ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → U} {hX : AEMeasurable X P}
    (hXk : IsKSourceRV k₂ P X hX) (hk : k₁ ≤ k₂) :
    IsKSourceRV k₁ P X hX := by
  rw [isKSourceRV_iff] at hXk ⊢
  exact hk.trans hXk

/-- Pulsar timing variation entropy source assumption: the random variable `P_X : Ω → U`
representing pulsar timing variations is a `k`-source with strictly positive min-entropy
`0 < k`. -/
def IsPulsarTimingSource (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (P_X : Ω → U) (hPX : AEMeasurable P_X P) : Prop :=
  0 < k ∧ IsKSourceRV k P P_X hPX

/-- Definitional unfolding of `IsPulsarTimingSource`. -/
lemma isPulsarTimingSource_def (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (P_X : Ω → U) (hPX : AEMeasurable P_X P) :
    IsPulsarTimingSource k P P_X hPX = (0 < k ∧ IsKSourceRV k P P_X hPX) := by rfl

/-- Equivalence characterization of `IsPulsarTimingSource`. -/
@[simp, grind =]
lemma isPulsarTimingSource_iff (k : ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (P_X : Ω → U) (hPX : AEMeasurable P_X P) :
    IsPulsarTimingSource k P P_X hPX ↔ 0 < k ∧ IsKSourceRV k P P_X hPX := by rfl

/-- A pulsar timing source has strictly positive min-entropy threshold `k`. -/
theorem IsPulsarTimingSource.pos {k : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Ω → U} {hPX : AEMeasurable P_X P}
    (h : IsPulsarTimingSource k P P_X hPX) : 0 < k := h.1

/-- A pulsar timing source is a `k`-source. -/
theorem IsPulsarTimingSource.isKSourceRV {k : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Ω → U} {hPX : AEMeasurable P_X P}
    (h : IsPulsarTimingSource k P P_X hPX) : IsKSourceRV k P P_X hPX := h.2

/-- A pulsar timing source with nontrivial min-entropy requires a sample universe `U` of
cardinality at least `2`. -/
theorem IsPulsarTimingSource.two_le_card {k : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Ω → U} {hPX : AEMeasurable P_X P}
    (h : IsPulsarTimingSource k P P_X hPX) : 2 ≤ Fintype.card U := by
  have hk_le : k ≤ Real.logb 2 (Fintype.card U) :=
    ((isKSourceRV_iff k P P_X hPX).mp h.isKSourceRV).trans (rvMinEntropy_le_logb_card P P_X hPX)
  have hlog_pos : 0 < Real.logb 2 (Fintype.card U) := h.pos.trans_le hk_le
  by_contra hlt
  have hle1 : Fintype.card U ≤ 1 := by omega
  have hcard1 : Fintype.card U = 1 := le_antisymm hle1 Fintype.card_pos
  rw [hcard1, Nat.cast_one, Real.logb_one] at hlog_pos
  exact lt_irrefl 0 hlog_pos

/-- A pulsar timing source cannot be almost everywhere constant. -/
theorem IsPulsarTimingSource.not_ae_eq_const {k : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {P_X : Ω → U} {hPX : AEMeasurable P_X P}
    (h : IsPulsarTimingSource k P P_X hPX) :
    ∀ u₀ : U, ¬ (∀ᵐ ω ∂P, P_X ω = u₀) := by
  intro u₀ hae
  have hnull : P {ω : Ω | P_X ω ≠ u₀} = 0 := ae_iff.mp hae
  have huniv_le : P Set.univ ≤ P (P_X ⁻¹' {u₀}) + P {ω : Ω | P_X ω ≠ u₀} := by
    calc
      P Set.univ ≤ P ((P_X ⁻¹' {u₀}) ∪ {ω : Ω | P_X ω ≠ u₀}) := by
          refine measure_mono fun ω _ ↦ ?_
          by_cases hω : P_X ω = u₀ <;> [exact Or.inl hω; exact Or.inr hω]
      _ ≤ P (P_X ⁻¹' {u₀}) + P {ω : Ω | P_X ω ≠ u₀} := measure_union_le _ _
  rw [measure_univ, hnull, add_zero] at huniv_le
  have hprob1 : P (P_X ⁻¹' {u₀}) = 1 :=
    le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) huniv_le
  have hreal1 : P.real (P_X ⁻¹' {u₀}) = 1 := by rw [Measure.real, hprob1, ENNReal.toReal_one]
  have hle_pow : P.real (P_X ⁻¹' {u₀}) ≤ (2 : ℝ) ^ (-k) :=
    (isKSourceRV_iff_forall_prob_le k P P_X hPX).mp h.isKSourceRV u₀
  have hpow_lt : (2 : ℝ) ^ (-k) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (neg_lt_zero.mpr h.pos)
  linarith

end KSourceAndPulsarAssumption

/-! ### Strong randomness extractors -/

section RandomnessExtractor

universe u

/-- A function `E : BitString n × BitString d → BitString m` is a (strong) `(k, ε)`-randomness
extractor if for every probability space `Ω : Type u`, every `k`-source `X` on `{0, 1}^n`, every
uniform seed `U_d` on `{0, 1}^d` independent of `X`, and every uniform `U_m` on `{0, 1}^m`
independent of `(X, U_d)`, the pair `(E (X, U_d), U_d)` is `ε`-close to `(U_m, U_d)`. -/
def IsRandomnessExtractor (n d m : ℕ) (k ε : ℝ)
    (E : BitString n × BitString d → BitString m) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → BitString n) (U_d : Ω → BitString d) (U_m : Ω → BitString m)
    (hX : AEMeasurable X P) (hUd : AEMeasurable U_d P) (hUm : AEMeasurable U_m P),
    IsKSourceRV k P X hX →
    ProbabilityTheory.IndepFun X U_d P →
    InformationTheory.rvPMF P U_d hUd = PMF.uniformFintype (BitString d) →
    ProbabilityTheory.IndepFun U_m (fun ω ↦ (X ω, U_d ω)) P →
    InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m) →
    IsEpsClose ε P (fun ω ↦ (E (X ω, U_d ω), U_d ω)) (fun ω ↦ (U_m ω, U_d ω))
      ((measurable_of_finite fun xs : BitString n × BitString d ↦ (E xs, xs.2)).comp_aemeasurable
        (hX.prodMk hUd))
      (hUm.prodMk hUd)

/-- Definitional unfolding of `IsRandomnessExtractor`. -/
lemma isRandomnessExtractor_def (n d m : ℕ) (k ε : ℝ)
    (E : BitString n × BitString d → BitString m) :
    IsRandomnessExtractor.{u} n d m k ε E =
      (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → BitString n) (U_d : Ω → BitString d) (U_m : Ω → BitString m)
        (hX : AEMeasurable X P) (hUd : AEMeasurable U_d P) (hUm : AEMeasurable U_m P),
        IsKSourceRV k P X hX →
        ProbabilityTheory.IndepFun X U_d P →
        InformationTheory.rvPMF P U_d hUd = PMF.uniformFintype (BitString d) →
        ProbabilityTheory.IndepFun U_m (fun ω ↦ (X ω, U_d ω)) P →
        InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m) →
        IsEpsClose ε P (fun ω ↦ (E (X ω, U_d ω), U_d ω)) (fun ω ↦ (U_m ω, U_d ω))
          ((measurable_of_finite fun xs : BitString n × BitString d ↦
            (E xs, xs.2)).comp_aemeasurable (hX.prodMk hUd))
          (hUm.prodMk hUd)) := by rfl

private lemma toMeasure_prod_pmf {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) :
    p.toMeasure.prod q.toMeasure = (p.prod q).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  conv_lhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b)), PMF.prod_apply]

private lemma pmf_prod_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  ext a
  rw [PMF.map_fst_apply]
  simp_rw [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]

private lemma pmf_prod_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  ext b
  rw [PMF.map_snd_apply]
  simp_rw [PMF.prod_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma rvPMF_toMeasure_map {α β : Type*} [Fintype β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : PMF α) (f : α → β) (hf : Measurable f) :
    InformationTheory.rvPMF μ.toMeasure f hf.aemeasurable = μ.map f := by
  refine PMF.toMeasure_inj.mp ?_
  rw [InformationTheory.rvPMF_def, Measure.toPMF_toMeasure, PMF.toMeasure_map f μ hf]

private lemma rvPMF_prod_eq_uniform {Ω : Type*} [MeasurableSpace Ω] {n m d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → BitString n} {U_d : Ω → BitString d} {U_m : Ω → BitString m}
    {hUd : AEMeasurable U_d P} {hUm : AEMeasurable U_m P}
    (hUm_indep : ProbabilityTheory.IndepFun U_m (fun ω ↦ (X ω, U_d ω)) P)
    (hUd_unif : InformationTheory.rvPMF P U_d hUd = PMF.uniformFintype (BitString d))
    (hUm_unif : InformationTheory.rvPMF P U_m hUm = PMF.uniformFintype (BitString m)) :
    InformationTheory.rvPMF P (fun ω ↦ (U_m ω, U_d ω)) (hUm.prodMk hUd) =
      (PMF.uniformFintype (BitString m)).prod (PMF.uniformFintype (BitString d)) := by
  have hUmUd : ProbabilityTheory.IndepFun U_m U_d P :=
    hUm_indep.comp measurable_id measurable_snd
  refine PMF.toMeasure_inj.mp ?_
  rw [InformationTheory.rvPMF_def, Measure.toPMF_toMeasure,
    hUmUd.map_prod_eq_prod_map_map hUm hUd,
    ← (P.map U_m).toPMF_toMeasure, ← (P.map U_d).toPMF_toMeasure,
    ← InformationTheory.rvPMF_def P U_m hUm, ← InformationTheory.rvPMF_def P U_d hUd,
    hUm_unif, hUd_unif, toMeasure_prod_pmf]

/-- Equivalence between the random-variable extractor definition `IsRandomnessExtractor` and the
PMF-based strong seeded extractor predicate `InformationTheory.IsStrongSeededExtractor`. -/
theorem isRandomnessExtractor_iff_isStrongSeededExtractor (n d m : ℕ) (k ε : ℝ)
    (E : BitString n × BitString d → BitString m) :
    IsRandomnessExtractor.{u} n d m k ε E ↔
      InformationTheory.IsStrongSeededExtractor k ε (Function.curry E) := by
  constructor
  · rw [InformationTheory.isStrongSeededExtractor_iff]
    intro hE p hp
    let q : PMF (BitString n × BitString d) := p.prod (PMF.uniformFintype (BitString d))
    let μ₀ : PMF ((BitString n × BitString d) × BitString m) :=
      q.prod (PMF.uniformFintype (BitString m))
    let Ω₁ : Type u := ULift.{u} ((BitString n × BitString d) × BitString m)
    let _ : MeasurableSpace Ω₁ := ⊤
    let μ : PMF Ω₁ := μ₀.map ULift.up
    let P : Measure Ω₁ := μ.toMeasure
    let X : Ω₁ → BitString n := fun ω ↦ ω.down.1.1
    let U_d : Ω₁ → BitString d := fun ω ↦ ω.down.1.2
    let U_m : Ω₁ → BitString m := fun ω ↦ ω.down.2
    have hX_meas : Measurable X := fun _ _ ↦ trivial
    have hUd_meas : Measurable U_d := fun _ _ ↦ trivial
    have hUm_meas : Measurable U_m := fun _ _ ↦ trivial
    have hdown_meas : Measurable (fun ω : Ω₁ ↦ ω.down.1) := fun _ _ ↦ trivial
    have hfst_law : μ.map (fun ω : Ω₁ ↦ ω.down.1) = q := by
      change (μ₀.map ULift.up).map (Prod.fst ∘ ULift.down) = q
      rw [PMF.map_comp]
      exact pmf_prod_map_fst q _
    have hX_pmf : μ.map X = p := by
      change μ.map (Prod.fst ∘ fun ω : Ω₁ ↦ ω.down.1) = p
      rw [← PMF.map_comp, hfst_law, pmf_prod_map_fst]
    have hUd_pmf : μ.map U_d = PMF.uniformFintype (BitString d) := by
      change μ.map (Prod.snd ∘ fun ω : Ω₁ ↦ ω.down.1) = PMF.uniformFintype (BitString d)
      rw [← PMF.map_comp, hfst_law, pmf_prod_map_snd]
    have hUm_pmf : μ.map U_m = PMF.uniformFintype (BitString m) := by
      change (μ₀.map ULift.up).map (Prod.snd ∘ ULift.down) = PMF.uniformFintype (BitString m)
      rw [PMF.map_comp]
      exact pmf_prod_map_snd q _
    have hX_law : InformationTheory.rvPMF P X hX_meas.aemeasurable = p := by
      rw [rvPMF_toMeasure_map μ X hX_meas, hX_pmf]
    have hUd_law : InformationTheory.rvPMF P U_d hUd_meas.aemeasurable =
        PMF.uniformFintype (BitString d) := by
      rw [rvPMF_toMeasure_map μ U_d hUd_meas, hUd_pmf]
    have hUm_law : InformationTheory.rvPMF P U_m hUm_meas.aemeasurable =
        PMF.uniformFintype (BitString m) := by
      rw [rvPMF_toMeasure_map μ U_m hUm_meas, hUm_pmf]
    have hXk : IsKSourceRV k P X hX_meas.aemeasurable := by
      rw [isKSourceRV_def, InformationTheory.isRVMinEntropySource_def, hX_law]
      exact hp
    have hXUd : ProbabilityTheory.IndepFun X U_d P := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hX_meas.aemeasurable hUd_meas.aemeasurable]
      change P.map (fun ω : Ω₁ ↦ ω.down.1) = (P.map X).prod (P.map U_d)
      rw [PMF.toMeasure_map _ μ hdown_meas, hfst_law, ← toMeasure_prod_pmf,
        PMF.toMeasure_map X μ hX_meas, hX_pmf, PMF.toMeasure_map U_d μ hUd_meas, hUd_pmf]
    have hUm_indep : ProbabilityTheory.IndepFun U_m (fun ω ↦ (X ω, U_d ω)) P := by
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hUm_meas.aemeasurable hdown_meas.aemeasurable]
      have hswap_meas : Measurable (fun ω : Ω₁ ↦ (ω.down.2, ω.down.1)) := fun _ _ ↦ trivial
      have hswap_pmf :
          μ.map (fun ω : Ω₁ ↦ (ω.down.2, ω.down.1)) =
            (PMF.uniformFintype (BitString m)).prod q := by
        change (μ₀.map ULift.up).map (Prod.swap ∘ ULift.down) = _
        rw [PMF.map_comp]
        ext ⟨b, a⟩
        rw [PMF.map_apply, tsum_eq_single (a, b)]
        · simp [μ₀, PMF.prod_apply, mul_comm]
        · intro z hz
          have hne : (b, a) ≠ z.swap := fun hEq ↦
            hz (Prod.ext (congrArg Prod.snd hEq).symm (congrArg Prod.fst hEq).symm)
          simp [hne]
      change P.map (fun ω : Ω₁ ↦ (ω.down.2, ω.down.1)) =
        (P.map U_m).prod (P.map (fun ω : Ω₁ ↦ ω.down.1))
      rw [PMF.toMeasure_map _ μ hswap_meas, hswap_pmf,
        PMF.toMeasure_map U_m μ hUm_meas, hUm_pmf,
        PMF.toMeasure_map _ μ hdown_meas, hfst_law, toMeasure_prod_pmf]
    have hclose := hE P X U_d U_m hX_meas.aemeasurable hUd_meas.aemeasurable
      hUm_meas.aemeasurable hXk hXUd hUd_law hUm_indep hUm_law
    rw [isEpsClose_iff, rvStatisticalDistance_def] at hclose
    have hout_law :
        InformationTheory.rvPMF P (fun ω ↦ (E (X ω, U_d ω), U_d ω))
          ((measurable_of_finite fun xs : BitString n × BitString d ↦
            (E xs, xs.2)).comp_aemeasurable (hX_meas.aemeasurable.prodMk hUd_meas.aemeasurable)) =
          InformationTheory.extractorJointPMF (Function.curry E) p := by
      rw [rvPMF_toMeasure_map μ _ (fun _ _ ↦ trivial)]
      change μ.map ((fun xs : BitString n × BitString d ↦
        (Function.curry E xs.1 xs.2, xs.2)) ∘ fun ω : Ω₁ ↦ ω.down.1) = _
      rw [← PMF.map_comp, hfst_law, ← InformationTheory.extractorJointPMF_def]
    have hunif_law :
        InformationTheory.rvPMF P (fun ω ↦ (U_m ω, U_d ω))
          (hUm_meas.aemeasurable.prodMk hUd_meas.aemeasurable) =
          (PMF.uniformFintype (BitString m)).prod (PMF.uniformFintype (BitString d)) :=
      rvPMF_prod_eq_uniform hUm_indep hUd_law hUm_law
    rwa [hout_law, hunif_law] at hclose
  · intro hE Ω _ P _ X U_d U_m hX hUd hUm hXk hXUd hUd_unif hUm_indep hUm_unif
    rw [isEpsClose_iff, rvStatisticalDistance_def,
      rvPMF_prod_eq_uniform hUm_indep hUd_unif hUm_unif]
    exact hE.indepFun_statisticalDistance_le hX hUd hXUd hXk hUd_unif

end RandomnessExtractor

/-! ### Universal hash families on bitstrings -/

section UniversalHash

/-- A finite collection `ℋ : Finset (BitString n → BitString m)` of size `2 ^ d` is a universal
hash family if distinct inputs collide with probability at most `2 ^ (-m)`. -/
def IsBitstringUniversalHash (n d m : ℕ) (ℋ : Finset (BitString n → BitString m)) : Prop :=
  InformationTheory.IsUniversalHashFinset d ℋ

/-- Definitional unfolding of `IsBitstringUniversalHash`. -/
lemma isBitstringUniversalHash_def (n d m : ℕ) (ℋ : Finset (BitString n → BitString m)) :
    IsBitstringUniversalHash n d m ℋ = InformationTheory.IsUniversalHashFinset d ℋ := by rfl

/-- Equivalence characterization of `IsBitstringUniversalHash`. -/
@[simp, grind =]
lemma isBitstringUniversalHash_iff (n d m : ℕ) (ℋ : Finset (BitString n → BitString m)) :
    IsBitstringUniversalHash n d m ℋ ↔ InformationTheory.IsUniversalHashFinset d ℋ := by rfl

/-- Collision-probability characterization of `IsBitstringUniversalHash`: `ℋ` has cardinality
`2 ^ d` and every pair of distinct inputs `x ≠ y` satisfies
`#{h ∈ ℋ | h x = h y} / |ℋ| ≤ 2 ^ (-m)`. -/
theorem isBitstringUniversalHash_iff_prob_le (n d m : ℕ)
    (ℋ : Finset (BitString n → BitString m)) :
    IsBitstringUniversalHash n d m ℋ ↔
      ℋ.card = 2 ^ d ∧
        ∀ x y : BitString n, x ≠ y →
          ((ℋ.filter fun h ↦ h x = h y).card : ℝ) / (ℋ.card : ℝ) ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [isBitstringUniversalHash_iff]
  exact InformationTheory.isUniversalHashFinset_iff_div_le (card_bitString m)

end UniversalHash

end Papers.arxiv_2502_18430

end
