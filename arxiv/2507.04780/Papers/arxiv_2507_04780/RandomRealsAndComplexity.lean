module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import Papers.arxiv_2507_04780.EquidistributionAndExamples

import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# Random Reals, Infinite Kolmogorov Complexity, and Dynamical Preservation

Formalization of the Section IV.E limitation concerning typical random real starting values from
Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *Retrodicting Chaotic Systems: An
Algorithmic Information Theory Approach*, `arXiv:2507.04780v2`
(`main_PhysD_revision.tex`, Section IV.E, line 439).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Binary expansion via `Dynamics.betaMap 2` and fair-coin isomorphism:
  `Papers.arxiv_2507_04780.realBinarySeq`,
  `Papers.arxiv_2507_04780.realBinarySeq_betaMap_two`,
  `Papers.arxiv_2507_04780.realBinarySeq_iterate_betaMap_two`,
  `Papers.arxiv_2507_04780.dyadicBitIndex`,
  `Papers.arxiv_2507_04780.setOf_Ico_prefixWord_realBinarySeq_eq`,
  `Papers.arxiv_2507_04780.measurable_realBinarySeq`,
  `Papers.arxiv_2507_04780.measurePreserving_realBinarySeq`,
  `Papers.arxiv_2507_04780.map_realBinarySeq_volume_restrict_Ico`.
* Typical random reals and diverging prefix complexity:
  `Papers.arxiv_2507_04780.volume_not_isMartinLofRandom_realBinarySeq`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_realBinarySeq`,
  `Papers.arxiv_2507_04780.ae_tendsto_prefixComplexity_realBinarySeq`,
  `Papers.arxiv_2507_04780.ae_tendsto_prefixComplexity_realBinarySeq_atTop`,
  `Papers.arxiv_2507_04780.ae_not_computable_realBinarySeq`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_realBinarySeq_volume`.
* Contrast with rational and finite-decimal starting points:
  `Papers.arxiv_2507_04780.betaTwoRat`,
  `Papers.arxiv_2507_04780.computable_betaTwoRat`,
  `Papers.arxiv_2507_04780.computable_realBinarySeq_rat`,
  `Papers.arxiv_2507_04780.not_isMartinLofRandom_realBinarySeq_rat`,
  `Papers.arxiv_2507_04780.prefixComplexity_realBinarySeq_rat_le`,
  `Papers.arxiv_2507_04780.not_isMartinLofRandom_realBinarySeq_decimal`,
  `Papers.arxiv_2507_04780.prefixComplexity_realBinarySeq_decimal_le`.
* Dynamical preservation of randomness and infinite complexity (forward orbits and preimages):
  `Papers.arxiv_2507_04780.isMartinLofRandom_realBinarySeq_betaMap_two_iff`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_iterate_betaMap_two`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_all_preimages_betaMap_two`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_iterate_tentMap`,
  `Papers.arxiv_2507_04780.ae_tendsto_prefixComplexity_iterate_tentMap_atTop`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_all_preimages_tentMap`,
  `Papers.arxiv_2507_04780.arcsineMeasure_absolutelyContinuous_volume_restrict_Ico`,
  `Papers.arxiv_2507_04780.volume_restrict_Ico_absolutelyContinuous_arcsineMeasure`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_iterate_fullLogisticMap`,
  `Papers.arxiv_2507_04780.ae_tendsto_prefixComplexity_iterate_fullLogisticMap_atTop`,
  `Papers.arxiv_2507_04780.ae_isMartinLofRandom_all_preimages_fullLogisticMap`.

## Source correspondence

Corresponds to `main_PhysD_revision.tex` (`arXiv:2507.04780v2`):
* Section IV.E (line 439): almost all real numbers are algorithmically random with diverging
  prefix-free Kolmogorov complexity along their binary digit expansions; for typical real starting
  values $x$, both $x$, forward iterates $f^k(x)$, and all preimage candidates remain random with
  infinite complexity, in sharp contrast to rational and finite-decimal starting points
  $m / 10^D \in [0, 1)$, whose binary expansions are computable with prefix complexity bounded by
  $2\lfloor \log_2 n \rfloor + O(1)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04780

open Computability Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Binary Expansion via the Bernoulli Doubling Map and Fair-Coin Isomorphism -/

section BinaryExpansion

/-- Binary digit sequence of a real number `x : ℝ` extracted via iterates of the Bernoulli
doubling map `Dynamics.betaMap 2`: the `n`-th bit is `true` iff `1 / 2 ≤ ((betaMap 2)^[n]) x`. -/
@[nolint defsWithUnderscore] noncomputable def realBinarySeq (x : ℝ) (n : ℕ) : Bool :=
  decide ((1 / 2 : ℝ) ≤ ((betaMap 2)^[n]) x)

/-- Definitional unfolding of `realBinarySeq`. -/
theorem realBinarySeq_def (x : ℝ) :
    realBinarySeq x = fun n : ℕ ↦ decide ((1 / 2 : ℝ) ≤ ((betaMap 2)^[n]) x) := by rfl

/-- Pointwise evaluation formula for `realBinarySeq`. -/
@[simp, grind =]
theorem realBinarySeq_apply (x : ℝ) (n : ℕ) :
    realBinarySeq x n = decide ((1 / 2 : ℝ) ≤ ((betaMap 2)^[n]) x) := by rfl

/-- Applying the Bernoulli doubling map `Dynamics.betaMap 2` shifts `realBinarySeq` left by one
coordinate everywhere on `ℝ`. -/
theorem realBinarySeq_betaMap_two (x : ℝ) (n : ℕ) :
    realBinarySeq (betaMap 2 x) n = realBinarySeq x (n + 1) := by
  rw [realBinarySeq_apply, realBinarySeq_apply, ← Function.iterate_succ_apply]

/-- Iterating `Dynamics.betaMap 2` `k` times shifts `realBinarySeq` left by `k` coordinates
everywhere on `ℝ`. -/
theorem realBinarySeq_iterate_betaMap_two (k : ℕ) (x : ℝ) (n : ℕ) :
    realBinarySeq (((betaMap 2)^[k]) x) n = realBinarySeq x (n + k) := by
  rw [realBinarySeq_apply, realBinarySeq_apply, ← Function.iterate_add_apply]

/-- Translating `x : ℝ` by an integer `m : ℤ` preserves every binary digit of `realBinarySeq` at
indices `n + 1`. -/
theorem realBinarySeq_add_intCast (x : ℝ) (m : ℤ) (n : ℕ) :
    realBinarySeq (x + (m : ℝ)) (n + 1) = realBinarySeq x (n + 1) := by
  rw [← realBinarySeq_betaMap_two, ← realBinarySeq_betaMap_two]
  have hbeta : betaMap 2 (x + (m : ℝ)) = betaMap 2 x := by
    rw [betaMap_apply, betaMap_apply,
      show (2 : ℝ) * (x + (m : ℝ)) = 2 * x + ((2 * m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast]
  rw [hbeta]

/-- MSB-first dyadic cell index of a binary word `b : List Bool`, interpreting `b` in `[0, 2^|b|)`.
-/
@[nolint defsWithUnderscore] def dyadicBitIndex : List Bool → ℕ
  | [] => 0
  | false :: t => dyadicBitIndex t
  | true :: t => 2 ^ t.length + dyadicBitIndex t

/-- Definitional unfolding of `dyadicBitIndex`. -/
theorem dyadicBitIndex_def :
    dyadicBitIndex =
      fun b ↦ match b with
        | [] => 0
        | false :: t => dyadicBitIndex t
        | true :: t => 2 ^ t.length + dyadicBitIndex t := by
  ext b
  cases b with
  | nil => rfl
  | cons a t => cases a <;> rfl

/-- The dyadic index of the empty word is `0`. -/
@[simp, grind =]
theorem dyadicBitIndex_nil : dyadicBitIndex [] = 0 := by rfl

/-- Prepending `false` leaves the MSB-first dyadic index unchanged. -/
@[simp, grind =]
theorem dyadicBitIndex_false_cons (t : List Bool) :
    dyadicBitIndex (false :: t) = dyadicBitIndex t := by rfl

/-- Prepending `true` adds `2 ^ t.length` to the MSB-first dyadic index. -/
@[simp, grind =]
theorem dyadicBitIndex_true_cons (t : List Bool) :
    dyadicBitIndex (true :: t) = 2 ^ t.length + dyadicBitIndex t := by rfl

/-- For every binary word `b`, `dyadicBitIndex b < 2 ^ b.length`. -/
theorem dyadicBitIndex_lt_two_pow (b : List Bool) : dyadicBitIndex b < 2 ^ b.length := by
  induction b with
  | nil => simp
  | cons a t ih =>
    cases a
    · simp only [dyadicBitIndex_false_cons, List.length_cons, pow_succ]
      omega
    · simp only [dyadicBitIndex_true_cons, List.length_cons, pow_succ]
      omega

private lemma prefixWord_cons_eq_iff {α : Type*} (X : ℕ → α) (a : α) (t : List α) :
    prefixWord X (a :: t).length = a :: t ↔
      X 0 = a ∧ prefixWord (fun n ↦ X (n + 1)) t.length = t := by
  rw [prefixWord_def, prefixWord_def, List.length_cons, List.ofFn_succ, List.cons.injEq]
  rfl

private lemma mem_Ico_and_prefixWord_realBinarySeq_iff :
    ∀ (b : List Bool) (x : ℝ),
      (x ∈ Ico (0 : ℝ) 1 ∧ prefixWord (realBinarySeq x) b.length = b) ↔
        x ∈ Ico ((dyadicBitIndex b : ℝ) / (2 : ℝ) ^ b.length)
          (((dyadicBitIndex b : ℝ) + 1) / (2 : ℝ) ^ b.length)
  | [], x => by simp
  | false :: t, x => by
    have ih := mem_Ico_and_prefixWord_realBinarySeq_iff t (betaMap 2 x)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t.length := by positivity
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (t.length + 1) := by positivity
    have hk_lt : (dyadicBitIndex t : ℝ) + 1 ≤ (2 : ℝ) ^ t.length := by
      exact_mod_cast dyadicBitIndex_lt_two_pow t
    have hfun : (fun n ↦ realBinarySeq x (n + 1)) = realBinarySeq (betaMap 2 x) :=
      funext fun n ↦ (realBinarySeq_betaMap_two x n).symm
    rw [prefixWord_cons_eq_iff, hfun, realBinarySeq_apply, Function.iterate_zero, id_eq,
      decide_eq_false_iff_not, not_le]
    simp only [dyadicBitIndex_false_cons, List.length_cons, mem_Ico]
    constructor
    · rintro ⟨⟨hx0, _⟩, hx_half, hpref⟩
      have hbeta : betaMap 2 x = 2 * x := by
        rw [betaMap_apply, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      have hmem := ih.mp ⟨hbeta ▸ ⟨by linarith, by linarith⟩, hpref⟩
      rw [hbeta] at hmem
      simp only [mem_Ico] at hmem
      have h1 : (dyadicBitIndex t : ℝ) ≤ 2 * x * (2 : ℝ) ^ t.length :=
        (div_le_iff₀ hpow_pos).mp hmem.1
      have h2 : 2 * x * (2 : ℝ) ^ t.length < (dyadicBitIndex t : ℝ) + 1 :=
        (lt_div_iff₀ hpow_pos).mp hmem.2
      constructor
      · refine (div_le_iff₀ hpow2_pos).mpr ?_
        rw [pow_succ']
        linarith
      · refine (lt_div_iff₀ hpow2_pos).mpr ?_
        rw [pow_succ']
        linarith
    · rintro ⟨hlo, hhi⟩
      have hlo' : (dyadicBitIndex t : ℝ) ≤ 2 * x * (2 : ℝ) ^ t.length := by
        have h := (div_le_iff₀ hpow2_pos).mp hlo
        rw [pow_succ'] at h
        linarith
      have hhi' : 2 * x * (2 : ℝ) ^ t.length < (dyadicBitIndex t : ℝ) + 1 := by
        have h := (lt_div_iff₀ hpow2_pos).mp hhi
        rw [pow_succ'] at h
        linarith
      have hx0 : 0 ≤ x := by
        have h0 : (0 : ℝ) ≤ (dyadicBitIndex t : ℝ) := Nat.cast_nonneg _
        nlinarith [hlo', hpow_pos]
      have hx_half : x < 1 / 2 := by nlinarith [hhi', hk_lt, hpow_pos]
      have hx1 : x < 1 := by linarith
      have hbeta : betaMap 2 x = 2 * x := by
        rw [betaMap_apply, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      have hmem : betaMap 2 x ∈ Ico ((dyadicBitIndex t : ℝ) / (2 : ℝ) ^ t.length)
          (((dyadicBitIndex t : ℝ) + 1) / (2 : ℝ) ^ t.length) := by
        rw [hbeta, mem_Ico]
        exact ⟨(div_le_iff₀ hpow_pos).mpr hlo', (lt_div_iff₀ hpow_pos).mpr hhi'⟩
      exact ⟨⟨hx0, hx1⟩, hx_half, (ih.mpr hmem).2⟩
  | true :: t, x => by
    have ih := mem_Ico_and_prefixWord_realBinarySeq_iff t (betaMap 2 x)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t.length := by positivity
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (t.length + 1) := by positivity
    have hk_lt : (dyadicBitIndex t : ℝ) + 1 ≤ (2 : ℝ) ^ t.length := by
      exact_mod_cast dyadicBitIndex_lt_two_pow t
    have hfun : (fun n ↦ realBinarySeq x (n + 1)) = realBinarySeq (betaMap 2 x) :=
      funext fun n ↦ (realBinarySeq_betaMap_two x n).symm
    rw [prefixWord_cons_eq_iff, hfun, realBinarySeq_apply, Function.iterate_zero, id_eq,
      decide_eq_true_eq]
    simp only [dyadicBitIndex_true_cons, List.length_cons, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, mem_Ico]
    constructor
    · rintro ⟨⟨_, hx1⟩, hx_half, hpref⟩
      have hbeta : betaMap 2 x = 2 * x - 1 := by
        have hfrac : Int.fract ((2 : ℝ) * x) = 2 * x - 1 := by
          calc Int.fract ((2 : ℝ) * x)
              = Int.fract ((2 * x - 1) + ((1 : ℤ) : ℝ)) := by
                congr 1; rw [Int.cast_one]; ring
            _ = Int.fract (2 * x - 1) := Int.fract_add_intCast _ _
            _ = 2 * x - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [betaMap_apply, hfrac]
      have hmem := ih.mp ⟨hbeta ▸ ⟨by linarith, by linarith⟩, hpref⟩
      rw [hbeta] at hmem
      simp only [mem_Ico] at hmem
      have h1 : (dyadicBitIndex t : ℝ) ≤ (2 * x - 1) * (2 : ℝ) ^ t.length :=
        (div_le_iff₀ hpow_pos).mp hmem.1
      have h2 : (2 * x - 1) * (2 : ℝ) ^ t.length < (dyadicBitIndex t : ℝ) + 1 :=
        (lt_div_iff₀ hpow_pos).mp hmem.2
      constructor
      · refine (div_le_iff₀ hpow2_pos).mpr ?_
        rw [pow_succ']
        linarith
      · refine (lt_div_iff₀ hpow2_pos).mpr ?_
        rw [pow_succ']
        linarith
    · rintro ⟨hlo, hhi⟩
      have hlo' : (2 : ℝ) ^ t.length + (dyadicBitIndex t : ℝ) ≤ 2 * x * (2 : ℝ) ^ t.length := by
        have h := (div_le_iff₀ hpow2_pos).mp hlo
        rw [pow_succ'] at h
        linarith
      have hhi' : 2 * x * (2 : ℝ) ^ t.length <
          (2 : ℝ) ^ t.length + (dyadicBitIndex t : ℝ) + 1 := by
        have h := (lt_div_iff₀ hpow2_pos).mp hhi
        rw [pow_succ'] at h
        linarith
      have hx_half : 1 / 2 ≤ x := by
        have h0 : (0 : ℝ) ≤ (dyadicBitIndex t : ℝ) := Nat.cast_nonneg _
        nlinarith [hlo', hpow_pos]
      have hx1 : x < 1 := by nlinarith [hhi', hk_lt, hpow_pos]
      have hx0 : 0 ≤ x := by linarith
      have hbeta : betaMap 2 x = 2 * x - 1 := by
        have hfrac : Int.fract ((2 : ℝ) * x) = 2 * x - 1 := by
          calc Int.fract ((2 : ℝ) * x)
              = Int.fract ((2 * x - 1) + ((1 : ℤ) : ℝ)) := by
                congr 1; rw [Int.cast_one]; ring
            _ = Int.fract (2 * x - 1) := Int.fract_add_intCast _ _
            _ = 2 * x - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [betaMap_apply, hfrac]
      have h1 : (dyadicBitIndex t : ℝ) ≤ (2 * x - 1) * (2 : ℝ) ^ t.length := by linarith
      have h2 : (2 * x - 1) * (2 : ℝ) ^ t.length < (dyadicBitIndex t : ℝ) + 1 := by linarith
      have hmem : betaMap 2 x ∈ Ico ((dyadicBitIndex t : ℝ) / (2 : ℝ) ^ t.length)
          (((dyadicBitIndex t : ℝ) + 1) / (2 : ℝ) ^ t.length) := by
        rw [hbeta, mem_Ico]
        exact ⟨(div_le_iff₀ hpow_pos).mpr h1, (lt_div_iff₀ hpow_pos).mpr h2⟩
      exact ⟨⟨hx0, hx1⟩, hx_half, (ih.mpr hmem).2⟩

/-- Exact dyadic-interval characterization of binary prefix cylinders under `realBinarySeq` on
`[0, 1)`. -/
theorem setOf_Ico_prefixWord_realBinarySeq_eq (b : List Bool) :
    {x ∈ Ico (0 : ℝ) 1 | prefixWord (realBinarySeq x) b.length = b} =
      Ico ((dyadicBitIndex b : ℝ) / (2 : ℝ) ^ b.length)
        (((dyadicBitIndex b : ℝ) + 1) / (2 : ℝ) ^ b.length) := by
  ext x
  exact mem_Ico_and_prefixWord_realBinarySeq_iff b x

/-- Exact dyadic-interval characterization of word cylinders `PiNat.wordCylinder b` pulled back to
`[0, 1)` along `realBinarySeq`. -/
theorem setOf_Ico_realBinarySeq_mem_wordCylinder_eq (b : List Bool) :
    {x ∈ Ico (0 : ℝ) 1 | realBinarySeq x ∈ PiNat.wordCylinder b} =
      Ico ((dyadicBitIndex b : ℝ) / (2 : ℝ) ^ b.length)
        (((dyadicBitIndex b : ℝ) + 1) / (2 : ℝ) ^ b.length) := by
  simp_rw [mem_wordCylinder_iff_prefixWord]
  exact setOf_Ico_prefixWord_realBinarySeq_eq b

/-- The binary digit map `realBinarySeq : ℝ → ℕ → Bool` is Borel measurable. -/
@[fun_prop]
theorem measurable_realBinarySeq : Measurable realBinarySeq := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  have hdec : (fun y : ℝ ↦ decide ((1 / 2 : ℝ) ≤ y)) =
      fun y ↦ if (1 / 2 : ℝ) ≤ y then true else false := by
    ext y
    simp
  have hm : Measurable (fun y : ℝ ↦ decide ((1 / 2 : ℝ) ≤ y)) := by
    rw [hdec]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact hm.comp ((measurable_betaMap 2).iterate n)

/-- On every word cylinder `PiNat.wordCylinder b`, pushing Lebesgue measure on `[0, 1)` forward
along `realBinarySeq` agrees with `Computability.fairCoinMeasure`. -/
theorem volume_restrict_Ico_preimage_realBinarySeq_wordCylinder (b : List Bool) :
    (volume.restrict (Ico (0 : ℝ) 1)) (realBinarySeq ⁻¹' PiNat.wordCylinder b) =
      fairCoinMeasure (PiNat.wordCylinder b) := by
  have hmeas : MeasurableSet (realBinarySeq ⁻¹' PiNat.wordCylinder b) :=
    (PiNat.measurableSet_wordCylinder b).preimage measurable_realBinarySeq
  rw [Measure.restrict_apply hmeas, inter_comm]
  have heq : Ico (0 : ℝ) 1 ∩ (realBinarySeq ⁻¹' PiNat.wordCylinder b) =
      {x ∈ Ico (0 : ℝ) 1 | realBinarySeq x ∈ PiNat.wordCylinder b} := by rfl
  rw [heq, setOf_Ico_realBinarySeq_mem_wordCylinder_eq b, Real.volume_Ico,
    fairCoinMeasure_wordCylinder]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b.length := by positivity
  have hsub : ((dyadicBitIndex b : ℝ) + 1) / (2 : ℝ) ^ b.length -
      (dyadicBitIndex b : ℝ) / (2 : ℝ) ^ b.length = (2 : ℝ)⁻¹ ^ b.length := by
    rw [inv_pow]
    ring
  rw [hsub, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat]

private lemma isPiSystem_insert_empty_range_wordCylinder_bool :
    IsPiSystem (insert (∅ : Set (ℕ → Bool)) (range (PiNat.wordCylinder (α := Bool)))) := by
  refine IsPiSystem.insert_empty ?_
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ⟨x, hxu, hxv⟩
  rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hxu hxv with huv | hvu
  · rw [inter_eq_right.mpr huv.wordCylinder_subset]
    exact mem_range_self v
  · rw [inter_eq_left.mpr hvu.wordCylinder_subset]
    exact mem_range_self u

private lemma generateFrom_insert_empty_range_wordCylinder_bool :
    (inferInstance : MeasurableSpace (ℕ → Bool)) =
      MeasurableSpace.generateFrom
        (insert (∅ : Set (ℕ → Bool)) (range (PiNat.wordCylinder (α := Bool)))) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
  · refine iSup_le fun n ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦ ?_
    rw [MeasurableSpace.map_def]
    have hpre : (fun x : ℕ → Bool ↦ x n) ⁻¹' s =
        ⋃ (f : Fin (n + 1) → Bool) (_ : f ⟨n, Nat.lt_succ_self n⟩ ∈ s),
          PiNat.wordCylinder (List.ofFn f) := by
      ext x
      simp only [mem_preimage, mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨f, hf, hxf⟩ ↦ ?_⟩
      · refine ⟨fun i : Fin (n + 1) ↦ x i, hx, ?_⟩
        exact PiNat.mem_wordCylinder_iff.mpr fun i _ ↦ by rw [List.getElem_ofFn]
      · have hxn := PiNat.mem_wordCylinder_iff.mp hxf n (by simp)
        rw [List.getElem_ofFn] at hxn
        rwa [hxn]
    rw [hpre]
    refine MeasurableSet.iUnion fun f ↦ ?_
    by_cases hf : f ⟨n, Nat.lt_succ_self n⟩ ∈ s
    · simp only [hf, iUnion_true]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨List.ofFn f, rfl⟩)
    · simp [hf]
  · rcases hs with rfl | ⟨w, rfl⟩
    · exact MeasurableSet.empty
    · exact PiNat.measurableSet_wordCylinder w

/-- **Measure-preserving Bernoulli coding**: `realBinarySeq` is a measure-preserving isomorphism
from `([0, 1), volume)` to Cantor space `(ℕ → Bool, fairCoinMeasure)`. -/
theorem measurePreserving_realBinarySeq :
    MeasurePreserving realBinarySeq (volume.restrict (Ico (0 : ℝ) 1)) fairCoinMeasure := by
  refine ⟨measurable_realBinarySeq, ?_⟩
  have hfin_Ico : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  have hfin_map : IsFiniteMeasure ((volume.restrict (Ico (0 : ℝ) 1)).map realBinarySeq) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_generate_finite _ generateFrom_insert_empty_range_wordCylinder_bool
    isPiSystem_insert_empty_range_wordCylinder_bool ?_ ?_
  · rintro _ (rfl | ⟨w, rfl⟩)
    · simp
    · rw [Measure.map_apply measurable_realBinarySeq (PiNat.measurableSet_wordCylinder w)]
      exact volume_restrict_Ico_preimage_realBinarySeq_wordCylinder w
  · rw [← PiNat.wordCylinder_nil,
      Measure.map_apply measurable_realBinarySeq (PiNat.measurableSet_wordCylinder [])]
    exact volume_restrict_Ico_preimage_realBinarySeq_wordCylinder []

/-- Pushing Lebesgue measure restricted to `[0, 1)` forward along `realBinarySeq` gives
`Computability.fairCoinMeasure`. -/
theorem map_realBinarySeq_volume_restrict_Ico :
    (volume.restrict (Ico (0 : ℝ) 1)).map realBinarySeq = fairCoinMeasure :=
  measurePreserving_realBinarySeq.map_eq

end BinaryExpansion

/-! ### Section 2: Martin-Löf Randomness and Infinite Complexity for Almost All Reals -/

section AlmostAllRealsRandom

/-- Every Martin-Löf random sequence `X : ℕ → Bool` has diverging prefix-free Kolmogorov
complexity: `prefixComplexity (prefixWord X n) → ∞` as `n → ∞`. -/
theorem tendsto_prefixComplexity_atTop_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) :
    Tendsto (fun n : ℕ ↦ prefixComplexity (prefixWord X n)) atTop atTop := by
  obtain ⟨N, hN⟩ := isMartinLofRandom_iff_forall_exists_add_le_prefixComplexity_prefixWord.mp hX 0
  refine tendsto_atTop.mpr fun b ↦ ?_
  refine eventually_atTop.mpr ⟨max N b, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N b).trans hn
  have hnb : b ≤ n := (le_max_right N b).trans hn
  exact hnb.trans (by simpa using hN n hnN)

/-- The subset of `[0, 1)` whose Bernoulli binary expansions fail to be Martin-Löf random has
Lebesgue measure `0`. -/
theorem volume_not_isMartinLofRandom_realBinarySeq :
    volume {x ∈ Ico (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)} = 0 := by
  have hset : {x ∈ Ico (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)} =
      (realBinarySeq ⁻¹' {X : ℕ → Bool | ¬ IsMartinLofRandom X}) ∩ Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ico]
    tauto
  have hmeas : MeasurableSet (realBinarySeq ⁻¹' {X : ℕ → Bool | ¬ IsMartinLofRandom X}) :=
    measurableSet_not_isMartinLofRandom.preimage measurable_realBinarySeq
  rw [hset, ← Measure.restrict_apply hmeas,
    ← Measure.map_apply measurable_realBinarySeq measurableSet_not_isMartinLofRandom,
    map_realBinarySeq_volume_restrict_Ico, fairCoinMeasure_not_isMartinLofRandom]

/-- The subset of `[0, 1)` whose Bernoulli binary expansions are Martin-Löf random has Lebesgue
measure `1`. -/
theorem volume_isMartinLofRandom_realBinarySeq :
    volume {x ∈ Ico (0 : ℝ) 1 | IsMartinLofRandom (realBinarySeq x)} = 1 := by
  have hset : {x ∈ Ico (0 : ℝ) 1 | IsMartinLofRandom (realBinarySeq x)} =
      (realBinarySeq ⁻¹' {X : ℕ → Bool | IsMartinLofRandom X}) ∩ Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ico]
    tauto
  have hmeas : MeasurableSet (realBinarySeq ⁻¹' {X : ℕ → Bool | IsMartinLofRandom X}) :=
    measurableSet_isMartinLofRandom.preimage measurable_realBinarySeq
  rw [hset, ← Measure.restrict_apply hmeas,
    ← Measure.map_apply measurable_realBinarySeq measurableSet_isMartinLofRandom,
    map_realBinarySeq_volume_restrict_Ico, fairCoinMeasure_isMartinLofRandom]

/-- For Lebesgue-almost every `x ∈ [0, 1)`, `realBinarySeq x` is Martin-Löf random. -/
theorem ae_isMartinLofRandom_realBinarySeq :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), IsMartinLofRandom (realBinarySeq x) := by
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
  have hsub : {x : ℝ | ¬ (x ∈ Ico (0 : ℝ) 1 → IsMartinLofRandom (realBinarySeq x))} =
      {x ∈ Ico (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)} := by
    ext x
    simp only [mem_ofPred_eq, not_imp]
  rw [hsub]
  exact volume_not_isMartinLofRandom_realBinarySeq

/-- For Lebesgue-almost every `x ∈ [0, 1)`, `realBinarySeq x` is prefix-complexity random
(`Computability.IsPrefixComplexRandom`). -/
theorem ae_isPrefixComplexRandom_realBinarySeq :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), IsPrefixComplexRandom (realBinarySeq x) :=
  ae_isMartinLofRandom_realBinarySeq.mono fun _ hx ↦ hx.isPrefixComplexRandom

/-- Chaitin's prefix-complexity divergence (`ℤ`) for typical reals in `[0, 1)`: for Lebesgue-a.e.
`x ∈ [0, 1)`, `K(prefixWord (realBinarySeq x) n) - n → +∞`. -/
theorem ae_tendsto_prefixComplexity_realBinarySeq :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord (realBinarySeq x) n) : ℤ) - n)
        atTop atTop :=
  ae_isMartinLofRandom_realBinarySeq.mono fun _ hx ↦
    tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom hx

/-- Chaitin's prefix-complexity divergence (`ℝ`) for typical reals in `[0, 1)`. -/
theorem ae_tendsto_real_prefixComplexity_realBinarySeq :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ (prefixComplexity (prefixWord (realBinarySeq x) n) : ℝ) - n)
        atTop atTop :=
  ae_isMartinLofRandom_realBinarySeq.mono fun _ hx ↦
    tendsto_real_prefixComplexity_sub_atTop_of_isMartinLofRandom hx

/-- Infinite complexity of typical real digits in `[0, 1)`: for Lebesgue-a.e. `x ∈ [0, 1)`,
`prefixComplexity (prefixWord (realBinarySeq x) n) → ∞`. -/
theorem ae_tendsto_prefixComplexity_realBinarySeq_atTop :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      Tendsto (fun n : ℕ ↦ prefixComplexity (prefixWord (realBinarySeq x) n)) atTop atTop :=
  ae_isMartinLofRandom_realBinarySeq.mono fun _ hx ↦
    tendsto_prefixComplexity_atTop_of_isMartinLofRandom hx

/-- For Lebesgue-almost every `x ∈ [0, 1)`, the binary expansion `realBinarySeq x` is
non-computable. -/
theorem ae_not_computable_realBinarySeq :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)), ¬ Computable (realBinarySeq x) :=
  ae_isMartinLofRandom_realBinarySeq.mono fun _ hx hc ↦
    not_isMartinLofRandom_of_computable hc hx

/-- Martin-Löf randomness of `realBinarySeq` is invariant under integer translations `x ↦ x + m`
on `ℝ`. -/
theorem isMartinLofRandom_realBinarySeq_add_intCast_iff (x : ℝ) (m : ℤ) :
    IsMartinLofRandom (realBinarySeq (x + (m : ℝ))) ↔ IsMartinLofRandom (realBinarySeq x) := by
  have hshift₁ : realBinarySeq (x + (m : ℝ)) =ᶠ[atTop] realBinarySeq x := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k]
    exact realBinarySeq_add_intCast x m k
  exact isMartinLofRandom_congr_atTop hshift₁

/-- Globally on `ℝ`, the set of reals whose `realBinarySeq` is not Martin-Löf random has Lebesgue
measure `0`. -/
theorem volume_not_isMartinLofRandom_realBinarySeq_univ :
    volume {x : ℝ | ¬ IsMartinLofRandom (realBinarySeq x)} = 0 := by
  let N₀ : Set ℝ := {y ∈ Ico (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq y)}
  have hsub : {x : ℝ | ¬ IsMartinLofRandom (realBinarySeq x)} ⊆
      ⋃ m : ℤ, (fun x : ℝ ↦ x + (-m : ℤ)) ⁻¹' N₀ := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌊x⌋, ?_⟩
    have hfrac : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hcast : x + ((-⌊x⌋ : ℤ) : ℝ) = Int.fract x := by
      rw [Int.cast_neg, Int.fract]
      ring
    have hrand : ¬ IsMartinLofRandom (realBinarySeq (Int.fract x)) := by
      rw [← hcast]
      intro h
      exact hx ((isMartinLofRandom_realBinarySeq_add_intCast_iff x (-⌊x⌋)).mp h)
    rw [mem_preimage, hcast]
    exact ⟨hfrac, hrand⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  rw [measure_preimage_add_right]
  exact volume_not_isMartinLofRandom_realBinarySeq

/-- Almost every real number `x : ℝ` with respect to Lebesgue measure has a Martin-Löf random
binary sequence `realBinarySeq x`. -/
theorem ae_isMartinLofRandom_realBinarySeq_volume :
    ∀ᵐ x ∂volume, IsMartinLofRandom (realBinarySeq x) :=
  ae_iff.mpr volume_not_isMartinLofRandom_realBinarySeq_univ

/-- Almost every real number `x : ℝ` has diverging prefix-free complexity
`prefixComplexity (prefixWord (realBinarySeq x) n) → ∞`. -/
theorem ae_tendsto_prefixComplexity_realBinarySeq_atTop_volume :
    ∀ᵐ x ∂volume,
      Tendsto (fun n : ℕ ↦ prefixComplexity (prefixWord (realBinarySeq x) n)) atTop atTop :=
  ae_isMartinLofRandom_realBinarySeq_volume.mono fun _ hx ↦
    tendsto_prefixComplexity_atTop_of_isMartinLofRandom hx

end AlmostAllRealsRandom

/-! ### Section 3: Contrast with Rational and Finite-Decimal Starting Points -/

section RationalAndDecimalContrast

/-- Rational Bernoulli doubling map on `ℚ`: `q ↦ 2 * q` for `q < 1 / 2` and `q ↦ 2 * q - 1`
otherwise. -/
@[nolint defsWithUnderscore] def betaTwoRat (q : ℚ) : ℚ :=
  if q < 1 / 2 then 2 * q else 2 * q - 1

/-- Definitional unfolding of `betaTwoRat`. -/
theorem betaTwoRat_def (q : ℚ) :
    betaTwoRat q = if q < 1 / 2 then 2 * q else 2 * q - 1 := by rfl

/-- Pointwise evaluation formula for `betaTwoRat`. -/
@[simp, grind =]
theorem betaTwoRat_apply (q : ℚ) :
    betaTwoRat q = if q < 1 / 2 then 2 * q else 2 * q - 1 := by rfl

/-- `betaTwoRat` maps `Ico (0 : ℚ) 1` into `Ico (0 : ℚ) 1`. -/
theorem betaTwoRat_mem_Ico {q : ℚ} (hq : q ∈ Ico (0 : ℚ) 1) :
    betaTwoRat q ∈ Ico (0 : ℚ) 1 := by
  rw [betaTwoRat_apply]
  split_ifs with h
  · exact ⟨by linarith [hq.1], by linarith⟩
  · exact ⟨by linarith [not_lt.mp h], by linarith [hq.2]⟩

/-- For `q ∈ Ico (0 : ℚ) 1`, casting `betaTwoRat q` to `ℝ` coincides with `betaMap 2 (q : ℝ)`. -/
theorem betaTwoRat_cast {q : ℚ} (hq : q ∈ Ico (0 : ℚ) 1) :
    (betaTwoRat q : ℝ) = betaMap 2 (q : ℝ) := by
  rw [betaTwoRat_apply, betaMap_apply]
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (mul_nonneg zero_le_two hq.1)
    have h1 : 2 * (q : ℝ) < 1 := by exact_mod_cast (show 2 * q < 1 by linarith)
    push_cast
    rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]
  · have hq_ge : 1 / 2 ≤ q := not_lt.mp h
    have h0 : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 := by exact_mod_cast (show 0 ≤ 2 * q - 1 by linarith)
    have h1 : 2 * (q : ℝ) - 1 < 1 := by exact_mod_cast (show 2 * q - 1 < 1 by linarith [hq.2])
    push_cast
    have hfrac : Int.fract ((2 : ℝ) * (q : ℝ)) = 2 * (q : ℝ) - 1 := by
      calc Int.fract ((2 : ℝ) * (q : ℝ))
          = Int.fract ((2 * (q : ℝ) - 1) + ((1 : ℤ) : ℝ)) := by
            congr 1; rw [Int.cast_one]; ring
        _ = Int.fract (2 * (q : ℝ) - 1) := Int.fract_add_intCast _ _
        _ = 2 * (q : ℝ) - 1 := Int.fract_eq_self.mpr ⟨h0, h1⟩
    exact hfrac.symm

/-- For `q ∈ Ico (0 : ℚ) 1`, casting `betaTwoRat^[n] q` to `ℝ` agrees with
`((betaMap 2)^[n]) (q : ℝ)` for every `n : ℕ`. -/
theorem iterate_betaTwoRat_cast {q : ℚ} (hq : q ∈ Ico (0 : ℚ) 1) (n : ℕ) :
    ((betaTwoRat^[n] q : ℚ) : ℝ) = ((betaMap 2)^[n]) (q : ℝ) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (betaTwoRat_mem_Ico hq), betaTwoRat_cast hq]

/-- The rational Bernoulli doubling map `betaTwoRat : ℚ → ℚ` is computable. -/
theorem computable_betaTwoRat : Computable betaTwoRat := by
  obtain ⟨flt, hflt, hflt_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  have hcond : Computable (fun q : ℚ ↦ flt (q, 1 / 2)) :=
    hflt.comp (Computable.id.pair (Computable.const (1 / 2 : ℚ)))
  have h2q : Computable (fun q : ℚ ↦ 2 * q) :=
    computable_rat_mul.comp (Computable.const (2 : ℚ)) Computable.id
  have h2q1 : Computable (fun q : ℚ ↦ 2 * q - 1) :=
    computable_rat_sub.comp h2q (Computable.const (1 : ℚ))
  refine (Computable.cond hcond h2q h2q1).of_eq fun q ↦ ?_
  have hiff : flt (q, 1 / 2) = true ↔ q < 1 / 2 :=
    (iff_of_eq (congrFun hflt_eq (q, 1 / 2))).symm
  cases hb : flt (q, 1 / 2)
  · have hnot : ¬ (q < 1 / 2) := fun h ↦ by
      have h1 := hiff.mpr h
      rw [hb] at h1
      exact Bool.false_ne_true h1
    change (2 * q - 1) = betaTwoRat q
    rw [betaTwoRat_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  · change (2 * q) = betaTwoRat q
    rw [betaTwoRat_apply, ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hb)).elim]

/-- For every rational `q ∈ [0, 1)`, its binary sequence `realBinarySeq (q : ℝ)` is computable. -/
theorem computable_realBinarySeq_rat_of_mem_Ico {q : ℚ} (hq : q ∈ Ico (0 : ℚ) 1) :
    Computable (realBinarySeq (q : ℝ)) := by
  have hrec : Computable (fun n : ℕ ↦ (betaTwoRat^[n]) q) := by
    refine (Computable.nat_rec Computable.id (Computable.const q)
      (computable_betaTwoRat.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun n ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih =>
      change betaTwoRat (Nat.rec q (fun y IH ↦ betaTwoRat (n, y, IH).2.2) (id n)) =
        betaTwoRat^[n + 1] q
      rw [ih, Function.iterate_succ_apply']
  obtain ⟨fle, hfle, hfle_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  have hle : Computable (fun r : ℚ ↦ fle (1 / 2, r)) :=
    hfle.comp ((Computable.const (1 / 2 : ℚ)).pair Computable.id)
  have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  refine (hle.comp hrec).of_eq fun n ↦ ?_
  rw [realBinarySeq_apply, ← iterate_betaTwoRat_cast hq n]
  have hiff : fle (1 / 2, (betaTwoRat^[n]) q) = true ↔ (1 / 2 : ℚ) ≤ (betaTwoRat^[n]) q :=
    (iff_of_eq (congrFun hfle_eq (1 / 2, (betaTwoRat^[n]) q))).symm
  cases hb : fle (1 / 2, (betaTwoRat^[n]) q)
  · have hnot : ¬ ((1 / 2 : ℚ) ≤ (betaTwoRat^[n]) q) := fun h ↦ by
      have h1 := hiff.mpr h
      rw [hb] at h1
      exact Bool.false_ne_true h1
    have hnotR : ¬ ((1 / 2 : ℝ) ≤ (((betaTwoRat^[n]) q : ℚ) : ℝ)) := by
      rw [← hhalf, Rat.cast_le]
      exact hnot
    symm
    exact decide_eq_false hnotR
  · have hR : (1 / 2 : ℝ) ≤ (((betaTwoRat^[n]) q : ℚ) : ℝ) := by
      rw [← hhalf, Rat.cast_le]
      exact hiff.mp hb
    symm
    exact decide_eq_true hR

/-- For *every* rational number `q : ℚ`, its binary digit sequence `realBinarySeq (q : ℝ)` is
computable. -/
theorem computable_realBinarySeq_rat (q : ℚ) : Computable (realBinarySeq (q : ℝ)) := by
  let q₀ : ℚ := q - (⌊q⌋ : ℚ)
  have hq₀ : q₀ ∈ Ico (0 : ℚ) 1 :=
    ⟨sub_nonneg.mpr (by exact_mod_cast Int.floor_le q),
      sub_lt_iff_lt_add'.mpr (by exact_mod_cast Int.lt_floor_add_one q)⟩
  have hcomp₀ : Computable (realBinarySeq (q₀ : ℝ)) :=
    computable_realBinarySeq_rat_of_mem_Ico hq₀
  have h0 : Computable (fun n : ℕ ↦ decide (n = 0)) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const 0)).to_comp
  have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  refine (Computable.cond h0 (Computable.const (decide ((1 / 2 : ℚ) ≤ q))) hcomp₀).of_eq
    fun n ↦ ?_
  cases n with
  | zero =>
    simp only [decide_true, Bool.cond_true, realBinarySeq_apply, Function.iterate_zero, id_eq,
      ← hhalf, Rat.cast_le]
  | succ k =>
    have hq_eq : (q : ℝ) = (q₀ : ℝ) + ((⌊q⌋ : ℤ) : ℝ) := by
      have hq₀_id : q₀ + (⌊q⌋ : ℚ) = q := sub_add_cancel q (⌊q⌋ : ℚ)
      calc
        (q : ℝ) = ((q₀ + (⌊q⌋ : ℚ) : ℚ) : ℝ) := by rw [hq₀_id]
        _ = (q₀ : ℝ) + ((⌊q⌋ : ℤ) : ℝ) := by rw [Rat.cast_add, Rat.cast_intCast]
    simp only [Nat.succ_ne_zero, decide_false, Bool.cond_false, hq_eq]
    exact (realBinarySeq_add_intCast (q₀ : ℝ) ⌊q⌋ k).symm

/-- No rational number `q : ℚ` has a Martin-Löf random binary expansion `realBinarySeq (q : ℝ)`.
-/
theorem not_isMartinLofRandom_realBinarySeq_rat (q : ℚ) :
    ¬ IsMartinLofRandom (realBinarySeq (q : ℝ)) :=
  not_isMartinLofRandom_of_computable (computable_realBinarySeq_rat q)

/-- Every computable binary sequence `X : ℕ → Bool` has logarithmic prefix-free complexity bound
`prefixComplexity (prefixWord X n) ≤ 2 * Nat.log2 n + C` for all `n : ℕ`. -/
theorem prefixComplexity_prefixWord_le_two_mul_log2_of_computable {X : ℕ → Bool}
    (hX : Computable X) :
    ∃ C : ℕ, ∀ n : ℕ, prefixComplexity (prefixWord X n) ≤ 2 * Nat.log2 n + C := by
  have hf : Computable (fun w : List Bool ↦ prefixWord X w.length) :=
    (computable_prefixWord hX).comp Primrec.list_length.to_comp
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le hf
  obtain ⟨c₂, hc₂⟩ := prefixComplexityNat_le_two_log
  refine ⟨c₁ + c₂, fun n ↦ ?_⟩
  have h₁ : prefixComplexity (prefixWord X n) ≤ prefixComplexityNat n + c₁ := by
    have hnat := hc₁ (natAsString n)
    rwa [length_natAsString, ← prefixComplexityNat_def] at hnat
  have h₂ := hc₂ n
  omega

/-- Every rational number `q : ℚ` has logarithmic prefix-free complexity bound
`K(prefixWord (realBinarySeq (q : ℝ)) n) ≤ 2 * Nat.log2 n + C`, contrasting with `≥ n - O(1)`
for Lebesgue-almost every real. -/
theorem prefixComplexity_realBinarySeq_rat_le (q : ℚ) :
    ∃ C : ℕ, ∀ n : ℕ,
      prefixComplexity (prefixWord (realBinarySeq (q : ℝ)) n) ≤ 2 * Nat.log2 n + C :=
  prefixComplexity_prefixWord_le_two_mul_log2_of_computable (computable_realBinarySeq_rat q)

/-- Every finite $D$-decimal rational `m / 10^D` has a computable binary expansion. -/
theorem computable_realBinarySeq_decimal (m D : ℕ) :
    Computable (realBinarySeq ((m : ℝ) / (10 : ℝ) ^ D)) := by
  have hcast : ((m : ℝ) / (10 : ℝ) ^ D) = (((m : ℚ) / (10 : ℚ) ^ D : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact computable_realBinarySeq_rat ((m : ℚ) / (10 : ℚ) ^ D)

/-- No finite $D$-decimal rational `m / 10^D` has a Martin-Löf random binary expansion. -/
theorem not_isMartinLofRandom_realBinarySeq_decimal (m D : ℕ) :
    ¬ IsMartinLofRandom (realBinarySeq ((m : ℝ) / (10 : ℝ) ^ D)) :=
  not_isMartinLofRandom_of_computable (computable_realBinarySeq_decimal m D)

/-- Every finite $D$-decimal rational `m / 10^D` has logarithmic prefix complexity
`K(prefixWord (realBinarySeq (m / 10^D)) n) ≤ 2 * Nat.log2 n + C`. -/
theorem prefixComplexity_realBinarySeq_decimal_le (m D : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ,
      prefixComplexity (prefixWord (realBinarySeq ((m : ℝ) / (10 : ℝ) ^ D)) n) ≤
        2 * Nat.log2 n + C :=
  prefixComplexity_prefixWord_le_two_mul_log2_of_computable (computable_realBinarySeq_decimal m D)

end RationalAndDecimalContrast

/-! ### Section 4: Dynamical Preservation of Infinite Complexity -/

section DynamicalPreservation

/-- Pointwise invariance of Martin-Löf randomness under the Bernoulli doubling map `betaMap 2`:
for every `x : ℝ`, `realBinarySeq (betaMap 2 x)` is random iff `realBinarySeq x` is random. -/
theorem isMartinLofRandom_realBinarySeq_betaMap_two_iff (x : ℝ) :
    IsMartinLofRandom (realBinarySeq (betaMap 2 x)) ↔ IsMartinLofRandom (realBinarySeq x) := by
  have hfun : realBinarySeq (betaMap 2 x) = fun n ↦ realBinarySeq x (n + 1) :=
    funext (realBinarySeq_betaMap_two x)
  rw [hfun, isMartinLofRandom_shift_iff]

/-- Pointwise invariance of Martin-Löf randomness under all iterates of `betaMap 2`. -/
theorem isMartinLofRandom_realBinarySeq_iterate_betaMap_two_iff (k : ℕ) (x : ℝ) :
    IsMartinLofRandom (realBinarySeq (((betaMap 2)^[k]) x)) ↔
      IsMartinLofRandom (realBinarySeq x) := by
  have hfun : realBinarySeq (((betaMap 2)^[k]) x) = fun n ↦ realBinarySeq x (n + k) :=
    funext (realBinarySeq_iterate_betaMap_two k x)
  rw [hfun, isMartinLofRandom_shift_add_iff]

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `((betaMap 2)^[k]) x` (`k : ℕ`) has a
Martin-Löf random binary expansion. -/
theorem ae_isMartinLofRandom_iterate_betaMap_two :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ, IsMartinLofRandom (realBinarySeq (((betaMap 2)^[k]) x)) :=
  ae_isMartinLofRandom_realBinarySeq.mono fun x hx k ↦
    (isMartinLofRandom_realBinarySeq_iterate_betaMap_two_iff k x).mpr hx

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `((betaMap 2)^[k]) x` has infinite
(diverging) prefix-free Kolmogorov complexity. -/
theorem ae_tendsto_prefixComplexity_iterate_betaMap_two_atTop :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ,
        Tendsto (fun n : ℕ ↦ prefixComplexity (prefixWord (realBinarySeq (((betaMap 2)^[k]) x)) n))
          atTop atTop :=
  ae_isMartinLofRandom_iterate_betaMap_two.mono fun _ hx k ↦
    tendsto_prefixComplexity_atTop_of_isMartinLofRandom (hx k)

/-- For Lebesgue-a.e. `y ∈ [0, 1)`, every candidate preimage `x : ℝ` of `y` under
`(betaMap 2)^[n]` has a Martin-Löf random binary expansion (and hence infinite complexity). -/
theorem ae_isMartinLofRandom_all_preimages_betaMap_two :
    ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ (n : ℕ) (x : ℝ), ((betaMap 2)^[n]) x = y → IsMartinLofRandom (realBinarySeq x) :=
  ae_isMartinLofRandom_realBinarySeq.mono fun _ hy n x hxy ↦
    (isMartinLofRandom_realBinarySeq_iterate_betaMap_two_iff n x).mp (hxy ▸ hy)

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `(tentMap^[k]) x` (`k : ℕ`) has a
Martin-Löf random binary expansion. -/
theorem ae_isMartinLofRandom_iterate_tentMap :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ, IsMartinLofRandom (realBinarySeq ((tentMap^[k]) x)) := by
  have hIco_Icc : volume.restrict (Ico (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  rw [hIco_Icc, ae_all_iff]
  intro k
  have hmp : MeasurePreserving (tentMap^[k]) (volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) := measurePreserving_tentMap_restrict_Icc.iterate k
  have hae : ∀ᵐ y ∂(volume.restrict (Icc (0 : ℝ) 1)), IsMartinLofRandom (realBinarySeq y) :=
    hIco_Icc ▸ ae_isMartinLofRandom_realBinarySeq
  exact hmp.quasiMeasurePreserving.ae hae

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `(tentMap^[k]) x` satisfies Chaitin's
prefix-complexity divergence `K(prefixWord ... n) - n → +∞`. -/
theorem ae_tendsto_prefixComplexity_iterate_tentMap :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ,
        Tendsto
          (fun n : ℕ ↦ (prefixComplexity (prefixWord (realBinarySeq ((tentMap^[k]) x)) n) : ℤ) - n)
          atTop atTop :=
  ae_isMartinLofRandom_iterate_tentMap.mono fun _ hx k ↦
    tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom (hx k)

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `(tentMap^[k]) x` has diverging
prefix-free complexity `K(prefixWord ... n) → ∞`. -/
theorem ae_tendsto_prefixComplexity_iterate_tentMap_atTop :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ,
        Tendsto (fun n : ℕ ↦ prefixComplexity (prefixWord (realBinarySeq ((tentMap^[k]) x)) n))
          atTop atTop :=
  ae_isMartinLofRandom_iterate_tentMap.mono fun _ hx k ↦
    tendsto_prefixComplexity_atTop_of_isMartinLofRandom (hx k)

private lemma volume_preimage_affine_eq_zero {a b : ℝ} (ha : a ≠ 0) {S : Set ℝ}
    (hS : volume S = 0) : volume ((fun y : ℝ ↦ a * y + b) ⁻¹' S) = 0 := by
  have hcomp : (fun y : ℝ ↦ a * y + b) = (fun u : ℝ ↦ u + b) ∘ (fun y : ℝ ↦ a • y) := by
    ext y
    simp only [comp_apply, smul_eq_mul]
  rw [hcomp, preimage_comp, Measure.addHaar_preimage_smul volume ha, measure_preimage_add_right,
    hS, mul_zero]

private lemma volume_tentPreimage_preimage_eq_zero (n : ℕ) (k : Fin (2 ^ n)) {S : Set ℝ}
    (hS : volume S = 0) : volume ((fun y : ℝ ↦ tentPreimage n y k) ⁻¹' S) = 0 := by
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  by_cases hk : Even k.val
  · have haff : (fun y : ℝ ↦ tentPreimage n y k) =
        fun y : ℝ ↦ ((2 : ℝ) ^ n)⁻¹ * y + (k.val : ℝ) / (2 : ℝ) ^ n := by
      ext y
      rw [tentPreimage_apply, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
      ring
    rw [haff]
    exact volume_preimage_affine_eq_zero (inv_ne_zero hpow_ne) hS
  · have haff : (fun y : ℝ ↦ tentPreimage n y k) =
        fun y : ℝ ↦ -((2 : ℝ) ^ n)⁻¹ * y + ((k.val : ℝ) + 1) / (2 : ℝ) ^ n := by
      ext y
      rw [tentPreimage_apply, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      ring
    rw [haff]
    exact volume_preimage_affine_eq_zero (neg_ne_zero.mpr (inv_ne_zero hpow_ne)) hS

private lemma volume_not_isMartinLofRandom_Icc :
    volume {x ∈ Icc (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)} = 0 := by
  have hIco_Icc : volume.restrict (Ico (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc
  have hmeas : MeasurableSet {x : ℝ | ¬ IsMartinLofRandom (realBinarySeq x)} :=
    measurableSet_not_isMartinLofRandom.preimage measurable_realBinarySeq
  have hset₁ : {x ∈ Ico (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)} =
      {x : ℝ | ¬ IsMartinLofRandom (realBinarySeq x)} ∩ Ico (0 : ℝ) 1 := by
    ext x; exact and_comm
  have hset₂ : {x ∈ Icc (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)} =
      {x : ℝ | ¬ IsMartinLofRandom (realBinarySeq x)} ∩ Icc (0 : ℝ) 1 := by
    ext x; exact and_comm
  rw [hset₂, ← Measure.restrict_apply hmeas, ← hIco_Icc, Measure.restrict_apply hmeas, ← hset₁]
  exact volume_not_isMartinLofRandom_realBinarySeq

/-- For Lebesgue-a.e. `y ∈ [0, 1)`, every candidate preimage `x ∈ [0, 1]` of `y` under
`tentMap^[n]` has a Martin-Löf random binary expansion. -/
theorem ae_isMartinLofRandom_all_preimages_tentMap :
    ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ (n : ℕ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → (tentMap^[n]) x = y →
        IsMartinLofRandom (realBinarySeq x) := by
  let BadIcc : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)}
  have hBadIcc : volume BadIcc = 0 := volume_not_isMartinLofRandom_Icc
  have hnull : volume (⋃ (n : ℕ) (k : Fin (2 ^ n)),
      (fun y : ℝ ↦ tentPreimage n y k) ⁻¹' BadIcc) = 0 :=
    measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦
      volume_tentPreimage_preimage_eq_zero n k hBadIcc
  have hae : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      y ∉ ⋃ (n : ℕ) (k : Fin (2 ^ n)), (fun y : ℝ ↦ tentPreimage n y k) ⁻¹' BadIcc := by
    simp only [ae_iff, Classical.not_not]
    have hle : (volume.restrict (Ico (0 : ℝ) 1))
        (⋃ (n : ℕ) (k : Fin (2 ^ n)), (fun y : ℝ ↦ tentPreimage n y k) ⁻¹' BadIcc) ≤
        volume (⋃ (n : ℕ) (k : Fin (2 ^ n)), (fun y : ℝ ↦ tentPreimage n y k) ⁻¹' BadIcc) :=
      Measure.restrict_le_self _
    exact le_antisymm (hle.trans hnull.le) zero_le
  filter_upwards [ae_restrict_mem measurableSet_Ico, hae] with y hyIco hyNot n x hxIcc hfx
  have hyIcc : y ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hyIco
  have hx_range : x ∈ Set.range (tentPreimage n y) := by
    rw [range_tentPreimage_eq n hyIcc]
    exact ⟨hxIcc, hfx⟩
  rcases hx_range with ⟨k, rfl⟩
  by_contra hnot
  apply hyNot
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, hxIcc, hnot⟩⟩

/-- `Dynamics.arcsineMeasure` is absolutely continuous with respect to `volume.restrict (Ico 0 1)`.
-/
theorem arcsineMeasure_absolutelyContinuous_volume_restrict_Ico :
    arcsineMeasure ≪ volume.restrict (Ico (0 : ℝ) 1) := by
  have hIoo_Ico : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ico (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ico
  rw [arcsineMeasure_eq_withDensity, hIoo_Ico]
  exact withDensity_absolutelyContinuous _ _

/-- `volume.restrict (Ico 0 1)` is absolutely continuous with respect to `Dynamics.arcsineMeasure`.
-/
theorem volume_restrict_Ico_absolutelyContinuous_arcsineMeasure :
    volume.restrict (Ico (0 : ℝ) 1) ≪ arcsineMeasure := by
  have hIoo_Ico : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ico (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ico
  rw [arcsineMeasure_eq_withDensity, ← hIoo_Ico]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul
        (measurable_id.mul (measurable_const.sub measurable_id)).sqrt).inv)).aemeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hprod : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hpos : 0 < (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ :=
      inv_pos.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hprod))
    exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- Almost every `x` with respect to `Dynamics.arcsineMeasure` has a Martin-Löf random binary
expansion `realBinarySeq x`. -/
theorem ae_isMartinLofRandom_realBinarySeq_arcsineMeasure :
    ∀ᵐ x ∂arcsineMeasure, IsMartinLofRandom (realBinarySeq x) := by
  have h := ae_isMartinLofRandom_realBinarySeq
  rw [ae_iff] at h ⊢
  exact arcsineMeasure_absolutelyContinuous_volume_restrict_Ico h

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `(fullLogisticMap^[k]) x` (`k : ℕ`) has
a Martin-Löf random binary expansion. -/
theorem ae_isMartinLofRandom_iterate_fullLogisticMap :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ, IsMartinLofRandom (realBinarySeq ((fullLogisticMap^[k]) x)) := by
  rw [ae_all_iff]
  intro k
  have hmp : MeasurePreserving (fullLogisticMap^[k]) arcsineMeasure arcsineMeasure :=
    measurePreserving_fullLogisticMap_arcsineMeasure.iterate k
  have hae_arc : ∀ᵐ x ∂arcsineMeasure,
      IsMartinLofRandom (realBinarySeq ((fullLogisticMap^[k]) x)) :=
    hmp.quasiMeasurePreserving.ae ae_isMartinLofRandom_realBinarySeq_arcsineMeasure
  rw [ae_iff] at hae_arc ⊢
  exact volume_restrict_Ico_absolutelyContinuous_arcsineMeasure hae_arc

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `(fullLogisticMap^[k]) x` satisfies
Chaitin's prefix-complexity divergence `K(prefixWord ... n) - n → +∞`. -/
theorem ae_tendsto_prefixComplexity_iterate_fullLogisticMap :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ,
        Tendsto
          (fun n : ℕ ↦
            (prefixComplexity (prefixWord (realBinarySeq ((fullLogisticMap^[k]) x)) n) : ℤ) - n)
          atTop atTop :=
  ae_isMartinLofRandom_iterate_fullLogisticMap.mono fun _ hx k ↦
    tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom (hx k)

/-- For Lebesgue-a.e. `x ∈ [0, 1)`, every forward iterate `(fullLogisticMap^[k]) x` has diverging
prefix-free complexity `K(prefixWord ... n) → ∞`. -/
theorem ae_tendsto_prefixComplexity_iterate_fullLogisticMap_atTop :
    ∀ᵐ x ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ k : ℕ,
        Tendsto
          (fun n : ℕ ↦ prefixComplexity (prefixWord (realBinarySeq ((fullLogisticMap^[k]) x)) n))
          atTop atTop :=
  ae_isMartinLofRandom_iterate_fullLogisticMap.mono fun _ hx k ↦
    tendsto_prefixComplexity_atTop_of_isMartinLofRandom (hx k)

/-- For Lebesgue-a.e. `y ∈ [0, 1)`, every candidate preimage `x ∈ [0, 1]` of `y` under
`fullLogisticMap^[n]` has a Martin-Löf random binary expansion. -/
theorem ae_isMartinLofRandom_all_preimages_fullLogisticMap :
    ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)),
      ∀ (n : ℕ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → (fullLogisticMap^[n]) x = y →
        IsMartinLofRandom (realBinarySeq x) := by
  let BadIcc : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | ¬ IsMartinLofRandom (realBinarySeq x)}
  have hBadIcc_meas : MeasurableSet BadIcc :=
    measurableSet_Icc.inter (measurableSet_not_isMartinLofRandom.preimage measurable_realBinarySeq)
  have hBadIcc_arc : arcsineMeasure BadIcc = 0 := by
    have hIco_Icc : volume.restrict (Ico (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ico_ae_eq_Icc
    have hvol : (volume.restrict (Ico (0 : ℝ) 1)) BadIcc = 0 := by
      have hsub : BadIcc ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ hx.1
      rw [hIco_Icc, Measure.restrict_apply hBadIcc_meas, inter_eq_left.mpr hsub]
      exact volume_not_isMartinLofRandom_Icc
    exact arcsineMeasure_absolutelyContinuous_volume_restrict_Ico hvol
  let M : Set ℝ := ulamVonNeumannMap ⁻¹' BadIcc ∩ Icc (0 : ℝ) 1
  have hM_meas : MeasurableSet M :=
    (hBadIcc_meas.preimage continuous_ulamVonNeumannMap.measurable).inter measurableSet_Icc
  have hM_vol : volume M = 0 := by
    rw [show M = ulamVonNeumannMap ⁻¹' BadIcc ∩ Icc (0 : ℝ) 1 from rfl,
      ← Measure.restrict_apply (hBadIcc_meas.preimage continuous_ulamVonNeumannMap.measurable),
      ← Measure.map_apply continuous_ulamVonNeumannMap.measurable hBadIcc_meas,
      ← arcsineMeasure_def]
    exact hBadIcc_arc
  let B : ℕ → Set ℝ := fun n ↦
    {y ∈ Icc (0 : ℝ) 1 | ∃ k : Fin (2 ^ n), logisticFourPreimage n y k ∈ BadIcc}
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ by
    have heq : B n =
        Icc (0 : ℝ) 1 ∩ ⋃ k : Fin (2 ^ n), (logisticFourPreimage n · k) ⁻¹' BadIcc := by
      ext y
      simp only [B, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage]
    rw [heq]
    refine measurableSet_Icc.inter (MeasurableSet.iUnion fun k ↦ hBadIcc_meas.preimage ?_)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcont_inv : Continuous ulamInvMap := by
      rw [ulamInvMap_def]
      fun_prop
    have hcont_tent : Continuous (fun y : ℝ ↦ tentPreimage n y k) := by
      by_cases hk : Even k.val
      · have haff : (fun y : ℝ ↦ tentPreimage n y k) =
            fun y : ℝ ↦ ((k.val : ℝ) + y) / (2 : ℝ) ^ n := by
          ext y; rw [tentPreimage_apply, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
        rw [haff]; fun_prop
      · have haff : (fun y : ℝ ↦ tentPreimage n y k) =
            fun y : ℝ ↦ ((k.val : ℝ) + 1 - y) / (2 : ℝ) ^ n := by
          ext y; rw [tentPreimage_apply, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        rw [haff]; fun_prop
    have hcomp : (fun x : ℝ ↦ logisticFourPreimage n x k) =
        ulamVonNeumannMap ∘ (fun y ↦ tentPreimage n y k) ∘ ulamInvMap :=
      funext fun x ↦ logisticFourPreimage_apply n x k
    rw [hcomp]
    exact (continuous_ulamVonNeumannMap.comp (hcont_tent.comp hcont_inv)).measurable
  have hB_arc : ∀ n : ℕ, arcsineMeasure (B n) = 0 := fun n ↦ by
    rw [arcsineMeasure_def, Measure.map_apply continuous_ulamVonNeumannMap.measurable (hB_meas n),
      Measure.restrict_apply ((hB_meas n).preimage continuous_ulamVonNeumannMap.measurable)]
    have hsub : ulamVonNeumannMap ⁻¹' B n ∩ Icc (0 : ℝ) 1 ⊆
        ⋃ k : Fin (2 ^ n), (fun u : ℝ ↦ tentPreimage n u k) ⁻¹' M := by
      intro u ⟨huB, huI⟩
      rcases huB with ⟨_, k, hkBad⟩
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [logisticFourPreimage_apply, ulamInvMap_ulamVonNeumannMap huI] at hkBad
      exact ⟨hkBad, tentPreimage_mem_Icc n huI k⟩
    exact measure_mono_null hsub (measure_iUnion_null fun k ↦
      volume_tentPreimage_preimage_eq_zero n k hM_vol)
  have hB_vol : ∀ n : ℕ, (volume.restrict (Ico (0 : ℝ) 1)) (B n) = 0 := fun n ↦
    volume_restrict_Ico_absolutelyContinuous_arcsineMeasure (hB_arc n)
  have hae : ∀ᵐ y ∂(volume.restrict (Ico (0 : ℝ) 1)), y ∉ ⋃ n : ℕ, B n := by
    simp only [ae_iff, Classical.not_not]
    exact measure_iUnion_null hB_vol
  filter_upwards [ae_restrict_mem measurableSet_Ico, hae] with y hyIco hyNot n x hxIcc hfx
  have hyIcc : y ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hyIco
  have hx_range : x ∈ Set.range (logisticFourPreimage n y) := by
    rw [range_logisticFourPreimage_eq n hyIcc]
    exact ⟨hxIcc, hfx⟩
  rcases hx_range with ⟨k, rfl⟩
  by_contra hnot
  apply hyNot
  exact mem_iUnion.mpr ⟨n, hyIcc, k, logisticFourPreimage_mem_Icc n y k, hnot⟩

end DynamicalPreservation

end Papers.arxiv_2507_04780
