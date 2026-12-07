module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ly, Emina Soljanin, "Optimum 1-Step
   Majority-Logic Decoding of Binary Reed-Muller Codes", arXiv:2508.08736 (v3),
   https://arxiv.org/abs/2508.08736. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import PaperLib.InformationTheory.Coding.ServiceRate.Region
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Binary Reed–Muller Codes, Majority-Logic Decoding, and Fundamental 1S-MLD Bounds

This module establishes the binary Reed–Muller encoding interface on canonical `TauCeti` and
`PaperLib` carriers (`TauCeti.reedMullerCode`, `TauCeti.monomialFun`, `TauCeti.flatIndicator`,
`Submodule.euclideanDual`, `Set.hammingMinDist`), proves the subset-indexed generator matrix and
minimum-weight flat characterization, and formalizes majority voting, orthogonal 1-step
majority-logic decoding, the Peterson–Weldon error bound, and the universal `d_min / 4` limitation.

## Main declarations

- `Papers.arxiv_2508_08736.rmSubsetMonomial`, `Papers.arxiv_2508_08736.rmGenMatrix`,
  `Papers.arxiv_2508_08736.rmEncode`: subset-indexed Boolean monomials, generator matrix of
  binary `RM(r, m)`, and linear encoding map.
- `Papers.arxiv_2508_08736.isGeneratorMatrix_rmGenMatrix`,
  `Papers.arxiv_2508_08736.linearIndependent_row_rmGenMatrix`,
  `Papers.arxiv_2508_08736.finrank_reedMullerCode_eq_sum_choose`,
  `Papers.arxiv_2508_08736.euclideanDual_reedMullerCode_binary`,
  `Papers.arxiv_2508_08736.hammingMinDist_euclideanDual_reedMullerCode_binary`:
  code dimension, generator matrix property, dual code, and dual minimum distance `2 ^ (r + 1)`.
- `Papers.arxiv_2508_08736.minWeightCodewords_reedMullerCode_iff`,
  `Papers.arxiv_2508_08736.reedMullerCode_eq_span_minWeightFlats`: geometric minimum-weight
  characterization and flat generation of binary Reed–Muller codes.
- `Papers.arxiv_2508_08736.majorityBit`, `Papers.arxiv_2508_08736.oneStepMLDSymbol`,
  `Papers.arxiv_2508_08736.IsOrthogonalCheckFamily`,
  `Papers.arxiv_2508_08736.orthogonalMLDBit`,
  `Papers.arxiv_2508_08736.peterson_weldon_orthogonal_1smld_bound`,
  `Papers.arxiv_2508_08736.prop_MLD_limit_of_bound`,
  `Papers.arxiv_2508_08736.prop_MLD_limit_orthogonal_1smld`,
  `Papers.arxiv_2508_08736.prop_MLD_limit`: majority-logic decoder definitions,
  Peterson–Weldon orthogonal 1S-MLD bound, and universal `d_min / 4` 1S-MLD limitation.

## Source correspondence

- `RM_Decoding_arxiv.tex` (`arXiv:2508.08736v3`, Section 3):
  - Definition 1 and Equation (1): `rmSubsetMonomial`, `rmGenMatrix`, `rmEncode`,
    `isGeneratorMatrix_rmGenMatrix`, `finrank_reedMullerCode_eq_sum_choose`,
    `euclideanDual_reedMullerCode_binary`, `hammingMinDist_euclideanDual_reedMullerCode_binary`.
  - Theorem 1: `minWeightCodewords_reedMullerCode_iff`,
    `reedMullerCode_eq_span_minWeightFlats`.
  - Theorem 2: `IsOrthogonalCheckFamily`, `orthogonalMLDBit`,
    `peterson_weldon_orthogonal_1smld_bound` (see `README.md#formalization-notes` and
    `Papers/arxiv_2508_08736/RM15Bound.lean` for overlapping 1S-MLD behavior on `RM(1, 5)`).
  - Proposition 1 and Equation (7): `rm_exact_1smld_bound`, `rm_orthogonal_1smld_constraint`,
    `prop_MLD_limit_of_bound`, `prop_MLD_limit_orthogonal_1smld`, `decoder_dist_two_limit`,
    `prop_MLD_limit`.
-/

public section

namespace Papers.arxiv_2508_08736

open scoped Matrix

/-! ### 1. Binary Reed–Muller monomials, generator matrix, and encoding -/

section BinaryReedMuller

/-- Boolean monomial evaluation function on `Fin m → ZMod 2` indexed by a subset
`S : Finset (Fin m)`. -/
def rmSubsetMonomial (m : ℕ) (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 :=
  TauCeti.monomialFun (ZMod 2) fun j ↦ if j ∈ S then 1 else 0

/-- Definitional formula for `rmSubsetMonomial`. -/
theorem rmSubsetMonomial_def (m : ℕ) (S : Finset (Fin m)) :
    rmSubsetMonomial m S = TauCeti.monomialFun (ZMod 2) fun j ↦ if j ∈ S then 1 else 0 :=
  (rfl)

/-- Evaluation of `rmSubsetMonomial m S` as the product `∏ j ∈ S, x j`. -/
@[simp, grind =]
theorem rmSubsetMonomial_apply (m : ℕ) (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    rmSubsetMonomial m S x = ∏ j ∈ S, x j := by
  classical
  rw [rmSubsetMonomial_def, TauCeti.monomialFun_apply]
  have hterm : (fun j : Fin m ↦ x j ^ (if j ∈ S then 1 else 0)) =
      fun j ↦ if j ∈ S then x j else 1 := by
    ext j; split_ifs <;> simp
  rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]

/-- `rmSubsetMonomial m S` coincides with the flat indicator of `TauCeti.coordOneFlat S`. -/
theorem rmSubsetMonomial_eq_flatIndicator (m : ℕ) (S : Finset (Fin m)) :
    rmSubsetMonomial m S =
      TauCeti.flatIndicator (ZMod 2) (TauCeti.coordOneFlat S : Set (Fin m → ZMod 2)) := by
  rw [rmSubsetMonomial_def]
  exact TauCeti.monomialFun_indicator_eq_flatIndicator_coordOneFlat S

/-- At `S = ∅`, `rmSubsetMonomial m ∅` is the constant all-ones vector. -/
@[simp]
theorem rmSubsetMonomial_empty (m : ℕ) : rmSubsetMonomial m ∅ = 1 := by
  ext x; simp

/-- Dot product of `rmSubsetMonomial m S` and the indicator of `TauCeti.coordZeroFlat T`. -/
theorem dotProduct_rmSubsetMonomial_coordZeroFlat (m : ℕ) (S T : Finset (Fin m)) :
    rmSubsetMonomial m S ⬝ᵥ
        TauCeti.flatIndicator (ZMod 2) (TauCeti.coordZeroFlat T : Set (Fin m → ZMod 2)) =
      if Disjoint S T ∧ S ∪ T = Finset.univ then 1 else 0 := by
  rw [rmSubsetMonomial_def]
  exact TauCeti.dotProduct_monomialFun_coordZeroFlat S T

private lemma exponent_indicator_mem_reducedExponentsLE {r m : ℕ}
    {S : Finset (Fin m)} (hS : S.card ≤ r) :
    (fun j ↦ if j ∈ S then 1 else 0) ∈
      TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m := by
  classical
  rw [TauCeti.mem_reducedExponentsLE_iff, ZMod.card]
  refine ⟨fun j ↦ by split_ifs <;> omega, ?_⟩
  have hsum : (∑ j : Fin m, if j ∈ S then (1 : ℕ) else 0) = S.card := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Nat.cast_sum, hsum]
  exact Int.ofNat_le.mpr hS

private lemma filter_eq_one_mem_le {r m : ℕ} {i : Fin m → ℕ}
    (hi : i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m) :
    (Finset.univ.filter fun j ↦ i j = 1).card ≤ r := by
  rw [TauCeti.mem_reducedExponentsLE_iff, ZMod.card] at hi
  have hcard : (Finset.univ.filter fun j ↦ i j = 1).card = ∑ j : Fin m, i j := by
    calc (Finset.univ.filter fun j ↦ i j = 1).card
        = ∑ j : Fin m, if i j = 1 then 1 else 0 := by simp
      _ = ∑ j : Fin m, i j := Finset.sum_congr rfl fun j _ ↦ by
          have hj := hi.1 j; split_ifs <;> omega
  rw [hcard]
  exact Int.ofNat_le.mp (by simpa [Nat.cast_sum] using hi.2)

/-- Equivalence between degree-`≤ r` subsets of `Fin m` and binary reduced exponents
`TauCeti.reducedExponentsLE 2 r m`. -/
noncomputable def rmExponentEquiv (r m : ℕ) :
    {S : Finset (Fin m) // S.card ≤ r} ≃
      {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) (r : ℤ) m} where
  toFun S := ⟨fun j ↦ if j ∈ S.1 then 1 else 0, exponent_indicator_mem_reducedExponentsLE S.2⟩
  invFun i := ⟨Finset.univ.filter fun j ↦ i.1 j = 1, filter_eq_one_mem_le i.2⟩
  left_inv S := by
    ext j; simp
  right_inv i := by
    ext j
    have hj : i.1 j < 2 := by
      simpa [ZMod.card] using (TauCeti.mem_reducedExponentsLE_iff.mp i.2).1 j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega

@[simp]
lemma rmExponentEquiv_apply (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r}) :
    (rmExponentEquiv r m S).1 = fun j ↦ if j ∈ S.1 then 1 else 0 := by
  rfl

/-- The canonical generator matrix of binary `RM(r, m)`, with rows indexed by subsets
`S : Finset (Fin m)` of cardinality `S.card ≤ r` and columns indexed by `x : Fin m → ZMod 2`. -/
def rmGenMatrix (r m : ℕ) :
    Matrix {S : Finset (Fin m) // S.card ≤ r} (Fin m → ZMod 2) (ZMod 2) :=
  Matrix.of fun S x ↦ rmSubsetMonomial m S.1 x

/-- Definitional formula for `rmGenMatrix`. -/
theorem rmGenMatrix_def (r m : ℕ) :
    rmGenMatrix r m = Matrix.of fun S x ↦ rmSubsetMonomial m S.1 x := (rfl)

/-- Entrywise evaluation of `rmGenMatrix`. -/
@[simp, grind =]
theorem rmGenMatrix_apply (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r})
    (x : Fin m → ZMod 2) :
    rmGenMatrix r m S x = rmSubsetMonomial m S.1 x := (rfl)

/-- Each row of `rmGenMatrix r m` is the monomial function `rmSubsetMonomial m S.1`. -/
@[simp]
theorem rmGenMatrix_row (r m : ℕ) (S : {S : Finset (Fin m) // S.card ≤ r}) :
    (rmGenMatrix r m).row S = rmSubsetMonomial m S.1 := (rfl)

/-- Linear independence of the rows of `rmGenMatrix r m` over `ZMod 2`. -/
theorem linearIndependent_row_rmGenMatrix (r m : ℕ) :
    LinearIndependent (ZMod 2) (rmGenMatrix r m).row := by
  let b := TauCeti.reedMullerCodeBasis (ZMod 2) (r : ℤ) m
  have hcomp : (rmGenMatrix r m).row =
      fun S ↦ ((b (rmExponentEquiv r m S) : TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :
        (Fin m → ZMod 2) → ZMod 2) := by
    ext S x
    rw [rmGenMatrix_row, TauCeti.coe_reedMullerCodeBasis_apply, rmExponentEquiv_apply,
      rmSubsetMonomial_def]
  rw [hcomp]
  exact ((TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m).subtype.linearIndependent_iff_of_injOn
    Subtype.val_injective.injOn).mpr
    (b.linearIndependent.comp (rmExponentEquiv r m) (rmExponentEquiv r m).injective)

/-- `rmGenMatrix r m` is a generator matrix of `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem isGeneratorMatrix_rmGenMatrix (r m : ℕ) :
    (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m).IsGeneratorMatrix (rmGenMatrix r m) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows,
    TauCeti.reedMullerCode_def]
  congr 1
  ext f
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨(rmExponentEquiv r m S).1, (rmExponentEquiv r m S).2,
      by rw [rmGenMatrix_row, rmExponentEquiv_apply, rmSubsetMonomial_def]⟩
  · rintro ⟨i, hi, rfl⟩
    let S := (rmExponentEquiv r m).symm ⟨i, hi⟩
    refine ⟨S, ?_⟩
    rw [rmGenMatrix_row, rmSubsetMonomial_def]
    have hinv : (rmExponentEquiv r m S).1 = i :=
      congrArg Subtype.val ((rmExponentEquiv r m).apply_symm_apply ⟨i, hi⟩)
    simpa [rmExponentEquiv_apply] using congrArg (TauCeti.monomialFun (ZMod 2)) hinv

/-- The vector-space dimension of binary `RM(r, m)` equals
`∑ i ∈ Finset.range (r + 1), m.choose i`. -/
theorem finrank_reedMullerCode_eq_sum_choose (r m : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  classical
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_rmGenMatrix r m) (linearIndependent_row_rmGenMatrix r m)
  rw [← hcard, Fintype.card_subtype]
  have hpart : (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r) =
      (Finset.range (r + 1)).biUnion fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨i, hi, heq⟩ ↦ heq ▸ Nat.lt_succ_iff.mp hi⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- Linear encoding map `a ↦ a ᵥ* rmGenMatrix r m` of `RM(r, m)`. -/
noncomputable def rmEncode (r m : ℕ) :
    ({S : Finset (Fin m) // S.card ≤ r} → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
  (rmGenMatrix r m).vecMulLinear

/-- Definitional formula for `rmEncode`. -/
theorem rmEncode_def (r m : ℕ) : rmEncode r m = (rmGenMatrix r m).vecMulLinear := (rfl)

/-- `rmEncode r m a` equals `a ᵥ* rmGenMatrix r m`. -/
theorem rmEncode_eq_vecMul (r m : ℕ) (a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2) :
    rmEncode r m a = a ᵥ* rmGenMatrix r m := (rfl)

/-- Coordinatewise evaluation of `rmEncode r m a`. -/
@[simp, grind =]
theorem rmEncode_apply (r m : ℕ) (a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2)
    (x : Fin m → ZMod 2) :
    rmEncode r m a x =
      ∑ S : {S : Finset (Fin m) // S.card ≤ r}, a S * rmSubsetMonomial m S.1 x := by
  simp [rmEncode_eq_vecMul, Matrix.vecMul, dotProduct]

/-- Every encoded word `rmEncode r m a` belongs to `TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem rmEncode_mem_reedMullerCode (r m : ℕ)
    (a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2) :
    rmEncode r m a ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m := by
  rw [rmEncode_eq_vecMul]
  exact (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp
    (isGeneratorMatrix_rmGenMatrix r m)).2 a

/-- Encoding `rmEncode r m` is injective. -/
theorem rmEncode_injective (r m : ℕ) : Function.Injective (rmEncode r m) := by
  have heq := (isGeneratorMatrix_rmGenMatrix r m).coe_encodingEquiv_apply
    (linearIndependent_row_rmGenMatrix r m)
  intro a b hab
  have hcoe : (isGeneratorMatrix_rmGenMatrix r m).encodingEquiv
      (linearIndependent_row_rmGenMatrix r m) a =
      (isGeneratorMatrix_rmGenMatrix r m).encodingEquiv
      (linearIndependent_row_rmGenMatrix r m) b := by
    ext x
    have hax := congrFun (heq a) x
    have hbx := congrFun (heq b) x
    have habx := congrFun hab x
    rw [← rmEncode_eq_vecMul] at hax hbx
    exact hax.trans (habx.trans hbx.symm)
  exact ((isGeneratorMatrix_rmGenMatrix r m).encodingEquiv
    (linearIndependent_row_rmGenMatrix r m)).injective hcoe

/-- Codeword membership in `RM(r, m)` is equivalent to being of the form `rmEncode r m a`. -/
theorem mem_reedMullerCode_iff_exists_rmEncode {r m : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m ↔ ∃ a, rmEncode r m a = c := by
  refine ⟨fun hc ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ rmEncode_mem_reedMullerCode r m a⟩
  obtain ⟨a, ha⟩ := (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp
    (isGeneratorMatrix_rmGenMatrix r m)).1 c hc
  exact ⟨a, by rw [rmEncode_eq_vecMul, ha]⟩

/-- Sum of coordinates of `rmEncode r m a` over `R` equals the dot product with the column sum
`∑ x ∈ R, (rmGenMatrix r m).col x`. -/
theorem sum_rmEncode_eq_dotProduct_sum_col (r m : ℕ)
    (a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2) (R : Finset (Fin m → ZMod 2)) :
    ∑ x ∈ R, rmEncode r m a x = a ⬝ᵥ ∑ x ∈ R, (rmGenMatrix r m).col x := by
  simp only [rmEncode_apply, dotProduct, Finset.sum_apply, Matrix.col_apply, rmGenMatrix_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A subset `R` whose columns in `rmGenMatrix r m` sum to `Pi.single S 1` recovers `a S` by
summing `rmEncode r m a` over `R`. -/
theorem sum_rmEncode_eq_of_sum_col_eq {r m : ℕ}
    (a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2)
    {R : Finset (Fin m → ZMod 2)} {S : {S : Finset (Fin m) // S.card ≤ r}}
    (hsum : ∑ x ∈ R, (rmGenMatrix r m).col x = Pi.single S 1) :
    ∑ x ∈ R, rmEncode r m a x = a S := by
  classical
  rw [sum_rmEncode_eq_dotProduct_sum_col, hsum, dotProduct]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS
    simp [Pi.single_eq_of_ne hTS]
  · intro hS
    exact False.elim (hS (Finset.mem_univ S))

/-- Coordinatewise characterization of `∑ x ∈ R, (rmGenMatrix r m).col x = Pi.single S 1`. -/
theorem sum_col_rmGenMatrix_eq_single_iff (r m : ℕ) (R : Finset (Fin m → ZMod 2))
    (S : {S : Finset (Fin m) // S.card ≤ r}) :
    ∑ x ∈ R, (rmGenMatrix r m).col x = Pi.single S 1 ↔
      ∀ T : {T : Finset (Fin m) // T.card ≤ r},
        ∑ x ∈ R, rmSubsetMonomial m T.1 x = if T = S then 1 else 0 := by
  classical
  constructor
  · intro h T
    have hT := congrFun h T
    simpa [Finset.sum_apply, Pi.single_apply] using hT
  · intro h
    ext T
    simpa [Finset.sum_apply, Pi.single_apply] using h T

private lemma dotProduct_flatIndicator_finset {ι : Type*} [Fintype ι]
    (f : ι → ZMod 2) (R : Finset ι) :
    f ⬝ᵥ TauCeti.flatIndicator (ZMod 2) (R : Set ι) = ∑ x ∈ R, f x := by
  classical
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ R)]
  have h1 : (∑ x ∈ Finset.univ.filter (· ∈ R),
      f x * TauCeti.flatIndicator (ZMod 2) (R : Set ι) x) = ∑ x ∈ R, f x := by
    have hf : Finset.univ.filter (· ∈ R) = R := by ext x; simp
    rw [hf]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [TauCeti.flatIndicator_of_mem (Finset.mem_coe.mpr hx), mul_one]
  have h2 : (∑ x ∈ Finset.univ.filter (· ∉ R),
      f x * TauCeti.flatIndicator (ZMod 2) (R : Set ι) x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxR : x ∉ (R : Set ι) := (Finset.mem_filter.mp hx).2
    rw [TauCeti.flatIndicator_of_notMem hxR, mul_zero]
  rw [h1, h2, add_zero]

/-- Dual code membership criterion for a flat/subset indicator in terms of `rmGenMatrix`
column sums. -/
theorem mem_euclideanDual_reedMullerCode_iff_sum_col_eq_zero (r m : ℕ)
    (R : Finset (Fin m → ZMod 2)) :
    TauCeti.flatIndicator (ZMod 2) (R : Set (Fin m → ZMod 2)) ∈
        Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) ↔
      ∑ x ∈ R, (rmGenMatrix r m).col x = 0 := by
  rw [← ((TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp (isGeneratorMatrix_rmGenMatrix r m)),
    Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
  constructor
  · intro h
    ext S
    have hS := h (Set.mem_range_self S)
    rw [rmGenMatrix_row, dotProduct_flatIndicator_finset] at hS
    simpa [Finset.sum_apply] using hS
  · intro hsum f hf
    rcases hf with ⟨S, hSf⟩
    rw [← hSf, rmGenMatrix_row, dotProduct_flatIndicator_finset]
    have hS : (∑ x ∈ R, (rmGenMatrix r m).col x) S = 0 := congrFun hsum S
    simpa [Finset.sum_apply] using hS

/-- For `r + 1 ≤ m`, the Euclidean dual of `RM(r, m)` is `RM(m - r - 1, m)`. -/
theorem euclideanDual_reedMullerCode_binary {r m : ℕ} (hrm : r + 1 ≤ m) :
    Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) =
      TauCeti.reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  rw [TauCeti.euclideanDual_reedMullerCode, ZMod.card]
  congr 1
  omega

/-- For `r + 1 ≤ m`, the minimum Hamming distance of the dual code of `RM(r, m)` is
`2 ^ (r + 1)`. -/
theorem hammingMinDist_euclideanDual_reedMullerCode_binary {r m : ℕ} (hrm : r + 1 ≤ m) :
    Set.hammingMinDist
        (Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :
          Set ((Fin m → ZMod 2) → ZMod 2)) =
      2 ^ (r + 1) := by
  rw [euclideanDual_reedMullerCode_binary hrm,
    TauCeti.hammingMinDist_reedMullerCode_zmod_two (by omega)]
  congr 1
  omega

/-- Minimum-weight codewords of binary `RM(r, m)` (`r ≤ m`) are precisely the incidence vectors of
nonempty `(m - r)`-flats in `Fin m → ZMod 2`. -/
theorem minWeightCodewords_reedMullerCode_iff {r m : ℕ} (hrm : r ≤ m)
    (c : (Fin m → ZMod 2) → ZMod 2) :
    (c ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m ∧ hammingNorm c = 2 ^ (m - r)) ↔
      ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
          Module.finrank (ZMod 2) L.direction = m - r ∧
          c = TauCeti.flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) :=
  TauCeti.mem_reedMullerCode_and_hammingNorm_eq_iff hrm c

/-- Binary `RM(r, m)` (`r ≤ m`) is generated over `ZMod 2` by the incidence vectors of all
nonempty `(m - r)`-flats in `Fin m → ZMod 2`. -/
theorem reedMullerCode_eq_span_minWeightFlats {r m : ℕ} (hrm : r ≤ m) :
    TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m =
      Submodule.span (ZMod 2)
        {c : (Fin m → ZMod 2) → ZMod 2 |
          ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
            (L : Set (Fin m → ZMod 2)).Nonempty ∧
              Module.finrank (ZMod 2) L.direction = m - r ∧
              c = TauCeti.flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))} :=
  TauCeti.reedMullerCode_eq_span_flatIndicator hrm

end BinaryReedMuller

/-! ### 2. Majority voting, orthogonal 1S-MLD, Peterson–Weldon bound, and `d_min / 4` limit -/

section MajorityLogicAndBounds

/-- Majority vote among a finite family of binary votes `votes : β → ZMod 2`, breaking ties in
favor of `0`. -/
noncomputable def majorityBit {β : Type*} [Fintype β] (votes : β → ZMod 2) : ZMod 2 :=
  let _ := Classical.decEq β
  if Fintype.card β < 2 * (Finset.univ.filter fun b ↦ votes b = 1).card then 1 else 0

/-- Definitional formula for `majorityBit`. -/
lemma majorityBit_def {β : Type*} [Fintype β] (votes : β → ZMod 2) :
    majorityBit votes =
      let _ := Classical.decEq β
      if Fintype.card β < 2 * (Finset.univ.filter fun b ↦ votes b = 1).card then 1 else 0 :=
  (rfl)

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_filter_add_card_filter_not_univ {β : Type*} [Fintype β]
    (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card + (Finset.univ.filter fun b ↦ ¬ p b).card = Fintype.card β := by
  rw [← Finset.card_univ (α := β)]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ) p

/-- If strictly fewer than half of the votes differ from `a`, `majorityBit` returns `a`. -/
theorem majorityBit_eq_of_two_mul_card_ne_lt {β : Type*} [Fintype β] {votes : β → ZMod 2}
    {a : ZMod 2}
    (hlt : 2 * (Finset.univ.filter fun b ↦ votes b ≠ a).card < Fintype.card β) :
    majorityBit votes = a := by
  classical
  rw [majorityBit_def]
  have hpart : (Finset.univ.filter fun b ↦ votes b = 1).card +
      (Finset.univ.filter fun b ↦ votes b = 0).card = Fintype.card β := by
    have hcomp : (Finset.univ.filter fun b ↦ votes b ≠ 1) =
        Finset.univ.filter fun b ↦ votes b = 0 := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod_two_eq_zero_or_one (votes b) with hb | hb <;> simp [hb]
    rw [← hcomp]
    exact card_filter_add_card_filter_not_univ (fun b ↦ votes b = 1)
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  · have hfilt : (Finset.univ.filter fun b ↦ votes b = 1) =
        Finset.univ.filter fun b ↦ votes b ≠ 0 := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod_two_eq_zero_or_one (votes b) with hb | hb <;> simp [hb]
    have hle_filt : 2 * (Finset.univ.filter fun b ↦ votes b = 1).card ≤ Fintype.card β := by
      rw [hfilt]; omega
    exact ite_eq_right_iff.mpr fun hgt ↦ False.elim (by omega)
  · have hfilt : (Finset.univ.filter fun b ↦ votes b = 0) =
        Finset.univ.filter fun b ↦ votes b ≠ 1 := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod_two_eq_zero_or_one (votes b) with hb | hb <;> simp [hb]
    rw [← hfilt] at hlt
    exact ite_eq_left_iff.mpr fun hle ↦ False.elim (by omega)

/-- On a tie (`2 * #{b | votes b = 1} ≤ Fintype.card β`), `majorityBit` returns `0`. -/
theorem majorityBit_eq_zero_of_two_mul_card_one_le {β : Type*} [Fintype β] {votes : β → ZMod 2}
    (hle : 2 * (Finset.univ.filter fun b ↦ votes b = 1).card ≤ Fintype.card β) :
    majorityBit votes = 0 := by
  classical
  rw [majorityBit_def]
  exact ite_eq_right_iff.mpr fun hgt ↦ False.elim (by omega)

/-- If at least `Fintype.card β / 2` votes equal `0`, `majorityBit` returns `0`. -/
theorem majorityBit_eq_zero_of_two_mul_card_one_lt_or_eq {β : Type*} [Fintype β]
    {votes : β → ZMod 2}
    (hle : 2 * (Finset.univ.filter fun b ↦ votes b ≠ 0).card ≤ Fintype.card β) :
    majorityBit votes = 0 := by
  refine majorityBit_eq_zero_of_two_mul_card_one_le ?_
  have hfilt : (Finset.univ.filter fun b ↦ votes b = 1) =
      Finset.univ.filter fun b ↦ votes b ≠ 0 := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_eq_zero_or_one (votes b) with hb | hb <;> simp [hb]
  have hcard : (Finset.univ.filter fun b ↦ votes b = 1).card =
      (Finset.univ.filter fun b ↦ votes b ≠ 0).card := by
    rw [hfilt]
  omega

/-- Majority vote over the coordinate sums `∑ i ∈ R b, y i` of a family of recovery sets `R`. -/
noncomputable def oneStepMLDSymbol {ι β : Type*} [Fintype β] (R : β → Finset ι)
    (y : ι → ZMod 2) : ZMod 2 :=
  majorityBit fun b ↦ ∑ i ∈ R b, y i

/-- Definitional formula for `oneStepMLDSymbol`. -/
lemma oneStepMLDSymbol_def {ι β : Type*} [Fintype β] (R : β → Finset ι) (y : ι → ZMod 2) :
    oneStepMLDSymbol R y = majorityBit fun b ↦ ∑ i ∈ R b, y i := (rfl)

/-- Evaluation of `oneStepMLDSymbol`. -/
@[simp, grind =]
lemma oneStepMLDSymbol_apply {ι β : Type*} [Fintype β] (R : β → Finset ι) (y : ι → ZMod 2) :
    oneStepMLDSymbol R y = majorityBit fun b ↦ ∑ i ∈ R b, y i := (rfl)

/-- Correctness of `oneStepMLDSymbol` when strictly fewer than half of the votes are corrupted
in parity (`∑ i ∈ R b, (y i - x i) ≠ 0`). -/
theorem oneStepMLDSymbol_eq_of_two_mul_corrupted_lt {κ ι β : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype β] {G : Matrix κ ι (ZMod 2)} {a : κ → ZMod 2} {j : κ} {R : β → Finset ι}
    {y : ι → ZMod 2} (hR : ∀ b, ∑ i ∈ R b, G.col i = Pi.single j 1)
    (hlt : 2 * (Finset.univ.filter fun b ↦ ∑ i ∈ R b, (y i - (a ᵥ* G) i) ≠ 0).card <
      Fintype.card β) :
    oneStepMLDSymbol R y = a j := by
  classical
  rw [oneStepMLDSymbol_def]
  refine majorityBit_eq_of_two_mul_card_ne_lt ?_
  have heq : (Finset.univ.filter fun b ↦ (∑ i ∈ R b, y i) ≠ a j) =
      Finset.univ.filter fun b ↦ ∑ i ∈ R b, (y i - (a ᵥ* G) i) ≠ 0 := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_x : ∑ i ∈ R b, (a ᵥ* G) i = a j := by
      have hdot : ∑ i ∈ R b, (a ᵥ* G) i = a ⬝ᵥ ∑ i ∈ R b, G.col i := by
        simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.col_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hdot, hR b, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hdiff : (∑ i ∈ R b, y i) - a j = ∑ i ∈ R b, (y i - (a ᵥ* G) i) := by
      rw [← hsum_x, Finset.sum_sub_distrib]
    rw [← sub_ne_zero, hdiff]
  have hcard : (Finset.univ.filter fun b ↦ (∑ i ∈ R b, y i) ≠ a j).card =
      (Finset.univ.filter fun b ↦ ∑ i ∈ R b, (y i - (a ᵥ* G) i) ≠ 0).card := by
    rw [heq]
  omega

/-- Correctness of `oneStepMLDSymbol` when strictly fewer than half of the sets `R b` intersect
the error support `{i | y i ≠ (a ᵥ* G) i}`. -/
theorem oneStepMLDSymbol_eq_of_two_mul_hit_lt {κ ι β : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype β] {G : Matrix κ ι (ZMod 2)} {a : κ → ZMod 2} {j : κ} {R : β → Finset ι}
    {y : ι → ZMod 2} (hR : ∀ b, ∑ i ∈ R b, G.col i = Pi.single j 1)
    (hlt : 2 * (Finset.univ.filter fun b ↦ ∃ i ∈ R b, y i ≠ (a ᵥ* G) i).card <
      Fintype.card β) :
    oneStepMLDSymbol R y = a j := by
  classical
  refine oneStepMLDSymbol_eq_of_two_mul_corrupted_lt hR (lt_of_le_of_lt ?_ hlt)
  refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun b hb ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  by_contra hnone
  push Not at hnone
  exact hb (Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.mpr (hnone i hi))

/-- A family of `J` dual codewords `h : Fin J → Submodule.euclideanDual C` is *orthogonal on
coordinate `i₀`* if every check has `(h k).1 i₀ = 1` and the remaining supports
`(supp (h k)) \ {i₀}` are pairwise disjoint. -/
noncomputable def IsOrthogonalCheckFamily {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (i₀ : ι) {J : ℕ}
    (h : Fin J → Submodule.euclideanDual C) : Prop :=
  let _ := Classical.decEq ι
  (∀ k, (h k).1 i₀ = 1) ∧
    Pairwise fun k₁ k₂ ↦
      Disjoint ((Finset.univ.filter fun i ↦ (h k₁).1 i ≠ 0).erase i₀)
        ((Finset.univ.filter fun i ↦ (h k₂).1 i ≠ 0).erase i₀)

/-- Definitional unfolding of `IsOrthogonalCheckFamily`. -/
lemma isOrthogonalCheckFamily_def {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) (i₀ : ι) {J : ℕ}
    (h : Fin J → Submodule.euclideanDual C) :
    IsOrthogonalCheckFamily C i₀ h =
      (let _ := Classical.decEq ι
       (∀ k, (h k).1 i₀ = 1) ∧
         Pairwise fun k₁ k₂ ↦
           Disjoint ((Finset.univ.filter fun i ↦ (h k₁).1 i ≠ 0).erase i₀)
             ((Finset.univ.filter fun i ↦ (h k₂).1 i ≠ 0).erase i₀)) := (rfl)

/-- Characterization of `IsOrthogonalCheckFamily` for any `[DecidableEq ι]`. -/
@[simp, grind =]
lemma isOrthogonalCheckFamily_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {i₀ : ι} {J : ℕ}
    {h : Fin J → Submodule.euclideanDual C} :
    IsOrthogonalCheckFamily C i₀ h ↔
      (∀ k, (h k).1 i₀ = 1) ∧
        Pairwise fun k₁ k₂ ↦
          Disjoint ((Finset.univ.filter fun i ↦ (h k₁).1 i ≠ 0).erase i₀)
            ((Finset.univ.filter fun i ↦ (h k₂).1 i ≠ 0).erase i₀) := by
  rw [isOrthogonalCheckFamily_def]; congr!

/-- Orthogonal 1S-MLD estimate for coordinate `x i₀` formed from the singleton `{i₀}` and the
`J` punctured dual check supports `(supp (h k)) \ {i₀}`. -/
noncomputable def orthogonalMLDBit {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} (i₀ : ι) {J : ℕ}
    (h : Fin J → Submodule.euclideanDual C) (y : ι → ZMod 2) : ZMod 2 :=
  let _ := Classical.decEq ι
  let Rall : Fin (J + 1) → Finset ι :=
    Fin.cons {i₀} fun k ↦ (Finset.univ.filter fun i ↦ (h k).1 i ≠ 0).erase i₀
  oneStepMLDSymbol Rall y

/-- Definitional formula for `orthogonalMLDBit`. -/
lemma orthogonalMLDBit_def {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} (i₀ : ι) {J : ℕ}
    (h : Fin J → Submodule.euclideanDual C) (y : ι → ZMod 2) :
    orthogonalMLDBit i₀ h y =
      (let _ := Classical.decEq ι
       let Rall : Fin (J + 1) → Finset ι :=
         Fin.cons {i₀} fun k ↦ (Finset.univ.filter fun i ↦ (h k).1 i ≠ 0).erase i₀
       oneStepMLDSymbol Rall y) := (rfl)

private lemma sum_erase_eq_coord_of_mem_euclideanDual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {i₀ : ι} (h : Submodule.euclideanDual C)
    (hi₀ : h.1 i₀ = 1) {x : ι → ZMod 2} (hx : x ∈ C) :
    ∑ i ∈ (Finset.univ.filter fun i ↦ h.1 i ≠ 0).erase i₀, x i = x i₀ := by
  have hdot : x ⬝ᵥ h.1 = 0 := (Submodule.mem_euclideanDual.mp h.2) x hx
  have hsupp : x ⬝ᵥ h.1 = ∑ i ∈ Finset.univ.filter (fun i ↦ h.1 i ≠ 0), x i := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ h.1 i ≠ 0)]
    have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ h.1 i ≠ 0), x i * h.1 i) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ h.1 i ≠ 0), x i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : h.1 i ≠ 0 := (Finset.mem_filter.mp hi).2
      rcases zmod_two_eq_zero_or_one (h.1 i) with h0 | h1
      · exact False.elim (hi0 h0)
      · rw [h1, mul_one]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ h.1 i ≠ 0), x i * h.1 i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : h.1 i = 0 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
      rw [hi0, mul_zero]
    rw [h1, h2, add_zero]
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i ↦ h.1 i ≠ 0) := by
    simp [hi₀]
  rw [hsupp, ← Finset.add_sum_erase _ x hi₀_mem] at hdot
  have hchar : x i₀ + x i₀ = 0 := by
    rcases zmod_two_eq_zero_or_one (x i₀) with hx0 | hx0 <;> rw [hx0] <;> decide
  calc ∑ i ∈ (Finset.univ.filter fun i ↦ h.1 i ≠ 0).erase i₀, x i
      = 0 + ∑ i ∈ (Finset.univ.filter fun i ↦ h.1 i ≠ 0).erase i₀, x i := (zero_add _).symm
    _ = (x i₀ + x i₀) + ∑ i ∈ (Finset.univ.filter fun i ↦ h.1 i ≠ 0).erase i₀, x i := by
        rw [hchar]
    _ = x i₀ + (x i₀ + ∑ i ∈ (Finset.univ.filter fun i ↦ h.1 i ≠ 0).erase i₀, x i) :=
        add_assoc _ _ _
    _ = x i₀ := by rw [hdot, add_zero]

/-- **Sufficiency for orthogonal 1S-MLD**: if `h : Fin J → C⊥` is an orthogonal check family on
`i₀` and `2 * t ≤ J`, then `orthogonalMLDBit i₀ h` recovers `x i₀` for every codeword `x ∈ C` and
every received word `y` at Hamming distance at most `t` from `x`. -/
theorem orthogonalMLDBit_eq_of_two_mul_le {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {i₀ : ι} {J t : ℕ}
    {h : Fin J → Submodule.euclideanDual C} (horth : IsOrthogonalCheckFamily C i₀ h)
    (ht : 2 * t ≤ J) {x y : ι → ZMod 2} (hx : x ∈ C) (hdist : hammingDist y x ≤ t) :
    orthogonalMLDBit i₀ h y = x i₀ := by
  classical
  let R : Fin (J + 1) → Finset ι :=
    Fin.cons {i₀} fun k ↦ (Finset.univ.filter fun i ↦ (h k).1 i ≠ 0).erase i₀
  have hR_disj : Pairwise fun a b ↦ Disjoint (R a) (R b) := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨ka, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨kb, rfl⟩
    · exact False.elim (hab rfl)
    · simp [R]
    · simp [R]
    · have hk : ka ≠ kb := fun heq ↦ hab (congrArg Fin.succ heq)
      exact (isOrthogonalCheckFamily_iff.mp horth).2 hk
  have hvotes : ∀ a, ∑ i ∈ R a, y i = x i₀ + ∑ i ∈ R a, (y i - x i) := by
    intro a
    have hx_sum : ∑ i ∈ R a, x i = x i₀ := by
      refine Fin.cases (by simp [R]) (fun k ↦ ?_) a
      exact sum_erase_eq_coord_of_mem_euclideanDual (h k)
        ((isOrthogonalCheckFamily_iff.mp horth).1 k) hx
    calc ∑ i ∈ R a, y i = ∑ i ∈ R a, (x i + (y i - x i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = (∑ i ∈ R a, x i) + ∑ i ∈ R a, (y i - x i) := Finset.sum_add_distrib
      _ = x i₀ + ∑ i ∈ R a, (y i - x i) := by rw [hx_sum]
  let corr := Finset.univ.filter fun a : Fin (J + 1) ↦ ∑ i ∈ R a, (y i - x i) ≠ 0
  let err := Finset.univ.filter fun i : ι ↦ y i ≠ x i
  have hcorr_le : corr.card ≤ err.card := by
    have hex : ∀ a ∈ corr, ∃ i ∈ err, i ∈ R a := by
      intro a ha
      have hne : ∑ i ∈ R a, (y i - x i) ≠ 0 := (Finset.mem_filter.mp ha).2
      by_contra hnone
      push Not at hnone
      refine hne (Finset.sum_eq_zero fun i hi ↦ ?_)
      have : i ∉ err := fun hmem ↦ hnone i hmem hi
      have hxy : y i = x i := by simpa [err] using this
      rw [hxy, sub_self]
    choose f hf_err hf_R using hex
    have hinj : ∀ a₁ ∈ corr, ∀ a₂ ∈ corr, ∀ h₁ h₂, f a₁ h₁ = f a₂ h₂ → a₁ = a₂ := by
      intro a₁ _ a₂ _ h₁ h₂ heq
      by_contra hne
      exact Finset.disjoint_left.mp (hR_disj hne) (hf_R a₁ h₁) (heq ▸ hf_R a₂ h₂)
    calc corr.card = (corr.attach).card := Finset.card_attach.symm
      _ ≤ err.card := Finset.card_le_card_of_injOn (fun a ↦ f a.1 a.2)
          (fun a _ ↦ hf_err a.1 a.2)
          (fun a₁ _ a₂ _ h12 ↦ Subtype.ext (hinj a₁.1 a₁.2 a₂.1 a₂.2 a₁.2 a₂.2 h12))
  have herr_eq : err.card = hammingDist y x := by
    simp [err, hammingDist]
  rw [orthogonalMLDBit_def]
  have hsub : oneStepMLDSymbol R y = x i₀ := by
    rw [oneStepMLDSymbol_def]
    refine majorityBit_eq_of_two_mul_card_ne_lt ?_
    have hfilt_eq : (Finset.univ.filter fun a : Fin (J + 1) ↦ (∑ i ∈ R a, y i) ≠ x i₀) = corr := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, corr, hvotes a]
      rw [add_ne_left]
    rw [hfilt_eq, Fintype.card_fin]
    omega
  convert hsub

/-- **Theorem 2 (Peterson–Weldon Theorem 10.2)**: for an orthogonal check family
`h : Fin J → C⊥` on coordinate `i₀` of a binary linear code `C` whose dual minimum distance
satisfies `2 ≤ d⊥`, any number of errors `t` corrected by `orthogonalMLDBit i₀ h` satisfies
`2 * t * (d⊥ - 1) ≤ n - 1` (and `(t : ℝ) ≤ (n - 1) / (2 * (d⊥ - 1))`). -/
theorem peterson_weldon_orthogonal_1smld_bound {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {i₀ : ι} {J t : ℕ}
    {h : Fin J → Submodule.euclideanDual C} (horth : IsOrthogonalCheckFamily C i₀ h)
    (hdperp : 2 ≤ Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → ZMod 2)))
    (hcorrect : ∀ x ∈ C, ∀ y : ι → ZMod 2,
      hammingDist y x ≤ t → orthogonalMLDBit i₀ h y = x i₀) :
    2 * t * (Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → ZMod 2)) - 1) ≤
        Fintype.card ι - 1 ∧
      (t : ℝ) ≤ ((Fintype.card ι : ℝ) - 1) /
        (2 * ((Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → ZMod 2)) : ℝ) - 1)) := by
  classical
  set d_perp := Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → ZMod 2))
  have hex_x : ∃ x ∈ C, x i₀ = 1 := by
    by_contra hnone
    push Not at hnone
    have hsingle : (Pi.single i₀ (1 : ZMod 2) : ι → ZMod 2) ∈ Submodule.euclideanDual C := by
      rw [Submodule.mem_euclideanDual]
      intro x hx
      rw [dotProduct, Finset.sum_eq_single i₀]
      · simp only [Pi.single_eq_same, mul_one]
        rcases zmod_two_eq_zero_or_one (x i₀) with h0 | h1
        · exact h0
        · exact False.elim (hnone x hx h1)
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
    have hnorm : hammingNorm (Pi.single i₀ (1 : ZMod 2) : ι → ZMod 2) = 1 := by
      rw [hammingNorm]
      have hf : (Finset.univ.filter fun i : ι ↦
          (Pi.single i₀ (1 : ZMod 2) : ι → ZMod 2) i ≠ 0) = {i₀} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hEq : i = i₀ <;> simp [hEq]
      rw [hf, Finset.card_singleton]
    have hle : d_perp ≤ 1 := by
      rw [← hnorm]
      exact Set.hammingMinDist_le_hammingNorm (Submodule.euclideanDual C).zero_mem hsingle
        (fun h0 ↦ by have := congrFun h0 i₀; simp at this)
    omega
  obtain ⟨x, hxC, hxi₀⟩ := hex_x
  have horth' := isOrthogonalCheckFamily_iff.mp horth
  let R : Fin J → Finset ι := fun k ↦ (Finset.univ.filter fun i ↦ (h k).1 i ≠ 0).erase i₀
  let Rall : Fin (J + 1) → Finset ι := Fin.cons {i₀} R
  have hR_card : ∀ k, d_perp - 1 ≤ (R k).card := by
    intro k
    have hk0 : (h k).1 ≠ 0 := fun hz ↦ by
      have := congrFun hz i₀
      rw [horth'.1 k] at this
      exact one_ne_zero this
    have hk_norm : d_perp ≤ hammingNorm (h k).1 :=
      Set.hammingMinDist_le_hammingNorm (Submodule.euclideanDual C).zero_mem (h k).2 hk0
    have hi₀_mem : i₀ ∈ Finset.univ.filter fun i ↦ (h k).1 i ≠ 0 := by
      simp [horth'.1 k]
    have hcard_eq : (R k).card + 1 = hammingNorm (h k).1 := by
      rw [hammingNorm]
      exact Finset.card_erase_add_one hi₀_mem
    omega
  have hJ_bound : J * (d_perp - 1) ≤ Fintype.card ι - 1 := by
    have hsub : Finset.univ.biUnion R ⊆ Finset.univ.erase i₀ := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨k, _, hik⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hik).1, Finset.mem_univ i⟩
    have hcard_union : (Finset.univ.biUnion R).card = ∑ k : Fin J, (R k).card :=
      Finset.card_biUnion fun k₁ _ k₂ _ hk ↦ horth'.2 hk
    have hcard_erase : (Finset.univ.erase i₀ : Finset ι).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    have hsum_le : ∑ k : Fin J, (d_perp - 1) ≤ ∑ k : Fin J, (R k).card :=
      Finset.sum_le_sum fun k _ ↦ hR_card k
    have hconst : ∑ _k : Fin J, (d_perp - 1) = J * (d_perp - 1) := by simp
    have hle_union := Finset.card_le_card hsub
    omega
  have htwo_t_le_J : 2 * t ≤ J := by
    by_contra hgt
    push Not at hgt
    have hle_R_nonempty : ∀ k, (R k).Nonempty := fun k ↦ by
      have hk := hR_card k
      exact Finset.card_pos.mp (by omega)
    choose rep hrep using hle_R_nonempty
    rcases Nat.even_or_odd J with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_J : J = 2 * m := by omega
      have hm_succ_le_t : m + 1 ≤ t := by omega
      have hm_le_J : m ≤ J := by omega
      let S_err : Finset (Fin J) := Finset.univ.filter fun k : Fin J ↦ (k : ℕ) < m
      have hS_err_card : S_err.card = m := by
        have hbij : S_err = Finset.univ.image (Fin.castLE hm_le_J) := by
          ext k; simp only [S_err, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
        rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hm_le_J),
          Finset.card_univ, Fintype.card_fin]
      let E : Finset ι := insert i₀ (S_err.image rep)
      have hrep_inj : Function.Injective rep := by
        intro k₁ k₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (horth'.2 hne) (hrep k₁) (heq ▸ hrep k₂)
      have hi₀_notMem : i₀ ∉ S_err.image rep := by
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨k, _, heq⟩
        have hkmem := hrep k
        rw [heq] at hkmem
        exact (Finset.mem_erase.mp hkmem).1 rfl
      have hE_card : E.card = m + 1 := by
        rw [Finset.card_insert_of_notMem hi₀_notMem, Finset.card_image_of_injective _ hrep_inj,
          hS_err_card]
      let y : ι → ZMod 2 := fun i ↦ if i ∈ E then x i + 1 else x i
      have hdist : hammingDist y x ≤ t := by
        have hfilt : (Finset.univ.filter fun i ↦ y i ≠ x i) = E := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
          by_cases hi : i ∈ E <;> simp [hi]
        rw [hammingDist, hfilt, hE_card]
        exact hm_succ_le_t
      have hdec := hcorrect x hxC y hdist
      rw [hxi₀] at hdec
      have hvotes_le : (Finset.univ.filter fun a : Fin (J + 1) ↦
          ∑ i ∈ Rall a, y i = 1).card ≤ m := by
        have hsub : (Finset.univ.filter fun a : Fin (J + 1) ↦ ∑ i ∈ Rall a, y i = 1) ⊆
            (Finset.univ.filter fun k : Fin J ↦ ¬ (k : ℕ) < m).map
              ⟨Fin.succ, Fin.succ_injective _⟩ := by
          intro a ha
          have ha1 : ∑ i ∈ Rall a, y i = 1 := (Finset.mem_filter.mp ha).2
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨k, rfl⟩
          · exfalso
            have hi₀E : i₀ ∈ E := Finset.mem_insert_self _ _
            simp only [Rall, Fin.cons_zero, Finset.sum_singleton, y,
              ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hi₀E)), hxi₀] at ha1
            exact (by decide : (1 : ZMod 2) + 1 ≠ 1) ha1
          · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
            intro hk_lt
            have hkx : ∑ i ∈ R k, x i = 1 := by
              rw [← hxi₀]
              exact sum_erase_eq_coord_of_mem_euclideanDual (h k) (horth'.1 k) hxC
            have hk_mem : k ∈ S_err := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_lt⟩
            have hinter : R k ∩ E = {rep k} := by
              ext i
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image,
                Finset.mem_singleton, E]
              constructor
              · rintro ⟨hiRk, rfl | ⟨k', hk', rfl⟩⟩
                · exact False.elim ((Finset.mem_erase.mp hiRk).1 rfl)
                · by_cases hk_eq : k' = k
                  · subst hk_eq; rfl
                  · exact False.elim (Finset.disjoint_left.mp (horth'.2 hk_eq) (hrep k') hiRk)
              · rintro rfl
                exact ⟨hrep k, Or.inr ⟨k, hk_mem, rfl⟩⟩
            have hsum_y : ∑ i ∈ R k, y i = (∑ i ∈ R k, x i) + 1 := by
              have hdecomp : ∀ i ∈ R k, y i = x i + if i = rep k then 1 else 0 := by
                intro i hi
                by_cases hieq : i = rep k
                · subst hieq
                  have hiE : rep k ∈ E := Finset.mem_insert_of_mem
                    (Finset.mem_image_of_mem rep hk_mem)
                  simp [y, hiE]
                · have hiE : i ∉ E := by
                    intro hmem
                    have := Finset.mem_inter.mpr ⟨hi, hmem⟩
                    rw [hinter, Finset.mem_singleton] at this
                    exact hieq this
                  simp [y, hiE, hieq]
              rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib,
                Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hrep k))]
            have hk' : ∑ i ∈ R k, y i = 1 := by simpa [Rall] using ha1
            rw [hsum_y, hkx] at hk'
            exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hk'
        have hnot_card : (Finset.univ.filter fun k : Fin J ↦ ¬ (k : ℕ) < m).card = J - m := by
          have hsum := card_filter_add_card_filter_not_univ (fun k : Fin J ↦ (k : ℕ) < m)
          have hlt_card : (Finset.univ.filter fun k : Fin J ↦ (k : ℕ) < m).card = m := hS_err_card
          rw [hlt_card, Fintype.card_fin] at hsum
          omega
        calc (Finset.univ.filter fun a : Fin (J + 1) ↦ ∑ i ∈ Rall a, y i = 1).card
            ≤ ((Finset.univ.filter fun k : Fin J ↦ ¬ (k : ℕ) < m).map
                ⟨Fin.succ, Fin.succ_injective _⟩).card := Finset.card_le_card hsub
          _ = J - m := by rw [Finset.card_map, hnot_card]
          _ = m := by omega
      have hzero : orthogonalMLDBit i₀ h y = 0 := by
        rw [orthogonalMLDBit_def]
        have hmaj : oneStepMLDSymbol Rall y = 0 := by
          rw [oneStepMLDSymbol_def]
          refine majorityBit_eq_zero_of_two_mul_card_one_le ?_
          rw [Fintype.card_fin]
          change 2 * (Finset.univ.filter fun a : Fin (J + 1) ↦ ∑ i ∈ Rall a, y i = 1).card ≤ J + 1
          omega
        convert hmaj
      rw [hdec] at hzero
      exact one_ne_zero hzero
    · have hm_le_t : m + 1 ≤ t := by omega
      have hm_le_J : m + 1 ≤ J := by omega
      let S_err : Finset (Fin J) := Finset.univ.filter fun k : Fin J ↦ (k : ℕ) < m + 1
      have hS_err_card : S_err.card = m + 1 := by
        have hbij : S_err = Finset.univ.image (Fin.castLE hm_le_J) := by
          ext k; simp only [S_err, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
        rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hm_le_J),
          Finset.card_univ, Fintype.card_fin]
      let E : Finset ι := S_err.image rep
      have hrep_inj : Function.Injective rep := by
        intro k₁ k₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (horth'.2 hne) (hrep k₁) (heq ▸ hrep k₂)
      have hE_card : E.card = m + 1 := by
        rw [Finset.card_image_of_injective _ hrep_inj, hS_err_card]
      let y : ι → ZMod 2 := fun i ↦ if i ∈ E then x i + 1 else x i
      have hdist : hammingDist y x ≤ t := by
        have hfilt : (Finset.univ.filter fun i ↦ y i ≠ x i) = E := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
          by_cases hi : i ∈ E <;> simp [hi]
        rw [hammingDist, hfilt, hE_card]
        exact hm_le_t
      have hdec := hcorrect x hxC y hdist
      rw [hxi₀] at hdec
      have hvotes_le : (Finset.univ.filter fun a : Fin (J + 1) ↦
          ∑ i ∈ Rall a, y i = 1).card ≤ m + 1 := by
        have hsub : (Finset.univ.filter fun a : Fin (J + 1) ↦ ∑ i ∈ Rall a, y i = 1) ⊆
            insert (0 : Fin (J + 1))
              ((Finset.univ.filter fun k : Fin J ↦ ¬ (k : ℕ) < m + 1).map
                ⟨Fin.succ, Fin.succ_injective _⟩) := by
          intro a ha
          have ha1 : ∑ i ∈ Rall a, y i = 1 := (Finset.mem_filter.mp ha).2
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨k, rfl⟩
          · simp
          · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, Function.Embedding.coeFn_mk, Fin.succ_ne_zero, Fin.succ_inj,
              exists_eq_right, false_or]
            intro hk_lt
            have hkx : ∑ i ∈ R k, x i = 1 := by
              rw [← hxi₀]
              exact sum_erase_eq_coord_of_mem_euclideanDual (h k) (horth'.1 k) hxC
            have hk_mem : k ∈ S_err := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_lt⟩
            have hinter : R k ∩ E = {rep k} := by
              ext i
              simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton, E]
              constructor
              · rintro ⟨hiRk, ⟨k', hk', rfl⟩⟩
                by_cases hk_eq : k' = k
                · subst hk_eq; rfl
                · exact False.elim (Finset.disjoint_left.mp (horth'.2 hk_eq) (hrep k') hiRk)
              · rintro rfl
                exact ⟨hrep k, k, hk_mem, rfl⟩
            have hsum_y : ∑ i ∈ R k, y i = (∑ i ∈ R k, x i) + 1 := by
              have hdecomp : ∀ i ∈ R k, y i = x i + if i = rep k then 1 else 0 := by
                intro i hi
                by_cases hieq : i = rep k
                · subst hieq
                  have hiE : rep k ∈ E := Finset.mem_image_of_mem rep hk_mem
                  simp [y, hiE]
                · have hiE : i ∉ E := by
                    intro hmem
                    have := Finset.mem_inter.mpr ⟨hi, hmem⟩
                    rw [hinter, Finset.mem_singleton] at this
                    exact hieq this
                  simp [y, hiE, hieq]
              rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib,
                Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (hrep k))]
            have hk' : ∑ i ∈ R k, y i = 1 := by simpa [Rall] using ha1
            rw [hsum_y, hkx] at hk'
            exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hk'
        have hnot_card : (Finset.univ.filter fun k : Fin J ↦ ¬ (k : ℕ) < m + 1).card =
            J - (m + 1) := by
          have hsum := card_filter_add_card_filter_not_univ (fun k : Fin J ↦ (k : ℕ) < m + 1)
          have hlt_card : (Finset.univ.filter fun k : Fin J ↦ (k : ℕ) < m + 1).card = m + 1 :=
            hS_err_card
          rw [hlt_card, Fintype.card_fin] at hsum
          omega
        calc (Finset.univ.filter fun a : Fin (J + 1) ↦ ∑ i ∈ Rall a, y i = 1).card
            ≤ (insert (0 : Fin (J + 1))
                ((Finset.univ.filter fun k : Fin J ↦ ¬ (k : ℕ) < m + 1).map
                  ⟨Fin.succ, Fin.succ_injective _⟩)).card := Finset.card_le_card hsub
          _ ≤ ((Finset.univ.filter fun k : Fin J ↦ ¬ (k : ℕ) < m + 1).map
                ⟨Fin.succ, Fin.succ_injective _⟩).card + 1 := Finset.card_insert_le _ _
          _ = J - (m + 1) + 1 := by rw [Finset.card_map, hnot_card]
          _ = m + 1 := by omega
      have hzero : orthogonalMLDBit i₀ h y = 0 := by
        rw [orthogonalMLDBit_def]
        have hmaj : oneStepMLDSymbol Rall y = 0 := by
          rw [oneStepMLDSymbol_def]
          refine majorityBit_eq_zero_of_two_mul_card_one_le ?_
          rw [Fintype.card_fin]
          change 2 * (Finset.univ.filter fun a : Fin (J + 1) ↦ ∑ i ∈ Rall a, y i = 1).card ≤ J + 1
          omega
        convert hmaj
      rw [hdec] at hzero
      exact one_ne_zero hzero
  have hnat : 2 * t * (d_perp - 1) ≤ Fintype.card ι - 1 := by
    calc 2 * t * (d_perp - 1) ≤ J * (d_perp - 1) := Nat.mul_le_mul_right _ htwo_t_le_J
      _ ≤ Fintype.card ι - 1 := hJ_bound
  refine ⟨hnat, ?_⟩
  have hn_pos : 1 ≤ Fintype.card ι := by
    have := Fintype.card_pos_iff.mpr ⟨i₀⟩
    omega
  have hden_pos : (0 : ℝ) < 2 * ((d_perp : ℝ) - 1) := by
    have hd : (2 : ℝ) ≤ (d_perp : ℝ) := by exact_mod_cast hdperp
    linarith
  rw [le_div_iff₀ hden_pos]
  have hreal : ((2 * t * (d_perp - 1) : ℕ) : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hsub_d : ((d_perp - 1 : ℕ) : ℝ) = (d_perp : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsub_n : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hsub_d, hsub_n] at hreal
  linarith

/-- Specialization of Peterson–Weldon Theorem 10.2 to binary Reed–Muller codes `RM(r, m)`
with `r + 1 ≤ m`. -/
theorem rm_exact_1smld_bound {r m : ℕ} (hrm : r + 1 ≤ m) {i₀ : Fin m → ZMod 2} {J t : ℕ}
    {h : Fin J → Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)}
    (horth : IsOrthogonalCheckFamily (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) i₀ h)
    (hcorrect : ∀ x ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m,
      ∀ y : (Fin m → ZMod 2) → ZMod 2, hammingDist y x ≤ t → orthogonalMLDBit i₀ h y = x i₀) :
    2 * t * (2 ^ (r + 1) - 1) ≤ 2 ^ m - 1 ∧
      (t : ℝ) ≤ ((2 ^ m : ℝ) - 1) / (2 * ((2 ^ (r + 1) : ℝ) - 1)) := by
  have hdperp_eq := hammingMinDist_euclideanDual_reedMullerCode_binary hrm
  have hdperp : 2 ≤ Set.hammingMinDist
      (Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :
        Set ((Fin m → ZMod 2) → ZMod 2)) := by
    rw [hdperp_eq]
    have hpow : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hpow
  have hres := peterson_weldon_orthogonal_1smld_bound horth hdperp hcorrect
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  rw [hdperp_eq, hcard] at hres
  simpa using hres

private lemma rm_exact_1smld_constraint {r m : ℕ} (hrm : r + 1 ≤ m) {t : ℝ}
    (ht : t ≤ ((2 ^ m : ℝ) - 1) / (2 * ((2 ^ (r + 1) : ℝ) - 1))) :
    t - (2 ^ (m - r) : ℝ) / 4 ≤
      ((2 : ℝ) ^ ((m : ℤ) - r - 2) - 1 / 2) / ((2 ^ (r + 1) : ℝ) - 1) := by
  have hr1_ge : (2 : ℝ) ≤ (2 ^ (r + 1) : ℝ) := by
    have : 2 ≤ 2 ^ (r + 1) := by simpa using Nat.pow_le_pow_right (by omega) (Nat.succ_pos r)
    exact_mod_cast this
  have hden : (0 : ℝ) < (2 ^ (r + 1) : ℝ) - 1 := by linarith
  have hpow_m : (2 ^ m : ℝ) = (2 ^ (m - r) : ℝ) * (2 ^ r : ℝ) := by
    norm_cast
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_z : (2 : ℝ) ^ ((m : ℤ) - r - 2) = (2 ^ (m - r) : ℝ) / 4 := by
    have hz : (m : ℤ) - r - 2 = ((m - r : ℕ) : ℤ) - 2 := by omega
    rw [hz, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_num
  have h2r1 : (2 ^ (r + 1) : ℝ) = 2 * (2 ^ r : ℝ) := by ring
  have hid : ((2 ^ m : ℝ) - 1) / (2 * ((2 ^ (r + 1) : ℝ) - 1)) - (2 ^ (m - r) : ℝ) / 4 =
      ((2 : ℝ) ^ ((m : ℤ) - r - 2) - 1 / 2) / ((2 ^ (r + 1) : ℝ) - 1) := by
    rw [hpow_z, hpow_m]
    have hne : (2 ^ (r + 1) : ℝ) - 1 ≠ 0 := ne_of_gt hden
    field_simp
    rw [h2r1]
    ring
  linarith

/-- Parameter constraint in the proof of Proposition 1: for any orthogonal 1S-MLD
on `RM(r, m)` (`r + 1 ≤ m`) correcting `t` errors,
`t - 2 ^ (m - r) / 4 ≤ (2 ^ (m - r - 2 : ℤ) - 1 / 2) / (2 ^ (r + 1) - 1)`. -/
theorem rm_orthogonal_1smld_constraint {r m : ℕ} (hrm : r + 1 ≤ m) {i₀ : Fin m → ZMod 2}
    {J t : ℕ}
    {h : Fin J → Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)}
    (horth : IsOrthogonalCheckFamily (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) i₀ h)
    (hcorrect : ∀ x ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m,
      ∀ y : (Fin m → ZMod 2) → ZMod 2, hammingDist y x ≤ t → orthogonalMLDBit i₀ h y = x i₀) :
    (t : ℝ) - (2 ^ (m - r) : ℝ) / 4 ≤
      ((2 : ℝ) ^ ((m : ℤ) - r - 2) - 1 / 2) / ((2 ^ (r + 1) : ℝ) - 1) :=
  rm_exact_1smld_constraint hrm (rm_exact_1smld_bound hrm horth hcorrect).2

/-- **Proposition 1 (abstract bound form)**: any error-correction schedule
`t : ℕ → ℕ → ℝ` obeying the exact bound `t r m ≤ (2 ^ m - 1) / (2 * (2 ^ (r + 1) - 1))` for all
`r + 1 ≤ m` cannot guarantee `2 ^ (m - r) / 4 + δ` errors for any fixed `δ > 0`; and any
parameter-independent bound `t₀` satisfies `t₀ ≤ 2 ^ (m - r) / 4` for all `r + 1 ≤ m`. -/
theorem prop_MLD_limit_of_bound {t : ℕ → ℕ → ℝ}
    (hb : ∀ r m : ℕ, r + 1 ≤ m → t r m ≤ ((2 ^ m : ℝ) - 1) / (2 * ((2 ^ (r + 1) : ℝ) - 1))) :
    (¬ ∃ δ : ℝ, 0 < δ ∧ ∀ r m : ℕ, r + 1 ≤ m → (2 ^ (m - r) : ℝ) / 4 + δ ≤ t r m) ∧
      (∀ t₀ : ℝ, (∀ r m : ℕ, r + 1 ≤ m → t₀ ≤ t r m) →
        ∀ r m : ℕ, r + 1 ≤ m → t₀ ≤ (2 ^ (m - r) : ℝ) / 4) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, hge⟩
    have h1 := rm_exact_1smld_constraint (r := 0) (m := 1) (by omega) (hb 0 1 (by omega))
    have h2 := hge 0 1 (by omega)
    norm_num at h1 h2
    linarith
  · intro t₀ ht₀ r m hrm
    have h01 := hb r (r + 1) (by omega)
    have ht01 := ht₀ r (r + 1) (by omega)
    have hr1_ne : (2 : ℝ) ^ (r + 1) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (2 ^ (r + 1) : ℝ) := by
        exact_mod_cast (by simpa using Nat.pow_le_pow_right (by omega) (Nat.succ_pos r))
      linarith
    have hhalf : ((2 ^ (r + 1) : ℝ) - 1) / (2 * ((2 ^ (r + 1) : ℝ) - 1)) = 1 / 2 := by
      field_simp
    rw [hhalf] at h01
    have hle_half : t₀ ≤ 1 / 2 := le_trans ht01 h01
    have hpow_ge : (2 : ℝ) ≤ (2 ^ (m - r) : ℝ) := by
      have hnat : 2 ^ 1 ≤ 2 ^ (m - r) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast hnat
    linarith

/-- **Proposition 1 (orthogonal 1S-MLD family form)**: no family of orthogonal
1S-MLDs across all `RM(r, m)` (`r + 1 ≤ m`) can guarantee `2 ^ (m - r) / 4 + δ` errors for a
fixed `δ > 0`, and any uniform error threshold `t₀ : ℕ` valid for all `r + 1 ≤ m` satisfies
`t₀ = 0` (hence `(t₀ : ℝ) ≤ 2 ^ (m - r) / 4`). -/
theorem prop_MLD_limit_orthogonal_1smld {t : ℕ → ℕ → ℕ}
    {J : ℕ → ℕ → ℕ} {i₀ : ∀ _r m : ℕ, Fin m → ZMod 2}
    {h : ∀ r m : ℕ,
      Fin (J r m) → Submodule.euclideanDual (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)}
    (horth : ∀ r m : ℕ, r + 1 ≤ m →
      IsOrthogonalCheckFamily (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) (i₀ r m) (h r m))
    (hcorrect : ∀ r m : ℕ, r + 1 ≤ m →
      ∀ x ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m, ∀ y : (Fin m → ZMod 2) → ZMod 2,
        hammingDist y x ≤ t r m → orthogonalMLDBit (i₀ r m) (h r m) y = x (i₀ r m)) :
    (¬ ∃ δ : ℝ, 0 < δ ∧
        ∀ r m : ℕ, r + 1 ≤ m → (2 ^ (m - r) : ℝ) / 4 + δ ≤ (t r m : ℝ)) ∧
      (∀ t₀ : ℕ, (∀ r m : ℕ, r + 1 ≤ m → t₀ ≤ t r m) →
        ∀ r m : ℕ, r + 1 ≤ m → (t₀ : ℝ) ≤ (2 ^ (m - r) : ℝ) / 4) := by
  have hb : ∀ r m : ℕ, r + 1 ≤ m →
      (t r m : ℝ) ≤ ((2 ^ m : ℝ) - 1) / (2 * ((2 ^ (r + 1) : ℝ) - 1)) :=
    fun r m hrm ↦ (rm_exact_1smld_bound hrm (horth r m hrm) (hcorrect r m hrm)).2
  have hlim := prop_MLD_limit_of_bound hb
  refine ⟨hlim.1, fun t₀ ht₀ r m hrm ↦ ?_⟩
  exact hlim.2 (t₀ : ℝ) (fun r' m' hrm' ↦ by exact_mod_cast ht₀ r' m' hrm') r m hrm

/-- Because `RM(r, r + 1)` has minimum distance `2`, no decoder (orthogonal or overlapping) can
correct `1` error uniformly on `RM(r, r + 1)`. -/
theorem decoder_dist_two_limit (r : ℕ)
    (dec : ((Fin (r + 1) → ZMod 2) → ZMod 2) →
      ({S : Finset (Fin (r + 1)) // S.card ≤ r} → ZMod 2)) :
    ¬ ∀ (a : {S : Finset (Fin (r + 1)) // S.card ≤ r} → ZMod 2)
        (y : (Fin (r + 1) → ZMod 2) → ZMod 2),
        hammingDist y (rmEncode r (r + 1) a) ≤ 1 → dec y = a := by
  classical
  intro hcorr
  have hne : (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (r + 1)).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have h1 : (1 : (Fin (r + 1) → ZMod 2) → ZMod 2) ∈
        TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (r + 1) := by
      have h0 : (rmSubsetMonomial (r + 1) ∅) ∈
          TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (r + 1) := by
        rw [← rmGenMatrix_row r (r + 1) ⟨∅, by simp⟩]
        exact (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
          (isGeneratorMatrix_rmGenMatrix r (r + 1)) ▸
          Matrix.row_mem_generatedBy _ _
      simpa using h0
    have hmem : (1 : (Fin (r + 1) → ZMod 2) → ZMod 2) ∈
        (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (r + 1)).toAddSubgroup := h1
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have hpt := congrFun hmem 0
    simp at hpt
  obtain ⟨c, hcC, hc0, hcnorm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
  have hmin := TauCeti.hammingMinDist_reedMullerCode_zmod_two (r := r) (m := r + 1) (by omega)
  simp only [Nat.add_sub_cancel_left, pow_one] at hmin
  change hammingNorm c = Set.hammingMinDist
    (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (r + 1) :
      Set ((Fin (r + 1) → ZMod 2) → ZMod 2)) at hcnorm
  rw [hmin] at hcnorm
  obtain ⟨a, ha⟩ := mem_reedMullerCode_iff_exists_rmEncode.mp hcC
  have ha0 : a ≠ 0 := fun hz ↦ hc0 (by rw [← ha, hz, map_zero])
  have hsupp : (Finset.univ.filter fun x : Fin (r + 1) → ZMod 2 ↦ c x ≠ 0).Nonempty := by
    rw [← Finset.card_pos, ← hammingNorm, hcnorm]; omega
  obtain ⟨x₀, hx₀⟩ := hsupp
  let y : (Fin (r + 1) → ZMod 2) → ZMod 2 := fun x ↦ if x = x₀ then 1 else 0
  have hdist0 : hammingDist y (rmEncode r (r + 1) 0) ≤ 1 := by
    rw [map_zero, hammingDist_zero_right]
    have hf : (Finset.univ.filter fun x ↦ y x ≠ 0) = {x₀} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, y]
      by_cases hx : x = x₀ <;> simp [hx]
    rw [hammingNorm, hf, Finset.card_singleton]
  have hdista : hammingDist y (rmEncode r (r + 1) a) ≤ 1 := by
    rw [ha]
    have hcx₀ : c x₀ = 1 := by
      have hne0 : c x₀ ≠ 0 := (Finset.mem_filter.mp hx₀).2
      rcases zmod_two_eq_zero_or_one (c x₀) with h0 | h1
      · exact False.elim (hne0 h0)
      · exact h1
    have hsub : (Finset.univ.filter fun x ↦ y x ≠ c x) ⊆
        (Finset.univ.filter fun x ↦ c x ≠ 0).erase x₀ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_erase, Finset.mem_filter]
      by_cases hxx₀ : x = x₀
      · subst hxx₀
        simp only [y, ↓reduceIte, hcx₀, ne_eq, not_true_eq_false] at hx
      · have hy0 : y x = 0 := by simp [y, hxx₀]
        rw [hy0] at hx
        exact ⟨hxx₀, Finset.mem_univ x, hx.symm⟩
    have hcard_erase : ((Finset.univ.filter fun x ↦ c x ≠ 0).erase x₀).card = 1 := by
      have hadd := Finset.card_erase_add_one hx₀
      rw [← hammingNorm, hcnorm] at hadd
      omega
    calc hammingDist y c = (Finset.univ.filter fun x ↦ y x ≠ c x).card := rfl
      _ ≤ ((Finset.univ.filter fun x ↦ c x ≠ 0).erase x₀).card := Finset.card_le_card hsub
      _ = 1 := hcard_erase
  have h0eq := hcorr 0 y hdist0
  have haeq := hcorr a y hdista
  exact ha0 (haeq.symm.trans h0eq)

/-- **Proposition 1 (unconditional universal limitation)**: no decoder family
`dec` (orthogonal or overlapping 1S-MLD) operating uniformly across all `RM(r, m)` (`r + 1 ≤ m`)
can guarantee correction of `d_min / 4 + δ = 2 ^ (m - r) / 4 + δ` errors for a fixed `δ > 0`,
and any uniform error threshold `t₀ : ℕ` valid for all `r + 1 ≤ m` satisfies `t₀ = 0`
(hence `(t₀ : ℝ) ≤ 2 ^ (m - r) / 4`). -/
theorem prop_MLD_limit {t : ℕ → ℕ → ℕ}
    (dec : ∀ r m : ℕ, ((Fin m → ZMod 2) → ZMod 2) →
      ({S : Finset (Fin m) // S.card ≤ r} → ZMod 2))
    (hcorrect : ∀ r m : ℕ, r + 1 ≤ m →
      ∀ (a : {S : Finset (Fin m) // S.card ≤ r} → ZMod 2)
        (y : (Fin m → ZMod 2) → ZMod 2),
        hammingDist y (rmEncode r m a) ≤ t r m → dec r m y = a) :
    (¬ ∃ δ : ℝ, 0 < δ ∧
        ∀ r m : ℕ, r + 1 ≤ m → (2 ^ (m - r) : ℝ) / 4 + δ ≤ (t r m : ℝ)) ∧
      (∀ t₀ : ℕ, (∀ r m : ℕ, r + 1 ≤ m → t₀ ≤ t r m) →
        ∀ r m : ℕ, r + 1 ≤ m → (t₀ : ℝ) ≤ (2 ^ (m - r) : ℝ) / 4) := by
  have ht_zero : ∀ r : ℕ, t r (r + 1) = 0 := by
    intro r
    by_contra hne
    have hge1 : 1 ≤ t r (r + 1) := Nat.one_le_iff_ne_zero.mpr hne
    exact decoder_dist_two_limit r (dec r (r + 1)) fun a y hy ↦
      hcorrect r (r + 1) (by omega) a y (le_trans hy hge1)
  refine ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, hge⟩
    have h1 := hge 0 1 (by omega)
    rw [ht_zero 0] at h1
    norm_num at h1
    linarith
  · intro t₀ ht₀ r m hrm
    have h0 := ht₀ 0 1 (by omega)
    rw [ht_zero 0] at h0
    have ht0_eq : t₀ = 0 := Nat.eq_zero_of_le_zero h0
    subst ht0_eq
    simp only [Nat.cast_zero]
    positivity

end MajorityLogicAndBounds

end Papers.arxiv_2508_08736
