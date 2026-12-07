module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Davila Vera, "Explicit
   Constructions of Maximal 3-Zero-Sum-Free Subsets in $ (\mathbb{Z}/4\mathbb{Z})^n $",
   arXiv:2509.01735 (v2), https://arxiv.org/abs/2509.01735v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CapSet
public import Mathlib.Order.Minimal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2509_01735.Constructions
public import Papers.arxiv_2509_01735.UpperBound

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximality, Low-Dimensional Classification, Computational Benchmarks, and Cap-Set Contrast

This module combines the explicit `3`-zero-sum-free constructions in `(ℤ/4ℤ)^n`
(`Papers.arxiv_2509_01735.Constructions`) with the doubling-fiber and `2`-torsion collision upper
bound (`Papers.arxiv_2509_01735.UpperBound`) under standard Lean axioms to establish:

1. **Exact extremal cardinality, ambient density, and inclusion-maximality for `n ≥ 2`**:
   `AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) = 4 ^ n / 2 = 2 * 4 ^ (n - 1)`, sharp
   rational and real density upper bounds `≤ 1 / 2`, attainment and inclusion-maximality (`Maximal`)
   of both explicit constructions `firstCoordOdd n` and `oddWeight n` (as well as `coordOdd i`), and
   setwise distinctness `firstCoordOdd n ≠ oddWeight n` for every `n ≥ 2`.
2. **Low-dimensional classification (`n = 0, 1`) and concrete `n = 1` counterexample**:
   the nonzero subset `dimOneNonzeroSet = {v ∈ Fin 1 → ZMod 4 | v ≠ 0}` has cardinality `3` and
   density `3 / 4`, strictly contains `firstCoordOdd 1 = oddWeight 1`, refutes inclusion-maximality
   of `firstCoordOdd 1` and the unguarded `n ≥ 1` half-cardinality bound, and completes the exact
   all-`n` formula (`1` for `n = 0`, `3` for `n = 1`, and `4 ^ n / 2` for `n ≥ 2`).
3. **Explicit high-dimensional evaluations (`n = 5, 6, 7, 8, 9, 10`)**:
   exact maximum sizes `512`, `2048`, `8192`, `32768`, `131072`, and `524288` together with explicit
   attainment by `firstCoordOdd n` and `oddWeight n` at ambient density `1 / 2`.
4. **Asymptotic density `1 / 2` on `(ℤ/4ℤ)^n` versus exponential cap-set decay on `(ℤ/3ℤ)^n`**:
   exact equivalence between `Finset.IsThreeZeroSumFree` and `Finset.IsCapSet` on `Fin n → ZMod 3`,
   the Ellenberg–Gijswijt upper bound `maxThreeZeroSumFreeCard (Fin n → ZMod 3) ≤
   3 * capSetMonomialCount n`, exponential decay `(maxThreeZeroSumFreeDensity 3 n) ^ 13 ≤
   3 ^ 13 * (1 / 3) ^ n`, and the contrasting asymptotic limits `1 / 2` for `m = 4` versus `0` for
   `m = 3`.

## Main declarations

* **Extremal cardinality, density, and inclusion-maximality for `n ≥ 2`**:
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_zmod_four`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_zmod_four_eq_two_mul_pow`,
  `Papers.arxiv_2509_01735.isGreatest_threeZeroSumFree_card`,
  `Papers.arxiv_2509_01735.subsetDensityRat_le_half_of_isThreeZeroSumFree`,
  `Papers.arxiv_2509_01735.subsetDensity_le_half_of_isThreeZeroSumFree`,
  `Papers.arxiv_2509_01735.isGreatest_threeZeroSumFree_subsetDensityRat`,
  `Papers.arxiv_2509_01735.isGreatest_threeZeroSumFree_subsetDensity`,
  `Papers.arxiv_2509_01735.card_coordOdd_eq_maxThreeZeroSumFreeCard`,
  `Papers.arxiv_2509_01735.card_firstCoordOdd_eq_maxThreeZeroSumFreeCard`,
  `Papers.arxiv_2509_01735.card_oddWeight_eq_maxThreeZeroSumFreeCard`,
  `Papers.arxiv_2509_01735.not_isThreeZeroSumFree_insert_of_card_eq_half`,
  `Papers.arxiv_2509_01735.maximal_isThreeZeroSumFree_of_card_eq_half`,
  `Papers.arxiv_2509_01735.not_isThreeZeroSumFree_insert_coordOdd`,
  `Papers.arxiv_2509_01735.maximal_isThreeZeroSumFree_coordOdd`,
  `Papers.arxiv_2509_01735.not_isThreeZeroSumFree_insert_firstCoordOdd`,
  `Papers.arxiv_2509_01735.maximal_isThreeZeroSumFree_firstCoordOdd`,
  `Papers.arxiv_2509_01735.not_isThreeZeroSumFree_insert_oddWeight`,
  `Papers.arxiv_2509_01735.maximal_isThreeZeroSumFree_oddWeight`,
  `Papers.arxiv_2509_01735.firstCoordOdd_ne_oddWeight`.
* **Dimension-one counterexample and complete all-`n` formula**:
  `Papers.arxiv_2509_01735.dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.dimOneNonzeroSet_def`,
  `Papers.arxiv_2509_01735.mem_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.isThreeZeroSumFree_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.card_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.card_dimOneNonzeroSet_eq_maxThreeZeroSumFreeCard`,
  `Papers.arxiv_2509_01735.subsetDensityRat_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.subsetDensity_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.maximal_isThreeZeroSumFree_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.firstCoordOdd_one_eq_oddWeight`,
  `Papers.arxiv_2509_01735.firstCoordOdd_one_ssubset_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.oddWeight_one_ssubset_dimOneNonzeroSet`,
  `Papers.arxiv_2509_01735.not_maximal_isThreeZeroSumFree_firstCoordOdd_one`,
  `Papers.arxiv_2509_01735.not_maximal_isThreeZeroSumFree_oddWeight_one`,
  `Papers.arxiv_2509_01735.not_forall_pos_card_le_half`,
  `Papers.arxiv_2509_01735.not_forall_pos_maxThreeZeroSumFreeCard_eq_half`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_zmod_four_all`.
* **Computational benchmark dimensions `n = 5, 6, 7, 8, 9, 10`**:
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_five`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_six`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_seven`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_eight`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_nine`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_ten`.
* **Asymptotic density and `(ℤ/3ℤ)^n` cap-set contrast**:
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity_def`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity_nonneg`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity_le_one`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity_four_zero`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity_four_one`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity_four`,
  `Papers.arxiv_2509_01735.tendsto_maxThreeZeroSumFreeDensity_four`,
  `Papers.arxiv_2509_01735.isThreeZeroSumFree_zmod_three_iff_isCapSet`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_zmod_three_le`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeDensity_three_pow_thirteen_le`,
  `Papers.arxiv_2509_01735.tendsto_maxThreeZeroSumFreeDensity_three`,
  `Papers.arxiv_2509_01735.eventually_maxThreeZeroSumFreeDensity_three_lt_four`.

## Source correspondence

Corresponds to `3_Zero_Sum_Free_Z4_v6.tex` (`arXiv:2509.01735v2`,
Abstract, Section 3, Section 4, and Section 6):
* Abstract and Section 3, Theorem 2 (maximum size `4 ^ n / 2 = 2 * 4 ^ (n - 1)`, optimal density
  `0.5`, and optimality/inclusion-maximality of the first-coordinate-odd and odd-weight
  constructions for `n ≥ 2`): `maxThreeZeroSumFreeCard_fin_zmod_four`,
  `maxThreeZeroSumFreeCard_fin_zmod_four_eq_two_mul_pow`, `isGreatest_threeZeroSumFree_card`,
  `subsetDensityRat_le_half_of_isThreeZeroSumFree`, `subsetDensity_le_half_of_isThreeZeroSumFree`,
  `isGreatest_threeZeroSumFree_subsetDensityRat`, `isGreatest_threeZeroSumFree_subsetDensity`,
  `card_coordOdd_eq_maxThreeZeroSumFreeCard`, `card_firstCoordOdd_eq_maxThreeZeroSumFreeCard`,
  `card_oddWeight_eq_maxThreeZeroSumFreeCard`, `not_isThreeZeroSumFree_insert_of_card_eq_half`,
  `maximal_isThreeZeroSumFree_of_card_eq_half`, `not_isThreeZeroSumFree_insert_coordOdd`,
  `maximal_isThreeZeroSumFree_coordOdd`, `not_isThreeZeroSumFree_insert_firstCoordOdd`,
  `maximal_isThreeZeroSumFree_firstCoordOdd`, `not_isThreeZeroSumFree_insert_oddWeight`,
  `maximal_isThreeZeroSumFree_oddWeight`, `firstCoordOdd_ne_oddWeight`.
* Section 3, Theorem 2 boundary analysis at `n = 1` and `n = 0` (`dimOneNonzeroSet` of size `3` and
  density `3 / 4`, strict containment `firstCoordOdd 1 ⊂ dimOneNonzeroSet`, and complete all-`n`
  formula): `dimOneNonzeroSet`, `dimOneNonzeroSet_def`, `mem_dimOneNonzeroSet`,
  `isThreeZeroSumFree_dimOneNonzeroSet`, `card_dimOneNonzeroSet`,
  `card_dimOneNonzeroSet_eq_maxThreeZeroSumFreeCard`, `subsetDensityRat_dimOneNonzeroSet`,
  `subsetDensity_dimOneNonzeroSet`, `maximal_isThreeZeroSumFree_dimOneNonzeroSet`,
  `firstCoordOdd_one_eq_oddWeight`, `firstCoordOdd_one_ssubset_dimOneNonzeroSet`,
  `oddWeight_one_ssubset_dimOneNonzeroSet`, `not_maximal_isThreeZeroSumFree_firstCoordOdd_one`,
  `not_maximal_isThreeZeroSumFree_oddWeight_one`, `not_forall_pos_card_le_half`,
  `not_forall_pos_maxThreeZeroSumFreeCard_eq_half`, `maxThreeZeroSumFreeCard_fin_zmod_four_all`.
* Section 4, Computational Results (`n = 5: 512`, `n = 6: 2048`, `n = 7: 8192`, `n = 8: 32768`,
  `n = 9: 131072`, `n = 10: 524288`, all at `50%` density): `maxThreeZeroSumFreeCard_fin_five`,
  `maxThreeZeroSumFreeCard_fin_six`, `maxThreeZeroSumFreeCard_fin_seven`,
  `maxThreeZeroSumFreeCard_fin_eight`, `maxThreeZeroSumFreeCard_fin_nine`,
  `maxThreeZeroSumFreeCard_fin_ten`.
* Section 6, Discussion (asymptotic density `0.5` on `(ℤ/4ℤ)^n` and contrast with cap sets in
  `(ℤ/3ℤ)^n` having exponential density decay): `maxThreeZeroSumFreeDensity`,
  `maxThreeZeroSumFreeDensity_def`, `maxThreeZeroSumFreeDensity_nonneg`,
  `maxThreeZeroSumFreeDensity_le_one`, `maxThreeZeroSumFreeDensity_four_zero`,
  `maxThreeZeroSumFreeDensity_four_one`, `maxThreeZeroSumFreeDensity_four`,
  `tendsto_maxThreeZeroSumFreeDensity_four`, `isThreeZeroSumFree_zmod_three_iff_isCapSet`,
  `maxThreeZeroSumFreeCard_fin_zmod_three_le`, `maxThreeZeroSumFreeDensity_three_pow_thirteen_le`,
  `tendsto_maxThreeZeroSumFreeDensity_three`,
  `eventually_maxThreeZeroSumFreeDensity_three_lt_four`.

## Formalization Notes

In `arXiv:2509.01735v2` (Abstract and Section 3, Theorem 2, `3_Zero_Sum_Free_Z4_v6.tex:47-52`),
the maximum size `4 ^ n / 2` and density `0.5` of a `3`-zero-sum-free subset `H ⊆ (ℤ/4ℤ)^n` are
stated for all `n` without excluding `n = 1`. In dimension `n = 1`, the nonzero subset
`dimOneNonzeroSet = {1, 2, 3} ⊆ Fin 1 → ZMod 4` is `3`-zero-sum-free of cardinality
`3 > 4 ^ 1 / 2 = 2` and density `3 / 4` (its unique `3`-element subset sums to `1 + 2 + 3 = 2 ≠ 0`,
while `2 + 3 + 3 = 0` uses repeated elements rather than three distinct elements), and strictly
contains `firstCoordOdd 1 = {1, 3}` (`firstCoordOdd_one_ssubset_dimOneNonzeroSet`,
`not_maximal_isThreeZeroSumFree_firstCoordOdd_one`, `not_forall_pos_card_le_half`). For every
`n ≥ 2`, the `4 ^ n / 2` maximum size, `1 / 2` maximum density, and inclusion-maximality of both
`firstCoordOdd n` and `oddWeight n` hold as stated (`maxThreeZeroSumFreeCard_fin_zmod_four`,
`maximal_isThreeZeroSumFree_firstCoordOdd`, `maximal_isThreeZeroSumFree_oddWeight`). See
`Papers/arxiv_2509_01735/README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2509_01735

open PaperLib
open scoped Finset

/-! ### 1. Exact Extremal Cardinality, Density, and Inclusion-Maximality (`n ≥ 2`) -/

/-- For every dimension `n ≥ 2`, the maximum cardinality of a `3`-zero-sum-free subset of
`(ℤ/4ℤ)^n` equals `4 ^ n / 2`. -/
theorem maxThreeZeroSumFreeCard_fin_zmod_four {n : ℕ} (hn : 2 ≤ n) :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) = 4 ^ n / 2 := by
  have : NeZero n := ⟨by omega⟩
  exact le_antisymm (maxThreeZeroSumFreeCard_le_half hn) (half_le_maxThreeZeroSumFreeCard n)

/-- For every dimension `n ≥ 2`, the maximum cardinality of a `3`-zero-sum-free subset of
`(ℤ/4ℤ)^n` equals `2 * 4 ^ (n - 1)`. -/
theorem maxThreeZeroSumFreeCard_fin_zmod_four_eq_two_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) = 2 * 4 ^ (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  rw [maxThreeZeroSumFreeCard_fin_zmod_four hn, ← card_firstCoordOdd_eq_div n,
    card_firstCoordOdd n]

/-- For every dimension `n ≥ 2`, `4 ^ n / 2` is the greatest element of the set of cardinalities of
`3`-zero-sum-free subsets of `(ℤ/4ℤ)^n`. -/
theorem isGreatest_threeZeroSumFree_card {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {#H | (H : Finset (Fin n → ZMod 4)) (_ : H.IsThreeZeroSumFree)} (4 ^ n / 2) := by
  rw [← maxThreeZeroSumFreeCard_fin_zmod_four hn]
  exact AddCommMonoid.isGreatest_maxThreeZeroSumFreeCard

/-- For every dimension `n ≥ 2`, every `3`-zero-sum-free subset `H ⊆ (ℤ/4ℤ)^n` has rational ambient
density at most `1 / 2`. -/
theorem subsetDensityRat_le_half_of_isThreeZeroSumFree {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) :
    subsetDensityRat H ≤ 1 / 2 := by
  rw [subsetDensityRat_def, div_le_iff₀ (by positivity)]
  have h2 : (2 : ℚ) * (#H : ℚ) ≤ (4 : ℚ) ^ n := by
    exact_mod_cast two_mul_card_le_four_pow_of_isThreeZeroSumFree hn hH
  linarith

/-- For every dimension `n ≥ 2`, every `3`-zero-sum-free subset `H ⊆ (ℤ/4ℤ)^n` has real ambient
density at most `1 / 2`. -/
theorem subsetDensity_le_half_of_isThreeZeroSumFree {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) :
    subsetDensity H ≤ 1 / 2 := by
  rw [← ratCast_subsetDensityRat]
  exact (Rat.cast_le.mpr (subsetDensityRat_le_half_of_isThreeZeroSumFree hn hH)).trans_eq
    (by norm_num)

/-- For every dimension `n ≥ 2`, `1 / 2` is the greatest rational ambient density attained by
`3`-zero-sum-free subsets of `(ℤ/4ℤ)^n`. -/
theorem isGreatest_threeZeroSumFree_subsetDensityRat {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {subsetDensityRat H | (H : Finset (Fin n → ZMod 4)) (_ : H.IsThreeZeroSumFree)}
      (1 / 2) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨⟨firstCoordOdd n, isThreeZeroSumFree_firstCoordOdd n,
    subsetDensityRat_firstCoordOdd n⟩, ?_⟩
  rintro _ ⟨H, hH, rfl⟩
  exact subsetDensityRat_le_half_of_isThreeZeroSumFree hn hH

/-- For every dimension `n ≥ 2`, `1 / 2` is the greatest real ambient density attained by
`3`-zero-sum-free subsets of `(ℤ/4ℤ)^n`. -/
theorem isGreatest_threeZeroSumFree_subsetDensity {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {subsetDensity H | (H : Finset (Fin n → ZMod 4)) (_ : H.IsThreeZeroSumFree)}
      (1 / 2) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨⟨firstCoordOdd n, isThreeZeroSumFree_firstCoordOdd n, subsetDensity_firstCoordOdd n⟩, ?_⟩
  rintro _ ⟨H, hH, rfl⟩
  exact subsetDensity_le_half_of_isThreeZeroSumFree hn hH

/-- For every dimension `n ≥ 2` and coordinate `i : Fin n`, `coordOdd i` attains the maximum
`3`-zero-sum-free cardinality in `(ℤ/4ℤ)^n`. -/
theorem card_coordOdd_eq_maxThreeZeroSumFreeCard {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    #(coordOdd i) = AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) := by
  rw [card_coordOdd_eq_div i, maxThreeZeroSumFreeCard_fin_zmod_four hn]

/-- For every dimension `n ≥ 2`, `firstCoordOdd n` attains the maximum `3`-zero-sum-free
cardinality in `(ℤ/4ℤ)^n`. -/
theorem card_firstCoordOdd_eq_maxThreeZeroSumFreeCard {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    #(firstCoordOdd n) = AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) := by
  rw [firstCoordOdd_def]
  exact card_coordOdd_eq_maxThreeZeroSumFreeCard hn (0 : Fin n)

/-- For every dimension `n ≥ 2`, `oddWeight n` attains the maximum `3`-zero-sum-free cardinality in
`(ℤ/4ℤ)^n`. -/
theorem card_oddWeight_eq_maxThreeZeroSumFreeCard {n : ℕ} (hn : 2 ≤ n) :
    #(oddWeight n) = AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) := by
  have : NeZero n := ⟨by omega⟩
  rw [card_oddWeight_eq_div n, maxThreeZeroSumFreeCard_fin_zmod_four hn]

/-- In dimension `n ≥ 2`, adjoining any element `v ∉ H` to a subset `H ⊆ (ℤ/4ℤ)^n` of cardinality
`4 ^ n / 2` destroys `3`-zero-sum-freeness. -/
theorem not_isThreeZeroSumFree_insert_of_card_eq_half {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hcard : #H = 4 ^ n / 2)
    {v : Fin n → ZMod 4} (hv : v ∉ H) :
    ¬ (insert v H).IsThreeZeroSumFree := by
  intro hins
  have hle := card_le_half_of_isThreeZeroSumFree hn hins
  rw [Finset.card_insert_of_notMem hv, hcard] at hle
  omega

/-- In dimension `n ≥ 2`, every `3`-zero-sum-free subset `H ⊆ (ℤ/4ℤ)^n` of cardinality `4 ^ n / 2`
is inclusion-maximal among `3`-zero-sum-free subsets. -/
theorem maximal_isThreeZeroSumFree_of_card_eq_half {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) (hcard : #H = 4 ^ n / 2) :
    Maximal (fun K : Finset (Fin n → ZMod 4) ↦ K.IsThreeZeroSumFree) H := by
  refine maximal_iff.mpr ⟨hH, fun K hK hsub ↦ ?_⟩
  exact Finset.eq_of_subset_of_card_le hsub
    ((card_le_half_of_isThreeZeroSumFree hn hK).trans_eq hcard.symm)

/-- For `n ≥ 2`, adjoining any vector outside `coordOdd i` destroys `3`-zero-sum-freeness. -/
theorem not_isThreeZeroSumFree_insert_coordOdd {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    {v : Fin n → ZMod 4} (hv : v ∉ coordOdd i) :
    ¬ (insert v (coordOdd i)).IsThreeZeroSumFree :=
  not_isThreeZeroSumFree_insert_of_card_eq_half hn (card_coordOdd_eq_div i) hv

/-- For `n ≥ 2`, `coordOdd i` is inclusion-maximal among `3`-zero-sum-free subsets of
`(ℤ/4ℤ)^n`. -/
theorem maximal_isThreeZeroSumFree_coordOdd {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Maximal (fun H : Finset (Fin n → ZMod 4) ↦ H.IsThreeZeroSumFree) (coordOdd i) :=
  maximal_isThreeZeroSumFree_of_card_eq_half hn (isThreeZeroSumFree_coordOdd i)
    (card_coordOdd_eq_div i)

/-- For `n ≥ 2`, adjoining any vector outside `firstCoordOdd n` destroys `3`-zero-sum-freeness. -/
theorem not_isThreeZeroSumFree_insert_firstCoordOdd {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {v : Fin n → ZMod 4} (hv : v ∉ firstCoordOdd n) :
    ¬ (insert v (firstCoordOdd n)).IsThreeZeroSumFree :=
  not_isThreeZeroSumFree_insert_of_card_eq_half hn (card_firstCoordOdd_eq_div n) hv

/-- For `n ≥ 2`, `firstCoordOdd n` is inclusion-maximal among `3`-zero-sum-free subsets of
`(ℤ/4ℤ)^n`. -/
theorem maximal_isThreeZeroSumFree_firstCoordOdd {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    Maximal (fun H : Finset (Fin n → ZMod 4) ↦ H.IsThreeZeroSumFree) (firstCoordOdd n) :=
  maximal_isThreeZeroSumFree_of_card_eq_half hn (isThreeZeroSumFree_firstCoordOdd n)
    (card_firstCoordOdd_eq_div n)

/-- For `n ≥ 2`, adjoining any vector outside `oddWeight n` destroys `3`-zero-sum-freeness. -/
theorem not_isThreeZeroSumFree_insert_oddWeight {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ZMod 4} (hv : v ∉ oddWeight n) :
    ¬ (insert v (oddWeight n)).IsThreeZeroSumFree := by
  have : NeZero n := ⟨by omega⟩
  exact not_isThreeZeroSumFree_insert_of_card_eq_half hn (card_oddWeight_eq_div n) hv

/-- For `n ≥ 2`, `oddWeight n` is inclusion-maximal among `3`-zero-sum-free subsets of
`(ℤ/4ℤ)^n`. -/
theorem maximal_isThreeZeroSumFree_oddWeight {n : ℕ} (hn : 2 ≤ n) :
    Maximal (fun H : Finset (Fin n → ZMod 4) ↦ H.IsThreeZeroSumFree) (oddWeight n) := by
  have : NeZero n := ⟨by omega⟩
  exact maximal_isThreeZeroSumFree_of_card_eq_half hn (isThreeZeroSumFree_oddWeight n)
    (card_oddWeight_eq_div n)

/-- For every dimension `n ≥ 2`, `firstCoordOdd n` and `oddWeight n` are distinct maximal
`3`-zero-sum-free subsets of `(ℤ/4ℤ)^n`, separated by `e₀ + e₁` (`v 0 = 1`, `∑ i, v i = 2`). -/
theorem firstCoordOdd_ne_oddWeight {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    firstCoordOdd n ≠ oddWeight n := by
  intro heq
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : (0 : Fin n) ≠ i₁ := fun h ↦ by
    have hval := congrArg Fin.val h
    simp [i₁] at hval
  let v : Fin n → ZMod 4 := Pi.single 0 1 + Pi.single i₁ 1
  have hv_first : v ∈ firstCoordOdd n := by
    rw [mem_firstCoordOdd]
    left
    simp [v, Pi.single_eq_of_ne h01]
  have hv_odd : v ∈ oddWeight n := heq ▸ hv_first
  rw [mem_oddWeight_iff_sum_eq_one_or_three] at hv_odd
  have hsingle : ∀ j : Fin n, ∑ x : Fin n, Pi.single j (1 : ZMod 4) x = 1 := fun j ↦
    (Finset.sum_eq_single j (fun _ _ hkj ↦ Pi.single_eq_of_ne hkj 1)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans (Pi.single_eq_same j 1)
  have hsum : ∑ i : Fin n, v i = 2 := by
    simp only [v, Pi.add_apply, Finset.sum_add_distrib, hsingle]
    rfl
  rw [hsum] at hv_odd
  rcases hv_odd with h | h <;> exact absurd h (by decide)

/-! ### 2. Dimension-One Discrepancy Counterexample and Complete All-`n` Formula -/

/-- The subset `{v ∈ Fin 1 → ZMod 4 | v ≠ 0}` of the three nonzero vectors in `ℤ/4ℤ`, serving as
the concrete dimension-one counterexample of cardinality `3 > 4 ^ 1 / 2 = 2`. -/
def dimOneNonzeroSet : Finset (Fin 1 → ZMod 4) :=
  Finset.univ.filter (· ≠ 0)

/-- Unfolding identity for `dimOneNonzeroSet`. -/
theorem dimOneNonzeroSet_def :
    dimOneNonzeroSet = Finset.univ.filter (· ≠ 0) := by
  rfl

/-- Membership in `dimOneNonzeroSet` is equivalent to `v ≠ 0`. -/
@[simp, grind =]
theorem mem_dimOneNonzeroSet {v : Fin 1 → ZMod 4} :
    v ∈ dimOneNonzeroSet ↔ v ≠ 0 := by
  simp [dimOneNonzeroSet_def]

private def finOneToZModFourEquiv : (Fin 1 → ZMod 4) ≃+ ZMod 4 where
  toFun v := v 0
  invFun a _ := a
  left_inv v := by
    ext i
    rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma zmod4_ne_zero_iff (c : ZMod 4) : c ≠ 0 ↔ c = 1 ∨ c = 2 ∨ c = 3 := by
  revert c; decide

/-- The three-element subset `dimOneNonzeroSet ⊆ Fin 1 → ZMod 4` is `3`-zero-sum-free. -/
theorem isThreeZeroSumFree_dimOneNonzeroSet :
    dimOneNonzeroSet.IsThreeZeroSumFree := by
  have hmap : dimOneNonzeroSet.map finOneToZModFourEquiv.toEmbedding = {1, 2, 3} := by
    ext a
    simp only [Finset.mem_map, mem_dimOneNonzeroSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hv, heq⟩
      have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by rw [Fin.eq_zero i, h0]; rfl)
      have ha : v 0 = a := heq
      exact ha ▸ (zmod4_ne_zero_iff (v 0)).mp hv0
    · intro ha
      refine ⟨fun _ ↦ a, ?_, rfl⟩
      intro hzero
      exact ((zmod4_ne_zero_iff a).mpr ha) (congrFun hzero 0)
  rw [← finOneToZModFourEquiv.isThreeZeroSumFree_map_iff, hmap]
  exact ZMod.isThreeZeroSumFree_zmod_four_nonzero

/-- Exact cardinality `#dimOneNonzeroSet = 3`. -/
theorem card_dimOneNonzeroSet : #dimOneNonzeroSet = 3 := by
  have herase : dimOneNonzeroSet = (Finset.univ : Finset (Fin 1 → ZMod 4)).erase 0 := by
    ext v
    simp [mem_dimOneNonzeroSet]
  rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0)]
  simp

/-- `dimOneNonzeroSet` attains `AddCommMonoid.maxThreeZeroSumFreeCard (Fin 1 → ZMod 4) = 3`. -/
theorem card_dimOneNonzeroSet_eq_maxThreeZeroSumFreeCard :
    #dimOneNonzeroSet = AddCommMonoid.maxThreeZeroSumFreeCard (Fin 1 → ZMod 4) := by
  rw [card_dimOneNonzeroSet, maxThreeZeroSumFreeCard_fin_one_eq_three]

/-- Exact rational density `subsetDensityRat dimOneNonzeroSet = 3 / 4`. -/
theorem subsetDensityRat_dimOneNonzeroSet :
    subsetDensityRat dimOneNonzeroSet = 3 / 4 := by
  rw [subsetDensityRat_def, card_dimOneNonzeroSet]
  norm_num

/-- Exact real density `subsetDensity dimOneNonzeroSet = 3 / 4`. -/
theorem subsetDensity_dimOneNonzeroSet :
    subsetDensity dimOneNonzeroSet = 3 / 4 := by
  rw [subsetDensity_def, card_dimOneNonzeroSet]
  norm_num

/-- `dimOneNonzeroSet` is inclusion-maximal among `3`-zero-sum-free subsets of `Fin 1 → ZMod 4`. -/
theorem maximal_isThreeZeroSumFree_dimOneNonzeroSet :
    Maximal (fun H : Finset (Fin 1 → ZMod 4) ↦ H.IsThreeZeroSumFree) dimOneNonzeroSet := by
  refine maximal_iff.mpr ⟨isThreeZeroSumFree_dimOneNonzeroSet, fun K hK hsub ↦ ?_⟩
  exact Finset.eq_of_subset_of_card_le hsub
    (hK.card_le_maxThreeZeroSumFreeCard.trans_eq
      card_dimOneNonzeroSet_eq_maxThreeZeroSumFreeCard.symm)

/-- At dimension `n = 1`, `firstCoordOdd 1` and `oddWeight 1` coincide (`{1, 3}`). -/
theorem firstCoordOdd_one_eq_oddWeight :
    firstCoordOdd 1 = oddWeight 1 := by
  ext v
  have hsum1 : ∑ i : Fin 1, v i = v 0 :=
    Finset.sum_eq_single 0 (fun i _ hi ↦ absurd (Fin.eq_zero i) hi)
      (fun h ↦ absurd (Finset.mem_univ 0) h)
  rw [mem_firstCoordOdd, mem_oddWeight_iff_sum_eq_one_or_three, hsum1]

/-- At dimension `n = 1`, `firstCoordOdd 1 = {1, 3}` is a strict subset of
`dimOneNonzeroSet = {1, 2, 3}`, witnessed by the `2`-torsion vector `fun _ ↦ 2`. -/
theorem firstCoordOdd_one_ssubset_dimOneNonzeroSet :
    firstCoordOdd 1 ⊂ dimOneNonzeroSet := by
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨fun _ ↦ 2, ?_, ?_⟩
    · rw [mem_dimOneNonzeroSet]
      intro hzero
      have h20 : (2 : ZMod 4) = 0 := congrFun hzero 0
      exact absurd h20 (by decide)
    · rw [mem_firstCoordOdd]
      decide
  · intro v hv
    rw [mem_dimOneNonzeroSet]
    intro hzero
    have hv0 := mem_firstCoordOdd.mp hv
    rw [hzero, Pi.zero_apply] at hv0
    rcases hv0 with h | h <;> exact absurd h (by decide)

/-- At dimension `n = 1`, `oddWeight 1` is a strict subset of `dimOneNonzeroSet`. -/
theorem oddWeight_one_ssubset_dimOneNonzeroSet :
    oddWeight 1 ⊂ dimOneNonzeroSet := by
  rw [← firstCoordOdd_one_eq_oddWeight]
  exact firstCoordOdd_one_ssubset_dimOneNonzeroSet

/-- In dimension `n = 1`, `firstCoordOdd 1` is not inclusion-maximal among `3`-zero-sum-free subsets
of `Fin 1 → ZMod 4`, since `dimOneNonzeroSet` strictly extends it while remaining
`3`-zero-sum-free. -/
theorem not_maximal_isThreeZeroSumFree_firstCoordOdd_one :
    ¬ Maximal (fun H : Finset (Fin 1 → ZMod 4) ↦ H.IsThreeZeroSumFree) (firstCoordOdd 1) := by
  intro hmax
  have hss := firstCoordOdd_one_ssubset_dimOneNonzeroSet
  exact hss.not_subset (hmax.2 isThreeZeroSumFree_dimOneNonzeroSet hss.subset)

/-- In dimension `n = 1`, `oddWeight 1` is not inclusion-maximal among `3`-zero-sum-free subsets of
`Fin 1 → ZMod 4`. -/
theorem not_maximal_isThreeZeroSumFree_oddWeight_one :
    ¬ Maximal (fun H : Finset (Fin 1 → ZMod 4) ↦ H.IsThreeZeroSumFree) (oddWeight 1) := by
  rw [← firstCoordOdd_one_eq_oddWeight]
  exact not_maximal_isThreeZeroSumFree_firstCoordOdd_one

/-- Refutation of the unguarded `n ≥ 1` half-cardinality upper bound, witnessed by `n = 1` and
`dimOneNonzeroSet` (`#dimOneNonzeroSet = 3 > 4 ^ 1 / 2 = 2`). -/
theorem not_forall_pos_card_le_half :
    ¬ ∀ n : ℕ, 1 ≤ n →
      ∀ H : Finset (Fin n → ZMod 4), H.IsThreeZeroSumFree → #H ≤ 4 ^ n / 2 := by
  intro hall
  have hle := hall 1 le_rfl dimOneNonzeroSet isThreeZeroSumFree_dimOneNonzeroSet
  rw [card_dimOneNonzeroSet] at hle
  omega

/-- Refutation of the unguarded `n ≥ 1` extremal formula `maxThreeZeroSumFreeCard = 4 ^ n / 2`,
witnessed at `n = 1`. -/
theorem not_forall_pos_maxThreeZeroSumFreeCard_eq_half :
    ¬ ∀ n : ℕ, 1 ≤ n →
      AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) = 4 ^ n / 2 := by
  intro hall
  have heq := hall 1 le_rfl
  rw [maxThreeZeroSumFreeCard_fin_one_eq_three] at heq
  omega

/-- Complete closed-form evaluation of `AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4)` for
every natural dimension `n : ℕ`: `1` at `n = 0`, `3` at `n = 1`, and `4 ^ n / 2` for `n ≥ 2`. -/
theorem maxThreeZeroSumFreeCard_fin_zmod_four_all (n : ℕ) :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) =
      if n = 0 then 1 else if n = 1 then 3 else 4 ^ n / 2 := by
  split_ifs with h0 h1
  · subst h0
    exact maxThreeZeroSumFreeCard_fin_zero_eq_one
  · subst h1
    exact maxThreeZeroSumFreeCard_fin_one_eq_three
  · exact maxThreeZeroSumFreeCard_fin_zmod_four (by omega)

/-! ### 3. Computational Benchmark Evaluations (`n = 5, 6, 7, 8, 9, 10`) -/

private lemma maxThreeZeroSumFreeCard_benchmark {k N : ℕ} (hk : 2 ≤ k) [NeZero k]
    (hN : 4 ^ k / 2 = N) :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin k → ZMod 4) = N ∧
      #(firstCoordOdd k) = N ∧
      #(oddWeight k) = N ∧
      subsetDensity (firstCoordOdd k) = 1 / 2 :=
  ⟨(maxThreeZeroSumFreeCard_fin_zmod_four hk).trans hN,
   (card_firstCoordOdd_eq_div k).trans hN,
   (card_oddWeight_eq_div k).trans hN,
   subsetDensity_firstCoordOdd k⟩

/-- Exact maximum size `512` and `1 / 2` density attainment in `(ℤ/4ℤ)^5`. -/
theorem maxThreeZeroSumFreeCard_fin_five :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 5 → ZMod 4) = 512 ∧
      #(firstCoordOdd 5) = 512 ∧
      #(oddWeight 5) = 512 ∧
      subsetDensity (firstCoordOdd 5) = 1 / 2 :=
  maxThreeZeroSumFreeCard_benchmark (by decide) (by norm_num)

/-- Exact maximum size `2048` and `1 / 2` density attainment in `(ℤ/4ℤ)^6`. -/
theorem maxThreeZeroSumFreeCard_fin_six :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 6 → ZMod 4) = 2048 ∧
      #(firstCoordOdd 6) = 2048 ∧
      #(oddWeight 6) = 2048 ∧
      subsetDensity (firstCoordOdd 6) = 1 / 2 :=
  maxThreeZeroSumFreeCard_benchmark (by decide) (by norm_num)

/-- Exact maximum size `8192` and `1 / 2` density attainment in `(ℤ/4ℤ)^7`. -/
theorem maxThreeZeroSumFreeCard_fin_seven :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 7 → ZMod 4) = 8192 ∧
      #(firstCoordOdd 7) = 8192 ∧
      #(oddWeight 7) = 8192 ∧
      subsetDensity (firstCoordOdd 7) = 1 / 2 :=
  maxThreeZeroSumFreeCard_benchmark (by decide) (by norm_num)

/-- Exact maximum size `32768` and `1 / 2` density attainment in `(ℤ/4ℤ)^8`. -/
theorem maxThreeZeroSumFreeCard_fin_eight :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 8 → ZMod 4) = 32768 ∧
      #(firstCoordOdd 8) = 32768 ∧
      #(oddWeight 8) = 32768 ∧
      subsetDensity (firstCoordOdd 8) = 1 / 2 :=
  maxThreeZeroSumFreeCard_benchmark (by decide) (by norm_num)

/-- Exact maximum size `131072` and `1 / 2` density attainment in `(ℤ/4ℤ)^9`. -/
theorem maxThreeZeroSumFreeCard_fin_nine :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 9 → ZMod 4) = 131072 ∧
      #(firstCoordOdd 9) = 131072 ∧
      #(oddWeight 9) = 131072 ∧
      subsetDensity (firstCoordOdd 9) = 1 / 2 :=
  maxThreeZeroSumFreeCard_benchmark (by decide) (by norm_num)

/-- Exact maximum size `524288` and `1 / 2` density attainment in `(ℤ/4ℤ)^10`. -/
theorem maxThreeZeroSumFreeCard_fin_ten :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 10 → ZMod 4) = 524288 ∧
      #(firstCoordOdd 10) = 524288 ∧
      #(oddWeight 10) = 524288 ∧
      subsetDensity (firstCoordOdd 10) = 1 / 2 :=
  maxThreeZeroSumFreeCard_benchmark (by decide) (by norm_num)

/-! ### 4. Asymptotic Density `1 / 2` Versus Cap-Set Decay in `(ℤ/3ℤ)^n` -/

/-- Maximum ambient real density of a `3`-zero-sum-free subset of `(ℤ/mℤ)^n`, defined as
`(AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod m) : ℝ) / (m : ℝ) ^ n` (when `m = 0` and
`n ≥ 1`, division by `(0 : ℝ) ^ n = 0` takes Mathlib's totalized value `0`). -/
noncomputable def maxThreeZeroSumFreeDensity (m n : ℕ) : ℝ :=
  (AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod m) : ℝ) / (m : ℝ) ^ n

/-- Unfolding identity for `maxThreeZeroSumFreeDensity`. -/
theorem maxThreeZeroSumFreeDensity_def (m n : ℕ) :
    maxThreeZeroSumFreeDensity m n =
      (AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod m) : ℝ) / (m : ℝ) ^ n := by
  rfl

/-- `maxThreeZeroSumFreeDensity m n` is always nonnegative. -/
theorem maxThreeZeroSumFreeDensity_nonneg (m n : ℕ) :
    0 ≤ maxThreeZeroSumFreeDensity m n := by
  rw [maxThreeZeroSumFreeDensity_def]
  positivity

/-- For every nonzero modulus `m` (`[NeZero m]`) and dimension `n`, `maxThreeZeroSumFreeDensity m n`
is at most `1`. -/
theorem maxThreeZeroSumFreeDensity_le_one (m : ℕ) [NeZero m] (n : ℕ) :
    maxThreeZeroSumFreeDensity m n ≤ 1 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_real : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  rw [maxThreeZeroSumFreeDensity_def, div_le_one hm_real]
  have hle : AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod m) ≤ m ^ n := by
    refine AddCommMonoid.maxThreeZeroSumFreeCard_le_iff.mpr fun H _ ↦ ?_
    exact (Finset.card_le_univ H).trans_eq (by simp)
  exact_mod_cast hle

/-- At dimension `n = 0`, `maxThreeZeroSumFreeDensity 4 0 = 1`. -/
theorem maxThreeZeroSumFreeDensity_four_zero :
    maxThreeZeroSumFreeDensity 4 0 = 1 := by
  rw [maxThreeZeroSumFreeDensity_def, maxThreeZeroSumFreeCard_fin_zero_eq_one]
  norm_num

/-- At dimension `n = 1`, `maxThreeZeroSumFreeDensity 4 1 = 3 / 4`. -/
theorem maxThreeZeroSumFreeDensity_four_one :
    maxThreeZeroSumFreeDensity 4 1 = 3 / 4 := by
  rw [maxThreeZeroSumFreeDensity_def, maxThreeZeroSumFreeCard_fin_one_eq_three]
  norm_num

/-- For every dimension `n ≥ 2`, the maximum `3`-zero-sum-free subset density in `(ℤ/4ℤ)^n` is
identically `1 / 2`. -/
theorem maxThreeZeroSumFreeDensity_four {n : ℕ} (hn : 2 ≤ n) :
    maxThreeZeroSumFreeDensity 4 n = 1 / 2 := by
  have : NeZero n := ⟨by omega⟩
  rw [maxThreeZeroSumFreeDensity_def, Nat.cast_ofNat,
    ← card_firstCoordOdd_eq_maxThreeZeroSumFreeCard hn, ← subsetDensity_def,
    subsetDensity_firstCoordOdd n]

/-- As `n → ∞`, the maximum `3`-zero-sum-free subset density in `(ℤ/4ℤ)^n` converges to `1 / 2`
(attaining `1 / 2` identically for all `n ≥ 2`). -/
theorem tendsto_maxThreeZeroSumFreeDensity_four :
    Filter.Tendsto (maxThreeZeroSumFreeDensity 4) Filter.atTop (nhds (1 / 2)) :=
  tendsto_const_nhds.congr' <|
    Filter.eventually_atTop.mpr ⟨2, fun _ hn ↦ (maxThreeZeroSumFreeDensity_four hn).symm⟩

private lemma add_self_add_self_zmod_three (a : ZMod 3) : a + a + a = 0 := by
  revert a; decide

private lemma add_self_add_self_fin_zmod_three {n : ℕ} (x : Fin n → ZMod 3) :
    x + x + x = 0 := by
  ext i
  exact add_self_add_self_zmod_three (x i)

private lemma eq_and_eq_of_add_eq_zero_fin_zmod_three {n : ℕ} {x y z : Fin n → ZMod 3}
    (hsum : x + y + z = 0) (hnot : ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z)) :
    x = y ∧ y = z := by
  by_cases hxy : x = y
  · subst hxy
    have hzx : z = x := by
      have h0 : x + x + z = x + x + x := hsum.trans (add_self_add_self_fin_zmod_three x).symm
      exact add_left_cancel h0
    exact ⟨rfl, hzx.symm⟩
  · by_cases hxz : x = z
    · subst hxz
      have hyx : y = x := by
        have hsum' : x + x + y = 0 := by
          calc
            x + x + y = x + y + x := by abel
            _ = 0 := hsum
        exact add_left_cancel (hsum'.trans (add_self_add_self_fin_zmod_three x).symm)
      exact ⟨hyx.symm, hyx⟩
    · by_cases hyz : y = z
      · subst hyz
        have hxy' : x = y := by
          have hsum' : y + y + x = 0 := by
            calc
              y + y + x = x + y + y := by abel
              _ = 0 := hsum
          exact add_left_cancel (hsum'.trans (add_self_add_self_fin_zmod_three y).symm)
        exact ⟨hxy', rfl⟩
      · exact False.elim (hnot ⟨hxy, hxz, hyz⟩)

/-- Over `Fin n → ZMod 3`, a finite subset `H` is `3`-zero-sum-free if and only if it is a cap set
(in exponent `3`, any zero-sum triple `(x, y, z)` with two equal entries automatically has all three
entries equal). -/
theorem isThreeZeroSumFree_zmod_three_iff_isCapSet {n : ℕ} (H : Finset (Fin n → ZMod 3)) :
    H.IsThreeZeroSumFree ↔ H.IsCapSet := by
  rw [Finset.isThreeZeroSumFree_def, Finset.isCapSet_iff]
  constructor
  · intro h3 x hx y hy z hz hsum
    refine eq_and_eq_of_add_eq_zero_fin_zmod_three hsum ?_
    rintro ⟨hxy, hxz, hyz⟩
    exact h3 hx hy hz hxy hxz hyz hsum
  · intro hcap x hx y hy z hz hxy _ _ hsum
    exact hxy (hcap x hx y hy z hz hsum).1

/-- Ellenberg–Gijswijt upper bound on `3`-zero-sum-free subsets of `(ℤ/3ℤ)^n`:
`AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 3) ≤ 3 * capSetMonomialCount n`. -/
theorem maxThreeZeroSumFreeCard_fin_zmod_three_le (n : ℕ) :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 3) ≤ 3 * capSetMonomialCount n := by
  refine AddCommMonoid.maxThreeZeroSumFreeCard_le_iff.mpr fun H hH ↦ ?_
  exact ((isThreeZeroSumFree_zmod_three_iff_isCapSet H).mp hH).card_le_three_mul_capSetMonomialCount

/-- Exponential upper bound on the `13`-th power of the maximum `3`-zero-sum-free subset density in
`(ℤ/3ℤ)^n`: `(maxThreeZeroSumFreeDensity 3 n) ^ 13 ≤ 3 ^ 13 * (1 / 3) ^ n`. -/
theorem maxThreeZeroSumFreeDensity_three_pow_thirteen_le (n : ℕ) :
    (maxThreeZeroSumFreeDensity 3 n) ^ 13 ≤ (3 : ℝ) ^ 13 * (1 / 3 : ℝ) ^ n := by
  have hcard : (AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 3) : ℝ) ≤
      3 * (capSetMonomialCount n : ℝ) := by
    exact_mod_cast maxThreeZeroSumFreeCard_fin_zmod_three_le n
  have hdens : maxThreeZeroSumFreeDensity 3 n ≤
      3 * ((capSetMonomialCount n : ℝ) / (3 : ℝ) ^ n) := by
    rw [maxThreeZeroSumFreeDensity_def, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcard (by positivity)
  have hnonneg : 0 ≤ maxThreeZeroSumFreeDensity 3 n := maxThreeZeroSumFreeDensity_nonneg 3 n
  have hcap := capSetMonomialCount_div_pow_thirteen_le n
  have h13 : (1 : ℝ) / (3 : ℝ) ^ n = (1 / 3 : ℝ) ^ n := by
    rw [one_div_pow]
  calc
    (maxThreeZeroSumFreeDensity 3 n) ^ 13
      ≤ (3 * ((capSetMonomialCount n : ℝ) / (3 : ℝ) ^ n)) ^ 13 := by gcongr
    _ = (3 : ℝ) ^ 13 * ((capSetMonomialCount n : ℝ) / (3 : ℝ) ^ n) ^ 13 := by rw [mul_pow]
    _ ≤ (3 : ℝ) ^ 13 * (1 / (3 : ℝ) ^ n) := by gcongr
    _ = (3 : ℝ) ^ 13 * (1 / 3 : ℝ) ^ n := by rw [h13]

/-- As `n → ∞`, the maximum `3`-zero-sum-free subset density in `(ℤ/3ℤ)^n` tends to `0`, in sharp
contrast with the constant limit `1 / 2` in `(ℤ/4ℤ)^n`. -/
theorem tendsto_maxThreeZeroSumFreeDensity_three :
    Filter.Tendsto (maxThreeZeroSumFreeDensity 3) Filter.atTop (nhds 0) := by
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ 13 * (1 / 3 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) < 1)).const_mul ((3 : ℝ) ^ 13)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow0) (ε ^ 13) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hrhs_lt : (3 : ℝ) ^ 13 * (1 / 3 : ℝ) ^ n < ε ^ 13 := by
    have hd := hN n hn
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hd
  have h13_lt : (maxThreeZeroSumFreeDensity 3 n) ^ 13 < ε ^ 13 :=
    (maxThreeZeroSumFreeDensity_three_pow_thirteen_le n).trans_lt hrhs_lt
  have hlt : maxThreeZeroSumFreeDensity 3 n < ε := by
    by_contra! hge
    have hle : ε ^ 13 ≤ (maxThreeZeroSumFreeDensity 3 n) ^ 13 := by gcongr
    linarith
  rw [Real.dist_0_eq_abs, abs_of_nonneg (maxThreeZeroSumFreeDensity_nonneg 3 n)]
  exact hlt

/-- Eventually as `n → ∞`, the maximum `3`-zero-sum-free subset density in `(ℤ/3ℤ)^n` is strictly
smaller than that in `(ℤ/4ℤ)^n`. -/
theorem eventually_maxThreeZeroSumFreeDensity_three_lt_four :
    ∀ᶠ n in Filter.atTop,
      maxThreeZeroSumFreeDensity 3 n < maxThreeZeroSumFreeDensity 4 n := by
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp tendsto_maxThreeZeroSumFreeDensity_three) (1 / 2) (by norm_num)
  refine Filter.eventually_atTop.mpr ⟨max N 2, fun n hn ↦ ?_⟩
  have hd := hN n (le_of_max_le_left hn)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (maxThreeZeroSumFreeDensity_nonneg 3 n)] at hd
  rwa [maxThreeZeroSumFreeDensity_four (le_of_max_le_right hn)]

end Papers.arxiv_2509_01735

end
