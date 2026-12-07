module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Sara Venturini,
   Francesco Tudisco, Francesco Rinaldi, "An Efficient Network-aware Direct Search Method for
   Influence Maximization", arXiv:2508.12164 (v2), https://arxiv.org/abs/2508.12164. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Influence Maximization Problem Formulation

Formalization of the Influence Maximization (IM) optimization formulation on a finite vertex
set `V`, including the cardinality-constrained feasible domain `Omega^B`, binary indicator
vectors, symmetric-difference `L^1` distance and `d`-neighborhoods, extreme barrier objective,
`d`-local optimality, and the exact reduction of the mixed-integer nonlinear program to binary
set optimization under nonnegative monotonicity.

## Main declarations

* `omegaB`, `mem_omegaB_iff`, `omegaB_card`, `omegaB_nonempty_iff`, `omegaB_nonempty`,
  `omegaBEquiv`: the collection of `B`-element seed subsets of `V` and its equivalence with
  `{0, 1}`-valued vectors summing to `B`.
* `binaryVec`, `sum_binaryVec`, `binaryVec_injective`: indicator embedding into `V → ℝ`.
* `l1Dist`, `sum_abs_sub_binaryVec_eq_l1Dist`, `l1Dist_eq_two_mul_sdiff_card`,
  `two_le_l1Dist_of_ne`, `l1Dist_eq_two_iff_swap`: Hamming/`L^1` metric on seed sets.
* `l1Neighborhood`, `mem_l1Neighborhood_iff`, `l1Neighborhood_card_two`:
  `L^1` balls in `omegaB` and exact cardinality `1 + B * (|V| - B)` for radius `2`.
* `extremeBarrier`, `IsDLocalMax`, `isDLocalMax_mono_radius`, `isDLocalMax_of_global_max`:
  `WithBot ℝ` extreme-barrier function and `d`-local maximality.
* `cumulativeInfluence`, `IsMINLPFeasible`, `isMINLPFeasible_iff_vec`,
  `minlp_binary_reduction`, `minlp_max_eq_binary_max`: MINLP formulation and binary reduction.
* `formulation_fin4_witness`: joint non-vacuity check on `Fin 4` with `B = 2`.

## Source correspondence

* Source: `main_arxiv.tex` (arXiv:2508.12164v2), Section 3.1
  (`\label{sec:prob_form}`, lines 125–176).
* Eqs. `(1)`–`(2)`: `cumulativeInfluence`, `isMINLPFeasible_iff_support_card`.
* Eq. `(3)` (`\eqref{minlp}`): `IsMINLPFeasible`, `isMINLPFeasible_iff_vec`.
* Eq. `(4)` (`\eqref{final}`): `minlp_binary_reduction`, `minlp_max_eq_binary_max`.
* Eq. `(5)` (`\Omega^B`): `omegaB`, `omegaB_card`, `omegaBEquiv`.
* Extreme barrier `s_{\Omega^B}`: `extremeBarrier`.
* Eq. `(6)` (`\eqref{neighborhood}`): `l1Neighborhood`, `two_le_l1Dist_of_ne`,
  `l1Dist_eq_two_iff_swap`, `l1Neighborhood_card_two`.
* Eq. `(7)` (`d`-local maximum): `IsDLocalMax`, `isDLocalMax_iff`, `isDLocalMax_mono_radius`.

## Formalization Notes

None for Section 3.1. Axioms: standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_12164

open Finset

/-! ### Feasible Domain `Omega^B` -/

/-- The discrete domain of all `B`-element seed subsets of a finite vertex set `V`. -/
def omegaB (V : Type*) [Fintype V] (B : ℕ) : Finset (Finset V) :=
  (Finset.univ : Finset V).powersetCard B

/-- Definitional unfolding of `omegaB`. -/
theorem omegaB_def (V : Type*) [Fintype V] (B : ℕ) :
    omegaB V B = (Finset.univ : Finset V).powersetCard B := by rfl

/-- Membership characterization for `omegaB`. -/
@[simp]
theorem mem_omegaB_iff {V : Type*} [Fintype V] {B : ℕ} {z : Finset V} :
    z ∈ omegaB V B ↔ z.card = B := by
  rw [omegaB_def, Finset.mem_powersetCard]; simp

/-- The cardinality of `omegaB V B` is `(|V| choose B)`. -/
theorem omegaB_card (V : Type*) [Fintype V] (B : ℕ) :
    (omegaB V B).card = Nat.choose (Fintype.card V) B := by
  rw [omegaB_def, Finset.card_powersetCard, Finset.card_univ]

/-- Nonemptiness characterization of `omegaB V B`. -/
theorem omegaB_nonempty_iff (V : Type*) [Fintype V] (B : ℕ) :
    (omegaB V B).Nonempty ↔ B ≤ Fintype.card V := by
  rw [omegaB_def, Finset.powersetCard_nonempty, Finset.card_univ]

/-- `omegaB V B` is nonempty whenever the budget does not exceed `|V|`. -/
theorem omegaB_nonempty {V : Type*} [Fintype V] {B : ℕ} (hB : B ≤ Fintype.card V) :
    (omegaB V B).Nonempty := (omegaB_nonempty_iff V B).mpr hB

/-- Equivalence between `omegaB V B` and binary vectors in `{0, 1}^V` summing to `B`,
capturing Eq. `(5)` (`\Omega^B = \{ z \in \{0, 1\}^n : \sum_j z_j = B \}`). -/
noncomputable def omegaBEquiv (V : Type*) [Fintype V] (B : ℕ) :
    omegaB V B ≃ { zv : V → ℝ // (∀ j, zv j = 0 ∨ zv j = 1) ∧ ∑ j : V, zv j = (B : ℝ) } where
  toFun z :=
    ⟨fun j ↦ @ite ℝ (j ∈ z.1) (Classical.propDecidable _) 1 0,
      fun j ↦ by by_cases hj : j ∈ z.1 <;> simp [hj],
      by
        classical
        have h : (fun j ↦ @ite ℝ (j ∈ z.1) (Classical.propDecidable _) 1 0) =
            fun j ↦ if j ∈ z.1 then (1 : ℝ) else 0 := by
          ext j; split_ifs <;> rfl
        rw [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
          mem_omegaB_iff.mp z.2]⟩
  invFun zv :=
    ⟨@Finset.filter V (fun j ↦ zv.1 j = 1)
        (Classical.decPred (fun j ↦ zv.1 j = 1)) Finset.univ, by
      rw [mem_omegaB_iff]
      have hsum :
          ((@Finset.filter V (fun j ↦ zv.1 j = 1)
              (Classical.decPred (fun j ↦ zv.1 j = 1)) Finset.univ).card : ℝ) =
            ∑ j : V, zv.1 j := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases zv.2.1 j with hj | hj <;> simp [hj]
      exact Nat.cast_injective (hsum.trans zv.2.2)⟩
  left_inv z := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : j ∈ z.1 <;> simp [hj]
  right_inv zv := by
    ext j
    rcases zv.2.1 j with hj | hj <;> simp [hj]

/-- Pointwise evaluation of `omegaBEquiv`. -/
@[simp]
theorem omegaBEquiv_apply {V : Type*} [Fintype V] [DecidableEq V] (B : ℕ)
    (z : omegaB V B) (j : V) :
    (omegaBEquiv V B z).1 j = if j ∈ z.1 then 1 else 0 := by
  change @ite ℝ (j ∈ z.1) (Classical.propDecidable _) 1 0 = if j ∈ z.1 then 1 else 0
  split_ifs <;> rfl

/-- Membership characterization for `(omegaBEquiv V B).symm`. -/
@[simp]
theorem mem_omegaBEquiv_symm {V : Type*} [Fintype V] (B : ℕ)
    (zv : { zv : V → ℝ // (∀ j, zv j = 0 ∨ zv j = 1) ∧ ∑ j : V, zv j = (B : ℝ) }) (j : V) :
    j ∈ ((omegaBEquiv V B).symm zv).1 ↔ zv.1 j = 1 := by
  change j ∈ @Finset.filter V (fun k ↦ zv.1 k = 1)
    (Classical.decPred (fun k ↦ zv.1 k = 1)) Finset.univ ↔ zv.1 j = 1
  simp

/-! ### Binary Indicator Vectors -/

/-- The binary indicator vector in `V → ℝ` associated with a seed set `S`. -/
def binaryVec {V : Type*} [DecidableEq V] (S : Finset V) (j : V) : ℝ :=
  if j ∈ S then 1 else 0

/-- Functional unfolding of `binaryVec`. -/
theorem binaryVec_def {V : Type*} [DecidableEq V] (S : Finset V) :
    binaryVec S = fun j ↦ if j ∈ S then (1 : ℝ) else 0 := by rfl

/-- Pointwise unfolding of `binaryVec`. -/
theorem binaryVec_apply {V : Type*} [DecidableEq V] (S : Finset V) (j : V) :
    binaryVec S j = if j ∈ S then 1 else 0 := by rfl

/-- Value of `binaryVec S` at a member of `S`. -/
@[simp]
theorem binaryVec_apply_of_mem {V : Type*} [DecidableEq V] {S : Finset V} {j : V}
    (hj : j ∈ S) : binaryVec S j = 1 := by
  rw [binaryVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Value of `binaryVec S` outside `S`. -/
@[simp]
theorem binaryVec_apply_of_notMem {V : Type*} [DecidableEq V] {S : Finset V} {j : V}
    (hj : j ∉ S) : binaryVec S j = 0 := by
  rw [binaryVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

/-- Every entry of `binaryVec S` is nonnegative. -/
theorem binaryVec_nonneg {V : Type*} [DecidableEq V] (S : Finset V) (j : V) :
    0 ≤ binaryVec S j := by by_cases hj : j ∈ S <;> simp [hj]

/-- Every entry of `binaryVec S` is at most `1`. -/
theorem binaryVec_le_one {V : Type*} [DecidableEq V] (S : Finset V) (j : V) :
    binaryVec S j ≤ 1 := by by_cases hj : j ∈ S <;> simp [hj]

/-- Every entry of `binaryVec S` is either `0` or `1`. -/
theorem binaryVec_zero_or_one {V : Type*} [DecidableEq V] (S : Finset V) (j : V) :
    binaryVec S j = 0 ∨ binaryVec S j = 1 := by by_cases hj : j ∈ S <;> simp [hj]

/-- Characterization of `binaryVec S j = 1`. -/
theorem binaryVec_eq_one_iff {V : Type*} [DecidableEq V] {S : Finset V} {j : V} :
    binaryVec S j = 1 ↔ j ∈ S := by by_cases hj : j ∈ S <;> simp [hj]

/-- Characterization of `binaryVec S j = 0`. -/
theorem binaryVec_eq_zero_iff {V : Type*} [DecidableEq V] {S : Finset V} {j : V} :
    binaryVec S j = 0 ↔ j ∉ S := by by_cases hj : j ∈ S <;> simp [hj]

/-- The sum of entries of `binaryVec S` equals the cardinality of `S`. -/
theorem sum_binaryVec {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ j : V, binaryVec S j = (S.card : ℝ) := by
  simp_rw [binaryVec_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The indicator map `binaryVec` is injective on `Finset V`. -/
theorem binaryVec_injective {V : Type*} [DecidableEq V] :
    Function.Injective (binaryVec (V := V)) := fun _ _ hST ↦ Finset.ext fun j ↦ by
  rw [← binaryVec_eq_one_iff, ← binaryVec_eq_one_iff, hST]

/-! ### `L^1` Distance on Subsets -/

/-- The `L^1` (Hamming) distance between two finite vertex sets. -/
def l1Dist {V : Type*} [DecidableEq V] (S T : Finset V) : ℕ :=
  (symmDiff S T).card

/-- Definitional unfolding of `l1Dist`. -/
theorem l1Dist_def {V : Type*} [DecidableEq V] (S T : Finset V) :
    l1Dist S T = (symmDiff S T).card := by rfl

/-- Symmetry of `l1Dist`. -/
theorem l1Dist_comm {V : Type*} [DecidableEq V] (S T : Finset V) :
    l1Dist S T = l1Dist T S := by rw [l1Dist_def, l1Dist_def, symmDiff_comm]

/-- Self-distance is zero. -/
@[simp]
theorem l1Dist_self {V : Type*} [DecidableEq V] (S : Finset V) :
    l1Dist S S = 0 := by rw [l1Dist_def, symmDiff_self]; simp

/-- `l1Dist S T` vanishes if and only if `S = T`. -/
@[simp]
theorem l1Dist_eq_zero_iff {V : Type*} [DecidableEq V] {S T : Finset V} :
    l1Dist S T = 0 ↔ S = T := by
  rw [l1Dist_def, Finset.card_eq_zero, Finset.symmDiff_eq_empty]

/-- Decomposition of `l1Dist` into the two one-sided set differences. -/
theorem l1Dist_eq_sdiff_add_sdiff {V : Type*} [DecidableEq V] (S T : Finset V) :
    l1Dist S T = (S \ T).card + (T \ S).card := by
  rw [l1Dist_def, Finset.symmDiff_def]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 (Finset.mem_sdiff.mp h₁).1)

/-- The `L^1` distance between binary indicator vectors agrees with `l1Dist`. -/
theorem sum_abs_sub_binaryVec_eq_l1Dist {V : Type*} [Fintype V] [DecidableEq V]
    (S T : Finset V) :
    ∑ j : V, |binaryVec S j - binaryVec T j| = (l1Dist S T : ℝ) := by
  have hterm : ∀ j : V,
      |binaryVec S j - binaryVec T j| = if j ∈ symmDiff S T then (1 : ℝ) else 0 := fun j ↦ by
    by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;>
      simp [Finset.mem_symmDiff, hjS, hjT]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, l1Dist_def]

/-- Equal-size sets have `l1Dist` equal to twice the size of their set difference. -/
theorem l1Dist_eq_two_mul_sdiff_card {V : Type*} [DecidableEq V] {S T : Finset V}
    (h : S.card = T.card) : l1Dist S T = 2 * (S \ T).card := by
  have h1 := Finset.card_sdiff_add_card_inter S T
  have h2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at h2
  have hsdiff : (S \ T).card = (T \ S).card := by omega
  rw [l1Dist_eq_sdiff_add_sdiff, ← hsdiff, two_mul]

/-- Distinct subsets of equal cardinality have `l1Dist` at least `2`. -/
theorem two_le_l1Dist_of_card_eq {V : Type*} [DecidableEq V] {S T : Finset V}
    (h : S.card = T.card) (hne : S ≠ T) : 2 ≤ l1Dist S T := by
  have hpos : 0 < (S \ T).card := by
    rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp h.ge)
  rw [l1Dist_eq_two_mul_sdiff_card h]; omega

/-- Distinct elements of `omegaB V B` have `L^1` distance at least `2`. -/
theorem two_le_l1Dist_of_ne {V : Type*} [Fintype V] [DecidableEq V] {B : ℕ}
    {S T : Finset V} (hS : S ∈ omegaB V B) (hT : T ∈ omegaB V B) (hne : S ≠ T) :
    2 ≤ l1Dist S T := by
  rw [mem_omegaB_iff] at hS hT
  exact two_le_l1Dist_of_card_eq (hS.trans hT.symm) hne

/-- Two `B`-element sets have `L^1` distance `2` iff one arises by a single-element swap. -/
theorem l1Dist_eq_two_iff_swap {V : Type*} [DecidableEq V] {B : ℕ} {S T : Finset V}
    (hS : S.card = B) (hT : T.card = B) :
    l1Dist S T = 2 ↔ ∃ a ∈ T, ∃ b ∉ T, S = insert b (T.erase a) := by
  have hcard : S.card = T.card := hS.trans hT.symm
  constructor
  · intro hdist
    have hsdiff1 : (S \ T).card = 1 := by
      rw [l1Dist_eq_two_mul_sdiff_card hcard] at hdist; omega
    have ht1 : (T \ S).card = 1 := by
      have hsum := l1Dist_eq_sdiff_add_sdiff S T
      rw [l1Dist_eq_two_mul_sdiff_card hcard] at hsum; omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsdiff1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ht1
    have hbST := Finset.mem_sdiff.mp (hb ▸ Finset.mem_singleton_self b)
    have haTS := Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)
    refine ⟨a, haTS.1, b, hbST.2, Finset.ext fun x ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hxS
      by_cases hxT : x ∈ T
      · exact Or.inr ⟨fun hxa ↦ haTS.2 (hxa ▸ hxS), hxT⟩
      · left
        have hx : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hxS, hxT⟩
        rwa [hb, Finset.mem_singleton] at hx
    · rintro (rfl | ⟨hxa, hxT⟩)
      · exact hbST.1
      · by_contra hxS
        have hx : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
        rw [ha, Finset.mem_singleton] at hx
        exact hxa hx
  · rintro ⟨a, _, b, hbT, rfl⟩
    have hsd : insert b (T.erase a) \ T = {b} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | ⟨_, hxT⟩, hxT'⟩; exacts [rfl, False.elim (hxT' hxT)],
        by rintro rfl; exact ⟨Or.inl rfl, hbT⟩⟩
    rw [l1Dist_eq_two_mul_sdiff_card hcard, hsd, Finset.card_singleton]

/-! ### `L^1` Neighborhoods in `Omega^B` -/

/-- The `d`-neighborhood of `z` in `omegaB V B` with respect to `l1Dist`. -/
def l1Neighborhood (V : Type*) [Fintype V] [DecidableEq V] (B : ℕ)
    (z : Finset V) (d : ℕ) : Finset (Finset V) :=
  (omegaB V B).filter (fun y ↦ l1Dist y z ≤ d)

/-- Definitional unfolding of `l1Neighborhood`. -/
theorem l1Neighborhood_def (V : Type*) [Fintype V] [DecidableEq V] (B : ℕ)
    (z : Finset V) (d : ℕ) :
    l1Neighborhood V B z d = (omegaB V B).filter (fun y ↦ l1Dist y z ≤ d) := by rfl

/-- Membership characterization for `l1Neighborhood`. -/
@[simp]
theorem mem_l1Neighborhood_iff {V : Type*} [Fintype V] [DecidableEq V] {B : ℕ}
    {z y : Finset V} {d : ℕ} :
    y ∈ l1Neighborhood V B z d ↔ y ∈ omegaB V B ∧ l1Dist y z ≤ d := by
  rw [l1Neighborhood_def, Finset.mem_filter]

/-- Every element of `l1Neighborhood V B z d` lies in `omegaB V B`. -/
theorem l1Neighborhood_subset_omegaB (V : Type*) [Fintype V] [DecidableEq V] (B : ℕ)
    (z : Finset V) (d : ℕ) :
    l1Neighborhood V B z d ⊆ omegaB V B := by
  rw [l1Neighborhood_def]; exact Finset.filter_subset _ _

/-- Any point of `omegaB V B` belongs to its own `d`-neighborhood. -/
theorem self_mem_l1Neighborhood {V : Type*} [Fintype V] [DecidableEq V] {B : ℕ}
    {z : Finset V} (hz : z ∈ omegaB V B) (d : ℕ) :
    z ∈ l1Neighborhood V B z d := mem_l1Neighborhood_iff.mpr ⟨hz, by simp⟩

/-- Neighborhoods are monotone in the radius `d`. -/
theorem l1Neighborhood_mono (V : Type*) [Fintype V] [DecidableEq V] (B : ℕ)
    (z : Finset V) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    l1Neighborhood V B z d₁ ⊆ l1Neighborhood V B z d₂ := fun _ hy ↦ by
  rw [mem_l1Neighborhood_iff] at hy ⊢; exact ⟨hy.1, hy.2.trans hd⟩

/-- For radius `d ≤ 1`, the neighborhood of `z ∈ omegaB V B` is the singleton `{z}`. -/
theorem l1Neighborhood_le_one {V : Type*} [Fintype V] [DecidableEq V] {B : ℕ}
    {z : Finset V} (hz : z ∈ omegaB V B) {d : ℕ} (hd : d ≤ 1) :
    l1Neighborhood V B z d = {z} := by
  ext y
  rw [mem_l1Neighborhood_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hy, hdist⟩ ↦ ?_, fun h ↦ h.symm ▸ ⟨hz, by simp⟩⟩
  by_contra hne
  have h2 : 2 ≤ l1Dist y z := two_le_l1Dist_of_ne hy hz hne
  omega

/-- Exact cardinality of the `2`-neighborhood of `z ∈ omegaB V B`: `1 + B * (|V| - B)`. -/
theorem l1Neighborhood_card_two {V : Type*} [Fintype V] [DecidableEq V] {B : ℕ}
    {z : Finset V} (hz : z ∈ omegaB V B) :
    (l1Neighborhood V B z 2).card = 1 + B * (Fintype.card V - B) := by
  have hzCard : z.card = B := mem_omegaB_iff.mp hz
  let swapFn : V × V → Finset V := fun p ↦ insert p.2 (z.erase p.1)
  let swapPairs : Finset (V × V) := z ×ˢ (Finset.univ \ z)
  have hEq : l1Neighborhood V B z 2 = insert z (swapPairs.image swapFn) := by
    ext y
    simp only [mem_l1Neighborhood_iff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_omegaB_iff,
      swapPairs, swapFn]
    constructor
    · rintro ⟨hyCard, hdist⟩
      by_cases hyz : y = z
      · exact Or.inl hyz
      · right
        have h2 : 2 ≤ l1Dist y z := two_le_l1Dist_of_card_eq (hyCard.trans hzCard.symm) hyz
        obtain ⟨a, ha, b, hb, hy⟩ :=
          (l1Dist_eq_two_iff_swap hyCard hzCard).mp (by omega)
        exact ⟨(a, b), ⟨ha, hb⟩, hy.symm⟩
    · rintro (rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
      · exact ⟨hzCard, by simp⟩
      · have hbErase : b ∉ z.erase a := fun h ↦ hb (Finset.erase_subset a z h)
        have hyCard : (insert b (z.erase a)).card = B := by
          rw [Finset.card_insert_of_notMem hbErase, Finset.card_erase_of_mem ha, hzCard]
          have hpos : 0 < B := hzCard ▸ Finset.card_pos.mpr ⟨a, ha⟩
          omega
        exact ⟨hyCard, ((l1Dist_eq_two_iff_swap hyCard hzCard).mpr ⟨a, ha, b, hb, rfl⟩).le⟩
  have hzNotMem : z ∉ swapPairs.image swapFn := by
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_exists, not_and, swapPairs, swapFn]
    intro p hab heq
    exact hab.2 (heq ▸ Finset.mem_insert_self p.2 (z.erase p.1))
  have hInj : Set.InjOn swapFn (swapPairs : Set (V × V)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, swapPairs] at h₁ h₂
    have hsdiffB : ∀ a b, b ∉ z → swapFn (a, b) \ z = {b} := fun a b hb ↦ by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton, swapFn]
      exact ⟨by rintro ⟨rfl | ⟨_, hx⟩, hx'⟩; exacts [rfl, False.elim (hx' hx)],
        by rintro rfl; exact ⟨Or.inl rfl, hb⟩⟩
    have hsdiffA : ∀ a b, a ∈ z → b ∉ z → z \ swapFn (a, b) = {a} := fun a b ha hb ↦ by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton, swapFn]
      refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, by
        rintro rfl; exact ⟨ha, by rintro (rfl | ⟨hne, _⟩); exacts [hb ha, hne rfl]⟩⟩
      by_contra hxa; exact hnot (Or.inr ⟨hxa, hx⟩)
    have hbEq : ({b₁} : Finset V) = {b₂} := by
      rw [← hsdiffB a₁ b₁ h₁.2, ← hsdiffB a₂ b₂ h₂.2, heq]
    have haEq : ({a₁} : Finset V) = {a₂} := by
      rw [← hsdiffA a₁ b₁ h₁.1 h₁.2, ← hsdiffA a₂ b₂ h₂.1 h₂.2, heq]
    rw [Finset.singleton_injective haEq, Finset.singleton_injective hbEq]
  rw [hEq, Finset.card_insert_of_notMem hzNotMem, Finset.card_image_of_injOn hInj]
  simp only [swapPairs, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ z),
    Finset.card_univ, hzCard]
  ring

/-! ### Extreme Barrier and `d`-Local Optimality -/

/-- Extreme barrier extension of `s : Finset V → ℝ` outside `omegaB V B` using `⊥ : WithBot ℝ`. -/
def extremeBarrier {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B : ℕ)
    (z : Finset V) : WithBot ℝ :=
  if z ∈ omegaB V B then (s z : WithBot ℝ) else ⊥

/-- Functional unfolding of `extremeBarrier`. -/
theorem extremeBarrier_def {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B : ℕ) :
    extremeBarrier s B = fun z ↦ if z ∈ omegaB V B then (s z : WithBot ℝ) else ⊥ := by rfl

/-- Pointwise unfolding of `extremeBarrier`. -/
theorem extremeBarrier_apply {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    (B : ℕ) (z : Finset V) :
    extremeBarrier s B z = if z ∈ omegaB V B then (s z : WithBot ℝ) else ⊥ := by rfl

/-- On `omegaB V B`, `extremeBarrier s B z` coerces `s z` into `WithBot ℝ`. -/
@[simp]
theorem extremeBarrier_of_mem {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    {B : ℕ} {z : Finset V} (hz : z ∈ omegaB V B) :
    extremeBarrier s B z = (s z : WithBot ℝ) := by
  rw [extremeBarrier_apply, ite_eq_left_iff.mpr fun h ↦ absurd hz h]

/-- Outside `omegaB V B`, `extremeBarrier s B z` equals `⊥`. -/
@[simp]
theorem extremeBarrier_of_notMem {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    {B : ℕ} {z : Finset V} (hz : z ∉ omegaB V B) :
    extremeBarrier s B z = ⊥ := by
  rw [extremeBarrier_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Order comparison for `extremeBarrier` values. -/
theorem extremeBarrier_le_iff {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    (B : ℕ) {y z : Finset V} :
    extremeBarrier s B y ≤ extremeBarrier s B z ↔
      y ∉ omegaB V B ∨ (y ∈ omegaB V B ∧ z ∈ omegaB V B ∧ s y ≤ s z) := by
  by_cases hy : y ∈ omegaB V B <;> by_cases hz : z ∈ omegaB V B <;>
    simp [hy, hz, WithBot.coe_le_coe]

/-- A set `z` is a `d`-local maximum of `s` over `omegaB V B` when it maximizes `extremeBarrier`
over its `L^1` `d`-neighborhood. -/
def IsDLocalMax {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (z : Finset V) : Prop :=
  z ∈ omegaB V B ∧ ∀ y ∈ l1Neighborhood V B z d, extremeBarrier s B y ≤ extremeBarrier s B z

/-- Definitional unfolding of `IsDLocalMax`. -/
theorem isDLocalMax_def {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    (B d : ℕ) (z : Finset V) :
    IsDLocalMax s B d z ↔
      z ∈ omegaB V B ∧
        ∀ y ∈ l1Neighborhood V B z d, extremeBarrier s B y ≤ extremeBarrier s B z := by rfl

/-- Real-valued characterization of `IsDLocalMax` over `omegaB V B`. -/
theorem isDLocalMax_iff {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {z : Finset V} :
    IsDLocalMax s B d z ↔ z ∈ omegaB V B ∧ ∀ y ∈ omegaB V B, l1Dist y z ≤ d → s y ≤ s z := by
  rw [isDLocalMax_def]
  refine ⟨fun ⟨hz, hmax⟩ ↦ ⟨hz, fun y hy hdist ↦ ?_⟩, fun ⟨hz, hmax⟩ ↦ ⟨hz, fun y hy ↦ ?_⟩⟩
  · have hle := hmax y (mem_l1Neighborhood_iff.mpr ⟨hy, hdist⟩)
    rwa [extremeBarrier_of_mem s hy, extremeBarrier_of_mem s hz, WithBot.coe_le_coe] at hle
  · rw [mem_l1Neighborhood_iff] at hy
    rw [extremeBarrier_of_mem s hy.1, extremeBarrier_of_mem s hz, WithBot.coe_le_coe]
    exact hmax y hy.1 hy.2

/-- Local maximality is antitone in the neighborhood radius `d`. -/
theorem isDLocalMax_mono_radius {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d₁ d₂ : ℕ} {z : Finset V} (hd : d₁ ≤ d₂) (hz : IsDLocalMax s B d₂ z) :
    IsDLocalMax s B d₁ z := by
  rw [isDLocalMax_def] at hz ⊢
  exact ⟨hz.1, fun y hy ↦ hz.2 y (l1Neighborhood_mono V B z hd hy)⟩

/-- Any global maximizer on `omegaB V B` is a `d`-local maximum for every radius `d`. -/
theorem isDLocalMax_of_global_max {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {z : Finset V} (hz : z ∈ omegaB V B) (hmax : ∀ y ∈ omegaB V B, s y ≤ s z) :
    IsDLocalMax s B d z :=
  isDLocalMax_iff.mpr ⟨hz, fun y hy _ ↦ hmax y hy⟩

/-- Every `z ∈ omegaB V B` is trivially a `d`-local maximum for `d ≤ 1`. -/
theorem isDLocalMax_of_le_one {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    {B d : ℕ} {z : Finset V} (hz : z ∈ omegaB V B) (hd : d ≤ 1) :
    IsDLocalMax s B d z := by
  rw [isDLocalMax_def]
  refine ⟨hz, fun y hy ↦ ?_⟩
  rw [l1Neighborhood_le_one hz hd, Finset.mem_singleton] at hy
  subst hy; exact le_rfl

/-- Characterization of `2`-local maximality at `z ∈ omegaB V B` via single-element swaps. -/
theorem isDLocalMax_two_iff_swap {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B : ℕ} {z : Finset V} (hz : z ∈ omegaB V B) :
    IsDLocalMax s B 2 z ↔ ∀ a ∈ z, ∀ b ∉ z, s (insert b (z.erase a)) ≤ s z := by
  rw [isDLocalMax_iff]
  have hzCard : z.card = B := mem_omegaB_iff.mp hz
  constructor
  · intro h a ha b hb
    have hbErase : b ∉ z.erase a := fun hmem ↦ hb (Finset.erase_subset a z hmem)
    have hcard : (insert b (z.erase a)).card = B := by
      rw [Finset.card_insert_of_notMem hbErase, Finset.card_erase_of_mem ha, hzCard]
      have hpos : 0 < B := hzCard ▸ Finset.card_pos.mpr ⟨a, ha⟩
      omega
    have hdist : l1Dist (insert b (z.erase a)) z = 2 :=
      (l1Dist_eq_two_iff_swap hcard hzCard).mpr ⟨a, ha, b, hb, rfl⟩
    exact h.2 _ (mem_omegaB_iff.mpr hcard) hdist.le
  · intro hswap
    refine ⟨hz, fun y hy hdist ↦ ?_⟩
    by_cases hyz : y = z
    · subst hyz; exact le_rfl
    · have h2 : 2 ≤ l1Dist y z := two_le_l1Dist_of_ne hy hz hyz
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        (l1Dist_eq_two_iff_swap (mem_omegaB_iff.mp hy) hzCard).mp (by omega)
      exact hswap a ha b hb

/-! ### MINLP Formulation and Reduction to Binary Optimization -/

/-- Cumulative influence across the network as the sum of node-level influence functions. -/
def cumulativeInfluence {V : Type*} [Fintype V] (sNode : V → (V → ℝ) → ℝ) (x : V → ℝ) : ℝ :=
  ∑ j : V, sNode j x

/-- Definitional unfolding of `cumulativeInfluence`. -/
theorem cumulativeInfluence_def {V : Type*} [Fintype V] (sNode : V → (V → ℝ) → ℝ) :
    cumulativeInfluence sNode = fun x ↦ ∑ j : V, sNode j x := by rfl

/-- Evaluation of `cumulativeInfluence` at an initial state `x`. -/
@[simp]
theorem cumulativeInfluence_apply {V : Type*} [Fintype V] (sNode : V → (V → ℝ) → ℝ)
    (x : V → ℝ) : cumulativeInfluence sNode x = ∑ j : V, sNode j x := by rfl

/-- Feasibility predicate for the mixed-integer nonlinear program over continuous initial
levels `x : V → ℝ` and binary seed selection `z : Finset V`. -/
def IsMINLPFeasible {V : Type*} [DecidableEq V] (l₀ h₀ : V → ℝ) (B : ℕ)
    (x : V → ℝ) (z : Finset V) : Prop :=
  z.card ≤ B ∧ ∀ j, (if j ∈ z then l₀ j else 0) ≤ x j ∧ x j ≤ (if j ∈ z then h₀ j else 0)

/-- Definitional unfolding of `IsMINLPFeasible`. -/
theorem isMINLPFeasible_def {V : Type*} [DecidableEq V] (l₀ h₀ : V → ℝ) (B : ℕ)
    (x : V → ℝ) (z : Finset V) :
    IsMINLPFeasible l₀ h₀ B x z ↔
      z.card ≤ B ∧
        ∀ j, (if j ∈ z then l₀ j else 0) ≤ x j ∧ x j ≤ (if j ∈ z then h₀ j else 0) := by rfl

/-- Equivalence between `IsMINLPFeasible` and the `binaryVec` vector constraints. -/
theorem isMINLPFeasible_iff_binaryVec {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {x : V → ℝ} {z : Finset V} :
    IsMINLPFeasible l₀ h₀ B x z ↔
      ∑ j : V, binaryVec z j ≤ (B : ℝ) ∧
        ∀ j, l₀ j * binaryVec z j ≤ x j ∧ x j ≤ h₀ j * binaryVec z j := by
  rw [isMINLPFeasible_def, sum_binaryVec, Nat.cast_le]
  have hmul : ∀ j,
      (if j ∈ z then l₀ j else 0) = l₀ j * binaryVec z j ∧
      (if j ∈ z then h₀ j else 0) = h₀ j * binaryVec z j := fun j ↦ by
    by_cases hj : j ∈ z <;> simp [hj]
  simp_rw [fun j ↦ (hmul j).1, fun j ↦ (hmul j).2]

/-- Equivalence between existence of a feasible seed set `z` and feasibility of a binary
decision vector `zv : V → ℝ` taking values in `{0, 1}`. -/
theorem isMINLPFeasible_iff_vec {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {x : V → ℝ} :
    (∃ z : Finset V, IsMINLPFeasible l₀ h₀ B x z) ↔
      ∃ zv : V → ℝ, (∀ j, zv j = 0 ∨ zv j = 1) ∧ ∑ j : V, zv j ≤ (B : ℝ) ∧
        ∀ j, l₀ j * zv j ≤ x j ∧ x j ≤ h₀ j * zv j := by
  constructor
  · rintro ⟨z, hz⟩
    rw [isMINLPFeasible_iff_binaryVec] at hz
    exact ⟨binaryVec z, binaryVec_zero_or_one z, hz.1, hz.2⟩
  · rintro ⟨zv, h01, hsum, hbound⟩
    classical
    let z : Finset V := Finset.univ.filter (fun j ↦ zv j = 1)
    have hbv : ∀ j, binaryVec z j = zv j := fun j ↦ by
      rcases h01 j with hj | hj
      · rw [binaryVec_apply_of_notMem (by simp [z, hj]), hj]
      · rw [binaryVec_apply_of_mem (by simp [z, hj]), hj]
    refine ⟨z, isMINLPFeasible_iff_binaryVec.mpr ⟨?_, fun j ↦ ?_⟩⟩
    · simpa [hbv] using hsum
    · simpa [hbv j] using hbound j

/-- When `0 < l₀ j ≤ h₀ j`, MINLP feasibility is equivalent to the support cardinality bound
together with the semi-continuous interval constraint `x j ∈ {0} ∪ [l₀ j, h₀ j]`. -/
theorem isMINLPFeasible_iff_support_card {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {x : V → ℝ} (hl : ∀ j, 0 < l₀ j) :
    (∃ z : Finset V, IsMINLPFeasible l₀ h₀ B x z) ↔
      (Finset.univ.filter (fun j ↦ 0 < x j)).card ≤ B ∧
        ∀ j, x j = 0 ∨ (l₀ j ≤ x j ∧ x j ≤ h₀ j) := by
  constructor
  · rintro ⟨z, hcard, hbound⟩
    have hsupp : Finset.univ.filter (fun j ↦ 0 < x j) = z := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hj := hbound j
      by_cases hjz : j ∈ z <;> simp only [hjz, ↓reduceIte] at hj
      · exact ⟨fun _ ↦ hjz, fun _ ↦ (hl j).trans_le hj.1⟩
      · exact ⟨fun hpos ↦ False.elim (hpos.not_ge hj.2), fun hmem ↦ False.elim (hjz hmem)⟩
    refine ⟨hsupp ▸ hcard, fun j ↦ ?_⟩
    have hj := hbound j
    by_cases hjz : j ∈ z <;> simp only [hjz, ↓reduceIte] at hj
    · exact Or.inr hj
    · exact Or.inl (le_antisymm hj.2 hj.1)
  · rintro ⟨hcard, hdom⟩
    refine ⟨Finset.univ.filter (fun j ↦ 0 < x j), hcard, fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdom j with hx0 | hxb
    · simp [hx0]
    · simp [(hl j).trans_le hxb.1, hxb]

/-- Any MINLP-feasible point `(x, z)` is nonnegative and componentwise dominated by
`h₀ ⊙ binaryVec z'` for some `z' ∈ omegaB V B`, hence has objective bounded by that of `z'`. -/
theorem exists_omegaB_dominating_of_isMINLPFeasible {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {s : (V → ℝ) → ℝ}
    (hl : ∀ j, 0 < l₀ j) (hlh : ∀ j, l₀ j ≤ h₀ j) (hB : B ≤ Fintype.card V)
    (hs : MonotoneOn s {u : V → ℝ | ∀ j, 0 ≤ u j})
    {x : V → ℝ} {z : Finset V} (hfeas : IsMINLPFeasible l₀ h₀ B x z) :
    ∃ z' ∈ omegaB V B,
      (∀ j, x j ≤ h₀ j * binaryVec z' j) ∧ s x ≤ s (fun j ↦ h₀ j * binaryVec z' j) := by
  rcases hfeas with ⟨hzB, hbound⟩
  have hdiffCard : B - z.card ≤ (Finset.univ \ z).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ z), Finset.card_univ]; omega
  obtain ⟨t, htSub, htCard⟩ := Finset.exists_subset_card_eq hdiffCard
  let z' : Finset V := z ∪ t
  have hdisj : Disjoint z t :=
    Finset.disjoint_left.mpr fun j hjz hjt ↦ (Finset.mem_sdiff.mp (htSub hjt)).2 hjz
  have hz'Mem : z' ∈ omegaB V B := by
    rw [mem_omegaB_iff, Finset.card_union_of_disjoint hdisj, htCard]; omega
  have hxNonneg : ∀ j, 0 ≤ x j := fun j ↦ by
    have hj := (hbound j).1
    by_cases hjz : j ∈ z <;> simp only [hjz, ↓reduceIte] at hj
    · exact (hl j).le.trans hj
    · exact hj
  have hdom : ∀ j, x j ≤ h₀ j * binaryVec z' j := fun j ↦ by
    have hj2 := (hbound j).2
    by_cases hjz : j ∈ z <;> simp only [hjz, ↓reduceIte] at hj2
    · rw [binaryVec_apply_of_mem (Finset.mem_union_left t hjz), mul_one]; exact hj2
    · rw [le_antisymm hj2 (hxNonneg j)]
      exact mul_nonneg ((hl j).le.trans (hlh j)) (binaryVec_nonneg z' j)
  exact ⟨z', hz'Mem, hdom, hs hxNonneg (fun j ↦ (hxNonneg j).trans (hdom j)) hdom⟩

/-- Every `z' ∈ omegaB V B` induces a MINLP-feasible pair `(h₀ ⊙ binaryVec z', z')`. -/
theorem isMINLPFeasible_upper_of_mem_omegaB {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} (hlh : ∀ j, l₀ j ≤ h₀ j)
    {z' : Finset V} (hz' : z' ∈ omegaB V B) :
    IsMINLPFeasible l₀ h₀ B (fun j ↦ h₀ j * binaryVec z' j) z' := by
  refine ⟨(mem_omegaB_iff.mp hz').le, fun j ↦ ?_⟩
  by_cases hj : j ∈ z' <;> simp [hj, hlh j]

/-- Reduction of the MINLP to binary maximization over `omegaB V B`. -/
theorem minlp_binary_reduction {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {s : (V → ℝ) → ℝ}
    (hl : ∀ j, 0 < l₀ j) (hlh : ∀ j, l₀ j ≤ h₀ j) (hB : B ≤ Fintype.card V)
    (hs : MonotoneOn s {u : V → ℝ | ∀ j, 0 ≤ u j}) :
    (∀ x z, IsMINLPFeasible l₀ h₀ B x z →
      ∃ z' ∈ omegaB V B,
        (∀ j, x j ≤ h₀ j * binaryVec z' j) ∧
        s x ≤ s (fun j ↦ h₀ j * binaryVec z' j)) ∧
    (∀ z' ∈ omegaB V B,
      IsMINLPFeasible l₀ h₀ B (fun j ↦ h₀ j * binaryVec z' j) z') :=
  ⟨fun _ _ hfeas ↦ exists_omegaB_dominating_of_isMINLPFeasible hl hlh hB hs hfeas,
   fun _ hz' ↦ isMINLPFeasible_upper_of_mem_omegaB hlh hz'⟩

/-- There exists a global maximizer in `omegaB V B` for any real-valued objective. -/
theorem exists_global_max_omegaB {V : Type*} [Fintype V] {B : ℕ}
    (hB : B ≤ Fintype.card V) (f : Finset V → ℝ) :
    ∃ zStar ∈ omegaB V B, ∀ z ∈ omegaB V B, f z ≤ f zStar :=
  Finset.exists_max_image (omegaB V B) f (omegaB_nonempty hB)

/-- The finite maximum of the binary objective over `omegaB V B` is the greatest MINLP
objective value. -/
theorem minlp_isGreatest_binary_max {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {s : (V → ℝ) → ℝ}
    (hl : ∀ j, 0 < l₀ j) (hlh : ∀ j, l₀ j ≤ h₀ j) (hB : B ≤ Fintype.card V)
    (hs : MonotoneOn s {u : V → ℝ | ∀ j, 0 ≤ u j}) :
    IsGreatest
      {r : ℝ | ∃ x z, IsMINLPFeasible l₀ h₀ B x z ∧ s x = r}
      ((omegaB V B).sup' (omegaB_nonempty hB)
        (fun z ↦ s (fun j ↦ h₀ j * binaryVec z j))) := by
  let f : Finset V → ℝ := fun z ↦ s (fun j ↦ h₀ j * binaryVec z j)
  constructor
  · obtain ⟨zStar, hzStar, hmax⟩ := exists_global_max_omegaB hB f
    have hsup : f zStar = (omegaB V B).sup' (omegaB_nonempty hB) f :=
      le_antisymm (Finset.le_sup' f hzStar) (Finset.sup'_le _ f hmax)
    exact ⟨fun j ↦ h₀ j * binaryVec zStar j, zStar,
      isMINLPFeasible_upper_of_mem_omegaB hlh hzStar, hsup⟩
  · rintro r ⟨x, z, hfeas, rfl⟩
    obtain ⟨z', hz', _, hle⟩ :=
      exists_omegaB_dominating_of_isMINLPFeasible hl hlh hB hs hfeas
    exact hle.trans (Finset.le_sup' f hz')

/-- The supremum of the MINLP equals the finite maximum of the reduced binary problem over
`omegaB V B`. -/
theorem minlp_max_eq_binary_max {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {s : (V → ℝ) → ℝ}
    (hl : ∀ j, 0 < l₀ j) (hlh : ∀ j, l₀ j ≤ h₀ j) (hB : B ≤ Fintype.card V)
    (hs : MonotoneOn s {u : V → ℝ | ∀ j, 0 ≤ u j}) :
    sSup {r : ℝ | ∃ x z, IsMINLPFeasible l₀ h₀ B x z ∧ s x = r} =
      (omegaB V B).sup' (omegaB_nonempty hB)
        (fun z ↦ s (fun j ↦ h₀ j * binaryVec z j)) :=
  (minlp_isGreatest_binary_max hl hlh hB hs).csSup_eq

/-- The supremum of the MINLP `\eqref{minlp}` equals the supremum of the reduced binary vector
problem `\eqref{final}` over `{ z ∈ {0, 1}^V : ∑_j z_j = B }`. -/
theorem minlp_max_eq_binaryVec_max {V : Type*} [Fintype V] [DecidableEq V]
    {l₀ h₀ : V → ℝ} {B : ℕ} {s : (V → ℝ) → ℝ}
    (hl : ∀ j, 0 < l₀ j) (hlh : ∀ j, l₀ j ≤ h₀ j) (hB : B ≤ Fintype.card V)
    (hs : MonotoneOn s {u : V → ℝ | ∀ j, 0 ≤ u j}) :
    sSup {r : ℝ | ∃ x z, IsMINLPFeasible l₀ h₀ B x z ∧ s x = r} =
      sSup {r : ℝ | ∃ zv : V → ℝ,
        (∀ j, zv j = 0 ∨ zv j = 1) ∧ ∑ j : V, zv j = (B : ℝ) ∧
          s (fun j ↦ h₀ j * zv j) = r} := by
  have hset :
      {r : ℝ | ∃ zv : V → ℝ,
        (∀ j, zv j = 0 ∨ zv j = 1) ∧ ∑ j : V, zv j = (B : ℝ) ∧
          s (fun j ↦ h₀ j * zv j) = r} =
      {r : ℝ | ∃ z ∈ omegaB V B, s (fun j ↦ h₀ j * binaryVec z j) = r} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨zv, h01, hsum, rfl⟩
      let z := (omegaBEquiv V B).symm ⟨zv, h01, hsum⟩
      have hzv : ∀ j, binaryVec z.1 j = zv j := fun j ↦ by
        rcases h01 j with hj | hj
        · rw [binaryVec_apply_of_notMem (by simp [z, hj]), hj]
        · rw [binaryVec_apply_of_mem (by simp [z, hj]), hj]
      refine ⟨z.1, z.2, ?_⟩
      congr 1; ext j; rw [hzv j]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨binaryVec z, binaryVec_zero_or_one z,
        by rw [sum_binaryVec, mem_omegaB_iff.mp hz], rfl⟩
  have hgreatest :
      IsGreatest
        {r : ℝ | ∃ z ∈ omegaB V B, s (fun j ↦ h₀ j * binaryVec z j) = r}
        ((omegaB V B).sup' (omegaB_nonempty hB)
          (fun z ↦ s (fun j ↦ h₀ j * binaryVec z j))) := by
    let f : Finset V → ℝ := fun z ↦ s (fun j ↦ h₀ j * binaryVec z j)
    refine ⟨?_, ?_⟩
    · obtain ⟨zStar, hzStar, hmax⟩ := exists_global_max_omegaB hB f
      exact ⟨zStar, hzStar, le_antisymm (Finset.le_sup' f hzStar) (Finset.sup'_le _ f hmax)⟩
    · rintro r ⟨z, hz, rfl⟩
      exact Finset.le_sup' f hz
  rw [minlp_max_eq_binary_max hl hlh hB hs, hset, hgreatest.csSup_eq]

/-! ### Non-Vacuity Witness on `Fin 4` -/

/-- Joint non-vacuity witness on `V = Fin 4`, `B = 2` verifying `omegaB_card`, the swap
characterization of `l1Dist = 2`, `l1Neighborhood_card_two`, strict `2`-local maximality vs.
global maximality (`IsDLocalMax`), `minlp_binary_reduction`, and `minlp_max_eq_binary_max`
on non-constant data with `0 < l₀ < h₀` and nonlinear `s` monotone on nonnegative vectors. -/
theorem formulation_fin4_witness :
    let l₀ : Fin 4 → ℝ := fun _ ↦ 1 / 2
    let h₀ : Fin 4 → ℝ := fun j ↦ if j.val < 2 then 1 else 2
    let s : (Fin 4 → ℝ) → ℝ := fun x ↦ 3 * (x 0 * x 1) + (x 2 * x 3)
    let sBin : Finset (Fin 4) → ℝ := fun z ↦ s (fun j ↦ h₀ j * binaryVec z j)
    let z₁ : Finset (Fin 4) := {0, 1}
    let z₂ : Finset (Fin 4) := {0, 2}
    let zStar : Finset (Fin 4) := {2, 3}
    let xFeas : Fin 4 → ℝ := fun j ↦ if j = 0 then 3 / 4 else 0
    (omegaB (Fin 4) 2).card = 6 ∧
    l1Dist z₂ z₁ = 2 ∧
    (l1Neighborhood (Fin 4) 2 z₁ 2).card = 5 ∧
    IsDLocalMax sBin 2 2 z₁ ∧
    ¬ IsDLocalMax sBin 2 4 z₁ ∧
    IsDLocalMax sBin 2 4 zStar ∧
    IsMINLPFeasible l₀ h₀ 2 xFeas {0} ∧
    (∃ z' ∈ omegaB (Fin 4) 2,
      (∀ j, xFeas j ≤ h₀ j * binaryVec z' j) ∧
      s xFeas ≤ sBin z') ∧
    sSup {r : ℝ | ∃ x z, IsMINLPFeasible l₀ h₀ 2 x z ∧ s x = r} = 4 := by
  intro l₀ h₀ s sBin z₁ z₂ zStar xFeas
  have hz₁Mem : z₁ ∈ omegaB (Fin 4) 2 := by rw [mem_omegaB_iff]; decide
  have hz₂Mem : z₂ ∈ omegaB (Fin 4) 2 := by rw [mem_omegaB_iff]; decide
  have hzStarMem : zStar ∈ omegaB (Fin 4) 2 := by rw [mem_omegaB_iff]; decide
  have hDist12 : l1Dist z₂ z₁ = 2 :=
    (l1Dist_eq_two_iff_swap (mem_omegaB_iff.mp hz₂Mem) (mem_omegaB_iff.mp hz₁Mem)).mpr
      ⟨1, by decide, 2, by decide, by decide⟩
  have hCardOmega : (omegaB (Fin 4) 2).card = 6 := by rw [omegaB_card]; decide
  have hCardNhd : (l1Neighborhood (Fin 4) 2 z₁ 2).card = 5 := by
    rw [l1Neighborhood_card_two hz₁Mem]; decide
  have hEval : ∀ z : Finset (Fin 4), sBin z =
      3 * ((if (0 : Fin 4) ∈ z then (1 : ℝ) else 0) * (if (1 : Fin 4) ∈ z then 1 else 0)) +
        ((if (2 : Fin 4) ∈ z then (2 : ℝ) else 0) * (if (3 : Fin 4) ∈ z then 2 else 0)) :=
    fun z ↦ by simp [sBin, s, h₀, binaryVec_apply]
  have hsBin_z1 : sBin z₁ = 3 := by rw [hEval]; norm_num [z₁]
  have hsBin_zStar : sBin zStar = 4 := by rw [hEval]; norm_num [zStar]
  have hLocal : IsDLocalMax sBin 2 2 z₁ := by
    rw [isDLocalMax_two_iff_swap hz₁Mem]
    intro a ha b hb; fin_cases a <;> fin_cases b <;> simp_all [z₁]
  have hNotGlobal : ¬ IsDLocalMax sBin 2 4 z₁ := by
    rw [isDLocalMax_iff]
    intro h; linarith [h.2 zStar hzStarMem (by decide), hsBin_z1, hsBin_zStar]
  have hUpperBound : ∀ y ∈ omegaB (Fin 4) 2, sBin y ≤ 4 := fun y hy ↦ by
    have hySub : y ∈ ({ {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3} } :
        Finset (Finset (Fin 4))) :=
      (by decide : omegaB (Fin 4) 2 = { {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3} }) ▸ hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hySub
    rcases hySub with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hEval] <;> norm_num
  have hGlobal : IsDLocalMax sBin 2 4 zStar :=
    isDLocalMax_of_global_max hzStarMem fun y hy ↦ hsBin_zStar.symm ▸ hUpperBound y hy
  have hFeas : IsMINLPFeasible l₀ h₀ 2 xFeas {0} := by
    refine ⟨by decide, fun j ↦ ?_⟩; fin_cases j <;> simp [l₀, h₀, xFeas]; norm_num
  have hl : ∀ j : Fin 4, 0 < l₀ j := fun _ ↦ by norm_num [l₀]
  have hlh : ∀ j : Fin 4, l₀ j ≤ h₀ j := fun j ↦ by fin_cases j <;> norm_num [l₀, h₀]
  have hs : MonotoneOn s {u : Fin 4 → ℝ | ∀ j, 0 ≤ u j} := fun u hu _ _ huv ↦ by
    dsimp only [s]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul (huv 0) (huv 1) (hu 1) ((hu 0).trans (huv 0))) (by norm_num))
      (mul_le_mul (huv 2) (huv 3) (hu 3) ((hu 2).trans (huv 2)))
  have hRed := (minlp_binary_reduction hl hlh (by decide) hs).1 xFeas {0} hFeas
  have hMax : sSup {r : ℝ | ∃ x z, IsMINLPFeasible l₀ h₀ 2 x z ∧ s x = r} = 4 := by
    rw [minlp_max_eq_binary_max hl hlh (by decide) hs]
    exact le_antisymm (Finset.sup'_le _ _ fun y hy ↦ hUpperBound y hy)
      (hsBin_zStar ▸ Finset.le_sup' sBin hzStarMem)
  exact ⟨hCardOmega, hDist12, hCardNhd, hLocal, hNotGlobal, hGlobal, hFeas, hRed, hMax⟩

end Papers.arxiv_2508_12164
