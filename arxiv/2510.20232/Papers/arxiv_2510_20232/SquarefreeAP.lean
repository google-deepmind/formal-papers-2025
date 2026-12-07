module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai-Hoan Nguyen-Dang, Nguyen Thai Hung,
   "α-monogeneity of pure number fields: criterion and density", arXiv:2510.20232v3,
   https://arxiv.org/abs/2510.20232v2, DOI: https://doi.org/10.1142/S1793042126501228. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Int.Basic

/-!
# Counting Preliminaries and Squarefree Integers in Arithmetic Progressions

Formalizes Section 3 counting preliminaries and the squarefree progression asymptotic
(`\label{lem:sf-progression}`) under standard Lean axioms:

1. **Counting functions and natural densities**: `twoSidedCount`, `oneSidedCount`,
   `HasTwoSidedDensity`, `HasOneSidedDensity`, `HasRelTwoSidedDensity`, `HasRelOneSidedDensity`,
   finite-interval `Finset` bridges, disjoint-union additivity, $O(X^{1/2})$ asymptotic density
   transfer, and symmetric-difference perturbation invariance.
2. **Squarefree integers in arithmetic progressions**: `sfDensityCoeff`, `exists_crt_int`, and
   $O_q(X^{1/2})$ asymptotics for squarefree integers in a reduced residue class modulo $q \ge 1$
   (`oneSidedCount_squarefree_modEq_sub_isBigO`, `twoSidedCount_squarefree_modEq_sub_isBigO`,
   `hasTwoSidedDensity_squarefree_modEq`, `hasOneSidedDensity_squarefree_modEq`), together with
   the $q = 1$ specialization on `squarefreeIntSet`.

## Source correspondence

From `revised_IJNT_2.tex`, Section `\label{sec:density}`:
- Section 3 preliminaries (`d(E)`, `d_+(E^+)`): `twoSidedCount`, `oneSidedCount`,
  `HasTwoSidedDensity`, `HasOneSidedDensity`, `HasRelTwoSidedDensity`, `HasRelOneSidedDensity`
- `\label{lem:sf-progression}`: `sfDensityCoeff`, `oneSidedCount_squarefree_modEq_sub_isBigO`,
  `twoSidedCount_squarefree_modEq_sub_isBigO`, `hasTwoSidedDensity_squarefree_modEq`,
  `hasOneSidedDensity_squarefree_modEq`
-/

@[expose] public section

namespace Papers.arxiv_2510_20232

open Asymptotics Filter
open scoped ArithmeticFunction.Moebius Topology symmDiff

/-! ### Section 1: Counting Functions and Natural Densities -/

section CountingAndDensities

/-- Two-sided parameter counting function `# {m ∈ E | 0 < |m| ≤ X}`. -/
noncomputable def twoSidedCount (E : Set ℤ) (X : ℝ) : ℕ :=
  Set.ncard {m : ℤ | m ∈ E ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X}

/-- Definitional unfolding of `twoSidedCount`. -/
theorem twoSidedCount_def (E : Set ℤ) (X : ℝ) :
    twoSidedCount E X = Set.ncard {m : ℤ | m ∈ E ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X} := rfl

/-- One-sided positive parameter counting function `# {m ∈ E | 1 ≤ m ≤ X}`. -/
noncomputable def oneSidedCount (E : Set ℤ) (X : ℝ) : ℕ :=
  Set.ncard {m : ℤ | m ∈ E ∧ 1 ≤ m ∧ (m : ℝ) ≤ X}

/-- Definitional unfolding of `oneSidedCount`. -/
theorem oneSidedCount_def (E : Set ℤ) (X : ℝ) :
    oneSidedCount E X = Set.ncard {m : ℤ | m ∈ E ∧ 1 ≤ m ∧ (m : ℝ) ≤ X} := rfl

/-- Two-sided natural density `lim_{X → ∞} twoSidedCount E X / (2 * X) = d`. -/
def HasTwoSidedDensity (E : Set ℤ) (d : ℝ) : Prop :=
  Tendsto (fun X : ℝ ↦ (twoSidedCount E X : ℝ) / (2 * X)) atTop (𝓝 d)

/-- Unfolding equivalence for `HasTwoSidedDensity`. -/
@[simp, grind =]
theorem hasTwoSidedDensity_iff (E : Set ℤ) (d : ℝ) :
    HasTwoSidedDensity E d ↔
      Tendsto (fun X : ℝ ↦ (twoSidedCount E X : ℝ) / (2 * X)) atTop (𝓝 d) := Iff.rfl

/-- One-sided natural density `lim_{X → ∞} oneSidedCount E X / X = d`. -/
def HasOneSidedDensity (E : Set ℤ) (d : ℝ) : Prop :=
  Tendsto (fun X : ℝ ↦ (oneSidedCount E X : ℝ) / X) atTop (𝓝 d)

/-- Unfolding equivalence for `HasOneSidedDensity`. -/
@[simp, grind =]
theorem hasOneSidedDensity_iff (E : Set ℤ) (d : ℝ) :
    HasOneSidedDensity E d ↔
      Tendsto (fun X : ℝ ↦ (oneSidedCount E X : ℝ) / X) atTop (𝓝 d) := Iff.rfl

/-- Relative two-sided natural density of `A` inside `B` (with eventually positive denominator
count). -/
def HasRelTwoSidedDensity (A B : Set ℤ) (r : ℝ) : Prop :=
  (∀ᶠ X in atTop, 0 < twoSidedCount B X) ∧
    Tendsto (fun X : ℝ ↦ (twoSidedCount A X : ℝ) / (twoSidedCount B X : ℝ)) atTop (𝓝 r)

/-- Unfolding equivalence for `HasRelTwoSidedDensity`. -/
@[simp, grind =]
theorem hasRelTwoSidedDensity_iff (A B : Set ℤ) (r : ℝ) :
    HasRelTwoSidedDensity A B r ↔
      (∀ᶠ X in atTop, 0 < twoSidedCount B X) ∧
        Tendsto (fun X : ℝ ↦ (twoSidedCount A X : ℝ) / (twoSidedCount B X : ℝ)) atTop (𝓝 r) :=
  Iff.rfl

/-- Relative one-sided natural density of `A` inside `B` (with eventually positive denominator
count). -/
def HasRelOneSidedDensity (A B : Set ℤ) (r : ℝ) : Prop :=
  (∀ᶠ X in atTop, 0 < oneSidedCount B X) ∧
    Tendsto (fun X : ℝ ↦ (oneSidedCount A X : ℝ) / (oneSidedCount B X : ℝ)) atTop (𝓝 r)

/-- Unfolding equivalence for `HasRelOneSidedDensity`. -/
@[simp, grind =]
theorem hasRelOneSidedDensity_iff (A B : Set ℤ) (r : ℝ) :
    HasRelOneSidedDensity A B r ↔
      (∀ᶠ X in atTop, 0 < oneSidedCount B X) ∧
        Tendsto (fun X : ℝ ↦ (oneSidedCount A X : ℝ) / (oneSidedCount B X : ℝ)) atTop (𝓝 r) :=
  Iff.rfl

private lemma twoSidedSet_eq_finset (E : Set ℤ) (X : ℝ) [DecidablePred (· ∈ E)] :
    {m : ℤ | m ∈ E ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X} =
      (((Finset.Icc (-⌊X⌋) ⌊X⌋).filter fun m : ℤ ↦ m ≠ 0 ∧ m ∈ E) : Set ℤ) := by
  ext m; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  have h1 : (m.natAbs : ℝ) ≤ X ↔ |m| ≤ ⌊X⌋ := by
    rw [← Int.natCast_natAbs, ← Int.cast_natCast m.natAbs, Int.le_floor, Int.natCast_natAbs]
  have h2 : |m| ≤ ⌊X⌋ ↔ -⌊X⌋ ≤ m ∧ m ≤ ⌊X⌋ := abs_le
  have h3 : 0 < m.natAbs ↔ m ≠ 0 := Int.natAbs_pos
  tauto

/-- Finite-interval `Finset.card` formula for `twoSidedCount`. -/
theorem twoSidedCount_eq_finset_card (E : Set ℤ) (X : ℝ) [DecidablePred (· ∈ E)] :
    twoSidedCount E X =
      ((Finset.Icc (-⌊X⌋) ⌊X⌋).filter fun m : ℤ ↦ m ≠ 0 ∧ m ∈ E).card := by
  rw [twoSidedCount_def, twoSidedSet_eq_finset, Set.ncard_coe_finset]

private lemma twoSidedSet_finite (E : Set ℤ) (X : ℝ) :
    {m : ℤ | m ∈ E ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X}.Finite := by
  classical
  rw [twoSidedSet_eq_finset]
  exact Finset.finite_toSet _

private lemma oneSidedSet_eq_finset (E : Set ℤ) (X : ℝ) [DecidablePred (· ∈ E)] :
    {m : ℤ | m ∈ E ∧ 1 ≤ m ∧ (m : ℝ) ≤ X} =
      (((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ∈ E).image (Nat.cast : ℕ → ℤ) :
        Set ℤ) := by
  ext m; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hmE, hm1, hmX⟩; obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    refine ⟨k, ⟨⟨by omega, ?_⟩, hmE⟩, rfl⟩
    by_cases hX : 0 ≤ X
    · exact Nat.le_floor (by simpa using hmX)
    · have : (1 : ℝ) ≤ ((k : ℤ) : ℝ) := by exact_mod_cast hm1
      linarith
  · rintro ⟨k, ⟨⟨hk1, hkX⟩, hkE⟩, rfl⟩; refine ⟨hkE, by omega, ?_⟩
    by_cases hX : 0 ≤ X
    · exact (Nat.le_floor_iff hX).mp hkX
    · rw [Nat.floor_of_nonpos (not_le.mp hX).le] at hkX; omega

/-- Finite-interval `Finset.card` formula for `oneSidedCount`. -/
theorem oneSidedCount_eq_finset_card (E : Set ℤ) (X : ℝ) [DecidablePred (· ∈ E)] :
    oneSidedCount E X = ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ∈ E).card := by
  rw [oneSidedCount_def, oneSidedSet_eq_finset, Set.ncard_coe_finset]
  exact Finset.card_image_of_injective _ fun _ _ h ↦ Int.ofNat.inj h

private lemma oneSidedSet_finite (E : Set ℤ) (X : ℝ) :
    {m : ℤ | m ∈ E ∧ 1 ≤ m ∧ (m : ℝ) ≤ X}.Finite := by
  classical
  rw [oneSidedSet_eq_finset]
  exact Finset.finite_toSet _

/-- Decomposition of `twoSidedCount` into positive and negative one-sided counts. -/
theorem twoSidedCount_eq_oneSidedCount_add (E : Set ℤ) (X : ℝ) :
    twoSidedCount E X = oneSidedCount E X + oneSidedCount {m : ℤ | -m ∈ E} X := by
  classical
  let Spos := (Finset.Icc (-⌊X⌋) ⌊X⌋).filter fun m : ℤ ↦ 1 ≤ m ∧ m ∈ E
  let Sneg := (Finset.Icc (-⌊X⌋) ⌊X⌋).filter fun m : ℤ ↦ m ≤ -1 ∧ m ∈ E
  have hunion : ((Finset.Icc (-⌊X⌋) ⌊X⌋).filter fun m : ℤ ↦ m ≠ 0 ∧ m ∈ E) = Spos ∪ Sneg := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Spos, Sneg]
    have hne : m ≠ 0 ↔ 1 ≤ m ∨ m ≤ -1 := by omega
    tauto
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
    simp only [Finset.mem_filter, Spos, Sneg] at h1 h2; omega
  have hpos_card : Spos.card = oneSidedCount E X := by
    rw [← Set.ncard_coe_finset, oneSidedCount_def]; congr 1; ext m
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Spos]
    exact ⟨fun ⟨⟨_, hi⟩, h1, hE⟩ ↦ ⟨hE, h1, le_trans (by exact_mod_cast hi) (Int.floor_le X)⟩,
      fun ⟨hE, h1, hX⟩ ↦ ⟨⟨by have := Int.le_floor.mpr hX; omega, Int.le_floor.mpr hX⟩, h1, hE⟩⟩
  have hneg_card : Sneg.card = oneSidedCount {m : ℤ | -m ∈ E} X := by
    rw [← Finset.card_image_of_injective Sneg neg_injective, ← Set.ncard_coe_finset,
      oneSidedCount_def]
    congr 1; ext k
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      Set.mem_ofPred_eq, Sneg]
    constructor
    · rintro ⟨m, ⟨⟨_, _⟩, hm1, hmE⟩, rfl⟩
      exact ⟨by simpa using hmE, by omega,
        le_trans (by exact_mod_cast (by omega : -m ≤ ⌊X⌋)) (Int.floor_le X)⟩
    · rintro ⟨hkE, hk1, hkX⟩; have hfl : k ≤ ⌊X⌋ := Int.le_floor.mpr hkX
      exact ⟨-k, ⟨⟨by omega, by omega⟩, by omega, hkE⟩, neg_neg k⟩
  rw [twoSidedCount_eq_finset_card, hunion, Finset.card_union_of_disjoint hdisj, hpos_card,
    hneg_card]

private lemma count_biUnion_finset_gen {cnt : Set ℤ → ℝ → ℕ} (hempty : ∀ X, cnt ∅ X = 0)
    (hunion : ∀ A B X, Disjoint A B → cnt (A ∪ B) X = cnt A X + cnt B X) {ι : Type*}
    (s : Finset ι) (f : ι → Set ℤ) (hdisj : (s : Set ι).PairwiseDisjoint f) (X : ℝ) :
    cnt (⋃ i ∈ s, f i) X = ∑ i ∈ s, cnt (f i) X := by
  classical
  induction s using Finset.induction with
  | empty => simp [hempty]
  | @insert a s has ih =>
    rw [Finset.coe_insert] at hdisj
    have hda : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun i hi ↦ hdisj (Set.mem_insert a s) (Set.mem_insert_of_mem a hi)
        (fun h ↦ has (h ▸ hi))
    have hu : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext m; simp
    rw [hu, hunion _ _ X hda, Finset.sum_insert has, ih (hdisj.subset (Set.subset_insert a s))]

/-- Monotonicity of `twoSidedCount` with respect to set inclusion. -/
theorem twoSidedCount_mono_set {A B : Set ℤ} (hAB : A ⊆ B) (X : ℝ) :
    twoSidedCount A X ≤ twoSidedCount B X :=
  Set.ncard_le_ncard (fun _ ⟨h1, h2, h3⟩ ↦ ⟨hAB h1, h2, h3⟩) (twoSidedSet_finite B X)

/-- Monotonicity of `oneSidedCount` with respect to set inclusion. -/
theorem oneSidedCount_mono_set {A B : Set ℤ} (hAB : A ⊆ B) (X : ℝ) :
    oneSidedCount A X ≤ oneSidedCount B X :=
  Set.ncard_le_ncard (fun _ ⟨h1, h2, h3⟩ ↦ ⟨hAB h1, h2, h3⟩) (oneSidedSet_finite B X)

/-- Additivity of `twoSidedCount` on disjoint sets. -/
theorem twoSidedCount_union_of_disjoint {A B : Set ℤ} (hAB : Disjoint A B) (X : ℝ) :
    twoSidedCount (A ∪ B) X = twoSidedCount A X + twoSidedCount B X := by
  rw [twoSidedCount_def, twoSidedCount_def, twoSidedCount_def,
    show {m : ℤ | m ∈ A ∪ B ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X} =
      {m : ℤ | m ∈ A ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X} ∪
        {m : ℤ | m ∈ B ∧ 0 < m.natAbs ∧ (m.natAbs : ℝ) ≤ X} by ext m; simp]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hAB h1.1 h2.1)
    (twoSidedSet_finite A X) (twoSidedSet_finite B X)

/-- Additivity of `oneSidedCount` on disjoint sets. -/
theorem oneSidedCount_union_of_disjoint {A B : Set ℤ} (hAB : Disjoint A B) (X : ℝ) :
    oneSidedCount (A ∪ B) X = oneSidedCount A X + oneSidedCount B X := by
  rw [oneSidedCount_def, oneSidedCount_def, oneSidedCount_def,
    show {m : ℤ | m ∈ A ∪ B ∧ 1 ≤ m ∧ (m : ℝ) ≤ X} =
      {m : ℤ | m ∈ A ∧ 1 ≤ m ∧ (m : ℝ) ≤ X} ∪ {m : ℤ | m ∈ B ∧ 1 ≤ m ∧ (m : ℝ) ≤ X} by
      ext m; simp]
  exact Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hAB h1.1 h2.1)
    (oneSidedSet_finite A X) (oneSidedSet_finite B X)

/-- Finite-sum additivity of `twoSidedCount` over pairwise disjoint families. -/
theorem twoSidedCount_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set ℤ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (X : ℝ) :
    twoSidedCount (⋃ i ∈ s, f i) X = ∑ i ∈ s, twoSidedCount (f i) X :=
  count_biUnion_finset_gen (fun _ ↦ by simp [twoSidedCount_def])
    (fun _ _ _ h ↦ twoSidedCount_union_of_disjoint h _) s f hdisj X

/-- Finite-sum additivity of `oneSidedCount` over pairwise disjoint families. -/
theorem oneSidedCount_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set ℤ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (X : ℝ) :
    oneSidedCount (⋃ i ∈ s, f i) X = ∑ i ∈ s, oneSidedCount (f i) X :=
  count_biUnion_finset_gen (fun _ ↦ by simp [oneSidedCount_def])
    (fun _ _ _ h ↦ oneSidedCount_union_of_disjoint h _) s f hdisj X

/-- Splitting `twoSidedCount A X` into `A ∩ B` and `A \ B`. -/
theorem twoSidedCount_inter_add_sdiff (A B : Set ℤ) (X : ℝ) :
    twoSidedCount (A ∩ B) X + twoSidedCount (A \ B) X = twoSidedCount A X := by
  rw [← twoSidedCount_union_of_disjoint disjoint_inf_sdiff, Set.inter_union_sdiff]

/-- Splitting `oneSidedCount A X` into `A ∩ B` and `A \ B`. -/
theorem oneSidedCount_inter_add_sdiff (A B : Set ℤ) (X : ℝ) :
    oneSidedCount (A ∩ B) X + oneSidedCount (A \ B) X = oneSidedCount A X := by
  rw [← oneSidedCount_union_of_disjoint disjoint_inf_sdiff, Set.inter_union_sdiff]

private lemma abs_count_sub_le_symmDiff_gen {cnt : Set ℤ → ℝ → ℕ}
    (hunion : ∀ A B X, Disjoint A B → cnt (A ∪ B) X = cnt A X + cnt B X)
    (hsplit : ∀ A B X, cnt (A ∩ B) X + cnt (A \ B) X = cnt A X) (A B : Set ℤ) (X : ℝ) :
    |(cnt A X : ℝ) - (cnt B X : ℝ)| ≤ (cnt (A ∆ B) X : ℝ) := by
  have hA : (cnt (A ∩ B) X : ℝ) + (cnt (A \ B) X : ℝ) = (cnt A X : ℝ) := by
    exact_mod_cast hsplit A B X
  have hB : (cnt (A ∩ B) X : ℝ) + (cnt (B \ A) X : ℝ) = (cnt B X : ℝ) := by
    rw [Set.inter_comm]; exact_mod_cast hsplit B A X
  have hAB : (cnt (A \ B) X : ℝ) + (cnt (B \ A) X : ℝ) = (cnt (A ∆ B) X : ℝ) := by
    rw [Set.symmDiff_def]
    exact_mod_cast (hunion (A \ B) (B \ A) X
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)).symm
  rw [show (cnt A X : ℝ) - (cnt B X : ℝ) = (cnt (A \ B) X : ℝ) - (cnt (B \ A) X : ℝ) by linarith,
    ← hAB]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])

/-- Difference bound `|twoSidedCount A X - twoSidedCount B X| ≤ twoSidedCount (A ∆ B) X`. -/
theorem abs_twoSidedCount_sub_le_symmDiff (A B : Set ℤ) (X : ℝ) :
    |(twoSidedCount A X : ℝ) - (twoSidedCount B X : ℝ)| ≤ (twoSidedCount (A ∆ B) X : ℝ) :=
  abs_count_sub_le_symmDiff_gen (fun _ _ _ h ↦ twoSidedCount_union_of_disjoint h _)
    twoSidedCount_inter_add_sdiff A B X

/-- Difference bound `|oneSidedCount A X - oneSidedCount B X| ≤ oneSidedCount (A ∆ B) X`. -/
theorem abs_oneSidedCount_sub_le_symmDiff (A B : Set ℤ) (X : ℝ) :
    |(oneSidedCount A X : ℝ) - (oneSidedCount B X : ℝ)| ≤ (oneSidedCount (A ∆ B) X : ℝ) :=
  abs_count_sub_le_symmDiff_gen (fun _ _ _ h ↦ oneSidedCount_union_of_disjoint h _)
    oneSidedCount_inter_add_sdiff A B X

/-- Exact one-sided count of `Set.univ`: `⌊X⌋₊`. -/
@[simp, grind =]
theorem oneSidedCount_univ (X : ℝ) : oneSidedCount Set.univ X = ⌊X⌋₊ := by
  rw [oneSidedCount_eq_finset_card]; simp

/-- Exact two-sided count of `Set.univ`: `2 * ⌊X⌋₊`. -/
@[simp, grind =]
theorem twoSidedCount_univ (X : ℝ) : twoSidedCount Set.univ X = 2 * ⌊X⌋₊ := by
  rw [twoSidedCount_eq_oneSidedCount_add]
  have hneg : {m : ℤ | -m ∈ (Set.univ : Set ℤ)} = Set.univ := by ext; simp
  rw [hneg, oneSidedCount_univ, two_mul]

/-- Uniqueness of two-sided natural density. -/
theorem HasTwoSidedDensity.unique {E : Set ℤ} {d₁ d₂ : ℝ}
    (h₁ : HasTwoSidedDensity E d₁) (h₂ : HasTwoSidedDensity E d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Uniqueness of one-sided natural density. -/
theorem HasOneSidedDensity.unique {E : Set ℤ} {d₁ d₂ : ℝ}
    (h₁ : HasOneSidedDensity E d₁) (h₂ : HasOneSidedDensity E d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

private lemma tendsto_div_of_sub_isBigO_rpow_half {f : ℝ → ℝ} {c : ℝ}
    (hf : (fun X : ℝ ↦ f X - c * X) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    Tendsto (fun X : ℝ ↦ f X / X) atTop (𝓝 c) := by
  have hquot : (fun X : ℝ ↦ f X / X - c) =O[atTop] fun X : ℝ ↦ X ^ (-(1 / 2 : ℝ)) := by
    obtain ⟨C, hC⟩ := hf.bound; refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with X hX hX0
    have hpow : X ^ (1 / 2 : ℝ) / X = X ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hX0.le, div_eq_mul_inv]
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
        rw [← Real.rpow_add hX0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      have hne : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX0 _).ne'
      conv_lhs => rhs; rw [← hsq]
      field_simp [hne]
    have hle : |f X - c * X| / X ≤ C * (X ^ (1 / 2 : ℝ) / X) := by
      have := div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hX) hX0.le
      rwa [abs_of_nonneg (Real.rpow_nonneg hX0.le _), mul_div_assoc] at this
    rw [show f X / X - c = (f X - c * X) / X by field_simp [hX0.ne'], Real.norm_eq_abs, abs_div,
      abs_of_pos hX0, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hX0.le _), ← hpow]
    exact hle
  simpa using (hquot.trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))).add
    (tendsto_const_nhds (x := c))

/-- Derives `HasTwoSidedDensity E d` from `twoSidedCount E X - 2 * d * X = O(X ^ (1/2))`. -/
theorem hasTwoSidedDensity_of_isBigO_rpow_half {E : Set ℤ} {d : ℝ}
    (h : (fun X : ℝ ↦ (twoSidedCount E X : ℝ) - 2 * d * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    HasTwoSidedDensity E d := by
  have h2 := (tendsto_div_of_sub_isBigO_rpow_half (by simpa [mul_assoc] using h :
    (fun X : ℝ ↦ (twoSidedCount E X : ℝ) - (2 * d) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ))).div_const 2
  rw [show (fun X : ℝ ↦ (twoSidedCount E X : ℝ) / X / 2) =
    fun X : ℝ ↦ (twoSidedCount E X : ℝ) / (2 * X) by funext X; ring] at h2
  simpa [hasTwoSidedDensity_iff] using h2

/-- Derives `HasOneSidedDensity E d` from `oneSidedCount E X - d * X = O(X ^ (1/2))`. -/
theorem hasOneSidedDensity_of_isBigO_rpow_half {E : Set ℤ} {d : ℝ}
    (h : (fun X : ℝ ↦ (oneSidedCount E X : ℝ) - d * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    HasOneSidedDensity E d :=
  tendsto_div_of_sub_isBigO_rpow_half h

/-- Additivity of two-sided density on disjoint sets. -/
theorem HasTwoSidedDensity.union {A B : Set ℤ} {dA dB : ℝ}
    (hA : HasTwoSidedDensity A dA) (hB : HasTwoSidedDensity B dB) (hAB : Disjoint A B) :
    HasTwoSidedDensity (A ∪ B) (dA + dB) := by
  rw [hasTwoSidedDensity_iff] at hA hB ⊢
  simpa [twoSidedCount_union_of_disjoint hAB, add_div] using hA.add hB

/-- Additivity of one-sided density on disjoint sets. -/
theorem HasOneSidedDensity.union {A B : Set ℤ} {dA dB : ℝ}
    (hA : HasOneSidedDensity A dA) (hB : HasOneSidedDensity B dB) (hAB : Disjoint A B) :
    HasOneSidedDensity (A ∪ B) (dA + dB) := by
  rw [hasOneSidedDensity_iff] at hA hB ⊢
  simpa [oneSidedCount_union_of_disjoint hAB, add_div] using hA.add hB

/-- Two-sided density is additive over a finite family of pairwise disjoint sets. -/
theorem hasTwoSidedDensity_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set ℤ) (d : ι → ℝ)
    (hf : ∀ i ∈ s, HasTwoSidedDensity (f i) (d i)) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    HasTwoSidedDensity (⋃ i ∈ s, f i) (∑ i ∈ s, d i) := by
  rw [hasTwoSidedDensity_iff]
  refine (tendsto_finsetSum s fun i hi ↦ (hasTwoSidedDensity_iff _ _).mp (hf i hi)).congr' ?_
  filter_upwards with X
  rw [twoSidedCount_biUnion_finset s f hdisj X, Nat.cast_sum]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

private lemma hasDensity_sdiff_gen {cnt : Set ℤ → ℝ → ℕ} (k : ℝ)
    (hsplit : ∀ A B X, cnt (A ∩ B) X + cnt (A \ B) X = cnt A X) {A B : Set ℤ} {dA dB : ℝ}
    (hA : Tendsto (fun X : ℝ ↦ (cnt A X : ℝ) / (k * X)) atTop (𝓝 dA))
    (hB : Tendsto (fun X : ℝ ↦ (cnt B X : ℝ) / (k * X)) atTop (𝓝 dB)) (hBA : B ⊆ A) :
    Tendsto (fun X : ℝ ↦ (cnt (A \ B) X : ℝ) / (k * X)) atTop (𝓝 (dA - dB)) := by
  refine (hA.sub hB).congr' ?_; filter_upwards with X
  have hsp := hsplit A B X; rw [Set.inter_eq_self_of_subset_right hBA] at hsp
  have hspR : (cnt B X : ℝ) + (cnt (A \ B) X : ℝ) = (cnt A X : ℝ) := by exact_mod_cast hsp
  rw [← sub_div]; congr 1; linarith

/-- Two-sided density of `A \ B` when `B ⊆ A`. -/
theorem HasTwoSidedDensity.sdiff {A B : Set ℤ} {dA dB : ℝ}
    (hA : HasTwoSidedDensity A dA) (hB : HasTwoSidedDensity B dB) (hBA : B ⊆ A) :
    HasTwoSidedDensity (A \ B) (dA - dB) :=
  hasDensity_sdiff_gen 2 twoSidedCount_inter_add_sdiff hA hB hBA

/-- One-sided density of `A \ B` when `B ⊆ A`. -/
theorem HasOneSidedDensity.sdiff {A B : Set ℤ} {dA dB : ℝ}
    (hA : HasOneSidedDensity A dA) (hB : HasOneSidedDensity B dB) (hBA : B ⊆ A) :
    HasOneSidedDensity (A \ B) (dA - dB) := by
  simpa [one_mul] using hasDensity_sdiff_gen 1 oneSidedCount_inter_add_sdiff
    (by simpa [one_mul] using hA) (by simpa [one_mul] using hB) hBA

/-- Transfer of $O(X^{1/2})$ two-sided count asymptotic along an $O(X^{1/2})$ symmetric
difference. -/
theorem isBigO_rpow_half_of_symmDiff_twoSided {A B : Set ℤ} {d : ℝ}
    (hB : (fun X : ℝ ↦ (twoSidedCount B X : ℝ) - 2 * d * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ))
    (hAB : (fun X : ℝ ↦ (twoSidedCount (A ∆ B) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    (fun X : ℝ ↦ (twoSidedCount A X : ℝ) - 2 * d * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := hAB.bound
  have hdiff : (fun X : ℝ ↦ (twoSidedCount A X : ℝ) - (twoSidedCount B X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
    refine IsBigO.of_bound C ?_; filter_upwards [hC] with X hX
    rw [Real.norm_eq_abs] at hX ⊢
    exact (abs_twoSidedCount_sub_le_symmDiff A B X).trans ((le_abs_self _).trans hX)
  simpa using hdiff.add hB

private lemma hasDensity_of_isBigO_symmDiff_gen {cnt : Set ℤ → ℝ → ℕ} (k : ℝ) (hk : 0 < k)
    (hdiff_le : ∀ A B X, |(cnt A X : ℝ) - (cnt B X : ℝ)| ≤ (cnt (A ∆ B) X : ℝ))
    {A B : Set ℤ} {d : ℝ} (hB : Tendsto (fun X : ℝ ↦ (cnt B X : ℝ) / (k * X)) atTop (𝓝 d))
    (hAB : (fun X : ℝ ↦ (cnt (A ∆ B) X : ℝ)) =O[atTop] fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    Tendsto (fun X : ℝ ↦ (cnt A X : ℝ) / (k * X)) atTop (𝓝 d) := by
  have hzero : Tendsto (fun X : ℝ ↦ (cnt (A ∆ B) X : ℝ) / (k * X)) atTop (𝓝 0) := by
    simpa [div_div, mul_comm k] using
      (tendsto_div_of_sub_isBigO_rpow_half (c := 0) (by simpa using hAB)).div_const k
  have hneg : Tendsto (fun X : ℝ ↦ -((cnt (A ∆ B) X : ℝ) / (k * X))) atTop (𝓝 0) := by
    simpa only [neg_zero] using hzero.neg
  have hdiff0 : Tendsto (fun X : ℝ ↦ ((cnt A X : ℝ) - (cnt B X : ℝ)) / (k * X)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hzero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [← neg_div]
      exact div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hdiff_le A B X)).1]) (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      exact div_le_div_of_nonneg_right (abs_le.mp (hdiff_le A B X)).2 (by positivity)
  have hsum := hdiff0.add hB; simp only [zero_add, ← add_div, sub_add_cancel] at hsum; exact hsum

/-- Transfer of `HasTwoSidedDensity` along an $O(X^{1/2})$ symmetric difference. -/
theorem hasTwoSidedDensity_of_isBigO_symmDiff {A B : Set ℤ} {d : ℝ}
    (hB : HasTwoSidedDensity B d)
    (hAB : (fun X : ℝ ↦ (twoSidedCount (A ∆ B) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    HasTwoSidedDensity A d :=
  hasDensity_of_isBigO_symmDiff_gen 2 zero_lt_two abs_twoSidedCount_sub_le_symmDiff hB hAB

/-- Transfer of `HasOneSidedDensity` along an $O(X^{1/2})$ symmetric difference. -/
theorem hasOneSidedDensity_of_isBigO_symmDiff {A B : Set ℤ} {d : ℝ}
    (hB : HasOneSidedDensity B d)
    (hAB : (fun X : ℝ ↦ (oneSidedCount (A ∆ B) X : ℝ)) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ)) :
    HasOneSidedDensity A d := by
  simpa [one_mul] using hasDensity_of_isBigO_symmDiff_gen 1 zero_lt_one
    abs_oneSidedCount_sub_le_symmDiff (by simpa [one_mul] using hB) hAB

/-- Relative two-sided density from individual positive-denominator two-sided densities. -/
theorem hasRelTwoSidedDensity_of_hasTwoSidedDensity {A B : Set ℤ} {dA dB : ℝ}
    (hA : HasTwoSidedDensity A dA) (hB : HasTwoSidedDensity B dB) (hdB : dB ≠ 0) :
    HasRelTwoSidedDensity A B (dA / dB) := by
  rw [hasRelTwoSidedDensity_iff]
  refine ⟨(hB.eventually_ne hdB).mono fun X hne ↦ Nat.pos_of_ne_zero fun h0 ↦
    hne (by simp [h0]), (hA.div hB hdB).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (by linarith : 2 * X ≠ 0)]

/-- Relative one-sided density from individual positive-denominator one-sided densities. -/
theorem hasRelOneSidedDensity_of_hasOneSidedDensity {A B : Set ℤ} {dA dB : ℝ}
    (hA : HasOneSidedDensity A dA) (hB : HasOneSidedDensity B dB) (hdB : dB ≠ 0) :
    HasRelOneSidedDensity A B (dA / dB) := by
  rw [hasRelOneSidedDensity_iff]
  refine ⟨(hB.eventually_ne hdB).mono fun X hne ↦ Nat.pos_of_ne_zero fun h0 ↦
    hne (by simp [h0]), (hA.div hB hdB).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hX.ne']

/-- Asymptotic count of nonzero integers in `[-X, X]`:
`twoSidedCount Set.univ X - 2 * X = O(X^{1/2})`. -/
theorem twoSidedCount_univ_sub_isBigO :
    (fun X : ℝ ↦ (twoSidedCount Set.univ X : ℝ) - 2 * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  refine IsBigO.of_bound 2 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hfl_lt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hrhs_ge : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  rw [twoSidedCount_univ, Nat.cast_mul, Nat.cast_two, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Asymptotic count of positive integers in `[1, X]`:
`oneSidedCount Set.univ X - X = O(X^{1/2})`. -/
theorem oneSidedCount_univ_sub_isBigO :
    (fun X : ℝ ↦ (oneSidedCount Set.univ X : ℝ) - X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hfl_lt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hrhs_ge : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  rw [oneSidedCount_univ, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- `Set.univ` has two-sided natural density `1`. -/
theorem hasTwoSidedDensity_univ : HasTwoSidedDensity Set.univ 1 :=
  hasTwoSidedDensity_of_isBigO_rpow_half (by simpa using twoSidedCount_univ_sub_isBigO)

/-- `Set.univ` has one-sided natural density `1`. -/
theorem hasOneSidedDensity_univ : HasOneSidedDensity Set.univ 1 :=
  hasOneSidedDensity_of_isBigO_rpow_half (by simpa using oneSidedCount_univ_sub_isBigO)

end CountingAndDensities

/-! ### Section 2: Squarefree Integers in Arithmetic Progressions (`lem:sf-progression`) -/

section SquarefreeAP

/-- Two-sided and one-sided asymptotic density of squarefree integers in a reduced residue class
modulo `q`:
`sfDensityCoeff q = (1 / (q * (π ^ 2 / 6))) * ∏ ℓ ∈ q.primeFactors, (1 - ℓ ^ (-2))⁻¹`. -/
noncomputable def sfDensityCoeff (q : ℕ) : ℝ :=
  (1 / ((q : ℝ) * (Real.pi ^ 2 / 6))) * ∏ ℓ ∈ q.primeFactors, (1 - (ℓ : ℝ) ^ (-2 : ℤ))⁻¹

/-- Definitional unfolding of `sfDensityCoeff`. -/
theorem sfDensityCoeff_def (q : ℕ) :
    sfDensityCoeff q =
      (1 / ((q : ℝ) * (Real.pi ^ 2 / 6))) * ∏ ℓ ∈ q.primeFactors, (1 - (ℓ : ℝ) ^ (-2 : ℤ))⁻¹ :=
  rfl

/-- At `q = 1`, `sfDensityCoeff 1 = 6 / Real.pi ^ 2`. -/
@[simp, grind =]
theorem sfDensityCoeff_one : sfDensityCoeff 1 = 6 / Real.pi ^ 2 := by
  rw [sfDensityCoeff_def]
  simp only [Nat.cast_one, one_mul, Nat.primeFactors_one, Finset.prod_empty, mul_one]; ring

/-- Positivity of `sfDensityCoeff q` for `1 ≤ q`. -/
theorem sfDensityCoeff_pos {q : ℕ} (hq : 1 ≤ q) : 0 < sfDensityCoeff q := by
  rw [sfDensityCoeff_def]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpi : (0 : ℝ) < Real.pi ^ 2 / 6 := by positivity [Real.pi_pos]
  have hprod : 0 < ∏ ℓ ∈ q.primeFactors, (1 - (ℓ : ℝ) ^ (-2 : ℤ))⁻¹ := by
    refine Finset.prod_pos fun ℓ hℓ ↦ inv_pos.mpr ?_
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← one_div]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by nlinarith : 4 ≤ (ℓ : ℝ) ^ 2)]
  positivity

/-- Scaling law for `sfDensityCoeff` when adjoining a prime `p ∤ q`. -/
theorem sfDensityCoeff_mul_prime {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime) (hpq : ¬ p ∣ q) :
    sfDensityCoeff (q * p) = sfDensityCoeff q / ((p : ℝ) * (1 - (p : ℝ) ^ (-2 : ℤ))) := by
  rw [sfDensityCoeff_def, sfDensityCoeff_def]
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hpq).symm
  have hp_not : p ∉ q.primeFactors := fun h ↦ hpq (Nat.dvd_of_mem_primeFactors h)
  rw [hcop.primeFactors_mul, hp.primeFactors,
    Finset.prod_union (Finset.disjoint_singleton_right.mpr hp_not), Finset.prod_singleton,
    Nat.cast_mul]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  have h1sub : 1 - (p : ℝ) ^ (-2 : ℤ) ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← one_div]
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by nlinarith : 4 ≤ (p : ℝ) ^ 2)]
  field_simp [hq_ne, hp_ne, hpi, h1sub]

/-- Scaling law for `sfDensityCoeff` when adjoining `p ^ 2` with `p ∤ q`. -/
theorem sfDensityCoeff_mul_prime_sq {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime) (hpq : ¬ p ∣ q) :
    sfDensityCoeff (q * p ^ 2) = (1 / ((p : ℝ) ^ 2 - 1)) * sfDensityCoeff q := by
  rw [sfDensityCoeff_def, sfDensityCoeff_def]
  have hcop : Nat.Coprime q (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpq).symm.pow_right 2
  have hp_not : p ∉ q.primeFactors := fun h ↦ hpq (Nat.dvd_of_mem_primeFactors h)
  rw [hcop.primeFactors_mul, Nat.primeFactors_prime_pow two_ne_zero hp,
    Finset.prod_union (Finset.disjoint_singleton_right.mpr hp_not), Finset.prod_singleton]
  have hp2 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hz : (p : ℝ) ^ (-2 : ℤ) = ((p : ℝ) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hden : 1 - ((p : ℝ) ^ 2)⁻¹ ≠ 0 := by
    have : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    linarith
  rw [hz, Nat.cast_mul, Nat.cast_pow]; field_simp [hp2, hden]

/-- Set of nonzero squarefree integers. -/
def squarefreeIntSet : Set ℤ := {m : ℤ | m ≠ 0 ∧ Squarefree m}

/-- Definitional unfolding of `squarefreeIntSet`. -/
theorem squarefreeIntSet_def : squarefreeIntSet = {m : ℤ | m ≠ 0 ∧ Squarefree m} := rfl

/-- Membership characterization of `squarefreeIntSet`. -/
@[simp, grind =]
theorem mem_squarefreeIntSet_iff {m : ℤ} : m ∈ squarefreeIntSet ↔ m ≠ 0 ∧ Squarefree m :=
  Iff.rfl

/-- `squarefreeIntSet` coincides with `{m : ℤ | Squarefree m}`. -/
theorem squarefreeIntSet_eq : squarefreeIntSet = {m : ℤ | Squarefree m} := by
  ext m; simp only [mem_squarefreeIntSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne_zero, h⟩⟩

private lemma dvd_of_sq_dvd_mul_sq_of_sqf {a b d : ℕ} (ha : Squarefree a) (hd : d ^ 2 ∣ b ^ 2 * a) :
    d ∣ b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact dvd_zero d
  have hd0 : d ≠ 0 := fun h0 ↦ mul_ne_zero (pow_ne_zero 2 hb0) ha.ne_zero
    (zero_dvd_iff.mp (by simpa [h0] using hd))
  rw [← Nat.factorization_le_iff_dvd hd0 hb0]; intro p
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0)
    (mul_ne_zero (pow_ne_zero 2 hb0) ha.ne_zero)).mpr hd p
  rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 2 hb0) ha.ne_zero,
    Nat.factorization_pow] at hle
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
  have ha1 : a.factorization p ≤ 1 := ha.natFactorization_le_one p
  omega

private lemma sum_Icc_moebius_ite_sq_dvd {k N M : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hM : Nat.sqrt N ≤ M) :
    (∑ d ∈ Finset.Icc 1 M, if d ^ 2 ∣ k then (μ d : ℝ) else 0) =
      if Squarefree k then (1 : ℝ) else 0 := by
  obtain ⟨b, a, hba, ha_sqf⟩ := _root_.exists_sq_mul_squarefree k
  have hb_ne : b ≠ 0 := by rintro rfl; simp at hba; omega
  have ha_ne : a ≠ 0 := ha_sqf.ne_zero
  have hsqf_iff : Squarefree k ↔ b = 1 :=
    ⟨fun h ↦ Nat.isUnit_iff.mp (h b ⟨a, by simpa [sq, mul_assoc] using hba.symm⟩),
      by rintro rfl; rw [one_pow, one_mul] at hba; exact hba ▸ ha_sqf⟩
  have hdvd_iff : ∀ d : ℕ, d ^ 2 ∣ k ↔ d ∣ b := fun d ↦
    ⟨fun hd ↦ dvd_of_sq_dvd_mul_sq_of_sqf ha_sqf (hba.symm ▸ hd),
      fun hd ↦ dvd_trans (pow_dvd_pow_of_dvd hd 2) ⟨a, hba.symm⟩⟩
  have hfilt : (Finset.Icc 1 M).filter (fun d ↦ d ^ 2 ∣ k) = b.divisors := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨_, hd⟩ ↦ ⟨(hdvd_iff d).mp hd, hb_ne⟩, fun ⟨hd, _⟩ ↦ ?_⟩
    have hb_sq : b ≤ Nat.sqrt N := Nat.le_sqrt.mpr <|
      calc b * b = b ^ 2 := (sq b).symm
        _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha_ne)
        _ = k := hba
        _ ≤ N := hkN
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hb_ne),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hb_ne) hd).trans (hb_sq.trans hM)⟩, (hdvd_iff d).mpr hd⟩
  rw [← Finset.sum_filter, hfilt]
  have hmz := congrArg (fun f : ArithmeticFunction ℤ ↦ f b) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmz
  have hmzR : (∑ d ∈ b.divisors, (μ d : ℝ)) = if b = 1 then 1 else 0 := by
    simpa using congrArg (Int.cast : ℤ → ℝ) hmz
  simp only [hmzR, hsqf_iff]

private lemma abs_card_Icc_mod_eq_sub_div_le (D r : ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hD : 1 ≤ D) (hr : r < D) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ k % D = r).card : ℝ) - X / (D : ℝ)| ≤ 2 := by
  let N := ⌊X⌋₊
  have hhi : ((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card ≤ N / D + 1 := by
    have hsub : ((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r) ⊆
        (Finset.range (N / D + 1)).image (fun t ↦ D * t + r) := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_image.mpr ⟨k / D, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.2)),
        by have := Nat.div_add_mod k D; rw [hk.2] at this; exact this⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hlo : N / D ≤ ((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card := by
    by_cases hr0 : r = 0
    · subst hr0
      have hsub : (Finset.Icc 1 (N / D)).image (fun t ↦ D * t) ⊆
          (Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = 0 := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        rw [Finset.mem_Icc] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
          mul_comm D t ▸ (Nat.le_div_iff_mul_le hD).mp ht.2⟩, Nat.mul_mod_right D t⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ (by omega) h),
        Nat.card_Icc, Nat.add_sub_cancel] at hcard; exact hcard
    · have hsub : (Finset.range (N / D)).image (fun t ↦ D * t + r) ⊆
          (Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht
        have h1 : D * (t + 1) ≤ D * (N / D) := Nat.mul_le_mul_left D ht
        have h2 : D * (N / D) ≤ N := Nat.mul_div_le N D
        have h3 : D * t + r < D * (t + 1) := by rw [Nat.mul_add, mul_one]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      have hinj : Function.Injective (fun t ↦ D * t + r) := fun _ _ h ↦ by
        dsimp only at h; exact mul_left_cancel₀ (by omega : D ≠ 0) (add_right_cancel h)
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hfl_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hfl_lt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hdiv_le : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hDpos]; exact_mod_cast Nat.div_mul_le_self N D
  have hdiv_gt : (N : ℝ) / (D : ℝ) - 1 < ((N / D : ℕ) : ℝ) := by
    have hlt : N < (N / D + 1) * D := by linarith [Nat.lt_div_mul_add (a := N) hD]
    linarith [(div_lt_iff₀ hDpos).mpr (by exact_mod_cast hlt :
      (N : ℝ) < (((N / D : ℕ) : ℝ) + 1) * (D : ℝ))]
  have hcard_lo : ((N / D : ℕ) : ℝ) ≤
      (((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card : ℝ) := by exact_mod_cast hlo
  have hcard_hi : (((Finset.Icc 1 N).filter fun k : ℕ ↦ k % D = r).card : ℝ) ≤
      ((N / D : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  have hXdiff : X / (D : ℝ) - (N : ℝ) / (D : ℝ) < 1 := by
    rw [← sub_div, div_lt_one hDpos]; linarith [show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD]
  have hXle : (N : ℝ) / (D : ℝ) ≤ X / (D : ℝ) := div_le_div_of_nonneg_right hfl_le hDpos.le
  rw [abs_le]; constructor <;> linarith

private noncomputable def moebiusCoprimeTerm (q d : ℕ) : ℝ :=
  if Nat.Coprime d q then (μ d : ℝ) / (d : ℝ) ^ 2 else 0

private lemma summable_norm_moebiusCoprimeTerm (q : ℕ) :
    Summable fun d : ℕ ↦ ‖moebiusCoprimeTerm q d‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ by
    dsimp only [moebiusCoprimeTerm]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _) ArithmeticFunction.summable_norm_moebius_div_sq

private lemma abs_sum_moebiusCoprimeTerm_tail_le (q M : ℕ) (hM : 1 ≤ M) :
    |∑ d ∈ Finset.Icc 1 M, moebiusCoprimeTerm q d - ∑' d : ℕ, moebiusCoprimeTerm q d| ≤
      (M : ℝ)⁻¹ := by
  have hsplit := (summable_norm_moebiusCoprimeTerm q).of_norm.sum_add_tsum_nat_add (M + 1)
  have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp), show moebiusCoprimeTerm q 0 = 0 by
    simp [moebiusCoprimeTerm], zero_add] at hsplit
  rw [show ∑ d ∈ Finset.Icc 1 M, moebiusCoprimeTerm q d - ∑' d : ℕ, moebiusCoprimeTerm q d =
    -∑' k : ℕ, moebiusCoprimeTerm q (k + (M + 1)) by linarith, abs_neg]
  have hnorm_sum := (summable_nat_add_iff (M + 1)).mpr (summable_norm_moebiusCoprimeTerm q)
  have hbound : |∑' k : ℕ, moebiusCoprimeTerm q (k + (M + 1))| ≤
      ∑' k : ℕ, ‖moebiusCoprimeTerm q (k + (M + 1))‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  refine hbound.trans ?_
  have htel : HasSum (fun k : ℕ ↦ ((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹) (M : ℝ)⁻¹ := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ sub_nonneg.mpr
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ _))) _).mpr ?_
    have hpart : ∀ m : ℕ, (∑ k ∈ Finset.range m, (((M + k : ℕ) : ℝ)⁻¹ -
        ((M + k + 1 : ℕ) : ℝ)⁻¹)) = (M : ℝ)⁻¹ - ((M + m : ℕ) : ℝ)⁻¹ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hpart]
    have ht_nat : Tendsto (fun m : ℕ ↦ ((M + m : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add] using
        tendsto_atTop_add_const_left atTop (M : ℝ) tendsto_natCast_atTop_atTop
    have hinv_tail : Tendsto (fun m : ℕ ↦ ((M + m : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ht_nat
    simpa only [sub_zero] using (tendsto_const_nhds (x := (M : ℝ)⁻¹)).sub hinv_tail
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum htel.summable
  have hle : ‖moebiusCoprimeTerm q (k + (M + 1))‖ ≤ 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by
    dsimp only [moebiusCoprimeTerm]; split_ifs
    · have hmu : |(μ (k + (M + 1)) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (M + 1))
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((k + (M + 1) : ℕ) : ℝ))]
      exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
    · rw [norm_zero]; positivity
  have hden : ((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by
    have h1 : ((M + k : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + k ≤ k + (M + 1))
    have h2 : ((M + k + 1 : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + k + 1 ≤ k + (M + 1))
    nlinarith
  have h2 : 1 / (((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ)) =
      ((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹ := by
    have ha : ((M + k : ℕ) : ℝ) ≠ 0 := by positivity
    have hb : ((M + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ha, hb]; push_cast; ring
  exact hle.trans ((div_le_div_of_nonneg_left zero_le_one (by positivity) hden).trans_eq h2)

private noncomputable def moebiusAvoidSetTerm (S : Finset ℕ) (d : ℕ) : ℝ :=
  if ∀ p ∈ S, ¬ p ∣ d then (μ d : ℝ) / (d : ℝ) ^ 2 else 0

private lemma summable_moebiusAvoidSetTerm (S : Finset ℕ) : Summable (moebiusAvoidSetTerm S) :=
  Summable.of_norm_bounded ArithmeticFunction.summable_norm_moebius_div_sq fun d ↦ by
    dsimp only [moebiusAvoidSetTerm]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _

private lemma tsum_moebiusAvoidSetTerm_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∑' d : ℕ, moebiusAvoidSetTerm S d) =
      (6 / Real.pi ^ 2) * ∏ p ∈ S, (1 - (p : ℝ) ^ (-2 : ℤ))⁻¹ := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, Finset.prod_empty,
      mul_one, moebiusAvoidSetTerm]
    exact ArithmeticFunction.tsum_moebius_div_sq
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    have hsplit : ∀ d : ℕ, moebiusAvoidSetTerm S d = moebiusAvoidSetTerm (insert p S) d +
        if p ∣ d then moebiusAvoidSetTerm S d else 0 := fun d ↦ by
      dsimp only [moebiusAvoidSetTerm]; by_cases hpd : p ∣ d
      · have : ¬ ∀ ℓ ∈ insert p S, ¬ ℓ ∣ d := fun h ↦ h p (Finset.mem_insert_self p S) hpd
        simp [hpd]
      · simp [Finset.mem_insert, hpd]
    have hsum_dvd : Summable fun d : ℕ ↦ if p ∣ d then moebiusAvoidSetTerm S d else 0 :=
      Summable.of_norm_bounded ArithmeticFunction.summable_norm_moebius_div_sq fun d ↦ by
        dsimp only [moebiusAvoidSetTerm]; split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
        · rw [norm_zero]; exact norm_nonneg _
    have htsum_eq : ∑' d : ℕ, moebiusAvoidSetTerm S d =
        (∑' d : ℕ, moebiusAvoidSetTerm (insert p S) d) +
          ∑' d : ℕ, if p ∣ d then moebiusAvoidSetTerm S d else 0 := by
      rw [← (summable_moebiusAvoidSetTerm (insert p S)).tsum_add hsum_dvd]; exact tsum_congr hsplit
    have hsupp : (∑' k : ℕ, if p ∣ p * k then moebiusAvoidSetTerm S (p * k) else 0) =
        ∑' d : ℕ, if p ∣ d then moebiusAvoidSetTerm S d else 0 := by
      refine Function.Injective.tsum_eq
        (f := fun d : ℕ ↦ if p ∣ d then moebiusAvoidSetTerm S d else 0)
        (mul_right_injective₀ hp.ne_zero) fun d hd ↦ ?_
      by_cases hpd : p ∣ d
      · rcases hpd with ⟨k, rfl⟩; exact ⟨k, rfl⟩
      · simp [hpd] at hd
    have hmul_term : ∀ k : ℕ,
        (if p ∣ p * k then moebiusAvoidSetTerm S (p * k) else 0) =
          -((p : ℝ) ^ (-2 : ℤ)) * moebiusAvoidSetTerm (insert p S) k := fun k ↦ by
      rw [ite_eq_left (dvd_mul_right p k)]; dsimp only [moebiusAvoidSetTerm]
      by_cases hpk : p ∣ k
      · have hsq_dvd : p ^ 2 ∣ p * k := by rcases hpk with ⟨t, rfl⟩; exact ⟨t, by ring⟩
        have hnot_sqf : ¬ Squarefree (p * k) := fun h ↦
          hp.ne_one (Nat.isUnit_iff.mp (h p (by simpa [sq] using hsq_dvd)))
        have hnot_ins : ¬ ∀ ℓ ∈ insert p S, ¬ ℓ ∣ k := fun h ↦ h p (Finset.mem_insert_self p S) hpk
        rw [ite_eq_right hnot_ins, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sqf,
          Int.cast_zero, zero_div, ite_self, mul_zero]
      · have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk
        have hiff : (∀ ℓ ∈ S, ¬ ℓ ∣ p * k) ↔ (∀ ℓ ∈ insert p S, ¬ ℓ ∣ k) := by
          simp only [Finset.mem_insert, forall_eq_or_imp]
          refine ⟨fun h ↦ ⟨hpk, fun ℓ hℓ hd ↦ h ℓ hℓ (dvd_mul_of_dvd_right hd p)⟩, ?_⟩
          rintro ⟨_, h⟩ ℓ hℓ hd
          have hℓp : ℓ ≠ p := fun heq ↦ hpS (heq ▸ hℓ)
          have hℓ_prime := hS' ℓ hℓ
          have hℓ_nd : ¬ ℓ ∣ p := fun hdp ↦
            hℓp (((Nat.dvd_prime hp).mp hdp).resolve_left hℓ_prime.ne_one)
          exact h ℓ hℓ ((hℓ_prime.dvd_mul.mp hd).resolve_left hℓ_nd)
        by_cases hkS : ∀ ℓ ∈ insert p S, ¬ ℓ ∣ k
        · rw [ite_eq_left (hiff.mpr hkS), ite_eq_left hkS]
          have hmu : μ (p * k) = -μ k := by
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hp]; ring
          rw [hmu, Int.cast_neg, Nat.cast_mul, mul_pow,
            show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; ring
        · rw [ite_eq_right (fun h ↦ hkS (hiff.mp h)), ite_eq_right hkS, mul_zero]
    have hmul_sum : (∑' k : ℕ, -((p : ℝ) ^ (-2 : ℤ)) * moebiusAvoidSetTerm (insert p S) k) =
        -((p : ℝ) ^ (-2 : ℤ)) * ∑' k : ℕ, moebiusAvoidSetTerm (insert p S) k := tsum_mul_left
    rw [← hsupp] at htsum_eq; simp_rw [hmul_term] at htsum_eq; rw [hmul_sum] at htsum_eq
    have hfactor : (1 - (p : ℝ) ^ (-2 : ℤ)) * ∑' d : ℕ, moebiusAvoidSetTerm (insert p S) d =
        ∑' d : ℕ, moebiusAvoidSetTerm S d := by linarith
    have h1sub : 1 - (p : ℝ) ^ (-2 : ℤ) ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
        (by nlinarith : 4 ≤ (p : ℝ) ^ 2)]
    have hres := congrArg (fun z ↦ (1 - (p : ℝ) ^ (-2 : ℤ))⁻¹ * z) hfactor
    rw [← mul_assoc, inv_mul_cancel₀ h1sub, one_mul, ih hS'] at hres
    rw [hres, Finset.prod_insert hpS]; ring

private lemma tsum_moebiusCoprimeTerm_eq {q : ℕ} (hq : 1 ≤ q) :
    (∑' d : ℕ, moebiusCoprimeTerm q d) =
      (6 / Real.pi ^ 2) * ∏ ℓ ∈ q.primeFactors, (1 - (ℓ : ℝ) ^ (-2 : ℤ))⁻¹ := by
  have hcongr : moebiusCoprimeTerm q = moebiusAvoidSetTerm q.primeFactors := by
    funext d; dsimp only [moebiusCoprimeTerm, moebiusAvoidSetTerm]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hiff : Nat.Coprime d q ↔ ∀ ℓ ∈ q.primeFactors, ¬ ℓ ∣ d :=
        ⟨fun hcop ℓ hℓ hdvd ↦ (Nat.prime_of_mem_primeFactors hℓ).not_dvd_one
            (hcop ▸ Nat.dvd_gcd hdvd (Nat.dvd_of_mem_primeFactors hℓ)),
          fun h ↦ Nat.coprime_of_dvd fun ℓ hℓ hℓd hℓq ↦
            h ℓ (Nat.mem_primeFactors.mpr ⟨hℓ, hℓq, by omega⟩) hℓd⟩
      by_cases hc : Nat.Coprime d q
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h ↦ hc (hiff.mpr h))]
  rw [hcongr]
  exact tsum_moebiusAvoidSetTerm_eq q.primeFactors fun _ hℓ ↦ Nat.prime_of_mem_primeFactors hℓ

/-- Chinese remainder witness on `ℤ` for coprime moduli `m, n ≥ 1`. -/
theorem exists_crt_int {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n)
    (x : ZMod m) (y : ZMod n) :
    ∃ a : ℤ, (a : ZMod m) = x ∧ (a : ZMod n) = y ∧
      ∀ k : ℤ, ((k : ZMod m) = x ∧ (k : ZMod n) = y ↔
        (k : ZMod (m * n)) = (a : ZMod (m * n))) := by
  have hm0 : NeZero m := ⟨by omega⟩; have hn0 : NeZero n := ⟨by omega⟩
  let cr := Nat.chineseRemainder hcop x.val y.val
  let a : ℤ := (cr.1 : ℤ)
  have hax : (a : ZMod m) = x := by
    dsimp only [a]; rw [Int.cast_natCast]; conv_rhs => rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.2.1
  have hay : (a : ZMod n) = y := by
    dsimp only [a]; rw [Int.cast_natCast]; conv_rhs => rw [← ZMod.natCast_zmod_val y]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.2.2
  refine ⟨a, hax, hay, fun k ↦ ?_⟩
  rw [← hax, ← hay, ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff,
    ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd,
    Nat.cast_mul]
  have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  exact ⟨fun ⟨hm_dvd, hn_dvd⟩ ↦ hcopZ.mul_dvd hm_dvd hn_dvd,
    fun hmn ↦ ⟨dvd_trans (dvd_mul_right _ _) hmn, dvd_trans (dvd_mul_left _ _) hmn⟩⟩

/-- Quantitative $O_q(X^{1/2})$ asymptotic for positive squarefree integers in a reduced
arithmetic progression `m ≡ a [ZMOD q]`. -/
theorem oneSidedCount_squarefree_modEq_sub_isBigO {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) :
    (fun X : ℝ ↦ (oneSidedCount {m : ℤ | m ≡ a [ZMOD q] ∧ Squarefree m} X : ℝ) -
        sfDensityCoeff q * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  classical
  let E : Set ℤ := {m : ℤ | m ≡ a [ZMOD q] ∧ Squarefree m}
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hS_eq : ∀ X : ℝ, 1 ≤ X → (oneSidedCount E X : ℝ) = ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
      (μ d : ℝ) * (((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦
        (k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k).card : ℝ) := fun X hX ↦ by
    rw [oneSidedCount_eq_finset_card]
    have hfilt : ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ∈ E) =
        ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ≡ a [ZMOD q]).filter
          fun k : ℕ ↦ Squarefree k := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq,
        Int.squarefree_natCast, E]; tauto
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    have hM : Nat.sqrt ⌊X⌋₊ ≤ ⌊Real.sqrt X⌋₊ := by
      rw [Nat.le_floor_iff (Real.sqrt_nonneg X), ← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt <| (by rw [sq]; exact_mod_cast Nat.sqrt_le ⌊X⌋₊ :
        ((Nat.sqrt ⌊X⌋₊ : ℕ) : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have hinner : ∀ k ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun k : ℕ ↦ (k : ℤ) ≡ a [ZMOD q]),
        ((if Squarefree k then (1 : ℕ) else 0 : ℕ) : ℝ) =
          ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, if d ^ 2 ∣ k then (μ d : ℝ) else 0 := fun k hk ↦ by
      have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      simpa using (sum_Icc_moebius_ite_sq_dvd hm.1 hm.2 hM).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hfilt2 : ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k) =
        ((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦ (k : ℤ) ≡ a [ZMOD q]).filter fun k : ℕ ↦
          d ^ 2 ∣ k := by ext k; simp only [Finset.mem_filter]; tauto
    rw [hfilt2, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hinner_cop : ∀ (d : ℕ) (X : ℝ), 1 ≤ d → 1 ≤ X →
      |((μ d : ℝ) * (((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦
          (k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k).card : ℝ)) -
        moebiusCoprimeTerm q d * (X / (q : ℝ))| ≤ 2 := fun d X hd hX ↦ by
    by_cases hcop : Nat.Coprime d q
    · have hD : 1 ≤ q * d ^ 2 := Nat.mul_pos hq (pow_pos hd 2)
      have hD0 : NeZero (q * d ^ 2) := ⟨by omega⟩
      obtain ⟨r₀, _, _, hr₀_iff⟩ := exists_crt_int hq (Nat.succ_le_of_lt (pow_pos hd 2))
        (hcop.symm.pow_right 2) (a : ZMod q) (0 : ZMod (d ^ 2))
      let r : ℕ := (r₀ : ZMod (q * d ^ 2)).val
      have hr_lt : r < q * d ^ 2 := ZMod.val_lt _
      have hr_eq : ((r : ℤ) : ZMod (q * d ^ 2)) = (r₀ : ZMod (q * d ^ 2)) := by
        rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val (r₀ : ZMod (q * d ^ 2))
      have hcong_iff : ∀ k : ℕ, ((k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k) ↔ k % (q * d ^ 2) = r := by
        intro k
        rw [← ZMod.intCast_eq_intCast_iff (k : ℤ) a q,
          show d ^ 2 ∣ k ↔ ((k : ℤ) : ZMod (d ^ 2)) = 0 by
            rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff],
          hr₀_iff (k : ℤ), ← hr_eq, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr_lt]
      simp_rw [hcong_iff]
      have hterm : moebiusCoprimeTerm q d * (X / (q : ℝ)) =
          (μ d : ℝ) * (X / ((q * d ^ 2 : ℕ) : ℝ)) := by
        dsimp only [moebiusCoprimeTerm]; rw [ite_eq_left hcop, Nat.cast_mul, Nat.cast_pow]; ring
      rw [hterm, ← mul_sub, abs_mul]
      have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      exact (mul_le_mul hmu (abs_card_Icc_mod_eq_sub_div_le (q * d ^ 2) r hX hD hr_lt)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    · have hempty : (Finset.Icc 1 ⌊X⌋₊).filter
          (fun k : ℕ ↦ (k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _ hk
        let p := (Nat.gcd d q).minFac
        have hp : p.Prime := Nat.minFac_prime fun h1 ↦ hcop (Nat.coprime_iff_gcd_eq_one.mpr h1)
        have hpk : (p : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr
          (((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left d q)).trans
            (dvd_trans (dvd_pow_self d two_ne_zero) hk.2))
        have hpq : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right d q)
        have hpa : (p : ℤ) ∣ a := (dvd_sub_right hpk).mp
          (dvd_trans (Int.natCast_dvd_natCast.mpr hpq) (Int.modEq_iff_dvd.mp hk.1.symm))
        have hpgcd : p ∣ Int.gcd a q := Int.dvd_gcd hpa (Int.natCast_dvd_natCast.mpr hpq)
        rw [hgcd] at hpgcd; exact hp.not_dvd_one hpgcd
      simp [hempty, moebiusCoprimeTerm, hcop]
  have hpi2 : Real.pi ^ 2 ≠ 0 := by positivity [Real.pi_pos]
  have hcoeff_eq : sfDensityCoeff q = (∑' d : ℕ, moebiusCoprimeTerm q d) / (q : ℝ) := by
    rw [tsum_moebiusCoprimeTerm_eq hq, sfDensityCoeff_def]; field_simp [hqpos.ne', hpi2]
  refine IsBigO.of_bound (2 + 2 / (q : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  have hXpos : 0 < X := by linarith
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have hM1 : 1 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hX)
  have hM_le : (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hmain_split : (oneSidedCount E X : ℝ) - sfDensityCoeff q * X =
      (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
        ((μ d : ℝ) * (((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦
            (k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k).card : ℝ) -
          moebiusCoprimeTerm q d * (X / (q : ℝ)))) +
      (X / (q : ℝ)) * (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, moebiusCoprimeTerm q d -
          ∑' d : ℕ, moebiusCoprimeTerm q d) := by
    rw [hS_eq X hX, hcoeff_eq, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have h1 : |∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
      ((μ d : ℝ) * (((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦
          (k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k).card : ℝ) -
        moebiusCoprimeTerm q d * (X / (q : ℝ)))| ≤ 2 * Real.sqrt X := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
          |((μ d : ℝ) * (((Finset.Icc 1 ⌊X⌋₊).filter fun k : ℕ ↦
              (k : ℤ) ≡ a [ZMOD q] ∧ d ^ 2 ∣ k).card : ℝ) -
            moebiusCoprimeTerm q d * (X / (q : ℝ)))|
        ≤ ∑ _d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (2 : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ hinner_cop d X (Finset.mem_Icc.mp hd).1 hX
      _ = 2 * (⌊Real.sqrt X⌋₊ : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ ≤ 2 * Real.sqrt X := mul_le_mul_of_nonneg_left hM_le zero_le_two
  have h2 : |(X / (q : ℝ)) * (∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, moebiusCoprimeTerm q d -
        ∑' d : ℕ, moebiusCoprimeTerm q d)| ≤ (2 / (q : ℝ)) * Real.sqrt X := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hXpos.le hqpos.le)]
    have htail := abs_sum_moebiusCoprimeTerm_tail_le q ⌊Real.sqrt X⌋₊ hM1
    have hinv : ((⌊Real.sqrt X⌋₊ : ℝ))⁻¹ ≤ 2 / Real.sqrt X := by
      have hlt := Nat.lt_floor_add_one (Real.sqrt X)
      have h1M : (1 : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) := by exact_mod_cast hM1
      rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast hM1) hsqrt_pos]; linarith
    have hsq : X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hXpos.le).symm
    have h2sq : Real.sqrt X / Real.sqrt X = 1 := div_self hsqrt_pos.ne'
    calc (X / (q : ℝ)) * |∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, moebiusCoprimeTerm q d -
            ∑' d : ℕ, moebiusCoprimeTerm q d|
        ≤ (X / (q : ℝ)) * (2 / Real.sqrt X) :=
          mul_le_mul_of_nonneg_left (htail.trans hinv) (div_nonneg hXpos.le hqpos.le)
      _ = (2 / (q : ℝ)) * Real.sqrt X * (Real.sqrt X / Real.sqrt X) := by nth_rw 1 [hsq]; ring
      _ = (2 / (q : ℝ)) * Real.sqrt X := by rw [h2sq, mul_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hXpos.le _), hmain_split,
    ← Real.sqrt_eq_rpow]
  exact (abs_add_le _ _).trans (by linarith)

/-- Quantitative $O_q(X^{1/2})$ asymptotic for two-sided squarefree integers in a reduced
arithmetic progression `m ≡ a [ZMOD q]`. -/
theorem twoSidedCount_squarefree_modEq_sub_isBigO {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) :
    (fun X : ℝ ↦ (twoSidedCount {m : ℤ | m ≡ a [ZMOD q] ∧ Squarefree m} X : ℝ) -
        2 * sfDensityCoeff q * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have hneg_gcd : Int.gcd (-a) q = 1 := by simpa using hgcd
  have hpos := oneSidedCount_squarefree_modEq_sub_isBigO hq hgcd
  have hneg := oneSidedCount_squarefree_modEq_sub_isBigO hq hneg_gcd
  have hset_neg : {m : ℤ | -m ∈ {k : ℤ | k ≡ a [ZMOD q] ∧ Squarefree k}} =
      {m : ℤ | m ≡ -a [ZMOD q] ∧ Squarefree m} := by
    ext m; simp only [Set.mem_ofPred_eq, ← Int.squarefree_natAbs, Int.natAbs_neg]
    exact ⟨fun ⟨hm, hsq⟩ ↦ ⟨by simpa using hm.neg, hsq⟩,
      fun ⟨hm, hsq⟩ ↦ ⟨by simpa using hm.neg, hsq⟩⟩
  refine (hpos.add hneg).congr' ?_ EventuallyEq.rfl
  filter_upwards with X; rw [twoSidedCount_eq_oneSidedCount_add, hset_neg, Nat.cast_add]; ring

/-- Two-sided natural density of squarefree integers in a reduced arithmetic progression
`m ≡ a [ZMOD q]`. -/
theorem hasTwoSidedDensity_squarefree_modEq {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) :
    HasTwoSidedDensity {m : ℤ | m ≡ a [ZMOD q] ∧ Squarefree m} (sfDensityCoeff q) :=
  hasTwoSidedDensity_of_isBigO_rpow_half (twoSidedCount_squarefree_modEq_sub_isBigO hq hgcd)

/-- One-sided natural density of squarefree integers in a reduced arithmetic progression
`m ≡ a [ZMOD q]`. -/
theorem hasOneSidedDensity_squarefree_modEq {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hgcd : Int.gcd a q = 1) :
    HasOneSidedDensity {m : ℤ | m ≡ a [ZMOD q] ∧ Squarefree m} (sfDensityCoeff q) :=
  hasOneSidedDensity_of_isBigO_rpow_half (oneSidedCount_squarefree_modEq_sub_isBigO hq hgcd)

/-- Quantitative $O(X^{1/2})$ two-sided count asymptotic for `squarefreeIntSet`. -/
theorem twoSidedCount_squarefreeIntSet_sub_isBigO :
    (fun X : ℝ ↦ (twoSidedCount squarefreeIntSet X : ℝ) - 2 * (6 / Real.pi ^ 2) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have heq : squarefreeIntSet = {m : ℤ | m ≡ (0 : ℤ) [ZMOD (1 : ℕ)] ∧ Squarefree m} := by
    rw [squarefreeIntSet_eq]; ext m; simp [Int.modEq_one]
  rw [heq, ← sfDensityCoeff_one]
  exact twoSidedCount_squarefree_modEq_sub_isBigO (q := 1) (a := 0) le_rfl (by simp)

/-- Quantitative $O(X^{1/2})$ one-sided count asymptotic for `squarefreeIntSet`. -/
theorem oneSidedCount_squarefreeIntSet_sub_isBigO :
    (fun X : ℝ ↦ (oneSidedCount squarefreeIntSet X : ℝ) - (6 / Real.pi ^ 2) * X) =O[atTop]
      fun X : ℝ ↦ X ^ (1 / 2 : ℝ) := by
  have heq : squarefreeIntSet = {m : ℤ | m ≡ (0 : ℤ) [ZMOD (1 : ℕ)] ∧ Squarefree m} := by
    rw [squarefreeIntSet_eq]; ext m; simp [Int.modEq_one]
  rw [heq, ← sfDensityCoeff_one]
  exact oneSidedCount_squarefree_modEq_sub_isBigO (q := 1) (a := 0) le_rfl (by simp)

/-- Two-sided natural density `6 / π ^ 2` of `squarefreeIntSet`. -/
theorem hasTwoSidedDensity_squarefreeIntSet :
    HasTwoSidedDensity squarefreeIntSet (6 / Real.pi ^ 2) :=
  hasTwoSidedDensity_of_isBigO_rpow_half twoSidedCount_squarefreeIntSet_sub_isBigO

/-- One-sided natural density `6 / π ^ 2` of `squarefreeIntSet`. -/
theorem hasOneSidedDensity_squarefreeIntSet :
    HasOneSidedDensity squarefreeIntSet (6 / Real.pi ^ 2) :=
  hasOneSidedDensity_of_isBigO_rpow_half oneSidedCount_squarefreeIntSet_sub_isBigO

end SquarefreeAP

end Papers.arxiv_2510_20232

