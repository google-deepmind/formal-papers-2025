module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi,
   "Cantor's Non-Equinumerosity Theorems, Inductively", arXiv:2510.15321
   (2026-08-25 source), https://arxiv.org/abs/2510.15321v3. Original paper
   copyright (c) 2026 Saeed Salehi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.SetTheory.Cardinal.BoolosPowerset

/-!
# Cantor's Powerset Theorem via Strong and Transfinite Induction

This module formalizes Section 3 (Preamble and Subsection 3.1, Theorems 3–4 and Remark 5) of
Saeed Salehi, *Cantor's Non-Equinumerosity Theorems, Inductively* (`arXiv:2510.15321`,
`Cantor-Induction-1.tex`, lines 219–285) under standard Lean axioms.

## Main declarations and source correspondence

* **Section 3 preamble (`Cantor-Induction-1.tex`, lines 219–225)**: `natInductiveDiag`,
  `natInductiveDiag_def`, `mem_natInductiveDiag_iff`, `zero_mem_natInductiveDiag_iff`,
  `natInductiveDiag_Iic_ne`, `natInductiveDiag_notMem_range`, `not_surjective_nat_set`, and
  `not_countable_set_nat` (strong-inductive powerset construction on `ℕ`).
* **Subsection 3.1, Theorem 3 (`Cantor-Induction-1.tex`, lines 232–256)**: `wellOrderStage`,
  `wellOrderStage_apply`, `wellOrderInductiveSet`, `wellOrderInductiveSet_def`,
  `wellOrderInductiveSet_lt_eq`, `wellOrderInductiveSet_le_eq`, `wellOrderInductiveSet_le_ne`,
  `wellOrderInductiveSet_notMem_range`, `not_surjective_powerset_of_isWellOrder`, and
  `not_surjective_powerset_of_exists_isWellOrder` (transfinite recursion along a well-ordering).
* **Subsection 3.1, Theorem 4 & Remark 5 (`Cantor-Induction-1.tex`, lines 258–284)**:
  `IsInitialSegSubset`, `IsExactPredImage`, `IsSubPredImage`,
  `notMem_range_of_maximal_isExactPredImage`, `notMem_range_of_maximal_isSubPredImage`,
  `exists_maximal_isExactPredImage`, `exists_maximal_isSubPredImage`,
  `not_surjective_powerset_boolos`, `boolosOrdSeq`, `boolosOrdSet`, `boolosOrdIndex`,
  `boolosOrdRel`, `isExactPredImage_boolosOrdSet`, `maximal_isExactPredImage_boolosOrdSet`, and
  `boolosOrdSet_notMem_range` (recalled from `PaperLib.SetTheory.Cardinal.BoolosPowerset`).
* **Concrete `ℕ` witnesses**: `witness_not_surjective_powerset_nat`,
  `witness_notMem_range_of_maximal_isExactPredImage_nat`, and
  `witness_notMem_range_of_maximal_isSubPredImage_nat` on `(ℕ, (<))` with `F n = {k : ℕ | k < n}`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2510_15321

open Set

/-! ### Strong Induction on the Powerset of `ℕ` -/

section NatPowerset

/-- Given `F : ℕ → Set ℕ`, the inductively constructed subset `X ⊆ ℕ` containing `n` if and only if
its strict initial segment `{k ∈ X | k < n}` equals `{k ∈ F n | k ≤ n}`. -/
def natInductiveDiag (F : ℕ → Set ℕ) : Set ℕ :=
  {n : ℕ | Nat.lt_wfRel.wf.fix
    (fun m rec ↦ {k : ℕ | ∃ hk : k < m, rec k hk} = {k ∈ F m | k ≤ m}) n}

/-- Unfolding definition of `natInductiveDiag F`. -/
theorem natInductiveDiag_def (F : ℕ → Set ℕ) :
    natInductiveDiag F =
      {n : ℕ | Nat.lt_wfRel.wf.fix
        (fun m rec ↦ {k : ℕ | ∃ hk : k < m, rec k hk} = {k ∈ F m | k ≤ m}) n} :=
  rfl

/-- Membership in `natInductiveDiag F` at stage `n` holds if and only if the strict initial segment
`{k ∈ natInductiveDiag F | k < n}` equals `{k ∈ F n | k ≤ n}`. -/
theorem mem_natInductiveDiag_iff (F : ℕ → Set ℕ) (n : ℕ) :
    n ∈ natInductiveDiag F ↔
      {k ∈ natInductiveDiag F | k < n} = {k ∈ F n | k ≤ n} := by
  change Nat.lt_wfRel.wf.fix
      (fun m rec ↦ {k : ℕ | ∃ hk : k < m, rec k hk} = {k ∈ F m | k ≤ m}) n ↔ _
  rw [WellFounded.fix_eq]
  have hseg :
      {k : ℕ | ∃ _ : k < n, k ∈ natInductiveDiag F} = {k ∈ natInductiveDiag F | k < n} := by
    ext k
    simp only [mem_ofPred_eq, exists_prop, and_comm]
  exact Eq.to_iff (congrArg (· = {k ∈ F n | k ≤ n}) hseg)

/-- At stage `0`, `0 ∈ natInductiveDiag F` holds if and only if `0 ∉ F 0`. -/
@[simp, grind =]
theorem zero_mem_natInductiveDiag_iff (F : ℕ → Set ℕ) :
    0 ∈ natInductiveDiag F ↔ 0 ∉ F 0 := by
  rw [mem_natInductiveDiag_iff]
  constructor
  · intro h h0
    have hmem : 0 ∈ {k ∈ F 0 | k ≤ 0} := ⟨h0, le_rfl⟩
    rw [← h] at hmem
    exact Nat.not_lt_zero 0 hmem.2
  · intro h0
    ext k
    simp only [mem_ofPred_eq, Nat.not_lt_zero, and_false, Nat.le_zero, false_iff, not_and]
    rintro hk rfl
    exact h0 hk

/-- For every `m : ℕ`, the closed initial segment `{k ∈ natInductiveDiag F | k ≤ m}` differs from
`{k ∈ F m | k ≤ m}`. -/
theorem natInductiveDiag_Iic_ne (F : ℕ → Set ℕ) (m : ℕ) :
    {k ∈ natInductiveDiag F | k ≤ m} ≠ {k ∈ F m | k ≤ m} := by
  by_cases hm : m ∈ natInductiveDiag F
  · have hlt_eq : {k ∈ natInductiveDiag F | k < m} = {k ∈ F m | k ≤ m} :=
      (mem_natInductiveDiag_iff F m).mp hm
    rw [← hlt_eq]
    intro heq
    have hm_le : m ∈ {k ∈ natInductiveDiag F | k ≤ m} := ⟨hm, le_rfl⟩
    rw [heq] at hm_le
    exact lt_irrefl m hm_le.2
  · have hlt_ne : {k ∈ natInductiveDiag F | k < m} ≠ {k ∈ F m | k ≤ m} :=
      mt (mem_natInductiveDiag_iff F m).mpr hm
    have hle_eq : {k ∈ natInductiveDiag F | k ≤ m} = {k ∈ natInductiveDiag F | k < m} := by
      ext k
      simp only [mem_ofPred_eq, and_congr_right_iff]
      intro hk
      refine ⟨fun hkm ↦ lt_of_le_of_ne hkm ?_, le_of_lt⟩
      rintro rfl
      exact hm hk
    rwa [hle_eq]

/-- The inductively defined set `natInductiveDiag F` does not belong to `Set.range F`. -/
theorem natInductiveDiag_notMem_range (F : ℕ → Set ℕ) :
    natInductiveDiag F ∉ Set.range F := by
  rintro ⟨m, hm⟩
  apply natInductiveDiag_Iic_ne F m
  rw [hm]

/-- No function `F : ℕ → Set ℕ` is surjective. -/
theorem not_surjective_nat_set (F : ℕ → Set ℕ) : ¬ Function.Surjective F := by
  intro hsurj
  rcases hsurj (natInductiveDiag F) with ⟨m, hm⟩
  exact natInductiveDiag_notMem_range F ⟨m, hm⟩

/-- The powerset `Set ℕ` is uncountable. -/
theorem not_countable_set_nat : ¬ Countable (Set ℕ) := by
  intro hc
  rcases countable_iff_exists_surjective.mp hc with ⟨F, hF⟩
  exact not_surjective_nat_set F hF

end NatPowerset

/-! ### Powerset Theorem for Well-Ordered Sets -/

section WellOrderedPowerset

variable {A : Type u}

/-- Given a well-ordering `r` on `A` and `F : A → Set A`, the stage `B_a ⊆ A` defined by
well-founded recursion on `r`: `∅` when `⋃_{i ≺ a} B_i ≠ {x ∈ F a | r x a ∨ x = a}`, and `{a}`
otherwise. -/
noncomputable def wellOrderStage (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) : A → Set A :=
  by classical exact (IsWellOrder.wf (r := r)).fix fun a rec ↦
    if (⋃ (i : A) (hi : r i a), rec i hi) ≠ {x ∈ F a | r x a ∨ x = a} then ∅ else {a}

/-- Unfolding equation for `wellOrderStage r F a` in terms of strictly earlier stages. -/
theorem wellOrderStage_apply (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) (a : A) :
    wellOrderStage r F a =
      by classical exact
        if (⋃ (i : A) (_ : r i a), wellOrderStage r F i) ≠ {x ∈ F a | r x a ∨ x = a} then ∅
        else {a} := by
  classical
  exact WellFounded.fix_eq _ _ a

private lemma wellOrderStage_subset_singleton (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) (a : A) :
    wellOrderStage r F a ⊆ {a} := by
  rw [wellOrderStage_apply]
  split_ifs
  · exact empty_subset _
  · exact Subset.rfl

/-- The union `B = ⋃ a, wellOrderStage r F a` constructed by transfinite recursion along a
well-ordering `r` on `A`. -/
noncomputable def wellOrderInductiveSet (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) : Set A :=
  ⋃ a : A, wellOrderStage r F a

/-- Unfolding definition of `wellOrderInductiveSet r F`. -/
theorem wellOrderInductiveSet_def (r : A → A → Prop) [IsWellOrder A r] (F : A → Set A) :
    wellOrderInductiveSet r F = ⋃ a : A, wellOrderStage r F a :=
  rfl

/-- The strict initial cut `{x ∈ wellOrderInductiveSet r F | r x a}` equals the union of stages
`wellOrderStage r F i` over `r i a`. -/
theorem wellOrderInductiveSet_lt_eq (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) (a : A) :
    {x ∈ wellOrderInductiveSet r F | r x a} =
      ⋃ (i : A) (_ : r i a), wellOrderStage r F i := by
  ext x
  simp only [wellOrderInductiveSet_def, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨i, hxi⟩, hxa⟩
    have hxeq : x = i := mem_singleton_iff.mp (wellOrderStage_subset_singleton r F i hxi)
    subst hxeq
    exact ⟨x, hxa, hxi⟩
  · rintro ⟨i, hia, hxi⟩
    have hxeq : x = i := mem_singleton_iff.mp (wellOrderStage_subset_singleton r F i hxi)
    subst hxeq
    exact ⟨⟨x, hxi⟩, hia⟩

/-- The weak initial cut `{x ∈ wellOrderInductiveSet r F | r x a ∨ x = a}` equals the union of
stages `wellOrderStage r F i` over `r i a ∨ i = a`. -/
theorem wellOrderInductiveSet_le_eq (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) (a : A) :
    {x ∈ wellOrderInductiveSet r F | r x a ∨ x = a} =
      ⋃ (i : A) (_ : r i a ∨ i = a), wellOrderStage r F i := by
  ext x
  simp only [wellOrderInductiveSet_def, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨i, hxi⟩, hxa⟩
    have hxeq : x = i := mem_singleton_iff.mp (wellOrderStage_subset_singleton r F i hxi)
    subst hxeq
    exact ⟨x, hxa, hxi⟩
  · rintro ⟨i, hia, hxi⟩
    have hxeq : x = i := mem_singleton_iff.mp (wellOrderStage_subset_singleton r F i hxi)
    subst hxeq
    exact ⟨⟨x, hxi⟩, hia⟩

/-- At every element `a : A`, the weak initial cut of `wellOrderInductiveSet r F` differs from
`{x ∈ F a | r x a ∨ x = a}`. -/
theorem wellOrderInductiveSet_le_ne (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) (a : A) :
    {x ∈ wellOrderInductiveSet r F | r x a ∨ x = a} ≠ {x ∈ F a | r x a ∨ x = a} := by
  have hdecomp :
      {x ∈ wellOrderInductiveSet r F | r x a ∨ x = a} =
        (⋃ (i : A) (_ : r i a), wellOrderStage r F i) ∪ wellOrderStage r F a := by
    rw [wellOrderInductiveSet_le_eq]
    ext x
    simp only [mem_iUnion, exists_prop, mem_union]
    constructor
    · rintro ⟨i, hia | rfl, hxi⟩
      · exact Or.inl ⟨i, hia, hxi⟩
      · exact Or.inr hxi
    · rintro (⟨i, hia, hxi⟩ | hxa)
      · exact ⟨i, Or.inl hia, hxi⟩
      · exact ⟨a, Or.inr rfl, hxa⟩
  rw [hdecomp, wellOrderStage_apply]
  split_ifs with hne
  · rwa [union_empty]
  · push Not at hne
    intro heq
    have ha_mem : a ∈ (⋃ (i : A) (_ : r i a), wellOrderStage r F i) ∪ {a} :=
      mem_union_right _ (mem_singleton a)
    rw [heq, ← hne, mem_iUnion] at ha_mem
    rcases ha_mem with ⟨i, hi⟩
    rw [mem_iUnion] at hi
    rcases hi with ⟨hia, hai⟩
    have haeq : a = i := mem_singleton_iff.mp (wellOrderStage_subset_singleton r F i hai)
    subst haeq
    exact irrefl_of r a hia

/-- For any well-ordering `r` on `A` and `F : A → Set A`, `wellOrderInductiveSet r F` lies outside
`Set.range F`. -/
theorem wellOrderInductiveSet_notMem_range (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) :
    wellOrderInductiveSet r F ∉ Set.range F := by
  rintro ⟨a, ha⟩
  apply wellOrderInductiveSet_le_ne r F a
  rw [ha]

/-- If `(A, r)` is a well-ordered type, then no function `F : A → Set A` is surjective. -/
theorem not_surjective_powerset_of_isWellOrder (r : A → A → Prop) [IsWellOrder A r]
    (F : A → Set A) : ¬ Function.Surjective F := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (wellOrderInductiveSet r F)
  exact wellOrderInductiveSet_notMem_range r F ⟨a, ha⟩

/-- If `A` admits a well-ordering, then no function `F : A → Set A` is surjective. -/
theorem not_surjective_powerset_of_exists_isWellOrder
    (hWO : ∃ r : A → A → Prop, IsWellOrder A r) (F : A → Set A) :
    ¬ Function.Surjective F := by
  rcases hWO with ⟨r, hr⟩
  exact @not_surjective_powerset_of_isWellOrder A r hr F

end WellOrderedPowerset

/-! ### Recall of Boolos's Maximal Well-Ordered Subsets and Ordinal Sequence -/

section BoolosRecall

variable {A : Type u}

/-- Initial-segment inclusion `(B, r) ⊑ (B', r')` of ordered subsets of `A`, recalled from
`Set.IsInitialSegSubset`. -/
abbrev IsInitialSegSubset (B : Set A) (r : B → B → Prop)
    (B' : Set A) (r' : B' → B' → Prop) : Prop :=
  Set.IsInitialSegSubset B r B' r'

/-- Exact predecessor-image condition `(*)` for `F : A → Set A` on `(B, r)`, recalled from
`Set.IsExactPredImage`. -/
abbrev IsExactPredImage (F : A → Set A) (B : Set A) (r : B → B → Prop) : Prop :=
  Set.IsExactPredImage F B r

/-- Relaxed predecessor-image condition `(⋆)` for `F : A → Set A` on `(B, r)`, recalled from
`Set.IsSubPredImage`. -/
abbrev IsSubPredImage (F : A → Set A) (B : Set A) (r : B → B → Prop) : Prop :=
  Set.IsSubPredImage F B r

/-- Any `⊑`-maximal well-ordered subset `(B, r)` satisfying `IsExactPredImage F B r` lies outside
`Set.range F` (Theorem 4). -/
theorem notMem_range_of_maximal_isExactPredImage (F : A → Set A)
    (B : Set A) (r : B → B → Prop) [IsWellOrder B r]
    (hB : IsExactPredImage F B r)
    (hmax : ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
      IsExactPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B) :
    B ∉ Set.range F :=
  Set.notMem_range_of_maximal_isExactPredImage F B r hB hmax

/-- Any `⊑`-maximal well-ordered subset `(B, r)` satisfying `IsSubPredImage F B r` lies outside
`Set.range F` (Remark 5). -/
theorem notMem_range_of_maximal_isSubPredImage (F : A → Set A)
    (B : Set A) (r : B → B → Prop) [IsWellOrder B r]
    (hB : IsSubPredImage F B r)
    (hmax : ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
      IsSubPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B) :
    B ∉ Set.range F :=
  Set.notMem_range_of_maximal_isSubPredImage F B r hB hmax

/-- Zorn existence of a `⊑`-maximal well-ordered subset satisfying `IsExactPredImage F`
(Remark 5). -/
theorem exists_maximal_isExactPredImage (F : A → Set A) :
    ∃ (B : Set A) (r : B → B → Prop), IsWellOrder B r ∧ IsExactPredImage F B r ∧
      ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
        IsExactPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B :=
  Set.exists_maximal_isExactPredImage F

/-- Zorn existence of a `⊑`-maximal well-ordered subset satisfying `IsSubPredImage F`
(Remark 5). -/
theorem exists_maximal_isSubPredImage (F : A → Set A) :
    ∃ (B : Set A) (r : B → B → Prop), IsWellOrder B r ∧ IsSubPredImage F B r ∧
      ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
        IsSubPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B :=
  Set.exists_maximal_isSubPredImage F

/-- Cantor's powerset theorem via maximal well-ordered subsets: no `F : A → Set A` is
surjective. -/
theorem not_surjective_powerset_boolos (F : A → Set A) : ¬ Function.Surjective F :=
  Set.not_surjective_powerset_boolos F

/-- Boolos's transfinite ordinal sequence `b_γ : Option A`, recalled from `Set.boolosOrdSeq`. -/
noncomputable abbrev boolosOrdSeq (F : A → Set A) : Ordinal.{u} → Option A :=
  Set.boolosOrdSeq F

/-- The subset `B = {b_γ}_{γ ∈ Ord} ⊆ A`, recalled from `Set.boolosOrdSet`. -/
abbrev boolosOrdSet (F : A → Set A) : Set A :=
  Set.boolosOrdSet F

/-- The unique ordinal index `γ` of an element `b : boolosOrdSet F`, recalled from
`Set.boolosOrdIndex`. -/
noncomputable abbrev boolosOrdIndex (F : A → Set A) (b : boolosOrdSet F) : Ordinal.{u} :=
  Set.boolosOrdIndex F b

/-- The canonical well-order on `boolosOrdSet F`, recalled from `Set.boolosOrdRel`. -/
abbrev boolosOrdRel (F : A → Set A) (b₁ b₂ : boolosOrdSet F) : Prop :=
  Set.boolosOrdRel F b₁ b₂

/-- `(boolosOrdSet F, boolosOrdRel F)` satisfies `IsExactPredImage F` (Remark 5). -/
theorem isExactPredImage_boolosOrdSet (F : A → Set A) :
    IsExactPredImage F (boolosOrdSet F) (boolosOrdRel F) :=
  Set.isExactPredImage_boolosOrdSet F

/-- `(boolosOrdSet F, boolosOrdRel F)` is `⊑`-maximal for `IsExactPredImage F` (Remark 5). -/
theorem maximal_isExactPredImage_boolosOrdSet (F : A → Set A)
    (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r']
    (hB' : IsExactPredImage F B' r')
    (hinit : IsInitialSegSubset (boolosOrdSet F) (boolosOrdRel F) B' r') :
    B' = boolosOrdSet F :=
  Set.maximal_isExactPredImage_boolosOrdSet F B' r' hB' hinit

/-- `boolosOrdSet F` lies outside `Set.range F` (Remark 5). -/
theorem boolosOrdSet_notMem_range (F : A → Set A) :
    boolosOrdSet F ∉ Set.range F :=
  Set.boolosOrdSet_notMem_range F

end BoolosRecall

/-! ### Non-Degenerate Concrete Witnesses on `ℕ` -/

section NatWitnesses

/-- Non-degenerate witness on `ℕ` inhabiting the well-ordering hypothesis of
`not_surjective_powerset_of_exists_isWellOrder` with `F n = {k : ℕ | k < n}` and concluding
non-surjectivity. -/
theorem witness_not_surjective_powerset_nat :
    (∃ r : ℕ → ℕ → Prop, IsWellOrder ℕ r) ∧
      ¬ Function.Surjective (fun n : ℕ ↦ {k : ℕ | k < n}) :=
  ⟨⟨(· < ·), inferInstance⟩,
    not_surjective_powerset_of_exists_isWellOrder ⟨(· < ·), inferInstance⟩ _⟩

/-- Non-degenerate witness on `(ℕ, (<))` with `F n = {k : ℕ | k < n}`, `B = Set.univ`, and
`r x y := x.1 < y.1`, inhabiting all joint hypotheses of
`notMem_range_of_maximal_isExactPredImage` and concluding `Set.univ ∉ Set.range F`. -/
theorem witness_notMem_range_of_maximal_isExactPredImage_nat :
    (Set.univ : Set ℕ).Nonempty ∧
      IsWellOrder (Set.univ : Set ℕ) (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) ∧
      IsExactPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) Set.univ
        (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) ∧
      (∀ (B' : Set ℕ) (r' : B' → B' → Prop) [IsWellOrder B' r'],
        IsExactPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) B' r' →
        IsInitialSegSubset Set.univ (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) B' r' →
        B' = Set.univ) ∧
      (Set.univ : Set ℕ) ∉ Set.range (fun n : ℕ ↦ {k : ℕ | k < n}) := by
  have hwo : IsWellOrder (Set.univ : Set ℕ) (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) := {
    trichotomous := fun x y hxy hyx ↦
      Subtype.ext (Std.Trichotomous.trichotomous x.1 y.1 hxy hyx)
    wf := InvImage.wf Subtype.val wellFounded_lt
  }
  have hexact : IsExactPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) Set.univ
      (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) :=
    Set.isExactPredImage_nat_lt
  have hmax : ∀ (B' : Set ℕ) (r' : B' → B' → Prop) [IsWellOrder B' r'],
      IsExactPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) B' r' →
      IsInitialSegSubset Set.univ (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) B' r' →
      B' = Set.univ := by
    intro B' r' _ _ hinit
    rcases hinit with ⟨hsub, _, _⟩
    exact eq_univ_of_univ_subset hsub
  exact ⟨univ_nonempty, hwo, hexact, hmax,
    @notMem_range_of_maximal_isExactPredImage ℕ (fun n : ℕ ↦ {k : ℕ | k < n})
      Set.univ (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) hwo hexact hmax⟩

/-- Non-degenerate witness on `(ℕ, (<))` with `F n = {k : ℕ | k < n}`, `B = Set.univ`, and
`r x y := x.1 < y.1`, inhabiting all joint hypotheses of
`notMem_range_of_maximal_isSubPredImage` and concluding `Set.univ ∉ Set.range F`. -/
theorem witness_notMem_range_of_maximal_isSubPredImage_nat :
    (Set.univ : Set ℕ).Nonempty ∧
      IsWellOrder (Set.univ : Set ℕ) (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) ∧
      IsSubPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) Set.univ
        (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) ∧
      (∀ (B' : Set ℕ) (r' : B' → B' → Prop) [IsWellOrder B' r'],
        IsSubPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) B' r' →
        IsInitialSegSubset Set.univ (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) B' r' →
        B' = Set.univ) ∧
      (Set.univ : Set ℕ) ∉ Set.range (fun n : ℕ ↦ {k : ℕ | k < n}) := by
  have hwo : IsWellOrder (Set.univ : Set ℕ) (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) := {
    trichotomous := fun x y hxy hyx ↦
      Subtype.ext (Std.Trichotomous.trichotomous x.1 y.1 hxy hyx)
    wf := InvImage.wf Subtype.val wellFounded_lt
  }
  have hsub : IsSubPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) Set.univ
      (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) :=
    Set.isSubPredImage_nat_lt
  have hmax : ∀ (B' : Set ℕ) (r' : B' → B' → Prop) [IsWellOrder B' r'],
      IsSubPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) B' r' →
      IsInitialSegSubset Set.univ (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) B' r' →
      B' = Set.univ := by
    intro B' r' _ _ hinit
    rcases hinit with ⟨hsub', _, _⟩
    exact eq_univ_of_univ_subset hsub'
  exact ⟨univ_nonempty, hwo, hsub, hmax,
    @notMem_range_of_maximal_isSubPredImage ℕ (fun n : ℕ ↦ {k : ℕ | k < n})
      Set.univ (fun x y : (Set.univ : Set ℕ) ↦ x.1 < y.1) hwo hsub hmax⟩

end NatWitnesses

end Papers.arxiv_2510_15321
