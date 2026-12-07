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

public import PaperLib.SetTheory.Ordinal.ValentiniHierarchy

/-!
# Ordinal Powerset Hierarchy, Indexed Well-Ordered Families, and Raja's Set

This module formalizes Section 3.1 (lines 290–317) and the Appendix (lines 365–382) of Saeed
Salehi, *Cantor's Non-Equinumerosity Theorems, Inductively* (`arXiv:2510.15321`,
`Cantor-Induction-1.tex`) under standard Lean axioms, recalling Valentini's cumulative ordinal
powerset hierarchy and Raja's chain-free set from `PaperLib.SetTheory.Ordinal.ValentiniHierarchy`
and formalizing the indexed well-ordered family `(I, ≺, B)` formulations under conditions `(⋆')`
and `(*'')`.

## Main declarations

* `Papers.arxiv_2510_15321.valentiniStage`, `Papers.arxiv_2510_15321.valentiniSet`,
  `Papers.arxiv_2510_15321.valentiniSet_notMem_range`,
  `Papers.arxiv_2510_15321.not_surjective_powerset_valentini`,
  `Papers.arxiv_2510_15321.valentiniClosureOrdinal`,
  `Papers.arxiv_2510_15321.valentiniStage_nat_Iio`,
  `Papers.arxiv_2510_15321.valentiniClosureOrdinal_nat_Iio`: Valentini's cumulative ordinal
  stages `B_γ = {x : A | F x ⊆ ⋃ i < γ, B_i}`, their union `\mathcal{B} = ⋃ γ, B_γ`, Cantor's
  Powerset Theorem II (`\mathcal{B} ∉ Set.range F`), and the least closure ordinal, recalled from
  `PaperLib.SetTheory.Ordinal.ValentiniHierarchy`.
* `Papers.arxiv_2510_15321.rajaSet`, `Papers.arxiv_2510_15321.mem_rajaSet_iff`,
  `Papers.arxiv_2510_15321.mem_rajaSet_iff_pnat`,
  `Papers.arxiv_2510_15321.rajaSet_notMem_range`,
  `Papers.arxiv_2510_15321.not_surjective_powerset_raja`,
  `Papers.arxiv_2510_15321.valentiniSet_eq_rajaSet`: Raja's chain-free set `\mathcal{D}_\infty`,
  its range-avoidance theorem, and the Appendix proposition `\mathcal{B} = \mathcal{D}_\infty`,
  recalled from `PaperLib.SetTheory.Ordinal.ValentiniHierarchy`.
* `Papers.arxiv_2510_15321.IsStarPrimeFamily`,
  `Papers.arxiv_2510_15321.IsAstDoublePrimeFamily`,
  `Papers.arxiv_2510_15321.IsNonRedundantFamily`: predicates for indexed families `B : I → Set A`
  over `(I, r)` satisfying `(⋆')`, `(*'')`, and stagewise non-redundancy
  `∀ j, ¬ B j ⊆ ⋃ (i : I) (_ : r i j), B i`.
* `Papers.arxiv_2510_15321.subset_valentiniStage_typein_of_isStarPrimeFamily`,
  `Papers.arxiv_2510_15321.iUnion_subset_valentiniSet_of_isStarPrimeFamily`,
  `Papers.arxiv_2510_15321.eq_valentiniStage_typein_of_isAstDoublePrimeFamily`: comparison of
  well-ordered `(⋆')`- and `(*'')`-families with `valentiniStage` along `Ordinal.typein`.
* `Papers.arxiv_2510_15321.exists_proper_initialSeg_isStarPrimeFamily_unrestricted`,
  `Papers.arxiv_2510_15321.not_exists_maximal_isStarPrimeFamily_unrestricted`,
  `Papers.arxiv_2510_15321.not_exists_maximal_isStarPrimeFamily_unrestricted_nat`,
  `Papers.arxiv_2510_15321.exists_proper_initialSeg_isAstDoublePrimeFamily_unrestricted`,
  `Papers.arxiv_2510_15321.not_exists_maximal_isAstDoublePrimeFamily_unrestricted`,
  `Papers.arxiv_2510_15321.not_exists_maximal_isAstDoublePrimeFamily_unrestricted_nat`:
  unrestricted proper initial-segment extensions showing that without non-redundancy no
  `⊑`-maximal `(⋆')`- or `(*'')`-family exists.
* `Papers.arxiv_2510_15321.iUnion_notMem_range_of_maximal_isStarPrimeFamily`,
  `Papers.arxiv_2510_15321.exists_maximal_isStarPrimeFamily`,
  `Papers.arxiv_2510_15321.exists_maximal_isAstDoublePrimeFamily`,
  `Papers.arxiv_2510_15321.iUnion_eq_valentiniSet_of_maximal_isAstDoublePrimeFamily`,
  `Papers.arxiv_2510_15321.iUnion_eq_valentiniSet_of_maximal_isStarPrimeFamily`: existence in
  `Type u` and properties of `⊑`-maximal non-redundant `(⋆')`- and `(*'')`-families, together
  with concrete non-degenerate `ℕ` witness theorems.

## Source correspondence

* `Cantor-Induction-1.tex` (`arXiv:2510.15321`), Section 3.1, lines 290–294 (`(I, ≺, B)` family
  argument with condition `(⋆')`), lines 297–310 (Cantor's Powerset Theorem II and condition
  `(*')`), line 313 (first observation on `\mathcal{B}` via condition `(*'')`), lines 314–316
  (second observation introducing `\mathcal{D}_\infty` and Raja's range-avoidance property), and
  Appendix lines 365–382 (`\mathcal{B} = \mathcal{D}_\infty`).

## Formalization notes

* In Section 3.1 (lines 290–294 and line 313), the initial-segment relation
  `(I, ≺, B) ⊑ (I', ≺', B')` on well-ordered indexed families `B : I → Set A` omits a stagewise
  non-redundancy condition (`IsNonRedundantFamily`, requiring `¬ B j ⊆ ⋃_{i ≺ j} B_i` for each
  `j ∈ I`). Without non-redundancy, every well-ordered `(⋆')`-family extends strictly along
  `I ⊕ Unit` by setting `B' (Sum.inr ()) = ∅`
  (`exists_proper_initialSeg_isStarPrimeFamily_unrestricted`), and every well-ordered `(*'')`-family
  extends strictly along `I ⊕ Unit` by setting `B' (Sum.inr ()) = {x : A | F x ⊆ ⋃ i, B i}`
  (`exists_proper_initialSeg_isAstDoublePrimeFamily_unrestricted`), so no `⊑`-maximal family exists
  (`not_exists_maximal_isStarPrimeFamily_unrestricted`,
  `not_exists_maximal_isAstDoublePrimeFamily_unrestricted`). Adding `IsNonRedundantFamily` ensures
  that `⊑`-maximal families exist in `Type u` via `(valentiniClosureOrdinal F).ToType`
  (`exists_maximal_isStarPrimeFamily`, `exists_maximal_isAstDoublePrimeFamily`) and yields both
  `(⋃ i, B i) ∉ Set.range F` (`iUnion_notMem_range_of_maximal_isStarPrimeFamily`) and
  `(⋃ i, B i) = valentiniSet F` (`iUnion_eq_valentiniSet_of_maximal_isAstDoublePrimeFamily`).
-/

public section

universe u

namespace Papers.arxiv_2510_15321

open Set

/-! ### Valentini's transfinite hierarchy and Raja's set (recalled from `PaperLib`) -/

section ValentiniAndRajaRecall

variable {A : Type u}

/-- Cumulative transfinite stage `B_γ = {x : A | F x ⊆ ⋃ i < γ, B_i}`, recalled from
`Set.valentiniStage`. -/
abbrev valentiniStage (F : A → Set A) : Ordinal.{u} → Set A :=
  Set.valentiniStage F

/-- Union `\mathcal{B} = ⋃ γ : Ordinal.{u}, valentiniStage F γ`, recalled from
`Set.valentiniSet`. -/
abbrev valentiniSet (F : A → Set A) : Set A :=
  Set.valentiniSet F

/-- `valentiniSet F` does not belong to `Set.range F` (Cantor's Powerset Theorem II). -/
theorem valentiniSet_notMem_range (F : A → Set A) : valentiniSet F ∉ Set.range F :=
  Set.valentiniSet_notMem_range F

/-- Cantor's powerset theorem proved via `valentiniSet`: no `F : A → Set A` is surjective. -/
theorem not_surjective_powerset_valentini (F : A → Set A) : ¬ Function.Surjective F :=
  Set.not_surjective_powerset_valentini F

/-- The least closure ordinal `γ₀ : Ordinal.{u}` at which `valentiniStage F γ₀` adds no new
elements, recalled from `Set.valentiniClosureOrdinal`. -/
noncomputable abbrev valentiniClosureOrdinal (F : A → Set A) : Ordinal.{u} :=
  Set.valentiniClosureOrdinal F

/-- On `ℕ` with `F n = {k : ℕ | k < n}`, finite stage `m` of `valentiniStage` equals
`{k : ℕ | k ≤ m}`. -/
theorem valentiniStage_nat_Iio (m : ℕ) :
    valentiniStage (fun n : ℕ ↦ {k : ℕ | k < n}) (m : Ordinal.{0}) = {k : ℕ | k ≤ m} :=
  Set.valentiniStage_nat_Iio m

/-- On `ℕ` with `F n = {k : ℕ | k < n}`, the closure ordinal is `Ordinal.omega0`. -/
theorem valentiniClosureOrdinal_nat_Iio :
    valentiniClosureOrdinal (fun n : ℕ ↦ {k : ℕ | k < n}) = Ordinal.omega0 :=
  Set.valentiniClosureOrdinal_nat_Iio

/-- Raja's chain-free set `\mathcal{D}_\infty`, recalled from `Set.rajaSet`. -/
abbrev rajaSet (F : A → Set A) : Set A :=
  Set.rajaSet F

/-- Membership in `rajaSet F` holds iff no infinite `F`-membership sequence starts at `a`. -/
theorem mem_rajaSet_iff {F : A → Set A} {a : A} :
    a ∈ rajaSet F ↔ ¬ ∃ x : ℕ → A, x 0 ∈ F a ∧ ∀ n : ℕ, x (n + 1) ∈ F (x n) :=
  Set.mem_rajaSet_iff

/-- Equivalence between `0`-indexed `ℕ` and `1`-indexed `ℕ+` formulations of `rajaSet F`. -/
theorem mem_rajaSet_iff_pnat {F : A → Set A} {a : A} :
    a ∈ rajaSet F ↔ ¬ ∃ x : ℕ+ → A, x 1 ∈ F a ∧ ∀ n : ℕ+, x (n + 1) ∈ F (x n) :=
  Set.mem_rajaSet_iff_pnat

/-- Direct sequence-shift proof that `rajaSet F` does not belong to `Set.range F`. -/
theorem rajaSet_notMem_range (F : A → Set A) : rajaSet F ∉ Set.range F :=
  Set.rajaSet_notMem_range F

/-- Cantor's powerset theorem proved directly from `rajaSet_notMem_range`. -/
theorem not_surjective_powerset_raja (F : A → Set A) : ¬ Function.Surjective F :=
  Set.not_surjective_powerset_raja F

/-- Valentini's union `\mathcal{B}` coincides with Raja's chain-free set `\mathcal{D}_\infty`
(Appendix Proposition). -/
theorem valentiniSet_eq_rajaSet (F : A → Set A) : valentiniSet F = rajaSet F :=
  Set.valentiniSet_eq_rajaSet F

end ValentiniAndRajaRecall

/-! ### Indexed well-ordered families `(I, ≺, B)` under `(⋆')` and `(*'')` -/

section IndexedFamilies

variable {A I : Type u}

/-- Condition `(⋆')` on an indexed family `B : I → Set A` over `(I, r)` for `F : A → Set A`:
for every `j : I` and every `b ∈ B j`, `F b` is contained in `⋃ (i : I) (_ : r i j), B i`. -/
@[expose] def IsStarPrimeFamily (F : A → Set A) (r : I → I → Prop) (B : I → Set A) : Prop :=
  ∀ j : I, ∀ b ∈ B j, F b ⊆ ⋃ (i : I) (_ : r i j), B i

theorem isStarPrimeFamily_def (F : A → Set A) (r : I → I → Prop) (B : I → Set A) :
    IsStarPrimeFamily F r B = ∀ j : I, ∀ b ∈ B j, F b ⊆ ⋃ (i : I) (_ : r i j), B i :=
  rfl

@[simp, grind =]
theorem isStarPrimeFamily_iff {F : A → Set A} {r : I → I → Prop} {B : I → Set A} :
    IsStarPrimeFamily F r B ↔ ∀ j : I, ∀ b ∈ B j, F b ⊆ ⋃ (i : I) (_ : r i j), B i :=
  Iff.rfl

/-- Condition `(*'')` on an indexed family `B : I → Set A` over `(I, r)` for `F : A → Set A`:
each stage `B j` equals `{x : A | F x ⊆ ⋃ (i : I) (_ : r i j), B i}`. -/
@[expose] def IsAstDoublePrimeFamily (F : A → Set A) (r : I → I → Prop) (B : I → Set A) : Prop :=
  ∀ j : I, B j = {x : A | F x ⊆ ⋃ (i : I) (_ : r i j), B i}

theorem isAstDoublePrimeFamily_def (F : A → Set A) (r : I → I → Prop) (B : I → Set A) :
    IsAstDoublePrimeFamily F r B =
      ∀ j : I, B j = {x : A | F x ⊆ ⋃ (i : I) (_ : r i j), B i} :=
  rfl

@[simp, grind =]
theorem isAstDoublePrimeFamily_iff {F : A → Set A} {r : I → I → Prop} {B : I → Set A} :
    IsAstDoublePrimeFamily F r B ↔
      ∀ j : I, B j = {x : A | F x ⊆ ⋃ (i : I) (_ : r i j), B i} :=
  Iff.rfl

/-- Every indexed family satisfying `(*'')` also satisfies `(⋆')`. -/
theorem IsAstDoublePrimeFamily.isStarPrimeFamily {F : A → Set A} {r : I → I → Prop}
    {B : I → Set A} (hB : IsAstDoublePrimeFamily F r B) : IsStarPrimeFamily F r B := by
  intro j b hb
  rw [hB j] at hb
  exact hb

/-- Stagewise non-redundancy for an indexed family `B : I → Set A` over `(I, r)`: no stage `B j`
is contained in the union `⋃ (i : I) (_ : r i j), B i` of strictly earlier stages. -/
@[expose] def IsNonRedundantFamily (r : I → I → Prop) (B : I → Set A) : Prop :=
  ∀ j : I, ¬ B j ⊆ ⋃ (i : I) (_ : r i j), B i

theorem isNonRedundantFamily_def (r : I → I → Prop) (B : I → Set A) :
    IsNonRedundantFamily r B = ∀ j : I, ¬ B j ⊆ ⋃ (i : I) (_ : r i j), B i :=
  rfl

@[simp, grind =]
theorem isNonRedundantFamily_iff {r : I → I → Prop} {B : I → Set A} :
    IsNonRedundantFamily r B ↔ ∀ j : I, ¬ B j ⊆ ⋃ (i : I) (_ : r i j), B i :=
  Iff.rfl

/-! #### Comparison of `(⋆')`- and `(*'')`-families with `valentiniStage` -/

/-- Along any well-ordered `(⋆')`-family `(I, r, B)`, each stage `B j` is contained in
`valentiniStage F (Ordinal.typein r j)`. -/
theorem subset_valentiniStage_typein_of_isStarPrimeFamily (F : A → Set A) (r : I → I → Prop)
    [IsWellOrder I r] (B : I → Set A) (hB : IsStarPrimeFamily F r B) (j : I) :
    B j ⊆ valentiniStage F (Ordinal.typein r j) := by
  refine WellFounded.induction (C := fun j ↦ B j ⊆ valentiniStage F (Ordinal.typein r j))
    (IsWellOrder.wf (r := r)) j fun j ih ↦ ?_
  intro b hb
  rw [Set.mem_valentiniStage_iff]
  refine (hB j b hb).trans (iUnion₂_subset fun i hij ↦ ?_)
  exact (ih i hij).trans fun z hz ↦
    mem_iUnion₂.mpr ⟨Ordinal.typein r i, (Ordinal.typein_lt_typein r).mpr hij, hz⟩

/-- The union of any well-ordered `(⋆')`-family is contained in `valentiniSet F`. -/
theorem iUnion_subset_valentiniSet_of_isStarPrimeFamily (F : A → Set A) (r : I → I → Prop)
    [IsWellOrder I r] (B : I → Set A) (hB : IsStarPrimeFamily F r B) :
    (⋃ j : I, B j) ⊆ valentiniSet F :=
  iUnion_subset fun j ↦
    (subset_valentiniStage_typein_of_isStarPrimeFamily F r B hB j).trans
      (Set.subset_valentiniSet_valentiniStage F _)

/-- Along any well-ordered `(*'')`-family `(I, r, B)`, each stage `B j` coincides with
`valentiniStage F (Ordinal.typein r j)`. -/
theorem eq_valentiniStage_typein_of_isAstDoublePrimeFamily (F : A → Set A) (r : I → I → Prop)
    [IsWellOrder I r] (B : I → Set A) (hB : IsAstDoublePrimeFamily F r B) (j : I) :
    B j = valentiniStage F (Ordinal.typein r j) := by
  refine WellFounded.induction (C := fun j ↦ B j = valentiniStage F (Ordinal.typein r j))
    (IsWellOrder.wf (r := r)) j fun j ih ↦ ?_
  have hUnion :
      (⋃ (i : I) (_ : r i j), B i) =
        ⋃ α < Ordinal.typein r j, valentiniStage F α := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hij ↦ ?_
      rw [ih i hij]
      exact fun z hz ↦
        mem_iUnion₂.mpr ⟨Ordinal.typein r i, (Ordinal.typein_lt_typein r).mpr hij, hz⟩
    · refine iUnion₂_subset fun α hα ↦ ?_
      have hα_type : α < Ordinal.type r := hα.trans (Ordinal.typein_lt_type r j)
      obtain ⟨i, rfl⟩ := Ordinal.typein_surj r hα_type
      have hij : r i j := (Ordinal.typein_lt_typein r).mp hα
      rw [← ih i hij]
      exact fun z hz ↦ mem_iUnion₂.mpr ⟨i, hij, hz⟩
  rw [hB j, hUnion]
  exact (Set.valentiniStage_apply F (Ordinal.typein r j)).symm

/-! #### Lexicographic one-point extension helpers -/

private lemma biUnion_sumLex_inl (r : I → I → Prop) (B : I → Set A) (topSet : Set A) (j : I) :
    (⋃ (x : I ⊕ Unit) (_ : Sum.Lex r emptyRelation x (Sum.inl j)),
      Sum.elim B (fun _ ↦ topSet) x) = ⋃ (i : I) (_ : r i j), B i := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun x hx ↦ ?_
    cases x with
    | inl i =>
      exact fun z hz ↦ mem_iUnion₂.mpr ⟨i, Sum.lex_inl_inl.mp hx, hz⟩
    | inr u =>
      exact False.elim (Sum.lex_inr_inl hx)
  · refine iUnion₂_subset fun i hij ↦ ?_
    exact fun z hz ↦
      mem_iUnion₂.mpr ⟨Sum.inl i, Sum.Lex.inl (s := emptyRelation) hij, hz⟩

private lemma biUnion_sumLex_inr (r : I → I → Prop) (B : I → Set A) (topSet : Set A) (u : Unit) :
    (⋃ (x : I ⊕ Unit) (_ : Sum.Lex r emptyRelation x (Sum.inr u)),
      Sum.elim B (fun _ ↦ topSet) x) = ⋃ i : I, B i := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun x hx ↦ ?_
    cases x with
    | inl i =>
      exact subset_iUnion B i
    | inr v =>
      cases Sum.lex_inr_inr.mp hx
  · refine iUnion_subset fun i ↦ ?_
    exact fun z hz ↦
      mem_iUnion₂.mpr ⟨Sum.inl i, Sum.Lex.sep (r := r) (s := emptyRelation) i u, hz⟩

private lemma not_surjective_leAdd_unit (r : I → I → Prop) :
    ¬ Function.Surjective (InitialSeg.leAdd r (@emptyRelation Unit)) := by
  intro hsurj
  obtain ⟨i, hi⟩ := hsurj (Sum.inr ())
  exact Sum.inl_ne_inr hi

/-! #### Unrestricted counterexamples without `IsNonRedundantFamily` -/

/-- Without stagewise non-redundancy, every well-ordered `(⋆')`-family `(I, r, B)` admits a proper
initial-segment extension `(I ⊕ Unit, Sum.Lex r emptyRelation, B')` with `B' (Sum.inr ()) = ∅`
that still satisfies `(⋆')`. -/
theorem exists_proper_initialSeg_isStarPrimeFamily_unrestricted (F : A → Set A)
    (r : I → I → Prop) [IsWellOrder I r] (B : I → Set A) (hB : IsStarPrimeFamily F r B) :
    ∃ (I' : Type u) (r' : I' → I' → Prop) (_ : IsWellOrder I' r') (B' : I' → Set A)
      (e : InitialSeg r r'),
      IsStarPrimeFamily F r' B' ∧ (∀ i : I, B' (e i) = B i) ∧ ¬ Function.Surjective e := by
  refine ⟨I ⊕ Unit, Sum.Lex r emptyRelation, inferInstance, Sum.elim B (fun _ ↦ ∅),
    InitialSeg.leAdd r emptyRelation, ?_, fun _ ↦ rfl, not_surjective_leAdd_unit r⟩
  rintro (j | u) b hb
  · rw [biUnion_sumLex_inl]
    exact hB j b hb
  · cases hb

/-- Without `IsNonRedundantFamily`, no `⊑`-maximal well-ordered `(⋆')`-family exists for any
`F : A → Set A`. -/
theorem not_exists_maximal_isStarPrimeFamily_unrestricted (F : A → Set A) :
    ¬ ∃ (I : Type u) (r : I → I → Prop) (_ : IsWellOrder I r) (B : I → Set A),
      IsStarPrimeFamily F r B ∧
      ∀ (I' : Type u) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A),
        IsStarPrimeFamily F r' B' →
        ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e := by
  rintro ⟨I, r, hwo, B, hB, hmax⟩
  obtain ⟨I', r', hwo', B', e, hB', heB, hnsurj⟩ :=
    @exists_proper_initialSeg_isStarPrimeFamily_unrestricted A I F r hwo B hB
  exact hnsurj (@hmax I' r' hwo' B' hB' e heB)

/-- Concrete `ℕ`-instantiation refuting the existence of an unrestricted `⊑`-maximal `(⋆')`-family
for `F n = {k : ℕ | k < n}`. -/
theorem not_exists_maximal_isStarPrimeFamily_unrestricted_nat :
    ¬ ∃ (I : Type) (r : I → I → Prop) (_ : IsWellOrder I r) (B : I → Set ℕ),
      IsStarPrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r B ∧
      ∀ (I' : Type) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set ℕ),
        IsStarPrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r' B' →
        ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e :=
  not_exists_maximal_isStarPrimeFamily_unrestricted (fun n : ℕ ↦ {k : ℕ | k < n})

/-- Without stagewise non-redundancy, every well-ordered `(*'')`-family `(I, r, B)` admits a proper
initial-segment extension `(I ⊕ Unit, Sum.Lex r emptyRelation, B')` with
`B' (Sum.inr ()) = {x : A | F x ⊆ ⋃ i : I, B i}` that still satisfies `(*'')`. -/
theorem exists_proper_initialSeg_isAstDoublePrimeFamily_unrestricted (F : A → Set A)
    (r : I → I → Prop) [IsWellOrder I r] (B : I → Set A) (hB : IsAstDoublePrimeFamily F r B) :
    ∃ (I' : Type u) (r' : I' → I' → Prop) (_ : IsWellOrder I' r') (B' : I' → Set A)
      (e : InitialSeg r r'),
      IsAstDoublePrimeFamily F r' B' ∧ (∀ i : I, B' (e i) = B i) ∧ ¬ Function.Surjective e := by
  refine ⟨I ⊕ Unit, Sum.Lex r emptyRelation, inferInstance,
    Sum.elim B (fun _ ↦ {x : A | F x ⊆ ⋃ i : I, B i}),
    InitialSeg.leAdd r emptyRelation, ?_, fun _ ↦ rfl, not_surjective_leAdd_unit r⟩
  rintro (j | u)
  · rw [biUnion_sumLex_inl]
    exact hB j
  · rw [biUnion_sumLex_inr]
    rfl

/-- Without `IsNonRedundantFamily`, no `⊑`-maximal well-ordered `(*'')`-family exists for any
`F : A → Set A`. -/
theorem not_exists_maximal_isAstDoublePrimeFamily_unrestricted (F : A → Set A) :
    ¬ ∃ (I : Type u) (r : I → I → Prop) (_ : IsWellOrder I r) (B : I → Set A),
      IsAstDoublePrimeFamily F r B ∧
      ∀ (I' : Type u) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A),
        IsAstDoublePrimeFamily F r' B' →
        ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e := by
  rintro ⟨I, r, hwo, B, hB, hmax⟩
  obtain ⟨I', r', hwo', B', e, hB', heB, hnsurj⟩ :=
    @exists_proper_initialSeg_isAstDoublePrimeFamily_unrestricted A I F r hwo B hB
  exact hnsurj (@hmax I' r' hwo' B' hB' e heB)

/-- Concrete `ℕ`-instantiation refuting the existence of an unrestricted `⊑`-maximal
`(*'')`-family for `F n = {k : ℕ | k < n}`. -/
theorem not_exists_maximal_isAstDoublePrimeFamily_unrestricted_nat :
    ¬ ∃ (I : Type) (r : I → I → Prop) (_ : IsWellOrder I r) (B : I → Set ℕ),
      IsAstDoublePrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r B ∧
      ∀ (I' : Type) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set ℕ),
        IsAstDoublePrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r' B' →
        ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e :=
  not_exists_maximal_isAstDoublePrimeFamily_unrestricted (fun n : ℕ ↦ {k : ℕ | k < n})

/-! #### Repaired `(⋆')` and `(*'')` theorems and existence in `Type u` -/

/-- For any `⊑`-maximal non-redundant well-ordered `(⋆')`-family `(I, r, B)`, the union
`⋃ i : I, B i` does not belong to `Set.range F`. -/
theorem iUnion_notMem_range_of_maximal_isStarPrimeFamily (F : A → Set A) (r : I → I → Prop)
    [IsWellOrder I r] (B : I → Set A) (hB : IsStarPrimeFamily F r B)
    (hnr : IsNonRedundantFamily r B)
    (hmax : ∀ (I' : Type u) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A),
      IsStarPrimeFamily F r' B' → IsNonRedundantFamily r' B' →
      ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e) :
    (⋃ i : I, B i) ∉ Set.range F := by
  rintro ⟨a, ha⟩
  have ha_notMem : a ∉ ⋃ i : I, B i := by
    intro haU
    obtain ⟨j₀, hj₀_mem⟩ := mem_iUnion.mp haU
    obtain ⟨m, hm_mem, hm_min⟩ :=
      (IsWellOrder.wf (r := r)).has_min {j : I | a ∈ B j} ⟨j₀, hj₀_mem⟩
    have ha_in_Fa : a ∈ F a := ha.symm ▸ haU
    have hsub : a ∈ ⋃ (i : I) (_ : r i m), B i := (hB m a hm_mem) ha_in_Fa
    rcases mem_iUnion₂.mp hsub with ⟨i, him, hi_mem⟩
    exact hm_min i hi_mem him
  let B' : I ⊕ Unit → Set A := Sum.elim B (fun _ ↦ {a})
  have hB' : IsStarPrimeFamily F (Sum.Lex r emptyRelation) B' := by
    rintro (j | u) b hb
    · rw [biUnion_sumLex_inl]
      exact hB j b hb
    · obtain rfl : b = a := mem_singleton_iff.mp hb
      rw [biUnion_sumLex_inr, ha]
  have hnr' : IsNonRedundantFamily (Sum.Lex r emptyRelation) B' := by
    rintro (j | u)
    · rw [biUnion_sumLex_inl]
      exact hnr j
    · rw [biUnion_sumLex_inr]
      intro hsub
      exact ha_notMem (hsub (mem_singleton a))
  exact not_surjective_leAdd_unit r <|
    hmax (I ⊕ Unit) (Sum.Lex r emptyRelation) B' hB' hnr'
      (InitialSeg.leAdd r emptyRelation) (fun _ ↦ rfl)

private lemma surjective_of_valentiniSet_subset_iUnion (F : A → Set A) (r : I → I → Prop)
    (B : I → Set A) (hcov : valentiniSet F ⊆ ⋃ i : I, B i)
    {I' : Type u} (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A)
    (hB' : IsStarPrimeFamily F r' B') (hnr' : IsNonRedundantFamily r' B')
    (e : InitialSeg r r') (heB : ∀ i : I, B' (e i) = B i) :
    Function.Surjective e := by
  rcases e.eq_or_principal with hsurj | ⟨top, htop⟩
  · exact hsurj
  · exfalso
    refine hnr' top ?_
    have htop_sub : B' top ⊆ valentiniSet F :=
      (subset_valentiniStage_typein_of_isStarPrimeFamily F r' B' hB' top).trans
        (Set.subset_valentiniSet_valentiniStage F _)
    refine (htop_sub.trans hcov).trans (iUnion_subset fun i ↦ ?_)
    have hrel : r' (e i) top := (htop (e i)).mp (mem_range_self i)
    rw [← heB i]
    exact fun z hz ↦ mem_iUnion₂.mpr ⟨e i, hrel, hz⟩

private lemma closureToType_isAstDoublePrimeFamily (F : A → Set A) :
    IsAstDoublePrimeFamily F
      (· < · : (valentiniClosureOrdinal F).ToType → (valentiniClosureOrdinal F).ToType → Prop)
      (fun j ↦ valentiniStage F
        (Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j)) := by
  intro j
  have hUnion :
      (⋃ (i : (valentiniClosureOrdinal F).ToType) (_ : i < j),
        valentiniStage F (Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) i)) =
        ⋃ α < Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j,
          valentiniStage F α := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hij ↦ fun z hz ↦ ?_
      exact mem_iUnion₂.mpr
        ⟨Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) i,
          (Ordinal.typein_lt_typein (α := (valentiniClosureOrdinal F).ToType) (· < ·)).mpr hij,
          hz⟩
    · refine iUnion₂_subset fun α hα ↦ ?_
      have hα_lt : α < Ordinal.type (α := (valentiniClosureOrdinal F).ToType) (· < ·) :=
        hα.trans (Ordinal.typein_lt_type (α := (valentiniClosureOrdinal F).ToType) (· < ·) j)
      obtain ⟨i, rfl⟩ :=
        Ordinal.typein_surj (α := (valentiniClosureOrdinal F).ToType) (· < ·) hα_lt
      exact fun z hz ↦ mem_iUnion₂.mpr
        ⟨i, (Ordinal.typein_lt_typein (α := (valentiniClosureOrdinal F).ToType) (· < ·)).mp hα,
          hz⟩
  dsimp only
  rw [hUnion]
  exact Set.valentiniStage_apply F _

private lemma closureToType_isNonRedundantFamily (F : A → Set A) :
    IsNonRedundantFamily
      (· < · : (valentiniClosureOrdinal F).ToType → (valentiniClosureOrdinal F).ToType → Prop)
      (fun j ↦ valentiniStage F
        (Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j)) := by
  intro j hsub
  have hj_lt :
      Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j <
        valentiniClosureOrdinal F :=
    Ordinal.typein_lt_self j
  refine Set.not_valentiniStage_subset_of_lt_valentiniClosureOrdinal F hj_lt ?_
  refine hsub.trans (iUnion₂_subset fun i hij ↦ fun z hz ↦ ?_)
  exact mem_iUnion₂.mpr
    ⟨Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) i,
      (Ordinal.typein_lt_typein (α := (valentiniClosureOrdinal F).ToType) (· < ·)).mpr hij, hz⟩

private lemma closureToType_iUnion_eq_valentiniSet (F : A → Set A) :
    (⋃ j : (valentiniClosureOrdinal F).ToType,
      valentiniStage F
        (Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j)) =
      valentiniSet F := by
  refine Eq.trans ?_ (Set.valentiniSet_eq_biUnion_valentiniClosureOrdinal F).symm
  apply Subset.antisymm
  · refine iUnion_subset fun j ↦ fun z hz ↦ ?_
    exact mem_iUnion₂.mpr
      ⟨Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j,
        Ordinal.typein_lt_self j, hz⟩
  · refine iUnion₂_subset fun α hα ↦ ?_
    have hα_lt : α < Ordinal.type (α := (valentiniClosureOrdinal F).ToType) (· < ·) := by
      rwa [Ordinal.type_toType]
    obtain ⟨j, rfl⟩ :=
      Ordinal.typein_surj (α := (valentiniClosureOrdinal F).ToType) (· < ·) hα_lt
    exact subset_iUnion
      (fun i : (valentiniClosureOrdinal F).ToType ↦
        valentiniStage F (Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) i)) j

/-- For every `F : A → Set A`, there exists a `⊑`-maximal non-redundant well-ordered
`(*'')`-family in `Type u` (constructed on `(valentiniClosureOrdinal F).ToType`). -/
theorem exists_maximal_isAstDoublePrimeFamily (F : A → Set A) :
    ∃ (I : Type u) (r : I → I → Prop) (_ : IsWellOrder I r) (B : I → Set A),
      IsAstDoublePrimeFamily F r B ∧ IsNonRedundantFamily r B ∧
      ∀ (I' : Type u) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A),
        IsAstDoublePrimeFamily F r' B' → IsNonRedundantFamily r' B' →
        ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e := by
  refine ⟨(valentiniClosureOrdinal F).ToType, (· < ·), inferInstance,
    fun j ↦ valentiniStage F
      (Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j),
    closureToType_isAstDoublePrimeFamily F,
    closureToType_isNonRedundantFamily F, ?_⟩
  intro I' r' _ B' hB' hnr' e heB
  exact surjective_of_valentiniSet_subset_iUnion F (· < ·) _
    (closureToType_iUnion_eq_valentiniSet F).symm.subset r' B' hB'.isStarPrimeFamily hnr' e heB

/-- For every `F : A → Set A`, there exists a `⊑`-maximal non-redundant well-ordered
`(⋆')`-family in `Type u`. -/
theorem exists_maximal_isStarPrimeFamily (F : A → Set A) :
    ∃ (I : Type u) (r : I → I → Prop) (_ : IsWellOrder I r) (B : I → Set A),
      IsStarPrimeFamily F r B ∧ IsNonRedundantFamily r B ∧
      ∀ (I' : Type u) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A),
        IsStarPrimeFamily F r' B' → IsNonRedundantFamily r' B' →
        ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e := by
  refine ⟨(valentiniClosureOrdinal F).ToType, (· < ·), inferInstance,
    fun j ↦ valentiniStage F
      (Ordinal.typein (α := (valentiniClosureOrdinal F).ToType) (· < ·) j),
    (closureToType_isAstDoublePrimeFamily F).isStarPrimeFamily,
    closureToType_isNonRedundantFamily F, ?_⟩
  intro I' r' _ B' hB' hnr' e heB
  exact surjective_of_valentiniSet_subset_iUnion F (· < ·) _
    (closureToType_iUnion_eq_valentiniSet F).symm.subset r' B' hB' hnr' e heB

private lemma valentiniSet_subset_of_closed_step (F : A → Set A) (U : Set A)
    (hclosed : {x : A | F x ⊆ U} ⊆ U) : valentiniSet F ⊆ U := by
  refine iUnion_subset fun γ ↦ ?_
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro x hx
    rw [Set.mem_valentiniStage_iff] at hx
    exact hclosed (hx.trans (iUnion₂_subset fun i hi ↦ ih i hi))

/-- Every `⊑`-maximal non-redundant well-ordered `(*'')`-family `(I, r, B)` has union equal to
`valentiniSet F`. -/
theorem iUnion_eq_valentiniSet_of_maximal_isAstDoublePrimeFamily (F : A → Set A)
    (r : I → I → Prop) [IsWellOrder I r] (B : I → Set A) (hB : IsAstDoublePrimeFamily F r B)
    (hnr : IsNonRedundantFamily r B)
    (hmax : ∀ (I' : Type u) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A),
      IsAstDoublePrimeFamily F r' B' → IsNonRedundantFamily r' B' →
      ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e) :
    (⋃ i : I, B i) = valentiniSet F := by
  apply Subset.antisymm
  · exact iUnion_subset_valentiniSet_of_isStarPrimeFamily F r B hB.isStarPrimeFamily
  · by_contra hnot_sub
    have hstep_not_sub : ¬ {x : A | F x ⊆ ⋃ i : I, B i} ⊆ ⋃ i : I, B i := fun hclosed ↦
      hnot_sub (valentiniSet_subset_of_closed_step F (⋃ i : I, B i) hclosed)
    let B' : I ⊕ Unit → Set A := Sum.elim B (fun _ ↦ {x : A | F x ⊆ ⋃ i : I, B i})
    have hB' : IsAstDoublePrimeFamily F (Sum.Lex r emptyRelation) B' := by
      rintro (j | u)
      · rw [biUnion_sumLex_inl]
        exact hB j
      · rw [biUnion_sumLex_inr]
        rfl
    have hnr' : IsNonRedundantFamily (Sum.Lex r emptyRelation) B' := by
      rintro (j | u)
      · rw [biUnion_sumLex_inl]
        exact hnr j
      · rw [biUnion_sumLex_inr]
        exact hstep_not_sub
    exact not_surjective_leAdd_unit r <|
      hmax (I ⊕ Unit) (Sum.Lex r emptyRelation) B' hB' hnr'
        (InitialSeg.leAdd r emptyRelation) (fun _ ↦ rfl)

/-- Every `⊑`-maximal non-redundant well-ordered `(⋆')`-family `(I, r, B)` also has union equal to
`valentiniSet F`. -/
theorem iUnion_eq_valentiniSet_of_maximal_isStarPrimeFamily (F : A → Set A)
    (r : I → I → Prop) [IsWellOrder I r] (B : I → Set A) (hB : IsStarPrimeFamily F r B)
    (hnr : IsNonRedundantFamily r B)
    (hmax : ∀ (I' : Type u) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set A),
      IsStarPrimeFamily F r' B' → IsNonRedundantFamily r' B' →
      ∀ e : InitialSeg r r', (∀ i : I, B' (e i) = B i) → Function.Surjective e) :
    (⋃ i : I, B i) = valentiniSet F := by
  apply Subset.antisymm
  · exact iUnion_subset_valentiniSet_of_isStarPrimeFamily F r B hB
  · by_contra hnot_sub
    have hstep_not_sub : ¬ {x : A | F x ⊆ ⋃ i : I, B i} ⊆ ⋃ i : I, B i := fun hclosed ↦
      hnot_sub (valentiniSet_subset_of_closed_step F (⋃ i : I, B i) hclosed)
    let B' : I ⊕ Unit → Set A := Sum.elim B (fun _ ↦ {x : A | F x ⊆ ⋃ i : I, B i})
    have hB' : IsStarPrimeFamily F (Sum.Lex r emptyRelation) B' := by
      rintro (j | u) b hb
      · rw [biUnion_sumLex_inl]
        exact hB j b hb
      · rw [biUnion_sumLex_inr]
        exact hb
    have hnr' : IsNonRedundantFamily (Sum.Lex r emptyRelation) B' := by
      rintro (j | u)
      · rw [biUnion_sumLex_inl]
        exact hnr j
      · rw [biUnion_sumLex_inr]
        exact hstep_not_sub
    exact not_surjective_leAdd_unit r <|
      hmax (I ⊕ Unit) (Sum.Lex r emptyRelation) B' hB' hnr'
        (InitialSeg.leAdd r emptyRelation) (fun _ ↦ rfl)

end IndexedFamilies

/-! ### Non-degenerate concrete `ℕ` witnesses -/

section NatWitnesses

private lemma nat_Iic_isAstDoublePrimeFamily :
    IsAstDoublePrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·)
      (fun n : ℕ ↦ {k : ℕ | k ≤ n}) := by
  intro j
  ext x
  simp only [mem_ofPred_eq, subset_def, mem_iUnion, exists_prop]
  constructor
  · intro hxj k hkx
    exact ⟨k, lt_of_lt_of_le hkx hxj, le_rfl⟩
  · intro hx
    by_contra! hjx
    obtain ⟨i, hij, hji⟩ := hx j hjx
    omega

private lemma nat_Iic_isNonRedundantFamily :
    IsNonRedundantFamily (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n}) := by
  intro j hsub
  have hj : j ∈ ⋃ (i : ℕ) (_ : i < j), {k : ℕ | k ≤ i} := hsub (mem_ofPred_eq.mpr le_rfl)
  rcases mem_iUnion₂.mp hj with ⟨i, hij, hji⟩
  rw [mem_ofPred_eq] at hji
  omega

private lemma nat_Iic_maximal_isStarPrimeFamily :
    ∀ (I' : Type) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set ℕ),
      IsStarPrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r' B' →
      IsNonRedundantFamily r' B' →
      ∀ e : InitialSeg (· < ·) r',
        (∀ i : ℕ, B' (e i) = {k : ℕ | k ≤ i}) → Function.Surjective e := by
  intro I' r' _ B' hB' hnr' e heB
  refine surjective_of_valentiniSet_subset_iUnion
    (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n})
    (fun k _ ↦ mem_iUnion.mpr ⟨k, mem_ofPred_eq.mpr le_rfl⟩) r' B' hB' hnr' e heB

/-- Concrete non-degenerate `ℕ` witness (`A = ℕ`, `F n = {k : ℕ | k < n}`, `I = ℕ`,
`r = (· < ·)`, `B n = {k : ℕ | k ≤ n}`) inhabiting all joint hypotheses of
`iUnion_notMem_range_of_maximal_isStarPrimeFamily`. -/
theorem witness_iUnion_notMem_range_of_maximal_isStarPrimeFamily_nat :
    IsWellOrder ℕ (· < ·) ∧
      IsStarPrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n}) ∧
      IsNonRedundantFamily (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n}) ∧
      (∀ (I' : Type) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set ℕ),
        IsStarPrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r' B' →
        IsNonRedundantFamily r' B' →
        ∀ e : InitialSeg (· < ·) r',
          (∀ i : ℕ, B' (e i) = {k : ℕ | k ≤ i}) → Function.Surjective e) ∧
      (⋃ n : ℕ, {k : ℕ | k ≤ n}) ∉ Set.range (fun n : ℕ ↦ {k : ℕ | k < n}) :=
  ⟨inferInstance, nat_Iic_isAstDoublePrimeFamily.isStarPrimeFamily,
    nat_Iic_isNonRedundantFamily, nat_Iic_maximal_isStarPrimeFamily,
    iUnion_notMem_range_of_maximal_isStarPrimeFamily
      (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n})
      nat_Iic_isAstDoublePrimeFamily.isStarPrimeFamily nat_Iic_isNonRedundantFamily
      nat_Iic_maximal_isStarPrimeFamily⟩

/-- Concrete non-degenerate `ℕ` witness (`A = ℕ`, `F n = {k : ℕ | k < n}`, `I = ℕ`,
`r = (· < ·)`, `B n = {k : ℕ | k ≤ n}`) inhabiting all joint hypotheses of
`iUnion_eq_valentiniSet_of_maximal_isAstDoublePrimeFamily`. -/
theorem witness_iUnion_eq_valentiniSet_of_maximal_isAstDoublePrimeFamily_nat :
    IsWellOrder ℕ (· < ·) ∧
      IsAstDoublePrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·)
        (fun n : ℕ ↦ {k : ℕ | k ≤ n}) ∧
      IsNonRedundantFamily (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n}) ∧
      (∀ (I' : Type) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set ℕ),
        IsAstDoublePrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r' B' →
        IsNonRedundantFamily r' B' →
        ∀ e : InitialSeg (· < ·) r',
          (∀ i : ℕ, B' (e i) = {k : ℕ | k ≤ i}) → Function.Surjective e) ∧
      (⋃ n : ℕ, {k : ℕ | k ≤ n}) = valentiniSet (fun n : ℕ ↦ {k : ℕ | k < n}) := by
  have hmax :
      ∀ (I' : Type) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set ℕ),
        IsAstDoublePrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r' B' →
        IsNonRedundantFamily r' B' →
        ∀ e : InitialSeg (· < ·) r',
          (∀ i : ℕ, B' (e i) = {k : ℕ | k ≤ i}) → Function.Surjective e :=
    fun I' r' _ B' hB' hnr' e heB ↦
      nat_Iic_maximal_isStarPrimeFamily I' r' B' hB'.isStarPrimeFamily hnr' e heB
  exact ⟨inferInstance, nat_Iic_isAstDoublePrimeFamily,
    nat_Iic_isNonRedundantFamily, hmax,
    iUnion_eq_valentiniSet_of_maximal_isAstDoublePrimeFamily
      (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n})
      nat_Iic_isAstDoublePrimeFamily nat_Iic_isNonRedundantFamily hmax⟩

/-- Concrete non-degenerate `ℕ` witness (`A = ℕ`, `F n = {k : ℕ | k < n}`, `I = ℕ`,
`r = (· < ·)`, `B n = {k : ℕ | k ≤ n}`) inhabiting all joint hypotheses of
`iUnion_eq_valentiniSet_of_maximal_isStarPrimeFamily`. -/
theorem witness_iUnion_eq_valentiniSet_of_maximal_isStarPrimeFamily_nat :
    IsWellOrder ℕ (· < ·) ∧
      IsStarPrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n}) ∧
      IsNonRedundantFamily (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n}) ∧
      (∀ (I' : Type) (r' : I' → I' → Prop) [IsWellOrder I' r'] (B' : I' → Set ℕ),
        IsStarPrimeFamily (fun n : ℕ ↦ {k : ℕ | k < n}) r' B' →
        IsNonRedundantFamily r' B' →
        ∀ e : InitialSeg (· < ·) r',
          (∀ i : ℕ, B' (e i) = {k : ℕ | k ≤ i}) → Function.Surjective e) ∧
      (⋃ n : ℕ, {k : ℕ | k ≤ n}) = valentiniSet (fun n : ℕ ↦ {k : ℕ | k < n}) :=
  ⟨inferInstance, nat_Iic_isAstDoublePrimeFamily.isStarPrimeFamily,
    nat_Iic_isNonRedundantFamily, nat_Iic_maximal_isStarPrimeFamily,
    iUnion_eq_valentiniSet_of_maximal_isStarPrimeFamily
      (fun n : ℕ ↦ {k : ℕ | k < n}) (· < ·) (fun n : ℕ ↦ {k : ℕ | k ≤ n})
      nat_Iic_isAstDoublePrimeFamily.isStarPrimeFamily nat_Iic_isNonRedundantFamily
      nat_Iic_maximal_isStarPrimeFamily⟩

end NatWitnesses

end Papers.arxiv_2510_15321
