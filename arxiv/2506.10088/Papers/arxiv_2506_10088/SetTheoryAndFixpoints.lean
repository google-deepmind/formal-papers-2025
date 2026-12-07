module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, "Notes on applicative
   matching logic", arXiv:2506.10088 (v3), https://arxiv.org/abs/2506.10088. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Order.FixedPoints

import Mathlib.Data.Set.Lattice.Bounded

/-!
# Set Theory, Extended Application, and the Knaster-Tarski Theorem

This module formalizes Appendix B of Laurenţiu Leuştean, *Notes on applicative
matching logic* (`arXiv:2506.10088v3`):

- **Set-theoretic identities (`appendix-set-theory.tex`, lines 41–93)**: Boolean identities for
  union, intersection, difference, symmetric difference `symmDiff`, complement `Bᶜ := Set.univ \ B`,
  and indexed families of subsets `B : ι → Set A` (including empty index types where
  `⋂ i, B i = Set.univ`).
- **Extended application (`appSet`, `appendix-set-theory-app.tex`)**: lifting binary set-valued
  application `app : A → A → Set A` to `appSet app B C := ⋃ b ∈ B, ⋃ c ∈ C, app b c` on `Set A`,
  together with all 12 distributivity, intersection, monotonicity, and complement-antitonicity
  properties.
- **Knaster-Tarski fixpoint theorem (`IsFixpoint`, `IsLeastFixpoint`, `IsGreatestFixpoint`,
  `muSet`, `nuSet`, `knaster_tarski`, `appendix-KnasterTarski.tex`)**: explicit set-theoretic
  proofs of Claims 1–6 and bridging lemmas `muSet_eq_lfp` / `nuSet_eq_gfp` connecting `muSet` and
  `nuSet` to Mathlib's `OrderHom.lfp` and `OrderHom.gfp` on `Set A`.

## Main declarations

- `Papers.arxiv_2506_10088.appSet`, `Papers.arxiv_2506_10088.mem_appSet_iff`.
- `Papers.arxiv_2506_10088.IsFixpoint`, `Papers.arxiv_2506_10088.IsLeastFixpoint`,
  `Papers.arxiv_2506_10088.IsGreatestFixpoint`.
- `Papers.arxiv_2506_10088.muSet`, `Papers.arxiv_2506_10088.nuSet`,
  `Papers.arxiv_2506_10088.muSet_eq_lfp`, `Papers.arxiv_2506_10088.nuSet_eq_gfp`,
  `Papers.arxiv_2506_10088.knaster_tarski`.

## Source correspondence

- `appendix-set-theory.tex` (`\label{B-se-CcapD}` through
  `\label{distrib-cap-family-left}`): `compl_eq_univ_diff`, `subset_inter_of_subset`,
  `diff_eq_empty_iff`, `union_assoc_set`, `union_inter_distrib`, `inter_union_distrib`,
  `inter_union_inter_eq`, `union_inter_union_eq`, `union_inter_union_source_erratum`,
  `symmDiff_eq_empty_iff`, `diff_subset_diff_union_diff`, `union_compl_univ`, `compl_compl_eq`,
  `compl_union_eq`, `compl_inter_eq`, `compl_compl_union_compl`, `diff_eq_inter_compl`,
  `compl_diff_eq`, `subset_iff_compl_subset`, `compl_eq_empty_iff`, `compl_eq_univ_iff`,
  `inter_compl_diff_eq_compl_symmDiff`, `iInter_of_isEmpty`, `compl_iUnion`, `compl_iInter`,
  `union_iInter_left`.
- `appendix-set-theory-app.tex` (`\label{B-appl-empty}` through
  `\label{B-se-C-appls-D-comp}`): `appSet` and its 12 properties in `ExtendedApplication`.
- `appendix-KnasterTarski.tex`: `IsFixpoint`, `IsLeastFixpoint`, `IsGreatestFixpoint`,
  `muSet`, `nuSet`, Claims 1–6, and `knaster_tarski`.

## Formalization Notes

- In `appendix-set-theory.tex:52`, the distributive identity for `(A ∪ D) ∩ (B ∪ C)` omits the
  cross-term `A ∩ C` and prints `B ∩ C` in its place (`(A ∩ B) ∪ (B ∩ C) ∪ (D ∩ B) ∪ (D ∩ C)`).
  `union_inter_union_source_erratum` disproves the literal printed equality on any nonempty ambient
  type `A`, and `union_inter_union_eq` proves the corrected identity
  `(B ∪ E) ∩ (C ∪ D) = (B ∩ C) ∪ (B ∩ D) ∪ (E ∩ C) ∪ (E ∩ D)`.
- In `appendix-set-theory-app.tex:53-57`, the proofs of `\eqref{cap-family-appls-B}` and
  `\eqref{B-appls-cap-family}` write `a = e * b` (resp. `a = b * e`) and `a ∈ A_i` instead of
  `a ∈ e * b` (resp. `a ∈ b * e`) and `e ∈ A_i`; the proposition statements themselves are sound.
-/

public section

namespace Papers.arxiv_2506_10088

universe v w

section SetTheoryProperties

variable {A : Type v}

/-- Complement in `Set A` agrees with set difference from `Set.univ`. -/
theorem compl_eq_univ_diff (B : Set A) : Bᶜ = Set.univ \ B := by
  ext x
  simp

/-- Inclusion into an intersection follows from inclusion into both components (`B-se-CcapD`). -/
theorem subset_inter_of_subset {B C D : Set A} (hC : B ⊆ C) (hD : B ⊆ D) : B ⊆ C ∩ D :=
  Set.subset_inter hC hD

/-- Set difference is empty iff the left set is a subset of the right (`AsetminusB-AseB`). -/
theorem diff_eq_empty_iff (B C : Set A) : B \ C = ∅ ↔ B ⊆ C :=
  Set.sdiff_eq_empty

/-- Associativity of set union. -/
theorem union_assoc_set (B C D : Set A) : B ∪ (C ∪ D) = (B ∪ C) ∪ D :=
  (Set.union_assoc B C D).symm

/-- Distributivity of union over intersection. -/
theorem union_inter_distrib (B C D : Set A) : B ∪ (C ∩ D) = (B ∪ C) ∩ (B ∪ D) :=
  Set.union_inter_distrib_left B C D

/-- Distributivity of intersection over union. -/
theorem inter_union_distrib (B C D : Set A) : B ∩ (C ∪ D) = (B ∩ C) ∪ (B ∩ D) :=
  Set.inter_union_distrib_left B C D

/-- Distributivity of union over two intersections (`appendix-set-theory.tex:51`). -/
theorem inter_union_inter_eq (B C D E : Set A) :
    (B ∩ E) ∪ (C ∩ D) = (B ∪ C) ∩ (B ∪ D) ∩ (E ∪ C) ∩ (E ∪ D) := by
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff]
  tauto

/-- Corrected distributivity of intersection over two unions (`appendix-set-theory.tex:52`). -/
theorem union_inter_union_eq (B C D E : Set A) :
    (B ∪ E) ∩ (C ∪ D) = (B ∩ C) ∪ (B ∩ D) ∪ (E ∩ C) ∪ (E ∩ D) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union]
  tauto

/-- Counterexample showing that the literal equation printed in `appendix-set-theory.tex:52`
fails on every nonempty ambient set `A`. -/
theorem union_inter_union_source_erratum [Nonempty A] :
    ∃ A₀ B C D : Set A,
      (A₀ ∪ D) ∩ (B ∪ C) ≠ (A₀ ∩ B) ∪ (B ∩ C) ∪ (D ∩ B) ∪ (D ∩ C) := by
  refine ⟨∅, Set.univ, Set.univ, ∅, ?_⟩
  intro h
  obtain ⟨a⟩ := ‹Nonempty A›
  have ha : a ∈ (∅ ∩ Set.univ : Set A) ∪ (Set.univ ∩ Set.univ) ∪ (∅ ∩ Set.univ) ∪
      (∅ ∩ Set.univ) := by
    simp
  rw [← h] at ha
  simp at ha

/-- Symmetric difference is empty iff the two sets are equal (`app-sets-diff-dym-empty`). -/
theorem symmDiff_eq_empty_iff (B C : Set A) : symmDiff B C = ∅ ↔ B = C :=
  Set.symmDiff_eq_empty

/-- Triangle inclusion for set difference (`A-C-se-A-B-cup-B-C`). -/
theorem diff_subset_diff_union_diff (B C D : Set A) : B \ D ⊆ (B \ C) ∪ (C \ D) := by
  intro x hx
  by_cases hxc : x ∈ C
  · exact Or.inr ⟨hxc, hx.2⟩
  · exact Or.inl ⟨hx.1, hxc⟩

/-- A set and its complement cover `Set.univ` (`B-cup-CAB=B`). -/
theorem union_compl_univ (B : Set A) : B ∪ Bᶜ = Set.univ :=
  Set.union_compl_self B

/-- Double complement involution (`CA-idemp`). -/
theorem compl_compl_eq (B : Set A) : Bᶜᶜ = B :=
  compl_compl B

/-- De Morgan law for the complement of a union (`de-morgan-1`). -/
theorem compl_union_eq (B D : Set A) : (B ∪ D)ᶜ = Bᶜ ∩ Dᶜ :=
  Set.compl_union B D

/-- De Morgan law for the complement of an intersection (`de-morgan-2`). -/
theorem compl_inter_eq (B D : Set A) : (B ∩ D)ᶜ = Bᶜ ∪ Dᶜ :=
  Set.compl_inter B D

/-- De Morgan law expressing intersection via complements (`de-morgan-si-sau`). -/
theorem compl_compl_union_compl (B D : Set A) : (Bᶜ ∪ Dᶜ)ᶜ = B ∩ D := by
  rw [Set.compl_union, compl_compl, compl_compl]

/-- Set difference as intersection with complement (`B-D=B-capCAC`). -/
theorem diff_eq_inter_compl (B D : Set A) : B \ D = B ∩ Dᶜ :=
  Set.sdiff_eq B D

/-- Complement of a set difference (`CAB-D=B-cap-CAC`). -/
theorem compl_diff_eq (B D : Set A) : (B \ D)ᶜ = Bᶜ ∪ D := by
  rw [Set.sdiff_eq, Set.compl_inter, compl_compl]

/-- Inclusion reverses under complementation (`CA-B-se-D`). -/
theorem subset_iff_compl_subset (B D : Set A) : B ⊆ D ↔ Dᶜ ⊆ Bᶜ :=
  Set.compl_subset_compl.symm

/-- Complement is empty iff the set is `Set.univ` (`CAB-empty`). -/
theorem compl_eq_empty_iff (B : Set A) : Bᶜ = ∅ ↔ B = Set.univ :=
  Set.compl_empty_iff

/-- Complement is `Set.univ` iff the set is empty (`CAB-A`). -/
theorem compl_eq_univ_iff (B : Set A) : Bᶜ = Set.univ ↔ B = ∅ :=
  Set.compl_univ_iff

/-- Complement of symmetric difference as intersection of difference complements
(`app-sets-diff-symm-1`). -/
theorem inter_compl_diff_eq_compl_symmDiff (B D : Set A) :
    (B \ D)ᶜ ∩ (D \ B)ᶜ = (symmDiff B D)ᶜ := by
  rw [Set.symmDiff_def, Set.compl_union]

/-- An empty-indexed intersection of subsets of `A` equals `Set.univ`
(`appendix-set-theory.tex:80-82`). -/
theorem iInter_of_isEmpty {ι : Sort w} [IsEmpty ι] (B : ι → Set A) :
    (⋂ i, B i) = Set.univ :=
  Set.iInter_of_empty B

/-- De Morgan law for complement of an indexed union (`de-morgan-family-1`). -/
theorem compl_iUnion {ι : Sort w} (B : ι → Set A) : (⋃ i, B i)ᶜ = ⋂ i, (B i)ᶜ :=
  Set.compl_iUnion B

/-- De Morgan law for complement of an indexed intersection (`de-morgan-family-CAcap`). -/
theorem compl_iInter {ι : Sort w} (B : ι → Set A) : (⋂ i, B i)ᶜ = ⋃ i, (B i)ᶜ :=
  Set.compl_iInter B

/-- Left distributivity of union over an indexed intersection (`distrib-cap-family-left`). -/
theorem union_iInter_left {ι : Sort w} (C : Set A) (B : ι → Set A) :
    C ∪ (⋂ i, B i) = ⋂ i, (C ∪ B i) :=
  Set.union_iInter C B

end SetTheoryProperties

section ExtendedApplication

variable {A : Type v}

/-- Extension of a binary set-valued application `app : A → A → Set A` to subsets of `A`. -/
def appSet (app : A → A → Set A) (B C : Set A) : Set A :=
  ⋃ b ∈ B, ⋃ c ∈ C, app b c

/-- Definitional unfolding of `appSet`. -/
theorem appSet_def (app : A → A → Set A) (B C : Set A) :
    appSet app B C = ⋃ b ∈ B, ⋃ c ∈ C, app b c := by
  rw [appSet]

@[simp]
theorem mem_appSet_iff {app : A → A → Set A} {B C : Set A} {a : A} :
    a ∈ appSet app B C ↔ ∃ b ∈ B, ∃ c ∈ C, a ∈ app b c := by
  simp [appSet]

/-- Right annihilation by the empty set (`B-appl-empty`). -/
@[simp]
theorem appSet_empty_right (app : A → A → Set A) (B : Set A) : appSet app B ∅ = ∅ := by
  ext a
  simp

/-- Left annihilation by the empty set (`B-appl-empty`). -/
@[simp]
theorem appSet_empty_left (app : A → A → Set A) (B : Set A) : appSet app ∅ B = ∅ := by
  ext a
  simp

/-- Singleton application on the left reduces to an indexed union over the right set. -/
theorem appSet_singleton_left (app : A → A → Set A) (b : A) (C : Set A) :
    appSet app {b} C = ⋃ c ∈ C, app b c := by
  ext a
  simp

/-- Singleton application on the right reduces to an indexed union over the left set. -/
theorem appSet_singleton_right (app : A → A → Set A) (B : Set A) (c : A) :
    appSet app B {c} = ⋃ b ∈ B, app b c := by
  ext a
  simp

/-- Application of singletons recovers the pointwise application `app b c`. -/
theorem appSet_singleton_singleton (app : A → A → Set A) (b c : A) :
    appSet app {b} {c} = app b c := by
  ext a
  simp

/-- Left distributivity over binary union (`C-cup-D-appls-B`). -/
theorem appSet_union_left (app : A → A → Set A) (C D B : Set A) :
    appSet app (C ∪ D) B = appSet app C B ∪ appSet app D B := by
  ext a
  simp only [mem_appSet_iff, Set.mem_union]
  constructor
  · rintro ⟨b, hbc | hbd, c, hc, ha⟩
    · exact Or.inl ⟨b, hbc, c, hc, ha⟩
    · exact Or.inr ⟨b, hbd, c, hc, ha⟩
  · rintro (⟨b, hbc, c, hc, ha⟩ | ⟨b, hbd, c, hc, ha⟩)
    · exact ⟨b, Or.inl hbc, c, hc, ha⟩
    · exact ⟨b, Or.inr hbd, c, hc, ha⟩

/-- Right distributivity over binary union (`B-appls-C-cup-D`). -/
theorem appSet_union_right (app : A → A → Set A) (B C D : Set A) :
    appSet app B (C ∪ D) = appSet app B C ∪ appSet app B D := by
  ext a
  simp only [mem_appSet_iff, Set.mem_union]
  constructor
  · rintro ⟨b, hb, c, hcc | hcd, ha⟩
    · exact Or.inl ⟨b, hb, c, hcc, ha⟩
    · exact Or.inr ⟨b, hb, c, hcd, ha⟩
  · rintro (⟨b, hb, c, hcc, ha⟩ | ⟨b, hb, c, hcd, ha⟩)
    · exact ⟨b, hb, c, Or.inl hcc, ha⟩
    · exact ⟨b, hb, c, Or.inr hcd, ha⟩

/-- Subdistributivity over binary intersection on the left (`C-cap-D-appls-B`). -/
theorem appSet_inter_left_subset (app : A → A → Set A) (C D B : Set A) :
    appSet app (C ∩ D) B ⊆ appSet app C B ∩ appSet app D B := by
  intro a ha
  rcases mem_appSet_iff.mp ha with ⟨b, ⟨hbc, hbd⟩, c, hc, hmem⟩
  exact ⟨mem_appSet_iff.mpr ⟨b, hbc, c, hc, hmem⟩, mem_appSet_iff.mpr ⟨b, hbd, c, hc, hmem⟩⟩

/-- Subdistributivity over binary intersection on the right (`B-appls-C-cap-D`). -/
theorem appSet_inter_right_subset (app : A → A → Set A) (B C D : Set A) :
    appSet app B (C ∩ D) ⊆ appSet app B C ∩ appSet app B D := by
  intro a ha
  rcases mem_appSet_iff.mp ha with ⟨b, hb, c, ⟨hcc, hcd⟩, hmem⟩
  exact ⟨mem_appSet_iff.mpr ⟨b, hb, c, hcc, hmem⟩, mem_appSet_iff.mpr ⟨b, hb, c, hcd, hmem⟩⟩

/-- Left distributivity over indexed unions (`cup-family-appls-B`). -/
theorem appSet_iUnion_left {ι : Sort w} (app : A → A → Set A) (F : ι → Set A) (B : Set A) :
    appSet app (⋃ i, F i) B = ⋃ i, appSet app (F i) B := by
  ext a
  simp only [mem_appSet_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨b, ⟨i, hbi⟩, c, hc, ha⟩
    exact ⟨i, b, hbi, c, hc, ha⟩
  · rintro ⟨i, b, hbi, c, hc, ha⟩
    exact ⟨b, ⟨i, hbi⟩, c, hc, ha⟩

/-- Right distributivity over indexed unions (`B-appls-cup-family`). -/
theorem appSet_iUnion_right {ι : Sort w} (app : A → A → Set A) (B : Set A) (F : ι → Set A) :
    appSet app B (⋃ i, F i) = ⋃ i, appSet app B (F i) := by
  ext a
  simp only [mem_appSet_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨b, hb, c, ⟨i, hci⟩, ha⟩
    exact ⟨i, b, hb, c, hci, ha⟩
  · rintro ⟨i, b, hb, c, hci, ha⟩
    exact ⟨b, hb, c, ⟨i, hci⟩, ha⟩

/-- Subdistributivity over indexed intersections on the left (`cap-family-appls-B`). -/
theorem appSet_iInter_left_subset {ι : Sort w} (app : A → A → Set A) (F : ι → Set A)
    (B : Set A) : appSet app (⋂ i, F i) B ⊆ ⋂ i, appSet app (F i) B := by
  intro a ha
  rcases mem_appSet_iff.mp ha with ⟨b, hb, c, hc, hmem⟩
  refine Set.mem_iInter.mpr fun i => ?_
  exact mem_appSet_iff.mpr ⟨b, Set.mem_iInter.mp hb i, c, hc, hmem⟩

/-- Subdistributivity over indexed intersections on the right (`B-appls-cap-family`). -/
theorem appSet_iInter_right_subset {ι : Sort w} (app : A → A → Set A) (B : Set A)
    (F : ι → Set A) : appSet app B (⋂ i, F i) ⊆ ⋂ i, appSet app B (F i) := by
  intro a ha
  rcases mem_appSet_iff.mp ha with ⟨b, hb, c, hc, hmem⟩
  refine Set.mem_iInter.mpr fun i => ?_
  exact mem_appSet_iff.mpr ⟨b, hb, c, Set.mem_iInter.mp hc i, hmem⟩

/-- Monotonicity of `appSet` in the left set argument (`B-se-C-appls-D`). -/
theorem appSet_mono_left {app : A → A → Set A} {B C D : Set A} (h : B ⊆ C) :
    appSet app B D ⊆ appSet app C D := by
  intro a ha
  rcases mem_appSet_iff.mp ha with ⟨b, hb, c, hc, hmem⟩
  exact mem_appSet_iff.mpr ⟨b, h hb, c, hc, hmem⟩

/-- Monotonicity of `appSet` in the right set argument (`B-se-C-appls-D`). -/
theorem appSet_mono_right {app : A → A → Set A} {B C D : Set A} (h : B ⊆ C) :
    appSet app D B ⊆ appSet app D C := by
  intro a ha
  rcases mem_appSet_iff.mp ha with ⟨b, hb, c, hc, hmem⟩
  exact mem_appSet_iff.mpr ⟨b, hb, c, h hc, hmem⟩

/-- Joint monotonicity of `appSet` in both set arguments (`B-se-C-appls-D-se E`). -/
theorem appSet_mono {app : A → A → Set A} {B C D E : Set A} (hBC : B ⊆ C) (hDE : D ⊆ E) :
    appSet app B D ⊆ appSet app C E :=
  (appSet_mono_left hBC).trans (appSet_mono_right hDE)

/-- Antitonicity in the left argument under complementation (`B-se-C-appls-D-comp`). -/
theorem appSet_compl_anti_left {app : A → A → Set A} {B C D : Set A} (h : B ⊆ C) :
    appSet app Cᶜ D ⊆ appSet app Bᶜ D :=
  appSet_mono_left ((subset_iff_compl_subset B C).mp h)

/-- Antitonicity in the right argument under complementation (`B-se-C-appls-D-comp`). -/
theorem appSet_compl_anti_right {app : A → A → Set A} {B C D : Set A} (h : B ⊆ C) :
    appSet app D Cᶜ ⊆ appSet app D Bᶜ :=
  appSet_mono_right ((subset_iff_compl_subset B C).mp h)

end ExtendedApplication

section KnasterTarski

variable {A : Type v}

/-- A subset `D` of `A` is a fixpoint of `F : Set A → Set A` when `F D = D`. -/
def IsFixpoint (F : Set A → Set A) (D : Set A) : Prop :=
  F D = D

/-- Definitional unfolding of `IsFixpoint`. -/
theorem isFixpoint_def (F : Set A → Set A) (D : Set A) : IsFixpoint F D ↔ F D = D := by
  rw [IsFixpoint]

@[simp]
theorem isFixpoint_iff (F : Set A → Set A) (D : Set A) : IsFixpoint F D ↔ F D = D := by
  rw [IsFixpoint]

/-- A subset `D` of `A` is the least fixpoint of `F` when `D` is a fixpoint of `F` and `D ⊆ D'`
for every fixpoint `D'` of `F`. -/
def IsLeastFixpoint (F : Set A → Set A) (D : Set A) : Prop :=
  IsFixpoint F D ∧ ∀ D', IsFixpoint F D' → D ⊆ D'

/-- Definitional unfolding of `IsLeastFixpoint`. -/
theorem isLeastFixpoint_def (F : Set A → Set A) (D : Set A) :
    IsLeastFixpoint F D ↔ IsFixpoint F D ∧ ∀ D', IsFixpoint F D' → D ⊆ D' := by
  rw [IsLeastFixpoint]

@[simp]
theorem isLeastFixpoint_iff (F : Set A → Set A) (D : Set A) :
    IsLeastFixpoint F D ↔ F D = D ∧ ∀ D', F D' = D' → D ⊆ D' := by
  simp only [IsLeastFixpoint, isFixpoint_iff]

/-- A subset `D` of `A` is the greatest fixpoint of `F` when `D` is a fixpoint of `F` and
`D' ⊆ D` for every fixpoint `D'` of `F`. -/
def IsGreatestFixpoint (F : Set A → Set A) (D : Set A) : Prop :=
  IsFixpoint F D ∧ ∀ D', IsFixpoint F D' → D' ⊆ D

/-- Definitional unfolding of `IsGreatestFixpoint`. -/
theorem isGreatestFixpoint_def (F : Set A → Set A) (D : Set A) :
    IsGreatestFixpoint F D ↔ IsFixpoint F D ∧ ∀ D', IsFixpoint F D' → D' ⊆ D := by
  rw [IsGreatestFixpoint]

@[simp]
theorem isGreatestFixpoint_iff (F : Set A → Set A) (D : Set A) :
    IsGreatestFixpoint F D ↔ F D = D ∧ ∀ D', F D' = D' → D' ⊆ D := by
  simp only [IsGreatestFixpoint, isFixpoint_iff]

/-- Least fixpoints are unique when they exist. -/
theorem IsLeastFixpoint.unique {F : Set A → Set A} {D₁ D₂ : Set A}
    (h₁ : IsLeastFixpoint F D₁) (h₂ : IsLeastFixpoint F D₂) : D₁ = D₂ :=
  Set.Subset.antisymm (h₁.2 D₂ h₂.1) (h₂.2 D₁ h₁.1)

/-- Greatest fixpoints are unique when they exist. -/
theorem IsGreatestFixpoint.unique {F : Set A → Set A} {D₁ D₂ : Set A}
    (h₁ : IsGreatestFixpoint F D₁) (h₂ : IsGreatestFixpoint F D₂) : D₁ = D₂ :=
  Set.Subset.antisymm (h₂.2 D₁ h₁.1) (h₁.2 D₂ h₂.1)

/-- The Knaster-Tarski least-fixpoint candidate
$\mu F = \bigcap \{B \subseteq A \mid F(B) \subseteq B\}$. -/
def muSet (F : Set A → Set A) : Set A :=
  ⋂ B ∈ { B : Set A | F B ⊆ B }, B

/-- The Knaster-Tarski greatest-fixpoint candidate
$\nu F = \bigcup \{C \subseteq A \mid C \subseteq F(C)\}$. -/
def nuSet (F : Set A → Set A) : Set A :=
  ⋃ C ∈ { C : Set A | C ⊆ F C }, C

/-- Definitional unfolding of `muSet`. -/
theorem muSet_def (F : Set A → Set A) :
    muSet F = ⋂ B ∈ { B : Set A | F B ⊆ B }, B := by
  rw [muSet]

/-- Definitional unfolding of `nuSet`. -/
theorem nuSet_def (F : Set A → Set A) :
    nuSet F = ⋃ C ∈ { C : Set A | C ⊆ F C }, C := by
  rw [nuSet]

@[simp]
theorem mem_muSet_iff {F : Set A → Set A} {a : A} :
    a ∈ muSet F ↔ ∀ B : Set A, F B ⊆ B → a ∈ B := by
  simp [muSet]

@[simp]
theorem mem_nuSet_iff {F : Set A → Set A} {a : A} :
    a ∈ nuSet F ↔ ∃ C : Set A, C ⊆ F C ∧ a ∈ C := by
  simp [nuSet]

/-- Expression of `muSet F` as the complete-lattice infimum of pre-fixpoints. -/
theorem muSet_eq_sInf (F : Set A → Set A) : muSet F = sInf { B : Set A | F B ⊆ B } := by
  rw [muSet_def, sInf_eq_iInf]
  rfl

/-- Expression of `nuSet F` as the complete-lattice supremum of post-fixpoints. -/
theorem nuSet_eq_sSup (F : Set A → Set A) : nuSet F = sSup { C : Set A | C ⊆ F C } := by
  rw [nuSet_def, sSup_eq_iSup]
  rfl

/-- Every pre-fixpoint `F B ⊆ B` contains `muSet F`. -/
theorem muSet_subset_of_prefixpoint {F : Set A → Set A} {B : Set A} (hB : F B ⊆ B) :
    muSet F ⊆ B :=
  fun _ ha => mem_muSet_iff.mp ha B hB

/-- Every post-fixpoint `C ⊆ F C` is contained in `nuSet F`. -/
theorem subset_nuSet_of_postfixpoint {F : Set A → Set A} {C : Set A} (hC : C ⊆ F C) :
    C ⊆ nuSet F :=
  fun _ ha => mem_nuSet_iff.mpr ⟨C, hC, ha⟩

/-- Bridge identifying `muSet F` with Mathlib's `OrderHom.lfp` on `Set A`. -/
theorem muSet_eq_lfp (F : Set A →o Set A) : muSet F = F.lfp :=
  muSet_eq_sInf F

/-- Bridge identifying `nuSet F` with Mathlib's `OrderHom.gfp` on `Set A`. -/
theorem nuSet_eq_gfp (F : Set A →o Set A) : nuSet F = F.gfp :=
  nuSet_eq_sSup F

/-- Bridge identifying `muSet F` with `OrderHom.lfp` from an explicit `Monotone F` witness. -/
theorem muSet_eq_orderHom_lfp {F : Set A → Set A} (hF : Monotone F) :
    muSet F = (⟨F, hF⟩ : Set A →o Set A).lfp :=
  muSet_eq_sInf F

/-- Bridge identifying `nuSet F` with `OrderHom.gfp` from an explicit `Monotone F` witness. -/
theorem nuSet_eq_orderHom_gfp {F : Set A → Set A} (hF : Monotone F) :
    nuSet F = (⟨F, hF⟩ : Set A →o Set A).gfp :=
  nuSet_eq_sSup F

/-- Claim 1 of Knaster-Tarski: `muSet F` is a fixpoint of any monotone
`F : Set A → Set A`. -/
theorem muSet_fixpoint {F : Set A → Set A} (hF : Monotone F) : F (muSet F) = muSet F := by
  have hsub : F (muSet F) ⊆ muSet F := by
    intro a ha
    refine mem_muSet_iff.mpr fun B hB => hB ?_
    exact hF (muSet_subset_of_prefixpoint hB) ha
  have hsup : muSet F ⊆ F (muSet F) :=
    muSet_subset_of_prefixpoint (hF hsub)
  exact Set.Subset.antisymm hsub hsup

/-- Claim 2 of Knaster-Tarski: `muSet F` is the least fixpoint of any
monotone `F : Set A → Set A`. -/
theorem muSet_isLeastFixpoint {F : Set A → Set A} (hF : Monotone F) :
    IsLeastFixpoint F (muSet F) :=
  ⟨muSet_fixpoint hF, fun _ hD => muSet_subset_of_prefixpoint hD.le⟩

/-- Claim 3 of Knaster-Tarski: `nuSet F` is a fixpoint of any monotone
`F : Set A → Set A`. -/
theorem nuSet_fixpoint {F : Set A → Set A} (hF : Monotone F) : F (nuSet F) = nuSet F := by
  have hsup : nuSet F ⊆ F (nuSet F) := by
    intro a ha
    rcases mem_nuSet_iff.mp ha with ⟨C, hC, hac⟩
    exact hF (subset_nuSet_of_postfixpoint hC) (hC hac)
  have hsub : F (nuSet F) ⊆ nuSet F :=
    subset_nuSet_of_postfixpoint (hF hsup)
  exact Set.Subset.antisymm hsub hsup

/-- Claim 4 of Knaster-Tarski: `nuSet F` is the greatest fixpoint of
any monotone `F : Set A → Set A`. -/
theorem nuSet_isGreatestFixpoint {F : Set A → Set A} (hF : Monotone F) :
    IsGreatestFixpoint F (nuSet F) :=
  ⟨nuSet_fixpoint hF, fun _ hD => subset_nuSet_of_postfixpoint hD.ge⟩

/-- Claim 5 of Knaster-Tarski: `muSet F` equals the
intersection of all fixpoints of `F`. -/
theorem muSet_eq_sInf_fixpoints {F : Set A → Set A} (hF : Monotone F) :
    muSet F = ⋂ D ∈ { D : Set A | F D = D }, D := by
  apply Set.Subset.antisymm
  · intro a ha
    refine Set.mem_iInter₂.mpr fun D hD => ?_
    exact (muSet_isLeastFixpoint hF).2 D hD ha
  · intro a ha
    exact Set.mem_iInter₂.mp ha (muSet F) (muSet_fixpoint hF)

/-- Claim 6 of Knaster-Tarski: `nuSet F` equals the union of
all fixpoints of `F`. -/
theorem nuSet_eq_sSup_fixpoints {F : Set A → Set A} (hF : Monotone F) :
    nuSet F = ⋃ D ∈ { D : Set A | F D = D }, D := by
  apply Set.Subset.antisymm
  · intro a ha
    exact Set.mem_iUnion₂.mpr ⟨nuSet F, nuSet_fixpoint hF, ha⟩
  · intro a ha
    rcases Set.mem_iUnion₂.mp ha with ⟨D, hD, had⟩
    exact (nuSet_isGreatestFixpoint hF).2 D hD had

/-- Combined Knaster-Tarski theorem:
for monotone `F : Set A → Set A`, `muSet F` is the least fixpoint, `nuSet F` is the greatest
fixpoint, they equal the intersection and union of all fixpoints of `F`, and every fixpoint `D`
satisfies `muSet F ⊆ D ⊆ nuSet F`. -/
theorem knaster_tarski {F : Set A → Set A} (hF : Monotone F) :
    IsLeastFixpoint F (muSet F) ∧
    IsGreatestFixpoint F (nuSet F) ∧
    muSet F = (⋂ D ∈ { D : Set A | F D = D }, D) ∧
    nuSet F = (⋃ D ∈ { D : Set A | F D = D }, D) ∧
    ∀ D : Set A, F D = D → muSet F ⊆ D ∧ D ⊆ nuSet F :=
  ⟨muSet_isLeastFixpoint hF,
   nuSet_isGreatestFixpoint hF,
   muSet_eq_sInf_fixpoints hF,
   nuSet_eq_sSup_fixpoints hF,
   fun D hD => ⟨(muSet_isLeastFixpoint hF).2 D hD, (nuSet_isGreatestFixpoint hF).2 D hD⟩⟩

/-- For any monotone `F : Set A → Set A`, the least fixpoint is contained in the greatest
fixpoint. -/
theorem muSet_subset_nuSet {F : Set A → Set A} (hF : Monotone F) : muSet F ⊆ nuSet F :=
  (muSet_isLeastFixpoint hF).2 (nuSet F) (nuSet_fixpoint hF)

end KnasterTarski

end Papers.arxiv_2506_10088
