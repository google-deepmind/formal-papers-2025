module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_01444.Preliminaries
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Evolution Substructures, Extension Conditions, and Observation 10

This module formalizes the evolution substructure definitions, extension conditions, and pairwise
separation witnesses from Section 2 of *Order Structures around Evolution Algebras*
(`arXiv:2505.01444v1`), continuing `Papers.arxiv_2505_01444.Preliminaries`.

## Main declarations

- **Evolution substructures**: `IsEvolutionSubalgebra`, `IsEvolutionIdeal`,
  `isEvolutionIdeal_iff`, `isEvolutionSubalgebra_bot`, `isEvolutionSubalgebra_top_iff`,
  `isEvolutionIdeal_bot`, `isEvolutionIdeal_top_iff`.
- **Extension conditions**: `ExtendsToNaturalBasis`, `SatisfiesSubsetLinearExt`,
  `SatisfiesSubalgExt`, `SatisfiesEvolSubalgExt`, `IsExtEvolutionSubalgebra`,
  `SatisfiesIdealExt`, `SatisfiesEvolIdealExt`, `IsExtEvolutionIdeal`.
- **Equivalences**: `prop_subalgebra_ext_tfae`, `prop_ideal_ext_tfae`,
  `isExtEvolutionSubalgebra_iff_isExtEvolutionIdeal`, and
  `extEvolutionSubalgebraEquivExtEvolutionIdeal`.
- **Pairwise distinctness witnesses (Observation 10)**: `diagSumSubalg`,
  `nonExtEvolIdealMatrix`, `nonExtEvolIdeal`, and the complete family of separation theorems
  `obs_10_*` across all five substructure notions.

## Source correspondence

- `main.tex`, Section 2 (lines 368–423):
  - Subset linear, evolution subalgebra, and subalgebra extension conditions (lines 368–390).
  - Evolution ideals and ideal extension conditions (lines 391–410).
  - Coincidence of extension evolution subalgebras and extension evolution ideals, and pairwise
    distinctness of the five substructure notions (lines 412–420).
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 1. Evolution subalgebras and evolution ideals -/

section EvolutionSubstructures

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- A non-unital `K`-subalgebra `S` of `A` is an evolution subalgebra if `S` admits a natural
basis. -/
def IsEvolutionSubalgebra (S : NonUnitalSubalgebra K A) : Prop :=
  EvolutionAlgebra.IsEvolutionAlgebra K S

/-- A `K`-submodule `I` of `A` is an evolution ideal if `I` is a two-sided ideal of `A` that
admits a natural basis. -/
def IsEvolutionIdeal (I : Submodule K A) : Prop :=
  ∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
    IsEvolutionSubalgebra K (idealToSubalgebra hI)

theorem isEvolutionSubalgebra_def (S : NonUnitalSubalgebra K A) :
    IsEvolutionSubalgebra K S = EvolutionAlgebra.IsEvolutionAlgebra K S := by rfl

@[simp, grind =] theorem isEvolutionSubalgebra_iff (S : NonUnitalSubalgebra K A) :
    IsEvolutionSubalgebra K S ↔ EvolutionAlgebra.IsEvolutionAlgebra K S := Iff.rfl

theorem isEvolutionIdeal_def (I : Submodule K A) :
    IsEvolutionIdeal K I =
      ∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
        IsEvolutionSubalgebra K (idealToSubalgebra hI) := by rfl

variable {K}

theorem IsEvolutionIdeal.toIsTwoSidedIdealSubmodule {I : Submodule K A}
    (h : IsEvolutionIdeal K I) : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I := h.1

theorem IsEvolutionIdeal.isEvolutionSubalgebra {I : Submodule K A} (h : IsEvolutionIdeal K I) :
    IsEvolutionSubalgebra K (idealToSubalgebra h.toIsTwoSidedIdealSubmodule) := h.2

theorem isEvolutionIdeal_iff (I : Submodule K A) :
    IsEvolutionIdeal K I ↔
      NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧
        ∃ (s : Set I) (b : Module.Basis s K I),
          ∀ i j : s, i ≠ j → (b i : A) * (b j : A) = 0 := by
  constructor
  · rintro ⟨hI, s, b, hb⟩
    let e : idealToSubalgebra hI ≃ₗ[K] I := (idealToSubalgebra hI).toSubmoduleEquiv.symm
    let eSet : s ≃ (e '' s : Set I) := Equiv.Set.image e s e.injective
    refine ⟨hI, e '' s, (b.map e).reindex eSet, fun i j hij ↦ ?_⟩
    have hij' : eSet.symm i ≠ eSet.symm j := fun h ↦ hij (eSet.symm.injective h)
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
      Module.Basis.map_apply]
    exact congrArg Subtype.val (hb (eSet.symm i) (eSet.symm j) hij')
  · rintro ⟨hI, s, b, hb⟩
    let e : I ≃ₗ[K] idealToSubalgebra hI := (idealToSubalgebra hI).toSubmoduleEquiv
    let eSet : s ≃ (e '' s : Set (idealToSubalgebra hI)) := Equiv.Set.image e s e.injective
    refine ⟨hI, e '' s, (b.map e).reindex eSet, fun i j hij ↦ Subtype.ext ?_⟩
    have hij' : eSet.symm i ≠ eSet.symm j := fun h ↦ hij (eSet.symm.injective h)
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
      Module.Basis.map_apply]
    exact hb (eSet.symm i) (eSet.symm j) hij'

theorem isEvolutionIdeal_of_isEvolutionSubalgebra {S : NonUnitalSubalgebra K A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K S.toSubmodule)
    (hS : IsEvolutionSubalgebra K S) : IsEvolutionIdeal K S.toSubmodule :=
  ⟨hI, by rwa [show idealToSubalgebra hI = S from NonUnitalSubalgebra.toSubmodule_injective rfl]⟩

private theorem isNaturalBasis_of_subsingleton {ι : Type*} [Subsingleton ι]
    (b : Module.Basis ι K A) : EvolutionAlgebra.IsNaturalBasis b := fun i j hij ↦
  (hij (Subsingleton.elim i j)).elim

theorem isEvolutionIdeal_bot : IsEvolutionIdeal K (⊥ : Submodule K A) := by
  let hI := NonAssocAlgebra.isTwoSidedIdealSubmodule_bot (R := K) (A := A)
  have hsub : Subsingleton (idealToSubalgebra hI) :=
    ⟨fun x y ↦ Subtype.ext <| by
      rw [(Submodule.mem_bot K).mp x.2, (Submodule.mem_bot K).mp y.2]⟩
  exact ⟨hI, ∅, Module.Basis.empty _, fun i ↦ i.2.elim⟩

section TopBotSubalg

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem isEvolutionSubalgebra_bot : IsEvolutionSubalgebra K (⊥ : NonUnitalSubalgebra K A) := by
  have hsub : Subsingleton (⊥ : NonUnitalSubalgebra K A) :=
    ⟨fun x y ↦ Subtype.ext <| by
      rw [NonUnitalAlgebra.mem_bot.mp x.2, NonUnitalAlgebra.mem_bot.mp y.2]⟩
  exact ⟨∅, Module.Basis.empty _, fun i ↦ i.2.elim⟩

theorem isEvolutionSubalgebra_top_iff :
    IsEvolutionSubalgebra K (⊤ : NonUnitalSubalgebra K A) ↔
      EvolutionAlgebra.IsEvolutionAlgebra K A :=
  EvolutionAlgebra.isEvolutionAlgebra_congr
    { toFun := Subtype.val, invFun := fun a ↦ ⟨a, NonUnitalAlgebra.mem_top⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem isEvolutionIdeal_top_iff :
    IsEvolutionIdeal K (⊤ : Submodule K A) ↔ EvolutionAlgebra.IsEvolutionAlgebra K A :=
  ⟨fun ⟨hI, hS⟩ ↦ by
    have htop : idealToSubalgebra hI = ⊤ := NonUnitalSubalgebra.toSubmodule_injective rfl
    exact isEvolutionSubalgebra_top_iff.mp (htop ▸ hS),
   fun hA ↦
     isEvolutionIdeal_of_isEvolutionSubalgebra (NonAssocAlgebra.isTwoSidedIdealSubmodule_top K)
       (isEvolutionSubalgebra_top_iff.mpr hA)⟩

end TopBotSubalg

end EvolutionSubstructures

/-! ### 2. Extension conditions and equivalence of extension substructures -/

section ExtensionConditions

variable (K : Type*) {A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A]

/-- A subset `T ⊆ A` can be extended to a natural basis `B ⊆ A` of `A`. -/
def ExtendsToNaturalBasis (T : Set A) : Prop :=
  ∃ (B : Set A) (b : Module.Basis B K A),
    EvolutionAlgebra.IsNaturalBasis b ∧ (∀ x : B, b x = x.1) ∧ T ⊆ B

/-- The subset linear extension condition on `X ⊆ A`. -/
def SatisfiesSubsetLinearExt (X : Set A) : Prop :=
  ∃ T ⊆ X, X ⊆ (Submodule.span K T : Set A) ∧ ExtendsToNaturalBasis K T

/-- The subalgebra extension condition on `S : NonUnitalSubalgebra K A`. -/
def SatisfiesSubalgExt (S : NonUnitalSubalgebra K A) : Prop :=
  ∃ (B' : Set S) (b' : Module.Basis B' K S),
    EvolutionAlgebra.IsNaturalBasis b' ∧ (∀ x : B', b' x = x.1) ∧
      ExtendsToNaturalBasis K (Subtype.val '' B')

/-- The evolution subalgebra extension condition on `S : NonUnitalSubalgebra K A`. -/
def SatisfiesEvolSubalgExt (S : NonUnitalSubalgebra K A) : Prop :=
  IsEvolutionSubalgebra K S ∧ SatisfiesSubalgExt K S

/-- An extension evolution subalgebra of `A` is a subalgebra verifying the subalgebra extension
condition. -/
def IsExtEvolutionSubalgebra (S : NonUnitalSubalgebra K A) : Prop :=
  SatisfiesSubalgExt K S

/-- The ideal extension condition on `I : Submodule K A`. -/
def SatisfiesIdealExt (I : Submodule K A) : Prop :=
  ∃ hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I,
    SatisfiesSubalgExt K (idealToSubalgebra hI)

/-- The evolution ideal extension condition on `I : Submodule K A`. -/
def SatisfiesEvolIdealExt (I : Submodule K A) : Prop :=
  IsEvolutionIdeal K I ∧ SatisfiesIdealExt K I

/-- An extension evolution ideal of `A` is an ideal verifying the ideal extension condition. -/
def IsExtEvolutionIdeal (I : Submodule K A) : Prop :=
  SatisfiesIdealExt K I

variable {K}

theorem extendsToNaturalBasis_mono {T₁ T₂ : Set A} (h : T₁ ⊆ T₂)
    (hT₂ : ExtendsToNaturalBasis K T₂) : ExtendsToNaturalBasis K T₁ :=
  let ⟨B, b, hb, hval, hsub⟩ := hT₂
  ⟨B, b, hb, hval, h.trans hsub⟩

theorem isEvolutionAlgebra_iff_extendsToNaturalBasis_empty :
    EvolutionAlgebra.IsEvolutionAlgebra K A ↔ ExtendsToNaturalBasis K (∅ : Set A) := by
  constructor
  · rintro ⟨s, b, hb⟩
    by_cases hK : Nontrivial K
    · refine ⟨Set.range b, b.reindex (Equiv.ofInjective b b.injective), ?_, ?_,
        Set.empty_subset _⟩
      · intro x y hxy; simp only [Module.Basis.reindex_apply]
        exact hb _ _ fun h ↦ hxy ((Equiv.ofInjective b b.injective).symm.injective h)
      · intro x; simp only [Module.Basis.reindex_apply]
        exact Equiv.apply_ofInjective_symm b.injective x
    · rw [not_nontrivial_iff_subsingleton] at hK
      have : Subsingleton A := Module.subsingleton K A
      exact ⟨∅, Module.Basis.empty A, fun i ↦ i.2.elim, fun i ↦ i.2.elim, Set.empty_subset _⟩
  · rintro ⟨B, b, hb, _, _⟩; exact ⟨B, b, hb⟩

theorem extendsToNaturalBasis_def (T : Set A) :
    ExtendsToNaturalBasis K T =
      (∃ (B : Set A) (b : Module.Basis B K A),
        EvolutionAlgebra.IsNaturalBasis b ∧ (∀ x : B, b x = x.1) ∧ T ⊆ B) := by rfl

theorem satisfiesSubsetLinearExt_def (X : Set A) :
    SatisfiesSubsetLinearExt K X =
      (∃ T ⊆ X, X ⊆ (Submodule.span K T : Set A) ∧ ExtendsToNaturalBasis K T) := by rfl

theorem isExtEvolutionSubalgebra_def (S : NonUnitalSubalgebra K A) :
    IsExtEvolutionSubalgebra K S = SatisfiesSubalgExt K S := by rfl

theorem isExtEvolutionIdeal_def (I : Submodule K A) :
    IsExtEvolutionIdeal K I = SatisfiesIdealExt K I := by rfl

theorem IsExtEvolutionSubalgebra.isEvolutionSubalgebra {S : NonUnitalSubalgebra K A}
    (hS : IsExtEvolutionSubalgebra K S) : IsEvolutionSubalgebra K S :=
  let ⟨B', b', hb', _, _⟩ := hS; ⟨B', b', hb'⟩

theorem IsExtEvolutionIdeal.toIsTwoSidedIdealSubmodule {I : Submodule K A}
    (hI : IsExtEvolutionIdeal K I) : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I := hI.1

theorem IsExtEvolutionIdeal.isEvolutionIdeal {I : Submodule K A}
    (hI : IsExtEvolutionIdeal K I) : IsEvolutionIdeal K I :=
  ⟨hI.1, let ⟨B', b', hb', _, _⟩ := hI.2; ⟨B', b', hb'⟩⟩

theorem satisfiesIdealExt_iff (I : Submodule K A) :
    SatisfiesIdealExt K I ↔
      NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧
        ∃ (B' : Set I) (b' : Module.Basis B' K I),
          (∀ i j : B', i ≠ j → (b' i : A) * (b' j : A) = 0) ∧
            (∀ x : B', b' x = x.1) ∧ ExtendsToNaturalBasis K (Subtype.val '' B') := by
  constructor
  · rintro ⟨hI, B', b', hb', hval, hext⟩
    let e : idealToSubalgebra hI ≃ₗ[K] I := (idealToSubalgebra hI).toSubmoduleEquiv.symm
    let eSet : B' ≃ (e '' B' : Set I) := Equiv.Set.image e B' e.injective
    refine ⟨hI, e '' B', (b'.map e).reindex eSet, fun i j hij ↦ ?_, fun x ↦ ?_, ?_⟩
    · rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
        Module.Basis.map_apply]
      exact congrArg Subtype.val (hb' _ _ fun h ↦ hij (eSet.symm.injective h))
    · rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
      apply Subtype.ext
      calc ((e (b' (eSet.symm x)) : I) : A) = (b' (eSet.symm x) : A) := rfl
        _ = ((eSet.symm x).1 : A) := congrArg Subtype.val (hval (eSet.symm x))
        _ = ((e (eSet.symm x).1 : I) : A) := rfl
        _ = (x.1 : A) := congrArg (fun z : e '' B' ↦ (z.1 : A)) (eSet.apply_symm_apply x)
    · convert hext using 1; ext a; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨hI, B', b', hb', hval, hext⟩
    let e : I ≃ₗ[K] idealToSubalgebra hI := (idealToSubalgebra hI).toSubmoduleEquiv
    let eSet : B' ≃ (e '' B' : Set (idealToSubalgebra hI)) := Equiv.Set.image e B' e.injective
    refine ⟨hI, e '' B', (b'.map e).reindex eSet, fun i j hij ↦ Subtype.ext ?_, fun x ↦ ?_, ?_⟩
    · rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
        Module.Basis.map_apply]
      exact hb' _ _ fun h ↦ hij (eSet.symm.injective h)
    · rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
      apply Subtype.ext
      calc ((e (b' (eSet.symm x)) : idealToSubalgebra hI) : A) = (b' (eSet.symm x) : A) := rfl
        _ = ((eSet.symm x).1 : A) := congrArg Subtype.val (hval (eSet.symm x))
        _ = ((e (eSet.symm x).1 : idealToSubalgebra hI) : A) := rfl
        _ = (x.1 : A) := congrArg (fun z : e '' B' ↦ (z.1 : A)) (eSet.apply_symm_apply x)
    · convert hext using 1; ext a; constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩

/-- For any subalgebra `S` of `A`, the subset linear extension condition, the evolution subalgebra
extension condition, and the subalgebra extension condition are equivalent. -/
theorem prop_subalgebra_ext_tfae (S : NonUnitalSubalgebra K A) :
    List.TFAE
      [SatisfiesSubsetLinearExt K (S : Set A),
       SatisfiesEvolSubalgExt K S,
       SatisfiesSubalgExt K S] := by
  tfae_have 2 → 3 := fun h ↦ h.2
  tfae_have 3 → 1 := by
    rintro ⟨B', b', _, hval, hext⟩
    refine ⟨Subtype.val '' B', fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2, fun y hy ↦ ?_, hext⟩
    have hyB' : (⟨y, hy⟩ : S) ∈ Submodule.span K (Set.range b') := by
      rw [b'.span_eq]; exact Submodule.mem_top
    have hrange : Set.range b' = B' := by
      ext z; exact ⟨by rintro ⟨x, rfl⟩; rw [hval x]; exact x.2, fun hz ↦ ⟨⟨z, hz⟩, hval _⟩⟩
    rw [hrange] at hyB'
    have hmem : y ∈ (Submodule.span K B').map S.toSubmodule.subtype :=
      Submodule.mem_map.mpr ⟨⟨y, hy⟩, hyB', rfl⟩
    rwa [Submodule.map_span] at hmem
  tfae_have 1 → 2 := by
    rintro ⟨T, hTS, hspan, B, b, hb, hbval, hTB⟩
    let B' : Set S := {x : S | (x : A) ∈ T}
    let v : B' → S := fun x ↦ x.1
    let f : B' → B := fun x ↦ ⟨(x.1 : A), hTB x.2⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : B → A) hxy))
    have hcomp : S.toSubmodule.subtype ∘ v = b ∘ f := funext fun x ↦ (hbval (f x)).symm
    have hli : LinearIndependent K v := by
      refine LinearIndependent.of_comp S.toSubmodule.subtype ?_
      rw [hcomp]; exact b.linearIndependent.comp f hf_inj
    have him : Subtype.val '' B' = T := by
      ext a; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun ha ↦ ⟨⟨a, hTS ha⟩, ha, rfl⟩⟩
    have hrange : Set.range v = B' := by
      ext x; exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    have hsp : ⊤ ≤ Submodule.span K (Set.range v) := fun y _ ↦ by
      have hyA : (y : A) ∈ Submodule.span K T := hspan y.2
      rw [← him, hrange.symm] at hyA
      have hyMap : (y : A) ∈ (Submodule.span K (Set.range v)).map S.toSubmodule.subtype := by
        rwa [Submodule.map_span]
      obtain ⟨y', hy', hyEq⟩ := Submodule.mem_map.mp hyMap
      exact (Subtype.ext hyEq) ▸ hy'
    let b' : Module.Basis B' K S := Module.Basis.mk hli hsp
    have hb'val : ∀ x : B', b' x = x.1 := fun x ↦ by simp [b', v]
    have hb'nat : EvolutionAlgebra.IsNaturalBasis b' := fun x y hxy ↦ Subtype.ext <| by
      have hmul := hb (f x) (f y) fun h ↦ hxy (hf_inj h)
      simpa [hb'val, hbval, f] using hmul
    exact ⟨⟨B', b', hb'nat⟩, B', b', hb'nat, hb'val, B, b, hb, hbval, him.symm ▸ hTB⟩
  tfae_finish

theorem satisfiesSubsetLinearExt_iff_satisfiesSubalgExt (S : NonUnitalSubalgebra K A) :
    SatisfiesSubsetLinearExt K (S : Set A) ↔ SatisfiesSubalgExt K S :=
  (prop_subalgebra_ext_tfae S).out 1 3

theorem satisfiesEvolSubalgExt_iff_satisfiesSubalgExt (S : NonUnitalSubalgebra K A) :
    SatisfiesEvolSubalgExt K S ↔ SatisfiesSubalgExt K S :=
  (prop_subalgebra_ext_tfae S).out 2 3

theorem isExtEvolutionSubalgebra_iff_satisfiesSubsetLinearExt (S : NonUnitalSubalgebra K A) :
    IsExtEvolutionSubalgebra K S ↔ SatisfiesSubsetLinearExt K (S : Set A) :=
  (satisfiesSubsetLinearExt_iff_satisfiesSubalgExt S).symm

/-- For any two-sided ideal `I` of `A`, the subset linear extension condition, the evolution ideal
extension condition, and the ideal extension condition are equivalent. -/
theorem prop_ideal_ext_tfae {I : Submodule K A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) :
    List.TFAE
      [SatisfiesSubsetLinearExt K (I : Set A),
       SatisfiesEvolIdealExt K I,
       SatisfiesIdealExt K I] := by
  have hSub := prop_subalgebra_ext_tfae (idealToSubalgebra hI)
  have h1 : SatisfiesSubsetLinearExt K ((idealToSubalgebra hI : NonUnitalSubalgebra K A) : Set A) ↔
      SatisfiesSubsetLinearExt K (I : Set A) := Iff.rfl
  have h2 : SatisfiesEvolSubalgExt K (idealToSubalgebra hI) ↔ SatisfiesEvolIdealExt K I :=
    ⟨fun ⟨hE, hExt⟩ ↦ ⟨⟨hI, hE⟩, ⟨hI, hExt⟩⟩,
     fun ⟨_, ⟨_, hExt⟩⟩ ↦ ⟨let ⟨B', b', hb', _, _⟩ := hExt; ⟨B', b', hb'⟩, hExt⟩⟩
  have h3 : SatisfiesSubalgExt K (idealToSubalgebra hI) ↔ SatisfiesIdealExt K I :=
    ⟨fun h ↦ ⟨hI, h⟩, fun ⟨_, h⟩ ↦ h⟩
  tfae_have 1 ↔ 2 := h1.symm.trans ((hSub.out 1 2).trans h2)
  tfae_have 2 ↔ 3 := h2.symm.trans ((hSub.out 2 3).trans h3)
  tfae_finish

theorem satisfiesSubsetLinearExt_iff_satisfiesIdealExt {I : Submodule K A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) :
    SatisfiesSubsetLinearExt K (I : Set A) ↔ SatisfiesIdealExt K I :=
  (prop_ideal_ext_tfae hI).out 1 3

theorem satisfiesEvolIdealExt_iff_satisfiesIdealExt (I : Submodule K A) :
    SatisfiesEvolIdealExt K I ↔ SatisfiesIdealExt K I :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, let ⟨B', b', hb', _, _⟩ := h.2; ⟨B', b', hb'⟩⟩, h⟩⟩

theorem isExtEvolutionSubalgebra_bot [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    IsExtEvolutionSubalgebra K (⊥ : NonUnitalSubalgebra K A) := by
  rw [isExtEvolutionSubalgebra_iff_satisfiesSubsetLinearExt]
  refine ⟨∅, Set.empty_subset _, fun x hx ↦ ?_,
    isEvolutionAlgebra_iff_extendsToNaturalBasis_empty.mp hA⟩
  rw [SetLike.mem_coe, NonUnitalAlgebra.mem_bot.mp hx]; exact Submodule.zero_mem _

theorem isExtEvolutionSubalgebra_top [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    IsExtEvolutionSubalgebra K (⊤ : NonUnitalSubalgebra K A) := by
  rw [isExtEvolutionSubalgebra_iff_satisfiesSubsetLinearExt]
  obtain ⟨B, b, hb, hval, _⟩ := isEvolutionAlgebra_iff_extendsToNaturalBasis_empty.mp hA
  refine ⟨B, Set.subset_univ _, fun x _ ↦ ?_, B, b, hb, hval, subset_rfl⟩
  have hrange : Set.range b = B := by
    ext z; exact ⟨by rintro ⟨y, rfl⟩; rw [hval y]; exact y.2, fun hz ↦ ⟨⟨z, hz⟩, hval _⟩⟩
  rw [← hrange, b.span_eq]; exact Submodule.mem_top

theorem isExtEvolutionIdeal_bot (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    IsExtEvolutionIdeal K (⊥ : Submodule K A) := by
  let hI := NonAssocAlgebra.isTwoSidedIdealSubmodule_bot (R := K) (A := A)
  rw [isExtEvolutionIdeal_def, ← satisfiesSubsetLinearExt_iff_satisfiesIdealExt hI]
  refine ⟨∅, Set.empty_subset _, fun x hx ↦ ?_,
    isEvolutionAlgebra_iff_extendsToNaturalBasis_empty.mp hA⟩
  rw [SetLike.mem_coe, (Submodule.mem_bot K).mp hx]; exact Submodule.zero_mem _

theorem isExtEvolutionIdeal_top (hA : EvolutionAlgebra.IsEvolutionAlgebra K A) :
    IsExtEvolutionIdeal K (⊤ : Submodule K A) := by
  let hI := NonAssocAlgebra.isTwoSidedIdealSubmodule_top (R := K) (A := A)
  rw [isExtEvolutionIdeal_def, ← satisfiesSubsetLinearExt_iff_satisfiesIdealExt hI]
  obtain ⟨B, b, hb, hval, _⟩ := isEvolutionAlgebra_iff_extendsToNaturalBasis_empty.mp hA
  refine ⟨B, Set.subset_univ _, fun x _ ↦ ?_, B, b, hb, hval, subset_rfl⟩
  have hrange : Set.range b = B := by
    ext z; exact ⟨by rintro ⟨y, rfl⟩; rw [hval y]; exact y.2, fun hz ↦ ⟨⟨z, hz⟩, hval _⟩⟩
  rw [← hrange, b.span_eq]; exact Submodule.mem_top

theorem IsExtEvolutionIdeal.isExtEvolutionSubalgebra {I : Submodule K A}
    (hI : IsExtEvolutionIdeal K I) :
    IsExtEvolutionSubalgebra K (idealToSubalgebra hI.toIsTwoSidedIdealSubmodule) := hI.2

theorem isExtEvolutionIdeal_iff_isExtEvolutionSubalgebra {I : Submodule K A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) :
    IsExtEvolutionIdeal K I ↔ IsExtEvolutionSubalgebra K (idealToSubalgebra hI) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hI, h⟩⟩

section ExtSubalgEqExtIdeal

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every extension evolution subalgebra of `A` is a two-sided ideal of `A`. -/
theorem IsExtEvolutionSubalgebra.isTwoSidedIdealSubmodule {S : NonUnitalSubalgebra K A}
    (hS : IsExtEvolutionSubalgebra K S) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K S.toSubmodule := by
  rw [isExtEvolutionSubalgebra_iff_satisfiesSubsetLinearExt] at hS
  obtain ⟨T, hTS, hspan, B, b, hb, hbval, hTB⟩ := hS
  have hrange : Set.range b = B := by
    ext z; exact ⟨by rintro ⟨y, rfl⟩; rw [hbval y]; exact y.2, fun hz ↦ ⟨⟨z, hz⟩, hbval _⟩⟩
  have hright : NonAssocAlgebra.IsRightIdealSubmodule K S.toSubmodule := fun x hx a ↦ by
    refine Submodule.span_induction (p := fun u _ ↦ u * a ∈ S.toSubmodule)
      (fun u hu ↦ ?_) (by rw [zero_mul]; exact S.zero_mem)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact S.add_mem hu hv)
      (fun r u _ hu ↦ by rw [smul_mul_assoc]; exact S.smul_mem r hu) (hspan hx)
    have haB : a ∈ Submodule.span K B := by rw [← hrange, b.span_eq]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ ↦ u * w ∈ S.toSubmodule)
      (fun w hw ↦ ?_) (by rw [mul_zero]; exact S.zero_mem)
      (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [mul_add]; exact S.add_mem hv₁ hv₂)
      (fun r w _ hw ↦ by rw [mul_smul_comm]; exact S.smul_mem r hw) haB
    by_cases huw : u = w
    · subst huw; exact S.mul_mem (hTS hu) (hTS hu)
    · have hmul : b ⟨u, hTB hu⟩ * b ⟨w, hw⟩ = 0 :=
        hb ⟨u, hTB hu⟩ ⟨w, hw⟩ fun heq ↦ huw (congrArg Subtype.val heq)
      rw [hbval _, hbval _] at hmul; rw [hmul]; exact S.zero_mem
  exact ⟨fun a x hx ↦ hb.comm a x ▸ hright x hx a, hright⟩

theorem IsExtEvolutionSubalgebra.isExtEvolutionIdeal {S : NonUnitalSubalgebra K A}
    (hS : IsExtEvolutionSubalgebra K S) : IsExtEvolutionIdeal K S.toSubmodule :=
  ⟨hS.isTwoSidedIdealSubmodule, by
    rwa [show idealToSubalgebra hS.isTwoSidedIdealSubmodule = S from
      NonUnitalSubalgebra.toSubmodule_injective rfl]⟩

/-- Extension evolution subalgebras and extension evolution ideals coincide. -/
theorem isExtEvolutionSubalgebra_iff_isExtEvolutionIdeal (S : NonUnitalSubalgebra K A) :
    IsExtEvolutionSubalgebra K S ↔ IsExtEvolutionIdeal K S.toSubmodule :=
  ⟨fun hS ↦ hS.isExtEvolutionIdeal, fun ⟨_, h⟩ ↦ by
    rwa [show idealToSubalgebra _ = S from NonUnitalSubalgebra.toSubmodule_injective rfl] at h⟩

end ExtSubalgEqExtIdeal

end ExtensionConditions

section ExtSubalgEquiv

/-- Canonical bijection between extension evolution subalgebras and extension evolution ideals
of `A`. -/
def extEvolutionSubalgebraEquivExtEvolutionIdeal (K A : Type*) [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    {S : NonUnitalSubalgebra K A // IsExtEvolutionSubalgebra K S} ≃
      {I : Submodule K A // IsExtEvolutionIdeal K I} where
  toFun S := ⟨S.1.toSubmodule, S.2.isExtEvolutionIdeal⟩
  invFun I := ⟨idealToSubalgebra I.2.toIsTwoSidedIdealSubmodule, I.2.isExtEvolutionSubalgebra⟩
  left_inv _ := Subtype.ext (NonUnitalSubalgebra.toSubmodule_injective rfl)
  right_inv I := Subtype.ext (toSubmodule_idealToSubalgebra I.2.toIsTwoSidedIdealSubmodule)

@[simp, grind =] theorem extEvolutionSubalgebraEquivExtEvolutionIdeal_apply {K A : Type*}
    [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A]
    (S : {S : NonUnitalSubalgebra K A // IsExtEvolutionSubalgebra K S}) :
    (extEvolutionSubalgebraEquivExtEvolutionIdeal K A S).1 = S.1.toSubmodule := by rfl

@[simp, grind =] theorem extEvolutionSubalgebraEquivExtEvolutionIdeal_symm_apply {K A : Type*}
    [CommSemiring K] [NonUnitalNonAssocSemiring A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A]
    (I : {I : Submodule K A // IsExtEvolutionIdeal K I}) :
    ((extEvolutionSubalgebraEquivExtEvolutionIdeal K A).symm I).1 =
      idealToSubalgebra I.2.toIsTwoSidedIdealSubmodule := by rfl

end ExtSubalgEquiv

/-! ### 3. Pairwise distinctness of the five substructure notions (Observation 10) -/

section Observation10Witnesses

private lemma isEvolutionSubalgebra_of_span_singleton {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] (S : NonUnitalSubalgebra K A) {v : A}
    (hv : v ∈ S) (hv0 : v ≠ 0) (hspan : S.toSubmodule = Submodule.span K {v}) :
    IsEvolutionSubalgebra K S := by
  let v' : S := ⟨v, hv⟩
  have hv'0 : v' ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  have hli : LinearIndependent K ![v'] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i
    exact (smul_eq_zero.mp (by simpa using hg)).resolve_right hv'0
  have hsp : ⊤ ≤ Submodule.span K (Set.range ![v']) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span K {v} := by rw [← hspan]; exact hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx'
    have heq : (⟨r • v, hx⟩ : S) = r • v' := Subtype.ext rfl
    rw [heq]; exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  exact EvolutionAlgebra.IsEvolutionAlgebra.of_basis (Module.Basis.mk hli hsp)
    (isNaturalBasis_of_subsingleton _)

/-! #### Witness 1: Evolution subalgebra of `diagMatrix (Fin 2) ℚ` that is not an ideal -/

/-- The 1-dimensional diagonal subalgebra `span_ℚ {e₀ + e₁}` inside `OfMatrix (diagMatrix 2 ℚ)`. -/
noncomputable def diagSumSubalg :
    NonUnitalSubalgebra ℚ (EvolutionAlgebra.OfMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)) where
  carrier := Submodule.span ℚ
    {EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ) 0 +
      EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ) 1}
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' r _ hx := (Submodule.span ℚ _).smul_mem r hx
  mul_mem' {x y} hx hy := by
    let ω := EvolutionAlgebra.diagMatrix (Fin 2) ℚ
    let e₀ := EvolutionAlgebra.stdBasis ω 0
    let e₁ := EvolutionAlgebra.stdBasis ω 1
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hsq : (e₀ + e₁) * (e₀ + e₁) = e₀ + e₁ := funext fun j ↦ by
      rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two]
      fin_cases j <;>
        simp [e₀, e₁, ω, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem isEvolutionSubalgebra_diagSumSubalg : IsEvolutionSubalgebra ℚ diagSumSubalg := by
  let ω := EvolutionAlgebra.diagMatrix (Fin 2) ℚ
  let v := EvolutionAlgebra.stdBasis ω 0 + EvolutionAlgebra.stdBasis ω 1
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [v, ω, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.ofMatrix_zero_apply] at h0
  exact isEvolutionSubalgebra_of_span_singleton diagSumSubalg
    (Submodule.subset_span (Set.mem_singleton _)) hv0 rfl

theorem not_isTwoSidedIdealSubmodule_diagSumSubalg :
    ¬ NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ diagSumSubalg.toSubmodule := by
  intro hI
  let ω := EvolutionAlgebra.diagMatrix (Fin 2) ℚ
  let e₀ := EvolutionAlgebra.stdBasis ω 0
  let e₁ := EvolutionAlgebra.stdBasis ω 1
  have hmul : (e₀ + e₁) * e₀ = e₀ := funext fun j ↦ by
    rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two]
    fin_cases j <;>
      simp [e₀, e₁, ω, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply]
  have he₀Mem : e₀ ∈ diagSumSubalg.toSubmodule :=
    hmul ▸ hI.2 (e₀ + e₁) (Submodule.subset_span (Set.mem_singleton _)) e₀
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp he₀Mem
  have h0 := congrFun hr 0; have h1 := congrFun hr 1
  simp [e₀, ω, EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_add_apply,
    EvolutionAlgebra.stdBasis_apply] at h0 h1
  linarith

theorem not_isEvolutionIdeal_diagSumSubalg : ¬ IsEvolutionIdeal ℚ diagSumSubalg.toSubmodule :=
  fun h ↦ not_isTwoSidedIdealSubmodule_diagSumSubalg h.toIsTwoSidedIdealSubmodule

theorem not_isExtEvolutionSubalgebra_diagSumSubalg : ¬ IsExtEvolutionSubalgebra ℚ diagSumSubalg :=
  fun h ↦ not_isTwoSidedIdealSubmodule_diagSumSubalg h.isTwoSidedIdealSubmodule

/-! #### Witness 2: Two-sided ideal `nonEvolutionSubalg ℚ` that is not an evolution subalgebra -/

private theorem mem_nonEvolutionSubalg_iff
    {x : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ)} :
    x ∈ EvolutionAlgebra.nonEvolutionSubalg ℚ ↔ x 0 = x 1 + x 2 := by
  change x ∈ (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule ↔ x 0 = x 1 + x 2
  rw [EvolutionAlgebra.toSubmodule_nonEvolutionSubalg, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [EvolutionAlgebra.nonEvolutionGenU_def, EvolutionAlgebra.nonEvolutionGenW_def,
      EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.ofMatrix_smul_apply,
      EvolutionAlgebra.stdBasis_apply]
  · intro h
    refine ⟨x 1, x 2, funext fun j ↦ ?_⟩
    fin_cases j <;>
      simp [EvolutionAlgebra.nonEvolutionGenU_def, EvolutionAlgebra.nonEvolutionGenW_def,
        EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.ofMatrix_smul_apply,
        EvolutionAlgebra.stdBasis_apply, h]

theorem isTwoSidedIdealSubmodule_nonEvolutionSubalg :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ
      (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule := by
  have hmul : ∀ u v : EvolutionAlgebra.OfMatrix (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ),
      u * v ∈ (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule := fun u v ↦ by
    rw [NonUnitalSubalgebra.mem_toSubmodule, mem_nonEvolutionSubalg_iff]
    simp only [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_three,
      EvolutionAlgebra.nonEvolutionSubalgMatrix_apply]
    norm_num; ring
  exact ⟨fun a x _ ↦ hmul a x, fun x _ a ↦ hmul x a⟩

theorem not_isEvolutionSubalgebra_nonEvolutionSubalg :
    ¬ IsEvolutionSubalgebra ℚ (EvolutionAlgebra.nonEvolutionSubalg ℚ) :=
  EvolutionAlgebra.not_isEvolutionAlgebra_nonEvolutionSubalg ℚ

theorem not_isEvolutionIdeal_nonEvolutionSubalg :
    ¬ IsEvolutionIdeal ℚ (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule := fun h ↦
  not_isEvolutionSubalgebra_nonEvolutionSubalg h.isEvolutionSubalgebra

theorem not_isExtEvolutionIdeal_nonEvolutionSubalg :
    ¬ IsExtEvolutionIdeal ℚ (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule := fun h ↦
  not_isEvolutionIdeal_nonEvolutionSubalg h.isEvolutionIdeal

/-! #### Witness 3: Evolution ideal that is not an extension evolution ideal -/

/-- Structure matrix `[[1, 1], [-1, -1]]` over `ℚ` whose evolution ideal `span {e₀ + e₁}` does
not extend to any natural basis of the algebra. -/
def nonExtEvolIdealMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1

@[simp, grind =] theorem nonExtEvolIdealMatrix_apply (i j : Fin 2) :
    nonExtEvolIdealMatrix i j = if i = 0 then 1 else -1 := by rfl

/-- The 1-dimensional submodule `span_ℚ {e₀ + e₁}` inside `OfMatrix nonExtEvolIdealMatrix`. -/
noncomputable def nonExtEvolIdeal :
    Submodule ℚ (EvolutionAlgebra.OfMatrix nonExtEvolIdealMatrix) :=
  Submodule.span ℚ
    {EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 0 +
      EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 1}

theorem nonExtEvolIdeal_def :
    nonExtEvolIdeal = Submodule.span ℚ
      {EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 0 +
        EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 1} := by rfl

private theorem mem_nonExtEvolIdeal_iff {x : EvolutionAlgebra.OfMatrix nonExtEvolIdealMatrix} :
    x ∈ nonExtEvolIdeal ↔ x 0 = x 1 := by
  rw [nonExtEvolIdeal, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp [EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_add_apply,
      EvolutionAlgebra.stdBasis_apply]
  · intro h
    refine ⟨x 0, funext fun j ↦ ?_⟩
    fin_cases j <;> simp [EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_add_apply,
      EvolutionAlgebra.stdBasis_apply, h]

theorem isTwoSidedIdealSubmodule_nonExtEvolIdeal :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ nonExtEvolIdeal := by
  have hmul : ∀ u v : EvolutionAlgebra.OfMatrix nonExtEvolIdealMatrix,
      u * v ∈ nonExtEvolIdeal := fun u v ↦ by
    rw [mem_nonExtEvolIdeal_iff]
    simp [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two, nonExtEvolIdealMatrix_apply]
  exact ⟨fun a x _ ↦ hmul a x, fun x _ a ↦ hmul x a⟩

theorem isEvolutionIdeal_nonExtEvolIdeal : IsEvolutionIdeal ℚ nonExtEvolIdeal := by
  let hI := isTwoSidedIdealSubmodule_nonExtEvolIdeal
  let v := EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 0 +
    EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 1
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [v, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.ofMatrix_zero_apply] at h0
  exact ⟨hI, isEvolutionSubalgebra_of_span_singleton (idealToSubalgebra hI)
    (Submodule.subset_span (Set.mem_singleton _)) hv0 rfl⟩

theorem isEvolutionSubalgebra_nonExtEvolIdeal :
    IsEvolutionSubalgebra ℚ (idealToSubalgebra isTwoSidedIdealSubmodule_nonExtEvolIdeal) :=
  isEvolutionIdeal_nonExtEvolIdeal.isEvolutionSubalgebra

theorem not_isExtEvolutionIdeal_nonExtEvolIdeal :
    ¬ IsExtEvolutionIdeal ℚ nonExtEvolIdeal := by
  rintro ⟨hI, B', b', _, hval', B, b, hb, hbval, hsub⟩
  let v := EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 0 +
    EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 1
  have hv0 : (⟨v, Submodule.subset_span (Set.mem_singleton _)⟩ : idealToSubalgebra hI) ≠ 0 :=
    fun h ↦ by
      have h0 := congrFun (congrArg Subtype.val h) 0
      simp [v, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
        EvolutionAlgebra.ofMatrix_zero_apply] at h0
  have hB'ne : B'.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : IsEmpty B' := hemp ▸ Set.isEmpty_coe_sort.mpr rfl
    have hsub0 : Subsingleton (idealToSubalgebra hI) := b'.repr.injective.subsingleton
    exact hv0 (Subsingleton.elim _ 0)
  obtain ⟨x', hx'⟩ := hB'ne
  let x := x'.1
  have hxB : x ∈ B := hsub ⟨x', hx', rfl⟩
  have hx0 : x ≠ 0 := fun hxzero ↦
    b'.ne_zero ⟨x', hx'⟩ (by rw [hval' ⟨x', hx'⟩]; exact Subtype.ext hxzero)
  have hxEq : x 0 = x 1 := mem_nonExtEvolIdeal_iff.mp x'.2
  have hx00 : x 0 ≠ 0 := fun h0 ↦ hx0 <| funext fun j ↦ by
    rw [EvolutionAlgebra.ofMatrix_zero_apply]; fin_cases j <;> simp [h0, ← hxEq]
  have hyEx : ∃ y ∈ B, y ≠ x := by
    by_contra hall; push Not at hall
    have hrange : Set.range b = B := by
      ext z; exact ⟨by rintro ⟨w, rfl⟩; rw [hbval w]; exact w.2, fun hz ↦ ⟨⟨z, hz⟩, hbval _⟩⟩
    have he0Top : EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix 0 ∈ Submodule.span ℚ B := by
      rw [← hrange, b.span_eq]; exact Submodule.mem_top
    have hBle : Submodule.span ℚ B ≤ nonExtEvolIdeal :=
      Submodule.span_le.mpr fun y hy ↦ (hall y hy).symm ▸ x'.2
    have he0Mem := mem_nonExtEvolIdeal_iff.mp (hBle he0Top)
    simp [EvolutionAlgebra.stdBasis_apply] at he0Mem
  obtain ⟨y, hyB, hyx⟩ := hyEx
  have hxyMul : x * y = 0 := by
    have hne : (⟨x, hxB⟩ : B) ≠ ⟨y, hyB⟩ := fun h ↦ hyx (congrArg Subtype.val h).symm
    simpa [hbval] using hb ⟨x, hxB⟩ ⟨y, hyB⟩ hne
  have hmul0 := congrFun hxyMul 0
  rw [EvolutionAlgebra.ofMatrix_mul_apply, Fin.sum_univ_two,
    EvolutionAlgebra.ofMatrix_zero_apply] at hmul0
  simp only [nonExtEvolIdealMatrix_apply, Fin.isValue, ↓reduceIte, one_mul, neg_mul,
    one_ne_zero] at hmul0
  have hyEq : y 0 = y 1 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    calc x 0 * (y 0 - y 1) = x 0 * y 0 + -(x 1 * y 1) := by rw [← hxEq]; ring
      _ = 0 := hmul0)).resolve_left hx00
  have hdep : b ⟨y, hyB⟩ = (y 0 * (x 0)⁻¹) • b ⟨x, hxB⟩ := by
    rw [hbval _, hbval _]; funext j; rw [EvolutionAlgebra.ofMatrix_smul_apply]
    fin_cases j
    · change y 0 = y 0 * (x 0)⁻¹ * x 0; field_simp [hx00]
    · change y 1 = y 0 * (x 0)⁻¹ * x 1; rw [← hyEq, ← hxEq]; field_simp [hx00]
  have hrepr := congrArg (fun z ↦ b.repr z ⟨y, hyB⟩) hdep
  have hne : (⟨y, hyB⟩ : B) ≠ ⟨x, hxB⟩ := fun h ↦ hyx (congrArg Subtype.val h)
  simp only [b.repr_self, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, mul_zero] at hrepr
  exact one_ne_zero hrepr

theorem not_isExtEvolutionSubalgebra_nonExtEvolIdeal :
    ¬ IsExtEvolutionSubalgebra ℚ (idealToSubalgebra isTwoSidedIdealSubmodule_nonExtEvolIdeal) :=
  fun h ↦ not_isExtEvolutionIdeal_nonExtEvolIdeal
    ((isExtEvolutionIdeal_iff_isExtEvolutionSubalgebra
      isTwoSidedIdealSubmodule_nonExtEvolIdeal).mpr h)

/-! #### Pairwise separation and equivalence theorems -/

theorem obs_10_extEvolSubalg_iff_extEvolIdeal {K A : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (S : NonUnitalSubalgebra K A) :
    IsExtEvolutionSubalgebra K S ↔ IsExtEvolutionIdeal K S.toSubmodule :=
  isExtEvolutionSubalgebra_iff_isExtEvolutionIdeal S

theorem obs_10_evolIdeal_not_extEvolIdeal :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (I : Submodule ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        IsEvolutionIdeal ℚ I ∧ ¬ IsExtEvolutionIdeal ℚ I :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, nonExtEvolIdeal,
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis nonExtEvolIdealMatrix),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix nonExtEvolIdealMatrix,
    isEvolutionIdeal_nonExtEvolIdeal, not_isExtEvolutionIdeal_nonExtEvolIdeal⟩

theorem obs_10_ideal_not_evolIdeal :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (I : Submodule ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ I ∧ ¬ IsEvolutionIdeal ℚ I :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule,
    Module.Finite.of_basis
      (EvolutionAlgebra.stdBasis (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ),
    isTwoSidedIdealSubmodule_nonEvolutionSubalg, not_isEvolutionIdeal_nonEvolutionSubalg⟩

theorem obs_10_ideal_not_evolSubalg :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (I : Submodule ℚ A)
      (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ I),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        ¬ IsEvolutionSubalgebra ℚ (idealToSubalgebra hI) :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule,
    isTwoSidedIdealSubmodule_nonEvolutionSubalg,
    Module.Finite.of_basis
      (EvolutionAlgebra.stdBasis (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ),
    by have heq : idealToSubalgebra isTwoSidedIdealSubmodule_nonEvolutionSubalg =
          EvolutionAlgebra.nonEvolutionSubalg ℚ := NonUnitalSubalgebra.toSubmodule_injective rfl
       rw [heq]; exact not_isEvolutionSubalgebra_nonEvolutionSubalg⟩

theorem obs_10_ideal_not_extEvolIdeal :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (I : Submodule ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ I ∧ ¬ IsExtEvolutionIdeal ℚ I :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    (EvolutionAlgebra.nonEvolutionSubalg ℚ).toSubmodule,
    Module.Finite.of_basis
      (EvolutionAlgebra.stdBasis (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ),
    isTwoSidedIdealSubmodule_nonEvolutionSubalg, not_isExtEvolutionIdeal_nonEvolutionSubalg⟩

theorem obs_10_evolSubalg_not_ideal :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (S : NonUnitalSubalgebra ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        IsEvolutionSubalgebra ℚ S ∧ ¬ NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ S.toSubmodule :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, diagSumSubalg,
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ),
    isEvolutionSubalgebra_diagSumSubalg, not_isTwoSidedIdealSubmodule_diagSumSubalg⟩

theorem obs_10_evolSubalg_not_evolIdeal :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (S : NonUnitalSubalgebra ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        IsEvolutionSubalgebra ℚ S ∧ ¬ IsEvolutionIdeal ℚ S.toSubmodule :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, diagSumSubalg,
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ),
    isEvolutionSubalgebra_diagSumSubalg, not_isEvolutionIdeal_diagSumSubalg⟩

theorem obs_10_evolSubalg_not_extEvolSubalg :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (S : NonUnitalSubalgebra ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        IsEvolutionSubalgebra ℚ S ∧ ¬ IsExtEvolutionSubalgebra ℚ S :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, diagSumSubalg,
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ),
    isEvolutionSubalgebra_diagSumSubalg, not_isExtEvolutionSubalgebra_diagSumSubalg⟩

theorem obs_10_subalg_not_ideal :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (S : NonUnitalSubalgebra ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        ¬ NonAssocAlgebra.IsTwoSidedIdealSubmodule ℚ S.toSubmodule :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, diagSumSubalg,
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ),
    not_isTwoSidedIdealSubmodule_diagSumSubalg⟩

theorem obs_10_subalg_not_evolIdeal :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (S : NonUnitalSubalgebra ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        ¬ IsEvolutionIdeal ℚ S.toSubmodule :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, diagSumSubalg,
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ),
    not_isEvolutionIdeal_diagSumSubalg⟩

theorem obs_10_subalg_not_evolSubalg :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (S : NonUnitalSubalgebra ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        ¬ IsEvolutionSubalgebra ℚ S :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    EvolutionAlgebra.nonEvolutionSubalg ℚ,
    Module.Finite.of_basis
      (EvolutionAlgebra.stdBasis (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.nonEvolutionSubalgMatrix ℚ),
    not_isEvolutionSubalgebra_nonEvolutionSubalg⟩

theorem obs_10_subalg_not_extEvolSubalg :
    ∃ (A : Type) (_ : NonUnitalNonAssocRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (S : NonUnitalSubalgebra ℚ A),
      FiniteDimensional ℚ A ∧ EvolutionAlgebra.IsEvolutionAlgebra ℚ A ∧
        ¬ IsExtEvolutionSubalgebra ℚ S :=
  ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, diagSumSubalg,
    Module.Finite.of_basis (EvolutionAlgebra.stdBasis (EvolutionAlgebra.diagMatrix (Fin 2) ℚ)),
    EvolutionAlgebra.isEvolutionAlgebra_ofMatrix (EvolutionAlgebra.diagMatrix (Fin 2) ℚ),
    not_isExtEvolutionSubalgebra_diagSumSubalg⟩

end Observation10Witnesses

end Papers.arxiv_2505_01444
