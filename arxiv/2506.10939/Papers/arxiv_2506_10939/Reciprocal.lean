module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Castro Herrejón, Frédéric Mynard, "On
   connected subsets of a convergence space", arXiv:2506.10939 (v1),
   https://arxiv.org/abs/2506.10939, DOI: https://doi.org/10.3390/ijt2030013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.UniformSpace.ConvergenceConnectedness

/-!
# Reciprocal Modification, Dual Alexandroff Pretopologies, and Connectedness

This module formalizes the reciprocal modification `reciprocalModification` ($r\xi$) of a filter
convergence operator, its basic lattice, functorial, subspace, clopen-preservation, and
connectedness-invariance properties, the upper and lower dual Alexandroff pretopologies
(`upperDualAdherence` / `upperDualLimit` and `lowerDualAdherence` / `lowerDualLimit`), and the
adherence decomposition
`adherence (reciprocalModification L) A = adherence L A ∪ upperDualAdherence L A` together with its
transfinite iteration and closure properties.

## Main declarations

- `reciprocalModification`, `mem_reciprocalModification_of_not_pure`,
  `mem_reciprocalModification_pure`, `isKentSpace_reciprocalModification`: the reciprocal
  modification $r\xi$ and preservation of Kent convergence spaces.
- `reciprocalModification_mono`, `isFiner_reciprocalModification`, `reciprocalModification_idem`,
  `IsContinuous.reciprocalModification`, `reciprocalModification_subspace`,
  `isClopen_reciprocalModification_iff`: order, functoriality, subspace commutation, and clopen
  set invariance of $r\xi$.
- `isConnectedSubset_reciprocalModification_iff`: equivalence of connectedness in $L$ and in
  `reciprocalModification L`.
- `upperDualAdherence`, `lowerDualAdherence`, `upperDualLimit`, `lowerDualLimit`,
  `isPretopologicalSpace_upperDualLimit`, `isPretopologicalSpace_lowerDualLimit`,
  `adherence_upperDualLimit`, `adherence_lowerDualLimit`,
  `nonempty_inter_lowerDualAdherence_iff`, `isOpen_upperDualLimit_iff_isClosed_lowerDualLimit`,
  `upperDualLimit_eq_discrete_of_isT1`, `lowerDualLimit_eq_discrete_of_isT1`: dual Alexandroff
  pretopologies $\xi^*$ and $\xi^\bullet$, their adjunction duality, and discreteness under $T_1$.
- `adherence_reciprocalModification`, `isClosed_reciprocalModification_iff`,
  `iteratedAdherence_union_subset_iteratedAdherence_reciprocalModification`,
  `closure_union_subset_closure_reciprocalModification`,
  `iteratedAdherence_reciprocalModification_of_cross`, `closure_reciprocalModification_iff`:
  adherence decomposition for $r\xi$ and exact conditions for transfinite iterate and closure
  decomposition, accompanied by a finite topological space witness on `FencePt` showing that the
  unrestricted iterate equality at ordinal $2$ and closure equality can fail when cross-adherences
  interact.
-/

namespace Papers.arxiv_2506_10939

public section

open Filter Set FilterConvergence
open scoped Topology

section ReciprocalModification

variable {X Y : Type*}

/-- The *reciprocal modification* `reciprocalModification L` ($r\xi$) of a filter limit operator
`L : Filter X → Set X`: for non-principal-ultrafilter filters `F`, `reciprocalModification L F`
agrees with `L F`, while at a principal ultrafilter `pure x`,
`t ∈ reciprocalModification L (pure x)` holds iff `t ∈ L (pure x)` or `x ∈ L (pure t)`. -/
@[expose] def reciprocalModification (L : Filter X → Set X) (F : Filter X) : Set X :=
  {t : X | t ∈ L F ∨ ∃ x : X, F = pure x ∧ x ∈ L (pure t)}

/-- Definitional unfolding of `reciprocalModification`. -/
lemma reciprocalModification_def (L : Filter X → Set X) (F : Filter X) :
    reciprocalModification L F = {t : X | t ∈ L F ∨ ∃ x : X, F = pure x ∧ x ∈ L (pure t)} :=
  rfl

/-- Membership characterization for `reciprocalModification`. -/
@[grind =]
lemma mem_reciprocalModification_iff {L : Filter X → Set X} {F : Filter X} {t : X} :
    t ∈ reciprocalModification L F ↔ t ∈ L F ∨ ∃ x : X, F = pure x ∧ x ∈ L (pure t) :=
  Iff.rfl

/-- On any filter `F` that is not a principal ultrafilter (`∀ x, F ≠ pure x`),
`reciprocalModification L F` agrees with `L F`. -/
lemma mem_reciprocalModification_of_not_pure {L : Filter X → Set X} {F : Filter X}
    (hF : ∀ x : X, F ≠ pure x) {t : X} :
    t ∈ reciprocalModification L F ↔ t ∈ L F := by
  simp [mem_reciprocalModification_iff, hF]

/-- At a principal ultrafilter `pure x`, `t ∈ reciprocalModification L (pure x)` holds if and only
if `t ∈ L (pure x)` or `x ∈ L (pure t)`. -/
@[simp, grind =]
lemma mem_reciprocalModification_pure {L : Filter X → Set X} {x t : X} :
    t ∈ reciprocalModification L (pure x) ↔ t ∈ L (pure x) ∨ x ∈ L (pure t) := by
  simp only [mem_reciprocalModification_iff, Filter.pure_injective.eq_iff, exists_eq_left']

private lemma eq_bot_or_eq_pure_of_le_pure {F : Filter X} {x : X} (hle : F ≤ pure x) :
    F = ⊥ ∨ F = pure x := by
  by_cases hbot : F = ⊥
  · exact Or.inl hbot
  · right
    have hne : F.NeBot := Filter.neBot_iff.mpr hbot
    refine le_antisymm hle fun S hSF ↦ ?_
    have hmem : {x} ∈ F := hle (Set.mem_singleton x)
    obtain ⟨y, hyS, hyx⟩ := hne.nonempty_of_mem (Filter.inter_mem hSF hmem)
    exact Set.mem_singleton_iff.mp hyx ▸ hyS

/-- The reciprocal modification of a Kent convergence space is a Kent convergence space. -/
theorem isKentSpace_reciprocalModification {L : Filter X → Set X} (hL : IsKentSpace L) :
    IsKentSpace (reciprocalModification L) := by
  refine ⟨fun F G hFG t ht ↦ ?_, fun x ↦ Or.inl (hL.2 x)⟩
  rcases ht with htG | ⟨x, rfl, hxt⟩
  · exact Or.inl (hL.1 hFG htG)
  · rcases eq_bot_or_eq_pure_of_le_pure hFG with rfl | rfl
    · exact Or.inl (hL.apply_bot ▸ Set.mem_univ t)
    · exact Or.inr ⟨x, rfl, hxt⟩

/-- The reciprocal modification is order-preserving with respect to `IsFiner`. -/
theorem reciprocalModification_mono {L₁ L₂ : Filter X → Set X} (h : IsFiner L₁ L₂) :
    IsFiner (reciprocalModification L₁) (reciprocalModification L₂) := by
  intro F t ht
  rcases ht with htF | ⟨x, hFx, hxt⟩
  · exact Or.inl (h F htF)
  · exact Or.inr ⟨x, hFx, h (pure t) hxt⟩

/-- Every filter limit operator `L` is finer than `reciprocalModification L`. -/
theorem isFiner_reciprocalModification (L : Filter X → Set X) :
    IsFiner L (reciprocalModification L) :=
  fun _ _ ht ↦ Or.inl ht

/-- The reciprocal modification is idempotent:
`reciprocalModification (reciprocalModification L) = reciprocalModification L`. -/
@[simp]
theorem reciprocalModification_idem (L : Filter X → Set X) :
    reciprocalModification (reciprocalModification L) = reciprocalModification L := by
  ext F t
  refine ⟨fun ht ↦ ?_, fun ht ↦ isFiner_reciprocalModification (reciprocalModification L) F ht⟩
  rcases ht with htF | ⟨x, rfl, hxt⟩
  · exact htF
  · rcases mem_reciprocalModification_pure.mp hxt with hxt' | htx'
    · exact Or.inr ⟨x, rfl, hxt'⟩
    · exact Or.inl htx'

/-- The reciprocal modification is functorial: every convergence-continuous map `f` between
`(X, L_X)` and `(Y, L_Y)` remains continuous between `reciprocalModification L_X` and
`reciprocalModification L_Y`. -/
theorem IsContinuous.reciprocalModification {L_X : Filter X → Set X} {L_Y : Filter Y → Set Y}
    {f : X → Y} (hf : IsContinuous L_X L_Y f) :
    IsContinuous (reciprocalModification L_X) (reciprocalModification L_Y) f := by
  intro F t ht
  rcases ht with htF | ⟨x, rfl, hxt⟩
  · exact Or.inl (hf htF)
  · rw [Filter.map_pure]
    exact Or.inr ⟨f x, rfl, by simpa only [Filter.map_pure] using hf hxt⟩

/-- The reciprocal modification commutes with taking subspaces:
`reciprocalModification (subspace L A) = subspace (reciprocalModification L) A`. -/
theorem reciprocalModification_subspace (L : Filter X → Set X) (A : Set X) :
    reciprocalModification (subspace L A) = subspace (reciprocalModification L) A := by
  ext F a
  simp only [mem_reciprocalModification_iff, mem_subspace_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with haF | ⟨b, rfl, hba⟩
    · exact Or.inl haF
    · exact Or.inr ⟨b.1, Filter.map_pure (f := Subtype.val) (a := b),
        by simpa only [Filter.map_pure] using hba⟩
  · rcases h with haF | ⟨x, hmap, hxa⟩
    · exact Or.inl haF
    · have hxA : x ∈ A := by
        have hAmap : A ∈ Filter.map Subtype.val F :=
          Filter.mem_map.mpr (Filter.univ_mem' fun b ↦ b.2)
        rw [hmap, Filter.mem_pure] at hAmap
        exact hAmap
      refine Or.inr ⟨⟨x, hxA⟩, ?_, by simpa only [Filter.map_pure] using hxa⟩
      ext S
      rw [← Filter.image_mem_map_iff Subtype.val_injective, hmap, Filter.mem_pure, Filter.mem_pure]
      exact ⟨fun ⟨b, hbS, hbx⟩ ↦ (Subtype.ext hbx : b = ⟨x, hxA⟩) ▸ hbS,
        fun hxS ↦ ⟨⟨x, hxA⟩, hxS, rfl⟩⟩

/-- For any Kent convergence space `(X, L)`, a subset `U : Set X` is clopen in
`reciprocalModification L` if and only if it is clopen in `L`. -/
theorem isClopen_reciprocalModification_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    (U : Set X) :
    IsClopen (reciprocalModification L) U ↔ IsClopen L U := by
  refine ⟨fun hU ↦ ⟨fun F hUF t ht ↦ hU.1 hUF (Or.inl ht),
      fun F ⟨t, htF, htU⟩ ↦ hU.2 ⟨t, Or.inl htF, htU⟩⟩, fun hU ↦ ⟨fun F hUF t ht ↦ ?_, ?_⟩⟩
  · rcases ht with htF | ⟨x, rfl, hxt⟩
    · exact hU.1 hUF htF
    · obtain ⟨y, hyx, hyU⟩ := hUF {x} rfl
      have hxU : x ∈ U := Set.mem_singleton_iff.mp hyx ▸ hyU
      have hUpt : U ∈ pure t := hU.2 ⟨x, hxt, hxU⟩
      exact hUpt
  · intro F ⟨t, htF, htU⟩
    rcases htF with htF | ⟨x, rfl, hxt⟩
    · exact hU.2 ⟨t, hL.1 le_rfl htF, htU⟩
    · have hUgrill : U ∈ Filter.grill (pure t) :=
        Filter.grill_mono_set (Set.singleton_subset_iff.mpr htU)
          fun S hS ↦ ⟨t, hS, rfl⟩
      have hxU : x ∈ U := hU.1 hUgrill hxt
      exact hxU

end ReciprocalModification

section ConnectednessInvariance

variable {X : Type*}

/-- A subset `A : Set X` of a Kent convergence space `(X, L)` is connected in `L` if and only if
it is connected in `reciprocalModification L`. -/
theorem isConnectedSubset_reciprocalModification_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (reciprocalModification L) A := by
  simp only [isConnectedSubset_iff, isConnected_iff, ← reciprocalModification_subspace,
    isClopen_reciprocalModification_iff (hL.subspace A)]

end ConnectednessInvariance

section DualAlexandroffPretopologies

variable {X : Type*}

/-- Upper dual Alexandroff adherence operator `adh_{ξ*}` associated with a filter limit operator
`L`: `t ∈ upperDualAdherence L A` iff `L (pure t)` meets `A`. -/
@[expose] def upperDualAdherence (L : Filter X → Set X) (A : Set X) : Set X :=
  {t : X | (L (pure t) ∩ A).Nonempty}

/-- Definitional unfolding of `upperDualAdherence`. -/
lemma upperDualAdherence_def (L : Filter X → Set X) (A : Set X) :
    upperDualAdherence L A = {t : X | (L (pure t) ∩ A).Nonempty} :=
  rfl

/-- Membership characterization for `upperDualAdherence`. -/
@[simp, grind =]
lemma mem_upperDualAdherence_iff {L : Filter X → Set X} {A : Set X} {t : X} :
    t ∈ upperDualAdherence L A ↔ (L (pure t) ∩ A).Nonempty :=
  Iff.rfl

/-- Lower dual Alexandroff adherence operator `adh_{ξ•}` associated with a filter limit operator
`L`: `lowerDualAdherence L A = ⋃ a ∈ A, L (pure a)`. -/
@[expose] def lowerDualAdherence (L : Filter X → Set X) (A : Set X) : Set X :=
  ⋃ a ∈ A, L (pure a)

/-- Definitional unfolding of `lowerDualAdherence`. -/
lemma lowerDualAdherence_def (L : Filter X → Set X) (A : Set X) :
    lowerDualAdherence L A = ⋃ a ∈ A, L (pure a) :=
  rfl

/-- Membership characterization for `lowerDualAdherence`. -/
@[simp, grind =]
lemma mem_lowerDualAdherence_iff {L : Filter X → Set X} {A : Set X} {t : X} :
    t ∈ lowerDualAdherence L A ↔ ∃ a ∈ A, t ∈ L (pure a) := by
  simp [lowerDualAdherence]

/-- Upper dual Alexandroff pretopology `ξ*` induced by `upperDualAdherence L`. -/
@[expose] def upperDualLimit (L : Filter X → Set X) : Filter X → Set X :=
  adherenceLimit (upperDualAdherence L)

/-- Definitional unfolding of `upperDualLimit`. -/
lemma upperDualLimit_def (L : Filter X → Set X) :
    upperDualLimit L = adherenceLimit (upperDualAdherence L) :=
  rfl

/-- Membership characterization for `upperDualLimit`. -/
@[grind =]
lemma mem_upperDualLimit_iff {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ upperDualLimit L F ↔ ∀ S ∈ F.grill, x ∈ upperDualAdherence L S :=
  Iff.rfl

/-- Lower dual Alexandroff pretopology `ξ•` induced by `lowerDualAdherence L`. -/
@[expose] def lowerDualLimit (L : Filter X → Set X) : Filter X → Set X :=
  adherenceLimit (lowerDualAdherence L)

/-- Definitional unfolding of `lowerDualLimit`. -/
lemma lowerDualLimit_def (L : Filter X → Set X) :
    lowerDualLimit L = adherenceLimit (lowerDualAdherence L) :=
  rfl

/-- Membership characterization for `lowerDualLimit`. -/
@[grind =]
lemma mem_lowerDualLimit_iff {L : Filter X → Set X} {F : Filter X} {x : X} :
    x ∈ lowerDualLimit L F ↔ ∀ S ∈ F.grill, x ∈ lowerDualAdherence L S :=
  Iff.rfl

/-- When `L` is centered, `upperDualAdherence L` is a Čech closure operator. -/
theorem isCechClosureOp_upperDualAdherence {L : Filter X → Set X} (hL : IsCentered L) :
    TopologicalSpace.IsCechClosureOp (upperDualAdherence L) := by
  refine isCechClosureOp_iff_isAdherenceOp_and_subset.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · ext t
    simp
  · intro U V
    ext t
    simp only [mem_upperDualAdherence_iff, Set.mem_union, Set.inter_union_distrib_left,
      Set.union_nonempty]
  · intro U t htU
    exact ⟨t, hL t, htU⟩

/-- When `L` is centered, `lowerDualAdherence L` is a Čech closure operator. -/
theorem isCechClosureOp_lowerDualAdherence {L : Filter X → Set X} (hL : IsCentered L) :
    TopologicalSpace.IsCechClosureOp (lowerDualAdherence L) := by
  refine isCechClosureOp_iff_isAdherenceOp_and_subset.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · ext t
    simp
  · intro U V
    ext t
    simp only [mem_lowerDualAdherence_iff, Set.mem_union]
    exact ⟨fun ⟨a, ha, ht⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, ht⟩) (fun h ↦ Or.inr ⟨a, h, ht⟩),
      fun h ↦ h.elim (fun ⟨a, ha, ht⟩ ↦ ⟨a, Or.inl ha, ht⟩) (fun ⟨a, ha, ht⟩ ↦ ⟨a, Or.inr ha, ht⟩)⟩
  · intro U t htU
    exact mem_lowerDualAdherence_iff.mpr ⟨t, htU, hL t⟩

/-- When `L` is centered, `upperDualLimit L` is a pretopological convergence operator. -/
theorem isPretopologicalSpace_upperDualLimit {L : Filter X → Set X} (hL : IsCentered L) :
    IsPretopologicalSpace (upperDualLimit L) :=
  isPretopologicalSpace_adherenceLimit (isCechClosureOp_upperDualAdherence hL)

/-- When `L` is centered, `lowerDualLimit L` is a pretopological convergence operator. -/
theorem isPretopologicalSpace_lowerDualLimit {L : Filter X → Set X} (hL : IsCentered L) :
    IsPretopologicalSpace (lowerDualLimit L) :=
  isPretopologicalSpace_adherenceLimit (isCechClosureOp_lowerDualAdherence hL)

/-- When `L` is centered, the adherence of `upperDualLimit L` recovers `upperDualAdherence L`. -/
theorem adherence_upperDualLimit {L : Filter X → Set X} (hL : IsCentered L) :
    adherence (upperDualLimit L) = upperDualAdherence L :=
  adherence_adherenceLimit (isCechClosureOp_upperDualAdherence hL)

/-- When `L` is centered, the adherence of `lowerDualLimit L` recovers `lowerDualAdherence L`. -/
theorem adherence_lowerDualLimit {L : Filter X → Set X} (hL : IsCentered L) :
    adherence (lowerDualLimit L) = lowerDualAdherence L :=
  adherence_adherenceLimit (isCechClosureOp_lowerDualAdherence hL)

/-- Adjunction duality between `lowerDualAdherence L` and `upperDualAdherence L`:
`B` meets `lowerDualAdherence L A` if and only if `A` meets `upperDualAdherence L B`. -/
theorem nonempty_inter_lowerDualAdherence_iff (L : Filter X → Set X) (A B : Set X) :
    (B ∩ lowerDualAdherence L A).Nonempty ↔ (A ∩ upperDualAdherence L B).Nonempty := by
  simp only [Set.nonempty_def, Set.mem_inter_iff, mem_lowerDualAdherence_iff,
    mem_upperDualAdherence_iff]
  refine ⟨fun ⟨b, hbB, a, haA, hba⟩ ↦ ⟨a, haA, b, hba, hbB⟩,
    fun ⟨a, haA, b, hba, hbB⟩ ↦ ⟨b, hbB, a, haA, hba⟩⟩

/-- When `L` is centered, a subset `U : Set X` is open in `upperDualLimit L` if and only if it is
closed in `lowerDualLimit L`. -/
theorem isOpen_upperDualLimit_iff_isClosed_lowerDualLimit {L : Filter X → Set X} (hL : IsCentered L)
    (U : Set X) :
    FilterConvergence.IsOpen (upperDualLimit L) U ↔
      FilterConvergence.IsClosed (lowerDualLimit L) U := by
  rw [isOpen_iff_isClosed_compl, isClosed_iff_adherence_subset, isClosed_iff_adherence_subset,
    adherence_upperDualLimit hL, adherence_lowerDualLimit hL]
  have h1 : upperDualAdherence L Uᶜ ⊆ Uᶜ ↔ ¬ (U ∩ upperDualAdherence L Uᶜ).Nonempty :=
    ⟨fun h ⟨x, hxU, hxA⟩ ↦ h hxA hxU, fun h x hxA hxU ↦ h ⟨x, hxU, hxA⟩⟩
  have h2 : lowerDualAdherence L U ⊆ U ↔ ¬ (Uᶜ ∩ lowerDualAdherence L U).Nonempty :=
    ⟨fun h ⟨x, hxUc, hxA⟩ ↦ hxUc (h hxA), fun h x hxA ↦ by_contra fun hxUc ↦ h ⟨x, hxUc, hxA⟩⟩
  rw [h1, h2, nonempty_inter_lowerDualAdherence_iff]

private lemma adherenceLimit_id_eq_discrete (F : Filter X) :
    adherenceLimit id F = {x : X | F ≤ pure x} := by
  ext x
  simp only [mem_adherenceLimit_iff, id_eq, Filter.mem_grill_iff_compl_notMem, Set.mem_ofPred_eq,
    Filter.le_pure_iff]
  refine ⟨fun h ↦ by_contra fun hxF ↦ h {x}ᶜ (by simpa using hxF) rfl,
    fun hxF S hSc ↦ by_contra fun hxS ↦ hSc (Filter.mem_of_superset hxF (by simpa using hxS))⟩

/-- If `(X, L)` is a $T_1$ Kent convergence space, then `upperDualLimit L` is the discrete
convergence `fun F ↦ {x | F ≤ pure x}`. -/
theorem upperDualLimit_eq_discrete_of_isT1 {L : Filter X → Set X} (hL : IsKentSpace L)
    (hT1 : IsT1 L) :
    upperDualLimit L = fun F ↦ {x : X | F ≤ pure x} := by
  have hpure : ∀ x y : X, y ∈ L (pure x) → y = x := (isT1_iff_pure_eq hL.1).mp hT1
  have hadh : upperDualAdherence L = id := by
    ext A t
    simp only [mem_upperDualAdherence_iff, Set.nonempty_def, Set.mem_inter_iff, id_eq]
    exact ⟨fun ⟨y, hyt, hyA⟩ ↦ hpure t y hyt ▸ hyA, fun htA ↦ ⟨t, hL.2 t, htA⟩⟩
  ext F x
  rw [upperDualLimit_def, hadh, adherenceLimit_id_eq_discrete]

/-- If `(X, L)` is a $T_1$ Kent convergence space, then `lowerDualLimit L` is the discrete
convergence `fun F ↦ {x | F ≤ pure x}`. -/
theorem lowerDualLimit_eq_discrete_of_isT1 {L : Filter X → Set X} (hL : IsKentSpace L)
    (hT1 : IsT1 L) :
    lowerDualLimit L = fun F ↦ {x : X | F ≤ pure x} := by
  have hpure : ∀ x y : X, y ∈ L (pure x) → y = x := (isT1_iff_pure_eq hL.1).mp hT1
  have hadh : lowerDualAdherence L = id := by
    ext A t
    simp only [mem_lowerDualAdherence_iff, id_eq]
    exact ⟨fun ⟨a, haA, hta⟩ ↦ hpure a t hta ▸ haA, fun htA ↦ ⟨t, htA, hL.2 t⟩⟩
  ext F x
  rw [lowerDualLimit_def, hadh, adherenceLimit_id_eq_discrete]

end DualAlexandroffPretopologies

section ReciprocalAdherence

universe u

variable {X : Type u}

/-- For any Kent convergence space `(X, L)` and any subset `A : Set X`, the adherence of `A` in
`reciprocalModification L` is the union of its adherence in `L` and its upper dual adherence:
`adherence (reciprocalModification L) A = adherence L A ∪ upperDualAdherence L A`. -/
theorem adherence_reciprocalModification {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    adherence (reciprocalModification L) A = adherence L A ∪ upperDualAdherence L A := by
  ext t
  simp only [mem_adherence_iff, mem_reciprocalModification_iff, Set.mem_union,
    mem_upperDualAdherence_iff, Set.nonempty_def, Set.mem_inter_iff]
  refine ⟨fun ⟨F, hAF, htF⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases htF with htF | ⟨x, rfl, hxt⟩
    · exact Or.inl ⟨F, hAF, htF⟩
    · obtain ⟨y, hyx, hyA⟩ := hAF {x} rfl
      exact Or.inr ⟨x, hxt, Set.mem_singleton_iff.mp hyx ▸ hyA⟩
  · rcases h with ⟨F, hAF, htF⟩ | ⟨x, hxt, hxA⟩
    · exact ⟨F, hAF, Or.inl (hL.1 le_rfl htF)⟩
    · refine ⟨pure x, ?_, Or.inr ⟨x, rfl, hxt⟩⟩
      intro S hS
      exact ⟨x, hS, hxA⟩

/-- A subset `C : Set X` of a Kent convergence space `(X, L)` is closed in
`reciprocalModification L` if and only if it is closed in both `L` and `upperDualLimit L`. -/
theorem isClosed_reciprocalModification_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    (C : Set X) :
    FilterConvergence.IsClosed (reciprocalModification L) C ↔
      FilterConvergence.IsClosed L C ∧ FilterConvergence.IsClosed (upperDualLimit L) C := by
  rw [isClosed_iff_adherence_subset, isClosed_iff_adherence_subset,
    isClosed_iff_adherence_subset, adherence_reciprocalModification hL,
    adherence_upperDualLimit hL.2, Set.union_subset_iff]

/-- For every Kent convergence space `(X, L)`, every ordinal `α : Ordinal.{u}`, and every subset
`A : Set X`, the union of the `α`-th iterated adherences in `L` and in `upperDualLimit L` is
contained in the `α`-th iterated adherence in `reciprocalModification L`. -/
theorem iteratedAdherence_union_subset_iteratedAdherence_reciprocalModification
    {L : Filter X → Set X} (hL : IsKentSpace L) (α : Ordinal.{u}) (A : Set X) :
    iteratedAdherence L α A ∪ iteratedAdherence (upperDualLimit L) α A ⊆
      iteratedAdherence (reciprocalModification L) α A := by
  refine wellFounded_lt.induction
    (C := fun o ↦ iteratedAdherence L o A ∪ iteratedAdherence (upperDualLimit L) o A ⊆
      iteratedAdherence (reciprocalModification L) o A) α fun α ih ↦ ?_
  rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{u}) ≤ α) with h0 | hpos
  · rw [Ordinal.bot_eq_zero] at h0
    subst h0
    simp
  · rw [Ordinal.bot_eq_zero] at hpos
    rw [iteratedAdherence_pos L hpos A, iteratedAdherence_pos (upperDualLimit L) hpos A,
      iteratedAdherence_pos (reciprocalModification L) hpos A,
      adherence_reciprocalModification hL, adherence_upperDualLimit hL.2]
    have hU : (⋃ (β : Ordinal.{u}) (_ : β < α), iteratedAdherence L β A) ⊆
        ⋃ (β : Ordinal.{u}) (_ : β < α), iteratedAdherence (reciprocalModification L) β A :=
      Set.iUnion₂_mono fun β hβ ↦ Set.subset_union_left.trans (ih β hβ)
    have hV : (⋃ (β : Ordinal.{u}) (_ : β < α), iteratedAdherence (upperDualLimit L) β A) ⊆
        ⋃ (β : Ordinal.{u}) (_ : β < α), iteratedAdherence (reciprocalModification L) β A :=
      Set.iUnion₂_mono fun β hβ ↦ Set.subset_union_right.trans (ih β hβ)
    exact Set.union_subset
      (((isAdherenceOp_adherence L).monotone hU).trans Set.subset_union_left)
      (((isCechClosureOp_upperDualAdherence hL.2).mono hV).trans Set.subset_union_right)

/-- For every Kent convergence space `(X, L)` and subset `A : Set X`, the union of the closures of
`A` in `L` and in `upperDualLimit L` is contained in the closure of `A` in
`reciprocalModification L`. -/
theorem closure_union_subset_closure_reciprocalModification {L : Filter X → Set X}
    (hL : IsKentSpace L) (A : Set X) :
    FilterConvergence.closure L A ∪ FilterConvergence.closure (upperDualLimit L) A ⊆
      FilterConvergence.closure (reciprocalModification L) A := by
  have hcl : FilterConvergence.IsClosed L (FilterConvergence.closure (reciprocalModification L) A) ∧
      FilterConvergence.IsClosed (upperDualLimit L)
        (FilterConvergence.closure (reciprocalModification L) A) :=
    (isClosed_reciprocalModification_iff hL _).mp (isClosed_closure (reciprocalModification L) A)
  exact Set.union_subset
    (closure_minimal hcl.1 (subset_closure (reciprocalModification L) A))
    (closure_minimal hcl.2 (subset_closure (reciprocalModification L) A))

/-- When the cross-adherences `upperDualAdherence L (⋃ β < γ, iteratedAdherence L β A)` and
`adherence L (⋃ β < γ, iteratedAdherence (upperDualLimit L) β A)` remain within
`iteratedAdherence L γ A ∪ iteratedAdherence (upperDualLimit L) γ A` for every `γ ≤ α`, the
`α`-th iterated adherence in `reciprocalModification L` decomposes as
`iteratedAdherence L α A ∪ iteratedAdherence (upperDualLimit L) α A`. -/
theorem iteratedAdherence_reciprocalModification_of_cross {L : Filter X → Set X}
    (hL : IsKentSpace L) {α : Ordinal.{u}} {A : Set X}
    (hcross : ∀ γ ≤ α,
      upperDualAdherence L
          (⋃ (β : Ordinal.{u}) (_ : β < γ), iteratedAdherence L β A) ∪
        adherence L
          (⋃ (β : Ordinal.{u}) (_ : β < γ), iteratedAdherence (upperDualLimit L) β A) ⊆
        iteratedAdherence L γ A ∪ iteratedAdherence (upperDualLimit L) γ A) :
    iteratedAdherence (reciprocalModification L) α A =
      iteratedAdherence L α A ∪ iteratedAdherence (upperDualLimit L) α A := by
  refine (wellFounded_lt.induction
    (C := fun γ ↦ γ ≤ α → iteratedAdherence (reciprocalModification L) γ A =
      iteratedAdherence L γ A ∪ iteratedAdherence (upperDualLimit L) γ A) α
    fun γ ih hγα ↦ ?_) le_rfl
  refine Set.Subset.antisymm ?_
    (iteratedAdherence_union_subset_iteratedAdherence_reciprocalModification hL γ A)
  rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{u}) ≤ γ) with h0 | hpos
  · rw [Ordinal.bot_eq_zero] at h0
    subst h0
    simp
  · rw [Ordinal.bot_eq_zero] at hpos
    rw [iteratedAdherence_pos (reciprocalModification L) hpos A,
      adherence_reciprocalModification hL]
    have hunion :
        (⋃ (β : Ordinal.{u}) (_ : β < γ), iteratedAdherence (reciprocalModification L) β A) =
          (⋃ (β : Ordinal.{u}) (_ : β < γ), iteratedAdherence L β A) ∪
            (⋃ (β : Ordinal.{u}) (_ : β < γ), iteratedAdherence (upperDualLimit L) β A) := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, Set.mem_union]
      refine ⟨fun ⟨β, hβ, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [ih β hβ ((le_of_lt hβ).trans hγα)] at hx
        exact hx.imp (fun h1 ↦ ⟨β, hβ, h1⟩) (fun h2 ↦ ⟨β, hβ, h2⟩)
      · rcases h with ⟨β, hβ, hx⟩ | ⟨β, hβ, hx⟩
        · refine ⟨β, hβ, ?_⟩
          rw [ih β hβ ((le_of_lt hβ).trans hγα)]
          exact Or.inl hx
        · refine ⟨β, hβ, ?_⟩
          rw [ih β hβ ((le_of_lt hβ).trans hγα)]
          exact Or.inr hx
    rw [hunion, (isAdherenceOp_adherence L).2,
      (isCechClosureOp_upperDualAdherence hL.2).union]
    intro t ht
    rcases ht with (ht1 | ht2) | (ht3 | ht4)
    · left
      rw [iteratedAdherence_pos L hpos A]
      exact ht1
    · exact hcross γ hγα (Or.inr ht2)
    · exact hcross γ hγα (Or.inl ht3)
    · right
      rw [iteratedAdherence_pos (upperDualLimit L) hpos A, adherence_upperDualLimit hL.2]
      exact ht4

/-- For any Kent convergence space `(X, L)` and subset `A : Set X`, the closure
`FilterConvergence.closure (reciprocalModification L) A` equals
`FilterConvergence.closure L A ∪ FilterConvergence.closure (upperDualLimit L) A` if and only if
that union is closed in both `L` and `upperDualLimit L`. -/
theorem closure_reciprocalModification_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    FilterConvergence.closure (reciprocalModification L) A =
      FilterConvergence.closure L A ∪ FilterConvergence.closure (upperDualLimit L) A ↔
        FilterConvergence.IsClosed L
            (FilterConvergence.closure L A ∪ FilterConvergence.closure (upperDualLimit L) A) ∧
          FilterConvergence.IsClosed (upperDualLimit L)
            (FilterConvergence.closure L A ∪ FilterConvergence.closure (upperDualLimit L) A) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hcl1, hcl2⟩ ↦ ?_⟩
  · rw [← heq]
    exact (isClosed_reciprocalModification_iff hL _).mp
      (isClosed_closure (reciprocalModification L) A)
  · refine Set.Subset.antisymm ?_ (closure_union_subset_closure_reciprocalModification hL A)
    exact closure_minimal ((isClosed_reciprocalModification_iff hL _).mpr ⟨hcl1, hcl2⟩)
      ((subset_closure L A).trans Set.subset_union_left)

end ReciprocalAdherence

section FiniteTopologicalCounterexample

/-- Underlying three-point carrier `{left, mid, right}` for the fence topology witness. -/
inductive FencePt : Type
  | left
  | mid
  | right
  deriving DecidableEq

/-- Three-point fence topology on `FencePt` generated by `{left, mid}` and `{mid, right}`, whose
open sets are `∅`, `{mid}`, `{left, mid}`, `{mid, right}`, and `Set.univ`. -/
@[instance_reducible]
def fenceTopology : TopologicalSpace FencePt :=
  TopologicalSpace.generateFrom {{FencePt.left, FencePt.mid}, {FencePt.mid, FencePt.right}}

private lemma isOpen_fence_left_mid :
    @IsOpen FencePt fenceTopology {FencePt.left, FencePt.mid} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)

private lemma isOpen_fence_mid_right :
    @IsOpen FencePt fenceTopology {FencePt.mid, FencePt.right} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (by simp)

private lemma isOpen_fence_mid : @IsOpen FencePt fenceTopology {FencePt.mid} := by
  let _ : TopologicalSpace FencePt := fenceTopology
  have hinter : ({FencePt.left, FencePt.mid} ∩ {FencePt.mid, FencePt.right} : Set FencePt) =
      {FencePt.mid} := by
    ext x
    cases x <;> simp
  rw [← hinter]
  exact isOpen_fence_left_mid.inter isOpen_fence_mid_right

private lemma fence_left_mid_subset_of_isOpen {U : Set FencePt}
    (hU : @IsOpen FencePt fenceTopology U) (hl : FencePt.left ∈ U) :
    {FencePt.left, FencePt.mid} ⊆ U := by
  let _ : TopologicalSpace FencePt := fenceTopology
  change IsOpen U at hU
  induction hU with
  | basic S hS =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl
    · exact Set.Subset.rfl
    · exfalso
      simp at hl
  | univ => exact Set.subset_univ _
  | inter S T _ _ ihS ihT => exact Set.subset_inter (ihS hl.1) (ihT hl.2)
  | sUnion 𝒮 _ ih =>
    obtain ⟨S, hS𝒮, hlS⟩ := Set.mem_sUnion.mp hl
    exact (ih S hS𝒮 hlS).trans (Set.subset_sUnion_of_mem hS𝒮)

private lemma fence_mid_right_subset_of_isOpen {U : Set FencePt}
    (hU : @IsOpen FencePt fenceTopology U) (hr : FencePt.right ∈ U) :
    {FencePt.mid, FencePt.right} ⊆ U := by
  let _ : TopologicalSpace FencePt := fenceTopology
  change IsOpen U at hU
  induction hU with
  | basic S hS =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl
    · exfalso
      simp at hr
    · exact Set.Subset.rfl
  | univ => exact Set.subset_univ _
  | inter S T _ _ ihS ihT => exact Set.subset_inter (ihS hr.1) (ihT hr.2)
  | sUnion 𝒮 _ ih =>
    obtain ⟨S, hS𝒮, hrS⟩ := Set.mem_sUnion.mp hr
    exact (ih S hS𝒮 hrS).trans (Set.subset_sUnion_of_mem hS𝒮)

private lemma nhds_fence_left :
    @nhds FencePt fenceTopology FencePt.left = 𝓟 {FencePt.left, FencePt.mid} := by
  let _ : TopologicalSpace FencePt := fenceTopology
  refine le_antisymm (le_principal_iff.mpr (isOpen_fence_left_mid.mem_nhds (by simp))) ?_
  intro S hS
  obtain ⟨U, hUS, hU, hlU⟩ := mem_nhds_iff.mp hS
  exact mem_principal.mpr ((fence_left_mid_subset_of_isOpen hU hlU).trans hUS)

private lemma nhds_fence_mid :
    @nhds FencePt fenceTopology FencePt.mid = pure FencePt.mid := by
  let _ : TopologicalSpace FencePt := fenceTopology
  refine le_antisymm ?_ (pure_le_nhds FencePt.mid)
  rw [← principal_singleton]
  exact le_principal_iff.mpr (isOpen_fence_mid.mem_nhds rfl)

private lemma nhds_fence_right :
    @nhds FencePt fenceTopology FencePt.right = 𝓟 {FencePt.mid, FencePt.right} := by
  let _ : TopologicalSpace FencePt := fenceTopology
  refine le_antisymm (le_principal_iff.mpr (isOpen_fence_mid_right.mem_nhds (by simp))) ?_
  intro S hS
  obtain ⟨U, hUS, hU, hrU⟩ := mem_nhds_iff.mp hS
  exact mem_principal.mpr ((fence_mid_right_subset_of_isOpen hU hrU).trans hUS)

private lemma topologicalLimit_fence_pure_left :
    @topologicalLimit FencePt fenceTopology (pure FencePt.left) = {FencePt.left} := by
  let _ : TopologicalSpace FencePt := fenceTopology
  ext x
  cases x <;> simp [mem_topologicalLimit_iff, nhds_fence_left, nhds_fence_mid, nhds_fence_right]

private lemma topologicalLimit_fence_pure_mid :
    @topologicalLimit FencePt fenceTopology (pure FencePt.mid) = Set.univ := by
  let _ : TopologicalSpace FencePt := fenceTopology
  ext x
  cases x <;> simp [mem_topologicalLimit_iff, nhds_fence_left, nhds_fence_mid, nhds_fence_right]

private lemma topologicalLimit_fence_pure_right :
    @topologicalLimit FencePt fenceTopology (pure FencePt.right) = {FencePt.right} := by
  let _ : TopologicalSpace FencePt := fenceTopology
  ext x
  cases x <;> simp [mem_topologicalLimit_iff, nhds_fence_left, nhds_fence_mid, nhds_fence_right]

private lemma upperDualAdherence_fence_singleton_left :
    upperDualAdherence (@topologicalLimit FencePt fenceTopology) {FencePt.left} =
      {FencePt.left, FencePt.mid} := by
  ext x
  cases x <;> simp [mem_upperDualAdherence_iff, topologicalLimit_fence_pure_left,
    topologicalLimit_fence_pure_mid, topologicalLimit_fence_pure_right]

private lemma upperDualAdherence_fence_left_mid :
    upperDualAdherence (@topologicalLimit FencePt fenceTopology) {FencePt.left, FencePt.mid} =
      {FencePt.left, FencePt.mid} := by
  ext x
  cases x <;> simp [mem_upperDualAdherence_iff, topologicalLimit_fence_pure_left,
    topologicalLimit_fence_pure_mid, topologicalLimit_fence_pure_right]

private lemma adherence_fence_singleton_left :
    adherence (@topologicalLimit FencePt fenceTopology) {FencePt.left} = {FencePt.left} := by
  let _ : TopologicalSpace FencePt := fenceTopology
  have hkent : IsKentSpace (@topologicalLimit FencePt fenceTopology) :=
    isKentSpace_topologicalLimit
  ext x
  rw [mem_adherence_iff]
  refine ⟨fun ⟨F, hlF, hxF⟩ ↦ ?_, fun hx ↦ ⟨pure FencePt.left,
    fun S hS ↦ ⟨FencePt.left, hS, rfl⟩, by rwa [topologicalLimit_fence_pure_left]⟩⟩
  have hpure : pure FencePt.left ≤ F := fun S hS ↦ by
    obtain ⟨y, hyS, hyl⟩ := hlF S hS
    exact Set.mem_singleton_iff.mp hyl ▸ hyS
  have hxl : x ∈ @topologicalLimit FencePt fenceTopology (pure FencePt.left) := hkent.1 hpure hxF
  rwa [topologicalLimit_fence_pure_left] at hxl

private lemma fence_right_mem_iteratedAdherence_two :
    FencePt.right ∈
      iteratedAdherence (reciprocalModification (@topologicalLimit FencePt fenceTopology))
        (2 : Ordinal.{0}) {FencePt.left} := by
  let _ : TopologicalSpace FencePt := fenceTopology
  have hkent : IsKentSpace (@topologicalLimit FencePt fenceTopology) :=
    isKentSpace_topologicalLimit
  have h2 : (2 : Ordinal.{0}) = (0 : Ordinal.{0}) + 1 + 1 := by
    rw [zero_add]
    exact one_add_one_eq_two.symm
  rw [h2, iteratedAdherence_succ (isKentSpace_reciprocalModification hkent).2,
    iteratedAdherence_succ (isKentSpace_reciprocalModification hkent).2,
    iteratedAdherence_zero]
  simp only [adherence_reciprocalModification hkent, adherence_fence_singleton_left,
    upperDualAdherence_fence_singleton_left]
  have hlm : ({FencePt.left} : Set FencePt) ∪ {FencePt.left, FencePt.mid} =
      {FencePt.left, FencePt.mid} := by
    ext x
    cases x <;> simp
  rw [hlm]
  left
  refine ⟨pure FencePt.mid, fun S hS ↦ ⟨FencePt.mid, hS, by simp⟩, ?_⟩
  rw [topologicalLimit_fence_pure_mid]
  exact Set.mem_univ FencePt.right

/-- On `FencePt` endowed with `fenceTopology`, the second iterated adherence of `{FencePt.left}`
in `reciprocalModification (@topologicalLimit FencePt fenceTopology)` contains `FencePt.right`,
whereas the union of the second iterated adherences in `@topologicalLimit FencePt fenceTopology`
and `upperDualLimit (@topologicalLimit FencePt fenceTopology)` equals
`{FencePt.left, FencePt.mid}`. -/
theorem not_iteratedAdherence_reciprocalModification_eq_union :
    let L := @topologicalLimit FencePt fenceTopology
    iteratedAdherence (reciprocalModification L) (2 : Ordinal.{0}) {FencePt.left} ≠
      iteratedAdherence L (2 : Ordinal.{0}) {FencePt.left} ∪
        iteratedAdherence (upperDualLimit L) (2 : Ordinal.{0}) {FencePt.left} := by
  intro L
  dsimp only [L]
  let _ : TopologicalSpace FencePt := fenceTopology
  have hkent : IsKentSpace (@topologicalLimit FencePt fenceTopology) :=
    isKentSpace_topologicalLimit
  have h2 : (2 : Ordinal.{0}) = (0 : Ordinal.{0}) + 1 + 1 := by
    rw [zero_add]
    exact one_add_one_eq_two.symm
  have hiterL :
      iteratedAdherence (@topologicalLimit FencePt fenceTopology) (2 : Ordinal.{0})
        {FencePt.left} = {FencePt.left} := by
    rw [h2, iteratedAdherence_succ hkent.2, iteratedAdherence_succ hkent.2,
      iteratedAdherence_zero, adherence_fence_singleton_left, adherence_fence_singleton_left]
  have hiterU :
      iteratedAdherence (upperDualLimit (@topologicalLimit FencePt fenceTopology))
        (2 : Ordinal.{0}) {FencePt.left} = {FencePt.left, FencePt.mid} := by
    rw [h2, iteratedAdherence_succ (isPretopologicalSpace_upperDualLimit hkent.2).1.2,
      iteratedAdherence_succ (isPretopologicalSpace_upperDualLimit hkent.2).1.2,
      iteratedAdherence_zero, adherence_upperDualLimit hkent.2,
      upperDualAdherence_fence_singleton_left, upperDualAdherence_fence_left_mid]
  have hmem := fence_right_mem_iteratedAdherence_two
  intro heq
  rw [heq, hiterL, hiterU] at hmem
  simp at hmem

/-- On `FencePt` endowed with `fenceTopology`,
`FilterConvergence.closure (reciprocalModification L) {FencePt.left}` contains `FencePt.right`,
whereas `FilterConvergence.closure L {FencePt.left}` together with
`FilterConvergence.closure (upperDualLimit L) {FencePt.left}` has union
`{FencePt.left, FencePt.mid}`. -/
theorem not_closure_reciprocalModification_eq_union :
    let L := @topologicalLimit FencePt fenceTopology
    FilterConvergence.closure (reciprocalModification L) {FencePt.left} ≠
      FilterConvergence.closure L {FencePt.left} ∪
        FilterConvergence.closure (upperDualLimit L) {FencePt.left} := by
  intro L
  dsimp only [L]
  let _ : TopologicalSpace FencePt := fenceTopology
  have hkent : IsKentSpace (@topologicalLimit FencePt fenceTopology) :=
    isKentSpace_topologicalLimit
  have hmem : FencePt.right ∈
      FilterConvergence.closure
        (reciprocalModification (@topologicalLimit FencePt fenceTopology)) {FencePt.left} :=
    iteratedAdherence_subset_closure
      (reciprocalModification (@topologicalLimit FencePt fenceTopology)) (2 : Ordinal.{0})
      {FencePt.left} fence_right_mem_iteratedAdherence_two
  have hclL :
      FilterConvergence.closure (@topologicalLimit FencePt fenceTopology) {FencePt.left} ⊆
        {FencePt.left} :=
    closure_minimal (isClosed_iff_adherence_subset.mpr adherence_fence_singleton_left.subset)
      Set.Subset.rfl
  have hclU :
      FilterConvergence.closure
        (upperDualLimit (@topologicalLimit FencePt fenceTopology)) {FencePt.left} ⊆
        {FencePt.left, FencePt.mid} := by
    refine closure_minimal (isClosed_iff_adherence_subset.mpr ?_) (by simp)
    rw [adherence_upperDualLimit hkent.2, upperDualAdherence_fence_left_mid]
  intro heq
  rw [heq] at hmem
  rcases hmem with hl | hlm
  · have h := hclL hl
    simp at h
  · have h := hclU hlm
    simp at h

end FiniteTopologicalCounterexample

end

end Papers.arxiv_2506_10939
