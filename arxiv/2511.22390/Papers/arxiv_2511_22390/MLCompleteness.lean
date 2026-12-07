module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French, Rustam
   Galimullin, and Louwe B. Kuijer, "Modal Logic for Simulation, Refinement, and Mutual
   Ignorance", arXiv:2511.22390, https://arxiv.org/abs/2511.22390 (EPTCS 437, 2025, pp. 379-398,
   doi:10.4204/EPTCS.437.30). Original paper copyright (c) 2025 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_22390.ProofSystems
public import Papers.arxiv_2511_22390.Semantics

import Mathlib.Order.Zorn

/-!
# Soundness and Canonical-Model Completeness for Basic Modal Logic ML

This module proves soundness and completeness of the basic multi-agent modal logic **ML**
(`Papers.arxiv_2511_22390.DerivesML`) over arbitrary Kripke models
(`Papers.arxiv_2511_22390.KripkeModel`) via maximal **ML**-consistent sets, Lindenbaum's lemma
(`zorn_subset_nonempty`), and the canonical model `Papers.arxiv_2511_22390.canonicalModelML`. As
a direct corollary, syntactic **ML**-consistency (`ConsistentML`) coincides with semantic
satisfiability (`Satisfiable`) on $\mathcal{L}^\Box$, enabling unconditional soundness of the
consistency-guarded simulation schema **SQ4**$_{\mathsf{cons}}$.

## Main declarations

- **Soundness of ML**: `Papers.arxiv_2511_22390.DerivesML.sound`.
- **Consistent sets and Lindenbaum extension**: `Papers.arxiv_2511_22390.IsConsSetML`,
  `Papers.arxiv_2511_22390.IsMaxConsML`, `exists_isMaxConsML`, `exists_isMaxConsML_box`.
- **Canonical model and truth lemma**: `Papers.arxiv_2511_22390.canonicalModelML`,
  `truthLemma_canonicalModelML`.
- **Completeness and consistency characterization**:
  `Papers.arxiv_2511_22390.satisfiable_of_consistentML`,
  `Papers.arxiv_2511_22390.consistentML_iff_satisfiable`,
  `Papers.arxiv_2511_22390.DerivesML.complete`.

## Source correspondence

Anchored to `SimTARK.tex` (arXiv:2511.22390):

- Section 4.1 ("Proof Systems", **ML**) and Section 4.2 ("Soundness", **ML**):
  `DerivesML.sound`, `consistentML_iff_satisfiable`, `DerivesML.complete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22390

universe u

section MLSoundness

variable {P A : Type u}

/-- Soundness of **ML**: every formula derivable in `DerivesML` is semantically valid on all
Kripke models. -/
theorem DerivesML.sound {φ : Formula P A} (h : DerivesML φ) : Valid φ := by
  induction h with
  | prop _ htaut => exact satisfies_of_isPropTautology htaut
  | k a _ _ =>
    intro M s
    simp only [satisfies_imp, satisfies_box]
    intro h₁ h₂ t ht
    exact h₁ t ht (h₂ t ht)
  | mp _ _ ih₁ ih₂ =>
    intro M s
    exact (satisfies_imp M s _ _).mp (ih₁ M s) (ih₂ M s)
  | nec a _ ih =>
    intro M s t _
    exact ih M t
  | re _ _ ih =>
    exact satisfies_substAtom_iff_of_valid_iff ih _

end MLSoundness

section MaximalConsistentSets

variable {P A : Type u}

private theorem nonempty_of_formula : Formula P A → Nonempty P
  | .atom p => ⟨p⟩
  | .neg φ | .box _ φ | .rmlBox φ | .smlBox φ | .originBox φ => nonempty_of_formula φ
  | .and φ _ => nonempty_of_formula φ

/-- A set $\Gamma \subseteq \mathcal{L}^\Box$ is **ML**-consistent if no finite conjunction of
formulas in $\Gamma$ has a provable negation in **ML**. -/
@[expose] def IsConsSetML [Nonempty P] (Γ : Set (Formula P A)) : Prop :=
  (∀ φ ∈ Γ, φ.IsBasicModal) ∧
    ∀ l : List (Formula P A), (∀ φ ∈ l, φ ∈ Γ) → ¬ DerivesML (Formula.conjList l).neg

theorem isConsSetML_def [Nonempty P] (Γ : Set (Formula P A)) :
    IsConsSetML Γ =
      ((∀ φ ∈ Γ, φ.IsBasicModal) ∧
        ∀ l : List (Formula P A), (∀ φ ∈ l, φ ∈ Γ) → ¬ DerivesML (Formula.conjList l).neg) :=
  rfl

/-- A maximal **ML**-consistent set $\Gamma \subseteq \mathcal{L}^\Box$. -/
@[expose] def IsMaxConsML [Nonempty P] (Γ : Set (Formula P A)) : Prop :=
  IsConsSetML Γ ∧ ∀ Δ : Set (Formula P A), IsConsSetML Δ → Γ ⊆ Δ → Δ = Γ

theorem isMaxConsML_def [Nonempty P] (Γ : Set (Formula P A)) :
    IsMaxConsML Γ =
      (IsConsSetML Γ ∧ ∀ Δ : Set (Formula P A), IsConsSetML Δ → Γ ⊆ Δ → Δ = Γ) :=
  rfl

/-- The empty set is **ML**-consistent. -/
theorem isConsSetML_empty [Nonempty P] : IsConsSetML (∅ : Set (Formula P A)) := by
  refine ⟨fun _ h ↦ False.elim h, fun l hl hder ↦ ?_⟩
  cases l with
  | nil =>
    simp only [Formula.conjList_nil] at hder
    exact (satisfies_neg _ _ _).mp (hder.sound (KripkeModel.originModel P A) (∅ : Set P))
      ((satisfies_top _ _).mpr trivial)
  | cons φ _ =>
    exact False.elim (hl φ (by simp))

/-- A singleton `{φ}` is **ML**-consistent whenever `φ` is syntactically consistent in **ML**. -/
theorem isConsSetML_singleton [Nonempty P] {φ : Formula P A} (hcons : ConsistentML φ) :
    IsConsSetML ({φ} : Set (Formula P A)) := by
  refine ⟨?_, ?_⟩
  · rintro ψ rfl
    exact hcons.1
  · intro l hl hder
    have hlbm : ∀ ψ ∈ l, ψ.IsBasicModal := fun ψ hψ ↦ (hl ψ hψ) ▸ hcons.1
    have himp : DerivesML (φ.imp (Formula.conjList l)) :=
      DerivesML.imp_conjList hcons.1 hlbm fun ψ hψ ↦ by
        rw [hl ψ hψ]
        exact DerivesML.imp_refl hcons.1
    exact hcons.2 (.mp himp.contrapose hder)

/-- **ML**-consistency is downward closed under set inclusion. -/
theorem IsConsSetML.subset [Nonempty P] {Γ Δ : Set (Formula P A)} (hΔ : IsConsSetML Δ)
    (hsub : Γ ⊆ Δ) : IsConsSetML Γ :=
  ⟨fun φ hφ ↦ hΔ.1 φ (hsub hφ), fun l hl ↦ hΔ.2 l fun φ hφ ↦ hsub (hl φ hφ)⟩

private theorem list_subset_of_chain {c : Set (Set (Formula P A))}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ l : List (Formula P A), (∀ φ ∈ l, φ ∈ ⋃₀ c) → ∃ Δ ∈ c, ∀ φ ∈ l, φ ∈ Δ
  | [], _ =>
    let ⟨Δ, hΔ⟩ := hne
    ⟨Δ, hΔ, fun _ h ↦ by simp at h⟩
  | φ :: rest, h => by
    obtain ⟨Δ₁, hΔ₁, hφ₁⟩ := h φ (by simp)
    obtain ⟨Δ₂, hΔ₂, hrest⟩ := list_subset_of_chain hc hne rest fun ψ hψ ↦ h ψ (by simp [hψ])
    rcases hc.total hΔ₁ hΔ₂ with h12 | h21
    · exact ⟨Δ₂, hΔ₂, fun ψ hψ ↦ by
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact h12 hφ₁
        · exact hrest ψ hmem⟩
    · exact ⟨Δ₁, hΔ₁, fun ψ hψ ↦ by
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact hφ₁
        · exact h21 (hrest ψ hmem)⟩

/-- Lindenbaum's lemma for **ML**: every **ML**-consistent set extends to a maximal
**ML**-consistent set. -/
theorem exists_isMaxConsML [Nonempty P] {Γ₀ : Set (Formula P A)} (hΓ₀ : IsConsSetML Γ₀) :
    ∃ Γ : Set (Formula P A), Γ₀ ⊆ Γ ∧ IsMaxConsML Γ := by
  let S : Set (Set (Formula P A)) := {Δ | IsConsSetML Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ Δ ∈ c, Δ ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    · rintro φ ⟨Δ, hΔ, hφ⟩
      exact (hcS hΔ).1 φ hφ
    · intro l hl hder
      obtain ⟨Δ, hΔ, hsub⟩ := list_subset_of_chain hch hne l hl
      exact (hcS hΔ).2 l hsub hder
  obtain ⟨Γ, hΓ₀Γ, hmax⟩ := zorn_subset_nonempty S hchain Γ₀ hΓ₀
  refine ⟨Γ, hΓ₀Γ, hmax.prop, fun Δ hΔ hΓΔ ↦ ?_⟩
  exact Set.Subset.antisymm (hmax.le_of_ge hΔ hΓΔ) hΓΔ

private theorem IsConsSetML.not_derives_neg_of_mem [Nonempty P] {Γ : Set (Formula P A)}
    (hΓ : IsConsSetML Γ) {φ : Formula P A} (hφ : φ ∈ Γ) : ¬ DerivesML φ.neg := by
  intro hneg
  have hbm := hΓ.1 φ hφ
  have himp : DerivesML (Formula.conjList [φ]).neg := by
    have hleft : DerivesML ((Formula.conjList [φ]).imp φ) :=
      DerivesML.and_left hbm (by simp)
    exact .mp hleft.contrapose hneg
  exact hΓ.2 [φ] (fun ψ hψ ↦ by simp only [List.mem_singleton] at hψ; exact hψ ▸ hφ) himp

private theorem IsMaxConsML.mem_or_neg_mem [Nonempty P] {Γ : Set (Formula P A)}
    (hΓ : IsMaxConsML Γ) {φ : Formula P A} (hbm : φ.IsBasicModal) :
    φ ∈ Γ ∨ φ.neg ∈ Γ := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨hnot₁, hnot₂⟩ := hnone
  have hcons₁ : ¬ IsConsSetML (insert φ Γ) := fun hc ↦
    hnot₁ ((hΓ.2 _ hc (Set.subset_insert φ Γ)) ▸ Set.mem_insert φ Γ)
  have hcons₂ : ¬ IsConsSetML (insert φ.neg Γ) := fun hc ↦
    hnot₂ ((hΓ.2 _ hc (Set.subset_insert φ.neg Γ)) ▸ Set.mem_insert φ.neg Γ)
  have extractImp : ∀ {θ : Formula P A}, θ.IsBasicModal → ¬ IsConsSetML (insert θ Γ) →
      ∃ l' : List (Formula P A), (∀ ψ ∈ l', ψ ∈ Γ) ∧
        DerivesML ((Formula.conjList l').imp θ.neg) := by
    intro θ hθ hnc
    simp only [isConsSetML_def, Set.mem_insert_iff, not_and, not_forall, not_not] at hnc
    obtain ⟨l, hl, hder⟩ := hnc (fun ψ hψ ↦ hψ.elim (fun hEq ↦ hEq ▸ hθ) (hΓ.1.1 ψ))
    let l' := l.filter (fun ψ ↦ decide (ψ ≠ θ))
    have hl' : ∀ ψ ∈ l', ψ ∈ Γ := by
      intro ψ hψ
      simp only [l', List.mem_filter, decide_eq_true_eq] at hψ
      exact (hl ψ hψ.1).elim (fun hEq ↦ False.elim (hψ.2 hEq)) id
    have hlbm : ∀ ψ ∈ l, ψ.IsBasicModal := fun ψ hψ ↦
      (hl ψ hψ).elim (fun hEq ↦ hEq ▸ hθ) (hΓ.1.1 ψ)
    have hl'bm : ∀ ψ ∈ l', ψ.IsBasicModal := fun ψ hψ ↦ hΓ.1.1 ψ (hl' ψ hψ)
    have hcl'bm : (Formula.conjList l').IsBasicModal :=
      (Formula.isBasicModal_conjList l').mpr hl'bm
    have himpConj : DerivesML (((Formula.conjList l').and θ).imp (Formula.conjList l)) := by
      refine DerivesML.imp_conjList (by simp [hcl'bm, hθ]) hlbm fun ψ hψ ↦ ?_
      by_cases hEq : ψ = θ
      · subst hEq
        exact DerivesML.and_right hcl'bm hθ
      · have hmem : ψ ∈ l' := by
          simp only [l', List.mem_filter, decide_eq_true_eq]
          exact ⟨hψ, hEq⟩
        exact (DerivesML.and_left hcl'bm hθ).imp_trans (DerivesML.conjList_imp_mem hl'bm hmem)
    exact ⟨l', hl', DerivesML.imp_neg_of_neg_and (.mp himpConj.contrapose hder)⟩
  obtain ⟨l₁, hl₁, himp₁⟩ := extractImp hbm hcons₁
  obtain ⟨l₂, hl₂, himp₂⟩ := extractImp (θ := φ.neg) hbm hcons₂
  have hlbm₁ : ∀ ψ ∈ l₁, ψ.IsBasicModal := fun ψ hψ ↦ hΓ.1.1 ψ (hl₁ ψ hψ)
  have hlbm₂ : ∀ ψ ∈ l₂, ψ.IsBasicModal := fun ψ hψ ↦ hΓ.1.1 ψ (hl₂ ψ hψ)
  have hlbm₁₂ : ∀ ψ ∈ l₁ ++ l₂, ψ.IsBasicModal := fun ψ hψ ↦ by
    rcases List.mem_append.mp hψ with h | h
    · exact hlbm₁ ψ h
    · exact hlbm₂ ψ h
  have hsub₁ : DerivesML ((Formula.conjList (l₁ ++ l₂)).imp φ.neg) :=
    (DerivesML.conjList_imp_of_subset hlbm₁ hlbm₁₂ (fun ψ hψ ↦ by simp [hψ])).imp_trans himp₁
  have hsub₂ : DerivesML ((Formula.conjList (l₁ ++ l₂)).imp φ) :=
    ((DerivesML.conjList_imp_of_subset hlbm₂ hlbm₁₂ (fun ψ hψ ↦ by simp [hψ])).imp_trans
      himp₂).imp_trans (DerivesML.neg_neg_imp hbm)
  exact hΓ.1.2 (l₁ ++ l₂) (fun ψ hψ ↦ by
    rcases List.mem_append.mp hψ with h | h
    · exact hl₁ ψ h
    · exact hl₂ ψ h) (DerivesML.neg_of_imp_both hsub₁ hsub₂)

/-- Maximal **ML**-consistent sets are closed under **ML**-derivability. -/
theorem IsMaxConsML.mem_of_derivesML [Nonempty P] {Γ : Set (Formula P A)} (hΓ : IsMaxConsML Γ)
    {φ : Formula P A} (hder : DerivesML φ) : φ ∈ Γ := by
  have hbm := hder.isBasicModal
  rcases hΓ.mem_or_neg_mem hbm with hmem | hneg
  · exact hmem
  · exact False.elim (hΓ.1.not_derives_neg_of_mem hneg (.mp (DerivesML.imp_neg_neg hbm) hder))

/-- Maximal **ML**-consistent sets are closed under provable implications. -/
theorem IsMaxConsML.mem_of_imp_mem [Nonempty P] {Γ : Set (Formula P A)} (hΓ : IsMaxConsML Γ)
    {φ ψ : Formula P A} (himp : DerivesML (φ.imp ψ)) (hφ : φ ∈ Γ) : ψ ∈ Γ := by
  have hbm := himp.isBasicModal
  simp only [Formula.isBasicModal_imp] at hbm
  rcases hΓ.mem_or_neg_mem hbm.2 with hψ | hneg
  · exact hψ
  · have hcons : DerivesML (Formula.conjList [φ, ψ.neg]).neg := by
      have hlbm : ∀ θ ∈ ([φ, ψ.neg] : List (Formula P A)), θ.IsBasicModal := by
        intro θ hθ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
        rcases hθ with rfl | rfl <;> simp [hbm.1, hbm.2]
      have h₁ : DerivesML ((Formula.conjList [φ, ψ.neg]).imp ψ.neg) :=
        DerivesML.conjList_imp_mem hlbm (by simp)
      have h₂ : DerivesML ((Formula.conjList [φ, ψ.neg]).imp ψ) :=
        (DerivesML.conjList_imp_mem hlbm (by simp)).imp_trans himp
      exact DerivesML.neg_of_imp_both h₁ h₂
    exact False.elim (hΓ.1.2 [φ, ψ.neg] (fun θ hθ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl <;> assumption) hcons)

/-- Negation membership characterization for maximal **ML**-consistent sets. -/
theorem IsMaxConsML.neg_mem_iff [Nonempty P] {Γ : Set (Formula P A)} (hΓ : IsMaxConsML Γ)
    {φ : Formula P A} (hbm : φ.IsBasicModal) : φ.neg ∈ Γ ↔ φ ∉ Γ := by
  constructor
  · intro hneg hmem
    have hlbm : ∀ θ ∈ ([φ, φ.neg] : List (Formula P A)), θ.IsBasicModal := by
      intro θ hθ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl <;> simp [hbm]
    have h₁ : DerivesML ((Formula.conjList [φ, φ.neg]).imp φ.neg) :=
      DerivesML.conjList_imp_mem hlbm (by simp)
    have h₂ : DerivesML ((Formula.conjList [φ, φ.neg]).imp φ) :=
      DerivesML.conjList_imp_mem hlbm (by simp)
    exact hΓ.1.2 [φ, φ.neg] (fun θ hθ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl <;> assumption) (DerivesML.neg_of_imp_both h₁ h₂)
  · intro hnot
    exact (hΓ.mem_or_neg_mem hbm).resolve_left hnot

/-- Conjunction membership characterization for maximal **ML**-consistent sets. -/
theorem IsMaxConsML.and_mem_iff [Nonempty P] {Γ : Set (Formula P A)} (hΓ : IsMaxConsML Γ)
    {φ ψ : Formula P A} (hφ : φ.IsBasicModal) (hψ : ψ.IsBasicModal) :
    φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  constructor
  · intro hand
    exact ⟨hΓ.mem_of_imp_mem (DerivesML.and_left hφ hψ) hand,
      hΓ.mem_of_imp_mem (DerivesML.and_right hφ hψ) hand⟩
  · rintro ⟨hmem₁, hmem₂⟩
    by_contra hnot
    have hneg : (φ.and ψ).neg ∈ Γ := (hΓ.neg_mem_iff (by simp [hφ, hψ])).mpr hnot
    have hlbm : ∀ θ ∈ ([φ, ψ, (φ.and ψ).neg] : List (Formula P A)), θ.IsBasicModal := by
      intro θ hθ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl | rfl <;> simp [hφ, hψ]
    have h₁ : DerivesML ((Formula.conjList [φ, ψ, (φ.and ψ).neg]).imp (φ.and ψ).neg) :=
      DerivesML.conjList_imp_mem hlbm (by simp)
    have h₂ : DerivesML ((Formula.conjList [φ, ψ, (φ.and ψ).neg]).imp (φ.and ψ)) :=
      (DerivesML.conjList_imp_mem hlbm (by simp)).imp_and
        (DerivesML.conjList_imp_mem hlbm (by simp))
    exact hΓ.1.2 [φ, ψ, (φ.and ψ).neg] (fun θ hθ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl | rfl <;> assumption) (DerivesML.neg_of_imp_both h₁ h₂)

/-- Existence lemma for the canonical model of **ML**: if $\Box_a \varphi \notin \Gamma$ in a
maximal **ML**-consistent set $\Gamma$, there is a maximal **ML**-consistent successor $\Delta$
containing $\{\psi \mid \Box_a \psi \in \Gamma\}$ and omitting $\varphi$. -/
theorem exists_isMaxConsML_box [Nonempty P] {Γ : Set (Formula P A)} (hΓ : IsMaxConsML Γ)
    (a : A) {φ : Formula P A} (hbm : φ.IsBasicModal) (hnot : Formula.box a φ ∉ Γ) :
    ∃ Δ : Set (Formula P A), IsMaxConsML Δ ∧ (∀ ψ, Formula.box a ψ ∈ Γ → ψ ∈ Δ) ∧ φ ∉ Δ := by
  classical
  let Δ₀ : Set (Formula P A) := {ψ | Formula.box a ψ ∈ Γ} ∪ {φ.neg}
  have hcons : IsConsSetML Δ₀ := by
    refine ⟨?_, ?_⟩
    · rintro ψ (hψ | rfl)
      · exact hΓ.1.1 (Formula.box a ψ) hψ
      · exact hbm
    · intro l hl hder
      let l₀ := l.filter (fun ψ ↦ decide (Formula.box a ψ ∈ Γ))
      have hl₀ : ∀ ψ ∈ l₀, Formula.box a ψ ∈ Γ := by
        intro ψ hψ
        simp only [l₀, List.mem_filter, decide_eq_true_eq] at hψ
        exact hψ.2
      have hl₀bm : ∀ ψ ∈ l₀, ψ.IsBasicModal := fun ψ hψ ↦ hΓ.1.1 (Formula.box a ψ) (hl₀ ψ hψ)
      have hlbm : ∀ ψ ∈ l, ψ.IsBasicModal := fun ψ hψ ↦ by
        rcases hl ψ hψ with hbox | hEq
        · exact hΓ.1.1 (Formula.box a ψ) hbox
        · exact hEq ▸ hbm
      have hcl₀bm : (Formula.conjList l₀).IsBasicModal :=
        (Formula.isBasicModal_conjList l₀).mpr hl₀bm
      have hnegbm : φ.neg.IsBasicModal := hbm
      have himpConj : DerivesML (((Formula.conjList l₀).and φ.neg).imp (Formula.conjList l)) := by
        refine DerivesML.imp_conjList (by simp [hcl₀bm, hbm]) hlbm fun ψ hψ ↦ ?_
        by_cases hbox : Formula.box a ψ ∈ Γ
        · have hmem : ψ ∈ l₀ := by
            simp only [l₀, List.mem_filter, decide_eq_true_eq]
            exact ⟨hψ, hbox⟩
          exact (DerivesML.and_left hcl₀bm hnegbm).imp_trans
            (DerivesML.conjList_imp_mem hl₀bm hmem)
        · have hEq : ψ = φ.neg := (hl ψ hψ).resolve_left hbox
          subst hEq
          exact DerivesML.and_right hcl₀bm hnegbm
      have himpφ : DerivesML ((Formula.conjList l₀).imp φ) :=
        (DerivesML.imp_neg_of_neg_and (.mp himpConj.contrapose hder)).imp_trans
          (DerivesML.neg_neg_imp hbm)
      have hboxImp : DerivesML ((Formula.conjList (l₀.map (Formula.box a))).imp
          (Formula.box a φ)) :=
        (DerivesML.conjList_box_imp_box_conjList a hl₀bm).imp_trans (DerivesML.box_imp a himpφ)
      have hnegBox : (Formula.box a φ).neg ∈ Γ :=
        (hΓ.neg_mem_iff (by simp [hbm])).mpr hnot
      have hl'bm : ∀ θ ∈ (Formula.box a φ).neg :: l₀.map (Formula.box a), θ.IsBasicModal := by
        intro θ hθ
        rcases List.mem_cons.mp hθ with rfl | hmap
        · exact hbm
        · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hmap
          exact hl₀bm ψ hψ
      have h₁ : DerivesML ((Formula.conjList ((Formula.box a φ).neg :: l₀.map (Formula.box a))).imp
          (Formula.box a φ).neg) :=
        DerivesML.conjList_imp_mem hl'bm (by simp)
      have h₂ : DerivesML ((Formula.conjList ((Formula.box a φ).neg :: l₀.map (Formula.box a))).imp
          (Formula.box a φ)) :=
        (DerivesML.and_right (by simp [hbm]) (by
          refine (Formula.isBasicModal_conjList (l₀.map (Formula.box a))).mpr ?_
          intro θ hθ
          obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hθ
          exact hl₀bm ψ hψ)).imp_trans hboxImp
      refine hΓ.1.2 ((Formula.box a φ).neg :: l₀.map (Formula.box a)) ?_
        (DerivesML.neg_of_imp_both h₁ h₂)
      intro θ hθ
      rcases List.mem_cons.mp hθ with rfl | hmap
      · exact hnegBox
      · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hmap
        exact hl₀ ψ hψ
  obtain ⟨Δ, hsub, hΔ⟩ := exists_isMaxConsML hcons
  refine ⟨Δ, hΔ, fun ψ hbox ↦ hsub (Or.inl hbox), ?_⟩
  exact (hΔ.neg_mem_iff hbm).mp (hsub (Or.inr rfl))

end MaximalConsistentSets

section CanonicalModel

/-- The canonical Kripke model for multi-agent basic modal logic **ML**, whose states are maximal
**ML**-consistent sets of basic modal formulas. -/
@[expose] noncomputable def canonicalModelML (P A : Type u) [Nonempty P] : KripkeModel P A where
  State := {Γ : Set (Formula P A) // IsMaxConsML Γ}
  nonempty :=
    let h := Classical.choose_spec (exists_isMaxConsML (isConsSetML_empty (P := P) (A := A)))
    ⟨⟨_, h.2⟩⟩
  rel a Γ := { Δ | ∀ ψ : Formula P A, Formula.box a ψ ∈ Γ.1 → ψ ∈ Δ.1 }
  val Γ := {p : P | Formula.atom p ∈ Γ.1}

theorem canonicalModelML_def (P A : Type u) [Nonempty P] :
    canonicalModelML P A =
      { State := {Γ : Set (Formula P A) // IsMaxConsML Γ}
        nonempty :=
          let h := Classical.choose_spec (exists_isMaxConsML (isConsSetML_empty (P := P) (A := A)))
          ⟨⟨_, h.2⟩⟩
        rel := fun a Γ ↦ { Δ | ∀ ψ : Formula P A, Formula.box a ψ ∈ Γ.1 → ψ ∈ Δ.1 }
        val := fun Γ ↦ {p : P | Formula.atom p ∈ Γ.1} } := rfl

@[simp, grind =]
theorem canonicalModelML_rel {P A : Type u} [Nonempty P] (a : A)
    (Γ Δ : (canonicalModelML P A).State) :
    Δ ∈ (canonicalModelML P A).rel a Γ ↔ ∀ ψ : Formula P A, Formula.box a ψ ∈ Γ.1 → ψ ∈ Δ.1 :=
  Iff.rfl

@[simp, grind =]
theorem canonicalModelML_val {P A : Type u} [Nonempty P] (Γ : (canonicalModelML P A).State) :
    (canonicalModelML P A).val Γ = {p : P | Formula.atom p ∈ Γ.1} := rfl

/-- Truth lemma for `canonicalModelML`: a basic modal formula $\varphi \in \mathcal{L}^\Box$ is
satisfied at canonical state $\Gamma$ if and only if $\varphi \in \Gamma$. -/
theorem truthLemma_canonicalModelML {P A : Type u} [Nonempty P]
    (Γ : (canonicalModelML P A).State) {φ : Formula P A} (hbm : φ.IsBasicModal) :
    Satisfies (canonicalModelML P A) Γ φ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | atom p => rfl
  | neg ψ ih =>
    have hψ : ψ.IsBasicModal := hbm
    rw [satisfies_neg, ih Γ hψ, (Γ.2.neg_mem_iff hψ).symm]
  | and ψ χ ih₁ ih₂ =>
    simp only [satisfies_and, ih₁ Γ hbm.1, ih₂ Γ hbm.2, Γ.2.and_mem_iff hbm.1 hbm.2]
  | box a ψ ih =>
    have hψ : ψ.IsBasicModal := hbm
    simp only [satisfies_box, canonicalModelML_rel]
    constructor
    · intro hbox
      by_contra hnot
      obtain ⟨Δ, hΔ, hrel, hmiss⟩ := exists_isMaxConsML_box Γ.2 a hψ hnot
      exact hmiss ((ih ⟨Δ, hΔ⟩ hψ).mp (hbox ⟨Δ, hΔ⟩ hrel))
    · intro hmem Δ hrel
      exact (ih Δ hψ).mpr (hrel ψ hmem)
  | rmlBox _ _ => exact False.elim hbm
  | smlBox _ _ => exact False.elim hbm
  | originBox _ _ => exact False.elim hbm

/-- Every **ML**-consistent basic modal formula is satisfiable in a Kripke model. -/
theorem satisfiable_of_consistentML {P A : Type u} {φ : Formula P A} (hcons : ConsistentML φ) :
    Satisfiable φ := by
  let _ : Nonempty P := nonempty_of_formula φ
  obtain ⟨Γ, hsub, hΓ⟩ := exists_isMaxConsML (isConsSetML_singleton hcons)
  refine ⟨canonicalModelML P A, ⟨Γ, hΓ⟩, ?_⟩
  exact (truthLemma_canonicalModelML ⟨Γ, hΓ⟩ hcons.1).mpr (hsub rfl)

/-- On $\mathcal{L}^\Box$, syntactic **ML**-consistency coincides with semantic satisfiability. -/
theorem consistentML_iff_satisfiable {P A : Type u} {φ : Formula P A} (hbm : φ.IsBasicModal) :
    ConsistentML φ ↔ Satisfiable φ := by
  constructor
  · exact satisfiable_of_consistentML
  · rintro ⟨M, s, hsat⟩
    refine ⟨hbm, fun hder ↦ ?_⟩
    exact hder.sound M s hsat

/-- Completeness of **ML**: every valid formula in $\mathcal{L}^\Box$ is derivable in
`DerivesML`. -/
theorem DerivesML.complete {P A : Type u} {φ : Formula P A} (hbm : φ.IsBasicModal)
    (hval : Valid φ) : DerivesML φ := by
  by_contra hnot
  have hcons : ConsistentML φ.neg := by
    refine ⟨hbm, fun hnn ↦ ?_⟩
    exact hnot (.mp (DerivesML.neg_neg_imp hbm) hnn)
  obtain ⟨M, s, hsat⟩ := satisfiable_of_consistentML hcons
  exact hsat (hval M s)

end CanonicalModel

end Papers.arxiv_2511_22390
