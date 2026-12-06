module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09471.Feasibility
public import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum

/-!
# Complete Sequential Addition and Multiplication

This module formalizes domain filtering (`domainFilteredSubset`), complete sequential addition
(`⊕|_{α}^{β}`), ascending-order filtering (`ascOrderFilteredSubset`), and complete sequential
multiplication (`⊗`), together with consistency, well-formedness, and Erratum 1 witnesses.

## Main declarations

- `domainFilteredSubset`, `domainFilteredSubset_perm_isom`, `completeSeqAdd`: domain-filtered
  subset and complete sequential addition with pairwise atom-disjointness repair.
- `literalStep1VoidCond`, `erratum1_singleton_literal_void`, `erratum1_ternary_literal_nonvoid`:
  witnesses for the Step 1 intersection vs. pairwise-disjointness erratum.
- `ascOrderFilteredSubset`, `ascOrderFilteredSubset_not_perm_invariant`, `completeSeqMul`:
  ascending-order filtering (with non-invariance counterexample) and complete sequential
  multiplication.

## Source correspondence

- `sections/4OPs/4_3add.tex` (arXiv:2504.09471v8): `def:OPs.add.min1max2ofTwoTplT`,
  `def:OPs.Add.DomainFilteredSubTwoTplTS`, `def:OPs.Add`.
- `sections/4OPs/4_4multi.tex` (arXiv:2504.09471v8):
  `def:OPs.Multi.CompleteAscOrderFilteredSubTwoTplTS`, `def:Ops.Multi`.

See Formalization Note 1 in `README.md` regarding the pairwise atom-disjointness formulation in
Step 1 (`HasAtomConflict` vs. `literalStep1VoidCond`, with witnesses
`erratum1_singleton_literal_void` and `erratum1_ternary_literal_nonvoid`).
-/

public section

namespace Papers.arxiv_2504_09471

universe u v

section DomainFilterAndAdd

variable {T : Type u} [LinearOrder T]

/-- Domain-filtered subset of a set `S` of length-`n` interval-2-tuple lists under `[α, β]`. -/
noncomputable def domainFilteredSubset (n : ℕ) (α β : T) (S : Set (List (T × T))) :
    Set (List (T × T)) := by
  classical
  exact if 0 < n then
    let candidates := { l ∈ S | l.length = n ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β }
    if (∀ k : Fin n, ∃ l ∈ candidates, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) ∧
       (∀ k : Fin n, ∃ l ∈ candidates, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β)
    then candidates
    else ∅
  else ∅

lemma domainFilteredSubset_mem_iff {n : ℕ} {α β : T} {S : Set (List (T × T))}
    {l : List (T × T)} :
    l ∈ domainFilteredSubset n α β S ↔
      0 < n ∧ l ∈ S ∧ l.length = n ∧ (∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β) ∧
      (∀ k : Fin n, ∃ l' ∈ { l ∈ S | l.length = n ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
        ∃ h : l'.length = n, (l'[k.1]'(h ▸ k.2)).1 = α) ∧
      (∀ k : Fin n, ∃ l' ∈ { l ∈ S | l.length = n ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
        ∃ h : l'.length = n, (l'[k.1]'(h ▸ k.2)).2 = β) := by
  classical
  unfold domainFilteredSubset
  by_cases hn : 0 < n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    dsimp only
    by_cases hc :
        (∀ k : Fin n, ∃ l ∈ { l ∈ S | l.length = n ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
          ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) ∧
        (∀ k : Fin n, ∃ l ∈ { l ∈ S | l.length = n ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
          ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
      simp only [Set.mem_ofPred_eq, hn, true_and]
      exact ⟨fun hl ↦ ⟨hl.1, hl.2.1, hl.2.2, hc.1, hc.2⟩, fun ⟨hS, hlen, hbd, _⟩ ↦ ⟨hS, hlen, hbd⟩⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
      simp only [Set.mem_empty_iff_false, hn, true_and, false_iff, not_and]
      intro hS hlen hbd h1 h2
      exact hc ⟨h1, h2⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    simp only [Set.mem_empty_iff_false, hn, false_and]

lemma domainFilteredSubset_subset (n : ℕ) (α β : T) (S : Set (List (T × T))) :
    domainFilteredSubset n α β S ⊆ S :=
  fun _ hl ↦ (domainFilteredSubset_mem_iff.mp hl).2.1

lemma domainFilteredSubset_length {n : ℕ} {α β : T} {S : Set (List (T × T))}
    {l : List (T × T)} (hl : l ∈ domainFilteredSubset n α β S) : l.length = n :=
  (domainFilteredSubset_mem_iff.mp hl).2.2.1

lemma domainFilteredSubset_ne_nil {n : ℕ} {α β : T} {S : Set (List (T × T))}
    {l : List (T × T)} (hl : l ∈ domainFilteredSubset n α β S) : l ≠ [] :=
  List.ne_nil_of_length_pos
    ((domainFilteredSubset_mem_iff.mp hl).2.2.1 ▸ (domainFilteredSubset_mem_iff.mp hl).1)

/-- Every list in `domainFilteredSubset` lies inside `[α, β]` and attains both boundary values
at every coordinate `k : Fin n`. -/
theorem domainFilteredSubset_bounds_and_witnesses {n : ℕ} {α β : T} {S : Set (List (T × T))}
    (hne : (domainFilteredSubset n α β S).Nonempty) :
    0 < n ∧
      (∀ l ∈ domainFilteredSubset n α β S, ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β) ∧
      (∀ k : Fin n, ∃ l ∈ domainFilteredSubset n α β S,
        ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) ∧
      (∀ k : Fin n, ∃ l ∈ domainFilteredSubset n α β S,
        ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β) := by
  obtain ⟨l₀, hl₀⟩ := hne
  have hmem := domainFilteredSubset_mem_iff.mp hl₀
  refine ⟨hmem.1, fun _ hl ↦ (domainFilteredSubset_mem_iff.mp hl).2.2.2.1, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨l', hl', hlen, heq⟩ := hmem.2.2.2.2.1 k
    exact ⟨l', domainFilteredSubset_mem_iff.mpr
      ⟨hmem.1, hl'.1, hl'.2.1, hl'.2.2, hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩, hlen, heq⟩
  · obtain ⟨l', hl', hlen, heq⟩ := hmem.2.2.2.2.2 k
    exact ⟨l', domainFilteredSubset_mem_iff.mpr
      ⟨hmem.1, hl'.1, hl'.2.1, hl'.2.2, hmem.2.2.2.2.1, hmem.2.2.2.2.2⟩, hlen, heq⟩


/-- Permutation isomorphism invariance of `domainFilteredSubset`. -/
theorem domainFilteredSubset_perm_isom {n : ℕ} (α β : T) (σ : Equiv.Perm (Fin n))
    (S : Set (List (T × T))) :
    domainFilteredSubset n α β (permuteList σ '' S) =
      permuteList σ '' domainFilteredSubset n α β S := by
  classical
  by_cases hn : 0 < n
  · let C₁ := { l ∈ S | l.length = n ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β }
    let C₂ := { l ∈ permuteList σ '' S | l.length = n ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β }
    have hC : C₂ = permuteList σ '' C₁ := by
      ext l
      constructor
      · rintro ⟨⟨l₁, hl₁, rfl⟩, hlen, hbd⟩
        refine ⟨l₁, ⟨hl₁, by simpa using hlen, fun p hp ↦ hbd p ?_⟩, rfl⟩
        exact (permuteList_mem_iff σ l₁ p).mpr hp
      · rintro ⟨l₁, ⟨hl₁, hlen, hbd⟩, rfl⟩
        refine ⟨⟨l₁, hl₁, rfl⟩, by simp [hlen], fun p hp ↦ hbd p ?_⟩
        exact (permuteList_mem_iff σ l₁ p).mp hp
    have hleft :
        (∀ k : Fin n, ∃ l ∈ C₁, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) ↔
          (∀ k : Fin n, ∃ l ∈ C₂, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) := by
      rw [hC]
      constructor
      · intro H k
        obtain ⟨l₁, hl₁, hlen, heq⟩ := H (σ.symm k)
        refine ⟨permuteList σ l₁, ⟨l₁, hl₁, rfl⟩, by simp [hlen], ?_⟩
        rw [permuteList_getElem σ hlen k]
        exact heq
      · intro H k
        obtain ⟨_, ⟨l₁, hl₁, rfl⟩, hlen, heq⟩ := H (σ k)
        have hlen₁ : l₁.length = n := by simpa using hlen
        refine ⟨l₁, hl₁, hlen₁, ?_⟩
        rw [permuteList_getElem σ hlen₁ (σ k)] at heq
        simpa using heq
    have hright :
        (∀ k : Fin n, ∃ l ∈ C₁, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β) ↔
          (∀ k : Fin n, ∃ l ∈ C₂, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β) := by
      rw [hC]
      constructor
      · intro H k
        obtain ⟨l₁, hl₁, hlen, heq⟩ := H (σ.symm k)
        refine ⟨permuteList σ l₁, ⟨l₁, hl₁, rfl⟩, by simp [hlen], ?_⟩
        rw [permuteList_getElem σ hlen k]
        exact heq
      · intro H k
        obtain ⟨_, ⟨l₁, hl₁, rfl⟩, hlen, heq⟩ := H (σ k)
        have hlen₁ : l₁.length = n := by simpa using hlen
        refine ⟨l₁, hl₁, hlen₁, ?_⟩
        rw [permuteList_getElem σ hlen₁ (σ k)] at heq
        simpa using heq
    unfold domainFilteredSubset
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    by_cases hc :
        (∀ k : Fin n, ∃ l ∈ C₁, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) ∧
          (∀ k : Fin n, ∃ l ∈ C₁, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β)
    · have hc₂ :
          (∀ k : Fin n, ∃ l ∈ C₂, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) ∧
            (∀ k : Fin n, ∃ l ∈ C₂, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β) :=
        ⟨hleft.mp hc.1, hright.mp hc.2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), ite_eq_left_iff.mpr (fun h ↦ absurd hc₂ h)]
      exact hC
    · have hc₂ :
          ¬ ((∀ k : Fin n, ∃ l ∈ C₂, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).1 = α) ∧
              (∀ k : Fin n, ∃ l ∈ C₂, ∃ h : l.length = n, (l[k.1]'(h ▸ k.2)).2 = β)) := by
        intro h
        exact hc ⟨hleft.mpr h.1, hright.mpr h.2⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hc₂), Set.image_empty]
  · simp [domainFilteredSubset, hn]

/-- Complete sequential addition `⊕|_{α}^{β}` of a finite `OIE` family `oies` under index order
`π` and domain-filtering 2-tuple `(α, β)`. Returns `OIE.oieVoid` if `n = 0`, if any two operands
share an atom, if any operand is `oieVoid`, if `feasibleTuples` is empty, or if
`domainFilteredSubset` is empty. -/
noncomputable def completeSeqAdd {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T) : OIE T A := by
  classical
  exact if 0 < n then
    if HasAtomConflict oies ∨ HasVoidOperand oies then
      OIE.oieVoid
    else
      let feasible := feasibleTuples oies infeas π
      let filtered := domainFilteredSubset n α β feasible
      if feasible = ∅ ∨ filtered = ∅ then
        OIE.oieVoid
      else
        OIE.mk
          (List.ofFn (fun k : Fin n ↦ oies (π k)))
          filtered
          { p | ∃ l ∈ filtered, ∃ hl : l ≠ [], bound2tuple l hl = p }
          (⋃ i : Fin n, (oies (π i)).atoms)
  else OIE.oieVoid

@[simp] lemma completeSeqAdd_zero {A : Type v} (oies : Fin 0 → OIE T A)
    (infeas : Set (Fin 0 → T × T)) (π : IdxTuple 0) (α β : T) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid := by
  classical
  simp [completeSeqAdd]

lemma completeSeqAdd_eq_mk {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (hn : 0 < n) (h1 : ¬ (HasAtomConflict oies ∨ HasVoidOperand oies))
    (h2 : ¬ (feasibleTuples oies infeas π = ∅ ∨
      domainFilteredSubset n α β (feasibleTuples oies infeas π) = ∅)) :
    completeSeqAdd oies infeas π α β =
      OIE.mk
        (List.ofFn (fun k : Fin n ↦ oies (π k)))
        (domainFilteredSubset n α β (feasibleTuples oies infeas π))
        { p | ∃ l ∈ domainFilteredSubset n α β (feasibleTuples oies infeas π),
          ∃ hl : l ≠ [], bound2tuple l hl = p }
        (⋃ i : Fin n, (oies (π i)).atoms) := by
  classical
  unfold completeSeqAdd
  simp [hn, h1, h2]

lemma completeSeqAdd_eq_void_of_conflict {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (hc : HasAtomConflict oies) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid := by
  classical
  unfold completeSeqAdd
  by_cases hn : 0 < n <;> simp [hn, hc]

lemma completeSeqAdd_eq_void_of_void_mem {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (hv : HasVoidOperand oies) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid := by
  classical
  unfold completeSeqAdd
  by_cases hn : 0 < n <;> simp [hn, hv]

lemma completeSeqAdd_eq_void_of_empty {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (h2 : feasibleTuples oies infeas π = ∅ ∨
      domainFilteredSubset n α β (feasibleTuples oies infeas π) = ∅) :
    completeSeqAdd oies infeas π α β = OIE.oieVoid := by
  classical
  unfold completeSeqAdd
  by_cases hn : 0 < n <;> simp [hn, h2]

/-- The result of `completeSeqAdd` always satisfies interval consistency. -/
theorem completeSeqAdd_consistent {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T) :
    HasIntervalConsistency (completeSeqAdd oies infeas π α β) := by
  classical
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · have hvoid : completeSeqAdd oies infeas π α β = OIE.oieVoid := by
        unfold completeSeqAdd; simp [hn, h1]
      rw [hvoid]
      exact oieVoid_consistent
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          domainFilteredSubset n α β (feasibleTuples oies infeas π) = ∅
      · have hvoid : completeSeqAdd oies infeas π α β = OIE.oieVoid := by
          unfold completeSeqAdd; simp [hn, h1, h2]
        rw [hvoid]
        exact oieVoid_consistent
      · rw [completeSeqAdd_eq_mk oies infeas π α β hn h1 h2, hasIntervalConsistency_def]; rfl
  · have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simpa using oieVoid_consistent

/-- The result of `completeSeqAdd` is well-formed whenever every operand has strict intervals. -/
theorem completeSeqAdd_wellFormed {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (α β : T)
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2) :
    IsWellFormedOIE (completeSeqAdd oies infeas π α β) := by
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · classical
      have hvoid : completeSeqAdd oies infeas π α β = OIE.oieVoid := by
        unfold completeSeqAdd; simp [hn, h1]
      rw [hvoid]
      exact oieVoid_wellFormed
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          domainFilteredSubset n α β (feasibleTuples oies infeas π) = ∅
      · classical
        have hvoid : completeSeqAdd oies infeas π α β = OIE.oieVoid := by
          unfold completeSeqAdd; simp [hn, h1, h2]
        rw [hvoid]
        exact oieVoid_wellFormed
      · rw [completeSeqAdd_eq_mk oies infeas π α β hn h1 h2]
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro l hl
          have hne : l ≠ [] := domainFilteredSubset_ne_nil hl
          refine ⟨hne, fun p hp ↦ ?_⟩
          have hcp := feasibleTuples_subset oies infeas π (domainFilteredSubset_subset n α β _ hl)
          rw [natIsoCP_mem_iff] at hcp
          obtain ⟨_, hlen, hmem⟩ := hcp
          rw [List.mem_iff_getElem] at hp
          obtain ⟨k, hk, rfl⟩ := hp
          exact hvalid (π ⟨k, hlen ▸ hk⟩) _ (hmem ⟨k, hlen ▸ hk⟩)
        · intro hc
          have : n = 0 := by simpa using congrArg List.length hc
          omega
        · intro _ l hl
          simpa using domainFilteredSubset_length hl
  · have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simpa using oieVoid_wellFormed

/-- Non-void results of `completeSeqAdd` have positive component count and nonempty `details`,
`intervals`, and `atoms` (provided every operand has nonempty `atoms`). -/
theorem completeSeqAdd_nonvoid_sizes {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    {infeas : Set (Fin n → T × T)} {π : IdxTuple n} {α β : T}
    (hne : completeSeqAdd oies infeas π α β ≠ OIE.oieVoid)
    (hat : ∀ i : Fin n, (oies i).atoms.Nonempty) :
    0 < (completeSeqAdd oies infeas π α β).components.length ∧
      (completeSeqAdd oies infeas π α β).details.Nonempty ∧
      (completeSeqAdd oies infeas π α β).intervals.Nonempty ∧
      (completeSeqAdd oies infeas π α β).atoms.Nonempty := by
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · exfalso
      apply hne
      classical
      unfold completeSeqAdd
      simp [hn, h1]
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          domainFilteredSubset n α β (feasibleTuples oies infeas π) = ∅
      · exfalso
        apply hne
        classical
        unfold completeSeqAdd
        simp [hn, h1, h2]
      · rw [completeSeqAdd_eq_mk oies infeas π α β hn h1 h2]
        have hflt_ne :
            (domainFilteredSubset n α β (feasibleTuples oies infeas π)).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro heq
          exact h2 (Or.inr heq)
        obtain ⟨l₀, hl₀⟩ := hflt_ne
        have hl₀_ne : l₀ ≠ [] := domainFilteredSubset_ne_nil hl₀
        obtain ⟨a₀, ha₀⟩ := hat (π ⟨0, hn⟩)
        refine ⟨by simpa using hn, ⟨l₀, hl₀⟩, ⟨bound2tuple l₀ hl₀_ne, l₀, hl₀, hl₀_ne, rfl⟩,
          ⟨a₀, Set.mem_iUnion.mpr ⟨⟨0, hn⟩, ha₀⟩⟩⟩
  · exfalso
    apply hne
    have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simp

/-- Literal Step 1 condition `(⋂ i, (oies i).atoms).Nonempty ∨ HasVoidOperand oies` from the
source definition of `completeSeqAdd` / `completeSeqMul`, recorded for erratum witnesses. -/
def literalStep1VoidCond {A : Type v} {n : ℕ} (oies : Fin n → OIE T A) : Prop :=
  (⋂ i : Fin n, (oies i).atoms).Nonempty ∨ HasVoidOperand oies

private lemma oieDrA_atoms_eq : (oieDrA : OIE ℝ String).atoms = {"Dr_A"} := rfl

private lemma oieDrB_atoms_eq : (oieDrB : OIE ℝ String).atoms = {"Dr_B"} := rfl

private lemma oieDrA_ne_void : (oieDrA : OIE ℝ String) ≠ OIE.oieVoid := by
  intro h
  have ha : ("Dr_A" : String) ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
    rw [← h, oieDrA_atoms_eq]
    exact Set.mem_singleton _
  simp at ha

private lemma oieDrB_ne_void : (oieDrB : OIE ℝ String) ≠ OIE.oieVoid := by
  intro h
  have ha : ("Dr_B" : String) ∈ (OIE.oieVoid : OIE ℝ String).atoms := by
    rw [← h, oieDrB_atoms_eq]
    exact Set.mem_singleton _
  simp at ha

/-- Erratum 1 (singleton collapse): for `n = 1`, the literal `⋂` condition triggers on every
non-void atomic `OIE` with nonempty `atoms`, such as `oieDrA`. -/
theorem erratum1_singleton_literal_void :
    literalStep1VoidCond (n := 1) (fun _ ↦ oieDrA) ∧
      ¬ HasAtomConflict (fun _ : Fin 1 ↦ oieDrA) := by
  constructor
  · left
    refine ⟨"Dr_A", Set.mem_iInter.mpr fun _ ↦ ?_⟩
    rw [oieDrA_atoms_eq]
    exact Set.mem_singleton _
  · intro h
    rw [hasAtomConflict_iff] at h
    obtain ⟨i, j, hij, _⟩ := h
    exact hij (Subsingleton.elim i j)

/-- Erratum 1 (ternary repeated operand): for `n = 3`, the family `(oieDrA, oieDrA, oieDrB)`
repeats the non-void atomic event `oieDrA`, yet `⋂ i, (oies i).atoms = ∅` so `literalStep1VoidCond`
is false while `HasAtomConflict` detects the repetition. -/
theorem erratum1_ternary_literal_nonvoid :
    ¬ literalStep1VoidCond ![oieDrA, oieDrA, oieDrB] ∧
      HasAtomConflict ![oieDrA, oieDrA, oieDrB] := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨k, hk⟩)
    · rw [Set.mem_iInter] at ha
      have ha0 : a ∈ (oieDrA : OIE ℝ String).atoms := ha 0
      have ha2 : a ∈ (oieDrB : OIE ℝ String).atoms := ha 2
      rw [oieDrA_atoms_eq, Set.mem_singleton_iff] at ha0
      rw [oieDrB_atoms_eq, Set.mem_singleton_iff] at ha2
      exact absurd (ha0.symm.trans ha2) (by decide)
    · fin_cases k
      · exact oieDrA_ne_void hk
      · exact oieDrA_ne_void hk
      · exact oieDrB_ne_void hk
  · rw [hasAtomConflict_iff]
    refine ⟨0, 1, by decide, ?_⟩
    rw [Set.not_disjoint_iff]
    refine ⟨"Dr_A", ?_, ?_⟩
    · rw [Matrix.cons_val_zero, oieDrA_atoms_eq]; exact Set.mem_singleton _
    · rw [Matrix.cons_val_one, Matrix.cons_val_zero, oieDrA_atoms_eq]; exact Set.mem_singleton _

end DomainFilterAndAdd

section AscOrderFilterAndMul

variable {T : Type u} [LinearOrder T]

/-- Ascending-order filtered subset of a set `S` of 2-tuple lists: keeps nonempty lists whose
consecutive pairs satisfy `p.2 ≤ q.1`. -/
@[expose] def ascOrderFilteredSubset (S : Set (List (T × T))) : Set (List (T × T)) :=
  { l ∈ S | l ≠ [] ∧ l.Pairwise (fun p q ↦ p.2 ≤ q.1) }

lemma ascOrderFilteredSubset_subset (S : Set (List (T × T))) :
    ascOrderFilteredSubset S ⊆ S :=
  fun _ hl ↦ hl.1

lemma ascOrderFilteredSubset_ne_nil {S : Set (List (T × T))} {l : List (T × T)}
    (hl : l ∈ ascOrderFilteredSubset S) : l ≠ [] :=
  hl.2.1

/-- Identity permutation preserves `ascOrderFilteredSubset` (`S₁ = S₂` case). -/
theorem ascOrderFilteredSubset_one_perm {n : ℕ} (S : Set (List (T × T))) :
    ascOrderFilteredSubset (permuteList (1 : Equiv.Perm (Fin n)) '' S) =
      permuteList (1 : Equiv.Perm (Fin n)) '' ascOrderFilteredSubset S := by
  simp

/-- Counterexample showing `ascOrderFilteredSubset` need not satisfy permutation isomorphism
invariance for non-identity permutations. -/
theorem ascOrderFilteredSubset_not_perm_invariant :
    ∃ (σ : Equiv.Perm (Fin 2)) (S : Set (List (ℝ × ℝ))),
      ascOrderFilteredSubset (permuteList σ '' S) ≠
        permuteList σ '' ascOrderFilteredSubset S := by
  let l₀ : List (ℝ × ℝ) := [(0, 1), (2, 3)]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨σ, {l₀}, ?_⟩
  have hl₀_in : l₀ ∈ ascOrderFilteredSubset ({l₀} : Set (List (ℝ × ℝ))) := by
    refine ⟨rfl, List.cons_ne_nil _ _, ?_⟩
    simp only [l₀, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    norm_num
  have hmem_rhs : permuteList σ l₀ ∈ permuteList σ '' ascOrderFilteredSubset ({l₀} : Set _) :=
    ⟨l₀, hl₀_in, rfl⟩
  have hnot_lhs : permuteList σ l₀ ∉ ascOrderFilteredSubset (permuteList σ '' ({l₀} : Set _)) := by
    intro ⟨_, _, hpw⟩
    have hlen : l₀.length = 2 := rfl
    have hpw' : List.Pairwise (fun p q : ℝ × ℝ ↦ p.2 ≤ q.1) [(2, 3), (0, 1)] := by
      convert hpw using 1
      rw [permuteList_of_length σ hlen]
      apply List.ext_getElem <;> simp [l₀, σ]
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      and_true] at hpw'
    norm_num at hpw'
  intro heq
  exact hnot_lhs (heq ▸ hmem_rhs)

/-- Complete sequential multiplication `⊗` of a finite `OIE` family `oies` under index order
`π`. Returns `OIE.oieVoid` if `n = 0`, if any two operands share an atom, if any operand is
`oieVoid`, if `feasibleTuples` is empty, or if `ascOrderFilteredSubset` is empty. -/
noncomputable def completeSeqMul {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) : OIE T A := by
  classical
  exact if 0 < n then
    if HasAtomConflict oies ∨ HasVoidOperand oies then
      OIE.oieVoid
    else
      let feasible := feasibleTuples oies infeas π
      let filtered := ascOrderFilteredSubset feasible
      if feasible = ∅ ∨ filtered = ∅ then
        OIE.oieVoid
      else
        OIE.mk
          (List.ofFn (fun k : Fin n ↦ oies (π k)))
          filtered
          { p | ∃ l ∈ filtered, ∃ hl : l ≠ [], bound2tuple l hl = p }
          (⋃ i : Fin n, (oies (π i)).atoms)
  else OIE.oieVoid

@[simp] lemma completeSeqMul_zero {A : Type v} (oies : Fin 0 → OIE T A)
    (infeas : Set (Fin 0 → T × T)) (π : IdxTuple 0) :
    completeSeqMul oies infeas π = OIE.oieVoid := by
  classical
  simp [completeSeqMul]

lemma completeSeqMul_eq_mk {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    (hn : 0 < n) (h1 : ¬ (HasAtomConflict oies ∨ HasVoidOperand oies))
    (h2 : ¬ (feasibleTuples oies infeas π = ∅ ∨
      ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅)) :
    completeSeqMul oies infeas π =
      OIE.mk
        (List.ofFn (fun k : Fin n ↦ oies (π k)))
        (ascOrderFilteredSubset (feasibleTuples oies infeas π))
        { p | ∃ l ∈ ascOrderFilteredSubset (feasibleTuples oies infeas π),
          ∃ hl : l ≠ [], bound2tuple l hl = p }
        (⋃ i : Fin n, (oies (π i)).atoms) := by
  classical
  unfold completeSeqMul
  simp [hn, h1, h2]

lemma completeSeqMul_eq_void_of_conflict {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (hc : HasAtomConflict oies) :
    completeSeqMul oies infeas π = OIE.oieVoid := by
  classical
  unfold completeSeqMul
  by_cases hn : 0 < n <;> simp [hn, hc]

lemma completeSeqMul_eq_void_of_void_mem {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) (hv : HasVoidOperand oies) :
    completeSeqMul oies infeas π = OIE.oieVoid := by
  classical
  unfold completeSeqMul
  by_cases hn : 0 < n <;> simp [hn, hv]

lemma completeSeqMul_eq_void_of_empty {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    (h2 : feasibleTuples oies infeas π = ∅ ∨
      ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅) :
    completeSeqMul oies infeas π = OIE.oieVoid := by
  classical
  unfold completeSeqMul
  by_cases hn : 0 < n <;> simp [hn, h2]

/-- The result of `completeSeqMul` always satisfies interval consistency. -/
theorem completeSeqMul_consistent {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n) :
    HasIntervalConsistency (completeSeqMul oies infeas π) := by
  classical
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · have hvoid : completeSeqMul oies infeas π = OIE.oieVoid := by
        unfold completeSeqMul; simp [hn, h1]
      rw [hvoid]
      exact oieVoid_consistent
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅
      · have hvoid : completeSeqMul oies infeas π = OIE.oieVoid := by
          unfold completeSeqMul; simp [hn, h1, h2]
        rw [hvoid]
        exact oieVoid_consistent
      · rw [completeSeqMul_eq_mk oies infeas π hn h1 h2, hasIntervalConsistency_def]; rfl
  · have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simpa using oieVoid_consistent

/-- The result of `completeSeqMul` is well-formed whenever every operand has strict intervals. -/
theorem completeSeqMul_wellFormed {A : Type v} {n : ℕ} (oies : Fin n → OIE T A)
    (infeas : Set (Fin n → T × T)) (π : IdxTuple n)
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2) :
    IsWellFormedOIE (completeSeqMul oies infeas π) := by
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · classical
      have hvoid : completeSeqMul oies infeas π = OIE.oieVoid := by
        unfold completeSeqMul; simp [hn, h1]
      rw [hvoid]
      exact oieVoid_wellFormed
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅
      · classical
        have hvoid : completeSeqMul oies infeas π = OIE.oieVoid := by
          unfold completeSeqMul; simp [hn, h1, h2]
        rw [hvoid]
        exact oieVoid_wellFormed
      · rw [completeSeqMul_eq_mk oies infeas π hn h1 h2]
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro l hl
          refine ⟨ascOrderFilteredSubset_ne_nil hl, fun p hp ↦ ?_⟩
          have hcp := feasibleTuples_subset oies infeas π (ascOrderFilteredSubset_subset _ hl)
          rw [natIsoCP_mem_iff] at hcp
          obtain ⟨_, hlen, hmem⟩ := hcp
          rw [List.mem_iff_getElem] at hp
          obtain ⟨k, hk, rfl⟩ := hp
          exact hvalid (π ⟨k, hlen ▸ hk⟩) _ (hmem ⟨k, hlen ▸ hk⟩)
        · intro hc
          have : n = 0 := by simpa using congrArg List.length hc
          omega
        · intro _ l hl
          simpa using feasibleTuples_length (ascOrderFilteredSubset_subset _ hl)
  · have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simpa using oieVoid_wellFormed

/-- Non-void results of `completeSeqMul` have positive component count and nonempty `details`,
`intervals`, and `atoms` (provided every operand has nonempty `atoms`). -/
theorem completeSeqMul_nonvoid_sizes {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    {infeas : Set (Fin n → T × T)} {π : IdxTuple n}
    (hne : completeSeqMul oies infeas π ≠ OIE.oieVoid)
    (hat : ∀ i : Fin n, (oies i).atoms.Nonempty) :
    0 < (completeSeqMul oies infeas π).components.length ∧
      (completeSeqMul oies infeas π).details.Nonempty ∧
      (completeSeqMul oies infeas π).intervals.Nonempty ∧
      (completeSeqMul oies infeas π).atoms.Nonempty := by
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · exfalso
      apply hne
      classical
      unfold completeSeqMul; simp [hn, h1]
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅
      · exfalso
        apply hne
        classical
        unfold completeSeqMul; simp [hn, h1, h2]
      · rw [completeSeqMul_eq_mk oies infeas π hn h1 h2]
        have hflt_ne :
            (ascOrderFilteredSubset (feasibleTuples oies infeas π)).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro heq
          exact h2 (Or.inr heq)
        obtain ⟨l₀, hl₀⟩ := hflt_ne
        have hl₀_ne : l₀ ≠ [] := ascOrderFilteredSubset_ne_nil hl₀
        obtain ⟨a₀, ha₀⟩ := hat (π ⟨0, hn⟩)
        refine ⟨by simpa using hn, ⟨l₀, hl₀⟩, ⟨bound2tuple l₀ hl₀_ne, l₀, hl₀, hl₀_ne, rfl⟩,
          ⟨a₀, Set.mem_iUnion.mpr ⟨⟨0, hn⟩, ha₀⟩⟩⟩
  · exfalso
    apply hne
    have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simp

/-- Every interval list in the `details` of a `completeSeqMul` result has strictly increasing
ending timestamps when all operands satisfy `p.1 < p.2`. -/
theorem completeSeqMul_strictMono_snd {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    {infeas : Set (Fin n → T × T)} {π : IdxTuple n}
    (hvalid : ∀ i : Fin n, ∀ p ∈ (oies i).intervals, p.1 < p.2)
    {l : List (T × T)} (hl : l ∈ (completeSeqMul oies infeas π).details) :
    StrictMono (fun i : Fin l.length ↦ (l.get i).2) := by
  by_cases hn : 0 < n
  · by_cases h1 : HasAtomConflict oies ∨ HasVoidOperand oies
    · classical
      have hvoid : completeSeqMul oies infeas π = OIE.oieVoid := by
        unfold completeSeqMul; simp [hn, h1]
      rw [hvoid] at hl
      simp at hl
    · by_cases h2 : feasibleTuples oies infeas π = ∅ ∨
          ascOrderFilteredSubset (feasibleTuples oies infeas π) = ∅
      · classical
        have hvoid : completeSeqMul oies infeas π = OIE.oieVoid := by
          unfold completeSeqMul; simp [hn, h1, h2]
        rw [hvoid] at hl
        simp at hl
      · rw [completeSeqMul_eq_mk oies infeas π hn h1 h2] at hl
        intro i j hij
        have hpw : l.Pairwise (fun p q ↦ p.2 ≤ q.1) := hl.2.2
        have hle : (l.get i).2 ≤ (l.get j).1 := hpw.rel_get_of_lt hij
        have hcp := feasibleTuples_subset oies infeas π hl.1
        rw [natIsoCP_mem_iff] at hcp
        obtain ⟨_, hlen, hmem⟩ := hcp
        have hlt : (l.get j).1 < (l.get j).2 := by
          have hj := hmem ⟨j.1, hlen ▸ j.2⟩
          simpa using hvalid (π ⟨j.1, hlen ▸ j.2⟩) _ hj
        exact lt_of_le_of_lt hle hlt
  · have h0 : n = 0 := Nat.le_zero.mp (not_lt.mp hn)
    subst h0
    simp at hl

end AscOrderFilterAndMul

end Papers.arxiv_2504_09471
