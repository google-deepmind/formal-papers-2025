module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreu Ballus Santacana, "An Incremental
   Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete Spaces",
   arXiv:2506.00615 (v2), https://arxiv.org/abs/2506.00615v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2506_00615.DialogueNerve

import Mathlib.Tactic.FinCases

/-!
# Incremental Nerve Update Algorithm, Consistency Queries, and Worked Example

This module formalizes Sections 5 and 6 (and Theorem 4 of Appendix A.1, the reference algorithms
of Appendix A.2, and the negative nerve worked example of Appendix A.3) of Andreu Ballús Santacana,
*"An Incremental Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete
Spaces"* (`arXiv:2506.00615v2`).

## Main declarations

* `Papers.arxiv_2506_00615.embedSimplex`, `Papers.arxiv_2506_00615.extendSimplex`,
  `Papers.arxiv_2506_00615.restrictSimplex`: simplex embedding and extension operations linking
  index subsets of $\{1, \ldots, n\}$ (`Fin n`) and $\{1, \ldots, n + 1\}$ (`Fin (n + 1)`).
* `Papers.arxiv_2506_00615.incrementalNerveOld`,
  `Papers.arxiv_2506_00615.incrementalNerveExt`,
  `Papers.arxiv_2506_00615.incrementalNerveUpdate`: literal specification of the incremental
  nerve update $\mathcal{N}' = \mathcal{N} \cup \mathcal{N}_{\mathrm{ext}} \cup \{\{n + 1\}\}$.
* `Papers.arxiv_2506_00615.dialogueNerve_snoc_eq_old_union_ext`,
  `Papers.arxiv_2506_00615.incrementalNerveUpdate_eq_dialogueNerve`,
  `Papers.arxiv_2506_00615.incrementalNerveUpdate_eq_dialogueNerve_iff`,
  `Papers.arxiv_2506_00615.incrementalNerveUpdate_ne_dialogueNerve_contradiction`:
  unconditional correctness without the singleton clause, repaired correctness under
  $S_{n+1} \neq \emptyset$, exact iff characterization, and concrete counterexample when adding a
  contradictory utterance $p \land \neg p$.
* `Papers.arxiv_2506_00615.isConsistent_utteranceSet_iff_mem_dialogueNerve`,
  `Papers.arxiv_2506_00615.not_isConsistent_utteranceSet_iff_mem_negativeNerve`,
  `Papers.arxiv_2506_00615.entails_utteranceSet_iff_simplexInter_subset`: soundness and
  completeness of nerve-based consistency and entailment queries.
* `Papers.arxiv_2506_00615.card_dialogueNerve_le`,
  `Papers.arxiv_2506_00615.card_dialogueNerve_eq_two_pow_iff`,
  `Papers.arxiv_2506_00615.card_incrementalNerveExt_le`,
  `Papers.arxiv_2506_00615.card_dialogueNerve_snoc_le`: simplex-count and update growth bounds.
* `Papers.arxiv_2506_00615.exampleAtlas`, `Papers.arxiv_2506_00615.exampleUtterances`,
  `Papers.arxiv_2506_00615.exampleFamily`,
  `Papers.arxiv_2506_00615.dialogueNerve_exampleFamily1`,
  `Papers.arxiv_2506_00615.dialogueNerve_exampleFamily2`,
  `Papers.arxiv_2506_00615.dialogueNerve_exampleFamily`,
  `Papers.arxiv_2506_00615.incrementalNerveUpdate_exampleFamily1`,
  `Papers.arxiv_2506_00615.incrementalNerveUpdate_exampleFamily2`,
  `Papers.arxiv_2506_00615.negativeNerve_exampleFamily`,
  `Papers.arxiv_2506_00615.not_isLowerSet_negativeNerve_exampleFamily`,
  `Papers.arxiv_2506_00615.isMinimalNonFace_exampleFamily_iff`: full verification of the worked
  three-utterance dialogue example on $X = \{1, 2, 3\}$ and errata witnesses.

## Source correspondence

* Section 5.2 (`\label{sec5}`, Algorithm 1) and Appendix A.2:
  `incrementalNerveOld`, `incrementalNerveExt`, `incrementalNerveUpdate`.
* Section 5.3 (Theorem 2) and Appendix A.1 (`\label{secA1}`, Theorem 4):
  `dialogueNerve_snoc_eq_old_union_ext`, `incrementalNerveUpdate_eq_dialogueNerve`,
  `incrementalNerveUpdate_eq_dialogueNerve_iff`,
  `incrementalNerveUpdate_ne_dialogueNerve_contradiction`.
* Section 5.4: `isConsistent_utteranceSet_iff_mem_dialogueNerve`,
  `not_isConsistent_utteranceSet_iff_mem_negativeNerve`,
  `entails_utteranceSet_iff_simplexInter_subset`.
* Section 5.5 and Section 6.5: `card_dialogueNerve_le`, `card_dialogueNerve_fin_le`,
  `card_dialogueNerve_eq_two_pow_iff`, `card_incrementalNerveExt_le`,
  `card_dialogueNerve_snoc_le`.
* Section 6 and Appendix A.2–A.3: `exampleValuation`, `exampleAtlas`,
  `exampleUtterances`, `exampleFamily`, `dialogueNerve_exampleFamily1`,
  `dialogueNerve_exampleFamily2`, `dialogueNerve_exampleFamily`,
  `incrementalNerveUpdate_exampleFamily1`, `incrementalNerveUpdate_exampleFamily2`,
  `negativeNerve_exampleFamily`, `not_isLowerSet_negativeNerve_exampleFamily`,
  `exists_nonminimal_mem_negativeNerve_exampleFamily`, `isMinimalNonFace_exampleFamily_iff`,
  `example_inconsistent_first_third`, `example_entails_first_second_and`.

## Formalization Notes

1. Algorithm 1 line 9 (`JoLLI.tex:191`) and Theorem 2 / Appendix A.1 Theorem 4
   (`JoLLI.tex:198-200`, `438-440`) unconditionally adjoin $\{\{n + 1\}\}$ without stating
   $S_{n+1} \neq \emptyset$ in the theorem hypotheses (invoked only in the proof at
   `JoLLI.tex:207`); see `incrementalNerveUpdate_ne_dialogueNerve_contradiction` (counterexample),
   `incrementalNerveUpdate_eq_dialogueNerve` (sharp hypothesis repair), and
   `dialogueNerve_snoc_eq_old_union_ext` (unconditional repair omitting the singleton clause).
2. Definition 2 (`JoLLI.tex:135-142`) describes $\mathcal{N}^{-}(\mathcal{S})$ in prose as a
   "simplicial complex" cataloging "all minimal inconsistent groups"; see
   `not_isLowerSet_negativeNerve_exampleFamily`,
   `exists_nonminimal_mem_negativeNerve_exampleFamily`, and `isMinimalNonFace_exampleFamily_iff`.
   Full details are recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_00615

/-! ### Simplex Embeddings and the Incremental Nerve Update Algorithm -/

section Incremental

variable {X : Type*} {n : ℕ}

/-- Embeds an index simplex $\sigma \subseteq \{1, \ldots, n\}$ (`Fin n`) into
$\{1, \ldots, n + 1\}$ (`Fin (n + 1)`) via `Fin.castSucc`. -/
def embedSimplex (σ : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  σ.map Fin.castSuccEmb

theorem embedSimplex_def (σ : Finset (Fin n)) :
    embedSimplex σ = σ.map Fin.castSuccEmb := by
  rfl

@[simp]
theorem mem_embedSimplex_iff {σ : Finset (Fin n)} {j : Fin (n + 1)} :
    j ∈ embedSimplex σ ↔ ∃ i ∈ σ, i.castSucc = j := by
  simp [embedSimplex]

theorem castSucc_mem_embedSimplex_iff {σ : Finset (Fin n)} {i : Fin n} :
    i.castSucc ∈ embedSimplex σ ↔ i ∈ σ := by
  simp [embedSimplex]

theorem last_not_mem_embedSimplex (σ : Finset (Fin n)) :
    Fin.last n ∉ embedSimplex σ := by
  simp [embedSimplex, Fin.castSucc_ne_last]

@[simp]
theorem embedSimplex_empty :
    embedSimplex (∅ : Finset (Fin n)) = ∅ := by
  simp [embedSimplex]

theorem embedSimplex_injective :
    Function.Injective (embedSimplex : Finset (Fin n) → Finset (Fin (n + 1))) := by
  intro σ τ h
  ext i
  rw [← castSucc_mem_embedSimplex_iff, h, castSucc_mem_embedSimplex_iff]

/-- Extends an index simplex $\sigma \subseteq \{1, \ldots, n\}$ (`Fin n`) by adjoining the new
index $n + 1$ (`Fin.last n`). -/
def extendSimplex (σ : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (embedSimplex σ)

theorem extendSimplex_def (σ : Finset (Fin n)) :
    extendSimplex σ = insert (Fin.last n) (embedSimplex σ) := by
  rfl

@[simp]
theorem last_mem_extendSimplex (σ : Finset (Fin n)) :
    Fin.last n ∈ extendSimplex σ := by
  simp [extendSimplex]

@[simp]
theorem castSucc_mem_extendSimplex_iff {σ : Finset (Fin n)} {i : Fin n} :
    i.castSucc ∈ extendSimplex σ ↔ i ∈ σ := by
  simp [extendSimplex, Fin.castSucc_ne_last]

@[simp]
theorem extendSimplex_empty :
    extendSimplex (∅ : Finset (Fin n)) = {Fin.last n} := by
  simp [extendSimplex]

theorem extendSimplex_injective :
    Function.Injective (extendSimplex : Finset (Fin n) → Finset (Fin (n + 1))) := by
  intro σ τ h
  ext i
  rw [← castSucc_mem_extendSimplex_iff, h, castSucc_mem_extendSimplex_iff]

/-- Projects a simplex $\sigma' \subseteq \{1, \ldots, n + 1\}$ (`Fin (n + 1)`) onto its existing
indices in $\{1, \ldots, n\}$ (`Fin n`). -/
def restrictSimplex (σ' : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i.castSucc ∈ σ'

theorem restrictSimplex_def (σ' : Finset (Fin (n + 1))) :
    restrictSimplex σ' = Finset.univ.filter fun i ↦ i.castSucc ∈ σ' := by
  rfl

@[simp]
theorem mem_restrictSimplex_iff {σ' : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ restrictSimplex σ' ↔ i.castSucc ∈ σ' := by
  simp [restrictSimplex]

@[simp]
theorem restrictSimplex_embedSimplex (σ : Finset (Fin n)) :
    restrictSimplex (embedSimplex σ) = σ := by
  ext i
  simp

@[simp]
theorem restrictSimplex_extendSimplex (σ : Finset (Fin n)) :
    restrictSimplex (extendSimplex σ) = σ := by
  ext i
  simp

/-- If the new index $n + 1$ (`Fin.last n`) does not belong to $\sigma'$, then $\sigma'$ is the
embedded image of its restriction to $\{1, \ldots, n\}$. -/
theorem eq_embedSimplex_restrictSimplex_of_last_not_mem {σ' : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∉ σ') :
    σ' = embedSimplex (restrictSimplex σ') := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [hlast]
  · intro i
    simp

/-- If the new index $n + 1$ (`Fin.last n`) belongs to $\sigma'$, then $\sigma'$ is the extension
by `Fin.last n` of its restriction to $\{1, \ldots, n\}$. -/
theorem eq_extendSimplex_restrictSimplex_of_last_mem {σ' : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∈ σ') :
    σ' = extendSimplex (restrictSimplex σ') := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [hlast]
  · intro i
    simp

/-- Evaluating `simplexInter` on an embedded old simplex $\sigma$ in the extended family
$\mathrm{Fin.snoc}\ S\ S_{\mathrm{new}}$ recovers $S_\sigma$. -/
@[simp]
theorem simplexInter_snoc_embedSimplex (S : Fin n → Set X) (S_new : Set X)
    (σ : Finset (Fin n)) :
    simplexInter (Fin.snoc S S_new) (embedSimplex σ) = simplexInter S σ := by
  ext x
  simp [embedSimplex, Fin.snoc_castSucc]

/-- Evaluating `simplexInter` on an extended simplex $\sigma \cup \{n + 1\}$ in the extended family
$\mathrm{Fin.snoc}\ S\ S_{\mathrm{new}}$ yields $S_\sigma \cap S_{\mathrm{new}}$. -/
@[simp]
theorem simplexInter_snoc_extendSimplex (S : Fin n → Set X) (S_new : Set X)
    (σ : Finset (Fin n)) :
    simplexInter (Fin.snoc S S_new) (extendSimplex σ) =
      simplexInter S σ ∩ S_new := by
  rw [extendSimplex, simplexInter_insert, Fin.snoc_last, simplexInter_snoc_embedSimplex,
    Set.inter_comm]

/-- The existing simplices of $\mathcal{N}$ embedded into
$\mathrm{Finset}\ (\mathrm{Fin}\ (n + 1))$. -/
def incrementalNerveOld (N : Finset (Finset (Fin n))) : Finset (Finset (Fin (n + 1))) :=
  N.image embedSimplex

theorem incrementalNerveOld_def (N : Finset (Finset (Fin n))) :
    incrementalNerveOld N = N.image embedSimplex := by
  rfl

@[simp]
theorem mem_incrementalNerveOld_iff {N : Finset (Finset (Fin n))}
    {σ' : Finset (Fin (n + 1))} :
    σ' ∈ incrementalNerveOld N ↔ ∃ σ ∈ N, embedSimplex σ = σ' := by
  simp [incrementalNerveOld]

/-- The extended simplex collection
$\mathcal{N}_{\mathrm{ext}} = \{\sigma \cup \{n + 1\} \mid \sigma \in \mathcal{N},\;
S_\sigma \cap S_{n+1} \neq \emptyset\}$. -/
noncomputable def incrementalNerveExt (N : Finset (Finset (Fin n)))
    (S : Fin n → Set X) (S_new : Set X) : Finset (Finset (Fin (n + 1))) := by
  classical
  exact (N.filter fun σ ↦ (simplexInter S σ ∩ S_new).Nonempty).image extendSimplex

theorem incrementalNerveExt_def (N : Finset (Finset (Fin n)))
    (S : Fin n → Set X) (S_new : Set X) :
    incrementalNerveExt N S S_new =
      by
        classical
        exact (N.filter fun σ ↦ (simplexInter S σ ∩ S_new).Nonempty).image extendSimplex := by
  rfl

@[simp]
theorem mem_incrementalNerveExt_iff {N : Finset (Finset (Fin n))}
    {S : Fin n → Set X} {S_new : Set X} {σ' : Finset (Fin (n + 1))} :
    σ' ∈ incrementalNerveExt N S S_new ↔
      ∃ σ ∈ N, (simplexInter S σ ∩ S_new).Nonempty ∧ extendSimplex σ = σ' := by
  classical
  simp [incrementalNerveExt, and_assoc]

/-- The literal incremental nerve update operation: given an existing nerve $\mathcal{N}$ for
$\mathcal{S} = (S_1, \ldots, S_n)$ and a new utterance set $S_{n+1}$, returns
$\mathcal{N}' = \mathcal{N} \cup \mathcal{N}_{\mathrm{ext}} \cup \{\{n + 1\}\}$. -/
noncomputable def incrementalNerveUpdate (N : Finset (Finset (Fin n)))
    (S : Fin n → Set X) (S_new : Set X) : Finset (Finset (Fin (n + 1))) :=
  incrementalNerveOld N ∪ incrementalNerveExt N S S_new ∪ {{Fin.last n}}

theorem incrementalNerveUpdate_def (N : Finset (Finset (Fin n)))
    (S : Fin n → Set X) (S_new : Set X) :
    incrementalNerveUpdate N S S_new =
      incrementalNerveOld N ∪ incrementalNerveExt N S S_new ∪ {{Fin.last n}} := by
  rfl

/-! ### Correctness of the Incremental Nerve Update Algorithm -/

/-- Any nonempty intersection $S_\sigma \cap S_{\mathrm{new}} \neq \emptyset$ guarantees that
$S_\sigma \neq \emptyset$, so $\sigma \in \mathcal{N}(S)$. -/
theorem mem_dialogueNerve_of_inter_nonempty {S : Fin n → Set X} {S_new : Set X}
    {σ : Finset (Fin n)} (h : (simplexInter S σ ∩ S_new).Nonempty) :
    σ ∈ dialogueNerve S := by
  rw [mem_dialogueNerve]
  exact h.left

/-- Unconditional correctness of the incremental update without the extra singleton clause: over any
semantic space $X$ and for every $S_{\mathrm{new}} \subseteq X$ (including $S_{\mathrm{new}} =
\emptyset$), the union $\mathcal{N}_{\mathrm{old}} \cup \mathcal{N}_{\mathrm{ext}}$ equals
$\mathcal{N}(\mathrm{Fin.snoc}\ S\ S_{\mathrm{new}})$. -/
theorem dialogueNerve_snoc_eq_old_union_ext (S : Fin n → Set X) (S_new : Set X) :
    incrementalNerveOld (dialogueNerve S) ∪ incrementalNerveExt (dialogueNerve S) S S_new =
      dialogueNerve (Fin.snoc S S_new) := by
  ext σ'
  simp only [Finset.mem_union, mem_incrementalNerveOld_iff, mem_dialogueNerve,
    mem_incrementalNerveExt_iff]
  constructor
  · rintro (⟨σ, hσ, rfl⟩ | ⟨σ, _, hInter, rfl⟩)
    · simpa using hσ
    · simpa using hInter
  · intro hσ'
    by_cases hlast : Fin.last n ∈ σ'
    · right
      refine ⟨restrictSimplex σ', ?_, ?_,
        (eq_extendSimplex_restrictSimplex_of_last_mem hlast).symm⟩
      · have hEq := eq_extendSimplex_restrictSimplex_of_last_mem hlast
        rw [hEq, simplexInter_snoc_extendSimplex] at hσ'
        exact hσ'.left
      · have hEq := eq_extendSimplex_restrictSimplex_of_last_mem hlast
        rwa [hEq, simplexInter_snoc_extendSimplex] at hσ'
    · left
      refine ⟨restrictSimplex σ', ?_,
        (eq_embedSimplex_restrictSimplex_of_last_not_mem hlast).symm⟩
      have hEq := eq_embedSimplex_restrictSimplex_of_last_not_mem hlast
      rwa [hEq, simplexInter_snoc_embedSimplex] at hσ'

/-- Correctness of the literal incremental nerve update when $S_{n+1}$ is nonempty: for
$\mathcal{N} = \mathcal{N}(\mathcal{S})$ and any nonempty $S_{\mathrm{new}} \subseteq X$,
`incrementalNerveUpdate (dialogueNerve S) S S_new` equals
`dialogueNerve (Fin.snoc S S_new)`. -/
theorem incrementalNerveUpdate_eq_dialogueNerve (S : Fin n → Set X) {S_new : Set X}
    (hS : S_new.Nonempty) :
    incrementalNerveUpdate (dialogueNerve S) S S_new =
      dialogueNerve (Fin.snoc S S_new) := by
  rw [incrementalNerveUpdate, dialogueNerve_snoc_eq_old_union_ext, Finset.union_eq_left]
  rw [Finset.singleton_subset_iff, mem_dialogueNerve, simplexInter_singleton, Fin.snoc_last]
  exact hS

/-- Sharp characterization of the literal incremental update's singleton clause:
`incrementalNerveUpdate (dialogueNerve S) S S_new` equals `dialogueNerve (Fin.snoc S S_new)` if
and only if $S_{\mathrm{new}}$ is nonempty. -/
theorem incrementalNerveUpdate_eq_dialogueNerve_iff (S : Fin n → Set X) (S_new : Set X) :
    incrementalNerveUpdate (dialogueNerve S) S S_new =
      dialogueNerve (Fin.snoc S S_new) ↔ S_new.Nonempty := by
  constructor
  · intro h
    have hmem : ({Fin.last n} : Finset (Fin (n + 1))) ∈
        dialogueNerve (Fin.snoc S S_new) := by
      rw [← h, incrementalNerveUpdate]
      simp
    simpa [mem_dialogueNerve] using hmem
  · exact incrementalNerveUpdate_eq_dialogueNerve S

end Incremental

/-! ### Soundness and Completeness of Consistency and Entailment Queries -/

section Queries

variable {P X I : Type*}

/-- Soundness and completeness of consistency queries via the dialogue nerve: a subset of
utterances $\{U_i\}_{i \in \sigma}$ is consistent in a semantic atlas $A$ if and only if its index
simplex $\sigma$ belongs to $\mathcal{N}(A.\mathrm{utteranceFamily}\ U)$. -/
theorem isConsistent_utteranceSet_iff_mem_dialogueNerve [Fintype I]
    (A : SemanticAtlas P X) (U : I → Formula P) (σ : Finset I) :
    A.IsConsistent (utteranceSet U σ) ↔ σ ∈ dialogueNerve (A.utteranceFamily U) := by
  rw [SemanticAtlas.isConsistent_def, biInter_interp_utteranceSet, mem_dialogueNerve]

/-- Soundness and completeness of inconsistency queries via the negative nerve: a subset of
utterances $\{U_i\}_{i \in \sigma}$ is inconsistent in $A$ if and only if $\sigma$ belongs to
$\mathcal{N}^{-}(A.\mathrm{utteranceFamily}\ U)$. -/
theorem not_isConsistent_utteranceSet_iff_mem_negativeNerve [Fintype I]
    (A : SemanticAtlas P X) (U : I → Formula P) (σ : Finset I) :
    ¬ A.IsConsistent (utteranceSet U σ) ↔ σ ∈ negativeNerve (A.utteranceFamily U) := by
  rw [isConsistent_utteranceSet_iff_mem_dialogueNerve,
    mem_negativeNerve_iff_not_mem_dialogueNerve]

/-- Soundness and completeness of entailment queries via simplex intersections: a subset of
utterances $\{U_i\}_{i \in \sigma}$ entails a formula $\psi$ if and only if
$S_\sigma \subseteq \nu(\psi)$. -/
theorem entails_utteranceSet_iff_simplexInter_subset
    (A : SemanticAtlas P X) (U : I → Formula P) (σ : Finset I) (ψ : Formula P) :
    A.Entails (utteranceSet U σ) ψ ↔
      simplexInter (A.utteranceFamily U) σ ⊆ A.interp ψ := by
  rw [SemanticAtlas.entails_def, biInter_interp_utteranceSet]

end Queries

/-! ### Complexity and Simplex Count Bounds -/

section ComplexityBounds

variable {I X : Type*}

/-- For a finite index type $I$, the number of simplices in the dialogue nerve
$\mathcal{N}(\mathcal{S})$ is at most $2^{|I|}$. -/
theorem card_dialogueNerve_le [Fintype I] (S : I → Set X) :
    (dialogueNerve S).card ≤ 2 ^ Fintype.card I := by
  have h := card_dialogueNerve_add_card_negativeNerve S
  omega

/-- For $n$ dialogue utterances, the dialogue nerve has at most $2^n$ simplices. -/
theorem card_dialogueNerve_fin_le {n : ℕ} (S : Fin n → Set X) :
    (dialogueNerve S).card ≤ 2 ^ n := by
  simpa using card_dialogueNerve_le S

/-- The dialogue nerve attains the exponential worst-case bound $2^{|I|}$ if and only if the full
dialogue family $\mathcal{S}$ has nonempty global intersection
$\bigcap_{i \in I} S_i \neq \emptyset$. -/
theorem card_dialogueNerve_eq_two_pow_iff [Fintype I] (S : I → Set X) :
    (dialogueNerve S).card = 2 ^ Fintype.card I ↔
      (simplexInter S Finset.univ).Nonempty := by
  have hsum := card_dialogueNerve_add_card_negativeNerve S
  have hle : (dialogueNerve S).card = 2 ^ Fintype.card I ↔ (negativeNerve S).card = 0 := by
    omega
  rw [hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    have huniv : Finset.univ ∉ negativeNerve S := h Finset.univ
    rwa [mem_negativeNerve_iff_not_mem_dialogueNerve, not_not, mem_dialogueNerve] at huniv
  · intro huniv τ hτ
    have huniv_mem : (Finset.univ : Finset I) ∈ dialogueNerve S :=
      mem_dialogueNerve.mpr huniv
    have hτ_mem : τ ∈ dialogueNerve S :=
      dialogueNerve_downward_closed huniv_mem (Finset.subset_univ τ)
    exact (mem_negativeNerve_iff_not_mem_dialogueNerve.mp hτ) hτ_mem

/-- Each incremental update step adds at most $|\mathcal{N}|$ extended simplices in
$\mathcal{N}_{\mathrm{ext}}$, corresponding to one intersection test per existing simplex in
$\mathcal{N}$. -/
theorem card_incrementalNerveExt_le {n : ℕ} (N : Finset (Finset (Fin n)))
    (S : Fin n → Set X) (S_new : Set X) :
    (incrementalNerveExt N S S_new).card ≤ N.card := by
  classical
  calc
    (incrementalNerveExt N S S_new).card
      ≤ (N.filter fun σ ↦ (simplexInter S σ ∩ S_new).Nonempty).card :=
        Finset.card_image_le
    _ ≤ N.card := Finset.card_filter_le _ _

/-- Appending a new utterance set $S_{n+1}$ at most doubles the number of simplices in the dialogue
nerve. -/
theorem card_dialogueNerve_snoc_le {n : ℕ} (S : Fin n → Set X) (S_new : Set X) :
    (dialogueNerve (Fin.snoc S S_new)).card ≤ 2 * (dialogueNerve S).card := by
  rw [← dialogueNerve_snoc_eq_old_union_ext]
  calc
    (incrementalNerveOld (dialogueNerve S) ∪
        incrementalNerveExt (dialogueNerve S) S S_new).card
      ≤ (incrementalNerveOld (dialogueNerve S)).card +
          (incrementalNerveExt (dialogueNerve S) S S_new).card :=
        Finset.card_union_le _ _
    _ ≤ (dialogueNerve S).card + (dialogueNerve S).card :=
        Nat.add_le_add Finset.card_image_le (card_incrementalNerveExt_le _ _ _)
    _ = 2 * (dialogueNerve S).card := by omega

end ComplexityBounds

/-! ### Worked Three-Utterance Dialogue Example on $X = \{1, 2, 3\}$ -/

/-- The atomic valuation on $X = \{1, 2, 3\}$ (`Fin 3`) sending $p \mapsto \{0, 1\}$ and
$q \mapsto \{1, 2\}$. -/
def exampleValuation : ExampleAtom → Set (Fin 3)
  | .p => {0, 1}
  | .q => {1, 2}

theorem exampleValuation_def (a : ExampleAtom) :
    exampleValuation a =
      match a with
      | .p => {0, 1}
      | .q => {1, 2} := by
  cases a <;> rfl

/-- The semantic atlas on $X = \{1, 2, 3\}$ (`Fin 3`) induced by `exampleValuation`. -/
def exampleAtlas : SemanticAtlas ExampleAtom (Fin 3) :=
  SemanticAtlas.ofValuation exampleValuation

theorem exampleAtlas_def :
    exampleAtlas = SemanticAtlas.ofValuation exampleValuation := by
  rfl

/-- The three dialogue utterances $U_1 = p$, $U_2 = q$, $U_3 = \neg p$. -/
def exampleUtterances : Fin 3 → Formula ExampleAtom
  | 0 => .atom .p
  | 1 => .atom .q
  | 2 => .not (.atom .p)

theorem exampleUtterances_def (i : Fin 3) :
    exampleUtterances i =
      match i with
      | 0 => .atom .p
      | 1 => .atom .q
      | 2 => .not (.atom .p) := by
  fin_cases i <;> rfl

/-- The three-set utterance family $\mathcal{S} = (S_1, S_2, S_3)$ on $X = \{1, 2, 3\}$ (`Fin 3`)
induced by `exampleUtterances` in `exampleAtlas`. -/
def exampleFamily : Fin 3 → Set (Fin 3) :=
  exampleAtlas.utteranceFamily exampleUtterances

theorem exampleFamily_def :
    exampleFamily = exampleAtlas.utteranceFamily exampleUtterances := by
  rfl

@[simp]
theorem exampleFamily_zero :
    exampleFamily 0 = {0, 1} := by
  simp [exampleFamily_def, exampleAtlas_def, exampleUtterances_def, exampleValuation_def]

@[simp]
theorem exampleFamily_one :
    exampleFamily 1 = {1, 2} := by
  simp [exampleFamily_def, exampleAtlas_def, exampleUtterances_def, exampleValuation_def]

/-- In `Fin 3`, the third utterance $U_3 = \neg p$ is interpreted as
$S_3 = X \setminus \{0, 1\} = \{2\}$ (representing $\{3\} \subseteq \{1, 2, 3\}$). -/
@[simp]
theorem exampleFamily_two :
    exampleFamily 2 = {2} := by
  ext x
  fin_cases x <;> simp [exampleFamily, exampleAtlas, exampleUtterances, exampleValuation]

/-- The 1-step utterance prefix $\mathcal{S}_1 = (S_1)$. -/
def exampleFamily1 : Fin 1 → Set (Fin 3)
  | 0 => exampleFamily 0

/-- The 2-step utterance prefix $\mathcal{S}_2 = (S_1, S_2)$. -/
def exampleFamily2 : Fin 2 → Set (Fin 3)
  | 0 => exampleFamily 0
  | 1 => exampleFamily 1

/-- Appending $S_2$ to the 1-step prefix $\mathcal{S}_1$ produces $\mathcal{S}_2$. -/
theorem exampleFamily2_eq_snoc :
    exampleFamily2 = Fin.snoc exampleFamily1 (exampleFamily 1) := by
  funext i
  fin_cases i <;> rfl

/-- Appending $S_3$ to the 2-step prefix $\mathcal{S}_2$ produces $\mathcal{S}$. -/
theorem exampleFamily_eq_snoc :
    exampleFamily = Fin.snoc exampleFamily2 (exampleFamily 2) := by
  funext i
  fin_cases i <;> rfl

/-- After the first utterance $S_1 = \{1, 2\}$, the dialogue nerve is
$\mathcal{N}_1 = \{\emptyset, \{0\}\}$. -/
theorem dialogueNerve_exampleFamily1 :
    dialogueNerve exampleFamily1 = {∅, {0}} := by
  ext σ
  simp only [mem_dialogueNerve, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    by_cases h0 : (0 : Fin 1) ∈ σ
    · right
      ext i
      fin_cases i
      simpa using h0
    · left
      ext i
      fin_cases i
      simpa using h0
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [exampleFamily1]⟩

/-- The pairwise intersection of $S_1$ and $S_2$ is $\{2\}$ (`{1}` in 0-indexed `Fin 3`). -/
theorem exampleFamily_zero_inter_one :
    exampleFamily 0 ∩ exampleFamily 1 = {1} := by
  ext x
  fin_cases x <;> simp

/-- After the second utterance $S_2 = \{2, 3\}$, every subset of $\{0, 1\}$ has nonempty
intersection, so $\mathcal{N}_2 = \{\emptyset, \{0\}, \{1\}, \{0, 1\}\}$. -/
theorem dialogueNerve_exampleFamily2 :
    dialogueNerve exampleFamily2 = {∅, {0}, {1}, {0, 1}} := by
  ext σ
  simp only [mem_dialogueNerve, Finset.mem_insert, Finset.mem_singleton]
  have h1 : (1 : Fin 3) ∈ simplexInter exampleFamily2 σ := by
    rw [mem_simplexInter_iff]
    intro i _
    fin_cases i <;> simp [exampleFamily2]
  have hAll : σ = ∅ ∨ σ = {0} ∨ σ = {1} ∨ σ = {0, 1} := by
    by_cases h0 : (0 : Fin 2) ∈ σ <;> by_cases h1' : (1 : Fin 2) ∈ σ
    · right; right; right
      ext i; fin_cases i <;> simp [h0, h1']
    · right; left
      ext i; fin_cases i <;> simp [h0, h1']
    · right; right; left
      ext i; fin_cases i <;> simp [h0, h1']
    · left
      ext i; fin_cases i <;> simp [h0, h1']
  exact ⟨fun _ ↦ hAll, fun _ ↦ ⟨1, h1⟩⟩

/-- Applying the incremental nerve update to $\mathcal{N}_1$ with $S_2$ produces $\mathcal{N}_2$. -/
theorem incrementalNerveUpdate_exampleFamily1 :
    incrementalNerveUpdate (dialogueNerve exampleFamily1) exampleFamily1 (exampleFamily 1) =
      dialogueNerve exampleFamily2 := by
  rw [exampleFamily2_eq_snoc]
  exact incrementalNerveUpdate_eq_dialogueNerve exampleFamily1 ⟨1, by simp⟩

/-- The pairwise intersection $S_1 \cap S_3$ is empty. -/
theorem exampleFamily_zero_inter_two :
    exampleFamily 0 ∩ exampleFamily 2 = ∅ := by
  ext x
  fin_cases x <;> simp

/-- The pairwise intersection $S_2 \cap S_3$ is $\{2\}$ (`{3}` in 1-indexed notation). -/
theorem exampleFamily_one_inter_two :
    exampleFamily 1 ∩ exampleFamily 2 = {2} := by
  ext x
  fin_cases x <;> simp

/-- The triple intersection $S_1 \cap S_2 \cap S_3$ is empty. -/
theorem exampleFamily_triple_inter :
    exampleFamily 0 ∩ exampleFamily 1 ∩ exampleFamily 2 = ∅ := by
  ext x
  fin_cases x <;> simp

/-- A simplex $\sigma \subseteq \{0, 1, 2\}$ belongs to the 3-step dialogue nerve $\mathcal{N}_3$
of `exampleFamily` if and only if it does not contain both $0$ and $2$ (utterances $U_1 = p$ and
$U_3 = \neg p$). -/
theorem mem_dialogueNerve_exampleFamily_iff (σ : Finset (Fin 3)) :
    σ ∈ dialogueNerve exampleFamily ↔ ¬ ((0 : Fin 3) ∈ σ ∧ (2 : Fin 3) ∈ σ) := by
  rw [mem_dialogueNerve]
  constructor
  · rintro ⟨x, hx⟩ ⟨h0, h2⟩
    have hx0 : x ∈ exampleFamily 0 := mem_simplexInter_iff.mp hx 0 h0
    have hx2 : x ∈ exampleFamily 2 := mem_simplexInter_iff.mp hx 2 h2
    have hEmpty : x ∈ (∅ : Set (Fin 3)) := by
      rw [← exampleFamily_zero_inter_two]
      exact ⟨hx0, hx2⟩
    exact Set.notMem_empty x hEmpty
  · intro h
    by_cases h0 : (0 : Fin 3) ∈ σ
    · have h2 : (2 : Fin 3) ∉ σ := fun h2 ↦ h ⟨h0, h2⟩
      refine ⟨1, mem_simplexInter_iff.mpr ?_⟩
      intro i hi
      fin_cases i
      · simp
      · simp
      · exact False.elim (h2 hi)
    · refine ⟨2, mem_simplexInter_iff.mpr ?_⟩
      intro i hi
      fin_cases i
      · exact False.elim (h0 hi)
      · simp
      · simp

/-- After all three utterances, the dialogue nerve is
$\mathcal{N}_3 = \{\emptyset, \{0\}, \{1\}, \{2\}, \{0, 1\}, \{1, 2\}\}$ (in 1-indexed notation:
$\{\emptyset, \{1\}, \{2\}, \{3\}, \{1, 2\}, \{2, 3\}\}$). -/
theorem dialogueNerve_exampleFamily :
    dialogueNerve exampleFamily = {∅, {0}, {1}, {2}, {0, 1}, {1, 2}} := by
  ext σ
  rw [mem_dialogueNerve_exampleFamily_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases h0 : (0 : Fin 3) ∈ σ <;>
      by_cases h1 : (1 : Fin 3) ∈ σ <;>
      by_cases h2 : (2 : Fin 3) ∈ σ
    · exact False.elim (h ⟨h0, h2⟩)
    · right; right; right; right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · exact False.elim (h ⟨h0, h2⟩)
    · right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; right; right
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; left
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · left
      ext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- Applying the incremental nerve update to $\mathcal{N}_2$ with $S_3$ produces $\mathcal{N}_3$. -/
theorem incrementalNerveUpdate_exampleFamily2 :
    incrementalNerveUpdate (dialogueNerve exampleFamily2) exampleFamily2 (exampleFamily 2) =
      dialogueNerve exampleFamily := by
  have h2 : (exampleFamily 2).Nonempty := ⟨2, by simp⟩
  rw [exampleFamily_eq_snoc]
  exact incrementalNerveUpdate_eq_dialogueNerve exampleFamily2 h2

/-- The negative nerve of `exampleFamily` consists of the two inconsistent index subsets
$\{0, 2\}$ and $\{0, 1, 2\}$ (corresponding to $\{1, 3\}$ and $\{1, 2, 3\}$). -/
theorem negativeNerve_exampleFamily :
    negativeNerve exampleFamily = {{0, 2}, {0, 1, 2}} := by
  ext τ
  rw [mem_negativeNerve_iff_not_mem_dialogueNerve, mem_dialogueNerve_exampleFamily_iff, not_not]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, h2⟩
    by_cases h1 : (1 : Fin 3) ∈ τ
    · right
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · left
      ext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro (rfl | rfl) <;> decide

/-- The index pair $\{0, 2\}$ ($\{1, 3\}$) is not in $\mathcal{N}_3$, and utterances $U_1$ and
$U_3$ are jointly inconsistent in `exampleAtlas`. -/
theorem example_inconsistent_first_third :
    ({0, 2} : Finset (Fin 3)) ∉ dialogueNerve exampleFamily ∧
      ¬ exampleAtlas.IsConsistent (utteranceSet exampleUtterances {0, 2}) := by
  rw [isConsistent_utteranceSet_iff_mem_dialogueNerve]
  have hnot : ({0, 2} : Finset (Fin 3)) ∉ dialogueNerve exampleFamily := by
    rw [mem_dialogueNerve_exampleFamily_iff]
    decide
  exact ⟨hnot, hnot⟩

/-- Asserting utterances $U_1$ and $U_2$ ($\sigma = \{0, 1\}$) restricts the consistent worlds to
$\{1\}$ (world $2$), and entails a formula $\psi$ if and only if world $2$ (`1 : Fin 3`) satisfies
$\psi$. -/
theorem example_entails_first_second_iff (ψ : Formula ExampleAtom) :
    exampleAtlas.Entails (utteranceSet exampleUtterances {0, 1}) ψ ↔
      exampleAtlas.Satisfies 1 ψ := by
  rw [entails_utteranceSet_iff_simplexInter_subset, ← exampleFamily_def, simplexInter_insert,
    simplexInter_singleton, exampleFamily_zero_inter_one, Set.singleton_subset_iff,
    SemanticAtlas.satisfies_iff]

/-- Utterances $U_1 = p$ and $U_2 = q$ jointly entail $p \land q$. -/
theorem example_entails_first_second_and :
    exampleAtlas.Entails (utteranceSet exampleUtterances {0, 1})
      (.and (.atom .p) (.atom .q)) := by
  rw [example_entails_first_second_iff]
  simp [exampleAtlas_def, exampleValuation_def]

/-! ### Counterexamples for Source Statement Discrepancies -/

/-- Counterexample showing that the literal incremental update
`incrementalNerveUpdate` (which unconditionally adjoins $\{\{n + 1\}\}$) fails when appending a
contradictory utterance $U_4 = p \land \neg p$ ($\nu(U_4) = \emptyset$) to `exampleFamily` on the
finite nonempty semantic space `Fin 3`. -/
theorem incrementalNerveUpdate_ne_dialogueNerve_contradiction :
    incrementalNerveUpdate (dialogueNerve exampleFamily) exampleFamily
        (exampleAtlas.interp (.and (.atom .p) (.not (.atom .p)))) ≠
      dialogueNerve
        (Fin.snoc exampleFamily (exampleAtlas.interp (.and (.atom .p) (.not (.atom .p))))) := by
  rw [ne_eq, incrementalNerveUpdate_eq_dialogueNerve_iff]
  simp

/-- Counterexample on `exampleFamily` showing that the negative nerve
$\mathcal{N}^{-}(\mathcal{S})$ is not downward-closed (hence not a simplicial complex in general):
$\{0, 2\} \in \mathcal{N}^{-}(\mathcal{S})$ and $\{0\} \subseteq \{0, 2\}$, yet
$\{0\} \notin \mathcal{N}^{-}(\mathcal{S})$. -/
theorem not_isLowerSet_negativeNerve_exampleFamily :
    ¬ IsLowerSet (negativeNerve exampleFamily : Set (Finset (Fin 3))) := by
  intro hlow
  have hmem : ({0, 2} : Finset (Fin 3)) ∈ negativeNerve exampleFamily := by
    rw [negativeNerve_exampleFamily]
    simp
  have hsub : ({0} : Finset (Fin 3)) ≤ {0, 2} := by decide
  have h0 : ({0} : Finset (Fin 3)) ∈ negativeNerve exampleFamily := hlow hsub hmem
  rw [negativeNerve_exampleFamily] at h0
  revert h0
  decide

/-- Counterexample on `exampleFamily` showing that `negativeNerve exampleFamily` contains
non-minimal inconsistent subsets: $\{0, 2\} \subsetneq \{0, 1, 2\}$ both belong to
`negativeNerve exampleFamily`. -/
theorem exists_nonminimal_mem_negativeNerve_exampleFamily :
    ∃ τ ∈ negativeNerve exampleFamily, ∃ τ' ∈ negativeNerve exampleFamily, τ' ⊂ τ := by
  refine ⟨{0, 1, 2}, ?_, {0, 2}, ?_, by decide⟩
  · rw [negativeNerve_exampleFamily]; simp
  · rw [negativeNerve_exampleFamily]; simp

/-- In `exampleFamily`, $\{0, 2\}$ ($\{1, 3\}$) is the unique minimal inconsistent subset
(`PreAbstractSimplicialComplex.IsMinimalNonFace` of `dialogueNerveComplex exampleFamily`). -/
theorem isMinimalNonFace_exampleFamily_iff (τ : Finset (Fin 3)) :
    (dialogueNerveComplex exampleFamily).IsMinimalNonFace τ ↔ τ = {0, 2} := by
  rw [isMinimalNonFace_dialogueNerveComplex_iff, negativeNerve_exampleFamily]
  constructor
  · rintro ⟨_, hτ, hmin⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · rfl
    · exfalso
      have h02ne : ({0, 2} : Finset (Fin 3)).Nonempty := by decide
      have h02sub : ({0, 2} : Finset (Fin 3)) ⊂ {0, 1, 2} := by decide
      have hnot := hmin h02ne h02sub
      simp at hnot
  · rintro rfl
    refine ⟨by decide, by simp, ?_⟩
    intro τ' hτ'ne hτ'sub hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hτ'sub.ne rfl
    · exact (by decide : ¬ (({0, 1, 2} : Finset (Fin 3)) ⊂ {0, 2})) hτ'sub

end Papers.arxiv_2506_00615

end
