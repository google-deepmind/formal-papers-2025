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

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Order.UpperLower.Basic
public import Papers.arxiv_2506_00615.Defs

import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Dialogue Nerve, Negative Nerve, and the Flag Condition

This module formalizes Section 4 (and Lemma 3 of Appendix A.1) of Andreu Ballús Santacana,
*"An Incremental Framework for Topological Dialogue Semantics: Efficient Reasoning in Discrete
Spaces"* (`arXiv:2506.00615v2`), connecting the dialogue nerve to the canonical simplicial complex
carriers `PreAbstractSimplicialComplex.nerve`, `PreAbstractSimplicialComplex.IsMinimalNonFace`,
`PreAbstractSimplicialComplex.IsFlag`, and `AbstractSimplicialComplex.IsFlag`.

## Main declarations

* `Papers.arxiv_2506_00615.simplexInter`: the intersection $S_\sigma = \bigcap_{i \in \sigma} S_i$
  over a finite index subset $\sigma$.
* `Papers.arxiv_2506_00615.dialogueNerve`: the dialogue nerve $\mathcal{N}(\mathcal{S})$ of
  index subsets $\sigma$ with nonempty intersection $S_\sigma \neq \emptyset$.
* `Papers.arxiv_2506_00615.dialogueNerveComplex`,
  `Papers.arxiv_2506_00615.dialogueNerveAbstractComplex`: the canonical
  `PreAbstractSimplicialComplex` and `AbstractSimplicialComplex` realizations of the nonempty
  simplices of the dialogue nerve via `PreAbstractSimplicialComplex.nerve`.
* `Papers.arxiv_2506_00615.negativeNerve`: the negative nerve $\mathcal{N}^{-}(\mathcal{S})$ of
  index subsets $\tau$ with empty intersection $S_\tau = \emptyset$.
* `Papers.arxiv_2506_00615.isMinimalNonFace_dialogueNerveComplex_iff`: equivalence between minimal
  nonempty inconsistent subsets in $\mathcal{N}^{-}(\mathcal{S})$ and
  `PreAbstractSimplicialComplex.IsMinimalNonFace`.
* `Papers.arxiv_2506_00615.dialogueNerve_downward_closed`,
  `Papers.arxiv_2506_00615.isLowerSet_dialogueNerve`: downward closure of the dialogue nerve.
* `Papers.arxiv_2506_00615.negativeNerve_upward_closed`,
  `Papers.arxiv_2506_00615.isUpperSet_negativeNerve`: upward closure of the negative nerve and
  partition duality with the dialogue nerve.
* `Papers.arxiv_2506_00615.flagCounterexampleFamily`,
  `Papers.arxiv_2506_00615.not_isFlag_dialogueNerveComplex_flagCounterexample`,
  `Papers.arxiv_2506_00615.not_isFlag_dialogueNerveAbstractComplex_flagCounterexample`: the
  three-set counterexample on $X = \{1, 2, 3\}$ showing that the dialogue nerve need not be a flag
  complex.

## Source correspondence

* Section 4.1 (`\label{sec4}`, Definition 1) and Section 5.1: `simplexInter`, `dialogueNerve`,
  `mem_dialogueNerve`, `dialogueNerveComplex`, `mem_dialogueNerveComplex_iff_mem_dialogueNerve`.
* Section 4.2 (Definition 2): `negativeNerve`, `mem_negativeNerve`,
  `mem_negativeNerve_iff_not_mem_dialogueNerve`, `card_dialogueNerve_add_card_negativeNerve`,
  `isMinimalNonFace_dialogueNerveComplex_iff`.
* Section 4.3 (Lemma 1, Remark 1) and Appendix A.1 (`\label{secA1}`, Lemma 3):
  `dialogueNerve_downward_closed`, `isLowerSet_dialogueNerve`, `negativeNerve_upward_closed`,
  `flagCounterexampleFamily`, `flagCounterexample_pairwise_nonempty`,
  `simplexInter_univ_flagCounterexample`, `not_isFlag_dialogueNerveComplex_flagCounterexample`,
  `not_isFlag_dialogueNerveAbstractComplex_flagCounterexample`.

## Formalization Notes

Definition 2 (`JoLLI.tex:135-142`) describes $\mathcal{N}^{-}(\mathcal{S})$ in prose as a
"simplicial complex" and states that it "catalogs all minimal inconsistent groups of utterances";
the set-theoretic formula $\mathcal{N}^{-}(\mathcal{S}) = \{\tau \mid \bigcap_{i \in \tau} S_i =
\emptyset\}$ actually defines an upward-closed family containing all inconsistent subsets, whose
minimal elements are the minimal non-faces (`isMinimalNonFace_dialogueNerveComplex_iff`). See
`README.md#formalization-notes` and `Papers/arxiv_2506_00615/IncrementalAlgorithm.lean` for
explicit counterexamples on the worked example of Section 6.
-/

public section

namespace Papers.arxiv_2506_00615

section Nerve

variable {P I X : Type*}

/-! ### Simplex Intersections and Dialogue Nerve -/

/-- For an indexed family of subsets $\mathcal{S} = (S_i)_{i \in I}$ of $X$ and a finite index
subset $\sigma \subseteq I$, $S_\sigma := \bigcap_{i \in \sigma} S_i$ is the set of worlds in $X$
common to all sets indexed by $\sigma$. -/
def simplexInter (S : I → Set X) (σ : Finset I) : Set X :=
  ⋂ i ∈ σ, S i

theorem simplexInter_def (S : I → Set X) (σ : Finset I) :
    simplexInter S σ = ⋂ i ∈ σ, S i := by
  rfl

@[simp]
theorem mem_simplexInter_iff {S : I → Set X} {σ : Finset I} {x : X} :
    x ∈ simplexInter S σ ↔ ∀ i ∈ σ, x ∈ S i := by
  simp [simplexInter]

@[simp]
theorem simplexInter_empty (S : I → Set X) :
    simplexInter S ∅ = Set.univ := by
  simp [simplexInter]

@[simp]
theorem simplexInter_singleton (S : I → Set X) (i : I) :
    simplexInter S {i} = S i := by
  simp [simplexInter]

@[simp]
theorem simplexInter_insert [DecidableEq I] (S : I → Set X) (i : I) (σ : Finset I) :
    simplexInter S (insert i σ) = S i ∩ simplexInter S σ := by
  simp [simplexInter]

@[simp]
theorem simplexInter_union [DecidableEq I] (S : I → Set X) (σ τ : Finset I) :
    simplexInter S (σ ∪ τ) = simplexInter S σ ∩ simplexInter S τ := by
  ext x
  simp [or_imp, forall_and]

/-- Larger index subsets yield smaller or equal intersections: if $\tau \subseteq \sigma$, then
$S_\sigma \subseteq S_\tau$. -/
theorem simplexInter_anti {S : I → Set X} {τ σ : Finset I} (h : τ ⊆ σ) :
    simplexInter S σ ⊆ simplexInter S τ := by
  exact Set.biInter_subset_biInter_left h

/-- The semantic intersection $\bigcap_{\phi \in \{U_i\}_{i \in \sigma}} \nu(\phi)$ over a
selected utterance set coincides with the simplex intersection $S_\sigma$ of the interpreted
utterance family $S_i = \nu(U_i)$. -/
theorem biInter_interp_utteranceSet (A : SemanticAtlas P X) (U : I → Formula P)
    (σ : Finset I) :
    (⋂ φ ∈ utteranceSet U σ, A.interp φ) =
      simplexInter (A.utteranceFamily U) σ := by
  ext x
  simp [utteranceSet_def]

/-- Given a finite index family $\mathcal{S} = (S_i)_{i \in I}$ of subsets of $X$, the dialogue
nerve $\mathcal{N}(\mathcal{S})$ is the finite collection of all index subsets $\sigma \subseteq I$
(including $\emptyset$ when $X$ is nonempty) whose intersection
$S_\sigma = \bigcap_{i \in \sigma} S_i$ is nonempty. -/
noncomputable def dialogueNerve [Fintype I] (S : I → Set X) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun σ ↦ (simplexInter S σ).Nonempty

theorem dialogueNerve_def [Fintype I] (S : I → Set X) :
    dialogueNerve S =
      by
        classical
        exact Finset.univ.filter fun σ ↦ (simplexInter S σ).Nonempty := by
  rfl

@[simp]
theorem mem_dialogueNerve [Fintype I] {S : I → Set X} {σ : Finset I} :
    σ ∈ dialogueNerve S ↔ (simplexInter S σ).Nonempty := by
  classical
  simp [dialogueNerve]

/-- The empty simplex $\emptyset$ belongs to the dialogue nerve $\mathcal{N}(\mathcal{S})$ if and
only if the semantic space $X$ is nonempty. -/
theorem empty_mem_dialogueNerve_iff [Fintype I] (S : I → Set X) :
    ∅ ∈ dialogueNerve S ↔ Nonempty X := by
  simp [← Set.nonempty_iff_univ_nonempty]

/-- Over a nonempty semantic space $X$, the empty simplex $\emptyset$ belongs to the dialogue nerve
$\mathcal{N}(\mathcal{S})$. -/
theorem empty_mem_dialogueNerve [Fintype I] [Nonempty X] (S : I → Set X) :
    ∅ ∈ dialogueNerve S := by
  simp

/-- A singleton $\{i\}$ belongs to the dialogue nerve $\mathcal{N}(\mathcal{S})$ if and only if
$S_i$ is nonempty. -/
theorem singleton_mem_dialogueNerve_iff [Fintype I] (S : I → Set X) (i : I) :
    {i} ∈ dialogueNerve S ↔ (S i).Nonempty := by
  simp

/-! ### Canonical Simplicial Complex Realization -/

/-- The canonical `PreAbstractSimplicialComplex` realization of the nonempty simplices of the
dialogue nerve of $\mathcal{S} = (S_i)_{i \in I}$, given by
`PreAbstractSimplicialComplex.nerve Set.univ S`. -/
def dialogueNerveComplex (S : I → Set X) : PreAbstractSimplicialComplex I :=
  PreAbstractSimplicialComplex.nerve Set.univ S

theorem dialogueNerveComplex_def (S : I → Set X) :
    dialogueNerveComplex S = PreAbstractSimplicialComplex.nerve Set.univ S := by
  rfl

@[simp]
theorem mem_dialogueNerveComplex_iff {S : I → Set X} {σ : Finset I} :
    σ ∈ dialogueNerveComplex S ↔ σ.Nonempty ∧ (simplexInter S σ).Nonempty := by
  rw [dialogueNerveComplex, PreAbstractSimplicialComplex.mem_nerve_iff, simplexInter_def]
  simp

/-- A finite index subset $\sigma \subseteq I$ is a face of the canonical cover nerve
`dialogueNerveComplex S` if and only if $\sigma$ is nonempty and belongs to `dialogueNerve S`. -/
theorem mem_dialogueNerveComplex_iff_mem_dialogueNerve [Fintype I] {S : I → Set X}
    {σ : Finset I} :
    σ ∈ dialogueNerveComplex S ↔ σ.Nonempty ∧ σ ∈ dialogueNerve S := by
  rw [mem_dialogueNerveComplex_iff, mem_dialogueNerve]

/-- When every utterance set $S_i$ is nonempty, the nonempty simplices of the dialogue nerve form a
canonical `AbstractSimplicialComplex I` containing all singleton vertices. -/
def dialogueNerveAbstractComplex (S : I → Set X) (hS : ∀ i : I, (S i).Nonempty) :
    AbstractSimplicialComplex I where
  toPreAbstractSimplicialComplex := dialogueNerveComplex S
  singleton_mem i := by
    change ({i} : Finset I) ∈ dialogueNerveComplex S
    rw [mem_dialogueNerveComplex_iff, simplexInter_singleton]
    exact ⟨Finset.singleton_nonempty i, hS i⟩

theorem dialogueNerveAbstractComplex_def (S : I → Set X) (hS : ∀ i : I, (S i).Nonempty) :
    (dialogueNerveAbstractComplex S hS).toPreAbstractSimplicialComplex =
      dialogueNerveComplex S := by
  rfl

@[simp]
theorem mem_dialogueNerveAbstractComplex_iff {S : I → Set X} {hS : ∀ i : I, (S i).Nonempty}
    {σ : Finset I} :
    σ ∈ dialogueNerveAbstractComplex S hS ↔ σ.Nonempty ∧ (simplexInter S σ).Nonempty := by
  exact mem_dialogueNerveComplex_iff

/-- Membership in `dialogueNerveAbstractComplex S hS` coincides with nonempty membership in
`dialogueNerve S`. -/
theorem mem_dialogueNerveAbstractComplex_iff_mem_dialogueNerve [Fintype I] {S : I → Set X}
    {hS : ∀ i : I, (S i).Nonempty} {σ : Finset I} :
    σ ∈ dialogueNerveAbstractComplex S hS ↔ σ.Nonempty ∧ σ ∈ dialogueNerve S := by
  rw [mem_dialogueNerveAbstractComplex_iff, mem_dialogueNerve]

/-! ### The Negative Nerve and Minimal Inconsistent Subsets -/

/-- Given a finite index family $\mathcal{S} = (S_i)_{i \in I}$ of subsets of $X$, the negative
nerve $\mathcal{N}^{-}(\mathcal{S})$ is the collection of all index subsets $\tau \subseteq I$
whose intersection $S_\tau = \bigcap_{i \in \tau} S_i$ is empty. -/
noncomputable def negativeNerve [Fintype I] (S : I → Set X) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter fun τ ↦ simplexInter S τ = ∅

theorem negativeNerve_def [Fintype I] (S : I → Set X) :
    negativeNerve S =
      by
        classical
        exact Finset.univ.filter fun τ ↦ simplexInter S τ = ∅ := by
  rfl

@[simp]
theorem mem_negativeNerve [Fintype I] {S : I → Set X} {τ : Finset I} :
    τ ∈ negativeNerve S ↔ simplexInter S τ = ∅ := by
  classical
  simp [negativeNerve]

/-- An index subset belongs to the negative nerve $\mathcal{N}^{-}(\mathcal{S})$ if and only if it
does not belong to the dialogue nerve $\mathcal{N}(\mathcal{S})$. -/
theorem mem_negativeNerve_iff_not_mem_dialogueNerve [Fintype I]
    {S : I → Set X} {τ : Finset I} :
    τ ∈ negativeNerve S ↔ τ ∉ dialogueNerve S := by
  simp [Set.not_nonempty_iff_eq_empty]

/-- The negative nerve is the complement of the dialogue nerve inside the powerset of $I$. -/
theorem negativeNerve_eq_sdiff [Fintype I] [DecidableEq I] (S : I → Set X) :
    negativeNerve S = Finset.univ \ dialogueNerve S := by
  ext τ
  rw [Finset.mem_sdiff, mem_negativeNerve_iff_not_mem_dialogueNerve]
  simp

/-- The dialogue nerve and the negative nerve are disjoint. -/
theorem disjoint_dialogueNerve_negativeNerve [Fintype I] (S : I → Set X) :
    Disjoint (dialogueNerve S) (negativeNerve S) := by
  rw [Finset.disjoint_left]
  intro σ hσ hneg
  exact (mem_negativeNerve_iff_not_mem_dialogueNerve.mp hneg) hσ

/-- The dialogue nerve and the negative nerve partition all finite index subsets of $I$. -/
theorem dialogueNerve_union_negativeNerve [Fintype I] [DecidableEq I] (S : I → Set X) :
    dialogueNerve S ∪ negativeNerve S = Finset.univ := by
  ext σ
  rw [Finset.mem_union, mem_negativeNerve_iff_not_mem_dialogueNerve]
  simpa using em (σ ∈ dialogueNerve S)

/-- The cardinalities of the dialogue nerve and the negative nerve sum to $2^{|I|}$. -/
theorem card_dialogueNerve_add_card_negativeNerve [Fintype I] (S : I → Set X) :
    (dialogueNerve S).card + (negativeNerve S).card = 2 ^ Fintype.card I := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_dialogueNerve_negativeNerve S),
    dialogueNerve_union_negativeNerve, Finset.card_univ, Fintype.card_finset]

/-- Over a nonempty semantic space $X$, the empty subset $\emptyset$ does not belong to the
negative nerve. -/
theorem empty_not_mem_negativeNerve [Fintype I] [Nonempty X] (S : I → Set X) :
    ∅ ∉ negativeNerve S := by
  rw [mem_negativeNerve_iff_not_mem_dialogueNerve]
  exact not_not.mpr (empty_mem_dialogueNerve S)

/-- A finite index subset $\tau \subseteq I$ is a minimal non-face of the canonical nerve complex
`dialogueNerveComplex S` if and only if $\tau$ is a nonempty element of `negativeNerve S` all of
whose nonempty proper subsets lie outside `negativeNerve S` (a minimal inconsistent subset). -/
theorem isMinimalNonFace_dialogueNerveComplex_iff [Fintype I] {S : I → Set X} {τ : Finset I} :
    (dialogueNerveComplex S).IsMinimalNonFace τ ↔
      τ.Nonempty ∧ τ ∈ negativeNerve S ∧
        ∀ ⦃τ' : Finset I⦄, τ'.Nonempty → τ' ⊂ τ → τ' ∉ negativeNerve S := by
  rw [PreAbstractSimplicialComplex.isMinimalNonFace_iff]
  constructor
  · rintro ⟨hτne, hτnot, hmin⟩
    refine ⟨hτne, ?_, ?_⟩
    · rw [mem_negativeNerve_iff_not_mem_dialogueNerve]
      intro hmem
      exact hτnot (mem_dialogueNerveComplex_iff_mem_dialogueNerve.mpr ⟨hτne, hmem⟩)
    · intro τ' hτ'ne hτ'sub hneg
      have hmem := hmin hτ'ne hτ'sub
      exact (mem_negativeNerve_iff_not_mem_dialogueNerve.mp hneg)
        (mem_dialogueNerveComplex_iff_mem_dialogueNerve.mp hmem).2
  · rintro ⟨hτne, hτneg, hmin⟩
    refine ⟨hτne, ?_, ?_⟩
    · intro hmem
      exact (mem_negativeNerve_iff_not_mem_dialogueNerve.mp hτneg)
        (mem_dialogueNerveComplex_iff_mem_dialogueNerve.mp hmem).2
    · intro τ' hτ'ne hτ'sub
      rw [mem_dialogueNerveComplex_iff_mem_dialogueNerve]
      refine ⟨hτ'ne, ?_⟩
      by_contra hnot
      exact hmin hτ'ne hτ'sub (mem_negativeNerve_iff_not_mem_dialogueNerve.mpr hnot)

/-! ### Downward Closure, Upward Closure, and Failure of the Flag Condition -/

/-- Downward closure of the dialogue nerve: if $\sigma \in \mathcal{N}(\mathcal{S})$ and
$\tau \subseteq \sigma$, then $\tau \in \mathcal{N}(\mathcal{S})$. -/
theorem dialogueNerve_downward_closed [Fintype I] {S : I → Set X} {σ τ : Finset I}
    (hσ : σ ∈ dialogueNerve S) (hτσ : τ ⊆ σ) :
    τ ∈ dialogueNerve S := by
  rw [mem_dialogueNerve] at hσ ⊢
  exact hσ.mono (simplexInter_anti hτσ)

/-- The dialogue nerve $\mathcal{N}(\mathcal{S})$ forms a lower set in the Boolean lattice of index
subsets. -/
theorem isLowerSet_dialogueNerve [Fintype I] (S : I → Set X) :
    IsLowerSet (dialogueNerve S : Set (Finset I)) := by
  intro σ τ hτσ hσ
  exact dialogueNerve_downward_closed hσ hτσ

/-- The dialogue nerve bundled as a `LowerSet` in the subset lattice of $I$. -/
noncomputable def dialogueNerveLowerSet [Fintype I] (S : I → Set X) : LowerSet (Finset I) where
  carrier := dialogueNerve S
  lower' := isLowerSet_dialogueNerve S

@[simp]
theorem mem_dialogueNerveLowerSet [Fintype I] {S : I → Set X} {σ : Finset I} :
    σ ∈ dialogueNerveLowerSet S ↔ (simplexInter S σ).Nonempty := by
  exact mem_dialogueNerve

/-- Dual upward closure of the negative nerve: if $\tau \in \mathcal{N}^{-}(\mathcal{S})$ and
$\tau \subseteq \tau'$, then $\tau' \in \mathcal{N}^{-}(\mathcal{S})$. -/
theorem negativeNerve_upward_closed [Fintype I] {S : I → Set X} {τ τ' : Finset I}
    (hτ : τ ∈ negativeNerve S) (hττ' : τ ⊆ τ') :
    τ' ∈ negativeNerve S := by
  rw [mem_negativeNerve] at hτ ⊢
  exact Set.eq_empty_of_subset (simplexInter_anti hττ') hτ

/-- The negative nerve $\mathcal{N}^{-}(\mathcal{S})$ forms an upper set in the Boolean lattice of
index subsets. -/
theorem isUpperSet_negativeNerve [Fintype I] (S : I → Set X) :
    IsUpperSet (negativeNerve S : Set (Finset I)) := by
  intro τ τ' hττ' hτ
  exact negativeNerve_upward_closed hτ hττ'

/-- The three-set family $\mathcal{S} = (S_1, S_2, S_3)$ on $X = \{1, 2, 3\}$ (modeled as `Fin 3`)
defined by $S_1 = \{1, 2\}$, $S_2 = \{2, 3\}$, and $S_3 = \{1, 3\}$ (in 0-indexed coordinates:
$\{0, 1\}$, $\{1, 2\}$, and $\{0, 2\}$). -/
def flagCounterexampleFamily : Fin 3 → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {0, 2}

theorem flagCounterexampleFamily_def (i : Fin 3) :
    flagCounterexampleFamily i =
      match i with
      | 0 => {0, 1}
      | 1 => {1, 2}
      | 2 => {0, 2} := by
  fin_cases i <;> rfl

/-- The canonical semantic atlas on `Fin 3` realizing `flagCounterexampleFamily` as the utterance
family of three atomic formulas. -/
def flagCounterexampleAtlas : SemanticAtlas (Fin 3) (Fin 3) :=
  SemanticAtlas.ofValuation flagCounterexampleFamily

/-- `flagCounterexampleFamily` is realized as the interpreted utterance family of atomic formulas in
`flagCounterexampleAtlas`. -/
theorem flagCounterexampleFamily_eq_utteranceFamily :
    flagCounterexampleFamily = flagCounterexampleAtlas.utteranceFamily Formula.atom := by
  funext i
  simp [flagCounterexampleAtlas]

/-- Every set in `flagCounterexampleFamily` is nonempty. -/
theorem flagCounterexample_nonempty (i : Fin 3) :
    (flagCounterexampleFamily i).Nonempty := by
  fin_cases i
  · exact ⟨0, by simp [flagCounterexampleFamily]⟩
  · exact ⟨1, by simp [flagCounterexampleFamily]⟩
  · exact ⟨0, by simp [flagCounterexampleFamily]⟩

/-- Every pair $\{i, j\}$ in `flagCounterexampleFamily` has nonempty intersection
$S_i \cap S_j \neq \emptyset$. -/
theorem flagCounterexample_pairwise_nonempty (i j : Fin 3) :
    (flagCounterexampleFamily i ∩ flagCounterexampleFamily j).Nonempty := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp [flagCounterexampleFamily]⟩
  · exact ⟨1, by simp [flagCounterexampleFamily]⟩
  · exact ⟨0, by simp [flagCounterexampleFamily]⟩
  · exact ⟨1, by simp [flagCounterexampleFamily]⟩
  · exact ⟨1, by simp [flagCounterexampleFamily]⟩
  · exact ⟨2, by simp [flagCounterexampleFamily]⟩
  · exact ⟨0, by simp [flagCounterexampleFamily]⟩
  · exact ⟨2, by simp [flagCounterexampleFamily]⟩
  · exact ⟨0, by simp [flagCounterexampleFamily]⟩

/-- Every pair $\{i, j\}$ belongs to the dialogue nerve of `flagCounterexampleFamily`. -/
theorem pair_mem_dialogueNerve_flagCounterexample (i j : Fin 3) :
    ({i, j} : Finset (Fin 3)) ∈ dialogueNerve flagCounterexampleFamily := by
  rw [mem_dialogueNerve, simplexInter_insert, simplexInter_singleton]
  exact flagCounterexample_pairwise_nonempty i j

/-- The triple intersection $S_1 \cap S_2 \cap S_3$ of `flagCounterexampleFamily` is empty. -/
theorem simplexInter_univ_flagCounterexample :
    simplexInter flagCounterexampleFamily Finset.univ = ∅ := by
  ext x
  simp only [mem_simplexInter_iff, Finset.mem_univ, true_imp_iff, Set.mem_empty_iff_false,
    iff_false, not_forall]
  fin_cases x
  · exact ⟨1, by simp [flagCounterexampleFamily]⟩
  · exact ⟨2, by simp [flagCounterexampleFamily]⟩
  · exact ⟨0, by simp [flagCounterexampleFamily]⟩

/-- The full 2-simplex $\{0, 1, 2\}$ does not belong to the dialogue nerve of
`flagCounterexampleFamily`. -/
theorem univ_not_mem_dialogueNerve_flagCounterexample :
    (Finset.univ : Finset (Fin 3)) ∉ dialogueNerve flagCounterexampleFamily := by
  rw [mem_dialogueNerve, simplexInter_univ_flagCounterexample]
  exact Set.not_nonempty_empty

/-- The full 2-simplex $\{0, 1, 2\}$ is a minimal non-face of the canonical nerve complex of
`flagCounterexampleFamily`. -/
theorem isMinimalNonFace_univ_flagCounterexample :
    (dialogueNerveComplex flagCounterexampleFamily).IsMinimalNonFace Finset.univ := by
  rw [PreAbstractSimplicialComplex.isMinimalNonFace_iff]
  refine ⟨Finset.univ_nonempty, ?_, ?_⟩
  · intro hmem
    exact univ_not_mem_dialogueNerve_flagCounterexample
      (mem_dialogueNerveComplex_iff_mem_dialogueNerve.mp hmem).2
  · intro τ hτne hτsub
    have hcard : τ.card ≤ 2 := by
      have hlt : τ.card < (Finset.univ : Finset (Fin 3)).card := Finset.card_lt_card hτsub
      have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
    rw [mem_dialogueNerveComplex_iff_mem_dialogueNerve]
    refine ⟨hτne, ?_⟩
    rcases (by omega : τ.card = 1 ∨ τ.card = 2) with h1 | h2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [singleton_mem_dialogueNerve_iff]
      exact flagCounterexample_nonempty i
    · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp h2
      exact pair_mem_dialogueNerve_flagCounterexample i j

/-- Failure of the flag property for dialogue nerves: the canonical nerve complex
`dialogueNerveComplex flagCounterexampleFamily` is not a flag complex
(`PreAbstractSimplicialComplex.IsFlag`), since all pairwise intersections are nonempty while the
triple intersection is empty. -/
theorem not_isFlag_dialogueNerveComplex_flagCounterexample :
    ¬ (dialogueNerveComplex flagCounterexampleFamily).IsFlag := by
  rw [PreAbstractSimplicialComplex.isFlag_iff_card_le_two_of_isMinimalNonFace]
  intro hflag
  have hle := hflag isMinimalNonFace_univ_flagCounterexample
  have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  omega

/-- The `AbstractSimplicialComplex` nerve of `flagCounterexampleFamily` is likewise not a flag
complex (`AbstractSimplicialComplex.IsFlag`). -/
theorem not_isFlag_dialogueNerveAbstractComplex_flagCounterexample :
    ¬ (dialogueNerveAbstractComplex flagCounterexampleFamily flagCounterexample_nonempty).IsFlag :=
  by
  rw [← AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isFlag_iff,
    dialogueNerveAbstractComplex_def]
  exact not_isFlag_dialogueNerveComplex_flagCounterexample

end Nerve

end Papers.arxiv_2506_00615

end
