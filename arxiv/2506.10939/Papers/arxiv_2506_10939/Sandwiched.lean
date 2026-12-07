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

import Papers.arxiv_2506_10939.Basic
public import Papers.arxiv_2506_10939.Reciprocal
public import Papers.arxiv_2506_10939.TSubspaces
import Mathlib.Tactic.FinCases

/-!
# Sandwiched Sets in Convergence Spaces (Section 7)

Formalization of Section 7 ("Sandwiched sets") of Bryan Castro Herrejón and Frédéric Mynard,
*On connected subsets of a convergence space* (`arXiv:2506.10939v1`):

* Definitions of sandwiched sets (`IsSandwichedBy L B A` and `IsSandwiched L B`), equality of
  closures `cl_ξ B = cl_ξ A` (`IsSandwichedBy.closure_eq`), and connectedness of `cl_ξ B`
  (`IsSandwiched.isConnectedSubset_closure`).
* The six-arrow implication diagram connecting `ξ`-connectedness, `ξ`-sandwichedness,
  `T ξ`-connectedness, `rξ`-connectedness, `rξ`-sandwichedness, and `T(rξ)`-connectedness
  (`IsConnectedSubset.isSandwiched`, `IsSandwiched.isConnectedSubset_topologicalModification`,
  `IsSandwiched.reciprocalModification`,
  `IsConnectedSubset.topologicalModification_reciprocalModification`), together with the three-way
  equivalence on `T`-subspaces (`IsTSubspace.tfae_connected_sandwiched_topologicalConnected`).
* Example `exa:Txiconnnotsandwiched`: on `Fin 4` with the pretopology `forkLimit` (`0 → 1`,
  `2 → 1`, `3 → 2`), `{0, 1, 3}` is `T ξ`-connected and `rξ`-sandwiched without being
  `ξ`-sandwiched, and `{0, 2}` is `T(rξ)`-connected without being `T ξ`-connected.
* Proposition `prop:basicsandwichedset` (parts (1)–(5)) and the final Corollary
  (`isConnectedSubset_and_isSandwiched_iteratedAdherence`) showing that every transfinite iterated
  adherence of a connected subset is both connected and sandwiched.
-/

namespace Papers.arxiv_2506_10939

public section

open Filter Set FilterConvergence

section SandwichedDefinitionsAndDiagram

variable {X : Type*}

/-- A subset `B : Set X` is *sandwiched by* `A : Set X` in `(X, L)` if `A` is `L`-connected and
`A ⊆ B ⊆ FilterConvergence.closure L A` (Castro Herrejón & Mynard, Section 7). -/
@[expose] def IsSandwichedBy (L : Filter X → Set X) (B A : Set X) : Prop :=
  IsConnectedSubset L A ∧ A ⊆ B ∧ B ⊆ FilterConvergence.closure L A

/-- Definitional unfolding of `IsSandwichedBy`. -/
lemma isSandwichedBy_def (L : Filter X → Set X) (B A : Set X) :
    IsSandwichedBy L B A = (IsConnectedSubset L A ∧ A ⊆ B ∧ B ⊆ FilterConvergence.closure L A) :=
  rfl

/-- Unfolding characterization of `IsSandwichedBy`. -/
@[grind =]
lemma isSandwichedBy_iff {L : Filter X → Set X} {B A : Set X} :
    IsSandwichedBy L B A ↔ IsConnectedSubset L A ∧ A ⊆ B ∧ B ⊆ FilterConvergence.closure L A :=
  Iff.rfl

/-- A subset `B : Set X` is *sandwiched* in `(X, L)` if there exists an `L`-connected subset `A`
such that `A ⊆ B ⊆ FilterConvergence.closure L A` (Castro Herrejón & Mynard, Section 7). -/
@[expose] def IsSandwiched (L : Filter X → Set X) (B : Set X) : Prop :=
  ∃ A : Set X, IsSandwichedBy L B A

/-- Definitional unfolding of `IsSandwiched`. -/
lemma isSandwiched_def (L : Filter X → Set X) (B : Set X) :
    IsSandwiched L B = ∃ A : Set X, IsSandwichedBy L B A :=
  rfl

/-- Unfolding characterization of `IsSandwiched`. -/
@[grind =]
lemma isSandwiched_iff {L : Filter X → Set X} {B : Set X} :
    IsSandwiched L B ↔ ∃ A : Set X, IsSandwichedBy L B A :=
  Iff.rfl

/-- If `B` is sandwiched by `A` in a Kent convergence space `(X, L)`, then `B` and `A` have the
same closure (`cl_ξ B = cl_ξ A`). -/
theorem IsSandwichedBy.closure_eq {L : Filter X → Set X} (hL : IsKentSpace L)
    {B A : Set X} (h : IsSandwichedBy L B A) :
    FilterConvergence.closure L B = FilterConvergence.closure L A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  rw [← closure_topologicalModificationTopology_eq hL B,
    ← closure_topologicalModificationTopology_eq hL A]
  refine Set.Subset.antisymm ?_ ?_
  · exact _root_.closure_minimal (by
      rw [closure_topologicalModificationTopology_eq hL A]
      exact h.2.2) isClosed_closure
  · exact _root_.closure_mono h.2.1

/-- If `B` is sandwiched in a Kent convergence space `(X, L)`, then `cl_ξ B` is `L`-connected
(Castro Herrejón & Mynard, Section 7). -/
theorem IsSandwiched.isConnectedSubset_closure {L : Filter X → Set X} (hL : IsKentSpace L)
    {B : Set X} (h : IsSandwiched L B) :
    IsConnectedSubset L (FilterConvergence.closure L B) := by
  obtain ⟨A, hAB⟩ := h
  rw [hAB.closure_eq hL]
  exact FilterConvergence.IsConnectedSubset.closure hL hAB.1

/-- Top-left horizontal arrow of the Section 7 diagram: every `L`-connected subset is
`L`-sandwiched. -/
theorem IsConnectedSubset.isSandwiched {L : Filter X → Set X} {B : Set X}
    (hB : IsConnectedSubset L B) :
    IsSandwiched L B :=
  ⟨B, hB, Set.Subset.rfl, subset_closure L B⟩

private lemma isKentSpace_topologicalModification {L : Filter X → Set X} (hL : IsKentSpace L) :
    IsKentSpace (topologicalModification L) := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  rw [← topologicalLimit_topologicalModificationTopology hL]
  exact isKentSpace_topologicalLimit

/-- Top-right horizontal arrow of the Section 7 diagram: every `L`-sandwiched subset of a Kent
convergence space `(X, L)` is `T L`-connected. -/
theorem IsSandwiched.isConnectedSubset_topologicalModification {L : Filter X → Set X}
    (hL : IsKentSpace L) {B : Set X} (hB : IsSandwiched L B) :
    IsConnectedSubset (topologicalModification L) B := by
  obtain ⟨A, hAconn, hAB, hBcl⟩ := hB
  have hAtop : IsConnectedSubset (topologicalModification L) A :=
    hAconn.mono (isFiner_topologicalModification L)
  have hBadh : B ⊆ adherence (topologicalModification L) A := by
    rw [adherence_topologicalModification hL]
    exact hBcl
  exact isConnectedSubset_of_subset_adherence (isKentSpace_topologicalModification hL)
    hAtop hAB hBadh

/-- Middle vertical arrow of the Section 7 diagram: every `L`-sandwiched subset of a Kent
convergence space `(X, L)` is `(reciprocalModification L)`-sandwiched. -/
theorem IsSandwiched.reciprocalModification {L : Filter X → Set X} (hL : IsKentSpace L)
    {B : Set X} (hB : IsSandwiched L B) :
    IsSandwiched (reciprocalModification L) B := by
  obtain ⟨A, hAconn, hAB, hBcl⟩ := hB
  refine ⟨A, (isConnectedSubset_reciprocalModification_iff hL A).mp hAconn, hAB, ?_⟩
  exact hBcl.trans (Set.subset_union_left.trans
    (closure_union_subset_closure_reciprocalModification hL A))

/-- Right vertical arrow of the Section 7 diagram: every `(topologicalModification L)`-connected
subset is `(topologicalModification (reciprocalModification L))`-connected. -/
theorem IsConnectedSubset.topologicalModification_reciprocalModification {L : Filter X → Set X}
    {B : Set X} (hB : IsConnectedSubset (topologicalModification L) B) :
    IsConnectedSubset (topologicalModification (reciprocalModification L)) B := by
  refine IsConnectedSubset.mono
    (L₂ := topologicalModification (reciprocalModification L)) (fun F x hx ↦ ?_) hB
  rw [mem_topologicalModification_iff] at hx ⊢
  intro A hAF hAclosed
  refine hx A hAF fun G hGA y hy ↦ ?_
  exact hAclosed hGA (isFiner_reciprocalModification L G hy)

/-- Equivalence of `L`-connectedness, `L`-sandwichedness, and `(topologicalModification L)`-
connectedness on `T`-subspaces of a Kent convergence space (Castro Herrejón & Mynard,
Section 7). -/
theorem IsTSubspace.tfae_connected_sandwiched_topologicalConnected {L : Filter X → Set X}
    (hL : IsKentSpace L) {B : Set X} (hB : IsTSubspace L B) :
    List.TFAE
      [IsConnectedSubset L B,
       IsSandwiched L B,
       IsConnectedSubset (topologicalModification L) B] := by
  tfae_have 1 → 2 := IsConnectedSubset.isSandwiched
  tfae_have 2 → 3 := IsSandwiched.isConnectedSubset_topologicalModification hL
  tfae_have 3 → 1 := hB.isConnectedSubset_iff.mpr
  tfae_finish

end SandwichedDefinitionsAndDiagram

section ExampleTopConnectedNotSandwiched

/-- Čech closure operator for the four-point pretopology `forkLimit` on `Fin 4`
(`0 → 1`, `2 → 1`, `3 → 2`, Castro Herrejón & Mynard, Example `exa:Txiconnnotsandwiched`). -/
def forkAdherence (S : Set (Fin 4)) : Set (Fin 4) :=
  S ∪ {y : Fin 4 | ((0 ∈ S ∨ 2 ∈ S) ∧ y = 1) ∨ (3 ∈ S ∧ y = 2)}

/-- `forkAdherence` is a Čech closure operator on `Fin 4`. -/
theorem isCechClosureOp_forkAdherence : TopologicalSpace.IsCechClosureOp forkAdherence := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨by ext y; simp [forkAdherence], fun _ _ hx ↦ Or.inl hx, fun U V ↦ Set.ext fun y ↦ ?_⟩
  simp only [forkAdherence, Set.mem_union, Set.mem_ofPred_eq]
  tauto

/-- Four-point pretopology `forkLimit` on `Fin 4` (`0 → 1`, `2 → 1`, `3 → 2`,
Castro Herrejón & Mynard, Example `exa:Txiconnnotsandwiched`). -/
def forkLimit : Filter (Fin 4) → Set (Fin 4) :=
  adherenceLimit forkAdherence

/-- `forkLimit` is a pretopological space. -/
theorem isPretopologicalSpace_forkLimit : IsPretopologicalSpace forkLimit :=
  isPretopologicalSpace_adherenceLimit isCechClosureOp_forkAdherence

/-- The adherence operator of `forkLimit` is `forkAdherence`. -/
@[simp]
theorem adherence_forkLimit : adherence forkLimit = forkAdherence :=
  adherence_adherenceLimit isCechClosureOp_forkAdherence

private lemma digraphAdj_forkLimit_iff {x y : Fin 4} :
    digraphAdj forkLimit x y ↔ y ∈ forkAdherence {x} := by
  refine ⟨fun h ↦ h {x} fun S hS ↦ ⟨x, Filter.mem_pure.mp hS, rfl⟩, fun hy S hS ↦ ?_⟩
  obtain ⟨z, hzx, hzS⟩ := hS {x} (Filter.mem_pure.mpr rfl)
  have hxS : ({x} : Set (Fin 4)) ⊆ S :=
    Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp hzx ▸ hzS)
  exact ((isCechClosureOp_iff_isAdherenceOp_and_subset.mp
    isCechClosureOp_forkAdherence).1.monotone hxS) hy

private lemma digraphAdj_forkLimit_zero_one : digraphAdj forkLimit 0 1 := by
  rw [digraphAdj_forkLimit_iff]
  simp [forkAdherence]

private lemma digraphAdj_forkLimit_two_one : digraphAdj forkLimit 2 1 := by
  rw [digraphAdj_forkLimit_iff]
  simp [forkAdherence]

private lemma digraphAdj_forkLimit_three_two : digraphAdj forkLimit 3 2 := by
  rw [digraphAdj_forkLimit_iff]
  simp [forkAdherence]

private lemma isLimitSpace_topologicalModification {X : Type*} {L : Filter X → Set X}
    (hL : IsKentSpace L) : IsLimitSpace (topologicalModification L) := by
  refine ⟨isKentSpace_topologicalModification hL, fun F G x ⟨hxF, hxG⟩ A hAFG hAclosed ↦ ?_⟩
  have hgrill : A ∈ F.grill ∨ A ∈ G.grill := by
    by_contra hnot
    push Not at hnot
    have hFc : Aᶜ ∈ F := by
      by_contra hmem
      exact hnot.1 (Filter.mem_grill_iff_compl_notMem.mpr hmem)
    have hGc : Aᶜ ∈ G := by
      by_contra hmem
      exact hnot.2 (Filter.mem_grill_iff_compl_notMem.mpr hmem)
    exact Filter.mem_grill_iff_compl_notMem.mp hAFG (Filter.mem_sup.mpr ⟨hFc, hGc⟩)
  rcases hgrill with hAF | hAG
  · exact mem_topologicalModification_iff.mp hxF A hAF hAclosed
  · exact mem_topologicalModification_iff.mp hxG A hAG hAclosed

/-- In `forkLimit` on `Fin 4`, `{0, 1, 3}` is `(topologicalModification forkLimit)`-connected
(`T ξ`-connected). -/
theorem isConnectedSubset_topologicalModification_forkLimit_abd :
    IsConnectedSubset (topologicalModification forkLimit) ({0, 1, 3} : Set (Fin 4)) := by
  let S : Set (Fin 4) := {0, 1, 3}
  have hkent : IsKentSpace (subspace (topologicalModification forkLimit) S) :=
    (isLimitSpace_topologicalModification isPretopologicalSpace_forkLimit.1).isKentSpace.subspace S
  rw [isConnectedSubset_iff, isConnected_iff_isWeaklyConnectedDigraph hkent]
  have h01 : digraphAdj (subspace (topologicalModification forkLimit) S)
      ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩ := by
    simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure]
    exact (mem_topologicalModification_pure_iff_reflTransGen
      isPretopologicalSpace_forkLimit.1).mpr
      (Relation.ReflTransGen.single digraphAdj_forkLimit_zero_one)
  have h31 : digraphAdj (subspace (topologicalModification forkLimit) S)
      ⟨3, by simp [S]⟩ ⟨1, by simp [S]⟩ := by
    simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure]
    exact (mem_topologicalModification_pure_iff_reflTransGen
      isPretopologicalSpace_forkLimit.1).mpr
      (Relation.ReflTransGen.head digraphAdj_forkLimit_three_two
        (Relation.ReflTransGen.single digraphAdj_forkLimit_two_one))
  have r01 : Relation.ReflTransGen (undirectedAdj (subspace (topologicalModification forkLimit) S))
      ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩ := Relation.ReflTransGen.single (Or.inl h01)
  have r10 : Relation.ReflTransGen (undirectedAdj (subspace (topologicalModification forkLimit) S))
      ⟨1, by simp [S]⟩ ⟨0, by simp [S]⟩ := Relation.ReflTransGen.single (Or.inr h01)
  have r31 : Relation.ReflTransGen (undirectedAdj (subspace (topologicalModification forkLimit) S))
      ⟨3, by simp [S]⟩ ⟨1, by simp [S]⟩ := Relation.ReflTransGen.single (Or.inl h31)
  have r13 : Relation.ReflTransGen (undirectedAdj (subspace (topologicalModification forkLimit) S))
      ⟨1, by simp [S]⟩ ⟨3, by simp [S]⟩ := Relation.ReflTransGen.single (Or.inr h31)
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 3 := by simpa [S] using ha
  have hb' : b = 0 ∨ b = 1 ∨ b = 3 := by simpa [S] using hb
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact r01
  · exact r01.trans r13
  · exact r10
  · exact Relation.ReflTransGen.refl
  · exact r13
  · exact r31.trans r10
  · exact r31
  · exact Relation.ReflTransGen.refl

/-- In `forkLimit` on `Fin 4`, `{0, 1, 3}` is not `forkLimit`-sandwiched. -/
theorem not_isSandwiched_forkLimit_abd :
    ¬ IsSandwiched forkLimit ({0, 1, 3} : Set (Fin 4)) := by
  rintro ⟨A, hAconn, hAsub, hAcl⟩
  have h03_not : ¬ ((0 : Fin 4) ∈ A ∧ (3 : Fin 4) ∈ A) := by
    rintro ⟨h0A, h3A⟩
    have hkent : IsKentSpace (subspace forkLimit A) :=
      isPretopologicalSpace_forkLimit.1.subspace A
    have hwc : IsWeaklyConnectedDigraph (subspace forkLimit A) :=
      (isConnected_iff_isWeaklyConnectedDigraph hkent).mp hAconn
    have hstep : ∀ x y : A, undirectedAdj (subspace forkLimit A) x y →
        x = ⟨3, h3A⟩ → y = ⟨3, h3A⟩ := by
      rintro ⟨v, hv⟩ y (hxy | hyx) hx3
      · have hv3 : v = 3 := congrArg Subtype.val hx3
        subst hv3
        simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure] at hxy
        have hy_adh : y.1 ∈ forkAdherence ({3} : Set (Fin 4)) :=
          digraphAdj_forkLimit_iff.mp hxy
        have hyA : y.1 ∈ ({0, 1, 3} : Set (Fin 4)) := hAsub y.2
        rcases y with ⟨w, hw⟩
        have hw3 : w = 3 := by
          fin_cases w <;> simp_all [forkAdherence]
        exact Subtype.ext hw3
      · have hv3 : v = 3 := congrArg Subtype.val hx3
        subst hv3
        simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure] at hyx
        have h3_adh : (3 : Fin 4) ∈ forkAdherence ({y.1} : Set (Fin 4)) :=
          digraphAdj_forkLimit_iff.mp hyx
        have hyA : y.1 ∈ ({0, 1, 3} : Set (Fin 4)) := hAsub y.2
        rcases y with ⟨w, hw⟩
        have hw3 : w = 3 := by
          fin_cases w <;> simp_all [forkAdherence]
        exact Subtype.ext hw3
    have hreach : ∀ y : A,
        Relation.ReflTransGen (undirectedAdj (subspace forkLimit A)) ⟨3, h3A⟩ y →
          y = ⟨3, h3A⟩ := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail u v _ huv ih => exact hstep u v huv ih
    have h03 : (⟨0, h0A⟩ : A) = ⟨3, h3A⟩ := hreach ⟨0, h0A⟩ (hwc ⟨3, h3A⟩ ⟨0, h0A⟩)
    have hne : (0 : Fin 4) ≠ 3 := by decide
    exact absurd (congrArg Subtype.val h03) hne
  by_cases h0A : (0 : Fin 4) ∈ A
  · have h3A : (3 : Fin 4) ∉ A := fun h3 ↦ h03_not ⟨h0A, h3⟩
    have hA01 : A ⊆ ({0, 1} : Set (Fin 4)) := by
      intro x hx
      have hx' : x = 0 ∨ x = 1 ∨ x = 3 := by simpa using hAsub hx
      rcases hx' with rfl | rfl | rfl
      · simp
      · simp
      · exact False.elim (h3A hx)
    have h01_closed : FilterConvergence.IsClosed forkLimit ({0, 1} : Set (Fin 4)) := by
      rw [isClosed_iff_adherence_subset, adherence_forkLimit]
      intro y hy
      fin_cases y <;> simp_all [forkAdherence]
    have h3_not_cl : (3 : Fin 4) ∉ FilterConvergence.closure forkLimit A := fun h3 ↦ by
      have hmem : (3 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) :=
        closure_minimal h01_closed hA01 h3
      simp at hmem
    exact h3_not_cl (hAcl (by simp))
  · have hA123 : A ⊆ ({1, 2, 3} : Set (Fin 4)) := by
      intro x hx
      have hx' : x = 0 ∨ x = 1 ∨ x = 3 := by simpa using hAsub hx
      rcases hx' with rfl | rfl | rfl
      · exact False.elim (h0A hx)
      · simp
      · simp
    have h123_closed : FilterConvergence.IsClosed forkLimit ({1, 2, 3} : Set (Fin 4)) := by
      rw [isClosed_iff_adherence_subset, adherence_forkLimit]
      intro y hy
      fin_cases y <;> simp_all [forkAdherence]
    have h0_not_cl : (0 : Fin 4) ∉ FilterConvergence.closure forkLimit A := fun h0 ↦ by
      have hmem : (0 : Fin 4) ∈ ({1, 2, 3} : Set (Fin 4)) :=
        closure_minimal h123_closed hA123 h0
      simp at hmem
    exact h0_not_cl (hAcl (by simp))

private lemma closure_reciprocalModification_forkLimit_singleton_zero :
    FilterConvergence.closure (reciprocalModification forkLimit) ({0} : Set (Fin 4)) =
      Set.univ := by
  let R := reciprocalModification forkLimit
  let C := FilterConvergence.closure R ({0} : Set (Fin 4))
  have hkent : IsKentSpace forkLimit := isPretopologicalSpace_forkLimit.1
  have hadh_sub : adherence forkLimit C ∪ upperDualAdherence forkLimit C ⊆ C := by
    rw [← adherence_reciprocalModification hkent C]
    exact isClosed_iff_adherence_subset.mp (isClosed_closure R ({0} : Set (Fin 4)))
  have h0 : (0 : Fin 4) ∈ C := subset_closure R ({0} : Set (Fin 4)) rfl
  have h1 : (1 : Fin 4) ∈ C := hadh_sub (Or.inl (by
    rw [adherence_forkLimit]
    exact Or.inr (Or.inl ⟨Or.inl h0, rfl⟩)))
  have h2 : (2 : Fin 4) ∈ C := hadh_sub (Or.inr
    ⟨1, digraphAdj_forkLimit_two_one, h1⟩)
  have h3 : (3 : Fin 4) ∈ C := hadh_sub (Or.inr
    ⟨2, digraphAdj_forkLimit_three_two, h2⟩)
  refine Set.eq_univ_of_forall fun x ↦ ?_
  fin_cases x <;> assumption

/-- In `forkLimit` on `Fin 4`, `{0, 1, 3}` is `(reciprocalModification forkLimit)`-sandwiched
(`rξ`-sandwiched). -/
theorem isSandwiched_reciprocalModification_forkLimit_abd :
    IsSandwiched (reciprocalModification forkLimit) ({0, 1, 3} : Set (Fin 4)) := by
  refine ⟨{0}, isConnectedSubset_singleton _ 0, by simp, ?_⟩
  rw [closure_reciprocalModification_forkLimit_singleton_zero]
  exact Set.subset_univ _

/-- In `forkLimit` on `Fin 4`, `{0, 2}` is
`(topologicalModification (reciprocalModification forkLimit))`-connected (`T(rξ)`-connected)
but not `(topologicalModification forkLimit)`-connected (`T ξ`-connected). -/
theorem isConnectedSubset_topologicalModification_reciprocalModification_forkLimit_ac_and_not :
    IsConnectedSubset (topologicalModification (reciprocalModification forkLimit))
      ({0, 2} : Set (Fin 4)) ∧
    ¬ IsConnectedSubset (topologicalModification forkLimit) ({0, 2} : Set (Fin 4)) := by
  refine ⟨?_, ?_⟩
  · have hsand : IsSandwiched (reciprocalModification forkLimit) ({0, 2} : Set (Fin 4)) := by
      refine ⟨{0}, isConnectedSubset_singleton _ 0, by simp, ?_⟩
      rw [closure_reciprocalModification_forkLimit_singleton_zero]
      exact Set.subset_univ _
    exact hsand.isConnectedSubset_topologicalModification
      (isKentSpace_reciprocalModification isPretopologicalSpace_forkLimit.1)
  · intro hconn
    let S : Set (Fin 4) := {0, 2}
    have hkent : IsKentSpace (subspace (topologicalModification forkLimit) S) :=
      (isLimitSpace_topologicalModification
        isPretopologicalSpace_forkLimit.1).isKentSpace.subspace S
    have hwc : IsWeaklyConnectedDigraph (subspace (topologicalModification forkLimit) S) :=
      (isConnected_iff_isWeaklyConnectedDigraph hkent).mp hconn
    have h01_closed : FilterConvergence.IsClosed forkLimit ({0, 1} : Set (Fin 4)) := by
      rw [isClosed_iff_adherence_subset, adherence_forkLimit]
      intro y hy
      fin_cases y <;> simp_all [forkAdherence]
    have h12_closed : FilterConvergence.IsClosed forkLimit ({1, 2} : Set (Fin 4)) := by
      rw [isClosed_iff_adherence_subset, adherence_forkLimit]
      intro y hy
      fin_cases y <;> simp_all [forkAdherence]
    have hadj0 : ∀ z : Fin 4, digraphAdj (topologicalModification forkLimit) 0 z →
        z ∈ ({0, 1} : Set (Fin 4)) := by
      intro z hz
      have hcl : z ∈ FilterConvergence.closure forkLimit ({0} : Set (Fin 4)) := by
        rw [← adherence_topologicalModification isPretopologicalSpace_forkLimit.1]
        exact ⟨pure 0, fun T hT ↦ ⟨0, Filter.mem_pure.mp hT, rfl⟩, hz⟩
      exact closure_minimal h01_closed (by simp) hcl
    have hadj2 : ∀ z : Fin 4, digraphAdj (topologicalModification forkLimit) 2 z →
        z ∈ ({1, 2} : Set (Fin 4)) := by
      intro z hz
      have hcl : z ∈ FilterConvergence.closure forkLimit ({2} : Set (Fin 4)) := by
        rw [← adherence_topologicalModification isPretopologicalSpace_forkLimit.1]
        exact ⟨pure 2, fun T hT ↦ ⟨2, Filter.mem_pure.mp hT, rfl⟩, hz⟩
      exact closure_minimal h12_closed (by simp) hcl
    have hstep : ∀ x y : S, undirectedAdj (subspace (topologicalModification forkLimit) S) x y →
        x = ⟨0, by simp [S]⟩ → y = ⟨0, by simp [S]⟩ := by
      rintro ⟨v, hv⟩ y (hxy | hyx) hx0
      · have hv0 : v = 0 := congrArg Subtype.val hx0
        subst hv0
        simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure] at hxy
        have hy01 : y.1 ∈ ({0, 1} : Set (Fin 4)) := hadj0 y.1 hxy
        have hyS : y.1 ∈ ({0, 2} : Set (Fin 4)) := y.2
        rcases y with ⟨w, hw⟩
        have hw0 : w = 0 := by
          fin_cases w <;> simp_all
        exact Subtype.ext hw0
      · have hv0 : v = 0 := congrArg Subtype.val hx0
        subst hv0
        simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure] at hyx
        have hyS : y.1 ∈ ({0, 2} : Set (Fin 4)) := y.2
        rcases y with ⟨w, hw⟩
        have hw0 : w = 0 := by
          fin_cases w
          · rfl
          · simp at hyS
          · have h0_12 : (0 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) := hadj2 0 hyx
            simp at h0_12
          · simp at hyS
        exact Subtype.ext hw0
    have hreach : ∀ y : S,
        Relation.ReflTransGen (undirectedAdj (subspace (topologicalModification forkLimit) S))
          ⟨0, by simp [S]⟩ y → y = ⟨0, by simp [S]⟩ := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail u v _ huv ih => exact hstep u v huv ih
    have h20 : (⟨2, by simp [S]⟩ : S) = ⟨0, by simp [S]⟩ :=
      hreach ⟨2, by simp [S]⟩ (hwc ⟨0, by simp [S]⟩ ⟨2, by simp [S]⟩)
    have hne : (2 : Fin 4) ≠ 0 := by decide
    exact absurd (congrArg Subtype.val h20) hne

/-- **Example `exa:Txiconnnotsandwiched`** (Castro Herrejón & Mynard, Section 7): in `forkLimit`
on `Fin 4`, `{0, 1, 3}` is `T ξ`-connected and `rξ`-sandwiched without being `ξ`-sandwiched,
and `{0, 2}` is `T(rξ)`-connected without being `T ξ`-connected. -/
theorem example_topologicalConnected_not_sandwiched :
    IsConnectedSubset (topologicalModification forkLimit) ({0, 1, 3} : Set (Fin 4)) ∧
    ¬ IsSandwiched forkLimit ({0, 1, 3} : Set (Fin 4)) ∧
    IsSandwiched (reciprocalModification forkLimit) ({0, 1, 3} : Set (Fin 4)) ∧
    IsConnectedSubset (topologicalModification (reciprocalModification forkLimit))
      ({0, 2} : Set (Fin 4)) ∧
    ¬ IsConnectedSubset (topologicalModification forkLimit) ({0, 2} : Set (Fin 4)) :=
  ⟨isConnectedSubset_topologicalModification_forkLimit_abd,
   not_isSandwiched_forkLimit_abd,
   isSandwiched_reciprocalModification_forkLimit_abd,
   isConnectedSubset_topologicalModification_reciprocalModification_forkLimit_ac_and_not.1,
   isConnectedSubset_topologicalModification_reciprocalModification_forkLimit_ac_and_not.2⟩

end ExampleTopConnectedNotSandwiched

section BasicSandwichedProperties

universe u

/-- **Proposition `prop:basicsandwichedset` (3a)** (Castro Herrejón & Mynard, Section 7): a
`T`-subspace that is `T ξ`-connected is `ξ`-connected. -/
theorem IsTSubspace.isConnectedSubset_of_topologicalModification {X : Type*}
    {L : Filter X → Set X} {B : Set X} (hB : IsTSubspace L B)
    (hconn : IsConnectedSubset (topologicalModification L) B) :
    IsConnectedSubset L B :=
  hB.isConnectedSubset_iff.mpr hconn

/-- **Proposition `prop:basicsandwichedset` (3b)** (Castro Herrejón & Mynard, Section 7): a
sandwiched `T`-subspace of a Kent convergence space is `ξ`-connected. -/
theorem IsTSubspace.isConnectedSubset_of_isSandwiched {X : Type*} {L : Filter X → Set X}
    (hL : IsKentSpace L) {B : Set X} (hB : IsTSubspace L B) (hSand : IsSandwiched L B) :
    IsConnectedSubset L B :=
  hB.isConnectedSubset_of_topologicalModification
    (hSand.isConnectedSubset_topologicalModification hL)

private lemma isSandwiched_directedStepLimit_zero_two :
    IsSandwiched directedStepLimit ({0, 2} : Set (Fin 3)) := by
  refine ⟨{0}, isConnectedSubset_singleton_zero_directedStepLimit, by simp, ?_⟩
  have h2 := iteratedAdherence_two_singleton_zero_directedStepLimit
  have huniv : (Set.univ : Set (Fin 3)) ⊆
      FilterConvergence.closure directedStepLimit ({0} : Set (Fin 3)) := by
    rw [← h2]
    exact iteratedAdherence_subset_closure directedStepLimit 2 ({0} : Set (Fin 3))
  exact Set.Subset.trans (Set.subset_univ _) huniv

private lemma not_isConnectedSubset_directedStepLimit_zero_two :
    ¬ IsConnectedSubset directedStepLimit ({0, 2} : Set (Fin 3)) := by
  intro hconn
  let S : Set (Fin 3) := {0, 2}
  have hkent : IsKentSpace (subspace directedStepLimit S) :=
    isPretopologicalSpace_directedStepLimit.1.subspace S
  have hwc : IsWeaklyConnectedDigraph (subspace directedStepLimit S) :=
    (isConnected_iff_isWeaklyConnectedDigraph hkent).mp hconn
  have hstep : ∀ x y : S, undirectedAdj (subspace directedStepLimit S) x y →
      x = ⟨0, by simp [S]⟩ → y = ⟨0, by simp [S]⟩ := by
    rintro ⟨v, hv⟩ y (hxy | hyx) hx0
    · have hv0 : v = 0 := congrArg Subtype.val hx0
      subst hv0
      simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure] at hxy
      have hyS : y.1 ∈ ({0, 2} : Set (Fin 3)) := y.2
      rcases y with ⟨w, hw⟩
      have hw0 : w = 0 := by
        fin_cases w
        · rfl
        · simp at hyS
        · exact False.elim (not_digraphAdj_directedStepLimit_zero_two hxy)
      exact Subtype.ext hw0
    · have hv0 : v = 0 := congrArg Subtype.val hx0
      subst hv0
      simp only [digraphAdj_iff, mem_subspace_iff, Filter.map_pure] at hyx
      have hyS : y.1 ∈ ({0, 2} : Set (Fin 3)) := y.2
      rcases y with ⟨w, hw⟩
      have hw0 : w = 0 := by
        fin_cases w
        · rfl
        · simp at hyS
        · have h20 : (0 : Fin 3) ∈ directedStepAdherence ({2} : Set (Fin 3)) :=
            hyx {2} fun T hT ↦ ⟨2, Filter.mem_pure.mp hT, rfl⟩
          simp [mem_directedStepAdherence_iff] at h20
      exact Subtype.ext hw0
  have hreach : ∀ y : S,
      Relation.ReflTransGen (undirectedAdj (subspace directedStepLimit S)) ⟨0, by simp [S]⟩ y →
        y = ⟨0, by simp [S]⟩ := by
    intro y hy
    induction hy with
    | refl => rfl
    | @tail u v _ huv ih => exact hstep u v huv ih
  have h20 : (⟨2, by simp [S]⟩ : S) = ⟨0, by simp [S]⟩ :=
    hreach ⟨2, by simp [S]⟩ (hwc ⟨0, by simp [S]⟩ ⟨2, by simp [S]⟩)
  have hne : (2 : Fin 3) ≠ 0 := by decide
  exact absurd (congrArg Subtype.val h20) hne

/-- **Proposition `prop:basicsandwichedset` (4)** (Castro Herrejón & Mynard, Section 7): there
exist sandwiched subsets that are not connected (`{0, 2}` in `directedStepLimit` on `Fin 3`) and
`T ξ`-connected subsets that are not sandwiched (`{0, 1, 3}` in `forkLimit` on `Fin 4`). -/
theorem exists_sandwiched_not_connected_and_topologicalConnected_not_sandwiched :
    (IsSandwiched directedStepLimit ({0, 2} : Set (Fin 3)) ∧
      ¬ IsConnectedSubset directedStepLimit ({0, 2} : Set (Fin 3))) ∧
    (IsConnectedSubset (topologicalModification forkLimit) ({0, 1, 3} : Set (Fin 4)) ∧
      ¬ IsSandwiched forkLimit ({0, 1, 3} : Set (Fin 4))) :=
  ⟨⟨isSandwiched_directedStepLimit_zero_two, not_isConnectedSubset_directedStepLimit_zero_two⟩,
   ⟨isConnectedSubset_topologicalModification_forkLimit_abd, not_isSandwiched_forkLimit_abd⟩⟩

/-- **Proposition `prop:basicsandwichedset` (5)** (Castro Herrejón & Mynard, Section 7): if `A`
is a `ξ`-connected subset of a Kent convergence space `(X, ξ)` and `α > 0` is an ordinal with
`⋃_{β < α} adh_{rξ}^β A ⊆ B ⊆ adh_{rξ}^α A`, then `B` is `ξ`-connected. -/
theorem isConnectedSubset_of_iUnion_iteratedAdherence_reciprocalModification
    {X : Type u} {L : Filter X → Set X} (hL : IsKentSpace L) {A B : Set X}
    (hA : IsConnectedSubset L A) {α : Ordinal.{u}} (hα : 0 < α)
    (hsub : (⋃ (β : Ordinal.{u}) (_ : β < α),
      iteratedAdherence (reciprocalModification L) β A) ⊆ B)
    (hsup : B ⊆ iteratedAdherence (reciprocalModification L) α A) :
    IsConnectedSubset L B := by
  have hLr : IsKentSpace (reciprocalModification L) := isKentSpace_reciprocalModification hL
  have hAr : IsConnectedSubset (reciprocalModification L) A :=
    (isConnectedSubset_reciprocalModification_iff hL A).mp hA
  let U : Set X :=
    ⋃ (β : Ordinal.{u}) (_ : β < α), iteratedAdherence (reciprocalModification L) β A
  have hUconn : IsConnectedSubset (reciprocalModification L) U := by
    rcases Set.eq_empty_or_nonempty A with rfl | hneA
    · have hUempty : U = ∅ := by
        ext x
        simp only [U, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro β _ hx
        have hle := iteratedAdherence_subset_closure (reciprocalModification L) β ∅ hx
        have hcl0 : FilterConvergence.closure (reciprocalModification L) ∅ = ∅ := by
          refine Set.subset_empty_iff.mp (closure_minimal ?_ (Set.empty_subset _))
          rw [isClosed_iff_adherence_subset,
            (isAdherenceOp_adherence (reciprocalModification L)).1]
        rw [hcl0] at hle
        exact hle
      rw [hUempty]
      exact isConnectedSubset_empty (reciprocalModification L)
    · let ι := {β : Ordinal.{u} // β < α}
      let C : ι → Set X := fun β ↦ iteratedAdherence (reciprocalModification L) β.1 A
      have hCconn : ∀ β : ι, IsConnectedSubset (reciprocalModification L) (C β) :=
        fun β ↦ hAr.iteratedAdherence hLr β.1
      have hCne : (⋂ β : ι, C β).Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hneA
        refine ⟨x₀, Set.mem_iInter.mpr fun β ↦ ?_⟩
        have h0 : x₀ ∈ iteratedAdherence (reciprocalModification L) 0 A := by simpa using hx₀
        exact iteratedAdherence_mono_ordinal hLr.2 (bot_le : (0 : Ordinal.{u}) ≤ β.1) A h0
      have hunion_eq : U = ⋃ β : ι, C β := by
        ext x
        simp [U, ι, C]
      rw [hunion_eq]
      exact isConnectedSubset_iUnion hCconn hCne
  have hBadh : B ⊆ adherence (reciprocalModification L) U := by
    rw [← iteratedAdherence_pos (reciprocalModification L) hα A]
    exact hsup
  exact (isConnectedSubset_reciprocalModification_iff hL B).mpr
    (isConnectedSubset_of_subset_adherence hLr hUconn hsub hBadh)

/-- Counterexample for the omitted `0 < α` condition in Proposition `prop:basicsandwichedset` (5):
when `α = 0`, `⋃_{β < 0} adh_{rξ}^β A = ∅ ⊆ {0, 2} ⊆ Set.univ = adh_{rξ}^0 Set.univ` holds for the
connected subset `Set.univ` of `directedStepLimit` on `Fin 3`, yet `{0, 2}` is not connected. -/
theorem not_isConnectedSubset_of_iUnion_iteratedAdherence_reciprocalModification_zero :
    let A : Set (Fin 3) := Set.univ
    let B : Set (Fin 3) := {0, 2}
    IsConnectedSubset directedStepLimit A ∧
      (⋃ (β : Ordinal.{0}) (_ : β < 0),
        iteratedAdherence (reciprocalModification directedStepLimit) β A) ⊆ B ∧
      B ⊆ iteratedAdherence (reciprocalModification directedStepLimit) (0 : Ordinal.{0}) A ∧
      ¬ IsConnectedSubset directedStepLimit B := by
  intro A B
  refine ⟨(isConnectedSubset_univ directedStepLimit).mpr isConnected_directedStepLimit, ?_, ?_,
    not_isConnectedSubset_directedStepLimit_zero_two⟩
  · intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨β, hβ, _⟩
    exact False.elim (not_lt_of_ge (bot_le : (0 : Ordinal.{0}) ≤ β) hβ)
  · simp [A, B]

/-- **Corollary** (Castro Herrejón & Mynard, Section 7): every transfinite iterated adherence
`adh_ξ^α A` of a `ξ`-connected subset `A` of a Kent convergence space `(X, ξ)` is both
`ξ`-connected and `ξ`-sandwiched. -/
theorem isConnectedSubset_and_isSandwiched_iteratedAdherence
    {X : Type u} {L : Filter X → Set X} (hL : IsKentSpace L) {A : Set X}
    (hA : IsConnectedSubset L A) (α : Ordinal.{u}) :
    IsConnectedSubset L (iteratedAdherence L α A) ∧
      IsSandwiched L (iteratedAdherence L α A) := by
  have hconn := isConnectedSubset_iteratedAdherence hL hA α
  exact ⟨hconn, IsConnectedSubset.isSandwiched hconn⟩

end BasicSandwichedProperties

end

end Papers.arxiv_2506_10939
