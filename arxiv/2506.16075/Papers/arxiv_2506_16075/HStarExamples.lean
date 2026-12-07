module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, M. C. Sharma, Amit
   Ujlayan, "H*-Normal Spaces and Some Related Functions", arXiv:2506.16075,
   https://arxiv.org/abs/2506.16075. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16075.HStarClosed

/-!
# Finite Counterexamples and Separation Witnesses for Generalized $H^*$-Closed Sets

This module formalizes Examples 1.5, 1.6, and 1.7 and the strictness counterexamples for Remark 1.4
of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan, *H\*-Normal Spaces and Some Related
Functions* (`arXiv:2506.16075v2`):

1. **Examples 1.5 and 1.7 (`fin4Ex15Topology`)**: on $X = \{0, 1, 2, 3\}$ (modeling
   $\{p, q, r, s\}$) with open sets $\{\emptyset, \{0\}, \{1\}, \{0, 1\}, \{0, 1, 2\}, X\}$, the
   singleton $\{2\}$ is $h$-closed, $H^*$-closed, and $gH^*$-closed without being closed.
2. **Example 1.6 (`fin5Ex16Topology`)**: on $X = \{0, 1, 2, 3, 4\}$ (modeling $\{p, q, r, s, t\}$)
   with open sets consisting of $X$ and all subsets of $\{0, 3, 4\}$, the subset $\{0, 3, 4\}$ is
   $rgh$-closed and $rgH^*$-closed (and, as proved here, also $gh$-closed, $H^*$-closed, and
   $gH^*$-closed, while failing to be $h$-closed).
3. **Remark 1.4 strictness witnesses on `Fin 3`**:
   - `(Fin 3, fin3SingleOpenTopology)`: `{1}` is $\alpha$-closed without being closed; `{0, 1}`
     is $h$-closed without being $\alpha$-closed.
   - `(Fin 3, ⊤)` (indiscrete): `{0}` is $H^*$-closed, $gh$-closed, and $gH^*$-closed without
     being $h$-closed.
   - `(Fin 3, fin3TwoOpenTopology)` (open sets `∅`, `{0, 1}`, `Set.univ`): `{0}` is $rgh$-closed
     and $rgH^*$-closed without being $gh$-closed or $gH^*$-closed (in fact, `IsRGHClosed` and
     `IsRGHStarClosed` hold universally for every subset of every topological space, as proved in
     `HClosed` and `HStarClosed`).

## Main declarations

- `Papers.arxiv_2506_16075.fin4Ex15Topology`,
  `Papers.arxiv_2506_16075.isHClosed_singleton_two_fin4Ex15`,
  `Papers.arxiv_2506_16075.isHStarClosed_singleton_two_fin4Ex15`,
  `Papers.arxiv_2506_16075.isGHStarClosed_singleton_two_fin4Ex15`,
  `Papers.arxiv_2506_16075.not_isClosed_singleton_two_fin4Ex15`
- `Papers.arxiv_2506_16075.fin5Ex16Topology`,
  `Papers.arxiv_2506_16075.hClosure_zero_three_four_fin5Ex16`,
  `Papers.arxiv_2506_16075.isGHClosed_zero_three_four_fin5Ex16`,
  `Papers.arxiv_2506_16075.isHStarClosed_zero_three_four_fin5Ex16`,
  `Papers.arxiv_2506_16075.isGHStarClosed_zero_three_four_fin5Ex16`,
  `Papers.arxiv_2506_16075.isRGHClosed_zero_three_four_fin5Ex16`,
  `Papers.arxiv_2506_16075.isRGHStarClosed_zero_three_four_fin5Ex16`,
  `Papers.arxiv_2506_16075.not_isHClosed_zero_three_four_fin5Ex16`
- `Papers.arxiv_2506_16075.fin3TwoOpenTopology`,
  `Papers.arxiv_2506_16075.isRGHClosed_singleton_zero_fin3TwoOpen`,
  `Papers.arxiv_2506_16075.isRGHStarClosed_singleton_zero_fin3TwoOpen`,
  `Papers.arxiv_2506_16075.not_isGHClosed_singleton_zero_fin3TwoOpen`,
  `Papers.arxiv_2506_16075.not_isGHStarClosed_singleton_zero_fin3TwoOpen`

## Source correspondence

- `arXiv:2506.16075v2`, Section 1, Remark 1.4 (`main.tex` lines 192–209):
  strictness witnesses separating `IsClosed`, `IsAlphaClosed`, `IsHClosed`,
  `IsHStarClosed`/`IsGHClosed`/`IsGHStarClosed`, and `IsRGHClosed`/`IsRGHStarClosed` (with
  `IsRGHClosed` and `IsRGHStarClosed` holding universally by `isRGHClosed_of_subset` and
  `isRGHStarClosed_of_subset`).
- `arXiv:2506.16075v2`, Section 1, Examples 1.5, 1.6, and 1.7 (`main.tex` lines 211–248):
  `fin4Ex15Topology`, `fin5Ex16Topology`, and their generalized closedness theorems.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section ExamplesAndWitnesses

private lemma not_isWClosed_singleton_of_open_pt {X : Type*} [TopologicalSpace X] (o x y : X)
    (ho : IsOpen ({o} : Set X))
    (hxo : ∀ O : Set X, IsOpen O → x ∈ O → o ∈ O)
    (hyx : ∀ O : Set X, IsOpen O → y ∈ O → x ∈ O)
    (hyo : y ≠ o) (hyx_ne : y ≠ x) : ¬ IsWClosed ({x} : Set X) := by
  intro hw
  let U : Set X := {o, x}
  have hU_semi : IsSemiOpen U := by
    rw [isSemiOpen_iff]
    have hint : ({o} : Set X) ⊆ interior U :=
      interior_maximal (fun z hz ↦ Or.inl (mem_singleton_iff.mp hz)) ho
    have hU_cl : U ⊆ closure ({o} : Set X) := by
      rintro z (rfl | rfl)
      · exact subset_closure rfl
      · exact mem_closure_iff.mpr fun O hO hxO ↦ ⟨o, hxo O hO hxO, rfl⟩
    exact hU_cl.trans (closure_mono hint)
  have hy_cl : y ∈ closure ({x} : Set X) :=
    mem_closure_iff.mpr fun O hO hyO ↦ ⟨x, hyx O hO hyO, rfl⟩
  rcases isWClosed_iff.mp hw U (fun z hz ↦ Or.inr (mem_singleton_iff.mp hz)) hU_semi hy_cl with
    rfl | rfl
  · exact hyo rfl
  · exact hyx_ne rfl

private lemma fin4Ex15_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = Set.univ) ↔
      (((3 : Fin 4) ∈ U → U = Set.univ) ∧
        ((2 : Fin 4) ∈ U → ({0, 1} : Set (Fin 4)) ⊆ U)) := by
  refine ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp, fun ⟨h3, h2⟩ ↦ ?_⟩
  by_cases h3U : (3 : Fin 4) ∈ U
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h3 h3U)))))
  · by_cases h2U : (2 : Fin 4) ∈ U
    · have h0U : (0 : Fin 4) ∈ U := h2 h2U (Or.inl rfl)
      have h1U : (1 : Fin 4) ∈ U := h2 h2U (Or.inr rfl)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp_all)))))
    · by_cases h0U : (0 : Fin 4) ∈ U <;> by_cases h1U : (1 : Fin 4) ∈ U <;>
        simp_all [Set.ext_iff, Fin.forall_fin_succ]

/-- The four-point topology on `Fin 4` with open sets
`{∅, {0}, {1}, {0, 1}, {0, 1, 2}, Set.univ}` (representing `{p, q, r, s}` via `0, 1, 2, 3`). -/
@[instance_reducible]
def fin4Ex15Topology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  isOpen_inter U V hU hV := by
    rw [fin4Ex15_mem_iff] at hU hV ⊢
    refine ⟨fun h3 ↦ ?_, fun h2 ↦ subset_inter (hU.2 h2.1) (hV.2 h2.2)⟩
    rw [hU.1 h3.1, hV.1 h3.2, univ_inter]
  isOpen_sUnion S hS := by
    rw [fin4Ex15_mem_iff]
    refine ⟨fun ⟨U, hUS, h3U⟩ ↦ eq_univ_of_univ_subset
      (((fin4Ex15_mem_iff.mp (hS U hUS)).1 h3U) ▸ subset_sUnion_of_mem hUS),
      fun ⟨U, hUS, h2U⟩ ↦
        ((fin4Ex15_mem_iff.mp (hS U hUS)).2 h2U).trans (subset_sUnion_of_mem hUS)⟩

lemma fin4Ex15Topology_def (U : Set (Fin 4)) :
    fin4Ex15Topology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = Set.univ) := by rfl
@[grind =] lemma isOpen_fin4Ex15Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4Ex15Topology U ↔
      U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {0, 1, 2} ∨ U = Set.univ := by rfl

/-- On `(Fin 4, fin4Ex15Topology)`, the singleton `{2}` is $h$-closed. -/
theorem isHClosed_singleton_two_fin4Ex15 : @IsHClosed (Fin 4) fin4Ex15Topology {2} := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex15Topology
  refine IsSemiClosed.isHClosed (isSemiClosed_iff_interior_closure_subset.mpr ?_)
  have hcl_sub : closure ({2} : Set (Fin 4)) ⊆ {0, 1}ᶜ := by
    refine closure_minimal (by simp) ?_
    rw [isClosed_compl_iff, isOpen_fin4Ex15Topology_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hint_empty : interior ({0, 1}ᶜ : Set (Fin 4)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hsub : interior ({0, 1}ᶜ : Set (Fin 4)) ⊆ {0, 1}ᶜ := interior_subset
    rcases fin4Ex15_mem_iff.mp (isOpen_fin4Ex15Topology_iff.mp isOpen_interior) with ⟨h3, h2⟩
    fin_cases x
    · exact hsub hx (Or.inl rfl)
    · exact hsub hx (Or.inr rfl)
    · exact hsub (h2 hx (Or.inl rfl)) (Or.inl rfl)
    · exact hsub (h3 hx ▸ mem_univ (0 : Fin 4)) (Or.inl rfl)
  exact (interior_mono hcl_sub).trans (hint_empty.symm ▸ empty_subset _)

/-- On `(Fin 4, fin4Ex15Topology)`, the singleton `{2}` is $H^*$-closed. -/
theorem isHStarClosed_singleton_two_fin4Ex15 : @IsHStarClosed (Fin 4) fin4Ex15Topology {2} := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex15Topology
  exact isHClosed_singleton_two_fin4Ex15.isHStarClosed

/-- On `(Fin 4, fin4Ex15Topology)`, the singleton `{2}` is $gH^*$-closed. -/
theorem isGHStarClosed_singleton_two_fin4Ex15 : @IsGHStarClosed (Fin 4) fin4Ex15Topology {2} := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex15Topology
  exact isHStarClosed_singleton_two_fin4Ex15.isGHStarClosed

/-- On `(Fin 4, fin4Ex15Topology)`, the singleton `{2}` is not closed. -/
theorem not_isClosed_singleton_two_fin4Ex15 : ¬ @IsClosed (Fin 4) fin4Ex15Topology {2} := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex15Topology
  intro h
  have huniv : ({2}ᶜ : Set (Fin 4)) = Set.univ :=
    (fin4Ex15_mem_iff.mp (isOpen_fin4Ex15Topology_iff.mp h.isOpen_compl)).1 (by simp)
  exact (huniv ▸ mem_univ (2 : Fin 4) : (2 : Fin 4) ∈ ({2}ᶜ : Set (Fin 4))) rfl

private lemma fin5Ex16_mem_iff {U : Set (Fin 5)} :
    (U = ∅ ∨ U = {0} ∨ U = {3} ∨ U = {4} ∨ U = {0, 3} ∨ U = {0, 4} ∨ U = {3, 4} ∨
        U = {0, 3, 4} ∨ U = Set.univ) ↔
      (U ⊆ ({0, 3, 4} : Set (Fin 5)) ∨ U = Set.univ) := by
  refine ⟨by rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [insert_subset_iff], ?_⟩
  rintro (hsub | rfl)
  · have h1U : (1 : Fin 5) ∉ U := fun h1 ↦ by simpa using hsub h1
    have h2U : (2 : Fin 5) ∉ U := fun h2 ↦ by simpa using hsub h2
    by_cases h0U : (0 : Fin 5) ∈ U <;> by_cases h3U : (3 : Fin 5) ∈ U <;>
      by_cases h4U : (4 : Fin 5) ∈ U <;> simp_all [Set.ext_iff, Fin.forall_fin_succ]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- The five-point topology on `Fin 5` with open sets consisting of `Set.univ` and all subsets of
`{0, 3, 4}` (representing `{p, q, r, s, t}` via `0, 1, 2, 3, 4`). -/
@[instance_reducible]
def fin5Ex16Topology : TopologicalSpace (Fin 5) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {3} ∨ U = {4} ∨ U = {0, 3} ∨ U = {0, 4} ∨
    U = {3, 4} ∨ U = {0, 3, 4} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  isOpen_inter U V hU hV := by
    rw [fin5Ex16_mem_iff] at hU hV ⊢
    rcases hU with hU | rfl
    · exact Or.inl (inter_subset_left.trans hU)
    · simpa using hV
  isOpen_sUnion S hS := by
    rw [fin5Ex16_mem_iff]
    by_cases huniv : Set.univ ∈ S
    · exact Or.inr (eq_univ_of_univ_subset (subset_sUnion_of_mem huniv))
    · refine Or.inl (sUnion_subset fun U hUS ↦ ?_)
      rcases fin5Ex16_mem_iff.mp (hS U hUS) with hU | rfl
      · exact hU
      · exact False.elim (huniv hUS)

lemma fin5Ex16Topology_def (U : Set (Fin 5)) :
    fin5Ex16Topology.IsOpen U = (U = ∅ ∨ U = {0} ∨ U = {3} ∨ U = {4} ∨ U = {0, 3} ∨
      U = {0, 4} ∨ U = {3, 4} ∨ U = {0, 3, 4} ∨ U = Set.univ) := by rfl
@[grind =] lemma isOpen_fin5Ex16Topology_iff {U : Set (Fin 5)} :
    @IsOpen (Fin 5) fin5Ex16Topology U ↔ U = ∅ ∨ U = {0} ∨ U = {3} ∨ U = {4} ∨ U = {0, 3} ∨
      U = {0, 4} ∨ U = {3, 4} ∨ U = {0, 3, 4} ∨ U = Set.univ := by rfl

private lemma eq_univ_of_isOpen_fin5Ex16 {O : Set (Fin 5)}
    (hO : @IsOpen (Fin 5) fin5Ex16Topology O) {x : Fin 5} (hxO : x ∈ O)
    (hx : x = 1 ∨ x = 2) : O = Set.univ := by
  rcases fin5Ex16_mem_iff.mp (isOpen_fin5Ex16Topology_iff.mp hO) with hsub | rfl
  · rcases hx with rfl | rfl <;> exact False.elim (by simpa using hsub hxO)
  · rfl

/-- On `(Fin 5, fin5Ex16Topology)`, $h\text{-}\mathrm{cl}(\{0, 3, 4\}) = \{0, 3, 4\}$. -/
theorem hClosure_zero_three_four_fin5Ex16 :
    @hClosure (Fin 5) fin5Ex16Topology {0, 3, 4} = {0, 3, 4} := by
  let _ : TopologicalSpace (Fin 5) := fin5Ex16Topology
  have h0_open : IsOpen ({0} : Set (Fin 5)) :=
    isOpen_fin5Ex16Topology_iff.mpr (Or.inr (Or.inl rfl))
  have hnw1 : ¬ IsWClosed ({1} : Set (Fin 5)) :=
    not_isWClosed_singleton_of_open_pt 0 1 2 h0_open
      (fun O hO h1O ↦ (eq_univ_of_isOpen_fin5Ex16 hO h1O (Or.inl rfl)) ▸ mem_univ _)
      (fun O hO h2O ↦ (eq_univ_of_isOpen_fin5Ex16 hO h2O (Or.inr rfl)) ▸ mem_univ _)
      (by decide) (by decide)
  have hnw2 : ¬ IsWClosed ({2} : Set (Fin 5)) :=
    not_isWClosed_singleton_of_open_pt 0 2 1 h0_open
      (fun O hO h2O ↦ (eq_univ_of_isOpen_fin5Ex16 hO h2O (Or.inr rfl)) ▸ mem_univ _)
      (fun O hO h1O ↦ (eq_univ_of_isOpen_fin5Ex16 hO h1O (Or.inl rfl)) ▸ mem_univ _)
      (by decide) (by decide)
  have hsub1 : hClosure ({0, 3, 4} : Set (Fin 5)) ⊆ ({1} : Set (Fin 5))ᶜ :=
    hClosure_minimal (by intro x hx; fin_cases x <;> simp_all)
      (isHClosed_compl_singleton_of_not_isWClosed hnw1)
  have hsub2 : hClosure ({0, 3, 4} : Set (Fin 5)) ⊆ ({2} : Set (Fin 5))ᶜ :=
    hClosure_minimal (by intro x hx; fin_cases x <;> simp_all)
      (isHClosed_compl_singleton_of_not_isWClosed hnw2)
  refine Subset.antisymm (fun x hx ↦ ?_) subset_hClosure
  have hx1 : x ≠ 1 := hsub1 hx
  have hx2 : x ≠ 2 := hsub2 hx
  fin_cases x <;> simp_all

/-- On `(Fin 5, fin5Ex16Topology)`, the subset `{0, 3, 4}` is $gh$-closed. -/
theorem isGHClosed_zero_three_four_fin5Ex16 :
    @IsGHClosed (Fin 5) fin5Ex16Topology {0, 3, 4} := by
  let _ : TopologicalSpace (Fin 5) := fin5Ex16Topology
  rw [isGHClosed_iff, hClosure_zero_three_four_fin5Ex16]
  exact fun _ hsU _ ↦ hsU

/-- On `(Fin 5, fin5Ex16Topology)`, the subset `{0, 3, 4}` is $H^*$-closed. -/
theorem isHStarClosed_zero_three_four_fin5Ex16 :
    @IsHStarClosed (Fin 5) fin5Ex16Topology {0, 3, 4} := by
  let _ : TopologicalSpace (Fin 5) := fin5Ex16Topology
  exact isGHClosed_iff_isHStarClosed.mp isGHClosed_zero_three_four_fin5Ex16

/-- On `(Fin 5, fin5Ex16Topology)`, the subset `{0, 3, 4}` is $gH^*$-closed. -/
theorem isGHStarClosed_zero_three_four_fin5Ex16 :
    @IsGHStarClosed (Fin 5) fin5Ex16Topology {0, 3, 4} := by
  let _ : TopologicalSpace (Fin 5) := fin5Ex16Topology
  exact isHStarClosed_zero_three_four_fin5Ex16.isGHStarClosed

/-- On `(Fin 5, fin5Ex16Topology)`, the subset `{0, 3, 4}` is $rgh$-closed. -/
theorem isRGHClosed_zero_three_four_fin5Ex16 :
    @IsRGHClosed (Fin 5) fin5Ex16Topology {0, 3, 4} := by
  let _ : TopologicalSpace (Fin 5) := fin5Ex16Topology
  exact isGHClosed_zero_three_four_fin5Ex16.isRGHClosed

/-- On `(Fin 5, fin5Ex16Topology)`, the subset `{0, 3, 4}` is $rgH^*$-closed. -/
theorem isRGHStarClosed_zero_three_four_fin5Ex16 :
    @IsRGHStarClosed (Fin 5) fin5Ex16Topology {0, 3, 4} := by
  let _ : TopologicalSpace (Fin 5) := fin5Ex16Topology
  exact isGHStarClosed_zero_three_four_fin5Ex16.isRGHStarClosed

/-- On `(Fin 5, fin5Ex16Topology)`, the subset `{0, 3, 4}` is not $h$-closed. -/
theorem not_isHClosed_zero_three_four_fin5Ex16 :
    ¬ @IsHClosed (Fin 5) fin5Ex16Topology {0, 3, 4} := by
  let _ : TopologicalSpace (Fin 5) := fin5Ex16Topology
  intro h
  have hopen : IsOpen ({0, 3, 4} : Set (Fin 5)) :=
    isOpen_fin5Ex16Topology_iff.mpr (fin5Ex16_mem_iff.mpr (Or.inl Subset.rfl))
  have hcl_univ : closure ({0, 3, 4} : Set (Fin 5)) = Set.univ :=
    closure_eq_univ_of_forall_isOpen fun O hO ⟨x, hxO⟩ ↦ by
      rcases fin5Ex16_mem_iff.mp (isOpen_fin5Ex16Topology_iff.mp hO) with hsub | rfl
      · exact ⟨x, hxO, hsub hxO⟩
      · exact ⟨0, mem_univ _, by simp⟩
  have hsemi_sub : semiClosure ({0, 3, 4} : Set (Fin 5)) ⊆ {0, 3, 4} :=
    isHClosed_iff.mp h {0, 3, 4} Subset.rfl hopen.isWOpen
  rw [semiClosure_eq_union_interior_closure, hcl_univ, interior_univ, union_univ] at hsemi_sub
  have h1 : (1 : Fin 5) ∈ ({0, 3, 4} : Set (Fin 5)) := hsemi_sub (mem_univ _)
  simp at h1

/-- On `(Fin 3, fin3SingleOpenTopology)`, the singleton `{1}` is $\alpha$-closed (while not closed,
separating `IsAlphaClosed` from `IsClosed`). -/
theorem isAlphaClosed_singleton_one_fin3SingleOpen :
    @IsAlphaClosed (Fin 3) fin3SingleOpenTopology {1} := by
  let _ : TopologicalSpace (Fin 3) := fin3SingleOpenTopology
  rw [isAlphaClosed_iff_closure_interior_closure_subset]
  have hcl_sub : closure ({1} : Set (Fin 3)) ⊆ {0}ᶜ := by
    refine closure_minimal (by simp) ?_
    rw [isClosed_compl_iff, isOpen_fin3SingleOpenTopology_iff]
    exact Or.inr (Or.inl rfl)
  have hint_empty : interior ({0}ᶜ : Set (Fin 3)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hsub : interior ({0}ᶜ : Set (Fin 3)) ⊆ {0}ᶜ := interior_subset
    rcases isOpen_fin3SingleOpenTopology_iff.mp isOpen_interior with hEq | hEq | hEq
    · rw [hEq] at hx; exact hx
    · exact hsub hx (by rw [hEq] at hx; exact hx)
    · exact hsub (hEq ▸ mem_univ (0 : Fin 3)) rfl
  rw [subset_empty_iff.mp ((interior_mono hcl_sub).trans hint_empty.subset), closure_empty]
  exact empty_subset _

/-- On `(Fin 3, fin3SingleOpenTopology)`, the subset `{0, 1}` is $h$-closed. -/
theorem isHClosed_zero_one_fin3SingleOpen :
    @IsHClosed (Fin 3) fin3SingleOpenTopology {0, 1} := by
  let _ : TopologicalSpace (Fin 3) := fin3SingleOpenTopology
  have hEq : ({0, 1} : Set (Fin 3)) = ({2} : Set (Fin 3))ᶜ := by ext x; fin_cases x <;> simp
  rw [hEq]
  refine isHClosed_compl_singleton_of_not_isWClosed
    (not_isWClosed_singleton_of_open_pt 0 2 1
      (isOpen_fin3SingleOpenTopology_iff.mpr (Or.inr (Or.inl rfl))) ?_ ?_ (by decide) (by decide))
  · intro O hO h2O
    rcases isOpen_fin3SingleOpenTopology_iff.mp hO with rfl | rfl | rfl
    · exact False.elim h2O
    · exact False.elim (by simp at h2O)
    · exact mem_univ _
  · intro O hO h1O
    rcases isOpen_fin3SingleOpenTopology_iff.mp hO with rfl | rfl | rfl
    · exact False.elim h1O
    · exact False.elim (by simp at h1O)
    · exact mem_univ _

/-- On `(Fin 3, fin3SingleOpenTopology)`, `{0, 1}` is not $\alpha$-closed (separating `IsHClosed`
from `IsAlphaClosed`). -/
theorem not_isAlphaClosed_zero_one_fin3SingleOpen :
    ¬ @IsAlphaClosed (Fin 3) fin3SingleOpenTopology {0, 1} := by
  let _ : TopologicalSpace (Fin 3) := fin3SingleOpenTopology
  intro h
  have hcl_univ : closure ({0, 1} : Set (Fin 3)) = Set.univ :=
    closure_eq_univ_of_forall_isOpen fun O hO ⟨x, hxO⟩ ↦ by
      rcases isOpen_fin3SingleOpenTopology_iff.mp hO with rfl | rfl | rfl
      · exact False.elim hxO
      · exact ⟨0, rfl, Or.inl rfl⟩
      · exact ⟨0, mem_univ _, Or.inl rfl⟩
  have hsub := isAlphaClosed_iff_closure_interior_closure_subset.mp h
  rw [hcl_univ, interior_univ, closure_univ] at hsub
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hsub (mem_univ _)
  simp at h2

private lemma not_isClosed_singleton_indiscrete_fin3 (x : Fin 3) :
    ¬ @IsClosed (Fin 3) ⊤ {x} := by
  intro hx
  rcases (@IndiscreteTopology.isClosed_iff (Fin 3) ⊤ inferInstance {x}).mp hx with hEq | hEq
  · exact singleton_ne_empty x hEq
  · have hmem : x + 1 ∈ ({x} : Set (Fin 3)) := hEq.symm ▸ mem_univ _
    have hne : x + 1 ≠ x := by fin_cases x <;> decide
    exact hne (mem_singleton_iff.mp hmem)

/-- On indiscrete `Fin 3`, the singleton `{0}` is $H^*$-closed. -/
theorem isHStarClosed_singleton_zero_indiscrete_fin3 : @IsHStarClosed (Fin 3) ⊤ {0} := by
  let _ : TopologicalSpace (Fin 3) := ⊤
  have hEq : ({0} : Set (Fin 3)) = ({1} : Set (Fin 3))ᶜ ∩ ({2} : Set (Fin 3))ᶜ := by
    ext x; fin_cases x <;> simp
  rw [hEq]
  exact (isHStarClosed_compl_singleton_of_not_isClosed
    (not_isClosed_singleton_indiscrete_fin3 1)).inter
    (isHStarClosed_compl_singleton_of_not_isClosed (not_isClosed_singleton_indiscrete_fin3 2))

/-- On indiscrete `Fin 3`, the singleton `{0}` is $gh$-closed. -/
theorem isGHClosed_singleton_zero_indiscrete_fin3 : @IsGHClosed (Fin 3) ⊤ {0} := by
  let _ : TopologicalSpace (Fin 3) := ⊤
  exact isHStarClosed_singleton_zero_indiscrete_fin3.isGHClosed

/-- On indiscrete `Fin 3`, the singleton `{0}` is $gH^*$-closed. -/
theorem isGHStarClosed_singleton_zero_indiscrete_fin3 : @IsGHStarClosed (Fin 3) ⊤ {0} := by
  let _ : TopologicalSpace (Fin 3) := ⊤
  exact isHStarClosed_singleton_zero_indiscrete_fin3.isGHStarClosed

/-- On indiscrete `Fin 3`, `{0}` is not $h$-closed (separating `IsHStarClosed`, `IsGHClosed`, and
`IsGHStarClosed` from `IsHClosed`). -/
theorem not_isHClosed_singleton_zero_indiscrete_fin3 : ¬ @IsHClosed (Fin 3) ⊤ {0} := by
  let _ : TopologicalSpace (Fin 3) := ⊤
  intro h
  have hw2 : IsWClosed ({2} : Set (Fin 3)) := isWClosed_iff.mpr fun U h2U hU ↦ by
    rcases (@IndiscreteTopology.isOpen_iff (Fin 3) ⊤ inferInstance (interior U)).mp
        isOpen_interior with hint | hint
    · have hsub := isSemiOpen_iff.mp hU
      rw [hint, closure_empty] at hsub
      exact False.elim (hsub (h2U rfl))
    · exact (subset_univ _).trans (eq_univ_of_univ_subset (hint ▸ interior_subset)).symm.subset
  have hcl0 : closure ({0} : Set (Fin 3)) = Set.univ :=
    closure_eq_univ_of_forall_isOpen fun O hO ⟨x, hxO⟩ ↦ by
      rcases (@IndiscreteTopology.isOpen_iff (Fin 3) ⊤ inferInstance O).mp hO with rfl | rfl
      · exact False.elim hxO
      · exact ⟨0, mem_univ _, rfl⟩
  have hsemi_sub : semiClosure ({0} : Set (Fin 3)) ⊆ ({2} : Set (Fin 3))ᶜ :=
    isHClosed_iff.mp h ({2} : Set (Fin 3))ᶜ (by simp) (isWOpen_compl_iff.mpr hw2)
  rw [semiClosure_eq_union_interior_closure, hcl0, interior_univ, union_univ] at hsemi_sub
  exact hsemi_sub (mem_univ (2 : Fin 3)) rfl

/-- The three-point topology on `Fin 3` whose open sets are `∅`, `{0, 1}`, and `Set.univ`. -/
@[instance_reducible]
def fin3TwoOpenTopology : TopologicalSpace (Fin 3) where
  IsOpen U := U = ∅ ∨ U = {0, 1} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl
    · simp
    · rcases hV with rfl | rfl | rfl <;> simp
    · simpa using hV
  isOpen_sUnion S hS := by
    by_cases huniv : Set.univ ∈ S
    · exact Or.inr (Or.inr (eq_univ_of_univ_subset (subset_sUnion_of_mem huniv)))
    · by_cases h01 : ({0, 1} : Set (Fin 3)) ∈ S
      · refine Or.inr (Or.inl (Subset.antisymm (sUnion_subset fun U hUS ↦ ?_)
          (subset_sUnion_of_mem h01)))
        rcases hS U hUS with rfl | rfl | rfl
        · exact empty_subset _
        · exact Subset.rfl
        · exact False.elim (huniv hUS)
      · refine Or.inl (eq_empty_iff_forall_notMem.mpr fun x ⟨U, hUS, hxU⟩ ↦ ?_)
        rcases hS U hUS with rfl | rfl | rfl <;> solve_by_elim

lemma fin3TwoOpenTopology_def (U : Set (Fin 3)) :
    fin3TwoOpenTopology.IsOpen U = (U = ∅ ∨ U = {0, 1} ∨ U = Set.univ) := by rfl
@[grind =] lemma isOpen_fin3TwoOpenTopology_iff {U : Set (Fin 3)} :
    @IsOpen (Fin 3) fin3TwoOpenTopology U ↔ U = ∅ ∨ U = {0, 1} ∨ U = Set.univ := by rfl

private lemma closure_zero_fin3TwoOpen :
    @closure (Fin 3) fin3TwoOpenTopology {0} = Set.univ := by
  let _ : TopologicalSpace (Fin 3) := fin3TwoOpenTopology
  refine closure_eq_univ_of_forall_isOpen fun O hO ⟨x, hxO⟩ ↦ ?_
  rcases isOpen_fin3TwoOpenTopology_iff.mp hO with rfl | rfl | rfl
  · exact False.elim hxO
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨0, mem_univ _, rfl⟩

private lemma eq_empty_or_univ_of_isRegularOpen_fin3TwoOpen {U : Set (Fin 3)}
    (hU : @IsRegularOpen (Fin 3) fin3TwoOpenTopology U) : U = ∅ ∨ U = Set.univ := by
  let _ : TopologicalSpace (Fin 3) := fin3TwoOpenTopology
  rcases isOpen_fin3TwoOpenTopology_iff.mp hU.isOpen with rfl | rfl | rfl
  · exact Or.inl rfl
  · have hcl : closure ({0, 1} : Set (Fin 3)) = Set.univ :=
      eq_univ_of_univ_subset (closure_zero_fin3TwoOpen ▸ closure_mono (by simp))
    have hEq : ({0, 1} : Set (Fin 3)) = Set.univ := by
      rw [← hU.interior_closure, hcl, interior_univ]
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hEq ▸ mem_univ _
    simp at h2
  · exact Or.inr rfl

/-- On `(Fin 3, fin3TwoOpenTopology)`, the singleton `{0}` is $rgh$-closed. -/
theorem isRGHClosed_singleton_zero_fin3TwoOpen :
    @IsRGHClosed (Fin 3) fin3TwoOpenTopology {0} := by
  let _ : TopologicalSpace (Fin 3) := fin3TwoOpenTopology
  rw [isRGHClosed_iff]
  intro U h0U hU
  rcases eq_empty_or_univ_of_isRegularOpen_fin3TwoOpen
      (isRegularHOpen_iff_isRegularOpen.mp hU) with rfl | rfl
  · exact False.elim (h0U rfl)
  · exact subset_univ _

/-- On `(Fin 3, fin3TwoOpenTopology)`, the singleton `{0}` is $rgH^*$-closed. -/
theorem isRGHStarClosed_singleton_zero_fin3TwoOpen :
    @IsRGHStarClosed (Fin 3) fin3TwoOpenTopology {0} := by
  let _ : TopologicalSpace (Fin 3) := fin3TwoOpenTopology
  exact isRGHClosed_singleton_zero_fin3TwoOpen.isRGHStarClosed

/-- On `(Fin 3, fin3TwoOpenTopology)`, `{0}` is not $gh$-closed (separating `IsRGHClosed` and
`IsRGHStarClosed` from `IsGHClosed` and `IsGHStarClosed`). -/
theorem not_isGHClosed_singleton_zero_fin3TwoOpen :
    ¬ @IsGHClosed (Fin 3) fin3TwoOpenTopology {0} := by
  let _ : TopologicalSpace (Fin 3) := fin3TwoOpenTopology
  intro h
  have h01_open : IsOpen ({0, 1} : Set (Fin 3)) :=
    isOpen_fin3TwoOpenTopology_iff.mpr (Or.inr (Or.inl rfl))
  have hhcl_sub : hClosure ({0} : Set (Fin 3)) ⊆ {0, 1} :=
    isGHClosed_iff.mp h {0, 1} (by simp) (IsOpen.isHOpen h01_open)
  have h2_mem : (2 : Fin 3) ∈ hClosure ({0} : Set (Fin 3)) := by
    rw [hClosure_def]
    refine mem_sInter.mpr fun F ⟨hF, h0F⟩ ↦ ?_
    by_contra h2F
    have hF_sub : F ⊆ {0, 1} := fun x hxF ↦ by
      fin_cases x <;> simp_all
    have hsemi_sub : semiClosure F ⊆ {0, 1} :=
      isHClosed_iff.mp hF {0, 1} hF_sub h01_open.isWOpen
    have hsemi0 : semiClosure ({0} : Set (Fin 3)) = Set.univ := by
      rw [semiClosure_eq_union_interior_closure, closure_zero_fin3TwoOpen, interior_univ,
        union_univ]
    have h201 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) :=
      (hsemi0 ▸ (semiClosure_mono h0F).trans hsemi_sub) (mem_univ _)
    simp at h201
  have h201 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hhcl_sub h2_mem
  simp at h201

/-- On `(Fin 3, fin3TwoOpenTopology)`, the singleton `{0}` is not $gH^*$-closed. -/
theorem not_isGHStarClosed_singleton_zero_fin3TwoOpen :
    ¬ @IsGHStarClosed (Fin 3) fin3TwoOpenTopology {0} := by
  let _ : TopologicalSpace (Fin 3) := fin3TwoOpenTopology
  intro h
  exact not_isGHClosed_singleton_zero_fin3TwoOpen
    (isGHClosed_iff_isHStarClosed.mpr (isGHStarClosed_iff_isHStarClosed.mp h))

end ExamplesAndWitnesses

end Papers.arxiv_2506_16075
