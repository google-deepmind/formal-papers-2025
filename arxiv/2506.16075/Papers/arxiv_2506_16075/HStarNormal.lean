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
# $H^*$-Normal Topological Spaces: Hierarchy, Witnesses, and Characterizations

This module formalizes Definition 1.8, Remark 1.9, Example 1.10, and Theorem 1.11 of Neeraj Kumar
Tomar, M. C. Sharma, and Amit Ujlayan, *H\*-Normal Spaces and Some Related Functions*
(`arXiv:2506.16075v2`):

1. **$H^*$-normal spaces (`IsHStarNormalSpace`)**: topological spaces in which any two disjoint
   closed subsets are separated by disjoint $H^*$-open neighborhoods (Definition 1.8).
2. **Separation hierarchy (Remark 1.9)**:
   - Every normal space is $g$-normal, and every $g$-normal space is $H^*$-normal
     (`IsGClosed.isHStarClosed`, `IsGOpen.isHStarOpen`, `IsGNormalSpace.toIsHStarNormalSpace`,
     `NormalSpace.toIsHStarNormalSpace`).
   - Strictness witness `fin4HStarNormalNotNormalTopology` on `Fin 4`: a space that is
     $H^*$-normal (`isHStarNormalSpace_fin4HStarNormalNotNormal`) while failing to be normal
     (`not_normalSpace_fin4HStarNormalNotNormal`) or $g$-normal
     (`not_isGNormalSpace_fin4HStarNormalNotNormal`), paired with `fin3VeeTopology` failing
     $H^*$-normality (`not_isHStarNormalSpace_fin3Vee`).
3. **Example 1.10 (`fin4Ex10Topology`)**: the four-point space
   $\{0, 1, 2, 3\}$ with open sets
   $\{\emptyset, \{0\}, \{1\}, \{0, 1\}, \{2, 3\}, \{0, 2, 3\}, \{1, 2, 3\}, X\}$ is normal,
   $g$-normal, and $H^*$-normal.
4. **Characterization theorem (`isHStarNormalSpace_tfae`, Theorem 1.11)**: equivalence between
   $H^*$-normality, shrinking of binary open covers to $H^*$-closed covers, and interpolation of an
   $H^*$-open set $Q$ with $J \subseteq Q \subseteq H^*\text{-}\mathrm{cl}(Q) \subseteq K$ between
   any closed $J$ and open $K \supseteq J$.

## Main declarations

- `Papers.arxiv_2506_16075.IsHStarNormalSpace`,
  `Papers.arxiv_2506_16075.isHStarNormalSpace_def`,
  `Papers.arxiv_2506_16075.isHStarNormalSpace_iff`
- `Papers.arxiv_2506_16075.IsGClosed.isHStarClosed`,
  `Papers.arxiv_2506_16075.IsGOpen.isHStarOpen`,
  `Papers.arxiv_2506_16075.IsGNormalSpace.toIsHStarNormalSpace`,
  `Papers.arxiv_2506_16075.NormalSpace.toIsHStarNormalSpace`
- `Papers.arxiv_2506_16075.fin4HStarNormalNotNormalTopology`,
  `Papers.arxiv_2506_16075.isHStarNormalSpace_fin4HStarNormalNotNormal`,
  `Papers.arxiv_2506_16075.not_normalSpace_fin4HStarNormalNotNormal`,
  `Papers.arxiv_2506_16075.not_isGNormalSpace_fin4HStarNormalNotNormal`,
  `Papers.arxiv_2506_16075.not_exists_isGNormalSpace_not_normalSpace`,
  `Papers.arxiv_2506_16075.not_isHStarNormalSpace_fin3Vee`
- `Papers.arxiv_2506_16075.fin4Ex10Topology`,
  `Papers.arxiv_2506_16075.normalSpace_fin4Ex10`,
  `Papers.arxiv_2506_16075.isGNormalSpace_fin4Ex10`,
  `Papers.arxiv_2506_16075.isHStarNormalSpace_fin4Ex10`,
  `Papers.arxiv_2506_16075.not_isClosed_singleton_three_fin4Ex10`
- `Papers.arxiv_2506_16075.isHStarNormalSpace_tfae`,
  `Papers.arxiv_2506_16075.isHStarNormalSpace_iff_closed_cover`,
  `Papers.arxiv_2506_16075.isHStarNormalSpace_iff_between`

## Source correspondence

- `arXiv:2506.16075v2`, Section 1, Definition 1.8 (`main.tex` lines 252–254):
  `IsHStarNormalSpace`, `isHStarNormalSpace_def`, `isHStarNormalSpace_iff`.
- `arXiv:2506.16075v2`, Section 1, Remark 1.9 (`main.tex` lines 255–268):
  `NormalSpace.toIsHStarNormalSpace`, `IsGNormalSpace.toIsHStarNormalSpace`,
  `fin4HStarNormalNotNormalTopology`, `isHStarNormalSpace_fin4HStarNormalNotNormal`,
  `not_normalSpace_fin4HStarNormalNotNormal`, `not_isGNormalSpace_fin4HStarNormalNotNormal`,
  `not_exists_isGNormalSpace_not_normalSpace`.
- `arXiv:2506.16075v2`, Section 1, Example 1.10 (`main.tex` lines 270–280):
  `fin4Ex10Topology`, `normalSpace_fin4Ex10`, `isGNormalSpace_fin4Ex10`,
  `isHStarNormalSpace_fin4Ex10`, `not_isClosed_singleton_three_fin4Ex10`.
- `arXiv:2506.16075v2`, Section 1, Theorem 1.11 (`main.tex` lines 282–310):
  `isHStarNormalSpace_tfae`, `isHStarNormalSpace_iff_closed_cover`,
  `isHStarNormalSpace_iff_between`.
-/

public section

namespace Papers.arxiv_2506_16075

open Set TopologicalSpace

section HStarNormal

/-- A topological space $X$ is **$H^*$-normal** if any two disjoint closed subsets
$A, B \subseteq X$ are contained in disjoint $H^*$-open subsets $U, V \subseteq X$. -/
class IsHStarNormalSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any two disjoint closed sets admit disjoint $H^*$-open neighborhoods. -/
  hStarNormal : ∀ s t : Set X, IsClosed s → IsClosed t → Disjoint s t →
    ∃ u v : Set X, IsHStarOpen u ∧ IsHStarOpen v ∧ s ⊆ u ∧ t ⊆ v ∧ Disjoint u v

/-- Explicit equational unfolding of `IsHStarNormalSpace`. -/
lemma isHStarNormalSpace_def (X : Type*) [TopologicalSpace X] :
    IsHStarNormalSpace X =
      (∀ s t : Set X, IsClosed s → IsClosed t → Disjoint s t →
        ∃ u v : Set X, IsHStarOpen u ∧ IsHStarOpen v ∧ s ⊆ u ∧ t ⊆ v ∧ Disjoint u v) :=
  propext ⟨fun h ↦ h.hStarNormal, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `IsHStarNormalSpace`. -/
@[simp, grind =]
lemma isHStarNormalSpace_iff {X : Type*} [TopologicalSpace X] :
    IsHStarNormalSpace X ↔
      ∀ s t : Set X, IsClosed s → IsClosed t → Disjoint s t →
        ∃ u v : Set X, IsHStarOpen u ∧ IsHStarOpen v ∧ s ⊆ u ∧ t ⊆ v ∧ Disjoint u v :=
  ⟨fun h ↦ h.hStarNormal, fun h ↦ ⟨h⟩⟩

/-- Every $g$-closed subset of a topological space is $H^*$-closed. -/
theorem IsGClosed.isHStarClosed {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsGClosed s) : IsHStarClosed s :=
  isHStarGClosed_iff_isHStarClosed.mp
    (isHStarGClosed_iff.mpr fun U hsU hU ↦
      hStarClosure_subset_closure.trans (isGClosed_iff.mp hs U hsU hU))

/-- Every $g$-open subset of a topological space is $H^*$-open. -/
theorem IsGOpen.isHStarOpen {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsGOpen s) : IsHStarOpen s :=
  isHStarOpen_iff.mpr (IsGClosed.isHStarClosed (isGOpen_iff.mp hs))

/-- Every $g$-normal topological space is $H^*$-normal. -/
theorem IsGNormalSpace.toIsHStarNormalSpace {X : Type*} [TopologicalSpace X]
    [IsGNormalSpace X] : IsHStarNormalSpace X :=
  isHStarNormalSpace_iff.mpr fun s t hs ht hst ↦ by
    obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := IsGNormalSpace.gNormal s t hs ht hst
    exact ⟨u, v, IsGOpen.isHStarOpen hu, IsGOpen.isHStarOpen hv, hsu, htv, huv⟩

/-- Every normal topological space is $H^*$-normal. -/
theorem NormalSpace.toIsHStarNormalSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] : IsHStarNormalSpace X := by
  have : IsGNormalSpace X := NormalSpace.toIsGNormalSpace
  exact IsGNormalSpace.toIsHStarNormalSpace

/-- Equivalence of conditions (1)–(3) in Theorem 1.11 for $H^*$-normal spaces:
(1) $X$ is $H^*$-normal;
(2) every binary open cover $Q \cup R = X$ admits an $H^*$-closed shrinking $D \subseteq Q$,
$E \subseteq R$ with $D \cup E = X$;
(3) for every closed $J \subseteq K$ with $K$ open, there exists $Q \in H^*O(X)$ with
$J \subseteq Q \subseteq H^*\text{-}\mathrm{cl}(Q) \subseteq K$. -/
theorem isHStarNormalSpace_tfae (X : Type*) [TopologicalSpace X] :
    [
      IsHStarNormalSpace X,
      ∀ Q R : Set X, IsOpen Q → IsOpen R → Q ∪ R = Set.univ →
        ∃ D E : Set X, IsHStarClosed D ∧ IsHStarClosed E ∧ D ⊆ Q ∧ E ⊆ R ∧ D ∪ E = Set.univ,
      ∀ J K : Set X, IsClosed J → IsOpen K → J ⊆ K →
        ∃ Q : Set X, IsHStarOpen Q ∧ J ⊆ Q ∧ hStarClosure Q ⊆ K
    ].TFAE := by
  tfae_have 1 → 2 := by
    intro hX Q R hQ hR hQR
    have hdisj : Disjoint Qᶜ Rᶜ := disjoint_left.mpr fun x hxQ hxR ↦ by
      have hx : x ∈ Q ∪ R := hQR.symm ▸ mem_univ x
      rcases hx with h1 | h2
      · exact hxQ h1
      · exact hxR h2
    obtain ⟨Q₁, R₁, hQ₁, hR₁, hsub₁, hsub₂, hdisj₁⟩ :=
      hX.hStarNormal Qᶜ Rᶜ hQ.isClosed_compl hR.isClosed_compl hdisj
    refine ⟨Q₁ᶜ, R₁ᶜ, isHStarOpen_iff.mp hQ₁, isHStarOpen_iff.mp hR₁,
      fun x hx ↦ by by_contra hx₁; exact hx (hsub₁ hx₁),
      fun x hx ↦ by by_contra hx₂; exact hx (hsub₂ hx₂), ?_⟩
    rw [← compl_inter, hdisj₁.inter_eq, compl_empty]
  tfae_have 2 → 3 := by
    intro hcov J K hJ hK hJK
    have hunion : Jᶜ ∪ K = Set.univ := by
      ext x
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hxJ : x ∈ J
      · exact Or.inr (hJK hxJ)
      · exact Or.inl hxJ
    obtain ⟨M₁, M₂, hM₁, hM₂, hsub₁, hsub₂, hM₁₂⟩ :=
      hcov Jᶜ K hJ.isOpen_compl hK hunion
    refine ⟨M₁ᶜ, isHStarOpen_compl_iff.mpr hM₁, fun x hx hx₁ ↦ hsub₁ hx₁ hx, ?_⟩
    have hsub_compl : M₁ᶜ ⊆ M₂ := fun x hx ↦ by
      have hx_or : x ∈ M₁ ∪ M₂ := hM₁₂.symm ▸ mem_univ x
      rcases hx_or with h1 | h2
      · exact False.elim (hx h1)
      · exact h2
    exact (hStarClosure_minimal hsub_compl hM₂).trans hsub₂
  tfae_have 3 → 1 := by
    intro hbet
    refine ⟨fun J₁ J₂ hJ₁ hJ₂ hdisj ↦ ?_⟩
    obtain ⟨Q, hQ, hJ₁Q, hclQ⟩ :=
      hbet J₁ J₂ᶜ hJ₁ hJ₂.isOpen_compl hdisj.subset_compl_right
    refine ⟨Q, (hStarClosure Q)ᶜ, hQ, isHStarOpen_compl_iff.mpr isHStarClosed_hStarClosure,
      hJ₁Q, fun x hx hcl ↦ hclQ hcl hx,
      disjoint_left.mpr fun x hx hcl ↦ hcl (subset_hStarClosure hx)⟩
  tfae_finish

/-- Characterization of $H^*$-normality via $H^*$-closed shrinkings of binary open covers. -/
theorem isHStarNormalSpace_iff_closed_cover {X : Type*} [TopologicalSpace X] :
    IsHStarNormalSpace X ↔
      ∀ Q R : Set X, IsOpen Q → IsOpen R → Q ∪ R = Set.univ →
        ∃ D E : Set X, IsHStarClosed D ∧ IsHStarClosed E ∧ D ⊆ Q ∧ E ⊆ R ∧ D ∪ E = Set.univ :=
  (isHStarNormalSpace_tfae X) _ (by simp) _ (by simp)

/-- Characterization of $H^*$-normality via intermediate $H^*$-open sets with $H^*$-closures. -/
theorem isHStarNormalSpace_iff_between {X : Type*} [TopologicalSpace X] :
    IsHStarNormalSpace X ↔
      ∀ J K : Set X, IsClosed J → IsOpen K → J ⊆ K →
        ∃ Q : Set X, IsHStarOpen Q ∧ J ⊆ Q ∧ hStarClosure Q ⊆ K :=
  (isHStarNormalSpace_tfae X) _ (by simp) _ (by simp)

end HStarNormal

section Witnesses

private lemma fin4HStarNormal_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ) ↔
      (U = ∅ ∨ ((0 : Fin 4) ∈ U ∧ ((2 : Fin 4) ∈ U ↔ (3 : Fin 4) ∈ U))) := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro (rfl | ⟨h0, h23⟩)
    · exact Or.inl rfl
    · by_cases h1 : (1 : Fin 4) ∈ U <;> by_cases h2 : (2 : Fin 4) ∈ U
      · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
        have hEq : U = Set.univ := by ext x; fin_cases x <;> simp_all
        exact Or.inr (Or.inr (Or.inr (Or.inr hEq)))
      · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
        have hEq : U = {0, 1} := by ext x; fin_cases x <;> simp_all
        exact Or.inr (Or.inr (Or.inl hEq))
      · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
        have hEq : U = {0, 2, 3} := by ext x; fin_cases x <;> simp_all
        exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
      · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
        have hEq : U = {0} := by ext x; fin_cases x <;> simp_all
        exact Or.inr (Or.inl hEq)

/-- A four-point topology on `Fin 4` with open sets
`{∅, {0}, {0, 1}, {0, 2, 3}, Set.univ}`, separating $H^*$-normality from $g$-normality and
normality (Remark 1.9). -/
@[expose, instance_reducible]
def fin4HStarNormalNotNormalTopology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter U V hU hV := by
    rw [fin4HStarNormal_mem_iff] at hU hV ⊢
    rcases hU with rfl | ⟨h0U, h23U⟩
    · exact Or.inl (empty_inter V)
    · rcases hV with rfl | ⟨h0V, h23V⟩
      · exact Or.inl (inter_empty U)
      · exact Or.inr ⟨⟨h0U, h0V⟩, ⟨fun ⟨h2U, h2V⟩ ↦ ⟨h23U.mp h2U, h23V.mp h2V⟩,
          fun ⟨h3U, h3V⟩ ↦ ⟨h23U.mpr h3U, h23V.mpr h3V⟩⟩⟩
  isOpen_sUnion S hS := by
    rw [fin4HStarNormal_mem_iff]
    by_cases hne : ∃ U ∈ S, U ≠ ∅
    · obtain ⟨U₀, hU₀S, hU₀ne⟩ := hne
      rcases (fin4HStarNormal_mem_iff.mp (hS U₀ hU₀S)) with rfl | ⟨h0U₀, _⟩
      · exact False.elim (hU₀ne rfl)
      · refine Or.inr ⟨⟨U₀, hU₀S, h0U₀⟩, ⟨fun ⟨U, hUS, h2U⟩ ↦ ?_,
          fun ⟨U, hUS, h3U⟩ ↦ ?_⟩⟩
        · rcases fin4HStarNormal_mem_iff.mp (hS U hUS) with rfl | ⟨_, h23⟩
          · exact False.elim h2U
          · exact ⟨U, hUS, h23.mp h2U⟩
        · rcases fin4HStarNormal_mem_iff.mp (hS U hUS) with rfl | ⟨_, h23⟩
          · exact False.elim h3U
          · exact ⟨U, hUS, h23.mpr h3U⟩
    · push Not at hne
      exact Or.inl (sUnion_eq_empty.mpr hne)

lemma fin4HStarNormalNotNormalTopology_def (U : Set (Fin 4)) :
    fin4HStarNormalNotNormalTopology.IsOpen U =
      (U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ) := rfl
@[grind =] lemma isOpen_fin4HStarNormalNotNormalTopology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4HStarNormalNotNormalTopology U ↔
      U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = {0, 2, 3} ∨ U = Set.univ := Iff.rfl

private lemma not_isClosed_two_fin4HStarNormalNotNormal :
    ¬ @IsClosed (Fin 4) fin4HStarNormalNotNormalTopology {2} := by
  let _ : TopologicalSpace (Fin 4) := fin4HStarNormalNotNormalTopology
  intro h
  rcases fin4HStarNormal_mem_iff.mp
      (isOpen_fin4HStarNormalNotNormalTopology_iff.mp h.isOpen_compl) with hEq | ⟨_, h23⟩
  · have h0 : (0 : Fin 4) ∈ ({2}ᶜ : Set (Fin 4)) := by simp
    rw [hEq] at h0
    exact h0
  · exact h23.mpr (by simp) rfl

private lemma not_isClosed_three_fin4HStarNormalNotNormal :
    ¬ @IsClosed (Fin 4) fin4HStarNormalNotNormalTopology {3} := by
  let _ : TopologicalSpace (Fin 4) := fin4HStarNormalNotNormalTopology
  intro h
  rcases fin4HStarNormal_mem_iff.mp
      (isOpen_fin4HStarNormalNotNormalTopology_iff.mp h.isOpen_compl) with hEq | ⟨_, h23⟩
  · have h0 : (0 : Fin 4) ∈ ({3}ᶜ : Set (Fin 4)) := by simp
    rw [hEq] at h0
    exact h0
  · exact h23.mp (by simp) rfl

private lemma fin4HStarNormal_closed_cases {A : Set (Fin 4)}
    (hAc : Aᶜ = ∅ ∨ Aᶜ = {0} ∨ Aᶜ = {0, 1} ∨ Aᶜ = {0, 2, 3} ∨ Aᶜ = Set.univ) :
    A = Set.univ ∨ A = {1, 2, 3} ∨ A = {2, 3} ∨ A = {1} ∨ A = ∅ := by
  have hA : A = (Aᶜ)ᶜ := (compl_compl A).symm
  rw [hA]
  rcases hAc with h | h | h | h | h
  · exact Or.inl (by rw [h, compl_empty])
  · refine Or.inr (Or.inl (by rw [h]; ext x; fin_cases x <;> simp))
  · refine Or.inr (Or.inr (Or.inl (by rw [h]; ext x; fin_cases x <;> simp)))
  · refine Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; ext x; fin_cases x <;> simp))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h, compl_univ]))))

/-- `(Fin 4, fin4HStarNormalNotNormalTopology)` is $H^*$-normal. -/
theorem isHStarNormalSpace_fin4HStarNormalNotNormal :
    @IsHStarNormalSpace (Fin 4) fin4HStarNormalNotNormalTopology := by
  let _ : TopologicalSpace (Fin 4) := fin4HStarNormalNotNormalTopology
  have h01_hclosed : IsHStarClosed ({0, 1} : Set (Fin 4)) := by
    have hEq : ({0, 1} : Set (Fin 4)) = ({2} : Set (Fin 4))ᶜ ∩ ({3} : Set (Fin 4))ᶜ := by
      ext x; fin_cases x <;> simp
    rw [hEq]
    exact (isHStarClosed_compl_singleton_of_not_isClosed
      not_isClosed_two_fin4HStarNormalNotNormal).inter
      (isHStarClosed_compl_singleton_of_not_isClosed not_isClosed_three_fin4HStarNormalNotNormal)
  have h23_hopen : IsHStarOpen ({2, 3} : Set (Fin 4)) := by
    have hEq : ({2, 3} : Set (Fin 4))ᶜ = ({0, 1} : Set (Fin 4)) := by
      ext x; fin_cases x <;> simp
    rw [isHStarOpen_iff, hEq]
    exact h01_hclosed
  have h01_hopen : IsHStarOpen ({0, 1} : Set (Fin 4)) := by
    have hEq : ({0, 1} : Set (Fin 4))ᶜ = ({2, 3} : Set (Fin 4)) := by
      ext x; fin_cases x <;> simp
    rw [isHStarOpen_iff, hEq]
    have h23_compl : ({2, 3} : Set (Fin 4))ᶜ = ({0, 1} : Set (Fin 4)) := by
      ext x; fin_cases x <;> simp
    have h23_open : IsOpen ({2, 3} : Set (Fin 4))ᶜ :=
      h23_compl ▸ isOpen_fin4HStarNormalNotNormalTopology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    exact IsClosed.isHStarClosed (isOpen_compl_iff.mp h23_open)
  refine isHStarNormalSpace_iff.mpr fun A B hA hB hAB ↦ ?_
  have hA_cases := fin4HStarNormal_closed_cases
    (isOpen_fin4HStarNormalNotNormalTopology_iff.mp hA.isOpen_compl)
  have hB_cases := fin4HStarNormal_closed_cases
    (isOpen_fin4HStarNormalNotNormalTopology_iff.mp hB.isOpen_compl)
  rcases hA_cases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Set.univ, ∅, isHStarOpen_univ, isHStarOpen_empty, Subset.rfl,
      fun x hxB ↦ False.elim (hAB.le_bot ⟨mem_univ x, hxB⟩),
      disjoint_left.mpr fun _ _ h ↦ h⟩
  · rcases hB_cases with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hAB.le_bot ⟨Or.inl rfl, mem_univ _⟩)
    · exact False.elim (hAB.le_bot ⟨Or.inl rfl, Or.inl rfl⟩)
    · exact False.elim (hAB.le_bot ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
    · exact False.elim (hAB.le_bot ⟨Or.inl rfl, rfl⟩)
    · exact ⟨Set.univ, ∅, isHStarOpen_univ, isHStarOpen_empty, subset_univ _, Subset.rfl,
        disjoint_left.mpr fun _ _ h ↦ h⟩
  · rcases hB_cases with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hAB.le_bot ⟨Or.inl rfl, mem_univ _⟩)
    · exact False.elim (hAB.le_bot ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)
    · exact False.elim (hAB.le_bot ⟨Or.inl rfl, Or.inl rfl⟩)
    · refine ⟨{2, 3}, {0, 1}, h23_hopen, h01_hopen, Subset.rfl, by simp, ?_⟩
      rw [disjoint_iff_inter_eq_empty]
      ext x; fin_cases x <;> simp
    · exact ⟨Set.univ, ∅, isHStarOpen_univ, isHStarOpen_empty, subset_univ _, Subset.rfl,
        disjoint_left.mpr fun _ _ h ↦ h⟩
  · rcases hB_cases with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hAB.le_bot ⟨rfl, mem_univ _⟩)
    · exact False.elim (hAB.le_bot ⟨rfl, Or.inl rfl⟩)
    · refine ⟨{0, 1}, {2, 3}, h01_hopen, h23_hopen, by simp, Subset.rfl, ?_⟩
      rw [disjoint_iff_inter_eq_empty]
      ext x; fin_cases x <;> simp
    · exact False.elim (hAB.le_bot ⟨rfl, rfl⟩)
    · exact ⟨Set.univ, ∅, isHStarOpen_univ, isHStarOpen_empty, subset_univ _, Subset.rfl,
        disjoint_left.mpr fun _ _ h ↦ h⟩
  · exact ⟨∅, Set.univ, isHStarOpen_empty, isHStarOpen_univ, Subset.rfl, subset_univ _,
      disjoint_left.mpr fun _ h _ ↦ h⟩

/-- `(Fin 4, fin4HStarNormalNotNormalTopology)` is not normal. -/
theorem not_normalSpace_fin4HStarNormalNotNormal :
    ¬ @NormalSpace (Fin 4) fin4HStarNormalNotNormalTopology := by
  let _ : TopologicalSpace (Fin 4) := fin4HStarNormalNotNormalTopology
  intro hN
  have h1_open : IsOpen ({1} : Set (Fin 4))ᶜ := by
    have hEq : ({1} : Set (Fin 4))ᶜ = {0, 2, 3} := by ext x; fin_cases x <;> simp
    rw [hEq]
    exact isOpen_fin4HStarNormalNotNormalTopology_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h23_open : IsOpen ({2, 3} : Set (Fin 4))ᶜ := by
    have hEq : ({2, 3} : Set (Fin 4))ᶜ = {0, 1} := by ext x; fin_cases x <;> simp
    rw [hEq]
    exact isOpen_fin4HStarNormalNotNormalTopology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hdisj : Disjoint ({1} : Set (Fin 4)) {2, 3} := by
    rw [disjoint_iff_inter_eq_empty]
    ext x; fin_cases x <;> simp
  obtain ⟨U, V, hU, hV, h1U, h23V, hUV⟩ :=
    hN.normal {1} {2, 3} (isOpen_compl_iff.mp h1_open) (isOpen_compl_iff.mp h23_open) hdisj
  have h0U : (0 : Fin 4) ∈ U := by
    rcases fin4HStarNormal_mem_iff.mp (isOpen_fin4HStarNormalNotNormalTopology_iff.mp hU) with
      rfl | ⟨h0, _⟩
    · exact False.elim (h1U rfl)
    · exact h0
  have h0V : (0 : Fin 4) ∈ V := by
    rcases fin4HStarNormal_mem_iff.mp (isOpen_fin4HStarNormalNotNormalTopology_iff.mp hV) with
      rfl | ⟨h0, _⟩
    · exact False.elim (h23V (Or.inl rfl))
    · exact h0
  exact hUV.le_bot ⟨h0U, h0V⟩

/-- `(Fin 4, fin4HStarNormalNotNormalTopology)` is not $g$-normal. -/
theorem not_isGNormalSpace_fin4HStarNormalNotNormal :
    ¬ @IsGNormalSpace (Fin 4) fin4HStarNormalNotNormalTopology := by
  let _ : TopologicalSpace (Fin 4) := fin4HStarNormalNotNormalTopology
  intro hG
  exact not_normalSpace_fin4HStarNormalNotNormal (isGNormalSpace_iff_normalSpace.mp hG)

/-- Every $g$-normal topological space is normal. -/
theorem not_exists_isGNormalSpace_not_normalSpace :
    ¬ ∃ (X : Type) (tX : TopologicalSpace X), @IsGNormalSpace X tX ∧ ¬ @NormalSpace X tX :=
  fun ⟨X, tX, hG, hN⟩ ↦ hN ((@TopologicalSpace.isGNormalSpace_iff_normalSpace X tX).mp hG)

private lemma closure_pair_fin3Vee :
    @closure (Fin 3) fin3VeeTopology {0, 1} = Set.univ ∧
      @closure (Fin 3) fin3VeeTopology {0, 2} = Set.univ := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  refine ⟨?_, ?_⟩
  · refine eq_univ_iff_forall.mpr fun z ↦ mem_closure_iff.mpr fun O hO hzO ↦ ?_
    rcases isOpen_fin3VeeTopology_iff.mp hO with rfl | rfl | rfl | rfl | rfl
    · exact False.elim hzO
    · exact ⟨0, rfl, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, mem_univ _, Or.inl rfl⟩
  · refine eq_univ_iff_forall.mpr fun z ↦ mem_closure_iff.mpr fun O hO hzO ↦ ?_
    rcases isOpen_fin3VeeTopology_iff.mp hO with rfl | rfl | rfl | rfl | rfl
    · exact False.elim hzO
    · exact ⟨0, rfl, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, mem_univ _, Or.inl rfl⟩

private lemma fin3_subset_pair_of_notMem {F : Set (Fin 3)} {a b : Fin 3}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hab : a ≠ b) (haF : a ∉ F) :
    F ⊆ {0, b} := by
  intro x hxF
  fin_cases x <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private lemma mem_zero_of_isHStarOpen_fin3Vee {U : Set (Fin 3)}
    (hU : @IsHStarOpen (Fin 3) fin3VeeTopology U) {a b : Fin 3}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hab : a ≠ b)
    (haU : a ∈ U) (hbU : b ∉ U) : (0 : Fin 3) ∈ U := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  by_contra h0U
  have hUc_eq : Uᶜ = {0, b} := by
    ext x
    fin_cases x <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  have h0b_open : IsOpen ({0, b} : Set (Fin 3)) := by
    rcases hb with rfl | rfl
    · exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
    · exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have ha_open_compl : IsOpen ({a} : Set (Fin 3))ᶜ := by
    rcases ha with rfl | rfl
    · have hEq : ({1} : Set (Fin 3))ᶜ = {0, 2} := by ext x; fin_cases x <;> simp
      rw [hEq]
      exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · have hEq : ({2} : Set (Fin 3))ᶜ = {0, 1} := by ext x; fin_cases x <;> simp
      rw [hEq]
      exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hcl0b : closure ({0, b} : Set (Fin 3)) = Set.univ := by
    rcases hb with rfl | rfl
    · exact closure_pair_fin3Vee.1
    · exact closure_pair_fin3Vee.2
  have hsemi0b : semiClosure ({0, b} : Set (Fin 3)) = Set.univ := by
    rw [semiClosure_eq_union_interior_closure, hcl0b, interior_univ, union_univ]
  have ha_hcl : a ∈ hClosure ({0, b} : Set (Fin 3)) := by
    rw [hClosure_def]
    refine mem_sInter.mpr fun F ⟨hF, h0bF⟩ ↦ ?_
    by_contra haF
    have hF_sub : F ⊆ {0, b} := fin3_subset_pair_of_notMem ha hb hab haF
    have hsemi_sub : semiClosure F ⊆ {0, b} :=
      isHClosed_iff.mp hF {0, b} hF_sub (IsOpen.isWOpen h0b_open)
    have ha_mem : a ∈ ({0, b} : Set (Fin 3)) :=
      (hsemi0b ▸ (semiClosure_mono h0bF).trans hsemi_sub) (mem_univ _)
    rcases ha_mem with rfl | rfl
    · rcases ha with h | h <;> exact absurd h (by decide)
    · exact hab rfl
  have hUc_hclosed : IsHStarClosed ({0, b} : Set (Fin 3)) := hUc_eq ▸ isHStarOpen_iff.mp hU
  exact isHStarClosed_iff_forall_isClosed_singleton.mp hUc_hclosed a
    (isOpen_compl_iff.mp ha_open_compl)
    (by rintro (rfl | rfl)
        · rcases ha with h | h <;> exact absurd h (by decide)
        · exact hab rfl) ha_hcl

/-- `(Fin 3, fin3VeeTopology)` fails to be $H^*$-normal. -/
theorem not_isHStarNormalSpace_fin3Vee :
    ¬ @IsHStarNormalSpace (Fin 3) fin3VeeTopology := by
  let _ : TopologicalSpace (Fin 3) := fin3VeeTopology
  intro hH
  have h1_open : IsOpen ({1} : Set (Fin 3))ᶜ := by
    have hEq : ({1} : Set (Fin 3))ᶜ = {0, 2} := by ext x; fin_cases x <;> simp
    rw [hEq]
    exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h2_open : IsOpen ({2} : Set (Fin 3))ᶜ := by
    have hEq : ({2} : Set (Fin 3))ᶜ = {0, 1} := by ext x; fin_cases x <;> simp
    rw [hEq]
    exact isOpen_fin3VeeTopology_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hdisj : Disjoint ({1} : Set (Fin 3)) {2} := by
    rw [disjoint_iff_inter_eq_empty]
    ext x; fin_cases x <;> simp
  obtain ⟨U, V, hU, hV, h1U, h2V, hUV⟩ :=
    hH.hStarNormal {1} {2} (isOpen_compl_iff.mp h1_open) (isOpen_compl_iff.mp h2_open) hdisj
  have h0U : (0 : Fin 3) ∈ U :=
    mem_zero_of_isHStarOpen_fin3Vee hU (Or.inl rfl) (Or.inr rfl) (by decide) (h1U rfl)
      (fun h2U ↦ hUV.le_bot ⟨h2U, h2V rfl⟩)
  have h0V : (0 : Fin 3) ∈ V :=
    mem_zero_of_isHStarOpen_fin3Vee hV (Or.inr rfl) (Or.inl rfl) (by decide) (h2V rfl)
      (fun h1V ↦ hUV.le_bot ⟨h1U rfl, h1V⟩)
  exact hUV.le_bot ⟨h0U, h0V⟩

private lemma fin4Ex10_mem_iff {U : Set (Fin 4)} :
    (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨ U = {0, 2, 3} ∨
        U = {1, 2, 3} ∨ U = Set.univ) ↔
      ((2 : Fin 4) ∈ U ↔ (3 : Fin 4) ∈ U) := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · intro h23
    by_cases h0 : (0 : Fin 4) ∈ U <;> by_cases h1 : (1 : Fin 4) ∈ U <;>
      by_cases h2 : (2 : Fin 4) ∈ U
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      have hEq : U = Set.univ := by ext x; fin_cases x <;> simp_all
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hEq))))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      have hEq : U = {0, 1} := by ext x; fin_cases x <;> simp_all
      exact Or.inr (Or.inr (Or.inr (Or.inl hEq)))
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      have hEq : U = {0, 2, 3} := by ext x; fin_cases x <;> simp_all
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      have hEq : U = {0} := by ext x; fin_cases x <;> simp_all
      exact Or.inr (Or.inl hEq)
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      have hEq : U = {1, 2, 3} := by ext x; fin_cases x <;> simp_all
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      have hEq : U = {1} := by ext x; fin_cases x <;> simp_all
      exact Or.inr (Or.inr (Or.inl hEq))
    · have h3 : (3 : Fin 4) ∈ U := h23.mp h2
      have hEq : U = {2, 3} := by ext x; fin_cases x <;> simp_all
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
    · have h3 : (3 : Fin 4) ∉ U := fun h ↦ h2 (h23.mpr h)
      have hEq : U = ∅ := by ext x; fin_cases x <;> simp_all
      exact Or.inl hEq

/-- The four-point topology on `Fin 4` from Example 1.10 with open sets
`{∅, {0}, {1}, {0, 1}, {2, 3}, {0, 2, 3}, {1, 2, 3}, Set.univ}` (representing `{p, q, r, s}`
via `0, 1, 2, 3`). -/
@[expose, instance_reducible]
def fin4Ex10Topology : TopologicalSpace (Fin 4) where
  IsOpen U := U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨ U = {0, 2, 3} ∨
    U = {1, 2, 3} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  isOpen_inter U V hU hV := by
    rw [fin4Ex10_mem_iff] at hU hV ⊢
    exact ⟨fun ⟨h2U, h2V⟩ ↦ ⟨hU.mp h2U, hV.mp h2V⟩, fun ⟨h3U, h3V⟩ ↦ ⟨hU.mpr h3U, hV.mpr h3V⟩⟩
  isOpen_sUnion S hS := by
    rw [fin4Ex10_mem_iff]
    refine ⟨fun ⟨U, hUS, h2U⟩ ↦ ⟨U, hUS, (fin4Ex10_mem_iff.mp (hS U hUS)).mp h2U⟩,
      fun ⟨U, hUS, h3U⟩ ↦ ⟨U, hUS, (fin4Ex10_mem_iff.mp (hS U hUS)).mpr h3U⟩⟩

lemma fin4Ex10Topology_def (U : Set (Fin 4)) :
    fin4Ex10Topology.IsOpen U = (U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨
      U = {0, 2, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ) := rfl
@[grind =] lemma isOpen_fin4Ex10Topology_iff {U : Set (Fin 4)} :
    @IsOpen (Fin 4) fin4Ex10Topology U ↔ U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} ∨ U = {2, 3} ∨
      U = {0, 2, 3} ∨ U = {1, 2, 3} ∨ U = Set.univ := Iff.rfl

/-- `(Fin 4, fin4Ex10Topology)` is normal (Example 1.10). -/
theorem normalSpace_fin4Ex10 : @NormalSpace (Fin 4) fin4Ex10Topology := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
  refine ⟨fun A B hA _ hAB ↦ ?_⟩
  have hA_open : IsOpen A := by
    rw [isOpen_fin4Ex10Topology_iff, fin4Ex10_mem_iff]
    have hAc := fin4Ex10_mem_iff.mp (isOpen_fin4Ex10Topology_iff.mp hA.isOpen_compl)
    simp only [mem_compl_iff, not_iff_not] at hAc
    exact hAc
  exact ⟨A, Aᶜ, hA_open, hA.isOpen_compl, Subset.rfl, hAB.subset_compl_left,
    disjoint_compl_right⟩

/-- `(Fin 4, fin4Ex10Topology)` is $g$-normal (Example 1.10). -/
theorem isGNormalSpace_fin4Ex10 : @IsGNormalSpace (Fin 4) fin4Ex10Topology := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
  have : NormalSpace (Fin 4) := normalSpace_fin4Ex10
  exact NormalSpace.toIsGNormalSpace

/-- `(Fin 4, fin4Ex10Topology)` is $H^*$-normal (Example 1.10). -/
theorem isHStarNormalSpace_fin4Ex10 : @IsHStarNormalSpace (Fin 4) fin4Ex10Topology := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
  have : NormalSpace (Fin 4) := normalSpace_fin4Ex10
  exact NormalSpace.toIsHStarNormalSpace

/-- In `fin4Ex10Topology`, the singleton `{3}` is not closed because its complement `{0, 1, 2}`
contains `2` without containing `3`. -/
theorem not_isClosed_singleton_three_fin4Ex10 :
    ¬ @IsClosed (Fin 4) fin4Ex10Topology {3} := by
  let _ : TopologicalSpace (Fin 4) := fin4Ex10Topology
  intro h
  have h23 := fin4Ex10_mem_iff.mp (isOpen_fin4Ex10Topology_iff.mp h.isOpen_compl)
  exact h23.mp (by simp) rfl

end Witnesses

end Papers.arxiv_2506_16075
