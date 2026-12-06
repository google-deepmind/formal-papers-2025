module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Daniel W. Cranston, "A
   Linear Kernel for Independent Set Reconfiguration in Planar Graphs", arXiv:2506.03319 (v2),
   https://arxiv.org/abs/2506.03319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03319.Greedy
public import Papers.arxiv_2506_03319.PlanarSeparation

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.Treewidth
import Mathlib.Data.Finset.Card

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

This module constructs concrete topologically planar counterexamples satisfying all standing and
local hypotheses of the two minor statement discrepancies in Nicolas Bousquet and Daniel W.
Cranston, *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs*
(`arXiv:2506.03319v2`), together with the sharp repaired form of Lemma
`\label{lem:deletion2perclass_upd}`(b) for a third $2$-class, strictly under standard Lean axioms.

## Main declarations

- `erratum_lem_deletion2perclass_upd_b`: a $10$-vertex planar fan where two anticomplete
  $2$-classes $C_1, C_2$ and a connected set $C \subseteq V \setminus (C_1 \cup C_2 \cup X)$ of
  size $5$ admit no subset $C' \subseteq C$ of size at least $|C| - 4 = 1$ anticomplete to $C_1$.
- `lem_deletion2perclass_upd_b_of_twoClass`: sharp repaired form when
  $C = \mathrm{projClass}\ G\ X\ Y_3$ is a third distinct $2$-class (removing at most $4$ vertices
  from $C$ yields $C' \subseteq C$ such that $C', C_1, C_2$ are pairwise anticomplete).
- `erratum_lem_reduc_equiv_and_locked_classes3_moreover`: a $24$-vertex planar subdivided-$K_4$
  instance satisfying all literal hypotheses of the "moreover" clauses of Lemmas `lem:reduc-equiv`
  and `lem:locked_classes3` (including $3$-cleanness, non-greediness, unlocking of an $I_s$-locked
  $2$-class of size $5$ sharing an important key vertex with another size-$5$ class, reachability
  from $I_s$ to $I$ in $G$, deletion solely outside $I$ inside a size-$5$ class sharing an
  important key vertex with another size-$5$ class, and preservation of all important vertices),
  yet admitting no token-jumping transformation from $I_s$ to any $3$-element subset of $I$ in the
  reduced subgraph.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`):
- Section 3.2 (`sec:firstobs`), Lemma `\label{lem:deletion2perclass_upd}`(b) (L808--816):
  `erratum_lem_deletion2perclass_upd_b`, `lem_deletion2perclass_upd_b_of_twoClass`.
- Sections 3.4--3.5 (`sec:combining`, `sec:weaklyclean`), Lemma `\label{lem:reduc-equiv}`
  (L1070--1077) and Lemma `\label{lem:locked_classes3}` (L1436--1445):
  `erratum_lem_reduc_equiv_and_locked_classes3_moreover`.
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 1. Structural Planarity Criteria via Wagner Minors -/

section PlanarityHelpers

variable {V W : Type*}

private lemma isMinor_completeGraph_fin3_of_submodel {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {S : Set V}
    (f : Fin 3 → W) (hf : Function.Injective f)
    (hfadj : ∀ i j : Fin 3, i ≠ j → H.Adj (f i) (f j))
    (hfsub : ∀ i : Fin 3, B (f i) ⊆ S) :
    IsMinor (completeGraph (Fin 3)) (G.induce S) := by
  let B' : Fin 3 → Set S := fun i ↦ Subtype.val ⁻¹' B (f i)
  refine (isMinor_iff _ _).mpr ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨x, hx⟩ := hB.nonempty (f i)
    exact ⟨⟨x, hfsub i hx⟩, hx⟩
  · intro i
    let e : G.induce (B (f i)) ≃g (G.induce S).induce (B' i) :=
      { toFun := fun x ↦ ⟨⟨x.1, hfsub i x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp (hB.connected (f i))
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (hB.disjoint (hf.ne hij)) hx₁ hx₂
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (hfadj i j hij)
    exact ⟨⟨x, hfsub i hx⟩, hx, ⟨y, hfsub j hy⟩, hy, hxy⟩

private lemma isMinor_completeGraph_fin3_of_k33_avoiding {G : SimpleGraph V} {a : V}
    {B : Fin 3 ⊕ Fin 3 → Set V} (hB : IsMinorModel (completeBipartiteGraph (Fin 3) (Fin 3)) G B)
    {u₁ u₂ v₁ v₂ : Fin 3} (hu12 : u₁ ≠ u₂) (hv12 : v₁ ≠ v₂)
    (hBu₁ : B (Sum.inl u₁) ⊆ ({a}ᶜ : Set V)) (hBu₂ : B (Sum.inl u₂) ⊆ ({a}ᶜ : Set V))
    (hBv₁ : B (Sum.inr v₁) ⊆ ({a}ᶜ : Set V)) (hBv₂ : B (Sum.inr v₂) ⊆ ({a}ᶜ : Set V)) :
    IsMinor (completeGraph (Fin 3)) (G.induce ({a}ᶜ : Set V)) := by
  let C : Fin 3 → Set ({a}ᶜ : Set V)
    | 0 => Subtype.val ⁻¹' B (Sum.inl u₁)
    | 1 => Subtype.val ⁻¹' B (Sum.inr v₁)
    | 2 => Subtype.val ⁻¹' (B (Sum.inl u₂) ∪ B (Sum.inr v₂))
  refine (isMinor_iff _ _).mpr ⟨C, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i
    · obtain ⟨x, hx⟩ := hB.nonempty (Sum.inl u₁); exact ⟨⟨x, hBu₁ hx⟩, hx⟩
    · obtain ⟨x, hx⟩ := hB.nonempty (Sum.inr v₁); exact ⟨⟨x, hBv₁ hx⟩, hx⟩
    · obtain ⟨x, hx⟩ := hB.nonempty (Sum.inl u₂); exact ⟨⟨x, hBu₂ hx⟩, Or.inl hx⟩
  · intro i; fin_cases i
    · let e : G.induce (B (Sum.inl u₁)) ≃g (G.induce ({a}ᶜ : Set V)).induce (C 0) :=
        { toFun := fun x ↦ ⟨⟨x.1, hBu₁ x.2⟩, x.2⟩, invFun := fun x ↦ ⟨x.1.1, x.2⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact e.connected_iff.mp (hB.connected (Sum.inl u₁))
    · let e : G.induce (B (Sum.inr v₁)) ≃g (G.induce ({a}ᶜ : Set V)).induce (C 1) :=
        { toFun := fun x ↦ ⟨⟨x.1, hBv₁ x.2⟩, x.2⟩, invFun := fun x ↦ ⟨x.1.1, x.2⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact e.connected_iff.mp (hB.connected (Sum.inr v₁))
    · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hB.exists_adj (by simp :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl u₂) (Sum.inr v₂))
      have : Nonempty (C 2) := ⟨⟨⟨x₀, hBu₂ hx₀⟩, Or.inl hx₀⟩⟩
      refine Connected.mk fun p q ↦ ?_
      have hreach : ∀ t : C 2, ((G.induce ({a}ᶜ : Set V)).induce (C 2)).Reachable
          ⟨⟨x₀, hBu₂ hx₀⟩, Or.inl hx₀⟩ t := fun ⟨⟨z, _⟩, hzt⟩ ↦ by
        rcases hzt with hzu | hzv
        · obtain ⟨w⟩ := (hB.connected (Sum.inl u₂)).preconnected ⟨x₀, hx₀⟩ ⟨z, hzu⟩
          let lift : G.induce (B (Sum.inl u₂)) →g (G.induce ({a}ᶜ : Set V)).induce (C 2) :=
            { toFun := fun t ↦ ⟨⟨t.1, hBu₂ t.2⟩, Or.inl t.2⟩, map_rel' := fun h ↦ h }
          exact ⟨w.map lift⟩
        · obtain ⟨w⟩ := (hB.connected (Sum.inr v₂)).preconnected ⟨y₀, hy₀⟩ ⟨z, hzv⟩
          let lift : G.induce (B (Sum.inr v₂)) →g (G.induce ({a}ᶜ : Set V)).induce (C 2) :=
            { toFun := fun t ↦ ⟨⟨t.1, hBv₂ t.2⟩, Or.inr t.2⟩, map_rel' := fun h ↦ h }
          have hedge : ((G.induce ({a}ᶜ : Set V)).induce (C 2)).Adj
              ⟨⟨x₀, hBu₂ hx₀⟩, Or.inl hx₀⟩ ⟨⟨y₀, hBv₂ hy₀⟩, Or.inr hy₀⟩ := hxy₀
          exact hedge.reachable.trans ⟨w.map lift⟩
      exact (hreach p).symm.trans (hreach q)
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    fin_cases i <;> fin_cases j <;> simp only [C, Set.mem_preimage, Set.mem_union] at hx₁ hx₂
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mp (hB.disjoint Sum.inl_ne_inr) hx₁ hx₂
    · rcases hx₂ with h2 | h2
      · exact Set.disjoint_left.mp (hB.disjoint (fun h ↦ hu12 (Sum.inl.inj h))) hx₁ h2
      · exact Set.disjoint_left.mp (hB.disjoint Sum.inl_ne_inr) hx₁ h2
    · exact Set.disjoint_left.mp (hB.disjoint Sum.inr_ne_inl) hx₁ hx₂
    · exact (hij rfl).elim
    · rcases hx₂ with h2 | h2
      · exact Set.disjoint_left.mp (hB.disjoint Sum.inr_ne_inl) hx₁ h2
      · exact Set.disjoint_left.mp (hB.disjoint (fun h ↦ hv12 (Sum.inr.inj h))) hx₁ h2
    · rcases hx₁ with h1 | h1
      · exact Set.disjoint_left.mp (hB.disjoint (fun h ↦ hu12 (Sum.inl.inj h).symm)) h1 hx₂
      · exact Set.disjoint_left.mp (hB.disjoint Sum.inr_ne_inl) h1 hx₂
    · rcases hx₁ with h1 | h1
      · exact Set.disjoint_left.mp (hB.disjoint Sum.inl_ne_inr) h1 hx₂
      · exact Set.disjoint_left.mp (hB.disjoint (fun h ↦ hv12 (Sum.inr.inj h).symm)) h1 hx₂
    · exact (hij rfl).elim
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (by simp :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl u₁) (Sum.inr v₁))
      exact ⟨⟨x, hBu₁ hx⟩, hx, ⟨y, hBv₁ hy⟩, hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (by simp :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl u₁) (Sum.inr v₂))
      exact ⟨⟨x, hBu₁ hx⟩, hx, ⟨y, hBv₂ hy⟩, Or.inr hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (by simp :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr v₁) (Sum.inl u₁))
      exact ⟨⟨x, hBv₁ hx⟩, hx, ⟨y, hBu₁ hy⟩, hy, hxy⟩
    · exact (hij rfl).elim
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (by simp :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr v₁) (Sum.inl u₂))
      exact ⟨⟨x, hBv₁ hx⟩, hx, ⟨y, hBu₂ hy⟩, Or.inl hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (by simp :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr v₂) (Sum.inl u₁))
      exact ⟨⟨x, hBv₂ hx⟩, Or.inr hx, ⟨y, hBu₁ hy⟩, hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (by simp :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl u₂) (Sum.inr v₁))
      exact ⟨⟨x, hBu₂ hx⟩, Or.inl hx, ⟨y, hBv₁ hy⟩, hy, hxy⟩
    · exact (hij rfl).elim

/-- **Apex-forest planarity criterion**: if deleting a single vertex `a` from `G` yields an
acyclic graph, then `G` is Wagner-planar. -/
private lemma isWagnerPlanar_of_isAcyclic_delete {G : SimpleGraph V} {a : V}
    (hacyc : (G.induce ({a}ᶜ : Set V)).IsAcyclic) : G.IsWagnerPlanar := by
  have hno3 : ¬ IsMinor (completeGraph (Fin 3)) (G.induce ({a}ᶜ : Set V)) :=
    isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hacyc
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h5
    have hsub_compl : ∀ u v : Fin 5, u ≠ v → a ∈ B u → B v ⊆ ({a}ᶜ : Set V) :=
      fun u v huv hau x hxv hxa ↦ Set.disjoint_left.mp (hB.disjoint huv) hau (hxa ▸ hxv)
    have h3 : ∃ f : Fin 3 → Fin 5, Function.Injective f ∧ ∀ i, B (f i) ⊆ ({a}ᶜ : Set V) := by
      by_cases hex : ∃ u : Fin 5, a ∈ B u
      · obtain ⟨u, hu⟩ := hex
        let f : Fin 3 → Fin 5 := fun i ↦ u.succAbove (Fin.castLE (by decide) i)
        refine ⟨f, Fin.succAbove_right_injective.comp (Fin.castLE_injective (by decide)),
          fun i ↦ hsub_compl u (f i) (Fin.succAbove_ne u _).symm hu⟩
      · push Not at hex
        exact ⟨Fin.castLE (by decide), Fin.castLE_injective (by decide),
          fun i x hx hxa ↦ hex _ (hxa ▸ hx)⟩
    obtain ⟨f, hf, hfsub⟩ := h3
    exact hno3 (isMinor_completeGraph_fin3_of_submodel hB f hf (fun _ _ hij ↦ hf.ne hij) hfsub)
  · obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h33
    have hsub_compl : ∀ u v : Fin 3 ⊕ Fin 3, u ≠ v → a ∈ B u → B v ⊆ ({a}ᶜ : Set V) :=
      fun u v huv hau x hxv hxa ↦ Set.disjoint_left.mp (hB.disjoint huv) hau (hxa ▸ hxv)
    have hpair : ∃ u₁ u₂ : Fin 3, u₁ ≠ u₂ ∧ ∃ v₁ v₂ : Fin 3, v₁ ≠ v₂ ∧
        B (Sum.inl u₁) ⊆ ({a}ᶜ : Set V) ∧ B (Sum.inl u₂) ⊆ ({a}ᶜ : Set V) ∧
        B (Sum.inr v₁) ⊆ ({a}ᶜ : Set V) ∧ B (Sum.inr v₂) ⊆ ({a}ᶜ : Set V) := by
      by_cases hex : ∃ w : Fin 3 ⊕ Fin 3, a ∈ B w
      · obtain ⟨w, hw⟩ := hex
        rcases w with u | v
        · fin_cases u
          · exact ⟨1, 2, by decide, 0, 1, by decide,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw⟩
          · exact ⟨0, 2, by decide, 0, 1, by decide,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw⟩
          · exact ⟨0, 1, by decide, 0, 1, by decide,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw⟩
        · fin_cases v
          · exact ⟨0, 1, by decide, 1, 2, by decide,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw⟩
          · exact ⟨0, 1, by decide, 0, 2, by decide,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw⟩
          · exact ⟨0, 1, by decide, 0, 1, by decide,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw,
              hsub_compl _ _ (by decide) hw, hsub_compl _ _ (by decide) hw⟩
      · push Not at hex
        have hnot : ∀ w : Fin 3 ⊕ Fin 3, B w ⊆ ({a}ᶜ : Set V) := fun w x hx hxa ↦
          hex w (hxa ▸ hx)
        exact ⟨0, 1, by decide, 0, 1, by decide, hnot _, hnot _, hnot _, hnot _⟩
    obtain ⟨u₁, u₂, hu12, v₁, v₂, hv12, hBu₁, hBu₂, hBv₁, hBv₂⟩ := hpair
    exact hno3 (isMinor_completeGraph_fin3_of_k33_avoiding hB hu12 hv12 hBu₁ hBu₂ hBv₁ hBv₂)

/-- **Core minor-exclusion criterion**: if `S : Finset V` has `S.card < Fintype.card W`, every
vertex outside `S` has degree `< d` and all its neighbors in `S`, and every vertex of `H` has at
least `d` neighbors, then `¬ IsMinor H G`. -/
private lemma not_isMinor_of_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W : Type} [Fintype W] {H : SimpleGraph W} {d : ℕ}
    (hmin : ∀ w : W, ∃ t : Finset W, t.card = d ∧ ∀ u ∈ t, H.Adj w u)
    {S : Finset V} (hScard : S.card < Fintype.card W)
    (hsub : ∀ v, v ∉ S → ∀ u, G.Adj v u → u ∈ S)
    (hdeg : ∀ v, v ∉ S → (Finset.univ.filter (G.Adj v)).card < d) :
    ¬ IsMinor H G := by
  rintro ⟨B, hB⟩
  have hhit : ∀ w : W, ∃ s ∈ S, s ∈ B w := by
    intro w
    by_contra hmiss
    push Not at hmiss
    obtain ⟨v, hv⟩ := hB.nonempty w
    have hvS : v ∉ S := fun hv' ↦ hmiss v hv' hv
    have hsing : B w = {v} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hv⟩
      obtain ⟨p⟩ := (hB.connected w).preconnected ⟨v, hv⟩ ⟨x, hx⟩
      cases p with
      | nil => rfl
      | @cons _ y _ hadj _ =>
        exact (hmiss y.1 (hsub v hvS y.1 hadj) y.2).elim
    obtain ⟨t, htcard, htadj⟩ := hmin w
    have hex : ∀ u : t, ∃ y ∈ B u.1, G.Adj v y := fun u ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (htadj u.1 u.2)
      rw [hsing, Set.mem_singleton_iff] at hx
      exact ⟨y, hy, hx ▸ hxy⟩
    classical
    let g : t → Finset.univ.filter (G.Adj v) := fun u ↦
      ⟨(hex u).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex u).choose_spec.2⟩⟩
    have hginj : Function.Injective g := fun u₁ u₂ hEq ↦ by
      by_contra hne
      have hval : (hex u₁).choose = (hex u₂).choose := congrArg Subtype.val hEq
      exact Set.disjoint_left.mp (hB.disjoint (fun h ↦ hne (Subtype.ext h)))
        (hex u₁).choose_spec.1 (hval ▸ (hex u₂).choose_spec.1)
    have hle := Fintype.card_le_of_injective g hginj
    simp only [Fintype.card_coe] at hle
    have hlt := hdeg v hvS
    omega
  classical
  let f : W → S := fun w ↦ ⟨(hhit w).choose, (hhit w).choose_spec.1⟩
  have hf : Function.Injective f := fun w₁ w₂ hEq ↦ by
    by_contra hne
    have hval : (hhit w₁).choose = (hhit w₂).choose := congrArg Subtype.val hEq
    exact Set.disjoint_left.mp (hB.disjoint hne)
      (hhit w₁).choose_spec.2 (hval ▸ (hhit w₂).choose_spec.2)
  have hle := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hle
  omega

/-- **4-vertex core planarity criterion**: if `S : Finset V` has `S.card ≤ 4` and every vertex
`v ∉ S` has degree at most `2` with all its neighbors in `S`, then `G` is Wagner-planar. -/
private lemma isWagnerPlanar_of_card_core_le_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hScard : S.card ≤ 4)
    (hsub : ∀ v, v ∉ S → ∀ u, G.Adj v u → u ∈ S)
    (hdeg : ∀ v, v ∉ S → (Finset.univ.filter (G.Adj v)).card ≤ 2) :
    G.IsWagnerPlanar := by
  refine ⟨not_isMinor_of_core (d := 3) ?_ (by simp only [Fintype.card_fin]; omega) hsub
      (fun v hv ↦ by have := hdeg v hv; omega),
    not_isMinor_of_core (d := 3) ?_ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) hsub
      (fun v hv ↦ by have := hdeg v hv; omega)⟩
  · intro w
    let emb : Fin 3 → Fin 5 := fun i ↦ w.succAbove (Fin.castLE (by decide) i)
    have hemb : Function.Injective emb := fun _ _ h ↦
      Fin.castLE_injective (by decide) (Fin.succAbove_right_injective h)
    exact ⟨Finset.univ.image emb,
      by rw [Finset.card_image_of_injective _ hemb, Finset.card_fin],
      fun u hu ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        exact (Fin.succAbove_ne w _).symm⟩
  · rintro (i | j)
    · exact ⟨Finset.univ.image Sum.inr,
        by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin],
        fun u hu ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; simp⟩
    · exact ⟨Finset.univ.image Sum.inl,
        by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin],
        fun u hu ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; simp⟩

end PlanarityHelpers

/-! ### 2. Counterexample 1 & Repair: Lemma `\label{lem:deletion2perclass_upd}`(b) (L808--816) -/

section Counterexample2

/-- $10$-vertex planar fan graph for Lemma `\label{lem:deletion2perclass_upd}`(b):
`I_s = {0, 1}`, `I_t = {0, 2}`, `X = {0, 1, 2}`, `C₁ = {3}` (`Y₁ = {0, 1}`), `C₂ = {4}`
(`Y₂ = {0, 2}`), and `C = {5, 6, 7, 8, 9}` induces the path `5-6-7-8-9` with apex `3` adjacent to
every vertex of `C`. Deleting vertex `3` leaves a forest. -/
private def ce2Adj : Fin 10 → Fin 10 → Bool
  | 0, 3 | 3, 0 | 1, 3 | 3, 1 => true
  | 0, 4 | 4, 0 | 2, 4 | 4, 2 => true
  | 3, 5 | 5, 3 | 3, 6 | 6, 3 | 3, 7 | 7, 3 | 3, 8 | 8, 3 | 3, 9 | 9, 3 => true
  | 5, 6 | 6, 5 | 6, 7 | 7, 6 | 7, 8 | 8, 7 | 8, 9 | 9, 8 => true
  | _, _ => false

private def ce2Graph : SimpleGraph (Fin 10) where
  Adj u v := ce2Adj u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

private instance instDecidableRelCe2GraphAdj : DecidableRel ce2Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (ce2Adj u v = true))

/-- Deleting apex `3` from `ce2Graph` yields a forest (disjoint union of `{1}`, path `0-4-2`,
and path `5-6-7-8-9`). -/
private lemma ce2Graph_delete3_isAcyclic :
    (ce2Graph.induce ({(3 : Fin 10)}ᶜ : Set (Fin 10))).IsAcyclic := by
  let rank : Fin 10 → ℕ
    | 0 => 0 | 4 => 1 | 2 => 2
    | 1 => 3
    | 5 => 4 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8
    | 3 => 9
  have hstep : ∀ (u v : ({(3 : Fin 10)}ᶜ : Set (Fin 10))),
      (ce2Graph.induce ({(3 : Fin 10)}ᶜ : Set (Fin 10))).Adj u v →
      rank u.1 + 1 = rank v.1 ∨ rank v.1 + 1 = rank u.1 := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
    have hu3 : u ≠ 3 := hu
    have hv3 : v ≠ 3 := hv
    have hadj' : ce2Graph.Adj u v := hadj
    revert u v hu3 hv3 hadj'; decide
  have hrank_inj : Function.Injective
      (fun x : ({(3 : Fin 10)}ᶜ : Set (Fin 10)) ↦ (rank x.1 : ℤ)) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hEq
    apply Subtype.ext
    have hu3 : u ≠ 3 := hu
    have hv3 : v ≠ 3 := hv
    have hnat : rank u = rank v := Int.ofNat.inj hEq
    revert u v hu3 hv3 hnat; decide
  have hminor : IsMinor (ce2Graph.induce ({(3 : Fin 10)}ᶜ : Set (Fin 10))) (hasse ℤ) :=
    IsMinor.of_injective_of_adj hrank_inj fun u v hadj ↦ by
      rw [adj_hasse_int_iff]
      rcases hstep u v hadj with h | h <;> [left; right] <;> exact_mod_cast h
  exact isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun h3 ↦
    not_isMinor_completeGraph_fin3_hasse_int (h3.trans hminor)

private lemma ce2Graph_isTopologicallyPlanar : ce2Graph.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar ce2Graph).mpr
    (isWagnerPlanar_of_isAcyclic_delete ce2Graph_delete3_isAcyclic)

/-- **Counterexample (Lemma `\label{lem:deletion2perclass_upd}`(b), L808--816)**:
There exists a $10$-vertex topologically planar graph `G`, independent sets `I_s, I_t` of size
`2` (`X = I_s ∪ I_t`), two distinct anticomplete $2$-classes `C₁ = projClass G X Y₁` and
`C₂ = projClass G X Y₂`, and a connected vertex subset `C ⊆ V \ (C₁ ∪ C₂ ∪ X)` of size `5`, such
that **no** subset `C' ⊆ C` with `|C'| ≥ |C| - 4` (= `1`) is anticomplete to `C₁` (hence no
such `C'` can make `C', C₁, C₂` pairwise anticomplete). -/
theorem erratum_lem_deletion2perclass_upd_b :
    ∃ (G : SimpleGraph (Fin 10)) (_ : DecidableRel G.Adj)
      (I_s I_t Y₁ Y₂ C : Finset (Fin 10)),
      G.IsTopologicallyPlanar ∧
      G.IsIndepSet (I_s : Set (Fin 10)) ∧ G.IsIndepSet (I_t : Set (Fin 10)) ∧
      I_s.card = 2 ∧ I_t.card = 2 ∧
      let X := keyVertices I_s I_t
      let C₁ := projClass G X Y₁
      let C₂ := projClass G X Y₂
      Y₁ ∈ twoClassKeys G X ∧ Y₂ ∈ twoClassKeys G X ∧ Y₁ ≠ Y₂ ∧
      IsAnticomplete G C₁ C₂ ∧
      Disjoint C (C₁ ∪ C₂ ∪ X) ∧
      (G.induce (C : Set (Fin 10))).Connected ∧
      C.card = 5 ∧
      ∀ C' ⊆ C, IsAnticomplete G C' C₁ → C'.card < C.card - 4 := by
  let I_s : Finset (Fin 10) := {0, 1}
  let I_t : Finset (Fin 10) := {0, 2}
  let Y₁ : Finset (Fin 10) := {0, 1}
  let Y₂ : Finset (Fin 10) := {0, 2}
  let C : Finset (Fin 10) := {5, 6, 7, 8, 9}
  have hX : keyVertices I_s I_t = ({0, 1, 2} : Finset (Fin 10)) := by
    rw [keyVertices_def]; decide
  have hC₁ : projClass ce2Graph (keyVertices I_s I_t) Y₁ = {3} := by
    rw [hX, projClass_def]; simp only [xNbr_def]; decide
  have hC₂ : projClass ce2Graph (keyVertices I_s I_t) Y₂ = {4} := by
    rw [hX, projClass_def]; simp only [xNbr_def]; decide
  refine ⟨ce2Graph, instDecidableRelCe2GraphAdj, I_s, I_t, Y₁, Y₂, C,
    ce2Graph_isTopologicallyPlanar, ?_, ?_, by decide, by decide,
    ?_, ?_, by decide, ?_, ?_, ?_, by decide, ?_⟩
  · intro u hu v hv _ hadj
    have hu' : u ∈ I_s := hu; have hv' : v ∈ I_s := hv
    revert u v hu' hv' hadj; decide
  · intro u hu v hv _ hadj
    have hu' : u ∈ I_t := hu; have hv' : v ∈ I_t := hv
    revert u v hu' hv' hadj; decide
  · rw [mem_twoClassKeys_iff, hC₁]; exact ⟨by rw [hX]; decide, by decide, 3, by decide⟩
  · rw [mem_twoClassKeys_iff, hC₂]; exact ⟨by rw [hX]; decide, by decide, 4, by decide⟩
  · rw [isAnticomplete_iff, hC₁, hC₂]; exact ⟨by decide, by decide⟩
  · rw [hC₁, hC₂, hX]; decide
  · have h5 : (5 : Fin 10) ∈ (C : Set (Fin 10)) := by simp [C]
    have h6 : (6 : Fin 10) ∈ (C : Set (Fin 10)) := by simp [C]
    have h7 : (7 : Fin 10) ∈ (C : Set (Fin 10)) := by simp [C]
    have h8 : (8 : Fin 10) ∈ (C : Set (Fin 10)) := by simp [C]
    have h9 : (9 : Fin 10) ∈ (C : Set (Fin 10)) := by simp [C]
    have : Nonempty (C : Set (Fin 10)) := ⟨⟨5, h5⟩⟩
    refine Connected.mk fun p q ↦ ?_
    have h56 : (ce2Graph.induce (C : Set (Fin 10))).Adj ⟨5, h5⟩ ⟨6, h6⟩ :=
      show ce2Graph.Adj 5 6 by decide
    have h67 : (ce2Graph.induce (C : Set (Fin 10))).Adj ⟨6, h6⟩ ⟨7, h7⟩ :=
      show ce2Graph.Adj 6 7 by decide
    have h78 : (ce2Graph.induce (C : Set (Fin 10))).Adj ⟨7, h7⟩ ⟨8, h8⟩ :=
      show ce2Graph.Adj 7 8 by decide
    have h89 : (ce2Graph.induce (C : Set (Fin 10))).Adj ⟨8, h8⟩ ⟨9, h9⟩ :=
      show ce2Graph.Adj 8 9 by decide
    have hreach : ∀ t : (C : Set (Fin 10)),
        (ce2Graph.induce (C : Set (Fin 10))).Reachable ⟨5, h5⟩ t := by
      rintro ⟨v, hv⟩
      have hv' : v ∈ C := hv
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl | rfl
      · exact Reachable.refl _
      · exact h56.reachable
      · exact h56.reachable.trans h67.reachable
      · exact (h56.reachable.trans h67.reachable).trans h78.reachable
      · exact ((h56.reachable.trans h67.reachable).trans h78.reachable).trans h89.reachable
    exact (hreach p).symm.trans (hreach q)
  · rw [hC₁]
    intro C' hC'sub hanti
    have hempty : C' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hvC : v ∈ C := hC'sub hv
      have hadj : ce2Graph.Adj v 3 := by
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hvC
        rcases hvC with rfl | rfl | rfl | rfl | rfl <;> decide
      exact (isAnticomplete_iff.mp hanti).2 v hv 3 (Finset.mem_singleton_self 3) hadj
    simp [hempty, C]

/-- **Sharp Repaired Lemma `\label{lem:deletion2perclass_upd}`(b) (third $2$-class case)**:
when `C = projClass G X Y₃` is a third $2$-class distinct from `Y₁` and `Y₂` and `C₁, C₂` are
anticomplete, Remark `\label{rem:CC'}`(a) bounds the neighbors of `C₁` and `C₂` in `C` by at most
`2` each, yielding `C' ⊆ C` with `C.card ≤ C'.card + 4` such that `C', C₁, C₂` are pairwise
anticomplete. -/
theorem lem_deletion2perclass_upd_b_of_twoClass {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar)
    {X Y₁ Y₂ Y₃ : Finset V}
    (hY₁ : Y₁ ∈ twoClassKeys G X) (hY₂ : Y₂ ∈ twoClassKeys G X) (hY₃ : Y₃ ∈ twoClassKeys G X)
    (hne13 : Y₁ ≠ Y₃) (hne23 : Y₂ ≠ Y₃)
    (hanti12 : IsAnticomplete G (projClass G X Y₁) (projClass G X Y₂)) :
    ∃ C' ⊆ projClass G X Y₃,
      (projClass G X Y₃).card ≤ C'.card + 4 ∧
      IsAnticomplete G C' (projClass G X Y₁) ∧
      IsAnticomplete G C' (projClass G X Y₂) ∧
      IsAnticomplete G (projClass G X Y₁) (projClass G X Y₂) := by
  have h1 := (mem_twoClassKeys_iff.mp hY₁).2.1
  have h2 := (mem_twoClassKeys_iff.mp hY₂).2.1
  have h3 := (mem_twoClassKeys_iff.mp hY₃).2.1
  let N₁ := (projClass G X Y₃).filter (fun v ↦ ∃ u ∈ projClass G X Y₁, G.Adj u v)
  let N₂ := (projClass G X Y₃).filter (fun v ↦ ∃ u ∈ projClass G X Y₂, G.Adj u v)
  have hN₁ : N₁.card ≤ 2 := rem_CC'_a_card hG h1 h3 hne13
  have hN₂ : N₂.card ≤ 2 := rem_CC'_a_card hG h2 h3 hne23
  let C' := projClass G X Y₃ \ (N₁ ∪ N₂)
  have hsub : N₁ ∪ N₂ ⊆ projClass G X Y₃ :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hunion := Finset.card_union_le N₁ N₂
  refine ⟨C', Finset.sdiff_subset, by dsimp [C']; omega, ?_, ?_, hanti12⟩
  · exact isAnticomplete_iff.mpr ⟨(disjoint_projClass hne13.symm).mono_left Finset.sdiff_subset,
      fun v hv u hu huv ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, u, hu, huv.symm⟩))⟩
  · exact isAnticomplete_iff.mpr ⟨(disjoint_projClass hne23.symm).mono_left Finset.sdiff_subset,
      fun v hv u hu huv ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, u, hu, huv.symm⟩))⟩

end Counterexample2

/-! ### 3. Counterexample 2: "Moreover" Clauses of `lem:reduc-equiv` and `lem:locked_classes3` -/

section Counterexample3

/-- $24$-vertex planar subdivided-$K_4$ graph for the "moreover" clauses of Lemma
`\label{lem:reduc-equiv}` (L1027--1028) and Lemma `\label{lem:locked_classes3}` (L1375--1377):
- Core 4 vertices `{0, 1, 2, 3}` (`0 = u, 1 = j₁, 2 = j₂, 3 = w`).
- `I_s = {0, 1, 2}`, `I_t = {3, 4, 5}`, `X = {0, 1, 2, 3, 4, 5}`.
- `3` is adjacent to `1, 2`; `4` is adjacent to `0, 1`; `5` is adjacent to `0, 2`.
- `C = {6, 7, 8}` (`xNbr = {1, 2}`), `I = {6, 7, 8}` ($3$-clean for `I_s`).
- `D₂ = {9, 10, 11, 12, 13}` (`xNbr = {0, 1}`, size `5`).
- `D₃ = {14, 15, 16, 17, 18}` (`xNbr = {0, 2}`, size `5`).
- `D = {19, 20, 21, 22, 23}` (`xNbr = {0, 3}`, size `5`).
Every vertex outside `{0, 1, 2, 3}` has degree exactly `2`, with both neighbors in `{0, 1, 2, 3}`.
-/
private def ce3Dir (u v : Fin 24) : Bool :=
  (u.val = 3 ∧ (v.val = 1 ∨ v.val = 2)) ||
  (u.val = 4 ∧ (v.val = 0 ∨ v.val = 1)) ||
  (u.val = 5 ∧ (v.val = 0 ∨ v.val = 2)) ||
  (6 ≤ u.val ∧ u.val ≤ 8 ∧ (v.val = 1 ∨ v.val = 2)) ||
  (9 ≤ u.val ∧ u.val ≤ 13 ∧ (v.val = 0 ∨ v.val = 1)) ||
  (14 ≤ u.val ∧ u.val ≤ 18 ∧ (v.val = 0 ∨ v.val = 2)) ||
  (19 ≤ u.val ∧ u.val ≤ 23 ∧ (v.val = 0 ∨ v.val = 3))

private def ce3Graph : SimpleGraph (Fin 24) where
  Adj u v := (ce3Dir u v || ce3Dir v u) = true
  symm := ⟨fun _ _ h ↦ by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    simp only [Bool.or_eq_true, or_self, ce3Dir, decide_eq_true_eq] at h
    omega⟩

private instance instDecidableRelCe3GraphAdj : DecidableRel ce3Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((ce3Dir u v || ce3Dir v u) = true))

private lemma ce3Dir_eq_false_of_ge_four {u v : Fin 24} (hv : 4 ≤ v.val) :
    ce3Dir u v = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

private lemma ce3Graph_adj_of_ge_four {v u : Fin 24} (hv : 4 ≤ v.val) :
    ce3Graph.Adj v u ↔ ce3Dir v u = true := by
  change (ce3Dir v u || ce3Dir u v) = true ↔ ce3Dir v u = true
  rw [ce3Dir_eq_false_of_ge_four hv, Bool.or_false]

private lemma ce3Graph_adj_of_ge_six {v u : Fin 24} (hv : 6 ≤ v.val) :
    ce3Graph.Adj v u ↔
      (v.val ≤ 8 ∧ (u.val = 1 ∨ u.val = 2)) ∨
      (9 ≤ v.val ∧ v.val ≤ 13 ∧ (u.val = 0 ∨ u.val = 1)) ∨
      (14 ≤ v.val ∧ v.val ≤ 18 ∧ (u.val = 0 ∨ u.val = 2)) ∨
      (19 ≤ v.val ∧ (u.val = 0 ∨ u.val = 3)) := by
  rw [ce3Graph_adj_of_ge_four (by omega)]
  have hlt := v.isLt
  simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq]
  omega

private lemma ce3Graph_isTopologicallyPlanar : ce3Graph.IsTopologicallyPlanar := by
  refine (isTopologicallyPlanar_iff_isWagnerPlanar ce3Graph).mpr ?_
  let S : Finset (Fin 24) := {0, 1, 2, 3}
  have hmemS : ∀ x : Fin 24, x ∈ S ↔ x.val < 4 := fun x ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  refine isWagnerPlanar_of_card_core_le_four (S := S) (by decide) ?_ ?_
  · intro v hv u huv
    rw [hmemS] at hv ⊢
    rw [ce3Graph_adj_of_ge_four (by omega)] at huv
    simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at huv
    omega
  · intro v hv
    rw [hmemS] at hv
    have hv4 : 4 ≤ v.val := by omega
    have hlt := v.isLt
    have hexpair : ∃ a b : Fin 24, ∀ u : Fin 24, ce3Graph.Adj v u → u = a ∨ u = b := by
      have hadj : ∀ u : Fin 24, ce3Graph.Adj v u ↔ ce3Dir v u = true := fun u ↦
        ce3Graph_adj_of_ge_four hv4
      by_cases h4 : v.val = 4
      · exact ⟨0, 1, fun u hu ↦ by
          rw [hadj] at hu; simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at hu
          simp only [Fin.ext_iff]; omega⟩
      · by_cases h5 : v.val = 5
        · exact ⟨0, 2, fun u hu ↦ by
            rw [hadj] at hu; simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at hu
            simp only [Fin.ext_iff]; omega⟩
        · by_cases h8 : v.val ≤ 8
          · exact ⟨1, 2, fun u hu ↦ by
              rw [hadj] at hu; simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at hu
              simp only [Fin.ext_iff]; omega⟩
          · by_cases h13 : v.val ≤ 13
            · exact ⟨0, 1, fun u hu ↦ by
                rw [hadj] at hu; simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at hu
                simp only [Fin.ext_iff]; omega⟩
            · by_cases h18 : v.val ≤ 18
              · exact ⟨0, 2, fun u hu ↦ by
                  rw [hadj] at hu; simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at hu
                  simp only [Fin.ext_iff]; omega⟩
              · exact ⟨0, 3, fun u hu ↦ by
                  rw [hadj] at hu; simp only [ce3Dir, Bool.or_eq_true, decide_eq_true_eq] at hu
                  simp only [Fin.ext_iff]; omega⟩
    obtain ⟨a, b, hab⟩ := hexpair
    calc (Finset.univ.filter (ce3Graph.Adj v)).card
        ≤ ({a, b} : Finset (Fin 24)).card := Finset.card_le_card fun u hu ↦ by
          rcases hab u (Finset.mem_filter.mp hu).2 with rfl | rfl <;> simp
      _ ≤ 2 := Finset.card_le_two

private lemma ce3_xNbr_val (v : Fin 24) (hv : 6 ≤ v.val) :
    xNbr ce3Graph ({0, 1, 2, 3, 4, 5} : Finset (Fin 24)) v =
      if v.val ≤ 8 then {1, 2}
      else if v.val ≤ 13 then {0, 1}
      else if v.val ≤ 18 then {0, 2}
      else {0, 3} := by
  ext x
  rw [mem_xNbr_iff, ce3Graph_adj_of_ge_six hv]
  have hmem6 : x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 24)) ↔ x.val < 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hmem6]
  split_ifs with h8 h13 h18 <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> omega

private lemma ce3_projClasses :
    let X : Finset (Fin 24) := keyVertices ({0, 1, 2} : Finset (Fin 24)) {3, 4, 5}
    X = {0, 1, 2, 3, 4, 5} ∧
    projClass ce3Graph X {1, 2} = {6, 7, 8} ∧
    projClass ce3Graph X {0, 1} = {9, 10, 11, 12, 13} ∧
    projClass ce3Graph X {0, 2} = {14, 15, 16, 17, 18} ∧
    projClass ce3Graph X {0, 3} = {19, 20, 21, 22, 23} := by
  intro X
  have hX : X = ({0, 1, 2, 3, 4, 5} : Finset (Fin 24)) := by
    dsimp only [X]; rw [keyVertices_def]; decide
  have hmemX : ∀ v : Fin 24, v ∈ X ↔ v.val < 6 := fun v ↦ by
    rw [hX]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  refine ⟨hX, ?_, ?_, ?_, ?_⟩
  · ext v
    rw [mem_projClass_iff, hmemX]
    constructor
    · rintro ⟨hv, hnbr⟩
      rw [hX, ce3_xNbr_val v (by omega)] at hnbr
      split_ifs at hnbr with h8 h13 h18
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      · exact absurd hnbr (by decide)
      · exact absurd hnbr (by decide)
      · exact absurd hnbr (by decide)
    · intro hv
      have hb : 6 ≤ v.val ∧ v.val ≤ 8 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv; omega
      refine ⟨by omega, ?_⟩
      rw [hX, ce3_xNbr_val v hb.1]; simp [hb.2]
  · ext v
    rw [mem_projClass_iff, hmemX]
    constructor
    · rintro ⟨hv, hnbr⟩
      rw [hX, ce3_xNbr_val v (by omega)] at hnbr
      split_ifs at hnbr with h8 h13 h18
      · exact absurd hnbr (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      · exact absurd hnbr (by decide)
      · exact absurd hnbr (by decide)
    · intro hv
      have hb : 9 ≤ v.val ∧ v.val ≤ 13 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv; omega
      refine ⟨by omega, ?_⟩
      rw [hX, ce3_xNbr_val v (by omega)]
      simp [show ¬ v.val ≤ 8 by omega, hb.2]
  · ext v
    rw [mem_projClass_iff, hmemX]
    constructor
    · rintro ⟨hv, hnbr⟩
      rw [hX, ce3_xNbr_val v (by omega)] at hnbr
      split_ifs at hnbr with h8 h13 h18
      · exact absurd hnbr (by decide)
      · exact absurd hnbr (by decide)
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      · exact absurd hnbr (by decide)
    · intro hv
      have hb : 14 ≤ v.val ∧ v.val ≤ 18 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv; omega
      refine ⟨by omega, ?_⟩
      rw [hX, ce3_xNbr_val v (by omega)]
      simp [show ¬ v.val ≤ 8 by omega, show ¬ v.val ≤ 13 by omega, hb.2]
  · ext v
    rw [mem_projClass_iff, hmemX]
    constructor
    · rintro ⟨hv, hnbr⟩
      rw [hX, ce3_xNbr_val v (by omega)] at hnbr
      split_ifs at hnbr with h8 h13 h18
      · exact absurd hnbr (by decide)
      · exact absurd hnbr (by decide)
      · exact absurd hnbr (by decide)
      · have := v.isLt
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · intro hv
      have hb : 19 ≤ v.val := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv; omega
      refine ⟨by omega, ?_⟩
      rw [hX, ce3_xNbr_val v (by omega)]
      simp [show ¬ v.val ≤ 8 by omega, show ¬ v.val ≤ 13 by omega,
        show ¬ v.val ≤ 18 by omega]

private lemma ce3_isIndepSet_of_forall {S : Finset (Fin 24)}
    (h : ∀ u ∈ S, ∀ v ∈ S, ¬ ce3Graph.Adj u v) : ce3Graph.IsIndepSet (S : Set (Fin 24)) :=
  fun u hu v hv _ ↦ h u hu v hv

private lemma ce3_isThreeClean_and_not_greedy :
    let I_s : Finset (Fin 24) := {0, 1, 2}
    let I_t : Finset (Fin 24) := {3, 4, 5}
    let I : Finset (Fin 24) := {6, 7, 8}
    let X : Finset (Fin 24) := keyVertices I_s I_t
    IsThreeClean ce3Graph X I_s I ∧ ¬ IsGreedy ce3Graph I_s I := by
  intro I_s I_t I X
  obtain ⟨hX, hPC, _, _, _⟩ := ce3_projClasses
  have hIs_ind : ce3Graph.IsIndepSet (I_s : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have hI_ind : ce3Graph.IsIndepSet (I : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have hI_C2 : I ⊆ classC2 ce3Graph X := by
    intro v hv
    rw [mem_classC2_iff]
    dsimp only [X]; rw [hX]
    have hb : 6 ≤ v.val ∧ v.val ≤ 8 := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv; omega
    refine ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega, ?_⟩
    rw [ce3_xNbr_val v hb.1]; simp [hb.2]
  have hY_C : ({1, 2} : Finset (Fin 24)) ∈ twoClassKeys ce3Graph X := by
    rw [mem_twoClassKeys_iff, hPC]
    exact ⟨by dsimp only [X]; rw [hX]; decide, by decide, 6, by decide⟩
  refine ⟨?_, ?_⟩
  · rw [isThreeClean_iff]
    refine ⟨hI_ind, hI_C2, {1, 2}, hY_C, 1, 2, 6, 7, 8, ?_,
      by rw [hPC]; decide, by rw [hPC]; decide, by rw [hPC]; decide,
      by decide, by decide, by decide⟩
    rw [isWeaklyGreedyWith_iff]
    refine ⟨hIs_ind, hI_ind, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, ?_⟩
    have hact_eq : (I_s.erase 1).erase 2 ∪ {6, 7} = ({0, 6, 7} : Finset (Fin 24)) := by decide
    rw [hact_eq]
    have h067_ind : ce3Graph.IsIndepSet (({0, 6, 7} : Finset (Fin 24)) : Set (Fin 24)) :=
      ce3_isIndepSet_of_forall (by decide)
    refine IsGreedy.of_replace h067_ind (v := 0) (w := 8)
      (by decide) (by decide) (by decide) (by decide) ?_
    have hrep : insert (8 : Fin 24) (({0, 6, 7} : Finset (Fin 24)).erase 0) = I := by decide
    rw [hrep]
    exact IsGreedy.refl hI_ind
  · rw [isGreedy_iff]
    rintro ⟨_, _, a, b, ha, hb, _, hind⟩
    have hcard : I_s.card = 3 := by decide
    have h1 := hind 1 (by omega)
    let i0 : Fin I_s.card := ⟨0, by omega⟩
    let i1 : Fin I_s.card := ⟨1, by omega⟩
    let i2 : Fin I_s.card := ⟨2, by omega⟩
    have hne12 : a i1 ≠ a i2 := a.injective.ne (by simp [i1, i2, Fin.ext_iff])
    have hor : a i1 = 1 ∨ a i1 = 2 ∨ a i2 = 1 ∨ a i2 = 2 := by
      have ha1 := ha i1; have ha2 := ha i2
      simp only [I_s, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha1 ha2
      simp only [Fin.ext_iff] at hne12 ⊢
      omega
    have hadj12 : ∀ w ∈ I, ce3Graph.Adj w 1 ∧ ce3Graph.Adj w 2 := by decide
    have hb_mem : b i0 ∈ {v : Fin 24 | (∃ i : Fin I_s.card, i.val < 1 ∧ b i = v) ∨
        (∃ i : Fin I_s.card, 1 ≤ i.val ∧ a i = v)} := Or.inl ⟨i0, by simp [i0], rfl⟩
    have ha1_mem : a i1 ∈ {v : Fin 24 | (∃ i : Fin I_s.card, i.val < 1 ∧ b i = v) ∨
        (∃ i : Fin I_s.card, 1 ≤ i.val ∧ a i = v)} := Or.inr ⟨i1, by simp [i1], rfl⟩
    have ha2_mem : a i2 ∈ {v : Fin 24 | (∃ i : Fin I_s.card, i.val < 1 ∧ b i = v) ∨
        (∃ i : Fin I_s.card, 1 ≤ i.val ∧ a i = v)} := Or.inr ⟨i2, by simp [i2], rfl⟩
    rcases hor with h | h | h | h
    · have hadj : ce3Graph.Adj (b i0) (a i1) := h ▸ (hadj12 (b i0) (hb i0)).1
      exact h1 hb_mem ha1_mem hadj.ne hadj
    · have hadj : ce3Graph.Adj (b i0) (a i1) := h ▸ (hadj12 (b i0) (hb i0)).2
      exact h1 hb_mem ha1_mem hadj.ne hadj
    · have hadj : ce3Graph.Adj (b i0) (a i2) := h ▸ (hadj12 (b i0) (hb i0)).1
      exact h1 hb_mem ha2_mem hadj.ne hadj
    · have hadj : ce3Graph.Adj (b i0) (a i2) := h ▸ (hadj12 (b i0) (hb i0)).2
      exact h1 hb_mem ha2_mem hadj.ne hadj

private lemma ce3_canUnlock_and_reachable :
    CanUnlock ce3Graph ({0, 1, 2} : Finset (Fin 24)) {0, 1} ∧
    TokenJumpReachable ce3Graph ({0, 1, 2} : Finset (Fin 24)) {6, 7, 8} := by
  have h0 : ce3Graph.IsIndepSet (({0, 1, 2} : Finset (Fin 24)) : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have h1 : ce3Graph.IsIndepSet (({19, 1, 2} : Finset (Fin 24)) : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have h2 : ce3Graph.IsIndepSet (({19, 4, 2} : Finset (Fin 24)) : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have h3 : ce3Graph.IsIndepSet (({19, 4, 6} : Finset (Fin 24)) : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have h4 : ce3Graph.IsIndepSet (({19, 7, 6} : Finset (Fin 24)) : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have h5 : ce3Graph.IsIndepSet (({6, 7, 8} : Finset (Fin 24)) : Set (Fin 24)) :=
    ce3_isIndepSet_of_forall (by decide)
  have hs1 : TokenJumpAdj ce3Graph {0, 1, 2} {19, 1, 2} := by
    have heq : insert (19 : Fin 24) (({0, 1, 2} : Finset (Fin 24)).erase 0) = {19, 1, 2} := by
      decide
    rw [← heq]; exact TokenJumpAdj.of_insert_erase h0 (heq ▸ h1) (by decide) (by decide)
  have hs2 : TokenJumpAdj ce3Graph {19, 1, 2} {19, 4, 2} := by
    have heq : insert (4 : Fin 24) (({19, 1, 2} : Finset (Fin 24)).erase 1) = {19, 4, 2} := by
      decide
    rw [← heq]; exact TokenJumpAdj.of_insert_erase h1 (heq ▸ h2) (by decide) (by decide)
  have hs3 : TokenJumpAdj ce3Graph {19, 4, 2} {19, 4, 6} := by
    have heq : insert (6 : Fin 24) (({19, 4, 2} : Finset (Fin 24)).erase 2) = {19, 4, 6} := by
      decide
    rw [← heq]; exact TokenJumpAdj.of_insert_erase h2 (heq ▸ h3) (by decide) (by decide)
  have hs4 : TokenJumpAdj ce3Graph {19, 4, 6} {19, 7, 6} := by
    have heq : insert (7 : Fin 24) (({19, 4, 6} : Finset (Fin 24)).erase 4) = {19, 7, 6} := by
      decide
    rw [← heq]; exact TokenJumpAdj.of_insert_erase h3 (heq ▸ h4) (by decide) (by decide)
  have hs5 : TokenJumpAdj ce3Graph {19, 7, 6} {6, 7, 8} := by
    have heq : insert (8 : Fin 24) (({19, 7, 6} : Finset (Fin 24)).erase 19) = {6, 7, 8} := by
      decide
    rw [← heq]; exact TokenJumpAdj.of_insert_erase h4 (heq ▸ h5) (by decide) (by decide)
  refine ⟨canUnlock_iff.mpr ⟨{19, 1, 2}, TokenJumpReachable.single hs1,
      by rw [isUnlocked_iff]; decide⟩,
    ((TokenJumpReachable.single hs1).trans (TokenJumpReachable.single hs2)).trans
      (((TokenJumpReachable.single hs3).trans (TokenJumpReachable.single hs4)).trans
        (TokenJumpReachable.single hs5))⟩

private lemma ce3_frozen_in_S' :
    let I_s : Finset (Fin 24) := {0, 1, 2}
    let S' : Finset (Fin 24) := Finset.univ \ {19, 20, 21, 22, 23}
    ∀ J : Finset (Fin 24),
      TokenJumpReachableWithin ce3Graph (S' : Set (Fin 24)) I_s J → J = I_s := by
  intro I_s S'
  have htwo_nbrs : ∀ w : Fin 24, w ∉ I_s → w ∈ S' →
      ∃ a ∈ I_s, ∃ b ∈ I_s, a ≠ b ∧ ce3Graph.Adj w a ∧ ce3Graph.Adj w b := by decide
  have hno_step : ∀ J' : Finset (Fin 24), (J' : Set (Fin 24)) ⊆ (S' : Set (Fin 24)) →
      ¬ TokenJumpAdj ce3Graph I_s J' := by
    intro J' hJ'S hadj
    obtain ⟨_, hJ'ind, v, _, w, hwIs, hJ'eq⟩ := tokenJumpAdj_iff_insert_erase.mp hadj
    have hwS' : w ∈ S' := hJ'S (by rw [Finset.mem_coe, hJ'eq]; exact Finset.mem_insert_self w _)
    obtain ⟨a, haIs, b, hbIs, hab, hwa, hwb⟩ := htwo_nbrs w hwIs hwS'
    by_cases hav : a = v
    · subst hav
      have hbJ' : b ∈ J' := by
        rw [hJ'eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbIs⟩)
      exact hJ'ind (by rw [hJ'eq]; exact Finset.mem_insert_self w _) hbJ' hwb.ne hwb
    · have haJ' : a ∈ J' := by
        rw [hJ'eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hav, haIs⟩)
      exact hJ'ind (by rw [hJ'eq]; exact Finset.mem_insert_self w _) haJ' hwa.ne hwa
  intro J hJ
  rw [tokenJumpReachableWithin_iff] at hJ
  induction hJ with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact (hno_step _ hstep.2.2 hstep.1).elim

/-- **Counterexample ("moreover" clauses of Lemmas `\label{lem:reduc-equiv}` (L1070--1077) and
`\label{lem:locked_classes3}` (L1436--1445))**:
There exists a $24$-vertex topologically planar graph `G` with equal-sized independent sets
`I_s, I_t` of size `3` (`X = I_s ∪ I_t`), an independent set `I` that is $3$-clean (hence weakly
clean) and not $I_s$-greedy, and a vertex subset `S' ⊆ V` formed from `G` by deleting vertices
solely outside `I` inside a single $2$-class `D` of size `5` sharing a key vertex (`0`) with
another $2$-class `D₂` of size `5`, such that:
1. From `I_s` in `G` we can unlock `D₂` (size `5`, $I_s$-locked) which shares key vertex `0` with
   `D₃` (size `5`, $I_s$-locked), and `I_s` is token-jump reachable to `I` in `G`.
2. Every vertex important in `G` remains important in `S'` (both under `IsImportantIn` and under
   `IsImportantForIn`).
3. Yet no token-jumping sequence staying within `S'` transforms `I_s` into any $3$-element subset
   of `I` (in fact `I_s` is completely frozen in `S'`). -/
theorem erratum_lem_reduc_equiv_and_locked_classes3_moreover :
    ∃ (G : SimpleGraph (Fin 24)) (_ : DecidableRel G.Adj)
      (I_s I_t I Y_D Y₂ Y₃ S' : Finset (Fin 24)),
      G.IsTopologicallyPlanar ∧
      G.IsIndepSet (I_s : Set (Fin 24)) ∧ G.IsIndepSet (I_t : Set (Fin 24)) ∧
      I_s.card = 3 ∧ I_t.card = 3 ∧
      let X := keyVertices I_s I_t
      IsThreeClean G X I_s I ∧ IsWeaklyClean G X I_s I ∧ ¬ IsGreedy G I_s I ∧
      Y_D ∈ twoClassKeys G X ∧ Y₂ ∈ twoClassKeys G X ∧ Y₃ ∈ twoClassKeys G X ∧
      Y_D ≠ Y₂ ∧ Y₂ ≠ Y₃ ∧
      (∃ x, x ∈ Y_D ∧ x ∈ Y₂) ∧ (∃ x, x ∈ Y₂ ∧ x ∈ Y₃) ∧
      5 ≤ (projClass G X Y_D).card ∧ 5 ≤ (projClass G X Y₂).card ∧
      5 ≤ (projClass G X Y₃).card ∧
      CanUnlock G I_s Y₂ ∧
      TokenJumpReachable G I_s I ∧
      I_s ⊆ S' ∧ I_t ⊆ S' ∧ I ⊆ S' ∧
      (∀ v, v ∉ S' → v ∈ projClass G X Y_D ∧ v ∉ I) ∧
      (∀ x, IsImportantIn G X Finset.univ x → IsImportantIn G X S' x) ∧
      (∀ x, IsImportantForIn G X I_s Finset.univ x → IsImportantForIn G X I_s S' x) ∧
      ∀ J ⊆ I, J.card = 3 → ¬ TokenJumpReachableWithin G (S' : Set (Fin 24)) I_s J := by
  let I_s : Finset (Fin 24) := {0, 1, 2}
  let I_t : Finset (Fin 24) := {3, 4, 5}
  let I : Finset (Fin 24) := {6, 7, 8}
  let Y_C : Finset (Fin 24) := {1, 2}
  let Y_D : Finset (Fin 24) := {0, 3}
  let Y₂ : Finset (Fin 24) := {0, 1}
  let Y₃ : Finset (Fin 24) := {0, 2}
  let X : Finset (Fin 24) := keyVertices I_s I_t
  let S' : Finset (Fin 24) := Finset.univ \ {19, 20, 21, 22, 23}
  obtain ⟨hX, hPC, hPD₂, hPD₃, hPD⟩ := ce3_projClasses
  obtain ⟨h3clean, hnot_greedy⟩ := ce3_isThreeClean_and_not_greedy
  obtain ⟨hcan, hreach_I⟩ := ce3_canUnlock_and_reachable
  have hX' : X = ({0, 1, 2, 3, 4, 5} : Finset (Fin 24)) := hX
  have hY_D : Y_D ∈ twoClassKeys ce3Graph X := by
    rw [mem_twoClassKeys_iff, hPD]; exact ⟨by rw [hX']; decide, by decide, 19, by decide⟩
  have hY₂ : Y₂ ∈ twoClassKeys ce3Graph X := by
    rw [mem_twoClassKeys_iff, hPD₂]; exact ⟨by rw [hX']; decide, by decide, 9, by decide⟩
  have hY₃ : Y₃ ∈ twoClassKeys ce3Graph X := by
    rw [mem_twoClassKeys_iff, hPD₃]; exact ⟨by rw [hX']; decide, by decide, 14, by decide⟩
  have hD₂_card : (projClass ce3Graph X Y₂ ∩ S').card = 5 := by rw [hPD₂]; decide
  have hD₃_card : (projClass ce3Graph X Y₃ ∩ S').card = 5 := by rw [hPD₃]; decide
  have h_imp0 : IsImportantIn ce3Graph X S' 0 := by
    rw [isImportantIn_iff]
    exact ⟨by rw [hX']; decide, Or.inr ⟨Y₂, hY₂, Y₃, hY₃, by decide, by decide, by decide,
      by omega, by omega⟩⟩
  have h_impFor0 : IsImportantForIn ce3Graph X I_s S' 0 := by
    rw [isImportantForIn_iff]
    exact ⟨by decide, Or.inr ⟨Y₂, hY₂, Y₃, hY₃, by decide, by decide, by decide,
      by decide, by decide, by omega, by omega⟩⟩
  have hclass_enum : ∀ Y ∈ twoClassKeys ce3Graph X, Y = Y_C ∨ Y = Y_D ∨ Y = Y₂ ∨ Y = Y₃ := by
    intro Y hY
    obtain ⟨_, _, v, hv⟩ := mem_twoClassKeys_iff.mp hY
    have hvX : ¬ v.val < 6 := by
      have hv_not := (mem_projClass_iff.mp hv).1
      rw [hX'] at hv_not
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hv_not
      omega
    have hYeq : Y = xNbr ce3Graph ({0, 1, 2, 3, 4, 5} : Finset (Fin 24)) v := by
      rw [← hX']; exact (mem_projClass_iff.mp hv).2.symm
    rw [hYeq, ce3_xNbr_val v (by omega)]
    split_ifs <;> simp [Y_C, Y_D, Y₂, Y₃]
  have h_only_imp0 : ∀ x, IsImportantIn ce3Graph X Finset.univ x → x = 0 := by
    intro x hx
    rw [isImportantIn_iff] at hx
    rcases hx with ⟨_, ⟨Y, hY, _, h7⟩ | ⟨Ya, hYa, Yb, hYb, hne, hxa, hxb, h5a, h5b⟩⟩
    · exfalso
      have hcard_le5 : (projClass ce3Graph X Y).card ≤ 5 := by
        rcases hclass_enum Y hY with rfl | rfl | rfl | rfl
        · rw [hPC]; decide
        · rw [hPD]; decide
        · rw [hPD₂]; decide
        · rw [hPD₃]; decide
      have hinter : (projClass ce3Graph X Y ∩ Finset.univ).card =
          (projClass ce3Graph X Y).card := by simp
      omega
    · have hclass_ge5 : ∀ Y ∈ twoClassKeys ce3Graph X,
          5 ≤ (projClass ce3Graph X Y ∩ Finset.univ).card → Y = Y_D ∨ Y = Y₂ ∨ Y = Y₃ := by
        intro Y hY h5
        rcases hclass_enum Y hY with rfl | rfl | rfl | rfl
        · rw [Finset.inter_univ, hPC] at h5; exact absurd h5 (by decide)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hpair0 : ∀ {a b : Fin 24}, a ≠ b → x ∈ ({0, a} : Finset (Fin 24)) →
          x ∈ ({0, b} : Finset (Fin 24)) → x = 0 := fun hab ha hb ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl
        · rfl
        · rcases hb with rfl | hEq
          · rfl
          · exact (hab hEq).elim
      rcases hclass_ge5 Ya hYa h5a with rfl | rfl | rfl <;>
        rcases hclass_ge5 Yb hYb h5b with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hpair0 (by decide) hxa hxb
      · exact hpair0 (by decide) hxa hxb
      · exact hpair0 (by decide) hxa hxb
      · exact (hne rfl).elim
      · exact hpair0 (by decide) hxa hxb
      · exact hpair0 (by decide) hxa hxb
      · exact hpair0 (by decide) hxa hxb
      · exact (hne rfl).elim
  refine ⟨ce3Graph, instDecidableRelCe3GraphAdj, I_s, I_t, I, Y_D, Y₂, Y₃, S',
    ce3Graph_isTopologicallyPlanar, ce3_isIndepSet_of_forall (by decide),
    ce3_isIndepSet_of_forall (by decide), by decide, by decide,
    h3clean, isWeaklyClean_iff.mpr (Or.inl h3clean), hnot_greedy,
    hY_D, hY₂, hY₃, by decide, by decide,
    ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
    by rw [hPD]; decide, by rw [hPD₂]; decide, by rw [hPD₃]; decide,
    hcan, hreach_I, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [hPD]
    revert v hv; decide
  · intro x hx
    rw [h_only_imp0 x hx]
    exact h_imp0
  · intro x hx
    rw [h_only_imp0 x (hx.isImportantIn (by rw [hX']; decide))]
    exact h_impFor0
  · intro J hJI _ hreach
    have hEq : J = I_s := ce3_frozen_in_S' J hreach
    have hdisj : Disjoint I_s I := by decide
    have hmem0 : (0 : Fin 24) ∈ I := hJI (hEq ▸ by decide : (0 : Fin 24) ∈ J)
    exact Finset.disjoint_left.mp hdisj (by decide) hmem0

end Counterexample3

end Papers.arxiv_2506_03319
