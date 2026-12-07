module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   common independent set", arXiv:2501.04342v3, https://arxiv.org/abs/2501.04342v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04342.AuxDigraph

import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Representable
import Mathlib.Tactic.TautoSet

/-!
# Transfinite Path-Sequence Base Exchange

This module formalizes Lemma 3.8 in Section 3.3 of Attila Joó,
*Hindrance from a wasteful common independent set* (`arXiv:2501.04342v3`), proving simultaneous
base exchange and auxiliary-digraph invariance along a transfinite sequence of shortcut-free
directed paths whose later paths avoid all escorting circuits of earlier paths:

* `isBase_applyArcs_seq`: simultaneous base preservation on both sides along an ordinal-indexed
  sequence of shortcut-free paths in `pairDigraph M N B_M B_N`.
* `induceDigraph_applyArcs_seq_eq`: invariance of the induced auxiliary digraphs outside the union
  of all escorting circuits along the sequence.
* `lemma38_literal_counterexample`: finite (`Fin 4`) counterexample refuting the literal wording
  of Lemma 3.8 on the `N`-side (`applyArcsLeft N B_N` rather than `applyArcsRight N B_N`).

## Main declarations

* `Papers.arxiv_2501_04342.isBase_applyArcs_seq`
* `Papers.arxiv_2501_04342.induceDigraph_applyArcs_seq_eq`
* `Papers.arxiv_2501_04342.lemma38_literal_counterexample`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 3.3 (`A new auxiliary digraph`), Lemma 3.8: `isBase_applyArcs_seq`,
    `induceDigraph_applyArcs_seq_eq` (see also `lemma38_literal_counterexample`).

## Formalization Notes

* Lemma 3.8 (`\label{lem: base exchange path sequence}`, `arXiv:2501.04342v3`,
  `quasi_hindrance.tex:589-591`): the statement literally says $B_M^\xi$ and $B_N^\xi$ are obtained
  by adding the tails and deleting the heads of the arcs in $A(\mathcal{P}) \cap D(B_M)$ and in
  $A(\mathcal{P}) \cap D(B_N)$ respectively (`applyArcsLeft N B_N`). As required by the
  definitions in Section 3.3 (`quasi_hindrance.tex:522-523`), Claim 3.6's proof (`line 546`), and
  Claims 4.14/4.17 (`lines 993-994, 1004`), the intended operation on the $N$-side adds the heads
  and deletes the tails of the arcs in $A(\mathcal{P}) \cap D^{-1}(B_N)$ (`applyArcsRight N B_N`).
  `lemma38_literal_counterexample` constructs an explicit 4-element finitary matroid pair
  refuting the literal `applyArcsLeft N B_N` formulation; Claim 3.6 (`line 536`) contains the same
  parenthetical typo. See `README.md#formalization-notes`.
-/

@[expose] public section

open Cardinal Ordinal Set
open scoped Matroid

namespace Papers.arxiv_2501_04342

section TransfinitePathSequence

variable {α : Type*} {M N : Matroid α} {B_M B_N : Set α}

private lemma isDirPath_pairDigraph_reverse {P : List α}
    (hP : IsDirPath (pairDigraph M N B_M B_N) P) :
    IsDirPath (pairDigraph N M B_N B_M) P.reverse :=
  revDigraph_pairDigraph M N B_M B_N ▸ hP.reverse

private lemma shortcutFree_pairDigraph_reverse {P : List α}
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P) :
    ShortcutFree (pairDigraph N M B_N B_M) P.reverse :=
  revDigraph_pairDigraph M N B_M B_N ▸ hsf.reverse

private noncomputable def extendPaths {ξ : Ordinal} (P : Set.Iio ξ → List α) (o : Ordinal) :
    List α :=
  if ho : o < ξ then P ⟨o, ho⟩ else []

private noncomputable def seqArcs (Q : Ordinal → List α) (η : Ordinal) : Set (α × α) :=
  ⋃ (o : Ordinal) (_ : o < η), listArcs (Q o)

private noncomputable def seqU (M N : Matroid α) (B_M B_N : Set α) (Q : Ordinal → List α)
    (η : Ordinal) : Set α :=
  ⋃ (o : Ordinal) (_ : o < η), pathEscortUnion M N B_M B_N (Q o)

private lemma seqArcs_add_one (Q : Ordinal → List α) (γ : Ordinal) :
    seqArcs Q (γ + 1) = seqArcs Q γ ∪ listArcs (Q γ) := by
  ext a; simp only [seqArcs, mem_iUnion, mem_union, Order.lt_add_one_iff]
  exact ⟨fun ⟨o, ho, ha⟩ ↦ ho.lt_or_eq.elim (fun h ↦ Or.inl ⟨o, h, ha⟩) fun h ↦ Or.inr (h ▸ ha),
    fun h ↦ h.elim (fun ⟨o, ho, ha⟩ ↦ ⟨o, ho.le, ha⟩) fun ha ↦ ⟨γ, le_rfl, ha⟩⟩

private lemma seqU_add_one (M N : Matroid α) (B_M B_N : Set α) (Q : Ordinal → List α)
    (γ : Ordinal) :
    seqU M N B_M B_N Q (γ + 1) =
      seqU M N B_M B_N Q γ ∪ pathEscortUnion M N B_M B_N (Q γ) := by
  ext x; simp only [seqU, mem_iUnion, mem_union, Order.lt_add_one_iff]
  exact ⟨fun ⟨o, ho, hx⟩ ↦ ho.lt_or_eq.elim (fun h ↦ Or.inl ⟨o, h, hx⟩) fun h ↦ Or.inr (h ▸ hx),
    fun h ↦ h.elim (fun ⟨o, ho, hx⟩ ↦ ⟨o, ho.le, hx⟩) fun hx ↦ ⟨γ, le_rfl, hx⟩⟩

private lemma seqU_mono {M N : Matroid α} {B_M B_N : Set α} {Q : Ordinal → List α}
    {η₁ η₂ : Ordinal} (h : η₁ ≤ η₂) :
    seqU M N B_M B_N Q η₁ ⊆ seqU M N B_M B_N Q η₂ := fun _ hx ↦ by
  obtain ⟨o, ho, hx'⟩ := mem_iUnion₂.mp hx; exact mem_iUnion₂.mpr ⟨o, ho.trans_le h, hx'⟩

private lemma seqArcs_mono {Q : Ordinal → List α} {η₁ η₂ : Ordinal} (h : η₁ ≤ η₂) :
    seqArcs Q η₁ ⊆ seqArcs Q η₂ := fun _ ha ↦ by
  obtain ⟨o, ho, ha'⟩ := mem_iUnion₂.mp ha; exact mem_iUnion₂.mpr ⟨o, ho.trans_le h, ha'⟩

private lemma seqArcs_rev (Q : Ordinal → List α) (η : Ordinal) :
    revDigraph (seqArcs Q η) = seqArcs (fun o ↦ (Q o).reverse) η := by
  ext a; simp only [seqArcs, mem_revDigraph_iff, mem_iUnion, listArcs_reverse]

private lemma seqU_rev (M N : Matroid α) (B_M B_N : Set α) (Q : Ordinal → List α)
    (η : Ordinal) : seqU N M B_N B_M (fun o ↦ (Q o).reverse) η = seqU M N B_M B_N Q η := by
  simp only [seqU, pathEscortUnion_reverse]

private lemma applyArcsLeft_seq_subset_ground (hBM : M.IsBase B_M) (Q : Ordinal → List α)
    (η : Ordinal) : applyArcsLeft M B_M (seqArcs Q η) ⊆ M.E := by
  rintro x (⟨hxB, -⟩ | ⟨a, ⟨-, haM⟩, rfl⟩)
  · exact hBM.subset_ground hxB
  · exact haM.1.1

private lemma applyArcsLeft_seq_symmDiff_subset_seqU {Q : Ordinal → List α} {η : Ordinal} :
    applyArcsLeft M B_M (seqArcs Q η) \ B_M ⊆ seqU M N B_M B_N Q η ∧
      B_M \ applyArcsLeft M B_M (seqArcs Q η) ⊆ seqU M N B_M B_N Q η := by
  constructor
  · rintro x ⟨⟨hx', -⟩ | ⟨a, ⟨ha, haM⟩, rfl⟩, hxB⟩
    · exact (hxB hx').elim
    · obtain ⟨o, ho, hao⟩ := mem_iUnion₂.mp ha
      exact mem_iUnion₂.mpr ⟨o, ho, mem_pathEscortUnion_iff.mpr
        ⟨a, hao, mem_arcEscortUnion_iff.mpr (Or.inl ⟨haM, M.mem_fundCircuit a.1 B_M⟩)⟩⟩
  · rintro x ⟨hxB, hx⟩
    have hdel : ∃ a ∈ seqArcs Q η ∩ auxDigraph M B_M, a.2 = x := by
      by_contra hnot; exact hx (Or.inl ⟨hxB, hnot⟩)
    obtain ⟨a, ⟨ha, haM⟩, rfl⟩ := hdel; obtain ⟨o, ho, hao⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨o, ho, mem_pathEscortUnion_iff.mpr
      ⟨a, hao, mem_arcEscortUnion_iff.mpr (Or.inl ⟨haM, haM.2.1⟩)⟩⟩

private lemma fundCircuit_sdiff_subset_of_induceDigraph_eq {B_M' U : Set α}
    (hBM' : M.IsBase B_M') (hdiff : B_M' \ B_M ⊆ U)
    (hind : induceDigraph (auxDigraph M B_M') (M.E \ U) =
      induceDigraph (auxDigraph M B_M) (M.E \ U))
    {e : α} (he : e ∈ M.E \ (B_M ∪ U)) :
    M.fundCircuit e B_M' \ U ⊆ M.fundCircuit e B_M := by
  intro z ⟨hzC', hzU⟩
  by_cases hze : z = e
  · exact hze ▸ M.mem_fundCircuit e B_M
  · have heB' : e ∉ B_M' := fun h ↦ he.2 (Or.inr (hdiff ⟨h, fun heB ↦ he.2 (Or.inl heB)⟩))
    have harc' : (e, z) ∈ induceDigraph (auxDigraph M B_M') (M.E \ U) :=
      ⟨⟨⟨he.1, heB'⟩, hzC', hze⟩, ⟨he.1, fun h ↦ he.2 (Or.inr h)⟩,
        M.fundCircuit_subset_ground he.1 hBM'.subset_ground hzC', hzU⟩
    rw [hind] at harc'; exact harc'.1.2.1

private lemma mem_auxDigraph_iff_of_induceDigraph_eq {B₁ B₂ U : Set α}
    (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hind : induceDigraph (auxDigraph M B₁) (M.E \ U) =
      induceDigraph (auxDigraph M B₂) (M.E \ U))
    {u v : α} (hu : u ∉ U) (hv : v ∉ U) :
    (u, v) ∈ auxDigraph M B₁ ↔ (u, v) ∈ auxDigraph M B₂ := by
  constructor
  · intro h
    have hm : (u, v) ∈ induceDigraph (auxDigraph M B₁) (M.E \ U) :=
      ⟨h, ⟨h.1.1, hu⟩, ⟨M.fundCircuit_subset_ground h.1.1 hB₁.subset_ground h.2.1, hv⟩⟩
    rw [hind] at hm; exact hm.1
  · intro h
    have hm : (u, v) ∈ induceDigraph (auxDigraph M B₂) (M.E \ U) :=
      ⟨h, ⟨h.1.1, hu⟩, ⟨M.fundCircuit_subset_ground h.1.1 hB₂.subset_ground h.2.1, hv⟩⟩
    rw [← hind] at hm; exact hm.1

private lemma path_in_ind_of_induceDigraph_eq {Q : List α} {B_M' B_N' U : Set α}
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (hBM' : M.IsBase B_M') (hBN' : N.IsBase B_N')
    (hQdir : IsDirPath (pairDigraph M N B_M B_N) Q)
    (hQsf : ShortcutFree (pairDigraph M N B_M B_N) Q)
    (hdj : Disjoint (listVertices Q) U)
    (hindM : induceDigraph (auxDigraph M B_M') (M.E \ U) =
      induceDigraph (auxDigraph M B_M) (M.E \ U))
    (hindN : induceDigraph (auxDigraph N B_N') (N.E \ U) =
      induceDigraph (auxDigraph N B_N) (N.E \ U)) :
    IsDirPath (pairDigraph M N B_M' B_N') Q ∧
      ShortcutFree (pairDigraph M N B_M' B_N') Q ∧
      (∀ a ∈ listArcs Q, (a ∈ auxDigraph M B_M' ↔ a ∈ auxDigraph M B_M)) := by
  have harc_M : ∀ a ∈ listArcs Q, (a ∈ auxDigraph M B_M' ↔ a ∈ auxDigraph M B_M) := fun a ha ↦
    mem_auxDigraph_iff_of_induceDigraph_eq hBM' hBM hindM
      (hdj.notMem_of_mem_left (listArcs_subset_vertices ha).1)
      (hdj.notMem_of_mem_left (listArcs_subset_vertices ha).2)
  refine ⟨⟨hQdir.nonempty, hQdir.nodup, fun a ha ↦ ?_⟩, ?_, harc_M⟩
  · have ha1 := hdj.notMem_of_mem_left (listArcs_subset_vertices ha).1
    have ha2 := hdj.notMem_of_mem_left (listArcs_subset_vertices ha).2
    rcases mem_pairDigraph_iff_mem.mp (hQdir.arc_mem ha) with haM | haN
    · exact mem_pairDigraph_iff_mem.mpr (Or.inl ((harc_M a ha).mpr haM))
    · exact mem_pairDigraph_iff_mem.mpr (Or.inr
        ((mem_auxDigraph_iff_of_induceDigraph_eq hBN' hBN hindN ha2 ha1).mpr haN))
  · intro i j hij harc
    have hiU := hdj.notMem_of_mem_left (List.getElem_mem i.isLt)
    have hjU := hdj.notMem_of_mem_left (List.getElem_mem j.isLt)
    rcases mem_pairDigraph_iff_mem.mp harc with hM' | hN'
    · exact hQsf i j hij (mem_pairDigraph_iff_mem.mpr
        (Or.inl ((mem_auxDigraph_iff_of_induceDigraph_eq hBM' hBM hindM hiU hjU).mp hM')))
    · exact hQsf i j hij (mem_pairDigraph_iff_mem.mpr
        (Or.inr ((mem_auxDigraph_iff_of_induceDigraph_eq hBN' hBN hindN hjU hiU).mp hN')))

private lemma applyArcsLeft_succ_eq {M N : Matroid α} {B_M : Set α}
    {Q : Ordinal → List α} {γ : Ordinal}
    (harc : ∀ a ∈ listArcs (Q γ),
      (a ∈ auxDigraph M (applyArcsLeft M B_M (seqArcs Q γ)) ↔ a ∈ auxDigraph M B_M))
    (hdj : Disjoint (listVertices (Q γ)) (seqU M N B_M B_N Q γ)) :
    applyArcsLeft M B_M (seqArcs Q (γ + 1)) =
      applyArcsLeft M (applyArcsLeft M B_M (seqArcs Q γ)) (listArcs (Q γ)) := by
  let A₀ := seqArcs Q γ ∩ auxDigraph M B_M; let A₁ := listArcs (Q γ) ∩ auxDigraph M B_M
  have hA₁_eq : listArcs (Q γ) ∩ auxDigraph M (applyArcsLeft M B_M (seqArcs Q γ)) = A₁ := by
    ext a; exact and_congr_right fun ha ↦ harc a ha
  have hA₀_sub : ∀ a ∈ A₀, a.1 ∈ seqU M N B_M B_N Q γ ∧ a.2 ∈ seqU M N B_M B_N Q γ := by
    rintro a ⟨ha, haM⟩; obtain ⟨o, ho, hao⟩ := mem_iUnion₂.mp ha
    exact ⟨mem_iUnion₂.mpr ⟨o, ho, mem_pathEscortUnion_iff.mpr
        ⟨a, hao, mem_arcEscortUnion_iff.mpr (Or.inl ⟨haM, M.mem_fundCircuit a.1 B_M⟩)⟩⟩,
      mem_iUnion₂.mpr ⟨o, ho, mem_pathEscortUnion_iff.mpr
        ⟨a, hao, mem_arcEscortUnion_iff.mpr (Or.inl ⟨haM, haM.2.1⟩)⟩⟩⟩
  have hA_un : seqArcs Q (γ + 1) ∩ auxDigraph M B_M = A₀ ∪ A₁ := by
    rw [seqArcs_add_one, union_inter_distrib_right]
  ext x; rw [applyArcsLeft_def, applyArcsLeft_def, hA_un, image_union, image_union, hA₁_eq]
  change (x ∈ B_M ∧ ¬ (x ∈ Prod.snd '' A₀ ∨ x ∈ Prod.snd '' A₁)) ∨
      (x ∈ Prod.fst '' A₀ ∨ x ∈ Prod.fst '' A₁) ↔
    (x ∈ applyArcsLeft M B_M (seqArcs Q γ) ∧ x ∉ Prod.snd '' A₁) ∨ x ∈ Prod.fst '' A₁
  by_cases hxU : x ∈ seqU M N B_M B_N Q γ
  · have hf1 : x ∉ Prod.fst '' A₁ := fun ⟨a, ha, h⟩ ↦
      hdj.notMem_of_mem_left (listArcs_subset_vertices ha.1).1 (h ▸ hxU)
    have hs1 : x ∉ Prod.snd '' A₁ := fun ⟨a, ha, h⟩ ↦
      hdj.notMem_of_mem_left (listArcs_subset_vertices ha.1).2 (h ▸ hxU)
    simp only [applyArcsLeft_def, mem_union, mem_sdiff] at *; tauto
  · have hf0 : x ∉ Prod.fst '' A₀ := fun ⟨a, ha, h⟩ ↦ hxU (h ▸ (hA₀_sub a ha).1)
    have hs0 : x ∉ Prod.snd '' A₀ := fun ⟨a, ha, h⟩ ↦ hxU (h ▸ (hA₀_sub a ha).2)
    simp only [applyArcsLeft_def, mem_union, mem_sdiff] at *; tauto

private lemma pathEscortUnion_seq_subset {M N : Matroid α} {B_M B_N : Set α}
    {Q : Ordinal → List α} {γ : Ordinal}
    (hBMγ : M.IsBase (applyArcsLeft M B_M (seqArcs Q γ)))
    (hBNγ : N.IsBase (applyArcsRight N B_N (seqArcs Q γ)))
    (hindM : induceDigraph (auxDigraph M (applyArcsLeft M B_M (seqArcs Q γ)))
        (M.E \ seqU M N B_M B_N Q γ) =
      induceDigraph (auxDigraph M B_M) (M.E \ seqU M N B_M B_N Q γ))
    (hindN : induceDigraph (auxDigraph N (applyArcsRight N B_N (seqArcs Q γ)))
        (N.E \ seqU M N B_M B_N Q γ) =
      induceDigraph (auxDigraph N B_N) (N.E \ seqU M N B_M B_N Q γ))
    (hdj : Disjoint (listVertices (Q γ)) (seqU M N B_M B_N Q γ))
    (harcM : ∀ a ∈ listArcs (Q γ),
      (a ∈ auxDigraph M (applyArcsLeft M B_M (seqArcs Q γ)) ↔ a ∈ auxDigraph M B_M))
    (harcN : ∀ a ∈ listArcs (Q γ).reverse,
      (a ∈ auxDigraph N (applyArcsRight N B_N (seqArcs Q γ)) ↔ a ∈ auxDigraph N B_N)) :
    pathEscortUnion M N (applyArcsLeft M B_M (seqArcs Q γ))
        (applyArcsRight N B_N (seqArcs Q γ)) (Q γ) ⊆ seqU M N B_M B_N Q (γ + 1) := by
  intro x hx; rw [seqU_add_one]
  by_cases hxU : x ∈ seqU M N B_M B_N Q γ
  · exact Or.inl hxU
  · refine Or.inr ?_; obtain ⟨a, ha, hxa⟩ := mem_pathEscortUnion_iff.mp hx
    refine mem_pathEscortUnion_iff.mpr ⟨a, ha, ?_⟩
    rcases mem_arcEscortUnion_iff.mp hxa with ⟨haMγ, hxC⟩ | ⟨haNγ, hxC⟩
    · have haM := (harcM a ha).mp haMγ
      have hxC' := fundCircuit_sdiff_subset_of_induceDigraph_eq hBMγ
        applyArcsLeft_seq_symmDiff_subset_seqU.1 hindM
        ⟨haM.1.1, fun h ↦ h.elim haM.1.2 (hdj.notMem_of_mem_left (listArcs_subset_vertices ha).1)⟩
        ⟨hxC, hxU⟩
      exact mem_arcEscortUnion_iff.mpr (Or.inl ⟨haM, hxC'⟩)
    · have ha_rev : a.swap ∈ listArcs (Q γ).reverse := by
        rw [listArcs_reverse, mem_revDigraph_iff, Prod.swap_swap]; exact ha
      have haN := (harcN a.swap ha_rev).mp haNγ
      have hdiff : applyArcsRight N B_N (seqArcs Q γ) \ B_N ⊆ seqU M N B_M B_N Q γ := by
        rw [applyArcsRight_def, seqArcs_rev, ← seqU_rev M N B_M B_N Q γ]
        exact applyArcsLeft_seq_symmDiff_subset_seqU.1
      have hxC' := fundCircuit_sdiff_subset_of_induceDigraph_eq hBNγ hdiff hindN
        ⟨haN.1.1, fun h ↦ h.elim haN.1.2 (hdj.notMem_of_mem_left (listArcs_subset_vertices ha).2)⟩
        ⟨hxC, hxU⟩
      exact mem_arcEscortUnion_iff.mpr (Or.inr ⟨haN, hxC'⟩)

private lemma succ_step_data {M N : Matroid α} {B_M B_N : Set α}
    {Q : Ordinal → List α} {γ : Ordinal}
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (hBMγ : M.IsBase (applyArcsLeft M B_M (seqArcs Q γ)))
    (hBNγ : N.IsBase (applyArcsRight N B_N (seqArcs Q γ)))
    (hindM : induceDigraph (auxDigraph M (applyArcsLeft M B_M (seqArcs Q γ)))
        (M.E \ seqU M N B_M B_N Q γ) =
      induceDigraph (auxDigraph M B_M) (M.E \ seqU M N B_M B_N Q γ))
    (hindN : induceDigraph (auxDigraph N (applyArcsRight N B_N (seqArcs Q γ)))
        (N.E \ seqU M N B_M B_N Q γ) =
      induceDigraph (auxDigraph N B_N) (N.E \ seqU M N B_M B_N Q γ))
    (hQdir : IsDirPath (pairDigraph M N B_M B_N) (Q γ))
    (hQsf : ShortcutFree (pairDigraph M N B_M B_N) (Q γ))
    (hdj : Disjoint (listVertices (Q γ)) (seqU M N B_M B_N Q γ)) :
    IsDirPath (pairDigraph M N (applyArcsLeft M B_M (seqArcs Q γ))
        (applyArcsRight N B_N (seqArcs Q γ))) (Q γ) ∧
      ShortcutFree (pairDigraph M N (applyArcsLeft M B_M (seqArcs Q γ))
        (applyArcsRight N B_N (seqArcs Q γ))) (Q γ) ∧
      applyArcsLeft M B_M (seqArcs Q (γ + 1)) =
        applyArcsLeft M (applyArcsLeft M B_M (seqArcs Q γ)) (listArcs (Q γ)) ∧
      applyArcsRight N B_N (seqArcs Q (γ + 1)) =
        applyArcsRight N (applyArcsRight N B_N (seqArcs Q γ)) (listArcs (Q γ)) ∧
      pathEscortUnion M N (applyArcsLeft M B_M (seqArcs Q γ))
          (applyArcsRight N B_N (seqArcs Q γ)) (Q γ) ⊆ seqU M N B_M B_N Q (γ + 1) ∧
      (∀ a ∈ listArcs (Q γ),
        (a ∈ auxDigraph M (applyArcsLeft M B_M (seqArcs Q γ)) ↔ a ∈ auxDigraph M B_M)) := by
  have hpin := path_in_ind_of_induceDigraph_eq hBM hBN hBMγ hBNγ hQdir hQsf hdj hindM hindN
  have hdj_rev : Disjoint (listVertices (Q γ).reverse)
      (seqU N M B_N B_M (fun o ↦ (Q o).reverse) γ) := by
    rw [listVertices_reverse, seqU_rev]; exact hdj
  have hpin_rev := path_in_ind_of_induceDigraph_eq hBN hBM hBNγ hBMγ
    (isDirPath_pairDigraph_reverse hQdir) (shortcutFree_pairDigraph_reverse hQsf) hdj_rev
    (by simpa [applyArcsRight_def, seqArcs_rev, seqU_rev] using hindN)
    (by simpa [applyArcsRight_def, seqArcs_rev, seqU_rev] using hindM)
  refine ⟨hpin.1, hpin.2.1, applyArcsLeft_succ_eq hpin.2.2 hdj, ?_, ?_, hpin.2.2⟩
  · rw [applyArcsRight_def, seqArcs_rev, applyArcsRight_def, applyArcsRight_def, seqArcs_rev,
      ← listArcs_reverse]
    exact applyArcsLeft_succ_eq (by simpa [applyArcsRight_def, seqArcs_rev] using hpin_rev.2.2)
      hdj_rev
  · exact pathEscortUnion_seq_subset hBMγ hBNγ hindM hindN hdj hpin.2.2
      (by simpa [applyArcsRight_def, seqArcs_rev] using hpin_rev.2.2)

private lemma exists_ordinal_lt_of_finite_mem {o : Ordinal} (ho : Order.IsSuccLimit o)
    {S : Set α} (hSfin : S.Finite) (f : α → Ordinal) (hf : ∀ x ∈ S, f x < o) :
    ∃ γ < o, ∀ x ∈ S, f x < γ := by
  induction S, hSfin using Set.Finite.induction_on with
  | empty => exact ⟨0, ho.bot_lt, fun _ hx ↦ hx.elim⟩
  | @insert a T haT _ ih =>
    obtain ⟨γ₁, hγ₁o, hT⟩ := ih fun x hx ↦ hf x (mem_insert_of_mem a hx)
    refine ⟨max (f a + 1) γ₁, max_lt (ho.add_one_lt (hf a (mem_insert a T))) hγ₁o, fun x hx ↦ ?_⟩
    rcases mem_insert_iff.mp hx with rfl | hxT
    · exact lt_of_lt_of_le (Order.lt_succ (f x)) (le_max_left _ _)
    · exact lt_of_lt_of_le (hT x hxT) (le_max_right _ _)

private lemma limit_step_left [M.Finitary] {N : Matroid α} {B_M B_N : Set α}
    {Q : Ordinal → List α} {o : Ordinal} (ho : Order.IsSuccLimit o)
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N)
    (hQdir : ∀ α < o, IsDirPath (pairDigraph M N B_M B_N) (Q α))
    (hQsf : ∀ α < o, ShortcutFree (pairDigraph M N B_M B_N) (Q α))
    (hQdj : ∀ β α, β < α → α < o →
      Disjoint (listVertices (Q α)) (pathEscortUnion M N B_M B_N (Q β)))
    (hIH : ∀ α < o,
      M.IsBase (applyArcsLeft M B_M (seqArcs Q α)) ∧
      N.IsBase (applyArcsRight N B_N (seqArcs Q α)) ∧
      induceDigraph (auxDigraph M (applyArcsLeft M B_M (seqArcs Q α)))
          (M.E \ seqU M N B_M B_N Q α) =
        induceDigraph (auxDigraph M B_M) (M.E \ seqU M N B_M B_N Q α) ∧
      induceDigraph (auxDigraph N (applyArcsRight N B_N (seqArcs Q α)))
          (N.E \ seqU M N B_M B_N Q α) =
        induceDigraph (auxDigraph N B_N) (N.E \ seqU M N B_M B_N Q α)) :
    M.IsBase (applyArcsLeft M B_M (seqArcs Q o)) ∧
      induceDigraph (auxDigraph M (applyArcsLeft M B_M (seqArcs Q o)))
          (M.E \ seqU M N B_M B_N Q o) =
        induceDigraph (auxDigraph M B_M) (M.E \ seqU M N B_M B_N Q o) := by
  classical
  let B_o := applyArcsLeft M B_M (seqArcs Q o); let U_o := seqU M N B_M B_N Q o
  have hBo_sub_E : B_o ⊆ M.E := applyArcsLeft_seq_subset_ground hBM Q o
  have h_added_at : ∀ x ∈ B_o \ B_M,
      ∃ β < o, x ∈ Prod.fst '' (listArcs (Q β) ∩ auxDigraph M B_M) := by
    rintro x ⟨⟨hxB, -⟩ | ⟨a, ⟨ha, haM⟩, rfl⟩, hxBM⟩
    · exact (hxBM hxB).elim
    · obtain ⟨β, hβo, haβ⟩ := mem_iUnion₂.mp ha; exact ⟨β, hβo, a, ⟨haβ, haM⟩, rfl⟩
  let f_add : α → Ordinal := fun x ↦ if hx : x ∈ B_o \ B_M then (h_added_at x hx).choose else 0
  have h_sub_γ_of_fin : ∀ {S : Set α}, S.Finite → S ⊆ B_o →
      ∃ γ < o, S ⊆ applyArcsLeft M B_M (seqArcs Q γ) := fun {S} hSfin hSBo ↦ by
    have hf : ∀ x ∈ S \ B_M, f_add x < o := fun x ⟨hxS, hxBM⟩ ↦ by
      have hx : x ∈ B_o \ B_M := ⟨hSBo hxS, hxBM⟩
      simp only [f_add, hx, ↓reduceDIte]; exact (h_added_at x hx).choose_spec.1
    obtain ⟨γ, hγo, hγlt⟩ := exists_ordinal_lt_of_finite_mem ho hSfin.sdiff f_add hf
    refine ⟨γ, hγo, fun x hxS ↦ ?_⟩
    by_cases hxBM : x ∈ B_M
    · refine Or.inl ⟨hxBM, ?_⟩; rintro ⟨a, ⟨haγ, haM⟩, rfl⟩
      have hx_not_Bo : a.2 ∉ B_o := by
        rintro (⟨-, hnot⟩ | ⟨b, ⟨-, hbM⟩, hb_eq⟩)
        · exact hnot ⟨a, ⟨seqArcs_mono hγo.le haγ, haM⟩, rfl⟩
        · exact hbM.1.2 (hb_eq ▸ hxBM)
      exact hx_not_Bo (hSBo hxS)
    · have hx : x ∈ B_o \ B_M := ⟨hSBo hxS, hxBM⟩
      have hfx := hγlt x ⟨hxS, hxBM⟩; simp only [f_add, hx, ↓reduceDIte] at hfx
      obtain ⟨a, ⟨haβ, haM⟩, rfl⟩ := (h_added_at x hx).choose_spec.2
      exact Or.inr ⟨a, ⟨mem_iUnion₂.mpr ⟨_, hfx, haβ⟩, haM⟩, rfl⟩
  have hBo_indep : M.Indep B_o := by
    rw [M.indep_iff_forall_finite_subset_indep]
    intro S hSBo hSfin; obtain ⟨γ, hγo, hSγ⟩ := h_sub_γ_of_fin hSfin hSBo
    exact (hIH γ hγo).1.indep.subset hSγ
  have hBo_span : M.Spanning B_o := by
    rw [M.spanning_iff_ground_subset_closure, ← hBM.closure_eq]
    refine M.closure_subset_closure_of_subset_closure fun e heBM ↦ ?_
    by_cases heBo : e ∈ B_o
    · exact M.mem_closure_of_mem' heBo (hBo_sub_E heBo)
    · have hdel : ∃ a ∈ seqArcs Q o ∩ auxDigraph M B_M, a.2 = e := by
        by_contra hnot; exact heBo (Or.inl ⟨heBM, hnot⟩)
      obtain ⟨a, ⟨hao, haM⟩, rfl⟩ := hdel; obtain ⟨α, hαo, haα⟩ := mem_iUnion₂.mp hao
      have hα1o : α + 1 < o := ho.add_one_lt hαo
      obtain ⟨hBMα, hBNα, hindMα, hindNα⟩ := hIH α hαo
      obtain ⟨hBMα1, -, -, -⟩ := hIH (α + 1) hα1o
      have hdj_α : Disjoint (listVertices (Q α)) (seqU M N B_M B_N Q α) :=
        disjoint_iff_forall_ne.mpr fun x hxQ y hyU hxy ↦ by
          obtain ⟨β, hβα, hyβ⟩ := mem_iUnion₂.mp hyU
          exact (hQdj β α hβα hαo).notMem_of_mem_left hxQ (hxy ▸ hyβ)
      have hs := succ_step_data hBM hBN hBMα hBNα hindMα hindNα (hQdir α hαo) (hQsf α hαo) hdj_α
      have ha2_in_α : a.2 ∈ applyArcsLeft M B_M (seqArcs Q α) := by
        refine Or.inl ⟨heBM, ?_⟩; rintro ⟨b, ⟨hbα, hbM⟩, hba⟩
        obtain ⟨β, hβα, hbβ⟩ := mem_iUnion₂.mp hbα
        exact hdj_α.notMem_of_mem_left (listArcs_subset_vertices haα).2
          (hba ▸ mem_iUnion₂.mpr ⟨β, hβα, mem_pathEscortUnion_iff.mpr
            ⟨b, hbβ, mem_arcEscortUnion_iff.mpr (Or.inl ⟨hbM, hbM.2.1⟩)⟩⟩)
      have ha2_not_α1 : a.2 ∉ applyArcsLeft M B_M (seqArcs Q (α + 1)) := by
        rw [hs.2.2.1]; rintro (⟨-, hnot⟩ | ⟨b, ⟨-, hbM⟩, hba⟩)
        · exact hnot ⟨a, ⟨haα, (hs.2.2.2.2.2 a haα).mpr haM⟩, rfl⟩
        · exact hbM.1.2 (hba ▸ ha2_in_α)
      have hC_sub_seqU :
          M.fundCircuit a.2 (applyArcsLeft M B_M (seqArcs Q (α + 1))) ⊆
            seqU M N B_M B_N Q (α + 1) := by
        refine Subset.trans ?_ hs.2.2.2.2.1
        rw [hs.2.2.1]
        exact fundCircuit_applyArcsLeft_subset_of_deleted hBMα hs.1 hs.2.1
          ⟨ha2_in_α, hs.2.2.1 ▸ ha2_not_α1⟩
      have hC_sdiff_Bo :
          M.fundCircuit a.2 (applyArcsLeft M B_M (seqArcs Q (α + 1))) \ {a.2} ⊆ B_o := by
        intro z ⟨hzC, hza2⟩
        have hzBα1 := (M.fundCircuit_subset_insert a.2 _ hzC).resolve_left hza2
        by_cases hzBM : z ∈ B_M
        · refine Or.inl ⟨hzBM, ?_⟩; rintro ⟨b, ⟨hbo, hbM⟩, rfl⟩
          obtain ⟨β, hβo, hbβ⟩ := mem_iUnion₂.mp hbo
          rcases lt_or_ge β (α + 1) with hlt | hle
          · exact (by
              rintro (⟨-, hnot⟩ | ⟨c, ⟨-, hcM⟩, hcb⟩)
              · exact hnot ⟨b, ⟨mem_iUnion₂.mpr ⟨β, hlt, hbβ⟩, hbM⟩, rfl⟩
              · exact hcM.1.2 (hcb ▸ hzBM) :
                b.2 ∉ applyArcsLeft M B_M (seqArcs Q (α + 1))) hzBα1
          · obtain ⟨γ, hγα1, hzγ⟩ := mem_iUnion₂.mp (hC_sub_seqU hzC)
            exact (hQdj γ β (lt_of_lt_of_le hγα1 hle) hβo).notMem_of_mem_left
              (listArcs_subset_vertices hbβ).2 hzγ
        · rcases hzBα1 with ⟨hzB, -⟩ | ⟨b, ⟨hbα1, hbM⟩, rfl⟩
          · exact (hzBM hzB).elim
          · exact Or.inr ⟨b, ⟨seqArcs_mono hα1o.le hbα1, hbM⟩, rfl⟩
      have hC_circ := hBMα1.fundCircuit_isCircuit (hBM.subset_ground heBM) ha2_not_α1
      exact M.closure_subset_closure hC_sdiff_Bo
        (hC_circ.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit a.2 _))
  have hBo_base : M.IsBase B_o := hBo_indep.isBase_of_spanning hBo_span
  refine ⟨hBo_base, ?_⟩; ext ⟨e, f⟩
  by_cases hmem : e ∈ M.E ∧ e ∉ U_o ∧ f ∈ M.E ∧ f ∉ U_o
  · obtain ⟨heE, heU, hfE, hfU⟩ := hmem
    have heBo_iff : e ∈ B_o ↔ e ∈ B_M :=
      ⟨fun h ↦ by_contra fun hnot ↦ heU (applyArcsLeft_seq_symmDiff_subset_seqU.1 ⟨h, hnot⟩),
       fun h ↦ by_contra fun hnot ↦ heU (applyArcsLeft_seq_symmDiff_subset_seqU.2 ⟨h, hnot⟩)⟩
    have hL_iff : (e, f) ∈ induceDigraph (auxDigraph M B_o) (M.E \ U_o) ↔
        e ∉ B_o ∧ f ∈ M.fundCircuit e B_o ∧ f ≠ e := by
      simp [mem_induceDigraph_iff, mem_auxDigraph_iff, mem_sdiff, heE, heU, hfE, hfU]
    have hR_iff : (e, f) ∈ induceDigraph (auxDigraph M B_M) (M.E \ U_o) ↔
        e ∉ B_M ∧ f ∈ M.fundCircuit e B_M ∧ f ≠ e := by
      simp [mem_induceDigraph_iff, mem_auxDigraph_iff, mem_sdiff, heE, heU, hfE, hfU]
    rw [hL_iff, hR_iff]
    by_cases heBM : e ∈ B_M
    · simp [heBo_iff.mpr heBM, heBM]
    · have heBo : e ∉ B_o := heBo_iff.not.mpr heBM
      let C_o := M.fundCircuit e B_o
      have hCo_circ : M.IsCircuit C_o := hBo_base.fundCircuit_isCircuit heE heBo
      obtain ⟨γ, hγo, hCo_sub_γ⟩ := h_sub_γ_of_fin hCo_circ.finite.sdiff fun x ⟨hx1, hx2⟩ ↦
        (M.fundCircuit_subset_insert e B_o hx1).resolve_left (mem_singleton_iff.not.mp hx2)
      have hCo_eq_γ : C_o = M.fundCircuit e (applyArcsLeft M B_M (seqArcs Q γ)) :=
        hCo_circ.eq_fundCircuit_of_subset (hIH γ hγo).1.indep
          (fun z hz ↦ (eq_or_ne z e).elim Or.inl fun hne ↦ Or.inr (hCo_sub_γ ⟨hz, hne⟩))
      have heUγ : e ∉ seqU M N B_M B_N Q γ := fun h ↦ heU (seqU_mono hγo.le h)
      have hfUγ : f ∉ seqU M N B_M B_N Q γ := fun h ↦ hfU (seqU_mono hγo.le h)
      have heBγ : e ∉ applyArcsLeft M B_M (seqArcs Q γ) :=
        fun h ↦ heUγ (applyArcsLeft_seq_symmDiff_subset_seqU.1 ⟨h, heBM⟩)
      have harc_iff : (e, f) ∈ induceDigraph (auxDigraph M (applyArcsLeft M B_M (seqArcs Q γ)))
          (M.E \ seqU M N B_M B_N Q γ) ↔
          (e, f) ∈ induceDigraph (auxDigraph M B_M) (M.E \ seqU M N B_M B_N Q γ) := by
        rw [(hIH γ hγo).2.2.1]
      simp only [mem_induceDigraph_iff, mem_auxDigraph_iff, mem_sdiff, heE, heBγ, heBM, heUγ,
        hfE, hfUγ, not_false_eq_true, true_and, and_true] at harc_iff
      simp only [heBo, heBM, not_false_eq_true, true_and]
      change (f ∈ C_o ∧ f ≠ e) ↔ (f ∈ M.fundCircuit e B_M ∧ f ≠ e); rw [hCo_eq_γ]; exact harc_iff
  · simp only [mem_induceDigraph_iff, mem_auxDigraph_iff, mem_sdiff]
    exact iff_of_false (fun h ↦ hmem ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩)
      (fun h ↦ hmem ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩)

private lemma base_exchange_path_sequence_aux [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) {ξ : Ordinal} (P : Set.Iio ξ → List α)
    (hP : ∀ α : Set.Iio ξ,
      IsDirPath (pairDigraph M N B_M B_N) (P α) ∧
        ShortcutFree (pairDigraph M N B_M B_N) (P α))
    (hdj : ∀ (β α : Set.Iio ξ), β.1 < α.1 →
      Disjoint (listVertices (P α)) (pathEscortUnion M N B_M B_N (P β))) :
    ∀ η : Ordinal, η ≤ ξ →
      M.IsBase (applyArcsLeft M B_M (seqArcs (extendPaths P) η)) ∧
      N.IsBase (applyArcsRight N B_N (seqArcs (extendPaths P) η)) ∧
      induceDigraph (auxDigraph M (applyArcsLeft M B_M (seqArcs (extendPaths P) η)))
          (M.E \ seqU M N B_M B_N (extendPaths P) η) =
        induceDigraph (auxDigraph M B_M) (M.E \ seqU M N B_M B_N (extendPaths P) η) ∧
      induceDigraph (auxDigraph N (applyArcsRight N B_N (seqArcs (extendPaths P) η)))
          (N.E \ seqU M N B_M B_N (extendPaths P) η) =
        induceDigraph (auxDigraph N B_N) (N.E \ seqU M N B_M B_N (extendPaths P) η) := by
  classical
  let Q := extendPaths P
  have hQdir : ∀ α < ξ, IsDirPath (pairDigraph M N B_M B_N) (Q α) := fun α hα ↦ by
    simpa [Q, extendPaths, hα] using (hP ⟨α, hα⟩).1
  have hQsf : ∀ α < ξ, ShortcutFree (pairDigraph M N B_M B_N) (Q α) := fun α hα ↦ by
    simpa [Q, extendPaths, hα] using (hP ⟨α, hα⟩).2
  have hQdj : ∀ β α, β < α → α < ξ →
      Disjoint (listVertices (Q α)) (pathEscortUnion M N B_M B_N (Q β)) :=
    fun β α hβα hα ↦ by
      simpa [Q, extendPaths, hα, hβα.trans hα] using hdj ⟨β, hβα.trans hα⟩ ⟨α, hα⟩ hβα
  intro η
  induction η using Ordinal.limitRecOn with
  | zero =>
    intro _
    have hA0 : seqArcs Q 0 = ∅ := by ext a; simp [seqArcs]
    have hU0 : seqU M N B_M B_N Q 0 = ∅ := by ext x; simp [seqU]
    have hL0 : applyArcsLeft M B_M ∅ = B_M := by simp [applyArcsLeft_def]
    have hR0 : applyArcsRight N B_N ∅ = B_N := by
      simp [applyArcsRight_def, revDigraph_def, applyArcsLeft_def]
    simp only [Q] at *; rw [hA0, hU0, hL0, hR0]; exact ⟨hBM, hBN, rfl, rfl⟩
  | add_one γ ih =>
    intro hγ1; have hγξ : γ < ξ := Order.add_one_le_iff.mp hγ1
    obtain ⟨hBMγ, hBNγ, hindMγ, hindNγ⟩ := ih hγξ.le
    have hdj_γ : Disjoint (listVertices (Q γ)) (seqU M N B_M B_N Q γ) :=
      disjoint_iff_forall_ne.mpr fun x hxQ y hyU hxy ↦ by
        obtain ⟨β, hβγ, hyβ⟩ := mem_iUnion₂.mp hyU
        exact (hQdj β γ hβγ hγξ).notMem_of_mem_left hxQ (hxy ▸ hyβ)
    have hs := succ_step_data hBM hBN hBMγ hBNγ hindMγ hindNγ (hQdir γ hγξ) (hQsf γ hγξ) hdj_γ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs.2.2.1]; exact isBase_applyArcsLeft_path hBMγ hs.1 hs.2.1
    · rw [hs.2.2.2.1]; exact isBase_applyArcsRight_path hBNγ hs.1 hs.2.1
    · rw [hs.2.2.1]
      exact (induceDigraph_eq_of_subset (induceDigraph_applyArcsLeft_eq hBMγ hs.1 hs.2.1)
        (sdiff_subset_sdiff_right hs.2.2.2.2.1)).trans
        (induceDigraph_eq_of_subset hindMγ (sdiff_subset_sdiff_right (seqU_mono (Order.le_succ γ))))
    · rw [hs.2.2.2.1]
      exact (induceDigraph_eq_of_subset (induceDigraph_applyArcsRight_eq hBNγ hs.1 hs.2.1)
        (sdiff_subset_sdiff_right hs.2.2.2.2.1)).trans
        (induceDigraph_eq_of_subset hindNγ (sdiff_subset_sdiff_right (seqU_mono (Order.le_succ γ))))
  | limit o ho ih =>
    intro hoξ
    have hIH_o : ∀ α < o, M.IsBase (applyArcsLeft M B_M (seqArcs Q α)) ∧
        N.IsBase (applyArcsRight N B_N (seqArcs Q α)) ∧
        induceDigraph (auxDigraph M (applyArcsLeft M B_M (seqArcs Q α)))
            (M.E \ seqU M N B_M B_N Q α) =
          induceDigraph (auxDigraph M B_M) (M.E \ seqU M N B_M B_N Q α) ∧
        induceDigraph (auxDigraph N (applyArcsRight N B_N (seqArcs Q α)))
            (N.E \ seqU M N B_M B_N Q α) =
          induceDigraph (auxDigraph N B_N) (N.E \ seqU M N B_M B_N Q α) :=
      fun α hα ↦ ih α hα (hα.le.trans hoξ)
    have hM := limit_step_left ho hBM hBN (fun α hα ↦ hQdir α (hα.trans_le hoξ))
      (fun α hα ↦ hQsf α (hα.trans_le hoξ))
      (fun β α hβα hα ↦ hQdj β α hβα (hα.trans_le hoξ)) hIH_o
    have hIH_rev : ∀ α < o,
        N.IsBase (applyArcsLeft N B_N (seqArcs (fun x ↦ (Q x).reverse) α)) ∧
        M.IsBase (applyArcsRight M B_M (seqArcs (fun x ↦ (Q x).reverse) α)) ∧
        induceDigraph (auxDigraph N (applyArcsLeft N B_N (seqArcs (fun x ↦ (Q x).reverse) α)))
            (N.E \ seqU N M B_N B_M (fun x ↦ (Q x).reverse) α) =
          induceDigraph (auxDigraph N B_N) (N.E \ seqU N M B_N B_M (fun x ↦ (Q x).reverse) α) ∧
        induceDigraph (auxDigraph M (applyArcsRight M B_M (seqArcs (fun x ↦ (Q x).reverse) α)))
            (M.E \ seqU N M B_N B_M (fun x ↦ (Q x).reverse) α) =
          induceDigraph (auxDigraph M B_M) (M.E \ seqU N M B_N B_M (fun x ↦ (Q x).reverse) α) := by
      intro α hα; obtain ⟨hMα, hNα, hM_ind, hN_ind⟩ := hIH_o α hα
      simp only [← seqArcs_rev, ← applyArcsRight_def, seqU_rev]
      simpa only [applyArcsRight_def, revDigraph_revDigraph] using ⟨hNα, hMα, hN_ind, hM_ind⟩
    have hN := limit_step_left ho hBN hBM
      (fun α hα ↦ isDirPath_pairDigraph_reverse (hQdir α (hα.trans_le hoξ)))
      (fun α hα ↦ shortcutFree_pairDigraph_reverse (hQsf α (hα.trans_le hoξ)))
      (fun β α hβα hα ↦ by
        rw [listVertices_reverse, pathEscortUnion_reverse]; exact hQdj β α hβα (hα.trans_le hoξ))
      hIH_rev
    simp only [← seqArcs_rev, ← applyArcsRight_def, seqU_rev] at hN; exact ⟨hM.1, hN.1, hM.2, hN.2⟩

private lemma seqArcs_extendPaths_eq {ξ : Ordinal} (P : Set.Iio ξ → List α) :
    seqArcs (extendPaths P) ξ = ⋃ α : Set.Iio ξ, listArcs (P α) := by
  ext a; simp only [seqArcs, mem_iUnion, Subtype.exists, mem_Iio]
  exact ⟨fun ⟨o, ho, ha⟩ ↦ ⟨o, ho, by simpa [extendPaths, ho] using ha⟩,
    fun ⟨o, ho, ha⟩ ↦ ⟨o, ho, by simpa [extendPaths, ho] using ha⟩⟩

private lemma seqU_extendPaths_eq {M N : Matroid α} {B_M B_N : Set α} {ξ : Ordinal}
    (P : Set.Iio ξ → List α) :
    seqU M N B_M B_N (extendPaths P) ξ = ⋃ α : Set.Iio ξ, pathEscortUnion M N B_M B_N (P α) := by
  ext x; simp only [seqU, mem_iUnion, Subtype.exists, mem_Iio]
  exact ⟨fun ⟨o, ho, hx⟩ ↦ ⟨o, ho, by simpa [extendPaths, ho] using hx⟩,
    fun ⟨o, ho, hx⟩ ↦ ⟨o, ho, by simpa [extendPaths, ho] using hx⟩⟩

/-- Simultaneous base exchange along a transfinite sequence of shortcut-free directed paths whose
later paths avoid all escorting circuits of earlier paths yields a pair of bases. -/
theorem isBase_applyArcs_seq [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) {ξ : Ordinal} (P : Set.Iio ξ → List α)
    (hP : ∀ α : Set.Iio ξ,
      IsDirPath (pairDigraph M N B_M B_N) (P α) ∧
        ShortcutFree (pairDigraph M N B_M B_N) (P α))
    (hdj : ∀ (β α : Set.Iio ξ), β.1 < α.1 →
      Disjoint (listVertices (P α)) (pathEscortUnion M N B_M B_N (P β))) :
    M.IsBase (applyArcsLeft M B_M (⋃ α : Set.Iio ξ, listArcs (P α))) ∧
      N.IsBase (applyArcsRight N B_N (⋃ α : Set.Iio ξ, listArcs (P α))) := by
  obtain ⟨h1, h2, -, -⟩ := base_exchange_path_sequence_aux hBM hBN P hP hdj ξ le_rfl
  rw [seqArcs_extendPaths_eq] at h1 h2; exact ⟨h1, h2⟩

/-- Along a transfinite sequence of shortcut-free directed paths satisfying the disjointness
condition, the induced auxiliary digraphs on the complement of the union of all escorting circuits
remain unchanged. -/
theorem induceDigraph_applyArcs_seq_eq [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) {ξ : Ordinal} (P : Set.Iio ξ → List α)
    (hP : ∀ α : Set.Iio ξ,
      IsDirPath (pairDigraph M N B_M B_N) (P α) ∧
        ShortcutFree (pairDigraph M N B_M B_N) (P α))
    (hdj : ∀ (β α : Set.Iio ξ), β.1 < α.1 →
      Disjoint (listVertices (P α)) (pathEscortUnion M N B_M B_N (P β))) :
    let U := ⋃ α : Set.Iio ξ, pathEscortUnion M N B_M B_N (P α)
    induceDigraph (auxDigraph M (applyArcsLeft M B_M (⋃ α : Set.Iio ξ, listArcs (P α))))
        (M.E \ U) =
      induceDigraph (auxDigraph M B_M) (M.E \ U) ∧
    induceDigraph (auxDigraph N (applyArcsRight N B_N (⋃ α : Set.Iio ξ, listArcs (P α))))
        (N.E \ U) =
      induceDigraph (auxDigraph N B_N) (N.E \ U) := by
  obtain ⟨-, -, h3, h4⟩ := base_exchange_path_sequence_aux hBM hBN P hP hdj ξ le_rfl
  rw [seqArcs_extendPaths_eq, seqU_extendPaths_eq] at h3 h4; exact ⟨h3, h4⟩

end TransfinitePathSequence

section LiteralCounterexample

private def blockM : Bool → Set (Fin 4)
  | false => {0, 2}
  | true => {1, 3}

private lemma blockM_pairwise : Pairwise fun a b ↦ Disjoint (blockM a) (blockM b) := by
  intro a b hab
  cases a <;> cases b <;> simp [blockM] at hab ⊢

private def errM : Matroid (Fin 4) :=
  Matroid.partitionMatroid Set.univ blockM (fun _ ↦ 1) blockM_pairwise

private def vecN : Fin 4 → (Fin 2 → ℚ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 1]

private def errN : Matroid (Fin 4) :=
  Matroid.vectorMatroid ℚ vecN Set.univ

private lemma errM_ground : errM.E = Set.univ := rfl
private lemma errN_ground : errN.E = Set.univ := rfl

private lemma errM_indep_01 : errM.Indep ({0, 1} : Set (Fin 4)) := by
  simp only [errM, Matroid.partitionMatroid_indep_iff, subset_univ, true_and]
  refine ⟨fun x _ ↦ by fin_cases x <;> simp [mem_iUnion, blockM], ?_⟩
  intro i; cases i <;> simp only [blockM]
  · rw [show ({0, 1} : Set (Fin 4)) ∩ {0, 2} = {0} by ext x; fin_cases x <;> simp,
      encard_singleton]; rfl
  · rw [show ({0, 1} : Set (Fin 4)) ∩ {1, 3} = {1} by ext x; fin_cases x <;> simp,
      encard_singleton]; rfl

private lemma errM_not_indep_02 : ¬ errM.Indep ({0, 2} : Set (Fin 4)) := by
  intro h
  have h0 := (Matroid.partitionMatroid_indep_iff.mp h).2.2 false
  have heq : ({0, 2} : Set (Fin 4)) ∩ blockM false = {0, 2} := by ext x; simp [blockM]
  rw [heq, encard_pair (by decide)] at h0
  exact absurd (ENat.natCast_le_natCast.mp h0) (by decide)

private lemma errM_not_indep_13 : ¬ errM.Indep ({1, 3} : Set (Fin 4)) := by
  intro h
  have h1 := (Matroid.partitionMatroid_indep_iff.mp h).2.2 true
  have heq : ({1, 3} : Set (Fin 4)) ∩ blockM true = {1, 3} := by ext x; simp [blockM]
  rw [heq, encard_pair (by decide)] at h1
  exact absurd (ENat.natCast_le_natCast.mp h1) (by decide)

private lemma errM_base_01 : errM.IsBase ({0, 1} : Set (Fin 4)) := by
  rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
  refine ⟨errM_indep_01, fun J hJ hsub ↦ Subset.antisymm hsub (fun x hxJ ↦ ?_)⟩
  have h0J : (0 : Fin 4) ∈ J := hsub (by simp)
  have h1J : (1 : Fin 4) ∈ J := hsub (by simp)
  fin_cases x
  · exact mem_insert 0 _
  · exact mem_insert_of_mem 0 (mem_singleton 1)
  · exact (errM_not_indep_02 (hJ.subset fun y hy ↦ by rcases hy with rfl | rfl <;> assumption)).elim
  · exact (errM_not_indep_13 (hJ.subset fun y hy ↦ by rcases hy with rfl | rfl <;> assumption)).elim

private lemma errM_indep_singleton (x : Fin 4) : errM.Indep ({x} : Set (Fin 4)) := by
  simp only [errM, Matroid.partitionMatroid_indep_iff, subset_univ, true_and]
  refine ⟨fun w _ ↦ by fin_cases w <;> simp [mem_iUnion, blockM], fun _ ↦ ?_⟩
  exact (encard_le_encard inter_subset_left).trans (by simp [encard_singleton])

private lemma errM_circuit_02 : errM.IsCircuit ({0, 2} : Set (Fin 4)) := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨errM_not_indep_02, subset_univ _⟩, fun e he ↦ ?_⟩
  rcases he with rfl | rfl
  · rw [show ({0, 2} : Set (Fin 4)) \ {0} = {2} by ext x; fin_cases x <;> simp]
    exact errM_indep_singleton 2
  · rw [show ({0, 2} : Set (Fin 4)) \ {2} = {0} by ext x; fin_cases x <;> simp]
    exact errM_indep_singleton 0

private lemma errM_circuit_13 : errM.IsCircuit ({1, 3} : Set (Fin 4)) := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨errM_not_indep_13, subset_univ _⟩, fun e he ↦ ?_⟩
  rcases he with rfl | rfl
  · rw [show ({1, 3} : Set (Fin 4)) \ {1} = {3} by ext x; fin_cases x <;> simp]
    exact errM_indep_singleton 3
  · rw [show ({1, 3} : Set (Fin 4)) \ {3} = {1} by ext x; fin_cases x <;> simp]
    exact errM_indep_singleton 1

private lemma errM_fund_2 : errM.fundCircuit 2 ({0, 1} : Set (Fin 4)) = {0, 2} :=
  (errM_circuit_02.eq_fundCircuit_of_subset errM_base_01.indep (by
    intro x hx; rcases hx with rfl | rfl <;> simp)).symm

private lemma errM_fund_3 : errM.fundCircuit 3 ({0, 1} : Set (Fin 4)) = {1, 3} :=
  (errM_circuit_13.eq_fundCircuit_of_subset errM_base_01.indep (by
    intro x hx; rcases hx with rfl | rfl <;> simp)).symm

private lemma errN_li_01 : LinearIndependent ℚ (fun x : ({0, 1} : Set (Fin 4)) ↦ vecN x) := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrFun hg 0; have h1 := congrFun hg 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have heq : (Finset.univ : Finset ({0, 1} : Set (Fin 4))) =
      {⟨0, by simp⟩, ⟨1, by simp⟩} := by ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
  rw [heq, Finset.sum_pair (by decide)] at h0 h1
  simp only [vecN, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, zero_add] at h0 h1
  rcases i with ⟨x, hx⟩; fin_cases x
  · exact h0
  · exact h1
  · simp at hx
  · simp at hx

private lemma errN_li_pair {a b : Fin 4} (ha : a = 0 ∨ a = 1) (hb : b = 2 ∨ b = 3) :
    LinearIndependent ℚ (fun x : ({a, b} : Set (Fin 4)) ↦ vecN x) := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrFun hg 0; have h1 := congrFun hg 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  have heq : (Finset.univ : Finset ({a, b} : Set (Fin 4))) =
      {⟨a, by simp⟩, ⟨b, by simp⟩} := by
    ext ⟨x, hx⟩; rcases hx with rfl | rfl <;> simp
  have hne : (⟨a, by simp⟩ : ({a, b} : Set (Fin 4))) ≠ ⟨b, by simp⟩ := by
    intro h; have := congrArg Subtype.val h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at this
  rw [heq, Finset.sum_pair hne] at h0 h1
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [vecN, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_add] at h0 h1
    rcases i with ⟨w, hw⟩; rcases hw with rfl | rfl
    · rw [h1, add_zero] at h0; exact h0
    · exact h1
  · simp only [vecN, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_add] at h0 h1
    rcases i with ⟨w, hw⟩; rcases hw with rfl | rfl
    · rw [h1, add_zero] at h0; exact h0
    · exact h1
  · simp only [vecN, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_add] at h0 h1
    rcases i with ⟨w, hw⟩; rcases hw with rfl | rfl
    · rw [h0, add_zero] at h1; exact h1
    · exact h0
  · simp only [vecN, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      zero_add] at h0 h1
    rcases i with ⟨w, hw⟩; rcases hw with rfl | rfl
    · rw [h0, add_zero] at h1; exact h1
    · exact h0

private lemma errN_not_li_012 {J : Set (Fin 4)} (h012 : ({0, 1, 2} : Set (Fin 4)) ⊆ J) :
    ¬ LinearIndepOn ℚ vecN J := by
  intro hli
  have h012' : LinearIndependent ℚ (fun y : ({0, 1, 2} : Set (Fin 4)) ↦ vecN y) :=
    hli.mono h012
  have hdep := Fintype.linearIndependent_iff.mp h012' (fun y ↦ if y.1 = 2 then -1 else 1) (by
    ext j
    have heq : (Finset.univ : Finset ({0, 1, 2} : Set (Fin 4))) =
        {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩} := by
      ext ⟨w, hw⟩; fin_cases w <;> simp at hw ⊢
    fin_cases j <;> simp [heq, Finset.sum_insert, vecN]) ⟨2, by simp⟩
  simp at hdep

private lemma errN_not_li_013 {J : Set (Fin 4)} (h013 : ({0, 1, 3} : Set (Fin 4)) ⊆ J) :
    ¬ LinearIndepOn ℚ vecN J := by
  intro hli
  have h013' : LinearIndependent ℚ (fun y : ({0, 1, 3} : Set (Fin 4)) ↦ vecN y) :=
    hli.mono h013
  have hdep := Fintype.linearIndependent_iff.mp h013' (fun y ↦ if y.1 = 3 then -1 else 1) (by
    ext j
    have heq : (Finset.univ : Finset ({0, 1, 3} : Set (Fin 4))) =
        {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩} := by
      ext ⟨w, hw⟩; fin_cases w <;> simp at hw ⊢
    fin_cases j <;> simp [heq, Finset.sum_insert, vecN]) ⟨3, by simp⟩
  simp at hdep

private lemma errN_base_01 : errN.IsBase ({0, 1} : Set (Fin 4)) := by
  rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
  refine ⟨⟨subset_univ _, errN_li_01⟩, fun J ⟨_, hJli⟩ hsub ↦ Subset.antisymm hsub (fun x hxJ ↦ ?_)⟩
  have h0J : (0 : Fin 4) ∈ J := hsub (by simp)
  have h1J : (1 : Fin 4) ∈ J := hsub (by simp)
  fin_cases x
  · exact mem_insert 0 _
  · exact mem_insert_of_mem 0 (mem_singleton 1)
  · exact (errN_not_li_012 (fun y hy ↦ by rcases hy with rfl | rfl | rfl <;> assumption) hJli).elim
  · exact (errN_not_li_013 (fun y hy ↦ by rcases hy with rfl | rfl | rfl <;> assumption) hJli).elim

private lemma errN_fund_2 : errN.fundCircuit 2 ({0, 1} : Set (Fin 4)) = {0, 1, 2} := by
  have hC : errN.IsCircuit ({0, 1, 2} : Set (Fin 4)) := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun h ↦ errN_not_li_012 Subset.rfl h.2, subset_univ _⟩, fun e he ↦ ⟨subset_univ _, ?_⟩⟩
    rcases he with rfl | rfl | rfl
    · rw [show ({0, 1, 2} : Set (Fin 4)) \ {0} = {1, 2} by ext x; fin_cases x <;> simp]
      exact errN_li_pair (Or.inr rfl) (Or.inl rfl)
    · rw [show ({0, 1, 2} : Set (Fin 4)) \ {1} = {0, 2} by ext x; fin_cases x <;> simp]
      exact errN_li_pair (Or.inl rfl) (Or.inl rfl)
    · rw [show ({0, 1, 2} : Set (Fin 4)) \ {2} = {0, 1} by ext x; fin_cases x <;> simp]
      exact errN_li_01
  exact (hC.eq_fundCircuit_of_subset errN_base_01.indep (by
    intro x hx; rcases hx with rfl | rfl | rfl <;> simp)).symm

private lemma errN_fund_3 : errN.fundCircuit 3 ({0, 1} : Set (Fin 4)) = {0, 1, 3} := by
  have hC : errN.IsCircuit ({0, 1, 3} : Set (Fin 4)) := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun h ↦ errN_not_li_013 Subset.rfl h.2, subset_univ _⟩, fun e he ↦ ⟨subset_univ _, ?_⟩⟩
    rcases he with rfl | rfl | rfl
    · rw [show ({0, 1, 3} : Set (Fin 4)) \ {0} = {1, 3} by ext x; fin_cases x <;> simp]
      exact errN_li_pair (Or.inr rfl) (Or.inr rfl)
    · rw [show ({0, 1, 3} : Set (Fin 4)) \ {1} = {0, 3} by ext x; fin_cases x <;> simp]
      exact errN_li_pair (Or.inl rfl) (Or.inr rfl)
    · rw [show ({0, 1, 3} : Set (Fin 4)) \ {3} = {0, 1} by ext x; fin_cases x <;> simp]
      exact errN_li_01
  exact (hC.eq_fundCircuit_of_subset errN_base_01.indep (by
    intro x hx; rcases hx with rfl | rfl | rfl <;> simp)).symm

/-- Explicit 4-element counterexample showing that replacing `B_N` on the `N`-side via
`applyArcsLeft N B_N` (adding tails and deleting heads along `A(𝒫) ∩ D_N(B_N)`) does not
preserve bases of `N`, producing the dependent set `{2, 3}`. -/
theorem lemma38_literal_counterexample :
    ∃ (M N : Matroid (Fin 4)) (_ : M.Finitary) (_ : N.Finitary) (B_M B_N : Set (Fin 4))
      (ξ : Ordinal) (P : Set.Iio ξ → List (Fin 4)),
      M.E = N.E ∧ M.IsBase B_M ∧ N.IsBase B_N ∧
      (∀ α : Set.Iio ξ,
        IsDirPath (pairDigraph M N B_M B_N) (P α) ∧
          ShortcutFree (pairDigraph M N B_M B_N) (P α)) ∧
      (∀ (β α : Set.Iio ξ), β.1 < α.1 →
        Disjoint (listVertices (P α)) (pathEscortUnion M N B_M B_N (P β))) ∧
      ¬ N.IsBase (applyArcsLeft N B_N (⋃ α : Set.Iio ξ, listArcs (P α))) := by
  let B₀ : Set (Fin 4) := {0, 1}
  let P₀ : List (Fin 4) := [2, 0, 3, 1]
  let P : Set.Iio (1 : Ordinal) → List (Fin 4) := fun _ ↦ P₀
  have h20 : (2, 0) ∈ auxDigraph errM B₀ := by
    rw [mem_auxDigraph_iff, errM_ground, errM_fund_2]
    exact ⟨⟨Set.mem_univ _, by decide⟩, by simp, by decide⟩
  have h03 : (0, 3) ∈ revDigraph (auxDigraph errN B₀) := by
    rw [mem_revDigraph_iff, Prod.swap_prod_mk, mem_auxDigraph_iff, errN_ground, errN_fund_3]
    exact ⟨⟨Set.mem_univ _, by decide⟩, by simp, by decide⟩
  have h31 : (3, 1) ∈ auxDigraph errM B₀ := by
    rw [mem_auxDigraph_iff, errM_ground, errM_fund_3]
    exact ⟨⟨Set.mem_univ _, by decide⟩, by simp, by decide⟩
  have hdir : IsDirPath (pairDigraph errM errN B₀ B₀) P₀ := by
    refine ⟨by simp [P₀], by decide, fun a ha ↦ ?_⟩
    simp only [P₀, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_pairDigraph_iff_mem.mpr (Or.inl h20)
    · exact mem_pairDigraph_iff_mem.mpr (Or.inr h03)
    · exact mem_pairDigraph_iff_mem.mpr (Or.inl h31)
  have hsf : ShortcutFree (pairDigraph errM errN B₀ B₀) P₀ := by
    rintro i j hij harc
    fin_cases i <;> fin_cases j <;> simp at hij
    · rw [mem_pairDigraph_iff_mem] at harc
      rcases harc with h | h
      · have h2 : (3 : Fin 4) ∈ errM.fundCircuit 2 B₀ := h.2.1
        rw [errM_fund_2] at h2; simp at h2
      · have h2 : (2 : Fin 4) ∈ errN.fundCircuit 3 B₀ := h.2.1
        rw [errN_fund_3] at h2; simp at h2
    · rw [mem_pairDigraph_iff_mem] at harc
      rcases harc with h | h
      · have h2 : (1 : Fin 4) ∈ errM.fundCircuit 2 B₀ := h.2.1
        rw [errM_fund_2] at h2; simp at h2
      · have h1 : (1 : Fin 4) ∉ B₀ := h.1.2; simp [B₀] at h1
    · rw [mem_pairDigraph_iff_mem] at harc
      rcases harc with h | h
      · have h1 : (0 : Fin 4) ∉ B₀ := h.1.2; simp [B₀] at h1
      · have h1 : (1 : Fin 4) ∉ B₀ := h.1.2; simp [B₀] at h1
  have hdj : ∀ (β α : Set.Iio (1 : Ordinal)), β.1 < α.1 →
      Disjoint (listVertices (P α)) (pathEscortUnion errM errN B₀ B₀ (P β)) := by
    intro β α hlt
    have hα : α.1 = 0 := by
      have h' : α.1 < 0 + (1 : Ordinal) := by simpa using α.2
      exact le_zero_iff.mp (Order.lt_add_one_iff.mp h')
    have hβ : β.1 = 0 := by
      have h' : β.1 < 0 + (1 : Ordinal) := by simpa using β.2
      exact le_zero_iff.mp (Order.lt_add_one_iff.mp h')
    rw [hα, hβ] at hlt; exact (lt_irrefl _ hlt).elim
  refine ⟨errM, errN, inferInstance, inferInstance, B₀, B₀, 1, P,
    errM_ground.trans errN_ground.symm, errM_base_01, errN_base_01,
    fun _ ↦ ⟨hdir, hsf⟩, hdj, fun hbase ↦ ?_⟩
  have h0_lt : (0 : Ordinal) < 1 := zero_lt_one
  have h20N : (2, 0) ∈ (⋃ α : Set.Iio (1 : Ordinal), listArcs (P α)) ∩ auxDigraph errN B₀ := by
    refine ⟨mem_iUnion.mpr ⟨⟨0, h0_lt⟩, ?_⟩, ?_⟩
    · simp only [P, P₀, listArcs_def, mem_ofPred_eq, List.tail_cons, List.zip_cons_cons,
        List.mem_cons, true_or]
    · rw [mem_auxDigraph_iff, errN_ground, errN_fund_2]
      exact ⟨⟨Set.mem_univ _, by decide⟩, by simp, by decide⟩
  have h31N : (3, 1) ∈ (⋃ α : Set.Iio (1 : Ordinal), listArcs (P α)) ∩ auxDigraph errN B₀ := by
    refine ⟨mem_iUnion.mpr ⟨⟨0, h0_lt⟩, ?_⟩, ?_⟩
    · simp only [P, P₀, listArcs_def, mem_ofPred_eq, List.tail_cons, List.zip_cons_cons,
        List.mem_cons, or_true, true_or]
    · rw [mem_auxDigraph_iff, errN_ground, errN_fund_3]
      exact ⟨⟨Set.mem_univ _, by decide⟩, by simp, by decide⟩
  have h23_sub : ({2, 3} : Set (Fin 4)) ⊆
      applyArcsLeft errN B₀ (⋃ α : Set.Iio (1 : Ordinal), listArcs (P α)) := by
    rintro x (rfl | rfl)
    · exact Or.inr ⟨(2, 0), h20N, rfl⟩
    · exact Or.inr ⟨(3, 1), h31N, rfl⟩
  have h23_ind : errN.Indep ({2, 3} : Set (Fin 4)) := hbase.indep.subset h23_sub
  have heq_set : (Finset.univ : Finset ({2, 3} : Set (Fin 4))) =
      {⟨2, by simp⟩, ⟨3, by simp⟩} := by ext ⟨w, hw⟩; fin_cases w <;> simp at hw ⊢
  have hdep := Fintype.linearIndependent_iff.mp h23_ind.2
    (fun y ↦ if y.1 = 2 then 1 else -1) (by
      ext j
      have hne : (⟨2, by simp⟩ : ({2, 3} : Set (Fin 4))) ≠ ⟨3, by simp⟩ := by decide
      fin_cases j <;> simp [heq_set, Finset.sum_pair hne, vecN]) ⟨2, by simp⟩
  simp at hdep

end LiteralCounterexample

end Papers.arxiv_2501_04342
