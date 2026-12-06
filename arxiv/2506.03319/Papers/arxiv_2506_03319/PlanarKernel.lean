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

public import Papers.arxiv_2506_03319.GeneralKernel
public import Papers.arxiv_2506_03319.PlanarCondition
public import Papers.arxiv_2506_03319.PlanarInducedLift
public import Papers.arxiv_2506_03319.Errata

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Linear Kernel of Size `39k` for Independent Set Reconfiguration in Planar Graphs

This module completes Section 3.4 (`\label{sec:combining}`) and proves the main theorem
(Theorem `\label{mainplanarthm}`) of Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for
Independent Set Reconfiguration in Planar Graphs* (`arXiv:2506.03319v2`).

## Main definitions

- `ReductionColoringValid`: validity predicate for a `(Blue, Red)` coloring of `badTwoClassKeys`
  witnessing all $I_s$-important key vertices (`L1116--1128`).
- `keptInTwoClass`, `planarReducedSet`: explicit vertex set $S'$ retained after applying Reduction
  Rules 1, 2, and 3 relative to a clean independent set $I \subseteq \mathcal{C}_2$ (`L1130--1141`).

## Main results

- `isInducedKernel_planarReducedSet`: **Claim (`L1143`)** proving that Reduction Rules 1, 2, and 3
  produce an equivalent induced-subgraph kernel $G[S']$ (`IsInducedKernel G I_s I_t S'`).
- `card_planarReducedSet_inter_classC2_le`: size bound $|S' \cap \mathcal{C}_2| \le 25 k$
  (`L1145--1198`) via minimal `(Blue, Red)` witness injections onto $I_s$.
- `main_planar_thm`, `main_planar_thm_dichotomy`: **Theorem `\label{mainplanarthm}`** establishing
  an equivalent induced-subgraph kernel of at most $39 k$ vertices for $\mathrm{ISR\text{-}TJ}$ on
  planar graphs (parameterized by an explicit $4$-coloring hypothesis `G.Colorable 4`, proved
  strictly under standard Lean axioms).
- `main_planar_thm_40k`: unconditional $40 k$ planar kernel proved strictly under standard Lean
  axioms via Thomassen's $5$-colorability theorem (`IsTopologicallyPlanar.colorable_five`).
- `nonvacuity_main_planar_thm`: non-degenerate joint-hypothesis planar witness (`k = 2`,
  `I_s ≠ I_t`, nonempty `badTwoClassKeys`, `TokenJumpReachable`).

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`), Section 1 (`intro:sec`, Theorem `mainplanarthm`, L92--97) and Section 3.4
(`sec:combining`, L1086--1202).
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 1. Combinatorial Preliminaries and Symmetry Helpers -/

section Preliminaries

variable {V : Type*}

/-- Symmetry of `IsInducedKernel` in `(I_s, I_t)`. -/
theorem IsInducedKernel.symm {G : SimpleGraph V} {I_s I_t S : Finset V}
    (h : IsInducedKernel G I_s I_t S) : IsInducedKernel G I_t I_s S := by
  rcases isInducedKernel_iff.mp h with ⟨hs, ht, hiff⟩
  exact isInducedKernel_iff.mpr
    ⟨ht, hs, ⟨fun hr ↦ (hiff.mp hr.symm).symm, fun hr ↦ (hiff.mpr hr.symm).symm⟩⟩

/-- Symmetry of `keyVertices`. -/
theorem keyVertices_comm [DecidableEq V] (I_s I_t : Finset V) :
    keyVertices I_s I_t = keyVertices I_t I_s := by
  rw [keyVertices_def, keyVertices_def, Finset.union_comm]

private noncomputable def takeUpTo (r : ℕ) (S : Finset V) : Finset V :=
  (Finset.exists_subset_card_eq (Nat.min_le_right r S.card)).choose

private lemma takeUpTo_subset (r : ℕ) (S : Finset V) : takeUpTo r S ⊆ S :=
  (Finset.exists_subset_card_eq (Nat.min_le_right r S.card)).choose_spec.1

private lemma card_takeUpTo (r : ℕ) (S : Finset V) :
    (takeUpTo r S).card = min r S.card :=
  (Finset.exists_subset_card_eq (Nat.min_le_right r S.card)).choose_spec.2

private lemma card_takeUpTo_le (r : ℕ) (S : Finset V) : (takeUpTo r S).card ≤ r :=
  (card_takeUpTo r S).trans_le (Nat.min_le_left r S.card)

private lemma le_card_takeUpTo_union_inter [DecidableEq V] {r : ℕ} {C I : Finset V}
    (hr : r ≤ C.card) :
    r ≤ (takeUpTo r (C \ I) ∪ (C ∩ I)).card := by
  have hdisj : Disjoint (takeUpTo r (C \ I)) (C ∩ I) :=
    (disjoint_sdiff_self_left.mono_left (takeUpTo_subset r (C \ I))).mono_right inter_subset_right
  have hsum := Finset.card_sdiff_add_card_inter C I
  rw [Finset.card_union_of_disjoint hdisj, card_takeUpTo]
  omega

private lemma le_card_of_not_subset_takeUpTo_union_inter [DecidableEq V] {r : ℕ} {C I : Finset V}
    {w : V} (hwC : w ∈ C) (hw : w ∉ takeUpTo r (C \ I) ∪ (C ∩ I)) :
    r ≤ (takeUpTo r (C \ I) ∪ (C ∩ I)).card := by
  have hw_not_I : w ∉ I := fun hI ↦ hw (mem_union_right _ (mem_inter.mpr ⟨hwC, hI⟩))
  have hlt : r < (C \ I).card := by
    by_contra! hle
    have heq : takeUpTo r (C \ I) = C \ I :=
      eq_of_subset_of_card_le (takeUpTo_subset r (C \ I))
        (by rw [card_takeUpTo, Nat.min_eq_right hle])
    exact hw (mem_union_left _ (by rw [heq]; exact mem_sdiff.mpr ⟨hwC, hw_not_I⟩))
  have hdisj : Disjoint (takeUpTo r (C \ I)) (C ∩ I) :=
    (disjoint_sdiff_self_left.mono_left (takeUpTo_subset r (C \ I))).mono_right inter_subset_right
  rw [Finset.card_union_of_disjoint hdisj, card_takeUpTo]
  omega

private lemma sdiff_takeUpTo_union_inter [DecidableEq V] (r : ℕ) (C I : Finset V) :
    (takeUpTo r (C \ I) ∪ (C ∩ I)) \ I = takeUpTo r (C \ I) := by
  ext v
  simp only [mem_sdiff, mem_union, mem_inter]
  exact ⟨fun ⟨h, hvI⟩ ↦ h.resolve_right fun h' ↦ hvI h'.2,
    fun h ↦ ⟨Or.inl h, (mem_sdiff.mp (takeUpTo_subset r (C \ I) h)).2⟩⟩

private lemma card_le_of_isClean [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X I₀ I : Finset V} (h : IsClean G X I₀ I) :
    I₀.card ≤ I.card := by
  have hwg_le : ∀ {j₁ j₂ i₁ i₂ : V}, IsWeaklyGreedyWith G I₀ I j₁ j₂ i₁ i₂ → I₀.card ≤ I.card := by
    intro j₁ j₂ i₁ i₂ hwg
    rcases isWeaklyGreedyWith_iff.mp hwg with ⟨_, _, hdisj, hj₁, hj₂, hjne, hi₁, hi₂, hine, hgr⟩
    obtain ⟨I', hI'I, hI'c, _⟩ := hgr.exists_tokenJumpReachableWithin
    have hdisj' : Disjoint ((I₀.erase j₁).erase j₂) {i₁, i₂} :=
      disjoint_right.mpr fun v hv hmem ↦ disjoint_left.mp hdisj
        (mem_of_mem_erase (mem_of_mem_erase hmem))
        ((mem_insert.mp hv).elim (· ▸ hi₁) (fun h' ↦ mem_singleton.mp h' ▸ hi₂))
    have hc_act : ((I₀.erase j₁).erase j₂ ∪ {i₁, i₂}).card = I₀.card := by
      rw [card_union_of_disjoint hdisj', card_pair hine,
        card_erase_of_mem (mem_erase.mpr ⟨hjne.symm, hj₂⟩), card_erase_of_mem hj₁]
      have := one_lt_card.mpr ⟨j₁, hj₁, j₂, hj₂, hjne⟩
      omega
    exact (hc_act.symm.trans hI'c.symm).le.trans (card_le_card hI'I)
  rcases isClean_iff.mp h with ⟨_, _, hgr⟩ | hwc
  · obtain ⟨I', hI'I, hI'c, _⟩ := hgr.exists_tokenJumpReachableWithin
    exact hI'c.symm.le.trans (card_le_card hI'I)
  · rcases isWeaklyClean_iff.mp hwc with h3 | h22
    · obtain ⟨_, _, _, _, _, _, _, _, _, hwg, _⟩ := isThreeClean_iff.mp h3
      exact hwg_le hwg
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwg, _⟩ := isTwoTwoClean_iff.mp h22
      exact hwg_le hwg

private lemma reach_subset_of_isGreedy {G : SimpleGraph V}
    {I₀ I J : Finset V} {S : Set V} (hgr : IsGreedy G I₀ I) (hI₀S : (I₀ : Set V) ⊆ S)
    (hIS : (I : Set V) ⊆ S) (hJI : J ⊆ I) (hJcard : J.card = I₀.card) :
    TokenJumpReachableWithin G S I₀ J := by
  classical
  have hIind := (isGreedy_iff.mp hgr).2.1
  obtain ⟨I', hI'I, hI'c, hr1⟩ := hgr.exists_tokenJumpReachableWithin
  have hr2 := tokenJumpReachableWithin_of_subset_isIndepSet hIind
    (coe_subset.mpr hI'I) (coe_subset.mpr hJI) (hI'c.trans hJcard.symm)
  exact (hr1.mono_set (Set.union_subset hI₀S hIS)).trans (hr2.mono_set hIS)

private lemma exists_small_kernel_of_colorable_classC1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {c k : ℕ}
    (hc : 1 ≤ c) (hcol : G.Colorable c)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hC1 : c * k ≤ (classC1 G (keyVertices I_s I_t)).card) :
    ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ 3 * k := by
  set X := keyVertices I_s I_t
  obtain ⟨C⟩ := hcol
  have hex_fiber : ∃ i : Fin c, k ≤ ((classC1 G X).filter (fun v ↦ C v = i)).card := by
    by_contra! hall
    have hsum : ∑ i : Fin c, ((classC1 G X).filter (fun v ↦ C v = i)).card =
        (classC1 G X).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := C) (s := classC1 G X) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    have hlt : ∑ i : Fin c, ((classC1 G X).filter (fun v ↦ C v = i)).card <
        ∑ _i : Fin c, k :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hc⟩⟩) fun i _ ↦ hall i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  obtain ⟨i₀, hi₀⟩ := hex_fiber
  obtain ⟨I_m, hIm_f, hIm_card⟩ := Finset.exists_subset_card_eq hi₀
  have hIm_C1 : I_m ⊆ classC1 G X := hIm_f.trans (filter_subset _ _)
  have hIm_ind : G.IsIndepSet (I_m : Set V) := fun u hu v hv _ hadj ↦ by
    have huC := (mem_filter.mp (hIm_f hu)).2
    have hvC := (mem_filter.mp (hIm_f hv)).2
    exact C.valid hadj (huC.trans hvC.symm)
  have hgr_of : ∀ {I₀ : Finset V}, I₀ ⊆ X → G.IsIndepSet (I₀ : Set V) → I₀.card = k →
      IsGreedy G I₀ I_m := fun {I₀} hI₀X hI₀ hc₀ ↦
    isGreedy_of_card_nbrs_le_one hI₀ hIm_ind (by omega) fun w hw ↦
      (card_le_card fun z hz ↦ mem_xNbr_iff.mpr
        ⟨hI₀X (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩).trans
        (mem_classC1_iff.mp (hIm_C1 hw)).2
  let S : Finset V := I_s ∪ I_t ∪ I_m
  have hIsX : I_s ⊆ X := by dsimp [X]; rw [keyVertices_def]; exact subset_union_left
  have hItX : I_t ⊆ X := by dsimp [X]; rw [keyVertices_def]; exact subset_union_right
  have hrs := reach_subset_of_isGreedy (S := (S : Set V)) (hgr_of hIsX hIs hIs_card)
    (coe_subset.mpr (subset_union_left.trans subset_union_left))
    (coe_subset.mpr subset_union_right) Subset.rfl (hIm_card.trans hIs_card.symm)
  have hrt := reach_subset_of_isGreedy (S := (S : Set V)) (hgr_of hItX hIt hIt_card)
    (coe_subset.mpr (subset_union_right.trans subset_union_left))
    (coe_subset.mpr subset_union_right) Subset.rfl (hIm_card.trans hIt_card.symm)
  have hrS := hrs.trans hrt.symm
  refine ⟨S, isInducedKernel_iff.mpr
    ⟨subset_union_left.trans subset_union_left,
     subset_union_right.trans subset_union_left,
     ⟨fun _ ↦ hrS, TokenJumpReachableWithin.tokenJumpReachable⟩⟩, ?_⟩
  have h1 := card_union_le (I_s ∪ I_t) I_m
  have h2 := card_union_le I_s I_t
  dsimp only [S]; omega

end Preliminaries

/-! ### 2. Reduction Rules 1--3, Safety Claim (`L1143`), and `25k` $\mathcal{C}_2$-Bound -/

section ReductionRules

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subset of vertices in `I_s` that are $I_s$-important in `G` (`Finset.univ`). -/
noncomputable def importantKeysFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) : Finset V :=
  by classical exact I_s.filter (IsImportantForIn G X I_s Finset.univ)

@[simp]
private lemma mem_importantKeysFor_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s : Finset V} {x : V} :
    x ∈ importantKeysFor G X I_s ↔ IsImportantForIn G X I_s Finset.univ x := by
  classical
  simp only [importantKeysFor, mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isImportantForIn_iff.mp h).1, h⟩⟩

/-- Initial blue $2$-classes (`L1118`): $I_s$-locked $2$-classes of size at least `7`. -/
def initialBlueClasses (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) : Finset (Finset V) :=
  (badTwoClassKeys G X I_s).filter (fun Y ↦ 7 ≤ (projClass G X Y).card)

/-- Initial red $2$-classes (`L1119`): $I_s$-locked $2$-classes of size `5` or `6`. -/
def initialRedClasses (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) : Finset (Finset V) :=
  (badTwoClassKeys G X I_s).filter
    (fun Y ↦ 5 ≤ (projClass G X Y).card ∧ (projClass G X Y).card < 7)

/-- Validity predicate for a `(Blue, Red)` coloring (`L1118--1126`): `Blue ⊆ initialBlueClasses`,
`Red ⊆ initialRedClasses`, and every $I_s$-important vertex belongs to at least one `Blue` class or
at least two `Red` classes. -/
def ReductionColoringValid (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) (Blue Red : Finset (Finset V)) : Prop :=
  Blue ⊆ initialBlueClasses G X I_s ∧
  Red ⊆ initialRedClasses G X I_s ∧
  ∀ x ∈ importantKeysFor G X I_s,
    (∃ Y ∈ Blue, x ∈ Y) ∨ 2 ≤ (Red.filter (fun Y ↦ x ∈ Y)).card

private lemma disjoint_blue_red {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s : Finset V} {Blue Red : Finset (Finset V)}
    (hB : Blue ⊆ initialBlueClasses G X I_s) (hR : Red ⊆ initialRedClasses G X I_s) :
    Disjoint Blue Red :=
  disjoint_left.mpr fun Y hYB hYR ↦ by
    have h7 := (mem_filter.mp (hB hYB)).2
    have hlt7 := (mem_filter.mp (hR hYR)).2.2
    omega

private lemma mem_badTwoClassKeys_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} (h : Y ∈ badTwoClassKeys G X I_s) :
    Y ∈ twoClassKeys G X ∧ Y ⊆ I_s := by
  rw [badTwoClassKeys_def] at h; exact mem_filter.mp h

private lemma mem_badTwoClassKeys_mk {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s Y : Finset V} (h1 : Y ∈ twoClassKeys G X) (h2 : Y ⊆ I_s) :
    Y ∈ badTwoClassKeys G X I_s := by
  rw [badTwoClassKeys_def]; exact mem_filter.mpr ⟨h1, h2⟩

private lemma reductionColoringValid_initial (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) :
    ReductionColoringValid G X I_s (initialBlueClasses G X I_s) (initialRedClasses G X I_s) := by
  refine ⟨Subset.rfl, Subset.rfl, fun x hx ↦ ?_⟩
  rcases (isImportantForIn_iff.mp (mem_importantKeysFor_iff.mp hx)) with
    ⟨_, ⟨Y, hY, hYIs, hxY, h7⟩ | ⟨Y₁, hY₁, Y₂, hY₂, hne, hY₁Is, hY₂Is, hx1, hx2, h51, h52⟩⟩
  · rw [inter_univ] at h7
    exact Or.inl ⟨Y, mem_filter.mpr ⟨mem_badTwoClassKeys_mk hY hYIs, h7⟩, hxY⟩
  · rw [inter_univ] at h51 h52
    by_cases h71 : 7 ≤ (projClass G X Y₁).card
    · exact Or.inl ⟨Y₁, mem_filter.mpr ⟨mem_badTwoClassKeys_mk hY₁ hY₁Is, h71⟩, hx1⟩
    · by_cases h72 : 7 ≤ (projClass G X Y₂).card
      · exact Or.inl ⟨Y₂, mem_filter.mpr ⟨mem_badTwoClassKeys_mk hY₂ hY₂Is, h72⟩, hx2⟩
      · right
        exact one_lt_card.mpr
          ⟨Y₁, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_badTwoClassKeys_mk hY₁ hY₁Is, h51, by omega⟩,
             hx1⟩,
           Y₂, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_badTwoClassKeys_mk hY₂ hY₂Is, h52, by omega⟩,
             hx2⟩,
           hne⟩

/-- Vertices kept in `projClass G X Y` after applying Reduction Rules 1, 2, and 3 (`L1130--1141`):
- **Rule 2 (`Y ∈ Blue`)**: keep `min(7, |C_Y \ I|)` vertices outside `I` plus `C_Y ∩ I`;
- **Rule 3 (`Y ∈ Red`)**: keep `min(5, |C_Y \ I|)` vertices outside `I` plus `C_Y ∩ I`;
- **Rule 1 (`Y ∈ Uncolored`, both keys in `importantKeysFor`)**: keep `C_Y ∩ I`
  (deleting `C_Y \ I`);
- **Otherwise**: keep all of `C_Y`. -/
noncomputable def keptInTwoClass (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s I : Finset V) (Blue Red : Finset (Finset V)) (Y : Finset V) : Finset V :=
  if Y ∈ Blue then
    takeUpTo 7 (projClass G X Y \ I) ∪ (projClass G X Y ∩ I)
  else if Y ∈ Red then
    takeUpTo 5 (projClass G X Y \ I) ∪ (projClass G X Y ∩ I)
  else if Y ∈ badTwoClassKeys G X I_s ∧ ∀ y ∈ Y, y ∈ importantKeysFor G X I_s then
    projClass G X Y ∩ I
  else
    projClass G X Y

private lemma keptInTwoClass_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s I : Finset V) (Blue Red : Finset (Finset V)) (Y : Finset V) :
    keptInTwoClass G X I_s I Blue Red Y ⊆ projClass G X Y := by
  dsimp [keptInTwoClass]
  split_ifs
  · exact union_subset ((takeUpTo_subset _ _).trans sdiff_subset) inter_subset_left
  · exact union_subset ((takeUpTo_subset _ _).trans sdiff_subset) inter_subset_left
  · exact inter_subset_left
  · exact Subset.rfl

private lemma inter_subset_keptInTwoClass (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s I : Finset V) (Blue Red : Finset (Finset V)) (Y : Finset V) :
    projClass G X Y ∩ I ⊆ keptInTwoClass G X I_s I Blue Red Y := by
  dsimp [keptInTwoClass]
  split_ifs
  · exact subset_union_right
  · exact subset_union_right
  · exact Subset.rfl
  · exact inter_subset_left

/-- The reduced vertex set $S'$ produced by Reduction Rules 1, 2, and 3 (`L1130--1141`). -/
noncomputable def planarReducedSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s I : Finset V) (Blue Red : Finset (Finset V)) : Finset V :=
  X ∪ classC1 G X ∪ classC3 G X ∪
    (twoClassKeys G X).biUnion (keptInTwoClass G X I_s I Blue Red)

private lemma subset_planarReducedSet_X (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s I : Finset V) (Blue Red : Finset (Finset V)) :
    X ⊆ planarReducedSet G X I_s I Blue Red :=
  (subset_union_left.trans subset_union_left).trans subset_union_left

private lemma subset_planarReducedSet_I {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I : Finset V} (hIC2 : I ⊆ classC2 G X) (Blue Red : Finset (Finset V)) :
    I ⊆ planarReducedSet G X I_s I Blue Red := fun u hu ↦ by
  have huC2 := hIC2 hu
  rw [classC2_eq_biUnion, mem_biUnion] at huC2
  obtain ⟨Y, hY, huY⟩ := huC2
  exact mem_union_right _ (mem_biUnion.mpr ⟨Y, hY,
    inter_subset_keptInTwoClass G X I_s I Blue Red Y (mem_inter.mpr ⟨huY, hu⟩)⟩)

private lemma projClass_inter_planarReducedSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I : Finset V} {Blue Red : Finset (Finset V)} {Y : Finset V}
    (hY : Y ∈ twoClassKeys G X) :
    projClass G X Y ∩ planarReducedSet G X I_s I Blue Red =
      keptInTwoClass G X I_s I Blue Red Y := by
  have hY2 := (mem_twoClassKeys_iff.mp hY).2.1
  ext v
  simp only [planarReducedSet, mem_inter, mem_union, mem_biUnion]
  constructor
  · rintro ⟨hvY, ((hvX | hv1) | hv3) | ⟨Y', hY', hvK⟩⟩
    · exact ((mem_projClass_iff.mp hvY).1 hvX).elim
    · have h1 := (mem_classC1_iff.mp hv1).2
      have h2 : (xNbr G X v).card = 2 := (mem_projClass_iff.mp hvY).2 ▸ hY2
      omega
    · have h3 := (mem_classC3_iff.mp hv3).2
      have h2 : (xNbr G X v).card = 2 := (mem_projClass_iff.mp hvY).2 ▸ hY2
      omega
    · by_cases heq : Y' = Y
      · exact heq ▸ hvK
      · exact (disjoint_left.mp (disjoint_projClass heq)
          (keptInTwoClass_subset G X I_s I Blue Red Y' hvK) hvY).elim
  · intro hvK
    exact ⟨keptInTwoClass_subset G X I_s I Blue Red Y hvK, Or.inr ⟨Y, hY, hvK⟩⟩

private lemma planarReducedSet_inter_classC2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s I : Finset V) (Blue Red : Finset (Finset V)) :
    planarReducedSet G X I_s I Blue Red ∩ classC2 G X =
      (twoClassKeys G X).biUnion (keptInTwoClass G X I_s I Blue Red) := by
  ext v
  simp only [planarReducedSet, mem_inter, mem_union, mem_biUnion]
  constructor
  · rintro ⟨(((hvX | hv1) | hv3) | ⟨Y, hY, hvK⟩), hvC2⟩
    · exact ((mem_classC2_iff.mp hvC2).1 hvX).elim
    · have := (mem_classC1_iff.mp hv1).2; have := (mem_classC2_iff.mp hvC2).2; omega
    · have := (mem_classC3_iff.mp hv3).2; have := (mem_classC2_iff.mp hvC2).2; omega
    · exact ⟨Y, hY, hvK⟩
  · rintro ⟨Y, hY, hvK⟩
    have hvY := keptInTwoClass_subset G X I_s I Blue Red Y hvK
    exact ⟨Or.inr ⟨Y, hY, hvK⟩,
      mem_classC2_iff.mpr ⟨(mem_projClass_iff.mp hvY).1,
        (mem_projClass_iff.mp hvY).2.symm ▸ (mem_twoClassKeys_iff.mp hY).2.1⟩⟩

private lemma isImportantIn_reduced_of_valid {G : SimpleGraph V} [DecidableRel G.Adj]
    {X I_s I : Finset V} {Blue Red : Finset (Finset V)} (hIsX : I_s ⊆ X)
    (hvalid : ReductionColoringValid G X I_s Blue Red) {x : V}
    (hx : x ∈ importantKeysFor G X I_s) :
    IsImportantIn G X (planarReducedSet G X I_s I Blue Red) x := by
  obtain ⟨hB, hR, hcov⟩ := hvalid
  have hdisj := disjoint_blue_red hB hR
  have hxX : x ∈ X := hIsX (isImportantForIn_iff.mp (mem_importantKeysFor_iff.mp hx)).1
  have hB7 : ∀ {Y : Finset V}, Y ∈ Blue →
      7 ≤ (projClass G X Y ∩ planarReducedSet G X I_s I Blue Red).card := fun {Y} hYB ↦ by
    have hY2 := (mem_badTwoClassKeys_of_mem (mem_filter.mp (hB hYB)).1).1
    rw [projClass_inter_planarReducedSet hY2]
    simp only [keptInTwoClass, hYB, ↓reduceIte]
    exact le_card_takeUpTo_union_inter (mem_filter.mp (hB hYB)).2
  have hR5 : ∀ {Y : Finset V}, Y ∈ Red →
      5 ≤ (projClass G X Y ∩ planarReducedSet G X I_s I Blue Red).card := fun {Y} hYR ↦ by
    have hY2 := (mem_badTwoClassKeys_of_mem (mem_filter.mp (hR hYR)).1).1
    have hnB : Y ∉ Blue := disjoint_right.mp hdisj hYR
    rw [projClass_inter_planarReducedSet hY2]
    simp only [keptInTwoClass, hnB, hYR, ↓reduceIte]
    exact le_card_takeUpTo_union_inter (mem_filter.mp (hR hYR)).2.1
  rcases hcov x hx with ⟨Y, hYB, hxY⟩ | hR2
  · have hY2 := (mem_badTwoClassKeys_of_mem (mem_filter.mp (hB hYB)).1).1
    exact isImportantIn_iff.mpr ⟨hxX, Or.inl ⟨Y, hY2, hxY, hB7 hYB⟩⟩
  · obtain ⟨Y₁, h1, Y₂, h2, hne⟩ := one_lt_card.mp hR2
    obtain ⟨hY₁R, hx1⟩ := mem_filter.mp h1
    obtain ⟨hY₂R, hx2⟩ := mem_filter.mp h2
    exact isImportantIn_iff.mpr ⟨hxX, Or.inr
      ⟨Y₁, (mem_badTwoClassKeys_of_mem (mem_filter.mp (hR hY₁R)).1).1,
       Y₂, (mem_badTwoClassKeys_of_mem (mem_filter.mp (hR hY₂R)).1).1,
       hne, hx1, hx2, hR5 hY₁R, hR5 hY₂R⟩⟩

/-- **Claim (`L1143`)**: Reduction Rules 1, 2, and 3 are safe! Whenever `(Blue, Red)` is a valid
coloring in which every `Red` class shares at least one key vertex with another `Red` class (which
holds automatically for any minimal valid coloring), `planarReducedSet` is an equivalent
induced-subgraph kernel for `(G, I_s, I_t)`. -/
theorem isInducedKernel_planarReducedSet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {X I_s I_t I : Finset V} {Blue Red : Finset (Finset V)}
    (hX : X = keyVertices I_s I_t)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIscard : I_s.card = I_t.card)
    (hIC2 : I ⊆ classC2 G X) (hClean_s : IsClean G X I_s I) (hClean_t : IsClean G X I_t I)
    (hvalid : ReductionColoringValid G X I_s Blue Red)
    (hRed_pair : ∀ Y ∈ Red, ∃ Y' ∈ Red, Y' ≠ Y ∧ (Y ∩ Y').Nonempty) :
    IsInducedKernel G I_s I_t (planarReducedSet G X I_s I Blue Red) := by
  set S' := planarReducedSet G X I_s I Blue Red
  have hIsX : I_s ⊆ X := by rw [hX, keyVertices_def]; exact subset_union_left
  have hItX : I_t ⊆ X := by rw [hX, keyVertices_def]; exact subset_union_right
  have hXS : X ⊆ S' := subset_planarReducedSet_X G X I_s I Blue Red
  have hIS : I ⊆ S' := subset_planarReducedSet_I hIC2 Blue Red
  have hdisj_BR := disjoint_blue_red hvalid.1 hvalid.2.1
  refine isInducedKernel_iff.mpr
    ⟨hIsX.trans hXS, hItX.trans hXS, ?_, TokenJumpReachableWithin.tokenJumpReachable⟩
  intro hreach
  rcases reach_within_or_first_exit (hIsX.trans hXS) hreach with
    ⟨hr_in, _⟩ | ⟨J₁, u₁, _, w₁, hw₁S, hr₁, hJ₁S, hind₁⟩
  · exact hr_in
  · have hexit_unlock : ∀ {J_t : Finset V} {u w : V}, w ∉ S' → J_t ⊆ S' →
        G.IsIndepSet ((insert w (J_t.erase u) : Finset V) : Set V) →
        (∃ Y ∈ twoClassKeys G X, 7 ≤ (projClass G X Y ∩ S').card ∧ IsUnlocked J_t Y) ∨
        (∃ Y ∈ twoClassKeys G X, 5 ≤ (projClass G X Y ∩ S').card ∧
          (∃ Y' ∈ twoClassKeys G X, Y' ≠ Y ∧ 5 ≤ (projClass G X Y' ∩ S').card ∧
            (Y ∩ Y').Nonempty) ∧ IsUnlocked J_t Y) := by
      intro J_t u w hwS _ hind
      have hwX : w ∉ X := fun h ↦ hwS (hXS h)
      have hwC2 : w ∈ classC2 G X := by
        rcases lt_or_ge (xNbr G X w).card 2 with hlt | hge
        · exact (hwS (mem_union_left _ (mem_union_left _
            (mem_union_right _ (mem_classC1_iff.mpr ⟨hwX, by omega⟩))))).elim
        · rcases eq_or_lt_of_le hge with heq | hgt
          · exact mem_classC2_iff.mpr ⟨hwX, heq.symm⟩
          · exact (hwS (mem_union_left _ (mem_union_right _
              (mem_classC3_iff.mpr ⟨hwX, by omega⟩)))).elim
      rw [classC2_eq_biUnion, mem_biUnion] at hwC2
      obtain ⟨Y_D, hYD, hwYD⟩ := hwC2
      have hunl : IsUnlocked J_t Y_D := isUnlocked_of_indep_insert_projClass hwYD hind
      have hw_not_K : w ∉ keptInTwoClass G X I_s I Blue Red Y_D :=
        fun hK ↦ hwS (mem_union_right _ (mem_biUnion.mpr ⟨Y_D, hYD, hK⟩))
      by_cases hYB : Y_D ∈ Blue
      · refine Or.inl ⟨Y_D, hYD, ?_, hunl⟩
        rw [projClass_inter_planarReducedSet hYD]
        simp only [keptInTwoClass, hYB, ↓reduceIte] at hw_not_K ⊢
        exact le_card_of_not_subset_takeUpTo_union_inter hwYD hw_not_K
      · by_cases hYR : Y_D ∈ Red
        · obtain ⟨Y', hY'R, hne, hinter⟩ := hRed_pair Y_D hYR
          have hY'2 := (mem_badTwoClassKeys_of_mem (mem_filter.mp (hvalid.2.1 hY'R)).1).1
          have h5D : 5 ≤ (projClass G X Y_D ∩ S').card := by
            rw [projClass_inter_planarReducedSet hYD]
            simp only [keptInTwoClass, hYB, hYR, ↓reduceIte] at hw_not_K ⊢
            exact le_card_of_not_subset_takeUpTo_union_inter hwYD hw_not_K
          have h5' : 5 ≤ (projClass G X Y' ∩ S').card := by
            rw [projClass_inter_planarReducedSet hY'2]
            simp only [keptInTwoClass, disjoint_right.mp hdisj_BR hY'R, hY'R, ↓reduceIte]
            exact le_card_takeUpTo_union_inter (mem_filter.mp (hvalid.2.1 hY'R)).2.1
          exact Or.inr ⟨Y_D, hYD, h5D, ⟨Y', hY'2, hne, h5', hinter⟩, hunl⟩
        · simp only [keptInTwoClass, hYB, hYR, ↓reduceIte] at hw_not_K
          by_cases hcond : Y_D ∈ badTwoClassKeys G X I_s ∧ ∀ y ∈ Y_D, y ∈ importantKeysFor G X I_s
          · have hnot_lock : ¬ Y_D ⊆ J_t :=
              isLocked_iff.not.mp
                ((isUnlocked_iff_not_isLocked (mem_twoClassKeys_iff.mp hYD).2.1).mp hunl)
            obtain ⟨y, hyYD, hyJt⟩ := not_subset.mp hnot_lock
            exact unlocked_in_S'_of_important_key hyJt
              (isImportantIn_reduced_of_valid hIsX hvalid (hcond.2 y hyYD))
          · simp only [hcond, ↓reduceIte] at hw_not_K; exact (hw_not_K hwYD).elim
    obtain ⟨J₀, hJ₀I, hJ₀card⟩ :=
      Finset.exists_subset_card_eq (card_le_of_isClean hClean_s)
    have hside : ∀ {I₀ : Finset V}, I₀ ⊆ X → G.IsIndepSet (I₀ : Set V) →
        IsClean G X I₀ I → J₀.card = I₀.card →
        (∃ J_t : Finset V, ∃ u ∈ J_t, ∃ w : V, w ∉ S' ∧
          TokenJumpReachableWithin G (S' : Set V) I₀ J_t ∧ J_t ⊆ S' ∧
          G.IsIndepSet ((insert w (J_t.erase u) : Finset V) : Set V)) →
        TokenJumpReachableWithin G (S' : Set V) I₀ J₀ := by
      intro I₀ hI₀X hI₀ hClean hJc ⟨J_t, u, _, w, hwS, hr_t, hJtS, hind⟩
      rcases isClean_iff.mp hClean with ⟨_, _, hgr⟩ | hwc
      · exact reach_subset_of_isGreedy hgr (coe_subset.mpr (hI₀X.trans hXS))
          (coe_subset.mpr hIS) hJ₀I hJc
      · exact lem_reduc_equiv_in_induce hG hXS hI₀X hI₀ hIS hwc
          ⟨J_t, hr_t, hJtS, hexit_unlock hwS hJtS hind⟩ hJ₀I hJc
    have hr_s : TokenJumpReachableWithin G (S' : Set V) I_s J₀ :=
      hside hIsX hIs hClean_s hJ₀card ⟨J₁, u₁, ‹_›, w₁, hw₁S, hr₁, hJ₁S, hind₁⟩
    rcases reach_within_or_first_exit (hItX.trans hXS) hreach.symm with
      ⟨hr_ts, _⟩ | hexit_t
    · exact hr_ts.symm
    · have hr_t : TokenJumpReachableWithin G (S' : Set V) I_t J₀ :=
        hside hItX hIt hClean_t (hJ₀card.trans hIscard) hexit_t
      exact hr_s.trans hr_t.symm

/-- Existence of a minimal valid `(Blue, Red)` coloring and its private-witness structural
properties (`L1121--1128`, `L1150--1180`). -/
private lemma exists_minimal_reductionColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (X I_s : Finset V) :
    ∃ Blue Red : Finset (Finset V),
      ReductionColoringValid G X I_s Blue Red ∧
      (∀ Y ∈ Red, ∃ Y' ∈ Red, Y' ≠ Y ∧ (Y ∩ Y').Nonempty) ∧
      (∀ Y ∈ Blue, ∃ x ∈ importantKeysFor G X I_s, x ∈ Y ∧ ∀ Y' ∈ Blue, x ∈ Y' → Y' = Y) ∧
      (∀ Y ∈ Red, ∃ x ∈ importantKeysFor G X I_s,
        (∀ Y_B ∈ Blue, x ∉ Y_B) ∧ x ∈ Y ∧ (Red.filter (fun Y' ↦ x ∈ Y')).card = 2) := by
  classical
  let dom := ((initialBlueClasses G X I_s).powerset ×ˢ (initialRedClasses G X I_s).powerset).filter
    (fun p ↦ ReductionColoringValid G X I_s p.1 p.2)
  have hne : dom.Nonempty := ⟨(initialBlueClasses G X I_s, initialRedClasses G X I_s),
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset_self _, mem_powerset_self _⟩,
      reductionColoringValid_initial G X I_s⟩⟩
  obtain ⟨⟨Blue, Red⟩, hmem, hmin⟩ :=
    Finset.exists_min_image dom (fun p ↦ p.1.card + p.2.card) hne
  have hvalid : ReductionColoringValid G X I_s Blue Red := (mem_filter.mp hmem).2
  have hB_priv : ∀ Y ∈ Blue,
      ∃ x ∈ importantKeysFor G X I_s, x ∈ Y ∧ ∀ Y' ∈ Blue, x ∈ Y' → Y' = Y := fun Y hYB ↦ by
    have hnot_valid : ¬ ReductionColoringValid G X I_s (Blue.erase Y) Red := fun hv ↦ by
      have hle := hmin (Blue.erase Y, Red) (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powerset.mpr ((erase_subset Y Blue).trans hvalid.1),
         mem_powerset.mpr hvalid.2.1⟩, hv⟩)
      have := card_erase_add_one hYB
      dsimp at hle; omega
    unfold ReductionColoringValid at hnot_valid
    push Not at hnot_valid
    obtain ⟨x, hxImp, hno_er, hlt2⟩ :=
      hnot_valid ((erase_subset Y Blue).trans hvalid.1) hvalid.2.1
    rcases hvalid.2.2 x hxImp with ⟨Y₀, hY₀B, hxY₀⟩ | hge2
    · have hY₀_eq : Y₀ = Y := by
        by_contra hne_Y
        exact hno_er Y₀ (mem_erase.mpr ⟨hne_Y, hY₀B⟩) hxY₀
      exact ⟨x, hxImp, hY₀_eq ▸ hxY₀, fun Y' hY'B hxY' ↦ by
        by_contra hne'
        exact hno_er Y' (mem_erase.mpr ⟨hne', hY'B⟩) hxY'⟩
    · omega
  have hR_priv : ∀ Y ∈ Red, ∃ x ∈ importantKeysFor G X I_s,
      (∀ Y_B ∈ Blue, x ∉ Y_B) ∧ x ∈ Y ∧ (Red.filter (fun Y' ↦ x ∈ Y')).card = 2 :=
    fun Y hYR ↦ by
      have hnot_valid : ¬ ReductionColoringValid G X I_s Blue (Red.erase Y) := fun hv ↦ by
        have hle := hmin (Blue, Red.erase Y) (mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powerset.mpr hvalid.1,
           mem_powerset.mpr ((erase_subset Y Red).trans hvalid.2.1)⟩, hv⟩)
        have := card_erase_add_one hYR
        dsimp at hle; omega
      unfold ReductionColoringValid at hnot_valid
      push Not at hnot_valid
      obtain ⟨x, hxImp, hno_B, hlt2⟩ :=
        hnot_valid hvalid.1 ((erase_subset Y Red).trans hvalid.2.1)
      have hge2 : 2 ≤ (Red.filter (fun Y' ↦ x ∈ Y')).card :=
        (hvalid.2.2 x hxImp).resolve_left fun ⟨Y_B, hY_B, hxB⟩ ↦ hno_B Y_B hY_B hxB
      have hfilt_er : (Red.erase Y).filter (fun Y' ↦ x ∈ Y') =
          (Red.filter (fun Y' ↦ x ∈ Y')).erase Y := by
        ext Y'; simp only [mem_filter, mem_erase]; tauto
      rw [hfilt_er] at hlt2
      have hxY : x ∈ Y := by
        by_contra hnx
        rw [erase_eq_of_notMem (by simp [hnx])] at hlt2; omega
      have hc_er := card_erase_add_one ((mem_filter (p := fun Y' ↦ x ∈ Y')).mpr ⟨hYR, hxY⟩)
      exact ⟨x, hxImp, hno_B, hxY, by omega⟩
  have hRed_pair : ∀ Y ∈ Red, ∃ Y' ∈ Red, Y' ≠ Y ∧ (Y ∩ Y').Nonempty := fun Y hYR ↦ by
    obtain ⟨x, _, _, hxY, hc2⟩ := hR_priv Y hYR
    obtain ⟨Y', hY'_er⟩ := card_pos.mp (show 0 < ((Red.filter (fun Y' ↦ x ∈ Y')).erase Y).card by
      have := card_erase_add_one ((mem_filter (p := fun Y' ↦ x ∈ Y')).mpr ⟨hYR, hxY⟩); omega)
    obtain ⟨hne, hY'f⟩ := mem_erase.mp hY'_er
    exact ⟨Y', (mem_filter.mp hY'f).1, hne, ⟨x, mem_inter.mpr ⟨hxY, (mem_filter.mp hY'f).2⟩⟩⟩
  exact ⟨Blue, Red, hvalid, hRed_pair, hB_priv, hR_priv⟩

/-- **Counting Bound (`L1145--1198`)**: for a minimal valid `(Blue, Red)` coloring, when the good
$2$-classes for `I_s` satisfy `|goodClassC2| < 2 * |goodTwoClassKeys| + 2 * k` and `|I| ≤ 2 * k`,
the reduced set `S'` contains at most `25 * k` vertices of `classC2 G X`. -/
theorem card_planarReducedSet_inter_classC2_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTopologicallyPlanar) {I_s I_t I : Finset V} {k : ℕ}
    (hIscard : I_s.card = k) (hItcard : I_t.card = k)
    (hIC2 : I ⊆ classC2 G (keyVertices I_s I_t)) (hIcard : I.card ≤ 2 * k)
    (hgood : (goodClassC2 G (keyVertices I_s I_t) I_s).card <
      2 * (goodTwoClassKeys G (keyVertices I_s I_t) I_s).card + 2 * k)
    {Blue Red : Finset (Finset V)}
    (hvalid : ReductionColoringValid G (keyVertices I_s I_t) I_s Blue Red)
    (hB_priv : ∀ Y ∈ Blue, ∃ x ∈ importantKeysFor G (keyVertices I_s I_t) I_s,
      x ∈ Y ∧ ∀ Y' ∈ Blue, x ∈ Y' → Y' = Y)
    (hR_priv : ∀ Y ∈ Red, ∃ x ∈ importantKeysFor G (keyVertices I_s I_t) I_s,
      (∀ Y_B ∈ Blue, x ∉ Y_B) ∧ x ∈ Y ∧ (Red.filter (fun Y' ↦ x ∈ Y')).card = 2) :
    (planarReducedSet G (keyVertices I_s I_t) I_s I Blue Red ∩
      classC2 G (keyVertices I_s I_t)).card ≤ 25 * k := by
  classical
  set X := keyVertices I_s I_t
  set Imp_s := importantKeysFor G X I_s
  set S_C2 := planarReducedSet G X I_s I Blue Red ∩ classC2 G X
  have hI_SC2 : I ⊆ S_C2 :=
    subset_inter (subset_planarReducedSet_I hIC2 Blue Red) hIC2
  have hSC2_split : S_C2.card = (S_C2 \ I).card + I.card := by
    have := card_sdiff_add_card_eq_card hI_SC2; omega
  have hSC2_eq := planarReducedSet_inter_classC2 G X I_s I Blue Red
  have hsdiff_biU : S_C2 \ I =
      (twoClassKeys G X).biUnion (fun Y ↦ keptInTwoClass G X I_s I Blue Red Y \ I) := by
    rw [show S_C2 = planarReducedSet G X I_s I Blue Red ∩ classC2 G X from rfl, hSC2_eq]
    ext v; simp only [mem_sdiff, mem_biUnion]; tauto
  have hgb_disj : Disjoint (goodTwoClassKeys G X I_s) (badTwoClassKeys G X I_s) :=
    disjoint_left.mpr fun Y h1 h2 ↦ by
      rw [goodTwoClassKeys_def] at h1
      exact (mem_filter.mp h1).2 (mem_badTwoClassKeys_of_mem h2).2
  have hgb_union : goodTwoClassKeys G X I_s ∪ badTwoClassKeys G X I_s = twoClassKeys G X := by
    rw [goodTwoClassKeys_def, badTwoClassKeys_def]
    ext Y; simp only [mem_union, mem_filter]
    by_cases h : Y ⊆ I_s <;> simp [h]
  set g := (goodTwoClassKeys G X I_s).card
  set q := (badTwoClassKeys G X I_s).card
  have hgq_le : g + q ≤ 6 * k := by
    have hcomp := (planar_complexity hG hIscard hItcard).2.1
    rw [numTwoClasses_def, ← hgb_union, card_union_of_disjoint hgb_disj] at hcomp
    exact hcomp
  have hq_le : q ≤ 3 * k := by
    have h := card_twoClassKeys_subset_le (G := G) (X := X) (S := I_s) hG
    rwa [← badTwoClassKeys_def, hIscard] at h
  have hgood_part :
      ((goodTwoClassKeys G X I_s).biUnion
        (fun Y ↦ keptInTwoClass G X I_s I Blue Red Y \ I)).card ≤ 2 * g + 2 * k := by
    have hsub : (goodTwoClassKeys G X I_s).biUnion
        (fun Y ↦ keptInTwoClass G X I_s I Blue Red Y \ I) ⊆ goodClassC2 G X I_s := by
      rw [goodClassC2_def]
      exact biUnion_mono fun Y _ ↦
        sdiff_subset.trans (keptInTwoClass_subset G X I_s I Blue Red Y)
    exact (card_le_card hsub).trans hgood.le
  -- Partition `I_s` into `N₁ = I_s \ Imp_s`, `N₂ = Imp_s` in `Blue`, `N₃ = Imp_s` not in `Blue`
  have hImp_sub : Imp_s ⊆ I_s := fun x hx ↦
    (isImportantForIn_iff.mp (mem_importantKeysFor_iff.mp hx)).1
  let N₁ := I_s \ Imp_s
  let N₂ := Imp_s.filter (fun x ↦ ∃ Y ∈ Blue, x ∈ Y)
  let N₃ := Imp_s.filter (fun x ↦ ¬ ∃ Y ∈ Blue, x ∈ Y)
  have hN_sum : N₁.card + N₂.card + N₃.card = k := by
    have h23 : N₂.card + N₃.card = Imp_s.card := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1; ext x; simp only [mem_union, mem_filter]
      by_cases h : ∃ Y ∈ Blue, x ∈ Y <;> simp [h]
    have h1 := card_sdiff_add_card_eq_card hImp_sub
    dsimp only [N₁] at *; omega
  -- Bound 1: `Blue.card ≤ N₂.card`
  have hBlue_le : Blue.card ≤ N₂.card := by
    rcases Blue.eq_empty_or_nonempty with rfl | ⟨Y₀, hY₀⟩
    · simp
    · choose φ hφ using hB_priv
      refine Finset.card_le_card_of_injOn
        (fun Y ↦ if hY : Y ∈ Blue then φ Y hY else φ Y₀ hY₀)
        (fun Y hY ↦ ?_) (fun Y₁ hY₁ Y₂ hY₂ heq ↦ ?_)
      · rw [Finset.mem_coe] at hY ⊢; simp only [hY, ↓reduceDIte]
        exact mem_filter.mpr ⟨(hφ Y hY).1, ⟨Y, hY, (hφ Y hY).2.1⟩⟩
      · rw [Finset.mem_coe] at hY₁ hY₂
        simp only [hY₁, hY₂, ↓reduceDIte] at heq
        exact ((hφ Y₁ hY₁).2.2 Y₂ hY₂ (heq ▸ (hφ Y₂ hY₂).2.1)).symm
  -- Bound 2: `Red.card ≤ 2 * N₃.card`
  have hRed_le : Red.card ≤ 2 * N₃.card := by
    let N₃' := N₃.filter (fun x ↦ (Red.filter (fun Y' ↦ x ∈ Y')).card = 2)
    have hcov_R : Red ⊆ N₃'.biUnion (fun x ↦ Red.filter (fun Y' ↦ x ∈ Y')) := fun Y hYR ↦ by
      obtain ⟨x, hxImp, hnoB, hxY, hc2⟩ := hR_priv Y hYR
      exact mem_biUnion.mpr ⟨x, mem_filter.mpr
        ⟨mem_filter.mpr ⟨hxImp, fun ⟨Y_B, hYB, hxB⟩ ↦ hnoB Y_B hYB hxB⟩, hc2⟩,
        mem_filter.mpr ⟨hYR, hxY⟩⟩
    calc Red.card
        ≤ (N₃'.biUnion (fun x ↦ Red.filter (fun Y' ↦ x ∈ Y'))).card := card_le_card hcov_R
      _ ≤ ∑ x ∈ N₃', (Red.filter (fun Y' ↦ x ∈ Y')).card := card_biUnion_le
      _ = ∑ x ∈ N₃', 2 := sum_congr rfl fun x hx ↦ (mem_filter.mp hx).2
      _ = 2 * N₃'.card := by simp [mul_comm]
      _ ≤ 2 * N₃.card := Nat.mul_le_mul_left 2 (card_le_card (filter_subset _ _))
  -- Partition `badTwoClassKeys` into `Blue`, `Red`, and `Uncol`
  have hdisj_BR := disjoint_blue_red hvalid.1 hvalid.2.1
  have hB_bad : Blue ⊆ badTwoClassKeys G X I_s := hvalid.1.trans (filter_subset _ _)
  have hR_bad : Red ⊆ badTwoClassKeys G X I_s := hvalid.2.1.trans (filter_subset _ _)
  let Uncol := badTwoClassKeys G X I_s \ (Blue ∪ Red)
  let Uncol_big := Uncol.filter
    (fun Y ↦ (¬ ∀ y ∈ Y, y ∈ Imp_s) ∧ 5 ≤ (projClass G X Y).card)
  -- Bound 3: `Uncol_big.card ≤ N₁.card`
  have hUbig_le : Uncol_big.card ≤ N₁.card := by
    rcases Uncol_big.eq_empty_or_nonempty with hemp | ⟨Y₀, hY₀⟩
    · simp [hemp]
    · have hex_n1 : ∀ Y ∈ Uncol_big, ∃ z ∈ Y, z ∈ N₁ := fun Y hYU ↦ by
        have hYbad : Y ∈ badTwoClassKeys G X I_s :=
          sdiff_subset (mem_filter.mp hYU).1
        have hnot_all := (mem_filter.mp hYU).2.1
        push Not at hnot_all
        obtain ⟨z, hzY, hz_not⟩ := hnot_all
        exact ⟨z, hzY, mem_sdiff.mpr ⟨(mem_badTwoClassKeys_of_mem hYbad).2 hzY, hz_not⟩⟩
      choose η hη using hex_n1
      refine Finset.card_le_card_of_injOn
        (fun Y ↦ if hY : Y ∈ Uncol_big then η Y hY else η Y₀ hY₀)
        (fun Y hY ↦ ?_) (fun Y₁ hY₁ Y₂ hY₂ heq ↦ ?_)
      · rw [Finset.mem_coe] at hY ⊢; simp only [hY, ↓reduceDIte]; exact (hη Y hY).2
      · rw [Finset.mem_coe] at hY₁ hY₂
        simp only [hY₁, hY₂, ↓reduceDIte] at heq
        by_contra hne
        obtain ⟨hz₁Y₁, hz₁N₁⟩ := hη Y₁ hY₁
        obtain ⟨hz₂Y₂, _⟩ := hη Y₂ hY₂
        obtain ⟨hz₁Is, hz₁_notImp⟩ := mem_sdiff.mp hz₁N₁
        have hY₁b := mem_badTwoClassKeys_of_mem (sdiff_subset (mem_filter.mp hY₁).1)
        have hY₂b := mem_badTwoClassKeys_of_mem (sdiff_subset (mem_filter.mp hY₂).1)
        refine hz₁_notImp (mem_importantKeysFor_iff.mpr (isImportantForIn_iff.mpr
          ⟨hz₁Is, Or.inr ⟨Y₁, hY₁b.1, Y₂, hY₂b.1, hne,
            hY₁b.2, hY₂b.2, hz₁Y₁, heq ▸ hz₂Y₂,
            by simpa using (mem_filter.mp hY₁).2.2, by simpa using (mem_filter.mp hY₂).2.2⟩⟩))
  -- Pointwise bound on `(keptInTwoClass Y \ I).card` over `badTwoClassKeys`
  have hbad_sum :
      ((badTwoClassKeys G X I_s).biUnion
        (fun Y ↦ keptInTwoClass G X I_s I Blue Red Y \ I)).card ≤
      4 * q + 3 * Blue.card + Red.card + 2 * Uncol_big.card := by
    let f : Finset V → ℕ := fun Y ↦ (keptInTwoClass G X I_s I Blue Red Y \ I).card
    have hB_le : ∀ Y ∈ Blue, f Y ≤ 7 := fun Y hYB ↦ by
      dsimp only [f]
      simp only [keptInTwoClass, hYB, ↓reduceIte, sdiff_takeUpTo_union_inter]
      exact card_takeUpTo_le 7 _
    have hR_le : ∀ Y ∈ Red, f Y ≤ 5 := fun Y hYR ↦ by
      dsimp only [f]
      simp only [keptInTwoClass, disjoint_right.mp hdisj_BR hYR, hYR, ↓reduceIte,
        sdiff_takeUpTo_union_inter]
      exact card_takeUpTo_le 5 _
    have hUbig_6 : ∀ Y ∈ Uncol_big, f Y ≤ 6 := fun Y hYU ↦ by
      have hYU' := (mem_filter.mp hYU).1
      have hYbad := mem_badTwoClassKeys_of_mem (sdiff_subset hYU')
      have hnot_all := (mem_filter.mp hYU).2.1
      have hle6 : (projClass G X Y).card ≤ 6 := by
        by_contra! hge7
        refine hnot_all fun y hyY ↦ mem_importantKeysFor_iff.mpr (isImportantForIn_iff.mpr
          ⟨hYbad.2 hyY,
           Or.inl ⟨Y, hYbad.1, hYbad.2, hyY,
             by simpa using (show 7 ≤ (projClass G X Y).card by omega)⟩⟩)
      exact (card_le_card (sdiff_subset.trans
        (keptInTwoClass_subset G X I_s I Blue Red Y))).trans hle6
    have hUsmall_4 : ∀ Y ∈ Uncol \ Uncol_big, f Y ≤ 4 := fun Y hYs ↦ by
      obtain ⟨hYU, hnot_big⟩ := mem_sdiff.mp hYs
      obtain ⟨hYbad, hnot_BR⟩ := mem_sdiff.mp hYU
      have hnB : Y ∉ Blue := fun h ↦ hnot_BR (mem_union_left _ h)
      have hnR : Y ∉ Red := fun h ↦ hnot_BR (mem_union_right _ h)
      by_cases hall : ∀ y ∈ Y, y ∈ Imp_s
      · dsimp only [f]
        simp only [keptInTwoClass, hnB, hnR, ↓reduceIte]
        split_ifs with hcond
        · rw [sdiff_eq_empty_iff_subset.mpr inter_subset_right, card_empty]; omega
        · exact (hcond ⟨hYbad, hall⟩).elim
      · have hlt5 : (projClass G X Y).card < 5 := by
          by_contra! hge5
          exact hnot_big (mem_filter.mpr ⟨hYU, hall, hge5⟩)
        exact (card_le_card (sdiff_subset.trans
          (keptInTwoClass_subset G X I_s I Blue Red Y))).trans (by omega)
    have hdisj_U : Disjoint Uncol_big (Uncol \ Uncol_big) := disjoint_sdiff_self_right
    have hdisj_bad : Disjoint (Blue ∪ Red) Uncol := disjoint_sdiff_self_right
    have hU_part : Uncol_big ∪ (Uncol \ Uncol_big) = Uncol :=
      union_sdiff_of_subset (filter_subset _ _)
    have hbad_part : (Blue ∪ Red) ∪ Uncol = badTwoClassKeys G X I_s :=
      union_sdiff_of_subset (union_subset hB_bad hR_bad)
    have hq_split : Blue.card + Red.card + Uncol_big.card + (Uncol \ Uncol_big).card = q := by
      have h1 := card_union_of_disjoint hdisj_U
      rw [hU_part] at h1
      have h2 := card_union_of_disjoint hdisj_bad
      rw [hbad_part, card_union_of_disjoint hdisj_BR] at h2
      omega
    have hsum_U : ∑ Y ∈ Uncol, f Y = ∑ Y ∈ Uncol_big, f Y + ∑ Y ∈ Uncol \ Uncol_big, f Y := by
      conv_lhs => rw [← hU_part]
      exact sum_union hdisj_U
    calc ((badTwoClassKeys G X I_s).biUnion
            (fun Y ↦ keptInTwoClass G X I_s I Blue Red Y \ I)).card
        ≤ ∑ Y ∈ badTwoClassKeys G X I_s, f Y := card_biUnion_le
      _ = ∑ Y ∈ Blue, f Y + ∑ Y ∈ Red, f Y +
            (∑ Y ∈ Uncol_big, f Y + ∑ Y ∈ Uncol \ Uncol_big, f Y) := by
          rw [← hbad_part, sum_union hdisj_bad, sum_union hdisj_BR, hsum_U]
      _ ≤ Blue.card * 7 + Red.card * 5 + (Uncol_big.card * 6 + (Uncol \ Uncol_big).card * 4) := by
          have s1 : ∑ Y ∈ Blue, f Y ≤ ∑ _Y ∈ Blue, 7 := sum_le_sum hB_le
          have s2 : ∑ Y ∈ Red, f Y ≤ ∑ _Y ∈ Red, 5 := sum_le_sum hR_le
          have s3 : ∑ Y ∈ Uncol_big, f Y ≤ ∑ _Y ∈ Uncol_big, 6 := sum_le_sum hUbig_6
          have s4 : ∑ Y ∈ Uncol \ Uncol_big, f Y ≤ ∑ _Y ∈ Uncol \ Uncol_big, 4 :=
            sum_le_sum hUsmall_4
          simp only [sum_const, smul_eq_mul] at s1 s2 s3 s4
          omega
      _ = 4 * q + 3 * Blue.card + Red.card + 2 * Uncol_big.card := by omega
  have hsdiff_le : (S_C2 \ I).card ≤ 23 * k := by
    rw [hsdiff_biU, ← hgb_union, union_biUnion]
    calc ((goodTwoClassKeys G X I_s).biUnion _ ∪ (badTwoClassKeys G X I_s).biUnion _).card
        ≤ ((goodTwoClassKeys G X I_s).biUnion _).card +
            ((badTwoClassKeys G X I_s).biUnion _).card := card_union_le _ _
      _ ≤ (2 * g + 2 * k) + (4 * q + 3 * Blue.card + Red.card + 2 * Uncol_big.card) :=
          Nat.add_le_add hgood_part hbad_sum
      _ ≤ 23 * k := by omega
  omega

end ReductionRules

/-! ### 3. Main Theorem (`\label{mainplanarthm}`): `39k` and `40k` Planar Kernels -/

section MainPlanarTheorem

variable {V : Type*}

private lemma exists_planar_kernel_of_colorable [Finite V]
    {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    {c : ℕ} (hc : 1 ≤ c) (hcol : G.Colorable c)
    {I_s I_t : Finset V} {k : ℕ}
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIscard : I_s.card = k) (hItcard : I_t.card = k) :
    ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ (35 + c) * k := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [card_eq_zero.mp hIscard, card_eq_zero.mp hItcard]
    exact ⟨∅, isInducedKernel_iff.mpr ⟨Subset.rfl, Subset.rfl, by simp⟩, by simp⟩
  set X := keyVertices I_s I_t
  by_cases hC1 : c * k ≤ (classC1 G X).card
  · obtain ⟨S, hker, hcard⟩ :=
      exists_small_kernel_of_colorable_classC1 hc hcol hIs hIt hIscard hItcard hC1
    exact ⟨S, hker, hcard.trans (Nat.mul_le_mul_right k (by omega))⟩
  · push Not at hC1
    have hX_le : X.card ≤ 2 * k := card_keyVertices_le_two_mul hIscard hItcard
    have hC3_le : (classC3 G X).card ≤ 8 * k := by
      have h1 := card_classC3_le_two_mul_of_planar (X := X) hG
      have h2 : numGeThreeClasses G X ≤ 4 * k := (planar_complexity hG hIscard hItcard).2.2.2
      omega
    by_cases hC2_small : (classC2 G X).card ≤ 25 * k
    · refine ⟨Finset.univ, isInducedKernel_iff.mpr
        ⟨subset_univ _, subset_univ _,
         by simp [tokenJumpReachableWithin_univ]⟩, ?_⟩
      rw [card_univ, card_univ_eq_partition G X]
      calc X.card + (classC1 G X).card + (classC2 G X).card + (classC3 G X).card
          ≤ 2 * k + c * k + 25 * k + 8 * k :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hX_le hC1.le) hC2_small) hC3_le
        _ = (35 + c) * k := by ring
    · push Not at hC2_small
      obtain ⟨I, hIC2, _, hIcard, hClean_s, hClean_t, hnot_s, hnot_t⟩ :=
        lem_condition_strong hG hIs hIt hIscard hItcard
          (show 21 * k ≤ (classC2 G X).card by omega)
      have hpart_of : ∀ S' : Finset V, S'.card ≤ X.card + (classC1 G X).card +
          (S' ∩ classC2 G X).card + (classC3 G X).card := fun S' ↦ by
        have hcov : S' ⊆ X ∪ classC1 G X ∪ (S' ∩ classC2 G X) ∪ classC3 G X := fun v hv ↦ by
          by_cases hvX : v ∈ X
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hvX))
          · rcases lt_or_ge (xNbr G X v).card 2 with hlt | hge
            · exact mem_union_left _ (mem_union_left _
                (mem_union_right _ (mem_classC1_iff.mpr ⟨hvX, by omega⟩)))
            · rcases eq_or_lt_of_le hge with heq | hgt
              · exact mem_union_left _ (mem_union_right _
                  (mem_inter.mpr ⟨hv, mem_classC2_iff.mpr ⟨hvX, heq.symm⟩⟩))
              · exact mem_union_right _ (mem_classC3_iff.mpr ⟨hvX, by omega⟩)
        exact (card_le_card hcov).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _)) _))
      by_cases hgr_s : IsGreedy G I_s I
      · by_cases hgr_t : IsGreedy G I_t I
        · let S := I_s ∪ I_t ∪ I
          obtain ⟨J₀, hJ₀I, hJ₀c⟩ := exists_subset_card_eq (card_le_of_isClean hClean_s)
          have hrs := reach_subset_of_isGreedy (S := (S : Set V)) hgr_s
            (coe_subset.mpr (subset_union_left.trans subset_union_left))
            (coe_subset.mpr subset_union_right) hJ₀I hJ₀c
          have hrt := reach_subset_of_isGreedy (S := (S : Set V)) hgr_t
            (coe_subset.mpr (subset_union_right.trans subset_union_left))
            (coe_subset.mpr subset_union_right) hJ₀I (hJ₀c.trans (hIscard.trans hItcard.symm))
          have hrS := hrs.trans hrt.symm
          have hSc : S.card ≤ 4 * k := by
            have h1 := card_union_le (I_s ∪ I_t) I
            have h2 := card_union_le I_s I_t
            dsimp only [S]; omega
          exact ⟨S, isInducedKernel_iff.mpr
            ⟨subset_union_left.trans subset_union_left,
             subset_union_right.trans subset_union_left,
             ⟨fun _ ↦ hrS, TokenJumpReachableWithin.tokenJumpReachable⟩⟩,
            hSc.trans (Nat.mul_le_mul_right k (by omega))⟩
        · -- Swap `(I_s, I_t)` so the non-greedy side is first
          have hX_sw : X = keyVertices I_t I_s := keyVertices_comm I_s I_t
          obtain ⟨Blue, Red, hvalid, hRed_pair, hB_priv, hR_priv⟩ :=
            exists_minimal_reductionColoring G (keyVertices I_t I_s) I_t
          let S' := planarReducedSet G (keyVertices I_t I_s) I_t I Blue Red
          have hker_ts : IsInducedKernel G I_t I_s S' :=
            isInducedKernel_planarReducedSet hG rfl hIt hIs (hItcard.trans hIscard.symm)
              (hX_sw ▸ hIC2) (hX_sw ▸ hClean_t) (hX_sw ▸ hClean_s) hvalid hRed_pair
          have hC2_bd := card_planarReducedSet_inter_classC2_le hG hItcard hIscard
            (hX_sw ▸ hIC2) hIcard (hX_sw ▸ hnot_t hgr_t) hvalid hB_priv hR_priv
          have hC2_bd' : (S' ∩ classC2 G X).card ≤ 25 * k := by
            dsimp only [S']; rwa [hX_sw]
          refine ⟨S', hker_ts.symm, ?_⟩
          calc S'.card
              ≤ X.card + (classC1 G X).card + (S' ∩ classC2 G X).card + (classC3 G X).card :=
                hpart_of S'
            _ ≤ 2 * k + c * k + 25 * k + 8 * k :=
                Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hX_le hC1.le) hC2_bd') hC3_le
            _ = (35 + c) * k := by ring
      · obtain ⟨Blue, Red, hvalid, hRed_pair, hB_priv, hR_priv⟩ :=
          exists_minimal_reductionColoring G X I_s
        let S' := planarReducedSet G X I_s I Blue Red
        have hker : IsInducedKernel G I_s I_t S' :=
          isInducedKernel_planarReducedSet hG rfl hIs hIt (hIscard.trans hItcard.symm)
            hIC2 hClean_s hClean_t hvalid hRed_pair
        have hC2_bd : (S' ∩ classC2 G X).card ≤ 25 * k :=
          card_planarReducedSet_inter_classC2_le hG hIscard hItcard
            hIC2 hIcard (hnot_s hgr_s) hvalid hB_priv hR_priv
        refine ⟨S', hker, ?_⟩
        calc S'.card
            ≤ X.card + (classC1 G X).card + (S' ∩ classC2 G X).card + (classC3 G X).card :=
              hpart_of S'
          _ ≤ 2 * k + c * k + 25 * k + 8 * k :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hX_le hC1.le) hC2_bd) hC3_le
          _ = (35 + c) * k := by ring

/-- **Theorem `\label{mainplanarthm}` (sharp `39k` planar kernel)**: for every finite topologically
planar $4$-colorable graph `G` and every pair of $k$-element independent sets `I_s, I_t`, there
exists an equivalent induced-subgraph kernel `S ⊆ V(G)` (`IsInducedKernel G I_s I_t S`) of
cardinality at most `39 * k`. -/
theorem main_planar_thm [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (h4col : G.Colorable 4)
    {I_s I_t : Finset V} {k : ℕ}
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIscard : I_s.card = k) (hItcard : I_t.card = k) :
    ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ 39 * k :=
  exists_planar_kernel_of_colorable hG (c := 4) (by decide) h4col
    hIs hIt hIscard hItcard

/-- **Theorem `\label{mainplanarthm}` (dichotomy form)**: for every finite topologically planar
$4$-colorable graph `G`, either `I_s` and `I_t` are token-jump reachable in `G`, or there exists an
equivalent induced-subgraph kernel `S` of cardinality at most `39 * k`. -/
theorem main_planar_thm_dichotomy [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    (h4col : G.Colorable 4)
    {I_s I_t : Finset V} {k : ℕ}
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIscard : I_s.card = k) (hItcard : I_t.card = k) :
    TokenJumpReachable G I_s I_t ∨
      ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ 39 * k :=
  Or.inr (main_planar_thm hG h4col hIs hIt hIscard hItcard)

/-- **Theorem `\label{mainplanarthm}` (`40k` planar kernel under standard Lean axioms)**: replacing
the Four Color Theorem with Thomassen's $5$-colorability theorem (`hG.colorable_five`) yields an
equivalent induced-subgraph kernel of cardinality at most `40 * k` using **only** standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem main_planar_thm_40k [Finite V] {G : SimpleGraph V} (hG : G.IsTopologicallyPlanar)
    {I_s I_t : Finset V} {k : ℕ}
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIscard : I_s.card = k) (hItcard : I_t.card = k) :
    ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ 40 * k :=
  exists_planar_kernel_of_colorable hG (c := 5) (by decide) hG.colorable_five
    hIs hIt hIscard hItcard

end MainPlanarTheorem

/-! ### 4. Joint Non-Vacuity Witness on a Non-Degenerate Planar Graph -/

section NonVacuity

private def witnessPlanarGraph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private instance instDecidableRelWitnessPlanarGraph : DecidableRel witnessPlanarGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)))

private lemma witnessPlanarGraph_isTopologicallyPlanar :
    witnessPlanarGraph.IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff_isWagnerPlanar, isWagnerPlanar_iff]
  refine ⟨fun hK5 ↦ ?_, fun hK33 ↦ ?_⟩
  · obtain ⟨B, hmod⟩ := (isMinor_iff _ _).mp hK5
    obtain ⟨hne_B, _, hdisj, hadj⟩ := (isMinorModel_iff _ _ B).mp hmod
    choose f hf using fun i : Fin 5 ↦ (hne_B i : ∃ x, x ∈ B i)
    have hfinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (hne : i ≠ j)) (hf i) (hij ▸ hf j)
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    have hB_eq : ∀ i : Fin 5, ∀ x ∈ B i, x = f i := fun i x hx ↦ by
      obtain ⟨j, rfl⟩ := hfsurj x
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (show j ≠ i from fun e ↦ hne (congrArg f e))) (hf j) hx
    have hG_adj : ∀ i j : Fin 5, i ≠ j → witnessPlanarGraph.Adj (f i) (f j) := fun i j hne ↦ by
      obtain ⟨u, hu, v, hv, huv⟩ := hadj (hne : (completeGraph (Fin 5)).Adj i j)
      rwa [hB_eq i u hu, hB_eq j v hv] at huv
    have h01 := hG_adj 0 1 (by decide)
    have h02 := hG_adj 0 2 (by decide)
    have h12 := hG_adj 1 2 (by decide)
    dsimp [witnessPlanarGraph] at h01 h02 h12
    omega
  · obtain ⟨B, hmod⟩ := (isMinor_iff _ _).mp hK33
    obtain ⟨hne_B, _, hdisj, _⟩ := (isMinorModel_iff _ _ B).mp hmod
    choose f hf using fun i : Fin 3 ⊕ Fin 3 ↦ (hne_B i : ∃ x, x ∈ B i)
    have hfinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (hne : i ≠ j)) (hf i) (hij ▸ hf j)
    have hcard := Fintype.card_le_of_injective f hfinj
    simp at hcard

/-- Non-degenerate joint-hypothesis witness on a $5$-vertex planar graph ($P_3 \sqcup 2 K_1$) with
$k = 2$, $I_s = \{0, 1\} \neq \{2, 3\} = I_t$, nonempty locked $2$-class $\mathcal{C}_{\{0,1\}} =
\{4\}$, verified token-jump reachability, and kernel extraction via `main_planar_thm_40k`. -/
theorem nonvacuity_main_planar_thm :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (I_s I_t S : Finset (Fin 5)),
      G.IsTopologicallyPlanar ∧
      G.IsIndepSet (I_s : Set (Fin 5)) ∧ G.IsIndepSet (I_t : Set (Fin 5)) ∧
      I_s.card = 2 ∧ I_t.card = 2 ∧ I_s ≠ I_t ∧
      (badTwoClassKeys G (keyVertices I_s I_t) I_s).Nonempty ∧
      TokenJumpReachable G I_s I_t ∧
      IsInducedKernel G I_s I_t S ∧ S.card ≤ 40 * 2 := by
  let G := witnessPlanarGraph
  let I_s : Finset (Fin 5) := {0, 1}
  let I_t : Finset (Fin 5) := {2, 3}
  have hG := witnessPlanarGraph_isTopologicallyPlanar
  have hIs : G.IsIndepSet (I_s : Set (Fin 5)) := by
    intro u hu v hv _ hadj
    simp only [I_s, mem_coe, mem_insert, mem_singleton] at hu hv
    dsimp [G, witnessPlanarGraph] at hadj; omega
  have hIt : G.IsIndepSet (I_t : Set (Fin 5)) := by
    intro u hu v hv _ hadj
    simp only [I_t, mem_coe, mem_insert, mem_singleton] at hu hv
    dsimp [G, witnessPlanarGraph] at hadj; omega
  have hIm : G.IsIndepSet (({2, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro u hu v hv _ hadj
    simp only [mem_coe, mem_insert, mem_singleton] at hu hv
    dsimp [G, witnessPlanarGraph] at hadj; omega
  have hbad : ({0, 1} : Finset (Fin 5)) ∈ badTwoClassKeys G (keyVertices I_s I_t) I_s := by
    rw [mem_badTwoClassKeys_iff, keyVertices_def]
    refine ⟨subset_union_left, by decide,
      ⟨4, mem_projClass_iff.mpr ⟨by decide, ?_⟩⟩, Subset.rfl⟩
    ext x
    simp only [mem_xNbr_iff, I_s, I_t, mem_union, mem_insert, mem_singleton]
    dsimp [G, witnessPlanarGraph]; omega
  have hr1 : TokenJumpAdj G I_s {2, 1} := by
    have heq : insert (2 : Fin 5) (I_s.erase 0) = {2, 1} := by decide
    rw [← heq]
    exact TokenJumpAdj.of_insert_erase hIs (heq ▸ hIm) (by decide) (by decide)
  have hr2 : TokenJumpAdj G {2, 1} I_t := by
    have heq : insert (3 : Fin 5) (({2, 1} : Finset (Fin 5)).erase 1) = I_t := by decide
    rw [← heq]
    exact TokenJumpAdj.of_insert_erase hIm (heq ▸ hIt) (by decide) (by decide)
  obtain ⟨S, hker, hcard⟩ := main_planar_thm_40k hG hIs hIt (k := 2) (by decide) (by decide)
  exact ⟨G, instDecidableRelWitnessPlanarGraph, I_s, I_t, S, hG, hIs, hIt,
    by decide, by decide, by decide,
    ⟨{0, 1}, hbad⟩, (TokenJumpReachable.single hr1).trans (.single hr2), hker, hcard⟩

end NonVacuity

end Papers.arxiv_2506_03319
