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

public import Papers.arxiv_2501_04342.BadEdges

import Mathlib.Order.Zorn
import Mathlib.Tactic.TautoSet

/-!
# Maximal Transfinite Path Sequences

This module formalizes the transfinite path sequence construction and ordinal length bound
(Section 4.4, Claim 4.11 `\label{clm: xi smallal kappa}`) of Attila Joó, *Hindrance from a wasteful
common independent set* (`arXiv:2501.04342v3`):

* **Valid transfinite path sequences**: `ValidPathSeq`, initial-segment extension order
  `ValidPathSeq.Extends`, Zorn existence of a maximal valid path sequence
  (`exists_maximal_validPathSeq`), and single-step ordinal extension (`ValidPathSeq.snoc`).
* **Ordinal length bound**: any valid path sequence has
  length strictly smaller than `κ` (`card_validPathSeq_lt`).

## Main declarations

* `Papers.arxiv_2501_04342.ValidPathSeq`
* `Papers.arxiv_2501_04342.exists_maximal_validPathSeq`
* `Papers.arxiv_2501_04342.ValidPathSeq.snoc`
* `Papers.arxiv_2501_04342.card_validPathSeq_lt`

## Source correspondence

* `quasi_hindrance.tex`:
  * Section 4.4 (`Construction of a hindrance`, properties (1)–(4)): `ValidPathSeq`,
    `exists_maximal_validPathSeq`, `ValidPathSeq.snoc`.
  * Claim 4.11: `card_validPathSeq_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open Cardinal Ordinal Order Set
open scoped Matroid

universe u

namespace Papers.arxiv_2501_04342

section ValidPathSequence

variable {α : Type u}

/-- A transfinite sequence `seq : Set.Iio len → List α` of shortcut-free `b`-paths terminating in
`M.E \ B_M` whose terminal vertices extend `B_M \ A` independently in `M`, avoiding `A`, earlier
escorting circuits, and earlier terminal fundamental circuits, with `M`-arc tails spanned by
`(B_M \ A) ∪ {ter(P_β) | β < α}`. -/
structure ValidPathSeq (M N : Matroid α) (B_M B_N A : Set α) : Type (u + 1) where
  /-- Length ordinal `ξ` of the transfinite sequence. -/
  len : Ordinal.{u}
  /-- Family of paths indexed by `α < ξ`. -/
  seq : Set.Iio len → List α
  /-- Each `P_α` is a `b`-path. -/
  isBPath : ∀ i : Set.Iio len, IsBPath M N B_M B_N (seq i)
  /-- Each `P_α` has no shortcuts in `D_{(M,N)}(B_M, B_N)`. -/
  shortcutFree : ∀ i : Set.Iio len, ShortcutFree (pairDigraph M N B_M B_N) (seq i)
  /-- Each `P_α` terminates in `M.E \ B_M`. -/
  last_mem_sdiff : ∀ i : Set.Iio len, (seq i).getLast (isBPath i).nonempty ∈ M.E \ B_M
  /-- `(B_M \ A) ∪ {ter(P_α) | α < ξ}` is independent in `M`. -/
  indep_union_ter :
    M.Indep ((B_M \ A) ∪ Set.range fun i : Set.Iio len ↦ (seq i).getLast (isBPath i).nonempty)
  /-- Each `P_α` is disjoint from `A`. -/
  disjoint_bad : ∀ i : Set.Iio len, Disjoint (listVertices (seq i)) A
  /-- Each `P_α` avoids all escorting circuits of earlier paths `P_β` (`β < α`). -/
  disjoint_escort : ∀ (j i : Set.Iio len), j.1 < i.1 →
    Disjoint (listVertices (seq i)) (pathEscortUnion M N B_M B_N (seq j))
  /-- Each `P_α` avoids the fundamental circuit `C_M(ter(P_β), B_M)` for every `β < α`. -/
  disjoint_fundCircuit : ∀ (j i : Set.Iio len), j.1 < i.1 →
    Disjoint (listVertices (seq i)) (M.fundCircuit ((seq j).getLast (isBPath j).nonempty) B_M)
  /-- Every `D_M(B_M)`-arc tail in `P_α` is `M`-spanned by `(B_M \ A) ∪ {ter(P_β) | β < α}`. -/
  tail_mem_closure : ∀ (i : Set.Iio len) (a : α × α),
    a ∈ listArcs (seq i) ∩ auxDigraph M B_M →
      a.1 ∈ M.closure ((B_M \ A) ∪
        {e | ∃ (j : Set.Iio len), j.1 < i.1 ∧ (seq j).getLast (isBPath j).nonempty = e})

/-- Terminal vertex of the `i`-th path in a `ValidPathSeq`. -/
def ValidPathSeq.ter {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) (i : Set.Iio Ps.len) : α :=
  (Ps.seq i).getLast (Ps.isBPath i).nonempty

lemma ValidPathSeq.ter_def {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) (i : Set.Iio Ps.len) :
    Ps.ter i = (Ps.seq i).getLast (Ps.isBPath i).nonempty := rfl

lemma ValidPathSeq.ter_mem_listVertices {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) (i : Set.Iio Ps.len) :
    Ps.ter i ∈ listVertices (Ps.seq i) :=
  mem_listVertices_iff.mpr (List.getLast_mem (Ps.isBPath i).nonempty)

lemma ValidPathSeq.ter_injective {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) : Function.Injective Ps.ter := by
  intro i j heq; by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hlt | hgt
  · exact (Ps.disjoint_fundCircuit i j hlt).notMem_of_mem_left
      (Ps.ter_mem_listVertices j) (heq ▸ M.mem_fundCircuit (Ps.ter i) B_M)
  · exact (Ps.disjoint_fundCircuit j i hgt).notMem_of_mem_left
      (Ps.ter_mem_listVertices i) (heq.symm ▸ M.mem_fundCircuit (Ps.ter j) B_M)

lemma ValidPathSeq.pairwiseDisjoint_listVertices {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) :
    (univ : Set (Set.Iio Ps.len)).PairwiseDisjoint (fun i ↦ listVertices (Ps.seq i)) := by
  intro i _ j _ hne
  suffices hlt : ∀ {a b : Set.Iio Ps.len}, a.1 < b.1 →
      Disjoint (listVertices (Ps.seq a)) (listVertices (Ps.seq b)) from
    (lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h))).elim hlt (fun h ↦ (hlt h).symm)
  intro a b hab
  cases hseq : Ps.seq a with
  | nil => exact ((Ps.isBPath a).nonempty hseq).elim
  | cons u rest =>
    cases rest with
    | nil =>
      rw [listVertices_singleton, disjoint_singleton_left]
      have hter : Ps.ter a = u := by simp [ValidPathSeq.ter, hseq]
      exact fun hu ↦ (Ps.disjoint_fundCircuit a b hab).notMem_of_mem_left hu
        (hter ▸ M.mem_fundCircuit (Ps.ter a) B_M)
    | cons v vs =>
      have harc : (u, v) ∈ listArcs (Ps.seq a) := by
        rw [hseq, mem_listArcs_iff]; exact List.mem_cons_self ..
      have hu_esc : u ∈ pathEscortUnion M N B_M B_N (Ps.seq a) :=
        mem_pathEscortUnion_iff.mpr ⟨(u, v), harc,
          (endpoints_mem_arcEscortUnion ((Ps.isBPath a).isDirPath.arc_mem harc)).1⟩
      refine Set.disjoint_left.mpr fun x hx hb ↦ ?_
      rw [mem_listVertices_iff, List.mem_cons] at hx
      rcases hx with rfl | hx_tail
      · exact (Ps.disjoint_escort a b hab).notMem_of_mem_left hb hu_esc
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx_tail
        have hk' : k + 1 < (Ps.seq a).length := by simp [hseq] at hk ⊢; omega
        have harc_k : ((Ps.seq a)[k], (Ps.seq a)[k + 1]) ∈ listArcs (Ps.seq a) :=
          mem_listArcs_iff_exists_index.mpr ⟨k, hk', rfl⟩
        have hxk_eq : (Ps.seq a)[k + 1] = (v :: vs)[k] := by simp [hseq]
        have hxk_esc : (v :: vs)[k] ∈ pathEscortUnion M N B_M B_N (Ps.seq a) :=
          hxk_eq ▸ mem_pathEscortUnion_iff.mpr ⟨_, harc_k,
            (endpoints_mem_arcEscortUnion ((Ps.isBPath a).isDirPath.arc_mem harc_k)).2⟩
        exact (Ps.disjoint_escort a b hab).notMem_of_mem_left hb hxk_esc

lemma ValidPathSeq.len_lt_ord_succ {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) :
    Ps.len < (Order.succ #α).ord := by
  rw [Cardinal.lt_ord, ← Cardinal.lift_lt.{u, u + 1}, ← Ordinal.cardinalMk_Iio]
  have h1 := mk_le_of_injective (f := fun i : Set.Iio Ps.len ↦ ULift.up.{u + 1} (Ps.ter i))
    (ULift.up_injective.comp Ps.ter_injective)
  rw [Cardinal.mk_uLift] at h1
  exact h1.trans_lt (Cardinal.lift_lt.mpr (Order.lt_succ #α))

/-- Initial-segment extension order on `ValidPathSeq`. -/
def ValidPathSeq.Extends {M N : Matroid α} {B_M B_N A : Set α}
    (Ps₁ Ps₂ : ValidPathSeq M N B_M B_N A) : Prop :=
  ∃ h : Ps₁.len ≤ Ps₂.len, ∀ i : Set.Iio Ps₁.len, Ps₂.seq ⟨i.1, i.2.trans_le h⟩ = Ps₁.seq i

/-- Empty `ValidPathSeq` of length `0`. -/
def ValidPathSeq.empty {M N : Matroid α} {B_M A : Set α} (hBM_sdiff : M.Indep (B_M \ A))
    (B_N : Set α) : ValidPathSeq M N B_M B_N A where
  len := 0
  seq i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
  isBPath i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
  shortcutFree i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
  last_mem_sdiff i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
  indep_union_ter := by
    have hem : (Set.range fun i : Set.Iio (0 : Ordinal.{u}) ↦
        (False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2)) : List α).getLast
          (False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2)))) = ∅ := by
      ext x; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
      intro i; exact False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
    rw [hem, union_empty]; exact hBM_sdiff
  disjoint_bad i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
  disjoint_escort _ i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
  disjoint_fundCircuit _ i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))
  tail_mem_closure i := False.elim (not_lt_bot (show i.1 < (⊥ : Ordinal.{u}) from i.2))

private lemma validPathSeq_ext_eq {M N : Matroid α} {B_M B_N A : Set α}
    {Ps₁ Ps₂ : ValidPathSeq M N B_M B_N A} (h₁ : Ps₁.Extends Ps₂) (h₂ : Ps₂.Extends Ps₁) :
    Ps₁ = Ps₂ := by
  obtain ⟨hle₁, hseq₁⟩ := h₁; obtain ⟨hle₂, _⟩ := h₂
  have hlen : Ps₁.len = Ps₂.len := le_antisymm hle₁ hle₂
  cases Ps₁ with | mk l₁ s₁ _ _ _ _ _ _ _ _ =>
  cases Ps₂ with | mk l₂ s₂ _ _ _ _ _ _ _ _ =>
  dsimp at hlen; subst hlen
  have hs : s₁ = s₂ := funext fun i ↦ (hseq₁ i).symm
  subst hs; rfl

/-- Zorn's Lemma produces a maximal `ValidPathSeq` with respect to initial-segment extension. -/
theorem exists_maximal_validPathSeq {M N : Matroid α} [M.Finitary] {B_M A : Set α}
    (hBM_sdiff : M.Indep (B_M \ A)) (B_N : Set α) :
    ∃ Ps : ValidPathSeq M N B_M B_N A,
      ∀ Ps' : ValidPathSeq M N B_M B_N A, Ps.Extends Ps' → Ps' = Ps := by
  classical
  let instPO : PartialOrder (ValidPathSeq M N B_M B_N A) :=
    { le := ValidPathSeq.Extends
      le_refl := fun Ps ↦ ⟨le_rfl, fun _ ↦ rfl⟩
      le_trans := fun _ _ _ ⟨h₁, hs₁⟩ ⟨h₂, hs₂⟩ ↦
        ⟨h₁.trans h₂, fun i ↦ (hs₂ ⟨i.1, i.2.trans_le h₁⟩).trans (hs₁ i)⟩
      le_antisymm := fun _ _ h₁ h₂ ↦ validPathSeq_ext_eq h₁ h₂ }
  obtain ⟨Ps, hmax⟩ :=
    @zorn_le_nonempty _ instPO.toPreorder ⟨ValidPathSeq.empty hBM_sdiff B_N⟩
      fun c hc_chain hc_ne ↦ by
      have hbdd : BddAbove (ValidPathSeq.len '' c) :=
        ⟨(Order.succ #α).ord, by rintro _ ⟨s, _, rfl⟩; exact s.len_lt_ord_succ.le⟩
      let ξ : Ordinal.{u} := sSup (ValidPathSeq.len '' c)
      have hex_witness : ∀ o < ξ, ∃ s ∈ c, o < s.len := fun o ho ↦ by
        obtain ⟨_, ⟨s, hsc, rfl⟩, hos⟩ :=
          (lt_csSup_iff hbdd ⟨hc_ne.some.len, mem_image_of_mem _ hc_ne.some_mem⟩).mp ho
        exact ⟨s, hsc, hos⟩
      choose wit hwit_mem hwit_lt using hex_witness
      have hwit_agree : ∀ {s₁ s₂ : ValidPathSeq M N B_M B_N A} (hs₁ : s₁ ∈ c) (hs₂ : s₂ ∈ c)
          {o : Ordinal.{u}} (ho₁ : o < s₁.len) (ho₂ : o < s₂.len),
          s₁.seq ⟨o, ho₁⟩ = s₂.seq ⟨o, ho₂⟩ := by
        intro s₁ s₂ hs₁ hs₂ o ho₁ ho₂
        by_cases heq : s₁ = s₂
        · subst heq; rfl
        · rcases hc_chain hs₁ hs₂ heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact (h ⟨o, ho₁⟩).symm
          · exact h ⟨o, ho₂⟩
      let seq : Set.Iio ξ → List α := fun i ↦ (wit i.1 i.2).seq ⟨i.1, hwit_lt i.1 i.2⟩
      have hseq_eq : ∀ {s : ValidPathSeq M N B_M B_N A} (hs : s ∈ c) {o : Ordinal.{u}}
          (ho_ξ : o < ξ) (ho_s : o < s.len), seq ⟨o, ho_ξ⟩ = s.seq ⟨o, ho_s⟩ :=
        fun {_s} hs {o} ho_ξ ho_s ↦ hwit_agree (hwit_mem o ho_ξ) hs (hwit_lt o ho_ξ) ho_s
      have hBPath : ∀ i : Set.Iio ξ, IsBPath M N B_M B_N (seq i) := fun i ↦
        (wit i.1 i.2).isBPath ⟨i.1, hwit_lt i.1 i.2⟩
      have hsf : ∀ i : Set.Iio ξ, ShortcutFree (pairDigraph M N B_M B_N) (seq i) := fun i ↦
        (wit i.1 i.2).shortcutFree ⟨i.1, hwit_lt i.1 i.2⟩
      have hlast : ∀ i : Set.Iio ξ, (seq i).getLast (hBPath i).nonempty ∈ M.E \ B_M := fun i ↦
        (wit i.1 i.2).last_mem_sdiff ⟨i.1, hwit_lt i.1 i.2⟩
      have hind : M.Indep ((B_M \ A) ∪
          Set.range fun i : Set.Iio ξ ↦ (seq i).getLast (hBPath i).nonempty) := by
        rw [M.indep_iff_forall_finite_subset_indep]
        intro F hFsub hFfin
        let T : Set α := F \ (B_M \ A)
        have hT_sub : T ⊆ Set.range fun i : Set.Iio ξ ↦ (seq i).getLast (hBPath i).nonempty :=
          fun x hx ↦ (hFsub hx.1).resolve_left hx.2
        choose idxOf hidxOf using fun x : T ↦ mem_range.mp (hT_sub x.2)
        let S_wit : Set (ValidPathSeq M N B_M B_N A) :=
          Set.range fun x : T ↦ wit (idxOf x).1 (idxOf x).2
        have hS_wit_sub : S_wit ⊆ c := by rintro _ ⟨x, rfl⟩; exact hwit_mem _ (idxOf x).2
        have _ : Finite T := hFfin.sdiff.to_subtype
        have hS_wit_fin : S_wit.Finite := Set.finite_range _
        have hex_top : ∀ S : Set (ValidPathSeq M N B_M B_N A), S.Finite → S ⊆ c →
            ∃ s_top ∈ c, ∀ s ∈ S, s ≤ s_top := by
          intro S hSfin; induction S, hSfin using Set.Finite.induction_on with
          | empty => intro _; exact ⟨hc_ne.some, hc_ne.some_mem, fun _ h ↦ False.elim h⟩
          | @insert a S' _ _ ih =>
            intro hSub
            obtain ⟨s₁, hs₁c, hs₁max⟩ := ih ((subset_insert a S').trans hSub)
            have hac : a ∈ c := hSub (mem_insert a S')
            by_cases heq : a = s₁
            · refine ⟨s₁, hs₁c, fun s hs ↦ ?_⟩
              rcases mem_insert_iff.mp hs with rfl | hs'
              · exact heq ▸ le_rfl
              · exact hs₁max s hs'
            · rcases hc_chain hac hs₁c heq with hle | hge
              · refine ⟨s₁, hs₁c, fun s hs ↦ ?_⟩
                rcases mem_insert_iff.mp hs with rfl | hs'
                · exact hle
                · exact hs₁max s hs'
              · refine ⟨a, hac, fun s hs ↦ ?_⟩
                rcases mem_insert_iff.mp hs with rfl | hs'
                · exact le_rfl
                · exact (hs₁max s hs').trans hge
        obtain ⟨s_top, hs_top_c, hs_top_max⟩ := hex_top S_wit hS_wit_fin hS_wit_sub
        refine s_top.indep_union_ter.subset fun x hxF ↦ ?_
        by_cases hxBA : x ∈ B_M \ A
        · exact Or.inl hxBA
        · refine Or.inr ?_; let xt : T := ⟨x, hxF, hxBA⟩
          have hwit_le : wit (idxOf xt).1 (idxOf xt).2 ≤ s_top := hs_top_max _ ⟨xt, rfl⟩
          have hlt_top : (idxOf xt).1 < s_top.len := (hwit_lt _ (idxOf xt).2).trans_le hwit_le.1
          refine ⟨⟨(idxOf xt).1, hlt_top⟩, ?_⟩
          have heq_list : s_top.seq ⟨(idxOf xt).1, hlt_top⟩ = seq (idxOf xt) :=
            (hseq_eq hs_top_c (idxOf xt).2 hlt_top).symm
          have h1 := hidxOf xt
          have h2 : (s_top.seq ⟨(idxOf xt).1, hlt_top⟩).getLast (s_top.isBPath _).nonempty =
              (seq (idxOf xt)).getLast (hBPath (idxOf xt)).nonempty := by
            simp only [heq_list]
          exact h2.trans h1
      have hdj_bad : ∀ i : Set.Iio ξ, Disjoint (listVertices (seq i)) A := fun i ↦
        (wit i.1 i.2).disjoint_bad ⟨i.1, hwit_lt i.1 i.2⟩
      have hdj_esc : ∀ (j i : Set.Iio ξ), j.1 < i.1 →
          Disjoint (listVertices (seq i)) (pathEscortUnion M N B_M B_N (seq j)) := by
        intro j i hji
        let s := wit i.1 i.2
        have hji' : j.1 < s.len := hji.trans (hwit_lt i.1 i.2)
        rw [hseq_eq (hwit_mem i.1 i.2) j.2 hji']
        exact s.disjoint_escort ⟨j.1, hji'⟩ ⟨i.1, hwit_lt i.1 i.2⟩ hji
      have hdj_fc : ∀ (j i : Set.Iio ξ), j.1 < i.1 →
          Disjoint (listVertices (seq i))
            (M.fundCircuit ((seq j).getLast (hBPath j).nonempty) B_M) := by
        intro j i hji
        let s := wit i.1 i.2
        have hji' : j.1 < s.len := hji.trans (hwit_lt i.1 i.2)
        have h1 := s.disjoint_fundCircuit ⟨j.1, hji'⟩ ⟨i.1, hwit_lt i.1 i.2⟩ hji
        have heq : s.seq ⟨j.1, hji'⟩ = seq j := (hseq_eq (hwit_mem i.1 i.2) j.2 hji').symm
        simpa only [heq] using h1
      have htail : ∀ (i : Set.Iio ξ) (a : α × α),
          a ∈ listArcs (seq i) ∩ auxDigraph M B_M →
            a.1 ∈ M.closure ((B_M \ A) ∪
              {e | ∃ (j : Set.Iio ξ), j.1 < i.1 ∧ (seq j).getLast (hBPath j).nonempty = e}) := by
        intro i a ha
        let s := wit i.1 i.2
        have h1 := s.tail_mem_closure ⟨i.1, hwit_lt i.1 i.2⟩ a ha
        refine M.closure_subset_closure (union_subset_union_right _ ?_) h1
        rintro e ⟨j, hji, rfl⟩
        have hjξ : j.1 < ξ := hji.trans i.2
        refine ⟨⟨j.1, hjξ⟩, hji, ?_⟩
        have heq : s.seq j = seq ⟨j.1, hjξ⟩ := (hseq_eq (hwit_mem i.1 i.2) hjξ j.2).symm
        simp only [heq]
      let Ps_top : ValidPathSeq M N B_M B_N A :=
        ⟨ξ, seq, hBPath, hsf, hlast, hind, hdj_bad, hdj_esc, hdj_fc, htail⟩
      exact ⟨Ps_top, fun s hsc ↦ ⟨le_csSup hbdd (mem_image_of_mem _ hsc),
        fun i ↦ hseq_eq hsc (i.2.trans_le (le_csSup hbdd (mem_image_of_mem _ hsc))) i.2⟩⟩
  exact ⟨Ps, fun Ps' hle ↦ validPathSeq_ext_eq (hmax hle) hle⟩

/-- Sequence obtained by appending `P_new` at ordinal index `len`. -/
noncomputable def snocSeq {α : Type u} (len : Ordinal.{u}) (seq : Set.Iio len → List α)
    (P_new : List α) (i : Set.Iio (len + 1)) : List α :=
  if hi : i.1 < len then seq ⟨i.1, hi⟩ else P_new

/-- Append one more valid path `P_new` at index `Ps.len`, producing a strict extension of `Ps`. -/
noncomputable def ValidPathSeq.snoc {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) (P_new : List α)
    (hBP : IsBPath M N B_M B_N P_new)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P_new)
    (hlast : P_new.getLast hBP.nonempty ∈ M.E \ B_M)
    (hind : M.Indep (insert (P_new.getLast hBP.nonempty) ((B_M \ A) ∪ Set.range Ps.ter)))
    (hdj_bad : Disjoint (listVertices P_new) A)
    (hdj_esc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (pathEscortUnion M N B_M B_N (Ps.seq j)))
    (hdj_fc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (M.fundCircuit (Ps.ter j) B_M))
    (htail : ∀ a ∈ listArcs P_new ∩ auxDigraph M B_M,
      a.1 ∈ M.closure ((B_M \ A) ∪ Set.range Ps.ter)) :
    ValidPathSeq M N B_M B_N A where
  len := Ps.len + 1
  seq := snocSeq Ps.len Ps.seq P_new
  isBPath i := by
    dsimp only [snocSeq]; split_ifs with hi; exacts [Ps.isBPath ⟨i.1, hi⟩, hBP]
  shortcutFree i := by
    dsimp only [snocSeq]; split_ifs with hi; exacts [Ps.shortcutFree ⟨i.1, hi⟩, hsf]
  last_mem_sdiff i := by
    simp only [snocSeq]; split_ifs with hi; exacts [Ps.last_mem_sdiff ⟨i.1, hi⟩, hlast]
  indep_union_ter := by
    refine hind.subset fun x hx ↦ ?_
    rcases hx with hxBA | ⟨i, rfl⟩
    · exact Or.inr (Or.inl hxBA)
    · simp only [snocSeq]; split_ifs with hi
      · exact Or.inr (Or.inr ⟨⟨i.1, hi⟩, rfl⟩)
      · exact Or.inl rfl
  disjoint_bad i := by
    dsimp only [snocSeq]; split_ifs with hi; exacts [Ps.disjoint_bad ⟨i.1, hi⟩, hdj_bad]
  disjoint_escort j i hji := by
    have hj : j.1 < Ps.len :=
      lt_of_lt_of_le hji (Order.lt_add_one_iff.mp (show i.1 < Ps.len + 1 from i.2))
    simp only [snocSeq, hj, ↓reduceDIte]; split_ifs with hi
    · exact Ps.disjoint_escort ⟨j.1, hj⟩ ⟨i.1, hi⟩ hji
    · exact hdj_esc ⟨j.1, hj⟩
  disjoint_fundCircuit j i hji := by
    have hj : j.1 < Ps.len :=
      lt_of_lt_of_le hji (Order.lt_add_one_iff.mp (show i.1 < Ps.len + 1 from i.2))
    simp only [snocSeq, hj, ↓reduceDIte]; split_ifs with hi
    · exact Ps.disjoint_fundCircuit ⟨j.1, hj⟩ ⟨i.1, hi⟩ hji
    · exact hdj_fc ⟨j.1, hj⟩
  tail_mem_closure i a ha := by
    simp only [snocSeq] at ha ⊢; split_ifs at ha ⊢ with hi
    · refine M.closure_subset_closure (union_subset_union_right _ ?_)
        (Ps.tail_mem_closure ⟨i.1, hi⟩ a ha)
      rintro e ⟨j, hji, rfl⟩
      have hj : j.1 < Ps.len := j.2
      have hj' : j.1 < Ps.len + 1 := hj.trans (Order.lt_succ Ps.len)
      refine ⟨⟨j.1, hj'⟩, hji, ?_⟩
      simp only [hj, ↓reduceDIte]
    · refine M.closure_subset_closure (union_subset_union_right _ ?_) (htail a ha)
      rintro e ⟨j, rfl⟩
      have hj : j.1 < Ps.len := j.2
      have hj' : j.1 < Ps.len + 1 := hj.trans (Order.lt_succ Ps.len)
      have hi_eq : i.1 = Ps.len :=
        le_antisymm (Order.lt_add_one_iff.mp (show i.1 < Ps.len + 1 from i.2)) (not_lt.mp hi)
      refine ⟨⟨j.1, hj'⟩, ?_, ?_⟩
      · change j.1 < i.1; rw [hi_eq]; exact hj
      · simp only [hj, ↓reduceDIte]; rfl

lemma ValidPathSeq.snoc_len {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) (P_new : List α)
    (hBP : IsBPath M N B_M B_N P_new)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P_new)
    (hlast : P_new.getLast hBP.nonempty ∈ M.E \ B_M)
    (hind : M.Indep (insert (P_new.getLast hBP.nonempty) ((B_M \ A) ∪ Set.range Ps.ter)))
    (hdj_bad : Disjoint (listVertices P_new) A)
    (hdj_esc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (pathEscortUnion M N B_M B_N (Ps.seq j)))
    (hdj_fc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (M.fundCircuit (Ps.ter j) B_M))
    (htail : ∀ a ∈ listArcs P_new ∩ auxDigraph M B_M,
      a.1 ∈ M.closure ((B_M \ A) ∪ Set.range Ps.ter)) :
    (Ps.snoc P_new hBP hsf hlast hind hdj_bad hdj_esc hdj_fc htail).len = Ps.len + 1 := rfl

lemma ValidPathSeq.extends_snoc {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) (P_new : List α)
    (hBP : IsBPath M N B_M B_N P_new)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P_new)
    (hlast : P_new.getLast hBP.nonempty ∈ M.E \ B_M)
    (hind : M.Indep (insert (P_new.getLast hBP.nonempty) ((B_M \ A) ∪ Set.range Ps.ter)))
    (hdj_bad : Disjoint (listVertices P_new) A)
    (hdj_esc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (pathEscortUnion M N B_M B_N (Ps.seq j)))
    (hdj_fc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (M.fundCircuit (Ps.ter j) B_M))
    (htail : ∀ a ∈ listArcs P_new ∩ auxDigraph M B_M,
      a.1 ∈ M.closure ((B_M \ A) ∪ Set.range Ps.ter)) :
    Ps.Extends (Ps.snoc P_new hBP hsf hlast hind hdj_bad hdj_esc hdj_fc htail) :=
  ⟨by rw [ValidPathSeq.snoc_len]; exact (Order.lt_succ Ps.len).le, fun i ↦ by
    have hi : i.1 < Ps.len := i.2
    simp only [ValidPathSeq.snoc, snocSeq, hi, ↓reduceDIte]⟩

lemma ValidPathSeq.snoc_ne_self {M N : Matroid α} {B_M B_N A : Set α}
    (Ps : ValidPathSeq M N B_M B_N A) (P_new : List α)
    (hBP : IsBPath M N B_M B_N P_new)
    (hsf : ShortcutFree (pairDigraph M N B_M B_N) P_new)
    (hlast : P_new.getLast hBP.nonempty ∈ M.E \ B_M)
    (hind : M.Indep (insert (P_new.getLast hBP.nonempty) ((B_M \ A) ∪ Set.range Ps.ter)))
    (hdj_bad : Disjoint (listVertices P_new) A)
    (hdj_esc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (pathEscortUnion M N B_M B_N (Ps.seq j)))
    (hdj_fc : ∀ j : Set.Iio Ps.len,
      Disjoint (listVertices P_new) (M.fundCircuit (Ps.ter j) B_M))
    (htail : ∀ a ∈ listArcs P_new ∩ auxDigraph M B_M,
      a.1 ∈ M.closure ((B_M \ A) ∪ Set.range Ps.ter)) :
    Ps.snoc P_new hBP hsf hlast hind hdj_bad hdj_esc hdj_fc htail ≠ Ps := fun h ↦
  (Order.lt_succ Ps.len).ne ((congrArg ValidPathSeq.len h).symm)

end ValidPathSequence

section LengthBound

variable {α : Type u} {M N : Matroid α} {I B_M B_N : Set α} {κ : Cardinal.{u}}

private lemma card_indep_le_of_subset_closure {M' : Matroid α} [M'.Finitary] {I' G : Set α}
    (hG : G ⊆ M'.E) (hI' : M'.Indep I') (hsub : I' ⊆ M'.closure G) : #I' ≤ #G := by
  obtain ⟨B_G, hBG⟩ := M'.exists_isBasis G hG
  have hI'_cl : I' ⊆ M'.closure B_G :=
    hsub.trans (M'.closure_subset_closure_of_subset_closure hBG.subset_closure)
  have hI'_res : (M' ↾ M'.closure B_G).Indep I' :=
    Matroid.restrict_indep_iff.mpr ⟨hI', hI'_cl⟩
  have hBG_basis : M'.IsBasis B_G (M'.closure B_G) :=
    (Matroid.IsBasis.indep hBG).isBasis_of_subset_of_subset_closure
      (M'.subset_closure B_G (hBG.subset.trans hG)) Subset.rfl
  have hBG_base : (M' ↾ M'.closure B_G).IsBase B_G := hBG_basis.isBase_restrict
  exact (hI'_res.cardinalMk_le_cRank.trans_eq hBG_base.cardinalMk_eq_cRank.symm).trans
    (mk_le_mk_of_subset hBG.subset)

/-- Every `ValidPathSeq` in the regular-reduction setting has strictly fewer than `κ` paths. -/
theorem card_validPathSeq_lt [M.Finitary] [N.Finitary]
    (hBM : M.IsBase B_M) (hBN : N.IsBase B_N) (hBNI : B_M ∩ B_N ⊆ I)
    (hκ_reg : κ.IsRegular) (hκ_unc : ℵ₀ < κ)
    (hJ_lt : #(B_M \ B_N : Set α) < κ) (hBN_card : κ ≤ #(B_N \ B_M : Set α))
    (Ps : ValidPathSeq M N B_M B_N
      (badEdges M N B_M B_N (popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card))) :
    #(Set.Iio Ps.len) < Cardinal.lift.{u + 1, u} κ := by
  classical
  let L := popularityMatroid M N I B_M B_N κ hκ_reg hκ_unc hBN_card
  let A := badEdges M N B_M B_N L
  by_contra! hge
  have hge_card : κ ≤ Ps.len.card := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le] at hge; exact hge
  have hmeet_A : ∀ i : Set.Iio Ps.len, (M.fundCircuit (Ps.ter i) B_M ∩ A).Nonempty := by
    intro i; by_contra! hdj
    have hsub_BA : M.fundCircuit (Ps.ter i) B_M \ {Ps.ter i} ⊆ B_M \ A := fun x hx ↦
      ⟨(M.fundCircuit_subset_insert (Ps.ter i) B_M hx.1).resolve_left hx.2,
       fun hxA ↦ Set.notMem_empty x (hdj ▸ ⟨hx.1, hxA⟩)⟩
    have hcl : Ps.ter i ∈ M.closure (B_M \ A) :=
      M.closure_subset_closure hsub_BA
        ((hBM.fundCircuit_isCircuit (Ps.last_mem_sdiff i).1
          (Ps.last_mem_sdiff i).2).mem_closure_sdiff_singleton_of_mem
          (M.mem_fundCircuit (Ps.ter i) B_M))
    have hind_ins : M.Indep (insert (Ps.ter i) (B_M \ A)) :=
      Ps.indep_union_ter.subset (insert_subset (Or.inr ⟨i, rfl⟩) subset_union_left)
    exact ((hBM.indep.subset sdiff_subset).insert_indep_iff_of_notMem
      (fun h ↦ (Ps.last_mem_sdiff i).2 h.1)).mp hind_ins |>.2 hcl
  let G : Set α := ⋃ i : Set.Iio Ps.len, M.fundCircuit (Ps.ter i) B_M ∩ A
  have hG_lt : #G < κ := by
    by_contra! hG_ge
    have hex_i : ∀ f : G, ∃ i : Set.Iio Ps.len, f.1 ∈ M.fundCircuit (Ps.ter i) B_M ∩ A :=
      fun f ↦ mem_iUnion.mp f.2
    choose iof hiof using hex_i
    let terOf : G → α := fun f ↦ Ps.ter (iof f)
    let T_ter : Set α := Set.range terOf
    have hT_ge : κ ≤ #T_ter := by
      by_contra! hT_lt
      have hcov : (univ : Set G) ⊆ ⋃ t ∈ T_ter, {f : G | terOf f = t} :=
        fun f _ ↦ mem_biUnion ⟨f, rfl⟩ rfl
      have hfib : ∀ t ∈ T_ter, #{f : G | terOf f = t} < κ := by
        rintro t ⟨f₀, rfl⟩
        let i := iof f₀
        let g : {f : G | terOf f = Ps.ter i} → outNeighbors (auxDigraph M B_M) {Ps.ter i} :=
          fun f ↦ ⟨f.1.1, by
            have hi_eq : iof f.1 = i := Ps.ter_injective f.2
            have hm := hiof f.1; rw [hi_eq] at hm
            have hsing : ({Ps.ter i} : Set α) =
                {(Ps.seq i).getLast (Ps.isBPath i).nonempty} := rfl
            rw [hsing, outNeighbors_auxDigraph_singleton (Ps.last_mem_sdiff i)]
            refine ⟨hm.1, fun h ↦ ?_⟩
            have hfeq : f.1.1 = Ps.ter i := mem_singleton_iff.mp h
            exact (Ps.disjoint_bad i).notMem_of_mem_left (Ps.ter_mem_listVertices i)
              (hfeq ▸ hm.2)⟩
        have hle : #{f : G | terOf f = Ps.ter i} ≤
            #(outNeighbors (auxDigraph M B_M) {Ps.ter i}) :=
          mk_le_of_injective (f := g) fun _ _ heq ↦ Subtype.ext (Subtype.ext
            (congrArg (fun z : outNeighbors (auxDigraph M B_M) {Ps.ter i} ↦ z.1) heq))
        exact hle.trans_lt ((outNeighbors_auxDigraph_finite hBM
          (finite_singleton (Ps.ter i))).lt_aleph0.trans hκ_unc)
      exact ((card_biUnion_lt_iff_forall_of_isRegular hκ_reg hT_lt).mpr hfib).not_ge
        ((mk_univ.symm ▸ hG_ge).trans (mk_le_mk_of_subset hcov))
    obtain ⟨T', hT'_card⟩ := Cardinal.le_mk_iff_exists_set.mp hT_ge
    let T_sub : Set α := Subtype.val '' T'
    have hT_sub_range : T_sub ⊆ T_ter := Subtype.coe_image_subset T_ter T'
    have hT_sub_card : #T_sub = κ := by
      rw [Cardinal.mk_image_eq Subtype.val_injective, hT'_card]
    choose fof hfof using
      (fun t (ht : t ∈ T_sub) ↦ mem_range.mp (hT_sub_range ht) : ∀ t ∈ T_sub, ∃ f, terOf f = t)
    let iof' : T_sub → Set.Iio Ps.len := fun t ↦ iof (fof t.1 t.2)
    have hter_iof' : ∀ t : T_sub, Ps.ter (iof' t) = t.1 := fun t ↦ hfof t.1 t.2
    have hiof'_inj : Function.Injective iof' := fun t₁ t₂ heq ↦ Subtype.ext
      ((hter_iof' t₁).symm.trans ((congrArg Ps.ter heq).trans (hter_iof' t₂)))
    let extP : T_sub → List α := fun t ↦ Ps.seq (iof' t) ++ [(fof t.1 t.2).1]
    have hfof_mem : ∀ t : T_sub, (fof t.1 t.2).1 ∈ M.fundCircuit (Ps.ter (iof' t)) B_M ∩ A :=
      fun t ↦ hiof (fof t.1 t.2)
    have hfof_inj : Function.Injective (fun t : T_sub ↦ (fof t.1 t.2).1) := fun t₁ t₂ heq ↦ by
      have h1 : fof t₁.1 t₁.2 = fof t₂.1 t₂.2 := Subtype.ext heq
      exact Subtype.ext ((hfof t₁.1 t₁.2).symm.trans ((congrArg terOf h1).trans (hfof t₂.1 t₂.2)))
    have hext_inj : Function.Injective extP := fun t₁ t₂ heq ↦ by
      have h1 : (extP t₁).getLast? = some (fof t₁.1 t₁.2).1 := by simp [extP]
      have h2 : (extP t₂).getLast? = some (fof t₂.1 t₂.2).1 := by simp [extP]
      rw [heq] at h1; exact hfof_inj (Option.some.inj (h1.symm.trans h2))
    refine not_exists_bPathSystem_pathTer_subset_badEdges hBM hBN hBNI hκ_reg hκ_unc hJ_lt
      hBN_card ⟨Set.range extP, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine (Ps.isBPath (iof' t)).append_singleton
        ((Ps.disjoint_bad (iof' t)).notMem_of_mem_right (hfof_mem t).2)
        (mem_pairDigraph_iff_mem.mpr (Or.inl ?_))
      rw [mem_auxDigraph_iff]
      refine ⟨Ps.last_mem_sdiff (iof' t), (hfof_mem t).1, fun h ↦ ?_⟩
      have hfeq : (fof t.1 t.2).1 = Ps.ter (iof' t) := mem_singleton_iff.mp h
      exact (Ps.disjoint_bad (iof' t)).notMem_of_mem_left (Ps.ter_mem_listVertices (iof' t))
        (hfeq ▸ (hfof_mem t).2)
    · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne
      have hi_ne : iof' t₁ ≠ iof' t₂ := fun h ↦ hne (congrArg extP (hiof'_inj h))
      rw [Function.onFun]; dsimp only [extP]
      rw [listVertices_append_singleton, listVertices_append_singleton,
        Set.disjoint_insert_left, Set.disjoint_insert_right, mem_insert_iff, not_or]
      exact ⟨⟨fun h ↦ hne (congrArg extP (hfof_inj h)),
          (Ps.disjoint_bad (iof' t₂)).notMem_of_mem_right (hfof_mem t₁).2⟩,
        (Ps.disjoint_bad (iof' t₁)).notMem_of_mem_right (hfof_mem t₂).2,
        Ps.pairwiseDisjoint_listVertices (mem_univ (iof' t₁)) (mem_univ (iof' t₂)) hi_ne⟩
    · simpa only [Cardinal.lift_id] using
        (Cardinal.mk_range_eq_of_injective hext_inj).trans (Cardinal.lift_inj.mpr hT_sub_card)
    · intro x hx; obtain ⟨_, ⟨t, rfl⟩, hlast⟩ := mem_pathTer_iff.mp hx
      have h1 : (extP t).getLast? = some (fof t.1 t.2).1 := by simp [extP]
      rw [h1, Option.some.injEq] at hlast; exact hlast ▸ (hfof_mem t).2
  have hBM_sdiff_ind : M.Indep (B_M \ A) := hBM.indep.subset sdiff_subset
  have hter_con_ind : (M ／ (B_M \ A)).Indep (Set.range Ps.ter) := by
    rw [hBM_sdiff_ind.contract_indep_iff, union_comm]
    refine ⟨Set.disjoint_left.mpr ?_, Ps.indep_union_ter⟩
    rintro x ⟨i, rfl⟩ hxBA; exact (Ps.last_mem_sdiff i).2 hxBA.1
  have hG_sub_con : G ⊆ (M ／ (B_M \ A)).E := by
    intro x hx; obtain ⟨i, hxC, hxA⟩ := mem_iUnion.mp hx
    rw [Matroid.contract_ground]
    exact ⟨M.fundCircuit_subset_ground (Ps.last_mem_sdiff i).1 hBM.subset_ground hxC,
      fun h ↦ h.2 hxA⟩
  have hter_con_cl : Set.range Ps.ter ⊆ (M ／ (B_M \ A)).closure G := by
    rintro _ ⟨i, rfl⟩
    rw [Matroid.contract_closure_eq]
    have hsub_fc : M.fundCircuit (Ps.ter i) B_M \ {Ps.ter i} ⊆ G ∪ (B_M \ A) := fun x hx ↦ by
      have hxBM : x ∈ B_M := (M.fundCircuit_subset_insert (Ps.ter i) B_M hx.1).resolve_left hx.2
      by_cases hxA : x ∈ A
      · exact Or.inl (mem_iUnion.mpr ⟨i, hx.1, hxA⟩)
      · exact Or.inr ⟨hxBM, hxA⟩
    refine ⟨M.closure_subset_closure hsub_fc
        ((hBM.fundCircuit_isCircuit (Ps.last_mem_sdiff i).1
          (Ps.last_mem_sdiff i).2).mem_closure_sdiff_singleton_of_mem
          (M.mem_fundCircuit (Ps.ter i) B_M)),
      fun h ↦ (Ps.last_mem_sdiff i).2 h.1⟩
  have hcard_ter : #(Set.range Ps.ter) = Ps.len.card := by
    have h1 := Cardinal.mk_range_eq_of_injective Ps.ter_injective
    simp only [Ordinal.cardinalMk_Iio, Cardinal.lift_lift] at h1; exact Cardinal.lift_inj.mp h1
  exact hG_lt.not_ge ((hge_card.trans_eq hcard_ter.symm).trans
    (card_indep_le_of_subset_closure hG_sub_con hter_con_ind hter_con_cl))

end LengthBound

end Papers.arxiv_2501_04342
