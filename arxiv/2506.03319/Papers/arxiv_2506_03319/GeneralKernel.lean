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

public import Papers.arxiv_2506_03319.GeneralConstruction

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Linear Kernel for $K_{3,r}$-Minor-Free Graphs

Formalizes Sections 2.1 and 2.3 (unlocking and equivalence) and the Main General Theorem
(`\label{main-thm}`) of Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel for Independent
Set Reconfiguration in Planar Graphs* (`arXiv:2506.03319v2`), proved strictly under standard Lean
axioms via the linear $K_{3,r}$-minor edge-density bound and radius-$1$ linear neighborhood
complexity.

## Main definitions

- `generalKernelConst`.

## Main results

- `lem_unlock`, `key_lem`, `isInducedKernel_generalKernelSet`, `lem_boundC2`: Lemmas `lem:unlock`,
  `key-lem`, and `lem:boundC2`.
- `main_general_thm`, `main_general_thm_dichotomy`, `nonvacuity_main_general_thm`: Theorem
  `main-thm` and its non-degenerate joint non-vacuity witness.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`):
- Section 1 (L187--191): Theorem `main-thm`.
- Section 2.1 (`overview:sec`, L265--361): Lemma `key-lem` and Proof of Main General Theorem.
- Section 2.3 (`C2:sec`, L463--614): Lemma `lem:boundC2`, Lemma `lem:unlock`.
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 4. Lemma `lem:unlock` — Minimal Unlocking Sequence and Iterative Unlocking -/

section UnlockingHelpers

variable {V : Type*}

private lemma card_biUnion_le_mul {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (b : ℕ) (hb : ∀ x ∈ s, (f x).card ≤ b) : (s.biUnion f).card ≤ s.card * b :=
  Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hb).trans (by rw [Finset.sum_const, smul_eq_mul]))

private lemma tokenJumpAdj_exists_move [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (h : TokenJumpAdj G A B) : ∃ u ∈ A, ∃ v ∉ A, B = insert v (A.erase u) :=
  let ⟨_, _, u, hu, v, hv, hEq⟩ := tokenJumpAdj_iff_insert_erase.mp h; ⟨u, hu, v, hv, hEq⟩

private lemma isTokenJumpSeq_take {G : SimpleGraph V} {L : List (Finset V)}
    (h : IsTokenJumpSeq G L) (m : ℕ) : IsTokenJumpSeq G (L.take m) :=
  isTokenJumpSeq_iff.mpr ((isTokenJumpSeq_iff.mp h).take m)

private lemma take_succ_props {α : Type*} {L : List α} {i : ℕ} (hi : i < L.length) :
    (L.take (i + 1)).length = i + 1 ∧ L.take (i + 1) ≠ [] ∧
    (L.take (i + 1)).head? = L.head? ∧ (L.take (i + 1)).getLast? = some L[i] := by
  have hlen : (L.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hne : L.take (i + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨hlen, hne, by rw [List.head?_take]; simp, ?_⟩
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]; simp [hlen]

private lemma isTokenJumpSeq_append_singleton {G : SimpleGraph V} {M : List (Finset V)}
    {A B : Finset V} (hseq : IsTokenJumpSeq G M) (hlast : M.getLast? = some A)
    (hadj : TokenJumpAdj G A B) : IsTokenJumpSeq G (M ++ [B]) :=
  hseq.append (isTokenJumpSeq_singleton G B) fun X hX Y hY ↦ by
    rw [hlast, Option.mem_some_iff] at hX; rw [List.head?_cons, Option.mem_some_iff] at hY
    rw [← hX, ← hY]; exact hadj

private lemma tokenJumpReachable_getElem {G : SimpleGraph V} {I₀ : Finset V} {L : List (Finset V)}
    (hseq : IsTokenJumpSeq G L) (hhead : L.head? = some I₀) {i : ℕ} (hi : i < L.length) :
    TokenJumpReachable G I₀ L[i] :=
  let ⟨_, _, h1, h2⟩ := take_succ_props hi
  tokenJumpReachable_iff_exists_isTokenJumpSeq.mpr
    ⟨L.take (i + 1), isTokenJumpSeq_take hseq (i + 1), h1.trans hhead, h2⟩

private lemma connected_component_induce {G : SimpleGraph V} {V'' : Set V} {z : V} (hz : z ∈ V'') :
    (G.induce {w : V | ∃ hw : w ∈ V'', (G.induce V'').Reachable ⟨z, hz⟩ ⟨w, hw⟩}).Connected := by
  set K : Set V := {w : V | ∃ hw : w ∈ V'', (G.induce V'').Reachable ⟨z, hz⟩ ⟨w, hw⟩}
  have hzK : z ∈ K := ⟨hz, .refl _⟩
  have hreach_z : ∀ w : K, (G.induce K).Reachable ⟨z, hzK⟩ w := by
    rintro ⟨w, hwV, ⟨p⟩⟩
    have hwalk : ∀ {x y : V''} (q : (G.induce V'').Walk x y) (hxK : x.1 ∈ K),
        (G.induce K).Reachable ⟨x.1, hxK⟩ ⟨y.1, ⟨y.2, hxK.2.trans q.reachable⟩⟩ := by
      intro x y q hxK; induction q with
      | nil => exact .refl _
      | @cons a' b' _ hadj q' ih =>
        have hbK : b'.1 ∈ K := ⟨b'.2, hxK.2.trans hadj.reachable⟩
        exact (Adj.reachable (show (G.induce K).Adj ⟨a'.1, hxK⟩ ⟨b'.1, hbK⟩ from hadj)).trans
          (ih hbK)
    exact hwalk p hzK
  exact @Connected.mk _ _ (fun a b ↦ (hreach_z a).symm.trans (hreach_z b)) ⟨⟨z, hzK⟩⟩

private lemma isIndepSet_insert_erase [DecidableEq V] {G : SimpleGraph V} {J : Finset V} {v w : V}
    (hJ : G.IsIndepSet (J : Set V)) (hno : ∀ u ∈ J.erase v, ¬ G.Adj u w) :
    G.IsIndepSet ((insert w (J.erase v) : Finset V) : Set V) := fun p hp q hq hpq hadj ↦ by
  rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
  · exact hpq rfl
  · exact hno q hq' hadj.symm
  · exact hno p hp' hadj
  · exact hJ (Finset.mem_of_mem_erase hp') (Finset.mem_of_mem_erase hq') hpq hadj

private lemma sdiff_insert_erase_eq [DecidableEq V] {A U : Finset V} {v u : V} (huU : u ∈ U) :
    insert u (A.erase v) \ U = (A \ U).erase v := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨h, hxU⟩ ↦ h.elim (fun h' ↦ (hxU (h' ▸ huU)).elim) fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hxU⟩,
    fun ⟨h1, h2, hxU⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, hxU⟩⟩

private lemma exists_subset_tokenJumpReachableWithin_of_anticomplete
    {G : SimpleGraph V} {S J U : Finset V} (hJS : J ⊆ S) (hUS : U ⊆ S)
    (hJind : G.IsIndepSet (J : Set V)) (hUind : G.IsIndepSet (U : Set V))
    (hcard : J.card ≤ U.card) (hno_adj : ∀ w ∈ J, ∀ u ∈ U, ¬ G.Adj w u) :
    ∃ J' : Finset V, J' ⊆ U ∧ J'.card = J.card ∧
      TokenJumpReachableWithin G (S : Set V) J J' := by
  classical
  suffices h_ind : ∀ n : ℕ, ∀ A : Finset V,
      A ⊆ S → G.IsIndepSet (A : Set V) → A.card ≤ U.card →
      (∀ w ∈ A, ∀ u ∈ U, ¬ G.Adj w u) → (A \ U).card = n →
      ∃ J' : Finset V, J' ⊆ U ∧ J'.card = A.card ∧
        TokenJumpReachableWithin G (S : Set V) A J' from
    h_ind (J \ U).card J hJS hJind hcard hno_adj rfl
  intro n; induction n with
  | zero =>
    intro A _ _ _ _ hsdiff
    exact ⟨A, Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff), rfl, .refl⟩
  | succ m ih =>
    intro A hAS hAind hAcard hAno hsdiff
    have hcardA := Finset.card_sdiff_add_card_inter A U
    have hcardU := Finset.card_sdiff_add_card_inter U A; rw [Finset.inter_comm] at hcardU
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (A \ U).card by omega)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (U \ A).card by omega)
    obtain ⟨hvA, _⟩ := Finset.mem_sdiff.mp hv; obtain ⟨huU, huA⟩ := Finset.mem_sdiff.mp hu
    let A' : Finset V := insert u (A.erase v)
    have hA'S : A' ⊆ S := Finset.insert_subset (hUS huU) ((Finset.erase_subset v A).trans hAS)
    have hA'ind : G.IsIndepSet (A' : Set V) :=
      isIndepSet_insert_erase hAind fun x hx ↦ hAno x (Finset.mem_of_mem_erase hx) u huU
    have hstep : TokenJumpAdj G A A' := TokenJumpAdj.of_insert_erase hAind hA'ind hvA huA
    have hA'no : ∀ w ∈ A', ∀ z ∈ U, ¬ G.Adj w z := fun w hw z hz hadj ↦
      (Finset.mem_insert.mp hw).elim (fun h ↦ hUind huU hz (h ▸ hadj).ne (h ▸ hadj))
        (fun h ↦ hAno w (Finset.mem_of_mem_erase h) z hz hadj)
    obtain ⟨J', hJ'U, hJ'card, hreach⟩ := ih A' hA'S hA'ind (hstep.card_eq.symm.trans_le hAcard)
      hA'no (by rw [sdiff_insert_erase_eq huU, Finset.card_erase_of_mem hv, hsdiff]; omega)
    exact ⟨J', hJ'U, hJ'card.trans hstep.card_eq.symm,
      (TokenJumpReachableWithin.single hstep (Finset.coe_subset.mpr hAS)
        (Finset.coe_subset.mpr hA'S)).trans hreach⟩

/-- Single-class clearing step: clear `Y` (`|Y| = 2`) from `J ⊆ S` in at most `3` jumps inside `S`
using parking vertex `b` and independent pair `{u₁, u₂} ⊆ FY`, leaving `b` free again. -/
private lemma clear_twoClass_step [DecidableEq V] {G : SimpleGraph V} {S J Y FY : Finset V}
    {b u₁ u₂ : V} (hJS : J ⊆ S) (hFYS : FY ⊆ S) (hbS : b ∈ S) (hJind : G.IsIndepSet (J : Set V))
    (hFYind : G.IsIndepSet (FY : Set V)) (hY2 : Y.card = 2)
    (hu₁ : u₁ ∈ FY) (hu₂ : u₂ ∈ FY) (hu₁₂ : u₁ ≠ u₂) (hb_notJ : b ∉ J) (hb_notFY : b ∉ FY)
    (hb_noJ : ∀ w ∈ J, ¬ G.Adj w b) (hb_noFY : ∀ w ∈ FY, ¬ G.Adj w b)
    (hFY_disj_J : Disjoint FY J) (hFY_disj_Y : Disjoint FY Y)
    (hadj_FY_Y : ∀ v ∈ FY, ∀ w ∈ J, G.Adj w v → w ∈ Y) :
    ∃ J' : Finset V, J' ⊆ J ∪ FY ∧ J' ⊆ S ∧ G.IsIndepSet (J' : Set V) ∧ J'.card = J.card ∧
      Disjoint J' Y ∧ b ∉ J' ∧ (∀ w ∈ J', ¬ G.Adj w b) ∧
      TokenJumpReachableWithin G (S : Set V) J J' := by
  have hJY_le2 : (J ∩ Y).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hY2.le
  rcases Nat.eq_zero_or_pos (J ∩ Y).card with h0 | hpos
  · exact ⟨J, Finset.subset_union_left, hJS, hJind, rfl,
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0), hb_notJ, hb_noJ, .refl⟩
  · rcases eq_or_lt_of_le (show 1 ≤ (J ∩ Y).card by omega) with h1 | hgt1
    · obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp h1.symm
      obtain ⟨hy₁J, _⟩ := Finset.mem_inter.mp (hy₁_eq ▸ Finset.mem_singleton_self y₁)
      let J' : Finset V := insert u₁ (J.erase y₁)
      have hJ'_sub : J' ⊆ J ∪ FY := Finset.insert_subset (Finset.mem_union_right _ hu₁)
        ((Finset.erase_subset y₁ J).trans Finset.subset_union_left)
      have hJ'_S : J' ⊆ S := Finset.insert_subset (hFYS hu₁) ((Finset.erase_subset y₁ J).trans hJS)
      have hJ'_disj : Disjoint J' Y := Finset.disjoint_left.mpr fun w hwJ' hwY ↦
        (Finset.mem_insert.mp hwJ').elim (fun h ↦ Finset.disjoint_left.mp hFY_disj_Y (h ▸ hu₁) hwY)
          fun hw' ↦ let ⟨hwy₁, hwJ⟩ := Finset.mem_erase.mp hw'
            hwy₁ (Finset.mem_singleton.mp (hy₁_eq ▸ Finset.mem_inter.mpr ⟨hwJ, hwY⟩))
      have hJ'_ind : G.IsIndepSet (J' : Set V) := isIndepSet_insert_erase hJind fun w hw hadj ↦
        Finset.disjoint_left.mp hJ'_disj (Finset.mem_insert_of_mem hw)
          (hadj_FY_Y u₁ hu₁ w (Finset.mem_of_mem_erase hw) hadj)
      have hstep : TokenJumpAdj G J J' :=
        TokenJumpAdj.of_insert_erase hJind hJ'_ind hy₁J (Finset.disjoint_left.mp hFY_disj_J hu₁)
      exact ⟨J', hJ'_sub, hJ'_S, hJ'_ind, hstep.card_eq.symm, hJ'_disj,
        fun h ↦ (Finset.mem_insert.mp h).elim (fun h1 ↦ hb_notFY (h1 ▸ hu₁))
          (fun h2 ↦ hb_notJ (Finset.mem_of_mem_erase h2)),
        fun w hw hadj ↦ (Finset.mem_union.mp (hJ'_sub hw)).elim (fun h ↦ hb_noJ w h hadj)
          (fun h ↦ hb_noFY w h hadj),
        .single hstep (Finset.coe_subset.mpr hJS) (Finset.coe_subset.mpr hJ'_S)⟩
    · obtain ⟨x₁, y₁, hxy₁, hJY_eq⟩ := Finset.card_eq_two.mp (show (J ∩ Y).card = 2 by omega)
      have hY_eq : Y = {x₁, y₁} :=
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.trans hJY_eq
      have hx₁J : x₁ ∈ J := (Finset.mem_inter.mp (hJY_eq ▸ Finset.mem_insert_self _ _)).1
      have hy₁J : y₁ ∈ J :=
        (Finset.mem_inter.mp (hJY_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      let Ja := insert b (J.erase x₁); let Jb := insert u₁ (Ja.erase y₁)
      let Jc := insert u₂ (Jb.erase b)
      have hJa_S : Ja ⊆ S := Finset.insert_subset hbS ((Finset.erase_subset x₁ J).trans hJS)
      have hJb_S : Jb ⊆ S :=
        Finset.insert_subset (hFYS hu₁) ((Finset.erase_subset y₁ Ja).trans hJa_S)
      have hJc_S : Jc ⊆ S :=
        Finset.insert_subset (hFYS hu₂) ((Finset.erase_subset b Jb).trans hJb_S)
      have hJa_ind : G.IsIndepSet (Ja : Set V) :=
        isIndepSet_insert_erase hJind fun w hw ↦ hb_noJ w (Finset.mem_of_mem_erase hw)
      have hno_Ja : ∀ v ∈ FY, ∀ w ∈ Ja.erase y₁, ¬ G.Adj w v := fun v hvF w hw hadj ↦ by
        simp only [Ja, Finset.mem_erase, Finset.mem_insert] at hw
        rcases hw with ⟨hwy₁, rfl | ⟨hwx₁, hwJ⟩⟩
        · exact hb_noFY v hvF hadj.symm
        · have hwY := hadj_FY_Y v hvF w hwJ hadj; rw [hY_eq] at hwY
          exact (Finset.mem_insert.mp hwY).elim hwx₁ fun h ↦ hwy₁ (Finset.mem_singleton.mp h)
      have hJb_ind : G.IsIndepSet (Jb : Set V) := isIndepSet_insert_erase hJa_ind (hno_Ja u₁ hu₁)
      have hJc_ind : G.IsIndepSet (Jc : Set V) := isIndepSet_insert_erase hJb_ind fun w hw hadj' ↦
        (Finset.mem_insert.mp (Finset.mem_of_mem_erase hw)).elim
          (fun h ↦ hFYind hu₁ hu₂ hu₁₂ (h ▸ hadj')) (fun h ↦ hno_Ja u₂ hu₂ w h hadj')
      have hstep_a : TokenJumpAdj G J Ja := TokenJumpAdj.of_insert_erase hJind hJa_ind hx₁J hb_notJ
      have hstep_b : TokenJumpAdj G Ja Jb := TokenJumpAdj.of_insert_erase hJa_ind hJb_ind
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxy₁.symm, hy₁J⟩))
        (by simp only [Ja, Finset.mem_insert, Finset.mem_erase]
            rintro (rfl | ⟨_, h⟩) <;>
              [exact hb_notFY hu₁; exact Finset.disjoint_left.mp hFY_disj_J hu₁ h])
      have hstep_c : TokenJumpAdj G Jb Jc := TokenJumpAdj.of_insert_erase hJb_ind hJc_ind
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h ↦ hb_notJ (h ▸ hy₁J), Finset.mem_insert_self _ _⟩))
        (by simp only [Jb, Ja, Finset.mem_insert, Finset.mem_erase]
            rintro (rfl | ⟨_, rfl | ⟨_, h⟩⟩) <;>
              [exact hu₁₂ rfl; exact hb_notFY hu₂; exact Finset.disjoint_left.mp hFY_disj_J hu₂ h])
      have hJc_mem : ∀ w ∈ Jc, w = u₂ ∨ w = u₁ ∨ (w ∈ J ∧ w ≠ x₁ ∧ w ≠ y₁) := fun w hw ↦ by
        simp only [Jc, Jb, Ja, Finset.mem_insert, Finset.mem_erase] at hw; tauto
      have hJc_sub : Jc ⊆ J ∪ FY := fun w hw ↦ by
        rcases hJc_mem w hw with rfl | rfl | ⟨hwJ, _⟩ <;>
          [exact Finset.mem_union_right _ hu₂; exact Finset.mem_union_right _ hu₁;
           exact Finset.mem_union_left _ hwJ]
      have hJc_disj_Y : Disjoint Jc Y := Finset.disjoint_left.mpr fun w hwJc hwY ↦ by
        rcases hJc_mem w hwJc with rfl | rfl | ⟨_, hwx₁, hwy₁⟩
        · exact Finset.disjoint_left.mp hFY_disj_Y hu₂ hwY
        · exact Finset.disjoint_left.mp hFY_disj_Y hu₁ hwY
        · rw [hY_eq] at hwY
          exact (Finset.mem_insert.mp hwY).elim hwx₁ fun h ↦ hwy₁ (Finset.mem_singleton.mp h)
      exact ⟨Jc, hJc_sub, hJc_S, hJc_ind,
        hstep_c.card_eq.symm.trans (hstep_b.card_eq.symm.trans hstep_a.card_eq.symm), hJc_disj_Y,
        fun h ↦ (Finset.mem_insert.mp h).elim (fun h1 ↦ hb_notFY (h1 ▸ hu₂))
          (fun h2 ↦ (Finset.mem_erase.mp h2).1 rfl),
        fun w hw hadj ↦ (Finset.mem_union.mp (hJc_sub hw)).elim (fun h ↦ hb_noJ w h hadj)
          (fun h ↦ hb_noFY w h hadj),
        ((TokenJumpReachableWithin.single hstep_a (Finset.coe_subset.mpr hJS)
          (Finset.coe_subset.mpr hJa_S)).trans
          (.single hstep_b (Finset.coe_subset.mpr hJa_S) (Finset.coe_subset.mpr hJb_S))).trans
          (.single hstep_c (Finset.coe_subset.mpr hJb_S) (Finset.coe_subset.mpr hJc_S))⟩

/-- Projection helper for minimal unlocking sequences: projecting moves inside `V''` onto a
connected component `K` of `G[V'']` yields a valid token-jump sequence of length `≤ m + 1`,
strictly shorter if any move fell outside `K`. -/
private lemma build_projected_seq [DecidableEq V] {G : SimpleGraph V} {I₀ : Finset V}
    {V'' K : Set V} [DecidablePred (· ∈ K)] {L : List (Finset V)}
    (hI₀ind : G.IsIndepSet (I₀ : Set V)) (hK_sub : K ⊆ V'')
    (hK_closed : ∀ {u v : V}, u ∈ V'' → v ∈ V'' → G.Adj u v → (u ∈ K ↔ v ∈ K))
    (hhead : L.head? = some I₀)
    (hL_ind : ∀ (i : ℕ) (hi : i < L.length), G.IsIndepSet (L[i] : Set V))
    (hstep_props : ∀ (i : ℕ) (hi : i + 2 < L.length),
      ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧ u ∈ V'' ∧ v ∈ V'' ∧ G.Adj u v) :
    let projK : Finset V → Finset V := fun A ↦ (A.filter (· ∈ K)) ∪ (I₀.filter (· ∉ K))
    (∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ V'' → (w ∈ L[i] ↔ w ∈ I₀)) ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), G.IsIndepSet (projK L[i] : Set V)) ∧
    (∀ (m : ℕ) (hm : m + 1 < L.length), ∃ M : List (Finset V),
      IsTokenJumpSeq G M ∧ M.head? = some I₀ ∧ M.getLast? = some (projK L[m]) ∧
      M.length ≤ m + 1 ∧
      ((∃ i : ℕ, ∃ hi : i < m, projK (L[i]'(by omega)) = projK (L[i + 1]'(by omega))) →
        M.length < m + 1)) := by
  intro projK
  have hhead_eq : ∀ (h0 : 0 < L.length), L[0] = I₀ := fun h0 ↦ by
    have hne : L ≠ [] := List.ne_nil_of_length_pos h0
    rw [List.head?_eq_some_head hne, Option.some.injEq, List.head_eq_getElem_zero] at hhead
    exact hhead
  have hL_out : ∀ (i : ℕ) (hi : i + 1 < L.length), ∀ w, w ∉ V'' → (w ∈ L[i] ↔ w ∈ I₀) := by
    intro i; induction i with
    | zero => intro hi w _; rw [hhead_eq (by omega)]
    | succ j ih =>
      intro hj w hw; obtain ⟨u, _, v, _, hEq, huV, hvV, _⟩ := hstep_props j (by omega)
      rw [hEq, Finset.mem_insert, Finset.mem_erase]
      simp only [show w ≠ v from fun h ↦ hw (h ▸ hvV), false_or,
        show w ≠ u from fun h ↦ hw (h ▸ huV), ne_eq, not_false_eq_true, true_and]
      exact ih (by omega) w hw
  have hprojK_ind : ∀ (i : ℕ) (hi : i + 1 < L.length), G.IsIndepSet (projK L[i] : Set V) := by
    intro i hi
    have hcross : ∀ {a b : V}, a ∈ L[i].filter (· ∈ K) → b ∈ I₀.filter (· ∉ K) → ¬ G.Adj a b := by
      intro a b ha hb hadj
      obtain ⟨haL, haK⟩ := Finset.mem_filter.mp ha; obtain ⟨hbI, hbnK⟩ := Finset.mem_filter.mp hb
      by_cases hbV : b ∈ V''
      · exact hbnK ((hK_closed (hK_sub haK) hbV hadj).mp haK)
      · exact hL_ind i (by omega) haL ((hL_out i hi b hbV).mpr hbI) hadj.ne hadj
    intro a ha b hb hab hadj
    rcases Finset.mem_union.mp ha with haK | haNotK <;>
      rcases Finset.mem_union.mp hb with hbK | hbNotK
    · exact hL_ind i (by omega) (Finset.mem_filter.mp haK).1 (Finset.mem_filter.mp hbK).1 hab hadj
    · exact hcross haK hbNotK hadj
    · exact hcross hbK haNotK hadj.symm
    · exact hI₀ind (Finset.mem_filter.mp haNotK).1 (Finset.mem_filter.mp hbNotK).1 hab hadj
  refine ⟨hL_out, hprojK_ind, fun m hm ↦ ?_⟩
  induction m with
  | zero =>
    have h0 : projK L[0] = I₀ := by
      rw [hhead_eq (by omega)]; ext w; simp only [projK, Finset.mem_union, Finset.mem_filter]; tauto
    exact ⟨[I₀], isTokenJumpSeq_singleton G I₀, rfl, by rw [List.getLast?_singleton, h0], le_rfl,
      fun ⟨_, hi, _⟩ ↦ by omega⟩
  | succ j ih =>
    obtain ⟨M, hMseq, hMhead, hMlast, hMlen, hMstrict⟩ := ih (by omega)
    obtain ⟨u, hu, v, hv, hEq, huV, hvV, huv⟩ := hstep_props j (by omega)
    by_cases huK : u ∈ K
    · have hvK : v ∈ K := (hK_closed huV hvV huv).mp huK
      have hproj_eq : projK L[j + 1] = insert v ((projK L[j]).erase u) := by
        ext w; simp only [projK, hEq, Finset.mem_union, Finset.mem_filter,
          Finset.mem_insert, Finset.mem_erase]
        by_cases hwK : w ∈ K <;> [simp [hwK]; simp [hwK, show w ≠ u from fun h ↦ hwK (h ▸ huK),
          show w ≠ v from fun h ↦ hwK (h ▸ hvK)]]
      have hadj : TokenJumpAdj G (projK L[j]) (projK L[j + 1]) :=
        hproj_eq ▸ TokenJumpAdj.of_insert_erase (hprojK_ind j (by omega))
          (hproj_eq ▸ hprojK_ind (j + 1) hm)
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, huK⟩))
          (fun hmem ↦ (Finset.mem_union.mp hmem).elim (fun h ↦ hv (Finset.mem_filter.mp h).1)
            (fun h ↦ (Finset.mem_filter.mp h).2 hvK))
      have hMne : M ≠ [] := fun h ↦ by simp [h] at hMhead
      refine ⟨M ++ [projK L[j + 1]], isTokenJumpSeq_append_singleton hMseq hMlast hadj,
        by rw [List.head?_append_of_ne_nil _ hMne, hMhead],
        by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton],
        by simp only [List.length_append, List.length_singleton]; omega, fun ⟨i, hi, heq_i⟩ ↦ ?_⟩
      simp only [List.length_append, List.length_singleton]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · have := hMstrict ⟨i, hilt, heq_i⟩; omega
      · exact (hadj.ne heq_i).elim
    · have hvK : v ∉ K := fun h ↦ huK ((hK_closed huV hvV huv).mpr h)
      have hproj_same : projK L[j + 1] = projK L[j] := by
        ext w; simp only [projK, hEq, Finset.mem_union, Finset.mem_filter,
          Finset.mem_insert, Finset.mem_erase]
        by_cases hwK : w ∈ K <;> [simp [hwK, show w ≠ u from fun h ↦ huK (h ▸ hwK),
          show w ≠ v from fun h ↦ hvK (h ▸ hwK)]; simp [hwK]]
      exact ⟨M, hMseq, hMhead, by rw [hMlast, hproj_same], by omega, fun _ ↦ by omega⟩

end UnlockingHelpers

section UnlockingLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

private def UnlocksSomeBig (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X J : Finset V) : Prop :=
  ∃ Y : Finset V, IsBigTwoClass c r G X Y ∧ IsUnlocked J Y

private lemma subset_of_not_unlocksSomeBig {c r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X J Y : Finset V} (hnot : ¬ UnlocksSomeBig c r G X J) (hYbig : IsBigTwoClass c r G X Y) :
    Y ⊆ J :=
  isLocked_iff.mp (not_not.mp ((isUnlocked_iff_not_isLocked
    (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).2.1).not.mp fun hu ↦ hnot ⟨Y, hYbig, hu⟩))

private lemma disjoint_bigClassC2_of_not_unlocksSomeBig
    {c r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {X J : Finset V}
    (hJind : G.IsIndepSet (J : Set V)) (hnot : ¬ UnlocksSomeBig c r G X J) :
    Disjoint J (bigClassC2 c r G X) :=
  Finset.disjoint_left.mpr fun _ hvJ hvbig ↦ by
    obtain ⟨Y, hYbig, hvY⟩ := mem_bigClassC2_iff.mp hvbig
    have hYis : IsBigTwoClass c r G X Y := mem_bigTwoClassKeys_iff.mp hYbig
    obtain ⟨x, _, _, hYeq⟩ :=
      Finset.card_eq_two.mp (mem_twoClassKeys_iff.mp hYis.mem_twoClassKeys).2.1
    have hxY : x ∈ Y := hYeq ▸ Finset.mem_insert_self _ _
    exact hJind hvJ (subset_of_not_unlocksSomeBig hnot hYis hxY)
      (adj_of_mem_projClass hvY hxY).ne (adj_of_mem_projClass hvY hxY)

private def outsideBigSet (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Set V :=
  {v : V | ∀ Y, IsBigTwoClass c r G X Y → v ∉ projClass G X Y ∧ v ∉ Y}

/-- Minimal-length unlocking sequence analysis (L525--549 of `lem:unlock`): from `I₀`, there is a
reachable configuration `J₀'` inside `generalKernelSet` unlocking some big $2$-class `Y₀` such that
either `J₀' = I₀` or `J₀' \ I₀` lies inside a single connected component `K ⊆ outsideBigSet`. -/
private lemma exists_minimal_unlocking_config
    {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {X I₀ : Finset V}
    (hI₀ind : G.IsIndepSet (I₀ : Set V)) (hI₀sub : I₀ ⊆ X)
    (hcan : ∃ Y, IsBigTwoClass c r G X Y ∧ CanUnlock G I₀ Y) :
    ∃ J₀' : Finset V, ∃ Y₀ : Finset V,
      IsBigTwoClass c r G X Y₀ ∧ IsUnlocked J₀' Y₀ ∧
      G.IsIndepSet (J₀' : Set V) ∧ J₀'.card = I₀.card ∧
      TokenJumpReachableWithin G (generalKernelSet c r k G X : Set V) I₀ J₀' ∧
      (J₀' = I₀ ∨ ∃ K : Set V, K ⊆ outsideBigSet c r G X ∧ (G.induce K).Connected ∧
        ((J₀' \ I₀ : Finset V) : Set V) ⊆ K) := by
  classical
  have hex_seq : ∃ n : ℕ, ∃ L : List (Finset V),
      L.length = n ∧ IsTokenJumpSeq G L ∧ L.head? = some I₀ ∧
      ∃ J, L.getLast? = some J ∧ UnlocksSomeBig c r G X J := by
    obtain ⟨Y, hYbig, hcanY⟩ := hcan; obtain ⟨J, hreach, hunl⟩ := canUnlock_iff.mp hcanY
    obtain ⟨L, hseq, hhead, hlast⟩ := tokenJumpReachable_iff_exists_isTokenJumpSeq.mp hreach
    exact ⟨L.length, L, rfl, hseq, hhead, J, hlast, Y, hYbig, hunl⟩
  let n := Nat.find hex_seq
  have hn_min : ∀ m < n, ¬ ∃ L : List (Finset V), L.length = m ∧ IsTokenJumpSeq G L ∧
      L.head? = some I₀ ∧ ∃ J, L.getLast? = some J ∧ UnlocksSomeBig c r G X J :=
    fun m hm ↦ Nat.find_min hex_seq hm
  obtain ⟨L, hLlen, hLseq, hLhead, J₀', hLlast, Y₀, hY₀big, hY₀unl⟩ := Nat.find_spec hex_seq
  have hLne : L ≠ [] := fun hnil ↦ by simp [hnil] at hLhead
  have hI₀_reach : TokenJumpReachable G I₀ J₀' :=
    tokenJumpReachable_iff_exists_isTokenJumpSeq.mpr ⟨L, hLseq, hLhead, hLlast⟩
  have hJ₀'_ind : G.IsIndepSet (J₀' : Set V) := hI₀_reach.isIndepSet_right hI₀ind
  have hJ₀'_card : J₀'.card = I₀.card := hI₀_reach.card_eq.symm
  have hstrict_locked : ∀ (i : ℕ) (hi : i + 1 < L.length), ¬ UnlocksSomeBig c r G X L[i] :=
    fun i hi hunl_i ↦ let ⟨hlen, _, h1, h2⟩ := take_succ_props (show i < L.length by omega)
      hn_min (i + 1) (by omega)
        ⟨L.take (i + 1), hlen, isTokenJumpSeq_take hLseq _, h1.trans hLhead, L[i], h2, hunl_i⟩
  have hL_ind : ∀ (i : ℕ) (hi : i < L.length), G.IsIndepSet (L[i] : Set V) :=
    fun i hi ↦ (tokenJumpReachable_getElem hLseq hLhead hi).isIndepSet_right hI₀ind
  by_cases hlen1 : L.length ≤ 1
  · have hJeq : J₀' = I₀ := by
      rcases L with _ | ⟨A, _ | ⟨B, tl⟩⟩
      · exact (hLne rfl).elim
      · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hLhead hLlast
        exact hLlast.symm.trans hLhead
      · simp at hlen1
    exact ⟨J₀', Y₀, hY₀big, hY₀unl, hJ₀'_ind, hJ₀'_card, hJeq ▸ .refl, Or.inl hJeq⟩
  · push Not at hlen1
    have hstep_adj : ∀ (i : ℕ) (hi : i + 1 < L.length), TokenJumpAdj G L[i] L[i + 1] :=
      fun i hi ↦ List.isChain_iff_getElem.mp (isTokenJumpSeq_iff.mp hLseq) i hi
    have hlast_eq : L[L.length - 1] = J₀' := by
      rw [List.getLast?_eq_some_getLast hLne, Option.some.injEq, List.getLast_eq_getElem] at hLlast
      exact hLlast
    have hhead_eq : L[0] = I₀ := by
      rw [List.head?_eq_some_head hLne, Option.some.injEq, List.head_eq_getElem_zero] at hLhead
      exact hLhead
    have hlocked_before : ∀ (i : ℕ) (hi : i + 1 < L.length),
        ∀ Y, IsBigTwoClass c r G X Y → Y ⊆ L[i] :=
      fun i hi Y hYbig ↦ subset_of_not_unlocksSomeBig (hstrict_locked i hi) hYbig
    have hlast_step : TokenJumpAdj G L[L.length - 2] J₀' := by
      have h := hstep_adj (L.length - 2) (by omega)
      rwa [show L[L.length - 2 + 1]'(by omega) = L[L.length - 1] by congr 1; omega, hlast_eq] at h
    obtain ⟨x_last, hx_last_mem, z, hz_notmem, hJ₀'_eq⟩ := tokenJumpAdj_exists_move hlast_step
    have hx_last_Y₀ : x_last ∈ Y₀ := by
      by_contra hnot
      exact (isUnlocked_iff_not_isLocked
        (mem_twoClassKeys_iff.mp hY₀big.mem_twoClassKeys).2.1).mp hY₀unl
        (isLocked_iff.mpr fun y hy ↦ hJ₀'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h ↦ hnot (h ▸ hy), hlocked_before (L.length - 2) (by omega) Y₀ hY₀big hy⟩))
    have hz_out : z ∈ outsideBigSet c r G X := fun Y hYbig ↦
      ⟨fun hzC ↦ by
        have hYsub : Y ⊆ ({x_last} : Finset V) := fun y hy ↦ by
          rw [Finset.mem_singleton]; by_contra hne
          exact hJ₀'_ind (hJ₀'_eq ▸ Finset.mem_insert_self _ _)
            (hJ₀'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨hne, hlocked_before (L.length - 2) (by omega) Y hYbig hy⟩))
            (adj_of_mem_projClass hzC hy).ne (adj_of_mem_projClass hzC hy)
        have hY2 : Y.card = 2 := (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).2.1
        have hle := Finset.card_le_card hYsub; rw [Finset.card_singleton] at hle; omega,
       fun hzY ↦ hz_notmem (hlocked_before (L.length - 2) (by omega) Y hYbig hzY)⟩
    have hstep_props : ∀ (i : ℕ) (hi : i + 2 < L.length),
        ∃ u ∈ L[i], ∃ v ∉ L[i], L[i + 1] = insert v (L[i].erase u) ∧
          u ∈ outsideBigSet c r G X ∧ v ∈ outsideBigSet c r G X ∧ G.Adj u v := by
      intro i hi
      obtain ⟨u, hu, v, hv, hEq⟩ := tokenJumpAdj_exists_move (hstep_adj i (by omega))
      have hu_out : u ∈ outsideBigSet c r G X := fun Y hYbig ↦
        ⟨fun huC ↦ Finset.disjoint_left.mp (disjoint_bigClassC2_of_not_unlocksSomeBig
            (hL_ind i (by omega)) (hstrict_locked i (by omega))) hu
            (mem_bigClassC2_iff.mpr ⟨Y, mem_bigTwoClassKeys_iff.mpr hYbig, huC⟩),
         fun huY ↦ by
            have hmem : u ∈ L[i + 1] := hlocked_before (i + 1) (by omega) Y hYbig huY
            rw [hEq] at hmem
            exact (Finset.mem_insert.mp hmem).elim (fun h ↦ hv (h ▸ hu))
              (fun h ↦ (Finset.mem_erase.mp h).1 rfl)⟩
      have hv_out : v ∈ outsideBigSet c r G X := fun Y hYbig ↦
        ⟨fun hvC ↦ Finset.disjoint_left.mp (disjoint_bigClassC2_of_not_unlocksSomeBig
            (hL_ind (i + 1) (by omega)) (hstrict_locked (i + 1) (by omega)))
            (hEq ▸ Finset.mem_insert_self _ _)
            (mem_bigClassC2_iff.mpr ⟨Y, mem_bigTwoClassKeys_iff.mpr hYbig, hvC⟩),
         fun hvY ↦ hv (hlocked_before i (by omega) Y hYbig hvY)⟩
      have huv_adj : G.Adj u v := by
        by_contra hnadj
        have hx_i : x_last ∈ L[i] := hlocked_before i (by omega) Y₀ hY₀big hx_last_Y₀
        let J_short : Finset V := insert v (L[i].erase x_last)
        have hJ_short_ind : G.IsIndepSet (J_short : Set V) :=
          isIndepSet_insert_erase (hL_ind i (by omega)) fun w hw hwv ↦
            if hwu : w = u then hnadj (hwu ▸ hwv)
            else hL_ind (i + 1) (by omega)
              (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨hwu, Finset.mem_of_mem_erase hw⟩))
              (hEq ▸ Finset.mem_insert_self _ _) hwv.ne hwv
        have hstep_s : TokenJumpAdj G L[i] J_short :=
          TokenJumpAdj.of_insert_erase (hL_ind i (by omega)) hJ_short_ind hx_i hv
        have hunl_s : IsUnlocked J_short Y₀ := by
          rw [isUnlocked_iff_not_isLocked
            (mem_twoClassKeys_iff.mp hY₀big.mem_twoClassKeys).2.1, isLocked_iff]
          intro hsub; exact (Finset.mem_insert.mp (hsub hx_last_Y₀)).elim
            (fun h : x_last = v ↦ hv (h ▸ hx_i)) (fun h ↦ (Finset.mem_erase.mp h).1 rfl)
        obtain ⟨hlen_t, hne_t, hhead_t, hlast_t⟩ := take_succ_props (show i < L.length by omega)
        exact hn_min (i + 2) (by omega)
          ⟨L.take (i + 1) ++ [J_short], by simp [hlen_t],
            isTokenJumpSeq_append_singleton (isTokenJumpSeq_take hLseq _) hlast_t hstep_s,
            by rw [List.head?_append_of_ne_nil _ hne_t, hhead_t, hLhead],
            J_short, by simp, Y₀, hY₀big, hunl_s⟩
      exact ⟨u, hu, v, hv, hEq, hu_out, hv_out, huv_adj⟩
    let V'' : Set V := outsideBigSet c r G X
    let K : Set V := {w : V | ∃ hw : w ∈ V'', (G.induce V'').Reachable ⟨z, hz_out⟩ ⟨w, hw⟩}
    have hK_sub : K ⊆ V'' := fun _ ⟨hw, _⟩ ↦ hw
    have hzK : z ∈ K := ⟨hz_out, .refl _⟩
    have hK_closed : ∀ {u v : V}, u ∈ V'' → v ∈ V'' → G.Adj u v → (u ∈ K ↔ v ∈ K) :=
      fun {u v} hu hv hadj ↦
        ⟨fun ⟨_, hr⟩ ↦ ⟨hv, hr.trans (Adj.reachable (G := G.induce V'') hadj)⟩,
         fun ⟨_, hr⟩ ↦ ⟨hu, hr.trans (Adj.reachable (G := G.induce V'') hadj.symm)⟩⟩
    obtain ⟨hL_out, hprojK_ind, hbuild⟩ :=
      build_projected_seq hI₀ind hK_sub hK_closed hLhead hL_ind hstep_props
    let projK : Finset V → Finset V := fun A ↦ (A.filter (· ∈ K)) ∪ (I₀.filter (· ∉ K))
    have hall_in_K : ∀ (i : ℕ) (hi : i + 2 < L.length),
        ∀ u v, u ∈ L[i] → v ∉ L[i] → L[i + 1] = insert v (L[i].erase u) → u ∈ K ∧ v ∈ K := by
      intro i hi u v hu hv hEq
      obtain ⟨u', _, v', _, hEq', hu'V, hv'V, huv'⟩ := hstep_props i hi
      have hu_eq : u = u' := by
        by_contra hne
        have hmem : u ∈ insert v' (L[i].erase u') :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hu⟩)
        rw [← hEq', hEq, Finset.mem_insert, Finset.mem_erase] at hmem
        exact hmem.elim (fun h ↦ hv (h ▸ hu)) (fun h ↦ h.1 rfl)
      have hv_eq : v = v' := by
        by_contra hne
        have hmem : v ∈ insert v (L[i].erase u) := Finset.mem_insert_self _ _
        rw [← hEq, hEq', Finset.mem_insert, Finset.mem_erase] at hmem
        exact hmem.elim hne (fun h ↦ hv h.2)
      subst hu_eq; subst hv_eq
      suffices huK : u ∈ K from ⟨huK, (hK_closed hu'V hv'V huv').mp huK⟩
      by_contra huNotK
      have hvNotK : v ∉ K := fun h ↦ huNotK ((hK_closed hu'V hv'V huv').mpr h)
      have hproj_same : projK L[i] = projK L[i + 1] := by
        ext w; simp only [projK, hEq, Finset.mem_union, Finset.mem_filter,
          Finset.mem_insert, Finset.mem_erase]
        by_cases hwK : w ∈ K <;> [simp [hwK, show w ≠ u from fun h ↦ huNotK (h ▸ hwK),
          show w ≠ v from fun h ↦ hvNotK (h ▸ hwK)]; simp [hwK]]
      obtain ⟨M, hMseq, hMhead, hMlast, _, hMstrict⟩ := hbuild (L.length - 2) (by omega)
      have hMlt : M.length < L.length - 1 := by
        have := hMstrict ⟨i, by omega, hproj_same⟩; omega
      let P : Finset V := projK L[L.length - 2]
      have hx_notV'' : x_last ∉ V'' := fun h ↦ (h Y₀ hY₀big).2 hx_last_Y₀
      have hx_notK : x_last ∉ K := fun h ↦ hx_notV'' (hK_sub h)
      have hx_in_P : x_last ∈ P := Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨(hL_out (L.length - 2) (by omega) x_last hx_notV'').mp hx_last_mem, hx_notK⟩)
      have hz_notin_P : z ∉ P := fun hmem ↦
        (Finset.mem_union.mp hmem).elim (fun h ↦ hz_notmem (Finset.mem_filter.mp h).1)
          (fun h ↦ (Finset.mem_filter.mp h).2 hzK)
      let P' : Finset V := insert z (P.erase x_last)
      have hP'_ind : G.IsIndepSet (P' : Set V) :=
        isIndepSet_insert_erase (hprojK_ind (L.length - 2) (by omega)) fun w hw hwz ↦ by
          obtain ⟨hwx, hwP⟩ := Finset.mem_erase.mp hw
          have hzJ : z ∈ J₀' := hJ₀'_eq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_union.mp hwP with hwK | hwNotK
          · exact hJ₀'_ind (hJ₀'_eq ▸ Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hwx, (Finset.mem_filter.mp hwK).1⟩)) hzJ hwz.ne hwz
          · obtain ⟨hwI, hwnK⟩ := Finset.mem_filter.mp hwNotK
            by_cases hwV : w ∈ V''
            · exact hwnK ((hK_closed hwV hz_out hwz).mpr hzK)
            · exact hJ₀'_ind (hJ₀'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                ⟨hwx, (hL_out (L.length - 2) (by omega) w hwV).mpr hwI⟩)) hzJ hwz.ne hwz
      have hadj_final : TokenJumpAdj G P P' :=
        TokenJumpAdj.of_insert_erase (hprojK_ind (L.length - 2) (by omega))
          hP'_ind hx_in_P hz_notin_P
      have hunl_P' : IsUnlocked P' Y₀ := by
        rw [isUnlocked_iff_not_isLocked
          (mem_twoClassKeys_iff.mp hY₀big.mem_twoClassKeys).2.1, isLocked_iff]
        intro hsub; exact (Finset.mem_insert.mp (hsub hx_last_Y₀)).elim
          (fun h ↦ hx_notK (h ▸ hzK)) (fun h ↦ (Finset.mem_erase.mp h).1 rfl)
      have hMne : M ≠ [] := fun h ↦ by simp [h] at hMhead
      exact hn_min (M ++ [P']).length
        (by simp only [List.length_append, List.length_singleton]; omega)
        ⟨M ++ [P'], rfl, isTokenJumpSeq_append_singleton hMseq hMlast hadj_final,
          by rw [List.head?_append_of_ne_nil _ hMne, hMhead], P', by simp, Y₀, hY₀big, hunl_P'⟩
    have hdiff_sub_K : ∀ (i : ℕ) (hi : i + 1 < L.length),
        ((L[i] \ I₀ : Finset V) : Set V) ⊆ K := by
      intro i; induction i with
      | zero => intro _ w hw; rw [hhead_eq, Finset.sdiff_self] at hw; simp at hw
      | succ j ih =>
        intro hj w hw
        obtain ⟨hwL, hwI⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hw)
        obtain ⟨u, hu, v, hv, hEq⟩ := tokenJumpAdj_exists_move (hstep_adj j (by omega))
        rcases Finset.mem_insert.mp (hEq ▸ hwL) with rfl | hmem
        · exact (hall_in_K j (by omega) u w hu hv hEq).2
        · exact ih (by omega) (Finset.mem_coe.mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hmem, hwI⟩))
    have hJ₀'_diff_K : ((J₀' \ I₀ : Finset V) : Set V) ⊆ K := fun w hw ↦ by
      obtain ⟨hwJ, hwI⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hw)
      rcases Finset.mem_insert.mp (hJ₀'_eq ▸ hwJ) with rfl | hmem
      · exact hzK
      · exact hdiff_sub_K (L.length - 2) (by omega) (Finset.mem_coe.mpr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hmem, hwI⟩))
    have hL_in_S : ∀ A ∈ L, (A : Set V) ⊆ (generalKernelSet c r k G X : Set V) := by
      intro A hA; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
      refine subset_generalKernelSet_of_disjoint_big ?_
      by_cases hlast_i : i + 1 < L.length
      · exact disjoint_bigClassC2_of_not_unlocksSomeBig (hL_ind i hi) (hstrict_locked i hlast_i)
      · have hi_eq : i = L.length - 1 := by omega
        subst hi_eq; rw [hlast_eq, Finset.disjoint_left]; intro w hwJ hwbig
        obtain ⟨Y, hYbig, hwY⟩ := mem_bigClassC2_iff.mp hwbig
        by_cases hwI : w ∈ I₀
        · exact (mem_projClass_iff.mp hwY).1 (hI₀sub hwI)
        · exact (hK_sub (hJ₀'_diff_K (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwJ, hwI⟩))) Y
            (mem_bigTwoClassKeys_iff.mp hYbig)).1 hwY
    exact ⟨J₀', Y₀, hY₀big, hY₀unl, hJ₀'_ind, hJ₀'_card,
      (tokenJumpReachableWithin_iff_exists_isTokenJumpSeq
        (hL_in_S I₀ (List.mem_of_head? hLhead))).mpr ⟨L, hLseq, hLhead, hLlast, hL_in_S⟩,
      Or.inr ⟨K, hK_sub, connected_component_induce hz_out, hJ₀'_diff_K⟩⟩

/-- **Lemma `lem:unlock`**: in the large-`C₂` regime of Construction `G'const` for a `c`-colorable
$K_{3,r}$-minor-free graph (`1 ≤ r`), if from `I₀` (`I₀ ⊆ X` independent of size `k`) we can unlock
some big $2$-class in `G`, then within `generalKernelSet c r k G X` we can reach a helpful
independent set `J ⊆ generalHelpfulSet c r k G X` of size `k`. -/
theorem lem_unlock {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {X I₀ : Finset V}
    (hcol : G.Colorable c) (hr : 1 ≤ r)
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hI₀ind : G.IsIndepSet (I₀ : Set V)) (hI₀sub : I₀ ⊆ X) (hI₀card : I₀.card = k)
    (hlarge : ¬ (classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k))
    (hcan : ∃ Y, IsBigTwoClass c r G X Y ∧ CanUnlock G I₀ Y) :
    ∃ J : Finset V, IsHelpful G (generalHelpfulSet c r k G X) J k ∧
      TokenJumpReachableWithin G (generalKernelSet c r k G X : Set V) I₀ J := by
  classical
  set S := generalKernelSet c r k G X; set I_raw := generalRawIndepSet c r k G X
  set I_kept := generalHelpfulSet c r k G X
  have hraw := generalRawIndepSet_spec (k := k) hcol hr hlarge
  obtain ⟨J₀', Y₀, hY₀big, hY₀unl, hJ₀'_ind, hJ₀'_card, hreach₀, hcomp⟩ :=
    exists_minimal_unlocking_config (k := k) hI₀ind hI₀sub hcan
  have hY₀2 : Y₀.card = 2 := (mem_twoClassKeys_iff.mp hY₀big.mem_twoClassKeys).2.1
  have hI₀S : I₀ ⊆ S := hI₀sub.trans
    ((Finset.subset_union_left.trans Finset.subset_union_left).trans
      (subset_generalKernelSet_nonC2 c r k G X))
  have hJ₀'_sub_S : J₀' ⊆ S := by
    rcases Relation.ReflTransGen.cases_tail (tokenJumpReachableWithin_iff.mp hreach₀) with
      hEq | ⟨_, _, hstep⟩ <;> [exact hEq ▸ hI₀S; exact Finset.coe_subset.mp hstep.2.2]
  have hnbr_diff_le : ∀ Y, IsBigTwoClass c r G X Y →
      ((projClass G X Y).filter fun v ↦ ∃ w ∈ J₀' \ I₀, G.Adj w v).card ≤ r - 1 := by
    intro Y hYbig; rcases hcomp with hEq | ⟨K, hKV'', hKconn, hdiffK⟩
    · subst hEq; simp
    · have hKdisj : Disjoint K ((projClass G X Y ∪ Y : Finset V) : Set V) :=
        Set.disjoint_left.mpr fun w hwK hwU ↦ (Finset.mem_union.mp (Finset.mem_coe.mp hwU)).elim
          (hKV'' hwK Y hYbig).1 (hKV'' hwK Y hYbig).2
      refine (Finset.card_le_card fun v hv ↦ ?_).trans
        (lem_minor2vertices hminor
          (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).2.1 hKconn hKdisj)
      obtain ⟨hvC, w, hw, hadj⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvC, w, hdiffK (Finset.mem_coe.mpr hw), hadj⟩
  have hK₀ := keptInBigClass_spec (k := k) hcol hr hY₀big hlarge
  set K₀ := keptInBigClass c r k G X Y₀
  have hK₀_sub_S : K₀ ⊆ S := fun v hv ↦ by
    simp only [S, generalKernelSet_def, hlarge, ↓reduceIte]
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨Y₀, mem_bigTwoClassKeys_iff.mpr hY₀big, hv⟩)
  set K₀_free := K₀.filter fun v ↦ ∀ w ∈ J₀' \ I₀, ¬ G.Adj w v
  have hK₀_free_card : 2 ≤ K₀_free.card := by
    have hblk := (Finset.card_le_card (show K₀ \ K₀_free ⊆
        (projClass G X Y₀).filter fun v ↦ ∃ w ∈ J₀' \ I₀, G.Adj w v from fun v hv ↦ by
      obtain ⟨hvK, hvnf⟩ := Finset.mem_sdiff.mp hv
      simp only [K₀_free, Finset.mem_filter, hvK, true_and, not_forall, Classical.not_not] at hvnf
      obtain ⟨w, hw, hadj⟩ := hvnf; exact Finset.mem_filter.mpr ⟨hK₀.1 hvK, w, hw, hadj⟩)).trans
      (hnbr_diff_le Y₀ hY₀big)
    have hpart := Finset.card_sdiff_add_card_eq_card (s := K₀_free) (Finset.filter_subset _ K₀)
    have h2r : 2 * r ≤ K₀.card := hK₀.2.2; omega
  obtain ⟨a, ha_free, b, hb_free, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < K₀_free.card)
  have ha_K₀ : a ∈ K₀ := (Finset.mem_filter.mp ha_free).1
  have hb_K₀ : b ∈ K₀ := (Finset.mem_filter.mp hb_free).1
  have hab_nadj : ¬ G.Adj a b := fun hadj ↦ hK₀.2.1 ha_K₀ hb_K₀ hab hadj
  have hJ₀'_disj_big : Disjoint J₀' (bigClassC2 c r G X) :=
    Finset.disjoint_left.mpr fun w hwJ hwbig ↦ by
      obtain ⟨Y, hYbig, hwY⟩ := mem_bigClassC2_iff.mp hwbig
      by_cases hwI : w ∈ I₀
      · exact (mem_projClass_iff.mp hwY).1 (hI₀sub hwI)
      · rcases hcomp with hEq | ⟨K, hKV'', _, hdiffK⟩
        · exact hwI (hEq ▸ hwJ)
        · exact (hKV'' (hdiffK (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwJ, hwI⟩))) Y
            (mem_bigTwoClassKeys_iff.mp hYbig)).1 hwY
  have ha_notJ₀' : a ∉ J₀' := fun h ↦ Finset.disjoint_left.mp hJ₀'_disj_big h
    (mem_bigClassC2_iff.mpr ⟨Y₀, mem_bigTwoClassKeys_iff.mpr hY₀big, hK₀.1 ha_K₀⟩)
  have hb_notJ₀' : b ∉ J₀' := fun h ↦ Finset.disjoint_left.mp hJ₀'_disj_big h
    (mem_bigClassC2_iff.mpr ⟨Y₀, mem_bigTwoClassKeys_iff.mpr hY₀big, hK₀.1 hb_K₀⟩)
  have hadj_ab_Y₀ : ∀ x ∈ K₀_free, ∀ w ∈ J₀', G.Adj w x → w ∈ Y₀ := fun x hxF w hwJ hadj ↦ by
    by_cases hwI : w ∈ I₀
    · exact (adj_iff_mem_of_mem_projClass (hK₀.1 (Finset.mem_filter.mp hxF).1)
        (hI₀sub hwI)).mp hadj.symm
    · exact ((Finset.mem_filter.mp hxF).2 w (Finset.mem_sdiff.mpr ⟨hwJ, hwI⟩) hadj).elim
  have hJ₁_ex : ∃ J₁ : Finset V, J₁ ⊆ insert a J₀' ∧ J₁ ⊆ S ∧ G.IsIndepSet (J₁ : Set V) ∧
      J₁.card = k ∧ Disjoint J₁ Y₀ ∧ b ∉ J₁ ∧ (∀ w ∈ J₁, ¬ G.Adj w b) ∧
      TokenJumpReachableWithin G (S : Set V) J₀' J₁ := by
    by_cases hne : (J₀' ∩ Y₀).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hle1 : (J₀' ∩ Y₀).card ≤ 1 := isUnlocked_iff.mp hY₀unl
      have hpos : 0 < (J₀' ∩ Y₀).card := Finset.card_pos.mpr ⟨y, hy⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show (J₀' ∩ Y₀).card = 1 by omega)
      have hy_eq : J₀' ∩ Y₀ = {y} := (Finset.mem_singleton.mp (hz ▸ hy)) ▸ hz
      let J₁ : Finset V := insert a (J₀'.erase y)
      have hJ₁_S : J₁ ⊆ S := Finset.insert_subset (hK₀_sub_S ha_K₀)
        ((Finset.erase_subset y J₀').trans hJ₀'_sub_S)
      have hJ₁_disj : Disjoint J₁ Y₀ := Finset.disjoint_left.mpr fun w hwJ₁ hwY₀ ↦
        (Finset.mem_insert.mp hwJ₁).elim
          (fun h ↦ (mem_projClass_iff.mp (hK₀.1 ha_K₀)).1
            ((mem_twoClassKeys_iff.mp hY₀big.mem_twoClassKeys).1 (h ▸ hwY₀)))
          fun hw' ↦ let ⟨hwy, hwJ₀⟩ := Finset.mem_erase.mp hw'
            hwy (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_inter.mpr ⟨hwJ₀, hwY₀⟩))
      have hJ₁_ind : G.IsIndepSet (J₁ : Set V) := isIndepSet_insert_erase hJ₀'_ind fun w hw hadj ↦
        Finset.disjoint_left.mp hJ₁_disj (Finset.mem_insert_of_mem hw)
          (hadj_ab_Y₀ a ha_free w (Finset.mem_of_mem_erase hw) hadj)
      have hstep : TokenJumpAdj G J₀' J₁ :=
        TokenJumpAdj.of_insert_erase hJ₀'_ind hJ₁_ind (Finset.mem_inter.mp hy).1 ha_notJ₀'
      exact ⟨J₁, Finset.insert_subset_insert a (Finset.erase_subset y J₀'), hJ₁_S, hJ₁_ind,
        hstep.card_eq.symm.trans (hJ₀'_card.trans hI₀card), hJ₁_disj,
        fun h ↦ (Finset.mem_insert.mp h).elim (fun h1 ↦ hab h1.symm)
          (fun h2 ↦ hb_notJ₀' (Finset.mem_of_mem_erase h2)),
        fun w hw hadj ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ hab_nadj (h ▸ hadj))
          (fun h ↦ Finset.disjoint_left.mp hJ₁_disj (Finset.mem_insert_of_mem h)
            (hadj_ab_Y₀ b hb_free w (Finset.mem_of_mem_erase h) hadj)),
        .single hstep (Finset.coe_subset.mpr hJ₀'_sub_S) (Finset.coe_subset.mpr hJ₁_S)⟩
    · have hdisj : Disjoint J₀' Y₀ :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      exact ⟨J₀', Finset.subset_insert a J₀', hJ₀'_sub_S, hJ₀'_ind, hJ₀'_card.trans hI₀card,
        hdisj, hb_notJ₀',
        fun w hw hadj ↦ Finset.disjoint_left.mp hdisj hw (hadj_ab_Y₀ b hb_free w hw hadj), .refl⟩
  obtain ⟨J₁, hJ₁_sub, hJ₁_S, hJ₁_ind, hJ₁_card, hJ₁_disj_Y₀, hb_notJ₁, hb_no_J₁, hreach₁⟩ := hJ₁_ex
  set B_act := (bigTwoClassKeys c r G X).filter fun Y ↦ 2 * r ≤ (projClass G X Y ∩ I_raw).card
  let freeIn : Finset V → Finset V := fun Y ↦
    (projClass G X Y ∩ I_raw).filter fun v ↦
      ¬ G.Adj a v ∧ ¬ G.Adj b v ∧ ∀ w ∈ J₀' \ I₀, ¬ G.Adj w v
  have hFree_card : ∀ Y ∈ B_act, Y ≠ Y₀ → 2 ≤ (freeIn Y).card := by
    intro Y hY hne; obtain ⟨hYbig_k, hYge⟩ := Finset.mem_filter.mp hY
    have hYbig : IsBigTwoClass c r G X Y := mem_bigTwoClassKeys_iff.mp hYbig_k
    have hblk_sub : (projClass G X Y ∩ I_raw) \ freeIn Y ⊆
        ((projClass G X Y).filter fun v ↦ G.Adj a v ∨ G.Adj b v) ∪
        ((projClass G X Y).filter fun v ↦ ∃ w ∈ J₀' \ I₀, G.Adj w v) := fun v hv ↦ by
      obtain ⟨hvU, hvnF⟩ := Finset.mem_sdiff.mp hv
      have hvC : v ∈ projClass G X Y := (Finset.mem_inter.mp hvU).1
      simp only [freeIn, Finset.mem_filter, hvU, true_and, not_and, not_forall,
        Classical.not_not] at hvnF
      by_cases hva : G.Adj a v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvC, Or.inl hva⟩)
      · by_cases hvb : G.Adj b v
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvC, Or.inr hvb⟩)
        · obtain ⟨w, hw, hadj⟩ := hvnF hva hvb
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvC, w, hw, hadj⟩)
    have hblk1 := card_pair_neighbors_in_other_twoClass_le hminor hY₀2
      (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).1
      (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).2.1 hne.symm
      (hK₀.1 ha_K₀) (hK₀.1 hb_K₀)
    have hblk_le := (Finset.card_le_card hblk_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hblk1 (hnbr_diff_le Y hYbig)))
    have hpart := Finset.card_sdiff_add_card_eq_card (s := freeIn Y) (Finset.filter_subset _ _)
    omega
  have hclear_ind : ∀ T : Finset (Finset V), T ⊆ B_act.erase Y₀ →
      ∃ J : Finset V, J ⊆ insert a J₀' ∪ T.biUnion freeIn ∧ J ⊆ S ∧ G.IsIndepSet (J : Set V) ∧
        J.card = k ∧ Disjoint J Y₀ ∧ (∀ Y ∈ T, Disjoint J Y) ∧
        b ∉ J ∧ (∀ w ∈ J, ¬ G.Adj w b) ∧ TokenJumpReachableWithin G (S : Set V) J₁ J := by
    intro T; induction T using Finset.induction with
    | empty =>
      intro _
      exact ⟨J₁, by simpa using hJ₁_sub, hJ₁_S, hJ₁_ind, hJ₁_card, hJ₁_disj_Y₀,
        fun _ h ↦ by simp at h, hb_notJ₁, hb_no_J₁, .refl⟩
    | @insert Y T hYT ih =>
      intro hsub
      have hY_mem : Y ∈ B_act.erase Y₀ := hsub (Finset.mem_insert_self Y T)
      have hT_sub : T ⊆ B_act.erase Y₀ := (Finset.subset_insert Y T).trans hsub
      obtain ⟨J, hJ_sub, hJ_S, hJ_ind, hJ_card, hJ_disj_Y₀, hJ_disj_T, hb_notJ, hb_no_J, hreachJ⟩ :=
        ih hT_sub
      have hYne : Y ≠ Y₀ := (Finset.mem_erase.mp hY_mem).1
      have hYact : Y ∈ B_act := Finset.mem_of_mem_erase hY_mem
      have hYbig : IsBigTwoClass c r G X Y :=
        mem_bigTwoClassKeys_iff.mp (Finset.mem_filter.mp hYact).1
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ :=
        Finset.one_lt_card.mp (by have := hFree_card Y hYact hYne; omega : 1 < (freeIn Y).card)
      have hFY_sub_S : freeIn Y ⊆ S :=
        (show freeIn Y ⊆ I_kept from fun v hv ↦ by
          rw [show I_kept = generalHelpfulSet c r k G X from rfl, generalHelpfulSet_def]
          exact Finset.mem_biUnion.mpr ⟨Y, hYact, (Finset.mem_filter.mp hv).1⟩).trans
          (generalHelpfulSet_subset_generalKernelSet c r k G X)
      have hFY_ind : G.IsIndepSet (freeIn Y : Set V) :=
        hraw.2.1.mono (Finset.coe_subset.mpr fun v hv ↦
          (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).2)
      have hFY_disj_X : Disjoint (freeIn Y) X := Finset.disjoint_left.mpr fun v hv hvX ↦
        (mem_projClass_iff.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1).1 hvX
      have hb_notFY : b ∉ freeIn Y := fun h ↦ Finset.disjoint_left.mp (disjoint_projClass hYne)
        (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1 (hK₀.1 hb_K₀)
      have hFY_disj_J : Disjoint (freeIn Y) J := Finset.disjoint_left.mpr fun v hvF hvJ ↦ by
        have hvC : v ∈ projClass G X Y := (Finset.mem_inter.mp (Finset.mem_filter.mp hvF).1).1
        rcases Finset.mem_union.mp (hJ_sub hvJ) with hv1 | hv2
        · rcases Finset.mem_insert.mp hv1 with rfl | hvJ₀
          · exact Finset.disjoint_left.mp (disjoint_projClass hYne) hvC (hK₀.1 ha_K₀)
          · exact Finset.disjoint_left.mp hJ₀'_disj_big hvJ₀
              (mem_bigClassC2_iff.mpr ⟨Y, mem_bigTwoClassKeys_iff.mpr hYbig, hvC⟩)
        · obtain ⟨Y', hY'T, hv'⟩ := Finset.mem_biUnion.mp hv2
          exact Finset.disjoint_left.mp (disjoint_projClass fun h : Y = Y' ↦ hYT (h ▸ hY'T)) hvC
            (Finset.mem_inter.mp (Finset.mem_filter.mp hv').1).1
      have hadj_FY_Y : ∀ v ∈ freeIn Y, ∀ w ∈ J, G.Adj w v → w ∈ Y := fun v hvF w hwJ hadj ↦ by
        obtain ⟨hvU, hna, _, hndiff⟩ := Finset.mem_filter.mp hvF
        obtain ⟨hvC, hvIraw⟩ := Finset.mem_inter.mp hvU
        rcases Finset.mem_union.mp (hJ_sub hwJ) with hw1 | hw2
        · rcases Finset.mem_insert.mp hw1 with rfl | hwJ₀
          · exact (hna hadj).elim
          · by_cases hwI : w ∈ I₀
            · exact (adj_iff_mem_of_mem_projClass hvC (hI₀sub hwI)).mp hadj.symm
            · exact (hndiff w (Finset.mem_sdiff.mpr ⟨hwJ₀, hwI⟩) hadj).elim
        · obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw2
          exact (hraw.2.1 (Finset.mem_inter.mp (Finset.mem_filter.mp hw').1).2
            hvIraw hadj.ne hadj).elim
      obtain ⟨J', hJ'_sub, hJ'_S, hJ'_ind, hJ'_card, hJ'_disj_Y, hb_notJ', hb_no_J', hreach'⟩ :=
        clear_twoClass_step hJ_S hFY_sub_S (hK₀_sub_S hb_K₀) hJ_ind hFY_ind
          (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).2.1 hu₁ hu₂ hu₁₂ hb_notJ hb_notFY hb_no_J
          (fun w hw hadj ↦ (Finset.mem_filter.mp hw).2.2.1 hadj.symm)
          hFY_disj_J
          (hFY_disj_X.mono_right (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).1) hadj_FY_Y
      refine ⟨J', hJ'_sub.trans (Finset.union_subset (hJ_sub.trans (Finset.union_subset
            Finset.subset_union_left ((Finset.biUnion_subset_biUnion_of_subset_left freeIn
              (Finset.subset_insert Y T)).trans Finset.subset_union_right)))
          ((Finset.subset_biUnion_of_mem freeIn (Finset.mem_insert_self Y T)).trans
            Finset.subset_union_right)),
        hJ'_S, hJ'_ind, hJ'_card.trans hJ_card, ?_, fun Y' hY' ↦ ?_,
        hb_notJ', hb_no_J', hreachJ.trans hreach'⟩
      · exact Finset.disjoint_left.mpr fun w hwJ' hwY₀ ↦ (Finset.mem_union.mp (hJ'_sub hwJ')).elim
          (fun h ↦ Finset.disjoint_left.mp hJ_disj_Y₀ h hwY₀)
          (fun h ↦ Finset.disjoint_left.mp hFY_disj_X h
            ((mem_twoClassKeys_iff.mp hY₀big.mem_twoClassKeys).1 hwY₀))
      · rcases Finset.mem_insert.mp hY' with rfl | hY'T
        · exact hJ'_disj_Y
        · exact Finset.disjoint_left.mpr fun w hwJ' hwY' ↦ by
            have hY'X : Y' ⊆ X := (mem_twoClassKeys_iff.mp
              (mem_bigTwoClassKeys_iff.mp
                (Finset.mem_filter.mp
                  (Finset.mem_of_mem_erase (hT_sub hY'T))).1).mem_twoClassKeys).1
            exact (Finset.mem_union.mp (hJ'_sub hwJ')).elim
              (fun h ↦ Finset.disjoint_left.mp (hJ_disj_T Y' hY'T) h hwY')
              (fun h ↦ Finset.disjoint_left.mp hFY_disj_X h (hY'X hwY'))
  obtain ⟨J_ell, hJell_sub, hJell_S, hJell_ind, hJell_card, hJell_disj_Y₀, hJell_disj_Bact,
    _, _, hreach_ell⟩ := hclear_ind (B_act.erase Y₀) Finset.Subset.rfl
  set U : Finset V := I_kept.filter fun v ↦ ∀ w ∈ J_ell, ¬ G.Adj w v
  have hU_card : k ≤ U.card := by
    have hblocked_in_class : ∀ Y ∈ B_act,
        ((projClass G X Y ∩ I_raw).filter fun v ↦ ∃ w ∈ J_ell, G.Adj w v).card ≤ 2 * r := by
      intro Y hY
      have hYbig : IsBigTwoClass c r G X Y :=
        mem_bigTwoClassKeys_iff.mp (Finset.mem_filter.mp hY).1
      have hJell_disj_Y : Disjoint J_ell Y :=
        if h : Y = Y₀ then h ▸ hJell_disj_Y₀ else hJell_disj_Bact Y (Finset.mem_erase.mpr ⟨h, hY⟩)
      have hsub_nbr :
          ((projClass G X Y ∩ I_raw).filter fun v ↦ ∃ w ∈ J_ell, G.Adj w v) ⊆
            ((projClass G X Y ∩ I_raw).filter fun v ↦ G.Adj a v) ∪
            ((projClass G X Y).filter fun v ↦ ∃ w ∈ J₀' \ I₀, G.Adj w v) := fun v hv ↦ by
        obtain ⟨hvU, w, hwJell, hadj⟩ := Finset.mem_filter.mp hv
        obtain ⟨hvC, hvIraw⟩ := Finset.mem_inter.mp hvU
        rcases Finset.mem_union.mp (hJell_sub hwJell) with hw1 | hw2
        · rcases Finset.mem_insert.mp hw1 with rfl | hwJ₀
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU, hadj⟩)
          · by_cases hwI : w ∈ I₀
            · exact (Finset.disjoint_left.mp hJell_disj_Y hwJell
                ((adj_iff_mem_of_mem_projClass hvC (hI₀sub hwI)).mp hadj.symm)).elim
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hvC, w, Finset.mem_sdiff.mpr ⟨hwJ₀, hwI⟩, hadj⟩)
        · obtain ⟨_, _, hw'⟩ := Finset.mem_biUnion.mp hw2
          exact (hraw.2.1 (Finset.mem_inter.mp (Finset.mem_filter.mp hw').1).2
            hvIraw hadj.ne hadj).elim
      have hcard_a : ((projClass G X Y ∩ I_raw).filter fun v ↦ G.Adj a v).card ≤ r - 1 := by
        by_cases hYY₀ : Y = Y₀
        · subst hYY₀
          have hY₀ge : 2 * r ≤ (projClass G X Y ∩ I_raw).card := (Finset.mem_filter.mp hY).2
          have ha_Iraw : a ∈ I_raw := by
            have ha' : a ∈ keptInBigClass c r k G X Y := ha_K₀
            rw [keptInBigClass_eq_inter_of_ge hY₀ge] at ha'
            exact (Finset.mem_inter.mp ha').2
          have hempty : ((projClass G X Y ∩ I_raw).filter fun v ↦ G.Adj a v) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
              let ⟨hvU, hadj⟩ := Finset.mem_filter.mp hv
              hraw.2.1 ha_Iraw (Finset.mem_inter.mp hvU).2 hadj.ne hadj
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
        · exact (Finset.card_le_card fun v hv ↦
            let ⟨hvU, hadj⟩ := Finset.mem_filter.mp hv
            Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hvU).1, Or.inl hadj⟩).trans
            (card_pair_neighbors_in_other_twoClass_le hminor hY₀2
              (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).1
              (mem_twoClassKeys_iff.mp hYbig.mem_twoClassKeys).2.1
              (Ne.symm hYY₀) (hK₀.1 ha_K₀) (hK₀.1 hb_K₀))
      have hle := (Finset.card_le_card hsub_nbr).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hcard_a (hnbr_diff_le Y hYbig)))
      omega
    set B_inact := (bigTwoClassKeys c r G X).filter fun Y ↦ ¬ 2 * r ≤ (projClass G X Y ∩ I_raw).card
    have hIraw_sdiff_cover : I_raw \ U ⊆
        (B_inact.biUnion fun Y ↦ projClass G X Y ∩ I_raw) ∪
        (B_act.biUnion fun Y ↦
          (projClass G X Y ∩ I_raw).filter fun v ↦ ∃ w ∈ J_ell, G.Adj w v) := fun v hv ↦ by
      obtain ⟨hvIraw, hvnotU⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨Y, hYbig, hvC⟩ := mem_bigClassC2_iff.mp (hraw.1 hvIraw)
      have hvInter : v ∈ projClass G X Y ∩ I_raw := Finset.mem_inter.mpr ⟨hvC, hvIraw⟩
      by_cases hYge : 2 * r ≤ (projClass G X Y ∩ I_raw).card
      · have hYact : Y ∈ B_act := Finset.mem_filter.mpr ⟨hYbig, hYge⟩
        have hvIkept : v ∈ I_kept := by
          rw [show I_kept = generalHelpfulSet c r k G X from rfl, generalHelpfulSet_def]
          exact Finset.mem_biUnion.mpr ⟨Y, hYact, hvInter⟩
        simp only [U, Finset.mem_filter, hvIkept, true_and, not_forall,
          Classical.not_not] at hvnotU
        obtain ⟨w, hw, hadj⟩ := hvnotU
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨Y, hYact, Finset.mem_filter.mpr ⟨hvInter, w, hw, hadj⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨Y, Finset.mem_filter.mpr ⟨hYbig, hYge⟩, hvInter⟩)
    have hB_card_le : B_inact.card + B_act.card ≤ numTwoClasses G X := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2),
        numTwoClasses_def]
      have hbig_sub : bigTwoClassKeys c r G X ⊆ twoClassKeys G X := fun Y hY ↦
        (mem_bigTwoClassKeys_iff.mp hY).mem_twoClassKeys
      exact Finset.card_le_card (Finset.union_subset
        ((Finset.filter_subset _ _).trans hbig_sub)
        ((Finset.filter_subset _ _).trans hbig_sub))
    have hsdiff_le : (I_raw \ U).card ≤ numTwoClasses G X * (2 * r) :=
      (Finset.card_le_card hIraw_sdiff_cover).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add
            (card_biUnion_le_mul _ _ _ fun _ hY ↦ (Nat.lt_of_not_ge (Finset.mem_filter.mp hY).2).le)
            (card_biUnion_le_mul _ _ _ hblocked_in_class)).trans
          ((Nat.add_mul _ _ _).symm.trans_le (Nat.mul_le_mul_right _ hB_card_le))))
    have hU_sub_Iraw : U ⊆ I_raw :=
      (Finset.filter_subset _ _).trans (generalHelpfulSet_subset_raw c r k G X)
    have hpart : (I_raw \ U).card + U.card = I_raw.card :=
      Finset.card_sdiff_add_card_eq_card hU_sub_Iraw
    have hIraw_card : I_raw.card = numTwoClasses G X * (2 * r) + k := hraw.2.2; omega
  have hU_sub_Ikept : U ⊆ I_kept := Finset.filter_subset _ _
  have hIkept_ind : G.IsIndepSet (I_kept : Set V) :=
    hraw.2.1.mono (Finset.coe_subset.mpr (generalHelpfulSet_subset_raw c r k G X))
  obtain ⟨J_final, hJf_U, hJf_card, hreach_final⟩ :=
    exists_subset_tokenJumpReachableWithin_of_anticomplete hJell_S
      (hU_sub_Ikept.trans (generalHelpfulSet_subset_generalKernelSet c r k G X)) hJell_ind
      (hIkept_ind.mono (Finset.coe_subset.mpr hU_sub_Ikept)) (hJell_card.trans_le hU_card)
      fun w hw u hu ↦ (Finset.mem_filter.mp hu).2 w hw
  exact ⟨J_final,
    isHelpful_iff.mpr ⟨hIkept_ind, hJf_U.trans hU_sub_Ikept, hJf_card.trans hJell_card⟩,
    (hreach₀.trans hreach₁).trans (hreach_ell.trans hreach_final)⟩

end UnlockingLemma

/-! ### 5. Lemma `key-lem` and Lemma `lem:boundC2` -/

section KeyLemmaAndBoundC2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma `key-lem`**: in the large-`C₂` regime of Construction `G'const` for a `c`-colorable
$K_{3,r}$-minor-free graph (`1 ≤ r`), if from both `I_s` and `I_t` we can unlock some big
$2$-class in `G`, then `I_s` and `I_t` are token-jump reachable both in `G` and within
`generalKernelSet c r k G (keyVertices I_s I_t)`. -/
theorem key_lem {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V}
    (hcol : G.Colorable c) (hr : 1 ≤ r)
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hlarge : ¬ (classC2 G (keyVertices I_s I_t)).card ≤
      c * (numTwoClasses G (keyVertices I_s I_t) * (4 * r - 1) + k))
    (hcan_s : ∃ Y, IsBigTwoClass c r G (keyVertices I_s I_t) Y ∧ CanUnlock G I_s Y)
    (hcan_t : ∃ Y, IsBigTwoClass c r G (keyVertices I_s I_t) Y ∧ CanUnlock G I_t Y) :
    let X := keyVertices I_s I_t
    let S := generalKernelSet c r k G X
    IsInducedKernel G I_s I_t S ∧ TokenJumpReachable G I_s I_t ∧
      TokenJumpReachableWithin G (S : Set V) I_s I_t := by
  intro X S
  have hIsX : I_s ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
  have hItX : I_t ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
  have hXS : X ⊆ S := (Finset.subset_union_left.trans Finset.subset_union_left).trans
    (subset_generalKernelSet_nonC2 c r k G X)
  obtain ⟨Js, hJs_help, hreach_s⟩ := lem_unlock hcol hr hminor hIs hIsX hIs_card hlarge hcan_s
  obtain ⟨Jt, hJt_help, hreach_t⟩ := lem_unlock hcol hr hminor hIt hItX hIt_card hlarge hcan_t
  have hmid : TokenJumpReachableWithin G (S : Set V) Js Jt :=
    (tokenJumpReachableWithin_of_isHelpful hJs_help hJt_help).mono_set
      (Finset.coe_subset.mpr (generalHelpfulSet_subset_generalKernelSet c r k G X))
  have hreach_S : TokenJumpReachableWithin G (S : Set V) I_s I_t :=
    (hreach_s.trans hmid).trans hreach_t.symm
  exact ⟨isInducedKernel_iff.mpr
      ⟨hIsX.trans hXS, hItX.trans hXS, ⟨fun _ ↦ hreach_S, fun _ ↦ hreach_S.tokenJumpReachable⟩⟩,
    hreach_S.tokenJumpReachable, hreach_S⟩

/-- Equivalence of `generalKernelSet` (Proof of Main General Theorem, L337--347): for any
`c`-colorable $K_{3,r}$-minor-free graph (`1 ≤ r`) and $k$-element independent sets `I_s, I_t`,
`generalKernelSet c r k G (keyVertices I_s I_t)` is an induced kernel of `(G, I_s, I_t)`. -/
theorem isInducedKernel_generalKernelSet {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {I_s I_t : Finset V} (hcol : G.Colorable c) (hr : 1 ≤ r)
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k) :
    IsInducedKernel G I_s I_t (generalKernelSet c r k G (keyVertices I_s I_t)) := by
  set X := keyVertices I_s I_t; set S := generalKernelSet c r k G X
  have hIsX : I_s ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
  have hItX : I_t ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
  have hXS : X ⊆ S := (Finset.subset_union_left.trans Finset.subset_union_left).trans
    (subset_generalKernelSet_nonC2 c r k G X)
  refine isInducedKernel_iff.mpr
    ⟨hIsX.trans hXS, hItX.trans hXS, ?_, TokenJumpReachableWithin.tokenJumpReachable⟩
  intro hreach
  by_cases hsmall : (classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k)
  · have hSuniv : (S : Set V) = Set.univ := by simp [S, generalKernelSet_def, hsmall]
    rwa [hSuniv, tokenJumpReachableWithin_univ]
  · by_cases hcan_s : ∃ Y, IsBigTwoClass c r G X Y ∧ CanUnlock G I_s Y
    · have hcan_t : ∃ Y, IsBigTwoClass c r G X Y ∧ CanUnlock G I_t Y := by
        obtain ⟨Y, hYbig, hcanY⟩ := hcan_s; obtain ⟨J, hJreach, hJunl⟩ := canUnlock_iff.mp hcanY
        exact ⟨Y, hYbig, canUnlock_iff.mpr ⟨J, hreach.symm.trans hJreach, hJunl⟩⟩
      exact (key_lem hcol hr hminor hIs hIt hIs_card hIt_card hsmall hcan_s hcan_t).2.2
    · obtain ⟨L, hseq, hhead, hlast⟩ := tokenJumpReachable_iff_exists_isTokenJumpSeq.mp hreach
      have hL_in_S : ∀ A ∈ L, (A : Set V) ⊆ (S : Set V) := by
        intro A hA; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
        have hreach_i := tokenJumpReachable_getElem hseq hhead hi
        exact subset_generalKernelSet_of_disjoint_big
          (disjoint_bigClassC2_of_not_unlocksSomeBig (hreach_i.isIndepSet_right hIs)
            fun ⟨Y, hYbig, hunl⟩ ↦ hcan_s ⟨Y, hYbig, canUnlock_iff.mpr ⟨L[i], hreach_i, hunl⟩⟩)
      exact (tokenJumpReachableWithin_iff_exists_isTokenJumpSeq
        (Finset.coe_subset.mpr (hIsX.trans hXS))).mpr ⟨L, hseq, hhead, hlast, hL_in_S⟩

/-- **Lemma `lem:boundC2`**: for any `c`-colorable $K_{3,r}$-minor-free graph (`1 ≤ r`) and
$k$-element independent sets `I_s, I_t`, there exists an equivalent induced subgraph kernel `S`
formed by deleting only vertices of $\mathcal{C}_2$ with
$|S \cap \mathcal{C}_2| \le c (N_2(G) (4 r - 1) + k)$. -/
theorem lem_boundC2 {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V}
    (hcol : G.Colorable c) (hr : 1 ≤ r)
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k) :
    let X := keyVertices I_s I_t
    ∃ S : Finset V,
      X ∪ classC1 G X ∪ classC3 G X ⊆ S ∧
      IsInducedKernel G I_s I_t S ∧
      (S ∩ classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k) :=
  ⟨generalKernelSet c r k G (keyVertices I_s I_t),
    subset_generalKernelSet_nonC2 c r k G (keyVertices I_s I_t),
    isInducedKernel_generalKernelSet hcol hr hminor hIs hIt hIs_card hIt_card,
    card_generalKernelSet_classC2_le hcol hr⟩

end KeyLemmaAndBoundC2

/-! ### 6. Main General Theorem (`\label{main-thm}`) -/

section MainGeneralTheorem

variable {V : Type*}

private lemma tokenJumpReachableWithin_of_subset_classC1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X I I_m : Finset V} (hIX : I ⊆ X)
    (hIm_sub : I_m ⊆ classC1 G X) (hI : G.IsIndepSet (I : Set V))
    (hIm : G.IsIndepSet (I_m : Set V)) (hcard : I.card = I_m.card) :
    TokenJumpReachableWithin G ((I ∪ I_m : Finset V) : Set V) I I_m := by
  suffices h_ind : ∀ n : ℕ, ∀ J : Finset V,
      J ⊆ I ∪ I_m → G.IsIndepSet (J : Set V) → J.card = I_m.card → (J \ I_m).card = n →
      TokenJumpReachableWithin G ((I ∪ I_m : Finset V) : Set V) J I_m from
    h_ind (I \ I_m).card I Finset.subset_union_left hI hcard rfl
  intro n; induction n with
  | zero =>
    intro J _ _ hJcard hsdiff
    rw [Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff)) hJcard.ge]; exact .refl
  | succ m ih =>
    intro J hJsub hJind hJcard hsdiff
    have hcard_J := Finset.card_sdiff_add_card_inter J I_m
    have hcard_Im := Finset.card_sdiff_add_card_inter I_m J; rw [Finset.inter_comm] at hcard_Im
    have hstep : ∃ v ∈ J \ I_m, ∃ w ∈ I_m \ J, ∀ u ∈ J.erase v, ¬ G.Adj u w := by
      by_cases hedge : ∃ v ∈ J \ I_m, ∃ w ∈ I_m \ J, G.Adj v w
      · obtain ⟨v, hv, w, hw, hvw⟩ := hedge
        refine ⟨v, hv, w, hw, fun u hu hadj ↦ ?_⟩
        obtain ⟨huv, huJ⟩ := Finset.mem_erase.mp hu
        have hwIm : w ∈ I_m := (Finset.mem_sdiff.mp hw).1
        by_cases huIm : u ∈ I_m
        · exact hIm huIm hwIm hadj.ne hadj
        · have huI : u ∈ I := (Finset.mem_union.mp (hJsub huJ)).resolve_right huIm
          have hvI : v ∈ I := (Finset.mem_union.mp (hJsub (Finset.mem_sdiff.mp hv).1)).resolve_right
            (Finset.mem_sdiff.mp hv).2
          have hpair : ({u, v} : Finset V) ⊆ xNbr G X w := fun z hz ↦ by
            rw [mem_xNbr_iff]
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ⟨hIX huI, hadj.symm⟩
            · rw [Finset.mem_singleton.mp hz']; exact ⟨hIX hvI, hvw.symm⟩
          have h2 : 2 ≤ (xNbr G X w).card := by
            simpa [Finset.card_pair huv] using Finset.card_le_card hpair
          have h1 : (xNbr G X w).card ≤ 1 := (mem_classC1_iff.mp (hIm_sub hwIm)).2; omega
      · push Not at hedge
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (J \ I_m).card by omega)
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (I_m \ J).card by omega)
        refine ⟨v, hv, w, hw, fun u hu hadj ↦ ?_⟩
        by_cases huIm : u ∈ I_m
        · exact hIm huIm (Finset.mem_sdiff.mp hw).1 hadj.ne hadj
        · exact hedge u (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hu).2, huIm⟩) w hw hadj
    obtain ⟨v, hv, w, hw, hno⟩ := hstep
    obtain ⟨hvJ, _⟩ := Finset.mem_sdiff.mp hv; obtain ⟨hwIm, hwJ⟩ := Finset.mem_sdiff.mp hw
    let J' : Finset V := insert w (J.erase v)
    have hJ'sub : J' ⊆ I ∪ I_m :=
      Finset.insert_subset (Finset.mem_union_right I hwIm) ((Finset.erase_subset v J).trans hJsub)
    have hJ'ind : G.IsIndepSet (J' : Set V) := isIndepSet_insert_erase hJind hno
    have hadj : TokenJumpAdj G J J' := TokenJumpAdj.of_insert_erase hJind hJ'ind hvJ hwJ
    exact (TokenJumpReachableWithin.single hadj (Finset.coe_subset.mpr hJsub)
      (Finset.coe_subset.mpr hJ'sub)).trans
      (ih J' hJ'sub hJ'ind (hadj.card_eq.symm.trans hJcard)
        (by rw [sdiff_insert_erase_eq hwIm, Finset.card_erase_of_mem hv, hsdiff]; omega))

private lemma exists_small_kernel_of_card_classC1_ge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {c k : ℕ} (hcol : G.Colorable c)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hC1 : c * k ≤ (classC1 G (keyVertices I_s I_t)).card) :
    ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ 3 * k := by
  set X := keyVertices I_s I_t
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · obtain ⟨C⟩ := hcol; have : IsEmpty V := ⟨fun v ↦ (C v).elim0⟩
    have hs0 := Finset.eq_empty_of_isEmpty I_s; have ht0 := Finset.eq_empty_of_isEmpty I_t
    exact ⟨∅, isInducedKernel_iff.mpr
      ⟨hs0 ▸ Finset.Subset.rfl, ht0 ▸ Finset.Subset.rfl, by rw [hs0, ht0]; simp⟩, by simp⟩
  · obtain ⟨I_m, hIm_sub, hIm_ind, hIm_card⟩ :=
      exists_subset_isIndepSet_card_eq_of_colorable hcol fun n hn ↦
        Nat.le_of_mul_le_mul_left (hC1.trans hn) hc_pos
    let S : Finset V := I_s ∪ I_t ∪ I_m
    have hIsX : I_s ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
    have hItX : I_t ⊆ X := by rw [show X = keyVertices I_s I_t from rfl, keyVertices_def]; simp
    have h1 : TokenJumpReachableWithin G (S : Set V) I_s I_m :=
      (tokenJumpReachableWithin_of_subset_classC1 hIsX hIm_sub hIs hIm_ind
        (hIs_card.trans hIm_card.symm)).mono_set (Finset.coe_subset.mpr
          (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
            Finset.subset_union_right))
    have h2 : TokenJumpReachableWithin G (S : Set V) I_t I_m :=
      (tokenJumpReachableWithin_of_subset_classC1 hItX hIm_sub hIt hIm_ind
        (hIt_card.trans hIm_card.symm)).mono_set (Finset.coe_subset.mpr
          (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
            Finset.subset_union_right))
    have hreach_S : TokenJumpReachableWithin G (S : Set V) I_s I_t := h1.trans h2.symm
    have hcard_S : S.card ≤ 3 * k := by
      have h1' := Finset.card_union_le (I_s ∪ I_t) I_m; have h2' := Finset.card_union_le I_s I_t
      dsimp only [S]; omega
    exact ⟨S, isInducedKernel_iff.mpr ⟨Finset.subset_union_left.trans Finset.subset_union_left,
      Finset.subset_union_right.trans Finset.subset_union_left,
      ⟨fun _ ↦ hreach_S, fun _ ↦ hreach_S.tokenJumpReachable⟩⟩, hcard_S⟩

private lemma card_le_partition_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X S : Finset V) :
    S.card ≤ X.card + (classC1 G X).card + (S ∩ classC2 G X).card + (classC3 G X).card := by
  have hcov : S ⊆ X ∪ classC1 G X ∪ (S ∩ classC2 G X) ∪ classC3 G X := fun v hv ↦ by
    by_cases hvX : v ∈ X
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvX))
    · rcases lt_or_ge (xNbr G X v).card 2 with hlt | hge
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_classC1_iff.mpr ⟨hvX, by omega⟩)))
      · rcases eq_or_lt_of_le hge with heq | hgt
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hv, mem_classC2_iff.mpr ⟨hvX, heq.symm⟩⟩))
        · exact Finset.mem_union_right _ (mem_classC3_iff.mpr ⟨hvX, by omega⟩)
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))

/-- Explicit linear-kernel multiplicative constant $f(r)$ for the unconditional $K_{3,r}$-minor-free
kernel theorem under standard Lean axioms. -/
def generalKernelConst (r : ℕ) : ℕ :=
  2 + (4 * r + 2) + 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2)) +
    (4 * r + 2) * (2 * (4 * r + 2 + 2 ^ (4 * r + 2)) * (4 * r - 1) + 1)

/-- Explicit unfolding of `generalKernelConst`. -/
theorem generalKernelConst_def (r : ℕ) :
    generalKernelConst r =
      2 + (4 * r + 2) + 2 * (r - 1) * (4 * r + 2 + 2 ^ (4 * r + 2)) +
        (4 * r + 2) * (2 * (4 * r + 2 + 2 ^ (4 * r + 2)) * (4 * r - 1) + 1) := by rfl

private lemma exists_linear_kernel_of_colorable_and_complexity [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I_s I_t : Finset V} {r k c B : ℕ}
    (hr : 1 ≤ r) (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hcol : G.Colorable c) (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k)
    (hN23 : numTwoClasses G (keyVertices I_s I_t) + numGeThreeClasses G (keyVertices I_s I_t) ≤
      B * k) (hc1 : 1 ≤ c) :
    ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧
      S.card ≤ (2 + c + (r - 1) * B + c * (B * (4 * r - 1) + 1)) * k := by
  set X := keyVertices I_s I_t
  by_cases hC1 : c * k ≤ (classC1 G X).card
  · obtain ⟨S, hker, hcard⟩ :=
      exists_small_kernel_of_card_classC1_ge hcol hIs hIt hIs_card hIt_card hC1
    exact ⟨S, hker, hcard.trans (Nat.mul_le_mul_right k (by omega))⟩
  · push Not at hC1
    obtain ⟨S, _, hker, hC2⟩ := lem_boundC2 hcol hr hminor hIs hIt hIs_card hIt_card
    have hX : X.card ≤ 2 * k := card_keyVertices_le_two_mul hIs_card hIt_card
    have hN2 : numTwoClasses G X ≤ B * k := (Nat.le_add_right _ _).trans hN23
    have hN3 : numGeThreeClasses G X ≤ B * k := (Nat.le_add_left _ _).trans hN23
    have hC3 : (classC3 G X).card ≤ (r - 1) * B * k :=
      (card_classC3_le hminor).trans ((Nat.mul_le_mul_left _ hN3).trans_eq (by ring))
    have hC2_k : (S ∩ classC2 G X).card ≤ c * (B * (4 * r - 1) + 1) * k :=
      hC2.trans ((Nat.mul_le_mul_left c
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hN2) k)).trans_eq (by ring))
    refine ⟨S, hker, ?_⟩
    calc S.card
        ≤ X.card + (classC1 G X).card + (S ∩ classC2 G X).card + (classC3 G X).card :=
          card_le_partition_inter G X S
      _ ≤ 2 * k + c * k + c * (B * (4 * r - 1) + 1) * k + (r - 1) * B * k := by omega
      _ = (2 + c + (r - 1) * B + c * (B * (4 * r - 1) + 1)) * k := by ring

/-- **Theorem `main-thm` (unconditional kernel form, under standard Lean axioms)**: for every
positive integer `r`, every finite $K_{3,r}$-minor-free graph `G`, and every pair of $k$-element
independent sets `I_s, I_t`, there exists an equivalent induced-subgraph kernel `S` of cardinality
at most `generalKernelConst r * k`. -/
theorem main_general_thm [Finite V]
    {G : SimpleGraph V} {I_s I_t : Finset V} {r k : ℕ}
    (hr : 1 ≤ r) (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k) :
    ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ generalKernelConst r * k := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  set M := 4 * r + 2 + 2 ^ (4 * r + 2)
  have hN23 : numTwoClasses G (keyVertices I_s I_t) + numGeThreeClasses G (keyVertices I_s I_t) ≤
      (2 * M) * k :=
    (numTwoClasses_add_numGeThreeClasses_le_of_not_isMinor_K3r hminor).trans
      ((Nat.mul_le_mul_left M (card_keyVertices_le_two_mul hIs_card hIt_card)).trans_eq (by ring))
  obtain ⟨S, hker, hcard⟩ := exists_linear_kernel_of_colorable_and_complexity hr hminor
    (colorable_of_not_isMinor_completeBipartiteGraph_fin3 hminor) hIs hIt hIs_card hIt_card hN23
    (by omega)
  exact ⟨S, hker, hcard.trans_eq (by rw [generalKernelConst_def]; ring)⟩

/-- **Theorem `main-thm` (unconditional dichotomy form, under standard Lean axioms)**: for every
positive integer `r`, every finite $K_{3,r}$-minor-free graph `G`, and every pair of $k$-element
independent sets `I_s, I_t`, either `I_s` and `I_t` are token-jump reachable or there exists an
equivalent induced-subgraph kernel `S` of cardinality at most `generalKernelConst r * k`. -/
theorem main_general_thm_dichotomy [Finite V]
    {G : SimpleGraph V} {I_s I_t : Finset V} {r k : ℕ}
    (hr : 1 ≤ r) (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hIs : G.IsIndepSet (I_s : Set V)) (hIt : G.IsIndepSet (I_t : Set V))
    (hIs_card : I_s.card = k) (hIt_card : I_t.card = k) :
    TokenJumpReachable G I_s I_t ∨
      ∃ S : Finset V, IsInducedKernel G I_s I_t S ∧ S.card ≤ generalKernelConst r * k :=
  Or.inr (main_general_thm hr hminor hIs hIt hIs_card hIt_card)

/-- Non-degenerate joint-hypothesis witness for `main_general_thm` on `pathGraph 4` (`r = 2`,
`k = 2`, `I_s = {0, 2} ≠ {1, 3} = I_t`), proved strictly under standard Lean axioms. -/
theorem nonvacuity_main_general_thm :
    ∃ (G : SimpleGraph (Fin 4)) (I_s I_t S : Finset (Fin 4)),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 2)) G ∧
      G.IsIndepSet (I_s : Set (Fin 4)) ∧ G.IsIndepSet (I_t : Set (Fin 4)) ∧
      I_s.card = 2 ∧ I_t.card = 2 ∧ I_s ≠ I_t ∧
      TokenJumpReachable G I_s I_t ∧
      IsInducedKernel G I_s I_t S ∧ S.card ≤ generalKernelConst 2 * 2 := by
  let G := pathGraph 4
  let I_s : Finset (Fin 4) := {0, 2}
  let I_t : Finset (Fin 4) := {1, 3}
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj 0 1 := by simp [G, pathGraph_adj]
    rwa [h] at hadj
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hnot : ¬ G.Adj 0 2 := by simp [G, pathGraph_adj]
    rw [h] at hnot; exact hnot (by decide)
  have hnot_minor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 2)) G := fun h ↦ by
    obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp h
    let f : Fin 3 ⊕ Fin 2 → Fin 4 := fun u ↦ (hB.nonempty u).some
    have hfinj : Function.Injective f := fun u v huv ↦ by
      by_contra hne
      have hu : f u ∈ B u := (hB.nonempty u).some_mem
      have hv : f v ∈ B v := (hB.nonempty v).some_mem
      rw [← huv] at hv
      exact Set.disjoint_left.mp (hB.disjoint hne) hu hv
    have hle := Fintype.card_le_of_injective f hfinj
    simp at hle
  have hIs : G.IsIndepSet (I_s : Set (Fin 4)) := by decide
  have hIm : G.IsIndepSet (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by decide
  have hIt : G.IsIndepSet (I_t : Set (Fin 4)) := by decide
  have hr1 : TokenJumpAdj G I_s {0, 3} :=
    tokenJumpAdj_iff_insert_erase.mpr ⟨hIs, hIm, 2, by decide, 3, by decide, by decide⟩
  have hr2 : TokenJumpAdj G {0, 3} I_t :=
    tokenJumpAdj_iff_insert_erase.mpr ⟨hIm, hIt, 0, by decide, 1, by decide, by decide⟩
  obtain ⟨S, hker, hcard⟩ := main_general_thm (r := 2) (k := 2) (by decide) hnot_minor hIs hIt
    (by decide) (by decide)
  exact ⟨G, I_s, I_t, S, hne_bot, hne_top, hnot_minor, hIs, hIt, by decide, by decide, by decide,
    (TokenJumpReachable.single hr1).trans (.single hr2), hker, hcard⟩

end MainGeneralTheorem

end Papers.arxiv_2506_03319
