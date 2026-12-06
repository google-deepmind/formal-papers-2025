module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.BarTableaux
public import Papers.arxiv_2510_12723.HEPMarkedH
public import Papers.arxiv_2510_12723.HEPRecursions
public import Papers.arxiv_2510_12723.PSymBasis
import Mathlib.Data.List.TakeWhile
import Papers.arxiv_2510_12723.HEPStackSlash

/-!
# Marked Strict Bar-Tableau Involution, `P` in `E`, Erratum #1, and `Ω` on `H`/`E`

Formalizes Remark `rem:omega` (`psymTM_draft7.tex`, lines 575–579), Part 1(2) of Section 3.3
(`ssec:P-HE`, lines 621–645), and Erratum #1 (`d = 0` failure of `prop:P-H,P-E`) of
`arXiv:2510.12723v1` inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms.
(Part 1(1), `P` in `H`, lives in `HEPMarkedH.lean`.)
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

private theorem neg_one_pow_succ {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ (k + 1) = - (-1 : R) ^ k := by rw [pow_succ, mul_neg_one]

/-! ### Part 1(2): Involution `markedCompSbtInv` ($\sigma^P_E$) and `P` in `E` (`0 < d`) -/

private def markedSbtGroups (B : Bar) : List (List Bar) → List (List Bar)
  | [] => []
  | [g] => if 1 < g.length ∧ B ∈ g then [g.erase B, [B]] else [g]
  | g₁ :: g₂ :: gs =>
      if 1 < g₁.length ∧ B ∈ g₁ then g₁.erase B :: [B] :: g₂ :: gs
      else if g₂ = [B] ∧ B ∉ g₁ then insertBarLt B g₁ :: gs
      else g₁ :: markedSbtGroups B (g₂ :: gs)

private theorem markedSbtGroups_ne_nil (B : Bar) :
    ∀ gs : List (List Bar), gs ≠ [] → markedSbtGroups B gs ≠ []
  | [], h => absurd rfl h
  | [_], _ => by dsimp only [markedSbtGroups]; split_ifs <;> simp
  | _ :: _ :: _, _ => by dsimp only [markedSbtGroups]; split_ifs <;> simp

private theorem markedSbtGroups_invariant (B : Bar) :
    ∀ gs : List (List Bar), (∀ g ∈ gs, g ≠ []) → (∀ g ∈ gs, g.Pairwise (· < ·)) →
      (∀ g ∈ markedSbtGroups B gs, g ≠ []) ∧
        (∀ g ∈ markedSbtGroups B gs, g.Pairwise (· < ·))
  | [], hne, hs => ⟨hne, hs⟩
  | [g], hne, hs => by
    have hg := hs g List.mem_cons_self
    dsimp only [markedSbtGroups]; split_ifs with h
    · have he_ne : g.erase B ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_erase_of_mem h.2]; omega
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hx <;> rcases hx with rfl | rfl
      exacts [he_ne, List.cons_ne_nil _ _, hg.sublist List.erase_sublist,
        List.pairwise_singleton _ _]
    · exact ⟨hne, hs⟩
  | g₁ :: g₂ :: gs, hne, hs => by
    have hg₁ := hs g₁ List.mem_cons_self
    dsimp only [markedSbtGroups]; split_ifs with h1 h2
    · have he_ne : g₁.erase B ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_erase_of_mem h1.2]; omega
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> simp only [List.mem_cons] at hx <;>
        rcases hx with rfl | rfl | rfl | hx
      exacts [he_ne, List.cons_ne_nil _ _, hne _ (by simp), hne _ (by simp [hx]),
        hg₁.sublist List.erase_sublist, List.pairwise_singleton _ _,
        hs _ (by simp), hs _ (by simp [hx])]
    · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> simp only [List.mem_cons] at hx <;>
        rcases hx with rfl | hx
      exacts [List.ne_nil_of_length_pos (insertBarLt_perm.length_eq ▸ Nat.succ_pos _),
        hne _ (by simp [hx]), insertBarLt_pairwise hg₁ h2.2, hs _ (by simp [hx])]
    · have ih := markedSbtGroups_invariant B (g₂ :: gs)
        (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> simp only [List.mem_cons] at hx <;>
        rcases hx with rfl | hx
      exacts [hne _ List.mem_cons_self, ih.1 _ hx, hg₁, ih.2 _ hx]

private theorem markedSbtGroups_flatten_perm (B : Bar) :
    ∀ gs : List (List Bar), (markedSbtGroups B gs).flatten.Perm gs.flatten
  | [] => List.Perm.refl _
  | [g] => by
    dsimp only [markedSbtGroups]; split_ifs with h
    · simpa using (List.perm_append_comm.trans (List.perm_cons_erase h.2).symm)
    · exact List.Perm.refl _
  | g₁ :: g₂ :: gs => by
    dsimp only [markedSbtGroups]; split_ifs with h1 h2
    · simp only [List.flatten_cons]
      have hp : (g₁.erase B ++ [B]).Perm g₁ :=
        List.perm_append_comm.trans (List.perm_cons_erase h1.2).symm
      simpa [List.append_assoc] using hp.append (List.Perm.refl (g₂ ++ gs.flatten))
    · rw [h2.1]; simp only [List.flatten_cons, List.singleton_append]
      have hp : (insertBarLt B g₁).Perm (g₁ ++ [B]) :=
        insertBarLt_perm.trans (List.perm_append_comm (l₁ := [B]))
      simpa [List.append_assoc] using hp.append (List.Perm.refl gs.flatten)
    · simp only [List.flatten_cons]
      exact List.Perm.append (List.Perm.refl _) (markedSbtGroups_flatten_perm B (g₂ :: gs))

private theorem markedSbtGroups_last_mem (B : Bar) :
    ∀ (gs : List (List Bar)) (hne : gs ≠ []),
      B ∈ gs.getLast hne → B ∈ (markedSbtGroups B gs).getLast (markedSbtGroups_ne_nil B gs hne)
  | [], hne, _ => absurd rfl hne
  | [g], _, hB => by
    dsimp only [markedSbtGroups]; split_ifs with h
    · simp [List.getLast_cons]
    · simpa using hB
  | g₁ :: g₂ :: gs, _, hB => by
    have hB' : B ∈ (g₂ :: gs).getLast (List.cons_ne_nil _ _) := by
      simpa [List.getLast_cons] using hB
    dsimp only [markedSbtGroups]; split_ifs with h1 h2
    · simp [List.getLast_cons, hB']
    · cases gs with
      | nil =>
        simp only [List.getLast_singleton]
        exact insertBarLt_perm.mem_iff.mpr List.mem_cons_self
      | cons _ _ => simp only [List.getLast_cons (List.cons_ne_nil _ _)] at hB' ⊢; exact hB'
    · have ih := markedSbtGroups_last_mem B (g₂ :: gs) (List.cons_ne_nil _ _) hB'
      have hne' := markedSbtGroups_ne_nil B (g₂ :: gs) (List.cons_ne_nil _ _)
      simpa [List.getLast_cons hne'] using ih

private theorem markedSbtGroups_head_eq_singleton (B : Bar) :
    ∀ (gs : List (List Bar)) (hne : gs ≠ []),
      (∀ g ∈ gs, g ≠ []) → (∀ g ∈ gs, g.Pairwise (· < ·)) →
      (markedSbtGroups B gs).head (markedSbtGroups_ne_nil B gs hne) = [B] →
      gs.head hne = [B]
  | [], hne, _, _, _ => absurd rfl hne
  | [g], _, _, hs, hhead => by
    dsimp only [markedSbtGroups] at hhead; split_ifs at hhead with h
    · rw [List.head_cons] at hhead
      exact absurd (hhead ▸ List.mem_cons_self)
        (notMem_erase_of_pairwise (hs g List.mem_cons_self) B)
    · exact hhead
  | g₁ :: g₂ :: gs, _, hne', hs, hhead => by
    dsimp only [markedSbtGroups] at hhead; split_ifs at hhead with h1 h2
    · rw [List.head_cons] at hhead
      exact absurd (hhead ▸ List.mem_cons_self)
        (notMem_erase_of_pairwise (hs g₁ List.mem_cons_self) B)
    · rw [List.head_cons] at hhead
      have hlen := congrArg List.length hhead
      rw [insertBarLt_perm.length_eq, List.length_cons, List.length_singleton] at hlen
      have := List.length_pos_iff_ne_nil.mpr (hne' g₁ List.mem_cons_self); omega
    · exact hhead

private theorem markedSbtGroups_involutive (B : Bar) :
    ∀ gs : List (List Bar), (∀ g ∈ gs, g ≠ []) → (∀ g ∈ gs, g.Pairwise (· < ·)) →
      markedSbtGroups B (markedSbtGroups B gs) = gs
  | [], _, _ => rfl
  | [g], _, hs => by
    have hg := hs g List.mem_cons_self
    dsimp only [markedSbtGroups]; split_ifs with h
    · have hnot : B ∉ g.erase B := notMem_erase_of_pairwise hg B
      dsimp only [markedSbtGroups]
      rw [ite_eq_right (fun h' ↦ hnot h'.2), ite_eq_left ⟨rfl, hnot⟩, insertBarLt_erase_eq hg h.2]
    · simp [markedSbtGroups, h]
  | g₁ :: g₂ :: gs, hne, hs => by
    have hg₁ := hs g₁ List.mem_cons_self
    dsimp only [markedSbtGroups]; split_ifs with h1 h2
    · have hnot : B ∉ g₁.erase B := notMem_erase_of_pairwise hg₁ B
      dsimp only [markedSbtGroups]
      rw [ite_eq_right (fun h' ↦ hnot h'.2), ite_eq_left ⟨rfl, hnot⟩, insertBarLt_erase_eq hg₁ h1.2]
    · have hlen1 : 1 < (insertBarLt B g₁).length := by
        rw [insertBarLt_perm.length_eq, List.length_cons]
        have := List.length_pos_iff_ne_nil.mpr (hne g₁ List.mem_cons_self); omega
      have hmem1 : B ∈ insertBarLt B g₁ := List.mem_append_right _ List.mem_cons_self
      cases gs with
      | nil =>
        dsimp only [markedSbtGroups]
        rw [ite_eq_left ⟨hlen1, hmem1⟩, erase_insertBarLt_eq, h2.1]
      | cons _ _ =>
        dsimp only [markedSbtGroups]
        rw [ite_eq_left ⟨hlen1, hmem1⟩, erase_insertBarLt_eq, h2.1]
    · have hne2 : ∀ g ∈ g₂ :: gs, g ≠ [] := fun g hg ↦ hne g (List.mem_cons_of_mem _ hg)
      have hs2 : ∀ g ∈ g₂ :: gs, g.Pairwise (· < ·) := fun g hg ↦ hs g (List.mem_cons_of_mem _ hg)
      have hm_ne := markedSbtGroups_ne_nil B (g₂ :: gs) (List.cons_ne_nil _ _)
      obtain ⟨g₂', gs', hcons⟩ := List.exists_cons_of_ne_nil hm_ne
      have ih := markedSbtGroups_involutive B (g₂ :: gs) hne2 hs2
      have hnot2 : ¬ (g₂' = [B] ∧ B ∉ g₁) := by
        rintro ⟨rfl, hnotB⟩
        have hhead : (markedSbtGroups B (g₂ :: gs)).head hm_ne = [B] := by simp [hcons]
        have hg₂ := markedSbtGroups_head_eq_singleton B (g₂ :: gs)
          (List.cons_ne_nil _ _) hne2 hs2 hhead
        rw [List.head_cons] at hg₂; exact h2 ⟨hg₂, hnotB⟩
      rw [hcons]; dsimp only [markedSbtGroups]
      rw [ite_eq_right h1, ite_eq_right hnot2, ← hcons, ih]

private theorem markedSbtGroups_length (B : Bar) :
    ∀ gs : List (List Bar), markedSbtGroups B gs = gs ∨
      ((markedSbtGroups B gs).length = gs.length + 1 ∨
        gs.length = (markedSbtGroups B gs).length + 1)
  | [] => Or.inl rfl
  | [g] => by dsimp only [markedSbtGroups]; split_ifs <;> simp
  | g₁ :: g₂ :: gs => by
    dsimp only [markedSbtGroups]; split_ifs with h1 h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · rcases markedSbtGroups_length B (g₂ :: gs) with heq | hlen | hlen
      · exact Or.inl (by simp [heq])
      · exact Or.inr (Or.inl (by simp [hlen]))
      · exact Or.inr (Or.inr (by simp [hlen]))

private theorem markedSbtGroups_fixed_iff (B : Bar) :
    ∀ (gs : List (List Bar)) (hne : gs ≠ []), (∀ g ∈ gs, g ≠ []) →
      B ∈ gs.getLast hne → (markedSbtGroups B gs = gs ↔ ∀ g ∈ gs, g = [B])
  | [], hne, _, _ => absurd rfl hne
  | [g], _, hmem, hlast => by
    have hBg : B ∈ g := by simpa using hlast
    have hgne : g ≠ [] := hmem g List.mem_cons_self
    dsimp only [markedSbtGroups]; split_ifs with h
    · refine ⟨fun heq ↦ by have := congrArg List.length heq; simp at this, fun hall ↦ ?_⟩
      have hgb := hall g List.mem_cons_self; subst hgb; simp at h
    · refine ⟨fun _ x hx ↦ ?_, fun _ ↦ rfl⟩
      rw [List.mem_singleton.mp hx]
      have hlen1 : g.length = 1 := by
        have hpos := List.length_pos_iff_ne_nil.mpr hgne
        by_contra hne1; exact h ⟨by omega, hBg⟩
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen1
      rw [List.mem_singleton.mp hBg]
  | g₁ :: g₂ :: gs, _, hmem, hlast => by
    have hB2 : B ∈ (g₂ :: gs).getLast (List.cons_ne_nil _ _) := by
      simpa [List.getLast_cons] using hlast
    have ih := markedSbtGroups_fixed_iff B (g₂ :: gs) (List.cons_ne_nil _ _)
      (fun g hg ↦ hmem g (List.mem_cons_of_mem _ hg)) hB2
    have hg₁ne : g₁ ≠ [] := hmem g₁ List.mem_cons_self
    dsimp only [markedSbtGroups]; split_ifs with h1 h2
    · refine ⟨fun heq ↦ by have := congrArg List.length heq; simp at this, fun hall ↦ ?_⟩
      have hg1 := hall g₁ List.mem_cons_self; subst hg1; simp at h1
    · refine ⟨fun heq ↦ by have := congrArg List.length heq; simp at this, fun hall ↦ ?_⟩
      have hg1 := hall g₁ List.mem_cons_self; subst hg1; exact absurd List.mem_cons_self h2.2
    · simp only [List.cons.injEq, true_and, ih]
      refine ⟨fun hall g hg ↦ ?_, fun hall g hg ↦ hall g (List.mem_cons_of_mem _ hg)⟩
      rcases List.mem_cons.mp hg with h_eq | hg'
      · rw [h_eq]
        have hg₂ : g₂ = [B] := hall g₂ List.mem_cons_self
        have hBg₁ : B ∈ g₁ := Classical.byContradiction fun hn ↦ h2 ⟨hg₂, hn⟩
        have hlen1 : g₁.length = 1 := by
          have hpos := List.length_pos_iff_ne_nil.mpr hg₁ne
          by_contra hne1; exact h1 ⟨by omega, hBg₁⟩
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen1
        rw [List.mem_singleton.mp hBg₁]
      · exact hall g hg'

private structure MarkedSBTGroups (d : ℕ) where
  groups : List (List Bar)
  ne_nil : groups ≠ []
  mem_ne : ∀ g ∈ groups, g ≠ []
  sorted : ∀ g ∈ groups, g.Pairwise (· < ·)
  sum_len : (groups.flatten.map Bar.lenNat).sum = d
  mark : CellMark (groups.getLast ne_nil)

private theorem markedSBTGroups_ext {d : ℕ} {G₁ G₂ : MarkedSBTGroups d}
    (hgs : G₁.groups = G₂.groups) (hr : G₁.mark.row = G₂.mark.row)
    (hc : G₁.mark.col = G₂.mark.col) : G₁ = G₂ := by
  rcases G₁ with ⟨gs₁, _, _, _, _, ⟨r₁, _, c₁, _⟩⟩
  rcases G₂ with ⟨gs₂, _, _, _, _, ⟨r₂, _, c₂, _⟩⟩
  dsimp only at hgs hr hc; subst hgs hr hc; rfl

private def sbtGroupsOfMarked {d : ℕ}
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) : MarkedSBTGroups d :=
  let gs := List.ofFn fun i : Fin (PolyComp.ofComposition x.1).blocks.length ↦
    (x.2.toPSBT i).toWBT.bars
  have hpos : 0 < (PolyComp.ofComposition x.1).blocks.length := x.2.toMarkedPWBT.blocks_pos
  have hne : gs ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; exact hpos.ne'
  have hmem : ∀ g ∈ gs, g ≠ [] := fun g hg ↦ by
    rw [List.mem_ofFn] at hg; rcases hg with ⟨i, rfl⟩
    exact (x.2.toPSBT i).toWBT.bars_nonempty_of_pos
      ((PolyComp.ofComposition x.1).blocks[i.1].deg.pos)
  have hsrt : ∀ g ∈ gs, g.Pairwise (· < ·) := fun g hg ↦ by
    rw [List.mem_ofFn] at hg; rcases hg with ⟨i, rfl⟩
    exact (WBT.isStrict_iff _).mp (x.2.toPSBT i).strict
  have hsum : (gs.flatten.map Bar.lenNat).sum = d := by
    rw [List.map_flatten, List.sum_flatten]
    simp only [gs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      fun i ↦ (x.2.toPSBT i).toWBT.sum_len]
    have hlen : (PolyComp.ofComposition x.1).blocks.length = x.1.blocks.length := by
      simp [PolyComp.ofComposition_blocks]
    have h1 : ∀ i : Fin (PolyComp.ofComposition x.1).blocks.length,
        ((PolyComp.ofComposition x.1).blocks[i.1].deg : ℕ) =
          x.1.blocks[i.1]'(hlen ▸ i.2) := fun i ↦ by
      simp [PolyComp.ofComposition_blocks]
    simp only [h1]
    have hblk : (∑ i : Fin (PolyComp.ofComposition x.1).blocks.length,
        x.1.blocks[i.1]'(hlen ▸ i.2)) = x.1.blocks.sum := by
      rw [← List.sum_ofFn (f := fun i : Fin (PolyComp.ofComposition x.1).blocks.length ↦
          x.1.blocks[i.1]'(hlen ▸ i.2)),
        show (List.ofFn fun i : Fin (PolyComp.ofComposition x.1).blocks.length ↦
          x.1.blocks[i.1]'(hlen ▸ i.2)) = x.1.blocks from
          List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp]
    exact hblk.trans x.1.blocks_sum
  have hlast : gs.getLast hne = x.2.toPSBT.toPWBT.lastBars := by
    rw [List.getLast_eq_getElem hne, PWBT.lastBars_def, dite_eq_left hpos, PSBT.toPWBT_apply]
    simp only [gs, List.length_ofFn, List.getElem_ofFn]
  have hrow : x.2.mark.row < (gs.getLast hne).length := by rw [hlast]; exact x.2.mark.row_lt
  ⟨gs, hne, hmem, hsrt, hsum, mkCellMark x.2.mark x.2.mark.row hrow
    ((getElem_congr hlast rfl hrow x.2.mark.row_lt).trans x.2.mark.bar_def.symm)⟩

private def markedOfSbtGroups {d : ℕ} (G : MarkedSBTGroups d) :
    (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α) :=
  let α : Composition d :=
    { blocks := G.groups.map fun g ↦ (g.map Bar.lenNat).sum
      blocks_pos := fun {k} hk ↦ by
        rw [List.mem_map] at hk; rcases hk with ⟨g, hg, rfl⟩
        obtain ⟨b, _, hgb⟩ := List.exists_cons_of_ne_nil (G.mem_ne g hg)
        rw [hgb, List.map_cons, List.sum_cons]; exact Nat.add_pos_left b.lenNat_pos _
      blocks_sum := by
        change (G.groups.map (List.sum ∘ List.map Bar.lenNat)).sum = d
        rw [← List.map_map, ← List.sum_flatten, ← List.map_flatten]; exact G.sum_len }
  have hlen : (PolyComp.ofComposition α).blocks.length = G.groups.length := by
    simp [PolyComp.ofComposition_blocks, α]
  let P : PSBT (PolyComp.ofComposition α) := ⟨fun i ↦
    ⟨⟨G.groups[i.1]'(hlen ▸ i.2), (G.sorted _ (List.getElem_mem _)).imp le_of_lt, by
      simp [PolyComp.ofComposition_blocks, α]⟩,
      (WBT.isStrict_iff _).mpr (G.sorted _ (List.getElem_mem _))⟩⟩
  have hpos : 0 < (PolyComp.ofComposition α).blocks.length := by
    rw [hlen]; exact List.length_pos_iff_ne_nil.mpr G.ne_nil
  have hlast : P.toPWBT.lastBars = G.groups.getLast G.ne_nil := by
    rw [PWBT.lastBars_def, dite_eq_left hpos, PSBT.toPWBT_apply, List.getLast_eq_getElem G.ne_nil]
    exact getElem_congr rfl (congrArg (· - 1) hlen) _ _
  have hrow : G.mark.row < P.toPWBT.lastBars.length := by rw [hlast]; exact G.mark.row_lt
  ⟨α, ⟨P, mkCellMark G.mark G.mark.row hrow
    ((getElem_congr hlast rfl hrow G.mark.row_lt).trans G.mark.bar_def.symm)⟩⟩

private def markedSbtGroupsEquiv (d : ℕ) :
    ((α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) ≃ MarkedSBTGroups d where
  toFun := sbtGroupsOfMarked
  invFun := markedOfSbtGroups
  left_inv x := by
    have hblks : ((sbtGroupsOfMarked x).groups.map fun g ↦ (g.map Bar.lenNat).sum) =
        x.1.blocks := by
      refine List.ext_getElem (by simp [sbtGroupsOfMarked, PolyComp.ofComposition_blocks])
        fun i _ hi2 ↦ ?_
      have hi_p : i < (PolyComp.ofComposition x.1).blocks.length := by
        simpa [PolyComp.ofComposition_blocks] using hi2
      simp only [sbtGroupsOfMarked, List.getElem_map, List.getElem_ofFn]
      rw [(x.2.toPSBT ⟨i, hi_p⟩).toWBT.sum_len]; simp [PolyComp.ofComposition_blocks]
    have hα : (markedOfSbtGroups (sbtGroupsOfMarked x)).1 = x.1 := Composition.ext hblks
    refine sigmaMarkedPSBT_ext hα (fun i ↦ ?_) rfl rfl
    simp [markedOfSbtGroups, sbtGroupsOfMarked]
  right_inv G := markedSBTGroups_ext (by
    refine List.ext_getElem (by simp [markedOfSbtGroups, sbtGroupsOfMarked,
      PolyComp.ofComposition_blocks]) fun i _ _ ↦ ?_
    simp [markedOfSbtGroups, sbtGroupsOfMarked]) rfl rfl

private theorem sbtGroupsOfMarked_length {d : ℕ}
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    (sbtGroupsOfMarked x).groups.length = x.1.length := by
  simp [sbtGroupsOfMarked, PolyComp.ofComposition_blocks, Composition.length]

private theorem sbtGroupsOfMarked_totalBars {d : ℕ}
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    (sbtGroupsOfMarked x).groups.flatten.length = x.2.toPSBT.totalBars := by
  rw [PSBT.totalBars_def]
  simp [sbtGroupsOfMarked, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private theorem sbtGroupsOfMarked_monom {d : ℕ}
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    ((sbtGroupsOfMarked x).groups.flatten.map Bar.monom).sum = x.2.monom := by
  rw [MarkedPSBT.monom_def, PSBT.monom_def]
  simp only [sbtGroupsOfMarked, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SBT.monom_def, WBT.monom_def,
    PolyComp.ofComposition_isSquarefree x.1 _ (List.getElem_mem i.2),
    PNat.val_ofNat, one_smul]

private def markedSBTGroupsInv {d : ℕ} (G : MarkedSBTGroups d) : MarkedSBTGroups d :=
  let B := G.mark.bar
  let gs' := markedSbtGroups B G.groups
  have hgs'_ne : gs' ≠ [] := markedSbtGroups_ne_nil B G.groups G.ne_nil
  have hinv := markedSbtGroups_invariant B G.groups G.mem_ne G.sorted
  have hsum : (gs'.flatten.map Bar.lenNat).sum = d :=
    ((markedSbtGroups_flatten_perm B G.groups).map Bar.lenNat).sum_eq.trans G.sum_len
  have hBmem : B ∈ gs'.getLast hgs'_ne := markedSbtGroups_last_mem B G.groups G.ne_nil (by
    dsimp only [B]; rw [CellMark.bar_def]; exact List.getElem_mem G.mark.row_lt)
  let r' := (gs'.getLast hgs'_ne).idxOf B
  have hr' : r' < (gs'.getLast hgs'_ne).length := List.idxOf_lt_length_iff.mpr hBmem
  have hbar' : (gs'.getLast hgs'_ne)[r']'hr' = B := List.getElem_idxOf hr'
  ⟨gs', hgs'_ne, hinv.1, hinv.2, hsum, mkCellMark G.mark r' hr' hbar'⟩

private theorem markedSBTGroupsInv_bar {d : ℕ} (G : MarkedSBTGroups d) :
    (markedSBTGroupsInv G).mark.bar = G.mark.bar := by
  rw [CellMark.bar_def]; exact List.getElem_idxOf _

private theorem markedSBTGroupsInv_involutive {d : ℕ} (G : MarkedSBTGroups d) :
    markedSBTGroupsInv (markedSBTGroupsInv G) = G := by
  have hB : (markedSBTGroupsInv G).mark.bar = G.mark.bar := markedSBTGroupsInv_bar G
  have hgs'' : (markedSBTGroupsInv (markedSBTGroupsInv G)).groups = G.groups := by
    change markedSbtGroups (markedSBTGroupsInv G).mark.bar (markedSbtGroups G.mark.bar G.groups) = _
    rw [hB]; exact markedSbtGroups_involutive G.mark.bar G.groups G.mem_ne G.sorted
  refine markedSBTGroups_ext hgs'' ?_ rfl
  have hnodup : (G.groups.getLast G.ne_nil).Nodup :=
    (G.sorted _ (List.getLast_mem G.ne_nil)).imp ne_of_lt
  have hlast := getLast_eq_of_eq hgs'' (markedSBTGroupsInv (markedSBTGroupsInv G)).ne_nil G.ne_nil
  have hbar2 : (markedSBTGroupsInv (markedSBTGroupsInv G)).mark.bar = G.mark.bar :=
    (markedSBTGroupsInv_bar _).trans hB
  exact (cellMark_row_eq_of_nodup hnodup hlast.symm hbar2.symm).symm

private theorem markedSBTGroupsInv_monom {d : ℕ} (G : MarkedSBTGroups d) :
    ((markedSBTGroupsInv G).groups.flatten.map Bar.monom).sum =
      (G.groups.flatten.map Bar.monom).sum :=
  ((markedSbtGroups_flatten_perm G.mark.bar G.groups).map Bar.monom).sum_eq

private theorem markedSBTGroupsInv_totalBars {d : ℕ} (G : MarkedSBTGroups d) :
    (markedSBTGroupsInv G).groups.flatten.length = G.groups.flatten.length :=
  (markedSbtGroups_flatten_perm G.mark.bar G.groups).length_eq

private theorem markedSBTGroupsInv_length_ne {d : ℕ} {G : MarkedSBTGroups d}
    (h : markedSBTGroupsInv G ≠ G) :
    (markedSBTGroupsInv G).groups.length = G.groups.length + 1 ∨
      G.groups.length = (markedSBTGroupsInv G).groups.length + 1 := by
  rcases markedSbtGroups_length G.mark.bar G.groups with heq | h1 | h2
  · exfalso; apply h
    have hnodup : (G.groups.getLast G.ne_nil).Nodup :=
      (G.sorted _ (List.getLast_mem G.ne_nil)).imp ne_of_lt
    have hlast := getLast_eq_of_eq heq (markedSBTGroupsInv G).ne_nil G.ne_nil
    exact markedSBTGroups_ext heq
      (cellMark_row_eq_of_nodup hnodup hlast.symm (markedSBTGroupsInv_bar G).symm).symm rfl
  · exact Or.inl h1
  · exact Or.inr h2

private theorem markedSBTGroupsInv_fixed_iff {d : ℕ} (G : MarkedSBTGroups d) :
    markedSBTGroupsInv G = G ↔ ∀ g ∈ G.groups, g = [G.mark.bar] := by
  constructor
  · intro hfix
    have heq : markedSbtGroups G.mark.bar G.groups = G.groups :=
      congrArg MarkedSBTGroups.groups hfix
    exact (markedSbtGroups_fixed_iff G.mark.bar G.groups G.ne_nil G.mem_ne
      (by rw [CellMark.bar_def]; exact List.getElem_mem G.mark.row_lt)).mp heq
  · intro hall
    have hgs : markedSbtGroups G.mark.bar G.groups = G.groups :=
      (markedSbtGroups_fixed_iff G.mark.bar G.groups G.ne_nil G.mem_ne
        (by rw [CellMark.bar_def]; exact List.getElem_mem G.mark.row_lt)).mpr hall
    have hlast : G.groups.getLast G.ne_nil = [G.mark.bar] := hall _ (List.getLast_mem G.ne_nil)
    have hlast' : (markedSBTGroupsInv G).groups.getLast (markedSBTGroupsInv G).ne_nil =
        [G.mark.bar] := (getLast_eq_of_eq hgs _ _).trans hlast
    have hr1 : (markedSBTGroupsInv G).mark.row = 0 := by
      have hlt := (markedSBTGroupsInv G).mark.row_lt
      have hlen : ((markedSBTGroupsInv G).groups.getLast (markedSBTGroupsInv G).ne_nil).length =
          1 := congrArg List.length hlast'
      omega
    have hr2 : G.mark.row = 0 := by
      have hlt := G.mark.row_lt; have hlen : (G.groups.getLast G.ne_nil).length = 1 :=
        congrArg List.length hlast
      omega
    exact markedSBTGroups_ext hgs (hr1.trans hr2.symm) rfl

private def markedSBTGroupsFixedEquiv (d : ℕ) (hd : 0 < d) :
    {G : MarkedSBTGroups d // markedSBTGroupsInv G = G} ≃ MarkedRBT d where
  toFun x :=
    let G := x.1; have hall := (markedSBTGroupsInv_fixed_iff G).mp x.2
    let B := G.mark.bar
    have hgs_eq : G.groups = List.replicate G.groups.length [B] :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hfl_eq : G.groups.flatten = List.replicate G.groups.length B := by
      rw [hgs_eq, List.flatten_replicate_singleton]; simp
    let R : RBT d :=
      ⟨⟨G.groups.flatten, hfl_eq ▸ List.pairwise_replicate.mpr (Or.inr le_rfl), G.sum_len⟩,
        (WBT.isRect_iff _).mpr fun a ha b hb ↦ by
          change a ∈ G.groups.flatten at ha; change b ∈ G.groups.flatten at hb
          rw [hfl_eq] at ha hb
          exact (List.eq_of_mem_replicate ha).trans (List.eq_of_mem_replicate hb).symm⟩
    have hmb : R.markBound = B.lenNat := by
      have hpos : 0 < G.groups.length := List.length_pos_iff_ne_nil.mpr G.ne_nil
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [RBT.markBound_def, show R.toWBT.bars = G.groups.flatten from rfl, hfl_eq, hk,
        List.replicate_succ]
    ⟨R, ⟨G.mark.col, by rw [hmb]; change G.mark.col < G.mark.bar.lenNat; rw [CellMark.bar_def]
                        exact G.mark.col_lt⟩⟩
  invFun M :=
    let bars := M.toRBT.toWBT.bars
    have hne : bars ≠ [] := M.toRBT.toWBT.bars_nonempty_of_pos hd
    let B := bars.head hne
    have hbars_eq : bars = List.replicate bars.length B :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
        (WBT.isRect_iff _).mp M.toRBT.isRect x hx B (List.head_mem hne)⟩
    let gs := List.replicate bars.length [B]
    have hmem : ∀ g ∈ gs, g ≠ [] := fun g hg ↦ by rw [List.eq_of_mem_replicate hg]; simp
    have hsrt : ∀ g ∈ gs, g.Pairwise (· < ·) := fun g hg ↦ by
      rw [List.eq_of_mem_replicate hg]; exact List.pairwise_singleton _ _
    have hsum : (gs.flatten.map Bar.lenNat).sum = d := by
      rw [List.flatten_replicate_singleton, ← hbars_eq]; exact M.toRBT.toWBT.sum_len
    have hne_gs : gs ≠ [] := by simp [gs, hne]
    have hlast : gs.getLast hne_gs = [B] := List.eq_of_mem_replicate (List.getLast_mem hne_gs)
    have hrow : 0 < (gs.getLast hne_gs).length := by rw [hlast]; simp
    have hmb : M.toRBT.markBound = ((gs.getLast hne_gs)[0]'hrow).lenNat := by
      cases hb : bars with
      | nil => exact absurd hb hne
      | cons b bs =>
        rw [RBT.markBound_def, show M.toRBT.toWBT.bars = bars from rfl, hb]
        have h0 := getElem_congr hlast rfl hrow (by simp)
        simpa [B, hb] using congrArg Bar.lenNat h0.symm
    let G : MarkedSBTGroups d := ⟨gs, hne_gs, hmem, hsrt, hsum, ⟨0, hrow, M.mark.1, hmb ▸ M.mark.2⟩⟩
    ⟨G, (markedSBTGroupsInv_fixed_iff G).mpr fun g hg ↦ by
      rw [List.eq_of_mem_replicate hg, CellMark.bar_def]
      exact congrArg (fun b ↦ [b])
        (getElem_congr hlast (show G.mark.row = 0 from rfl) G.mark.row_lt (by simp)).symm⟩
  left_inv x := by
    apply Subtype.ext
    have hall := (markedSBTGroupsInv_fixed_iff x.1).mp x.2
    have hgs_eq : x.1.groups = List.replicate x.1.groups.length [x.1.mark.bar] :=
      List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hfl : x.1.groups.flatten = List.replicate x.1.groups.length x.1.mark.bar := by
      conv_lhs => rw [hgs_eq]
      rw [List.flatten_replicate_singleton]
    have hne : x.1.groups.flatten ≠ [] := by
      rw [hfl]; simp [List.length_pos_iff_ne_nil.mpr x.1.ne_nil |>.ne']
    have hB : x.1.groups.flatten.head hne = x.1.mark.bar := by
      rw [List.head_eq_getElem]
      exact (getElem_congr hfl rfl (List.length_pos_iff_ne_nil.mpr hne)
        (by rw [List.length_replicate]; exact List.length_pos_iff_ne_nil.mpr x.1.ne_nil)).trans
          (List.getElem_replicate _)
    have hlast : x.1.groups.getLast x.1.ne_nil = [x.1.mark.bar] :=
      hall _ (List.getLast_mem x.1.ne_nil)
    have hr0 : x.1.mark.row = 0 := by
      have hlt := x.1.mark.row_lt
      have hlen : (x.1.groups.getLast x.1.ne_nil).length = 1 := congrArg List.length hlast
      omega
    refine markedSBTGroups_ext ?_ hr0.symm rfl
    change List.replicate x.1.groups.flatten.length [x.1.groups.flatten.head hne] = x.1.groups
    rw [hB, show x.1.groups.flatten.length = x.1.groups.length by simp [hfl], ← hgs_eq]
  right_inv M := by
    refine markedRBT_ext ?_ rfl
    have hne : M.toRBT.toWBT.bars ≠ [] := M.toRBT.toWBT.bars_nonempty_of_pos hd
    have hbars_eq : M.toRBT.toWBT.bars =
        List.replicate M.toRBT.toWBT.bars.length (M.toRBT.toWBT.bars.head hne) :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
        (WBT.isRect_iff _).mp M.toRBT.isRect x hx _ (List.head_mem hne)⟩
    dsimp only; rw [List.flatten_replicate_singleton, ← hbars_eq]

private theorem markedSBTGroupsFixedEquiv_monom (d : ℕ) (hd : 0 < d)
    (x : {G : MarkedSBTGroups d // markedSBTGroupsInv G = G}) :
    (markedSBTGroupsFixedEquiv d hd x).monom = (x.1.groups.flatten.map Bar.monom).sum := by
  rw [MarkedRBT.monom_def, RBT.monom_def, WBT.monom_def]; rfl

private theorem markedSBTGroupsFixedEquiv_numRows (d : ℕ) (hd : 0 < d)
    (x : {G : MarkedSBTGroups d // markedSBTGroupsInv G = G}) :
    (markedSBTGroupsFixedEquiv d hd x).numRows = x.1.groups.flatten.length := by
  rw [MarkedRBT.numRows_apply]; rfl

/-- Sign-reversing involution $\sigma^P_E$ on `(α : Composition d) × MarkedPSBT
(PolyComp.ofComposition α)` (`0 < d`): splits or merges bars identical to the marked bar `B*` at
the earliest qualifying index in scanning order. -/
def markedCompSbtInv (d : ℕ) (_hd : 0 < d)
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α) :=
  (markedSbtGroupsEquiv d).symm (markedSBTGroupsInv (markedSbtGroupsEquiv d x))

@[simp]
theorem markedCompSbtInv_involutive (d : ℕ) (hd : 0 < d)
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    markedCompSbtInv d hd (markedCompSbtInv d hd x) = x := by
  simp [markedCompSbtInv, markedSBTGroupsInv_involutive]

@[simp]
theorem markedCompSbtInv_monom (d : ℕ) (hd : 0 < d)
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    (markedCompSbtInv d hd x).2.monom = x.2.monom := by
  rw [← sbtGroupsOfMarked_monom, show sbtGroupsOfMarked (markedCompSbtInv d hd x) =
      markedSBTGroupsInv (sbtGroupsOfMarked x) from (markedSbtGroupsEquiv d).apply_symm_apply _,
    markedSBTGroupsInv_monom, sbtGroupsOfMarked_monom]

@[simp]
theorem markedCompSbtInv_totalBars (d : ℕ) (hd : 0 < d)
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    (markedCompSbtInv d hd x).2.toPSBT.totalBars = x.2.toPSBT.totalBars := by
  rw [← sbtGroupsOfMarked_totalBars, show sbtGroupsOfMarked (markedCompSbtInv d hd x) =
      markedSBTGroupsInv (sbtGroupsOfMarked x) from (markedSbtGroupsEquiv d).apply_symm_apply _,
    markedSBTGroupsInv_totalBars, sbtGroupsOfMarked_totalBars]

@[simp]
theorem markedCompSbtInv_psgn (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d)
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    (markedCompSbtInv d hd x).2.psgn R = x.2.psgn R := by
  rw [MarkedPSBT.psgn_def, MarkedPSBT.psgn_def, PSBT.psgn_def, PSBT.psgn_def,
    markedCompSbtInv_totalBars]

theorem markedCompSbtInv_length_pos {d : ℕ}
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) : 0 < x.1.length := by
  have := x.2.toMarkedPWBT.blocks_pos
  rwa [PolyComp.ofComposition_blocks, List.length_pmap] at this

theorem markedCompSbtInv_length_ne (d : ℕ) (hd : 0 < d)
    {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)}
    (h : markedCompSbtInv d hd x ≠ x) :
    (markedCompSbtInv d hd x).1.length = x.1.length + 1 ∨
      x.1.length = (markedCompSbtInv d hd x).1.length + 1 := by
  have hG : markedSBTGroupsInv (markedSbtGroupsEquiv d x) ≠ markedSbtGroupsEquiv d x := by
    intro heq; apply h; rw [markedCompSbtInv, heq, Equiv.symm_apply_apply]
  have hlen := markedSBTGroupsInv_length_ne hG
  rw [← sbtGroupsOfMarked_length x, ← sbtGroupsOfMarked_length (markedCompSbtInv d hd x),
    show sbtGroupsOfMarked (markedCompSbtInv d hd x) =
      markedSBTGroupsInv (sbtGroupsOfMarked x) from (markedSbtGroupsEquiv d).apply_symm_apply _]
  exact hlen

theorem markedCompSbtInv_neg_pow_length (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d)
    {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)}
    (h : markedCompSbtInv d hd x ≠ x) :
    (-1 : R) ^ (markedCompSbtInv d hd x).1.length = - (-1 : R) ^ x.1.length := by
  rcases markedCompSbtInv_length_ne d hd h with h1 | h2
  exacts [by rw [h1, neg_one_pow_succ], by rw [h2, neg_one_pow_succ, neg_neg]]

theorem markedCompSbtInv_neg_pow_length_sub_one (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d)
    {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)}
    (h : markedCompSbtInv d hd x ≠ x) :
    (-1 : R) ^ ((markedCompSbtInv d hd x).1.length - 1) = - (-1 : R) ^ (x.1.length - 1) := by
  have h1 : 1 ≤ x.1.length := markedCompSbtInv_length_pos x
  have h2 : 1 ≤ (markedCompSbtInv d hd x).1.length :=
    markedCompSbtInv_length_pos (markedCompSbtInv d hd x)
  rcases markedCompSbtInv_length_ne d hd h with hinc | hdec
  · rw [show (markedCompSbtInv d hd x).1.length - 1 = (x.1.length - 1) + 1 by omega,
      neg_one_pow_succ]
  · rw [show x.1.length - 1 = ((markedCompSbtInv d hd x).1.length - 1) + 1 by omega,
      neg_one_pow_succ, neg_neg]

theorem markedCompSbtInv_fixed_iff (d : ℕ) (_hd : 0 < d)
    (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) :
    markedCompSbtInv d _hd x = x ↔
      ∀ i : Fin (PolyComp.ofComposition x.1).blocks.length,
        (x.2.toPSBT i).toWBT.bars = [x.2.markedBar] := by
  have hfix : markedCompSbtInv d _hd x = x ↔
      markedSBTGroupsInv (markedSbtGroupsEquiv d x) = markedSbtGroupsEquiv d x := by
    rw [markedCompSbtInv, Equiv.symm_apply_eq]
  rw [hfix, markedSBTGroupsInv_fixed_iff]
  have hB : (markedSbtGroupsEquiv d x).mark.bar = x.2.markedBar := by
    rw [MarkedPSBT.markedBar_apply, CellMark.bar_def, CellMark.bar_def]
    have hlast : (sbtGroupsOfMarked x).groups.getLast (sbtGroupsOfMarked x).ne_nil =
        x.2.toPSBT.toPWBT.lastBars := by
      rw [List.getLast_eq_getElem, PWBT.lastBars_def, dite_eq_left x.2.toMarkedPWBT.blocks_pos,
        PSBT.toPWBT_apply]
      simp only [sbtGroupsOfMarked, List.length_ofFn, List.getElem_ofFn]
    exact getElem_congr hlast rfl (sbtGroupsOfMarked x).mark.row_lt x.2.mark.row_lt
  rw [hB]
  change (∀ g ∈ (sbtGroupsOfMarked x).groups, g = [x.2.markedBar]) ↔ _
  simp only [sbtGroupsOfMarked, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

theorem markedCompSbtInv_fixed_length_eq_totalBars (d : ℕ) (hd : 0 < d)
    {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)}
    (h : markedCompSbtInv d hd x = x) :
    x.1.length = x.2.toPSBT.totalBars := by
  have hfix := (markedCompSbtInv_fixed_iff d hd x).mp h
  rw [PSBT.totalBars_def]
  have hlen : (PolyComp.ofComposition x.1).blocks.length = x.1.length := by
    simp [PolyComp.ofComposition_blocks, Composition.length]
  have hconst : ∀ i : Fin (PolyComp.ofComposition x.1).blocks.length,
      (x.2.toPSBT i).numRows = 1 := fun i ↦ by
    rw [SBT.numRows_apply, hfix i, List.length_singleton]
  rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    mul_one, hlen]

/-- Bijection between fixed points of `markedCompSbtInv` on `(α : Composition d) × MarkedPSBT
(PolyComp.ofComposition α)` and `MarkedRBT d` (`0 < d`). -/
def markedCompSbtInvFixedEquiv (d : ℕ) (hd : 0 < d) :
    {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α) //
      markedCompSbtInv d hd x = x} ≃ MarkedRBT d :=
  (Equiv.subtypeEquiv (markedSbtGroupsEquiv d) fun x ↦ by
    rw [show (markedCompSbtInv d hd x = x) ↔
      markedSBTGroupsInv (markedSbtGroupsEquiv d x) = markedSbtGroupsEquiv d x from by
        rw [markedCompSbtInv, Equiv.symm_apply_eq]]).trans (markedSBTGroupsFixedEquiv d hd)

@[simp]
theorem markedCompSbtInv_fixed_equiv_monom (d : ℕ) (hd : 0 < d)
    (x : {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α) //
      markedCompSbtInv d hd x = x}) :
    (markedCompSbtInvFixedEquiv d hd x).monom = x.1.2.monom := by
  dsimp only [markedCompSbtInvFixedEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  rw [markedSBTGroupsFixedEquiv_monom]; exact sbtGroupsOfMarked_monom x.1

theorem markedCompSbtInv_fixed_equiv_numRows (d : ℕ) (hd : 0 < d)
    (x : {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α) //
      markedCompSbtInv d hd x = x}) :
    (markedCompSbtInvFixedEquiv d hd x).numRows = x.1.2.toPSBT.totalBars := by
  dsimp only [markedCompSbtInvFixedEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  rw [markedSBTGroupsFixedEquiv_numRows]; exact sbtGroupsOfMarked_totalBars x.1

theorem markedCompSbtInv_fixed_equiv_length_eq_numRows (d : ℕ) (hd : 0 < d)
    (x : {x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α) //
      markedCompSbtInv d hd x = x}) :
    x.1.1.length = (markedCompSbtInvFixedEquiv d hd x).numRows := by
  rw [markedCompSbtInv_fixed_equiv_numRows, markedCompSbtInv_fixed_length_eq_totalBars d hd x.2]

@[simp]
theorem markedCompSbtInv_fixed_equiv_symm_monom (d : ℕ) (hd : 0 < d) (M : MarkedRBT d) :
    ((markedCompSbtInvFixedEquiv d hd).symm M).1.2.monom = M.monom := by
  rw [← markedCompSbtInv_fixed_equiv_monom d hd,
    (markedCompSbtInvFixedEquiv d hd).apply_symm_apply]

@[simp]
theorem markedCompSbtInv_fixed_equiv_symm_totalBars (d : ℕ) (hd : 0 < d) (M : MarkedRBT d) :
    ((markedCompSbtInvFixedEquiv d hd).symm M).1.2.toPSBT.totalBars = M.numRows := by
  rw [← markedCompSbtInv_fixed_equiv_numRows d hd,
    (markedCompSbtInvFixedEquiv d hd).apply_symm_apply]

@[simp]
theorem markedCompSbtInv_fixed_equiv_symm_length (d : ℕ) (hd : 0 < d) (M : MarkedRBT d) :
    ((markedCompSbtInvFixedEquiv d hd).symm M).1.1.length = M.numRows := by
  rw [markedCompSbtInv_fixed_equiv_length_eq_numRows d hd,
    (markedCompSbtInvFixedEquiv d hd).apply_symm_apply]

/-- Proposition `prop:P-H,P-E` (2) for `0 < d`:
`P_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} L(δ) E_δ`. -/
theorem PGen_eq_sum_squarefree_lastSize_EGen (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d) :
    PGen R d = ∑ δ : {δ : PolyComp d // δ.IsSquarefree},
      ((-1 : R) ^ δ.1.length * (δ.1.lastSize : R)) • evalComp (EGen R) δ.1 := by
  classical
  have hrew : (∑ δ : {δ : PolyComp d // δ.IsSquarefree},
        ((-1 : R) ^ δ.1.length * (δ.1.lastSize : R)) • evalComp (EGen R) δ.1) =
      ∑ α : Composition d, ((-1 : R) ^ α.length * ((PolyComp.ofComposition α).lastSize : R)) •
        evalComp (EGen R) (PolyComp.ofComposition α) := by
    refine (Fintype.sum_equiv (PolyComp.squarefreeEquiv d) _ _ fun α ↦ ?_).symm
    rw [sqfEquiv_val, PolyComp.ofComposition_length]
  rw [hrew]
  let fibA : MonoExp →
      Finset ((α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) := fun e ↦
    (Finset.univ : Finset (Composition d)).sigma fun α ↦
      markedPsbtFiber (PolyComp.ofComposition α) e
  have hA : ∀ (x : (α : Composition d) × MarkedPSBT (PolyComp.ofComposition α)) (e : MonoExp),
      x ∈ fibA e ↔ x.2.monom = e := fun x e ↦ by simp [fibA]
  have hterm (e : MonoExp) (α : Composition d) :
      (((-1 : R) ^ α.length * ((PolyComp.ofComposition α).lastSize : R)) •
          evalComp (EGen R) (PolyComp.ofComposition α)).1.coeff e =
        (-1 : R) ^ α.length *
          (((PolyComp.ofComposition α).lastSize : R) •
            evalComp (EGen R) (PolyComp.ofComposition α)).1.coeff e := by
    rw [mul_smul, SetLike.val_smul, MvPowerSeries.coeff_smul]
  have hsum : ∀ e : MonoExp,
      (∑ α : Composition d, ((-1 : R) ^ α.length * ((PolyComp.ofComposition α).lastSize : R)) •
        evalComp (EGen R) (PolyComp.ofComposition α)).1.coeff e =
        ∑ x ∈ fibA e, (-1 : R) ^ x.1.length * x.2.psgn R := by
    intro e
    rw [← Subalgebra.val_apply (PSym R), map_sum, map_sum]
    simp_rw [Subalgebra.val_apply, hterm, coeff_lastSize_evalComp_EGen_eq_sum_markedPsbtFiber,
      Finset.mul_sum, fibA, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
    rw [sqf_markedPsbt_wtStar_eq_one α T, Nat.cast_one, mul_one]
  refine (PSym.eq_of_fiber_involution_equiv fibA (markedRbtFiber d) hA
    (fun _ _ ↦ mem_markedRbtFiber_iff) (fun x ↦ (-1 : R) ^ x.1.length * x.2.psgn R)
    (fun _ ↦ (1 : R)) hsum (coeff_PGen_eq_sum_markedRbtFiber d)
    (markedCompSbtInv d hd) (markedCompSbtInv_involutive d hd) (markedCompSbtInv_monom d hd)
    (fun x hne ↦ by
      rw [markedCompSbtInv_psgn, markedCompSbtInv_neg_pow_length R d hd hne, neg_mul])
    (markedCompSbtInvFixedEquiv d hd) (markedCompSbtInv_fixed_equiv_monom d hd)
    (fun x ↦ ?_)).symm
  rw [MarkedPSBT.psgn_def, PSBT.psgn_def, ← markedCompSbtInv_fixed_length_eq_totalBars d hd x.2,
    ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- Adams-scaled block `E`-expansion of `P_{d^r}`:
`P_{d^r} = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ)} L(δ) E_{δ^r}`. -/
theorem evalBlock_PGen_eq_sum_squarefree_lastSize_EGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (PGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree},
      ((-1 : R) ^ δ.1.length * (δ.1.lastSize : R)) •
        evalComp (EGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def, PGen_eq_sum_squarefree_lastSize_EGen R (b.deg : ℕ) b.deg.pos, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]

/-! ### Part 2: Erratum #1 at `d = 0` -/

/-- At `d = 0`, the square-free `H`-expansion sum vanishes because `PolyComp.empty.lastSize = 0`.
-/
theorem sum_squarefree_lastSize_HGen_zero (R : Type*) [CommRing R] :
    (∑ δ : {δ : PolyComp 0 // δ.IsSquarefree},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (HGen R) δ.1) = 0 := by
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  have hδ : δ.1 = PolyComp.empty := Subsingleton.elim _ _
  simp [hδ]

/-- At `d = 0`, the square-free `E`-expansion sum vanishes because `PolyComp.empty.lastSize = 0`.
-/
theorem sum_squarefree_lastSize_EGen_zero (R : Type*) [CommRing R] :
    (∑ δ : {δ : PolyComp 0 // δ.IsSquarefree},
      ((-1 : R) ^ δ.1.length * (δ.1.lastSize : R)) • evalComp (EGen R) δ.1) = 0 := by
  refine Finset.sum_eq_zero fun δ _ ↦ ?_
  have hδ : δ.1 = PolyComp.empty := Subsingleton.elim _ _
  simp [hδ]

/-- Erratum #1: Proposition `prop:P-H,P-E` (1) fails at `d = 0` over any nontrivial ring `R`
(`P_0 = 1`, whereas the right-hand sum is `0`). -/
theorem PGen_zero_ne_sum_squarefree_HGen (R : Type*) [CommRing R] [Nontrivial R] :
    PGen R 0 ≠ ∑ δ : {δ : PolyComp 0 // δ.IsSquarefree},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (HGen R) δ.1 := by
  rw [PGen_zero, sum_squarefree_lastSize_HGen_zero]
  intro h; have hc := congrArg (fun f : PSym R ↦ f.1.coeff 0) h; simp at hc

/-- Erratum #1: Proposition `prop:P-H,P-E` (2) fails at `d = 0` over any nontrivial ring `R`
(`P_0 = 1`, whereas the right-hand sum is `0`). -/
theorem PGen_zero_ne_sum_squarefree_EGen (R : Type*) [CommRing R] [Nontrivial R] :
    PGen R 0 ≠ ∑ δ : {δ : PolyComp 0 // δ.IsSquarefree},
      ((-1 : R) ^ δ.1.length * (δ.1.lastSize : R)) • evalComp (EGen R) δ.1 := by
  rw [PGen_zero, sum_squarefree_lastSize_EGen_zero]
  intro h; have hc := congrArg (fun f : PSym R ↦ f.1.coeff 0) h; simp at hc

/-! ### Part 3: Remark `rem:omega` and Corollary (lines 639–645) over `[Algebra ℚ R]` -/

section OmegaHE

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The involution `Ω` on `PSym R` commutes with every Adams endomorphism `adamsHom r`. -/
theorem omegaPSym_adamsHom (r : ℕ+) (f : PSym R) :
    omegaPSym R (adamsHom r f) = adamsHom r (omegaPSym R f) := by
  have heq : (omegaPSym R).toAlgHom.comp (adamsHom r) =
      (adamsHom r).comp (omegaPSym R).toAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_evalBlock_P_eq_top R) ?_
    rintro _ ⟨b, rfl⟩
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, evalBlock_def, ← adamsHom_mul]
    rw [← evalBlock_def (PGen R) b, omegaPSym_evalBlock_P, map_neg, evalBlock_def, ← adamsHom_mul,
      ← evalBlock_def (PGen R) ⟨b.deg, r * b.mult⟩, omegaPSym_evalBlock_P]
  exact AlgHom.congr_fun heq f

/-- Remark `rem:omega`: `Ω(H_d) = E_d` for all `d : ℕ`. -/
@[simp]
theorem omegaPSym_HGen (d : ℕ) : omegaPSym R (HGen R d) = EGen R d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hrec := congrArg (omegaPSym R) (nsmul_HGen_eq_sum_HGen_mul_PGen R d)
      rw [map_smul, map_sum] at hrec
      have hrhs : (∑ i ∈ Finset.Icc 1 d, omegaPSym R (HGen R (d - i) * PGen R i)) =
          -∑ i ∈ Finset.Icc 1 d, EGen R (d - i) * PGen R i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [map_mul, ih (d - i) (Nat.sub_lt hd h1), omegaPSym_PGen, ite_eq_right (by omega)]; ring
      rw [hrhs, ← nsmul_EGen_eq_neg_sum_EGen_mul_PGen R d] at hrec
      have hsc := congrArg (algebraMap ℚ R (d : ℚ)⁻¹ • ·) hrec
      simp only [smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
        inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℚ)).mpr hd.ne'), map_one, one_smul] at hsc
      exact hsc

/-- Remark `rem:omega`: `Ω(E_d) = H_d` for all `d : ℕ`. -/
@[simp]
theorem omegaPSym_EGen (d : ℕ) : omegaPSym R (EGen R d) = HGen R d := by
  rw [← omegaPSym_HGen R d, omegaPSym_involutive]

/-- Remark `rem:omega`: `Ω(H_{d^r}) = E_{d^r}`. -/
@[simp]
theorem omegaPSym_evalBlock_HGen (b : PolyBlock) :
    omegaPSym R (evalBlock (HGen R) b) = evalBlock (EGen R) b := by
  rw [evalBlock_def _ b, evalBlock_def _ b, omegaPSym_adamsHom, omegaPSym_HGen]

/-- Remark `rem:omega`: `Ω(E_{d^r}) = H_{d^r}`. -/
@[simp]
theorem omegaPSym_evalBlock_EGen (b : PolyBlock) :
    omegaPSym R (evalBlock (EGen R) b) = evalBlock (HGen R) b := by
  rw [evalBlock_def _ b, evalBlock_def _ b, omegaPSym_adamsHom, omegaPSym_EGen]

/-- Remark `rem:omega`: `Ω(H_δ) = E_δ` for every polycomposition `δ`. -/
@[simp]
theorem omegaPSym_evalComp_HGen {n : ℕ} (δ : PolyComp n) :
    omegaPSym R (evalComp (HGen R) δ) = evalComp (EGen R) δ := by
  rw [evalComp_def, evalComp_def, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ ↦ omegaPSym_evalBlock_HGen R b)

/-- Remark `rem:omega`: `Ω(E_δ) = H_δ` for every polycomposition `δ`. -/
@[simp]
theorem omegaPSym_evalComp_EGen {n : ℕ} (δ : PolyComp n) :
    omegaPSym R (evalComp (EGen R) δ) = evalComp (HGen R) δ := by
  rw [evalComp_def, evalComp_def, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ ↦ omegaPSym_evalBlock_EGen R b)

/-- Remark `rem:omega`: `Ω(H_τ) = E_τ` for every type `τ`. -/
@[simp]
theorem omegaPSym_evalType_HGen {n : ℕ} (τ : PolyType n) :
    omegaPSym R (evalType (HGen R) τ) = evalType (EGen R) τ :=
  omegaPSym_evalComp_HGen R τ.toPolyComp

/-- Remark `rem:omega`: `Ω(E_τ) = H_τ` for every type `τ`. -/
@[simp]
theorem omegaPSym_evalType_EGen {n : ℕ} (τ : PolyType n) :
    omegaPSym R (evalType (EGen R) τ) = evalType (HGen R) τ :=
  omegaPSym_evalComp_EGen R τ.toPolyComp

/-- Remark `rem:omega` check: deriving `Ω(E_{d^r}) = H_{d^r}` directly from the `H`/`E`
expansions in `HEPStackSlash`. -/
theorem omegaPSym_evalBlock_EGen_via_HE (b : PolyBlock) :
    omegaPSym R (evalBlock (EGen R) b) = evalBlock (HGen R) b := by
  conv_lhs => rw [evalBlock_EGen_eq_sum_squarefree_HGen R b]
  rw [map_sum]
  simp_rw [map_smul, omegaPSym_evalComp_HGen]
  exact (evalBlock_HGen_eq_sum_squarefree_EGen R b).symm

/-- Corollary (lines 639–645) via Proposition `prop:P-H,P-E`: `Ω(P_{d^r}) = -P_{d^r}` deduced
from `evalBlock_PGen_eq_sum_squarefree_lastSize_HGen`, `omegaPSym_evalComp_HGen`, and
`evalBlock_PGen_eq_sum_squarefree_lastSize_EGen`. -/
theorem omegaPSym_evalBlock_PGen_via_HE (b : PolyBlock) :
    omegaPSym R (evalBlock (PGen R) b) = -evalBlock (PGen R) b := by
  conv_lhs => rw [evalBlock_PGen_eq_sum_squarefree_lastSize_HGen R b]
  rw [map_sum]
  simp_rw [map_smul, omegaPSym_evalComp_HGen]
  conv_rhs => rw [evalBlock_PGen_eq_sum_squarefree_lastSize_EGen R b]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have hpos : 0 < δ.1.length := PolyComp.blocks_nonempty_of_pos b.deg.pos δ.1
    |> List.length_pos_iff_ne_nil.mpr
  have hpow : (-1 : R) ^ (δ.1.length - 1) = -(-1 : R) ^ δ.1.length := by
    rw [← neg_neg ((-1 : R) ^ (δ.1.length - 1)), ← neg_one_pow_succ, Nat.sub_add_cancel hpos]
  rw [← neg_smul, ← neg_mul, hpow]

/-- Corollary (lines 639–645) via Proposition `prop:P-H,P-E`: `Ω(P_δ) = (-1)^{ℓ(δ)} P_δ`
(see also `PSymBasis.omegaPSym_evalComp_P`). -/
theorem omegaPSym_evalComp_PGen_via_HE {n : ℕ} (δ : PolyComp n) :
    omegaPSym R (evalComp (PGen R) δ) = (-1 : R) ^ δ.length • evalComp (PGen R) δ := by
  have hprod : ∀ l : List PolyBlock, (l.map fun b ↦ -evalBlock (PGen R) b).prod =
      (-1 : PSym R) ^ l.length * (l.map (evalBlock (PGen R))).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]; ring
  rw [evalComp_def, map_list_prod, List.map_map]
  simp_rw [Function.comp_def, omegaPSym_evalBlock_PGen_via_HE]
  rw [hprod, ← polyComp_length_eq, ← evalComp_def, Algebra.smul_def, map_pow, map_neg, map_one]

end OmegaHE

end Papers.arxiv_2510_12723
