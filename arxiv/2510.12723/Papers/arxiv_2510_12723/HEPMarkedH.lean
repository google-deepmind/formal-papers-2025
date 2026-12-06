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
import Mathlib.Data.List.TakeWhile

/-!
# Marked Weak Bar-Tableau Involution and `P` in `H` (`0 < d`)

Formalizes Part 1(1) of Proposition `prop:P-H,P-E` (`psymTM_draft7.tex`, lines 582–620) of
`arXiv:2510.12723v1` inside `namespace Papers.arxiv_2510_12723` under standard Lean axioms:

- `markedPwbtInv` ($\sigma^P_H$) on `Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1`,
  whose fixed points biject with `MarkedRBT d` (`markedPwbtInvFixedEquiv`).
- `PGen_eq_sum_squarefree_lastSize_HGen` and `evalBlock_PGen_eq_sum_squarefree_lastSize_HGen`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Private List, `CellMark`, and Group Helpers -/

theorem sqfEquiv_val {m : ℕ} (α : Composition m) :
    (PolyComp.squarefreeEquiv m α).1 = PolyComp.ofComposition α := rfl

theorem getElem_congr {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) {i j : ℕ}
    (hij : i = j) (h₁ : i < l₁.length) (h₂ : j < l₂.length) : l₁[i]'h₁ = l₂[j]'h₂ := by
  subst hl hij; rfl

theorem getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (h₁ : l₁ ≠ [])
    (h₂ : l₂ ≠ []) : l₁.getLast h₁ = l₂.getLast h₂ := by subst h; rfl

private theorem getLast_append_two {α : Type*} (l : List α) (a b : α)
    (h : l ++ [a, b] ≠ []) : (l ++ [a, b]).getLast h = b := by
  have h1 : l ++ [a, b] = (l ++ [a]) ++ [b] := by simp
  exact (getLast_eq_of_eq h1 h (by simp)).trans List.getLast_concat

private theorem dropLast_append_two {α : Type*} (l : List α) (a b : α) :
    (l ++ [a, b]).dropLast = l ++ [a] := by
  have h1 : l ++ [a, b] = (l ++ [a]) ++ [b] := by simp
  rw [h1, List.dropLast_concat]

private theorem neg_one_pow_succ {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ (k + 1) = - (-1 : R) ^ k := by rw [pow_succ, mul_neg_one]

private theorem isSquarefree_wtStar_eq_one {d : ℕ} (δ : {δ : PolyComp d // δ.IsSquarefree})
    (T : MarkedPWBT δ.1) : T.wtStar = 1 := by
  rw [MarkedPWBT.wtStar_def]; exact PNat.coe_inj.mpr (δ.2 _ (List.getElem_mem _))

theorem sqf_markedPsbt_wtStar_eq_one {d : ℕ} (α : Composition d)
    (T : MarkedPSBT (PolyComp.ofComposition α)) : T.wtStar = 1 := by
  rw [MarkedPSBT.wtStar_def]
  exact isSquarefree_wtStar_eq_one
    ⟨PolyComp.ofComposition α, PolyComp.ofComposition_isSquarefree α⟩ T.toMarkedPWBT

/-- Transport a `CellMark` to `l₂` at row `r` with equal bar `l₂[r] = m.bar`. -/
@[expose] def mkCellMark {l₁ l₂ : List Bar} (m : CellMark l₁) (r : ℕ) (hr : r < l₂.length)
    (hbar : l₂[r]'hr = m.bar) : CellMark l₂ :=
  ⟨r, hr, m.col, hbar ▸ (m.bar_def ▸ m.col_lt)⟩

theorem mkCellMark_bar {l₁ l₂ : List Bar} {m : CellMark l₁} {r : ℕ} {hr : r < l₂.length}
    {hbar : l₂[r]'hr = m.bar} : (mkCellMark m r hr hbar).bar = m.bar := by
  rw [CellMark.bar_def]; exact hbar

theorem decide_of_mem_takeWhile {α : Type*} (q : α → Prop) [DecidablePred q]
    {l : List α} {x : α} (hx : x ∈ l.takeWhile fun y ↦ decide (q y)) : q x :=
  of_decide_eq_true (List.mem_takeWhile_imp (p := fun y ↦ decide (q y)) hx)

theorem cellMark_row_eq_of_nodup {l₁ l₂ : List Bar} (hl : l₁.Nodup) (h : l₁ = l₂)
    {m₁ : CellMark l₁} {m₂ : CellMark l₂} (hb : m₁.bar = m₂.bar) : m₁.row = m₂.row := by
  subst h; rw [CellMark.bar_def, CellMark.bar_def] at hb; exact (hl.getElem_inj_iff).mp hb

theorem markedRBT_ext {d : ℕ} {M₁ M₂ : MarkedRBT d}
    (hb : M₁.toRBT.toWBT.bars = M₂.toRBT.toWBT.bars) (hc : M₁.mark.1 = M₂.mark.1) : M₁ = M₂ := by
  rcases M₁ with ⟨R₁, ⟨c₁, hc₁⟩⟩; rcases M₂ with ⟨R₂, ⟨c₂, hc₂⟩⟩
  obtain rfl : R₁ = R₂ := RBT.ext (WBT.ext hb)
  dsimp only at hc; subst hc; rfl

private theorem sigmaMarkedPWBT_ext {d : ℕ}
    {p₁ p₂ : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1}
    (hδ : p₁.1 = p₂.1)
    (ht : ∀ i : Fin p₁.1.1.blocks.length,
      (p₁.2.toPWBT i).bars = (p₂.2.toPWBT ⟨i.1, hδ ▸ i.2⟩).bars)
    (hr : p₁.2.mark.row = p₂.2.mark.row) (hc : p₁.2.mark.col = p₂.2.mark.col) : p₁ = p₂ := by
  rcases p₁ with ⟨δ₁, ⟨⟨f₁⟩, ⟨r₁, hr₁, c₁, hc₁⟩⟩⟩
  rcases p₂ with ⟨δ₂, ⟨⟨f₂⟩, ⟨r₂, hr₂, c₂, hc₂⟩⟩⟩
  dsimp only at hδ hr hc; subst hδ
  have hf : f₁ = f₂ := funext fun i ↦ WBT.ext (ht i)
  subst hf; subst hr hc; rfl

theorem sigmaMarkedPSBT_ext {d : ℕ}
    {p₁ p₂ : Σ α : Composition d, MarkedPSBT (PolyComp.ofComposition α)}
    (hα : p₁.1 = p₂.1)
    (ht : ∀ i : Fin (PolyComp.ofComposition p₁.1).blocks.length,
      (p₁.2.toPSBT i).toWBT.bars = (p₂.2.toPSBT ⟨i.1, hα ▸ i.2⟩).toWBT.bars)
    (hr : p₁.2.mark.row = p₂.2.mark.row) (hc : p₁.2.mark.col = p₂.2.mark.col) : p₁ = p₂ := by
  rcases p₁ with ⟨α₁, ⟨⟨f₁⟩, ⟨r₁, hr₁, c₁, hc₁⟩⟩⟩
  rcases p₂ with ⟨α₂, ⟨⟨f₂⟩, ⟨r₂, hr₂, c₂, hc₂⟩⟩⟩
  dsimp only at hα hr hc; subst hα
  have hf : f₁ = f₂ := funext fun i ↦ SBT.ext (WBT.ext (ht i))
  subst hf; subst hr hc; rfl

private theorem takeWhile_append_of_forall {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, p x = true) (h₂ : ∀ x ∈ l₂, p x = false) :
    (l₁ ++ l₂).takeWhile p = l₁ := by
  induction l₁ with
  | nil => cases l₂ with | nil => rfl | cons y _ =>
    rw [List.nil_append, List.takeWhile_cons_of_neg (by simp [h₂ y List.mem_cons_self])]
  | cons x _ ih =>
    rw [List.cons_append, List.takeWhile_cons_of_pos (h₁ x List.mem_cons_self),
      ih fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)]

private theorem dropWhile_append_of_forall {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, p x = true) (h₂ : ∀ x ∈ l₂, p x = false) :
    (l₁ ++ l₂).dropWhile p = l₂ := by
  induction l₁ with
  | nil => cases l₂ with | nil => rfl | cons y _ =>
    rw [List.nil_append, List.dropWhile_cons_of_neg (by simp [h₂ y List.mem_cons_self])]
  | cons x _ ih =>
    rw [List.cons_append, List.dropWhile_cons_of_pos (h₁ x List.mem_cons_self),
      ih fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)]

private theorem gt_of_mem_dropWhile {l : List Bar} (hl : l.Pairwise (· ≤ ·)) {b : Bar}
    (p : Bar → Bool) (hp : ∀ y ∈ l, p y = false → b < y) {x : Bar}
    (hx : x ∈ l.dropWhile p) : b < x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons y _ ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl
    cases hpy : p y <;> simp only [List.dropWhile, hpy] at hx
    · have hby : b < y := hp y List.mem_cons_self hpy
      exact (List.mem_cons.mp hx).elim (· ▸ hby) fun hxs ↦ lt_of_lt_of_le hby (hy x hxs)
    · exact ih hys (fun z hz ↦ hp z (List.mem_cons_of_mem y hz)) hx

private theorem pairwise_take_getElem {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {r : ℕ} (hr : r < l.length) : ∀ x ∈ l.take r, R x (l[r]'hr) := by
  intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  have hjr : j < r := lt_of_lt_of_le (by simpa using hj) (Nat.min_le_left _ _)
  rw [List.getElem_take]; exact (List.pairwise_iff_getElem.mp hl) j r (lt_trans hjr hr) hr hjr

private theorem pairwise_getElem_drop_succ {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {r : ℕ} (hr : r < l.length) :
    ∀ x ∈ l.drop (r + 1), R (l[r]'hr) x := by
  intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩; rw [List.getElem_drop]
  have hj' : r + 1 + j < l.length := by simp only [List.length_drop] at hj; omega
  exact (List.pairwise_iff_getElem.mp hl) r (r + 1 + j) hr hj' (by omega)

/-- Insert bar `b` into a strictly sorted bar list `l` preserving strict order. -/
@[expose] def insertBarLt (b : Bar) (l : List Bar) : List Bar :=
  l.takeWhile (fun y ↦ decide (y < b)) ++ b :: l.dropWhile (fun y ↦ decide (y < b))

theorem insertBarLt_def (b : Bar) (l : List Bar) :
    insertBarLt b l =
      l.takeWhile (fun y ↦ decide (y < b)) ++ b :: l.dropWhile (fun y ↦ decide (y < b)) :=
  rfl

theorem insertBarLt_pairwise {l : List Bar} (hl : l.Pairwise (· < ·)) {b : Bar}
    (hb : b ∉ l) : (insertBarLt b l).Pairwise (· < ·) := by
  have hdrop : ∀ x ∈ l.dropWhile fun y ↦ decide (y < b), b < x := fun _ hx ↦
    gt_of_mem_dropWhile (hl.imp le_of_lt) (b := b) _ (fun y hy hpy ↦
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hpy))
        fun (h : b = y) ↦ hb (h.symm ▸ hy)) hx
  exact List.pairwise_append.mpr ⟨hl.sublist (List.takeWhile_prefix _).sublist,
    List.pairwise_cons.mpr ⟨hdrop, hl.sublist (List.dropWhile_suffix _).sublist⟩,
    fun _ hx _ hy ↦
      (List.mem_cons.mp hy).elim (· ▸ decide_of_mem_takeWhile (· < b) hx)
        fun hyd ↦ lt_trans (decide_of_mem_takeWhile (· < b) hx) (hdrop _ hyd)⟩

theorem insertBarLt_perm {b : Bar} {l : List Bar} : (insertBarLt b l).Perm (b :: l) := by
  rw [insertBarLt]
  have h1 := List.perm_middle (a := b) (l₁ := l.takeWhile fun y ↦ decide (y < b))
    (l₂ := l.dropWhile fun y ↦ decide (y < b))
  rwa [List.takeWhile_append_dropWhile] at h1

theorem notMem_erase_of_pairwise {l : List Bar} (hl : l.Pairwise (· < ·)) (b : Bar) :
    b ∉ l.erase b := by
  induction l with
  | nil => simp
  | cons y _ ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl; by_cases hyb : y = b
    · subst hyb; rw [List.erase_cons_head]; exact fun h ↦ (lt_irrefl y) (hy y h)
    · rw [List.erase_cons_tail (by simp [hyb]), List.mem_cons]
      rintro (rfl | h); exacts [hyb rfl, ih hys h]

theorem insertBarLt_erase_eq {l : List Bar} (hl : l.Pairwise (· < ·)) {b : Bar}
    (hb : b ∈ l) : insertBarLt b (l.erase b) = l := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl; by_cases hyb : y = b
    · subst hyb; rw [List.erase_cons_head, insertBarLt]; cases ys with | nil => simp | cons z _ =>
      simp only [List.takeWhile, List.dropWhile,
        decide_eq_false (not_lt.mpr (hy z List.mem_cons_self).le), List.nil_append]
    · have hbys : b ∈ ys := (List.mem_cons.mp hb).resolve_left (Ne.symm hyb)
      rw [insertBarLt, List.erase_cons_tail (by simp [hyb])]
      simp only [List.takeWhile, List.dropWhile, decide_eq_true (hy b hbys)]
      rw [List.cons_append]; exact congrArg (y :: ·) (ih hys hbys)

theorem erase_insertBarLt_eq {l : List Bar} {b : Bar} : (insertBarLt b l).erase b = l := by
  have hnb : b ∉ l.takeWhile fun y ↦ decide (y < b) :=
    fun h ↦ (lt_irrefl b) (decide_of_mem_takeWhile (· < b) h)
  rw [insertBarLt, List.erase_append_right _ hnb, List.erase_cons_head,
    List.takeWhile_append_dropWhile]

/-! ### Part 1(1): Involution `markedPwbtInv` ($\sigma^P_H$) and `P` in `H` (`0 < d`) -/

private structure MarkedWBTGroups (d : ℕ) where
  groups : List (List Bar)
  ne_nil : groups ≠ []
  mem_ne : ∀ g ∈ groups, g ≠ []
  sorted : ∀ g ∈ groups, g.Pairwise (· ≤ ·)
  sum_len : (groups.flatten.map Bar.lenNat).sum = d
  mark : CellMark (groups.getLast ne_nil)

private theorem markedWBTGroups_ext {d : ℕ} {G₁ G₂ : MarkedWBTGroups d}
    (hgs : G₁.groups = G₂.groups) (hr : G₁.mark.row = G₂.mark.row)
    (hc : G₁.mark.col = G₂.mark.col) : G₁ = G₂ := by
  rcases G₁ with ⟨gs₁, _, _, _, _, ⟨r₁, _, c₁, _⟩⟩
  rcases G₂ with ⟨gs₂, _, _, _, _, ⟨r₂, _, c₂, _⟩⟩
  dsimp only at hgs hr hc; subst hgs hr hc; rfl

private theorem markedWBTGroups_sum_len_of_last {d : ℕ} (G : MarkedWBTGroups d) :
    (G.groups.dropLast.flatten.map Bar.lenNat).sum +
      ((G.groups.getLast G.ne_nil).map Bar.lenNat).sum = d := by
  have hs := G.sum_len
  conv_lhs at hs => rw [← List.dropLast_append_getLast G.ne_nil, List.flatten_append,
    List.flatten_singleton, List.map_append, List.sum_append]
  exact hs

private def wbtGroupsOfMarked {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) : MarkedWBTGroups d :=
  let gs := List.ofFn fun i : Fin p.1.1.blocks.length ↦ (p.2.toPWBT i).bars
  have hne : gs ≠ [] := by rw [ne_eq, List.ofFn_eq_nil_iff]; exact p.2.blocks_pos.ne'
  have hmem : ∀ g ∈ gs, g ≠ [] := fun g hg ↦ by
    rw [List.mem_ofFn] at hg; rcases hg with ⟨i, rfl⟩
    exact (p.2.toPWBT i).bars_nonempty_of_pos (p.1.1.blocks[i.1].deg.pos)
  have hsrt : ∀ g ∈ gs, g.Pairwise (· ≤ ·) := fun g hg ↦ by
    rw [List.mem_ofFn] at hg; rcases hg with ⟨i, rfl⟩; exact (p.2.toPWBT i).sorted
  have hsum : (gs.flatten.map Bar.lenNat).sum = d := by
    rw [List.map_flatten, List.sum_flatten]
    simp only [gs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      fun i ↦ (p.2.toPWBT i).sum_len]
    have hblk : (∑ i : Fin p.1.1.blocks.length, (p.1.1.blocks[i.1].deg : ℕ)) =
        (p.1.1.blocks.map fun b ↦ (b.deg : ℕ)).sum := by
      rw [← List.sum_ofFn (f := fun i : Fin p.1.1.blocks.length ↦ (p.1.1.blocks[i.1].deg : ℕ)),
        ← List.ofFn_getElem_eq_map p.1.1.blocks fun b ↦ (b.deg : ℕ)]
    have hm : p.1.1.blocks.map (fun b ↦ (b.deg : ℕ)) = p.1.1.blocks.map PolyBlock.size := by
      refine List.map_congr_left fun b hb ↦ ?_
      change (b.deg : ℕ) = (b.deg : ℕ) * (b.mult : ℕ)
      rw [p.1.2 b hb, PNat.one_coe, mul_one]
    exact hblk.trans (hm ▸ p.1.1.sum_size)
  have hlast : gs.getLast hne = p.2.toPWBT.lastBars := by
    rw [List.getLast_eq_getElem hne, PWBT.lastBars_def, dite_eq_left p.2.blocks_pos]
    simp only [gs, List.length_ofFn, List.getElem_ofFn]
  have hrow : p.2.mark.row < (gs.getLast hne).length := by
    rw [hlast]; exact p.2.mark.row_lt
  ⟨gs, hne, hmem, hsrt, hsum, mkCellMark p.2.mark p.2.mark.row hrow
    ((getElem_congr hlast rfl hrow p.2.mark.row_lt).trans p.2.mark.bar_def.symm)⟩

private def markedOfWbtGroups {d : ℕ} (G : MarkedWBTGroups d) :
    Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1 :=
  let α : Composition d :=
    { blocks := G.groups.map fun g ↦ (g.map Bar.lenNat).sum
      blocks_pos := fun {k} hk ↦ by
        rw [List.mem_map] at hk; rcases hk with ⟨g, hg, rfl⟩
        obtain ⟨b, _, hgb⟩ := List.exists_cons_of_ne_nil (G.mem_ne g hg)
        rw [hgb, List.map_cons, List.sum_cons]; exact Nat.add_pos_left b.lenNat_pos _
      blocks_sum := by
        change (G.groups.map (List.sum ∘ List.map Bar.lenNat)).sum = d
        rw [← List.map_map, ← List.sum_flatten, ← List.map_flatten]; exact G.sum_len }
  let δ := PolyComp.squarefreeEquiv d α
  have hlen : δ.1.blocks.length = G.groups.length := by
    simp [δ, sqfEquiv_val, PolyComp.ofComposition_blocks, α]
  let P : PWBT δ.1 := ⟨fun i ↦
    ⟨G.groups[i.1]'(hlen ▸ i.2), G.sorted _ (List.getElem_mem _), by
      simp [δ, sqfEquiv_val, PolyComp.ofComposition_blocks, α]⟩⟩
  have hpos : 0 < δ.1.blocks.length := by
    rw [hlen]; exact List.length_pos_iff_ne_nil.mpr G.ne_nil
  have hlast : P.lastBars = G.groups.getLast G.ne_nil := by
    rw [PWBT.lastBars_def, dite_eq_left hpos, List.getLast_eq_getElem G.ne_nil]
    exact getElem_congr rfl (congrArg (· - 1) hlen) _ _
  have hrow : G.mark.row < P.lastBars.length := by
    rw [hlast]; exact G.mark.row_lt
  ⟨δ, ⟨P, mkCellMark G.mark G.mark.row hrow
    ((getElem_congr hlast rfl hrow G.mark.row_lt).trans G.mark.bar_def.symm)⟩⟩

private def markedWbtGroupsEquiv (d : ℕ) :
    (Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) ≃ MarkedWBTGroups d where
  toFun := wbtGroupsOfMarked
  invFun := markedOfWbtGroups
  left_inv p := by
    have hblks : (markedOfWbtGroups (wbtGroupsOfMarked p)).1.1.blocks = p.1.1.blocks := by
      refine List.ext_getElem (by
        simp [markedOfWbtGroups, wbtGroupsOfMarked, sqfEquiv_val, PolyComp.ofComposition_blocks])
        fun i hi1 hi2 ↦ ?_
      have hs : ((p.2.toPWBT ⟨i, hi2⟩).bars.map Bar.lenNat).sum =
          (p.1.1.blocks[i].deg : ℕ) := (p.2.toPWBT ⟨i, hi2⟩).sum_len
      simp only [markedOfWbtGroups, wbtGroupsOfMarked, sqfEquiv_val, PolyComp.ofComposition_blocks,
        List.getElem_pmap, List.getElem_map, List.getElem_ofFn, hs]
      exact PolyBlock.ext rfl (p.1.2 _ (List.getElem_mem hi2)).symm
    have hδ : (markedOfWbtGroups (wbtGroupsOfMarked p)).1 = p.1 := Subtype.ext (PolyComp.ext hblks)
    refine sigmaMarkedPWBT_ext hδ (fun i ↦ ?_) rfl rfl
    simp [markedOfWbtGroups, wbtGroupsOfMarked]
  right_inv G := markedWBTGroups_ext (by
    refine List.ext_getElem (by simp [markedOfWbtGroups, wbtGroupsOfMarked, sqfEquiv_val,
      PolyComp.ofComposition_blocks]) fun i _ _ ↦ ?_
    simp [markedOfWbtGroups, wbtGroupsOfMarked]) rfl rfl

private theorem wbtGroupsOfMarked_length {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) :
    (wbtGroupsOfMarked p).groups.length = p.1.1.length := by
  simp [wbtGroupsOfMarked, PolyComp.length_def]

private theorem wbtGroupsOfMarked_monom {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) :
    ((wbtGroupsOfMarked p).groups.flatten.map Bar.monom).sum = p.2.monom := by
  rw [MarkedPWBT.monom_def, PWBT.monom_def]
  simp only [wbtGroupsOfMarked, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WBT.monom_def, p.1.2 _ (List.getElem_mem i.2), PNat.val_ofNat, one_smul]

private def wbtRest {d : ℕ} (G : MarkedWBTGroups d) : List Bar :=
  (G.groups.getLast G.ne_nil).take G.mark.row ++
    ((G.groups.getLast G.ne_nil).drop G.mark.row).dropWhile
      fun y ↦ decide (y = G.mark.bar)

private theorem wbt_split_spec {last : List Bar} (hs : last.Pairwise (· ≤ ·))
    {r : ℕ} (hr : r < last.length) (B : Bar) (hB : B = last[r]'hr) :
    let above := last.take r
    let vbars := (last.drop r).takeWhile fun y ↦ decide (y = B)
    let below := (last.drop r).dropWhile fun y ↦ decide (y = B)
    (above ++ below).Pairwise (· ≤ ·) ∧ vbars.Pairwise (· ≤ ·) ∧
      vbars = B :: (last.drop (r + 1)).takeWhile (fun y ↦ decide (y = B)) ∧
      (∀ x ∈ vbars, x = B) ∧ (∀ x ∈ above, x ≤ B) ∧ (∀ x ∈ below, B < x) ∧
      last = above ++ vbars ++ below := by
  subst hB
  intro above vbars below
  have hv0 : vbars = last[r] :: (last.drop (r + 1)).takeWhile fun y ↦ decide (y = last[r]) := by
    rw [show vbars = (last.drop r).takeWhile fun y ↦ decide (y = last[r]) from rfl,
      List.drop_eq_getElem_cons hr,
      List.takeWhile_cons_of_pos (p := fun y ↦ decide (y = last[r])) (decide_eq_true rfl)]
  have hveq : ∀ x ∈ vbars, x = last[r] :=
    fun _ hx ↦ decide_of_mem_takeWhile (· = last[r]) hx
  have habove : ∀ x ∈ above, x ≤ last[r] := pairwise_take_getElem hs hr
  have hbelow : ∀ x ∈ below, last[r] < x := fun _ hx ↦ by
    refine gt_of_mem_dropWhile (hs.sublist (List.drop_sublist r last)) _ (fun y hy hpy ↦ ?_) hx
    have hy' : y ∈ last[r] :: last.drop (r + 1) := List.drop_eq_getElem_cons hr ▸ hy
    have hle : last[r] ≤ y :=
      (List.mem_cons.mp hy').elim (· ▸ le_rfl) (pairwise_getElem_drop_succ hs hr y)
    exact lt_of_le_of_ne hle (Ne.symm (of_decide_eq_false hpy))
  have hrest_sort : (above ++ below).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨hs.sublist (List.take_sublist r last),
      (hs.sublist (List.drop_sublist r last)).sublist (List.dropWhile_suffix _).sublist,
      fun x hx y hy ↦ (lt_of_le_of_lt (habove x hx) (hbelow y hy)).le⟩
  have hv_sort : vbars.Pairwise (· ≤ ·) :=
    (hs.sublist (List.drop_sublist r last)).sublist (List.takeWhile_prefix _).sublist
  have hsplit : last = above ++ vbars ++ below := by
    rw [List.append_assoc]
    exact (List.take_append_drop r last).symm.trans (by rw [List.takeWhile_append_dropWhile])
  exact ⟨hrest_sort, hv_sort, hv0, hveq, habove, hbelow, hsplit⟩

private theorem wbt_all_eq_of_rest_nil {last : List Bar} {r : ℕ} (hr : r < last.length)
    {B : Bar} (hrest : last.take r ++ (last.drop r).dropWhile (fun y ↦ decide (y = B)) = []) :
    r = 0 ∧ ∀ x ∈ last, x = B := by
  have hr0 : r = 0 := by
    have ha := congrArg List.length (List.append_eq_nil_iff.mp hrest).1
    simp only [List.length_take, List.length_nil] at ha; omega
  have hdw : last.dropWhile (fun y ↦ decide (y = B)) = [] := by
    simpa [hr0] using (List.append_eq_nil_iff.mp hrest).2
  refine ⟨hr0, fun x hx ↦ decide_eq_true_iff.mp (List.dropWhile_eq_nil_iff.mp hdw x hx)⟩

private theorem wbt_merge_spec {Tk last : List Bar} (hTk : Tk.Pairwise (· ≤ ·))
    (hlast_sort : last.Pairwise (· ≤ ·)) (hlast_ne : last ≠ [])
    {B : Bar} (hlast_eq : ∀ x ∈ last, x = B) :
    let u₁ := Tk.takeWhile fun y ↦ decide (y ≤ B)
    let u₂ := Tk.dropWhile fun y ↦ decide (y ≤ B)
    let merged := u₁ ++ last ++ u₂
    merged.Pairwise (· ≤ ·) ∧ merged ≠ [] ∧ u₁.length < merged.length ∧
      (∀ h : u₁.length < merged.length, merged[u₁.length]'h = B) ∧
      (∀ x ∈ u₂, B < x) ∧ merged.Perm (Tk ++ last) := by
  intro u₁ u₂ merged
  have hu₂ : ∀ x ∈ u₂, B < x := fun _ hx ↦
    gt_of_mem_dropWhile hTk _ (fun _ _ hpy ↦ lt_of_not_ge (of_decide_eq_false hpy)) hx
  have hsort12 : (u₁ ++ last).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨hTk.sublist (List.takeWhile_prefix _).sublist, hlast_sort,
      fun _ hx _ hy ↦
        by rw [hlast_eq _ hy]; exact decide_of_mem_takeWhile (· ≤ B) hx⟩
  have hmsort : merged.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨hsort12, hTk.sublist (List.dropWhile_suffix _).sublist, fun _ hx _ hy ↦ by
      rcases List.mem_append.mp hx with hxu | hxl
      · exact (lt_of_le_of_lt (decide_of_mem_takeWhile (· ≤ B) hxu) (hu₂ _ hy)).le
      · rw [hlast_eq _ hxl]; exact (hu₂ _ hy).le⟩
  have hmne : merged ≠ [] := fun h ↦ by
    have hl := congrArg List.length h
    simp only [merged, List.length_append, List.length_nil] at hl
    have := List.length_pos_iff_ne_nil.mpr hlast_ne; omega
  have hlt1 : u₁.length < (u₁ ++ last).length := by
    rw [List.length_append]; exact Nat.lt_add_of_pos_right (List.length_pos_iff_ne_nil.mpr hlast_ne)
  have hrow : u₁.length < merged.length := by
    change u₁.length < (u₁ ++ last ++ u₂).length; rw [List.length_append]; omega
  have hbar : ∀ h : u₁.length < merged.length, merged[u₁.length]'h = B := fun h ↦ by
    change (u₁ ++ last ++ u₂)[u₁.length]'h = B
    rw [List.getElem_append_left hlt1, List.getElem_append_right (Nat.le_refl _)]
    have h0 : 0 < last.length := List.length_pos_iff_ne_nil.mpr hlast_ne
    exact (getElem_congr rfl (Nat.sub_self _) _ h0).trans
      (by rw [← List.head_eq_getElem hlast_ne]; exact hlast_eq _ (List.head_mem hlast_ne))
  have hperm : merged.Perm (Tk ++ last) := by
    have hp₁ : (u₁ ++ last ++ u₂).Perm (u₁ ++ u₂ ++ last) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left u₁ List.perm_append_comm
    exact hp₁.trans (List.Perm.append_right last (by rw [List.takeWhile_append_dropWhile]))
  exact ⟨hmsort, hmne, hrow, hbar, hu₂, hperm⟩

private def markedWBTGroupsSplit {d : ℕ} (G : MarkedWBTGroups d)
    (hrest : wbtRest G ≠ []) : MarkedWBTGroups d :=
  let gs := G.groups; let init := gs.dropLast; let last := gs.getLast G.ne_nil
  let r := G.mark.row; let hr := G.mark.row_lt; let B := G.mark.bar
  let above := last.take r
  let vbars := (last.drop r).takeWhile fun y ↦ decide (y = B)
  let below := (last.drop r).dropWhile fun y ↦ decide (y = B)
  let rest := above ++ below
  have hsp := wbt_split_spec (G.sorted _ (List.getLast_mem G.ne_nil)) hr B G.mark.bar_def
  let gs' := init ++ [rest, vbars]
  have hv0 : vbars = B :: ((G.groups.getLast G.ne_nil).drop (G.mark.row + 1)).takeWhile
      fun y ↦ decide (y = B) := hsp.2.2.1
  have hvne : vbars ≠ [] := by rw [hv0]; exact List.cons_ne_nil _ _
  have hmem : ∀ g ∈ gs', g ≠ [] := fun g hg ↦ by
    simp only [gs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h1 | rfl | rfl
    exacts [G.mem_ne _ (List.dropLast_sublist _ |>.subset h1), hrest, hvne]
  have hsrt : ∀ g ∈ gs', g.Pairwise (· ≤ ·) := fun g hg ↦ by
    simp only [gs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h1 | rfl | rfl
    exacts [G.sorted _ (List.dropLast_sublist _ |>.subset h1), hsp.1, hsp.2.1]
  have hsum : (gs'.flatten.map Bar.lenNat).sum = d := by
    have hfl : gs'.flatten = init.flatten ++ (rest ++ vbars) := by simp [gs']
    have hperm : (rest ++ vbars).Perm last := by
      have hlast_eq : last = above ++ vbars ++ below := hsp.2.2.2.2.2.2
      rw [hlast_eq, List.append_assoc]
      exact (List.Perm.append_left above List.perm_append_comm).symm.trans
        (by rw [List.append_assoc])
    rw [hfl, List.map_append, List.sum_append, (hperm.map Bar.lenNat).sum_eq]
    exact markedWBTGroups_sum_len_of_last G
  have hne' : gs' ≠ [] := by simp [gs']
  have hlast' : gs'.getLast hne' = vbars := getLast_append_two init rest vbars hne'
  have hrow' : 0 < (gs'.getLast hne').length := by rw [hlast', hv0]; simp
  have hbar' : (gs'.getLast hne')[0]'hrow' = B := by
    have h0 : 0 < vbars.length := by rw [hv0]; exact Nat.succ_pos _
    exact (getElem_congr hlast' rfl hrow' h0).trans (by simp [hv0])
  ⟨gs', hne', hmem, hsrt, hsum, mkCellMark G.mark 0 hrow' hbar'⟩

private def markedWBTGroupsMerge {d : ℕ} (G : MarkedWBTGroups d)
    (hinit : G.groups.dropLast ≠ []) (hrest : wbtRest G = []) : MarkedWBTGroups d :=
  let gs := G.groups; let init := gs.dropLast; let last := gs.getLast G.ne_nil
  let Tk := init.getLast hinit; let init' := init.dropLast
  let B := G.mark.bar
  let u₁ := Tk.takeWhile fun y ↦ decide (y ≤ B)
  let u₂ := Tk.dropWhile fun y ↦ decide (y ≤ B)
  let merged := u₁ ++ last ++ u₂
  have hTk_mem : Tk ∈ gs := List.dropLast_sublist _ |>.subset (List.getLast_mem hinit)
  have hlast_eq : ∀ x ∈ last, x = B := (wbt_all_eq_of_rest_nil G.mark.row_lt hrest).2
  have hm := wbt_merge_spec (G.sorted _ hTk_mem) (G.sorted _ (List.getLast_mem G.ne_nil))
    (G.mem_ne _ (List.getLast_mem G.ne_nil)) hlast_eq
  let gs' := init' ++ [merged]
  have hmem : ∀ g ∈ gs', g ≠ [] := fun g hg ↦ by
    simp only [gs', List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    exacts [G.mem_ne _ (List.dropLast_sublist _ |>.subset (List.dropLast_sublist _ |>.subset h1)),
      hm.2.1]
  have hsrt : ∀ g ∈ gs', g.Pairwise (· ≤ ·) := fun g hg ↦ by
    simp only [gs', List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    exacts [G.sorted _ (List.dropLast_sublist _ |>.subset (List.dropLast_sublist _ |>.subset h1)),
      hm.1]
  have hsum : (gs'.flatten.map Bar.lenNat).sum = d := by
    have hfl1 : init.flatten = init'.flatten ++ Tk := by
      dsimp only [init, init', Tk]
      conv_lhs => rw [← List.dropLast_append_getLast hinit, List.flatten_append,
        List.flatten_singleton]
    have hfl2 : gs'.flatten = init'.flatten ++ merged := by simp [gs']
    have hsG := markedWBTGroups_sum_len_of_last G
    rw [hfl1, List.map_append, List.sum_append, add_assoc] at hsG
    rw [hfl2, List.map_append, List.sum_append, (hm.2.2.2.2.2.map Bar.lenNat).sum_eq,
      List.map_append, List.sum_append]
    exact hsG
  have hne' : gs' ≠ [] := by simp [gs']
  have hlast' : gs'.getLast hne' = merged := List.getLast_concat
  have hrow' : u₁.length < (gs'.getLast hne').length := hlast' ▸ hm.2.2.1
  have hbar' : (gs'.getLast hne')[u₁.length]'hrow' = B :=
    (getElem_congr hlast' rfl hrow' hm.2.2.1).trans (hm.2.2.2.1 hm.2.2.1)
  ⟨gs', hne', hmem, hsrt, hsum, mkCellMark G.mark u₁.length hrow' hbar'⟩

private def markedWBTGroupsInv {d : ℕ} (G : MarkedWBTGroups d) : MarkedWBTGroups d :=
  if hrest : wbtRest G ≠ [] then markedWBTGroupsSplit G hrest
  else if hinit : G.groups.dropLast ≠ [] then
    markedWBTGroupsMerge G hinit (not_ne_iff.mp hrest)
  else G

private theorem markedWBTGroupsInv_of_split {d : ℕ} (G : MarkedWBTGroups d)
    (hrest : wbtRest G ≠ []) : markedWBTGroupsInv G = markedWBTGroupsSplit G hrest := by
  dsimp only [markedWBTGroupsInv]; rw [dite_eq_left hrest]

private theorem markedWBTGroupsInv_of_merge {d : ℕ} (G : MarkedWBTGroups d)
    (hrest : wbtRest G = []) (hinit : G.groups.dropLast ≠ []) :
    markedWBTGroupsInv G = markedWBTGroupsMerge G hinit hrest := by
  dsimp only [markedWBTGroupsInv]; rw [dite_eq_right (not_not.mpr hrest), dite_eq_left hinit]

private theorem markedWBTGroupsSplit_props {d : ℕ} (G : MarkedWBTGroups d)
    (hrest : wbtRest G ≠ []) :
    let G' := markedWBTGroupsSplit G hrest
    wbtRest G' = [] ∧ G'.groups.dropLast ≠ [] := by
  set G' := markedWBTGroupsSplit G hrest
  have hsp := wbt_split_spec (G.sorted _ (List.getLast_mem G.ne_nil)) G.mark.row_lt
    G.mark.bar G.mark.bar_def
  have hlast' : G'.groups.getLast G'.ne_nil =
      ((G.groups.getLast G.ne_nil).drop G.mark.row).takeWhile
        fun y ↦ decide (y = G.mark.bar) := getLast_append_two _ _ _ G'.ne_nil
  have hbar' : G'.mark.bar = G.mark.bar := by
    rw [CellMark.bar_def]
    have h0 : 0 < (((G.groups.getLast G.ne_nil).drop G.mark.row).takeWhile
        fun y ↦ decide (y = G.mark.bar)).length := by rw [hsp.2.2.1]; exact Nat.succ_pos _
    exact (getElem_congr hlast' (show G'.mark.row = 0 from rfl) G'.mark.row_lt h0).trans
      (by simp [hsp.2.2.1])
  refine ⟨?_, ?_⟩
  · dsimp only [wbtRest]
    rw [show G'.mark.row = 0 from rfl, List.take_zero, List.drop_zero, List.nil_append, hbar',
      hlast', List.dropWhile_eq_nil_iff]
    intro x hx; exact decide_eq_true (hsp.2.2.2.1 x hx)
  · dsimp only [G', markedWBTGroupsSplit]; rw [dropLast_append_two]; simp

private theorem markedWBTGroupsMerge_props {d : ℕ} (G : MarkedWBTGroups d)
    (hinit : G.groups.dropLast ≠ []) (hrest : wbtRest G = []) :
    wbtRest (markedWBTGroupsMerge G hinit hrest) = G.groups.dropLast.getLast hinit := by
  set G' := markedWBTGroupsMerge G hinit hrest
  let Tk := G.groups.dropLast.getLast hinit; let last := G.groups.getLast G.ne_nil
  let B := G.mark.bar
  let u₁ := Tk.takeWhile fun y ↦ decide (y ≤ B)
  let u₂ := Tk.dropWhile fun y ↦ decide (y ≤ B)
  have hTk_sort := G.sorted _ (List.dropLast_sublist _ |>.subset (List.getLast_mem hinit))
  have hlast_eq := (wbt_all_eq_of_rest_nil G.mark.row_lt hrest).2
  have hm := wbt_merge_spec hTk_sort (G.sorted _ (List.getLast_mem G.ne_nil))
    (G.mem_ne _ (List.getLast_mem G.ne_nil)) hlast_eq
  have hlast' : G'.groups.getLast G'.ne_nil = u₁ ++ last ++ u₂ := List.getLast_concat
  have hbar' : G'.mark.bar = B := by
    rw [CellMark.bar_def]
    exact (getElem_congr hlast' (show G'.mark.row = u₁.length from rfl)
      G'.mark.row_lt hm.2.2.1).trans (hm.2.2.2.1 hm.2.2.1)
  have hdrop : (u₁ ++ last ++ u₂).drop u₁.length = last ++ u₂ := by
    rw [List.append_assoc, List.drop_left' rfl]
  have hdw : (last ++ u₂).dropWhile (fun y ↦ decide (y = B)) = u₂ :=
    dropWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (hlast_eq x hx))
      (fun x hx ↦ decide_eq_false (ne_of_gt (hm.2.2.2.2.1 x hx)))
  rw [wbtRest, show G'.mark.row = u₁.length from rfl, hbar', hlast', hdrop,
    List.append_assoc, List.take_left' rfl, hdw, List.takeWhile_append_dropWhile]

private theorem markedWBTGroupsInv_involutive {d : ℕ} (G : MarkedWBTGroups d) :
    markedWBTGroupsInv (markedWBTGroupsInv G) = G := by
  by_cases hrest : wbtRest G ≠ []
  · rw [markedWBTGroupsInv_of_split G hrest]
    set G' := markedWBTGroupsSplit G hrest
    have hp := markedWBTGroupsSplit_props G hrest
    rw [markedWBTGroupsInv_of_merge G' hp.1 hp.2]
    have hsp := wbt_split_spec (G.sorted _ (List.getLast_mem G.ne_nil)) G.mark.row_lt
      G.mark.bar G.mark.bar_def
    have hlast' : G'.groups.getLast G'.ne_nil =
        ((G.groups.getLast G.ne_nil).drop G.mark.row).takeWhile
          fun y ↦ decide (y = G.mark.bar) := getLast_append_two _ _ _ G'.ne_nil
    have hbar' : G'.mark.bar = G.mark.bar := by
      rw [CellMark.bar_def]
      have h0 : 0 < (((G.groups.getLast G.ne_nil).drop G.mark.row).takeWhile
          fun y ↦ decide (y = G.mark.bar)).length := by rw [hsp.2.2.1]; exact Nat.succ_pos _
      exact (getElem_congr hlast' (show G'.mark.row = 0 from rfl) G'.mark.row_lt h0).trans
        (by simp [hsp.2.2.1])
    have hdl : G'.groups.dropLast = G.groups.dropLast ++ [wbtRest G] := dropLast_append_two _ _ _
    have hTk : G'.groups.dropLast.getLast hp.2 = wbtRest G :=
      (getLast_eq_of_eq hdl hp.2 (by simp)).trans List.getLast_concat
    have htw : (G'.groups.dropLast.getLast hp.2).takeWhile
        (fun y ↦ decide (y ≤ G'.mark.bar)) = (G.groups.getLast G.ne_nil).take G.mark.row := by
      rw [hTk, wbtRest, hbar']
      exact takeWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (hsp.2.2.2.2.1 x hx))
        (fun x hx ↦ decide_eq_false (not_le.mpr (hsp.2.2.2.2.2.1 x hx)))
    have hdw : (G'.groups.dropLast.getLast hp.2).dropWhile
        (fun y ↦ decide (y ≤ G'.mark.bar)) =
        ((G.groups.getLast G.ne_nil).drop G.mark.row).dropWhile
          fun y ↦ decide (y = G.mark.bar) := by
      rw [hTk, wbtRest, hbar']
      exact dropWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (hsp.2.2.2.2.1 x hx))
        (fun x hx ↦ decide_eq_false (not_le.mpr (hsp.2.2.2.2.2.1 x hx)))
    refine markedWBTGroups_ext ?_ ?_ rfl
    · change G'.groups.dropLast.dropLast ++ [_ ++ G'.groups.getLast G'.ne_nil ++ _] = G.groups
      rw [htw, hdw, hlast', hdl, List.dropLast_concat, ← hsp.2.2.2.2.2.2,
        List.dropLast_append_getLast G.ne_nil]
    · change ((G'.groups.dropLast.getLast hp.2).takeWhile
        (fun y ↦ decide (y ≤ G'.mark.bar))).length = G.mark.row
      rw [htw, List.length_take, Nat.min_eq_left G.mark.row_lt.le]
  · rw [not_ne_iff] at hrest
    by_cases hinit : G.groups.dropLast ≠ []
    · rw [markedWBTGroupsInv_of_merge G hrest hinit]
      set G' := markedWBTGroupsMerge G hinit hrest
      have hp := markedWBTGroupsMerge_props G hinit hrest
      have hne' : wbtRest G' ≠ [] := by
        rw [hp]; exact G.mem_ne _ (List.dropLast_sublist _ |>.subset (List.getLast_mem hinit))
      rw [markedWBTGroupsInv_of_split G' hne']
      have hall := wbt_all_eq_of_rest_nil G.mark.row_lt hrest
      have hTk_sort := G.sorted _ (List.dropLast_sublist _ |>.subset (List.getLast_mem hinit))
      have hm := wbt_merge_spec hTk_sort (G.sorted _ (List.getLast_mem G.ne_nil))
        (G.mem_ne _ (List.getLast_mem G.ne_nil)) hall.2
      have hlast' : G'.groups.getLast G'.ne_nil =
          _ ++ G.groups.getLast G.ne_nil ++ _ := List.getLast_concat
      have hbar' : G'.mark.bar = G.mark.bar := by
        rw [CellMark.bar_def]
        exact (getElem_congr hlast' (show G'.mark.row = _ from rfl) G'.mark.row_lt
          hm.2.2.1).trans (hm.2.2.2.1 hm.2.2.1)
      have hrow' : G'.mark.row = ((G.groups.dropLast.getLast hinit).takeWhile
          fun y ↦ decide (y ≤ G.mark.bar)).length := rfl
      have hdrop : (G'.groups.getLast G'.ne_nil).drop G'.mark.row =
          G.groups.getLast G.ne_nil ++
            ((G.groups.dropLast.getLast hinit).dropWhile
              fun y ↦ decide (y ≤ G.mark.bar)) := by
        rw [hrow', hlast', List.append_assoc, List.drop_left' rfl]
      have hvb : ((G'.groups.getLast G'.ne_nil).drop G'.mark.row).takeWhile
          (fun y ↦ decide (y = G'.mark.bar)) = G.groups.getLast G.ne_nil := by
        rw [hdrop, hbar']
        exact takeWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (hall.2 x hx))
          (fun x hx ↦ decide_eq_false (ne_of_gt (hm.2.2.2.2.1 x hx)))
      refine markedWBTGroups_ext ?_ hall.1.symm rfl
      change G'.groups.dropLast ++ [wbtRest G', _] = G.groups
      have hdl' : G'.groups.dropLast = G.groups.dropLast.dropLast := List.dropLast_concat
      rw [hdl', hp, hvb, show [G.groups.dropLast.getLast hinit, G.groups.getLast G.ne_nil] =
          [G.groups.dropLast.getLast hinit] ++ [G.groups.getLast G.ne_nil] from rfl,
        ← List.append_assoc, List.dropLast_append_getLast hinit,
        List.dropLast_append_getLast G.ne_nil]
    · simp [markedWBTGroupsInv, hrest, hinit]

private theorem markedWBTGroupsInv_monom {d : ℕ} (G : MarkedWBTGroups d) :
    ((markedWBTGroupsInv G).groups.flatten.map Bar.monom).sum =
      (G.groups.flatten.map Bar.monom).sum := by
  refine (List.Perm.map Bar.monom ?_).sum_eq
  by_cases hrest : wbtRest G ≠ []
  · rw [markedWBTGroupsInv_of_split G hrest]
    have hsp := wbt_split_spec (G.sorted _ (List.getLast_mem G.ne_nil)) G.mark.row_lt
      G.mark.bar G.mark.bar_def
    have hperm : (wbtRest G ++ ((G.groups.getLast G.ne_nil).drop G.mark.row).takeWhile
        (fun y ↦ decide (y = G.mark.bar))).Perm (G.groups.getLast G.ne_nil) := by
      conv_rhs => rw [hsp.2.2.2.2.2.2]
      dsimp only [wbtRest]
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    have hfl : G.groups.flatten =
        G.groups.dropLast.flatten ++ G.groups.getLast G.ne_nil := by
      conv_lhs => rw [← List.dropLast_append_getLast G.ne_nil]; simp
    change (G.groups.dropLast ++ [wbtRest G, _]).flatten.Perm G.groups.flatten
    rw [hfl, List.flatten_append, List.flatten_cons, List.flatten_singleton, ← List.append_assoc,
      List.append_assoc]
    exact List.Perm.append_left _ hperm
  · rw [not_ne_iff] at hrest
    by_cases hinit : G.groups.dropLast ≠ []
    · rw [markedWBTGroupsInv_of_merge G hrest hinit]
      have hTk_sort := G.sorted _ (List.dropLast_sublist _ |>.subset (List.getLast_mem hinit))
      have hall := wbt_all_eq_of_rest_nil G.mark.row_lt hrest
      have hm := wbt_merge_spec hTk_sort (G.sorted _ (List.getLast_mem G.ne_nil))
        (G.mem_ne _ (List.getLast_mem G.ne_nil)) hall.2
      have hfl : G.groups.flatten = G.groups.dropLast.dropLast.flatten ++
          (G.groups.dropLast.getLast hinit ++ G.groups.getLast G.ne_nil) := by
        conv_lhs => rw [← List.dropLast_append_getLast G.ne_nil,
          ← List.dropLast_append_getLast hinit]
        simp [List.append_assoc]
      change (G.groups.dropLast.dropLast ++ [_]).flatten.Perm G.groups.flatten
      rw [hfl, List.flatten_append, List.flatten_singleton]
      exact List.Perm.append_left _ hm.2.2.2.2.2
    · simp [markedWBTGroupsInv, hrest, hinit]

private theorem markedWBTGroupsInv_length_ne {d : ℕ} {G : MarkedWBTGroups d}
    (h : markedWBTGroupsInv G ≠ G) :
    (markedWBTGroupsInv G).groups.length = G.groups.length + 1 ∨
      G.groups.length = (markedWBTGroupsInv G).groups.length + 1 := by
  by_cases hrest : wbtRest G ≠ []
  · rw [markedWBTGroupsInv_of_split G hrest]
    left; change (G.groups.dropLast ++ [wbtRest G, _]).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_dropLast]
    have := List.length_pos_iff_ne_nil.mpr G.ne_nil; omega
  · rw [not_ne_iff] at hrest
    by_cases hinit : G.groups.dropLast ≠ []
    · rw [markedWBTGroupsInv_of_merge G hrest hinit]
      right; change G.groups.length = (G.groups.dropLast.dropLast ++ [_]).length + 1
      simp only [List.length_append, List.length_singleton, List.length_dropLast]
      have h1 : 1 < G.groups.length := by
        have := List.length_pos_iff_ne_nil.mpr hinit; rw [List.length_dropLast] at this; omega
      omega
    · exact absurd (by simp [markedWBTGroupsInv, hrest, hinit]) h

private theorem markedWBTGroupsInv_fixed_iff {d : ℕ} (G : MarkedWBTGroups d) :
    markedWBTGroupsInv G = G ↔ G.groups.length = 1 ∧ G.mark.row = 0 ∧
      ∀ x ∈ G.groups.getLast G.ne_nil, x = G.mark.bar := by
  constructor
  · intro hfix
    have hrest : wbtRest G = [] := by
      by_contra hne
      have hlen := congrArg (fun X : MarkedWBTGroups d ↦ X.groups.length) hfix
      rw [markedWBTGroupsInv_of_split G hne] at hlen
      change (G.groups.dropLast ++ [wbtRest G, _]).length = G.groups.length at hlen
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.length_dropLast] at hlen
      have := List.length_pos_iff_ne_nil.mpr G.ne_nil; omega
    have hinit : G.groups.dropLast = [] := by
      by_contra hne
      have hlen := congrArg (fun X : MarkedWBTGroups d ↦ X.groups.length) hfix
      rw [markedWBTGroupsInv_of_merge G hrest hne] at hlen
      change (G.groups.dropLast.dropLast ++ [_]).length = G.groups.length at hlen
      simp only [List.length_append, List.length_singleton, List.length_dropLast] at hlen
      have := List.length_pos_iff_ne_nil.mpr hne; rw [List.length_dropLast] at this; omega
    have hlen1 : G.groups.length = 1 := by
      have := congrArg List.length hinit; simp only [List.length_dropLast, List.length_nil] at this
      have := List.length_pos_iff_ne_nil.mpr G.ne_nil; omega
    have hall := wbt_all_eq_of_rest_nil G.mark.row_lt hrest
    exact ⟨hlen1, hall.1, hall.2⟩
  · rintro ⟨hlen1, hr0, hall⟩
    have hinit : G.groups.dropLast = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_dropLast, hlen1]
    have hrest : wbtRest G = [] := by
      rw [wbtRest, hr0, List.take_zero, List.drop_zero, List.nil_append, List.dropWhile_eq_nil_iff]
      intro x hx; exact decide_eq_true (hall x hx)
    simp [markedWBTGroupsInv, hrest, hinit]

private def markedWBTGroupsFixedEquiv (d : ℕ) (hd : 0 < d) :
    {G : MarkedWBTGroups d // markedWBTGroupsInv G = G} ≃ MarkedRBT d where
  toFun x :=
    let G := x.1; have hfix := (markedWBTGroupsInv_fixed_iff G).mp x.2
    let last := G.groups.getLast G.ne_nil
    have hgs_eq : G.groups = [last] := by
      have h1 := List.dropLast_append_getLast G.ne_nil
      have hdn : G.groups.dropLast = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_dropLast, hfix.1]
      rw [hdn, List.nil_append] at h1; exact h1.symm
    have hsum : (last.map Bar.lenNat).sum = d := by
      have hs := G.sum_len; rw [hgs_eq, List.flatten_singleton] at hs; exact hs
    let R : RBT d :=
      ⟨⟨last, G.sorted _ (List.getLast_mem G.ne_nil), hsum⟩,
        (WBT.isRect_iff _).mpr fun a ha b hb ↦ (hfix.2.2 a ha).trans (hfix.2.2 b hb).symm⟩
    have hmb : R.markBound = G.mark.bar.lenNat := by
      cases hl : last with
      | nil => exact absurd hl (G.mem_ne _ (List.getLast_mem G.ne_nil))
      | cons b bs =>
        rw [RBT.markBound_def, show R.toWBT.bars = last from rfl, hl]
        have hlt : 0 < last.length := hl ▸ Nat.succ_pos _
        have hb : G.mark.bar = b := by
          rw [CellMark.bar_def]
          exact (getElem_congr hl (by rw [hfix.2.1]) G.mark.row_lt (Nat.succ_pos _)).trans rfl
        rw [hb]
    ⟨R, ⟨G.mark.col, by rw [hmb, CellMark.bar_def]; exact G.mark.col_lt⟩⟩
  invFun M :=
    let bars := M.toRBT.toWBT.bars
    have hne : bars ≠ [] := M.toRBT.toWBT.bars_nonempty_of_pos hd
    let gs := [bars]
    have hmem : ∀ g ∈ gs, g ≠ [] := fun g hg ↦ (List.mem_singleton.mp hg).symm ▸ hne
    have hsrt : ∀ g ∈ gs, g.Pairwise (· ≤ ·) := fun g hg ↦
      (List.mem_singleton.mp hg).symm ▸ M.toRBT.toWBT.sorted
    have hsum : (gs.flatten.map Bar.lenNat).sum = d := by simpa [gs] using M.toRBT.toWBT.sum_len
    have hgs_ne : gs ≠ [] := List.cons_ne_nil _ _
    have hlast : gs.getLast hgs_ne = bars := List.getLast_singleton _
    have hrow : 0 < (gs.getLast hgs_ne).length := List.length_pos_iff_ne_nil.mpr hne
    have hmb : M.toRBT.markBound = ((gs.getLast hgs_ne)[0]'hrow).lenNat := by
      cases hb : bars with
      | nil => exact absurd hb hne
      | cons b bs =>
        rw [RBT.markBound_def, show M.toRBT.toWBT.bars = bars from rfl, hb]
        have h0 := getElem_congr (hlast.trans hb) rfl hrow (by simp)
        simpa using congrArg Bar.lenNat h0.symm
    let G : MarkedWBTGroups d := ⟨gs, hgs_ne, hmem, hsrt, hsum, ⟨0, hrow, M.mark.1, hmb ▸ M.mark.2⟩⟩
    ⟨G, (markedWBTGroupsInv_fixed_iff G).mpr ⟨rfl, rfl, fun x hx ↦ by
      rw [CellMark.bar_def]
      exact (WBT.isRect_iff _).mp M.toRBT.isRect x hx _ (List.getElem_mem _)⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hfix := (markedWBTGroupsInv_fixed_iff x.1).mp x.2
    have hgs_eq : x.1.groups = [x.1.groups.getLast x.1.ne_nil] := by
      have h1 := List.dropLast_append_getLast x.1.ne_nil
      have hdn : x.1.groups.dropLast = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_dropLast, hfix.1]
      rw [hdn, List.nil_append] at h1; exact h1.symm
    exact markedWBTGroups_ext hgs_eq.symm hfix.2.1.symm rfl
  right_inv M := by rcases M with ⟨⟨⟨_, _, _⟩, _⟩, ⟨_, _⟩⟩; rfl

private theorem markedWBTGroupsFixedEquiv_monom (d : ℕ) (hd : 0 < d)
    (x : {G : MarkedWBTGroups d // markedWBTGroupsInv G = G}) :
    (markedWBTGroupsFixedEquiv d hd x).monom = (x.1.groups.flatten.map Bar.monom).sum := by
  have hfix := (markedWBTGroupsInv_fixed_iff x.1).mp x.2
  have hgs_eq : x.1.groups = [x.1.groups.getLast x.1.ne_nil] := by
    have h1 := List.dropLast_append_getLast x.1.ne_nil
    have hdn : x.1.groups.dropLast = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_dropLast, hfix.1]
    rw [hdn, List.nil_append] at h1; exact h1.symm
  rw [MarkedRBT.monom_def, RBT.monom_def, WBT.monom_def]
  change ((x.1.groups.getLast x.1.ne_nil).map Bar.monom).sum = _
  conv_rhs => rw [hgs_eq, List.flatten_singleton]

/-- Sign-reversing involution $\sigma^P_H$ on marked square-free `PWBT`s of size `d`:
splits out the block of bars identical to the marked bar `B*` weakly below `B*` in the last
tableau, or merges a single-bar-type marked last tableau into the preceding tableau. -/
def markedPwbtInv {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) :
    Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1 :=
  (markedWbtGroupsEquiv d).symm (markedWBTGroupsInv (markedWbtGroupsEquiv d p))

@[simp]
theorem markedPwbtInv_involutive {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) :
    markedPwbtInv (markedPwbtInv p) = p := by
  simp [markedPwbtInv, markedWBTGroupsInv_involutive]

@[simp]
theorem markedPwbtInv_monom {d : ℕ}
    (p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) :
    (markedPwbtInv p).2.monom = p.2.monom := by
  rw [← wbtGroupsOfMarked_monom, show wbtGroupsOfMarked (markedPwbtInv p) =
      markedWBTGroupsInv (wbtGroupsOfMarked p) from (markedWbtGroupsEquiv d).apply_symm_apply _,
    markedWBTGroupsInv_monom, wbtGroupsOfMarked_monom]

theorem markedPwbtInv_length_ne {d : ℕ}
    {p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1}
    (h : markedPwbtInv p ≠ p) :
    (markedPwbtInv p).1.1.length = p.1.1.length + 1 ∨
      p.1.1.length = (markedPwbtInv p).1.1.length + 1 := by
  have hG : markedWBTGroupsInv (markedWbtGroupsEquiv d p) ≠ markedWbtGroupsEquiv d p := by
    intro heq; apply h; rw [markedPwbtInv, heq, Equiv.symm_apply_apply]
  have hlen := markedWBTGroupsInv_length_ne hG
  rw [← wbtGroupsOfMarked_length p, ← wbtGroupsOfMarked_length (markedPwbtInv p),
    show wbtGroupsOfMarked (markedPwbtInv p) =
      markedWBTGroupsInv (wbtGroupsOfMarked p) from (markedWbtGroupsEquiv d).apply_symm_apply _]
  exact hlen

theorem markedPwbtInv_neg_pow_length_sub_one (R : Type*) [CommRing R] {d : ℕ}
    {p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1}
    (h : markedPwbtInv p ≠ p) :
    (-1 : R) ^ ((markedPwbtInv p).1.1.length - 1) = - (-1 : R) ^ (p.1.1.length - 1) := by
  have h1 : 1 ≤ p.1.1.length := p.2.blocks_pos
  have h2 : 1 ≤ (markedPwbtInv p).1.1.length := (markedPwbtInv p).2.blocks_pos
  rcases markedPwbtInv_length_ne h with hinc | hdec
  · rw [show (markedPwbtInv p).1.1.length - 1 = (p.1.1.length - 1) + 1 by omega, neg_one_pow_succ]
  · rw [show p.1.1.length - 1 = ((markedPwbtInv p).1.1.length - 1) + 1 by omega,
      neg_one_pow_succ, neg_neg]

/-- Bijection between fixed points of `markedPwbtInv` and `MarkedRBT d` (`0 < d`). -/
def markedPwbtInvFixedEquiv (d : ℕ) (hd : 0 < d) :
    {p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1 //
      markedPwbtInv p = p} ≃ MarkedRBT d :=
  (Equiv.subtypeEquiv (markedWbtGroupsEquiv d) fun p ↦ by
    rw [show (markedPwbtInv p = p) ↔
      markedWBTGroupsInv (markedWbtGroupsEquiv d p) = markedWbtGroupsEquiv d p from by
        rw [markedPwbtInv, Equiv.symm_apply_eq]]).trans (markedWBTGroupsFixedEquiv d hd)

@[simp]
theorem markedPwbtInv_fixed_equiv_monom (d : ℕ) (hd : 0 < d)
    (x : {p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1 //
      markedPwbtInv p = p}) :
    (markedPwbtInvFixedEquiv d hd x).monom = x.1.2.monom := by
  dsimp only [markedPwbtInvFixedEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  rw [markedWBTGroupsFixedEquiv_monom]; exact wbtGroupsOfMarked_monom x.1

/-- Proposition `prop:P-H,P-E` (1) for `0 < d`:
`P_d = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ) - 1} L(δ) H_δ`. -/
theorem PGen_eq_sum_squarefree_lastSize_HGen (R : Type*) [CommRing R] (d : ℕ) (hd : 0 < d) :
    PGen R d = ∑ δ : {δ : PolyComp d // δ.IsSquarefree},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (HGen R) δ.1 := by
  classical
  let fibA : MonoExp →
      Finset (Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) := fun e ↦
    (Finset.univ : Finset {δ : PolyComp d // δ.IsSquarefree}).sigma fun δ ↦
      markedPwbtFiber δ.1 e
  have hA : ∀ (p : Σ δ : {δ : PolyComp d // δ.IsSquarefree}, MarkedPWBT δ.1) (e : MonoExp),
      p ∈ fibA e ↔ p.2.monom = e := fun p e ↦ by simp [fibA]
  have hterm (e : MonoExp) (δ : {δ : PolyComp d // δ.IsSquarefree}) :
      (((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (HGen R) δ.1).1.coeff e =
        (-1 : R) ^ (δ.1.length - 1) *
          ((δ.1.lastSize : R) • evalComp (HGen R) δ.1).1.coeff e := by
    rw [mul_smul, SetLike.val_smul, MvPowerSeries.coeff_smul]
  have hsum : ∀ e : MonoExp,
      (∑ δ : {δ : PolyComp d // δ.IsSquarefree},
        ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) • evalComp (HGen R) δ.1).1.coeff e =
        ∑ p ∈ fibA e, (-1 : R) ^ (p.1.1.length - 1) := by
    intro e
    rw [← Subalgebra.val_apply (PSym R), map_sum, map_sum]
    simp_rw [Subalgebra.val_apply, hterm, coeff_lastSize_evalComp_HGen_eq_sum_markedPwbtFiber,
      Finset.mul_sum, fibA, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
    rw [isSquarefree_wtStar_eq_one δ T, Nat.cast_one, mul_one]
  refine (PSym.eq_of_fiber_involution_equiv fibA (markedRbtFiber d) hA
    (fun _ _ ↦ mem_markedRbtFiber_iff) (fun p ↦ (-1 : R) ^ (p.1.1.length - 1))
    (fun _ ↦ (1 : R)) hsum (coeff_PGen_eq_sum_markedRbtFiber d)
    markedPwbtInv markedPwbtInv_involutive (fun p ↦ markedPwbtInv_monom p)
    (fun _ hne ↦ markedPwbtInv_neg_pow_length_sub_one R hne)
    (markedPwbtInvFixedEquiv d hd) (markedPwbtInv_fixed_equiv_monom d hd)
    (fun x ↦ ?_)).symm
  have hxG := (markedWBTGroupsInv_fixed_iff (markedWbtGroupsEquiv d x.1)).mp (by
    rw [← (markedWbtGroupsEquiv d).symm_apply_eq]; exact x.2)
  have hlen1 : x.1.1.1.length = 1 := by
    rw [← wbtGroupsOfMarked_length x.1]; exact hxG.1
  simp [hlen1]

/-- Adams-scaled block `H`-expansion of `P_{d^r}`:
`P_{d^r} = ∑_{δ ∈ PCom_sqf(d)} (-1)^{ℓ(δ) - 1} L(δ) H_{δ^r}`. -/
theorem evalBlock_PGen_eq_sum_squarefree_lastSize_HGen (R : Type*) [CommRing R] (b : PolyBlock) :
    evalBlock (PGen R) b = ∑ δ : {δ : PolyComp (b.deg : ℕ) // δ.IsSquarefree},
      ((-1 : R) ^ (δ.1.length - 1) * (δ.1.lastSize : R)) •
        evalComp (HGen R) (δ.1.adams b.mult) := by
  rw [evalBlock_def, PGen_eq_sum_squarefree_lastSize_HGen R (b.deg : ℕ) b.deg.pos, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, evalComp_adams]


end Papers.arxiv_2510_12723
