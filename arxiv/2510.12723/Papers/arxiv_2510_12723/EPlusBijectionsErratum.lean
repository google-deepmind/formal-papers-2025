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
public import Papers.arxiv_2510_12723.PermCycles
public import Papers.arxiv_2510_12723.Combinatorics

/-!
# Section 4.5 (`ssec:U-P`) and Erratum #3 for `arXiv:2510.12723v1`

Formalizes Section 4.5 (`Sec45Config d`, `psiSec45Step`, `psymTM_draft7.tex` lines 1044-1401)
and Erratum #3:

1. **Incompleteness (`psiSec45_incomplete_at_13`)**: at `d = 13` with `T = (2*, 2*, 5*)` and
   `U = (2*)`, none of cases `(1)`, `(2)(a)`, `(2)(b)`, `(2)(c)` holds (`psiSec45Step x = none`).
2. **Non-involutivity & non-injectivity (`psiSec45_not_involutive_at_4`,
   `psiSec45_not_injective_at_4`)**: at `d = 4`, explicit `x ≠ y` and `z` satisfy
   `psiSec45Step x = some z`, `psiSec45Step z = some y`, and `psiSec45Step y = some z`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Section 4.5 Configuration Space (`psymTM_draft7.tex`, lines 1046-1084) -/

/-- Configuration `(α, β, S_α, S_β, S_γ, π, ρ, σ, T, U)` in `S[d]` for Section 4.5
(`psymTM_draft7.tex`, lines 1059-1083). -/
structure Sec45Config (d : ℕ) where
  /-- Layer-1 label subset `S_α ⊆ {1, ..., d}`. -/
  sα : Finset ℕ
  /-- Layer-2 cycle label subset `S_β ⊆ {1, ..., d}`. -/
  sβ : Finset ℕ
  /-- One-line permutation label subset `S_γ ⊆ {1, ..., d}`. -/
  sγ : Finset ℕ
  /-- `S_α` and `S_β` are disjoint. -/
  disj_αβ : Disjoint sα sβ
  /-- `S_α` and `S_γ` are disjoint. -/
  disj_αγ : Disjoint sα sγ
  /-- `S_β` and `S_γ` are disjoint. -/
  disj_βγ : Disjoint sβ sγ
  /-- `(S_α, S_β, S_γ)` covers `{1, ..., d}`. -/
  union_eq : sα ∪ sβ ∪ sγ = Finset.Icc 1 d
  /-- Equal size `|S_γ| = |S_β|`. -/
  card_γβ : sγ.card = sβ.card
  /-- Layer-1 cycle composition `α` of `|S_α|`. -/
  α : Composition sα.card
  /-- Layer-2 cycle composition `β` of `|S_β|`. -/
  β : Composition sβ.card
  /-- Canonical permutation `π ∈ K_α^{S_α}`. -/
  π : KAlphaSet sα α
  /-- Canonical permutation `ρ ∈ K_β^{S_β}`. -/
  ρ : KAlphaSet sβ β
  /-- One-line bijection `σ ∈ S_{|β|}^{S_γ}` mapping `Fin |β|` to `S_γ`. -/
  σ : Fin β.blocks.sum ≃ { x : ℕ // x ∈ sγ }
  /-- Layer-1 marked poly-RBT `T ∈ PRBT*(α^1)`. -/
  T : MarkedPRBT (PolyComp.ofComposition α)
  /-- Layer-2 marked poly-RBT `U ∈ PRBT*(β^2)`. -/
  U : MarkedPRBT ((PolyComp.ofComposition β).adams 2)

/-- The partition identity `|S_α| + 2|S_β| = d` (`psymTM_draft7.tex`, line 1059). -/
theorem Sec45Config.card_eq {d : ℕ} (x : Sec45Config d) : x.sα.card + 2 * x.sβ.card = d := by
  have h1 : (x.sα ∪ x.sβ ∪ x.sγ).card = d := by rw [x.union_eq, Nat.card_Icc]; omega
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨x.disj_αγ, x.disj_βγ⟩),
    Finset.card_union_of_disjoint x.disj_αβ, x.card_γβ] at h1; omega

/-- Monomial exponent `x_T x_U` of a Section 4.5 configuration (`psymTM_draft7.tex`, line 1053). -/
noncomputable def Sec45Config.monom {d : ℕ} (x : Sec45Config d) : MonoExp := x.T.monom + x.U.monom

/-- Sign `(-1)^{ℓ(β)}` of a Section 4.5 configuration (`psymTM_draft7.tex`, line 1053). -/
def Sec45Config.sgn {d : ℕ} (x : Sec45Config d) : ℤ := (-1 : ℤ) ^ x.β.length

/-! ### Private Item State, Canonicalization, and Round-Trip Conversion -/

private def barEq (a b : Bar) : Bool := (a.len : ℕ) == b.len && (a.label : ℕ) == b.label
private theorem barEq_iff (a b : Bar) : barEq a b = true ↔ a = b := by
  simp only [barEq, Bool.and_eq_true, beq_iff_eq, PNat.coe_inj]
  exact ⟨fun ⟨hl, hb⟩ ↦ Bar.ext hl hb, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
private def barsNodup : List Bar → Bool
  | [] => true | b :: bs => !(bs.any (barEq b)) && barsNodup bs
private structure Sec45Item where
  bar : Bar
  rows : ℕ+
  mark : Fin bar.lenNat
  cyc : List ℕ
  cyc_len : cyc.length = (rows : ℕ) * bar.lenNat
  deriving DecidableEq
private theorem Sec45Item.ext_val {x y : Sec45Item} (hb : x.bar = y.bar)
    (hr : (x.rows : ℕ) = y.rows) (hm : x.mark.1 = y.mark.1) (hc : x.cyc = y.cyc) : x = y := by
  rcases x with ⟨_,_,_,_,_⟩; rcases y with ⟨_,_,_,_,_⟩; dsimp only at hb hr hm hc
  subst hb hc; cases PNat.eq hr; cases Fin.ext hm; rfl
private theorem Sec45Item.cyc_ne (it : Sec45Item) : it.cyc ≠ [] := fun h ↦ by
  have := it.cyc_len; have := Nat.mul_pos it.rows.pos it.bar.lenNat_pos; simp_all
private def Sec45Item.cycHead (it : Sec45Item) : ℕ := it.cyc.head it.cyc_ne
private abbrev itemsSet (L : List Sec45Item) : Finset ℕ := (L.flatMap Sec45Item.cyc).toFinset
private theorem foldl_min_mem (a : ℕ) (l : List ℕ) : l.foldl min a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b _ ih =>
    rw [List.foldl_cons]; rcases List.mem_cons.mp (ih (min a b)) with hm | hm
    · rw [hm]; rcases min_choice a b with h | h <;> simp [h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
private def listMinIdx : (l : List ℕ) → l ≠ [] → { p : ℕ // p < l.length }
  | [], h => absurd rfl h
  | a :: as, _ => ⟨(a :: as).idxOf (as.foldl min a),
      List.idxOf_lt_length_iff.mpr (foldl_min_mem _ _)⟩
private theorem rotateToMin_nil : rotateToMin ([] : List ℕ) = [] := rfl
private theorem rotateToMin_cons (a : ℕ) (l : List ℕ) :
    rotateToMin (a :: l) = (a :: l).rotate ((a :: l).idxOf (l.foldl min a)) := rfl
private theorem rotateToMin_len (l : List ℕ) : (rotateToMin l).length = l.length := by
  cases l with | nil => rfl | cons a as => rw [rotateToMin_cons, List.length_rotate]
private theorem rotateToMin_perm (l : List ℕ) : (rotateToMin l).Perm l := by
  cases l with | nil => rfl | cons _ _ => exact List.rotate_perm _ _
private def insItem (x : Sec45Item) : List Sec45Item → List Sec45Item
  | [] => [x] | y :: ys => if y.cycHead ≤ x.cycHead then x :: y :: ys else y :: insItem x ys
private def sortItemsDesc : List Sec45Item → List Sec45Item
  | [] => [] | x :: xs => insItem x (sortItemsDesc xs)
private def canonicalizeItems (L : List Sec45Item) : List Sec45Item := sortItemsDesc (L.map fun it ↦
  ⟨it.bar, it.rows, it.mark, rotateToMin it.cyc, by rw [rotateToMin_len, it.cyc_len]⟩)
private theorem insItem_spec (x : Sec45Item) : ∀ L : List Sec45Item, (insItem x L).Perm (x :: L) ∧
    (L.Pairwise (fun a b ↦ b.cycHead ≤ a.cycHead) →
      (insItem x L).Pairwise (fun a b ↦ b.cycHead ≤ a.cycHead))
  | [] => ⟨.refl _, fun _ ↦ List.pairwise_singleton _ _⟩
  | z :: zs => by
    have ih := insItem_spec x zs; dsimp only [insItem]; split_ifs with hzx
    · exact ⟨.refl _, fun h ↦ List.pairwise_cons.mpr ⟨fun y hy ↦ (List.mem_cons.mp hy).elim
        (· ▸ hzx) fun hy' ↦ ((List.pairwise_cons.mp h).1 y hy').trans hzx, h⟩⟩
    · exact ⟨(ih.1.cons z).trans (.swap x z zs), fun h ↦ List.pairwise_cons.mpr ⟨fun y hy ↦
        (List.mem_cons.mp (ih.1.mem_iff.mp hy)).elim (· ▸ le_of_not_ge hzx)
          ((List.pairwise_cons.mp h).1 y), ih.2 (List.pairwise_cons.mp h).2⟩⟩
private theorem sortItemsDesc_spec : ∀ L : List Sec45Item,
    (sortItemsDesc L).Perm L ∧ (sortItemsDesc L).Pairwise (fun a b ↦ b.cycHead ≤ a.cycHead)
  | [] => ⟨.refl _, .nil⟩ | x :: xs => let ih := sortItemsDesc_spec xs
    ⟨(insItem_spec x _).1.trans (ih.1.cons x), (insItem_spec x _).2 ih.2⟩
private theorem canonicalizeItems_flatMap_perm (L : List Sec45Item) :
    ((canonicalizeItems L).flatMap Sec45Item.cyc).Perm (L.flatMap Sec45Item.cyc) := by
  refine (((sortItemsDesc_spec _).1).flatMap fun _ _ ↦ .refl _).trans ?_
  induction L with | nil => rfl | cons _ _ ih =>
    simp only [List.map_cons, List.flatMap_cons]; exact (rotateToMin_perm _).append ih
private theorem items_head_nodup :
    ∀ M : List Sec45Item, (M.flatMap Sec45Item.cyc).Nodup → (M.map Sec45Item.cycHead).Nodup
  | [] => by simp
  | a :: M => fun hm ↦ by
    simp only [List.flatMap_cons, List.nodup_append, List.map_cons, List.nodup_cons] at hm ⊢
    refine ⟨fun hmem ↦ ?_, items_head_nodup M hm.2.1⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hbeq⟩
    exact hm.2.2 _ (List.head_mem a.cyc_ne) _
      (List.mem_flatMap.mpr ⟨b, hb, List.head_mem b.cyc_ne⟩) hbeq.symm
private theorem canonicalizeItems_sortedGT (L : List Sec45Item)
    (hnd : (L.flatMap Sec45Item.cyc).Nodup) :
    ((canonicalizeItems L).map Sec45Item.cycHead).Pairwise (· > ·) := by
  have hnod := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp
    (items_head_nodup _ ((canonicalizeItems_flatMap_perm L).nodup_iff.mpr hnd)))
  exact List.pairwise_map.mpr
    (((sortItemsDesc_spec _).2.and hnod).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne.symm)
private abbrev LayerInv (L : List Sec45Item) : Prop :=
  (∀ it ∈ L, ∀ x ∈ it.cyc, it.cycHead ≤ x) ∧
    (L.map Sec45Item.cycHead).Pairwise (· > ·) ∧ (L.flatMap Sec45Item.cyc).Nodup
private structure ValidSec45State (d : ℕ) (L1 L2 : List Sec45Item) (sig : List ℕ) : Prop where
  h1_min : ∀ it ∈ L1, ∀ x ∈ it.cyc, it.cycHead ≤ x
  h1_sorted : (L1.map Sec45Item.cycHead).Pairwise (· > ·)
  h2_min : ∀ it ∈ L2, ∀ x ∈ it.cyc, it.cycHead ≤ x
  h2_sorted : (L2.map Sec45Item.cycHead).Pairwise (· > ·)
  hnodup : (L1.flatMap Sec45Item.cyc ++ L2.flatMap Sec45Item.cyc ++ sig).Nodup
  hunion : (L1.flatMap Sec45Item.cyc ++ L2.flatMap Sec45Item.cyc ++ sig).toFinset = Icc 1 d
  hlen_eq : sig.length = (L2.flatMap Sec45Item.cyc).length
private theorem valid_canonicalize_state {d : ℕ} {L1₀ L2₀ L1 L2 : List Sec45Item}
    {sig₀ sig : List ℕ} (hv : ValidSec45State d L1₀ L2₀ sig₀)
    (hp : (L1.flatMap Sec45Item.cyc ++ L2.flatMap Sec45Item.cyc ++ sig).Perm
      (L1₀.flatMap Sec45Item.cyc ++ L2₀.flatMap Sec45Item.cyc ++ sig₀))
    (hl : sig.length = (L2.flatMap Sec45Item.cyc).length) :
    ValidSec45State d (canonicalizeItems L1) (canonicalizeItems L2) sig := by
  have hm := hp.nodup_iff.mpr hv.hnodup
  have hp1 := canonicalizeItems_flatMap_perm L1; have hp2 := canonicalizeItems_flatMap_perm L2
  have hp' := ((hp1.append hp2).append (.refl sig)).trans hp
  have hmin (M : List Sec45Item) : ∀ it ∈ canonicalizeItems M, ∀ x ∈ it.cyc, it.cycHead ≤ x := by
    intro _ hit x hx; rcases List.mem_map.mp ((sortItemsDesc_spec _).1.mem_iff.mp hit) with
      ⟨it₀, _, rfl⟩; exact rotateToMin_head_le it₀.cyc it₀.cyc_ne x hx
  refine ⟨hmin L1, canonicalizeItems_sortedGT L1 hm.of_append_left.of_append_left, hmin L2,
    canonicalizeItems_sortedGT L2 hm.of_append_left.of_append_right, hp'.nodup_iff.mpr hv.hnodup,
    by rw [← hv.hunion]; ext z; simp only [List.mem_toFinset]; exact hp'.mem_iff,
    hp2.length_eq ▸ hl⟩
private def markedRbtCast {a b : ℕ} (h : a = b) (M : MarkedRBT a) : MarkedRBT b := h ▸ M
private theorem markedRbtCast_tab {a b : ℕ} (h : a = b) (M : MarkedRBT a) :
    (markedRbtCast h M).toRBT.toWBT.bars = M.toRBT.toWBT.bars ∧
    (markedRbtCast h M).mark.1 = M.mark.1 := by subst h; exact ⟨rfl, rfl⟩
private theorem markedRBT_of_pos_bars {n : ℕ} (hn : 0 < n) (M : MarkedRBT n) :
    ∃ hne : M.toRBT.toWBT.bars ≠ [], let b := M.toRBT.toWBT.bars.head hne
      M.toRBT.toWBT.bars.length * b.lenNat = n ∧ M.toRBT.markBound = b.lenNat := by
  have hne := WBT.bars_nonempty_of_pos hn M.toRBT.toWBT
  have hrep := List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
    (WBT.isRect_iff _).mp M.toRBT.isRect x hx _ (List.head_mem hne)⟩
  refine ⟨hne, ?_, ?_⟩
  · have hs := M.toRBT.toWBT.sum_len
    rwa [congrArg (fun l : List Bar ↦ (l.map Bar.lenNat).sum) hrep, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hs
  · rcases List.exists_cons_of_ne_nil hne with ⟨b, _, hb⟩; simp [RBT.markBound_def, hb]
private def canonSubCycles (L : List Sec45Item) : List (List { x : ℕ // x ∈ itemsSet L }) :=
  L.attach.map fun ⟨it, hit⟩ ↦ it.cyc.attach.map fun ⟨x, hx⟩ ↦
    ⟨x, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨it, hit, hx⟩)⟩
private theorem canonSubCycles_map_val (L : List Sec45Item) :
    (canonSubCycles L).map (List.map Subtype.val) = L.map Sec45Item.cyc := by
  rw [canonSubCycles, List.map_map]; exact List.ext_getElem (by simp)
    fun _ _ _ ↦ List.ext_getElem (by simp) fun _ _ _ ↦ by simp
private theorem map_val_flatten {α : Type*} {p : α → Prop} (cs : List (List { x : α // p x })) :
    cs.flatten.map Subtype.val = (cs.map (List.map Subtype.val)).flatten := by
  induction cs <;> simp [*]
private theorem map_val_filterMap_head? {α : Type*} {p : α → Prop} :
    ∀ cs : List (List { x : α // p x }), (cs.filterMap List.head?).map Subtype.val =
      (cs.map (List.map Subtype.val)).filterMap List.head?
  | [] => rfl | c :: _ => by cases c <;> simp [List.filterMap_cons, map_val_filterMap_head?]
private theorem map_cyc_filterMap_head? : ∀ L : List Sec45Item,
    (L.map Sec45Item.cyc).filterMap List.head? = L.map Sec45Item.cycHead
  | [] => rfl | it :: _ => by
    simp [List.head?_eq_some_head it.cyc_ne, Sec45Item.cycHead, map_cyc_filterMap_head?]
private theorem canonSubCycles_isCanon (L : List Sec45Item) (hL : LayerInv L) :
    IsCanonCycleLists (canonSubCycles L) := by
  have hmv := canonSubCycles_map_val L
  have hflat : (canonSubCycles L).flatten.map Subtype.val = L.flatMap Sec45Item.cyc := by
    rw [map_val_flatten, hmv]; clear * -; induction L <;> simp [*]
  refine ⟨fun _ hc hn ↦ ?_, fun _ hc _ y hy ↦ ?_, ?_, List.Nodup.of_map _ (hflat.symm ▸ hL.2.2),
    fun ⟨x, hx⟩ ↦ let ⟨y, hy, hyx⟩ := List.mem_map.mp (hflat ▸ List.mem_toFinset.mp hx)
      (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy⟩
  · rcases List.mem_map.mp hc with ⟨⟨it, _⟩, _, rfl⟩; simp [it.cyc_ne] at hn
  · rcases List.mem_map.mp hc with ⟨⟨it, hit⟩, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨⟨z, hz⟩, _, rfl⟩
    change _ ≤ z; simpa [List.head_eq_getElem_zero, Sec45Item.cycHead] using hL.1 it hit z hz
  · exact (List.pairwise_map.mp (show (((canonSubCycles L).filterMap List.head?).map
      Subtype.val).Pairwise (· > ·) from by
        rw [map_val_filterMap_head?, hmv, map_cyc_filterMap_head?]; exact hL.2.1)).sortedGT
private def mkLayerComp (L : List Sec45Item) (hnd : (L.flatMap Sec45Item.cyc).Nodup) :
    Composition (itemsSet L).card :=
  ⟨L.map (·.cyc.length), fun hx ↦ by
    rcases List.mem_map.mp hx with ⟨it, _, rfl⟩
    exact List.length_pos_iff.mpr it.cyc_ne,
    by rw [List.toFinset_card_of_nodup hnd, List.length_flatMap]⟩
private theorem canonSubCycles_canonCycleLists (L : List Sec45Item) (hL : LayerInv L) :
    canonCycleLists (((canonSubCycles L).map List.formPerm).prod : PermOnSet (itemsSet L)) =
      canonSubCycles L := by convert canonCycleLists_formPerm_prod (canonSubCycles_isCanon L hL)
private def mkLayerPerm (L : List Sec45Item) (hL : LayerInv L) :
    KAlphaSet (itemsSet L) (mkLayerComp L hL.2.2) :=
  ⟨((canonSubCycles L).map List.formPerm).prod, by
    ext1; rw [cycCompOnSet_blocks, canonSubCycles_canonCycleLists L hL]
    simp [canonSubCycles, mkLayerComp]⟩
private theorem canonCycleListsNat_eq {S : Finset ℕ} (π : PermOnSet S) :
    canonCycleListsNat π = (canonCycleLists π).map (List.map Subtype.val) := rfl
private theorem mkLayerPerm_canon (L : List Sec45Item) (hL : LayerInv L) :
    canonCycleListsNat (mkLayerPerm L hL).1 = L.map Sec45Item.cyc := by
  rw [canonCycleListsNat_eq]; dsimp only [mkLayerPerm]
  rw [canonSubCycles_canonCycleLists L hL, canonSubCycles_map_val]
private def mkPRBT (L : List Sec45Item) {m : ℕ} (δ : PolyComp m) (hlen : δ.blocks.length = L.length)
    (hdeg : ∀ i : Fin δ.blocks.length,
      (δ.blocks[i.1].deg : ℕ) = (L[i.1]'(hlen ▸ i.2)).cyc.length) : MarkedPRBT δ :=
  ⟨fun i ↦ let it := L[i.1]'(hlen ▸ i.2)
    markedRbtCast (by rw [hdeg i, it.cyc_len]) (MarkedRBT.ofReplicate it.bar it.rows it.mark)⟩
private theorem mkPRBT_tab {L : List Sec45Item} {m : ℕ} {δ : PolyComp m}
    {hlen : δ.blocks.length = L.length} {hdeg : ∀ i : Fin δ.blocks.length,
      (δ.blocks[i.1].deg : ℕ) = (L[i.1]'(hlen ▸ i.2)).cyc.length} (j : Fin δ.blocks.length)
    (hj : j.1 < L.length) : ((mkPRBT L δ hlen hdeg) j).toRBT.toWBT.bars =
      List.replicate (L[j.1].rows : ℕ) L[j.1].bar ∧
    ((mkPRBT L δ hlen hdeg) j).mark.1 = L[j.1].mark.1 := by
  dsimp only [mkPRBT]; rw [(markedRbtCast_tab _ _).1, (markedRbtCast_tab _ _).2]; simp
private def equivOfListNodup (l : List ℕ) (m : ℕ) (S : Finset ℕ) (hlen : l.length = m)
    (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ S) : Fin m ≃ { x : ℕ // x ∈ S } where
  toFun i := ⟨l[i.1]'(hlen ▸ i.2), (hmem _).mp (List.getElem_mem _)⟩
  invFun y := ⟨l.idxOf y.1, hlen ▸ List.idxOf_lt_length_iff.mpr ((hmem _).mpr y.2)⟩
  left_inv i := Fin.ext (hnd.getElem_inj_iff.mp (List.getElem_idxOf
    (List.idxOf_lt_length_iff.mpr (List.getElem_mem (hlen ▸ i.2)))))
  right_inv y := Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem _).mpr y.2)))
private def ofValidSec45State {d : ℕ} {L1 L2 : List Sec45Item} {sig : List ℕ}
    (hv : ValidSec45State d L1 L2 sig) : Sec45Config d :=
  have hnd1 := hv.hnodup.of_append_left.of_append_left
  have hnd2 := hv.hnodup.of_append_left.of_append_right; have hnd_s := hv.hnodup.of_append_right
  let disj {a b : List ℕ} (h : List.Disjoint a b) : Disjoint a.toFinset b.toFinset :=
    Finset.disjoint_left.mpr fun _ ha hb ↦ h (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
  let α := mkLayerComp L1 hnd1; let β := mkLayerComp L2 hnd2
  ⟨itemsSet L1, itemsSet L2, sig.toFinset,
    disj (List.disjoint_of_nodup_append hv.hnodup.of_append_left),
    disj fun _ h1 h3 ↦ List.disjoint_of_nodup_append hv.hnodup (List.mem_append_left _ h1) h3,
    disj fun _ h2 h3 ↦ List.disjoint_of_nodup_append hv.hnodup (List.mem_append_right _ h2) h3,
    by rw [← hv.hunion]; ext x; simp,
    by rw [List.toFinset_card_of_nodup hnd_s, List.toFinset_card_of_nodup hnd2, hv.hlen_eq],
    α, β, mkLayerPerm L1 ⟨hv.h1_min, hv.h1_sorted, hnd1⟩,
    mkLayerPerm L2 ⟨hv.h2_min, hv.h2_sorted, hnd2⟩, equivOfListNodup sig β.blocks.sum sig.toFinset
      (by rw [β.blocks_sum, List.toFinset_card_of_nodup hnd2, hv.hlen_eq]) hnd_s
      (fun _ ↦ List.mem_toFinset.symm),
    mkPRBT L1 _ (by simp [PolyComp.ofComposition_blocks, α, mkLayerComp])
      (fun i ↦ by simp [PolyComp.ofComposition_blocks, α, mkLayerComp]),
    mkPRBT L2 _ (by simp [PolyComp.adams_blocks, PolyComp.ofComposition_blocks, β, mkLayerComp])
      (fun i ↦ by simp [PolyComp.adams_blocks, PolyComp.ofComposition_blocks, β, mkLayerComp])⟩
private theorem canonCycleListsNat_len {S : Finset ℕ} {α : Composition S.card}
    (π : KAlphaSet S α) : (canonCycleListsNat π.1).map List.length = α.blocks := by
  simpa [canonCycleListsNat_eq, List.map_map, Function.comp_def] using
    congrArg Composition.blocks π.2
private def extractItems {S : Finset ℕ} {α : Composition S.card} (π : KAlphaSet S α)
    (tabs : (i : Fin α.blocks.length) → MarkedRBT α.blocks[i.1]) : List Sec45Item :=
  List.ofFn fun i : Fin α.blocks.length ↦
    let M := tabs i; have hs := markedRBT_of_pos_bars (α.blocks_pos (List.getElem_mem i.2)) M
    have hi : i.1 < (canonCycleListsNat π.1).length := by
      simpa using i.2.trans_eq (congrArg List.length (canonCycleListsNat_len π)).symm
    have hclen : (canonCycleListsNat π.1)[i.1].length =
        M.toRBT.toWBT.bars.length * (M.toRBT.toWBT.bars.head hs.1).lenNat := by
      have hg := congrArg (fun l : List ℕ ↦ l[i.1]?) (canonCycleListsNat_len π)
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem i.2,
        Option.map_some] at hg; exact (Option.some.inj hg).trans hs.2.1.symm
    ⟨M.toRBT.toWBT.bars.head hs.1, ⟨M.toRBT.toWBT.bars.length, List.length_pos_iff.mpr hs.1⟩,
      ⟨M.mark.1, M.mark.2.trans_eq hs.2.2⟩, (canonCycleListsNat π.1)[i.1], hclen⟩
private def cfgL1 {d : ℕ} (x : Sec45Config d) : List Sec45Item := extractItems x.π fun i ↦
  markedRbtCast (by simp [PolyComp.ofComposition_blocks])
    (x.T ⟨i.1, by simp [PolyComp.ofComposition_blocks]⟩)
private def cfgL2 {d : ℕ} (x : Sec45Config d) : List Sec45Item := extractItems x.ρ fun i ↦
  markedRbtCast (by simp [PolyComp.adams_blocks, PolyComp.ofComposition_blocks])
    (x.U ⟨i.1, by simp [PolyComp.adams_blocks, PolyComp.ofComposition_blocks]⟩)
private def cfgSig {d : ℕ} (x : Sec45Config d) : List ℕ :=
  List.ofFn fun i : Fin x.β.blocks.sum ↦ (x.σ i).1
private theorem extractItems_spec {S : Finset ℕ} {α : Composition S.card} (π : KAlphaSet S α)
    (tabs : (i : Fin α.blocks.length) → MarkedRBT α.blocks[i.1]) : LayerInv (extractItems π tabs) ∧
    (∀ z : ℕ, z ∈ (extractItems π tabs).flatMap Sec45Item.cyc ↔ z ∈ S) := by
  let L := extractItems π tabs; have hcanon := canonCycleLists_isCanon π.1
  have hcl := canonCycleListsNat_len π
  have hmc : L.map Sec45Item.cyc = canonCycleListsNat π.1 :=
    List.ext_getElem (by simp [L, extractItems, hcl.symm]) fun _ _ _ ↦ by simp [L, extractItems]
  have hflat : L.flatMap Sec45Item.cyc = (canonCycleLists π.1).flatten.map Subtype.val := by
    rw [map_val_flatten, ← canonCycleListsNat_eq π.1, ← hmc]; clear * -; induction L <;> simp [*]
  refine ⟨⟨fun _ hit z hz ↦ ?_, ?_, hflat ▸ hcanon.flatten_nodup.map Subtype.val_injective⟩,
    fun z ↦ ?_⟩
  · rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    have hi : i.1 < (canonCycleLists π.1).length := by
      simpa [canonCycleListsNat_eq] using i.2.trans_eq (congrArg List.length hcl).symm
    have hm := List.getElem_mem hi; have hne := hcanon.nonempty _ hm
    rcases List.mem_map.mp (by simpa [extractItems, canonCycleListsNat_eq] using hz :
      z ∈ ((canonCycleLists π.1)[i.1]'hi).map Subtype.val) with ⟨v, hv, rfl⟩
    cases hc : (canonCycleLists π.1)[i.1]'hi with
    | nil => exact absurd hc hne | cons _ _ =>
      simpa [Sec45Item.cycHead, List.head_eq_getElem_zero, canonCycleListsNat_eq, hc] using
        hcanon.head_min _ hm hne v hv
  · rw [← map_cyc_filterMap_head?, hmc, canonCycleListsNat_eq, ← map_val_filterMap_head?,
      List.pairwise_map]; exact hcanon.heads_sortedGT.pairwise
  · rw [hflat, List.mem_map]
    exact ⟨fun ⟨v, _, hvz⟩ ↦ hvz ▸ v.2, fun hz ↦ ⟨⟨z, hz⟩, hcanon.mem_flatten ⟨z, hz⟩, rfl⟩⟩
private theorem configState_valid {d : ℕ} (x : Sec45Config d) :
    ValidSec45State d (cfgL1 x) (cfgL2 x) (cfgSig x) := by
  have h1 : LayerInv (cfgL1 x) ∧ (∀ z, z ∈ (cfgL1 x).flatMap Sec45Item.cyc ↔ z ∈ x.sα) :=
    extractItems_spec x.π _
  have h2 : LayerInv (cfgL2 x) ∧ (∀ z, z ∈ (cfgL2 x).flatMap Sec45Item.cyc ↔ z ∈ x.sβ) :=
    extractItems_spec x.ρ _
  have hm1 : ∀ z, z ∈ (cfgL1 x).flatMap Sec45Item.cyc ↔ z ∈ x.sα := h1.2
  have hm2 : ∀ z, z ∈ (cfgL2 x).flatMap Sec45Item.cyc ↔ z ∈ x.sβ := h2.2
  have hnd2 : ((cfgL2 x).flatMap Sec45Item.cyc).Nodup := h2.1.2.2
  have hms : ∀ z : ℕ, z ∈ cfgSig x ↔ z ∈ x.sγ := fun z ↦ by
    rw [cfgSig, List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (x.σ i).2, fun hz ↦ ⟨x.σ.symm ⟨z, hz⟩, by simp⟩⟩
  refine ⟨h1.1.1, h1.1.2.1, h2.1.1, h2.1.2.1, List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨h1.1.2.2, hnd2, fun _ a _ b h ↦ Finset.disjoint_left.mp x.disj_αβ ((hm1 _).mp a)
      (h ▸ (hm2 _).mp b)⟩, List.nodup_ofFn.mpr fun _ _ hij ↦ x.σ.injective (Subtype.ext hij),
    fun _ a _ b h ↦ (List.mem_append.mp a).elim
      (fun a1 ↦ Finset.disjoint_left.mp x.disj_αγ ((hm1 _).mp a1) (h ▸ (hms _).mp b))
      (fun a2 ↦ Finset.disjoint_left.mp x.disj_βγ ((hm2 _).mp a2) (h ▸ (hms _).mp b))⟩,
    by rw [← x.union_eq]; ext z; simp [hm1, hm2, hms],
    by rw [cfgSig, List.length_ofFn, x.β.blocks_sum, ← List.toFinset_card_of_nodup hnd2]
       congr 1; ext z; simp [hm2]⟩
private theorem extractItems_eq_of {L : List Sec45Item} {S : Finset ℕ} {α : Composition S.card}
    (π : KAlphaSet S α) (tabs : (i : Fin α.blocks.length) → MarkedRBT α.blocks[i.1])
    (hcs : canonCycleListsNat π.1 = L.map Sec45Item.cyc) (hlen : α.blocks.length = L.length)
    (htabs : ∀ (i : ℕ) (hi1 : i < α.blocks.length) (hi2 : i < L.length),
      (tabs ⟨i, hi1⟩).toRBT.toWBT.bars = List.replicate (L[i].rows : ℕ) L[i].bar ∧
      (tabs ⟨i, hi1⟩).mark.1 = L[i].mark.1) : extractItems π tabs = L := by
  refine List.ext_getElem (by simp [extractItems, hlen]) fun i _ hi2 ↦ ?_
  obtain ⟨hb, hm⟩ := htabs i (hlen.symm ▸ hi2) hi2
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero L[i].rows.ne_zero
  have hg := congrArg (fun l : List (List ℕ) ↦ l[i]?) hcs
  rw [List.getElem?_eq_getElem (by simpa [hcs] using hi2),
    List.getElem?_eq_getElem (by simpa using hi2), List.getElem_map] at hg
  simp only [extractItems, List.getElem_ofFn]
  exact Sec45Item.ext_val (by simp [hb, hk, List.replicate_succ]) (by simp [hb]) hm
    (Option.some.inj hg)
private theorem configState_ofValidSec45State {d : ℕ} {L1 L2 : List Sec45Item} {sig : List ℕ}
    (hv : ValidSec45State d L1 L2 sig) : cfgL1 (ofValidSec45State hv) = L1 ∧
    cfgL2 (ofValidSec45State hv) = L2 ∧ cfgSig (ofValidSec45State hv) = sig := by
  have hnd1 := hv.hnodup.of_append_left.of_append_left
  have hnd2 := hv.hnodup.of_append_left.of_append_right
  refine ⟨extractItems_eq_of _ _ (mkLayerPerm_canon L1 ⟨hv.h1_min, hv.h1_sorted, hnd1⟩)
      (by simp [ofValidSec45State, mkLayerComp]) fun i _ hi2 ↦ by
        rw [(markedRbtCast_tab _ _).1, (markedRbtCast_tab _ _).2]
        dsimp only [ofValidSec45State]; exact mkPRBT_tab ⟨i, _⟩ hi2,
    extractItems_eq_of _ _ (mkLayerPerm_canon L2 ⟨hv.h2_min, hv.h2_sorted, hnd2⟩)
      (by simp [ofValidSec45State, mkLayerComp]) fun i _ hi2 ↦ by
        rw [(markedRbtCast_tab _ _).1, (markedRbtCast_tab _ _).2]
        dsimp only [ofValidSec45State]; exact mkPRBT_tab ⟨i, _⟩ hi2,
    List.ext_getElem (by simp only [cfgSig, List.length_ofFn, ofValidSec45State,
      (mkLayerComp L2 hnd2).blocks_sum, List.toFinset_card_of_nodup hnd2, hv.hlen_eq]) fun _ _ _ ↦
      by simp only [cfgSig, ofValidSec45State, List.getElem_ofFn]; rfl⟩

/-! ### Section 4.5 Partial Involution `psiSec45Step` (`psymTM_draft7.tex`, lines 1085-1401) -/

private theorem list_split_elem {α : Type*} (l : List α) (i : ℕ) (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
private theorem list_split_two {α : Type*} (l : List α) {i j : ℕ} (hij : i < j)
    (hj : j < l.length) :
    l = l.take i ++ l[i] :: ((l.drop (i + 1)).take (j - (i + 1)) ++ l[j] :: l.drop (j + 1)) := by
  have h1 := list_split_elem (l.drop (i + 1)) (j - (i + 1)) (by rw [List.length_drop]; omega)
  simp only [List.getElem_drop, List.drop_drop, show i + 1 + (j - (i + 1)) = j from by omega,
    show i + 1 + (j - (i + 1) + 1) = j + 1 from by omega] at h1
  conv_lhs => rw [list_split_elem l i (hij.trans hj)]; rhs; rhs; rw [h1]
private theorem count_take_add_drop (l : List ℕ) (n z : ℕ) :
    (l.take n).count z + (l.drop n).count z = l.count z := by
  rw [← List.count_append, List.take_append_drop]
private theorem count_filter_add_not {α : Type*} (p : α → Bool) (f : α → List ℕ) (L : List α)
    (z : ℕ) : ((L.filter p).flatMap f).count z + ((L.filter fun x ↦ !p x).flatMap f).count z =
      (L.flatMap f).count z := by
  induction L with | nil => simp | cons x _ ih =>
    by_cases h : p x = true <;> simp [h, List.count_append] <;> omega
private theorem rotateRight_count (l : List ℕ) (k z : ℕ) :
    (rotateRight l k).count z = l.count z := (List.rotate_perm l _).count_eq (a := z)
private def hasRepeatAt (items : List Sec45Item) (i : Fin items.length) : Bool :=
  decide (1 < (items[i.1].rows : ℕ)) || (items.take i.1).any fun x ↦ barEq x.bar items[i.1].bar
private def findLastRepeat (items : List Sec45Item) : Option (Fin items.length) :=
  (List.finRange items.length).reverse.find? (hasRepeatAt items)
private def findPrevMatch (items : List Sec45Item) (i : Fin items.length) : Option (Fin i.1) :=
  (List.finRange i.1).reverse.find? fun h ↦ barEq (items[h.1]'(h.2.trans i.2)).bar items[i.1].bar
private def splitCands (items : List Sec45Item) (i : Fin items.length)
    (hOpt : Option (Fin i.1)) : List ℕ :=
  let bnd : WithTop ℕ := hOpt.elim ⊤ fun h ↦ some ((items[h.1]'(h.2.trans i.2)).cycHead)
  (items[i.1].cyc.drop items[i.1].bar.lenNat).filter fun z ↦ decide ((z : WithTop ℕ) < bnd)
private theorem findLastRepeat_some_merge_prev (items : List Sec45Item) (i : Fin items.length)
    (hfind : findLastRepeat items = some i) (hcands : splitCands items i none = [])
    (hh : findPrevMatch items i = none) : False := by
  have hmem := List.find?_some hfind
  simp only [hasRepeatAt, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_take_iff_getElem, barEq_iff] at hmem
  have hrows : 1 < (items[i.1].rows : ℕ) := hmem.elim id fun ⟨_, ⟨k, hk, hxk⟩, hbar⟩ ↦ by
    have hn := List.find?_eq_none.mp hh ⟨k, lt_of_lt_of_le hk (Nat.min_le_left _ _)⟩
      (List.mem_reverse.mpr (List.mem_finRange _))
    simp [hxk ▸ hbar, (barEq_iff _ _).mpr] at hn
  have hafter : 0 < (items[i.1].cyc.drop items[i.1].bar.lenNat).length := by
    rw [List.length_drop, items[i.1].cyc_len]; have := items[i.1].bar.lenNat_pos
    have := Nat.mul_le_mul_right items[i.1].bar.lenNat hrows; omega
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hafter)
  have hzm : z ∈ splitCands items i none :=
    List.mem_filter.mpr ⟨hz, decide_eq_true (WithTop.coe_lt_top z)⟩
  exact List.not_mem_nil (hcands ▸ hzm)
private abbrev StepOut (L1 L2 : List Sec45Item) (sig : List ℕ) : Type :=
  { p : List Sec45Item × List Sec45Item × List ℕ //
    (p.1.flatMap Sec45Item.cyc ++ p.2.1.flatMap Sec45Item.cyc ++ p.2.2).Perm
      (L1.flatMap Sec45Item.cyc ++ L2.flatMap Sec45Item.cyc ++ sig) ∧
    p.2.2.length = (p.2.1.flatMap Sec45Item.cyc).length }
/-- Case (1) (`psymTM_draft7.tex`, lines 1087-1102 & Prop `prop:E-P`, lines 835-880). -/
private def psiLayer2Step (L2 : List Sec45Item) (i : Fin L2.length)
    (hfind : findLastRepeat L2 = some i) :
    { L2' : List Sec45Item // (L2'.flatMap Sec45Item.cyc).Perm (L2.flatMap Sec45Item.cyc) } :=
  let it := L2[i.1]; let dB := it.bar.lenNat
  match hc : splitCands L2 i (findPrevMatch L2 i) with
  | a :: as =>
    let after := it.cyc.drop dB; let idx := dB + after.idxOf (as.foldl min a)
    let j := idx / dB; let c := idx % dB
    have hidx_lt : idx < it.cyc.length := by
      have hp : after.idxOf (as.foldl min a) < after.length :=
        List.idxOf_lt_length_iff.mpr (List.mem_filter.mp (hc ▸ foldl_min_mem a as)).1
      rw [List.length_drop] at hp; omega
    have hjr : j < (it.rows : ℕ) := Nat.div_lt_of_lt_mul (by rwa [it.cyc_len, mul_comm] at hidx_lt)
    ⟨⟨it.bar, ⟨(it.rows : ℕ) - j, Nat.sub_pos_of_lt hjr⟩, ⟨c, Nat.mod_lt idx it.bar.lenNat_pos⟩,
      (it.cyc.drop (j * dB)).rotate c,
      by rw [List.length_rotate, List.length_drop, it.cyc_len, ← Nat.sub_mul]; rfl⟩ ::
      L2.take i.1 ++ ⟨it.bar, ⟨j, Nat.div_pos (Nat.le_add_right dB _) it.bar.lenNat_pos⟩,
      it.mark, it.cyc.take (j * dB), by
        rw [List.length_take, it.cyc_len, min_eq_left (Nat.mul_le_mul_right dB hjr.le)]; rfl⟩ ::
      L2.drop (i.1 + 1), by
      conv_rhs => rw [list_split_elem L2 i.1 i.2]
      rw [List.perm_iff_count]; intro z; simp only [List.flatMap_append, List.flatMap_cons,
        List.count_append, (List.rotate_perm _ _).count_eq]
      have := count_take_add_drop L2[i.1].cyc (j * dB) z; dsimp only [it]; omega⟩
  | [] => match hh : findPrevMatch L2 i with
    | none => False.elim (findLastRepeat_some_merge_prev L2 i hfind (hh ▸ hc) hh)
    | some h =>
      let hIt := L2[h.1]'(h.2.trans i.2); let pref := L2.take i.1
      let hbar : hIt.bar = it.bar := (barEq_iff _ _).mp (List.find?_eq_some_iff_getElem.mp hh).1
      let merged : Sec45Item := ⟨it.bar, it.rows + hIt.rows, it.mark,
        it.cyc ++ rotateRight hIt.cyc hIt.mark.1, by rw [List.length_append, it.cyc_len,
          rotateRight_length, hIt.cyc_len, hbar, PNat.add_coe, Nat.add_mul]⟩
      ⟨pref.take h.1 ++ pref.drop (h.1 + 1) ++ merged :: L2.drop (i.1 + 1), by
        have hp : pref = pref.take h.1 ++ hIt :: pref.drop (h.1 + 1) := by
          have hlt : h.1 < pref.length := by simp [pref, List.length_take_of_le i.2.le, h.2]
          conv_lhs => rw [list_split_elem pref h.1 hlt]; simp [pref, hIt, List.getElem_take]
        conv_rhs => rw [list_split_elem L2 i.1 i.2, show L2.take i.1 = pref from rfl, hp]
        rw [List.perm_iff_count]; intro z; simp only [List.flatMap_append, List.flatMap_cons,
          List.count_append, rotateRight_count, merged, it, hIt]; omega⟩
private def splitIterAux (B : Bar) : ℕ → (rem : List ℕ) → B.lenNat ∣ rem.length → List Sec45Item
  | 0, _, _ | _ + 1, [], _ => []
  | fuel + 1, a :: as, hdvd =>
    let dB := B.lenNat; let pos := (a :: as).idxOf (as.foldl min a); let m := pos / dB
    have hm : m * dB < (a :: as).length := lt_of_le_of_lt (Nat.div_mul_le_self pos dB)
      (List.idxOf_lt_length_iff.mpr (foldl_min_mem a as))
    let chunk := (a :: as).drop (m * dB)
    have hcd : dB ∣ chunk.length := by
      rw [List.length_drop]; exact Nat.dvd_sub hdvd (dvd_mul_left _ _)
    ⟨B, ⟨chunk.length / dB, Nat.div_pos (Nat.le_of_dvd (by rw [List.length_drop]; omega) hcd)
      B.lenNat_pos⟩, ⟨pos % dB, Nat.mod_lt pos B.lenNat_pos⟩, rotateToMin chunk,
      by rw [rotateToMin_len]; exact (Nat.div_mul_cancel hcd).symm⟩ :: splitIterAux B fuel
      ((a :: as).take (m * dB)) (by rw [List.length_take_of_le hm.le]; exact dvd_mul_left _ _)
private theorem splitIterAux_perm (B : Bar) : ∀ (fuel : ℕ) (r : List ℕ) (h : B.lenNat ∣ r.length),
    r.length ≤ fuel → ((splitIterAux B fuel r h).flatMap Sec45Item.cyc).Perm r
  | 0, r, _, hr => by cases r with | nil => simp [splitIterAux] | cons => simp at hr
  | fuel + 1, [], _, _ => by simp [splitIterAux]
  | fuel + 1, a :: as, hd, hle => by
    dsimp only [splitIterAux]
    let dB := B.lenNat; let pos := (a :: as).idxOf (as.foldl min a); let m := pos / dB
    have hm : m * dB < (a :: as).length := lt_of_le_of_lt (Nat.div_mul_le_self pos dB)
      (List.idxOf_lt_length_iff.mpr (foldl_min_mem a as))
    have ih := splitIterAux_perm B fuel ((a :: as).take (m * dB))
      (by rw [List.length_take_of_le hm.le]; exact dvd_mul_left dB m)
      (by rw [List.length_take_of_le hm.le]; exact Nat.le_of_lt_succ (hm.trans_le hle))
    rw [List.perm_iff_count]; intro z; simp only [List.flatMap_cons, List.count_append]
    rw [(rotateToMin_perm _).count_eq, ih.count_eq, Nat.add_comm, count_take_add_drop]
/-- Cases `(2)(a)(ii)` (`psymTM_draft7.tex`, lines 1108-1190) and `(2)(b)(ii)` (line 1301). -/
private def popLayer2ToLayer1 (L1 : List Sec45Item) (u₁ : Sec45Item) (uRest : List Sec45Item)
    (sig : List ℕ) (hlen_sig : sig.length = (u₁.cyc ++ uRest.flatMap Sec45Item.cyc).length)
    (hu1_rows : u₁.rows = 1) : StepOut L1 (u₁ :: uRest) sig :=
  let dA := u₁.bar.lenNat; let s := sig.take dA; let sig' := sig.drop dA
  have hu1_len : u₁.cyc.length = dA := by rw [u₁.cyc_len, hu1_rows, PNat.one_coe, one_mul]
  have hs_len : s.length = dA :=
    List.length_take_of_le (by rw [hlen_sig, List.length_append, hu1_len]; omega)
  have hdrop : sig'.length = (uRest.flatMap Sec45Item.cyc).length := by
    rw [List.length_drop, hlen_sig, List.length_append, hu1_len]; omega
  if s.all fun z ↦ decide (u₁.cycHead < z) then
    ⟨(⟨u₁.bar, 2, u₁.mark, u₁.cyc ++ s,
      by rw [List.length_append, hu1_len, hs_len]; simp [dA, Bar.lenNat_apply]; omega⟩ :: L1,
      uRest, sig'), by
      rw [List.perm_iff_count]; intro z; simp only [List.flatMap_cons, List.count_append]
      have := count_take_add_drop sig dA z; dsimp only [s, sig']; omega, hdrop⟩
  else
    let p := listMinIdx s (List.ne_nil_of_length_pos (hs_len ▸ u₁.bar.lenNat_pos))
    ⟨(u₁ :: ⟨u₁.bar, 1, ⟨p.1, p.2.trans_eq hs_len⟩, rotateToMin s,
      by rw [rotateToMin_len, hs_len]; simp [dA, Bar.lenNat_apply]⟩ :: L1, uRest, sig'), by
      rw [List.perm_iff_count]; intro z; simp only [List.flatMap_cons, List.count_append]
      rw [(rotateToMin_perm s).count_eq (a := z)]; have := count_take_add_drop sig dA z
      dsimp only [s, sig']; omega, hdrop⟩
private def isL1MatchNotL2 (L1 L2 : List Sec45Item) (i : Fin L1.length) : Bool :=
  !(L2.any fun u ↦ barEq u.bar L1[i.1].bar) &&
    (decide (1 < (L1[i.1].rows : ℕ)) || decide (2 ≤ L1.countP fun x ↦ barEq x.bar L1[i.1].bar))
private def findNextMatch (L1 : List Sec45Item) (i1 : Fin L1.length) : Option (Fin L1.length) :=
  (List.finRange L1.length).find? fun k ↦ decide (i1.1 < k.1) && barEq L1[k.1].bar L1[i1.1].bar
private theorem l1_next_match_some {L1 L2 : List Sec45Item} {i : Fin L1.length}
    (hfind1 : (List.finRange L1.length).find? (isL1MatchNotL2 L1 L2) = some i)
    (hr1 : (L1[i.1].rows : ℕ) = 1) : findNextMatch L1 i ≠ none := by
  have h := List.find?_some hfind1
  simp only [isL1MatchNotL2, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  have hcnt : 2 ≤ L1.countP fun x ↦ barEq x.bar L1[i.1].bar := h.2.resolve_left (by omega)
  have htake : (L1.take i.1).countP (fun x ↦ barEq x.bar L1[i.1].bar) = 0 := by
    rw [List.countP_eq_zero]; intro _ hx hxb
    rcases List.mem_take_iff_getElem.mp hx with ⟨k, hk, rfl⟩
    have hki : k < i.1 := lt_of_lt_of_le hk (Nat.min_le_left _ _)
    obtain ⟨_, m, _, hget, hbef⟩ := List.find?_eq_some_iff_getElem.mp hfind1
    have hfin : (List.finRange L1.length)[k]'(by simpa using hki.trans i.2) =
      ⟨k, hki.trans i.2⟩ := Fin.ext (by simp)
    have hf := Bool.eq_false_iff.mpr (by
      simpa [hfin] using hbef k ((by simpa using congrArg Fin.val hget : m = i.1) ▸ hki))
    simp only [isL1MatchNotL2, (barEq_iff _ _).mp hxb, h.1, Bool.not_false, Bool.true_and,
      Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le] at hf; omega
  have hs := congrArg (List.countP fun x ↦ barEq x.bar L1[i.1].bar) (list_split_elem L1 i.1 i.2)
  rw [List.countP_append, List.countP_cons, ite_eq_left ((barEq_iff _ _).mpr rfl), htake] at hs
  obtain ⟨_, hy, hyb⟩ := List.countP_pos_iff.mp (by omega :
    0 < (L1.drop (i.1 + 1)).countP fun x ↦ barEq x.bar L1[i.1].bar)
  rcases List.mem_drop_iff_getElem.mp hy with ⟨m, hm, rfl⟩; intro hnone
  have hbad := List.find?_eq_none.mp hnone ⟨i.1 + 1 + m, by omega⟩ (List.mem_finRange _)
  simp [hyb] at hbad; omega
private theorem filter_rows_cyc_len (L : List Sec45Item) (A : Bar) (h : ∀ it ∈ L, it.bar = A) :
    (L.flatMap Sec45Item.cyc).length = (L.map fun it ↦ (it.rows : ℕ)).sum * A.lenNat := by
  induction L with | nil => simp | cons it _ ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      it.cyc_len, h it List.mem_cons_self, ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)]; ring
private theorem map_rotateRight_flatMap_perm : ∀ L : List Sec45Item,
    ((L.map fun it ↦ rotateRight it.cyc it.mark.1).flatten).Perm (L.flatMap Sec45Item.cyc)
  | [] => .refl _ | _ :: _ => (List.rotate_perm _ _).append (map_rotateRight_flatMap_perm _)
/-- Case `(2)(b)` (`psymTM_draft7.tex`, lines 1194-1302). -/
private def case2bStep (L1 L2 : List Sec45Item) (sig : List ℕ)
    (hlen_sig : sig.length = (L2.flatMap Sec45Item.cyc).length) (hL2_rows : ∀ u ∈ L2, u.rows = 1)
    (i1 : Fin L1.length)
    (hfind1 : (List.finRange L1.length).find? (isL1MatchNotL2 L1 L2) = some i1) :
    StepOut L1 L2 sig :=
  let it := L1[i1.1]; let dB := it.bar.lenNat
  let pop2bii : Option (StepOut L1 L2 sig) := match hL2 : L2 with
    | u₁ :: uRest => if it.cycHead < u₁.cycHead then
        some (hL2 ▸ popLayer2ToLayer1 L1 u₁ uRest sig (by simpa [hL2] using hlen_sig)
          (hL2_rows u₁ (hL2 ▸ (List.mem_cons_self : u₁ ∈ u₁ :: uRest)))) else none
    | [] => none
  match pop2bii with
  | some res => res
  | none =>
    if hr : 1 < (it.rows : ℕ) then -- Case (2)(b)(i)(A): lines 1216-1256.
      let sB := it.cyc.take dB; let sB' := (it.cyc.drop dB).take dB; let rem := it.cyc.drop (2 * dB)
      have hrem_dvd : dB ∣ rem.length :=
        ⟨(it.rows : ℕ) - 2, by rw [List.length_drop, it.cyc_len, mul_comm dB, Nat.sub_mul]⟩
      have hd2 : 2 * dB ≤ it.cyc.length := by rw [it.cyc_len]; exact Nat.mul_le_mul_right _ hr
      have hsB_len : sB.length = dB := List.length_take_of_le (by omega)
      have hsB'_len : sB'.length = dB := by rw [List.length_take, List.length_drop]; omega
      let uNew : Sec45Item := ⟨it.bar, 1, it.mark, sB, by simpa [dB] using hsB_len⟩
      ⟨(L1.take i1.1 ++ splitIterAux it.bar rem.length rem hrem_dvd ++ L1.drop (i1.1 + 1),
        uNew :: L2, rotateRight (rotateToMin sB') it.mark.1 ++ sig), by
        rw [List.perm_iff_count]; intro z; conv_rhs => rw [list_split_elem L1 i1.1 i1.2]
        simp only [List.flatMap_append, List.flatMap_cons, List.count_append, rotateRight_count,
          (rotateToMin_perm _).count_eq, (splitIterAux_perm _ _ _ _ le_rfl).count_eq]
        have := count_take_add_drop L1[i1.1].cyc dB z
        have h2 := count_take_add_drop (L1[i1.1].cyc.drop dB) dB z
        rw [List.drop_drop, ← two_mul] at h2; dsimp only [uNew, sB, sB', rem, it]; omega,
        by rw [List.length_append, rotateRight_length, rotateToMin_len, hsB'_len, List.flatMap_cons,
          List.length_append, show uNew.cyc.length = dB from hsB_len, hlen_sig]⟩
    else -- Case (2)(b)(i)(B): lines 1259-1300.
      have hr1 : (it.rows : ℕ) = 1 := by have := it.rows.pos; omega
      match hj : findNextMatch L1 i1 with
      | none => False.elim (l1_next_match_some hfind1 hr1 hj)
      | some j =>
        let jIt := L1[j.1]
        have hjs : i1.1 < j.1 ∧ jIt.bar = it.bar := by
          simpa [Bool.and_eq_true, decide_eq_true_eq, barEq_iff] using List.find?_some hj
        let sB := it.cyc; let sB' := jIt.cyc.take dB; let rem := jIt.cyc.drop dB
        have hrem_dvd : dB ∣ rem.length := ⟨(jIt.rows : ℕ) - 1, by
          rw [List.length_drop, jIt.cyc_len, hjs.2, mul_comm dB, Nat.sub_mul, one_mul]⟩
        have hdB_le : dB ≤ jIt.cyc.length := by
          rw [jIt.cyc_len, hjs.2]; exact Nat.le_mul_of_pos_left _ jIt.rows.pos
        let uNew : Sec45Item :=
          ⟨it.bar, 1, it.mark, sB, by rw [it.cyc_len, hr1, PNat.one_coe, one_mul]⟩
        ⟨(L1.take i1.1 ++ (L1.drop (i1.1 + 1)).take (j.1 - (i1.1 + 1)) ++
          splitIterAux it.bar rem.length rem hrem_dvd ++ L1.drop (j.1 + 1), uNew :: L2, sB' ++ sig),
          by rw [List.perm_iff_count]; intro z; conv_rhs => rw [list_split_two L1 hjs.1 j.2]
             simp only [List.flatMap_append, List.flatMap_cons, List.count_append,
               (splitIterAux_perm _ _ _ _ le_rfl).count_eq]
             have := count_take_add_drop L1[j.1].cyc dB z
             dsimp only [uNew, sB, sB', rem, it, jIt]; omega,
          by rw [List.length_append, List.length_take_of_le hdB_le, List.flatMap_cons,
            List.length_append, show uNew.cyc.length = dB from by
              rw [show uNew.cyc = it.cyc from rfl, it.cyc_len, hr1, one_mul], hlen_sig]⟩
/-- Case `(2)(c)` (`psymTM_draft7.tex`, lines 1304-1393). -/
private def case2cStep (L1 : List Sec45Item) (u₁ : Sec45Item) (uRest : List Sec45Item)
    (sig : List ℕ) (hlen_sig : sig.length = (u₁.cyc ++ uRest.flatMap Sec45Item.cyc).length)
    (hu1_rows : u₁.rows = 1) : StepOut L1 (u₁ :: uRest) sig :=
  let A := u₁.bar; let dA := A.lenNat; let sA := u₁.cyc; let cycIdxA := u₁.cycHead
  let s := sig.take dA; let sig' := sig.drop dA
  have hu1_len : sA.length = dA := by rw [u₁.cyc_len, hu1_rows, PNat.one_coe, one_mul]
  have hs_len : s.length = dA :=
    List.length_take_of_le (by rw [hlen_sig, List.length_append, hu1_len]; omega)
  have hdrop : sig'.length = (uRest.flatMap Sec45Item.cyc).length := by
    rw [List.length_drop, hlen_sig, List.length_append, hu1_len]; omega
  let pred (it : Sec45Item) : Bool := barEq it.bar A && decide (cycIdxA < it.cycHead)
  let larger := L1.filter pred; let rest := L1.filter (fun it ↦ !pred it)
  let extra := (larger.map fun it ↦ rotateRight it.cyc it.mark.1).flatten
  let totalRows := (larger.map fun it ↦ (it.rows : ℕ)).sum
  have hextra_len : extra.length = totalRows * dA := by
    rw [(map_rotateRight_flatMap_perm larger).length_eq]
    exact filter_rows_cyc_len larger A fun it hit ↦
      (barEq_iff _ _).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hit).2).1
  if s.all fun z ↦ decide (cycIdxA < z) then -- Case (2)(c)(i): lines 1307-1349.
    ⟨(⟨A, ⟨totalRows + 2, by omega⟩, u₁.mark, sA ++ s ++ extra, by
      simp only [List.length_append, hu1_len, hs_len, hextra_len, PNat.mk_coe]
      dsimp only [dA]; ring⟩ :: rest, uRest, sig'), by
      rw [List.perm_iff_count]; intro z; simp only [List.flatMap_cons, List.count_append]
      have h1 := (map_rotateRight_flatMap_perm larger).count_eq (a := z)
      have h2 := count_filter_add_not pred Sec45Item.cyc L1 z
      have := count_take_add_drop sig dA z; dsimp only [s, sig', sA, larger, rest, extra] at *
      omega, hdrop⟩
  else -- Case (2)(c)(ii): lines 1351-1391.
    let p := listMinIdx s (List.ne_nil_of_length_pos (hs_len ▸ A.lenNat_pos))
    ⟨(u₁ :: ⟨A, ⟨totalRows + 1, by omega⟩, ⟨p.1, p.2.trans_eq hs_len⟩, rotateToMin s ++ extra, by
      simp only [List.length_append, rotateToMin_len, hs_len, hextra_len, PNat.mk_coe]
      dsimp only [dA]; ring⟩ :: rest, uRest, sig'), by
      rw [List.perm_iff_count]; intro z; simp only [List.flatMap_cons, List.count_append]
      have h1 := (map_rotateRight_flatMap_perm larger).count_eq (a := z)
      have h2 := count_filter_add_not pred Sec45Item.cyc L1 z
      rw [(rotateToMin_perm s).count_eq (a := z)]; have := count_take_add_drop sig dA z
      dsimp only [s, sig', larger, rest, extra] at *; omega, hdrop⟩
private def psiSec45ItemsStep (L1 L2 : List Sec45Item) (sig : List ℕ)
    (hlen_sig : sig.length = (L2.flatMap Sec45Item.cyc).length) :
    Option (List Sec45Item × List Sec45Item × List ℕ) :=
  match hfind2 : findLastRepeat L2 with -- Case (1): lines 1087-1102.
  | some i2 => some (L1, (psiLayer2Step L2 i2 hfind2).1, sig)
  | none =>
    have hL2_rows : ∀ u ∈ L2, u.rows = 1 := fun u hu ↦ by
      rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
      have hnf := List.find?_eq_none.mp hfind2 ⟨k, hk⟩ (List.mem_reverse.mpr (List.mem_finRange _))
      rw [Bool.not_eq_true] at hnf
      simp only [hasRepeatAt, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnf
      exact PNat.eq (by simp only [PNat.one_coe]; have := L2[k].rows.pos; omega)
    if L1.all (fun it ↦ (it.rows : ℕ) == 1) && barsNodup (L1.map Sec45Item.bar) &&
        L1.all (fun it ↦ !(L2.any fun u ↦ barEq u.bar it.bar)) then -- Case (2)(a): lines 1105-1193.
      match L2 with
      | [] => some (L1, [], sig)
      | u₁ :: uRest =>
        some (popLayer2ToLayer1 L1 u₁ uRest sig hlen_sig (hL2_rows u₁ List.mem_cons_self)).1
    else match hfind1 : (List.finRange L1.length).find? (isL1MatchNotL2 L1 L2) with
      | some i1 => some (case2bStep L1 L2 sig hlen_sig hL2_rows i1 hfind1).1 -- (2)(b): 1194-1302.
      | none => match L2 with -- Case (2)(c): lines 1304-1393.
        | [] => none
        | u₁ :: uRest => if L1.all (fun it ↦ (u₁ :: uRest).any fun u ↦ barEq u.bar it.bar) then
            some (case2cStep L1 u₁ uRest sig hlen_sig (hL2_rows u₁ List.mem_cons_self)).1 else none
private theorem psiSec45ItemsStep_valid {d : ℕ} {L1 L2 : List Sec45Item} {sig : List ℕ}
    (hv : ValidSec45State d L1 L2 sig) {p : List Sec45Item × List Sec45Item × List ℕ}
    (hp : psiSec45ItemsStep L1 L2 sig hv.hlen_eq = some p) :
    ValidSec45State d (canonicalizeItems p.1) (canonicalizeItems p.2.1) p.2.2 := by
  suffices hs : (p.1.flatMap Sec45Item.cyc ++ p.2.1.flatMap Sec45Item.cyc ++ p.2.2).Perm
      (L1.flatMap Sec45Item.cyc ++ L2.flatMap Sec45Item.cyc ++ sig) ∧
      p.2.2.length = (p.2.1.flatMap Sec45Item.cyc).length from valid_canonicalize_state hv hs.1 hs.2
  dsimp only [psiSec45ItemsStep] at hp; split at hp
  · obtain rfl := Option.some.inj hp; rename_i i2 hfind2
    have h2 := (psiLayer2Step L2 i2 hfind2).2
    exact ⟨by rw [List.perm_iff_count]; intro z; simp only [List.count_append, h2.count_eq],
      by rw [h2.length_eq]; exact hv.hlen_eq⟩
  · split_ifs at hp
    · cases L2 with
      | nil => obtain rfl := Option.some.inj hp; exact ⟨.refl _, hv.hlen_eq⟩
      | cons _ _ => obtain rfl := Option.some.inj hp; exact (popLayer2ToLayer1 _ _ _ _ _ _).2
    · split at hp
      · obtain rfl := Option.some.inj hp; exact (case2bStep _ _ _ _ _ _ _).2
      · cases L2 with
        | nil => simp at hp
        | cons _ _ => dsimp only at hp; split_ifs at hp; obtain rfl := Option.some.inj hp
                      exact (case2cStep _ _ _ _ _ _).2

/-- The paper's stated partial step function `Ψ : S[d] → Option (S[d])` from Section 4.5
(`psymTM_draft7.tex`, lines 1085-1401), returning `none` when none of `(1)`, `(2)(a)`, `(2)(b)`,
`(2)(c)` applies. -/
def psiSec45Step {d : ℕ} (x : Sec45Config d) : Option (Sec45Config d) :=
  let hv := configState_valid x
  match hp : psiSec45ItemsStep (cfgL1 x) (cfgL2 x) (cfgSig x) hv.hlen_eq with
  | none => none
  | some _ => some (ofValidSec45State (psiSec45ItemsStep_valid hv hp))

private theorem psiSec45Step_none_ofValid {d : ℕ} {L1 L2 : List Sec45Item} {sig : List ℕ}
    (hv : ValidSec45State d L1 L2 sig) (hnone : psiSec45ItemsStep L1 L2 sig hv.hlen_eq = none) :
    psiSec45Step (ofValidSec45State hv) = none := by
  obtain ⟨h1, h2, hs⟩ := configState_ofValidSec45State hv; dsimp only [psiSec45Step]; split
  · rfl
  · rename_i p hp; exfalso; simp only [h1, h2, hs, hnone] at hp; cases hp
private theorem psiSec45Step_some_ofValid {d : ℕ} {L1 L2 L1' L2' : List Sec45Item}
    {sig sig' : List ℕ} (hv : ValidSec45State d L1 L2 sig) (hv' : ValidSec45State d L1' L2' sig')
    (hstep : (psiSec45ItemsStep L1 L2 sig hv.hlen_eq).map
      (fun p ↦ (canonicalizeItems p.1, canonicalizeItems p.2.1, p.2.2)) = some (L1', L2', sig')) :
    psiSec45Step (ofValidSec45State hv) = some (ofValidSec45State hv') := by
  obtain ⟨h1, h2, hs⟩ := configState_ofValidSec45State hv; dsimp only [psiSec45Step]; split
  · rename_i hn; exfalso; simp only [h1, h2, hs] at hn; rw [hn] at hstep; cases hstep
  · rename_i q hq; simp only [h1, h2, hs] at hq; rw [hq, Option.map_some] at hstep
    obtain ⟨hc1, h23⟩ := Prod.mk.inj (Option.some.inj hstep)
    obtain ⟨hc2, hc3⟩ := Prod.mk.inj h23; subst hc1; subst hc2; subst hc3; rfl

/-! ### Erratum #3: Incompleteness at `d = 13` and Non-Involutivity / Non-Injectivity at `d = 4` -/

private def mkItem (b : Bar) (r : ℕ+) (cyc : List ℕ)
    (hlen : cyc.length = (r : ℕ) * b.lenNat) : Sec45Item := ⟨b, r, ⟨0, b.lenNat_pos⟩, cyc, hlen⟩
private theorem mkValid {d : ℕ} {L1 L2 : List Sec45Item} {sig : List ℕ}
    (h : decide ((∀ it ∈ L1, ∀ x ∈ it.cyc, it.cycHead ≤ x) ∧
      (L1.map Sec45Item.cycHead).Pairwise (· > ·) ∧ (∀ it ∈ L2, ∀ x ∈ it.cyc, it.cycHead ≤ x) ∧
      (L2.map Sec45Item.cycHead).Pairwise (· > ·) ∧
      (L1.flatMap Sec45Item.cyc ++ L2.flatMap Sec45Item.cyc ++ sig).Nodup ∧
      (L1.flatMap Sec45Item.cyc ++ L2.flatMap Sec45Item.cyc ++ sig).toFinset = Icc 1 d ∧
      sig.length = (L2.flatMap Sec45Item.cyc).length) = true) : ValidSec45State d L1 L2 sig :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := of_decide_eq_true h; ⟨h1, h2, h3, h4, h5, h6, h7⟩
private theorem mkPRBT_bars_ofFn {L : List Sec45Item} {m : ℕ} {δ : PolyComp m}
    {hlen : δ.blocks.length = L.length} {hdeg : ∀ i : Fin δ.blocks.length,
      (δ.blocks[i.1].deg : ℕ) = (L[i.1]'(hlen ▸ i.2)).cyc.length} :
    (List.ofFn fun i ↦ ((mkPRBT L δ hlen hdeg) i).toRBT.toWBT.bars) =
      L.map fun it ↦ List.replicate (it.rows : ℕ) it.bar :=
  List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
    have hiL : i < L.length := by simpa [hlen] using hi
    rw [List.getElem_ofFn, List.getElem_map]; exact (mkPRBT_tab ⟨i, hlen.symm ▸ hiL⟩ hiL).1

private def ex13L1 : List Sec45Item :=
  [mkItem ⟨2, 1⟩ 1 [8, 9] rfl, mkItem ⟨2, 1⟩ 1 [6, 7] rfl, mkItem ⟨5, 1⟩ 1 [1, 2, 3, 4, 5] rfl]
private theorem ex13Valid : ValidSec45State 13 ex13L1 [mkItem ⟨2, 1⟩ 1 [10, 11] rfl] [12, 13] :=
  mkValid (by decide)

/-- Explicit `d = 13` witness with `T = (2*, 2*, 5*)` and `U = (2*)` for Erratum #3. -/
def sec45Ex13 : Sec45Config 13 := ofValidSec45State ex13Valid

/-- **Erratum #3 (Incompleteness at `d = 13`)**: `x = sec45Ex13` has `α = (2, 2, 5)`, `β = (2)`,
`T = (2*, 2*, 5*)`, `U = (2*)`, and `psiSec45Step x = none`. -/
theorem psiSec45_incomplete_at_13 : ∃ x : Sec45Config 13,
    x.α.blocks = [2, 2, 5] ∧ x.β.blocks = [2] ∧
    (List.ofFn fun i ↦ (x.T i).toRBT.toWBT.bars) = [[⟨2, 1⟩], [⟨2, 1⟩], [⟨5, 1⟩]] ∧
    (List.ofFn fun i ↦ (x.U i).toRBT.toWBT.bars) = [[⟨2, 1⟩]] ∧ psiSec45Step x = none :=
  ⟨sec45Ex13, rfl, rfl, by dsimp only [sec45Ex13, ofValidSec45State]; exact mkPRBT_bars_ofFn,
    by dsimp only [sec45Ex13, ofValidSec45State]; exact mkPRBT_bars_ofFn,
    psiSec45Step_none_ofValid ex13Valid rfl⟩

private abbrev ex4XL1 : List Sec45Item := [mkItem ⟨1, 1⟩ 1 [4] rfl, mkItem ⟨1, 1⟩ 1 [2] rfl]
private abbrev ex4YL1 : List Sec45Item := [mkItem ⟨1, 1⟩ 2 [1, 4] rfl]
private theorem ex4XValid : ValidSec45State 4 ex4XL1 [mkItem ⟨1, 1⟩ 1 [3] rfl] [1] :=
  mkValid (by decide)
private theorem ex4ZValid : ValidSec45State 4
    [mkItem ⟨1, 1⟩ 1 [3] rfl, mkItem ⟨1, 1⟩ 1 [2] rfl, mkItem ⟨1, 1⟩ 2 [1, 4] rfl] [] [] :=
  mkValid (by decide)
private theorem ex4YValid : ValidSec45State 4 ex4YL1 [mkItem ⟨1, 1⟩ 1 [3] rfl] [2] :=
  mkValid (by decide)

/-- Explicit `d = 4` counterexample source `((4)(2), (3), (1), (1*, 1*), (1*))` for Erratum #3. -/
def sec45Ex4X : Sec45Config 4 := ofValidSec45State ex4XValid
/-- Explicit `d = 4` intermediate `((3)(2)(1, 4), ∅, ∅, (1*, 1*, (1*, 1)), ∅)` for Erratum #3. -/
def sec45Ex4Z : Sec45Config 4 := ofValidSec45State ex4ZValid
/-- Explicit `d = 4` distinct image `((1, 4), (3), (2), ((1*, 1)), (1*))` for Erratum #3. -/
def sec45Ex4Y : Sec45Config 4 := ofValidSec45State ex4YValid

private theorem sec45Ex4X_ne_Y : sec45Ex4X ≠ sec45Ex4Y := fun h ↦
  (by rw [show sec45Ex4Y.sα = itemsSet ex4YL1 from rfl, List.mem_toFinset]; decide :
    (2 : ℕ) ∉ sec45Ex4Y.sα)
    (h ▸ by rw [show sec45Ex4X.sα = itemsSet ex4XL1 from rfl, List.mem_toFinset]; decide)

/-- **Erratum #3 (Non-involutivity at `d = 4`)**: `sec45Ex4X ≠ sec45Ex4Y`,
`psiSec45Step sec45Ex4X = some sec45Ex4Z`, and `psiSec45Step sec45Ex4Z = some sec45Ex4Y`. -/
theorem psiSec45_not_involutive_at_4 : ∃ x y z : Sec45Config 4,
    x ≠ y ∧ psiSec45Step x = some z ∧ psiSec45Step z = some y :=
  ⟨sec45Ex4X, sec45Ex4Y, sec45Ex4Z, sec45Ex4X_ne_Y,
    psiSec45Step_some_ofValid ex4XValid ex4ZValid rfl,
    psiSec45Step_some_ofValid ex4ZValid ex4YValid rfl⟩

/-- **Erratum #3 (Non-injectivity at `d = 4`)**: `sec45Ex4X ≠ sec45Ex4Y` both map under
`psiSec45Step` to `sec45Ex4Z`. -/
theorem psiSec45_not_injective_at_4 : ∃ x y z : Sec45Config 4,
    x ≠ y ∧ psiSec45Step x = some z ∧ psiSec45Step y = some z :=
  ⟨sec45Ex4X, sec45Ex4Y, sec45Ex4Z, sec45Ex4X_ne_Y,
    psiSec45Step_some_ofValid ex4XValid ex4ZValid rfl,
    psiSec45Step_some_ofValid ex4YValid ex4ZValid rfl⟩

end Papers.arxiv_2510_12723
