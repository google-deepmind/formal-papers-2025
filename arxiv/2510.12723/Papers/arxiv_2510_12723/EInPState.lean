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

public import Papers.arxiv_2510_12723.HInP
public import Papers.arxiv_2510_12723.PermCycles
public import Papers.arxiv_2510_12723.BarTableaux
import Mathlib.Tactic.Ring

/-!
# Cycle-Tableau State and Split/Merge Primitives for `E` in `P`

Provides the flat canonical-cycle/marked-RBT state `EpItem`, `EpState`, the bijection
`epStateEquiv`, and the canonical-cycle split/merge primitives `epSplitItems` / `epMergeItems`
used by `EInP.lean` (`ssec:E-P`, `prop:E-P`).
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries
open scoped Nat

/-! ### Private List, Rotation, and Canonical-Cycle Helpers -/

theorem sum_fin_getElem_add {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) :
    (∑ i : Fin l.length, f l[i.1]) = (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Fin.sum_univ_succ, ih]

theorem foldl_min_mem {ι : Type*} [LinearOrder ι] (a : ι) (l : List ι) :
    l.foldl min a ∈ a :: l := by
  induction l generalizing a with
  | nil => simp
  | cons b _ ih =>
    rw [List.foldl_cons]; rcases List.mem_cons.mp (ih (min a b)) with hm | hm
    · rw [hm]; exact (min_choice a b).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem foldl_min_le {ι : Type*} [LinearOrder ι] (a : ι) (l : List ι) :
    ∀ x ∈ a :: l, l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons b _ ih =>
    intro x hx; rw [List.foldl_cons]; have h₁ := ih (min a b) _ List.mem_cons_self
    exact (List.mem_cons.mp hx).elim (· ▸ h₁.trans (min_le_left _ _)) fun hx' ↦
      (List.mem_cons.mp hx').elim (· ▸ h₁.trans (min_le_right _ _))
        (ih _ x ∘ List.mem_cons_of_mem _)

theorem nodup_idxOf_getElem {ι : Type*} [DecidableEq ι] {l : List ι} (hnd : l.Nodup)
    {k : ℕ} (hk : k < l.length) : l.idxOf (l[k]'hk) = k :=
  hnd.getElem_inj_iff.mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hk)))

theorem rotateRight_rotate_cancel {ι : Type*} (l : List ι) {k : ℕ} (hk : k < l.length) :
    (rotateRight l k).rotate k = l := by
  change (l.rotate (l.length - k % l.length)).rotate k = l
  rw [List.rotate_rotate, Nat.mod_eq_of_lt hk, Nat.sub_add_cancel hk.le, List.rotate_length]

theorem rotate_rotateRight_cancel {ι : Type*} (l : List ι) {k : ℕ} (hk : k < l.length) :
    rotateRight (l.rotate k) k = l := by
  change (l.rotate k).rotate ((l.rotate k).length - k % (l.rotate k).length) = l
  rw [List.length_rotate, List.rotate_rotate, Nat.mod_eq_of_lt hk, Nat.add_sub_cancel' hk.le,
    List.rotate_length]

theorem rotateRight_perm {ι : Type*} (l : List ι) (k : ℕ) : (rotateRight l k).Perm l :=
  List.rotate_perm l _

theorem list_flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun x ↦ [x]).flatten = l := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private theorem list_perm_middle_5 {α : Type*} (a b c d e : List α) :
    (a ++ (b ++ (c ++ (d ++ e)))).Perm (a ++ (c ++ ((b ++ d) ++ e))) :=
  List.Perm.append_left _ <| by
    simpa only [List.append_assoc] using List.Perm.append_right _ List.perm_append_comm

theorem list_eq_take_cons_drop {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

theorem list_take_append_cons {α : Type*} (a : List α) (x : α) (b : List α) {n : ℕ}
    (hn : a.length = n) : (a ++ x :: b).take n = a := by
  subst hn; rw [List.take_append_of_le_length le_rfl, List.take_length]

theorem list_drop_succ_append_cons {α : Type*} (a : List α) (x : α) (b : List α) {n : ℕ}
    (hn : a.length + 1 = n) : (a ++ x :: b).drop n = b := by
  have h : (a ++ [x]).length = n := by simp [hn]
  rw [← h, show a ++ x :: b = (a ++ [x]) ++ b by simp [List.append_assoc], List.drop_left]

theorem list_getElem_cons_of_pos {α : Type*} (a : α) (l : List α) {k : ℕ}
    (hk0 : 0 < k) (hk : k < (a :: l).length) :
    (a :: l)[k]'hk = l[k - 1]'(by simp at hk; omega) := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; subst hm; rfl

theorem takeWhile_append_of_forall {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, p x = true) (h₂ : ∀ x ∈ l₂, p x = false) : (l₁ ++ l₂).takeWhile p = l₁ := by
  induction l₁ with
  | nil => cases l₂ with
    | nil => rfl
    | cons y _ =>
      rw [List.nil_append, List.takeWhile_cons_of_neg (by simp [h₂ y List.mem_cons_self])]
  | cons x _ ih =>
    rw [List.cons_append, List.takeWhile_cons_of_pos (h₁ x List.mem_cons_self),
      ih fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)]

theorem mem_takeWhile_of_mem {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a _ ih =>
    rw [List.takeWhile_cons] at hx; cases hpa : p a with
    | false => simp [hpa] at hx
    | true => rw [hpa] at hx; exact (List.mem_cons.mp hx).elim (· ▸ hpa) ih

theorem take_takeWhile_len {α : Type*} (l : List α) (p : α → Bool) :
    l.take (l.takeWhile p).length = l.takeWhile p := by
  conv_lhs => arg 2; rw [← List.takeWhile_append_dropWhile (l := l) (p := p)]
  exact List.take_left

theorem drop_takeWhile_len {α : Type*} (l : List α) (p : α → Bool) :
    l.drop (l.takeWhile p).length = l.dropWhile p := by
  conv_lhs => arg 2; rw [← List.takeWhile_append_dropWhile (l := l) (p := p)]
  exact List.drop_left

private theorem finRange_reverse_getElem_val {n k : ℕ} (hk : k < n) :
    ((List.finRange n).reverse[k]'(by simp [hk])).1 = n - 1 - k := by
  rw [List.getElem_reverse (by simp [hk])]; simp [List.length_finRange]

theorem finRange_reverse_find?_spec {n : ℕ} (p : Fin n → Bool) (i : Fin n)
    (h : (List.finRange n).reverse.find? p = some i) :
    p i = true ∧ ∀ j : Fin n, i < j → p j = false := by
  obtain ⟨hi, k, hk, hget, hbef⟩ := List.find?_eq_some_iff_getElem.mp h
  refine ⟨hi, fun j hij ↦ ?_⟩
  have hv := congrArg Fin.val hget; rw [finRange_reverse_getElem_val (by simpa using hk)] at hv
  have hj : (List.finRange n).reverse[n - 1 - j.1]'(by simp; omega) = j :=
    Fin.ext (by rw [finRange_reverse_getElem_val (by omega)]; omega)
  have hneg := hbef (n - 1 - j.1) (by omega); rwa [hj, Bool.not_eq_true'] at hneg

theorem finRange_reverse_find?_eq_some {n : ℕ} (p : Fin n → Bool) (i : Fin n)
    (hi : p i = true) (hgt : ∀ j : Fin n, i < j → p j = false) :
    (List.finRange n).reverse.find? p = some i := by
  refine List.find?_eq_some_iff_getElem.mpr ⟨hi, n - 1 - i.1, by simp; omega,
    Fin.ext (by rw [finRange_reverse_getElem_val (by omega)]; omega), fun m hm ↦ ?_⟩
  have hget : (List.finRange n).reverse[m]'(by simp; omega) = ⟨n - 1 - m, by omega⟩ :=
    Fin.ext (finRange_reverse_getElem_val (by omega))
  rw [hget, Bool.not_eq_true']; exact hgt ⟨n - 1 - m, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))

theorem finRange_reverse_find?_eq_none {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).reverse.find? p = none ↔ ∀ i : Fin n, p i = false := by
  rw [List.find?_eq_none]
  exact ⟨fun h i ↦ Bool.eq_false_iff.mpr (h i (List.mem_reverse.mpr (List.mem_finRange i))),
    fun h i _ ↦ Bool.eq_false_iff.mp (h i)⟩

/-! ### Flat Cycle-RBT Item Representation (`EpItem`, `EpState`) -/

/-- A single block item pairing a rectangular marked bar tableau with its canonical cycle. -/
@[ext]
structure EpItem (d : ℕ) where
  /-- Repeated bar of the rectangular tableau. -/
  bar : Bar
  /-- Number of rows in the rectangular tableau. -/
  rows : ℕ+
  /-- Marked column index in `[0, bar.lenNat)`. -/
  mark : Fin bar.lenNat
  /-- Underlying canonical cycle list of length `rows * bar.lenNat`. -/
  cyc : List (Fin d)
  /-- Cycle length equals block degree `rows * bar.lenNat`. -/
  cyc_len : cyc.length = (rows : ℕ) * bar.lenNat

theorem EpItem.ext_val {d : ℕ} {x y : EpItem d} (hb : x.bar = y.bar)
    (hr : (x.rows : ℕ) = (y.rows : ℕ)) (hm : x.mark.1 = y.mark.1) (hc : x.cyc = y.cyc) :
    x = y := by
  rcases x with ⟨bx, rx, mx, cx, _⟩; rcases y with ⟨by_, ry, my, cy, _⟩
  dsimp only at hb hr hm hc; subst hb hc
  obtain rfl : rx = ry := PNat.eq hr; obtain rfl : mx = my := Fin.ext hm; rfl

theorem EpItem.cyc_ne {d : ℕ} (x : EpItem d) : x.cyc ≠ [] := by
  intro h; have := x.cyc_len; rw [h, List.length_nil] at this
  have := Nat.mul_pos x.rows.pos x.bar.lenNat_pos; omega

/-- Minimum element (head) of the canonical cycle of `x`. -/
@[expose] def EpItem.cycHead {d : ℕ} (x : EpItem d) : Fin d := x.cyc.head x.cyc_ne

theorem EpItem.cycHead_eq_getElem_zero {d : ℕ} (x : EpItem d) :
    x.cycHead = x.cyc[0]'(List.length_pos_iff.mpr x.cyc_ne) := List.head_eq_getElem_zero x.cyc_ne

/-- Monomial weight `(x.rows : ℕ) • x.bar.monom` of `x`. -/
@[expose] noncomputable def EpItem.monom {d : ℕ} (x : EpItem d) : MonoExp :=
  (x.rows : ℕ) • x.bar.monom

theorem EpItem.monom_def {d : ℕ} (x : EpItem d) :
    x.monom = (x.rows : ℕ) • x.bar.monom := rfl

/-- Canonical list of `EpItem` blocks encoding `(α, π, T)` in Section 3.5. -/
@[ext]
structure EpState (d : ℕ) where
  /-- Ordered list of cycle-tableau items. -/
  items : List (EpItem d)
  /-- Canonical decreasing cycle-head partition property. -/
  isCanon : IsCanonCycleLists (items.map EpItem.cyc)

/-- Total monomial weight of all items in `s`. -/
@[expose] noncomputable def EpState.monom {d : ℕ} (s : EpState d) : MonoExp :=
  (s.items.map EpItem.monom).sum

theorem EpState.monom_def {d : ℕ} (s : EpState d) :
    s.monom = (s.items.map EpItem.monom).sum := rfl

theorem filterMap_head?_map_cyc {d : ℕ} (l : List (EpItem d)) :
    (l.map EpItem.cyc).filterMap List.head? = l.map EpItem.cycHead := by
  induction l with
  | nil => rfl
  | cons x _ ih => simp [List.head?_eq_some_head x.cyc_ne, EpItem.cycHead, ih]

theorem epState_heads_pairwise {d : ℕ} (s : EpState d) :
    (s.items.map EpItem.cycHead).Pairwise (· > ·) := by
  have h := s.isCanon.heads_sortedGT.pairwise; rwa [filterMap_head?_map_cyc] at h

theorem epState_head_gt_of_lt {d : ℕ} (s : EpState d) {a b : ℕ} (hab : a < b)
    (hb : b < s.items.length) : s.items[b].cycHead < s.items[a].cycHead := by
  have h := (List.pairwise_iff_getElem.mp (epState_heads_pairwise s)) a b
    (by simp [hab.trans hb]) (by simp [hb]) hab
  simpa only [List.getElem_map] using h

theorem epState_cyc_disjoint {d : ℕ} (s : EpState d) {a b : ℕ} (hab : a ≠ b)
    (ha : a < s.items.length) (hb : b < s.items.length) {z : Fin d}
    (hza : z ∈ s.items[a].cyc) (hzb : z ∈ s.items[b].cyc) : False := by
  have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp s.isCanon.flatten_nodup).2
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact hpw a b (by simp [ha]) (by simp [hb]) hlt (by simpa using hza) (by simpa using hzb)
  · exact hpw b a (by simp [hb]) (by simp [ha]) hlt (by simpa using hzb) (by simpa using hza)

theorem epState_cyc_nodup {d : ℕ} (s : EpState d) {a : ℕ} (ha : a < s.items.length) :
    s.items[a].cyc.Nodup :=
  (List.nodup_flatten.mp s.isCanon.flatten_nodup).1 _ (List.mem_map_of_mem (List.getElem_mem ha))

theorem epState_mem_head_min {d : ℕ} (s : EpState d) {it : EpItem d}
    (hit : it ∈ s.items) {z : Fin d} (hz : z ∈ it.cyc) : it.cycHead ≤ z :=
  s.isCanon.head_min it.cyc (List.mem_map_of_mem hit) it.cyc_ne z hz

theorem mem_take_head_gt {d : ℕ} (s : EpState d) {i : ℕ} (hi : i < s.items.length)
    {y : EpItem d} (hy : y ∈ s.items.take i) : s.items[i].cycHead < y.cycHead := by
  rcases List.mem_take_iff_getElem.mp hy with ⟨t, ht, rfl⟩
  exact epState_head_gt_of_lt s (lt_of_lt_of_le ht (Nat.min_le_left _ _)) hi

theorem mem_drop_head_lt {d : ℕ} (s : EpState d) {i : ℕ} {y : EpItem d}
    (hy : y ∈ s.items.drop (i + 1)) : y.cycHead < (s.items[i]'(by
      have hlen := List.length_pos_iff.mpr (List.ne_nil_of_mem hy)
      rw [List.length_drop] at hlen; omega)).cycHead := by
  rcases List.mem_drop_iff_getElem.mp hy with ⟨u, hu, rfl⟩
  exact epState_head_gt_of_lt s (by omega) (by omega)

/-- Cast a `MarkedRBT` along an equality of degrees `a = b`. -/
@[expose] def markedRbtCast {a b : ℕ} (h : a = b) (M : MarkedRBT a) : MarkedRBT b := h ▸ M

theorem markedRbtCast_bars {a b : ℕ} (h : a = b) (M : MarkedRBT a) :
    (markedRbtCast h M).toRBT.toWBT.bars = M.toRBT.toWBT.bars := by
  subst h; rcases M with ⟨_, _⟩; rfl

theorem markedRbtCast_mark {a b : ℕ} (h : a = b) (M : MarkedRBT a) :
    (markedRbtCast h M).mark.1 = M.mark.1 := by subst h; rcases M with ⟨_, _⟩; rfl

theorem markedRbtCast_monom {a b : ℕ} (h : a = b) (M : MarkedRBT a) :
    (markedRbtCast h M).monom = M.monom := by subst h; rcases M with ⟨_, _⟩; rfl

theorem markedRBT_eq {d : ℕ} {M₁ M₂ : MarkedRBT d}
    (hb : M₁.toRBT.toWBT.bars = M₂.toRBT.toWBT.bars) (hm : M₁.mark.1 = M₂.mark.1) : M₁ = M₂ := by
  rcases M₁ with ⟨⟨⟨b₁, _, _⟩, _⟩, ⟨_, _⟩⟩; rcases M₂ with ⟨⟨⟨b₂, _, _⟩, _⟩, ⟨_, _⟩⟩
  dsimp only at hb hm; subst hb hm; rfl

theorem markedRBT_of_pos_bars {n : ℕ} (hn : 0 < n) (M : MarkedRBT n) :
    ∃ (hne : M.toRBT.toWBT.bars ≠ []),
      let b := M.toRBT.toWBT.bars.head hne
      let r : ℕ+ := ⟨M.toRBT.toWBT.bars.length, List.length_pos_iff.mpr hne⟩
      M.toRBT.toWBT.bars = List.replicate (r : ℕ) b ∧
      (r : ℕ) * b.lenNat = n ∧ M.toRBT.markBound = b.lenNat := by
  have hne := WBT.bars_nonempty_of_pos hn M.toRBT.toWBT
  have hrep : M.toRBT.toWBT.bars = List.replicate M.toRBT.toWBT.bars.length
      (M.toRBT.toWBT.bars.head hne) := List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦
    (WBT.isRect_iff _).mp M.toRBT.isRect x hx _ (List.head_mem hne)⟩
  refine ⟨hne, hrep, ?_, ?_⟩
  · have hs := M.toRBT.toWBT.sum_len
    rw [congrArg (fun l : List Bar ↦ (l.map Bar.lenNat).sum) hrep, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hs; exact hs
  · rw [RBT.markBound_def]; conv_lhs => rw [hrep]
    cases hr : M.toRBT.toWBT.bars.length with
    | zero => exact absurd hr (List.length_pos_iff.mpr hne).ne'
    | succ _ => simp [List.replicate_succ]

private theorem markedRBT_monom_eq_of_pos {n : ℕ} (hn : 0 < n) (M : MarkedRBT n) :
    M.monom = M.toRBT.toWBT.bars.length •
      (M.toRBT.toWBT.bars.head (WBT.bars_nonempty_of_pos hn M.toRBT.toWBT)).monom := by
  obtain ⟨_, hrep, _, _⟩ := markedRBT_of_pos_bars hn M
  rw [MarkedRBT.monom_def, RBT.monom_def, WBT.monom_def]; conv_lhs => rw [hrep]; simp

theorem ofComposition_blocks_deg {n : ℕ} (α : Composition n) {i : ℕ}
    (hi : i < (PolyComp.ofComposition α).blocks.length) :
    ((PolyComp.ofComposition α).blocks[i].deg : ℕ) = α.blocks[i]'(by
      simpa [PolyComp.ofComposition_blocks] using hi) := by simp [PolyComp.ofComposition_blocks]

/-- Convert the `i`-th block of `(α, π, T)` into an `EpItem`. -/
@[expose] def toEpItem {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α))
    (i : Fin q.1.blocks.length) : EpItem d :=
  let cList := kAlphaEquivCanonCycleList q.1 q.2.1
  have hlen_c : cList.cycles.length = q.1.blocks.length := by
    simpa using congrArg List.length cList.lengths_eq
  have hi_p : i.1 < (PolyComp.ofComposition q.1).blocks.length := by
    simp [PolyComp.ofComposition_blocks, i.2]
  have hdeg := ofComposition_blocks_deg q.1 hi_p
  let M : MarkedRBT q.1.blocks[i.1] := markedRbtCast hdeg (q.2.2 ⟨i.1, hi_p⟩)
  have hspec := markedRBT_of_pos_bars (q.1.blocks_pos (List.getElem_mem i.2)) M
  let b := M.toRBT.toWBT.bars.head hspec.1
  let r : ℕ+ := ⟨M.toRBT.toWBT.bars.length, List.length_pos_iff.mpr hspec.1⟩
  let cyc := cList.cycles[i.1]'(by rw [hlen_c]; exact i.2)
  have hclen : cyc.length = (r : ℕ) * b.lenNat := by
    have hget := congrArg (fun l : List ℕ ↦ l[i.1]?) cList.lengths_eq
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [hlen_c]; exact i.2),
      List.getElem?_eq_getElem i.2, Option.map_some] at hget
    exact (Option.some.inj hget).trans hspec.2.2.1.symm
  ⟨b, r, ⟨M.mark.1, M.mark.2.trans_eq hspec.2.2.2⟩, cyc, hclen⟩

/-- Convert `(α, π, T)` into its canonical `EpState`. -/
@[expose] def toEpState {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) : EpState d :=
  let items := List.ofFn (toEpItem q)
  have hmap : items.map EpItem.cyc = (kAlphaEquivCanonCycleList q.1 q.2.1).cycles := by
    refine List.ext_getElem (by
      simpa [items] using (congrArg List.length
        (kAlphaEquivCanonCycleList q.1 q.2.1).lengths_eq).symm)
      fun i _ _ ↦ by simp [items, toEpItem]
  ⟨items, hmap ▸ (kAlphaEquivCanonCycleList q.1 q.2.1).isCanon⟩

/-- Recover `(α, π, T)` from an `EpState`. -/
@[expose] def ofEpState {d : ℕ} (s : EpState d) :
    Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α) :=
  let α : Composition d :=
    { blocks := s.items.map fun x ↦ (x.rows : ℕ) * x.bar.lenNat
      blocks_pos := fun hx ↦ by
        rcases List.mem_map.mp hx with ⟨x, _, rfl⟩; exact Nat.mul_pos x.rows.pos x.bar.lenNat_pos
      blocks_sum := by
        have hlen : (s.items.map fun x ↦ (x.rows : ℕ) * x.bar.lenNat) =
            (s.items.map EpItem.cyc).map List.length := by
          rw [List.map_map]; exact List.map_congr_left fun x _ ↦ x.cyc_len.symm
        rw [hlen, ← List.length_flatten, ← List.toFinset_card_of_nodup s.isCanon.flatten_nodup,
          Finset.eq_univ_iff_forall.mpr fun z ↦ List.mem_toFinset.mpr (s.isCanon.mem_flatten z),
          Finset.card_univ, Fintype.card_fin] }
  let cList : CanonCycleList α := ⟨s.items.map EpItem.cyc, s.isCanon, by
    dsimp only [α]; rw [List.map_map]; exact List.map_congr_left fun x _ ↦ x.cyc_len⟩
  let hlen_p : (PolyComp.ofComposition α).blocks.length = s.items.length := by
    simp [PolyComp.ofComposition_blocks, α]
  ⟨α, (kAlphaEquivCanonCycleList α).symm cList, ⟨fun i ↦
    let hi_s : i.1 < s.items.length := hlen_p ▸ i.2; let x := s.items[i.1]'hi_s
    have hdeg : (x.rows : ℕ) * x.bar.lenNat = ((PolyComp.ofComposition α).blocks[i.1].deg : ℕ) :=
      by simp [PolyComp.ofComposition_blocks, α, x]
    markedRbtCast hdeg (MarkedRBT.ofReplicate x.bar x.rows x.mark)⟩⟩

theorem toEpState_length {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    (toEpState q).items.length = q.1.blocks.length := by simp [toEpState]

theorem toEpState_getElem {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α))
    {i : ℕ} (hi : i < q.1.blocks.length) (hi_s : i < (toEpState q).items.length) :
    (toEpState q).items[i]'hi_s = toEpItem q ⟨i, hi⟩ := by simp [toEpState]

theorem toEpState_cycles {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    (toEpState q).items.map EpItem.cyc = (kAlphaEquivCanonCycleList q.1 q.2.1).cycles := by
  dsimp only [toEpState]
  refine List.ext_getElem (by
    simpa using (congrArg List.length (kAlphaEquivCanonCycleList q.1 q.2.1).lengths_eq).symm)
    fun i _ _ ↦ by simp [toEpItem]

theorem toEpState_item_spec {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) {i : ℕ}
    (hi : i < q.1.blocks.length) :
    let hi_s : i < (toEpState q).items.length := (toEpState_length q).symm ▸ hi
    let hi_p : i < (PolyComp.ofComposition q.1).blocks.length := by
      simpa [PolyComp.ofComposition_blocks] using hi
    let it := (toEpState q).items[i]'hi_s; let tab := q.2.2 ⟨i, hi_p⟩
    List.replicate (it.rows : ℕ) it.bar = tab.toRBT.toWBT.bars ∧ it.mark.1 = tab.mark.1 ∧
      (it.rows : ℕ) = tab.numRows ∧ it.monom = tab.monom ∧
      (it.rows : ℕ) * it.bar.lenNat = q.1.blocks[i] := by
  intro hi_s hi_p it tab
  have hdeg := ofComposition_blocks_deg q.1 hi_p
  have hspec :=
    markedRBT_of_pos_bars (q.1.blocks_pos (List.getElem_mem hi)) (markedRbtCast hdeg tab)
  have hit : it = toEpItem q ⟨i, hi⟩ := toEpState_getElem q hi hi_s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hit]; dsimp only [toEpItem, PNat.mk_coe]
    exact hspec.2.1.symm.trans (markedRbtCast_bars hdeg tab)
  · rw [hit]; dsimp only [toEpItem]; exact markedRbtCast_mark hdeg tab
  · rw [hit, MarkedRBT.numRows_apply]; dsimp only [toEpItem, PNat.mk_coe]
    rw [← markedRbtCast_bars hdeg tab]
  · rw [hit, EpItem.monom_def, ← markedRbtCast_monom hdeg tab,
      markedRBT_monom_eq_of_pos (q.1.blocks_pos (List.getElem_mem hi))]; rfl
  · rw [hit]; dsimp only [toEpItem, PNat.mk_coe]; exact hspec.2.2.1

theorem ofEpState_cycles {d : ℕ} (s : EpState d) :
    (kAlphaEquivCanonCycleList (ofEpState s).1 (ofEpState s).2.1).cycles =
      s.items.map EpItem.cyc := by
  dsimp only [ofEpState]
  have hlen : (s.items.map EpItem.cyc).map List.length =
      (s.items.map fun x ↦ (x.rows : ℕ) * x.bar.lenNat) := by
    rw [List.map_map]; exact List.map_congr_left fun x _ ↦ x.cyc_len
  exact congrArg CanonCycleList.cycles
    ((kAlphaEquivCanonCycleList _).apply_symm_apply ⟨s.items.map EpItem.cyc, s.isCanon, hlen⟩)

theorem ofEpState_tabs {d : ℕ} (s : EpState d) {i : ℕ}
    (hi : i < (PolyComp.ofComposition (ofEpState s).1).blocks.length) :
    have hi_s : i < s.items.length := by simpa [ofEpState, PolyComp.ofComposition_blocks] using hi
    ((ofEpState s).2.2 ⟨i, hi⟩).toRBT.toWBT.bars =
        List.replicate (s.items[i]'hi_s).rows (s.items[i]'hi_s).bar ∧
      ((ofEpState s).2.2 ⟨i, hi⟩).mark.1 = (s.items[i]'hi_s).mark.1 := by
  have hi_s : i < s.items.length := by simpa [ofEpState, PolyComp.ofComposition_blocks] using hi
  have hdeg : ((s.items[i]'hi_s).rows : ℕ) * (s.items[i]'hi_s).bar.lenNat =
      ((PolyComp.ofComposition (ofEpState s).1).blocks[i].deg : ℕ) := by
    simp [ofEpState, PolyComp.ofComposition_blocks]
  have htab : (ofEpState s).2.2 ⟨i, hi⟩ = markedRbtCast hdeg (MarkedRBT.ofReplicate _ _ _) := rfl
  rw [htab]
  exact ⟨by rw [markedRbtCast_bars, MarkedRBT.ofReplicate_toRBT, RBT.ofReplicate_bars],
    by rw [markedRbtCast_mark, MarkedRBT.ofReplicate_mark_val]⟩

private theorem sigma_ep_ext {d : ℕ}
    {q₁ q₂ : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)}
    (hα : q₁.1 = q₂.1)
    (hc : (kAlphaEquivCanonCycleList q₁.1 q₁.2.1).cycles =
      (kAlphaEquivCanonCycleList q₂.1 q₂.2.1).cycles)
    (ht : ∀ i : ℕ, (hi : i < (PolyComp.ofComposition q₁.1).blocks.length) →
      (q₁.2.2 ⟨i, hi⟩).toRBT.toWBT.bars =
        (q₂.2.2 ⟨i, by rw [← hα]; exact hi⟩).toRBT.toWBT.bars ∧
      (q₁.2.2 ⟨i, hi⟩).mark.1 = (q₂.2.2 ⟨i, by rw [← hα]; exact hi⟩).mark.1) : q₁ = q₂ := by
  rcases q₁ with ⟨α₁, π₁, T₁⟩; rcases q₂ with ⟨α₂, π₂, T₂⟩; dsimp only at hα hc ht; subst hα
  exact Sigma.ext rfl (heq_of_eq (Prod.ext
    ((kAlphaEquivCanonCycleList α₁).injective (CanonCycleList.ext hc))
    (MarkedPRBT.ext (funext fun i ↦ markedRBT_eq (ht i.1 i.2).1 (ht i.1 i.2).2))))

/-- Equivalence between Section 3.5 triples and `EpState d`. -/
@[expose] def epStateEquiv (d : ℕ) :
    (Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) ≃ EpState d where
  toFun := toEpState
  invFun := ofEpState
  left_inv q := by
    have hα : (ofEpState (toEpState q)).1 = q.1 := by
      ext1; dsimp only [ofEpState]
      exact List.ext_getElem (by simp [toEpState_length]) fun i _ hi2 ↦ by
        rw [List.getElem_map]; exact (toEpState_item_spec q hi2).2.2.2.2
    refine sigma_ep_ext hα ((ofEpState_cycles _).trans (toEpState_cycles q)) fun i hi ↦ ?_
    have hi_q : i < q.1.blocks.length := by
      have : i < (PolyComp.ofComposition q.1).blocks.length := hα ▸ hi
      simpa [PolyComp.ofComposition_blocks] using this
    exact ⟨(ofEpState_tabs _ hi).1.trans (toEpState_item_spec q hi_q).1,
      (ofEpState_tabs _ hi).2.trans (toEpState_item_spec q hi_q).2.1⟩
  right_inv s := by
    ext1; refine List.ext_getElem (by simp [toEpState_length, ofEpState]) fun i hi1 hi2 ↦ ?_
    have hlen_c : (kAlphaEquivCanonCycleList (ofEpState s).1 (ofEpState s).2.1).cycles.length =
        (ofEpState s).1.blocks.length := by
      simpa using congrArg List.length
        (kAlphaEquivCanonCycleList (ofEpState s).1 (ofEpState s).2.1).lengths_eq
    have hi_o : i < (ofEpState s).1.blocks.length := (toEpState_length _) ▸ hi1
    have hget_cyc : (toEpState (ofEpState s)).items[i].cyc = s.items[i].cyc := by
      have hc := congrArg (fun l : List (List (Fin d)) ↦ l[i]?) (ofEpState_cycles s)
      rw [List.getElem?_eq_getElem (hlen_c ▸ hi_o), List.getElem?_eq_getElem (by simpa using hi2),
        List.getElem_map] at hc
      rw [toEpState_getElem (ofEpState s) hi_o hi1]; dsimp only [toEpItem]
      exact Option.some.inj hc
    have hi_p : i < (PolyComp.ofComposition (ofEpState s).1).blocks.length := by
      simpa [PolyComp.ofComposition_blocks] using hi_o
    have hrep := (toEpState_item_spec (ofEpState s) hi_o).1.trans (ofEpState_tabs s hi_p).1
    have hb_eq : (toEpState (ofEpState s)).items[i].bar = s.items[i].bar := by
      have hhd := congrArg (fun l : List Bar ↦ l.head?) hrep
      rw [List.head?_replicate, List.head?_replicate,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (toEpState (ofEpState s)).items[i].rows.ne_zero),
        ite_eq_right_iff.mpr (fun h ↦ absurd h s.items[i].rows.ne_zero)] at hhd
      exact Option.some.inj hhd
    exact EpItem.ext_val hb_eq (by simpa using congrArg List.length hrep)
      ((toEpState_item_spec (ofEpState s) hi_o).2.1.trans (ofEpState_tabs s hi_p).2) hget_cyc

theorem epStateEquiv_length {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    (epStateEquiv d q).items.length = q.1.length := toEpState_length q

theorem epStateEquiv_monom {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    (epStateEquiv d q).monom = q.2.2.monom := by
  rw [EpState.monom, MarkedPRBT.monom_def, ← sum_fin_getElem_add (epStateEquiv d q).items]
  have hlen : (epStateEquiv d q).items.length = (PolyComp.ofComposition q.1).blocks.length := by
    simp [epStateEquiv, toEpState_length, PolyComp.ofComposition_blocks]
  refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) fun i _ ↦ ?_
  have hm1 : (PolyComp.ofComposition q.1).blocks[(finCongr hlen i).1].mult = 1 :=
    PolyComp.ofComposition_isSquarefree q.1 _ (List.getElem_mem (finCongr hlen i).2)
  rw [hm1, PNat.one_coe, one_smul]
  exact (toEpState_item_spec q ((toEpState_length q) ▸ i.2)).2.2.2.1

theorem epStateEquiv_symm_monom {d : ℕ} (s : EpState d) :
    ((epStateEquiv d).symm s).2.2.monom = s.monom := by
  rw [← epStateEquiv_monom, (epStateEquiv d).apply_symm_apply s]

theorem epStateEquiv_symm_length {d : ℕ} (s : EpState d) :
    ((epStateEquiv d).symm s).1.length = s.items.length := by
  rw [← epStateEquiv_length, (epStateEquiv d).apply_symm_apply s]

theorem epStateEquiv_bars {d : ℕ}
    (q : Σ α : Composition d, KAlpha α × MarkedPRBT (PolyComp.ofComposition α)) :
    (List.ofFn fun i ↦ (q.2.2 i).toRBT.toWBT.bars).flatten =
      ((epStateEquiv d q).items.map fun x ↦ List.replicate (x.rows : ℕ) x.bar).flatten := by
  congr 1; apply List.ext_getElem
  · simp [epStateEquiv, toEpState_length, PolyComp.ofComposition_blocks]
  · intro i hi1 _; rw [List.getElem_ofFn, List.getElem_map]
    have hi_q : i < q.1.blocks.length := by
      simpa [PolyComp.ofComposition_blocks] using (by simpa using hi1 :
        i < (PolyComp.ofComposition q.1).blocks.length)
    exact (toEpState_item_spec q hi_q).1.symm

/-! ### Split/Merge Involution Engine on `EpState` -/

/-- True iff item `i` has `> 1` rows or matches the bar of an earlier item. -/
@[expose] def isRepeatAt {d : ℕ} (items : List (EpItem d)) (i : Fin items.length) : Bool :=
  decide (1 < (items[i.1].rows : ℕ)) ||
    (items.take i.1).any fun x ↦ decide (x.bar = items[i.1].bar)

theorem isRepeatAt_iff {d : ℕ} (items : List (EpItem d)) (i : Fin items.length) :
    isRepeatAt items i = true ↔
      1 < (items[i.1].rows : ℕ) ∨
        ∃ h : Fin i.1, (items[h.1]'(h.2.trans i.2)).bar = items[i.1].bar := by
  simp only [isRepeatAt, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_take_iff_getElem]
  refine or_congr_right ⟨fun ⟨_, ⟨h, hlt, hx⟩, hbar⟩ ↦
    ⟨⟨h, lt_of_lt_of_le hlt (Nat.min_le_left _ _)⟩, hx ▸ hbar⟩,
    fun ⟨h, hbar⟩ ↦ ⟨items[h.1], ⟨h.1, lt_min h.2 (h.2.trans i.2), rfl⟩, hbar⟩⟩

theorem isRepeatAt_false_iff {d : ℕ} (items : List (EpItem d)) (i : Fin items.length) :
    isRepeatAt items i = false ↔
      items[i.1].rows = 1 ∧ ∀ h : Fin i.1, (items[h.1]'(h.2.trans i.2)).bar ≠ items[i.1].bar := by
  rw [← Bool.not_eq_true, isRepeatAt_iff, not_or]
  refine and_congr ?_ (by push Not; rfl)
  have hpos := items[i.1].rows.pos
  exact ⟨fun h ↦ PNat.eq (by simp only [PNat.one_coe]; omega), fun h ↦ by simp [h]⟩

theorem isRepeatAt_false_of_subset {d : ℕ} {l₁ l₂ : List (EpItem d)}
    {k₁ : Fin l₁.length} {k₂ : Fin l₂.length} (h₁ : isRepeatAt l₁ k₁ = false)
    (heq : l₂[k₂.1] = l₁[k₁.1]) (hsub : ∀ x ∈ l₂.take k₂.1, ∃ y ∈ l₁.take k₁.1, x.bar = y.bar) :
    isRepeatAt l₂ k₂ = false := by
  obtain ⟨hrows, hprev⟩ := (isRepeatAt_false_iff l₁ k₁).mp h₁
  refine (isRepeatAt_false_iff l₂ k₂).mpr ⟨heq ▸ hrows, fun t ↦ ?_⟩
  obtain ⟨y, hy, hbar⟩ := hsub (l₂[t.1]'(t.2.trans k₂.2))
    (List.mem_take_iff_getElem.mpr ⟨t.1, lt_min t.2 (t.2.trans k₂.2), rfl⟩)
  rcases List.mem_take_iff_getElem.mp hy with ⟨u, hu, rfl⟩
  rw [hbar, heq]; exact hprev ⟨u, lt_of_lt_of_le hu (Nat.min_le_left _ _)⟩

/-- Rightmost index `i` satisfying `isRepeatAt items i`. -/
@[expose] def findLastRepeat {d : ℕ} (items : List (EpItem d)) : Option (Fin items.length) :=
  (List.finRange items.length).reverse.find? (isRepeatAt items)

theorem findLastRepeat_def {d : ℕ} (items : List (EpItem d)) :
    findLastRepeat items = (List.finRange items.length).reverse.find? (isRepeatAt items) := rfl

theorem findLastRepeat_none_iff {d : ℕ} (items : List (EpItem d)) :
    findLastRepeat items = none ↔
      (∀ x ∈ items, x.rows = 1) ∧ (items.map EpItem.bar).Nodup := by
  rw [findLastRepeat, finRange_reverse_find?_eq_none]
  simp_rw [isRepeatAt_false_iff, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  constructor
  · intro h; refine ⟨fun x hx ↦ ?_, fun a b ha hb hab ↦ ?_⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; exact (h ⟨i, hi⟩).1
    · simp only [List.length_map] at ha hb; simp only [List.getElem_map]
      exact (h ⟨b, hb⟩).2 ⟨a, hab⟩
  · rintro ⟨hrows, hpw⟩ i
    exact ⟨hrows _ (List.getElem_mem i.2), fun h ↦ by
      have hne := hpw h.1 i.1 (by simp [h.2.trans i.2]) (by simp [i.2]) h.2
      simp only [List.getElem_map] at hne; exact hne⟩

/-- Rightmost index `h < i` whose bar matches `items[i].bar`. -/
@[expose] def findPrevMatch {d : ℕ} (items : List (EpItem d)) (i : Fin items.length) :
    Option (Fin i.1) :=
  (List.finRange i.1).reverse.find? fun h ↦
    decide ((items[h.1]'(h.2.trans i.2)).bar = items[i.1].bar)

theorem findPrevMatch_def {d : ℕ} (items : List (EpItem d)) (i : Fin items.length) :
    findPrevMatch items i = (List.finRange i.1).reverse.find? fun h ↦
      decide ((items[h.1]'(h.2.trans i.2)).bar = items[i.1].bar) := rfl

theorem findPrevMatch_bar {d : ℕ} {items : List (EpItem d)} {i : Fin items.length}
    {h : Fin i.1} (hh : findPrevMatch items i = some h) :
    (items[h.1]'(h.2.trans i.2)).bar = items[i.1].bar := by
  rw [findPrevMatch] at hh; exact of_decide_eq_true (List.find?_eq_some_iff_getElem.mp hh).1

theorem findPrevMatch_none_iff {d : ℕ} (items : List (EpItem d)) (i : Fin items.length) :
    findPrevMatch items i = none ↔
      ∀ h : Fin i.1, (items[h.1]'(h.2.trans i.2)).bar ≠ items[i.1].bar := by
  rw [findPrevMatch, finRange_reverse_find?_eq_none]; simp

/-- Upper bound on candidate cycle heads from the previous matching item, if any. -/
@[expose] def headBound {d : ℕ} (items : List (EpItem d)) (i : Fin items.length)
    (hOpt : Option (Fin i.1)) : WithTop (Fin d) :=
  match hOpt with | none => ⊤ | some h => some ((items[h.1]'(h.2.trans i.2)).cycHead)

theorem headBound_none {d : ℕ} (items : List (EpItem d)) (i : Fin items.length) :
    headBound items i none = ⊤ := rfl

/-- Elements of `items[i].cyc` after the first row below `headBound`. -/
@[expose] def splitCands {d : ℕ} (items : List (EpItem d)) (i : Fin items.length)
    (hOpt : Option (Fin i.1)) : List (Fin d) :=
  (items[i.1].cyc.drop items[i.1].bar.lenNat).filter fun z ↦
    decide ((z : WithTop (Fin d)) < headBound items i hOpt)

theorem splitCands_def {d : ℕ} (items : List (EpItem d)) (i : Fin items.length)
    (hOpt : Option (Fin i.1)) :
    splitCands items i hOpt = (items[i.1].cyc.drop items[i.1].bar.lenNat).filter fun (z : Fin d) ↦
      decide ((z : WithTop (Fin d)) < headBound items i hOpt) := rfl

theorem headBound_some {d : ℕ} (items : List (EpItem d)) (i : Fin items.length)
    (h : Fin i.1) :
    headBound items i (some h) = ((items[h.1]'(h.2.trans i.2)).cycHead : WithTop (Fin d)) := by
  unfold headBound; rfl

/-- First `j` rows retained in item `D` during split. -/
@[expose] def epSplitItemD {d : ℕ} (x : EpItem d) (j : ℕ) (hj1 : 1 ≤ j) (hjr : j < (x.rows : ℕ)) :
    EpItem d :=
  ⟨x.bar, ⟨j, hj1⟩, x.mark, x.cyc.take (j * x.bar.lenNat), by
    have hle := Nat.mul_le_mul_right x.bar.lenNat hjr.le
    rw [List.length_take, x.cyc_len, min_eq_left hle]; rfl⟩

/-- Split-off item `D'` rotated to place the new minimum head first. -/
@[expose] def epSplitItemD' {d : ℕ} (x : EpItem d) (j c : ℕ) (hjr : j < (x.rows : ℕ))
    (hc : c < x.bar.lenNat) : EpItem d :=
  ⟨x.bar, ⟨(x.rows : ℕ) - j, Nat.sub_pos_of_lt hjr⟩, ⟨c, hc⟩,
    (x.cyc.drop (j * x.bar.lenNat)).rotate c, by
    rw [List.length_rotate, List.length_drop, x.cyc_len, ← Nat.sub_mul]; rfl⟩

/-- Merged item `M` appending the right-rotated cycle of `y` to `x`. -/
@[expose] def epMergeItemM {d : ℕ} (x y : EpItem d) (hbar : y.bar = x.bar) : EpItem d :=
  ⟨x.bar, x.rows + y.rows, x.mark, x.cyc ++ rotateRight y.cyc y.mark.1, by
    rw [List.length_append, x.cyc_len, rotateRight_length, y.cyc_len, hbar, PNat.add_coe,
      Nat.add_mul]⟩

theorem epSplitItemD_cycHead {d : ℕ} (x : EpItem d) (j : ℕ) (hj1 : 1 ≤ j)
    (hjr : j < (x.rows : ℕ)) : (epSplitItemD x j hj1 hjr).cycHead = x.cycHead := by
  simp only [EpItem.cycHead_eq_getElem_zero, epSplitItemD, List.getElem_take]

theorem epSplitItemD'_cycHead {d : ℕ} (x : EpItem d) (j c : ℕ) (hjr : j < (x.rows : ℕ))
    (hc : c < x.bar.lenNat) {pos : ℕ} (hidx : j * x.bar.lenNat + c = x.bar.lenNat + pos)
    (hpos : pos < (x.cyc.drop x.bar.lenNat).length) :
    (epSplitItemD' x j c hjr hc).cycHead = (x.cyc.drop x.bar.lenNat)[pos]'hpos := by
  have hc_hat : c < (x.cyc.drop (j * x.bar.lenNat)).length := by
    rw [List.length_drop, x.cyc_len, ← Nat.sub_mul]
    exact lt_of_lt_of_le hc (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hjr))
  simp only [EpItem.cycHead_eq_getElem_zero, epSplitItemD', List.getElem_rotate, Nat.zero_add,
    Nat.mod_eq_of_lt hc_hat, List.getElem_drop, hidx]

theorem epMergeItemM_cycHead {d : ℕ} (x y : EpItem d) (hbar : y.bar = x.bar) :
    (epMergeItemM x y hbar).cycHead = x.cycHead := by
  simp only [EpItem.cycHead_eq_getElem_zero, epMergeItemM]
  exact List.getElem_append_left (List.length_pos_iff.mpr x.cyc_ne)

/-- Insert split item `D'` at position `p` and replace item `i` by `D`. -/
@[expose] def epSplitItems {d : ℕ} (items : List (EpItem d)) (i : Fin items.length)
    (j c p : ℕ) (hj1 : 1 ≤ j) (hjr : j < (items[i.1].rows : ℕ))
    (hc : c < items[i.1].bar.lenNat) : List (EpItem d) :=
  let pref := items.take i.1
  (pref.take p ++ epSplitItemD' items[i.1] j c hjr hc :: pref.drop p) ++
    epSplitItemD items[i.1] j hj1 hjr :: items.drop (i.1 + 1)

/-- Remove matching item `h` and replace item `i` by merged item `M`. -/
@[expose] def epMergeItems {d : ℕ} (items : List (EpItem d)) (i h : ℕ)
    (hi : i < items.length) (hh : h < i) (hbar : items[h].bar = items[i].bar) :
    List (EpItem d) :=
  let pref := items.take i
  (pref.take h ++ pref.drop (h + 1)) ++ epMergeItemM items[i] items[h] hbar :: items.drop (i + 1)


@[simp] theorem epSplitItemD_bar {d : ℕ} (x : EpItem d) (j : ℕ) (hj1 : 1 ≤ j)
    (hjr : j < (x.rows : ℕ)) : (epSplitItemD x j hj1 hjr).bar = x.bar := rfl

@[simp] theorem epSplitItemD_rows {d : ℕ} (x : EpItem d) (j : ℕ) (hj1 : 1 ≤ j)
    (hjr : j < (x.rows : ℕ)) : ((epSplitItemD x j hj1 hjr).rows : ℕ) = j := rfl

@[simp] theorem epSplitItemD_mark {d : ℕ} (x : EpItem d) (j : ℕ) (hj1 : 1 ≤ j)
    (hjr : j < (x.rows : ℕ)) : (epSplitItemD x j hj1 hjr).mark = x.mark := rfl

@[simp] theorem epSplitItemD_mark_val {d : ℕ} (x : EpItem d) (j : ℕ) (hj1 : 1 ≤ j)
    (hjr : j < (x.rows : ℕ)) : (epSplitItemD x j hj1 hjr).mark.1 = x.mark.1 := rfl

@[simp] theorem epSplitItemD_cyc {d : ℕ} (x : EpItem d) (j : ℕ) (hj1 : 1 ≤ j)
    (hjr : j < (x.rows : ℕ)) : (epSplitItemD x j hj1 hjr).cyc = x.cyc.take (j * x.bar.lenNat) := rfl

@[simp] theorem epSplitItemD'_bar {d : ℕ} (x : EpItem d) (j c : ℕ) (hjr : j < (x.rows : ℕ))
    (hc : c < x.bar.lenNat) : (epSplitItemD' x j c hjr hc).bar = x.bar := rfl

@[simp] theorem epSplitItemD'_rows {d : ℕ} (x : EpItem d) (j c : ℕ) (hjr : j < (x.rows : ℕ))
    (hc : c < x.bar.lenNat) :
    ((epSplitItemD' x j c hjr hc).rows : ℕ) = (x.rows : ℕ) - j := rfl

@[simp] theorem epSplitItemD'_mark_val {d : ℕ} (x : EpItem d) (j c : ℕ) (hjr : j < (x.rows : ℕ))
    (hc : c < x.bar.lenNat) : (epSplitItemD' x j c hjr hc).mark.1 = c := rfl

@[simp] theorem epSplitItemD'_cyc {d : ℕ} (x : EpItem d) (j c : ℕ) (hjr : j < (x.rows : ℕ))
    (hc : c < x.bar.lenNat) :
    (epSplitItemD' x j c hjr hc).cyc = (x.cyc.drop (j * x.bar.lenNat)).rotate c := rfl

@[simp] theorem epMergeItemM_bar {d : ℕ} (x y : EpItem d) (hbar : y.bar = x.bar) :
    (epMergeItemM x y hbar).bar = x.bar := rfl

@[simp] theorem epMergeItemM_rows {d : ℕ} (x y : EpItem d) (hbar : y.bar = x.bar) :
    ((epMergeItemM x y hbar).rows : ℕ) = (x.rows : ℕ) + (y.rows : ℕ) := rfl

@[simp] theorem epMergeItemM_mark {d : ℕ} (x y : EpItem d) (hbar : y.bar = x.bar) :
    (epMergeItemM x y hbar).mark = x.mark := rfl

@[simp] theorem epMergeItemM_mark_val {d : ℕ} (x y : EpItem d) (hbar : y.bar = x.bar) :
    (epMergeItemM x y hbar).mark.1 = x.mark.1 := rfl

@[simp] theorem epMergeItemM_cyc {d : ℕ} (x y : EpItem d) (hbar : y.bar = x.bar) :
    (epMergeItemM x y hbar).cyc = x.cyc ++ rotateRight y.cyc y.mark.1 := rfl

theorem epSplitItems_def {d : ℕ} (items : List (EpItem d)) (i : Fin items.length)
    (j c p : ℕ) (hj1 : 1 ≤ j) (hjr : j < (items[i.1].rows : ℕ))
    (hc : c < items[i.1].bar.lenNat) :
    epSplitItems items i j c p hj1 hjr hc =
      ((items.take i.1).take p ++ epSplitItemD' items[i.1] j c hjr hc ::
        (items.take i.1).drop p) ++
      epSplitItemD items[i.1] j hj1 hjr :: items.drop (i.1 + 1) := rfl

theorem epMergeItems_def {d : ℕ} (items : List (EpItem d)) (i h : ℕ)
    (hi : i < items.length) (hh : h < i) (hbar : items[h].bar = items[i].bar) :
    epMergeItems items i h hi hh hbar =
      ((items.take i).take h ++ (items.take i).drop (h + 1)) ++
      epMergeItemM items[i] items[h] hbar :: items.drop (i + 1) := rfl

theorem cycHead_le_of_mem_drop_takeWhile {d : ℕ} {pref : List (EpItem d)}
    (hpw : (pref.map EpItem.cycHead).Pairwise (· > ·)) (x₀ : Fin d) {y : EpItem d}
    (hy : y ∈ pref.drop (pref.takeWhile fun z ↦ decide (x₀ < z.cycHead)).length) :
    y.cycHead ≤ x₀ := by
  rw [drop_takeWhile_len] at hy; rcases List.mem_iff_getElem.mp hy with ⟨u, hu, rfl⟩
  have hne : pref.dropWhile (fun z ↦ decide (x₀ < z.cycHead)) ≠ [] :=
    List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hu)
  have hhead : ((pref.dropWhile fun z ↦ decide (x₀ < z.cycHead)).head hne).cycHead ≤ x₀ :=
    not_lt.mp (by simpa using List.head_dropWhile_not _ hne)
  have hpw_dw := hpw.sublist ((List.dropWhile_sublist (fun z ↦ decide (x₀ < z.cycHead))).map _)
  rcases eq_or_ne u 0 with rfl | hu0
  · simpa [List.head_eq_getElem_zero] using hhead
  · have hlt := (List.pairwise_iff_getElem.mp hpw_dw) 0 u
      (by simp [List.length_pos_iff.mpr hne]) (by simp [hu]) (Nat.pos_of_ne_zero hu0)
    simp only [List.getElem_map] at hlt
    exact le_trans hlt.le (by simpa [List.head_eq_getElem_zero] using hhead)

theorem epSplitItems_isCanon {d : ℕ} (s : EpState d) (i : Fin s.items.length)
    (hOpt : Option (Fin i.1)) (_hh : findPrevMatch s.items i = hOpt)
    (a : Fin d) (as : List (Fin d)) (hcs : splitCands s.items i hOpt = a :: as) :
    let x := s.items[i.1]; let dB := x.bar.lenNat; let after := x.cyc.drop dB
    let x₀ := as.foldl min a; let idx := dB + after.idxOf x₀
    let j := idx / dB; let c := idx % dB
    let p := ((s.items.take i.1).takeWhile fun y ↦ decide (x₀ < y.cycHead)).length
    1 ≤ j ∧ j < (x.rows : ℕ) ∧ c < dB ∧
      ∀ hj1 : 1 ≤ j, ∀ hjr : j < (x.rows : ℕ), ∀ hc : c < dB,
        IsCanonCycleLists ((epSplitItems s.items i j c p hj1 hjr hc).map EpItem.cyc) := by
  intro x dB after x₀ idx j c p
  have hx₀_mem : x₀ ∈ splitCands s.items i hOpt := hcs ▸ foldl_min_mem a as
  have hx₀_after : x₀ ∈ after := (List.mem_filter.mp hx₀_mem).1
  have hx₀_lt : (x₀ : WithTop (Fin d)) < headBound s.items i hOpt :=
    of_decide_eq_true (List.mem_filter.mp hx₀_mem).2
  have hx₀_min : ∀ z ∈ after, (z : WithTop (Fin d)) < headBound s.items i hOpt → x₀ ≤ z :=
    fun z hz hzm ↦ foldl_min_le a as z (hcs ▸ List.mem_filter.mpr ⟨hz, decide_eq_true hzm⟩)
  have hpos_lt : after.idxOf x₀ < after.length := List.idxOf_lt_length_iff.mpr hx₀_after
  have hafter_len : after.length = (x.rows : ℕ) * dB - dB := by
    dsimp [after]; rw [List.length_drop, x.cyc_len]
  have hdB_pos : 0 < dB := x.bar.lenNat_pos
  have hxdB_le : dB ≤ (x.rows : ℕ) * dB := Nat.le_mul_of_pos_left dB x.rows.pos
  have hidx_lt : idx < (x.rows : ℕ) * dB := by dsimp [idx]; omega
  refine ⟨Nat.div_pos (Nat.le_add_right _ _) hdB_pos,
    Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt _ hdB_pos, fun hj1' hjr' hc' ↦ ?_⟩
  let D := (epSplitItemD x j hj1' hjr').cyc; let Dhat := x.cyc.drop (j * dB)
  let D' := (epSplitItemD' x j c hjr' hc').cyc
  have hD'_head : (epSplitItemD' s.items[i.1] j c hjr' hc').cycHead = x₀ := by
    have hidx_eq : j * dB + c = dB + after.idxOf x₀ := by
      rw [mul_comm j dB]; exact Nat.div_add_mod idx dB
    exact (epSplitItemD'_cycHead x j c hjr' hc' hidx_eq hpos_lt).trans (List.getElem_idxOf hpos_lt)
  have hD_head : (epSplitItemD s.items[i.1] j hj1' hjr').cycHead = x.cycHead :=
    epSplitItemD_cycHead s.items[i.1] j hj1' hjr'
  have hD_min : ∀ z ∈ D, x.cycHead ≤ z := fun z hz ↦
    epState_mem_head_min s (List.getElem_mem i.2) (List.mem_of_mem_take hz)
  have hD'_min : ∀ z ∈ D', x₀ ≤ z := fun z hz ↦ by
    have hz_hat : z ∈ after.drop (j * dB - dB) := by
      dsimp only [after]
      rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left dB hj1')]
      exact List.mem_rotate.mp hz
    by_cases hzm : (z : WithTop (Fin d)) < headBound s.items i hOpt
    · exact hx₀_min z (List.mem_of_mem_drop hz_hat) hzm
    · exact le_of_lt (WithTop.coe_lt_coe.mp (lt_of_lt_of_le hx₀_lt (not_lt.mp hzm)))
  let pref := s.items.take i.1
  have hsplit : s.items = pref ++ x :: s.items.drop (i.1 + 1) :=
    list_eq_take_cons_drop s.items i.2
  have hperm_flat : ((epSplitItems s.items i j c p hj1' hjr' hc').map EpItem.cyc).flatten.Perm
      (s.items.map EpItem.cyc).flatten := by
    have hD_perm : (D' ++ D).Perm x.cyc := ((List.rotate_perm Dhat c).append_right D).trans
      (List.perm_append_comm.trans (by
        dsimp [D, Dhat, epSplitItemD, dB]; rw [List.take_append_drop]))
    dsimp only [epSplitItems]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]
    conv_rhs => rw [hsplit]; simp only [List.map_append, List.map_cons, List.flatten_append,
      List.flatten_cons, List.append_assoc]
    refine (list_perm_middle_5 _ D' _ D _).trans ?_
    simp only [← List.append_assoc]; rw [← List.flatten_append, ← List.map_append,
      List.take_append_drop]
    simpa only [List.append_assoc] using List.Perm.append_left _
      (List.Perm.append_right ((s.items.drop (i.1 + 1)).map EpItem.cyc).flatten hD_perm)
  refine ⟨fun u hu ↦ ?_, fun u hu _ z hz ↦ ?_, ?_,
    hperm_flat.nodup_iff.mpr s.isCanon.flatten_nodup,
    fun z ↦ hperm_flat.mem_iff.mpr (s.isCanon.mem_flatten z)⟩
  · rcases List.mem_map.mp hu with ⟨it, _, rfl⟩; exact it.cyc_ne
  · rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩; dsimp only [epSplitItems] at hit
    rcases List.mem_append.mp hit with hL | hR
    · rcases List.mem_append.mp hL with h1 | h2
      · exact epState_mem_head_min s (List.mem_of_mem_take (List.mem_of_mem_take h1)) hz
      · rcases List.mem_cons.mp h2 with rfl | h3
        · change (epSplitItemD' s.items[i.1] j c hjr' hc').cycHead ≤ z
          rw [hD'_head]; exact hD'_min z hz
        · exact epState_mem_head_min s (List.mem_of_mem_take (List.mem_of_mem_drop h3)) hz
    · rcases List.mem_cons.mp hR with rfl | h4
      · change (epSplitItemD s.items[i.1] j hj1' hjr').cycHead ≤ z; rw [hD_head]; exact hD_min z hz
      · exact epState_mem_head_min s (List.mem_of_mem_drop h4) hz
  · rw [filterMap_head?_map_cyc]
    have hpw_all := epState_heads_pairwise s
    have hpref_pw := hpw_all.sublist ((List.take_sublist i.1 s.items).map EpItem.cycHead)
    have hdrop_pw := hpw_all.sublist ((List.drop_sublist (i.1 + 1) s.items).map EpItem.cycHead)
    have htake_gt : ∀ y ∈ pref.take p, x₀ < y.cycHead := fun y hy ↦ by
      rw [show pref.take p = pref.takeWhile (fun z : EpItem d ↦ decide (x₀ < z.cycHead)) from
        take_takeWhile_len pref _] at hy
      exact of_decide_eq_true
        (mem_takeWhile_of_mem (p := fun z : EpItem d ↦ decide (x₀ < z.cycHead)) hy)
    have hdrop_lt : ∀ y ∈ pref.drop p, y.cycHead < x₀ := fun y hy ↦ by
      refine lt_of_le_of_ne (cycHead_le_of_mem_drop_takeWhile hpref_pw x₀ hy) fun heq ↦ ?_
      rcases List.mem_take_iff_getElem.mp (List.mem_of_mem_drop hy) with ⟨t, ht, hteq⟩
      have hti : t < i.1 := lt_of_lt_of_le ht (Nat.min_le_left _ _)
      rw [← heq, ← hteq] at hx₀_after
      exact epState_cyc_disjoint s hti.ne (hti.trans i.2) i.2
        (List.head_mem _) (List.mem_of_mem_drop hx₀_after)
    have hx_lt_x₀ : x.cycHead < x₀ := by
      refine lt_of_le_of_ne (epState_mem_head_min s (List.getElem_mem i.2)
        (List.mem_of_mem_drop hx₀_after)) fun heq ↦ ?_
      have hpos_x : idx < x.cyc.length := hidx_lt.trans_eq x.cyc_len.symm
      have hx_idx : x.cyc[idx]'hpos_x = x₀ := by
        dsimp [idx, after]; rw [← List.getElem_drop]; exact List.getElem_idxOf hpos_lt
      have heq_idx := (epState_cyc_nodup s i.2).getElem_inj_iff.mp
        (show x.cyc[0]'(List.length_pos_iff.mpr x.cyc_ne) = x.cyc[idx]'hpos_x by
          rw [← x.cycHead_eq_getElem_zero, heq, hx_idx])
      omega
    dsimp only [epSplitItems]; simp only [List.map_append, List.map_cons, hD'_head, hD_head]
    refine (List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨hpref_pw.sublist ((List.take_sublist _ _).map _),
       List.pairwise_cons.mpr ⟨fun _ hz ↦ by
         rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; exact hdrop_lt y hy,
         hpref_pw.sublist ((List.drop_sublist _ _).map _)⟩,
       fun a ha b hb ↦ ?_⟩,
      List.pairwise_cons.mpr ⟨fun _ hz ↦ by
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; exact mem_drop_head_lt s hy, hdrop_pw⟩,
      fun a ha b hb ↦ ?_⟩).sortedGT
    · rcases List.mem_map.mp ha with ⟨y, hy, rfl⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact htake_gt y hy
      · rcases List.mem_map.mp hb' with ⟨z, hz, rfl⟩; exact (hdrop_lt z hz).trans (htake_gt y hy)
    · have ha_gt_x : x.cycHead < a := by
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_map.mp ha1 with ⟨y, hy, rfl⟩
          exact mem_take_head_gt s i.2 (List.mem_of_mem_take hy)
        · rcases List.mem_cons.mp ha2 with rfl | ha3
          · exact hx_lt_x₀
          · rcases List.mem_map.mp ha3 with ⟨y, hy, rfl⟩
            exact mem_take_head_gt s i.2 (List.mem_of_mem_drop hy)
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha_gt_x
      · rcases List.mem_map.mp hb' with ⟨z, hz, rfl⟩; exact (mem_drop_head_lt s hz).trans ha_gt_x

theorem epMergeItems_isCanon {d : ℕ} (s : EpState d) (i : Fin s.items.length)
    (h : Fin i.1) (hbar : (s.items[h.1]'(h.2.trans i.2)).bar = s.items[i.1].bar) :
    IsCanonCycleLists ((epMergeItems s.items i.1 h.1 i.2 h.2 hbar).map EpItem.cyc) := by
  let x := s.items[i.1]; let y := s.items[h.1]'(h.2.trans i.2)
  let D := (epMergeItemM x y hbar).cyc
  have hx_head : (epMergeItemM s.items[i.1] (s.items[h.1]'(h.2.trans i.2)) hbar).cycHead =
      x.cycHead := epMergeItemM_cycHead _ _ hbar
  have hy_lt : x.cycHead < y.cycHead := epState_head_gt_of_lt s h.2 i.2
  have hD_min : ∀ z ∈ D, x.cycHead ≤ z := fun z hz ↦ by
    rcases List.mem_append.mp hz with hzx | hzy
    · exact epState_mem_head_min s (List.getElem_mem i.2) hzx
    · exact le_of_lt (lt_of_lt_of_le hy_lt (epState_mem_head_min s
        (List.getElem_mem (h.2.trans i.2)) ((rotateRight_perm y.cyc y.mark.1).mem_iff.mp hzy)))
  let pref := s.items.take i.1
  have hsplit_pref : pref = pref.take h.1 ++ y :: pref.drop (h.1 + 1) := by
    have hh_pref : h.1 < pref.length := by simp [pref, h.2, i.2.le]
    simpa [pref, y] using list_eq_take_cons_drop pref hh_pref
  have hsplit : s.items = pref ++ x :: s.items.drop (i.1 + 1) :=
    list_eq_take_cons_drop s.items i.2
  have hperm_flat : ((epMergeItems s.items i.1 h.1 i.2 h.2 hbar).map EpItem.cyc).flatten.Perm
      (s.items.map EpItem.cyc).flatten := by
    dsimp only [epMergeItems, epMergeItemM]
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]
    conv_rhs => rw [hsplit, hsplit_pref]; simp only [List.map_append, List.map_cons,
      List.flatten_append, List.flatten_cons, List.append_assoc]
    refine List.Perm.append_left _ ((List.Perm.append_left _ (List.Perm.append_left _
      (List.Perm.append_right _ (rotateRight_perm y.cyc y.mark.1)))).trans ?_)
    exact (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)).trans
      (List.perm_append_comm_assoc _ _ _)
  refine ⟨fun u hu ↦ ?_, fun u hu _ z hz ↦ ?_, ?_,
    hperm_flat.nodup_iff.mpr s.isCanon.flatten_nodup,
    fun z ↦ hperm_flat.mem_iff.mpr (s.isCanon.mem_flatten z)⟩
  · rcases List.mem_map.mp hu with ⟨it, _, rfl⟩; exact it.cyc_ne
  · rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩; dsimp only [epMergeItems] at hit
    rcases List.mem_append.mp hit with hL | hR
    · rcases List.mem_append.mp hL with h1 | h2
      · exact epState_mem_head_min s (List.mem_of_mem_take (List.mem_of_mem_take h1)) hz
      · exact epState_mem_head_min s (List.mem_of_mem_take (List.mem_of_mem_drop h2)) hz
    · rcases List.mem_cons.mp hR with rfl | h4
      · change (epMergeItemM s.items[i.1] (s.items[h.1]'(h.2.trans i.2)) hbar).cycHead ≤ z
        rw [hx_head]; exact hD_min z hz
      · exact epState_mem_head_min s (List.mem_of_mem_drop h4) hz
  · rw [filterMap_head?_map_cyc]
    have hsub : ((epMergeItems s.items i.1 h.1 i.2 h.2 hbar).map EpItem.cycHead).Sublist
        (s.items.map EpItem.cycHead) := by
      dsimp only [epMergeItems]
      simp only [List.map_append, List.map_cons, List.append_assoc, hx_head]
      conv_rhs => rw [hsplit, hsplit_pref]; simp only [List.map_append, List.map_cons,
        List.append_assoc]
      exact (List.Sublist.refl _).append (List.sublist_cons_of_sublist _ (List.Sublist.refl _))
    exact ((epState_heads_pairwise s).sublist hsub).sortedGT


end Papers.arxiv_2510_12723
