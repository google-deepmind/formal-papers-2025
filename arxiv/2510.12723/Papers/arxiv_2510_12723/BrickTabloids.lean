module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2510_12723.Combinatorics
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.PNat.Basic

/-!
# Brick and Polybrick Tabloids

Formalizes the tabloid structures of Section 6.1-6.4 of `arXiv:2510.12723v1` (`psymTM_draft7.tex`,
lines 1555-3139) on `Composition`, `Nat.Partition`, `PolyComp`, and `PolyType`:

- Classical brick tabloids (`BrickTabloid`, `OrderedBrickTabloid`) and `partitionRows`, including
  `partitionRows (τ.layerPartition r) = (τ.toPolyComp.layer r).blocks`.
- Simple and ordered simple polybrick tabloids (`SimplePolybrick`, `OrderedSimplePolybrick`),
  `simpleRowPolyComp`, `SimplePolybrick.rowCompEquiv`, and `rowPartitionsBlocks`.
- Double and ordered double polybrick tabloids (`DoubleBrick`, `DoublePolybrick`,
  `DoublePolybrick.IsEDouble`, `DoublePolybrick.IsHDouble`, `OrderedDoublePolybrick`).
- Dyadic polybrick tabloids (`DyadicBrick`, `DyadicPolybrick`, `DyadicPolybrick.IsDistinct`,
  `DyadicPolybrick.IsSingular`), `Fintype` instances, and weights (`lastProd`, `ell1`, `ell2`). -/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Private Helpers -/

private theorem ofComposition_adams_blocks {n : ℕ} (α : Composition n) (r : ℕ+) :
    ((PolyComp.ofComposition α).adams r).blocks =
      α.blocks.pmap (fun d hd ↦ (⟨⟨d, hd⟩, r⟩ : PolyBlock)) (fun _ h ↦ α.blocks_pos h) := by
  rw [PolyComp.adams_blocks, PolyComp.ofComposition_blocks]
  apply List.ext_getElem <;> simp

private theorem polyComp_deg_le {n : ℕ} (c : PolyComp n) (i : Fin c.blocks.length) :
    (c.blocks[i].deg : ℕ) ≤ n := (Nat.le_mul_of_pos_right _ c.blocks[i].mult.pos).trans
    ((List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt))).trans_eq c.sum_size)

private theorem sum_fin_val_eq_bind {α ι : Type*} [Fintype ι] (f : ι → Multiset α) :
    (∑ i : ι, f i) = Finset.univ.val.bind f := by
  rw [Finset.sum_eq_multiset_sum]
  induction (Finset.univ.val : Multiset ι) using Multiset.induction with
  | empty => simp | cons a s ih => simp [Multiset.cons_bind, ih]

private theorem finRange_map_getElem {α : Type*} (l : List α) :
    (List.finRange l.length).map (fun i ↦ l[i]) = l :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private theorem fin_univ_val_eq_finRange (k : ℕ) :
    (Finset.univ.val : Multiset (Fin k)) = ↑(List.finRange k) := by ext i; simp [Fin.univ_def]

@[ext]
private structure OrderedAssignment (k m : ℕ) where
  rows : Fin k → List (Fin m)
  row_strict : ∀ i, (rows i).Pairwise (· < ·)
  labels_perm : (List.ofFn rows).flatten.Perm (List.finRange m)

private def oaRowOf {k m : ℕ} (T : OrderedAssignment k m) (l : Fin m) : Fin k :=
  Fin.find (fun i ↦ l ∈ T.rows i) <| by
    rcases List.mem_flatten.mp (T.labels_perm.symm.subset (List.mem_finRange l)) with ⟨r, hr, hlr⟩
    rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; exact ⟨i, hlr⟩

private theorem oaRowOf_spec {k m : ℕ} (T : OrderedAssignment k m) (l : Fin m) :
    l ∈ T.rows (oaRowOf T l) := Fin.find_spec (p := fun i : Fin k ↦ l ∈ T.rows i) _

private theorem mem_oa_iff {k m : ℕ} (T : OrderedAssignment k m) (i : Fin k) (l : Fin m) :
    l ∈ T.rows i ↔ oaRowOf T l = i := by
  refine ⟨fun hli ↦ ?_, fun h ↦ h ▸ oaRowOf_spec T l⟩; by_contra hne
  have hnd := (List.nodup_flatten.mp (T.labels_perm.nodup_iff.mpr (List.nodup_finRange m))).2
  rw [List.pairwise_iff_getElem] at hnd
  let j := oaRowOf T l; have hlen : (List.ofFn T.rows).length = k := List.length_ofFn
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hnd j.1 i.1 (j.isLt.trans_eq hlen.symm) (i.isLt.trans_eq hlen.symm) hlt
    simp only [List.getElem_ofFn] at h; exact h (oaRowOf_spec T l) hli
  · have h := hnd i.1 j.1 (i.isLt.trans_eq hlen.symm) (j.isLt.trans_eq hlen.symm) hgt
    simp only [List.getElem_ofFn] at h; exact h hli (oaRowOf_spec T l)

private def oaOfFun (k m : ℕ) (assign : Fin m → Fin k) : OrderedAssignment k m where
  rows i := (List.finRange m).filter (fun l ↦ decide (assign l = i))
  row_strict _ := (List.pairwise_lt_finRange m).filter _
  labels_perm := by
    have hnd : (List.ofFn fun i ↦ (List.finRange m).filter
        (fun l ↦ decide (assign l = i))).flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun r hr ↦ ?_, ?_⟩
      · rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; exact (List.nodup_finRange m).filter _
      · rw [List.pairwise_iff_getElem]; intro a b ha hb hab l hla hlb
        simp only [List.length_ofFn] at ha hb
        simp only [List.getElem_ofFn, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and] at hla hlb
        exact hab.ne (congrArg Fin.val (hla.symm.trans hlb))
    refine (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).mpr fun l ↦ ?_
    simp only [List.mem_flatten, List.mem_ofFn, List.mem_finRange, iff_true]
    exact ⟨_, ⟨assign l, rfl⟩, by simp [List.mem_filter]⟩

private def oaEquiv (k m : ℕ) : OrderedAssignment k m ≃ (Fin m → Fin k) where
  toFun := oaRowOf
  invFun := oaOfFun k m
  left_inv T := by
    ext1; funext i
    have hperm := (List.perm_ext_iff_of_nodup
      (((oaOfFun k m (oaRowOf T)).row_strict i).imp ne_of_lt)
      ((T.row_strict i).imp ne_of_lt)).mpr fun l ↦ by
        simp only [oaOfFun, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
        exact (mem_oa_iff T i l).symm
    exact hperm.eq_of_pairwise' ((oaOfFun k m (oaRowOf T)).row_strict i) (T.row_strict i)
  right_inv assign := funext fun l ↦ (mem_oa_iff _ _ _).mp (by simp [oaOfFun])

private theorem oa_left_inv_rows {k m : ℕ} (rows : Fin k → List (Fin m))
    (hs : ∀ i, (rows i).Pairwise (· < ·)) (hp : (List.ofFn rows).flatten.Perm (List.finRange m)) :
    ((oaEquiv k m).symm (oaEquiv k m ⟨rows, hs, hp⟩)).rows = rows :=
  congrArg OrderedAssignment.rows ((oaEquiv k m).left_inv ⟨rows, hs, hp⟩)

private theorem sum_filter_oa {k m : ℕ} (T : OrderedAssignment k m) (i : Fin k) (g : Fin m → ℕ) :
    (∑ l ∈ Finset.univ.filter (oaEquiv k m T · = i), g l) = ((T.rows i).map g).sum := by
  rw [← List.sum_toFinset _ ((T.row_strict i).imp ne_of_lt)]
  refine Finset.sum_congr (Finset.ext fun l ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact (mem_oa_iff T i l).symm

private theorem oa_filter_val {k m : ℕ} (T : OrderedAssignment k m) (i : Fin k) :
    (Finset.univ.filter (oaEquiv k m T · = i)).val = (T.rows i : Multiset (Fin m)) := by
  refine (Multiset.Nodup.ext (Finset.nodup _)
    (Multiset.coe_nodup.mpr ((T.row_strict i).imp ne_of_lt))).mpr fun l ↦ ?_
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_coe]
  exact (mem_oa_iff T i l).symm

private theorem sum_oa_inv {k m : ℕ} (assign : Fin m → Fin k) (i : Fin k) (g : Fin m → ℕ) :
    ((((oaEquiv k m).symm assign).rows i).map g).sum =
      ∑ l ∈ Finset.univ.filter (assign · = i), g l := by
  simpa using (sum_filter_oa ((oaEquiv k m).symm assign) i g).symm

private def oaPredAssignEquiv {T : Type*} {k m : ℕ} (rows : T → Fin k → List (Fin m))
    (row_strict : ∀ t i, (rows t i).Pairwise (· < ·))
    (labels_perm : ∀ t, (List.ofFn (rows t)).flatten.Perm (List.finRange m))
    (P : Fin k → Fin m → Prop) (w : Fin k → Fin m → ℕ) (d : Fin k → ℕ)
    (row_pred : ∀ t i, ∀ l ∈ rows t i, P i l) (row_sum : ∀ t i, ((rows t i).map (w i)).sum = d i)
    (mk : ∀ r : Fin k → List (Fin m), (∀ i, (r i).Pairwise (· < ·)) →
      (∀ i, ∀ l ∈ r i, P i l) → (∀ i, ((r i).map (w i)).sum = d i) →
      (List.ofFn r).flatten.Perm (List.finRange m) → T)
    (h_left : ∀ t, mk (rows t) (row_strict t) (row_pred t) (row_sum t) (labels_perm t) = t)
    (h_rows : ∀ r hs hp hsum hperm, rows (mk r hs hp hsum hperm) = r) :
    T ≃ { assign : Fin m → Fin k //
      (∀ l, P (assign l) l) ∧ (∀ i, (∑ l ∈ Finset.univ.filter (assign · = i), w i l) = d i) } where
  toFun t := let oa : OrderedAssignment k m := ⟨rows t, row_strict t, labels_perm t⟩
    ⟨oaEquiv k m oa, fun l ↦ row_pred t _ l (oaRowOf_spec oa l),
      fun i ↦ (sum_filter_oa oa i (w i)).trans (row_sum t i)⟩
  invFun a :=
    let oa := (oaEquiv k m).symm a.1
    mk oa.rows oa.row_strict (fun i l hl ↦ by
      dsimp [oa, oaEquiv, oaOfFun] at hl
      exact (decide_eq_true_eq.mp (List.mem_filter.mp hl).2) ▸ a.2.1 l)
      (fun i ↦ (sum_oa_inv a.1 i (w i)).trans (a.2.2 i)) oa.labels_perm
  left_inv t := by simp only [oa_left_inv_rows]; exact h_left t
  right_inv a := Subtype.ext <|
    (congrArg (oaEquiv k m) (by ext1; exact h_rows _ _ _ _ _)).trans ((oaEquiv k m).right_inv a.1)

private def rowListEquiv {β γ : Type*} (d : ℕ) (w : β → ℕ) (hw : ∀ b, 0 < w b)
    (enc : ∀ b : β, w b ≤ d → γ) (dec : γ → β)
    (hdec_enc : ∀ b h, dec (enc b h) = b) (henc_dec : ∀ c h, enc (dec c) h = c)
    (P : List β → Prop) (hP : ∀ l, P l → (l.map w).sum = d) : { l : List β // P l } ≃
      { p : Σ k : Fin (d + 1), Fin k.1 → γ // P (List.ofFn (dec ∘ p.2)) } where
  toFun x := have hsum : (x.1.map w).sum = d := hP x.1 x.2
    have hlen : x.1.length < d + 1 := Nat.lt_succ_of_le <|
      (show ∀ l : List β, l.length ≤ (l.map w).sum from fun l ↦ by
        induction l with | nil => simp | cons a as ih => simp; have := hw a; omega)
        x.1 |>.trans_eq hsum
    have hbound : ∀ i : Fin x.1.length, w x.1[i.1] ≤ d := fun i ↦
      (List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt))).trans_eq hsum
    ⟨⟨⟨x.1.length, hlen⟩, fun i ↦ enc x.1[i.1] (hbound i)⟩, by
      dsimp only; rw [show List.ofFn (dec ∘ fun i : Fin x.1.length ↦ enc x.1[i.1] (hbound i)) =
        x.1 from List.ext_getElem (by simp) fun i hi _ ↦ by simp [hdec_enc]]; exact x.2⟩
  invFun p := ⟨List.ofFn (dec ∘ p.1.2), p.2⟩
  left_inv x := Subtype.ext <| List.ext_getElem (by simp) fun i hi _ ↦ by simp [hdec_enc]
  right_inv p := Subtype.ext <| Sigma.ext (Fin.ext (by simp)) (by
    refine Function.hfunext (by simp) fun i j hij ↦ heq_of_eq ?_
    have hk : (⟨i.1, i.2.trans_eq (by simp)⟩ : Fin p.1.1) = ⟨j.1, j.2.trans_eq (by simp)⟩ :=
      Fin.ext (by simpa using (Fin.heq_ext_iff (by simp)).mp hij)
    simpa [List.getElem_ofFn, henc_dec] using congrArg p.1.2 hk)

private def rowTabloidEquiv {T ι β γ : Type*} (toRows : T → (i : ι) → List β)
    (P : ι → List β → Prop) (Q : ((i : ι) → List β) → Prop)
    (mk : ∀ r : (i : ι) → List β, (∀ i, P i (r i)) → Q r → T)
    (h_to : ∀ t, (∀ i, P i (toRows t i)) ∧ Q (toRows t))
    (h_mk : ∀ r₁ r₂ hp₁ hp₂ hq₁ hq₂, r₁ = r₂ → mk r₁ hp₁ hq₁ = mk r₂ hp₂ hq₂)
    (h_left : ∀ t, mk (toRows t) (h_to t).1 (h_to t).2 = t)
    (h_right : ∀ r hp hq, toRows (mk r hp hq) = r) (d : ι → ℕ) (w : β → ℕ) (hw : ∀ b, 0 < w b)
    (enc : ∀ i (b : β), w b ≤ d i → γ) (dec : γ → β)
    (hdec_enc : ∀ i b h, dec (enc i b h) = b) (henc_dec : ∀ i c h, enc i (dec c) h = c)
    (hP : ∀ i l, P i l → (l.map w).sum = d i) :
    T ≃ { f : (i : ι) → { p : Σ k : Fin (d i + 1), Fin k.1 → γ // P i (List.ofFn (dec ∘ p.2)) } //
      Q (fun i ↦ List.ofFn (dec ∘ (f i).1.2)) } :=
  let eRow (i : ι) := rowListEquiv (d i) w hw (enc i) dec (hdec_enc i) (henc_dec i) (P i) (hP i)
  { toFun t := ⟨fun i ↦ eRow i ⟨toRows t i, (h_to t).1 i⟩, by
      dsimp only
      rw [show (fun i ↦ List.ofFn (dec ∘ (eRow i ⟨toRows t i, (h_to t).1 i⟩).1.2)) = toRows t from
        funext fun i ↦ congrArg Subtype.val ((eRow i).left_inv ⟨toRows t i, (h_to t).1 i⟩)]
      exact (h_to t).2⟩
    invFun f := mk (fun i ↦ ((eRow i).symm (f.1 i)).1) (fun i ↦ ((eRow i).symm (f.1 i)).2) f.2
    left_inv t := by dsimp only; exact (h_mk _ _ _ _ _ _ (funext fun i ↦
      congrArg Subtype.val ((eRow i).left_inv ⟨toRows t i, (h_to t).1 i⟩))).trans (h_left t)
    right_inv f := Subtype.ext <| funext fun i ↦ by
      dsimp only; have hq : toRows (mk (fun j ↦ ((eRow j).symm (f.1 j)).1)
          (fun j ↦ ((eRow j).symm (f.1 j)).2) f.2) i = ((eRow i).symm (f.1 i)).1 :=
        congrFun (h_right _ _ _) i
      rw [show (⟨toRows _ i, (h_to (mk _ _ _)).1 i⟩ : { l // P i l }) = (eRow i).symm (f.1 i) from
        Subtype.ext hq]; exact (eRow i).right_inv (f.1 i) }

/-! ### 1. Classical Brick Tabloids and Partition Row Lists -/

/-- The weakly decreasing list of positive parts of `lam : Nat.Partition n`. -/
def partitionRows {n : ℕ} (lam : Nat.Partition n) : List ℕ := lam.parts.sort (· ≥ ·)

/-- Converting `partitionRows lam` to a multiset recovers `lam.parts`. -/
@[simp] theorem partitionRows_parts {n : ℕ} (lam : Nat.Partition n) :
    (partitionRows lam : Multiset ℕ) = lam.parts := Multiset.sort_eq lam.parts (· ≥ ·)

/-- `partitionRows lam` is weakly decreasing. -/
theorem partitionRows_sorted {n : ℕ} (lam : Nat.Partition n) :
    (partitionRows lam).Pairwise (· ≥ ·) := Multiset.pairwise_sort lam.parts (· ≥ ·)

/-- Every entry of `partitionRows lam` is strictly positive. -/
theorem partitionRows_pos {n : ℕ} (lam : Nat.Partition n) {d : ℕ} (hd : d ∈ partitionRows lam) :
    0 < d := lam.parts_pos (partitionRows_parts lam ▸ Multiset.mem_coe.mpr hd)

/-- The sum of `partitionRows lam` is `n`. -/
@[simp] theorem partitionRows_sum {n : ℕ} (lam : Nat.Partition n) :
    (partitionRows lam).sum = n := by rw [← Multiset.sum_coe, partitionRows_parts, lam.parts_sum]

/-- The length of `partitionRows lam` equals the number of parts of `lam`. -/
@[simp] theorem partitionRows_length {n : ℕ} (lam : Nat.Partition n) :
    (partitionRows lam).length = lam.parts.card := by rw [← Multiset.coe_card, partitionRows_parts]

/-- For every `τ : PolyType n` and multiplicity `r`, `partitionRows (τ.layerPartition r)` equals
`(τ.toPolyComp.layer r).blocks`. -/
theorem partitionRows_layerPartition {n : ℕ} (τ : PolyType n) (r : ℕ+) :
    partitionRows (τ.layerPartition r) = (τ.toPolyComp.layer r).blocks := by
  have h2 : (τ.toPolyComp.layer r).blocks.Pairwise (· ≥ ·) := by
    rw [PolyComp.layer_blocks, PolyComp.layerList_def, List.pairwise_map]
    have hflt := List.pairwise_iff_getElem.mp (τ.sorted.filter (·.mult == r))
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hmi : (τ.toPolyComp.blocks.filter (·.mult == r))[i].mult = r := by
      simpa using (List.mem_filter.mp (List.getElem_mem hi)).2
    have hmj : (τ.toPolyComp.blocks.filter (·.mult == r))[j].mult = r := by
      simpa using (List.mem_filter.mp (List.getElem_mem hj)).2
    rcases hflt i j hi hj hij with hlt | ⟨_, hdeg⟩
    exacts [absurd (hmi ▸ hmj ▸ hlt) (lt_irrefl _), hdeg]
  have hperm : (partitionRows (τ.layerPartition r)).Perm (τ.toPolyComp.layer r).blocks := by
    rw [← Multiset.coe_eq_coe, partitionRows_parts, PolyType.layerPartition_def,
      Nat.Partition.ofComposition_parts]
  exact hperm.eq_of_pairwise' (partitionRows_sorted _) h2

/-- A brick tabloid of shape `lam` and content `mu` tiles each row of `lam` by bricks whose
multiset of lengths equals `mu.parts`. -/
@[ext]
structure BrickTabloid {n : ℕ} (lam mu : Nat.Partition n) where
  /-- Composition of bricks tiling each row of `lam`. -/
  rows : (i : Fin (partitionRows lam).length) → Composition (partitionRows lam)[i]
  /-- Multiset of all brick lengths across all rows equals `mu.parts`. -/
  content_eq : (∑ i : Fin (partitionRows lam).length, ((rows i).blocks : Multiset ℕ)) = mu.parts
  deriving DecidableEq

namespace BrickTabloid

/-- Equivalence realizing `BrickTabloid lam mu` as a subtype of finite row tilings. -/
def equivSubtype {n : ℕ} (lam mu : Nat.Partition n) :
    BrickTabloid lam mu ≃ { rows : (i : Fin (partitionRows lam).length) →
      Composition (partitionRows lam)[i] // (∑ i, ((rows i).blocks : Multiset ℕ)) = mu.parts } :=
  ⟨fun T ↦ ⟨T.rows, T.content_eq⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintype {n : ℕ} (lam mu : Nat.Partition n) : Fintype (BrickTabloid lam mu) :=
  Fintype.ofEquiv _ (equivSubtype lam mu).symm

/-- Every row composition of a `BrickTabloid` has nonempty `blocks`. -/
theorem row_blocks_ne_nil {n : ℕ} {lam mu : Nat.Partition n} (T : BrickTabloid lam mu)
    (i : Fin (partitionRows lam).length) : (T.rows i).blocks ≠ [] :=
  (Composition.blocks_eq_nil (T.rows i)).not.mpr
    (partitionRows_pos lam (List.getElem_mem i.isLt)).ne'

/-- Weight `L(T)`: product of the lengths of the rightmost bricks in all rows of `T`. -/
def lastProd {n : ℕ} {lam mu : Nat.Partition n} (T : BrickTabloid lam mu) : ℕ :=
  ∏ i : Fin (partitionRows lam).length, (T.rows i).blocks.getLast (T.row_blocks_ne_nil i)

/-- `L(T)` is strictly positive. -/
@[simp] theorem lastProd_pos {n : ℕ} {lam mu : Nat.Partition n} (T : BrickTabloid lam mu) :
    0 < T.lastProd :=
  Finset.prod_pos fun i _ ↦ (T.rows i).blocks_pos (List.getLast_mem (T.row_blocks_ne_nil i))

end BrickTabloid

/-- An ordered brick tabloid of shape `lam` and content `mu` tiles each row of `lam` using
distinct labels `Fin (partitionRows mu).length` increasing left-to-right in each row. -/
@[ext]
structure OrderedBrickTabloid {n : ℕ} (lam mu : Nat.Partition n) where
  /-- Strictly increasing list of brick labels in each row of `lam`. -/
  rows : (i : Fin (partitionRows lam).length) → List (Fin (partitionRows mu).length)
  /-- Labels strictly increase left-to-right in each row. -/
  row_strict : ∀ i, (rows i).Pairwise (· < ·)
  /-- Brick lengths in row `i` sum to `(partitionRows lam)[i]`. -/
  row_sum : ∀ i, ((rows i).map fun l ↦ (partitionRows mu)[l]).sum = (partitionRows lam)[i]
  /-- Every brick label appears once across all rows. -/
  labels_perm : (List.ofFn rows).flatten.Perm (List.finRange (partitionRows mu).length)
  deriving DecidableEq

namespace OrderedBrickTabloid

/-- Equivalence between `OrderedBrickTabloid lam mu` and row-assignment maps. -/
def assignEquiv {n : ℕ} (lam mu : Nat.Partition n) : OrderedBrickTabloid lam mu ≃
      { assign : Fin (partitionRows mu).length → Fin (partitionRows lam).length //
        ∀ i, (∑ l ∈ Finset.univ.filter (assign · = i), (partitionRows mu)[l]) =
          (partitionRows lam)[i] } :=
  (oaPredAssignEquiv rows row_strict labels_perm (fun _ _ ↦ True)
    (fun _ l ↦ (partitionRows mu)[l]) (fun i ↦ (partitionRows lam)[i])
    (fun _ _ _ _ ↦ trivial) row_sum (fun r hs _ hsum hp ↦ ⟨r, hs, hsum, hp⟩)
    (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)).trans
    ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun x ↦ ⟨x.1, fun _ ↦ trivial, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintype {n : ℕ} (lam mu : Nat.Partition n) : Fintype (OrderedBrickTabloid lam mu) :=
  Fintype.ofEquiv _ (assignEquiv lam mu).symm

/-- Forget the labels of an `OrderedBrickTabloid` to obtain a `BrickTabloid`. -/
def toBrickTabloid {n : ℕ} {lam mu : Nat.Partition n} (T : OrderedBrickTabloid lam mu) :
    BrickTabloid lam mu where
  rows i :=
    { blocks := (T.rows i).map fun l : Fin (partitionRows mu).length ↦ (partitionRows mu)[l]
      blocks_pos := fun {d} hx ↦ by
        rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
        exact partitionRows_pos mu (List.getElem_mem l.isLt)
      blocks_sum := T.row_sum i }
  content_eq := by
    rw [sum_fin_val_eq_bind, fin_univ_val_eq_finRange, Multiset.coe_bind]
    have hflat : (List.finRange (partitionRows lam).length).flatMap
        (fun i ↦ (T.rows i).map fun l ↦ (partitionRows mu)[l]) =
        ((List.ofFn T.rows).flatten).map fun l ↦ (partitionRows mu)[l] := by
      rw [List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]; rfl
    rw [hflat, Multiset.coe_eq_coe.mpr (T.labels_perm.map _), finRange_map_getElem,
      partitionRows_parts]

end OrderedBrickTabloid

/-! ### 2. Simple and Ordered Simple Polybrick Tabloids -/

/-- The `PolyComp n` obtained by tiling each block `i` of `σ` by `f i : Composition d_i`. -/
def simpleRowPolyComp {n : ℕ} (σ : PolyType n)
    (f : (i : Fin σ.toPolyComp.blocks.length) → Composition (σ.toPolyComp.blocks[i].deg : ℕ)) :
    PolyComp n where
  blocks := (List.ofFn fun i ↦
    ((PolyComp.ofComposition (f i)).adams σ.toPolyComp.blocks[i].mult).blocks).flatten
  mult_sorted := by
    rw [List.map_flatten, List.pairwise_flatten]; refine ⟨fun l hl ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩; rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
      exact ((PolyComp.ofComposition (f i)).adams σ.toPolyComp.blocks[i].mult).mult_sorted
    · rw [List.pairwise_map, List.pairwise_ofFn]; intro i j hij a ha b hb
      rcases List.mem_map.mp ha with ⟨ba, hba, rfl⟩; rcases List.mem_map.mp hb with ⟨bb, hbb, rfl⟩
      simp only [PolyComp.adams_blocks, List.mem_map] at hba hbb
      rcases hba with ⟨ba', hba', rfl⟩; rcases hbb with ⟨bb', hbb', rfl⟩
      simpa [PolyComp.ofComposition_isSquarefree (f i) ba' hba',
        PolyComp.ofComposition_isSquarefree (f j) bb' hbb'] using PolyBlock.mult_le_of_le
        (List.pairwise_iff_getElem.mp σ.sorted i.1 j.1 i.isLt j.isLt hij)
  sum_size := by
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn]
    have hof : (List.ofFn ((List.sum ∘ List.map PolyBlock.size) ∘ fun i ↦
        ((PolyComp.ofComposition (f i)).adams σ.toPolyComp.blocks[i].mult).blocks)) =
        σ.toPolyComp.blocks.map PolyBlock.size := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < σ.toPolyComp.blocks.length := by simpa using hi
      simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
      rw [((PolyComp.ofComposition (f ⟨i, hi'⟩)).adams _).sum_size, PolyBlock.size_def,
        mul_comm]; rfl
    rw [hof, σ.toPolyComp.sum_size]

/-- Multiset of blocks in `simpleRowPolyComp σ f` as a sum over rows of `σ`. -/
theorem simpleRowPolyComp_blocks_coe {n : ℕ} (σ : PolyType n)
    (f : (i : Fin σ.toPolyComp.blocks.length) → Composition (σ.toPolyComp.blocks[i].deg : ℕ)) :
    ((simpleRowPolyComp σ f).blocks : Multiset PolyBlock) = ∑ i : Fin σ.toPolyComp.blocks.length,
        (((PolyComp.ofComposition (f i)).adams σ.toPolyComp.blocks[i].mult).blocks :
          Multiset PolyBlock) := by
  rw [sum_fin_val_eq_bind, fin_univ_val_eq_finRange, Multiset.coe_bind]
  dsimp only [simpleRowPolyComp]
  rw [List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]; rfl

/-- A simple polybrick tabloid (`pt^{simp}`) of shape `σ` and content `τ`. -/
@[ext]
structure SimplePolybrick {n : ℕ} (σ τ : PolyType n) where
  /-- Tiling of each row `i` of `σ`. -/
  rowTilings : (i : Fin σ.toPolyComp.blocks.length) → Composition (σ.toPolyComp.blocks[i].deg : ℕ)
  /-- Multiset of all brick blocks across all rows equals `τ.toPolyComp.blocks`. -/
  content_eq : (∑ i : Fin σ.toPolyComp.blocks.length,
    (((PolyComp.ofComposition (rowTilings i)).adams σ.toPolyComp.blocks[i].mult).blocks :
      Multiset PolyBlock)) = (τ.toPolyComp.blocks : Multiset PolyBlock)
  deriving DecidableEq

namespace SimplePolybrick

/-- Row-composition bijection identifying `SimplePolybrick σ τ` with row tilings whose sorted
content equals `τ`. -/
def rowCompEquiv {n : ℕ} (σ τ : PolyType n) : SimplePolybrick σ τ ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) → Composition (σ.toPolyComp.blocks[i].deg : ℕ) //
        psort (simpleRowPolyComp σ f) = τ } where
  toFun T := ⟨T.rowTilings, PolyType.blocks_eq_of_perm ((psort_perm _).trans
    (Multiset.coe_eq_coe.mp ((simpleRowPolyComp_blocks_coe σ T.rowTilings).trans T.content_eq)))⟩
  invFun f := ⟨f.1, by
    rw [← simpleRowPolyComp_blocks_coe, Multiset.coe_eq_coe]
    exact (psort_perm _).symm.trans
      ((congrArg (fun t : PolyType n ↦ t.toPolyComp.blocks) f.2) ▸ List.Perm.refl _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype {n : ℕ} (σ τ : PolyType n) : Fintype (SimplePolybrick σ τ) :=
  Fintype.ofEquiv _ (rowCompEquiv σ τ).symm

/-- Every `SimplePolybrick σ τ` forces `σ` and `τ` to have matching layer sums. -/
theorem layerSum_eq {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) (r : ℕ+) :
    σ.toPolyComp.layerSum r = τ.toPolyComp.layerSum r := by
  have h1 : σ.toPolyComp.layerSum r = ∑ i : Fin σ.toPolyComp.blocks.length,
      if σ.toPolyComp.blocks[i].mult = r then (σ.toPolyComp.blocks[i].deg : ℕ) else 0 := by
    have hlist : ∀ l : List (Fin σ.toPolyComp.blocks.length),
        (((l.map fun i ↦ σ.toPolyComp.blocks[i]).filter (·.mult == r)).map
          (fun b ↦ (b.deg : ℕ))).sum = (l.map fun i ↦
            if σ.toPolyComp.blocks[i].mult = r then (σ.toPolyComp.blocks[i].deg : ℕ) else 0).sum :=
      fun l ↦ by induction l with
        | nil => simp
        | cons i is ih =>
          simp only [List.map_cons, List.filter_cons, beq_iff_eq]; split_ifs with h
          · simp only [List.map_cons, List.sum_cons]; exact congrArg (_ + ·) ih
          · simp only [List.sum_cons, zero_add]; exact ih
    conv_lhs =>
      rw [PolyComp.layerSum_def, PolyComp.layerList_def,
        ← finRange_map_getElem σ.toPolyComp.blocks]
    rw [hlist, ← List.ofFn_eq_map, List.sum_ofFn]
  have h2 : τ.toPolyComp.layerSum r = ∑ i : Fin σ.toPolyComp.blocks.length,
      if σ.toPolyComp.blocks[i].mult = r then (T.rowTilings i).blocks.sum else 0 := by
    have hfilter : ((τ.toPolyComp.blocks.filter (·.mult == r)).map (fun b ↦ (b.deg : ℕ))).sum =
        (((τ.toPolyComp.blocks : Multiset PolyBlock).filter (·.mult = r)).map
          (fun b ↦ (b.deg : ℕ))).sum := by
      rw [Multiset.filter_coe, Multiset.map_coe, Multiset.sum_coe]; congr 2
    rw [PolyComp.layerSum_def, PolyComp.layerList_def, hfilter, ← T.content_eq,
      sum_fin_val_eq_bind, Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind,
      Finset.sum_eq_multiset_sum]
    congr 1; apply Multiset.map_congr rfl; intro i _
    rw [ofComposition_adams_blocks, Multiset.filter_coe]
    by_cases hir : σ.toPolyComp.blocks[i].mult = r
    · simp only [hir, ↓reduceIte]
      rw [List.filter_eq_self.mpr fun _ hb ↦ by rcases List.mem_pmap.mp hb with ⟨_, _, rfl⟩; simp]
      simp [Multiset.map_coe, Multiset.sum_coe, List.map_pmap, List.pmap_eq_map]
    · simp only [hir, ↓reduceIte]
      rw [List.filter_eq_nil_iff.mpr fun _ hb ↦ by
        rcases List.mem_pmap.mp hb with ⟨_, _, rfl⟩; simpa using hir]
      simp
  rw [h1, h2]; exact Finset.sum_congr rfl fun i _ ↦ by
    split_ifs <;> [exact (T.rowTilings i).blocks_sum.symm; rfl]

/-- Every row composition of a `SimplePolybrick` has nonempty `blocks`. -/
theorem row_blocks_ne_nil {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) : (T.rowTilings i).blocks ≠ [] :=
  (Composition.blocks_eq_nil (T.rowTilings i)).not.mpr σ.toPolyComp.blocks[i].deg.ne_zero

/-- Weight `L(T)`: product of the lengths of the rightmost bricks across all rows of `T`. -/
def lastProd {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) : ℕ :=
  ∏ i : Fin σ.toPolyComp.blocks.length, (T.rowTilings i).blocks.getLast (T.row_blocks_ne_nil i)

/-- `L(T)` is strictly positive. -/
@[simp] theorem lastProd_pos {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) :
    0 < T.lastProd :=
  Finset.prod_pos fun i _ ↦ (T.rowTilings i).blocks_pos (List.getLast_mem (T.row_blocks_ne_nil i))

/-- `L(T)` equals `∏ i, (PolyComp.ofComposition (T.rowTilings i)).lastSize`. -/
theorem lastProd_eq_prod_lastSize {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) :
    T.lastProd = ∏ i : Fin σ.toPolyComp.blocks.length,
      (PolyComp.ofComposition (T.rowTilings i)).lastSize := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PolyComp.lastSize_eq_getLast (PolyComp.ofComposition (T.rowTilings i))
    (PolyComp.blocks_nonempty_of_pos σ.toPolyComp.blocks[i].deg.pos _)]
  simp only [List.getLast_eq_getElem, PolyComp.ofComposition_blocks, List.length_pmap,
    List.getElem_pmap, PolyBlock.size_def, PNat.val_ofNat, mul_one]; rfl

/-- Total number of bricks in `SimplePolybrick σ τ` equals `τ.toPolyComp.length`. -/
theorem sum_row_length_eq {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) :
    (∑ i : Fin σ.toPolyComp.blocks.length, (T.rowTilings i).length) = τ.toPolyComp.length := by
  have h := congrArg Multiset.card T.content_eq
  rw [sum_fin_val_eq_bind, Multiset.card_bind, Multiset.coe_card,
    ← Finset.sum_eq_multiset_sum] at h
  simp only [Composition.length, PolyComp.length_def, ← h]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PolyComp.ofComposition_blocks]

/-- Underlying row tilings extracted by `SimplePolybrick.rowCompEquiv`. -/
@[simp] theorem rowCompEquiv_apply_val {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) :
    (rowCompEquiv σ τ T).1 = T.rowTilings := by rfl

/-- Sum of `(T.rowTilings i).length - 1` across all rows equals `τ.length - σ.length`. -/
theorem sum_row_length_sub_one {n : ℕ} {σ τ : PolyType n} (T : SimplePolybrick σ τ) :
    (∑ i : Fin σ.toPolyComp.blocks.length, ((T.rowTilings i).length - 1)) =
      τ.toPolyComp.length - σ.toPolyComp.length := by
  have hpos : ∀ i : Fin σ.toPolyComp.blocks.length, 1 ≤ (T.rowTilings i).length := fun i ↦
    Nat.pos_of_ne_zero (by simp [Composition.length, T.row_blocks_ne_nil i])
  have h1 : (∑ _i : Fin σ.toPolyComp.blocks.length, 1) = σ.toPolyComp.length := by
    simp [PolyComp.length_def]
  have hadd : (∑ i : Fin σ.toPolyComp.blocks.length, ((T.rowTilings i).length - 1)) +
      σ.toPolyComp.length = τ.toPolyComp.length := by
    rw [← h1, ← Finset.sum_add_distrib, ← T.sum_row_length_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
  omega

end SimplePolybrick

/-- An ordered simple polybrick tabloid (`pt^{osimp}`) of shape `σ` and content `τ`. -/
@[ext]
structure OrderedSimplePolybrick {n : ℕ} (σ τ : PolyType n) where
  /-- Strictly increasing list of brick labels from `τ` in row `i` of `σ`. -/
  rows : (i : Fin σ.toPolyComp.blocks.length) → List (Fin τ.toPolyComp.blocks.length)
  /-- Labels strictly increase left-to-right in each row. -/
  row_strict : ∀ i, (rows i).Pairwise (· < ·)
  /-- Every brick in row `i` has the same multiplicity as row `i` of `σ`. -/
  row_mult : ∀ i, ∀ l ∈ rows i, τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult
  /-- Brick degrees in row `i` sum to `σ.blocks[i].deg`. -/
  row_sum : ∀ i, ((rows i).map fun l ↦ (τ.toPolyComp.blocks[l].deg : ℕ)).sum =
    (σ.toPolyComp.blocks[i].deg : ℕ)
  /-- Every brick label of `τ` appears once across all rows. -/
  labels_perm : (List.ofFn rows).flatten.Perm (List.finRange τ.toPolyComp.blocks.length)
  deriving DecidableEq

namespace OrderedSimplePolybrick

/-- Equivalence between `OrderedSimplePolybrick σ τ` and label assignments. -/
def assignEquiv {n : ℕ} (σ τ : PolyType n) : OrderedSimplePolybrick σ τ ≃
      { assign : Fin τ.toPolyComp.blocks.length → Fin σ.toPolyComp.blocks.length //
        (∀ l, τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[assign l].mult) ∧
        (∀ i, (∑ l ∈ Finset.univ.filter (assign · = i), (τ.toPolyComp.blocks[l].deg : ℕ)) =
          (σ.toPolyComp.blocks[i].deg : ℕ)) } := oaPredAssignEquiv rows row_strict labels_perm
    (fun i l ↦ τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult)
    (fun _ l ↦ (τ.toPolyComp.blocks[l].deg : ℕ)) (fun i ↦ (σ.toPolyComp.blocks[i].deg : ℕ))
    row_mult row_sum (fun r hs hm hsum hp ↦ ⟨r, hs, hm, hsum, hp⟩)
    (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)

instance instFintype {n : ℕ} (σ τ : PolyType n) : Fintype (OrderedSimplePolybrick σ τ) :=
  Fintype.ofEquiv _ (assignEquiv σ τ).symm

/-- The partition of `σ.blocks[i].deg` formed by the brick degrees in row `i`. -/
def rowPartition {n : ℕ} {σ τ : PolyType n} (T : OrderedSimplePolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) : Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ) :=
  Nat.Partition.ofComposition (σ.toPolyComp.blocks[i].deg : ℕ)
    { blocks := (T.rows i).map fun l : Fin τ.toPolyComp.blocks.length ↦
        (τ.toPolyComp.blocks[l].deg : ℕ)
      blocks_pos := fun {d} hx ↦ by
        rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact τ.toPolyComp.blocks[l].deg.pos
      blocks_sum := T.row_sum i }

/-- Multiset of parts of `T.rowPartition i`. -/
@[simp] theorem rowPartition_parts {n : ℕ} {σ τ : PolyType n} (T : OrderedSimplePolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) :
    (T.rowPartition i).parts =
      ((T.rows i).map fun l : Fin τ.toPolyComp.blocks.length ↦
        (τ.toPolyComp.blocks[l].deg : ℕ)) := by rfl

/-- Multiset of labels assigned to row `i` under `assignEquiv`. -/
theorem filter_assignEquiv_val {n : ℕ} {σ τ : PolyType n} (T : OrderedSimplePolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) :
    (Finset.univ.filter ((assignEquiv σ τ T).1 · = i)).val =
      (T.rows i : Multiset (Fin τ.toPolyComp.blocks.length)) :=
  oa_filter_val ⟨T.rows, T.row_strict, T.labels_perm⟩ i

end OrderedSimplePolybrick

/-- Multiset of `PolyBlock`s obtained by scaling each row partition `μ i` by the multiplicity
of row `i` of `σ`. -/
def rowPartitionsBlocks {n : ℕ} (σ : PolyType n)
    (μ : (i : Fin σ.toPolyComp.blocks.length) → Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ)) :
    Multiset PolyBlock := ∑ i : Fin σ.toPolyComp.blocks.length,
    (μ i).parts.pmap (fun d hd ↦ (⟨⟨d, hd⟩, σ.toPolyComp.blocks[i].mult⟩ : PolyBlock))
      fun _ hd ↦ (μ i).parts_pos hd

/-- Defining formula for `rowPartitionsBlocks`. -/
theorem rowPartitionsBlocks_def {n : ℕ} (σ : PolyType n)
    (μ : (i : Fin σ.toPolyComp.blocks.length) → Nat.Partition (σ.toPolyComp.blocks[i].deg : ℕ)) :
    rowPartitionsBlocks σ μ = ∑ i : Fin σ.toPolyComp.blocks.length,
      (μ i).parts.pmap (fun d hd ↦ (⟨⟨d, hd⟩, σ.toPolyComp.blocks[i].mult⟩ : PolyBlock))
        fun _ hd ↦ (μ i).parts_pos hd := by rfl

/-- The row partitions of an `OrderedSimplePolybrick σ τ` assemble into `τ.toPolyComp.blocks`. -/
theorem OrderedSimplePolybrick.rowPartitionsBlocks_rowPartition {n : ℕ} {σ τ : PolyType n}
    (T : OrderedSimplePolybrick σ τ) :
    rowPartitionsBlocks σ T.rowPartition = (τ.toPolyComp.blocks : Multiset PolyBlock) := by
  rw [rowPartitionsBlocks, sum_fin_val_eq_bind, fin_univ_val_eq_finRange]
  have hrow : ∀ i : Fin σ.toPolyComp.blocks.length, (T.rowPartition i).parts.pmap
        (fun d hd ↦ (⟨⟨d, hd⟩, σ.toPolyComp.blocks[i].mult⟩ : PolyBlock))
        (fun _ hd ↦ (T.rowPartition i).parts_pos hd) =
        ((T.rows i).map (fun l ↦ τ.toPolyComp.blocks[l]) : Multiset PolyBlock) := by
    intro i
    have haux : ∀ (s : Multiset ℕ) (hs : ∀ d ∈ s, 0 < d),
        s = ↑((T.rows i).map fun l ↦ (τ.toPolyComp.blocks[l].deg : ℕ)) →
        s.pmap (fun d hd ↦ (⟨⟨d, hd⟩, σ.toPolyComp.blocks[i].mult⟩ : PolyBlock)) hs =
          ((T.rows i).map fun l ↦ τ.toPolyComp.blocks[l]) := by
      rintro _ hs rfl
      refine (Multiset.coe_pmap (fun d hd ↦ (⟨⟨d, hd⟩, σ.toPolyComp.blocks[i].mult⟩ : PolyBlock))
        _ (fun d hd ↦ hs d (Multiset.mem_coe.mpr hd))).trans (congrArg _ ?_)
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simp only [List.getElem_pmap, List.getElem_map]
      exact PolyBlock.ext rfl (T.row_mult i _ (List.getElem_mem (by simpa using hj))).symm
    exact haux _ _ (Nat.Partition.ofComposition_parts _ _)
  simp_rw [hrow]; rw [Multiset.coe_bind]
  have hflat : (List.finRange σ.toPolyComp.blocks.length).flatMap
      (fun i ↦ (T.rows i).map (fun l ↦ τ.toPolyComp.blocks[l])) =
      ((List.ofFn T.rows).flatten).map (fun l ↦ τ.toPolyComp.blocks[l]) := by
    rw [List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]; rfl
  rw [hflat, Multiset.coe_eq_coe.mpr (T.labels_perm.map _), finRange_map_getElem]

/-! ### 3. Double and Ordered Double Polybrick Tabloids -/

/-- A brick (`isDouble = false`, width `deg`) or doublebrick (`isDouble = true`, width `2 * deg`).
-/
@[ext]
structure DoubleBrick where
  /-- Degree parameter `d` (contributes `d^r` if ordinary or `d^{2r}` if double). -/
  deg : ℕ+
  /-- `false` for ordinary brick of width `d`, `true` for doublebrick of width `2d`. -/
  isDouble : Bool
  deriving DecidableEq

namespace DoubleBrick

/-- Physical width of a `DoubleBrick`: `deg` for ordinary bricks, `2 * deg` for doublebricks. -/
def width (b : DoubleBrick) : ℕ := if b.isDouble then 2 * (b.deg : ℕ) else (b.deg : ℕ)

/-- Defining equation for `DoubleBrick.width`. -/
theorem width_def (b : DoubleBrick) :
    b.width = if b.isDouble then 2 * (b.deg : ℕ) else (b.deg : ℕ) := by rfl

/-- Physical width is strictly positive. -/
@[simp] theorem width_pos (b : DoubleBrick) : 0 < b.width := by
  dsimp only [width]; split_ifs <;> [exact Nat.mul_pos (by decide) b.deg.pos; exact b.deg.pos]

/-- Block contributed to `τ` when placed in tensor factor `r`: `d^r` or `d^{2r}`. -/
def toPolyBlock (r : ℕ+) (b : DoubleBrick) : PolyBlock := ⟨b.deg, if b.isDouble then 2 * r else r⟩

/-- Defining equation for `DoubleBrick.toPolyBlock`. -/
@[simp] theorem toPolyBlock_def (r : ℕ+) (b : DoubleBrick) :
    b.toPolyBlock r = ⟨b.deg, if b.isDouble then 2 * r else r⟩ := by rfl

/-- Decode a bounded pair `(d - 1, isDouble)` into a `DoubleBrick`. -/
def ofCode (n : ℕ) (c : Fin (n + 1) × Bool) : DoubleBrick := ⟨⟨c.1.1 + 1, Nat.succ_pos _⟩, c.2⟩

end DoubleBrick

/-- A double polybrick tabloid (`pt^{doub}`) of shape `σ` and content `τ`. -/
@[ext]
structure DoublePolybrick {n : ℕ} (σ τ : PolyType n) where
  /-- Sequence of bricks and doublebricks tiling each row `i` of `σ`. -/
  rows : (i : Fin σ.toPolyComp.blocks.length) → List DoubleBrick
  /-- Ordinary bricks (`false`) precede doublebricks (`true`) in every row. -/
  isDouble_sorted : ∀ i, ((rows i).map DoubleBrick.isDouble).Pairwise (· ≤ ·)
  /-- Physical widths in row `i` sum to `σ.blocks[i].deg`. -/
  row_sum : ∀ i, ((rows i).map DoubleBrick.width).sum = (σ.toPolyComp.blocks[i].deg : ℕ)
  /-- Multiset of contributed blocks equals `τ.toPolyComp.blocks`. -/
  content_eq : (∑ i : Fin σ.toPolyComp.blocks.length,
    ((rows i).map (DoubleBrick.toPolyBlock σ.toPolyComp.blocks[i].mult) : Multiset PolyBlock)) =
    (τ.toPolyComp.blocks : Multiset PolyBlock)
  deriving DecidableEq

namespace DoublePolybrick

/-- Finite row-encoding bijection for `DoublePolybrick σ τ`. -/
def codeEquiv {n : ℕ} (σ τ : PolyType n) : DoublePolybrick σ τ ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { p : Σ k : Fin ((σ.toPolyComp.blocks[i].deg : ℕ) + 1), Fin k.1 → Fin (n + 1) × Bool //
            ((List.ofFn (DoubleBrick.ofCode n ∘ p.2)).map DoubleBrick.isDouble).Pairwise (· ≤ ·) ∧
              ((List.ofFn (DoubleBrick.ofCode n ∘ p.2)).map DoubleBrick.width).sum =
                (σ.toPolyComp.blocks[i].deg : ℕ) } // (∑ i : Fin σ.toPolyComp.blocks.length,
          (((List.ofFn (DoubleBrick.ofCode n ∘ (f i).1.2)).map
            (DoubleBrick.toPolyBlock σ.toPolyComp.blocks[i].mult)) : Multiset PolyBlock)) =
          (τ.toPolyComp.blocks : Multiset PolyBlock) } := rowTabloidEquiv DoublePolybrick.rows
    (fun i l ↦ (l.map DoubleBrick.isDouble).Pairwise (· ≤ ·) ∧
      (l.map DoubleBrick.width).sum = (σ.toPolyComp.blocks[i].deg : ℕ))
    (fun r ↦ (∑ i : Fin σ.toPolyComp.blocks.length, ((r i).map
      (DoubleBrick.toPolyBlock σ.toPolyComp.blocks[i].mult) : Multiset PolyBlock)) =
      (τ.toPolyComp.blocks : Multiset PolyBlock))
    (fun r hp hq ↦ ⟨r, fun i ↦ (hp i).1, fun i ↦ (hp i).2, hq⟩)
    (fun T ↦ ⟨fun i ↦ ⟨T.isDouble_sorted i, T.row_sum i⟩, T.content_eq⟩)
    (fun _ _ _ _ _ _ h ↦ by subst h; rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun i ↦ (σ.toPolyComp.blocks[i].deg : ℕ)) DoubleBrick.width DoubleBrick.width_pos
    (fun i b hb ↦ ((⟨(b.deg : ℕ) - 1, by
        have hle := polyComp_deg_le σ.toPolyComp i; have hd : 0 < (b.deg : ℕ) := b.deg.pos
        dsimp only [DoubleBrick.width] at hb; split_ifs at hb <;> omega⟩ : Fin (n + 1)),
      b.isDouble)) (DoubleBrick.ofCode n)
    (fun _ b _ ↦ by ext <;> [exact PNat.eq (Nat.sub_add_cancel b.deg.pos); rfl])
    (fun _ c _ ↦ by ext <;> [exact Nat.add_sub_cancel c.1.1 1; rfl]) (fun _ _ h ↦ h.2)

instance instFintype {n : ℕ} (σ τ : PolyType n) : Fintype (DoublePolybrick σ τ) :=
  Fintype.ofEquiv _ (codeEquiv σ τ).symm

/-- Number `ℓ₁(T)` of ordinary bricks in `T`. -/
def ell1 {n : ℕ} {σ τ : PolyType n} (T : DoublePolybrick σ τ) : ℕ :=
  ∑ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).filter (!·.isDouble)).length

/-- Number `ℓ₂(T)` of doublebricks in `T`. -/
def ell2 {n : ℕ} {σ τ : PolyType n} (T : DoublePolybrick σ τ) : ℕ :=
  ∑ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).filter (·.isDouble)).length

/-- Total number of ordinary bricks and doublebricks equals `τ.toPolyComp.length`. -/
theorem ell1_add_ell2 {n : ℕ} {σ τ : PolyType n} (T : DoublePolybrick σ τ) :
    T.ell1 + T.ell2 = τ.toPolyComp.length := by
  have h := congrArg Multiset.card T.content_eq
  rw [sum_fin_val_eq_bind, Multiset.card_bind] at h
  simp only [Function.comp_apply, Multiset.coe_card, List.length_map,
    ← Finset.sum_eq_multiset_sum] at h
  simp only [ell1, ell2, ← Finset.sum_add_distrib, PolyComp.length_def, ← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  induction (T.rows i) with
  | nil => simp | cons b bs ih => cases hb : b.isDouble <;> simp [hb] <;> omega

/-- An `E`-double polybrick tabloid (`pt_E^{doub}`) has at most one doublebrick per row. -/
def IsEDouble {n : ℕ} {σ τ : PolyType n} (T : DoublePolybrick σ τ) : Prop :=
  ∀ i, ((T.rows i).filter (·.isDouble)).length ≤ 1

/-- An `H`-double polybrick tabloid (`pt_H^{doub}`) has at most one ordinary brick per row. -/
def IsHDouble {n : ℕ} {σ τ : PolyType n} (T : DoublePolybrick σ τ) : Prop :=
  ∀ i, ((T.rows i).filter (!·.isDouble)).length ≤ 1

/-- Defining formula for `DoublePolybrick.ell1`. -/
theorem ell1_def {n : ℕ} {σ τ : PolyType n} (T : DoublePolybrick σ τ) :
    T.ell1 = ∑ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).filter (!·.isDouble)).length :=
  by rfl

/-- Defining formula for `DoublePolybrick.ell2`. -/
theorem ell2_def {n : ℕ} {σ τ : PolyType n} (T : DoublePolybrick σ τ) :
    T.ell2 = ∑ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).filter (·.isDouble)).length :=
  by rfl

/-- Unfolding characterization of `DoublePolybrick.IsEDouble`. -/
theorem isEDouble_iff {n : ℕ} {σ τ : PolyType n} {T : DoublePolybrick σ τ} :
    T.IsEDouble ↔ ∀ i, ((T.rows i).filter (·.isDouble)).length ≤ 1 := by rfl

/-- Unfolding characterization of `DoublePolybrick.IsHDouble`. -/
theorem isHDouble_iff {n : ℕ} {σ τ : PolyType n} {T : DoublePolybrick σ τ} :
    T.IsHDouble ↔ ∀ i, ((T.rows i).filter (!·.isDouble)).length ≤ 1 := by rfl

instance instDecidablePredIsEDouble {n : ℕ} (σ τ : PolyType n) :
    DecidablePred (IsEDouble (σ := σ) (τ := τ)) :=
  fun _ ↦ decidable_of_iff' _ isEDouble_iff

instance instDecidablePredIsHDouble {n : ℕ} (σ τ : PolyType n) :
    DecidablePred (IsHDouble (σ := σ) (τ := τ)) :=
  fun _ ↦ decidable_of_iff' _ isHDouble_iff

end DoublePolybrick

/-- An ordered double polybrick tabloid (`pt^{odoub}`) of shape `σ` and content `τ`. -/
@[ext]
structure OrderedDoublePolybrick {n : ℕ} (σ τ : PolyType n) where
  /-- Strictly increasing list of brick labels from `τ` in row `i` of `σ`. -/
  rows : (i : Fin σ.toPolyComp.blocks.length) → List (Fin τ.toPolyComp.blocks.length)
  /-- Labels strictly increase left-to-right in each row. -/
  row_strict : ∀ i, (rows i).Pairwise (· < ·)
  /-- Each label `l` in row `i` is either a brick (`mult = r_i`) or a doublebrick
  (`mult = 2 * r_i`). -/
  row_mult : ∀ i, ∀ l ∈ rows i, τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult ∨
      τ.toPolyComp.blocks[l].mult = 2 * σ.toPolyComp.blocks[i].mult
  /-- Physical widths in row `i` sum to `σ.blocks[i].deg`. -/
  row_sum : ∀ i, ((rows i).map fun l ↦
    if τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult
    then (τ.toPolyComp.blocks[l].deg : ℕ)
    else 2 * (τ.toPolyComp.blocks[l].deg : ℕ)).sum = (σ.toPolyComp.blocks[i].deg : ℕ)
  /-- Every brick label of `τ` appears once across all rows. -/
  labels_perm : (List.ofFn rows).flatten.Perm (List.finRange τ.toPolyComp.blocks.length)
  deriving DecidableEq

namespace OrderedDoublePolybrick

/-- Number `ℓ₂(T)` of doublebricks in an ordered double polybrick tabloid `T`. -/
def ell2 {n : ℕ} {σ τ : PolyType n} (T : OrderedDoublePolybrick σ τ) : ℕ :=
  ∑ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).filter (fun l ↦
    decide (τ.toPolyComp.blocks[l].mult = 2 * σ.toPolyComp.blocks[i].mult))).length

/-- Equivalence between `OrderedDoublePolybrick σ τ` and valid label assignments. -/
def assignEquiv {n : ℕ} (σ τ : PolyType n) : OrderedDoublePolybrick σ τ ≃
      { assign : Fin τ.toPolyComp.blocks.length → Fin σ.toPolyComp.blocks.length //
        (∀ l, τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[assign l].mult ∨
          τ.toPolyComp.blocks[l].mult = 2 * σ.toPolyComp.blocks[assign l].mult) ∧
        (∀ i, (∑ l ∈ Finset.univ.filter (assign · = i),
          if τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult
          then (τ.toPolyComp.blocks[l].deg : ℕ)
          else 2 * (τ.toPolyComp.blocks[l].deg : ℕ)) = (σ.toPolyComp.blocks[i].deg : ℕ)) } :=
  oaPredAssignEquiv rows row_strict labels_perm
    (fun i l ↦ τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult ∨
      τ.toPolyComp.blocks[l].mult = 2 * σ.toPolyComp.blocks[i].mult)
    (fun i l ↦ if τ.toPolyComp.blocks[l].mult = σ.toPolyComp.blocks[i].mult
      then (τ.toPolyComp.blocks[l].deg : ℕ) else 2 * (τ.toPolyComp.blocks[l].deg : ℕ))
    (fun i ↦ (σ.toPolyComp.blocks[i].deg : ℕ)) row_mult row_sum
    (fun r hs hm hsum hp ↦ ⟨r, hs, hm, hsum, hp⟩) (fun _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)

instance instFintype {n : ℕ} (σ τ : PolyType n) : Fintype (OrderedDoublePolybrick σ τ) :=
  Fintype.ofEquiv _ (assignEquiv σ τ).symm

/-- Defining formula for `OrderedDoublePolybrick.ell2`. -/
theorem ell2_def {n : ℕ} {σ τ : PolyType n} (T : OrderedDoublePolybrick σ τ) :
    T.ell2 = ∑ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).filter (fun l ↦
      decide (τ.toPolyComp.blocks[l].mult = 2 * σ.toPolyComp.blocks[i].mult))).length := by rfl

/-- Multiset of labels assigned to row `i` under `OrderedDoublePolybrick.assignEquiv`. -/
theorem filter_assignEquiv_val {n : ℕ} {σ τ : PolyType n} (T : OrderedDoublePolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) :
    (Finset.univ.filter ((assignEquiv σ τ T).1 · = i)).val =
      (T.rows i : Multiset (Fin τ.toPolyComp.blocks.length)) :=
  oa_filter_val ⟨T.rows, T.row_strict, T.labels_perm⟩ i

end OrderedDoublePolybrick

/-! ### 4. Dyadic Polybrick Tabloids -/

/-- A dyadic `k`-brick of degree parameter `deg` and marking `mark = k`, of physical width
`2 ^ k * deg`. -/
@[ext]
structure DyadicBrick where
  /-- Degree parameter `d`. -/
  deg : ℕ+
  /-- Dyadic marking `k ≥ 0`. -/
  mark : ℕ
  deriving DecidableEq

namespace DyadicBrick

/-- Physical width `2 ^ mark * deg` of a `DyadicBrick`. -/
def width (b : DyadicBrick) : ℕ := 2 ^ b.mark * (b.deg : ℕ)

/-- Defining equation for `DyadicBrick.width`. -/
theorem width_def (b : DyadicBrick) : b.width = 2 ^ b.mark * (b.deg : ℕ) := by rfl

/-- Physical width is strictly positive. -/
@[simp] theorem width_pos (b : DyadicBrick) : 0 < b.width :=
  Nat.mul_pos (Nat.two_pow_pos b.mark) b.deg.pos

/-- Block `deg^{2^mark * r}` contributed to `τ` when placed in tensor factor `r`. -/
def toPolyBlock (r : ℕ+) (b : DyadicBrick) : PolyBlock :=
  ⟨b.deg, ⟨2 ^ b.mark, Nat.two_pow_pos b.mark⟩ * r⟩

/-- Defining equation for `DyadicBrick.toPolyBlock`. -/
@[simp] theorem toPolyBlock_def (r : ℕ+) (b : DyadicBrick) :
    b.toPolyBlock r = ⟨b.deg, ⟨2 ^ b.mark, Nat.two_pow_pos b.mark⟩ * r⟩ := by rfl

/-- Decode a bounded pair `(d - 1, mark)` into a `DyadicBrick`. -/
def ofCode (n : ℕ) (c : Fin (n + 1) × Fin (n + 1)) : DyadicBrick :=
  ⟨⟨c.1.1 + 1, Nat.succ_pos _⟩, c.2.1⟩

end DyadicBrick

/-- A dyadic polybrick tabloid (`pt^{dya}`) of shape `σ` and content `τ`. -/
@[ext]
structure DyadicPolybrick {n : ℕ} (σ τ : PolyType n) where
  /-- Sequence of `k`-bricks tiling each row `i` of `σ`. -/
  rows : (i : Fin σ.toPolyComp.blocks.length) → List DyadicBrick
  /-- Markings increase weakly left-to-right within every row. -/
  mark_sorted : ∀ i, ((rows i).map DyadicBrick.mark).Pairwise (· ≤ ·)
  /-- Physical widths in row `i` sum to `σ.blocks[i].deg`. -/
  row_sum : ∀ i, ((rows i).map DyadicBrick.width).sum = (σ.toPolyComp.blocks[i].deg : ℕ)
  /-- Multiset of contributed blocks equals `τ.toPolyComp.blocks`. -/
  content_eq : (∑ i : Fin σ.toPolyComp.blocks.length,
    ((rows i).map (DyadicBrick.toPolyBlock σ.toPolyComp.blocks[i].mult) : Multiset PolyBlock)) =
    (τ.toPolyComp.blocks : Multiset PolyBlock)
  deriving DecidableEq

namespace DyadicPolybrick

/-- Finite row-encoding bijection for `DyadicPolybrick σ τ`. -/
def codeEquiv {n : ℕ} (σ τ : PolyType n) : DyadicPolybrick σ τ ≃
      { f : (i : Fin σ.toPolyComp.blocks.length) →
          { p : Σ k : Fin ((σ.toPolyComp.blocks[i].deg : ℕ) + 1),
              Fin k.1 → Fin (n + 1) × Fin (n + 1) //
            ((List.ofFn (DyadicBrick.ofCode n ∘ p.2)).map DyadicBrick.mark).Pairwise (· ≤ ·) ∧
              ((List.ofFn (DyadicBrick.ofCode n ∘ p.2)).map DyadicBrick.width).sum =
                (σ.toPolyComp.blocks[i].deg : ℕ) } // (∑ i : Fin σ.toPolyComp.blocks.length,
          (((List.ofFn (DyadicBrick.ofCode n ∘ (f i).1.2)).map
            (DyadicBrick.toPolyBlock σ.toPolyComp.blocks[i].mult)) : Multiset PolyBlock)) =
          (τ.toPolyComp.blocks : Multiset PolyBlock) } := rowTabloidEquiv DyadicPolybrick.rows
    (fun i l ↦ (l.map DyadicBrick.mark).Pairwise (· ≤ ·) ∧
      (l.map DyadicBrick.width).sum = (σ.toPolyComp.blocks[i].deg : ℕ))
    (fun r ↦ (∑ i : Fin σ.toPolyComp.blocks.length, ((r i).map
      (DyadicBrick.toPolyBlock σ.toPolyComp.blocks[i].mult) : Multiset PolyBlock)) =
      (τ.toPolyComp.blocks : Multiset PolyBlock))
    (fun r hp hq ↦ ⟨r, fun i ↦ (hp i).1, fun i ↦ (hp i).2, hq⟩)
    (fun T ↦ ⟨fun i ↦ ⟨T.mark_sorted i, T.row_sum i⟩, T.content_eq⟩)
    (fun _ _ _ _ _ _ h ↦ by subst h; rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun i ↦ (σ.toPolyComp.blocks[i].deg : ℕ)) DyadicBrick.width DyadicBrick.width_pos
    (fun i b hb ↦ have hle := polyComp_deg_le σ.toPolyComp i
      have hbw : 2 ^ b.mark * (b.deg : ℕ) ≤ (σ.toPolyComp.blocks[i].deg : ℕ) := hb
      ((⟨(b.deg : ℕ) - 1, by
        have := Nat.le_mul_of_pos_left (b.deg : ℕ) (Nat.two_pow_pos b.mark); omega⟩ : Fin (n + 1)),
       (⟨b.mark, by
        have h1 : b.mark < 2 ^ b.mark := Nat.lt_pow_self (by decide : 1 < 2)
        have h2 := Nat.le_mul_of_pos_right (2 ^ b.mark) b.deg.pos; omega⟩ : Fin (n + 1))))
    (DyadicBrick.ofCode n)
    (fun _ b _ ↦ by ext <;> [exact PNat.eq (Nat.sub_add_cancel b.deg.pos); rfl])
    (fun _ c _ ↦ by ext <;> [exact Nat.add_sub_cancel c.1.1 1; rfl]) (fun _ _ h ↦ h.2)

instance instFintype {n : ℕ} (σ τ : PolyType n) : Fintype (DyadicPolybrick σ τ) :=
  Fintype.ofEquiv _ (codeEquiv σ τ).symm

/-- Every row of a `DyadicPolybrick` is nonempty. -/
theorem rows_ne_nil {n : ℕ} {σ τ : PolyType n} (T : DyadicPolybrick σ τ)
    (i : Fin σ.toPolyComp.blocks.length) : T.rows i ≠ [] := by
  intro h; have hs := T.row_sum i; rw [h, List.map_nil, List.sum_nil] at hs
  exact σ.toPolyComp.blocks[i].deg.ne_zero hs.symm

/-- Distinct dyadic polybrick tabloid (`pt_{dis}^{dya}`): markings strictly increase per row. -/
def IsDistinct {n : ℕ} {σ τ : PolyType n} (T : DyadicPolybrick σ τ) : Prop :=
  ∀ i, ((T.rows i).map DyadicBrick.mark).Pairwise (· < ·)

/-- Singular dyadic polybrick tabloid (`pt_{sing}^{dya}`): all bricks in row `i` share marking `k`.
-/
def IsSingular {n : ℕ} {σ τ : PolyType n} (T : DyadicPolybrick σ τ) : Prop :=
  ∀ i, ∃ k : ℕ, ∀ b ∈ T.rows i, b.mark = k

/-- Weight `L*(T)`: product over rows of physical widths of the rightmost dyadic bricks. -/
def lastProd {n : ℕ} {σ τ : PolyType n} (T : DyadicPolybrick σ τ) : ℕ :=
  ∏ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).getLast (T.rows_ne_nil i)).width

/-- `L*(T)` is strictly positive. -/
@[simp] theorem lastProd_pos {n : ℕ} {σ τ : PolyType n} (T : DyadicPolybrick σ τ) :
    0 < T.lastProd := Finset.prod_pos fun i _ ↦ ((T.rows i).getLast (T.rows_ne_nil i)).width_pos

/-- Unfolding characterization of `DyadicPolybrick.IsDistinct`. -/
theorem isDistinct_iff {n : ℕ} {σ τ : PolyType n} {T : DyadicPolybrick σ τ} :
    T.IsDistinct ↔ ∀ i, ((T.rows i).map DyadicBrick.mark).Pairwise (· < ·) := by rfl

/-- Unfolding characterization of `DyadicPolybrick.IsSingular`. -/
theorem isSingular_iff {n : ℕ} {σ τ : PolyType n} {T : DyadicPolybrick σ τ} :
    T.IsSingular ↔ ∀ i, ∃ k : ℕ, ∀ b ∈ T.rows i, b.mark = k := by rfl

/-- Pairwise-equality characterization of `DyadicPolybrick.IsSingular`. -/
theorem isSingular_iff_forall {n : ℕ} {σ τ : PolyType n} {T : DyadicPolybrick σ τ} :
    T.IsSingular ↔ ∀ i, ∀ a ∈ T.rows i, ∀ b ∈ T.rows i, a.mark = b.mark :=
  ⟨fun h i a ha b hb ↦ by rcases h i with ⟨k, hk⟩; exact (hk a ha).trans (hk b hb).symm,
   fun h i ↦ ⟨((T.rows i).head (T.rows_ne_nil i)).mark,
     fun b hb ↦ h i b hb _ (List.head_mem (T.rows_ne_nil i))⟩⟩

/-- Defining formula for `DyadicPolybrick.lastProd`. -/
theorem lastProd_def {n : ℕ} {σ τ : PolyType n} (T : DyadicPolybrick σ τ) :
    T.lastProd =
      ∏ i : Fin σ.toPolyComp.blocks.length, ((T.rows i).getLast (T.rows_ne_nil i)).width := by rfl

instance instDecidablePredIsDistinct {n : ℕ} (σ τ : PolyType n) :
    DecidablePred (IsDistinct (σ := σ) (τ := τ)) :=
  fun _ ↦ decidable_of_iff' _ isDistinct_iff

instance instDecidablePredIsSingular {n : ℕ} (σ τ : PolyType n) :
    DecidablePred (IsSingular (σ := σ) (τ := τ)) :=
  fun _ ↦ decidable_of_iff' _ isSingular_iff_forall

end DyadicPolybrick

end Papers.arxiv_2510_12723
