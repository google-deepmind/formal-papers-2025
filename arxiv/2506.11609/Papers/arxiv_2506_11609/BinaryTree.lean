module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Intersections of Sylow
   2-subgroups in symmetric groups", arXiv:2506.11609 (v2), https://arxiv.org/abs/2506.11609v2,
   DOI: https://doi.org/10.1515/jgth-2025-0094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11609.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Complete Binary Tree and Forest Height Slices and Wreath Support Analysis (`arxiv-2506.11609`)

This module establishes the height-slice transitivity and cardinality properties of
`BinaryTreeVertex` and `BinaryForestVertex`, together with the recursive support decomposition and
maximal-swapped-vertex (`treeSwappedVertices`) analysis for `iteratedCyclicWreath 2 e`, all
scoped strictly inside `namespace Papers.arxiv_2506_11609`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `BinaryTreeVertex.instIsPretransitiveHeightSubtype`,
  `BinaryTreeVertex.nonempty_heightSubtype_iff`, `BinaryTreeVertex.childEmb`,
  `BinaryTreeVertex.childEmb_apply`, `BinaryTreeVertex.card_filter_height_eq`
- `BinaryForestVertex.card_filter_height_eq`, `BinaryForestVertex.card_filter_height_eq_le_div`,
  `BinaryForestVertex.card_filter_height_eq_le`, `BinaryForestVertex.card_height_eq_one`
- `card_support_iteratedCyclicWreathToPerm_of_right_ne_one`,
  `card_iteratedCyclicWreath_right_ne_one`,
  `card_support_iteratedCyclicWreathToPerm_of_right_eq_one`
- `treeSwappedVertices`, `treeSwappedVertices_zero`, `treeSwappedVertices_succ`,
  `one_le_height_of_mem_treeSwappedVertices`, `card_support_eq_sum_treeSwappedVertices`,
  `forall_one_le_height_smul_eq_iff_treeSwappedVertices`, `card_fiber_treeSwappedVertices_le`,
  `treeHeightOneHom`, `treeSwappedVertices_treeHeightOneHom`, `mem_range_treeHeightOneHom_iff`

## Source correspondence

Source file: `main.tex` (lines 126–184).
-/

public section

namespace Papers.arxiv_2506_11609

open PaperLib.PermutationWreathProduct
open scoped Finset Pointwise

/-! ### 1. Binary Tree Height Slices and Child Embeddings -/

namespace BinaryTreeVertex

/-- Transitivity of `iteratedCyclicWreath 2 e` on vertices of `BinaryTreeVertex e` of height `h`. -/
instance instIsPretransitiveHeightSubtype (e h : ℕ) :
    MulAction.IsPretransitive (iteratedCyclicWreath 2 e)
      {v : BinaryTreeVertex e // v.height = h} where
  exists_smul_eq := by
    induction e with
    | zero => rintro ⟨u, _⟩ ⟨v, _⟩; cases u; cases v; exact ⟨1, rfl⟩
    | succ e ih =>
      rintro ⟨u, hu⟩ ⟨v, hv⟩; cases u with
      | root _ => cases v with
        | root _ => exact ⟨1, rfl⟩
        | child _ v₂ =>
          have := height_le v₂; simp only [height_root, height_child] at hu hv; omega
      | child b₁ u₁ => cases v with
        | root _ =>
          have := height_le u₁; simp only [height_root, height_child] at hu hv; omega
        | child b₂ v₂ =>
          simp only [height_child] at hu hv
          obtain ⟨g₀, hg₀⟩ := ih ⟨u₁, hu⟩ ⟨v₂, hv⟩
          have hg₀_val : g₀ • u₁ = v₂ := congrArg Subtype.val hg₀
          let q : Multiplicative (ZMod 2) := Multiplicative.ofAdd (b₂ - b₁)
          have hq : q • b₁ = b₂ := sub_add_cancel b₂ b₁
          let w : TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 e)
              (Multiplicative (ZMod 2)) (ZMod 2) := ⟨fun _ ↦ g₀, q⟩
          refine ⟨w, Subtype.ext ?_⟩
          change child (wreathRight w • b₁) (wreathLeft w (wreathRight w • b₁) • u₁) =
            child b₂ v₂
          rw [show wreathRight w = q from rfl, hq, show wreathLeft w b₂ = g₀ from rfl, hg₀_val]

/-- Nonemptiness criterion for the height-`h` slice of `BinaryTreeVertex e`. -/
theorem nonempty_heightSubtype_iff (e h : ℕ) :
    Nonempty {v : BinaryTreeVertex e // v.height = h} ↔ h ≤ e := by
  refine ⟨fun ⟨⟨v, hv⟩⟩ ↦ hv ▸ height_le v, fun hle ↦ ?_⟩; induction e with
  | zero => obtain rfl : h = 0 := Nat.eq_zero_of_le_zero hle; exact ⟨⟨leaf, rfl⟩⟩
  | succ e ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨⟨root e, rfl⟩⟩
    · obtain ⟨⟨v, hv⟩⟩ := ih (Nat.lt_succ_iff.mp hlt); exact ⟨⟨child 0 v, hv⟩⟩

/-- Injective embedding of child branch `b` into `BinaryTreeVertex (e + 1)`. -/
@[expose] def childEmb (e : ℕ) (b : ZMod 2) : BinaryTreeVertex e ↪ BinaryTreeVertex (e + 1) where
  toFun := child b
  inj' _ _ h := by simpa using congrArg (equivSucc e) h

/-- Application of `childEmb e b` to `v` is `child b v`. -/
@[simp, grind =] theorem childEmb_apply (e : ℕ) (b : ZMod 2) (v : BinaryTreeVertex e) :
    childEmb e b v = child b v := rfl

private def heightSliceSuccEquiv {e h : ℕ} (hh : h ≤ e) :
    {v : BinaryTreeVertex (e + 1) // v.height = h} ≃
      ZMod 2 × {u : BinaryTreeVertex e // u.height = h} where
  toFun | ⟨root _, hroot⟩ => absurd hroot (by simp only [height_root]; omega)
        | ⟨child b u, hu⟩ => (b, ⟨u, hu⟩)
  invFun p := ⟨child p.1 p.2.1, p.2.2⟩
  left_inv
    | ⟨root _, hv⟩ => absurd hv (by simp only [height_root]; omega)
    | ⟨child _ _, _⟩ => rfl
  right_inv | ⟨_, ⟨_, _⟩⟩ => rfl

/-- Exact cardinality of the height-`h` slice of `BinaryTreeVertex e`. -/
theorem card_filter_height_eq (e h : ℕ) :
    #(Finset.univ.filter (fun v : BinaryTreeVertex e ↦ v.height = h)) =
      if h ≤ e then 2 ^ (e - h) else 0 := by
  rw [← Fintype.card_subtype]; induction e with
  | zero =>
    split_ifs with hle
    · obtain rfl : h = 0 := Nat.eq_zero_of_le_zero hle
      exact Fintype.card_eq_one_iff.mpr ⟨⟨leaf, rfl⟩, fun ⟨v, _⟩ ↦ by cases v; rfl⟩
    · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨v, hv⟩ ↦ by cases v; simp at hv; omega⟩
  | succ e ih =>
    split_ifs with hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [Nat.sub_self, pow_zero]
        refine Fintype.card_eq_one_iff.mpr ⟨⟨root e, rfl⟩, fun ⟨v, hv⟩ ↦ ?_⟩
        cases v with
        | root _ => rfl
        | child _ u => have := height_le u; simp only [height_child] at hv; omega
      · have hle_e : h ≤ e := Nat.lt_succ_iff.mp hlt
        rw [Fintype.card_congr (heightSliceSuccEquiv hle_e), Fintype.card_prod, ZMod.card, ih]
        split_ifs; rw [(by omega : e + 1 - h = (e - h) + 1), pow_succ']
    · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨v, hv⟩ ↦ by have := height_le v; omega⟩

end BinaryTreeVertex

/-! ### 2. Binary Forest Height-Slice Cardinalities -/

namespace BinaryForestVertex

private def heightSliceEquiv (n h : ℕ) : {v : BinaryForestVertex n // v.height = h} ≃
      Σ r : Fin (Nat.digits 2 n).length,
        Fin (Nat.digits 2 n)[r.1] × {u : BinaryTreeVertex r.1 // u.height = h} where
  toFun v := ⟨v.1.1, (v.1.2.1, ⟨v.1.2.2, v.2⟩)⟩
  invFun p := ⟨mk p.1 p.2.1 p.2.2.1, p.2.2.2⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl

/-- Exact sum formula for the number of vertices of height `h` in `BinaryForestVertex n`. -/
theorem card_filter_height_eq (n h : ℕ) :
    #(Finset.univ.filter (fun v : BinaryForestVertex n ↦ v.height = h)) =
      ∑ r : Fin (Nat.digits 2 n).length,
        (Nat.digits 2 n)[r.1] * (if h ≤ r.1 then 2 ^ (r.1 - h) else 0) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (heightSliceEquiv n h), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
    BinaryTreeVertex.card_filter_height_eq]

/-- There are at most `n / 2 ^ h` vertices of height `h` in `BinaryForestVertex n`. -/
theorem card_filter_height_eq_le_div (n h : ℕ) :
    #(Finset.univ.filter (fun v : BinaryForestVertex n ↦ v.height = h)) ≤ n / 2 ^ h := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos h), card_filter_height_eq, Finset.sum_mul]
  refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_eq (sum_digits_mul_pow_eq 2 n)
  split_ifs with hr
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
  · simp

/-- There are at most `n` vertices of height `h` in `BinaryForestVertex n`. -/
theorem card_filter_height_eq_le (n h : ℕ) :
    #(Finset.univ.filter (fun v : BinaryForestVertex n ↦ v.height = h)) ≤ n :=
  (card_filter_height_eq_le_div n h).trans (Nat.div_le_self n (2 ^ h))

/-- Exact count of height-`1` vertices in `BinaryForestVertex n`, equal to `n / 2`. -/
theorem card_height_eq_one (n : ℕ) :
    Fintype.card {v : BinaryForestVertex n // v.height = 1} = n / 2 := by
  rw [Fintype.card_subtype, card_filter_height_eq]
  set K := ∑ r : Fin (Nat.digits 2 n).length,
    (Nat.digits 2 n)[r.1] * (if 1 ≤ r.1 then 2 ^ (r.1 - 1) else 0)
  have hterm (r : Fin (Nat.digits 2 n).length) : (Nat.digits 2 n)[r.1] * 2 ^ r.1 =
      (if r.1 = 0 then (Nat.digits 2 n)[r.1] else 0) +
        2 * ((Nat.digits 2 n)[r.1] * if 1 ≤ r.1 then 2 ^ (r.1 - 1) else 0) := by
    rcases Nat.eq_zero_or_pos r.1 with hr | hr
    · simp [hr]
    · have hpow : 2 ^ r.1 = 2 * 2 ^ (r.1 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r.1)]
        rw [pow_succ']
      split_ifs <;> try omega
      rw [hpow]; ring
  have hn := (Finset.sum_congr rfl fun r _ ↦ hterm r).symm.trans (sum_digits_mul_pow_eq 2 n)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hn
  have ha0 : (∑ r : Fin (Nat.digits 2 n).length,
      if r.1 = 0 then (Nat.digits 2 n)[r.1] else 0) < 2 := by
    rcases Nat.eq_zero_or_pos (Nat.digits 2 n).length with hlen | hlen
    · rw [Finset.sum_eq_zero fun r _ ↦ absurd r.2 (by omega)]; decide
    · let r0 : Fin (Nat.digits 2 n).length := ⟨0, hlen⟩
      have hsingle : (∑ r : Fin (Nat.digits 2 n).length,
          if r.1 = 0 then (Nat.digits 2 n)[r.1] else 0) = (Nat.digits 2 n)[r0.1] := by
        rw [Finset.sum_eq_single r0]
        · simp [r0]
        · intro r _ hne; split_ifs with h0
          · exact absurd (Fin.ext h0) hne
          · rfl
        · exact fun h ↦ absurd (Finset.mem_univ r0) h
      rw [hsingle]; exact Nat.digits_lt_base' (b := 0) (List.getElem_mem _)
  omega

end BinaryForestVertex

/-! ### 3. Recursive Wreath Support Analysis and Maximal Swapped Vertices -/

private lemma zmod_two_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
private lemma zmod_two_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

/-- `Multiplicative.ofAdd (1 : ZMod 2)` is nontrivial. -/
theorem ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := fun h ↦
  zmod_two_zero_ne_one (congrArg Multiplicative.toAdd h).symm

/-- Every element of `Multiplicative (ZMod 2)` is either `1` or `Multiplicative.ofAdd 1`. -/
theorem mul_zmod_two_eq_one_or_ofAdd_one (q : Multiplicative (ZMod 2)) :
    q = 1 ∨ q = Multiplicative.ofAdd 1 :=
  (zmod_two_eq_zero_or_one (Multiplicative.toAdd q)).imp
    (fun h ↦ Multiplicative.toAdd.injective (h.trans rfl))
    (fun h ↦ Multiplicative.toAdd.injective h)

private lemma smul_ne_self_of_ne_one {q : Multiplicative (ZMod 2)} (hq : q ≠ 1) (b : ZMod 2) :
    q • b ≠ b := by
  rcases mul_zmod_two_eq_one_or_ofAdd_one q with rfl | rfl
  · exact absurd rfl hq
  · revert b; decide

private lemma subsingleton_iteratedCyclicWreath_zero :
    Subsingleton (iteratedCyclicWreath 2 0) := by
  rw [iteratedCyclicWreath_zero]; infer_instance

private lemma w_ext {r : ℕ} {w₁ w₂ : iteratedCyclicWreath 2 (r + 1)}
    (hl : ∀ b : ZMod 2, wreathLeft w₁ b = wreathLeft w₂ b)
    (hr : wreathRight w₁ = wreathRight w₂) : w₁ = w₂ :=
  @SemidirectProduct.ext (ZMod 2 → iteratedCyclicWreath 2 r) (Multiplicative (ZMod 2)) _ _ _
    (toWreathSucc w₁) (toWreathSucc w₂) (funext hl) hr

/-- Conjugating a permutation by an equivalence preserves the cardinality of its support. -/
theorem card_support_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    #(e.permCongr σ).support = #σ.support := by
  have hmap : (e.permCongr σ).support = σ.support.map e.toEmbedding := by
    ext y; simp [Equiv.permCongr_apply, Equiv.eq_symm_apply]
  rw [hmap, Finset.card_map]

private lemma iteratedCyclicWreathToPerm_succ_apply (r : ℕ) (w : iteratedCyclicWreath 2 (r + 1)) :
    iteratedCyclicWreathToPerm 2 (r + 1) w =
      (zmodProdFinPowEquiv 2 r).permCongr
        (imprimitivePermHom (iteratedCyclicWreathToPerm 2 r) (toWreathSucc w)) :=
  DFunLike.congr_fun (iteratedCyclicWreathToPerm_succ 2 r) w

/-- If `w : iteratedCyclicWreath 2 (r + 1)` swaps the two top blocks (`wreathRight w ≠ 1`), then
its permutation image moves all `2 ^ (r + 1)` points. -/
theorem card_support_iteratedCyclicWreathToPerm_of_right_ne_one {r : ℕ}
    {w : iteratedCyclicWreath 2 (r + 1)} (hw : wreathRight w ≠ 1) :
    #(iteratedCyclicWreathToPerm 2 (r + 1) w).support = 2 ^ (r + 1) := by
  rw [iteratedCyclicWreathToPerm_succ_apply, card_support_permCongr]
  have huniv :
      (imprimitivePermHom (iteratedCyclicWreathToPerm 2 r) (toWreathSucc w)).support =
        Finset.univ := by
    ext p
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, imprimitivePermHom_apply]
    exact fun heq ↦ smul_ne_self_of_ne_one hw p.1 (congrArg Prod.fst heq)
  rw [huniv, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin, pow_succ']

/-- Exactly `2 ^ (2 ^ (r + 1) - 2)` elements `w : iteratedCyclicWreath 2 (r + 1)` swap the two
top blocks (`wreathRight w ≠ 1`). -/
theorem card_iteratedCyclicWreath_right_ne_one (r : ℕ) :
    #(Finset.univ.filter (fun w : iteratedCyclicWreath 2 (r + 1) ↦ wreathRight w ≠ 1)) =
      2 ^ (2 ^ (r + 1) - 2) := by
  rw [← Fintype.card_subtype]
  let e : {w : iteratedCyclicWreath 2 (r + 1) // wreathRight w ≠ 1} ≃
      (ZMod 2 → iteratedCyclicWreath 2 r) :=
    { toFun := fun w b ↦ wreathLeft w.1 b
      invFun := fun f ↦
        ⟨(⟨f, Multiplicative.ofAdd 1⟩ : TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 r)
          (Multiplicative (ZMod 2)) (ZMod 2)), ofAdd_one_ne_one⟩
      left_inv := fun w ↦ Subtype.ext <| w_ext (fun _ ↦ rfl) <|
        ((mul_zmod_two_eq_one_or_ofAdd_one (wreathRight w.1)).resolve_left w.2).symm
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card,
    (card_iteratedCyclicWreath 2 (by decide) r).2.2, ← pow_mul]
  congr 1; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega

/-- If `w : iteratedCyclicWreath 2 (r + 1)` fixes the two top blocks (`wreathRight w = 1`), its
support size is the sum of the support sizes of `wreathLeft w 0` and `wreathLeft w 1`. -/
theorem card_support_iteratedCyclicWreathToPerm_of_right_eq_one {r : ℕ}
    {w : iteratedCyclicWreath 2 (r + 1)} (hw : wreathRight w = 1) :
    #(iteratedCyclicWreathToPerm 2 (r + 1) w).support =
      #(iteratedCyclicWreathToPerm 2 r (wreathLeft w 0)).support +
        #(iteratedCyclicWreathToPerm 2 r (wreathLeft w 1)).support := by
  have hw' : (toWreathSucc w).right = 1 := hw
  rw [iteratedCyclicWreathToPerm_succ_apply, card_support_permCongr]
  have hmem (b : ZMod 2) (x : Fin (2 ^ r)) :
      (b, x) ∈ (imprimitivePermHom (iteratedCyclicWreathToPerm 2 r) (toWreathSucc w)).support ↔
        x ∈ (iteratedCyclicWreathToPerm 2 r (wreathLeft w b)).support := by
    simp [imprimitivePermHom_apply, hw']
  rw [← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun p ↦ if hb : p.1.1 = 0 then Sum.inl ⟨p.1.2, (hmem 0 p.1.2).mp (hb ▸ p.2)⟩
        else Sum.inr ⟨p.1.2, (hmem 1 p.1.2).mp
          (((zmod_two_eq_zero_or_one p.1.1).resolve_left hb) ▸ p.2)⟩
      invFun
        | Sum.inl x => ⟨(0, x.1), (hmem 0 x.1).mpr x.2⟩
        | Sum.inr x => ⟨(1, x.1), (hmem 1 x.1).mpr x.2⟩
      left_inv := fun ⟨⟨b, _⟩, _⟩ ↦ by
        rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp [zmod_two_zero_ne_one.symm]
      right_inv := fun s ↦ by
        rcases s with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [zmod_two_zero_ne_one.symm] }

/-- The canonical set of maximal swapped vertices in `BinaryTreeVertex e` associated with
`w : iteratedCyclicWreath 2 e`. -/
@[expose] def treeSwappedVertices : ∀ {e : ℕ}, iteratedCyclicWreath 2 e →
  Finset (BinaryTreeVertex e)
  | 0, _ => ∅
  | r + 1, w => if wreathRight w = 1 then
      (treeSwappedVertices (wreathLeft w 0)).map (BinaryTreeVertex.childEmb r 0) ∪
        (treeSwappedVertices (wreathLeft w 1)).map (BinaryTreeVertex.childEmb r 1)
    else {BinaryTreeVertex.root r}

/-- At height `0`, `treeSwappedVertices` is empty. -/
@[simp, grind =] theorem treeSwappedVertices_zero (w : iteratedCyclicWreath 2 0) :
    treeSwappedVertices w = ∅ := rfl

/-- Recursive characterization of `treeSwappedVertices` at height `r + 1`. -/
theorem treeSwappedVertices_succ (r : ℕ) (w : iteratedCyclicWreath 2 (r + 1)) :
    treeSwappedVertices w = if wreathRight w = 1 then
      (treeSwappedVertices (wreathLeft w 0)).map (BinaryTreeVertex.childEmb r 0) ∪
        (treeSwappedVertices (wreathLeft w 1)).map (BinaryTreeVertex.childEmb r 1)
      else {BinaryTreeVertex.root r} := rfl

private lemma treeSwappedVertices_of_right_eq_one {r : ℕ} {w : iteratedCyclicWreath 2 (r + 1)}
    (hw : wreathRight w = 1) : treeSwappedVertices w = (treeSwappedVertices (wreathLeft w 0)).map
      (BinaryTreeVertex.childEmb r 0) ∪ (treeSwappedVertices (wreathLeft w 1)).map
      (BinaryTreeVertex.childEmb r 1) := by rw [treeSwappedVertices_succ]; split_ifs; rfl

private lemma treeSwappedVertices_of_right_ne_one {r : ℕ} {w : iteratedCyclicWreath 2 (r + 1)}
    (hw : wreathRight w ≠ 1) : treeSwappedVertices w = {BinaryTreeVertex.root r} := by
  rw [treeSwappedVertices_succ]; split_ifs with h; · exact absurd h hw
  rfl

private lemma disjoint_map_childEmb (r : ℕ) (A B : Finset (BinaryTreeVertex r)) :
    _root_.Disjoint (A.map (BinaryTreeVertex.childEmb r 0))
      (B.map (BinaryTreeVertex.childEmb r 1)) := by
  rw [Finset.disjoint_left]; intro _ hv₀ hv₁; rw [Finset.mem_map] at hv₀ hv₁
  obtain ⟨_, _, rfl⟩ := hv₀; obtain ⟨_, _, heq⟩ := hv₁
  have h' := congrArg (BinaryTreeVertex.equivSucc r) heq; simp at h'

private lemma root_notMem_union_map_childEmb (r : ℕ) (A B : Finset (BinaryTreeVertex r)) :
    BinaryTreeVertex.root r ∉
      A.map (BinaryTreeVertex.childEmb r 0) ∪ B.map (BinaryTreeVertex.childEmb r 1) := by
  rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
  rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> simp at h

private lemma child_mem_union_map_childEmb (r : ℕ) (A : ZMod 2 → Finset (BinaryTreeVertex r))
    (b : ZMod 2) (u : BinaryTreeVertex r) : BinaryTreeVertex.child b u ∈
      (A 0).map (BinaryTreeVertex.childEmb r 0) ∪ (A 1).map (BinaryTreeVertex.childEmb r 1) ↔
      u ∈ A b := by
  rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · refine ⟨?_, fun hu ↦ Or.inl ⟨u, hu, rfl⟩⟩
    rintro (⟨u', hu', h⟩ | ⟨_, _, h⟩)
    · exact (BinaryTreeVertex.childEmb r 0).injective h ▸ hu'
    · have h' := congrArg (BinaryTreeVertex.equivSucc r) h; simp at h'
  · refine ⟨?_, fun hu ↦ Or.inr ⟨u, hu, rfl⟩⟩
    rintro (⟨_, _, h⟩ | ⟨u', hu', h⟩)
    · have h' := congrArg (BinaryTreeVertex.equivSucc r) h; simp at h'
    · exact (BinaryTreeVertex.childEmb r 1).injective h ▸ hu'

/-- Every vertex in `treeSwappedVertices w` has height at least `1`. -/
theorem one_le_height_of_mem_treeSwappedVertices :
    ∀ {e : ℕ} {w : iteratedCyclicWreath 2 e} {v : BinaryTreeVertex e},
      v ∈ treeSwappedVertices w → 1 ≤ v.height
  | 0, _, _, hv => absurd hv (Finset.notMem_empty _)
  | _ + 1, w, v, hv => by
    rw [treeSwappedVertices_succ] at hv; split_ifs at hv
    · rw [Finset.mem_union, Finset.mem_map, Finset.mem_map] at hv
      rcases hv with ⟨_, hu, rfl⟩ | ⟨_, hu, rfl⟩ <;>
        simpa using one_le_height_of_mem_treeSwappedVertices hu
    · rw [Finset.mem_singleton] at hv; subst hv; simp

/-- The support cardinality of `iteratedCyclicWreathToPerm 2 e w` equals
`∑ v ∈ treeSwappedVertices w, 2 ^ v.height`. -/
theorem card_support_eq_sum_treeSwappedVertices : ∀ {e : ℕ} (w : iteratedCyclicWreath 2 e),
    #(iteratedCyclicWreathToPerm 2 e w).support = ∑ v ∈ treeSwappedVertices w, 2 ^ v.height
  | 0, _ => by simp [treeSwappedVertices_zero]
  | r + 1, w => by
    rw [treeSwappedVertices_succ]; split_ifs with hw
    · rw [card_support_iteratedCyclicWreathToPerm_of_right_eq_one hw,
        Finset.sum_union (disjoint_map_childEmb r _ _), Finset.sum_map, Finset.sum_map,
        card_support_eq_sum_treeSwappedVertices (wreathLeft w 0),
        card_support_eq_sum_treeSwappedVertices (wreathLeft w 1)]
      simp only [BinaryTreeVertex.childEmb_apply, BinaryTreeVertex.height_child]
    · rw [card_support_iteratedCyclicWreathToPerm_of_right_ne_one hw, Finset.sum_singleton,
        BinaryTreeVertex.height_root]

/-- An element `w : iteratedCyclicWreath 2 e` fixes every vertex of height at least `1` if and
only if every vertex in `treeSwappedVertices w` has height `1`. -/
theorem forall_one_le_height_smul_eq_iff_treeSwappedVertices :
    ∀ {e : ℕ} (w : iteratedCyclicWreath 2 e),
      (∀ v : BinaryTreeVertex e, 1 ≤ v.height → w • v = v) ↔
        ∀ v ∈ treeSwappedVertices w, v.height = 1
  | 0, _ => by
    rw [treeSwappedVertices_zero]
    exact ⟨fun _ _ hv ↦ absurd hv (Finset.notMem_empty _), fun _ v hv ↦ by cases v; simp at hv⟩
  | 0 + 1, _ =>
    ⟨fun _ v hv ↦ by
      have := one_le_height_of_mem_treeSwappedVertices hv
      have := BinaryTreeVertex.height_le v; omega,
     fun _ v hv ↦ by cases v with | root _ => rfl | child _ u => cases u; simp at hv⟩
  | m + 1 + 1, w => by
    rw [treeSwappedVertices_succ]; split_ifs with hw
    · refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
      · cases v with
        | root _ => exact absurd hv (root_notMem_union_map_childEmb _ _ _)
        | child b u =>
          have hu := (child_mem_union_map_childEmb (m + 1)
            (fun c ↦ treeSwappedVertices (wreathLeft w c)) b u).mp hv
          refine (forall_one_le_height_smul_eq_iff_treeSwappedVertices (wreathLeft w b)).mp
            ?_ u hu
          intro x hx; have hchild := h (.child b x) hx
          rw [BinaryTreeVertex.smul_child, hw, one_smul] at hchild
          exact (BinaryTreeVertex.childEmb (m + 1) b).injective hchild
      · cases v with
        | root _ => rfl
        | child b u =>
          rw [BinaryTreeVertex.smul_child, hw, one_smul]; congr 1
          refine (forall_one_le_height_smul_eq_iff_treeSwappedVertices (wreathLeft w b)).mpr
            ?_ u hv
          exact fun x hx ↦ h (.child b x) ((child_mem_union_map_childEmb (m + 1)
            (fun c ↦ treeSwappedVertices (wreathLeft w c)) b x).mpr hx)
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hfix := h (.child 0 (.root m)) (by simp); rw [BinaryTreeVertex.smul_child] at hfix
        have h' := congrArg (BinaryTreeVertex.equivSucc (m + 1)) hfix
        exact absurd (Prod.mk.inj (Sum.inr.inj h')).1 (smul_ne_self_of_ne_one hw 0)
      · have hroot := h (.root (m + 1)) (Finset.mem_singleton_self _)
        simp only [BinaryTreeVertex.height_root] at hroot; omega

/-- Fiber cardinality upper bound for `treeSwappedVertices` on `iteratedCyclicWreath 2 e`. -/
theorem card_fiber_treeSwappedVertices_le : ∀ {e : ℕ} (S : Finset (BinaryTreeVertex e)),
    #(Finset.univ.filter (fun w : iteratedCyclicWreath 2 e ↦ treeSwappedVertices w = S)) ≤
      ∏ v ∈ S, 2 ^ (2 ^ v.height - 2)
  | 0, S => by
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨v, hv⟩
    · refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Finset.card_univ, (card_iteratedCyclicWreath 2 (by decide) 0).2.2]; rfl
    · have hemp :
          Finset.univ.filter (fun w : iteratedCyclicWreath 2 0 ↦ treeSwappedVertices w = S) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun _ _ heq ↦ by
          rw [← heq, treeSwappedVertices_zero] at hv; exact Finset.notMem_empty v hv
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  | r + 1, S => by
    by_cases hroot : BinaryTreeVertex.root r ∈ S
    · by_cases hS : S = {BinaryTreeVertex.root r}
      · subst hS
        have hfilt :
            Finset.univ.filter (fun w : iteratedCyclicWreath 2 (r + 1) ↦
              treeSwappedVertices w = {BinaryTreeVertex.root r}) =
            Finset.univ.filter (fun w : iteratedCyclicWreath 2 (r + 1) ↦ wreathRight w ≠ 1) := by
          ext w; rw [Finset.mem_filter, Finset.mem_filter, treeSwappedVertices_succ]
          refine and_congr_right fun _ ↦ ?_; split_ifs with hw
          · exact ⟨fun heq ↦ absurd (heq ▸ Finset.mem_singleton_self _)
              (root_notMem_union_map_childEmb r _ _), fun hne ↦ absurd hw hne⟩
          · simpa using hw
        rw [hfilt, card_iteratedCyclicWreath_right_ne_one, Finset.prod_singleton,
          BinaryTreeVertex.height_root]
      · have hemp : Finset.univ.filter
            (fun w : iteratedCyclicWreath 2 (r + 1) ↦ treeSwappedVertices w = S) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro w _ heq
          by_cases hw : wreathRight w = 1
          · rw [treeSwappedVertices_of_right_eq_one hw] at heq
            exact root_notMem_union_map_childEmb r _ _ (heq.symm ▸ hroot)
          · rw [treeSwappedVertices_of_right_ne_one hw] at heq; exact hS heq.symm
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · let S_child (b : ZMod 2) := Finset.univ.filter fun u ↦ BinaryTreeVertex.child b u ∈ S
      have hS_decomp : S = (S_child 0).map (BinaryTreeVertex.childEmb r 0) ∪
          (S_child 1).map (BinaryTreeVertex.childEmb r 1) := by
        ext v; cases v with
        | root _ =>
          exact ⟨fun h ↦ absurd h hroot, fun h ↦ absurd h (root_notMem_union_map_childEmb r _ _)⟩
        | child b u =>
          rw [child_mem_union_map_childEmb r S_child b u, Finset.mem_filter,
            and_iff_right (Finset.mem_univ u)]
      have hiff (w : iteratedCyclicWreath 2 (r + 1)) : treeSwappedVertices w = S ↔
          wreathRight w = 1 ∧ ∀ b : ZMod 2, treeSwappedVertices (wreathLeft w b) = S_child b := by
        refine ⟨fun heq ↦ ?_, fun ⟨hr1, hb⟩ ↦ ?_⟩
        · have hr1 : wreathRight w = 1 := by
            by_contra hne; rw [treeSwappedVertices_of_right_ne_one hne] at heq
            exact hroot (heq ▸ Finset.mem_singleton_self _)
          rw [treeSwappedVertices_of_right_eq_one hr1] at heq; refine ⟨hr1, fun b ↦ ?_⟩; ext u
          rw [← child_mem_union_map_childEmb r (fun c ↦ treeSwappedVertices (wreathLeft w c)) b u,
            heq]
          simp [S_child]
        · rw [treeSwappedVertices_of_right_eq_one hr1, hb 0, hb 1, ← hS_decomp]
      let e : {w : iteratedCyclicWreath 2 (r + 1) // treeSwappedVertices w = S} ≃
          {u : iteratedCyclicWreath 2 r // treeSwappedVertices u = S_child 0} ×
            {u : iteratedCyclicWreath 2 r // treeSwappedVertices u = S_child 1} :=
        { toFun := fun w ↦ (⟨wreathLeft w.1 0, ((hiff w.1).mp w.2).2 0⟩,
            ⟨wreathLeft w.1 1, ((hiff w.1).mp w.2).2 1⟩)
          invFun := fun p ↦
            ⟨(⟨fun b ↦ if b = 0 then p.1.1 else p.2.1, 1⟩ :
              TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 r) (Multiplicative (ZMod 2))
                (ZMod 2)),
              (hiff _).mpr ⟨rfl, fun b ↦ by
                rcases zmod_two_eq_zero_or_one b with rfl | rfl
                · exact p.1.2
                · change treeSwappedVertices
                    (if (1 : ZMod 2) = 0 then p.1.1 else p.2.1) = S_child 1
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
                  exact p.2.2⟩⟩
          left_inv := fun w ↦ Subtype.ext <| w_ext
            (fun b ↦ by
              rcases zmod_two_eq_zero_or_one b with rfl | rfl
              · rfl
              · change (if (1 : ZMod 2) = 0 then wreathLeft w.1 0 else wreathLeft w.1 1) =
                  wreathLeft w.1 1
                split_ifs with h10
                · exact absurd h10 (by decide)
                · rfl)
            ((hiff w.1).mp w.2).1.symm
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext rfl (Subtype.ext rfl) }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype,
        Fintype.card_subtype]
      refine (Nat.mul_le_mul (card_fiber_treeSwappedVertices_le (S_child 0))
        (card_fiber_treeSwappedVertices_le (S_child 1))).trans_eq ?_
      conv_rhs => rw [hS_decomp]
      rw [Finset.prod_union (disjoint_map_childEmb r _ _), Finset.prod_map, Finset.prod_map]
      simp only [BinaryTreeVertex.childEmb_apply, BinaryTreeVertex.height_child]

/-- Group homomorphism embedding height-`1` binary configurations on `BinaryTreeVertex e` into
`iteratedCyclicWreath 2 e`. -/
@[expose] def treeHeightOneHom :
    ∀ e : ℕ, ({v : BinaryTreeVertex e // v.height = 1} → Multiplicative (ZMod 2)) →*
      iteratedCyclicWreath 2 e
  | 0 => 1
  | 1 =>
    (SemidirectProduct.inr : Multiplicative (ZMod 2) →*
      TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 0) (Multiplicative (ZMod 2))
        (ZMod 2)).comp
      (Pi.evalMonoidHom (fun _ : {v : BinaryTreeVertex 1 // v.height = 1} ↦ Multiplicative (ZMod 2))
        ⟨BinaryTreeVertex.root 0, rfl⟩)
  | m + 2 =>
    (SemidirectProduct.inl : (ZMod 2 → iteratedCyclicWreath 2 (m + 1)) →*
      TauCeti.PermutationWreathProduct (iteratedCyclicWreath 2 (m + 1))
        (Multiplicative (ZMod 2)) (ZMod 2)).comp
      (MonoidHom.pi fun b : ZMod 2 ↦ (treeHeightOneHom (m + 1)).comp
        { toFun := fun c u ↦ c ⟨BinaryTreeVertex.child b u.1, u.2⟩,
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl })

private lemma treeHeightOneHom_one_right
    (c : {v : BinaryTreeVertex 1 // v.height = 1} → Multiplicative (ZMod 2)) :
    wreathRight (treeHeightOneHom 1 c) = c ⟨BinaryTreeVertex.root 0, rfl⟩ := rfl

private lemma treeHeightOneHom_succ_succ_right (m : ℕ)
    (c : {v : BinaryTreeVertex (m + 2) // v.height = 1} → Multiplicative (ZMod 2)) :
    wreathRight (treeHeightOneHom (m + 2) c) = 1 := rfl

private lemma treeHeightOneHom_succ_succ_left (m : ℕ)
    (c : {v : BinaryTreeVertex (m + 2) // v.height = 1} → Multiplicative (ZMod 2)) (b : ZMod 2) :
    wreathLeft (treeHeightOneHom (m + 2) c) b =
      treeHeightOneHom (m + 1) (fun u ↦ c ⟨BinaryTreeVertex.child b u.1, u.2⟩) := rfl

/-- The swapped vertices of `treeHeightOneHom e c` are precisely the height-`1` vertices where
`c` is nontrivial. -/
theorem treeSwappedVertices_treeHeightOneHom :
    ∀ (e : ℕ) (c : {v : BinaryTreeVertex e // v.height = 1} → Multiplicative (ZMod 2)),
      treeSwappedVertices (treeHeightOneHom e c) =
        (Finset.univ.filter (fun u ↦ c u ≠ 1)).map (Function.Embedding.subtype _)
  | 0, _ => by
    ext v; rw [treeSwappedVertices_zero]
    simp only [Finset.notMem_empty, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, false_iff, not_exists]
    rintro ⟨u, hu⟩; cases u; simp at hu
  | 1, c => by
    let r0 : {v : BinaryTreeVertex 1 // v.height = 1} := ⟨.root 0, rfl⟩
    have huniq (u : {v : BinaryTreeVertex 1 // v.height = 1}) : u = r0 := by
      rcases u with ⟨v, hv⟩; cases v with | root _ => rfl | child _ x => cases x; simp at hv
    rw [treeSwappedVertices_succ, treeHeightOneHom_one_right, treeSwappedVertices_zero,
      treeSwappedVertices_zero, Finset.map_empty, Finset.map_empty, Finset.union_idempotent]
    split_ifs with hc <;> ext v
    · simp only [Finset.notMem_empty, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coe_subtype, false_iff, not_exists, not_and]
      intro u hne; rw [huniq u] at hne; exact absurd hc hne
    · simp only [Finset.mem_singleton, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coe_subtype]
      exact ⟨fun hv ↦ ⟨r0, hc, hv.symm⟩, fun ⟨u, _, huv⟩ ↦ by rw [← huv, huniq u]⟩
  | m + 2, c => by
    rw [treeSwappedVertices_of_right_eq_one (treeHeightOneHom_succ_succ_right m c),
      treeHeightOneHom_succ_succ_left, treeHeightOneHom_succ_succ_left,
      treeSwappedVertices_treeHeightOneHom (m + 1), treeSwappedVertices_treeHeightOneHom (m + 1)]
    ext v; cases v with
    | root _ =>
      simp only [root_notMem_union_map_childEmb, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.coe_subtype, false_iff, not_exists, not_and]
      intro u _ heq; have hh := u.2; rw [heq, BinaryTreeVertex.height_root] at hh; omega
    | child b x =>
      let A (d : ZMod 2) := (Finset.univ.filter
        (fun u : {v : BinaryTreeVertex (m + 1) // v.height = 1} ↦
          c ⟨.child d u.1, u.2⟩ ≠ 1)).map (Function.Embedding.subtype _)
      change BinaryTreeVertex.child b x ∈ (A 0).map (BinaryTreeVertex.childEmb (m + 1) 0) ∪
        (A 1).map (BinaryTreeVertex.childEmb (m + 1) 1) ↔ _
      rw [child_mem_union_map_childEmb (m + 1) A b x]
      simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      refine ⟨fun ⟨⟨u, hu⟩, hc, h⟩ ↦ ?_, fun ⟨⟨v', hv'⟩, hc, heq⟩ ↦ ?_⟩
      · subst h; exact ⟨⟨.child b u, hu⟩, hc, rfl⟩
      · have hx : x.height = 1 := by rw [← BinaryTreeVertex.height_child b x, ← heq]; exact hv'
        refine ⟨⟨x, hx⟩, ?_, rfl⟩; convert hc using 2; exact Subtype.ext heq.symm

private def extendHeightOne {m : ℕ}
    (c0 c1 : {v : BinaryTreeVertex (m + 1) // v.height = 1} → Multiplicative (ZMod 2)) :
    ∀ v : BinaryTreeVertex (m + 2), v.height = 1 → Multiplicative (ZMod 2)
  | .root _, _ => 1
  | .child b x, hx => if b = 0 then c0 ⟨x, hx⟩ else c1 ⟨x, hx⟩

private lemma mem_range_treeHeightOneHom_of_forall : ∀ {e : ℕ} (w : iteratedCyclicWreath 2 e),
      (∀ v ∈ treeSwappedVertices w, v.height = 1) → w ∈ (treeHeightOneHom e).range
  | 0, _, _ => ⟨1, @Subsingleton.elim _ subsingleton_iteratedCyclicWreath_zero _ _⟩
  | 1, w, _ => ⟨fun _ ↦ wreathRight w,
      w_ext (fun _ ↦ @Subsingleton.elim _ subsingleton_iteratedCyclicWreath_zero _ _) rfl⟩
  | m + 2, w, hw => by
    have hright : wreathRight w = 1 := by
      by_contra hne
      have hh := hw (.root (m + 1))
        (by rw [treeSwappedVertices_of_right_ne_one hne]; exact Finset.mem_singleton_self _)
      simp at hh
    have hw_child (b : ZMod 2) : ∀ u ∈ treeSwappedVertices (wreathLeft w b), u.height = 1 :=
      fun u hu ↦ hw (.child b u) <| by
        rw [treeSwappedVertices_of_right_eq_one hright]
        exact (child_mem_union_map_childEmb (m + 1)
          (fun d ↦ treeSwappedVertices (wreathLeft w d)) b u).mpr hu
    obtain ⟨c0, hc0⟩ := mem_range_treeHeightOneHom_of_forall (wreathLeft w 0) (hw_child 0)
    obtain ⟨c1, hc1⟩ := mem_range_treeHeightOneHom_of_forall (wreathLeft w 1) (hw_child 1)
    refine ⟨fun u ↦ extendHeightOne c0 c1 u.1 u.2, w_ext (fun b ↦ ?_) hright.symm⟩
    rw [treeHeightOneHom_succ_succ_left]
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · exact hc0
    · simpa [extendHeightOne, zmod_two_zero_ne_one.symm] using hc1

/-- An element `w : iteratedCyclicWreath 2 e` lies in the range of `treeHeightOneHom e` if and
only if every vertex in `treeSwappedVertices w` has height `1`. -/
theorem mem_range_treeHeightOneHom_iff {e : ℕ} (w : iteratedCyclicWreath 2 e) :
    w ∈ (treeHeightOneHom e).range ↔ ∀ v ∈ treeSwappedVertices w, v.height = 1 :=
  ⟨fun ⟨_, h⟩ _ hv ↦ by
    rw [← h, treeSwappedVertices_treeHeightOneHom, Finset.mem_map] at hv
    obtain ⟨u, _, rfl⟩ := hv; exact u.2,
   mem_range_treeHeightOneHom_of_forall w⟩

end Papers.arxiv_2506_11609
