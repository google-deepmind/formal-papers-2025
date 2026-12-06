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

public import Papers.arxiv_2510_12723.Combinatorics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.PNat.Basic

/-!
# Combinatorial Enumerations for OEIS Sequences (Sections 7.1–7.5)

This module formalizes the combinatorial bijections and partition enumerations from
Sections 7.1–7.5 of `arXiv:2510.12723v1`:

- **Section 7.1 (OEIS A006951)**: total polycompositions of `n` counted via partition layers
  (`polyCompToPartition`, `card_polyComp_eq_sum_partition`).
- **Section 7.2 (OEIS A024786)**: `IsTypeE` types counted by `copiesOfTwo`
  (`card_polyType_isTypeE_eq`, `copiesOfTwo_eq_sum`, `card_polyType_isTypeE_eq_add_copiesOfTwo`,
  `card_polyType_isTypeE_eq_copiesOfTwo`).
- **Section 7.3 (OEIS A025065)**: `IsTypeH` types in bijection with palindromic partitions
  (`IsPalindromicPartition`, `isPalindromicPartition_iff_count_odd_le_one`,
  `card_polyType_isTypeH_eq_palindromic`).
- **Section 7.4 (OEIS A002513)**: `IsTypeP` types in bijection with `CubicPartition`
  (`card_polyType_isTypeP_eq_cubicPartition`).
- **Section 7.5 (OEIS A018819)**: `IsDyadicPrime` types in bijection with binary partitions
  (`IsBinaryPartition`, `card_polyType_isDyadicPrime_eq_binaryPartition`).

## Source correspondence

Source file: `psymTM_draft7.tex` (Sections 7.1–7.5,
lines 3141–3188).
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Shared Helpers for Layers, Partitions, and Two-Layer Types -/

private def toPNat (n : ℕ) (hn : 0 < n) : ℕ+ := ⟨n, hn⟩
private def twoPowPNat (k : ℕ) : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
private def partCast {a b : ℕ} (h : a = b) (p : Nat.Partition a) : Nat.Partition b :=
  ⟨p.parts, p.parts_pos, h ▸ p.parts_sum⟩
private theorem part_heq {a b : ℕ} {p : Nat.Partition a} {q : Nat.Partition b}
    (h : a = b) (hp : p.parts = q.parts) : HEq p q := by
  subst h; exact heq_of_eq (Nat.Partition.ext hp)
private def partToComp {m : ℕ} (p : Nat.Partition m) : Composition m :=
  ⟨p.parts.sort (· ≥ ·), fun h ↦ p.parts_pos ((Multiset.mem_sort _).mp h),
    by rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]⟩
private theorem layerPart_card {n : ℕ} (τ : PolyType n) (r : ℕ+) :
    (τ.layerPartition r).parts.card = (τ.toPolyComp.blocks.filter (·.mult == r)).length := by
  rw [PolyType.layerPartition_parts, PolyComp.layerList_def, Multiset.coe_card, List.length_map]
private theorem eq_indiscrete_of_card_le_one {k : ℕ} {p : Nat.Partition k}
    (hp : p.parts.card ≤ 1) : p = Nat.Partition.indiscrete k := by
  ext1; rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hne : p.parts ≠ 0 := fun h ↦ by have := p.parts_sum; simp [h] at this; omega
    rcases Multiset.card_eq_one.mp (le_antisymm hp (Multiset.card_pos.mpr hne)) with ⟨a, ha⟩
    rw [ha, show a = k by simpa [ha] using p.parts_sum, Nat.Partition.indiscrete_parts hk.ne']
private theorem count_flatten_replicate_block (l : List PolyBlock) (r : ℕ+) :
    ((l.flatMap fun b ↦ List.replicate (b.deg : ℕ) (b.mult : ℕ)) : Multiset ℕ).count (r : ℕ) =
      ((l.filter (·.mult == r)).map fun b ↦ (b.deg : ℕ)).sum := by
  rw [Multiset.coe_count]; induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.filter_cons]
    by_cases hbr : b.mult = r
    · subst hbr; simp
    · simp [hbr, show (b.mult : ℕ) ≠ (r : ℕ) from fun h ↦ hbr (PNat.eq h)]
private theorem count_layer_deg_eq_count_block (l : List PolyBlock) (b : PolyBlock) :
    ((l.filter (·.mult == b.mult)).map fun c ↦ (c.deg : ℕ)).count (b.deg : ℕ) = l.count b := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [List.filter_cons, List.count_cons]; by_cases hcb : c = b
    · subst hcb; simp [ih]
    · by_cases hcm : c.mult = b.mult
      · simp [hcm, hcb, show (c.deg : ℕ) ≠ (b.deg : ℕ) from
          fun h ↦ hcb (PolyBlock.ext (PNat.eq h) hcm), ih]
      · simp [hcm, hcb, ih]
/-- Two polytypes of `n` are equal iff all their layer partitions have the same parts. -/
theorem polyType_eq_iff_layerParts {n : ℕ} {τ₁ τ₂ : PolyType n} :
    τ₁ = τ₂ ↔ ∀ r : ℕ+, (τ₁.layerPartition r).parts = (τ₂.layerPartition r).parts := by
  refine ⟨fun h r ↦ h ▸ rfl, fun h ↦ ?_⟩
  refine PolyType.blocks_eq_of_perm (List.perm_iff_count.mpr fun b ↦ ?_)
  have hb := congrArg (Multiset.count (b.deg : ℕ)) (h b.mult)
  simpa [PolyType.layerPartition_parts, PolyComp.layerList_def, Multiset.coe_count,
    count_layer_deg_eq_count_block] using hb
private theorem blocks_eq_flatMap_filter {rs : List ℕ} {l : List PolyBlock}
    (hrs : rs.Pairwise (· < ·)) (hs : (l.map PolyBlock.mult).Pairwise (· ≤ ·))
    (hmem : ∀ b ∈ l, (b.mult : ℕ) ∈ rs) :
    rs.flatMap (fun r ↦ l.filter fun b ↦ (b.mult : ℕ) == r) = l := by
  have hsplit : ∀ {l : List PolyBlock} {r : ℕ}, (l.map PolyBlock.mult).Pairwise (· ≤ ·) →
      (∀ b ∈ l, r ≤ (b.mult : ℕ)) →
      l = l.filter (fun b ↦ (b.mult : ℕ) == r) ++ l.filter (fun b ↦ (b.mult : ℕ) != r) := by
    intro l r hs hr; induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂] at hs
      by_cases hbr : (b.mult : ℕ) = r
      · simp only [List.filter_cons, hbr, beq_self_eq_true, bne_self_eq_false, ↓reduceIte,
          Bool.false_eq_true, List.cons_append]
        exact congrArg (b :: ·) (ih hs.2 fun c hc ↦ hr c (by simp [hc]))
      · have hlt : r < (b.mult : ℕ) := lt_of_le_of_ne (hr b (by simp)) (Ne.symm hbr)
        have hne : ∀ c ∈ bs, (c.mult : ℕ) ≠ r := fun c hc ↦ by
          have hbc : (b.mult : ℕ) ≤ (c.mult : ℕ) := hs.1 c hc; omega
        have hnil : bs.filter (fun c ↦ (c.mult : ℕ) == r) = [] :=
          List.filter_eq_nil_iff.mpr fun c hc ↦ by simp [hne c hc]
        have hall : bs.filter (fun c ↦ (c.mult : ℕ) != r) = bs :=
          List.filter_eq_self.mpr fun c hc ↦ by simp [hne c hc]
        simp [hbr, hnil, hall]
  induction rs generalizing l with
  | nil => cases l with | nil => rfl | cons b _ => exact absurd (hmem b (by simp)) List.not_mem_nil
  | cons r rs ih =>
    simp only [List.pairwise_cons] at hrs
    have hr : ∀ b ∈ l, r ≤ (b.mult : ℕ) := fun b hb ↦
      (List.mem_cons.mp (hmem b hb)).elim (·.symm.le) fun ht ↦ (hrs.1 _ ht).le
    let l' := l.filter fun b ↦ (b.mult : ℕ) != r
    have hs' : (l'.map PolyBlock.mult).Pairwise (· ≤ ·) :=
      (List.pairwise_map.mp hs).sublist List.filter_sublist |> List.pairwise_map.mpr
    have hmem' : ∀ b ∈ l', (b.mult : ℕ) ∈ rs := fun b hb ↦ by
      simp only [l', List.mem_filter, bne_iff_ne, ne_eq] at hb
      exact (List.mem_cons.mp (hmem b hb.1)).resolve_left hb.2
    have hfilt : ∀ y ∈ rs,
        l.filter (fun b ↦ (b.mult : ℕ) == y) = l'.filter (fun b ↦ (b.mult : ℕ) == y) := by
      intro y hy; have hry : y ≠ r := (hrs.1 y hy).ne'
      rw [List.filter_filter]; congr 1; ext b; by_cases hby : (b.mult : ℕ) = y <;> simp [hby, hry]
    rw [List.flatMap_cons, List.flatMap_congr hfilt, ih hrs.2 hs' hmem']
    exact (hsplit hs hr).symm
private theorem list_sum_map_mul_right (l : List ℕ) (c : ℕ) :
    (l.map (· * c)).sum = l.sum * c := by
  induction l with | nil => simp | cons d ds ih => simp [ih, add_mul]
private theorem layerSum_isTypeP {d : ℕ} {δ : PolyComp d} (h : δ.IsTypeP) :
    δ.layerSum 1 + 2 * δ.layerSum 2 = d := by
  have hlist : ∀ l : List PolyBlock, (∀ b ∈ l, b.mult = 1 ∨ b.mult = 2) →
      ((l.filter (·.mult == 1)).map fun b ↦ (b.deg : ℕ)).sum +
        2 * ((l.filter (·.mult == 2)).map fun b ↦ (b.deg : ℕ)).sum =
        (l.map PolyBlock.size).sum := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons b bs ih =>
      have hbs := ih fun x hx ↦ hl x (by simp [hx])
      rcases hl b (by simp) with h1 | h2 <;> [simp [h1, PolyBlock.size_def];
        simp [h2, PolyBlock.size_def]] <;> omega
  simpa [PolyComp.layerSum_def, PolyComp.layerList_def] using (hlist δ.blocks h).trans δ.sum_size
private theorem layer_adams_ofComp {m : ℕ} (α : Composition m) (r s : ℕ+) :
    (((PolyComp.ofComposition α).adams r).layerList s) = if r = s then α.blocks else [] := by
  rw [PolyComp.layerList_def]; split_ifs with hrs
  · subst hrs
    have hflt : ((PolyComp.ofComposition α).adams r).blocks.filter (·.mult == r) =
        ((PolyComp.ofComposition α).adams r).blocks := List.filter_eq_self.mpr fun b hb ↦ by
      rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
      simp [PolyComp.ofComposition_isSquarefree α b' hb']
    rw [hflt]; apply List.ext_getElem <;> simp [PolyComp.ofComposition_blocks]
  · have hflt : ((PolyComp.ofComposition α).adams r).blocks.filter (·.mult == s) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb ↦ by
        rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
        simp [PolyComp.ofComposition_isSquarefree α b' hb', hrs]
    rw [hflt, List.map_nil]
private def twoLayerType {d m₁ m₂ : ℕ} (h : m₁ + 2 * m₂ = d)
    (p₁ : Nat.Partition m₁) (p₂ : Nat.Partition m₂) : PolyType d :=
  let c1 : PolyComp m₁ := PolyComp.ofComposition (partToComp p₁)
  let c2 : PolyComp ((2 : ℕ+) * m₂) := (PolyComp.ofComposition (partToComp p₂)).adams 2
  psort ((c1.append c2 (fun a ha b hb ↦ by
    have ha1 : a.mult = 1 := PolyComp.ofComposition_isSquarefree _ a ha
    have hb2 : b.mult = 2 := by
      rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
      simp [PolyComp.ofComposition_isSquarefree _ b' hb']
    rw [ha1, hb2]; decide)).cast (show m₁ + (2 : ℕ+) * m₂ = d by simpa using h))
private theorem twoLayerType_isTypeP {d m₁ m₂ : ℕ} (h : m₁ + 2 * m₂ = d)
    (p₁ : Nat.Partition m₁) (p₂ : Nat.Partition m₂) :
    (twoLayerType h p₁ p₂).toPolyComp.IsTypeP := by
  rw [twoLayerType, psort_isTypeP_iff]; intro b hb
  rw [PolyComp.cast_blocks, PolyComp.append_blocks, List.mem_append] at hb; rcases hb with ha | hb
  · exact Or.inl (PolyComp.ofComposition_isSquarefree _ b ha)
  · rw [PolyComp.adams_blocks, List.mem_map] at hb; rcases hb with ⟨b', hb', rfl⟩
    exact Or.inr (by simp [PolyComp.ofComposition_isSquarefree _ b' hb'])
private theorem twoLayerType_parts {d m₁ m₂ : ℕ} (h : m₁ + 2 * m₂ = d)
    (p₁ : Nat.Partition m₁) (p₂ : Nat.Partition m₂) (r : ℕ+) :
    ((twoLayerType h p₁ p₂).layerPartition r).parts =
      if r = 1 then p₁.parts else if r = 2 then p₂.parts else 0 := by
  rw [twoLayerType, psort_layer_parts, Nat.Partition.ofComposition_parts, PolyComp.layer_blocks,
    PolyComp.layerList_def, PolyComp.cast_blocks, PolyComp.append_blocks, List.filter_append,
    List.map_append]
  have ha1 : (PolyComp.ofComposition (partToComp p₁)).blocks =
      ((PolyComp.ofComposition (partToComp p₁)).adams 1).blocks := by
    rw [PolyComp.adams_blocks]
    conv_lhs => rw [← List.map_id (PolyComp.ofComposition (partToComp p₁)).blocks]
    exact List.map_congr_left fun b _ ↦ PolyBlock.ext rfl (one_mul b.mult).symm
  have h1 : (((PolyComp.ofComposition (partToComp p₁)).blocks.filter (·.mult == r)).map
      fun b ↦ (b.deg : ℕ)) = if r = 1 then (partToComp p₁).blocks else [] := by
    rw [ha1, ← PolyComp.layerList_def, layer_adams_ofComp]
    by_cases hr : r = 1 <;> simp [hr, eq_comm]
  have h2 : ((((PolyComp.ofComposition (partToComp p₂)).adams 2).blocks.filter (·.mult == r)).map
      fun b ↦ (b.deg : ℕ)) = if r = 2 then (partToComp p₂).blocks else [] := by
    rw [← PolyComp.layerList_def, layer_adams_ofComp]; by_cases hr : r = 2 <;> simp [hr, eq_comm]
  rw [h1, h2]
  split_ifs with hr1 hr2 <;> [simp [hr1] at hr2; simp [partToComp]; simp [partToComp]; simp]
private theorem twoLayerType_of_isTypeP {d : ℕ} {τ : PolyType d} (h : τ.toPolyComp.IsTypeP) :
    twoLayerType (layerSum_isTypeP h) (τ.layerPartition 1) (τ.layerPartition 2) = τ := by
  rw [polyType_eq_iff_layerParts]; intro r; rw [twoLayerType_parts]; split_ifs with hr1 hr2
  · subst hr1; rfl
  · subst hr2; rfl
  · have hflt : τ.toPolyComp.blocks.filter (·.mult == r) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb ↦ by
        rcases h b hb with h1 | h2 <;> [simp [h1, Ne.symm hr1]; simp [h2, Ne.symm hr2]]
    simp [PolyType.layerPartition_parts, PolyComp.layerList_def, hflt]
private def layerCompToBlocks (r : ℕ+) {m : ℕ} (α : Composition m) : List PolyBlock :=
  α.blocks.pmap (fun d hd ↦ ⟨toPNat d hd, r⟩) (fun _ h ↦ α.blocks_pos h)

/-! ### Section 7.1: Total Polycompositions and OEIS A006951 -/

/-- The integer partition of `n` obtained from a polycomposition `δ` by taking each block `d^r`
to contribute `d` copies of the part `r`, so `m_r(λ) = |δ|^r|`. -/
def polyCompToPartition {n : ℕ} (δ : PolyComp n) : Nat.Partition n where
  parts := (δ.blocks.flatMap fun b ↦ List.replicate (b.deg : ℕ) (b.mult : ℕ) : List ℕ)
  parts_pos hi := by
    simp only [Multiset.mem_coe, List.mem_flatMap, List.mem_replicate] at hi
    rcases hi with ⟨b, _, _, rfl⟩; exact b.mult.pos
  parts_sum := by
    have hsum : ∀ l : List PolyBlock,
        ((l.flatMap fun b ↦ List.replicate (b.deg : ℕ) (b.mult : ℕ)) : Multiset ℕ).sum =
          (l.map PolyBlock.size).sum := fun l ↦ by
      rw [Multiset.sum_coe]; induction l with
      | nil => simp
      | cons b bs ih =>
        rw [List.flatMap_cons, List.sum_append, List.sum_replicate, smul_eq_mul, ih,
          List.map_cons, List.sum_cons, PolyBlock.size_def]
    exact (hsum δ.blocks).trans δ.sum_size

/-- Definitional description of the parts of `polyCompToPartition δ`. -/
theorem polyCompToPartition_def {n : ℕ} (δ : PolyComp n) :
    (polyCompToPartition δ).parts =
      (δ.blocks.flatMap fun b ↦ List.replicate (b.deg : ℕ) (b.mult : ℕ) : List ℕ) := by
  rw [polyCompToPartition]

/-- The multiplicity of `r` in `polyCompToPartition δ` equals the layer degree sum `δ.layerSum r`.
-/
@[simp]
theorem count_polyCompToPartition {n : ℕ} (δ : PolyComp n) (r : ℕ+) :
    (polyCompToPartition δ).parts.count (r : ℕ) = δ.layerSum r := by
  rw [polyCompToPartition_def]; exact count_flatten_replicate_block δ.blocks r

private def polyCompOfLayers {n : ℕ} (lam : Nat.Partition n)
    (f : ∀ r : lam.parts.toFinset, Composition (lam.parts.count r.1)) :
    {δ : PolyComp n // polyCompToPartition δ = lam} :=
  let rs := lam.parts.toFinset.sort (· ≤ ·)
  let slice : ℕ → List PolyBlock := fun r ↦ if hr : r ∈ lam.parts.toFinset then
    layerCompToBlocks (toPNat r (lam.parts_pos (Multiset.mem_toFinset.mp hr))) (f ⟨r, hr⟩) else []
  have hsz (r : ℕ+) {m : ℕ} (α : Composition m) :
      ((layerCompToBlocks r α).map PolyBlock.size).sum = (r : ℕ) * m := by
    have hmap : (layerCompToBlocks r α).map PolyBlock.size = α.blocks.map (· * (r : ℕ)) := by
      apply List.ext_getElem <;> simp [layerCompToBlocks, PolyBlock.size_def, toPNat]
    rw [hmap, list_sum_map_mul_right, α.blocks_sum, mul_comm]
  have hsorted : ((rs.flatMap slice).map PolyBlock.mult).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]; refine List.pairwise_flatMap.mpr ⟨fun r _ ↦ ?_,
      (lam.parts.toFinset.sortedLT_sort).pairwise.imp ?_⟩
    · dsimp only [slice]; split_ifs
      · rw [List.pairwise_iff_getElem]; intro i j _ _ _
        simp only [layerCompToBlocks, List.getElem_pmap]; exact le_rfl
      · simp
    · intro r₁ r₂ hlt b₁ hb₁ b₂ hb₂; dsimp only [slice] at hb₁ hb₂
      split_ifs at hb₁ <;> [skip; simp at hb₁]; split_ifs at hb₂ <;> [skip; simp at hb₂]
      simp only [layerCompToBlocks, List.mem_pmap] at hb₁ hb₂
      rcases hb₁ with ⟨_, _, _, rfl⟩; rcases hb₂ with ⟨_, _, _, rfl⟩
      exact (PNat.coe_le_coe _ _).mp hlt.le
  have hsum : ((rs.flatMap slice).map PolyBlock.size).sum = n := by
    have hms : ∀ l : List ℕ, ((l.flatMap slice).map PolyBlock.size).sum =
        (l.map fun r ↦ ((slice r).map PolyBlock.size).sum).sum := fun l ↦ by
      induction l with | nil => simp | cons x xs ih => simp [ih]
    rw [hms rs, show rs.map (fun r ↦ ((slice r).map PolyBlock.size).sum) =
        rs.map fun r ↦ r * lam.parts.count r from List.map_congr_left fun r hr ↦ by
          have hr' := (Finset.mem_sort _).mp hr; dsimp only [slice]; split_ifs; exact hsz _ _,
      ← Multiset.sum_coe]
    have hcoe : (rs : Multiset ℕ) = lam.parts.toFinset.val := Finset.sort_eq _ _
    change (Multiset.map (fun r ↦ r * lam.parts.count r) (rs : Multiset ℕ)).sum = n; rw [hcoe]
    change ∑ r ∈ lam.parts.toFinset, r * lam.parts.count r = n
    simpa [smul_eq_mul, mul_comm] using
      (Finset.sum_multiset_count lam.parts).symm.trans lam.parts_sum
  ⟨⟨rs.flatMap slice, hsorted, hsum⟩, by
    ext1; rw [polyCompToPartition_def]
    have hparts (r : ℕ+) {m : ℕ} (α : Composition m) :
        ((layerCompToBlocks r α).flatMap fun b ↦ List.replicate (b.deg : ℕ) (b.mult : ℕ) :
          Multiset ℕ) = Multiset.replicate m (r : ℕ) := by
      refine Multiset.ext.mpr fun x ↦ ?_; rw [Multiset.count_replicate]; split_ifs with hxr
      · subst hxr
        have hflt : (layerCompToBlocks r α).filter (·.mult == r) = layerCompToBlocks r α :=
          List.filter_eq_self.mpr fun b hb ↦ by
            simp only [layerCompToBlocks, List.mem_pmap] at hb
            rcases hb with ⟨_, _, _, rfl⟩; simp
        have hmap : ((layerCompToBlocks r α).map fun b ↦ (b.deg : ℕ)) = α.blocks := by
          apply List.ext_getElem <;> simp [layerCompToBlocks, toPNat]
        rw [count_flatten_replicate_block, hflt, hmap, α.blocks_sum]
      · rw [Multiset.count_eq_zero]
        simp only [Multiset.mem_coe, List.mem_flatMap, List.mem_replicate, layerCompToBlocks,
          List.mem_pmap]; rintro ⟨b, ⟨_, _, _, rfl⟩, _, rfl⟩; exact hxr rfl
    have hflat : ∀ l : List ℕ,
        ((l.flatMap slice).flatMap fun b ↦ List.replicate (b.deg : ℕ) (b.mult : ℕ) :
          Multiset ℕ) = (l.map fun r ↦ if r ∈ lam.parts.toFinset then
            Multiset.replicate (lam.parts.count r) r else 0).sum := fun l ↦ by
      induction l with | nil => simp | cons r xs ih =>
        rw [List.flatMap_cons, List.flatMap_append, ← Multiset.coe_add, List.map_cons,
          List.sum_cons, ih]; congr 1; dsimp only [slice]
        split_ifs <;> [exact hparts _ _; rfl]
    rw [hflat rs, show (rs.map fun r ↦ if r ∈ lam.parts.toFinset then
        Multiset.replicate (lam.parts.count r) r else 0) =
        rs.map fun r ↦ Multiset.replicate (lam.parts.count r) r from
        List.map_congr_left fun r hr ↦ by simp [(Finset.mem_sort _).mp hr], ← Multiset.sum_coe]
    have hcoe : (rs : Multiset ℕ) = lam.parts.toFinset.val := Finset.sort_eq _ _
    change (Multiset.map (fun r ↦ Multiset.replicate (lam.parts.count r) r)
      (rs : Multiset ℕ)).sum = lam.parts; rw [hcoe]
    change ∑ r ∈ lam.parts.toFinset, Multiset.replicate (lam.parts.count r) r = lam.parts
    exact Multiset.ext.mpr fun x ↦ by
      simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
        Multiset.mem_toFinset]
      split_ifs with hx <;> [rfl; exact (Multiset.count_eq_zero.mpr hx).symm]⟩

/-- Bijection between polycompositions in the `polyCompToPartition` fiber of `lam` and tuples of
compositions of the part multiplicities `lam.parts.count r` for `r ∈ lam.parts.toFinset`. -/
def polyCompFiberEquiv {n : ℕ} (lam : Nat.Partition n) :
    {δ : PolyComp n // polyCompToPartition δ = lam} ≃
      ∀ r : lam.parts.toFinset, Composition (lam.parts.count r.1) where
  toFun δ r := (δ.1.layer (toPNat r.1 (lam.parts_pos (Multiset.mem_toFinset.mp r.2)))).cast
    (by rw [← count_polyCompToPartition δ.1, δ.2]; rfl)
  invFun := polyCompOfLayers lam
  left_inv δ := by
    ext1; ext1; dsimp only [polyCompOfLayers]
    have hmem : ∀ b ∈ δ.1.blocks, (b.mult : ℕ) ∈ lam.parts.toFinset.sort (· ≤ ·) := fun b hb ↦ by
      rw [Finset.mem_sort, Multiset.mem_toFinset, ← δ.2, polyCompToPartition_def,
        Multiset.mem_coe, List.mem_flatMap]
      exact ⟨b, hb, List.mem_replicate.mpr ⟨b.deg.ne_zero, rfl⟩⟩
    conv_rhs => rw [← blocks_eq_flatMap_filter (lam.parts.toFinset.sortedLT_sort).pairwise
      δ.1.mult_sorted hmem]
    refine List.flatMap_congr fun r hr ↦ ?_; have hr' := (Finset.mem_sort _).mp hr; split_ifs
    let rp := toPNat r (lam.parts_pos (Multiset.mem_toFinset.mp hr'))
    have hflt : δ.1.blocks.filter (fun b ↦ (b.mult : ℕ) == r) =
        δ.1.blocks.filter (·.mult == rp) := by
      congr 1; ext b; by_cases hb : b.mult = rp
      · rw [hb, beq_self_eq_true]; exact beq_iff_eq.mpr rfl
      · simp [hb, show (b.mult : ℕ) ≠ r from fun h ↦ hb (PNat.eq h)]
    rw [hflt]; apply List.ext_getElem
    · simp [layerCompToBlocks, PolyComp.layer_blocks, PolyComp.layerList_def, rp]
    · intro i _ hi2
      simp only [layerCompToBlocks, List.getElem_pmap, Composition.cast_blocks,
        PolyComp.layer_blocks, PolyComp.layerList_def, List.getElem_map]
      exact PolyBlock.ext rfl (beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hi2)).2).symm
  right_inv f := by
    funext ⟨r, hr⟩; ext1; let rp := toPNat r (lam.parts_pos (Multiset.mem_toFinset.mp hr))
    change (((polyCompOfLayers lam f).1.blocks.filter (·.mult == rp)).map fun b ↦ (b.deg : ℕ)) =
      (f ⟨r, hr⟩).blocks
    have hfilt : ∀ l : List ℕ, l.Nodup → r ∈ l → (∀ y ∈ l, y ∈ lam.parts.toFinset) →
        (l.flatMap fun y ↦ if hy : y ∈ lam.parts.toFinset then layerCompToBlocks
          (toPNat y (lam.parts_pos (Multiset.mem_toFinset.mp hy))) (f ⟨y, hy⟩) else []).filter
          (·.mult == rp) = layerCompToBlocks rp (f ⟨r, hr⟩) := by
      intro l hnd hrl hsub; induction l with
      | nil => exact absurd hrl List.not_mem_nil
      | cons y ys ih =>
        simp only [List.nodup_cons] at hnd; rw [List.flatMap_cons, List.filter_append]
        have hy_mem : y ∈ lam.parts.toFinset := hsub y (by simp); split_ifs
        by_cases hyr : y = r
        · subst hyr
          have htail : (ys.flatMap fun z ↦ if hz : z ∈ lam.parts.toFinset then layerCompToBlocks
              (toPNat z (lam.parts_pos (Multiset.mem_toFinset.mp hz))) (f ⟨z, hz⟩)
              else []).filter (·.mult == rp) = [] := List.filter_eq_nil_iff.mpr fun b hb ↦ by
            simp only [List.mem_flatMap] at hb; rcases hb with ⟨z, hzys, hbz⟩
            have hz_mem := hsub z (by simp [hzys]); split_ifs at hbz
            simp only [layerCompToBlocks, List.mem_pmap] at hbz
            rcases hbz with ⟨_, _, _, rfl⟩
            have hne : toPNat z (lam.parts_pos (Multiset.mem_toFinset.mp hz_mem)) ≠ rp :=
              fun h ↦ have hyz : z = y := congrArg PNat.val h; hnd.1 (hyz ▸ hzys)
            simp [hne]
          have hhead : (layerCompToBlocks rp (f ⟨y, hy_mem⟩)).filter (·.mult == rp) =
              layerCompToBlocks rp (f ⟨y, hy_mem⟩) := List.filter_eq_self.mpr fun b hb ↦ by
            simp only [layerCompToBlocks, List.mem_pmap] at hb
            rcases hb with ⟨_, _, _, rfl⟩; simp
          rw [hhead, htail, List.append_nil]
        · have hhead : (layerCompToBlocks (toPNat y (lam.parts_pos
              (Multiset.mem_toFinset.mp hy_mem))) (f ⟨y, hy_mem⟩)).filter (·.mult == rp) = [] :=
            List.filter_eq_nil_iff.mpr fun b hb ↦ by
              simp only [layerCompToBlocks, List.mem_pmap] at hb; rcases hb with ⟨_, _, _, rfl⟩
              simp [show toPNat y (lam.parts_pos (Multiset.mem_toFinset.mp hy_mem)) ≠ rp from
                fun h ↦ hyr (congrArg PNat.val h)]
          rw [hhead, List.nil_append]
          exact ih hnd.2 ((List.mem_cons.mp hrl).resolve_left (Ne.symm hyr))
            fun z hz ↦ hsub z (by simp [hz])
    dsimp only [polyCompOfLayers]
    rw [hfilt _ (Finset.sort_nodup _ _) ((Finset.mem_sort _).mpr hr)
      fun y hy ↦ (Finset.mem_sort _).mp hy]
    apply List.ext_getElem <;> simp [layerCompToBlocks, toPNat]

/-- **Section 7.1 (OEIS A006951)**: the number of polycompositions of `n` equals
$\sum_{\lambda \in \mathrm{Par}(n)} 2^{\ell(\lambda) - \mathrm{dis}(\lambda)}$. -/
theorem card_polyComp_eq_sum_partition (n : ℕ) :
    Fintype.card (PolyComp n) =
      ∑ lam : Nat.Partition n, 2 ^ (lam.parts.card - lam.parts.toFinset.card) := by
  have hcomp : ∀ m, Fintype.card (Composition m) = 2 ^ (m - 1) := fun m ↦ by
    rw [Fintype.card_congr ((compositionEquiv m).trans (compositionAsSetEquiv m)),
      Fintype.card_finset, Fintype.card_fin]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv polyCompToPartition).symm, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Fintype.card_congr (polyCompFiberEquiv lam), Fintype.card_pi]; simp_rw [hcomp]
  rw [Finset.prod_coe_sort lam.parts.toFinset (fun r ↦ 2 ^ (lam.parts.count r - 1)),
    Finset.prod_pow_eq_pow_sum]; congr 1
  have hadd : (∑ r ∈ lam.parts.toFinset, (lam.parts.count r - 1)) + lam.parts.toFinset.card =
      lam.parts.card := by
    calc (∑ r ∈ lam.parts.toFinset, (lam.parts.count r - 1)) + lam.parts.toFinset.card
        = ∑ r ∈ lam.parts.toFinset, ((lam.parts.count r - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ r ∈ lam.parts.toFinset, lam.parts.count r := Finset.sum_congr rfl fun r hr ↦
            Nat.sub_add_cancel (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))
      _ = lam.parts.card := Multiset.toFinset_sum_count_eq lam.parts
  omega

/-! ### Section 7.2: $E$-expansion of $E^+$ and OEIS A024786 -/

/-- The number of copies of the part `2` across all integer partitions of `n` (OEIS A024786). -/
def copiesOfTwo (n : ℕ) : ℕ := ∑ lam : Nat.Partition n, lam.parts.count 2

/-- Definitional unfolding of `copiesOfTwo`. -/
theorem copiesOfTwo_def (n : ℕ) :
    copiesOfTwo n = ∑ lam : Nat.Partition n, lam.parts.count 2 := by rw [copiesOfTwo]

private def typeEToPair (d : ℕ) (τ : {τ : PolyType d // τ.toPolyComp.IsTypeE}) :
    Σ k : Fin (d / 2 + 1), Nat.Partition (d - 2 * k.1) :=
  have hsum := layerSum_isTypeP τ.2.1
  ⟨⟨τ.1.toPolyComp.layerSum 2, by omega⟩, partCast (by dsimp; omega) (τ.1.layerPartition 1)⟩
private def pairToTypeE (d : ℕ) (p : Σ k : Fin (d / 2 + 1), Nat.Partition (d - 2 * k.1)) :
    {τ : PolyType d // τ.toPolyComp.IsTypeE} :=
  have hsum : (d - 2 * p.1.1) + 2 * p.1.1 = d := by have := p.1.2; omega
  ⟨twoLayerType hsum p.2 (Nat.Partition.indiscrete p.1.1),
    ⟨twoLayerType_isTypeP hsum p.2 (Nat.Partition.indiscrete p.1.1), by
      rw [← layerPart_card, twoLayerType_parts]
      split_ifs with h1 h2
      · exact absurd h1 (by decide)
      · rcases eq_or_ne p.1.1 0 with hk0 | hk0
        · rw [hk0]; simp
        · simp [Nat.Partition.indiscrete_parts hk0]
      · exact absurd rfl h2⟩⟩

/-- Equivalence between `IsTypeE` polytypes of `d` and pairs `(k, lam)` with `2 * k ≤ d` and
`lam : Nat.Partition (d - 2 * k)`. -/
def polyTypeIsTypeEEquiv (d : ℕ) :
    {τ : PolyType d // τ.toPolyComp.IsTypeE} ≃
      Σ k : Fin (d / 2 + 1), Nat.Partition (d - 2 * k.1) where
  toFun := typeEToPair d
  invFun := pairToTypeE d
  left_inv τ := by
    ext1; rw [polyType_eq_iff_layerParts]; intro r
    have hp2 : τ.1.layerPartition 2 = Nat.Partition.indiscrete (τ.1.toPolyComp.layerSum 2) :=
      eq_indiscrete_of_card_le_one ((layerPart_card τ.1 2).trans_le τ.2.2)
    have hlhs : ((pairToTypeE d (typeEToPair d τ)).1.layerPartition r).parts = if r = 1 then
        (τ.1.layerPartition 1).parts else if r = 2 then
          (Nat.Partition.indiscrete (τ.1.toPolyComp.layerSum 2)).parts else 0 := by
      dsimp only [pairToTypeE, typeEToPair, partCast]; rw [twoLayerType_parts]
    have hrhs : (τ.1.layerPartition r).parts = if r = 1 then (τ.1.layerPartition 1).parts
        else if r = 2 then (τ.1.layerPartition 2).parts else 0 := by
      conv_lhs => rw [← twoLayerType_of_isTypeP τ.2.1]; exact twoLayerType_parts _ _ _ r
    rw [hlhs, hrhs, hp2]
  right_inv p := by
    dsimp only [typeEToPair, pairToTypeE]
    have hsum : (d - 2 * p.1.1) + 2 * p.1.1 = d := by have := p.1.2; omega
    have h2 : (twoLayerType hsum p.2 (Nat.Partition.indiscrete p.1.1)).toPolyComp.layerSum 2 =
        p.1.1 := by
      have hp := congrArg Multiset.sum
        (twoLayerType_parts hsum p.2 (Nat.Partition.indiscrete p.1.1) 2)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        (Nat.Partition.indiscrete p.1.1).parts_sum] at hp
      exact (((twoLayerType hsum p.2
        (Nat.Partition.indiscrete p.1.1)).layerPartition 2).parts_sum).symm.trans hp
    refine Sigma.ext (Fin.ext h2) (part_heq (by simp [h2]) ?_)
    simpa [partCast] using twoLayerType_parts hsum p.2 (Nat.Partition.indiscrete p.1.1) 1

/-- **Section 7.2 (OEIS A024786)**: the number of `IsTypeE` polytypes of `d` equals
$\sum_{k = 0}^{\lfloor d/2 \rfloor} p(d - 2k)$. -/
theorem card_polyType_isTypeE_eq (d : ℕ) :
    Fintype.card {τ : PolyType d // τ.toPolyComp.IsTypeE} =
      ∑ k ∈ Finset.range (d / 2 + 1), Fintype.card (Nat.Partition (d - 2 * k)) := by
  rw [Fintype.card_congr (polyTypeIsTypeEEquiv d), Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (Nat.Partition (d - 2 * k))) (d / 2 + 1)]

/-- **Section 7.2 (OEIS A024786)**: `copiesOfTwo n` equals $\sum_{k=1}^{\lfloor n/2 \rfloor}
p(n - 2k)$. -/
theorem copiesOfTwo_eq_sum (n : ℕ) :
    copiesOfTwo n = ∑ k ∈ Finset.Icc 1 (n / 2), Fintype.card (Nat.Partition (n - 2 * k)) := by
  rw [copiesOfTwo_def]
  have hcount : ∀ lam : Nat.Partition n, lam.parts.count 2 =
      ∑ k ∈ Finset.Icc 1 (n / 2), if k ≤ lam.parts.count 2 then 1 else 0 := fun lam ↦ by
    have hsub : Multiset.replicate (lam.parts.count 2) 2 ≤ lam.parts :=
      Multiset.le_iff_count.mpr fun x ↦ by
        rw [Multiset.count_replicate]
        split_ifs with hx <;> [exact hx ▸ le_rfl; exact Nat.zero_le _]
    have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, lam.parts_sum] at hs
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      show (Finset.Icc 1 (n / 2)).filter (· ≤ lam.parts.count 2) =
        Finset.Icc 1 (lam.parts.count 2) from by ext k; simp; omega, Nat.card_Icc]; omega
  rw [Finset.sum_congr rfl fun lam _ ↦ hcount lam, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
    ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun lam ↦
        have hsub : Multiset.replicate k 2 ≤ lam.1.parts := Multiset.le_iff_count.mpr fun x ↦ by
          rw [Multiset.count_replicate]
          split_ifs with hx <;> [exact hx ▸ (Finset.mem_filter.mp lam.2).2; exact Nat.zero_le _]
        ⟨lam.1.parts - Multiset.replicate k 2,
          fun {x} hmem ↦ lam.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hmem), by
            have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, lam.1.parts_sum] at hadd
            omega⟩
      invFun := fun μ ↦
        ⟨⟨μ.parts + Multiset.replicate k 2, fun {x} hx ↦ (Multiset.mem_add.mp hx).elim μ.parts_pos
            fun h2 ↦ by rw [Multiset.eq_of_mem_replicate h2]; decide,
          by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.parts_sum]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Multiset.count_add, Multiset.count_replicate]
            split_ifs with h <;> [omega; exact absurd rfl h]⟩⟩
      left_inv := fun lam ↦ by
        ext1; ext1; exact Multiset.sub_add_cancel (Multiset.le_iff_count.mpr fun x ↦ by
          rw [Multiset.count_replicate]
          split_ifs with hx <;> [exact hx ▸ (Finset.mem_filter.mp lam.2).2; exact Nat.zero_le _])
      right_inv := fun μ ↦ by ext1; exact Multiset.add_sub_cancel_right }

/-- **Section 7.2 (OEIS A024786)**: `T_E(d) = p(d) + copiesOfTwo d`. -/
theorem card_polyType_isTypeE_eq_add_copiesOfTwo (d : ℕ) :
    Fintype.card {τ : PolyType d // τ.toPolyComp.IsTypeE} =
      Fintype.card (Nat.Partition d) + copiesOfTwo d := by
  rw [card_polyType_isTypeE_eq, copiesOfTwo_eq_sum]
  have hsplit : Finset.range (d / 2 + 1) = insert 0 (Finset.Icc 1 (d / 2)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]; simp

/-- **Section 7.2 (OEIS A024786)**: `T_E(d) = copiesOfTwo (d + 2)`. -/
theorem card_polyType_isTypeE_eq_copiesOfTwo (d : ℕ) :
    Fintype.card {τ : PolyType d // τ.toPolyComp.IsTypeE} = copiesOfTwo (d + 2) := by
  rw [card_polyType_isTypeE_eq, copiesOfTwo_eq_sum, show (d + 2) / 2 = d / 2 + 1 by omega]
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ by omega)
    (fun b hb ↦ ?_) (fun k _ ↦ congrArg (fun m ↦ Fintype.card (Nat.Partition m)) (by omega))
  · simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
  · simp only [Finset.mem_Icc] at hb; exact ⟨b - 1, by simp; omega, by omega⟩

/-! ### Section 7.3: $H$-expansion of $E^+$ and OEIS A025065 -/

/-- A partition `lam` of `d` is palindromic (OEIS A025065) if its parts can be arranged into a
palindromic composition `α` (`α.blocks.reverse = α.blocks`). -/
def IsPalindromicPartition {d : ℕ} (lam : Nat.Partition d) : Prop :=
  ∃ α : Composition d, Nat.Partition.ofComposition d α = lam ∧ α.blocks.reverse = α.blocks

/-- Definitional unfolding of `IsPalindromicPartition`. -/
theorem isPalindromicPartition_def {d : ℕ} (lam : Nat.Partition d) :
    IsPalindromicPartition lam ↔
      ∃ α : Composition d,
        Nat.Partition.ofComposition d α = lam ∧ α.blocks.reverse = α.blocks := by
  rw [IsPalindromicPartition]

private def oddMultSet (s : Multiset ℕ) : Finset ℕ := s.toFinset.filter fun m ↦ Odd (s.count m)
private def halfParts (s : Multiset ℕ) : Multiset ℕ :=
  ∑ m ∈ s.toFinset, Multiset.replicate (s.count m / 2) m
private def midPart (s : Multiset ℕ) : ℕ :=
  if hS : (oddMultSet s).Nonempty then (oddMultSet s).min' hS else 0
private theorem indiscrete_midPart_parts {s : Multiset ℕ} (hs : ∀ {x}, x ∈ s → 0 < x) :
    (Nat.Partition.indiscrete (midPart s)).parts =
      if hS : (oddMultSet s).Nonempty then ({(oddMultSet s).min' hS} : Multiset ℕ) else 0 := by
  by_cases hS : (oddMultSet s).Nonempty
  · rw [show midPart s = (oddMultSet s).min' hS by simp [midPart, hS], dite_eq_left hS]
    exact Nat.Partition.indiscrete_parts
      (hs (Multiset.mem_toFinset.mp (Finset.filter_subset _ _ ((oddMultSet s).min'_mem hS)))).ne'
  · rw [show midPart s = 0 by simp [midPart, hS]]; simp [hS]
private theorem palin_parts_decomp {s : Multiset ℕ} (hs : ∀ {x}, x ∈ s → 0 < x)
    (hodd : (oddMultSet s).card ≤ 1) :
    (Nat.Partition.indiscrete (midPart s)).parts + (halfParts s + halfParts s) = s := by
  rw [indiscrete_midPart_parts hs]; refine Multiset.ext.mpr fun x ↦ ?_
  have hsingle : (if hS : (oddMultSet s).Nonempty then
      ({(oddMultSet s).min' hS} : Multiset ℕ) else 0).count x =
      if x ∈ oddMultSet s then 1 else 0 := by
    by_cases hS : (oddMultSet s).Nonempty
    · rw [dite_eq_left hS]; by_cases hx : x ∈ oddMultSet s
      · rcases Finset.card_eq_one.mp (le_antisymm hodd (Finset.card_pos.mpr hS)) with ⟨a, ha⟩
        have h1 : (oddMultSet s).min' hS = a :=
          Finset.mem_singleton.mp (ha ▸ (oddMultSet s).min'_mem hS)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, h1,
          show x = a from Finset.mem_singleton.mp (ha ▸ hx)]; simp
      · simp [hx, show x ≠ (oddMultSet s).min' hS from fun h ↦ hx (h ▸ (oddMultSet s).min'_mem hS)]
    · simp [hS, show x ∉ oddMultSet s from fun h ↦ hS ⟨x, h⟩]
  simp only [Multiset.count_add, hsingle, halfParts, Multiset.count_sum',
    Multiset.count_replicate, Finset.sum_ite_eq', Multiset.mem_toFinset]
  split_ifs with hxS hx hx2
  · have := Nat.odd_iff.mp (Finset.mem_filter.mp hxS).2; omega
  · exact absurd (Multiset.mem_toFinset.mp (Finset.filter_subset _ _ hxS)) hx
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp fun ho ↦
      hxS (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx2, ho⟩); omega
  · exact (Multiset.count_eq_zero.mpr hx2).symm

/-- **Section 7.3 (OEIS A025065)**: a partition `lam` is palindromic if and only if at most one
distinct part of `lam` occurs with odd multiplicity. -/
theorem isPalindromicPartition_iff_count_odd_le_one {d : ℕ} (lam : Nat.Partition d) :
    IsPalindromicPartition lam ↔
      (lam.parts.toFinset.filter fun m ↦ Odd (lam.parts.count m)).card ≤ 1 := by
  have hrev_odd : ∀ {l : List ℕ}, l.reverse = l →
      (l.toFinset.filter fun m ↦ Odd (l.count m)).card ≤ 1 := by
    intro l hrev
    suffices h : ∀ n (l : List ℕ), l.length ≤ n → l.reverse = l →
        (l.toFinset.filter fun m ↦ Odd (l.count m)).card ≤ 1 from h l.length l le_rfl hrev
    intro n; induction n with
    | zero => intro l hl _; simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
    | succ n ih =>
      intro l hlen hrev; cases l with
      | nil => simp
      | cons a l' =>
        cases hlast : l'.reverse with
        | nil =>
          have hl' : l' = [] := List.reverse_eq_nil_iff.mp hlast; subst hl'
          have hsub : ([a].toFinset.filter fun m ↦ Odd ([a].count m)) ⊆ {a} := fun x hx ↦ by
            simp only [Finset.mem_filter, List.mem_toFinset, List.mem_singleton,
              Finset.mem_singleton] at hx ⊢; exact hx.1
          exact (Finset.card_le_card hsub).trans (by simp)
        | cons b mid_rev =>
          let mid := mid_rev.reverse
          have hl' : l' = mid ++ [b] := by simpa [mid] using congrArg List.reverse hlast
          have hab : a = b := by
            have h1 := congrArg List.head? hrev; simp [hl'] at h1; exact h1.symm
          subst hab
          have hmid_rev : mid.reverse = mid := by
            have hrev' := hrev
            rw [hl', List.reverse_cons, List.reverse_append, List.reverse_singleton,
              List.singleton_append, List.cons_append, List.cons.injEq] at hrev'
            exact List.append_cancel_right hrev'.2
          have hmid_len : mid.length ≤ n := by
            rw [hl'] at hlen; simp only [List.length_cons, List.length_append] at hlen; omega
          have hcount : ∀ x, (a :: l').count x = mid.count x + if a = x then 2 else 0 :=
            fun x ↦ by rw [hl', List.count_cons, List.count_append]
                       by_cases hax : a = x <;> [subst hax; skip] <;> simp [*]
          have heq_flt : ((a :: l').toFinset.filter fun m ↦ Odd ((a :: l').count m)) =
              (mid.toFinset.filter fun m ↦ Odd (mid.count m)) := by
            ext x; simp only [Finset.mem_filter, List.mem_toFinset, hcount]
            refine ⟨fun ⟨_, hodd⟩ ↦ ?_, fun ⟨hx, hodd⟩ ↦ ?_⟩
            · have hodd' : Odd (mid.count x) := by
                split_ifs at hodd
                · obtain ⟨k, _⟩ := hodd; exact ⟨k - 1, by omega⟩
                · simpa using hodd
              exact ⟨List.count_pos_iff.mp hodd'.pos, hodd'⟩
            · refine ⟨List.mem_cons_of_mem a (hl' ▸ List.mem_append_left _ hx), ?_⟩
              split_ifs
              · obtain ⟨k, _⟩ := hodd; exact ⟨k + 1, by omega⟩
              · simpa using hodd
          rw [heq_flt]; exact ih mid hmid_len hmid_rev
  rw [isPalindromicPartition_def]; refine ⟨fun ⟨α, hα, hrev⟩ ↦ ?_, fun hle ↦ ?_⟩
  · subst hα; simpa [Nat.Partition.ofComposition_parts] using hrev_odd hrev
  · let mid : List ℕ :=
      if hS : (oddMultSet lam.parts).Nonempty then [(oddMultSet lam.parts).min' hS] else []
    have hmid_rev : mid.reverse = mid := by dsimp only [mid]; split_ifs <;> simp
    let halfList := (halfParts lam.parts).sort (· ≥ ·)
    let blocks := halfList ++ mid ++ halfList.reverse
    have hblocks_coe : (blocks : Multiset ℕ) = lam.parts := by
      have hhalf_coe : (halfList : Multiset ℕ) = halfParts lam.parts := Multiset.sort_eq _ _
      have hmid_coe : (mid : Multiset ℕ) =
          (Nat.Partition.indiscrete (midPart lam.parts)).parts := by
        rw [indiscrete_midPart_parts lam.parts_pos]; dsimp only [mid]; split_ifs <;> simp
      calc (blocks : Multiset ℕ)
          = ((halfList : Multiset ℕ) + (mid : Multiset ℕ)) + (halfList.reverse : Multiset ℕ) := by
            dsimp only [blocks]; rw [← Multiset.coe_add, ← Multiset.coe_add]
        _ = (mid : Multiset ℕ) + (halfParts lam.parts + halfParts lam.parts) := by
            rw [Multiset.coe_reverse, hhalf_coe]; ac_rfl
        _ = lam.parts := hmid_coe ▸ palin_parts_decomp lam.parts_pos hle
    exact ⟨⟨blocks, fun {x} hx ↦ lam.parts_pos (hblocks_coe ▸ Multiset.mem_coe.mpr hx),
      by rw [← Multiset.sum_coe, hblocks_coe, lam.parts_sum]⟩,
      Nat.Partition.ext (by simp [hblocks_coe]), by simp [blocks, List.append_assoc, hmid_rev]⟩

/-- Computable `DecidablePred` instance for `IsPalindromicPartition`. -/
instance instDecidablePredIsPalindromicPartition (d : ℕ) :
    DecidablePred (IsPalindromicPartition (d := d)) := fun lam ↦
  decidable_of_iff _ (isPalindromicPartition_iff_count_odd_le_one lam).symm

private def typeHToPalin (d : ℕ) (τ : {τ : PolyType d // τ.toPolyComp.IsTypeH}) :
    {lam : Nat.Partition d // IsPalindromicPartition lam} :=
  have hsum := layerSum_isTypeP τ.2.1
  let parts : Multiset ℕ := (τ.1.layerPartition 1).parts + 2 • (τ.1.layerPartition 2).parts
  have hpos : ∀ {x}, x ∈ parts → 0 < x := fun {x} hx ↦ by
    rcases Multiset.mem_add.mp hx with h1 | h2
    · exact (τ.1.layerPartition 1).parts_pos h1
    · rw [two_nsmul] at h2
      rcases Multiset.mem_add.mp h2 with ha | ha <;> exact (τ.1.layerPartition 2).parts_pos ha
  let lam : Nat.Partition d := ⟨parts, hpos, by simpa [parts, two_nsmul, Multiset.sum_add,
    two_mul, (τ.1.layerPartition 1).parts_sum, (τ.1.layerPartition 2).parts_sum] using hsum⟩
  ⟨lam, by
    rw [isPalindromicPartition_iff_count_odd_le_one]
    have h1_card := (layerPart_card τ.1 1).trans_le τ.2.2
    have hsub : oddMultSet lam.parts ⊆ (τ.1.layerPartition 1).parts.toFinset := fun m hm ↦ by
      simp only [oddMultSet, Finset.mem_filter, Multiset.mem_toFinset, lam, parts,
        Multiset.count_add, two_nsmul] at hm
      obtain ⟨k, hk⟩ := hm.2
      have hodd : Odd ((τ.1.layerPartition 1).parts.count m) :=
        ⟨k - (τ.1.layerPartition 2).parts.count m, by omega⟩
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hodd.pos)
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans h1_card)⟩
private def palinToTypeH (d : ℕ) (lam : {lam : Nat.Partition d // IsPalindromicPartition lam}) :
    {τ : PolyType d // τ.toPolyComp.IsTypeH} :=
  have hpal := (isPalindromicPartition_iff_count_odd_le_one lam.1).mp lam.2
  let p1 := Nat.Partition.indiscrete (midPart lam.1.parts)
  let p2 : Nat.Partition (halfParts lam.1.parts).sum := ⟨halfParts lam.1.parts, fun {x} hx ↦ by
    have hc : 0 < (halfParts lam.1.parts).count x := Multiset.count_pos.mpr hx
    simp only [halfParts, Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
      Multiset.mem_toFinset] at hc
    split_ifs at hc with hm <;> [exact lam.1.parts_pos hm; simp at hc], rfl⟩
  have hsum : midPart lam.1.parts + 2 * (halfParts lam.1.parts).sum = d := by
    have heq := congrArg Multiset.sum (palin_parts_decomp lam.1.parts_pos hpal)
    rw [Multiset.sum_add, Multiset.sum_add, p1.parts_sum, lam.1.parts_sum] at heq; omega
  ⟨twoLayerType hsum p1 p2, ⟨twoLayerType_isTypeP hsum p1 p2, by
    rw [← layerPart_card, twoLayerType_parts]
    simp only [↓reduceIte, p1, indiscrete_midPart_parts lam.1.parts_pos]; split_ifs <;> simp⟩⟩

/-- Bijection between `IsTypeH` polytypes of `d` and palindromic partitions of `d`. -/
def polyTypeIsTypeHEquivPalindromic (d : ℕ) :
    {τ : PolyType d // τ.toPolyComp.IsTypeH} ≃
      {lam : Nat.Partition d // IsPalindromicPartition lam} where
  toFun := typeHToPalin d
  invFun := palinToTypeH d
  left_inv τ := by
    ext1; rw [polyType_eq_iff_layerParts]; intro r
    let lam := typeHToPalin d τ; let p1 := τ.1.layerPartition 1; let p2 := τ.1.layerPartition 2
    have hparts_def : lam.1.parts = p1.parts + 2 • p2.parts := rfl
    have hp1_card : p1.parts.card ≤ 1 := (layerPart_card τ.1 1).trans_le τ.2.2
    have hcount_parts : ∀ m, lam.1.parts.count m = p1.parts.count m + 2 * p2.parts.count m :=
      fun m ↦ by simp [hparts_def, Multiset.count_add, two_nsmul, two_mul]
    have hodd_S : oddMultSet lam.1.parts = p1.parts.toFinset := by
      ext m; simp only [oddMultSet, Finset.mem_filter, Multiset.mem_toFinset, hcount_parts]
      refine ⟨fun ⟨_, k, hk⟩ ↦ ?_, fun hm ↦ ?_⟩
      · have hm1 : Odd (p1.parts.count m) := ⟨k - p2.parts.count m, by omega⟩
        exact Multiset.count_pos.mp hm1.pos
      · have hc1 : p1.parts.count m = 1 := le_antisymm
          ((Multiset.count_le_card m p1.parts).trans hp1_card) (Multiset.count_pos.mpr hm)
        exact ⟨hparts_def ▸ Multiset.mem_add.mpr (Or.inl hm), ⟨p2.parts.count m, by omega⟩⟩
    have hhalf_eq : halfParts lam.1.parts = p2.parts := by
      refine Multiset.ext.mpr fun m ↦ ?_
      simp only [halfParts, Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
        Multiset.mem_toFinset, hcount_parts]; split_ifs with hm
      · have hc1 : p1.parts.count m ≤ 1 := (Multiset.count_le_card m p1.parts).trans hp1_card
        omega
      · exact (Multiset.count_eq_zero.mpr fun h ↦ hm (hparts_def ▸ Multiset.mem_add.mpr
          (Or.inr (by rw [two_nsmul]; exact Multiset.mem_add.mpr (Or.inl h))))).symm
    have hp1_ind : (Nat.Partition.indiscrete (midPart lam.1.parts)).parts = p1.parts := by
      rw [indiscrete_midPart_parts lam.1.parts_pos]; by_cases hp1_nil : p1.parts = 0
      · simp [show ¬ (oddMultSet lam.1.parts).Nonempty by rw [hodd_S, hp1_nil]; simp, hp1_nil]
      · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hp1_nil
        have hne : (oddMultSet lam.1.parts).Nonempty := ⟨a, hodd_S ▸ Multiset.mem_toFinset.mpr ha⟩
        rcases Multiset.card_eq_one.mp
          (le_antisymm hp1_card (Multiset.card_pos.mpr hp1_nil)) with ⟨b, hb⟩
        have hp1_eq : p1.parts = {a} := (Multiset.mem_singleton.mp (hb ▸ ha)) ▸ hb
        have hm : (oddMultSet lam.1.parts).min' hne = a := by
          simpa [hp1_eq] using
            (hodd_S ▸ (oddMultSet lam.1.parts).min'_mem hne : _ ∈ p1.parts.toFinset)
        simp [hne, hm, hp1_eq]
    have hinv : ((palinToTypeH d lam).1.layerPartition r).parts =
        if r = 1 then (Nat.Partition.indiscrete (midPart lam.1.parts)).parts
        else if r = 2 then halfParts lam.1.parts else 0 := by
      dsimp only [palinToTypeH]; rw [twoLayerType_parts]
    have hrhs : (τ.1.layerPartition r).parts =
        if r = 1 then p1.parts else if r = 2 then p2.parts else 0 := by
      conv_lhs => rw [← twoLayerType_of_isTypeP τ.2.1]; exact twoLayerType_parts _ _ _ r
    rw [hinv, hrhs, hp1_ind, hhalf_eq]
  right_inv lam := by
    ext1; ext1; have hpal := (isPalindromicPartition_iff_count_odd_le_one lam.1).mp lam.2
    change ((palinToTypeH d lam).1.layerPartition 1).parts +
      2 • ((palinToTypeH d lam).1.layerPartition 2).parts = lam.1.parts
    have h1 : ((palinToTypeH d lam).1.layerPartition 1).parts =
        (Nat.Partition.indiscrete (midPart lam.1.parts)).parts := by
      dsimp only [palinToTypeH]; rw [twoLayerType_parts]; simp
    have h2 : ((palinToTypeH d lam).1.layerPartition 2).parts = halfParts lam.1.parts := by
      dsimp only [palinToTypeH]; rw [twoLayerType_parts]
      split_ifs with hc1 hc2 <;> [exact absurd hc1 (by decide); rfl; exact absurd rfl hc2]
    rw [h1, h2, two_nsmul]; exact palin_parts_decomp lam.1.parts_pos hpal

/-- **Section 7.3 (OEIS A025065)**: the number of `IsTypeH` polytypes of `d` equals the number
of palindromic partitions of `d`. -/
theorem card_polyType_isTypeH_eq_palindromic (d : ℕ) :
    Fintype.card {τ : PolyType d // τ.toPolyComp.IsTypeH} =
      Fintype.card {lam : Nat.Partition d // IsPalindromicPartition lam} :=
  Fintype.card_congr (polyTypeIsTypeHEquivPalindromic d)

/-! ### Section 7.4: $P$-expansion of $E^+$ and OEIS A002513 -/

/-- A cubic partition of `d` (OEIS A002513): a pair `(unmarked, marked)` of integer partitions
whose sizes sum to `d`, such that every part of `marked` is even. -/
@[ext]
structure CubicPartition (d : ℕ) where
  /-- Size of the unmarked partition. -/
  unmarkedSum : ℕ
  /-- Size of the marked partition. -/
  markedSum : ℕ
  /-- Total size equals `d`. -/
  sum_eq : unmarkedSum + markedSum = d
  /-- Partition of unmarked parts. -/
  unmarked : Nat.Partition unmarkedSum
  /-- Partition of marked (even) parts. -/
  marked : Nat.Partition markedSum
  /-- Every marked part is even. -/
  marked_even : ∀ m ∈ marked.parts, Even m
  deriving DecidableEq

/-- Equivalence realizing `CubicPartition d` as a finite subtype of pairs of partitions. -/
def cubicPartitionSubtypeEquiv (d : ℕ) :
    CubicPartition d ≃
      {p : Σ a : Fin (d + 1), Nat.Partition a.1 × Nat.Partition (d - a.1) //
        ∀ m ∈ p.2.2.parts, Even m} where
  toFun c :=
    have hsum := c.sum_eq
    ⟨⟨⟨c.unmarkedSum, by omega⟩, (c.unmarked, partCast (by dsimp; omega) c.marked)⟩,
      c.marked_even⟩
  invFun p := ⟨p.1.1.1, d - p.1.1.1, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp p.1.1.2),
    p.1.2.1, p.1.2.2, p.2⟩
  left_inv c := by
    rcases c with ⟨u, m, h, um, mk, he⟩; have hm : d - u = m := by omega
    ext <;> [rfl; exact hm; exact HEq.rfl; exact part_heq hm rfl]
  right_inv p := by ext1; refine Sigma.ext rfl (heq_of_eq ?_); ext1 <;> [rfl; (ext1; rfl)]

instance instFintypeCubicPartition (d : ℕ) : Fintype (CubicPartition d) :=
  Fintype.ofEquiv _ (cubicPartitionSubtypeEquiv d).symm

private def cubicToType (d : ℕ) (c : CubicPartition d) :
    {τ : PolyType d // τ.toPolyComp.IsTypeP} :=
  let mu : Nat.Partition (c.markedSum / 2) :=
    ⟨c.marked.parts.map (· / 2), fun {m} hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨k, hk, rfl⟩
        obtain ⟨j, hj⟩ := c.marked_even k hk; have := c.marked.parts_pos hk; omega, by
      have hmap : c.marked.parts.map (fun k ↦ 2 * (k / 2)) = c.marked.parts := by
        conv_rhs => rw [← Multiset.map_id' c.marked.parts]
        exact Multiset.map_congr rfl fun k hk ↦ by obtain ⟨j, _⟩ := c.marked_even k hk; omega
      have hs := congrArg Multiset.sum hmap
      rw [Multiset.sum_map_mul_left, c.marked.parts_sum] at hs; omega⟩
  have hsum : c.unmarkedSum + 2 * (c.markedSum / 2) = d := by
    have hdiv : ∀ s : Multiset ℕ, (∀ m ∈ s, Even m) → Even s.sum := fun s hs ↦ by
      induction s using Multiset.induction with
      | empty => exact ⟨0, rfl⟩
      | cons a s ih =>
        rw [Multiset.sum_cons]
        exact (hs a (Multiset.mem_cons_self _ _)).add
          (ih fun m hm ↦ hs m (Multiset.mem_cons_of_mem hm))
    obtain ⟨j, _⟩ := c.marked.parts_sum ▸ hdiv c.marked.parts c.marked_even
    have hc := c.sum_eq; omega
  ⟨twoLayerType hsum c.unmarked mu, twoLayerType_isTypeP hsum c.unmarked mu⟩
private def typeToCubic (d : ℕ) (τ : {τ : PolyType d // τ.toPolyComp.IsTypeP}) :
    CubicPartition d :=
  let p2 := τ.1.layerPartition 2
  ⟨τ.1.toPolyComp.layerSum 1, 2 * τ.1.toPolyComp.layerSum 2, layerSum_isTypeP τ.2,
    τ.1.layerPartition 1, ⟨p2.parts.map (2 * ·), fun {m} hm ↦ by
      rcases Multiset.mem_map.mp hm with ⟨k, hk, rfl⟩
      exact Nat.mul_pos (by decide) (p2.parts_pos hk), by
        rw [show (p2.parts.map fun x ↦ 2 * x).sum = 2 * (p2.parts.map fun x ↦ x).sum from
          Multiset.sum_map_mul_left, Multiset.map_id', p2.parts_sum]⟩,
    fun m hm ↦ by
      rcases Multiset.mem_map.mp (show m ∈ p2.parts.map (2 * ·) from hm) with ⟨k, _, rfl⟩
      exact ⟨k, by ring⟩⟩

/-- Bijection between `IsTypeP` polytypes of `d` and `CubicPartition d`. -/
def polyTypeIsTypePEquivCubic (d : ℕ) :
    {τ : PolyType d // τ.toPolyComp.IsTypeP} ≃ CubicPartition d where
  toFun := typeToCubic d
  invFun := cubicToType d
  left_inv τ := by
    ext1; rw [polyType_eq_iff_layerParts]; intro r
    have hlhs : ((cubicToType d (typeToCubic d τ)).1.layerPartition r).parts = if r = 1 then
        (τ.1.layerPartition 1).parts else if r = 2 then
          ((τ.1.layerPartition 2).parts.map (2 * ·)).map (· / 2) else 0 := by
      dsimp only [cubicToType, typeToCubic]; rw [twoLayerType_parts]
    have hrhs : (τ.1.layerPartition r).parts = if r = 1 then (τ.1.layerPartition 1).parts
        else if r = 2 then (τ.1.layerPartition 2).parts else 0 := by
      conv_lhs => rw [← twoLayerType_of_isTypeP τ.2]; exact twoLayerType_parts _ _ _ r
    rw [hlhs, hrhs]; split_ifs <;> simp [Multiset.map_map]
  right_inv c := by
    have h1 : ((cubicToType d c).1.layerPartition 1).parts = c.unmarked.parts := by
      dsimp only [cubicToType]; rw [twoLayerType_parts]; simp
    have h2 : ((cubicToType d c).1.layerPartition 2).parts = c.marked.parts.map (· / 2) := by
      dsimp only [cubicToType]; rw [twoLayerType_parts]
      split_ifs with hc1 hc2 <;> [exact absurd hc1 (by decide); rfl; exact absurd rfl hc2]
    have hs1 : (cubicToType d c).1.toPolyComp.layerSum 1 = c.unmarkedSum :=
      (((cubicToType d c).1.layerPartition 1).parts_sum).symm.trans
        ((congrArg Multiset.sum h1).trans c.unmarked.parts_sum)
    have hmap : c.marked.parts.map (fun k ↦ 2 * (k / 2)) = c.marked.parts := by
      conv_rhs => rw [← Multiset.map_id' c.marked.parts]
      exact Multiset.map_congr rfl fun k hk ↦ by obtain ⟨j, _⟩ := c.marked_even k hk; omega
    have hs2 : 2 * (cubicToType d c).1.toPolyComp.layerSum 2 = c.markedSum := by
      rw [← ((cubicToType d c).1.layerPartition 2).parts_sum, h2,
        ← Multiset.sum_map_mul_left, hmap, c.marked.parts_sum]
    have hmk : Multiset.map (2 * ·) ((cubicToType d c).1.layerPartition 2).parts =
        c.marked.parts := by rw [h2, Multiset.map_map]; simpa [Function.comp_def] using hmap
    ext <;> [exact hs1; exact hs2; exact part_heq hs1 h1; exact part_heq hs2 hmk]

/-- **Section 7.4 (OEIS A002513)**: the number of `IsTypeP` polytypes of `d` equals the number of
cubic partitions of `d`. -/
theorem card_polyType_isTypeP_eq_cubicPartition (d : ℕ) :
    Fintype.card {τ : PolyType d // τ.toPolyComp.IsTypeP} = Fintype.card (CubicPartition d) :=
  Fintype.card_congr (polyTypeIsTypePEquivCubic d)

/-! ### Section 7.5: $E^+$-expansion of $H$ and OEIS A018819 -/

/-- A partition `lam` of `d` is binary (OEIS A018819) if every part of `lam` is a power of `2`. -/
def IsBinaryPartition {d : ℕ} (lam : Nat.Partition d) : Prop :=
  ∀ m ∈ lam.parts, ∃ k : ℕ, m = 2 ^ k

/-- Definitional unfolding of `IsBinaryPartition`. -/
theorem isBinaryPartition_def {d : ℕ} (lam : Nat.Partition d) :
    IsBinaryPartition lam ↔ ∀ m ∈ lam.parts, ∃ k : ℕ, m = 2 ^ k := by rw [IsBinaryPartition]

/-- Bounded existential characterization of `IsBinaryPartition`. -/
theorem isBinaryPartition_iff_bounded {d : ℕ} (lam : Nat.Partition d) :
    IsBinaryPartition lam ↔ ∀ m ∈ lam.parts, ∃ k ≤ m, m = 2 ^ k := by
  rw [isBinaryPartition_def]; refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · rcases h m hm with ⟨k, rfl⟩; exact ⟨k, (Nat.lt_pow_self (by decide : 1 < 2)).le, rfl⟩
  · rcases h m hm with ⟨k, _, hk⟩; exact ⟨k, hk⟩

/-- Computable `DecidablePred` instance for `IsBinaryPartition`. -/
instance instDecidablePredIsBinaryPartition (d : ℕ) :
    DecidablePred (IsBinaryPartition (d := d)) := fun lam ↦
  decidable_of_iff _ (isBinaryPartition_iff_bounded lam).symm

/-- A polycomposition is dyadic iff its associated partition is binary. -/
theorem isDyadic_iff_isBinaryPartition {n : ℕ} (δ : PolyComp n) :
    δ.IsDyadic ↔ IsBinaryPartition (polyCompToPartition δ) := by
  rw [PolyComp.isDyadic_iff_exists_pow, isBinaryPartition_def]
  refine ⟨fun h m hm ↦ ?_, fun h b hb ↦ h (b.mult : ℕ) ?_⟩
  · rw [polyCompToPartition_def, Multiset.mem_coe, List.mem_flatMap] at hm
    rcases hm with ⟨b, hb, hrep⟩; rw [List.mem_replicate] at hrep; exact hrep.2 ▸ h b hb
  · rw [polyCompToPartition_def, Multiset.mem_coe, List.mem_flatMap]
    exact ⟨b, hb, List.mem_replicate.mpr ⟨b.deg.ne_zero, rfl⟩⟩
private theorem psort_toPartition {n : ℕ} (δ : PolyComp n) :
    polyCompToPartition (psort δ).toPolyComp = polyCompToPartition δ := by
  ext1; refine Multiset.ext.mpr fun x ↦ ?_
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hz : ∀ γ : PolyComp n, (polyCompToPartition γ).parts.count 0 = 0 := fun γ ↦
      Multiset.count_eq_zero.mpr fun h ↦ (Nat.lt_irrefl 0) ((polyCompToPartition γ).parts_pos h)
    rw [hz, hz]
  · exact (count_polyCompToPartition (psort δ).toPolyComp (toPNat x hx)).trans
      ((psort_layerSum δ (toPNat x hx)).trans (count_polyCompToPartition δ (toPNat x hx)).symm)
private def polyTypeOfLayers {n : ℕ} (lam : Nat.Partition n)
    (f : ∀ r : lam.parts.toFinset, Nat.Partition (lam.parts.count r.1)) :
    {τ : PolyType n // polyCompToPartition τ.toPolyComp = lam} :=
  let δ := polyCompOfLayers lam (fun r ↦ partToComp (f r))
  ⟨psort δ.1, (psort_toPartition δ.1).trans δ.2⟩
private theorem layerList_eq_nil_of_layerSum_zero {n : ℕ} {δ : PolyComp n} {r : ℕ+}
    (h : δ.layerSum r = 0) : δ.layerList r = [] := by
  cases hl : δ.layerList r with
  | nil => rfl
  | cons a as =>
    have := δ.layerList_pos r (hl ▸ List.mem_cons_self)
    rw [PolyComp.layerSum_def, hl, List.sum_cons] at h; omega
private theorem polyTypeOfLayers_parts {n : ℕ} (lam : Nat.Partition n)
    (f : ∀ r : lam.parts.toFinset, Nat.Partition (lam.parts.count r.1)) (r : ℕ+) :
    ((polyTypeOfLayers lam f).1.layerPartition r).parts =
      if hr : (r : ℕ) ∈ lam.parts.toFinset then (f ⟨(r : ℕ), hr⟩).parts else 0 := by
  dsimp only [polyTypeOfLayers]
  rw [psort_layer_parts, Nat.Partition.ofComposition_parts, PolyComp.layer_blocks]
  split_ifs with hr
  · have hright := congrArg Composition.blocks (congrFun
      ((polyCompFiberEquiv lam).right_inv fun s ↦ partToComp (f s)) ⟨(r : ℕ), hr⟩)
    have heq_r : toPNat (r : ℕ) (lam.parts_pos (Multiset.mem_toFinset.mp hr)) = r := PNat.eq rfl
    rw [show (polyCompOfLayers lam fun s ↦ partToComp (f s)).1.layerList r =
        (partToComp (f ⟨(r : ℕ), hr⟩)).blocks by simpa [polyCompFiberEquiv, heq_r] using hright]
    exact Multiset.sort_eq _ _
  · have hzero : (polyCompOfLayers lam (fun s ↦ partToComp (f s))).1.layerSum r = 0 := by
      rw [← count_polyCompToPartition, (polyCompOfLayers lam _).2]
      exact Multiset.count_eq_zero.mpr (fun h ↦ hr (Multiset.mem_toFinset.mpr h))
    simp [layerList_eq_nil_of_layerSum_zero hzero]

/-- Bijection between `PolyType n` in the `polyCompToPartition` fiber of `lam` and tuples of
partitions of the part multiplicities `lam.parts.count r` for `r ∈ lam.parts.toFinset`. -/
def polyTypeFiberEquiv {n : ℕ} (lam : Nat.Partition n) :
    {τ : PolyType n // polyCompToPartition τ.toPolyComp = lam} ≃
      ∀ r : lam.parts.toFinset, Nat.Partition (lam.parts.count r.1) where
  toFun τ r :=
    partCast (by rw [← count_polyCompToPartition τ.1.toPolyComp, τ.2]; rfl)
      (τ.1.layerPartition (toPNat r.1 (lam.parts_pos (Multiset.mem_toFinset.mp r.2))))
  invFun := polyTypeOfLayers lam
  left_inv τ := by
    ext1; rw [polyType_eq_iff_layerParts]; intro r; rw [polyTypeOfLayers_parts]; split_ifs with hr
    · dsimp only [partCast]
      rw [show toPNat (r : ℕ) (lam.parts_pos (Multiset.mem_toFinset.mp hr)) = r from PNat.eq rfl]
    · have hzero : τ.1.toPolyComp.layerSum r = 0 := by
        rw [← count_polyCompToPartition, τ.2]
        exact Multiset.count_eq_zero.mpr (fun h ↦ hr (Multiset.mem_toFinset.mpr h))
      rw [PolyType.layerPartition_parts, layerList_eq_nil_of_layerSum_zero hzero]; rfl
  right_inv f := by
    funext ⟨r, hr⟩; ext1; dsimp only [partCast]; rw [polyTypeOfLayers_parts]
    split_ifs with hr' <;> [rfl; exact absurd hr hr']

/-- Bijection between `IsDyadicPrime` polytypes of `d` and binary partitions of `d`. -/
def polyTypeIsDyadicPrimeEquivBinary (d : ℕ) :
    {τ : PolyType d // τ.toPolyComp.IsDyadicPrime} ≃
      {lam : Nat.Partition d // IsBinaryPartition lam} where
  toFun τ := ⟨polyCompToPartition τ.1.toPolyComp,
    (isDyadic_iff_isBinaryPartition τ.1.toPolyComp).mp τ.2.1⟩
  invFun lam :=
    let τ := polyTypeOfLayers lam.1 (fun r ↦ Nat.Partition.indiscrete (lam.1.parts.count r.1))
    ⟨τ.1, PolyComp.isDyadicPrime_iff_forall_layer.mpr
      ⟨(isDyadic_iff_isBinaryPartition τ.1.toPolyComp).mpr (τ.2.symm ▸ lam.2), fun r ↦ by
        rw [show (τ.1.toPolyComp.layerList r).length = (τ.1.layerPartition r).parts.card by
          rw [PolyType.layerPartition_parts, Multiset.coe_card], polyTypeOfLayers_parts]
        split_ifs with hr
        · simp [Nat.Partition.indiscrete_parts
            (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)).ne']
        · simp⟩⟩
  left_inv τ := by
    ext1; rw [polyType_eq_iff_layerParts]; intro r; rw [polyTypeOfLayers_parts]; split_ifs with hr
    · have hlen : (τ.1.layerPartition r).parts.card ≤ 1 := by
        rw [PolyType.layerPartition_parts, Multiset.coe_card]
        exact (PolyComp.isDyadicPrime_iff_forall_layer.mp τ.2).2 r
      rw [count_polyCompToPartition τ.1.toPolyComp r, eq_indiscrete_of_card_le_one hlen]
    · have hzero : τ.1.toPolyComp.layerSum r = 0 := by
        rw [← count_polyCompToPartition]
        exact Multiset.count_eq_zero.mpr (fun h ↦ hr (Multiset.mem_toFinset.mpr h))
      rw [PolyType.layerPartition_parts, layerList_eq_nil_of_layerSum_zero hzero]; rfl
  right_inv lam := Subtype.ext (polyTypeOfLayers lam.1 _).2

/-- **Section 7.5 (OEIS A018819)**: the number of `IsDyadicPrime` polytypes of `d` equals the
number of binary partitions of `d`. -/
theorem card_polyType_isDyadicPrime_eq_binaryPartition (d : ℕ) :
    Fintype.card {τ : PolyType d // τ.toPolyComp.IsDyadicPrime} =
      Fintype.card {lam : Nat.Partition d // IsBinaryPartition lam} :=
  Fintype.card_congr (polyTypeIsDyadicPrimeEquivBinary d)

end Papers.arxiv_2510_12723
