module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Füredi, András Imolay, Ádám
   Schweitzer, "Clique Number of XOR-Powers of Kneser Graphs", arXiv:2510.01509v1,
   https://arxiv.org/abs/2510.01509, DOI: https://doi.org/10.37236/14969. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Block-Precedence Permutation Counting (`arXiv:2510.01509v1`, Section 2.2)

Formalizes the block-precedence relation `X <_π Y` (`pairOrd`) on uniform random linear orderings
`π : ↥A ≃ Fin N` of a finite ground set `A` and proves the exact factorial-binomial counting
identities for single block pairs, pairs of disjoint block pairs, 3-block chains, 3-block joins,
and 3-block forks used in the inclusion-exclusion proof of Lemma 2.1 (`\label{cross-int}`) of
Füredi, Imolay, and Schweitzer (`arXiv:2510.01509v1`), under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2510.01509»`:
- `pairOrd`, `pairOrd_def`, `pairOrd_iff`: block-precedence predicate `X <_π Y` on `π : ↥A ≃ Fin N`.
- `card_equiv_fin`: exact count `Fintype.card (β ≃ Fin m) = m.factorial` when `Fintype.card β = m`.
- `card_pairOrd_general`: single disjoint pair count `#{π | U <_π V} * C(a + b, a) = N!`.
- `card_pairOrd_disj4`: four pairwise disjoint `k`-sets count
  `#{π | X₁ <_π Y₁ ∧ X₂ <_π Y₂} * C(2k, k)² = N!`.
- `card_pairOrd_chain3`: three pairwise disjoint `k`-sets chain count
  `#{π | X <_π Y ∧ Y <_π Z} * (C(3k, 2k) * C(2k, k)) = N!`.
- `card_pairOrd_join3`: three pairwise disjoint `k`-sets join count
  `#{π | X <_π Z ∧ Y <_π Z} * C(3k, k) = N!`.
- `card_pairOrd_fork3`: three pairwise disjoint `k`-sets fork count
  `#{π | X <_π Y ∧ X <_π Z} * C(3k, k) = N!`.

## Source correspondence

Corresponds to `Furedi_Imolay_Schweitzer_kneser_xor_products.tex`
(Section 2.2, `\label{ss_cross}`, proof of `\label{cross-int}`): the permutation event counts for
`O_{α,β}` and the six intersection configurations of `O_{α₁,β₁} ∩ O_{α₂,β₂}`.
-/

public section

namespace Papers.arxiv_2510_01509

open Finset Function

/-! ### 1. Permutation Restriction and Block Decomposition Helpers -/

section PermutationHelpers

/-- Exact count of bijections `β ≃ Fin m` for a finite type `β` of cardinality `m`. -/
theorem card_equiv_fin {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    (hm : Fintype.card β = m) : Fintype.card (β ≃ Fin m) = m.factorial := by
  have e : β ≃ Fin m := Fintype.equivOfCardEq (by simp [hm])
  have e2 : (β ≃ Fin m) ≃ Equiv.Perm (Fin m) :=
    ⟨fun f ↦ e.symm.trans f, fun g ↦ e.trans g, fun f ↦ by ext x; simp, fun g ↦ by ext x; simp⟩
  rw [Fintype.card_congr e2, Fintype.card_perm, Fintype.card_fin]

private lemma choose_two_mul_factorial (k : ℕ) :
    (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
  simpa [Nat.two_mul] using Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)

private lemma orderIsoOfFin_symm_eq {β : Type*} [LinearOrder β] {S S' : Finset β} {m : ℕ}
    (h : S.card = m) (h' : S'.card = m) (heq : S = S') (x : Fin m) :
    (S'.orderIsoOfFin h').symm ⟨(S.orderIsoOfFin h x).1, heq ▸ (S.orderIsoOfFin h x).2⟩ = x := by
  subst heq; exact (S.orderIsoOfFin h).symm_apply_apply x

private def imageFin {α : Type*} {A W : Finset α} {N : ℕ} (hWA : W ⊆ A)
    (π : ↥A ≃ Fin N) : Finset (Fin N) :=
  Finset.univ.image fun x : ↥W ↦ π ⟨x.1, hWA x.2⟩

private lemma card_imageFin {α : Type*} {A W : Finset α} {N m : ℕ}
    (hWA : W ⊆ A) (hW : W.card = m) (π : ↥A ≃ Fin N) : (imageFin hWA π).card = m := by
  rw [imageFin, card_image_of_injective _ (fun x y hxy ↦ by
    have := π.injective hxy
    exact Subtype.ext (@congrArg ↥A α _ _ Subtype.val this)), card_univ, Fintype.card_coe, hW]

private lemma mem_imageFin {α : Type*} {A W : Finset α} {N : ℕ}
    (hWA : W ⊆ A) (π : ↥A ≃ Fin N) {j : Fin N} : j ∈ imageFin hWA π ↔ (π.symm j).1 ∈ W := by
  rw [imageFin, mem_image]
  refine ⟨by rintro ⟨x, -, rfl⟩; simp, fun hw ↦ ⟨⟨(π.symm j).1, hw⟩, mem_univ _, ?_⟩⟩
  have hsub : (⟨(π.symm j).1, hWA hw⟩ : ↥A) = π.symm j := Subtype.ext rfl
  rw [hsub, π.apply_symm_apply]

private def restrictLeft {α : Type*} {A W : Finset α} {N m : ℕ}
    (hWA : W ⊆ A) (hW : W.card = m) (π : ↥A ≃ Fin N) : ↥W ≃ Fin m :=
  let e : ↥W ≃ ↥(imageFin hWA π) :=
    ⟨fun x ↦ ⟨π ⟨x.1, hWA x.2⟩, (mem_imageFin hWA π).mpr (by simp)⟩,
     fun j ↦ ⟨(π.symm j.1).1, (mem_imageFin hWA π).mp j.2⟩, fun _ ↦ by simp, fun _ ↦ by ext; simp⟩
  e.trans ((imageFin hWA π).orderIsoOfFin (card_imageFin hWA hW π)).symm.toEquiv

private def restrictRight {α : Type*} [DecidableEq α] {A W : Finset α} {N m : ℕ}
    (hWA : W ⊆ A) (hW : W.card = m) (π : ↥A ≃ Fin N) : ↥(A \ W) ≃ Fin (N - m) :=
  let S := imageFin hWA π
  have hSc : (univ \ S).card = N - m := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, card_imageFin hWA hW π]
  let e : ↥(A \ W) ≃ ↥(univ \ S) :=
    ⟨fun x ↦ ⟨π ⟨x.1, (mem_sdiff.mp x.2).1⟩, mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦
      (mem_sdiff.mp x.2).2 (by simpa using (mem_imageFin hWA π).mp hmem)⟩⟩,
     fun j ↦ ⟨(π.symm j.1).1, mem_sdiff.mpr ⟨(π.symm j.1).2, fun hw ↦
      (mem_sdiff.mp j.2).2 ((mem_imageFin hWA π).mpr hw)⟩⟩, fun _ ↦ by simp, fun _ ↦ by ext; simp⟩
  e.trans ((univ \ S).orderIsoOfFin hSc).symm.toEquiv

private lemma restrictLeft_lt_iff {α : Type*} {A W : Finset α} {N m : ℕ}
    (hWA : W ⊆ A) (hW : W.card = m) (π : ↥A ≃ Fin N) (x y : ↥W) :
    restrictLeft hWA hW π x < restrictLeft hWA hW π y ↔ π ⟨x.1, hWA x.2⟩ < π ⟨y.1, hWA y.2⟩ := by
  change ((imageFin hWA π).orderIsoOfFin (card_imageFin hWA hW π)).symm _ <
      ((imageFin hWA π).orderIsoOfFin (card_imageFin hWA hW π)).symm _ ↔ _
  rw [OrderIso.lt_iff_lt]; rfl

private lemma restrictRight_lt_iff {α : Type*} [DecidableEq α] {A W : Finset α} {N m : ℕ}
    (hWA : W ⊆ A) (hW : W.card = m) (π : ↥A ≃ Fin N) (x y : ↥(A \ W)) :
    restrictRight hWA hW π x < restrictRight hWA hW π y ↔
      π ⟨x.1, (mem_sdiff.mp x.2).1⟩ < π ⟨y.1, (mem_sdiff.mp y.2).1⟩ := by
  have hSc : (univ \ imageFin hWA π).card = N - m := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_imageFin hWA hW π]
  change ((univ \ imageFin hWA π).orderIsoOfFin hSc).symm _ <
      ((univ \ imageFin hWA π).orderIsoOfFin hSc).symm _ ↔ _
  rw [OrderIso.lt_iff_lt]; rfl

private def splitEquiv {α : Type*} [DecidableEq α] {A W : Finset α} {N m : ℕ}
    (hWA : W ⊆ A) (hW : W.card = m) :
    (↥A ≃ Fin N) ≃
      ↥((univ : Finset (Fin N)).powersetCard m) × (↥W ≃ Fin m) × (↥(A \ W) ≃ Fin (N - m)) :=
  let eA : ↥A ≃ ↥W ⊕ ↥(A \ W) :=
    { toFun := fun a ↦ if ha : a.1 ∈ W then .inl ⟨a.1, ha⟩ else .inr ⟨a.1, mem_sdiff.mpr ⟨a.2, ha⟩⟩
      invFun := fun | .inl w => ⟨w.1, hWA w.2⟩ | .inr r => ⟨r.1, (mem_sdiff.mp r.2).1⟩
      left_inv := fun a ↦ by by_cases ha : a.1 ∈ W <;> simp [ha]
      right_inv := fun | .inl w => by simp [w.2] | .inr r => by simp [(mem_sdiff.mp r.2).2] }
  let eN (S : Finset (Fin N)) : ↥S ⊕ ↥(univ \ S) ≃ Fin N :=
    { toFun := fun | .inl j => j.1 | .inr j => j.1
      invFun := fun j ↦
        if hj : j ∈ S then .inl ⟨j, hj⟩ else .inr ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
      left_inv := fun | .inl j => by simp [j.2] | .inr j => by simp [(mem_sdiff.mp j.2).2]
      right_inv := fun j ↦ by by_cases hj : j ∈ S <;> simp [hj] }
  { toFun := fun π ↦
      (⟨imageFin hWA π, mem_powersetCard.mpr ⟨subset_univ _, card_imageFin hWA hW π⟩⟩,
        restrictLeft hWA hW π, restrictRight hWA hW π)
    invFun := fun ⟨⟨S, hSmem⟩, σW, σR⟩ ↦
      have hS : S.card = m := (mem_powersetCard.mp hSmem).2
      have hSc : (univ \ S).card = N - m := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
      eA.trans (((σW.trans (S.orderIsoOfFin hS).toEquiv).sumCongr
        (σR.trans ((univ \ S).orderIsoOfFin hSc).toEquiv)).trans (eN S))
    left_inv := fun π ↦ by
      ext a; by_cases ha : a.1 ∈ W <;> simp [eA, eN, ha, restrictLeft, restrictRight]
    right_inv := fun ⟨⟨S, hSmem⟩, σW, σR⟩ ↦ by
      have hS : S.card = m := (mem_powersetCard.mp hSmem).2
      have hSc : (univ \ S).card = N - m := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
      let π := eA.trans (((σW.trans (S.orderIsoOfFin hS).toEquiv).sumCongr
        (σR.trans ((univ \ S).orderIsoOfFin hSc).toEquiv)).trans (eN S))
      have hπ_w : ∀ x : ↥W, π ⟨x.1, hWA x.2⟩ = (S.orderIsoOfFin hS (σW x)).1 :=
        fun x ↦ by simp [π, eA, eN, x.2]
      have hπ_r : ∀ x : ↥(A \ W), π ⟨x.1, (mem_sdiff.mp x.2).1⟩ =
          ((univ \ S).orderIsoOfFin hSc (σR x)).1 :=
        fun x ↦ by simp [π, eA, eN, (mem_sdiff.mp x.2).2]
      have hSeq : imageFin hWA π = S := by
        ext j; rw [imageFin, mem_image]
        refine ⟨by rintro ⟨x, -, rfl⟩; rw [hπ_w x]; exact (S.orderIsoOfFin hS (σW x)).2,
          fun hj ↦ ⟨σW.symm ((S.orderIsoOfFin hS).symm ⟨j, hj⟩), mem_univ _, by rw [hπ_w]; simp⟩⟩
      have hSceq : univ \ imageFin hWA π = univ \ S := by rw [hSeq]
      refine Prod.ext (Subtype.ext hSeq) (Prod.ext ?_ ?_)
      · ext x; simp only [restrictLeft, Equiv.trans_apply, OrderIso.toEquiv_symm]
        have hsub : (⟨π ⟨x.1, hWA x.2⟩, (mem_imageFin hWA π).mpr (by simp)⟩ :
            ↥(imageFin hWA π)) =
            ⟨(S.orderIsoOfFin hS (σW x)).1, hSeq.symm ▸ (S.orderIsoOfFin hS (σW x)).2⟩ :=
          Subtype.ext (hπ_w x)
        exact (congrArg (fun z ↦ Fin.val (((imageFin hWA π).orderIsoOfFin
          (card_imageFin hWA hW π)).symm z)) hsub).trans (congrArg Fin.val
          (orderIsoOfFin_symm_eq hS (card_imageFin hWA hW π) hSeq.symm (σW x)))
      · ext x; simp only [restrictRight, Equiv.trans_apply, OrderIso.toEquiv_symm]
        have hSc' : (univ \ imageFin hWA π).card = N - m := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_imageFin hWA hW π]
        have hsub : (⟨π ⟨x.1, (mem_sdiff.mp x.2).1⟩, mem_sdiff.mpr ⟨mem_univ _, fun hmem ↦
            (mem_sdiff.mp x.2).2 (by simpa using (mem_imageFin hWA π).mp hmem)⟩⟩ :
            ↥(univ \ imageFin hWA π)) =
            ⟨((univ \ S).orderIsoOfFin hSc (σR x)).1,
              hSceq.symm ▸ ((univ \ S).orderIsoOfFin hSc (σR x)).2⟩ := Subtype.ext (hπ_r x)
        exact (congrArg (fun z ↦ Fin.val (((univ \ imageFin hWA π).orderIsoOfFin hSc').symm z))
          hsub).trans (congrArg Fin.val (orderIsoOfFin_symm_eq hSc hSc' hSceq.symm (σR x))) }

private lemma card_filter_of_split_both {α : Type*} [DecidableEq α] {A W : Finset α} {N m : ℕ}
    (hWA : W ⊆ A) (hW : W.card = m)
    (Q : (↥A ≃ Fin N) → Prop) (P₁ : (↥W ≃ Fin m) → Prop) (P₂ : (↥(A \ W) ≃ Fin (N - m)) → Prop)
    [DecidablePred Q] [DecidablePred P₁] [DecidablePred P₂]
    (hQP : ∀ π : ↥A ≃ Fin N,
      Q π ↔ P₁ (restrictLeft hWA hW π) ∧ P₂ (restrictRight hWA hW π)) :
    (univ.filter Q).card = N.choose m * (univ.filter P₁).card * (univ.filter P₂).card := by
  have eSub : {π : ↥A ≃ Fin N // Q π} ≃ ↥((univ : Finset (Fin N)).powersetCard m) ×
      {σ : ↥W ≃ Fin m // P₁ σ} × {τ : ↥(A \ W) ≃ Fin (N - m) // P₂ τ} :=
    { toFun := fun ⟨π, hπ⟩ ↦ let t := splitEquiv hWA hW π
        ⟨t.1, ⟨t.2.1, ((hQP π).mp hπ).1⟩, ⟨t.2.2, ((hQP π).mp hπ).2⟩⟩
      invFun := fun ⟨S, ⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ ↦ let π := (splitEquiv hWA hW).symm (S, σ, τ)
        ⟨π, (hQP π).mpr (by
          have ht := (splitEquiv hWA hW).apply_symm_apply (S, σ, τ)
          have h1 : restrictLeft hWA hW π = σ := congrArg (fun x ↦ x.2.1) ht
          have h2 : restrictRight hWA hW π = τ := congrArg (fun x ↦ x.2.2) ht
          exact ⟨h1 ▸ hσ, h2 ▸ hτ⟩)⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext ((splitEquiv hWA hW).symm_apply_apply π)
      right_inv := fun ⟨S, ⟨σ, _⟩, ⟨τ, _⟩⟩ ↦ by
        have ht := (splitEquiv hWA hW).apply_symm_apply (S, σ, τ)
        exact Prod.ext (congrArg Prod.fst ht : _ = S)
          (Prod.ext (Subtype.ext (congrArg (fun x ↦ x.2.1) ht : _ = σ))
            (Subtype.ext (congrArg (fun x ↦ x.2.2) ht : _ = τ))) }
  have hcard := Fintype.card_congr eSub
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin, Fintype.card_subtype, Fintype.card_subtype,
    Fintype.card_subtype] at hcard
  rw [hcard, mul_assoc]

private lemma card_filter_of_split {α : Type*} [DecidableEq α] {A W : Finset α} {N m : ℕ}
    (hA : A.card = N) (hWA : W ⊆ A) (hW : W.card = m)
    (Q : (↥A ≃ Fin N) → Prop) (P : (↥W ≃ Fin m) → Prop) [DecidablePred Q] [DecidablePred P]
    (hQP : ∀ π : ↥A ≃ Fin N, Q π ↔ P (restrictLeft hWA hW π)) :
    (univ.filter Q).card = N.choose m * (univ.filter P).card * (N - m).factorial := by
  classical
  have h := card_filter_of_split_both hWA hW Q P (fun _ ↦ True) (fun π ↦ by simp [hQP π])
  have hR : (univ.filter (fun _ : ↥(A \ W) ≃ Fin (N - m) ↦ True)).card = (N - m).factorial := by
    rw [filter_true, card_univ]; exact card_equiv_fin (by simp [card_sdiff_of_subset hWA, hA, hW])
  rw [h, hR]

private lemma binary_block_right_ge {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (hU : U.card = a) (σ : ↥(U ∪ V) ≃ Fin (a + b))
    (hu_lt : ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a)
    (v : ↥V) : a ≤ (σ ⟨v.1, mem_union_right U v.2⟩).val := by
  let f : ↥U → Fin a := fun u ↦ ⟨(σ ⟨u.1, mem_union_left V u.2⟩).val, hu_lt u⟩
  have hfinj : Function.Injective f := fun u₁ u₂ h12 ↦ by
    have hval : (σ ⟨u₁.1, mem_union_left V u₁.2⟩).val =
        (σ ⟨u₂.1, mem_union_left V u₂.2⟩).val := @congrArg (Fin a) ℕ _ _ Fin.val h12
    have hpt : (⟨u₁.1, mem_union_left V u₁.2⟩ : ↥(U ∪ V)) = ⟨u₂.1, mem_union_left V u₂.2⟩ :=
      σ.injective (Fin.ext hval)
    exact Subtype.ext (@congrArg ↥(U ∪ V) α _ _ Subtype.val hpt)
  have hSU : Finset.univ.image f = univ := eq_univ_of_card _ (by
    rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe, hU, Fintype.card_fin])
  by_contra hlt; push Not at hlt
  rcases mem_image.mp (hSU ▸ mem_univ (⟨(σ ⟨v.1, mem_union_right U v.2⟩).val, hlt⟩ : Fin a))
    with ⟨u', -, hu'⟩
  have hu_eq : (⟨u'.1, mem_union_left V u'.2⟩ : ↥(U ∪ V)) = ⟨v.1, mem_union_right U v.2⟩ :=
    σ.injective (Fin.ext (@congrArg (Fin a) ℕ _ _ Fin.val hu'))
  exact disjoint_left.mp hUV u'.2 ((@congrArg ↥(U ∪ V) α _ _ Subtype.val hu_eq) ▸ v.2)

private lemma binary_block_iff {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (hU : U.card = a) (hV : V.card = b) (σ : ↥(U ∪ V) ≃ Fin (a + b)) :
    (∀ u : ↥U, ∀ v : ↥V, σ ⟨u.1, mem_union_left V u.2⟩ < σ ⟨v.1, mem_union_right U v.2⟩) ↔
      ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a := by
  constructor
  · intro h u
    let S_V : Finset ℕ := Finset.univ.image fun v : ↥V ↦ (σ ⟨v.1, mem_union_right U v.2⟩).val
    have hinj : Function.Injective fun v : ↥V ↦ (σ ⟨v.1, mem_union_right U v.2⟩).val :=
      fun v₁ v₂ h12 ↦ Subtype.ext (congrArg (fun z : ↥(U ∪ V) ↦ z.1) (σ.injective (Fin.ext h12)))
    have hSV_card : S_V.card = b := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe, hV]
    have hSV_sub : S_V ⊆ Ico ((σ ⟨u.1, mem_union_left V u.2⟩).val + 1) (a + b) := by
      intro n hn; rcases mem_image.mp hn with ⟨v, -, rfl⟩
      exact mem_Ico.mpr ⟨h u v, (σ ⟨v.1, mem_union_right U v.2⟩).isLt⟩
    have hle := card_le_card hSV_sub; rw [hSV_card, Nat.card_Ico] at hle; omega
  · intro hu_lt u v
    exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le (hu_lt u) (binary_block_right_ge hUV hU σ hu_lt v))

private lemma binaryBlockLeft_mem {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (hU : U.card = a) {σ : ↥(U ∪ V) ≃ Fin (a + b)}
    (hσ : ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a) (j : Fin a) :
    (σ.symm ⟨j.val, by omega⟩).1 ∈ U := by
  rcases mem_union.mp (σ.symm ⟨j.val, by omega⟩).2 with hu | hv'
  · exact hu
  · exfalso; have hval := binary_block_right_ge hUV hU σ hσ ⟨_, hv'⟩
    have heq : (⟨(σ.symm ⟨j.val, by omega⟩).1, mem_union_right U hv'⟩ : ↥(U ∪ V)) =
        σ.symm ⟨j.val, by omega⟩ := Subtype.ext rfl
    rw [heq, σ.apply_symm_apply] at hval; change a ≤ j.val at hval; omega

private lemma binaryBlockRight_mem {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    {σ : ↥(U ∪ V) ≃ Fin (a + b)}
    (hσ : ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a) (j : Fin b) :
    (σ.symm ⟨a + j.val, by omega⟩).1 ∈ V := by
  rcases mem_union.mp (σ.symm ⟨a + j.val, by omega⟩).2 with hu | hv'
  · exfalso; have hval := hσ ⟨_, hu⟩
    have heq : (⟨(σ.symm ⟨a + j.val, by omega⟩).1, mem_union_left V hu⟩ : ↥(U ∪ V)) =
        σ.symm ⟨a + j.val, by omega⟩ := Subtype.ext rfl
    rw [heq, σ.apply_symm_apply] at hval; change a + j.val < a at hval; omega
  · exact hv'

private def binaryBlockLeft {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (hU : U.card = a) (σ : ↥(U ∪ V) ≃ Fin (a + b))
    (hσ : ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a) : ↥U ≃ Fin a where
  toFun u := ⟨(σ ⟨u.1, mem_union_left V u.2⟩).val, hσ u⟩
  invFun j := ⟨(σ.symm ⟨j.val, by omega⟩).1, binaryBlockLeft_mem hUV hU hσ j⟩
  left_inv u := Subtype.ext
    (@congrArg ↥(U ∪ V) α _ _ Subtype.val (σ.symm_apply_apply ⟨u.1, mem_union_left V u.2⟩))
  right_inv j := by
    have heq : (⟨(σ.symm ⟨j.val, by omega⟩).1,
        mem_union_left V (binaryBlockLeft_mem hUV hU hσ j)⟩ :
        ↥(U ∪ V)) = σ.symm ⟨j.val, by omega⟩ := Subtype.ext rfl
    apply Fin.ext; change (σ ⟨(σ.symm ⟨j.val, by omega⟩).1, _⟩).val = j.val
    rw [heq, σ.apply_symm_apply]

private def binaryBlockRight {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (hU : U.card = a) (σ : ↥(U ∪ V) ≃ Fin (a + b))
    (hσ : ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a) : ↥V ≃ Fin b where
  toFun v := ⟨(σ ⟨v.1, mem_union_right U v.2⟩).val - a,
    Nat.sub_lt_left_of_lt_add (binary_block_right_ge hUV hU σ hσ v)
      (σ ⟨v.1, mem_union_right U v.2⟩).isLt⟩
  invFun j := ⟨(σ.symm ⟨a + j.val, by omega⟩).1, binaryBlockRight_mem hσ j⟩
  left_inv v := by
    have hval := binary_block_right_ge hUV hU σ hσ v
    have heq : (⟨a + ((σ ⟨v.1, mem_union_right U v.2⟩).val - a), by omega⟩ : Fin (a + b)) =
        σ ⟨v.1, mem_union_right U v.2⟩ := Fin.ext (Nat.add_sub_cancel' hval)
    apply Subtype.ext
    change (σ.symm ⟨a + ((σ ⟨v.1, mem_union_right U v.2⟩).val - a), by omega⟩).1 = v.1
    rw [heq]; exact @congrArg ↥(U ∪ V) α _ _ Subtype.val
      (σ.symm_apply_apply ⟨v.1, mem_union_right U v.2⟩)
  right_inv j := by
    have heq : (⟨(σ.symm ⟨a + j.val, by omega⟩).1,
        mem_union_right U (binaryBlockRight_mem hσ j)⟩ :
        ↥(U ∪ V)) = σ.symm ⟨a + j.val, by omega⟩ := Subtype.ext rfl
    apply Fin.ext; change (σ ⟨(σ.symm ⟨a + j.val, by omega⟩).1, _⟩).val - a = j.val
    rw [heq, σ.apply_symm_apply]; exact Nat.add_sub_cancel_left a j.val

private def binaryBlockJoin {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (σU : ↥U ≃ Fin a) (σV : ↥V ≃ Fin b) : ↥(U ∪ V) ≃ Fin (a + b) where
  toFun w := if hw : w.1 ∈ U then ⟨(σU ⟨w.1, hw⟩).val, by omega⟩
    else ⟨a + (σV ⟨w.1, (mem_union.mp w.2).resolve_left hw⟩).val, by omega⟩
  invFun j := if hj : j.val < a then
    ⟨(σU.symm ⟨j.val, hj⟩).1, mem_union_left V (σU.symm ⟨j.val, hj⟩).2⟩
    else ⟨(σV.symm ⟨j.val - a, by omega⟩).1,
      mem_union_right U (σV.symm ⟨j.val - a, by omega⟩).2⟩
  left_inv w := by
    apply Subtype.ext; dsimp only
    by_cases hw : w.1 ∈ U
    · simp only [hw, ↓reduceDIte, (σU ⟨w.1, hw⟩).isLt]
      exact congrArg Subtype.val (σU.symm_apply_apply ⟨w.1, hw⟩)
    · have hwv : w.1 ∈ V := (mem_union.mp w.2).resolve_left hw
      have hnot : ¬ (⟨a + (σV ⟨w.1, hwv⟩).val, by omega⟩ : Fin (a + b)).val < a := by
        change ¬ a + (σV ⟨w.1, hwv⟩).val < a; omega
      simp only [hw, ↓reduceDIte, hnot]
      have hsub : (⟨(⟨a + (σV ⟨w.1, hwv⟩).val, by omega⟩ : Fin (a + b)).val - a, by omega⟩ :
          Fin b) = σV ⟨w.1, hwv⟩ := Fin.ext (Nat.add_sub_cancel_left a _)
      change (σV.symm _).1 = w.1; rw [hsub]; exact congrArg Subtype.val (σV.symm_apply_apply _)
  right_inv j := by
    apply Fin.ext; dsimp only
    by_cases hj : j.val < a
    · simp only [hj, ↓reduceDIte, (σU.symm ⟨j.val, hj⟩).2]
      exact congrArg Fin.val (σU.apply_symm_apply ⟨j.val, hj⟩)
    · have hnot : (σV.symm ⟨j.val - a, by omega⟩).1 ∉ U := fun hu ↦
        disjoint_left.mp hUV hu (σV.symm ⟨j.val - a, by omega⟩).2
      simp only [hj, ↓reduceDIte, hnot]
      have heq : (⟨(σV.symm ⟨j.val - a, by omega⟩).1,
          (mem_union.mp (mem_union_right U
            (σV.symm ⟨j.val - a, by omega⟩).2)).resolve_left hnot⟩ : ↥V) =
          σV.symm ⟨j.val - a, by omega⟩ := Subtype.ext rfl
      change a + (σV _).val = j.val; rw [heq, σV.apply_symm_apply]
      change a + (j.val - a) = j.val; omega

private def binaryBlockEquiv {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (hU : U.card = a) :
    {σ : ↥(U ∪ V) ≃ Fin (a + b) // ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a} ≃
      (↥U ≃ Fin a) × (↥V ≃ Fin b) where
  toFun := fun ⟨σ, hσ⟩ ↦ (binaryBlockLeft hUV hU σ hσ, binaryBlockRight hUV hU σ hσ)
  invFun := fun ⟨σU, σV⟩ ↦ ⟨binaryBlockJoin hUV σU σV, fun u ↦ by
    dsimp only [binaryBlockJoin, Equiv.coe_fn_mk]
    simp only [u.2, ↓reduceDIte]
    exact (σU u).isLt⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    apply Subtype.ext; ext w; dsimp only [binaryBlockJoin, Equiv.coe_fn_mk]
    by_cases hw : w.1 ∈ U
    · simp only [hw, ↓reduceDIte]; rfl
    · simp only [hw, ↓reduceDIte]
      have hwv : w.1 ∈ V := (mem_union.mp w.2).resolve_left hw
      have hv := binary_block_right_ge hUV hU σ hσ ⟨w.1, hwv⟩
      have hw_eq : (⟨w.1, mem_union_right U hwv⟩ : ↥(U ∪ V)) = w := Subtype.ext rfl
      rw [hw_eq] at hv; change a + ((σ w).val - a) = (σ w).val; omega
  right_inv := fun ⟨σU, σV⟩ ↦ by
    refine Prod.ext (Equiv.ext fun u ↦ Fin.ext ?_) (Equiv.ext fun v ↦ Fin.ext ?_)
    · dsimp only [binaryBlockLeft, binaryBlockJoin, Equiv.coe_fn_mk]
      simp only [u.2, ↓reduceDIte]
    · have hv : v.1 ∉ U := fun hu ↦ disjoint_left.mp hUV hu v.2
      dsimp only [binaryBlockRight, binaryBlockJoin, Equiv.coe_fn_mk]
      simp only [hv, ↓reduceDIte]; exact Nat.add_sub_cancel_left a _

private lemma card_filter_binary_block {α : Type*} [DecidableEq α] {U V : Finset α} {a b : ℕ}
    (hUV : Disjoint U V) (hU : U.card = a) (hV : V.card = b)
    [DecidablePred fun σ : ↥(U ∪ V) ≃ Fin (a + b) ↦
      ∀ u : ↥U, ∀ v : ↥V, σ ⟨u.1, mem_union_left V u.2⟩ < σ ⟨v.1, mem_union_right U v.2⟩] :
    (univ.filter fun σ : ↥(U ∪ V) ≃ Fin (a + b) ↦
      ∀ u : ↥U, ∀ v : ↥V, σ ⟨u.1, mem_union_left V u.2⟩ < σ ⟨v.1, mem_union_right U v.2⟩).card =
      a.factorial * b.factorial := by
  classical
  have hcongr :
      (univ.filter fun σ : ↥(U ∪ V) ≃ Fin (a + b) ↦
        ∀ u : ↥U, ∀ v : ↥V, σ ⟨u.1, mem_union_left V u.2⟩ < σ ⟨v.1, mem_union_right U v.2⟩) =
      (univ.filter fun σ : ↥(U ∪ V) ≃ Fin (a + b) ↦
        ∀ u : ↥U, (σ ⟨u.1, mem_union_left V u.2⟩).val < a) := by
    ext σ; simp only [mem_filter, mem_univ, true_and]; exact binary_block_iff hUV hU hV σ
  rw [hcongr]
  have hcard := Fintype.card_congr (binaryBlockEquiv (b := b) hUV hU)
  rw [Fintype.card_subtype, Fintype.card_prod, card_equiv_fin (by simp [hU]),
    card_equiv_fin (by simp [hV])] at hcard
  exact hcard

private lemma card_filter_ternary_chain {α : Type*} [DecidableEq α] {X Y Z : Finset α} {k : ℕ}
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hX : X.card = k) (hY : Y.card = k) (hZ : Z.card = k) (hk : 0 < k)
    [DecidablePred fun σ : ↥(X ∪ Y ∪ Z) ≃ Fin (3 * k) ↦
      (∀ x : ↥X, ∀ y : ↥Y,
          σ ⟨x.1, mem_union_left Z (mem_union_left Y x.2)⟩ <
            σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩) ∧
        (∀ y : ↥Y, ∀ z : ↥Z,
          σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩ <
            σ ⟨z.1, mem_union_right (X ∪ Y) z.2⟩)] :
    (univ.filter fun σ : ↥(X ∪ Y ∪ Z) ≃ Fin (3 * k) ↦
      (∀ x : ↥X, ∀ y : ↥Y,
          σ ⟨x.1, mem_union_left Z (mem_union_left Y x.2)⟩ <
            σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩) ∧
        (∀ y : ↥Y, ∀ z : ↥Z,
          σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩ <
            σ ⟨z.1, mem_union_right (X ∪ Y) z.2⟩)).card =
      k.factorial * k.factorial * k.factorial := by
  classical
  have hXYZ_disj : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr ⟨hXZ, hYZ⟩
  have hX_YZ_disj : Disjoint X (Y ∪ Z) := disjoint_union_right.mpr ⟨hXY, hXZ⟩
  have hXY_card : (X ∪ Y).card = 2 * k := by rw [card_union_of_disjoint hXY, hX, hY, two_mul]
  have hYZ_card : (Y ∪ Z).card = 2 * k := by rw [card_union_of_disjoint hYZ, hY, hZ, two_mul]
  let eAssoc : ↥(X ∪ (Y ∪ Z)) ≃ ↥(X ∪ Y ∪ Z) :=
    Equiv.subtypeEquivRight (by intro x; simp [mem_union])
  let eFin3 : Fin (2 * k + k) ≃ Fin (3 * k) := finCongr (by omega)
  let eFin12 : Fin (k + 2 * k) ≃ Fin (3 * k) := finCongr (by omega)
  let eFin2 : Fin (k + k) ≃ Fin (2 * k) := finCongr (two_mul k).symm
  let P (σ : ↥(X ∪ Y ∪ Z) ≃ Fin (3 * k)) : Prop :=
    (∀ x : ↥X, ∀ y : ↥Y, σ ⟨x.1, mem_union_left Z (mem_union_left Y x.2)⟩ <
        σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩) ∧
      (∀ y : ↥Y, ∀ z : ↥Z, σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩ <
        σ ⟨z.1, mem_union_right (X ∪ Y) z.2⟩)
  let Q (σ : ↥(X ∪ Y ∪ Z) ≃ Fin (3 * k)) : Prop :=
    (∀ u : ↥(X ∪ Y), (σ ⟨u.1, mem_union_left Z u.2⟩).val < 2 * k) ∧
      (∀ x : ↥X, (σ ⟨x.1, mem_union_left Z (mem_union_left Y x.2)⟩).val < k)
  have hPQ : ∀ σ, P σ ↔ Q σ := fun σ ↦ ⟨by
    rintro ⟨hxy, hyz⟩; obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hY ▸ hk)
    have h1 : ∀ u : ↥(X ∪ Y), ∀ z : ↥Z, (σ.trans eFin3.symm) ⟨u.1, mem_union_left Z u.2⟩ <
        (σ.trans eFin3.symm) ⟨z.1, mem_union_right (X ∪ Y) z.2⟩ := fun u z ↦ by
      rcases mem_union.mp u.2 with hx | hy
      · exact (hxy ⟨u.1, hx⟩ ⟨y₀, hy₀⟩).trans (hyz ⟨y₀, hy₀⟩ z)
      · exact hyz ⟨u.1, hy⟩ z
    let σ' : ↥(X ∪ (Y ∪ Z)) ≃ Fin (k + 2 * k) := eAssoc.trans (σ.trans eFin12.symm)
    have h2 : ∀ x : ↥X, ∀ v : ↥(Y ∪ Z),
        σ' ⟨x.1, mem_union_left (Y ∪ Z) x.2⟩ < σ' ⟨v.1, mem_union_right X v.2⟩ := fun x v ↦ by
      rcases mem_union.mp v.2 with hy | hz
      · exact hxy x ⟨v.1, hy⟩
      · exact (hxy x ⟨y₀, hy₀⟩).trans (hyz ⟨y₀, hy₀⟩ ⟨v.1, hz⟩)
    exact ⟨fun u ↦ (binary_block_iff hXYZ_disj hXY_card hZ (σ.trans eFin3.symm)).mp h1 u,
      fun x ↦ (binary_block_iff hX_YZ_disj hX hYZ_card σ').mp h2 x⟩, by
    rintro ⟨hu_lt, hx_lt⟩
    let σ_l := (binaryBlockLeft hXYZ_disj hXY_card (σ.trans eFin3.symm) hu_lt).trans eFin2.symm
    have hy_ge : ∀ y : ↥Y, k ≤ (σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩).val :=
      fun y ↦ binary_block_right_ge hXY hX σ_l (fun x ↦ hx_lt x) y
    have hz_ge : ∀ z : ↥Z, 2 * k ≤ (σ ⟨z.1, mem_union_right (X ∪ Y) z.2⟩).val :=
      fun z ↦ binary_block_right_ge hXYZ_disj hXY_card (σ.trans eFin3.symm) hu_lt z
    exact ⟨fun x y ↦ Fin.mk_lt_mk.mpr (lt_of_lt_of_le (hx_lt x) (hy_ge y)), fun y z ↦
      Fin.mk_lt_mk.mpr (lt_of_lt_of_le (hu_lt ⟨y.1, mem_union_right X y.2⟩) (hz_ge z))⟩⟩
  have hcongr : univ.filter P = univ.filter Q := by
    ext σ; simp only [mem_filter, mem_univ, true_and]; exact hPQ σ
  change (univ.filter P).card = _; rw [hcongr]
  have e1 : {σ : ↥(X ∪ Y ∪ Z) ≃ Fin (3 * k) // Q σ} ≃
      {p : {σ₀ : ↥(X ∪ Y ∪ Z) ≃ Fin (2 * k + k) //
          ∀ u : ↥(X ∪ Y), (σ₀ ⟨u.1, mem_union_left Z u.2⟩).val < 2 * k} //
        ∀ x : ↥X, (p.1 ⟨x.1, mem_union_left Z (mem_union_left Y x.2)⟩).val < k} :=
    { toFun := fun ⟨σ, hu, hx⟩ ↦ ⟨⟨σ.trans eFin3.symm, hu⟩, hx⟩
      invFun := fun ⟨⟨σ₀, hu⟩, hx⟩ ↦ ⟨σ₀.trans eFin3, hu, hx⟩
      left_inv := fun ⟨_, _, _⟩ ↦ by ext x; simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext x; simp }
  let eB := binaryBlockEquiv (b := k) hXYZ_disj hXY_card
  have e2 :
      {p : {σ₀ : ↥(X ∪ Y ∪ Z) ≃ Fin (2 * k + k) //
          ∀ u : ↥(X ∪ Y), (σ₀ ⟨u.1, mem_union_left Z u.2⟩).val < 2 * k} //
        ∀ x : ↥X, (p.1 ⟨x.1, mem_union_left Z (mem_union_left Y x.2)⟩).val < k} ≃
      {σXY : ↥(X ∪ Y) ≃ Fin (k + k) //
        ∀ x : ↥X, (σXY ⟨x.1, mem_union_left Y x.2⟩).val < k} × (↥Z ≃ Fin k) :=
    { toFun := fun ⟨p, hx⟩ ↦ ⟨⟨(eB p).1.trans eFin2.symm, fun x ↦ hx x⟩, (eB p).2⟩
      invFun := fun ⟨⟨σXY, hx⟩, σZ⟩ ↦ ⟨eB.symm (σXY.trans eFin2, σZ), fun x ↦ by
        have hq : (eB (eB.symm (σXY.trans eFin2, σZ))).1 = σXY.trans eFin2 :=
          congrArg Prod.fst (eB.apply_symm_apply (σXY.trans eFin2, σZ))
        have hx' : (σXY.trans eFin2 ⟨x.1, mem_union_left Y x.2⟩).val < k := hx x
        rw [← hq] at hx'; exact hx'⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (by
        dsimp only
        have ht : ((eB p).1.trans eFin2.symm).trans eFin2 = (eB p).1 := by ext; simp
        exact (congrArg (fun f ↦ eB.symm (f, (eB p).2)) ht).trans (eB.symm_apply_apply p))
      right_inv := fun ⟨⟨σXY, _⟩, σZ⟩ ↦ by
        dsimp only; have ht := eB.apply_symm_apply (σXY.trans eFin2, σZ)
        have h1 : (eB (eB.symm (σXY.trans eFin2, σZ))).1.trans eFin2.symm = σXY := by
          rw [congrArg Prod.fst ht]; ext; simp
        have h2 : (eB (eB.symm (σXY.trans eFin2, σZ))).2 = σZ := congrArg Prod.snd ht
        exact Prod.ext (Subtype.ext h1) h2 }
  have e3 : ({σXY : ↥(X ∪ Y) ≃ Fin (k + k) //
      ∀ x : ↥X, (σXY ⟨x.1, mem_union_left Y x.2⟩).val < k} × (↥Z ≃ Fin k)) ≃
      ((↥X ≃ Fin k) × (↥Y ≃ Fin k)) × (↥Z ≃ Fin k) :=
    Equiv.prodCongr (binaryBlockEquiv (b := k) hXY hX) (Equiv.refl _)
  have hcard := Fintype.card_congr (e1.trans (e2.trans e3))
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_prod,
    card_equiv_fin (by simp [hX]), card_equiv_fin (by simp [hY]),
    card_equiv_fin (by simp [hZ])] at hcard
  exact hcard

end PermutationHelpers

/-! ### 2. Block-Precedence Predicate `pairOrd` and Exact Counting Theorems -/

section PairOrdCounting

/-- Block-precedence predicate `X <_π Y` on orderings `π : ↥A ≃ Fin N` of a finite base set `A`:
every element of `A` belonging to `X` precedes every element of `A` belonging to `Y` under `π`. -/
def pairOrd {α : Type*} {A : Finset α} {N : ℕ} (X Y : Finset α)
    (π : ↥A ≃ Fin N) : Prop :=
  ∀ x : ↥A, x.1 ∈ X → ∀ y : ↥A, y.1 ∈ Y → π x < π y

/-- Definitional unfolding of `pairOrd`. -/
theorem pairOrd_def {α : Type*} {A : Finset α} {N : ℕ} (X Y : Finset α)
    (π : ↥A ≃ Fin N) :
    pairOrd X Y π = (∀ x : ↥A, x.1 ∈ X → ∀ y : ↥A, y.1 ∈ Y → π x < π y) := by
  rfl

/-- Characterization of `pairOrd`. -/
@[simp, grind =]
theorem pairOrd_iff {α : Type*} {A : Finset α} {N : ℕ} {X Y : Finset α} {π : ↥A ≃ Fin N} :
    pairOrd X Y π ↔ ∀ x : ↥A, x.1 ∈ X → ∀ y : ↥A, y.1 ∈ Y → π x < π y := by
  rfl

private lemma pairOrd_union_left {α : Type*} [DecidableEq α] {A : Finset α} {N : ℕ}
    (X Y Z : Finset α) (π : ↥A ≃ Fin N) :
    (pairOrd X Z π ∧ pairOrd Y Z π) ↔ pairOrd (X ∪ Y) Z π := by
  simp only [pairOrd, mem_union]
  exact ⟨fun ⟨hx, hy⟩ u hu z hz ↦ hu.elim (fun h ↦ hx u h z hz) (fun h ↦ hy u h z hz),
    fun h ↦ ⟨fun x hx z hz ↦ h x (Or.inl hx) z hz, fun y hy z hz ↦ h y (Or.inr hy) z hz⟩⟩

private lemma pairOrd_union_right {α : Type*} [DecidableEq α] {A : Finset α} {N : ℕ}
    (X Y Z : Finset α) (π : ↥A ≃ Fin N) :
    (pairOrd X Y π ∧ pairOrd X Z π) ↔ pairOrd X (Y ∪ Z) π := by
  simp only [pairOrd, mem_union]
  exact ⟨fun ⟨hy, hz⟩ x hx u hu ↦ hu.elim (fun h ↦ hy x hx u h) (fun h ↦ hz x hx u h),
    fun h ↦ ⟨fun x hx y hy ↦ h x hx y (Or.inl hy), fun x hx z hz ↦ h x hx z (Or.inr hz)⟩⟩

private lemma pairOrd_restrictLeft_iff {α : Type*} {A W X Y : Finset α}
    {N m : ℕ} (hWA : W ⊆ A) (hW : W.card = m) (hXW : X ⊆ W) (hYW : Y ⊆ W)
    (π : ↥A ≃ Fin N) : pairOrd X Y π ↔ pairOrd X Y (restrictLeft hWA hW π) :=
  ⟨fun h x hx y hy ↦ (restrictLeft_lt_iff hWA hW π x y).mpr
     (h ⟨x.1, hWA x.2⟩ hx ⟨y.1, hWA y.2⟩ hy),
   fun h x hx y hy ↦ (restrictLeft_lt_iff hWA hW π ⟨x.1, hXW hx⟩ ⟨y.1, hYW hy⟩).mp
     (h ⟨x.1, hXW hx⟩ hx ⟨y.1, hYW hy⟩ hy)⟩

private lemma pairOrd_restrictRight_iff {α : Type*} [DecidableEq α] {A W X Y : Finset α}
    {N m : ℕ} (hWA : W ⊆ A) (hW : W.card = m) (hXW : X ⊆ A \ W) (hYW : Y ⊆ A \ W)
    (π : ↥A ≃ Fin N) : pairOrd X Y π ↔ pairOrd X Y (restrictRight hWA hW π) :=
  ⟨fun h x hx y hy ↦ (restrictRight_lt_iff hWA hW π x y).mpr
     (h ⟨x.1, (mem_sdiff.mp x.2).1⟩ hx ⟨y.1, (mem_sdiff.mp y.2).1⟩ hy),
   fun h x hx y hy ↦ (restrictRight_lt_iff hWA hW π ⟨x.1, hXW hx⟩ ⟨y.1, hYW hy⟩).mp
     (h ⟨x.1, hXW hx⟩ hx ⟨y.1, hYW hy⟩ hy)⟩

private lemma card_pairOrd_block {α : Type*} [DecidableEq α] {B U V : Finset α} {m a b : ℕ}
    (hB : U ∪ V = B) (hUV : Disjoint U V) (hU : U.card = a) (hV : V.card = b) (hm : m = a + b)
    [DecidablePred (pairOrd (N := m) (A := B) U V)] :
    (univ.filter (pairOrd (N := m) (A := B) U V)).card = a.factorial * b.factorial := by
  classical
  subst hB hm
  let P (σ : ↥(U ∪ V) ≃ Fin (a + b)) : Prop :=
    ∀ u : ↥U, ∀ v : ↥V, σ ⟨u.1, mem_union_left V u.2⟩ < σ ⟨v.1, mem_union_right U v.2⟩
  have hcongr : univ.filter (pairOrd (N := a + b) (A := U ∪ V) U V) = univ.filter P := by
    rw [Finset.ext_iff]; intro σ; rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, pairOrd, P]
    exact ⟨fun h u v ↦ h _ u.2 _ v.2, fun h x hx y hy ↦ h ⟨x.1, hx⟩ ⟨y.1, hy⟩⟩
  rw [hcongr]; exact card_filter_binary_block hUV hU hV

/-- For disjoint subsets `U, V ⊆ A` of sizes `a` and `b` inside an `N`-element set `A`, the number
of orderings `π : ↥A ≃ Fin N` with `U <_π V` multiplied by `C(a + b, a)` equals `N!`. -/
theorem card_pairOrd_general {α : Type*} [DecidableEq α] {A U V : Finset α} {N a b : ℕ}
    (hA : A.card = N) (hUA : U ⊆ A) (hVA : V ⊆ A)
    (hUV : Disjoint U V) (hU : U.card = a) (hV : V.card = b)
    [DecidablePred (pairOrd (N := N) (A := A) U V)] :
    (univ.filter (pairOrd (N := N) (A := A) U V)).card * (a + b).choose a = N.factorial := by
  classical
  have hWA : U ∪ V ⊆ A := union_subset hUA hVA
  have hW : (U ∪ V).card = a + b := by rw [card_union_of_disjoint hUV, hU, hV]
  have hsplit := card_filter_of_split hA hWA hW (pairOrd U V) (pairOrd U V)
    (fun π ↦ pairOrd_restrictLeft_iff hWA hW subset_union_left subset_union_right π)
  rw [hsplit, card_pairOrd_block (B := U ∪ V) (m := a + b) rfl hUV hU hV rfl]
  have hle : a + b ≤ N := hW ▸ hA ▸ card_le_card hWA
  have hch1 : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ a + b)
  calc
    N.choose (a + b) * (a.factorial * b.factorial) * (N - (a + b)).factorial * (a + b).choose a
        = N.choose (a + b) * ((a + b).choose a * a.factorial * b.factorial) *
            (N - (a + b)).factorial := by ring
    _ = N.choose (a + b) * (a + b).factorial * (N - (a + b)).factorial := by rw [hch1]
    _ = N.factorial := Nat.choose_mul_factorial_mul_factorial hle

/-- For four pairwise disjoint `k`-element subsets `X₁, Y₁, X₂, Y₂ ⊆ A` (`|A| = N`), the number of
orderings `π : ↥A ≃ Fin N` satisfying `X₁ <_π Y₁` and `X₂ <_π Y₂` multiplied by `C(2k, k)²` equals
`N!`. -/
theorem card_pairOrd_disj4 {α : Type*} [DecidableEq α] {A : Finset α} {N k : ℕ}
    (hA : A.card = N) {X₁ Y₁ X₂ Y₂ : Finset α}
    (hX₁A : X₁ ⊆ A) (hY₁A : Y₁ ⊆ A) (hX₂A : X₂ ⊆ A) (hY₂A : Y₂ ⊆ A)
    (h₁₂ : Disjoint X₁ Y₁) (h₁₃ : Disjoint X₁ X₂) (h₁₄ : Disjoint X₁ Y₂)
    (h₂₃ : Disjoint Y₁ X₂) (h₂₄ : Disjoint Y₁ Y₂) (h₃₄ : Disjoint X₂ Y₂)
    (hX₁ : X₁.card = k) (hY₁ : Y₁.card = k) (hX₂ : X₂.card = k) (hY₂ : Y₂.card = k)
    [DecidablePred fun π : ↥A ≃ Fin N ↦ pairOrd X₁ Y₁ π ∧ pairOrd X₂ Y₂ π] :
    (univ.filter fun π : ↥A ≃ Fin N ↦ pairOrd X₁ Y₁ π ∧ pairOrd X₂ Y₂ π).card *
        ((2 * k).choose k) ^ 2 = N.factorial := by
  classical
  let W₁ := X₁ ∪ Y₁; let W₂ := X₂ ∪ Y₂; let W := W₁ ∪ W₂
  have hW₁₂ : Disjoint W₁ W₂ := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨h₁₃, h₁₄⟩, disjoint_union_right.mpr ⟨h₂₃, h₂₄⟩⟩
  have hW₁ : W₁.card = 2 * k := by rw [card_union_of_disjoint h₁₂, hX₁, hY₁, two_mul]
  have hW₂ : W₂.card = 2 * k := by rw [card_union_of_disjoint h₃₄, hX₂, hY₂, two_mul]
  have hW : W.card = 4 * k := by rw [card_union_of_disjoint hW₁₂, hW₁, hW₂]; omega
  have hWA : W ⊆ A := union_subset (union_subset hX₁A hY₁A) (union_subset hX₂A hY₂A)
  have hWW₁ : X₂ ∪ Y₂ = W \ W₁ := (union_sdiff_cancel_left hW₁₂).symm
  have hsplit := card_filter_of_split hA hWA hW (fun π ↦ pairOrd X₁ Y₁ π ∧ pairOrd X₂ Y₂ π)
    (fun σ ↦ pairOrd X₁ Y₁ σ ∧ pairOrd X₂ Y₂ σ) (fun π ↦ and_congr
      (pairOrd_restrictLeft_iff hWA hW (subset_union_left.trans subset_union_left)
        (subset_union_right.trans subset_union_left) π)
      (pairOrd_restrictLeft_iff hWA hW (subset_union_left.trans subset_union_right)
        (subset_union_right.trans subset_union_right) π))
  have hsplitW := card_filter_of_split_both (subset_union_left : W₁ ⊆ W) hW₁
    (fun σ : ↥W ≃ Fin (4 * k) ↦ pairOrd X₁ Y₁ σ ∧ pairOrd X₂ Y₂ σ) (pairOrd X₁ Y₁) (pairOrd X₂ Y₂)
    (fun σ ↦ and_congr
      (pairOrd_restrictLeft_iff (subset_union_left : W₁ ⊆ W) hW₁ subset_union_left
        subset_union_right σ)
      (pairOrd_restrictRight_iff (subset_union_left : W₁ ⊆ W) hW₁ (hWW₁ ▸ subset_union_left)
        (hWW₁ ▸ subset_union_right) σ))
  rw [hsplit, hsplitW, card_pairOrd_block (B := W₁) (m := 2 * k) rfl h₁₂ hX₁ hY₁ (two_mul k),
    card_pairOrd_block (B := W \ W₁) (m := 4 * k - 2 * k) hWW₁ h₃₄ hX₂ hY₂ (by omega)]
  have h4k : 4 * k ≤ N := hW ▸ hA ▸ card_le_card hWA
  have hch2 : (4 * k).choose (2 * k) * (2 * k).factorial * (2 * k).factorial =
      (4 * k).factorial := by
    simpa [show 4 * k - 2 * k = 2 * k by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 4 * k)
  calc
    N.choose (4 * k) * ((4 * k).choose (2 * k) * (k.factorial * k.factorial) *
        (k.factorial * k.factorial)) * (N - 4 * k).factorial * ((2 * k).choose k) ^ 2
        = N.choose (4 * k) * ((4 * k).choose (2 * k) * ((2 * k).choose k * k.factorial *
            k.factorial) * ((2 * k).choose k * k.factorial * k.factorial)) *
            (N - 4 * k).factorial := by ring
    _ = N.choose (4 * k) * ((4 * k).choose (2 * k) * (2 * k).factorial * (2 * k).factorial) *
          (N - 4 * k).factorial := by rw [choose_two_mul_factorial k]
    _ = N.choose (4 * k) * (4 * k).factorial * (N - 4 * k).factorial := by rw [hch2]
    _ = N.factorial := Nat.choose_mul_factorial_mul_factorial h4k

/-- For three pairwise disjoint `k`-element subsets `X, Y, Z ⊆ A` (`|A| = N`, `0 < k`), the number
of orderings `π : ↥A ≃ Fin N` satisfying the chain `X <_π Y <_π Z` multiplied by
`C(3k, 2k) * C(2k, k)` equals `N!`. -/
theorem card_pairOrd_chain3 {α : Type*} [DecidableEq α] {A : Finset α} {N k : ℕ}
    (hA : A.card = N) {X Y Z : Finset α}
    (hXA : X ⊆ A) (hYA : Y ⊆ A) (hZA : Z ⊆ A)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hX : X.card = k) (hY : Y.card = k) (hZ : Z.card = k) (hk : 0 < k)
    [DecidablePred fun π : ↥A ≃ Fin N ↦ pairOrd X Y π ∧ pairOrd Y Z π] :
    (univ.filter fun π : ↥A ≃ Fin N ↦ pairOrd X Y π ∧ pairOrd Y Z π).card *
        ((3 * k).choose (2 * k) * (2 * k).choose k) = N.factorial := by
  classical
  let W := X ∪ Y ∪ Z
  have hW : W.card = 3 * k := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hXZ, hYZ⟩),
      card_union_of_disjoint hXY, hX, hY, hZ]; ring
  have hWA : W ⊆ A := union_subset (union_subset hXA hYA) hZA
  have hsplit := card_filter_of_split hA hWA hW (fun π ↦ pairOrd X Y π ∧ pairOrd Y Z π)
    (fun σ ↦ pairOrd X Y σ ∧ pairOrd Y Z σ) (fun π ↦ and_congr
      (pairOrd_restrictLeft_iff hWA hW (subset_union_left.trans subset_union_left)
        (subset_union_right.trans subset_union_left) π)
      (pairOrd_restrictLeft_iff hWA hW (subset_union_right.trans subset_union_left)
        subset_union_right π))
  have hP : (univ.filter fun σ : ↥W ≃ Fin (3 * k) ↦ pairOrd X Y σ ∧ pairOrd Y Z σ).card =
      k.factorial * k.factorial * k.factorial := by
    have hcongr : (univ.filter fun σ : ↥W ≃ Fin (3 * k) ↦ pairOrd X Y σ ∧ pairOrd Y Z σ) =
        univ.filter fun σ : ↥W ≃ Fin (3 * k) ↦
          (∀ x : ↥X, ∀ y : ↥Y, σ ⟨x.1, mem_union_left Z (mem_union_left Y x.2)⟩ <
            σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩) ∧
          (∀ y : ↥Y, ∀ z : ↥Z, σ ⟨y.1, mem_union_left Z (mem_union_right X y.2)⟩ <
            σ ⟨z.1, mem_union_right (X ∪ Y) z.2⟩) := by
      rw [Finset.ext_iff]; intro σ; rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, pairOrd]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y ↦ h1 _ x.2 _ y.2, fun y z ↦ h2 _ y.2 _ z.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun x hx y hy ↦ h1 ⟨x.1, hx⟩ ⟨y.1, hy⟩,
          fun y hy z hz ↦ h2 ⟨y.1, hy⟩ ⟨z.1, hz⟩⟩⟩
    rw [hcongr]; exact card_filter_ternary_chain hXY hXZ hYZ hX hY hZ hk
  rw [hsplit, hP]
  have h3k : 3 * k ≤ N := hW ▸ hA ▸ card_le_card hWA
  have hch2 : (3 * k).choose (2 * k) * (2 * k).factorial * k.factorial = (3 * k).factorial := by
    simpa [show 3 * k - 2 * k = k by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 3 * k)
  calc
    N.choose (3 * k) * (k.factorial * k.factorial * k.factorial) * (N - 3 * k).factorial *
        ((3 * k).choose (2 * k) * (2 * k).choose k)
        = N.choose (3 * k) * ((3 * k).choose (2 * k) * ((2 * k).choose k * k.factorial *
            k.factorial) * k.factorial) * (N - 3 * k).factorial := by ring
    _ = N.choose (3 * k) * ((3 * k).choose (2 * k) * (2 * k).factorial * k.factorial) *
          (N - 3 * k).factorial := by rw [choose_two_mul_factorial k]
    _ = N.choose (3 * k) * (3 * k).factorial * (N - 3 * k).factorial := by rw [hch2]
    _ = N.factorial := Nat.choose_mul_factorial_mul_factorial h3k

/-- For three pairwise disjoint `k`-element subsets `X, Y, Z ⊆ A` (`|A| = N`), the number of
orderings `π : ↥A ≃ Fin N` satisfying `X <_π Z` and `Y <_π Z` multiplied by `C(3k, k)` equals
`N!`. -/
theorem card_pairOrd_join3 {α : Type*} [DecidableEq α] {A : Finset α} {N k : ℕ}
    (hA : A.card = N) {X Y Z : Finset α}
    (hXA : X ⊆ A) (hYA : Y ⊆ A) (hZA : Z ⊆ A)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hX : X.card = k) (hY : Y.card = k) (hZ : Z.card = k)
    [DecidablePred fun π : ↥A ≃ Fin N ↦ pairOrd X Z π ∧ pairOrd Y Z π] :
    (univ.filter fun π : ↥A ≃ Fin N ↦ pairOrd X Z π ∧ pairOrd Y Z π).card *
        (3 * k).choose k = N.factorial := by
  classical
  have hcongr : (univ.filter fun π : ↥A ≃ Fin N ↦ pairOrd X Z π ∧ pairOrd Y Z π) =
      univ.filter (pairOrd (X ∪ Y) Z) := by
    rw [Finset.ext_iff]; intro π; rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]; exact pairOrd_union_left X Y Z π
  have hsymm : (3 * k).choose k = (2 * k + k).choose (2 * k) := by
    rw [show 2 * k + k = 3 * k by ring, ← Nat.choose_symm (by omega : 2 * k ≤ 3 * k),
      show 3 * k - 2 * k = k by omega]
  rw [hcongr, hsymm]
  exact card_pairOrd_general hA (union_subset hXA hYA) hZA
    (disjoint_union_left.mpr ⟨hXZ, hYZ⟩) (by rw [card_union_of_disjoint hXY, hX, hY, two_mul]) hZ

/-- For three pairwise disjoint `k`-element subsets `X, Y, Z ⊆ A` (`|A| = N`), the number of
orderings `π : ↥A ≃ Fin N` satisfying `X <_π Y` and `X <_π Z` multiplied by `C(3k, k)` equals
`N!`. -/
theorem card_pairOrd_fork3 {α : Type*} [DecidableEq α] {A : Finset α} {N k : ℕ}
    (hA : A.card = N) {X Y Z : Finset α}
    (hXA : X ⊆ A) (hYA : Y ⊆ A) (hZA : Z ⊆ A)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hX : X.card = k) (hY : Y.card = k) (hZ : Z.card = k)
    [DecidablePred fun π : ↥A ≃ Fin N ↦ pairOrd X Y π ∧ pairOrd X Z π] :
    (univ.filter fun π : ↥A ≃ Fin N ↦ pairOrd X Y π ∧ pairOrd X Z π).card *
        (3 * k).choose k = N.factorial := by
  classical
  have hcongr : (univ.filter fun π : ↥A ≃ Fin N ↦ pairOrd X Y π ∧ pairOrd X Z π) =
      univ.filter (pairOrd X (Y ∪ Z)) := by
    rw [Finset.ext_iff]; intro π; rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]; exact pairOrd_union_right X Y Z π
  rw [hcongr, show 3 * k = k + 2 * k by ring]
  exact card_pairOrd_general hA hXA (union_subset hYA hZA)
    (disjoint_union_right.mpr ⟨hXY, hXZ⟩) hX (by rw [card_union_of_disjoint hYZ, hY, hZ, two_mul])

end PairOrdCounting

end Papers.arxiv_2510_01509
