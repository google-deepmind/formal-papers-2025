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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2506_11609.BinaryTree

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Forest Swap Subgroup and Support Distribution (`arxiv-2506.11609`)

This module develops the intrinsic elementary abelian swap subgroup `swapSubgroup P ≤ P` of a
Sylow $2$-subgroup $P \in \mathrm{Syl}_2(S_n)$, its characterization on `sylowWreath 2 n` as
the stabilizer of all positive-height vertices of `BinaryForestVertex n`, its rank
$\lfloor n / 2 \rfloor$ and exact support-size distribution, and the recursive
maximal-swapped-vertex (`eq:big-sum` / `eq:m_h`) upper bound on fixed-support elements of
$P \setminus \mathrm{swapSubgroup}(P)$, all scoped strictly inside
`namespace Papers.arxiv_2506_11609`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `swapSubgroup_smul`, `card_swapSubgroup_support_congr`, `card_diff_swapSubgroup_support_congr`
- `sylowWreathToPerm_mem_swapSubgroup_iff`, `sylowWreath_swapSubgroup_coe_eq`
- `exists_disjoint_swaps_swapSubgroup`, `swapSubgroup_mulEquiv`, `card_swapSubgroup`,
  `swapSubgroup_mul_comm`, `card_swapSubgroup_support_eq`,
  `card_diff_swapSubgroup_support_eq_zero_of_odd`,
  `card_diff_swapSubgroup_support_eq_zero_of_le_two`,
  `card_diff_swapSubgroup_support_eq_zero_of_gt`, `card_diff_swapSubgroup_support_le_bigSum`

## Source correspondence

Source file: `main.tex` (lines 136–185):
- Elementary abelian subgroup $A \le P$ stabilizing positive-height vertices (line 136):
  `sylowWreathToPerm_mem_swapSubgroup_iff`, `sylowWreath_swapSubgroup_coe_eq`,
  `exists_disjoint_swaps_swapSubgroup`, `swapSubgroup_mulEquiv`.
- `\label{key-lemma}` (1)–(2), `\label{eq:m_h}` (lines 150–184):
  `card_swapSubgroup_support_eq`, `card_diff_swapSubgroup_support_le_bigSum`.
-/

public section

namespace Papers.arxiv_2506_11609

open PaperLib.PermutationWreathProduct
open scoped Finset Pointwise

/-! ### 1. Sylow Conjugacy Transport for `swapSubgroup` -/

private lemma isSwap_mulAut_conj {α : Type*} [DecidableEq α]
    (x : Equiv.Perm α) {g : Equiv.Perm α} (hg : g.IsSwap) : (MulAut.conj x g).IsSwap := by
  obtain ⟨a, b, hab, rfl⟩ := hg
  refine ⟨x a, x b, x.injective.ne hab, Equiv.ext fun z ↦ ?_⟩
  simp only [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def]
  by_cases hza : z = x a
  · subst hza; simp
  · by_cases hzb : z = x b
    · subst hzb; simp [hab.symm]
    · have h1 : x.symm z ≠ a := fun h ↦ hza (by rw [← h, x.apply_symm_apply])
      have h2 : x.symm z ≠ b := fun h ↦ hzb (by rw [← h, x.apply_symm_apply])
      simp [hza, hzb, h1, h2]

private lemma isSwap_mulAut_conj_iff {α : Type*} [DecidableEq α]
    (x g : Equiv.Perm α) : (MulAut.conj x g).IsSwap ↔ g.IsSwap := by
  refine ⟨fun h ↦ ?_, isSwap_mulAut_conj x⟩
  have h' := isSwap_mulAut_conj x⁻¹ h; rwa [map_inv, MulAut.inv_apply_self] at h'

private lemma disjoint_mulAut_conj {α : Type*}
    (x : Equiv.Perm α) {g₁ g₂ : Equiv.Perm α} (hd : g₁.Disjoint g₂) :
    (MulAut.conj x g₁).Disjoint (MulAut.conj x g₂) := fun y ↦
  (hd (x.symm y)).imp
    (fun h1 ↦ by simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, h1])
    (fun h2 ↦ by simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, h2])

private lemma swapSubgroup_smul_le {α : Type*} [DecidableEq α]
    (x : Equiv.Perm α) (P : Sylow 2 (Equiv.Perm α)) :
    swapSubgroup (x • P) ≤ MulAut.conj x • swapSubgroup P := by
  rw [swapSubgroup_def, Subgroup.closure_le]; rintro h ⟨hhP, hhSwap⟩
  let g : Equiv.Perm α := (MulAut.conj x)⁻¹ h
  have hgh : MulAut.conj x g = h := MulAut.apply_inv_self _ _ h
  have hgP : g ∈ (P : Subgroup (Equiv.Perm α)) := by
    have hm := Subgroup.smul_mem_pointwise_smul h (MulAut.conj x)⁻¹ (x • P).toSubgroup hhP
    rwa [Sylow.coe_subgroup_smul, inv_smul_smul] at hm
  rw [← hgh]
  exact Subgroup.smul_mem_pointwise_smul g (MulAut.conj x) (swapSubgroup P)
    (mem_swapSubgroup_of_isSwap hgP ((isSwap_mulAut_conj_iff x g).mp (hgh.symm ▸ hhSwap)))

/-- Conjugation equivariance of `swapSubgroup`: `swapSubgroup (x • P)` is the conjugate of
`swapSubgroup P` by `x`. -/
@[simp, grind =] theorem swapSubgroup_smul {α : Type*} [DecidableEq α]
    (x : Equiv.Perm α) (P : Sylow 2 (Equiv.Perm α)) :
    swapSubgroup (x • P) = MulAut.conj x • swapSubgroup P := by
  refine le_antisymm (swapSubgroup_smul_le x P) fun h hh ↦ ?_
  have hinv : (MulAut.conj x)⁻¹ h ∈ swapSubgroup P := by
    simpa using Subgroup.smul_mem_pointwise_smul h (MulAut.conj x)⁻¹ _ hh
  have hstep := swapSubgroup_smul_le x⁻¹ (x • P); rw [inv_smul_smul, map_inv] at hstep
  exact (Subgroup.smul_mem_pointwise_smul_iff (a := (MulAut.conj x)⁻¹)).mp (hstep hinv)

private lemma mulAut_conj_mem_swapSubgroup_iff {α : Type*} [DecidableEq α]
    (x : Equiv.Perm α) (P : Sylow 2 (Equiv.Perm α)) (g : Equiv.Perm α) :
    MulAut.conj x g ∈ swapSubgroup (x • P) ↔ g ∈ swapSubgroup P := by
  rw [swapSubgroup_smul]; exact Subgroup.smul_mem_pointwise_smul_iff

private lemma mulAut_conj_mem_sylow_iff {α : Type*}
    (x : Equiv.Perm α) (P : Sylow 2 (Equiv.Perm α)) (g : Equiv.Perm α) :
    MulAut.conj x g ∈ ((x • P : Sylow 2 (Equiv.Perm α)) : Subgroup (Equiv.Perm α)) ↔
      g ∈ (P : Subgroup (Equiv.Perm α)) := by
  rw [Sylow.coe_subgroup_smul]; exact Subgroup.smul_mem_pointwise_smul_iff

private def swapSubgroupEquivSMul {α : Type*} [DecidableEq α]
    (x : Equiv.Perm α) (P : Sylow 2 (Equiv.Perm α)) :
    swapSubgroup P ≃* swapSubgroup (x • P) where
  toFun g := ⟨MulAut.conj x g.1, (mulAut_conj_mem_swapSubgroup_iff x P g.1).mpr g.2⟩
  invFun h := ⟨(MulAut.conj x).symm h.1,
    (mulAut_conj_mem_swapSubgroup_iff x P _).mp (by rw [MulEquiv.apply_symm_apply]; exact h.2)⟩
  left_inv g := Subtype.ext ((MulAut.conj x).symm_apply_apply g.1)
  right_inv h := Subtype.ext ((MulAut.conj x).apply_symm_apply h.1)
  map_mul' g₁ g₂ := Subtype.ext (map_mul (MulAut.conj x) g₁.1 g₂.1)

private lemma card_conj_subtype_eq {α : Type*} (x : Equiv.Perm α) (p q : Equiv.Perm α → Prop)
    (hpq : ∀ g, p g ↔ q (MulAut.conj x g)) :
    Nat.card {g : Equiv.Perm α // p g} = Nat.card {h : Equiv.Perm α // q h} :=
  Nat.card_congr
    { toFun := fun g ↦ ⟨MulAut.conj x g.1, (hpq g.1).mp g.2⟩
      invFun := fun h ↦ ⟨(MulAut.conj x).symm h.1,
        (hpq _).mpr (by rw [MulEquiv.apply_symm_apply]; exact h.2)⟩
      left_inv := fun g ↦ Subtype.ext ((MulAut.conj x).symm_apply_apply g.1)
      right_inv := fun h ↦ Subtype.ext ((MulAut.conj x).apply_symm_apply h.1) }

/-- Any two Sylow `2`-subgroups of `Equiv.Perm α` have the same number of elements in their
`swapSubgroup` of support size `s`. -/
theorem card_swapSubgroup_support_congr {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Sylow 2 (Equiv.Perm α)) (s : ℕ) :
    Nat.card {g : Equiv.Perm α // g ∈ swapSubgroup P ∧ #g.support = s} =
      Nat.card {g : Equiv.Perm α // g ∈ swapSubgroup Q ∧ #g.support = s} := by
  obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm α) P Q
  exact card_conj_subtype_eq x _ _ fun g ↦ by
    rw [mulAut_conj_mem_swapSubgroup_iff, MulAut.conj_apply, Equiv.Perm.card_support_conj]

/-- Any two Sylow `2`-subgroups of `Equiv.Perm α` have the same number of elements outside their
`swapSubgroup` of support size `s`. -/
theorem card_diff_swapSubgroup_support_congr {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Sylow 2 (Equiv.Perm α)) (s : ℕ) :
    Nat.card {g : Equiv.Perm α //
      g ∈ (P : Subgroup (Equiv.Perm α)) ∧ g ∉ swapSubgroup P ∧ #g.support = s} =
    Nat.card {g : Equiv.Perm α //
      g ∈ (Q : Subgroup (Equiv.Perm α)) ∧ g ∉ swapSubgroup Q ∧ #g.support = s} := by
  obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm α) P Q
  exact card_conj_subtype_eq x _ _ fun g ↦ by
    rw [mulAut_conj_mem_sylow_iff, mulAut_conj_mem_swapSubgroup_iff, MulAut.conj_apply,
      Equiv.Perm.card_support_conj]

/-! ### 2. Forest-Level Swapped Vertices and `swapSubgroup (sylowWreath 2 n)` -/

private def forestSlice {n : ℕ} (S : Finset (BinaryForestVertex n))
    (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]) :
    Finset (BinaryTreeVertex r.1) :=
  Finset.univ.filter fun u ↦ BinaryForestVertex.mk r i u ∈ S

private def forestSetSigmaEquiv {n : ℕ} (S : Finset (BinaryForestVertex n)) :
    {v : BinaryForestVertex n // v ∈ S} ≃
      Σ (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]),
        {u : BinaryTreeVertex r.1 // u ∈ forestSlice S r i} where
  toFun v := ⟨v.1.1, v.1.2.1, ⟨v.1.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩⟩
  invFun p := ⟨BinaryForestVertex.mk p.1 p.2.1 p.2.2.1, (Finset.mem_filter.mp p.2.2.2).2⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl

private lemma sum_forestSlice {n : ℕ} (S : Finset (BinaryForestVertex n))
    (f : BinaryForestVertex n → ℕ) : ∑ v ∈ S, f v = ∑ r : Fin (Nat.digits 2 n).length,
      ∑ i : Fin (Nat.digits 2 n)[r.1],
        ∑ u ∈ forestSlice S r i, f (BinaryForestVertex.mk r i u) := by
  rw [← Finset.sum_coe_sort S,
    ← Equiv.sum_comp (forestSetSigmaEquiv S).symm (fun x : S ↦ f x.1), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_coe_sort (forestSlice S r i) fun u ↦ f (BinaryForestVertex.mk r i u)

private lemma prod_forestSlice {n : ℕ} (S : Finset (BinaryForestVertex n))
    (f : BinaryForestVertex n → ℕ) : ∏ v ∈ S, f v = ∏ r : Fin (Nat.digits 2 n).length,
      ∏ i : Fin (Nat.digits 2 n)[r.1],
        ∏ u ∈ forestSlice S r i, f (BinaryForestVertex.mk r i u) := by
  rw [← Finset.prod_coe_sort S,
    ← Equiv.prod_comp (forestSetSigmaEquiv S).symm (fun x : S ↦ f x.1), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ ↦
    Finset.prod_coe_sort (forestSlice S r i) fun u ↦ f (BinaryForestVertex.mk r i u)

private def forestSwappedVertices {n : ℕ} (g : SylowWreathCarrier 2 n) :
    Finset (BinaryForestVertex n) :=
  Finset.univ.filter fun v ↦ v.2.2 ∈ treeSwappedVertices (g v.1 v.2.1)

private lemma mk_mem_forestSwappedVertices_iff {n : ℕ} (g : SylowWreathCarrier 2 n)
    (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]) (u : BinaryTreeVertex r.1) :
    BinaryForestVertex.mk r i u ∈ forestSwappedVertices g ↔ u ∈ treeSwappedVertices (g r i) := by
  rw [forestSwappedVertices, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]; rfl

private lemma forestSlice_forestSwappedVertices {n : ℕ} (g : SylowWreathCarrier 2 n)
    (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]) :
    forestSlice (forestSwappedVertices g) r i = treeSwappedVertices (g r i) := by
  ext u; simp [forestSlice, mk_mem_forestSwappedVertices_iff]

private lemma one_le_height_of_mem_forestSwappedVertices {n : ℕ} {g : SylowWreathCarrier 2 n}
    {v : BinaryForestVertex n} (hv : v ∈ forestSwappedVertices g) : 1 ≤ v.height := by
  obtain ⟨r, i, u, rfl⟩ := BinaryForestVertex.exists_mk_eq v
  exact one_le_height_of_mem_treeSwappedVertices ((mk_mem_forestSwappedVertices_iff g r i u).mp hv)

private lemma forall_one_le_height_smul_eq_iff_forestSwappedVertices {n : ℕ}
    (g : SylowWreathCarrier 2 n) : (∀ v : BinaryForestVertex n, 1 ≤ v.height → g • v = v) ↔
      ∀ v ∈ forestSwappedVertices g, v.height = 1 := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨r, i, u, rfl⟩ := BinaryForestVertex.exists_mk_eq v
    refine (forall_one_le_height_smul_eq_iff_treeSwappedVertices (g r i)).mp ?_ u
      ((mk_mem_forestSwappedVertices_iff g r i u).mp hv)
    intro x hx; have hfix := h (BinaryForestVertex.mk r i x) hx
    rw [BinaryForestVertex.smul_mk] at hfix
    exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hfix).2)).2
  · obtain ⟨r, i, u, rfl⟩ := BinaryForestVertex.exists_mk_eq v
    rw [BinaryForestVertex.smul_mk]; congr 1
    refine (forall_one_le_height_smul_eq_iff_treeSwappedVertices (g r i)).mpr ?_ u hv
    exact fun x hx ↦ h (BinaryForestVertex.mk r i x)
      ((mk_mem_forestSwappedVertices_iff g r i x).mpr hx)

private lemma sylowWreathToPerm_eq_permCongr (n : ℕ) (g : SylowWreathCarrier 2 n) :
    sylowWreathToPerm 2 n g =
      (digitsBlockEquiv 2 n).permCongr (sylowWreathSigmaHom 2 n g) := by
  apply Equiv.ext; intro y
  obtain ⟨⟨r, i, x⟩, rfl⟩ := (digitsBlockEquiv 2 n).surjective y; simp [Equiv.permCongr_apply]

private lemma card_support_eq_card_ne {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : #σ.support = Fintype.card {x : α // σ x ≠ x} := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Equiv.Perm.mem_support)

private lemma card_support_sylowWreathToPerm (n : ℕ) (g : SylowWreathCarrier 2 n) :
    #(sylowWreathToPerm 2 n g).support = ∑ v ∈ forestSwappedVertices g, 2 ^ v.height := by
  rw [sylowWreathToPerm_eq_permCongr, card_support_permCongr, card_support_eq_card_ne]
  have hmem (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1])
      (x : Fin (2 ^ r.1)) : sylowWreathSigmaHom 2 n g ⟨r, (i, x)⟩ ≠ ⟨r, (i, x)⟩ ↔
        iteratedCyclicWreathToPerm 2 r.1 (g r i) x ≠ x := by simp
  let e : {p : Σ r : Fin (Nat.digits 2 n).length,
      Fin (Nat.digits 2 n)[r.1] × Fin (2 ^ r.1) // sylowWreathSigmaHom 2 n g p ≠ p} ≃
      Σ (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]),
        {x : Fin (2 ^ r.1) // iteratedCyclicWreathToPerm 2 r.1 (g r i) x ≠ x} :=
    { toFun := fun p ↦ ⟨p.1.1, p.1.2.1, ⟨p.1.2.2, (hmem p.1.1 p.1.2.1 p.1.2.2).mp p.2⟩⟩
      invFun := fun q ↦ ⟨⟨q.1, (q.2.1, q.2.2.1)⟩, (hmem q.1 q.2.1 q.2.2.1).mpr q.2.2.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, sum_forestSlice]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← card_support_eq_card_ne, card_support_eq_sum_treeSwappedVertices (g r i),
    forestSlice_forestSwappedVertices]; rfl

private lemma forestSwappedVertices_eq_iff {n : ℕ} (g : SylowWreathCarrier 2 n)
    (S : Finset (BinaryForestVertex n)) : forestSwappedVertices g = S ↔
      ∀ (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]),
        treeSwappedVertices (g r i) = forestSlice S r i := by
  refine ⟨by rintro rfl r i; exact (forestSlice_forestSwappedVertices g r i).symm, fun h ↦ ?_⟩
  ext v; obtain ⟨r, i, u, rfl⟩ := BinaryForestVertex.exists_mk_eq v
  rw [mk_mem_forestSwappedVertices_iff, h r i, forestSlice, Finset.mem_filter,
    and_iff_right (Finset.mem_univ u)]

private lemma card_fiber_forestSwappedVertices_le {n : ℕ} (S : Finset (BinaryForestVertex n)) :
    #(Finset.univ.filter (fun g : SylowWreathCarrier 2 n ↦ forestSwappedVertices g = S)) ≤
      ∏ v ∈ S, 2 ^ (2 ^ v.height - 2) := by
  rw [← Fintype.card_subtype]
  let e : {g : SylowWreathCarrier 2 n // forestSwappedVertices g = S} ≃
      ∀ (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]),
        {w : iteratedCyclicWreath 2 r.1 // treeSwappedVertices w = forestSlice S r i} :=
    { toFun := fun g r i ↦ ⟨g.1 r i, (forestSwappedVertices_eq_iff g.1 S).mp g.2 r i⟩
      invFun := fun f ↦ ⟨fun r i ↦ (f r i).1,
        (forestSwappedVertices_eq_iff _ S).mpr fun r i ↦ (f r i).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_pi, prod_forestSlice]
  refine Finset.prod_le_prod fun r _ ↦ ?_; rw [Fintype.card_pi]
  refine Finset.prod_le_prod fun i _ ↦ ?_; rw [Fintype.card_subtype]
  exact card_fiber_treeSwappedVertices_le (forestSlice S r i)

private def forestHeightOneHom (n : ℕ) :
    ({v : BinaryForestVertex n // v.height = 1} → Multiplicative (ZMod 2)) →*
      SylowWreathCarrier 2 n :=
  MonoidHom.pi fun r : Fin (Nat.digits 2 n).length ↦
    MonoidHom.pi fun i : Fin (Nat.digits 2 n)[r.1] ↦ (treeHeightOneHom r.1).comp
      { toFun := fun c u ↦ c ⟨BinaryForestVertex.mk r i u.1, u.2⟩,
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

private lemma forestSwappedVertices_forestHeightOneHom (n : ℕ)
    (c : {v : BinaryForestVertex n // v.height = 1} → Multiplicative (ZMod 2)) :
    forestSwappedVertices (forestHeightOneHom n c) =
      (Finset.univ.filter (fun u ↦ c u ≠ 1)).map (Function.Embedding.subtype _) := by
  ext v; obtain ⟨r, i, u, rfl⟩ := BinaryForestVertex.exists_mk_eq v
  rw [mk_mem_forestSwappedVertices_iff]
  change u ∈ treeSwappedVertices (treeHeightOneHom r.1
    (fun x ↦ c ⟨BinaryForestVertex.mk r i x.1, x.2⟩)) ↔ _
  rw [treeSwappedVertices_treeHeightOneHom, Finset.mem_map, Finset.mem_map]
  refine ⟨fun ⟨⟨x, hx⟩, hc, h⟩ ↦ ?_, fun ⟨⟨v', hv'⟩, hc, heq⟩ ↦ ?_⟩
  · subst h; exact ⟨⟨BinaryForestVertex.mk r i x, hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩
  · obtain ⟨r', i', u', rfl⟩ := BinaryForestVertex.exists_mk_eq v'
    have hr : r' = r := (Sigma.mk.inj heq).1; subst hr
    rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2) with ⟨rfl, rfl⟩
    exact ⟨⟨u', hv'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩

private lemma forestHeightOneHom_injective (n : ℕ) : Function.Injective (forestHeightOneHom n) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro c hc; rw [MonoidHom.mem_ker] at hc
  have h0 : #(sylowWreathToPerm 2 n (forestHeightOneHom n c)).support = 0 := by
    rw [hc, map_one, Equiv.Perm.support_one, Finset.card_empty]
  rw [card_support_sylowWreathToPerm, forestSwappedVertices_forestHeightOneHom] at h0
  funext u; by_contra hne
  exact (Nat.two_pow_pos _).ne' <| Finset.sum_eq_zero_iff.mp h0 u.1 <|
    Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩, rfl⟩

private lemma mem_range_forestHeightOneHom_iff (n : ℕ) (g : SylowWreathCarrier 2 n) :
    g ∈ (forestHeightOneHom n).range ↔ ∀ v ∈ forestSwappedVertices g, v.height = 1 := by
  refine ⟨fun ⟨_, h⟩ _ hv ↦ ?_, fun hg ↦ ?_⟩
  · rw [← h, forestSwappedVertices_forestHeightOneHom, Finset.mem_map] at hv
    obtain ⟨u, _, rfl⟩ := hv; exact u.2
  · have hri (r : Fin (Nat.digits 2 n).length) (i : Fin (Nat.digits 2 n)[r.1]) :
        g r i ∈ (treeHeightOneHom r.1).range :=
      (mem_range_treeHeightOneHom_iff (g r i)).mpr fun u hu ↦
        hg (BinaryForestVertex.mk r i u) ((mk_mem_forestSwappedVertices_iff g r i u).mpr hu)
    choose f hf using hri
    exact ⟨fun v ↦ f v.1.1 v.1.2.1 ⟨v.1.2.2, v.2⟩, funext fun r ↦ funext fun i ↦ hf r i⟩

private noncomputable def heightOneFinEquiv (n : ℕ) :
    {v : BinaryForestVertex n // v.height = 1} ≃ Fin (n / 2) :=
  Fintype.equivFinOfCardEq (BinaryForestVertex.card_height_eq_one n)

private noncomputable def relabelHeightOneEquiv (n : ℕ) :
    (Fin (n / 2) → Multiplicative (ZMod 2)) ≃*
      ({v : BinaryForestVertex n // v.height = 1} → Multiplicative (ZMod 2)) where
  toFun c u := c (heightOneFinEquiv n u)
  invFun f i := f ((heightOneFinEquiv n).symm i)
  left_inv c := funext fun i ↦ congrArg c ((heightOneFinEquiv n).apply_symm_apply i)
  right_inv f := funext fun u ↦ congrArg f ((heightOneFinEquiv n).symm_apply_apply u)
  map_mul' _ _ := rfl

private noncomputable def sylowWreathSwapHom (n : ℕ) :
    (Fin (n / 2) → Multiplicative (ZMod 2)) →* Equiv.Perm (Fin n) :=
  ((sylowWreathToPerm 2 n).comp (forestHeightOneHom n)).comp (relabelHeightOneEquiv n).toMonoidHom

private lemma sylowWreathSwapHom_injective (n : ℕ) : Function.Injective (sylowWreathSwapHom n) :=
  (sylowWreathToPerm_injective 2 n).comp <|
    (forestHeightOneHom_injective n).comp (relabelHeightOneEquiv n).injective

private lemma card_support_sylowWreathSwapHom (n : ℕ)
    (c : Fin (n / 2) → Multiplicative (ZMod 2)) : #(sylowWreathSwapHom n c).support =
      2 * #(Finset.univ.filter (fun i : Fin (n / 2) ↦ c i ≠ 1)) := by
  change #(sylowWreathToPerm 2 n
    (forestHeightOneHom n (fun u ↦ c (heightOneFinEquiv n u)))).support = _
  rw [card_support_sylowWreathToPerm, forestSwappedVertices_forestHeightOneHom, Finset.sum_map]
  have hterm : ∀ u ∈ Finset.univ.filter
      (fun u : {v : BinaryForestVertex n // v.height = 1} ↦ c (heightOneFinEquiv n u) ≠ 1),
      2 ^ ((Function.Embedding.subtype _) u).height = 2 := by
    intro u _; change 2 ^ u.1.height = 2; rw [u.2, pow_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun u ↦ ⟨heightOneFinEquiv n u.1, u.2⟩
      invFun := fun i ↦ ⟨(heightOneFinEquiv n).symm i.1, by simpa using i.2⟩
      left_inv := fun u ↦ Subtype.ext ((heightOneFinEquiv n).symm_apply_apply u.1)
      right_inv := fun i ↦ Subtype.ext ((heightOneFinEquiv n).apply_symm_apply i.1) }

private def mulSingleTwo (m : ℕ) (i : Fin m) : Fin m → Multiplicative (ZMod 2) :=
  Pi.mulSingle i (Multiplicative.ofAdd 1)

private lemma mulSingleTwo_ne_one_iff {m : ℕ} (i j : Fin m) : mulSingleTwo m i j ≠ 1 ↔ j = i := by
  dsimp [mulSingleTwo]; by_cases hji : j = i
  · subst hji; rw [Pi.mulSingle_eq_same]; exact ⟨fun _ ↦ rfl, fun _ ↦ ofAdd_one_ne_one⟩
  · rw [Pi.mulSingle_eq_of_ne hji]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hji⟩

private lemma sylowWreathSwapHom_mulSingle_isSwap (n : ℕ) (i : Fin (n / 2)) :
    (sylowWreathSwapHom n (mulSingleTwo (n / 2) i)).IsSwap := by
  rw [← Equiv.Perm.card_support_eq_two, card_support_sylowWreathSwapHom]
  have hfilt : Finset.univ.filter (fun j : Fin (n / 2) ↦ mulSingleTwo (n / 2) i j ≠ 1) = {i} := by
    ext j; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), Finset.mem_singleton,
      mulSingleTwo_ne_one_iff]
  rw [hfilt, Finset.card_singleton, mul_one]

private lemma sylowWreathSwapHom_mulSingle_disjoint (n : ℕ) : Pairwise fun i j : Fin (n / 2) ↦
      (sylowWreathSwapHom n (mulSingleTwo (n / 2) i)).Disjoint
        (sylowWreathSwapHom n (mulSingleTwo (n / 2) j)) := by
  intro i j hij
  set τi := sylowWreathSwapHom n (mulSingleTwo (n / 2) i)
  set τj := sylowWreathSwapHom n (mulSingleTwo (n / 2) j)
  have hci := Equiv.Perm.card_support_eq_two.mpr (sylowWreathSwapHom_mulSingle_isSwap n i)
  have hcj := Equiv.Perm.card_support_eq_two.mpr (sylowWreathSwapHom_mulSingle_isSwap n j)
  have hcmul : #(τi * τj).support = 4 := by
    rw [show τi * τj = sylowWreathSwapHom n (mulSingleTwo (n / 2) i * mulSingleTwo (n / 2) j)
      from (map_mul _ _ _).symm, card_support_sylowWreathSwapHom]
    have hfilt : Finset.univ.filter (fun l : Fin (n / 2) ↦
        (mulSingleTwo (n / 2) i * mulSingleTwo (n / 2) j) l ≠ 1) = {i, j} := by
      ext l; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ l), Finset.mem_insert,
        Finset.mem_singleton, Pi.mul_apply]; dsimp [mulSingleTwo]
      by_cases hli : l = i
      · subst hli; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, mul_one]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ofAdd_one_ne_one⟩
      · by_cases hlj : l = j
        · subst hlj; rw [Pi.mulSingle_eq_of_ne hij.symm, Pi.mulSingle_eq_same, one_mul]
          exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ofAdd_one_ne_one⟩
        · rw [Pi.mulSingle_eq_of_ne hli, Pi.mulSingle_eq_of_ne hlj, one_mul]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ h.elim (absurd · hli) (absurd · hlj)⟩
    rw [hfilt, Finset.card_pair hij]
  have hunion : 4 ≤ #(τi.support ∪ τj.support) :=
    hcmul ▸ Finset.card_le_card (Equiv.Perm.support_mul_le τi τj)
  have hadd := Finset.card_union_add_card_inter τi.support τj.support; rw [hci, hcj] at hadd
  rw [Equiv.Perm.disjoint_iff_disjoint_support, Finset.disjoint_iff_inter_eq_empty]
  exact Finset.card_eq_zero.mp (by omega)

private lemma sylowWreathSwapHom_range_eq_closure (n : ℕ) : Subgroup.closure
      (Set.range fun i : Fin (n / 2) ↦ sylowWreathSwapHom n (mulSingleTwo (n / 2) i)) =
      (sylowWreathSwapHom n).range := by
  let H := Subgroup.closure
    (Set.range fun i : Fin (n / 2) ↦ sylowWreathSwapHom n (mulSingleTwo (n / 2) i))
  refine le_antisymm (Subgroup.closure_le _ |>.mpr fun _ ⟨i, h⟩ ↦ h ▸ ⟨mulSingleTwo (n / 2) i, rfl⟩)
    fun _ ⟨c, h⟩ ↦ h ▸ ?_
  refine Subgroup.pi_mem_of_mulSingle_mem (H := H.comap (sylowWreathSwapHom n)) c fun i ↦ ?_
  change sylowWreathSwapHom n (Pi.mulSingle i (c i)) ∈ H
  rcases mul_zmod_two_eq_one_or_ofAdd_one (c i) with h1 | h1
  · rw [h1, Pi.mulSingle_one, map_one]; exact one_mem H
  · rw [h1]; exact Subgroup.subset_closure ⟨i, rfl⟩

private lemma sylowWreathSwapHom_range_eq_swapSubgroup (n : ℕ) :
    (sylowWreathSwapHom n).range = swapSubgroup (sylowWreath 2 n) := by
  refine le_antisymm ?_ ?_
  · rw [← sylowWreathSwapHom_range_eq_closure, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
    refine mem_swapSubgroup_of_isSwap ?_ (sylowWreathSwapHom_mulSingle_isSwap n i)
    rw [coe_sylowWreath]; exact ⟨forestHeightOneHom n _, rfl⟩
  · rw [swapSubgroup_def, Subgroup.closure_le]; rintro σ ⟨hσP, hσSwap⟩
    rw [coe_sylowWreath, mem_sylowWreathSubgroup_iff] at hσP; obtain ⟨g, rfl⟩ := hσP
    have hcard : ∑ v ∈ forestSwappedVertices g, 2 ^ v.height = 2 :=
      (card_support_sylowWreathToPerm n g).symm.trans (Equiv.Perm.card_support_eq_two.mpr hσSwap)
    have hh1 : ∀ v ∈ forestSwappedVertices g, v.height = 1 := fun v hv ↦ by
      have h1 := one_le_height_of_mem_forestSwappedVertices hv
      have hpow_le := (Finset.single_le_sum (f := fun u : BinaryForestVertex n ↦ 2 ^ u.height)
        (fun _ _ ↦ Nat.zero_le _) hv).trans_eq hcard
      by_contra hne
      have h2 : 2 ≤ v.height := by omega
      have h4 := (rfl : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h2)
      omega
    obtain ⟨c, rfl⟩ := (mem_range_forestHeightOneHom_iff n g).mpr hh1
    refine ⟨(relabelHeightOneEquiv n).symm c, ?_⟩
    change sylowWreathToPerm 2 n
      (forestHeightOneHom n (relabelHeightOneEquiv n ((relabelHeightOneEquiv n).symm c))) = _
    rw [(relabelHeightOneEquiv n).apply_symm_apply]

/-- Membership in `swapSubgroup (sylowWreath 2 n)` for elements of `SylowWreathCarrier 2 n` is
equivalent to stabilizing every vertex of `BinaryForestVertex n` of height at least `1`. -/
theorem sylowWreathToPerm_mem_swapSubgroup_iff (n : ℕ) (g : SylowWreathCarrier 2 n) :
    sylowWreathToPerm 2 n g ∈ swapSubgroup (sylowWreath 2 n) ↔
      ∀ v : BinaryForestVertex n, 1 ≤ v.height → g • v = v := by
  rw [← sylowWreathSwapHom_range_eq_swapSubgroup,
    forall_one_le_height_smul_eq_iff_forestSwappedVertices, ← mem_range_forestHeightOneHom_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨relabelHeightOneEquiv n c, sylowWreathToPerm_injective 2 n hc⟩,
    fun ⟨c, h⟩ ↦ h ▸ ⟨(relabelHeightOneEquiv n).symm c, ?_⟩⟩
  change sylowWreathToPerm 2 n
    (forestHeightOneHom n (relabelHeightOneEquiv n ((relabelHeightOneEquiv n).symm c))) = _
  rw [(relabelHeightOneEquiv n).apply_symm_apply]

/-- **Stabilization characterization of `swapSubgroup` (`main.tex:136`)**: under
`sylowWreathToPerm 2 n`, `swapSubgroup (sylowWreath 2 n)` is the image of the subgroup of elements
fixing every binary-forest vertex of positive height. -/
theorem sylowWreath_swapSubgroup_coe_eq (n : ℕ) :
    (swapSubgroup (sylowWreath 2 n) : Set (Equiv.Perm (Fin n))) = (sylowWreathToPerm 2 n) ''
        {g : SylowWreathCarrier 2 n | ∀ v : BinaryForestVertex n, 1 ≤ v.height → g • v = v} := by
  ext σ; simp only [SetLike.mem_coe, Set.mem_image]
  refine ⟨fun hσ ↦ ?_, fun ⟨g, hg, h⟩ ↦ h ▸ (sylowWreathToPerm_mem_swapSubgroup_iff n g).mpr hg⟩
  have hP := swapSubgroup_le (sylowWreath 2 n) hσ
  rw [coe_sylowWreath, mem_sylowWreathSubgroup_iff] at hP; obtain ⟨g, rfl⟩ := hP
  exact ⟨g, (sylowWreathToPerm_mem_swapSubgroup_iff n g).mp hσ, rfl⟩

/-! ### 3. Structure and Support Counts of `swapSubgroup P` and `P \ swapSubgroup P` -/

private lemma natCard_eq_zero_of_not {X : Type*} (h : X → False) : Nat.card X = 0 := by
  have heq : Nat.card X = Nat.card Empty := Nat.card_congr
    { toFun := fun x ↦ (h x).elim, invFun := fun e ↦ Empty.elim e,
      left_inv := fun x ↦ (h x).elim, right_inv := fun e ↦ Empty.elim e }
  rw [heq, Nat.card_eq_fintype_card]; rfl

/-- Every Sylow `2`-subgroup `P` of `Equiv.Perm (Fin n)` has `swapSubgroup P` generated by `n / 2`
pairwise disjoint transpositions. -/
theorem exists_disjoint_swaps_swapSubgroup {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    ∃ τ : Fin (n / 2) → Equiv.Perm (Fin n),
      (∀ i, (τ i).IsSwap) ∧ Pairwise (fun i j ↦ (τ i).Disjoint (τ j)) ∧
        Subgroup.closure (Set.range τ) = swapSubgroup P := by
  obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n)) (sylowWreath 2 n) P
  let τ0 (i : Fin (n / 2)) := sylowWreathSwapHom n (mulSingleTwo (n / 2) i)
  refine ⟨fun i ↦ MulAut.conj x (τ0 i),
    fun i ↦ isSwap_mulAut_conj x (sylowWreathSwapHom_mulSingle_isSwap n i),
    fun _ _ hij ↦ disjoint_mulAut_conj x (sylowWreathSwapHom_mulSingle_disjoint n hij), ?_⟩
  rw [swapSubgroup_smul, ← sylowWreathSwapHom_range_eq_swapSubgroup,
    ← sylowWreathSwapHom_range_eq_closure]
  have hsmul : MulAut.conj x • Subgroup.closure (Set.range τ0) =
      (Subgroup.closure (Set.range τ0)).map (MulAut.conj x).toMonoidHom := rfl
  rw [hsmul, MonoidHom.map_closure]; congr 1; ext; simp [τ0]

/-- For every `P : Sylow 2 (Equiv.Perm (Fin n))`, `swapSubgroup P` is isomorphic to the elementary
abelian `2`-group `Fin (n / 2) → Multiplicative (ZMod 2)`. -/
theorem swapSubgroup_mulEquiv {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nonempty (swapSubgroup P ≃* (Fin (n / 2) → Multiplicative (ZMod 2))) := by
  obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n)) (sylowWreath 2 n) P
  let e0 := (MonoidHom.ofInjective (sylowWreathSwapHom_injective n)).trans
    (MulEquiv.subgroupCongr (sylowWreathSwapHom_range_eq_swapSubgroup n))
  exact ⟨(swapSubgroupEquivSMul x (sylowWreath 2 n)).symm.trans e0.symm⟩

/-- For every `P : Sylow 2 (Equiv.Perm (Fin n))`, `swapSubgroup P` has cardinality `2 ^ (n / 2)`. -/
theorem card_swapSubgroup {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card (swapSubgroup P) = 2 ^ (n / 2) := by
  obtain ⟨e⟩ := swapSubgroup_mulEquiv P
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Multiplication in `swapSubgroup P` is commutative for any `P : Sylow 2 (Equiv.Perm (Fin n))`. -/
theorem swapSubgroup_mul_comm {n : ℕ} (P : Sylow 2 (Equiv.Perm (Fin n)))
    {a b : Equiv.Perm (Fin n)} (ha : a ∈ swapSubgroup P) (hb : b ∈ swapSubgroup P) :
    a * b = b * a := by
  obtain ⟨e⟩ := swapSubgroup_mulEquiv P
  have hcomm : (⟨a, ha⟩ : swapSubgroup P) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ :=
    e.injective (by rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val hcomm

private lemma filter_ofSuppSet (m : ℕ) (T : Finset (Fin m)) : Finset.univ.filter (fun i : Fin m ↦
      (if i ∈ T then Multiplicative.ofAdd (1 : ZMod 2) else 1) ≠ 1) = T := by
  ext i; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  split_ifs with hi
  · exact ⟨fun _ ↦ hi, fun _ ↦ ofAdd_one_ne_one⟩
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hi⟩

/-- Exact count of support-`s` permutations in `swapSubgroup P` (`main.tex:150`):
$\binom{\lfloor n / 2 \rfloor}{s / 2}$ when $s$ is even, and $0$ when $s$ is odd. -/
theorem card_swapSubgroup_support_eq {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) (s : ℕ) :
    Nat.card {g : Equiv.Perm (Fin n) // g ∈ swapSubgroup P ∧ #g.support = s} =
      if Even s then (n / 2).choose (s / 2) else 0 := by
  rw [card_swapSubgroup_support_congr P (sylowWreath 2 n) s]
  let Cset := Finset.univ.filter fun c : Fin (n / 2) → Multiplicative (ZMod 2) ↦
    2 * #(Finset.univ.filter (fun i ↦ c i ≠ 1)) = s
  have hC : Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ swapSubgroup (sylowWreath 2 n) ∧ #g.support = s} = #Cset := by
    rw [← Finset.card_map ⟨sylowWreathSwapHom n, sylowWreathSwapHom_injective n⟩,
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_); rw [Finset.mem_map]
    refine ⟨fun ⟨hA, hs⟩ ↦ ?_, fun ⟨c, hc, heq⟩ ↦ ?_⟩
    · rw [← sylowWreathSwapHom_range_eq_swapSubgroup] at hA; obtain ⟨c, rfl⟩ := hA
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c,
        (card_support_sylowWreathSwapHom n c).symm.trans hs⟩, rfl⟩
    · subst heq; exact ⟨sylowWreathSwapHom_range_eq_swapSubgroup n ▸ ⟨c, rfl⟩,
        (card_support_sylowWreathSwapHom n c).trans (Finset.mem_filter.mp hc).2⟩
  rw [hC]; split_ifs with hs
  · obtain ⟨k, rfl⟩ := hs; rw [(by omega : (k + k) / 2 = k), ← Fintype.card_coe]
    let ePowerset : {c // c ∈ Cset} ≃ (Finset.univ : Finset (Fin (n / 2))).powersetCard k :=
      { toFun := fun c ↦ ⟨Finset.univ.filter (fun i ↦ c.1 i ≠ 1), Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by have := (Finset.mem_filter.mp c.2).2; omega⟩⟩
        invFun := fun T ↦ ⟨fun i ↦ if i ∈ T.1 then Multiplicative.ofAdd 1 else 1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [filter_ofSuppSet, (Finset.mem_powersetCard.mp T.2).2]; omega⟩⟩
        left_inv := fun c ↦ Subtype.ext <| funext fun i ↦ by
          dsimp only; by_cases hi : c.1 i ≠ 1
          · have hm : i ∈ Finset.univ.filter (fun j ↦ c.1 j ≠ 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            split_ifs; exact ((mul_zmod_two_eq_one_or_ofAdd_one (c.1 i)).resolve_left hi).symm
          · push Not at hi; simp [hi]
        right_inv := fun T ↦ Subtype.ext (filter_ofSuppSet (n / 2) T.1) }
    rw [Fintype.card_congr ePowerset, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c _ hc ↦ hs ⟨#(Finset.univ.filter (fun i ↦ c i ≠ 1)), by omega⟩

/-- No element of `P \ swapSubgroup P` has odd support size. -/
theorem card_diff_swapSubgroup_support_eq_zero_of_odd {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) {s : ℕ} (hs : ¬ Even s) :
    Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} = 0 := by
  rw [card_diff_swapSubgroup_support_congr P (sylowWreath 2 n) s]
  refine natCard_eq_zero_of_not fun ⟨σ, hσP, _, hσs⟩ ↦ hs ?_
  rw [coe_sylowWreath, mem_sylowWreathSubgroup_iff] at hσP; obtain ⟨g, rfl⟩ := hσP
  rw [← hσs, card_support_sylowWreathToPerm]
  refine Finset.even_sum _ fun v hv ↦ ⟨2 ^ (v.height - 1), ?_⟩
  conv_lhs => rw [← Nat.sub_add_cancel (one_le_height_of_mem_forestSwappedVertices hv)]
  rw [pow_succ']; omega

/-- No element of `P \ swapSubgroup P` has support size `≤ 2`: support `0` is `1 ∈ swapSubgroup P`,
support `1` is impossible, and support `2` implies `IsSwap` and membership in `swapSubgroup P`. -/
theorem card_diff_swapSubgroup_support_eq_zero_of_le_two {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) {s : ℕ} (hs : s ≤ 2) :
    Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} = 0 := by
  refine natCard_eq_zero_of_not fun ⟨g, hgP, hgNotA, hgs⟩ ↦ ?_
  have hle : #g.support ≤ 2 := hgs ▸ hs
  interval_cases hcard : #g.support
  · exact hgNotA ((Equiv.Perm.card_support_eq_zero.mp hcard) ▸ one_mem (swapSubgroup P))
  · exact g.card_support_ne_one hcard
  · exact hgNotA (mem_swapSubgroup_of_isSwap hgP (Equiv.Perm.card_support_eq_two.mp hcard))

/-- No element of `P \ swapSubgroup P` has support size strictly greater than `n`. -/
theorem card_diff_swapSubgroup_support_eq_zero_of_gt {n : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) {s : ℕ} (hs : n < s) :
    Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧ g ∉ swapSubgroup P ∧ #g.support = s} = 0 :=
  natCard_eq_zero_of_not fun ⟨g, _, _, hgs⟩ ↦ by
    have := (Finset.card_le_univ g.support).trans_eq (Fintype.card_fin n); omega

private lemma cast_choose_le_pow_div_factorial {N n r : ℕ} (hN : N ≤ n) :
    (N.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)), mul_comm]
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N r).symm.le.trans
    ((Nat.descFactorial_le_pow N r).trans (Nat.pow_le_pow_left hN r))

/-- **Upper bound `(eq:big-sum)` / `(eq:m_h)` (`main.tex:174–184`)**: for every `k ≥ 2` and every
Sylow `2`-subgroup `P : Sylow 2 (Equiv.Perm (Fin n))`, the number of elements in
`P \ swapSubgroup P` of support `2 * k` is bounded above by
$2^{2k} \sum_{(m_i)} \prod_{i=0}^{k-1} n^{m_i} / m_i!$ over nonnegative tuples
$m : \mathrm{Fin}\,k \to \mathrm{Fin}\,(k + 1)$ satisfying $\sum_{i=0}^{k-1} 2^i m_i = k$ and
$m_0 < k$. -/
theorem card_diff_swapSubgroup_support_le_bigSum {n k : ℕ}
    (P : Sylow 2 (Equiv.Perm (Fin n))) (hk : 2 ≤ k) :
    (Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ (P : Subgroup (Equiv.Perm (Fin n))) ∧
        g ∉ swapSubgroup P ∧ #g.support = 2 * k} : ℝ) ≤
      (2 : ℝ) ^ (2 * k) * ∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin (k + 1) ↦
          (∑ i : Fin k, 2 ^ i.1 * (m i).1 = k) ∧ ∀ i : Fin k, i.1 = 0 → (m i).1 < k),
        ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) := by
  rw [card_diff_swapSubgroup_support_congr P (sylowWreath 2 n) (2 * k)]
  let Sfun := forestSwappedVertices (n := n)
  let badCarrier : Finset (SylowWreathCarrier 2 n) := Finset.univ.filter fun g ↦
    (¬ ∀ v ∈ Sfun g, v.height = 1) ∧ ∑ v ∈ Sfun g, 2 ^ v.height = 2 * k
  have hmem_bad (g : SylowWreathCarrier 2 n) : g ∈ badCarrier ↔
      sylowWreathToPerm 2 n g ∉ swapSubgroup (sylowWreath 2 n) ∧
        #(sylowWreathToPerm 2 n g).support = 2 * k := by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ g),
      sylowWreathToPerm_mem_swapSubgroup_iff,
      forall_one_le_height_smul_eq_iff_forestSwappedVertices, card_support_sylowWreathToPerm]
  have hcard_bad : Nat.card {g : Equiv.Perm (Fin n) //
      g ∈ ((sylowWreath 2 n : Sylow 2 (Equiv.Perm (Fin n))) : Subgroup (Equiv.Perm (Fin n))) ∧
        g ∉ swapSubgroup (sylowWreath 2 n) ∧ #g.support = 2 * k} = #badCarrier := by
    rw [← Finset.card_map ⟨sylowWreathToPerm 2 n, sylowWreathToPerm_injective 2 n⟩,
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_); rw [Finset.mem_map]
    refine ⟨fun ⟨hP, hA, hs⟩ ↦ ?_, fun ⟨g, hg, heq⟩ ↦ ?_⟩
    · rw [coe_sylowWreath, mem_sylowWreathSubgroup_iff] at hP
      obtain ⟨g, rfl⟩ := hP; exact ⟨g, (hmem_bad g).mpr ⟨hA, hs⟩, rfl⟩
    · subst heq; exact ⟨by rw [coe_sylowWreath]; exact ⟨g, rfl⟩, ((hmem_bad g).mp hg).1,
        ((hmem_bad g).mp hg).2⟩
  rw [hcard_bad]
  let validSets := badCarrier.image Sfun
  have hbad_le : #badCarrier ≤ 2 ^ (2 * k) * #validSets := by
    rw [Finset.card_eq_sum_card_image Sfun badCarrier]
    refine (Finset.sum_le_sum fun S hS ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hS
    calc
      #(badCarrier.filter (fun g ↦ Sfun g = Sfun g0))
        ≤ #(Finset.univ.filter (fun g ↦ Sfun g = Sfun g0)) := Finset.card_le_card fun g hg ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2⟩
      _ ≤ ∏ v ∈ Sfun g0, 2 ^ (2 ^ v.height - 2) := card_fiber_forestSwappedVertices_le (Sfun g0)
      _ ≤ ∏ v ∈ Sfun g0, 2 ^ (2 ^ v.height) :=
          Finset.prod_le_prod fun _ _ ↦ Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ 2)
      _ = 2 ^ (∑ v ∈ Sfun g0, 2 ^ v.height) :=
          Finset.prod_pow_eq_pow_sum (Sfun g0) (fun v ↦ 2 ^ v.height) 2
      _ = 2 ^ (2 * k) := by rw [(Finset.mem_filter.mp hg0).2.2]
  let bigSumSet : Finset (Fin k → Fin (k + 1)) := Finset.univ.filter fun m ↦
    (∑ i : Fin k, 2 ^ i.1 * (m i).1 = k) ∧ ∀ i : Fin k, i.1 = 0 → (m i).1 < k
  let profile (S : Finset (BinaryForestVertex n)) : Fin k → Fin (k + 1) :=
    fun i ↦ ⟨min k #(S.filter (fun v ↦ v.height = i.1 + 1)),
      Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hvalid_props : ∀ S ∈ validSets, (∀ v ∈ S, 1 ≤ v.height ∧ v.height ≤ k) ∧
      (∀ i : Fin k, (profile S i).1 = #(S.filter (fun v ↦ v.height = i.1 + 1))) ∧
      profile S ∈ bigSumSet := by
    intro S hS; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hgNotA, hgSupp⟩ := (Finset.mem_filter.mp hg).2
    have h1 : ∀ v ∈ Sfun g, 1 ≤ v.height := fun _ ↦ one_le_height_of_mem_forestSwappedVertices
    have hhalf_sum : ∑ v ∈ Sfun g, 2 ^ (v.height - 1) = k := by
      have h2mul : 2 * ∑ v ∈ Sfun g, 2 ^ (v.height - 1) = ∑ v ∈ Sfun g, 2 ^ v.height := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv ↦ ?_
        conv_rhs => rw [← Nat.sub_add_cancel (h1 v hv)]
        rw [pow_succ']
      omega
    have hvk : ∀ v ∈ Sfun g, 1 ≤ v.height ∧ v.height ≤ k := fun v hv ↦ by
      refine ⟨h1 v hv, ?_⟩
      have := (Finset.single_le_sum (f := fun u : BinaryForestVertex n ↦
        2 ^ (u.height - 1)) (fun _ _ ↦ Nat.zero_le _) hv).trans_eq hhalf_sum
      have := Nat.lt_two_pow_self (n := v.height - 1); omega
    have hcard_S_le : #(Sfun g) ≤ k := (by simp : #(Sfun g) = ∑ _v ∈ Sfun g, 1).trans_le
      ((Finset.sum_le_sum fun _ _ ↦ Nat.one_le_two_pow).trans_eq hhalf_sum)
    have hprof_val : ∀ i : Fin k,
        (profile (Sfun g) i).1 = #((Sfun g).filter (fun v ↦ v.height = i.1 + 1)) :=
      fun _ ↦ Nat.min_eq_right ((Finset.card_filter_le _ _).trans hcard_S_le)
    have hsum_m : ∑ i : Fin k, 2 ^ i.1 * (profile (Sfun g) i).1 = k := by
      let idxOf (v : BinaryForestVertex n) : Fin k :=
        if h : v.height - 1 < k then ⟨v.height - 1, h⟩ else ⟨0, by omega⟩
      have hmaps_idx : ∀ v ∈ Sfun g, idxOf v ∈ (Finset.univ : Finset (Fin k)) :=
        fun _ _ ↦ Finset.mem_univ _
      conv_rhs => rw [← hhalf_sum, ← Finset.sum_fiberwise_of_maps_to hmaps_idx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfib_eq : (Sfun g).filter (fun v ↦ idxOf v = i) =
          (Sfun g).filter (fun v ↦ v.height = i.1 + 1) := by
        ext v; simp only [Finset.mem_filter]; refine and_congr_right fun hv ↦ ?_
        have hv1 : 1 ≤ v.height := (hvk v hv).1
        have hvk' : v.height ≤ k := (hvk v hv).2
        dsimp only [idxOf]; split_ifs with hlt
        · rw [Fin.ext_iff]; dsimp; omega
        · exfalso; omega
      rw [hfib_eq, hprof_val i]
      have hconst : ∀ v ∈ (Sfun g).filter (fun v ↦ v.height = i.1 + 1),
          2 ^ (v.height - 1) = 2 ^ i.1 :=
        fun _ hv ↦ by rw [(Finset.mem_filter.mp hv).2, Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hm0_lt : ∀ i : Fin k, i.1 = 0 → (profile (Sfun g) i).1 < k := fun i hi0 ↦ by
      by_contra hge
      have heq_k : #((Sfun g).filter (fun v ↦ v.height = 1)) = k := by
        have hle := ((Sfun g).card_filter_le (fun v ↦ v.height = i.1 + 1)).trans hcard_S_le
        simpa [hi0] using (hprof_val i).symm.trans (by omega : (profile (Sfun g) i).1 = k)
      have hsub_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (heq_k ▸ hcard_S_le)
      exact hgNotA fun v hv ↦ by
        have hv' : v ∈ (Sfun g).filter (fun u ↦ u.height = 1) := by rwa [hsub_eq]
        exact (Finset.mem_filter.mp hv').2
    exact ⟨hvk, hprof_val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_m, hm0_lt⟩⟩
  have hvalid_partition :
      #validSets = ∑ m ∈ bigSumSet, #(validSets.filter (fun S ↦ profile S = m)) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext S; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hS ↦ ⟨profile S, (hvalid_props S hS).2.2, hS, rfl⟩, fun ⟨_, _, hS, _⟩ ↦ hS⟩
    · intro m₁ _ m₂ _ hm
      change _root_.Disjoint (validSets.filter (fun S ↦ profile S = m₁))
        (validSets.filter (fun S ↦ profile S = m₂))
      rw [Finset.disjoint_left]
      exact fun _ h₁ h₂ ↦ hm ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hfiber_m : ∀ m ∈ bigSumSet, (#(validSets.filter (fun S ↦ profile S = m)) : ℝ) ≤
      ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) := by
    intro m _
    let Hslice (i : Fin k) := Finset.univ.filter
      (fun v : BinaryForestVertex n ↦ v.height = i.1 + 1)
    let toSlices (S : Finset (BinaryForestVertex n)) (i : Fin k) :=
      S.filter (fun v ↦ v.height = i.1 + 1)
    have hslice_mem {S : Finset (BinaryForestVertex n)}
        (hS : ∀ v ∈ S, 1 ≤ v.height ∧ v.height ≤ k) (v : BinaryForestVertex n) :
        v ∈ S ↔ ∃ i : Fin k, v ∈ toSlices S i :=
      ⟨fun hv ↦ let ⟨hv1, hvk⟩ := hS v hv
        ⟨⟨v.height - 1, by omega⟩, Finset.mem_filter.mpr ⟨hv, by dsimp; omega⟩⟩,
       fun ⟨_, hi⟩ ↦ (Finset.mem_filter.mp hi).1⟩
    have hmaps_pi : ∀ S ∈ validSets.filter (fun S ↦ profile S = m),
        toSlices S ∈ Fintype.piFinset fun i : Fin k ↦ (Hslice i).powersetCard (m i).1 := by
      intro S hS; obtain ⟨hS_val, rfl⟩ := Finset.mem_filter.mp hS; rw [Fintype.mem_piFinset]
      exact fun i ↦ Finset.mem_powersetCard.mpr
        ⟨fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩,
          ((hvalid_props S hS_val).2.1 i).symm⟩
    have hinj_pi : Set.InjOn toSlices ↑(validSets.filter (fun S ↦ profile S = m)) := by
      intro S₁ hS₁ S₂ hS₂ heq; ext v
      rw [hslice_mem (hvalid_props S₁ (Finset.mem_filter.mp hS₁).1).1,
        hslice_mem (hvalid_props S₂ (Finset.mem_filter.mp hS₂).1).1, heq]
    have hnat_le : #(validSets.filter (fun S ↦ profile S = m)) ≤
        ∏ i : Fin k, (#(Hslice i)).choose (m i).1 :=
      (Finset.card_le_card_of_injOn toSlices hmaps_pi hinj_pi).trans_eq
        ((Fintype.card_piFinset _).trans
          (Finset.prod_congr rfl fun _ _ ↦ Finset.card_powersetCard _ _))
    have hreal_le : (#(validSets.filter (fun S ↦ profile S = m)) : ℝ) ≤
        ∏ i : Fin k, ((#(Hslice i)).choose (m i).1 : ℝ) := by exact_mod_cast hnat_le
    refine hreal_le.trans (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_)
    exact cast_choose_le_pow_div_factorial
      (BinaryForestVertex.card_filter_height_eq_le n (i.1 + 1))
  calc
    (#badCarrier : ℝ) ≤ ((2 ^ (2 * k) * #validSets : ℕ) : ℝ) := by exact_mod_cast hbad_le
    _ = (2 : ℝ) ^ (2 * k) * (#validSets : ℝ) := by push_cast; rfl
    _ = (2 : ℝ) ^ (2 * k) *
          ∑ m ∈ bigSumSet, (#(validSets.filter (fun S ↦ profile S = m)) : ℝ) := by
        rw [hvalid_partition, Nat.cast_sum]
    _ ≤ (2 : ℝ) ^ (2 * k) *
          ∑ m ∈ bigSumSet, ∏ i : Fin k, (n : ℝ) ^ (m i).1 / ((m i).1.factorial : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfiber_m) (by positivity)

end Papers.arxiv_2506_11609
