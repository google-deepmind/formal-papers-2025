module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Sylow
public import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
public import Papers.arxiv_2505_08495.IntersectionBounds

/-!
# Sylow `p`-Rank Bound for `𝓑(n, 2, k₁, k₂)` Lattice Tilings

This module proves Section 2, Lemma 2.8 of `arXiv:2505.08495v1` under standard
Lean axioms using `AddCommGroup.pRank` (`PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm`): for
every prime `p ∈ [2, k₁]`, the Sylow `p`-rank of `G` is at most `3` when `k₁ + k₂ = 3` and at
most `2` otherwise (including `(k₁, k₂, p) = (13, 6, 7)`).

## Main declarations

* `Papers.arxiv_2505_08495.IsBallTilingSet.pRank_le`: Section 2, Lemma 2.8.

## Source correspondence

* Section 2, `\label{lem13}` (`L272–277`): `pRank_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08495

/-! ### 1. `p`-torsion and `p`-core cardinality identities via `AddCommGroup.pRank` -/

private def kerPowEquivTorsionBy (G : Type*) [CommGroup G] (p : ℕ) :
    MonoidHom.ker (powMonoidHom p : G →* G) ≃ AddSubgroup.torsionBy (Additive G) (p : ℤ) where
  toFun x := ⟨Additive.ofMul x.1, AddSubgroup.torsionBy.nsmul_iff.mpr <|
    congrArg Additive.ofMul (MonoidHom.mem_ker.mp x.2)⟩
  invFun y := ⟨Additive.toMul y.1, MonoidHom.mem_ker.mpr <|
    congrArg Additive.toMul (AddSubgroup.torsionBy.nsmul_iff.mp y.2)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem natCard_ker_powMonoidHom_eq (G : Type*) [CommGroup G] [Finite G]
    (p : ℕ) (hp : p.Prime) :
    Nat.card (MonoidHom.ker (powMonoidHom p : G →* G)) = p ^ AddCommGroup.pRank (Additive G) p := by
  have : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
  rw [Nat.card_congr (kerPowEquivTorsionBy G p),
    AddCommGroup.card_torsionBy_prime_eq_pow_pRank hp]

private theorem natCard_range_powMonoidHom_eq (G : Type*) [CommGroup G] [Finite G]
    (p : ℕ) (hp : p.Prime) :
    Nat.card (MonoidHom.range (powMonoidHom p : G →* G)) *
      p ^ AddCommGroup.pRank (Additive G) p = Nat.card G := by
  let f : G →* G := powMonoidHom p
  have h1 : Nat.card f.ker * f.ker.index = Nat.card G := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, natCard_ker_powMonoidHom_eq G p hp, mul_comm] at h1; exact h1

namespace IsBallTilingSet

section Helpers

variable {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}

private theorem exists_two_mul_choose_two (n : ℕ) :
    ∃ v, n * (n - 1) = 2 * v ∧ n.choose 2 = v := by
  rcases Nat.even_mul_pred_self n |>.two_dvd with ⟨v, hv⟩
  exact ⟨v, hv, by rw [Nat.choose_two_right, hv, Nat.mul_div_cancel_left _ (by decide)]⟩

private theorem ncard_biUnion_finset_le {α β : Type*}
    (s : Finset α) (f : α → Set β) : (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem ncard_biUnion_finset {α β : Type*} [Finite β]
    (s : Finset α) (f : α → Set β) (hdisj : (s : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_left]; rintro y hya hyu; simp only [Set.mem_iUnion] at hyu
      obtain ⟨b, hbs, hyb⟩ := hyu
      exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbs)) (fun hEq ↦ ha (hEq ▸ hbs))) hya hyb
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp,
      Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
      Finset.sum_insert ha, ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private theorem sum_ncard_le_ncard_biUnion_add_inter {α β : Type*} [DecidableEq α] [Finite β]
    (s : Finset α) (f : α → Set β) :
    ∑ a ∈ s, (f a).ncard ≤
      (⋃ a ∈ s, f a).ncard + ∑ a ∈ s, ∑ b ∈ s.erase a, (f a ∩ f b).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdiff := Set.ncard_union_add_ncard_inter (f a) (⋃ x ∈ s, f x)
      (Set.toFinite _) (Set.toFinite _)
    have hinter : (f a ∩ ⋃ x ∈ s, f x).ncard ≤ ∑ x ∈ s, (f a ∩ f x).ncard := by
      rw [show (f a ∩ ⋃ x ∈ s, f x) = ⋃ x ∈ s, (f a ∩ f x) by ext y; simp]
      exact ncard_biUnion_finset_le s _
    have hsum_er : ∑ b ∈ s, ∑ c ∈ (insert a s).erase b, (f b ∩ f c).ncard =
        (∑ b ∈ s, (f b ∩ f a).ncard) + ∑ b ∈ s, ∑ c ∈ s.erase b, (f b ∩ f c).ncard := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have her : (insert a s).erase b = insert a (s.erase b) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        have hab : a ≠ b := fun hEq ↦ ha (hEq ▸ hb)
        exact ⟨fun ⟨hxb, hx⟩ ↦ hx.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨hxb, h⟩),
          fun hx ↦ hx.elim (fun h ↦ ⟨h ▸ hab, Or.inl h⟩) (fun ⟨hxb, h⟩ ↦ ⟨hxb, Or.inr h⟩)⟩
      rw [her, Finset.sum_insert (fun hmem ↦ ha (Finset.mem_of_mem_erase hmem))]
    rw [Finset.sum_insert ha, show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp,
      Finset.sum_insert ha, Finset.erase_insert ha, hsum_er]; omega

private def pMultiplesIcc (k₁ k₂ p : ℕ) : Finset ℤ :=
  ((Finset.Icc 1 (k₁ / p)).image fun m : ℕ ↦ (p : ℤ) * (m : ℤ)) ∪
    ((Finset.Icc 1 (k₂ / p)).image fun m : ℕ ↦ -((p : ℤ) * (m : ℤ)))

private theorem mem_pMultiplesIcc {k₁ k₂ p : ℕ} (hp : 0 < p) {x : ℤ}
    (hx : x ∈ pMultiplesIcc k₁ k₂ p) :
    x ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) ∧ ((p : ℤ) ∣ x) := by
  simp only [pMultiplesIcc, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx
  rcases hx with ⟨m, ⟨hm1, hmk⟩, rfl⟩ | ⟨m, ⟨hm1, hmk⟩, rfl⟩
  · have hmul : p * m ≤ k₁ := by linarith [(Nat.le_div_iff_mul_le hp).mp hmk]
    have : (0 : ℤ) < (p : ℤ) * (m : ℤ) := by positivity
    rw [mem_puncturedIcc]; exact ⟨⟨by omega, by exact_mod_cast hmul, by omega⟩, ⟨(m : ℤ), rfl⟩⟩
  · have hmul : p * m ≤ k₂ := by linarith [(Nat.le_div_iff_mul_le hp).mp hmk]
    have : (0 : ℤ) < (p : ℤ) * (m : ℤ) := by positivity
    have hle : (p : ℤ) * (m : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast hmul
    rw [mem_puncturedIcc]; exact ⟨⟨by omega, by omega, by omega⟩, ⟨-(m : ℤ), by ring⟩⟩

private theorem card_pMultiplesIcc (k₁ k₂ p : ℕ) (hp : 0 < p) :
    (pMultiplesIcc k₁ k₂ p).card = k₁ / p + k₂ / p := by
  have hinj₁ : Function.Injective (fun m : ℕ ↦ (p : ℤ) * (m : ℤ)) :=
    fun _ _ hab ↦ Int.ofNat.inj (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hab)
  have hdisj : Disjoint ((Finset.Icc 1 (k₁ / p)).image fun m : ℕ ↦ (p : ℤ) * (m : ℤ))
      ((Finset.Icc 1 (k₂ / p)).image fun m : ℕ ↦ -((p : ℤ) * (m : ℤ))) := by
    rw [Finset.disjoint_left]; rintro x hx1 hx2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨b, hb, hEq⟩ := Finset.mem_image.mp hx2
    have : 1 ≤ a := (Finset.mem_Icc.mp ha).1; have : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have : (0 : ℤ) < (p : ℤ) * (a : ℤ) := by positivity
    have : (0 : ℤ) < (p : ℤ) * (b : ℤ) := by positivity
    omega
  rw [pMultiplesIcc, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj₁,
    Finset.card_image_of_injective _ (fun _ _ hab ↦ hinj₁ (neg_injective hab)),
    Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]

private theorem pow_mul_card_pCore_le (h : IsBallTilingSet k₁ k₂ T) {p : ℕ} [Fact p.Prime] :
    let y := k₁ / p + k₂ / p
    p ^ AddCommGroup.pRank (Additive G) p * (1 + T.ncard * y + T.ncard.choose 2 * y ^ 2) ≤
      Nat.card G := by
  classical
  have := h.finite_group; let Ip := pMultiplesIcc k₁ k₂ p
  let K : Set G := (MonoidHom.range (powMonoidHom p : G →* G) : Set G)
  have hmemI : ∀ i ∈ Ip, i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) ∧ ((p : ℤ) ∣ i) :=
    fun _ hi ↦ mem_pMultiplesIcc (Fact.out : p.Prime).pos hi
  have hpowK : ∀ {i : ℤ}, ((p : ℤ) ∣ i) → ∀ g : G, g ^ i ∈ K := by
    rintro i ⟨m, rfl⟩ g
    exact ⟨g ^ m, by simp [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul, mul_comm]⟩
  let Ioff := Ip.offDiag.filter fun q : ℤ × ℤ ↦ q.1 < q.2
  have hIoff_card : 2 * Ioff.card = Ip.card * (Ip.card - 1) := by
    have hunion : Ip.offDiag = Ioff ∪ Ioff.image Prod.swap := by
      ext q; simp only [Ioff, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
      constructor
      · rintro ⟨h1, h2, hne⟩; rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
        · exact Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩
        · exact absurd heq hne
        · exact Or.inr ⟨q.2, q.1, ⟨⟨h2, h1, hne.symm⟩, hgt⟩, Prod.ext rfl rfl⟩
      · rintro (⟨h1, _⟩ | ⟨a, b, ⟨⟨h1, h2, hne⟩, _⟩, heq⟩)
        · exact h1
        · subst heq; exact ⟨h2, h1, hne.symm⟩
    have hdisj : Disjoint Ioff (Ioff.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro q hq1 hq2
      obtain ⟨_, _, hq2', rfl, rfl⟩ := by simpa [Prod.swap] using Finset.mem_image.mp hq2
      have := (Finset.mem_filter.mp hq1).2; have := (Finset.mem_filter.mp hq2').2; omega
    have hcard := congr_arg Finset.card hunion
    rw [Finset.offDiag_card, ← Nat.mul_sub_one, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective] at hcard
    omega
  let U1 := ⋃ j ∈ Ip, powerSet T j
  let U2 := ⋃ j ∈ Ip, pairPowerSet T j j
  let U3 := ⋃ q ∈ Ioff, pairPowerSet T q.1 q.2
  have hU1 : U1.ncard = Ip.card * T.ncard := by
    rw [ncard_biUnion_finset Ip _ fun i hi j hj hij ↦
      h.disjoint_powerSet (hmemI i hi).1 (hmemI j hj).1 hij]
    rw [Finset.sum_congr rfl fun j hj ↦ h.ncard_powerSet (hmemI j hj).1,
      Finset.sum_const, smul_eq_mul]
  have hU2 : U2.ncard = Ip.card * T.ncard.choose 2 := by
    rw [ncard_biUnion_finset Ip _ fun i hi j hj hij ↦
      h.disjoint_pairPowerSet (hmemI i hi).1 (hmemI i hi).1 le_rfl
        (hmemI j hj).1 (hmemI j hj).1 le_rfl (fun hEq ↦ hij (congr_arg Prod.fst hEq))]
    rw [Finset.sum_congr rfl fun j hj ↦ h.ncard_pairPowerSet_diag (hmemI j hj).1,
      Finset.sum_const, smul_eq_mul]
  have hU3 : U3.ncard = Ioff.card * (T.ncard * (T.ncard - 1)) := by
    rw [ncard_biUnion_finset Ioff _ fun q₁ hq₁ q₂ hq₂ hne ↦ by
      simp only [Ioff, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hq₁ hq₂
      exact h.disjoint_pairPowerSet (hmemI q₁.1 hq₁.1.1).1 (hmemI q₁.2 hq₁.1.2.1).1 hq₁.2.le
        (hmemI q₂.1 hq₂.1.1).1 (hmemI q₂.2 hq₂.1.2.1).1 hq₂.2.le hne]
    rw [Finset.sum_congr rfl fun q hq ↦ by
        simp only [Ioff, Finset.mem_filter, Finset.mem_offDiag] at hq
        exact h.ncard_pairPowerSet_of_ne (hmemI q.1 hq.1.1).1 (hmemI q.2 hq.1.2.1).1 hq.2.ne,
      Finset.sum_const, smul_eq_mul]
  have hd1 : Disjoint ({1} : Set G) U1 := by
    rw [Set.disjoint_singleton_left, Set.mem_iUnion]; rintro ⟨j, hj⟩; rw [Set.mem_iUnion] at hj
    exact h.one_notMem_powerSet (hmemI j hj.1).1 hj.2
  have hd2 : Disjoint (({1} : Set G) ∪ U1) U2 := by
    rw [Set.disjoint_left]; rintro x (rfl | hx1) hx2
    · simp only [U2, Set.mem_iUnion] at hx2; obtain ⟨j, hj, hx⟩ := hx2
      exact h.one_notMem_pairPowerSet (hmemI j hj).1 (hmemI j hj).1 hx
    · simp only [U1, U2, Set.mem_iUnion] at hx1 hx2
      obtain ⟨l, hl, hxl⟩ := hx1; obtain ⟨j, hj, hxj⟩ := hx2
      exact Set.disjoint_left.mp
        (h.disjoint_powerSet_pairPowerSet (hmemI l hl).1 (hmemI j hj).1 (hmemI j hj).1) hxl hxj
  have hd3 : Disjoint (({1} : Set G) ∪ U1 ∪ U2) U3 := by
    rw [Set.disjoint_left]; rintro x ((rfl | hx1) | hx2) hx3
    · simp only [U3, Ioff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx3
      obtain ⟨q, ⟨⟨hq1, hq2, _⟩, _⟩, hx⟩ := hx3
      exact h.one_notMem_pairPowerSet (hmemI q.1 hq1).1 (hmemI q.2 hq2).1 hx
    · simp only [U1, U3, Ioff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx1 hx3
      obtain ⟨l, hl, hxl⟩ := hx1; obtain ⟨q, ⟨⟨hq1, hq2, _⟩, _⟩, hxq⟩ := hx3
      exact Set.disjoint_left.mp
        (h.disjoint_powerSet_pairPowerSet (hmemI l hl).1 (hmemI q.1 hq1).1 (hmemI q.2 hq2).1)
        hxl hxq
    · simp only [U2, U3, Ioff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx2 hx3
      obtain ⟨j, hj, hxj⟩ := hx2; obtain ⟨q, ⟨⟨hq1, hq2, _⟩, hlt⟩, hxq⟩ := hx3
      exact Set.disjoint_left.mp (h.disjoint_pairPowerSet (hmemI j hj).1 (hmemI j hj).1 le_rfl
        (hmemI q.1 hq1).1 (hmemI q.2 hq2).1 hlt.le (fun hEq ↦ hlt.ne
          ((congr_arg Prod.fst hEq).symm.trans (congr_arg Prod.snd hEq)))) hxj hxq
  have hsubK : ({1} : Set G) ∪ U1 ∪ U2 ∪ U3 ⊆ K := by
    rintro x (((rfl | hx1) | hx2) | hx3)
    · exact ⟨1, map_one _⟩
    · simp only [U1, Set.mem_iUnion] at hx1; obtain ⟨j, hj, g, _, rfl⟩ := hx1
      exact hpowK (hmemI j hj).2 g
    · simp only [U2, Set.mem_iUnion] at hx2; obtain ⟨j, hj, g₁, _, g₂, _, _, rfl⟩ := hx2
      exact (MonoidHom.range (powMonoidHom p : G →* G)).mul_mem
        (hpowK (hmemI j hj).2 g₁) (hpowK (hmemI j hj).2 g₂)
    · simp only [U3, Set.mem_iUnion] at hx3; obtain ⟨q, hq, g₁, _, g₂, _, _, rfl⟩ := hx3
      simp only [Ioff, Finset.mem_filter, Finset.mem_offDiag] at hq
      exact (MonoidHom.range (powMonoidHom p : G →* G)).mul_mem
        (hpowK (hmemI q.1 hq.1.1).2 g₁) (hpowK (hmemI q.2 hq.1.2.1).2 g₂)
  have hall : 1 + U1.ncard + U2.ncard + U3.ncard ≤ K.ncard := by
    rw [← Set.ncard_singleton (1 : G),
      ← Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd3 (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hsubK (Set.toFinite _)
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two T.ncard
  have hsq : U2.ncard + U3.ncard = Ip.card ^ 2 * T.ncard.choose 2 := by
    rw [hU2, hU3, hv1, hv2]
    calc Ip.card * v + Ioff.card * (2 * v) = (Ip.card + 2 * Ioff.card) * v := by ring
      _ = (Ip.card + Ip.card * (Ip.card - 1)) * v := by rw [hIoff_card]
      _ = Ip.card ^ 2 * v := by
          rcases Ip.card with _ | n
          · simp
          · rw [Nat.add_sub_cancel]; ring
  dsimp only [Ip] at hU1 hsq
  rw [card_pMultiplesIcc k₁ k₂ p (Fact.out : p.Prime).pos] at hU1 hsq
  have hall' : 1 + U1.ncard + U2.ncard + U3.ncard ≤
      Nat.card (MonoidHom.range (powMonoidHom p : G →* G)) :=
    hall.trans_eq (Nat.card_coe_set_eq (MonoidHom.range (powMonoidHom p : G →* G) : Set G))
  calc p ^ AddCommGroup.pRank (Additive G) p * (1 + T.ncard * (k₁ / p + k₂ / p) +
        T.ncard.choose 2 * (k₁ / p + k₂ / p) ^ 2)
      ≤ p ^ AddCommGroup.pRank (Additive G) p *
          Nat.card (MonoidHom.range (powMonoidHom p : G →* G)) :=
        Nat.mul_le_mul_left _ (by linarith only [hall', hU1, hsq])
    _ = Nat.card G := by rw [mul_comm]; exact natCard_range_powMonoidHom_eq G p Fact.out

private theorem pRank_eq_zero_of_pow_ge (h : IsBallTilingSet k₁ k₂ T) {p : ℕ} [Fact p.Prime]
    {r : ℕ} (hr : r ≤ AddCommGroup.pRank (Additive G) p) (h1 : 1 < p ^ r)
    (h2 : k₁ + k₂ ≤ p ^ r * (k₁ / p + k₂ / p))
    (h3 : (k₁ + k₂) ^ 2 ≤ p ^ r * (k₁ / p + k₂ / p) ^ 2) : False := by
  have := h.finite_group
  have hbound := pow_mul_card_pCore_le h (p := p); rw [h.card_group] at hbound
  have hle : p ^ r * (1 + T.ncard * (k₁ / p + k₂ / p) + T.ncard.choose 2 * (k₁ / p + k₂ / p) ^ 2) ≤
      1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hr)).trans hbound
  nlinarith only [hle, h1, h2, h3]

private theorem not_dvd_quad_of_mod {m s : ℕ} (hm : 0 < m)
    (hrem : ∀ r < 2 * m, (2 + 2 * r * s + r * (r + (2 * m - 1)) * s ^ 2) % (2 * m) ≠ 0) (n : ℕ) :
    ¬ m ∣ 1 + n * s + n.choose 2 * s ^ 2 := by
  intro hdvd; obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two n
  have h2dvd : (2 * m) ∣ 2 + 2 * n * s + n * (n - 1) * s ^ 2 := by
    rw [show 2 + 2 * n * s + n * (n - 1) * s ^ 2 = 2 * (1 + n * s + n.choose 2 * s ^ 2) by
      rw [hv1, hv2]; ring]; exact Nat.mul_dvd_mul_left 2 hdvd
  let r := n % (2 * m)
  let q := n / (2 * m)
  have h1 : (2 + 2 * n * s + n * (n - 1) * s ^ 2) + (2 * m) * (n * s ^ 2) =
      2 + 2 * n * s + n * (n + (2 * m - 1)) * s ^ 2 := by
    rcases n with _ | k
    · simp
    · have hm1 : 1 ≤ 2 * m := by omega
      simp only [Nat.add_sub_cancel]
      zify [hm1]; ring
  have h2 : 2 + 2 * n * s + n * (n + (2 * m - 1)) * s ^ 2 =
      (2 + 2 * r * s + r * (r + (2 * m - 1)) * s ^ 2) +
        (2 * m) * (q * (2 * s + (2 * m * q + 2 * r + (2 * m - 1)) * s ^ 2)) := by
    have hn : n = 2 * m * q + r := (Nat.div_add_mod n (2 * m)).symm
    conv_lhs => rw [hn]
    ring
  have hcongr : (2 + 2 * n * s + n * (n - 1) * s ^ 2) % (2 * m) =
      (2 + 2 * r * s + r * (r + (2 * m - 1)) * s ^ 2) % (2 * m) := by
    calc (2 + 2 * n * s + n * (n - 1) * s ^ 2) % (2 * m)
        = ((2 + 2 * n * s + n * (n - 1) * s ^ 2) + (2 * m) * (n * s ^ 2)) % (2 * m) :=
          (Nat.add_mul_mod_self_left _ _ _).symm
      _ = (2 + 2 * r * s + r * (r + (2 * m - 1)) * s ^ 2) % (2 * m) := by
          rw [h1, h2, Nat.add_mul_mod_self_left]
  exact hrem r (Nat.mod_lt n (by omega)) (hcongr ▸ Nat.mod_eq_zero_of_dvd h2dvd)

private theorem pRank_le_of_not_13_6_7 (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁)
    {p : ℕ} [Fact p.Prime] (hp2 : 2 ≤ p) (hpk₁ : p ≤ k₁)
    (hne13 : ¬ (k₁ = 13 ∧ k₂ = 6 ∧ p = 7)) :
    AddCommGroup.pRank (Additive G) p ≤ if k₁ + k₂ = 3 then 3 else 2 := by
  have := h.finite_group; have hp_prime : p.Prime := Fact.out
  have hy1 : 1 ≤ k₁ / p + k₂ / p :=
    Nat.le_add_right_of_le ((Nat.le_div_iff_mul_le hp_prime.pos).mpr (by simpa))
  by_cases hs3 : k₁ + k₂ = 3
  · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hs3 hne)]
    by_contra hgt; have hr4 : 4 ≤ AddCommGroup.pRank (Additive G) p := by omega
    have hy_eq : k₁ / p + k₂ / p = 1 := by
      have hk1 := Nat.mul_div_le k₁ p; have hk2 := Nat.mul_div_le k₂ p
      nlinarith only [hk1, hk2, hs3, hp2, hy1]
    have hp4 : 16 ≤ p ^ 4 := by
      have hp_sq : 4 ≤ p ^ 2 := by nlinarith only [hp2]
      calc 16 = 4 * 4 := by norm_num
        _ ≤ p ^ 2 * p ^ 2 := Nat.mul_le_mul hp_sq hp_sq
        _ = p ^ 4 := by ring
    exact pRank_eq_zero_of_pow_ge h hr4 (by omega)
      (by rw [hy_eq]; omega) (by rw [hy_eq, hs3]; nlinarith only [hp4])
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hs3)]
    by_contra hgt; have hr3 : 3 ≤ AddCommGroup.pRank (Additive G) p := by omega
    have hdiv_G : p ^ 3 ∣ 1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2 := by
      rw [← h.card_group]
      exact (Nat.pow_dvd_pow p hr3).trans ⟨Nat.card (MonoidHom.range (powMonoidHom p : G →* G)),
        (natCard_range_powMonoidHom_eq G p Fact.out).symm.trans (mul_comm _ _)⟩
    have hs_le : k₁ + k₂ ≤ p * (k₁ / p + k₂ / p) + 2 * p - 2 := by
      have h1 := Nat.div_add_mod k₁ p; have h2 := Nat.mod_lt k₁ hp_prime.pos
      have h3 := Nat.div_add_mod k₂ p; have h4 := Nat.mod_lt k₂ hp_prime.pos
      have h5 : p * (k₁ / p) + p * (k₂ / p) = p * (k₁ / p + k₂ / p) := by ring
      omega
    by_cases hy2 : 2 ≤ k₁ / p + k₂ / p
    · by_cases hp5 : 5 ≤ p
      · have hp2_ge : 25 ≤ p ^ 2 := by nlinarith only [hp5]
        have hs_bound : k₁ + k₂ ≤ 2 * p * (k₁ / p + k₂ / p) :=
          hs_le.trans ((Nat.sub_le _ _).trans (by nlinarith only [hy2]))
        have hpos_py : 0 < p ^ 2 * (k₁ / p + k₂ / p) ^ 2 := by positivity
        have hsq_le : (k₁ + k₂) ^ 2 ≤ 4 * p ^ 2 * (k₁ / p + k₂ / p) ^ 2 := by
          calc (k₁ + k₂) ^ 2 ≤ (2 * p * (k₁ / p + k₂ / p)) ^ 2 := Nat.pow_le_pow_left hs_bound 2
            _ = 4 * p ^ 2 * (k₁ / p + k₂ / p) ^ 2 := by ring
        have hp3_y2 : 4 * p ^ 2 * (k₁ / p + k₂ / p) ^ 2 ≤ p ^ 3 * (k₁ / p + k₂ / p) ^ 2 := by
          calc 4 * p ^ 2 * (k₁ / p + k₂ / p) ^ 2 ≤ p * p ^ 2 * (k₁ / p + k₂ / p) ^ 2 := by
                nlinarith only [hp5, hpos_py]
            _ = p ^ 3 * (k₁ / p + k₂ / p) ^ 2 := by ring
        have h2p_p3 : 2 * p ≤ p ^ 3 := by
          calc 2 * p ≤ p ^ 2 := by nlinarith only [hp5]
            _ ≤ p ^ 2 * p := Nat.le_mul_of_pos_right _ hp_prime.pos
            _ = p ^ 3 := by ring
        exact pRank_eq_zero_of_pow_ge h hr3
          (Nat.one_lt_pow (by decide) hp_prime.one_lt)
          (hs_bound.trans (Nat.mul_le_mul_right _ h2p_p3)) (le_trans hsq_le hp3_y2)
      · have hp23 : p = 2 ∨ p = 3 := by
          interval_cases p <;> first | exact absurd hp_prime (by decide) | simp
        rcases hp23 with rfl | rfl
        · by_cases hy3 : 3 ≤ k₁ / 2 + k₂ / 2
          · have hsq_le : (k₁ + k₂) ^ 2 ≤ (2 * (k₁ / 2 + k₂ / 2) + 2) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega)
              (by nlinarith only [hsq_le, hy3])
          · have hy_eq : k₁ / 2 + k₂ / 2 = 2 := by omega
            have hs_rng : k₁ + k₂ = 4 ∨ k₁ + k₂ = 5 ∨ k₁ + k₂ = 6 := by omega
            rcases hs_rng with hs | hs | hs
            · exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega) (by rw [hy_eq, hs]; decide)
            · exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega) (by rw [hy_eq, hs]; decide)
            · exact (by rw [hs]; omega :
                ¬ 2 ∣ 1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2)
                (dvd_trans (by decide : 2 ∣ 2 ^ 3) hdiv_G)
        · by_cases hy3 : 3 ≤ k₁ / 3 + k₂ / 3
          · have hsq_le : (k₁ + k₂) ^ 2 ≤ (3 * (k₁ / 3 + k₂ / 3) + 4) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega)
              (by nlinarith only [hsq_le, hy3])
          · have hy_eq : k₁ / 3 + k₂ / 3 = 2 := by omega
            by_cases hs9 : k₁ + k₂ ≤ 9
            · have hsq_le : (k₁ + k₂) ^ 2 ≤ 81 := Nat.pow_le_pow_left hs9 2
              exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega)
                (by rw [hy_eq]; omega)
            · have hs10 : k₁ + k₂ = 10 := by omega
              rw [hs10] at hdiv_G
              exact not_dvd_quad_of_mod (by decide : 0 < 9)
                (fun r hr ↦ by interval_cases r <;> decide) T.ncard
                (dvd_trans (by decide : 9 ∣ 3 ^ 3) hdiv_G)
    · have hy_eq : k₁ / p + k₂ / p = 1 := by omega
      by_cases hp11 : 11 ≤ p
      · rw [hy_eq, mul_one] at hs_le
        have hs_bound : k₁ + k₂ ≤ 3 * p := by omega
        have hsq_le : (k₁ + k₂) ^ 2 ≤ 9 * p ^ 2 := by
          calc (k₁ + k₂) ^ 2 ≤ (3 * p) ^ 2 := Nat.pow_le_pow_left hs_bound 2
            _ = 9 * p ^ 2 := by ring
        have hp3_ge : 9 * p ^ 2 ≤ p ^ 3 := by
          calc 9 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
            _ = p ^ 3 := by ring
        have h3p_p3 : 3 * p ≤ p ^ 3 :=
          (by nlinarith only [hp11] : 3 * p ≤ 9 * p ^ 2).trans hp3_ge
        exact pRank_eq_zero_of_pow_ge h hr3 (Nat.one_lt_pow (by decide) hp_prime.one_lt)
          (by rw [hy_eq, mul_one]; exact hs_bound.trans h3p_p3)
          (by rw [hy_eq, one_pow, mul_one]; exact le_trans hsq_le hp3_ge)
      · have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
          interval_cases p <;> first | exact absurd hp_prime (by decide) | simp
        rcases hp_cases with hp | hp | hp | hp <;> subst hp
        · have hs_even : k₁ + k₂ = 2 ∨ k₁ + k₂ = 4 := by omega
          exact (by rcases hs_even with hs | hs <;> simp [hs] <;> omega :
            ¬ 2 ∣ 1 + T.ncard * (k₁ + k₂) + T.ncard.choose 2 * (k₁ + k₂) ^ 2)
            (dvd_trans (by decide : 2 ∣ 2 ^ 3) hdiv_G)
        · have hs_rng : k₁ + k₂ = 4 ∨ k₁ + k₂ = 5 ∨ k₁ + k₂ = 6 ∨ k₁ + k₂ = 7 := by omega
          rcases hs_rng with hs | hs | hs | hs
          · exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega) (by rw [hy_eq, hs]; decide)
          · exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega) (by rw [hy_eq, hs]; decide)
          · rw [hs] at hdiv_G
            exact (by omega : ¬ 3 ∣ 1 + T.ncard * 6 + T.ncard.choose 2 * 36)
              (dvd_trans (by decide : 3 ∣ 3 ^ 3) hdiv_G)
          · rw [hs] at hdiv_G
            exact not_dvd_quad_of_mod (by decide : 0 < 3)
              (fun r hr ↦ by interval_cases r <;> decide) T.ncard
              (dvd_trans (by decide : 3 ∣ 3 ^ 3) hdiv_G)
        · by_cases hs11 : k₁ + k₂ ≤ 11
          · have hsq_le : (k₁ + k₂) ^ 2 ≤ 121 := Nat.pow_le_pow_left hs11 2
            exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega) (by rw [hy_eq]; omega)
          · have hs123 : k₁ + k₂ = 12 ∨ k₁ + k₂ = 13 := by omega
            rcases hs123 with hs | hs <;>
              (rw [hs] at hdiv_G
               exact not_dvd_quad_of_mod (by decide : 0 < 5)
                 (fun r hr ↦ by interval_cases r <;> decide) T.ncard
                 (dvd_trans (by decide : 5 ∣ 5 ^ 3) hdiv_G))
        · by_cases hs18 : k₁ + k₂ ≤ 18
          · have hsq_le : (k₁ + k₂) ^ 2 ≤ 324 := Nat.pow_le_pow_left hs18 2
            exact pRank_eq_zero_of_pow_ge h hr3 (by decide) (by omega) (by rw [hy_eq]; omega)
          · exact hne13 ⟨by omega, by omega, rfl⟩

end Helpers

/-! ### 2. Boundary case `(k₁, k₂, p) = (13, 6, 7)` and Lemma 2.8 -/

section SylowRankBound

variable {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}

private def X1_13_6 : Finset (ℤ × ℤ) :=
  (Finset.Icc (-13 : ℤ) (-7) ×ˢ Finset.Icc (7 : ℤ) 13).filter fun q ↦ q.2 - q.1 ≤ 20

private def X2_13_6 : Finset (ℤ × ℤ) :=
  Finset.Icc (-9 : ℤ) (-7) ×ˢ puncturedIcc (-6 : ℤ) 6

private def X_13_6 : Finset (ℤ × ℤ) := X1_13_6 ∪ X2_13_6

private def Y_13_6 : Finset (ℤ × ℤ) :=
  (puncturedIcc (-6 : ℤ) 13 ×ˢ puncturedIcc (-6 : ℤ) 13).filter
    fun q ↦ q.1 ≤ q.2 ∧ ¬ (7 ≤ q.1 ∧ 7 ≤ q.2)

private def Z_13_6 : Finset (ℤ × ℤ) :=
  (Finset.Icc (7 : ℤ) 13 ×ˢ Finset.Icc (7 : ℤ) 13).filter fun q ↦ q.1 ≤ q.2

private theorem mem_X_13_6_props {q : ℤ × ℤ} (hq : q ∈ X_13_6) :
    -13 ≤ q.1 ∧ q.1 ≤ -7 ∧ q.2 ∈ puncturedIcc (-6 : ℤ) 13 ∧
      1 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ 20 := by
  simp only [X_13_6, X1_13_6, X2_13_6, Finset.mem_union, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hq ⊢
  omega

private theorem card_zpow_two_mul_eq_le_four_13_6 (h : IsBallTilingSet 13 6 T) {k : ℤ}
    (hk : k ∈ puncturedIcc (-6 : ℤ) 13) (c : G) :
    {g ∈ T | g ^ (2 * k) = c}.ncard ≤ 4 := by
  have := h.finite_group
  rcases ({g ∈ T | g ^ (2 * k) = c}).eq_empty_or_nonempty with hemp | ⟨g₀, hg₀⟩
  · rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  · let K2 := MonoidHom.ker (powMonoidHom 2 : G →* G)
    have hK2 : Nat.card K2 ≤ 4 := by
      rw [natCard_ker_powMonoidHom_eq G 2 (by decide)]
      have hr := pRank_le_of_not_13_6_7 h (by decide : 6 < 13) le_rfl (by decide)
        (fun ⟨_, _, hp⟩ ↦ absurd hp (by decide))
      rw [ite_eq_right_iff.mpr (by decide)] at hr
      exact (Nat.pow_le_pow_right (by decide) hr).trans (by decide)
    have hinj : Set.InjOn (fun g : G ↦ g ^ k) {g ∈ T | g ^ (2 * k) = c} :=
      (h.injOn_zpow hk).mono fun _ hg ↦ hg.1
    have hsub : (fun g : G ↦ g ^ k) '' {g ∈ T | g ^ (2 * k) = c} ⊆
        (fun x : G ↦ x * g₀ ^ k) '' (K2 : Set G) := by
      rintro _ ⟨g, ⟨_, hgc⟩, rfl⟩
      refine ⟨g ^ k * (g₀ ^ k)⁻¹, ?_, inv_mul_cancel_right _ _⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        show k * ((2 : ℕ) : ℤ) = 2 * k by ring, hgc, hg₀.2, mul_inv_cancel]
    calc {g ∈ T | g ^ (2 * k) = c}.ncard
        = ((fun g : G ↦ g ^ k) '' {g ∈ T | g ^ (2 * k) = c}).ncard := hinj.ncard_image.symm
      _ ≤ ((fun x : G ↦ x * g₀ ^ k) '' (K2 : Set G)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (K2 : Set G).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Nat.card K2 := Nat.card_coe_set_eq (K2 : Set G)
      _ ≤ 4 := hK2

private theorem maxFiberCard_20_le_four_13_6 (h : IsBallTilingSet 13 6 T) :
    maxFiberCard T (20 : ℤ) ≤ 4 := by
  rw [maxFiberCard_def]
  rcases Set.eq_empty_or_nonempty T with rfl | ⟨g₀, hg₀⟩
  · have hemp : (Set.range fun g : (∅ : Set G) ↦
        {x ∈ (∅ : Set G) | g.1 ^ (20 : ℤ) = x ^ (20 : ℤ)}.ncard) = ∅ := by ext x; simp
    rw [hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le ⟨_, ⟨⟨g₀, hg₀⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨g, _⟩, rfl⟩; dsimp only
    have h20 : {x ∈ T | g ^ (20 : ℤ) = x ^ (20 : ℤ)} =
        {x ∈ T | x ^ (2 * (10 : ℤ)) = g ^ (20 : ℤ)} := by
      ext x; norm_num [eq_comm]
    rw [h20]
    exact card_zpow_two_mul_eq_le_four_13_6 h (by rw [mem_puncturedIcc]; decide) (g ^ (20 : ℤ))

private theorem psiOne_le_13_6 (h : IsBallTilingSet 13 6 T) {m : ℤ}
    (hlo : 1 ≤ m) (hhi : m ≤ 22) :
    psiOne T m ≤ if m ≤ 19 then 0 else 4 := by
  have := h.finite_group
  split_ifs with hm19
  · have hemp : {t ∈ T | t ^ m = 1} = ∅ := by
      ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun ht htm ↦ h.one_notMem_powerSet_of_mem_puncturedIcc_sum
        (by rw [mem_puncturedIcc]; omega) ⟨t, ht, htm⟩
    rw [psiOne_def, hemp, Set.ncard_empty]
  · have hm_cases : m = 20 ∨ m = 21 ∨ m = 22 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · rw [psiOne_def, show (20 : ℤ) = 2 * 10 by norm_num]
      exact card_zpow_two_mul_eq_le_four_13_6 h (by rw [mem_puncturedIcc]; decide) 1
    · have hnd3 : ¬ 3 ∣ Nat.card G := h.card_group ▸
        not_dvd_quad_of_mod (by decide) (fun r hr ↦ by interval_cases r <;> decide) T.ncard
      have hcop3 : Nat.Coprime (3 : ℤ).natAbs (Nat.card G) :=
        Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hnd3
      have hemp : {t ∈ T | t ^ (21 : ℤ) = 1} = ∅ := by
        ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro ht ht21
        have ht7 : t ^ (7 : ℤ) = 1 := eq_of_zpow_eq_of_coprime hcop3 (m := 3)
          (by rw [← zpow_mul, one_zpow]; simpa using ht21)
        exact h.one_notMem_powerSet (by rw [mem_puncturedIcc]; decide) ⟨t, ht, ht7⟩
      rw [psiOne_def, hemp, Set.ncard_empty]; exact Nat.zero_le _
    · rw [psiOne_def, show (22 : ℤ) = 2 * 11 by norm_num]
      exact card_zpow_two_mul_eq_le_four_13_6 h (by rw [mem_puncturedIcc]; decide) 1

private theorem sum_psi_row_le (h : IsBallTilingSet k₁ k₂ T) (m a : ℤ) (B : Finset ℤ)
    (ha : a ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hB : ∀ b ∈ B, b ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    ∑ b ∈ B, psi T m a b ≤ 2 * T.ncard := by
  classical
  have := h.finite_group
  let I := puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not B (fun b ↦ a ≤ b)]
  have hle_part : ∑ b ∈ B.filter (fun b ↦ a ≤ b), psi T m a b ≤ T.ncard := by
    have hsub : B.filter (fun b ↦ a ≤ b) ⊆ I.filter (a ≤ ·) := fun b hb ↦ by
      simp only [Finset.mem_filter] at hb ⊢; exact ⟨hB b hb.1, hb.2⟩
    have h1 : ∑ b ∈ B.filter (fun b ↦ a ≤ b), psi T m a b ≤
        ∑ b ∈ I.filter (a ≤ ·), psi T m a b :=
      Finset.sum_le_sum_of_subset hsub
    have h2 : ∑ b ∈ I.filter (a ≤ ·), psi T m a b ≤
        ∑ i ∈ I, ∑ j ∈ I.filter (i ≤ ·), psi T m i j :=
      Finset.single_le_sum (f := fun i ↦ ∑ j ∈ I.filter (i ≤ ·), psi T m i j)
        (fun _ _ ↦ Nat.zero_le _) ha
    have h3 := h.psi_sum_eq m
    dsimp only [I] at h1 h2; omega
  have hgt_part : ∑ b ∈ B.filter (fun b ↦ ¬ a ≤ b), psi T m a b ≤ T.ncard := by
    let B' := B.filter (fun b ↦ ¬ a ≤ b)
    have hdisj : (B' : Set ℤ).PairwiseDisjoint
        (fun b ↦ {t ∈ T | t ^ m ∈ pairPowerSet T b a}) := by
      intro b₁ hb₁ b₂ hb₂ hbne
      simp only [Finset.mem_coe, B', Finset.mem_filter] at hb₁ hb₂
      change Disjoint _ _
      rw [Set.disjoint_left]; rintro t ⟨_, ht1⟩ ⟨_, ht2⟩
      exact Set.disjoint_left.mp (h.disjoint_pairPowerSet (hB b₁ hb₁.1) ha (by omega)
        (hB b₂ hb₂.1) ha (by omega) (fun hEq ↦ hbne (congr_arg Prod.fst hEq))) ht1 ht2
    have hsubT : (⋃ b ∈ B', {t ∈ T | t ^ m ∈ pairPowerSet T b a}) ⊆ T := by
      rintro t ht; simp only [Set.mem_iUnion] at ht; obtain ⟨_, _, ht, _⟩ := ht; exact ht
    calc ∑ b ∈ B', psi T m a b
        = ∑ b ∈ B', {t ∈ T | t ^ m ∈ pairPowerSet T b a}.ncard :=
            Finset.sum_congr rfl fun b _ ↦ by rw [psi_comm, psi_def]
      _ = (⋃ b ∈ B', {t ∈ T | t ^ m ∈ pairPowerSet T b a}).ncard :=
            (ncard_biUnion_finset B' _ hdisj).symm
      _ ≤ T.ncard := Set.ncard_le_ncard hsubT h.finite_set
  omega

private theorem sum_weighted_psi_row_le (h : IsBallTilingSet k₁ k₂ T) (m a : ℤ) (B : Finset ℤ)
    (ha : a ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hB : ∀ b ∈ B, b ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    ∑ b ∈ B, (if a = b then 2 else 1) * psi T m a b ≤ 3 * T.ncard := by
  have hsplit : ∀ b, (if a = b then 2 else 1) * psi T m a b =
      psi T m a b + if a = b then psi T m a b else 0 := fun b ↦ by split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq B a (fun b ↦ psi T m a b)]
  have h1 := sum_psi_row_le h m a B ha hB
  have h2 : (if a ∈ B then psi T m a a else 0) ≤ T.ncard := by
    split_ifs
    · exact psi_le_ncard h.finite_set m a a
    · exact Nat.zero_le _
  omega

private theorem sum_XX_le_13_6 (h : IsBallTilingSet 13 6 T) :
    ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁,
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard ≤ 3584 * T.ncard := by
  let I := puncturedIcc (-6 : ℤ) 13
  let wPsi : (ℤ × ℤ) → (ℤ × ℤ) → ℕ :=
    fun q₁ q₂ ↦ (if -q₁.1 = q₂.2 then 2 else 1) * psi T (q₁.2 - q₂.1) (-q₁.1) q₂.2
  let wPow : (ℤ × ℤ) → (ℤ × ℤ) → ℕ :=
    fun q₁ q₂ ↦ if q₂.2 - q₁.1 ≤ 19 then psiPow T (q₁.2 - q₂.1) (q₂.2 - q₁.1) else 0
  have hpair : ∀ q₁ ∈ X_13_6, ∀ q₂ ∈ X_13_6.erase q₁,
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard ≤
        wPsi q₁ q₂ + wPsi q₂ q₁ + wPow q₁ q₂ + wPow q₂ q₁ := by
    intro q₁ hq₁ q₂ hq₂
    have hne : q₁ ≠ q₂ := (Finset.mem_erase.mp hq₂).1.symm
    have hne_or : q₁.1 ≠ q₂.1 ∨ q₁.2 ≠ q₂.2 := by
      by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
    obtain ⟨h1lo, h1hi, hq12, _, h1d⟩ := mem_X_13_6_props hq₁
    obtain ⟨h2lo, h2hi, hq22, _, h2d⟩ := mem_X_13_6_props (Finset.mem_erase.mp hq₂).2
    have hq12' := mem_puncturedIcc.mp hq12; have hq22' := mem_puncturedIcc.mp hq22
    rcases le_total (q₂.2 - q₁.1) (q₁.2 - q₂.1) with hle | hle
    · have hm19 : q₂.2 - q₁.1 ≤ 19 := by omega
      have hgb := h.ncard_pairPowerSet_inter_pairPowerSet_le_general (by decide : 6 ≤ 13)
        (by rw [mem_puncturedIcc]; omega) hq12 (by rw [mem_puncturedIcc]; omega) hq22
        hne hle (by rw [mem_puncturedIcc]; omega)
      dsimp only [wPsi, wPow]; simp only [hm19, ↓reduceIte]
      split_ifs at hgb ⊢ <;> omega
    · rw [Set.inter_comm]
      have hm19 : q₁.2 - q₂.1 ≤ 19 := by omega
      have hgb := h.ncard_pairPowerSet_inter_pairPowerSet_le_general (by decide : 6 ≤ 13)
        (by rw [mem_puncturedIcc]; omega) hq22 (by rw [mem_puncturedIcc]; omega) hq12
        hne.symm hle (by rw [mem_puncturedIcc]; omega)
      dsimp only [wPsi, wPow]; simp only [hm19, ↓reduceIte]
      split_ifs at hgb ⊢ <;> omega
  have hswap : ∀ F : (ℤ × ℤ) → (ℤ × ℤ) → ℕ,
      (∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁, F q₂ q₁) =
        ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁, F q₁ q₂ := fun F ↦ by
    have he : ∀ a ∈ X_13_6, ∀ Gf : (ℤ × ℤ) → ℕ,
        ∑ b ∈ X_13_6.erase a, Gf b = ∑ b ∈ X_13_6, if b ≠ a then Gf b else 0 := fun a _ Gf ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b; simp [Finset.mem_erase, and_comm]
    rw [Finset.sum_congr rfl fun q₁ hq₁ ↦ he q₁ hq₁ _, Finset.sum_comm,
      Finset.sum_congr rfl fun q₂ hq₂ ↦ he q₂ hq₂ _]
    exact Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ by
      by_cases h12 : q₁ = q₂
      · subst h12; simp
      · have h21 : q₂ ≠ q₁ := Ne.symm h12; simp [h12, h21]
  have hsubX : ∀ q₁, X_13_6.erase q₁ ⊆ Finset.Icc (-13 : ℤ) (-7) ×ˢ I := fun q₁ q₂ hq₂ ↦ by
    obtain ⟨h1, h2, h3, _, _⟩ := mem_X_13_6_props (Finset.mem_erase.mp hq₂).2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
  have hX_c : X_13_6.card = 64 := by decide
  have hneg_c : (Finset.Icc (-13 : ℤ) (-7)).card = 7 := by decide
  have hs_psi : ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁, wPsi q₁ q₂ ≤ 1344 * T.ncard := by
    calc ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁, wPsi q₁ q₂
        ≤ ∑ q₁ ∈ X_13_6, ∑ i₂ ∈ Finset.Icc (-13 : ℤ) (-7), ∑ j₂ ∈ I, wPsi q₁ (i₂, j₂) :=
          Finset.sum_le_sum fun q₁ _ ↦
            (Finset.sum_le_sum_of_subset (hsubX q₁)).trans_eq (Finset.sum_product _ _ _)
      _ ≤ ∑ _q₁ ∈ X_13_6, ∑ _i₂ ∈ Finset.Icc (-13 : ℤ) (-7), 3 * T.ncard :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun i₂ _ ↦ by
            obtain ⟨h1, h2, _, _, _⟩ := mem_X_13_6_props hq₁
            exact sum_weighted_psi_row_le h (q₁.2 - i₂) (-q₁.1) I
              (by rw [mem_puncturedIcc]; omega) (fun _ hb ↦ hb)
      _ = 1344 * T.ncard := by simp [Finset.sum_const, hX_c, hneg_c]; ring
  have hs_pow : ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁, wPow q₁ q₂ ≤ 448 * T.ncard := by
    calc ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁, wPow q₁ q₂
        ≤ ∑ q₁ ∈ X_13_6, ∑ i₂ ∈ Finset.Icc (-13 : ℤ) (-7), ∑ j₂ ∈ I, wPow q₁ (i₂, j₂) :=
          Finset.sum_le_sum fun q₁ _ ↦
            (Finset.sum_le_sum_of_subset (hsubX q₁)).trans_eq (Finset.sum_product _ _ _)
      _ ≤ ∑ _q₁ ∈ X_13_6, ∑ _i₂ ∈ Finset.Icc (-13 : ℤ) (-7), T.ncard :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun i₂ _ ↦ by
            obtain ⟨h1, h2, _, _, _⟩ := mem_X_13_6_props hq₁
            dsimp only [wPow]
            rw [← Finset.sum_filter]
            let J := I.filter fun j₂ ↦ j₂ - q₁.1 ≤ 19
            have hinj : Set.InjOn (fun j₂ : ℤ ↦ j₂ - q₁.1) J := fun _ _ _ _ heq ↦
              sub_left_inj.mp heq
            rw [← Finset.sum_image (f := fun k ↦ psiPow T (q₁.2 - i₂) k) hinj]
            have hsubJ : J.image (fun j₂ : ℤ ↦ j₂ - q₁.1) ⊆ Finset.Icc 0 (0 + (13 : ℤ) + 6) := by
              intro k hk; simp only [J, I, Finset.mem_image, Finset.mem_filter,
                mem_puncturedIcc, Finset.mem_Icc] at hk ⊢
              obtain ⟨j₂, ⟨⟨_, _, _⟩, _⟩, rfl⟩ := hk; omega
            exact (Finset.sum_le_sum_of_subset hsubJ).trans
              (h.sum_psiPow_le (by decide : 6 ≤ 13) (q₁.2 - i₂) (by omega) le_rfl)
      _ = 448 * T.ncard := by simp [Finset.sum_const, hX_c, hneg_c]; ring
  have hsum := Finset.sum_le_sum fun q₁ hq₁ ↦
    Finset.sum_le_sum fun q₂ hq₂ ↦ hpair q₁ hq₁ q₂ hq₂
  simp only [Finset.sum_add_distrib, hswap wPsi, hswap wPow] at hsum
  omega

private theorem sum_XY_eq_le_13_6 (h : IsBallTilingSet 13 6 T) :
    ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ q₂.1 = q₁.2),
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard ≤ 1116 * T.ncard := by
  let I := puncturedIcc (-6 : ℤ) 13
  have hdisjX : Disjoint X1_13_6 X2_13_6 := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [X1_13_6, X2_13_6, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      mem_puncturedIcc] at hq1 hq2; omega
  rw [X_13_6, Finset.sum_union hdisjX]
  have h1_zero : ∑ q₁ ∈ X1_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ q₂.1 = q₁.2),
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard = 0 := by
    refine Finset.sum_eq_zero fun q₁ hq₁ ↦ Finset.sum_eq_zero fun q₂ hq₂ ↦ ?_
    simp only [X1_13_6, Y_13_6, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      mem_puncturedIcc] at hq₁ hq₂; omega
  rw [h1_zero, zero_add]
  have hX2_c : X2_13_6.card = 36 := by decide
  have hI_c : I.card = 19 := by decide
  have hI11_c : (I.filter fun j₂ : ℤ ↦ ¬ j₂ ≤ 10).card = 3 := by decide
  calc ∑ q₁ ∈ X2_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ q₂.1 = q₁.2),
        (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard
      ≤ ∑ _q₁ ∈ X2_13_6, 31 * T.ncard := Finset.sum_le_sum fun q₁ hq₁ ↦ by
        simp only [X2_13_6, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hq₁
        let S := Y_13_6.filter fun q₂ ↦ q₂.1 = q₁.2
        have hterm : ∀ q₂ ∈ S, (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard ≤
            T.ncard + if q₂.2 ≤ 10 then 0 else 4 * T.ncard := by
          intro q₂ hq₂
          simp only [S, Y_13_6, Finset.mem_filter, Finset.mem_product, mem_puncturedIcc] at hq₂
          rw [Set.inter_comm, hq₂.2]
          have hle := h.ncard_pairPowerSet_inter_pairPowerSet_le_of_eq
            (i₁ := q₁.2) (j₁ := q₂.2) (i₂ := q₁.1)
            (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega)
            (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega)
            (fun heq ↦ by have := congr_arg Prod.fst heq; dsimp at this; omega)
          have hp1 := psi_le_ncard h.finite_set (q₂.2 - q₁.1) (-q₁.2) q₁.2
          have hp0 := psiOne_le_13_6 h (m := q₂.2 - q₁.1) (by omega) (by omega)
          split_ifs at hp0 ⊢ with h10 h19
          · rw [Nat.eq_zero_of_le_zero hp0, mul_zero] at hle; omega
          · omega
          · rw [Nat.eq_zero_of_le_zero hp0, mul_zero] at hle; omega
          · have hmul : (T.ncard - 1) * psiOne T (q₂.2 - q₁.1) ≤ T.ncard * 4 :=
              Nat.mul_le_mul (Nat.sub_le _ _) hp0
            omega
        have hinj : Set.InjOn Prod.snd (S : Set (ℤ × ℤ)) := fun a ha b hb heq ↦ by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext (ha'.trans hb'.symm) heq
        have hsubI : S.image Prod.snd ⊆ I := fun j₂ hj₂ ↦ by
          obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hj₂
          exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1).2
        calc ∑ q₂ ∈ S, (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard
            ≤ ∑ q₂ ∈ S, (T.ncard + if q₂.2 ≤ 10 then 0 else 4 * T.ncard) :=
              Finset.sum_le_sum hterm
          _ = ∑ j₂ ∈ S.image Prod.snd, (T.ncard + if j₂ ≤ 10 then 0 else 4 * T.ncard) :=
              (Finset.sum_image (f := fun j₂ : ℤ ↦
                T.ncard + if j₂ ≤ 10 then 0 else 4 * T.ncard) hinj).symm
          _ ≤ ∑ j₂ ∈ I, (T.ncard + if j₂ ≤ 10 then 0 else 4 * T.ncard) :=
              Finset.sum_le_sum_of_subset hsubI
          _ = 31 * T.ncard := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hI_c]
              have hite : (∑ j₂ ∈ I, if j₂ ≤ 10 then 0 else 4 * T.ncard) =
                  ∑ j₂ ∈ I, if ¬ j₂ ≤ 10 then 4 * T.ncard else 0 :=
                Finset.sum_congr rfl fun j₂ _ ↦ by by_cases hj : j₂ ≤ 10 <;> simp [hj]
              rw [hite, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hI11_c]; ring
    _ = 1116 * T.ncard := by rw [Finset.sum_const, smul_eq_mul, hX2_c]; ring

private theorem sum_XY_ne_w1_le_13_6 (h : IsBallTilingSet 13 6 T) :
    ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2),
      (if -q₁.1 = q₂.2 then 2 else 1) * psi T (q₁.2 - q₂.1) (-q₁.1) q₂.2 ≤
        1152 * T.ncard := by
  let I := puncturedIcc (-6 : ℤ) 13
  let Imid := puncturedIcc (-6 : ℤ) 6
  let w1 : (ℤ × ℤ) → (ℤ × ℤ) → ℕ :=
    fun q₁ q₂ ↦ (if -q₁.1 = q₂.2 then 2 else 1) * psi T (q₁.2 - q₂.1) (-q₁.1) q₂.2
  have hY_props : ∀ q ∈ Y_13_6, q.1 ∈ Imid ∧ q.2 ∈ I ∧ q.1 ≤ q.2 := fun q hq ↦ by
    simp only [Y_13_6, I, Imid, Finset.mem_filter, Finset.mem_product, mem_puncturedIcc] at hq ⊢
    omega
  have hdisjX : Disjoint X1_13_6 X2_13_6 := by
    rw [Finset.disjoint_left]; intro q a b
    simp only [X1_13_6, X2_13_6, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      mem_puncturedIcc] at a b; omega
  change ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2), w1 q₁ q₂ ≤ 1152 * T.ncard
  rw [X_13_6, Finset.sum_union hdisjX]
  have hb1 : ∑ q₁ ∈ X1_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2), w1 q₁ q₂ ≤
      504 * T.ncard := by
    have hc1 : X1_13_6.card = 28 := by decide
    have hc6 : (Finset.Icc (-6 : ℤ) (-1)).card = 6 := by decide
    calc _ ≤ ∑ q₁ ∈ X1_13_6, ∑ i₂ ∈ Finset.Icc (-6 : ℤ) (-1), ∑ j₂ ∈ I, w1 q₁ (i₂, j₂) :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ by
            simp only [X1_13_6, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq₁
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun q₂ : ℤ × ℤ ↦ q₂.1 ≤ -1)]
            have hz : ∑ q₂ ∈ (Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2)).filter
                (fun q₂ ↦ ¬ q₂.1 ≤ -1), w1 q₁ q₂ = 0 :=
              Finset.sum_eq_zero fun q₂ hq₂ ↦ by
                simp only [Finset.mem_filter] at hq₂
                obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂.1.1
                rw [mem_puncturedIcc] at hq21
                dsimp only [w1]
                rw [h.psi_eq_zero_of_mem_puncturedIcc (by rw [mem_puncturedIcc]; omega)
                  (by rw [mem_puncturedIcc]; omega) hq22, mul_zero]
            rw [hz, add_zero, ← Finset.sum_product]
            refine Finset.sum_le_sum_of_subset fun q₂ hq₂ ↦ ?_
            simp only [Finset.mem_filter] at hq₂
            obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂.1.1
            rw [mem_puncturedIcc] at hq21
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq21.1, hq₂.2⟩, hq22⟩
      _ ≤ ∑ _q₁ ∈ X1_13_6, ∑ _i₂ ∈ Finset.Icc (-6 : ℤ) (-1), 3 * T.ncard :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun i₂ _ ↦ by
            simp only [X1_13_6, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq₁
            exact sum_weighted_psi_row_le h (q₁.2 - i₂) (-q₁.1) I
              (by rw [mem_puncturedIcc]; omega) (fun _ hb ↦ hb)
      _ = 504 * T.ncard := by simp [Finset.sum_const, hc1, hc6]; ring
  have hb2 : ∑ q₁ ∈ X2_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2), w1 q₁ q₂ ≤
      648 * T.ncard := by
    have hc2 : X2_13_6.card = 36 := by decide
    have hc6 : (Finset.Icc (1 : ℤ) 6).card = 6 := by decide
    calc _ ≤ ∑ q₁ ∈ X2_13_6, ∑ i₂ ∈ Finset.Icc (1 : ℤ) 6, ∑ j₂ ∈ I, w1 q₁ (i₂, j₂) :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ by
            simp only [X2_13_6, Finset.mem_product, Finset.mem_Icc, mem_puncturedIcc] at hq₁
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun q₂ : ℤ × ℤ ↦ 1 ≤ q₂.1)]
            have hz : ∑ q₂ ∈ (Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2)).filter
                (fun q₂ ↦ ¬ 1 ≤ q₂.1), w1 q₁ q₂ = 0 :=
              Finset.sum_eq_zero fun q₂ hq₂ ↦ by
                simp only [Finset.mem_filter] at hq₂
                obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂.1.1
                rw [mem_puncturedIcc] at hq21
                dsimp only [w1]
                rw [h.psi_eq_zero_of_mem_puncturedIcc (by rw [mem_puncturedIcc]; omega)
                  (by rw [mem_puncturedIcc]; omega) hq22, mul_zero]
            rw [hz, add_zero, ← Finset.sum_product]
            refine Finset.sum_le_sum_of_subset fun q₂ hq₂ ↦ ?_
            simp only [Finset.mem_filter] at hq₂
            obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂.1.1
            rw [mem_puncturedIcc] at hq21
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq₂.2, hq21.2.1⟩, hq22⟩
      _ ≤ ∑ _q₁ ∈ X2_13_6, ∑ _i₂ ∈ Finset.Icc (1 : ℤ) 6, 3 * T.ncard :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun i₂ _ ↦ by
            simp only [X2_13_6, Finset.mem_product, Finset.mem_Icc] at hq₁
            exact sum_weighted_psi_row_le h (q₁.2 - i₂) (-q₁.1) I
              (by rw [mem_puncturedIcc]; omega) (fun _ hb ↦ hb)
      _ = 648 * T.ncard := by simp [Finset.sum_const, hc2, hc6]; ring
  omega

private theorem sum_XY_ne_le_13_6 (h : IsBallTilingSet 13 6 T) :
    ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2),
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard ≤ 4096 * T.ncard := by
  let I := puncturedIcc (-6 : ℤ) 13
  let Imid := puncturedIcc (-6 : ℤ) 6
  let w1 : (ℤ × ℤ) → (ℤ × ℤ) → ℕ :=
    fun q₁ q₂ ↦ (if -q₁.1 = q₂.2 then 2 else 1) * psi T (q₁.2 - q₂.1) (-q₁.1) q₂.2
  let w2 : (ℤ × ℤ) → (ℤ × ℤ) → ℕ :=
    fun q₁ q₂ ↦ (if -q₂.1 = q₁.2 then 2 else 1) * psi T (q₂.2 - q₁.1) (-q₂.1) q₁.2
  let w3 : (ℤ × ℤ) → (ℤ × ℤ) → ℕ :=
    fun q₁ q₂ ↦ if 20 ≤ q₂.2 - q₁.1 then psiPow T (q₂.2 - q₁.1) (q₁.2 - q₂.1) else 0
  have hY_props : ∀ q ∈ Y_13_6, q.1 ∈ Imid ∧ q.2 ∈ I ∧ q.1 ≤ q.2 := fun q hq ↦ by
    simp only [Y_13_6, I, Imid, Finset.mem_filter, Finset.mem_product, mem_puncturedIcc] at hq ⊢
    omega
  have hpair : ∀ q₁ ∈ X_13_6, ∀ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2),
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard ≤
        w1 q₁ q₂ + w2 q₁ q₂ + w3 q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂
    obtain ⟨hq₂Y, hne21⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨h1lo, h1hi, hq12, _, _⟩ := mem_X_13_6_props hq₁
    obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂Y
    have hq12' := mem_puncturedIcc.mp hq12; have hq21' := mem_puncturedIcc.mp hq21
    have hq22' := mem_puncturedIcc.mp hq22
    have hne : q₁ ≠ q₂ := fun heq ↦ by have := congr_arg Prod.fst heq; omega
    rcases le_total (q₂.2 - q₁.1) (q₁.2 - q₂.1) with hle | hle
    · have hgb := h.ncard_pairPowerSet_inter_pairPowerSet_le_general (by decide : 6 ≤ 13)
        (by rw [mem_puncturedIcc]; omega) hq12 (by rw [mem_puncturedIcc]; omega) hq22
        hne hle (by rw [mem_puncturedIcc]; omega)
      dsimp only [w1, w2, w3]; split_ifs at hgb ⊢ <;> omega
    · rw [Set.inter_comm]
      have hgb := h.ncard_pairPowerSet_inter_pairPowerSet_le_general (by decide : 6 ≤ 13)
        (by rw [mem_puncturedIcc]; omega) hq22 (by rw [mem_puncturedIcc]; omega) hq12
        hne.symm hle (by rw [mem_puncturedIcc]; omega)
      dsimp only [w1, w2, w3]; split_ifs at hgb ⊢ <;> omega
  have hX_c : X_13_6.card = 64 := by decide
  have hs1 : ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2), w1 q₁ q₂ ≤
      1152 * T.ncard := sum_XY_ne_w1_le_13_6 h
  have hs2 : ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2), w2 q₁ q₂ ≤
      2496 * T.ncard := by
    have hc13 : (Finset.Icc (1 : ℤ) 13).card = 13 := by decide
    calc _ ≤ ∑ q₁ ∈ X_13_6, ∑ j₂ ∈ Finset.Icc (1 : ℤ) 13, ∑ i₂ ∈ Imid, w2 q₁ (i₂, j₂) :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ by
            obtain ⟨h1lo, h1hi, hq12, _, _⟩ := mem_X_13_6_props hq₁
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun q₂ : ℤ × ℤ ↦ 1 ≤ q₂.2)]
            have hz : ∑ q₂ ∈ (Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2)).filter
                (fun q₂ ↦ ¬ 1 ≤ q₂.2), w2 q₁ q₂ = 0 :=
              Finset.sum_eq_zero fun q₂ hq₂ ↦ by
                simp only [Finset.mem_filter] at hq₂
                obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂.1.1
                rw [mem_puncturedIcc] at hq21 hq22
                dsimp only [w2]
                rw [h.psi_eq_zero_of_mem_puncturedIcc (by rw [mem_puncturedIcc]; omega)
                  (by rw [mem_puncturedIcc]; omega) hq12, mul_zero]
            rw [hz, add_zero, Finset.sum_comm, ← Finset.sum_product]
            refine Finset.sum_le_sum_of_subset fun q₂ hq₂ ↦ ?_
            simp only [Finset.mem_filter] at hq₂
            obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂.1.1
            rw [mem_puncturedIcc] at hq22
            exact Finset.mem_product.mpr ⟨hq21, Finset.mem_Icc.mpr ⟨hq₂.2, hq22.2.1⟩⟩
      _ ≤ ∑ _q₁ ∈ X_13_6, ∑ _j₂ ∈ Finset.Icc (1 : ℤ) 13, 3 * T.ncard :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun j₂ _ ↦ by
            obtain ⟨_, _, hq12, _, _⟩ := mem_X_13_6_props hq₁
            have hrew : ∀ i₂, w2 q₁ (i₂, j₂) =
                (if q₁.2 = -i₂ then 2 else 1) * psi T (j₂ - q₁.1) q₁.2 (-i₂) := fun i₂ ↦ by
              dsimp only [w2]; rw [psi_comm]
              by_cases h1 : -i₂ = q₁.2
              · simp only [h1, ↓reduceIte]
              · have h2 : q₁.2 ≠ -i₂ := fun e ↦ h1 e.symm
                simp only [h1, h2, ↓reduceIte]
            simp_rw [hrew]
            have hinj : Set.InjOn (fun i₂ : ℤ ↦ -i₂) Imid := fun _ _ _ _ heq ↦ neg_inj.mp heq
            rw [← Finset.sum_image
              (f := fun b ↦ (if q₁.2 = b then 2 else 1) * psi T (j₂ - q₁.1) q₁.2 b) hinj]
            exact sum_weighted_psi_row_le h (j₂ - q₁.1) q₁.2 (Imid.image fun i₂ ↦ -i₂) hq12
              fun b hb ↦ by
                simp only [Imid, Finset.mem_image, mem_puncturedIcc] at hb ⊢
                obtain ⟨i₂, hi₂, rfl⟩ := hb; omega
      _ = 2496 * T.ncard := by simp [Finset.sum_const, hX_c, hc13]; ring
  have hs3 : ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2), w3 q₁ q₂ ≤
      448 * T.ncard := by
    have hc7 : (Finset.Icc (7 : ℤ) 13).card = 7 := by decide
    calc _ ≤ ∑ q₁ ∈ X_13_6, ∑ j₂ ∈ Finset.Icc (7 : ℤ) 13,
            ∑ i₂ ∈ Imid, psiPow T (j₂ - q₁.1) (q₁.2 - i₂) :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ by
            obtain ⟨h1lo, _, _, _, _⟩ := mem_X_13_6_props hq₁
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun q₂ : ℤ × ℤ ↦ 7 ≤ q₂.2)]
            have hz : ∑ q₂ ∈ (Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2)).filter
                (fun q₂ ↦ ¬ 7 ≤ q₂.2), w3 q₁ q₂ = 0 :=
              Finset.sum_eq_zero fun q₂ hq₂ ↦ by
                simp only [Finset.mem_filter] at hq₂; dsimp only [w3]
                have hlt : ¬ 20 ≤ q₂.2 - q₁.1 := by omega
                simp only [hlt, ↓reduceIte]
            have hprod : (∑ i₂ ∈ Imid, ∑ j₂ ∈ Finset.Icc (7 : ℤ) 13,
                psiPow T (j₂ - q₁.1) (q₁.2 - i₂)) =
                ∑ q₂ ∈ Imid ×ˢ Finset.Icc (7 : ℤ) 13,
                  psiPow T (q₂.2 - q₁.1) (q₁.2 - q₂.1) :=
              (Finset.sum_product Imid (Finset.Icc (7 : ℤ) 13)
                (fun q₂ : ℤ × ℤ ↦ psiPow T (q₂.2 - q₁.1) (q₁.2 - q₂.1))).symm
            rw [hz, add_zero, Finset.sum_comm, hprod]
            refine (Finset.sum_le_sum fun q₂ _ ↦ ?_).trans (Finset.sum_le_sum_of_subset ?_)
            · dsimp only [w3]
              split_ifs
              · exact le_rfl
              · exact Nat.zero_le _
            · intro q₂ hq₂; simp only [Finset.mem_filter] at hq₂
              obtain ⟨hq21, hq22, _⟩ := hY_props q₂ hq₂.1.1
              rw [mem_puncturedIcc] at hq22
              exact Finset.mem_product.mpr ⟨hq21, Finset.mem_Icc.mpr ⟨hq₂.2, hq22.2.1⟩⟩
      _ ≤ ∑ _q₁ ∈ X_13_6, ∑ _j₂ ∈ Finset.Icc (7 : ℤ) 13, T.ncard :=
          Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun j₂ _ ↦ by
            obtain ⟨_, _, hq12, _, _⟩ := mem_X_13_6_props hq₁
            rw [mem_puncturedIcc] at hq12
            let lo : ℤ := min (q₁.2 - 6) 0
            have hinj : Set.InjOn (fun i₂ : ℤ ↦ q₁.2 - i₂) Imid := fun _ _ _ _ heq ↦
              sub_right_inj.mp heq
            rw [← Finset.sum_image (f := fun k ↦ psiPow T (j₂ - q₁.1) k) hinj]
            have hsub : Imid.image (fun i₂ : ℤ ↦ q₁.2 - i₂) ⊆ Finset.Icc lo (lo + (13 : ℤ) + 6) :=
              fun k hk ↦ by
                simp only [Imid, lo, Finset.mem_image, mem_puncturedIcc, Finset.mem_Icc] at hk ⊢
                obtain ⟨i₂, hi₂, rfl⟩ := hk; omega
            exact (Finset.sum_le_sum_of_subset hsub).trans
              (h.sum_psiPow_le (by decide : 6 ≤ 13) (j₂ - q₁.1) (by dsimp [lo]; omega)
                (min_le_right _ _))
      _ = 448 * T.ncard := by simp [Finset.sum_const, hX_c, hc7]; ring
  have hsum := Finset.sum_le_sum fun q₁ hq₁ ↦
    Finset.sum_le_sum fun q₂ hq₂ ↦ hpair q₁ hq₁ q₂ hq₂
  simp only [Finset.sum_add_distrib] at hsum
  omega

private theorem sum_X_pairPowerSet_ge_13_6 (h : IsBallTilingSet 13 6 T) :
    64 * (T.ncard * (T.ncard - 1)) ≤
      (∑ q ∈ X_13_6, (pairPowerSet T q.1 q.2).ncard) + 142 * T.ncard := by
  have hX_c : X_13_6.card = 64 := by decide
  have hC20 : maxFiberCard T (20 : ℤ) ≤ 4 := maxFiberCard_20_le_four_13_6 h
  have hsq : T.ncard ^ 2 - T.ncard = T.ncard * (T.ncard - 1) := by
    rw [sq, ← Nat.mul_sub_one]
  have hterm : ∀ q ∈ X_13_6, T.ncard * (T.ncard - 1) ≤
      (pairPowerSet T q.1 q.2).ncard + 2 * T.ncard +
        if q.2 - q.1 = 20 then 2 * T.ncard else 0 := by
    intro q hq
    obtain ⟨h1lo, h1hi, hq2, hpos, hle20⟩ := mem_X_13_6_props hq
    have hq1 : q.1 ∈ puncturedIcc (-13 : ℤ) 6 := by rw [mem_puncturedIcc]; omega
    have hpsi_le : (if -q.1 = q.2 then 2 else 1) * psi T (q.2 - q.1) (-q.1) q.2 ≤
        2 * T.ncard := by
      have hp := psi_le_ncard h.finite_set (q.2 - q.1) (-q.1) q.2
      split_ifs <;> omega
    by_cases h20 : q.2 - q.1 = 20
    · have hge := h.ncard_pairPowerSet_ge_of_eq_succ hq1 hq2 (by omega)
      have hdiv : ((maxFiberCard T (20 : ℤ) - 1) * T.ncard) / 2 ≤ 2 * T.ncard := by
        have : (maxFiberCard T (20 : ℤ) - 1) * T.ncard ≤ 3 * T.ncard :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      rw [show ((13 : ℕ) : ℤ) + (6 : ℕ) + 1 = 20 by norm_num, hsq] at hge
      rw [h20] at hpsi_le; simp only [h20, ↓reduceIte]
      linarith only [hge, hdiv, hpsi_le]
    · have hge := h.ncard_pairPowerSet_ge hq1 hq2 (Or.inl ⟨by omega, by omega⟩)
      rw [hsq] at hge; simp only [h20, ↓reduceIte]
      linarith only [hge, hpsi_le]
  have hsum1 := Finset.sum_le_sum hterm
  have h20_c : (X_13_6.filter fun q ↦ q.2 - q.1 = 20).card = 7 := by decide
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hX_c,
    ← Finset.sum_filter, h20_c] at hsum1
  omega

private theorem sum_XI_le_13_6 (h : IsBallTilingSet 13 6 T) :
    ∑ q ∈ X_13_6, ∑ u ∈ puncturedIcc (-6 : ℤ) 13,
      (pairPowerSet T q.1 q.2 ∩ powerSet T u).ncard ≤ 448 * T.ncard := by
  let I := puncturedIcc (-6 : ℤ) 13
  have hX_c : X_13_6.card = 64 := by decide
  have hI7_c : (I.filter fun u : ℤ ↦ 7 ≤ u).card = 7 := by decide
  calc ∑ q ∈ X_13_6, ∑ u ∈ I, (pairPowerSet T q.1 q.2 ∩ powerSet T u).ncard
      ≤ ∑ _q ∈ X_13_6, 7 * T.ncard := Finset.sum_le_sum fun q hq ↦ by
        obtain ⟨h1, h2, hq2, _, _⟩ := mem_X_13_6_props hq
        have hq1 : q.1 ∈ puncturedIcc (-13 : ℤ) 6 := by rw [mem_puncturedIcc]; omega
        rw [← Finset.sum_filter_add_sum_filter_not I (fun u : ℤ ↦ 7 ≤ u)]
        have hz : ∑ u ∈ I.filter (fun u : ℤ ↦ ¬ 7 ≤ u),
            (pairPowerSet T q.1 q.2 ∩ powerSet T u).ncard = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            obtain ⟨huI, hu7⟩ := Finset.mem_filter.mp hu
            have hle := h.ncard_pairPowerSet_inter_powerSet_le (by decide : 6 ≤ 13) hq1 hq2 huI
            rw [ite_eq_right_iff.mpr (fun hge ↦ absurd hge (by omega))] at hle
            exact Nat.eq_zero_of_le_zero hle
        rw [hz, add_zero]
        calc ∑ u ∈ I.filter (fun u : ℤ ↦ 7 ≤ u),
              (pairPowerSet T q.1 q.2 ∩ powerSet T u).ncard
            ≤ ∑ _u ∈ I.filter (fun u : ℤ ↦ 7 ≤ u), T.ncard :=
              Finset.sum_le_sum fun u hu ↦
                (h.ncard_pairPowerSet_inter_powerSet_le (by decide : 6 ≤ 13)
                  hq1 hq2 (Finset.mem_filter.mp hu).1).trans
                  (by
                    split_ifs
                    · exact psiPow_le_ncard h.finite_set _ _
                    · exact Nat.zero_le _)
          _ = 7 * T.ncard := by rw [Finset.sum_const, smul_eq_mul, hI7_c]
    _ = 448 * T.ncard := by rw [Finset.sum_const, smul_eq_mul, hX_c]; ring

private theorem not_isBallTilingSet_13_6_of_ge_240 (h : IsBallTilingSet 13 6 T)
    (hn : 240 ≤ T.ncard) : False := by
  classical
  have := h.finite_group
  let I := puncturedIcc (-6 : ℤ) 13
  have hX_sum := sum_X_pairPowerSet_ge_13_6 h
  let B₀ : Set G := (⋃ u ∈ I, powerSet T u) ∪ (⋃ q ∈ Y_13_6, pairPowerSet T q.1 q.2)
  let Z_union : Set G := ⋃ q ∈ Z_13_6, pairPowerSet T q.1 q.2
  have hZ_mem : ∀ q ∈ Z_13_6, q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ≤ q.2 := fun q hq ↦ by
    simp only [Z_13_6, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      mem_puncturedIcc] at hq ⊢; omega
  have hY_mem : ∀ q ∈ Y_13_6, q.1 ∈ I ∧ q.2 ∈ I ∧ q.1 ≤ q.2 := fun q hq ↦ by
    simp only [Y_13_6, Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2.1⟩
  have hZ_card : 2 * Z_union.ncard = 49 * (T.ncard * (T.ncard - 1)) := by
    rw [ncard_biUnion_finset Z_13_6 _ fun q₁ hq₁ q₂ hq₂ hne ↦
      h.disjoint_pairPowerSet (hZ_mem q₁ hq₁).1 (hZ_mem q₁ hq₁).2.1 (hZ_mem q₁ hq₁).2.2
        (hZ_mem q₂ hq₂).1 (hZ_mem q₂ hq₂).2.1 (hZ_mem q₂ hq₂).2.2 hne]
    rw [← Finset.sum_filter_add_sum_filter_not Z_13_6 (fun q : ℤ × ℤ ↦ q.1 = q.2)]
    have hd_c : (Z_13_6.filter fun q : ℤ × ℤ ↦ q.1 = q.2).card = 7 := by decide
    have ho_c : (Z_13_6.filter fun q : ℤ × ℤ ↦ ¬ q.1 = q.2).card = 21 := by decide
    have hd_s : ∑ q ∈ Z_13_6.filter (fun q : ℤ × ℤ ↦ q.1 = q.2), (pairPowerSet T q.1 q.2).ncard =
        7 * T.ncard.choose 2 := by
      rw [Finset.sum_congr rfl fun q hq ↦ by
          have hq' := Finset.mem_filter.mp hq
          rw [hq'.2, h.ncard_pairPowerSet_diag (hZ_mem q hq'.1).2.1],
        Finset.sum_const, smul_eq_mul, hd_c]
    have ho_s : ∑ q ∈ Z_13_6.filter (fun q : ℤ × ℤ ↦ ¬ q.1 = q.2), (pairPowerSet T q.1 q.2).ncard =
        21 * (T.ncard * (T.ncard - 1)) := by
      rw [Finset.sum_congr rfl fun q hq ↦ by
          have hq' := Finset.mem_filter.mp hq
          exact h.ncard_pairPowerSet_of_ne (hZ_mem q hq'.1).1 (hZ_mem q hq'.1).2.1 hq'.2,
        Finset.sum_const, smul_eq_mul, ho_c]
    obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two T.ncard
    rw [hd_s, ho_s, hv1, hv2]; ring
  have hBZ_disj : Disjoint B₀ Z_union := by
    rw [Set.disjoint_left]; rintro x (hx1 | hx2) hx3
    · simp only [Z_union, Set.mem_iUnion, exists_prop] at hx1 hx3
      obtain ⟨u, hu, hxu⟩ := hx1; obtain ⟨q, hq, hxq⟩ := hx3
      exact Set.disjoint_left.mp
        (h.disjoint_powerSet_pairPowerSet hu (hZ_mem q hq).1 (hZ_mem q hq).2.1) hxu hxq
    · simp only [Z_union, Set.mem_iUnion, exists_prop] at hx2 hx3
      obtain ⟨q₁, hq₁, hxq₁⟩ := hx2; obtain ⟨q₂, hq₂, hxq₂⟩ := hx3
      have hne : q₁ ≠ q₂ := by
        rintro rfl
        simp only [Y_13_6, Z_13_6, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq₁ hq₂
        omega
      exact Set.disjoint_left.mp
        (h.disjoint_pairPowerSet (hY_mem q₁ hq₁).1 (hY_mem q₁ hq₁).2.1 (hY_mem q₁ hq₁).2.2
          (hZ_mem q₂ hq₂).1 (hZ_mem q₂ hq₂).2.1 (hZ_mem q₂ hq₂).2.2 hne) hxq₁ hxq₂
  have hBZ_union : B₀ ∪ Z_union = Set.univ \ {1} := by
    ext x; simp only [B₀, Z_union, Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · rintro ((⟨u, hu, hxu⟩ | ⟨q, hq, hxq⟩) | ⟨q, hq, hxq⟩) rfl
      · exact h.one_notMem_powerSet hu hxu
      · exact h.one_notMem_pairPowerSet (hY_mem q hq).1 (hY_mem q hq).2.1 hxq
      · exact h.one_notMem_pairPowerSet (hZ_mem q hq).1 (hZ_mem q hq).2.1 hxq
    · intro hx1; rcases h.mem_partition x with rfl | ⟨u, hu, hxu⟩ | ⟨i, hi, j, hj, hij, hxy⟩
      · exact absurd rfl hx1
      · exact Or.inl (Or.inl ⟨u, hu, hxu⟩)
      · by_cases h7 : 7 ≤ i ∧ 7 ≤ j
        · right; refine ⟨(i, j), ?_, hxy⟩
          simp only [Z_13_6, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          rw [mem_puncturedIcc] at hi hj; omega
        · left; right; exact ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij, h7⟩, hxy⟩
  let X_union : Set G := ⋃ q ∈ X_13_6, pairPowerSet T q.1 q.2
  have hBX_sub : B₀ ∪ X_union ⊆ Set.univ \ {1} := by
    rintro x (hxB | hxX)
    · rw [← hBZ_union]; exact Or.inl hxB
    · simp only [X_union, Set.mem_iUnion, exists_prop] at hxX; obtain ⟨q, hq, hxq⟩ := hxX
      obtain ⟨h1, h2, hq2, _, _⟩ := mem_X_13_6_props hq
      exact ⟨Set.mem_univ x, fun hEq ↦ h.one_notMem_pairPowerSet_of_neg_mem
        (by rw [mem_puncturedIcc]; omega) hq2 (hEq ▸ hxq)⟩
  have hX_le_Z : X_union.ncard ≤ Z_union.ncard + (B₀ ∩ X_union).ncard := by
    have h1 := Set.ncard_union_add_ncard_inter B₀ X_union (Set.toFinite _) (Set.toFinite _)
    have h2 : (B₀ ∪ X_union).ncard ≤ B₀.ncard + Z_union.ncard := by
      rw [← Set.ncard_union_eq hBZ_disj (Set.toFinite _) (Set.toFinite _), hBZ_union]
      exact Set.ncard_le_ncard hBX_sub (Set.toFinite _)
    omega
  have hXI_le : (B₀ ∩ X_union).ncard ≤
      (∑ q ∈ X_13_6, ∑ u ∈ I, (pairPowerSet T q.1 q.2 ∩ powerSet T u).ncard) +
        ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6,
          (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard := by
    have heq : B₀ ∩ X_union =
        (⋃ q ∈ X_13_6, ⋃ u ∈ I, pairPowerSet T q.1 q.2 ∩ powerSet T u) ∪
          (⋃ q₁ ∈ X_13_6, ⋃ q₂ ∈ Y_13_6,
            pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2) := by
      ext x; simp only [B₀, X_union, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨hB, q₁, hq₁, hxq₁⟩ ↦
          hB.elim (fun ⟨u, hu, hxu⟩ ↦ Or.inl ⟨q₁, hq₁, u, hu, hxq₁, hxu⟩)
            (fun ⟨q₂, hq₂, hxq₂⟩ ↦ Or.inr ⟨q₁, hq₁, q₂, hq₂, hxq₁, hxq₂⟩),
        fun hU ↦ hU.elim (fun ⟨q₁, hq₁, u, hu, hxq₁, hxu⟩ ↦ ⟨Or.inl ⟨u, hu, hxu⟩, q₁, hq₁, hxq₁⟩)
          (fun ⟨q₁, hq₁, q₂, hq₂, hxq₁, hxq₂⟩ ↦ ⟨Or.inr ⟨q₂, hq₂, hxq₂⟩, q₁, hq₁, hxq₁⟩)⟩
    rw [heq]; refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (ncard_biUnion_finset_le X_13_6 _).trans
        (Finset.sum_le_sum fun _ _ ↦ ncard_biUnion_finset_le I _)
    · exact (ncard_biUnion_finset_le X_13_6 _).trans
        (Finset.sum_le_sum fun _ _ ↦ ncard_biUnion_finset_le Y_13_6 _)
  have hsum_XI := sum_XI_le_13_6 h
  have hX_ub := sum_ncard_le_ncard_biUnion_add_inter X_13_6
    (fun q : ℤ × ℤ ↦ pairPowerSet T q.1 q.2)
  change ∑ q ∈ X_13_6, (pairPowerSet T q.1 q.2).ncard ≤ X_union.ncard +
    ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ X_13_6.erase q₁,
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard at hX_ub
  have hsum_XX := sum_XX_le_13_6 h
  have hsum_XY : ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6,
      (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard ≤ 5212 * T.ncard := by
    have hsplit : ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6,
        (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard =
        (∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ q₂.1 = q₁.2),
          (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard) +
        ∑ q₁ ∈ X_13_6, ∑ q₂ ∈ Y_13_6.filter (fun q₂ ↦ ¬ q₂.1 = q₁.2),
          (pairPowerSet T q₁.1 q₁.2 ∩ pairPowerSet T q₂.1 q₂.2).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 := sum_XY_eq_le_13_6 h
    have h2 := sum_XY_ne_le_13_6 h
    omega
  have h79 : 79 * (T.ncard * (T.ncard - 1)) ≤ 18772 * T.ncard := by
    linarith only [hX_sum, hZ_card, hX_ub, hX_le_Z, hXI_le, hsum_XI, hsum_XX, hsum_XY]
  have hsub239 : 239 ≤ T.ncard - 1 := by omega
  nlinarith only [h79, hn, hsub239]

private theorem ncard_eq_38_of_343_dvd_13_6 {n : ℕ} (hn240 : n < 240)
    (hdvd : 343 ∣ 1 + n * (13 + 6) + n.choose 2 * (13 + 6) ^ 2) : n = 38 := by
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two n
  have hnn : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    rcases n with _ | k <;> simp
  have hdvdZ : (343 : ℤ) ∣ 2 + 38 * (n : ℤ) + 361 * ((n : ℤ) * ((n : ℤ) - 1)) := by
    have h2 : 343 ∣ 2 + 38 * n + 361 * (n * (n - 1)) := by
      rw [show 2 + 38 * n + 361 * (n * (n - 1)) =
          2 * (1 + n * (13 + 6) + n.choose 2 * (13 + 6) ^ 2) by rw [hv1, hv2]; ring]
      exact dvd_mul_of_dvd_right hdvd 2
    have h2Z : (343 : ℤ) ∣ ((2 + 38 * n + 361 * (n * (n - 1)) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr h2
    push_cast [hnn] at h2Z; exact h2Z
  have hfac : (343 : ℤ) ∣ ((n : ℤ) + 1) * ((n : ℤ) - 38) := by
    obtain ⟨c, hc⟩ := hdvdZ
    refine ⟨20 * ((n : ℤ) + 1) * ((n : ℤ) - 38) + 19 * (38 * (n : ℤ) + 40) - 19 * c, ?_⟩
    calc ((n : ℤ) + 1) * ((n : ℤ) - 38)
        = 343 * (20 * ((n : ℤ) + 1) * ((n : ℤ) - 38) + 19 * (38 * (n : ℤ) + 40)) -
            19 * (2 + 38 * (n : ℤ) + 361 * ((n : ℤ) * ((n : ℤ) - 1))) := by ring
      _ = 343 * (20 * ((n : ℤ) + 1) * ((n : ℤ) - 38) + 19 * (38 * (n : ℤ) + 40) -
            19 * c) := by rw [hc]; ring
  have hfacN : 343 ∣ (n + 1) * ((n : ℤ) - 38).natAbs := by
    have ha := Int.natAbs_dvd_natAbs.mpr hfac
    have hpos : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rwa [Int.natAbs_mul, hpos] at ha
  by_cases h7 : 7 ∣ n + 1
  · have hnd7 : ¬ 7 ∣ ((n : ℤ) - 38).natAbs := by
      clear hdvd hv1 hv2 hnn hdvdZ hfac hfacN; omega
    have hd1 : 343 ∣ n + 1 := by
      have hcop : Nat.Coprime (7 ^ 3) ((n : ℤ) - 38).natAbs :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd7).pow_left 3
      exact hcop.dvd_of_dvd_mul_right hfacN
    have hle : 343 ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd1
    linarith only [hle, hn240]
  · have hd2 : 343 ∣ ((n : ℤ) - 38).natAbs := by
      have hcop : Nat.Coprime (7 ^ 3) (n + 1) :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7).pow_left 3
      exact hcop.dvd_of_dvd_mul_left hfacN
    have hlt : ((n : ℤ) - 38).natAbs < 343 := by
      clear hdvd hv1 hv2 hnn hdvdZ hfac hfacN h7 hd2; omega
    have h0 : (n : ℤ) - 38 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd2 hlt)
    exact Int.ofNat.inj (sub_eq_zero.mp h0)

/-- For every prime `p ∈ [2, k₁]`, the Sylow `p`-rank `AddCommGroup.pRank (Additive G) p` of `G`
is at most `3` if `k₁ + k₂ = 3` and at most `2` otherwise (in particular for `k₁ + k₂ ≥ 5`, as well
as `k₁ + k₂ = 4` and `p = 3`). -/
theorem pRank_le (h : IsBallTilingSet k₁ k₂ T) (hk : k₂ < k₁) {p : ℕ} [Fact p.Prime]
    (hp2 : 2 ≤ p) (hpk₁ : p ≤ k₁) :
    AddCommGroup.pRank (Additive G) p ≤ if k₁ + k₂ = 3 then 3 else 2 := by
  by_cases h13 : k₁ = 13 ∧ k₂ = 6 ∧ p = 7
  · rcases h13 with ⟨rfl, rfl, rfl⟩
    rw [ite_eq_right_iff.mpr (by decide)]; have := h.finite_group
    have hn240 : T.ncard < 240 := by
      by_contra hge; exact not_isBallTilingSet_13_6_of_ge_240 h (by omega)
    by_contra hgt; have hr3 : 3 ≤ AddCommGroup.pRank (Additive G) 7 := by omega
    have h343_dvd : 343 ∣ Nat.card G := (Nat.pow_dvd_pow 7 hr3).trans
      ⟨Nat.card (MonoidHom.range (powMonoidHom 7 : G →* G)),
        (natCard_range_powMonoidHom_eq G 7 (by decide)).symm.trans (mul_comm _ _)⟩
    have hn38 : T.ncard = 38 :=
      ncard_eq_38_of_343_dvd_13_6 hn240 (h.card_group ▸ h343_dvd)
    have hcardG : Nat.card G = 254506 := by
      rw [h.card_group, hn38]; decide
    let K := MonoidHom.range (powMonoidHom 7 : G →* G)
    have h7_mem : (7 : ℤ) ∈ puncturedIcc (-6 : ℤ) 13 := by rw [mem_puncturedIcc]; decide
    have h13_mem : (13 : ℤ) ∈ puncturedIcc (-6 : ℤ) 13 := by rw [mem_puncturedIcc]; decide
    have hm1_mem : (-1 : ℤ) ∈ puncturedIcc (-6 : ℤ) 13 := by rw [mem_puncturedIcc]; decide
    have hd1 : Disjoint ({1} : Set G) (powerSet T 7) := by
      rw [Set.disjoint_singleton_left]; exact h.one_notMem_powerSet h7_mem
    have hd2 : Disjoint (({1} : Set G) ∪ powerSet T 7) (pairPowerSet T 7 7) := by
      rw [Set.disjoint_left]; rintro x (rfl | hx1) hx2
      · exact h.one_notMem_pairPowerSet h7_mem h7_mem hx2
      · exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet h7_mem h7_mem h7_mem) hx1 hx2
    have hsubK : ({1} : Set G) ∪ powerSet T 7 ∪ pairPowerSet T 7 7 ⊆ (K : Set G) := by
      rintro x ((rfl | ⟨t, _, rfl⟩) | ⟨t₁, _, t₂, _, _, rfl⟩)
      · exact ⟨1, map_one _⟩
      · exact ⟨t, by rw [powMonoidHom_apply, ← zpow_natCast]; rfl⟩
      · exact K.mul_mem
          ⟨t₁, by rw [powMonoidHom_apply, ← zpow_natCast]; rfl⟩
          ⟨t₂, by rw [powMonoidHom_apply, ← zpow_natCast]; rfl⟩
    have hsub_ncard : (({1} : Set G) ∪ powerSet T 7 ∪ pairPowerSet T 7 7).ncard = 742 := by
      rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_singleton, h.ncard_powerSet h7_mem, h.ncard_pairPowerSet_diag h7_mem, hn38]
      decide
    have h742_le : 742 ≤ Nat.card K := by
      rw [← hsub_ncard]
      exact (Set.ncard_le_ncard hsubK (Set.toFinite _)).trans_eq
        (Nat.card_coe_set_eq (K : Set G))
    have hK_card : Nat.card K = 742 := by
      have h1 : Nat.card K * 7 ^ AddCommGroup.pRank (Additive G) 7 = 254506 :=
        (natCard_range_powMonoidHom_eq G 7 (by decide)).trans hcardG
      have hr_eq : AddCommGroup.pRank (Additive G) 7 = 3 := by
        by_contra hne3
        have hp4 : 2401 ≤ 7 ^ AddCommGroup.pRank (Additive G) 7 := Nat.pow_le_pow_right
          (by decide : 0 < 7) (by omega : 4 ≤ AddCommGroup.pRank (Additive G) 7)
        nlinarith only [h1, h742_le, hp4]
      rw [hr_eq] at h1; omega
    have hK_eq : ({1} : Set G) ∪ powerSet T 7 ∪ pairPowerSet T 7 7 = (K : Set G) :=
      Set.eq_of_subset_of_ncard_le hsubK
        (by rw [hsub_ncard]; exact (Nat.card_coe_set_eq (K : Set G)).trans_le hK_card.le)
        (Set.toFinite _)
    have : Fintype K := Fintype.ofFinite K
    have h2K : 2 ∣ Fintype.card K := by rw [← Nat.card_eq_fintype_card, hK_card]; decide
    have hp2_fact : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 h2K
    have hz1 : (z : G) ≠ 1 := fun hEq ↦ by
      have h1 : z = 1 := Subtype.ext hEq
      rw [h1, orderOf_one] at hz_ord; omega
    have hz2 : (z : G) ^ (2 : ℤ) = 1 := by
      have h1 : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
      have h2 : ((z ^ 2 : K) : G) = ((1 : K) : G) := congr_arg Subtype.val h1
      exact_mod_cast h2
    have hz_mem : (z : G) ∈ ({1} : Set G) ∪ powerSet T 7 ∪ pairPowerSet T 7 7 := hK_eq ▸ z.2
    rcases hz_mem with (hz_one | ⟨t, ht, htz⟩) | ⟨t₁, ht₁, t₂, ht₂, hne12, htz⟩
    · exact absurd (Set.mem_singleton_iff.mp hz_one) hz1
    · rw [← htz] at hz2
      have ht14 : t ^ (14 : ℤ) = 1 := by
        calc t ^ (14 : ℤ) = (t ^ (7 : ℤ)) ^ (2 : ℤ) := by rw [← zpow_mul]; norm_num
          _ = 1 := hz2
      have heq13 : t ^ (13 : ℤ) = t ^ (-1 : ℤ) := by
        calc t ^ (13 : ℤ) = t ^ (14 : ℤ) * t ^ (-1 : ℤ) := by rw [← zpow_add]; norm_num
          _ = t ^ (-1 : ℤ) := by rw [ht14, one_mul]
      exact Set.disjoint_left.mp (h.disjoint_powerSet h13_mem hm1_mem (by decide))
        ⟨t, ht, rfl⟩ ⟨t, ht, heq13.symm⟩
    · rw [← htz] at hz2
      have ht14 : t₁ ^ (14 : ℤ) * t₂ ^ (14 : ℤ) = 1 := by
        calc t₁ ^ (14 : ℤ) * t₂ ^ (14 : ℤ)
            = (t₁ ^ (7 : ℤ) * t₂ ^ (7 : ℤ)) ^ (2 : ℤ) := by
                rw [mul_zpow, ← zpow_mul, ← zpow_mul]; norm_num
          _ = 1 := hz2
      have heq13 : t₁ ^ (13 : ℤ) * t₂ ^ (13 : ℤ) = t₁ ^ (-1 : ℤ) * t₂ ^ (-1 : ℤ) := by
        calc t₁ ^ (13 : ℤ) * t₂ ^ (13 : ℤ)
            = (t₁ ^ (14 : ℤ) * t₂ ^ (14 : ℤ)) * (t₁ ^ (-1 : ℤ) * t₂ ^ (-1 : ℤ)) := by
                rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]; norm_num
          _ = t₁ ^ (-1 : ℤ) * t₂ ^ (-1 : ℤ) := by rw [ht14, one_mul]
      exact Set.disjoint_left.mp
        (h.disjoint_pairPowerSet h13_mem h13_mem le_rfl hm1_mem hm1_mem le_rfl (by decide))
        ⟨t₁, ht₁, t₂, ht₂, hne12, rfl⟩ ⟨t₁, ht₁, t₂, ht₂, hne12, heq13.symm⟩
  · exact pRank_le_of_not_13_6_7 h hk hp2 hpk₁ h13

end SylowRankBound

end IsBallTilingSet

end Papers.arxiv_2505_08495
