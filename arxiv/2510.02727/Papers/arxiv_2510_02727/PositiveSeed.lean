module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree
public import Papers.arxiv_2510_02727.Cardinality
public import PaperLib.Combinatorics.Enumerative.WeakComposition

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Positive Admissibility, Maximal Positive Seed, and Truncation

Formalizes positive-stage admissibility, maximal seed optimality, and truncation from
`arXiv:2510.02727v2`:

- Weak-composition cardinality (`card_weakCompositions`).
- Maximal positive seed (`maxPosSeedCount`, `maxPosSeed`, `cardMap_highestPosPath_eq_maxPosSeed`,
  `cardPrec_maxPosSeed_of_ne`; `E:starting_tuple`, `prop:maximal-positive-seed`,
  `app:maximal-positive-seed`).
- Positive admissibility (`PosAdmissible`, `mem_PosCardSet_iff_posAdmissible`,
  `posAdmissible_bounds`; `rem:mass_constraints`, `lem:positive-admissibility`).
- Positive truncation (`posTrunc`, `posTruncInv`, `posTruncEquiv`,
  `cardPrec_iff_posTrunc_reverse`; `truncation`, `eq:positive-truncation`).
-/

@[expose] public section

namespace Papers.arxiv_2510_02727

open Finset

/-! ### Weak-Composition Cardinality -/

private lemma hockey_stick_choose (n m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (j + n).choose n) = (m + n + 1).choose (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, add_comm ((m + n + 1).choose (n + 1)),
      show m + 1 + n = m + n + 1 by omega, Nat.choose_succ_succ (m + n + 1) n]

private lemma card_weakCompositions_succ (n m : ℕ) :
    (Combinatorics.weakCompositions (n + 1) m).card = (m + n).choose n := by
  induction n generalizing m with
  | zero => simp [Combinatorics.weakCompositions_one_left]
  | succ n ih =>
    rw [Combinatorics.weakCompositions_succ_left, Finset.card_biUnion]
    · have hsum : (∑ k ∈ Finset.range (m + 1),
          ((Combinatorics.weakCompositions (n + 1) (m - k)).image (List.cons k)).card) =
          ∑ k ∈ Finset.range (m + 1), (m - k + n).choose n := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih]
      have href : (∑ k ∈ Finset.range (m + 1), (m - k + n).choose n) =
          ∑ j ∈ Finset.range (m + 1), (j + n).choose n := by
        rw [← Finset.sum_range_reflect (fun j ↦ (j + n).choose n) (m + 1)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.add_sub_cancel]
      rw [hsum, href, hockey_stick_choose, add_assoc]
    · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun K h₁ h₂ ↦ ?_
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm

/-- Number of weak compositions of `m` into `ℓ ≥ 1` nonnegative parts. -/
theorem card_weakCompositions {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) :
    (Combinatorics.weakCompositions ℓ m).card = (m + ℓ - 1).choose (ℓ - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  simpa [Nat.add_sub_cancel] using card_weakCompositions_succ n m

/-! ### Shared Bounds and Helpers -/

/-- Sandwich bounds `2 * k_+ ≤ D + k^* ≤ 2 * k_+ + 1`. -/
theorem kPlus_bounds (D : ℕ) (kStar : ℤ) :
    2 * kPlus D kStar ≤ (D : ℤ) + kStar ∧ (D : ℤ) + kStar ≤ 2 * kPlus D kStar + 1 := by
  refine ⟨two_mul_kPlus_le D kStar, ?_⟩
  by_contra hlt
  have hk := le_kPlus_iff.mpr (by omega : 2 * (kPlus D kStar + 1) ≤ (D : ℤ) + kStar)
  omega

private lemma kPlus_le_of_le {D : ℕ} {kStar : ℤ} (hk : kStar ≤ D) : kPlus D kStar ≤ D := by
  have hle := two_mul_kPlus_le D kStar; omega

/-- Every `c ∈ PosCardSet D kStar` forces `0 ≤ kStar ≤ D`. -/
theorem zero_le_kStar_le_of_mem_PosCardSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ PosCardSet D kStar) : 0 ≤ kStar ∧ kStar ≤ D := by
  rw [PosCardSet_eq_image_PosWalksAt, Finset.mem_image] at hc
  obtain ⟨p, hp, _⟩ := hc; rw [mem_PosWalksAt] at hp
  have h0 := hp.2 (Fin.last D); have habs := p.abs_endPos_le
  rw [TrinomialWalk.posProj_last, hp.1] at h0; rw [hp.1, abs_le] at habs
  exact ⟨h0, habs.2⟩

private lemma cardMap_eq_card_filter {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) (k : ℤ) :
    cardMap D kStar p k = (Finset.univ.filter fun d : Fin (D + 1) ↦ p.posProj d = k).card := by
  have hsum := sum_posProj_eq_sum_cardMap (R := ℕ) hp fun j ↦ if j = k then 1 else 0
  have hlhs : (∑ d : Fin (D + 1), if p.posProj d = k then (1 : ℕ) else 0) =
      (Finset.univ.filter fun d : Fin (D + 1) ↦ p.posProj d = k).card := by
    rw [Finset.card_filter]
  have hrhs : (∑ j ∈ cardRange D kStar, cardMap D kStar p j • if j = k then (1 : ℕ) else 0) =
      cardMap D kStar p k := by
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact ((cardMap D kStar p).apply_eq_zero_of_not_mem hk).symm
  exact hrhs.symm.trans (hsum.symm.trans hlhs)

/-- Characterize `supportMax c = b` by positivity at `b` and vanishing strictly above `b`. -/
theorem supportMax_eq_of_pos_of_gt_zero {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {b : ℤ} (hpos : 0 < c b) (hzero : ∀ k, b < k → c k = 0) : supportMax c = b := by
  refine le_antisymm ?_ (le_supportMax_of_pos hpos)
  have hmax := apply_supportMax_pos ⟨b, mem_supportSet.mpr hpos⟩
  by_contra hlt; push Not at hlt; have hz := hzero (supportMax c) hlt; omega

/-- Truncate total mass sum from `cardRange D kStar` to `[0, b]` for nonnegative vectors supported
on `[0, b]`. -/
theorem sum_Icc_zero_eq_sum_range {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (h0 : 0 ≤ kStar) (hk : kStar ≤ D) (hneg : ∀ k < 0, c k = 0)
    (hsum : ∑ k ∈ cardRange D kStar, c k = D + 1) {b : ℕ} (hb : (b : ℤ) ≤ kPlus D kStar)
    (hgt : ∀ k : ℤ, (b : ℤ) < k → c k = 0) :
    ∑ j ∈ Finset.range (b + 1), c (j : ℤ) = D + 1 := by
  have hkm := kMinus_le_zero (abs_le.mpr ⟨by omega, hk⟩)
  have hsub : ∀ k ∈ cardRange D kStar, k ∉ (Finset.range (b + 1)).image (Nat.cast : ℕ → ℤ) →
      c k = 0 := by
    intro k _ hkI; rw [Finset.mem_image] at hkI
    rcases lt_or_ge k 0 with hk0 | hk0
    · exact hneg k hk0
    · exact hgt k (by by_contra hle; exact hkI ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩)
  have hmap : (Finset.range (b + 1)).image (Nat.cast : ℕ → ℤ) ⊆ cardRange D kStar := by
    intro k hkI; rw [Finset.mem_image] at hkI; obtain ⟨j, hj, rfl⟩ := hkI
    rw [Finset.mem_range] at hj; rw [mem_cardRange]; omega
  rw [← hsum, ← Finset.sum_subset hmap hsub, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

/-- Sum of the baseline profile `(1 if j < ksN else 2)` on `[0, n)`. -/
theorem sum_base_range {ksN n : ℕ} (hn : ksN ≤ n) :
    ∑ j ∈ Finset.range n, (if j < ksN then 1 else 2) = 2 * n - ksN := by
  have hsplit : Finset.range n = Finset.range ksN ∪ Finset.Ico ksN n := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  have h1 : ∑ j ∈ Finset.range ksN, (if j < ksN then 1 else 2) = ksN := by
    calc ∑ j ∈ Finset.range ksN, (if j < ksN then 1 else 2)
        = ∑ _j ∈ Finset.range ksN, 1 := Finset.sum_congr rfl fun j hj ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h
      _ = ksN := by simp
  have h2 : ∑ j ∈ Finset.Ico ksN n, (if j < ksN then 1 else 2) = 2 * (n - ksN) := by
    calc ∑ j ∈ Finset.Ico ksN n, (if j < ksN then 1 else 2)
        = ∑ _j ∈ Finset.Ico ksN n, 2 := Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_Ico] at hj; omega
      _ = 2 * (n - ksN) := by simp [mul_comm]
  rw [h1, h2]; omega

/-! ### Maximal Positive Seed -/

/-- Coordinate formula for the maximal positive seed `\hat{s}^{(0)}`. -/
def maxPosSeedCount (D : ℕ) (kStar k : ℤ) : ℕ :=
  if k < 0 then 0
  else if k < kStar then 1
  else if k < kPlus D kStar then 2
  else if k = kPlus D kStar then 1 + ((D : ℤ) + kStar - 2 * kPlus D kStar).toNat
  else 0

/-- Definitional expansion of `maxPosSeedCount`. -/
theorem maxPosSeedCount_def (D : ℕ) (kStar k : ℤ) :
    maxPosSeedCount D kStar k =
      if k < 0 then 0
      else if k < kStar then 1
      else if k < kPlus D kStar then 2
      else if k = kPlus D kStar then 1 + ((D : ℤ) + kStar - 2 * kPlus D kStar).toNat
      else 0 := rfl

/-- Maximal positive seed `\hat{s}^{(0)} \in \mathcal{C}^+_{D,k^*}`. -/
def maxPosSeed (D : ℕ) (kStar : ℤ) : VisitCounts D kStar :=
  VisitCounts.ofFn (maxPosSeedCount D kStar)

/-- Coordinate evaluation of `maxPosSeed` when `0 ≤ kStar ≤ D`. -/
theorem maxPosSeed_apply {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) (k : ℤ) :
    maxPosSeed D kStar k = maxPosSeedCount D kStar k := by
  have habs : |kStar| ≤ (D : ℤ) := abs_le.mpr ⟨by omega, hk⟩
  have hkm := kMinus_le_zero habs; have hkp := zero_le_kPlus habs
  have hk_kp := kStar_le_kPlus habs
  unfold maxPosSeed; rw [VisitCounts.ofFn_apply]; split_ifs with hmem
  · rfl
  · rw [mem_cardRange] at hmem; unfold maxPosSeedCount; split_ifs <;> omega

private lemma card_filter_eq_one {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p] (a : α) (ha : ∀ x, p x ↔ x = a) :
    (Finset.univ.filter p).card = 1 := by
  have h : Finset.univ.filter p = {a} := by ext x; simp [ha x]
  rw [h, Finset.card_singleton]

private lemma card_filter_eq_two {α : Type*} [Fintype α] {p : α → Prop}
    [DecidablePred p] (a b : α) (hne : a ≠ b) (hab : ∀ x, p x ↔ x = a ∨ x = b) :
    (Finset.univ.filter p).card = 2 := by
  classical
  have h : Finset.univ.filter p = {a, b} := by ext x; simp [hab x]
  rw [h, Finset.card_pair hne]

/-- The maximal positive seed `maxPosSeed D kStar` is the cardinality vector of
`highestPosPath D kStar h0`. -/
theorem cardMap_highestPosPath_eq_maxPosSeed {D : ℕ} {kStar : ℤ}
    (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    cardMap D kStar (highestPosPath D kStar h0) = maxPosSeed D kStar := by
  have hw : highestPosPath D kStar h0 ∈ WalksAt D kStar :=
    mem_WalksAt.mpr (mem_PosWalksAt.mp (highestPosPath_mem h0 hk)).1
  have habs : |kStar| ≤ (D : ℤ) := abs_le.mpr ⟨by omega, hk⟩
  have hkp_nonneg : 0 ≤ kPlus D kStar := zero_le_kPlus habs
  have hkp_le : kPlus D kStar ≤ D := kPlus_le_of_le hk
  obtain ⟨hkp2_le, hkp2_ge⟩ := kPlus_bounds D kStar
  apply DFunLike.ext; intro k
  rw [cardMap_eq_card_filter hw, maxPosSeed_apply h0 hk]
  simp_rw [posProj_highestPosPath h0]; unfold maxPosSeedCount
  split_ifs with hk0 hks hkp heq
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d _; have hd := d.2; omega
  · refine card_filter_eq_one ⟨k.toNat, by omega⟩ fun d ↦ ?_
    simp only [Fin.ext_iff]; have hd := d.2; omega
  · refine card_filter_eq_two ⟨k.toNat, by omega⟩ ⟨(kStar + (D : ℤ) - k).toNat, by omega⟩
      (by simp [Fin.ext_iff]; omega) fun d ↦ ?_
    simp only [Fin.ext_iff]; have hd := d.2; omega
  · subst heq
    rcases (by omega : (D : ℤ) + kStar - 2 * kPlus D kStar = 0 ∨
        (D : ℤ) + kStar - 2 * kPlus D kStar = 1) with hev | hodd
    · rw [hev, Int.toNat_zero, add_zero]
      refine card_filter_eq_one ⟨(kPlus D kStar).toNat, by omega⟩ fun d ↦ ?_
      simp only [Fin.ext_iff]; have hd := d.2; omega
    · have hklt : kPlus D kStar < D := by omega
      rw [hodd, show (1 : ℤ).toNat = 1 by rfl]
      refine card_filter_eq_two ⟨(kPlus D kStar).toNat, by omega⟩
        ⟨(kPlus D kStar + 1).toNat, by omega⟩ (by simp [Fin.ext_iff]; omega) fun d ↦ ?_
      simp only [Fin.ext_iff]; have hd := d.2; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro d _
    have hle : min (d.1 : ℤ) (kStar + (D : ℤ) - d.1) ≤ kPlus D kStar := by
      rw [le_kPlus_iff]; omega
    omega

/-- `maxPosSeed D kStar` belongs to `PosCardSet D kStar` when `0 ≤ kStar ≤ D`. -/
theorem maxPosSeed_mem_PosCardSet {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    maxPosSeed D kStar ∈ PosCardSet D kStar := by
  rw [PosCardSet_eq_image_PosWalksAt, ← cardMap_highestPosPath_eq_maxPosSeed h0 hk]
  exact Finset.mem_image_of_mem _ (highestPosPath_mem h0 hk)

/-! ### Positive Admissibility Characterization -/

/-- Positive admissibility conditions on a visit-count vector `\hat{c}`. -/
def PosAdmissible (D : ℕ) (kStar : ℤ) (c : VisitCounts D kStar) : Prop :=
  (∀ k < 0, c k = 0) ∧
    (∑ k ∈ cardRange D kStar, c k = D + 1) ∧
    (∀ k, 0 ≤ k → k ≤ kStar → 1 ≤ c k) ∧
    (∀ k, kStar ≤ k → k < kPlus D kStar → 0 < c (k + 1) → 2 ≤ c k)

private lemma exists_posProj_eq_asc {D : ℕ} (p : TrinomialWalk D) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ D) {k : ℤ} (ha_le : p.posProj ⟨a, by omega⟩ ≤ k)
    (hk_le : k ≤ p.posProj ⟨b, by omega⟩) :
    ∃ d : Fin (D + 1), a ≤ d.1 ∧ d.1 ≤ b ∧ p.posProj d = k := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact ⟨⟨0, by omega⟩, le_rfl, le_rfl, le_antisymm ha_le hk_le⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨⟨b + 1, by omega⟩, le_rfl, le_rfl, le_antisymm ha_le hk_le⟩
    · have hstep := p.posProj_step_abs_le ⟨b, by omega⟩; rw [abs_le] at hstep
      rcases le_or_gt k (p.posProj ⟨b, by omega⟩) with hk_b | hb_lt
      · obtain ⟨d, hda, hdb, hd⟩ := ih (by omega) (by omega) ha_le hk_b
        exact ⟨d, hda, Nat.le_succ_of_le hdb, hd⟩
      · have hsub : p.posProj ⟨b + 1, by omega⟩ - p.posProj ⟨b, by omega⟩ ≤ 1 := hstep.2
        exact ⟨⟨b + 1, by omega⟩, hab, le_rfl, by omega⟩

private lemma exists_posProj_eq_desc {D : ℕ} (p : TrinomialWalk D) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ D) {k : ℤ} (hb_le : p.posProj ⟨b, by omega⟩ ≤ k)
    (hk_le : k ≤ p.posProj ⟨a, by omega⟩) :
    ∃ d : Fin (D + 1), a ≤ d.1 ∧ d.1 ≤ b ∧ p.posProj d = k := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact ⟨⟨0, by omega⟩, le_rfl, le_rfl, le_antisymm hb_le hk_le⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨⟨b + 1, by omega⟩, le_rfl, le_rfl, le_antisymm hb_le hk_le⟩
    · have hstep := p.posProj_step_abs_le ⟨b, by omega⟩; rw [abs_le] at hstep
      rcases le_or_gt (p.posProj ⟨b, by omega⟩) k with hb_k | hk_lt
      · obtain ⟨d, hda, hdb, hd⟩ := ih (by omega) (by omega) hb_k hk_le
        exact ⟨d, hda, Nat.le_succ_of_le hdb, hd⟩
      · have hsub : -1 ≤ p.posProj ⟨b + 1, by omega⟩ - p.posProj ⟨b, by omega⟩ := hstep.1
        exact ⟨⟨b + 1, by omega⟩, hab, le_rfl, by omega⟩

/-- Every vector in `PosCardSet D kStar` satisfies `PosAdmissible D kStar`. -/
theorem posAdmissible_of_mem_PosCardSet {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ PosCardSet D kStar) : PosAdmissible D kStar c := by
  have hneg := (mem_PosCardSet_iff_neg_eq_zero.mp hc).2
  have hsum := sum_eq_succ_of_mem_cardSet (PosCardSet_subset_cardSet D kStar hc)
  rw [PosCardSet_eq_image_PosWalksAt, Finset.mem_image] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  have hpw := mem_WalksAt.mpr (mem_PosWalksAt.mp hp).1
  have hp_last : p.posProj ⟨D, Nat.lt_succ_self D⟩ = kStar := by
    have hlast : (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) = Fin.last D := Fin.ext rfl
    rw [hlast, p.posProj_last, (mem_PosWalksAt.mp hp).1]
  have hk0_pos : 0 ≤ kStar := by
    have hlast0 := (mem_PosWalksAt.mp hp).2 (Fin.last D)
    rwa [p.posProj_last, (mem_PosWalksAt.mp hp).1] at hlast0
  refine ⟨hneg, hsum, ?_, ?_⟩
  · intro k hk0 hks
    have hp0 : p.posProj ⟨0, Nat.succ_pos D⟩ ≤ k := by
      change p.posProj 0 ≤ k; rw [p.posProj_zero]; exact hk0
    obtain ⟨d, _, _, hd⟩ := exists_posProj_eq_asc p (Nat.zero_le D) le_rfl hp0 (hp_last ▸ hks)
    rw [cardMap_apply_of_mem hpw]; exact visitCount_pos_iff.mpr ⟨d, hd⟩
  · intro k hks _ hpos
    rw [cardMap_apply_of_mem hpw] at hpos ⊢; obtain ⟨d₀, hd₀⟩ := visitCount_pos_iff.mp hpos
    have hp0 : p.posProj ⟨0, Nat.succ_pos D⟩ ≤ k := by
      change p.posProj 0 ≤ k; rw [p.posProj_zero]; omega
    have hd₀_cast : (⟨d₀.1, d₀.2⟩ : Fin (D + 1)) = d₀ := Fin.ext rfl
    obtain ⟨d₁, _, hd₁_le, hd₁⟩ := exists_posProj_eq_asc p (Nat.zero_le d₀.1)
      (Nat.lt_succ_iff.mp d₀.2) hp0 (hd₀_cast ▸ hd₀ ▸ by omega)
    obtain ⟨d₂, hd₂_ge, _, hd₂⟩ := exists_posProj_eq_desc p (Nat.lt_succ_iff.mp d₀.2)
      le_rfl (hp_last ▸ hks) (hd₀_cast ▸ hd₀ ▸ by omega)
    have hlt1 : d₁.1 < d₀.1 := lt_of_le_of_ne hd₁_le fun h ↦ by
      have h' : d₁ = d₀ := Fin.ext h; rw [h', hd₀] at hd₁; omega
    have hlt2 : d₀.1 < d₂.1 := lt_of_le_of_ne hd₂_ge fun h ↦ by
      have h' : d₀ = d₂ := Fin.ext h; rw [← h', hd₀] at hd₂; omega
    have hsub : ({d₁, d₂} : Finset (Fin (D + 1))) ⊆
        Finset.univ.filter fun d : Fin (D + 1) ↦ p.posProj d = k := by
      intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hd with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h ↦ by omega)] at hcard; exact hcard

/-- Explicit lower bounds on `c` below and at `supportMax c`. -/
theorem posAdmissible_bounds {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : PosAdmissible D kStar c) (h0 : 0 ≤ kStar) :
    (∀ k, 0 ≤ k → k < kStar → 1 ≤ c k) ∧
      (∀ k, kStar ≤ k → k < supportMax c → 2 ≤ c k) ∧
      1 ≤ c (supportMax c) := by
  have hs : (supportSet c).Nonempty := ⟨kStar, mem_supportSet.mpr (hc.2.2.1 kStar h0 le_rfl)⟩
  have hmax_pos : 0 < c (supportMax c) := apply_supportMax_pos hs
  have hmax_le : supportMax c ≤ kPlus D kStar := (mem_cardRange.mp (supportMax_mem_cardRange hs)).2
  have hdown : ∀ n : ℕ, ∀ k : ℤ, kStar ≤ k → k < supportMax c →
      (supportMax c - k).toNat ≤ n → 2 ≤ c k := by
    intro n; induction n with
    | zero => intro k _ hlt hn; omega
    | succ n ih =>
      intro k hks hlt hn
      rcases eq_or_lt_of_le (show k + 1 ≤ supportMax c by omega) with heq | hlt1
      · exact hc.2.2.2 k hks (by omega) (heq ▸ hmax_pos)
      · exact hc.2.2.2 k hks (by omega) (by have := ih (k + 1) (by omega) hlt1 (by omega); omega)
  exact ⟨fun k hk0 hks ↦ hc.2.2.1 k hk0 hks.le,
    fun k hks hlt ↦ hdown (supportMax c - k).toNat k hks hlt le_rfl, hmax_pos⟩

private lemma card_filter_getElem_eq_count :
    ∀ (l : List ℤ) (k : ℤ),
      (Finset.univ.filter fun d : Fin l.length ↦ l[d.1] = k).card = l.count k
  | [], _ => by simp
  | a :: t, k => by
    rw [Finset.card_filter]
    change (∑ d : Fin (t.length + 1), if (a :: t)[d.1] = k then 1 else 0) = List.count k (a :: t)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ← Finset.card_filter, card_filter_getElem_eq_count t k, List.count_cons, beq_iff_eq]
    by_cases h : a = k <;> simp [h, add_comm]

private lemma card_filter_fin_eq_count (D : ℕ) (l : List ℤ) (hl : l.length = D + 1)
    (f : Fin (D + 1) → ℤ) (hf : ∀ d : Fin (D + 1), f d = l[d.1]'(by omega)) (k : ℤ) :
    (Finset.univ.filter fun d : Fin (D + 1) ↦ f d = k).card = l.count k := by
  rw [← card_filter_getElem_eq_count l k]
  refine Finset.card_bij (fun d _ ↦ ⟨d.1, by omega⟩) (fun d hd ↦ ?_)
    (fun d₁ _ d₂ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [← hf d, hd]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, by omega⟩, by simp [hf, hj], Fin.ext rfl⟩

private lemma count_flatMap_range (n : ℕ) (f : ℕ → List ℤ) (k : ℤ) :
    ((List.range n).flatMap f).count k = ∑ j ∈ Finset.range n, (f j).count k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append,
      Finset.sum_range_succ, ih]

private lemma count_map_desc (ksN bN : ℕ) (hkb : ksN ≤ bN) (k : ℤ) :
    ((List.range (bN - ksN)).map fun j : ℕ ↦ ((bN - 1 - j : ℕ) : ℤ)).count k =
      if (ksN : ℤ) ≤ k ∧ k < (bN : ℤ) then 1 else 0 := by
  have h : ∀ m : ℕ, m ≤ bN →
      ((List.range m).map fun j : ℕ ↦ ((bN - 1 - j : ℕ) : ℤ)).count k =
        if (bN - m : ℤ) ≤ k ∧ k < (bN : ℤ) then 1 else 0 := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
        ih (by omega), List.count_singleton]
      simp only [beq_iff_eq]; split_ifs <;> omega
  have hn := h (bN - ksN) (Nat.sub_le bN ksN)
  rwa [show (bN : ℤ) - ((bN - ksN : ℕ) : ℤ) = (ksN : ℤ) by omega] at hn

private lemma length_flatMap_range (n : ℕ) (f : ℕ → List ℤ) :
    ((List.range n).flatMap f).length = ∑ j ∈ Finset.range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      Finset.sum_range_succ, ih]

private lemma head?_flatMap_range (m : ℕ → ℕ) (hm : 1 ≤ m 0) :
    ∀ n : ℕ, 1 ≤ n →
      ((List.range n).flatMap fun j ↦ List.replicate (m j) (j : ℤ)).head? = some (0 : ℤ)
  | 0, hn => by omega
  | 1, _ => by
    rw [List.range_one, List.flatMap_singleton, List.head?_replicate]
    simp [show m 0 ≠ 0 by omega]
  | n + 2, _ => by
    have hih := head?_flatMap_range m hm (n + 1) (by omega)
    rw [List.range_succ, List.flatMap_append,
      List.head?_append_of_ne_nil _ (fun hemp ↦ by simp [hemp] at hih)]
    exact hih

private lemma isChain_upSeg (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j) :
    ∀ n : ℕ, List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1)
      ((List.range n).flatMap fun j ↦ List.replicate (m j) (j : ℤ))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.isChain_append]
    refine ⟨isChain_upSeg m hm n, List.isChain_iff_getElem.mpr (fun i _ ↦ by simp), ?_⟩
    intro x hx y hy; rcases n with _ | n
    · simp at hx
    · have hne1 : List.replicate (m n) (n : ℤ) ≠ [] := by
        simp [show m n ≠ 0 by have := hm n; omega]
      have hx_eq : x = (n : ℤ) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.getLast?_append_of_ne_nil _ hne1, List.getLast?_replicate] at hx
        simp only [show m n ≠ 0 by have := hm n; omega, ↓reduceIte, Option.mem_def,
          Option.some.injEq] at hx
        exact hx.symm
      have hy_eq : y = ((n + 1 : ℕ) : ℤ) := by
        rw [List.head?_replicate] at hy
        simp only [show m (n + 1) ≠ 0 by have := hm (n + 1); omega, ↓reduceIte, Option.mem_def,
          Option.some.injEq] at hy
        exact hy.symm
      rw [hx_eq, hy_eq]; push_cast; norm_num

/-- Positive-tuple admissibility characterization. -/
theorem mem_PosCardSet_iff_posAdmissible {D : ℕ} {kStar : ℤ}
    (h0 : 0 ≤ kStar) (hk : kStar ≤ D) {c : VisitCounts D kStar} :
    c ∈ PosCardSet D kStar ↔ PosAdmissible D kStar c := by
  refine ⟨posAdmissible_of_mem_PosCardSet, fun hc ↦ ?_⟩
  obtain ⟨hlow, hmid, htop⟩ := posAdmissible_bounds hc h0
  have hs : (supportSet c).Nonempty := ⟨kStar, mem_supportSet.mpr (hc.2.2.1 kStar h0 le_rfl)⟩
  have hks_le_b : kStar ≤ supportMax c := le_supportMax_of_pos (hc.2.2.1 kStar h0 le_rfl)
  have hb_le_kp : supportMax c ≤ kPlus D kStar := (mem_cardRange.mp (supportMax_mem_cardRange hs)).2
  let bN := (supportMax c).toNat; let ksN := kStar.toNat
  have hbN_eq : (bN : ℤ) = supportMax c := by dsimp [bN]; omega
  have hksN_eq : (ksN : ℤ) = kStar := by dsimp [ksN]; omega
  have hksN_le_bN : ksN ≤ bN := by omega
  let m : ℕ → ℕ := fun j ↦ if j < bN then c (j : ℤ) - (if j < ksN then 0 else 1) else c (bN : ℤ)
  have hm_pos : ∀ j, 1 ≤ m j := fun j ↦ by
    dsimp [m]; split_ifs with hjb hjk
    · have := hlow (j : ℤ) (by omega) (by omega); omega
    · have := hmid (j : ℤ) (by omega) (hbN_eq ▸ Nat.cast_lt.mpr hjb); omega
    · exact hbN_eq ▸ htop
  let upSeg : List ℤ := (List.range (bN + 1)).flatMap fun j ↦ List.replicate (m j) (j : ℤ)
  let descSeg : List ℤ := (List.range (bN - ksN)).map fun j : ℕ ↦ ((bN - 1 - j : ℕ) : ℤ)
  let posList : List ℤ := upSeg ++ descSeg
  have hcount : ∀ k : ℤ, posList.count k = c k := fun k ↦ by
    rw [List.count_append, count_flatMap_range, count_map_desc ksN bN hksN_le_bN]
    have hsum_up : (∑ j ∈ Finset.range (bN + 1), (List.replicate (m j) (j : ℤ)).count k) =
        if 0 ≤ k ∧ k ≤ (bN : ℤ) then m k.toNat else 0 := by
      have hterm : ∀ j ∈ Finset.range (bN + 1),
          (List.replicate (m j) (j : ℤ)).count k = if (j : ℤ) = k then m j else 0 := fun j _ ↦ by
        rw [List.count_replicate]
        by_cases h : (j : ℤ) = k <;> simp [h]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk_mem : 0 ≤ k ∧ k ≤ (bN : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_mem h), Finset.sum_eq_single k.toNat]
        · simp [show (k.toNat : ℤ) = k by omega]
        · intro j _ hjne; simp [show (j : ℤ) ≠ k by omega]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_mem), Finset.sum_eq_zero]
        intro j hj; rw [Finset.mem_range] at hj
        simp [show (j : ℤ) ≠ k by intro heq; apply hk_mem; omega]
    rw [hsum_up]; rcases lt_or_ge k 0 with hk0 | hk0
    · simp [show ¬(0 ≤ k ∧ k ≤ (bN : ℤ)) by omega,
        show ¬((ksN : ℤ) ≤ k ∧ k < (bN : ℤ)) by omega, hc.1 k hk0]
    · rcases lt_or_ge k (bN : ℤ) with hkb | hkb
      · dsimp [m]
        simp only [show 0 ≤ k ∧ k ≤ (bN : ℤ) from ⟨hk0, hkb.le⟩, ↓reduceIte,
          show k.toNat < bN by omega, show (k.toNat : ℤ) = k by omega]
        rcases lt_or_ge k (ksN : ℤ) with hks | hks
        · simp [show k.toNat < ksN by omega, show ¬((ksN : ℤ) ≤ k ∧ k < (bN : ℤ)) by omega]
        · have hmidk := hmid k (by omega) (hbN_eq ▸ hkb)
          simp [show ¬(k.toNat < ksN) by omega, hks, hkb]; omega
      · rcases eq_or_lt_of_le hkb with rfl | hgt
        · simp [m]
        · simp [show ¬(0 ≤ k ∧ k ≤ (bN : ℤ)) by omega,
            show ¬((ksN : ℤ) ≤ k ∧ k < (bN : ℤ)) by omega,
            (apply_eq_zero_of_supportMax_lt (hbN_eq ▸ hgt)).symm]
  have hsum_c : ∑ j ∈ Finset.range (bN + 1), c (j : ℤ) = D + 1 :=
    sum_Icc_zero_eq_sum_range h0 hk hc.1 hc.2.1 (hbN_eq ▸ hb_le_kp)
      (fun k hk_gt ↦ apply_eq_zero_of_supportMax_lt (hbN_eq ▸ hk_gt))
  have hlen : posList.length = D + 1 := by
    dsimp [posList, upSeg, descSeg]
    rw [List.length_append, length_flatMap_range, List.length_map, List.length_range,
      Finset.sum_congr rfl (fun j _ ↦ List.length_replicate), ← hsum_c]
    have hm_sum : (∑ j ∈ Finset.range (bN + 1), m j) + (bN - ksN) =
        ∑ j ∈ Finset.range (bN + 1), (m j + if ksN ≤ j ∧ j < bN then 1 else 0) := by
      rw [Finset.sum_add_distrib]; congr 1
      have hIco : (Finset.range (bN + 1)).filter (fun j ↦ ksN ≤ j ∧ j < bN) =
          Finset.Ico ksN bN := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hIco,
        Nat.card_Ico, smul_eq_mul, mul_one]
    rw [hm_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    by_cases hjb : j < bN
    · dsimp [m]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjb h)]
      rcases lt_or_ge j ksN with hjk | hjk
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h),
          ite_eq_right_iff.mpr (by omega)]; rfl
      · have hcj : 2 ≤ c (j : ℤ) := hmid (j : ℤ) (by omega) (hbN_eq ▸ Nat.cast_lt.mpr hjb)
        rw [ite_eq_right_iff.mpr (by omega),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hjk, hjb⟩ h)]
        exact Nat.sub_add_cancel (by omega)
    · obtain rfl : j = bN := by omega
      dsimp [m]; simp
  have hup_head : upSeg.head? = some (0 : ℤ) :=
    head?_flatMap_range m (hm_pos 0) (bN + 1) (Nat.succ_pos bN)
  have hup_last : upSeg.getLast? = some (bN : ℤ) := by
    dsimp [upSeg]
    have hne : List.replicate (m bN) (bN : ℤ) ≠ [] := by
      simp [show m bN ≠ 0 by have := hm_pos bN; omega]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.getLast?_append_of_ne_nil _ hne, List.getLast?_replicate]
    simp [show m bN ≠ 0 by have := hm_pos bN; omega]
  have hchain : List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1) posList := by
    dsimp [posList]; rw [List.isChain_append]
    refine ⟨isChain_upSeg m hm_pos (bN + 1), List.isChain_iff_getElem.mpr (fun i hi ↦ by
      dsimp [descSeg] at hi ⊢; rw [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]; rw [abs_le]; omega), ?_⟩
    intro x hx y hy; rw [hup_last, Option.mem_def, Option.some.injEq] at hx
    rcases eq_or_lt_of_le hksN_le_bN with heq | hlt
    · simp [descSeg, heq] at hy
    · have hy_head : descSeg.head? = some ((bN - 1 : ℕ) : ℤ) := by
        dsimp [descSeg]; rw [show bN - ksN = (bN - ksN - 1) + 1 by omega, List.range_succ_eq_map]
        simp
      rw [hy_head, Option.mem_def, Option.some.injEq] at hy; rw [← hx, ← hy, abs_le]; omega
  let kseq : Fin (D + 1) → ℤ := fun d ↦ posList[d.1]'(by omega)
  have hkseq0 : kseq 0 = 0 := by
    have h0' : posList.head? = some (0 : ℤ) := by
      dsimp [posList]; rw [List.head?_append_of_ne_nil _ (fun hemp ↦ by simp [hemp] at hup_head)]
      exact hup_head
    rw [List.head?_eq_some_iff] at h0'; obtain ⟨t, ht⟩ := h0'
    change posList[0]'(by omega) = 0; simp [ht]
  have hkseq_step : ∀ d : Fin D, |kseq d.succ - kseq d.castSucc| ≤ 1 := fun d ↦
    (List.isChain_iff_getElem.mp hchain) d.1 (by omega)
  let p := (TrinomialWalk.walkEquivPosSeq D).symm ⟨kseq, hkseq0, hkseq_step⟩
  have hp_mem : p ∈ PosWalksAt D kStar := by
    rw [mem_PosWalksAt]; refine ⟨?_, fun d ↦ ?_⟩
    · rw [← p.posProj_last, TrinomialWalk.walkEquivPosSeq_symm_posProj]
      change posList[D]'(by omega) = kStar
      have hlast : posList.getLast? = some kStar := by
        dsimp [posList]
        rcases eq_or_lt_of_le hksN_le_bN with heq | hlt
        · have hdesc : descSeg = [] := by dsimp [descSeg]; simp [heq]
          rw [hdesc, List.append_nil, hup_last]; congr 1; omega
        · have hne : descSeg ≠ [] := by dsimp [descSeg]; simp [show bN - ksN ≠ 0 by omega]
          rw [List.getLast?_append_of_ne_nil _ hne]
          have hdl : descSeg.getLast? = some ((bN - 1 - (bN - ksN - 1) : ℕ) : ℤ) := by
            dsimp [descSeg]; rw [show bN - ksN = (bN - ksN - 1) + 1 by omega, List.range_succ,
              List.map_append, List.map_singleton, List.getLast?_concat]
            simp
          rw [hdl]; congr 1; omega
      rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
      exact hlast
    · rw [TrinomialWalk.walkEquivPosSeq_symm_posProj]
      have hmem : posList[d.1]'(by omega) ∈ posList := List.getElem_mem _
      dsimp [posList, upSeg, descSeg] at hmem
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_replicate,
        List.mem_map] at hmem
      change 0 ≤ posList[d.1]'(by omega)
      dsimp [posList, upSeg, descSeg]
      rcases hmem with ⟨j, _, _, hj_eq⟩ | ⟨j, _, hj_eq⟩
      · rw [hj_eq]; omega
      · rw [← hj_eq]; omega
  rw [PosCardSet_eq_image_PosWalksAt, Finset.mem_image]; refine ⟨p, hp_mem, ?_⟩
  apply DFunLike.ext; intro k
  rw [cardMap_eq_card_filter (mem_WalksAt.mpr (mem_PosWalksAt.mp hp_mem).1),
    card_filter_fin_eq_count D posList hlen p.posProj
      (fun d ↦ TrinomialWalk.walkEquivPosSeq_symm_posProj _ d) k, hcount]

private lemma sum_Ico_kPlus_eq {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {c : VisitCounts D kStar} (hc : c ∈ PosCardSet D kStar) :
    c (kPlus D kStar) + ∑ j ∈ Finset.Ico 0 (kPlus D kStar), c j = D + 1 := by
  have habs : |kStar| ≤ (D : ℤ) := abs_le.mpr ⟨by omega, hk⟩
  have hkp := zero_le_kPlus habs
  have hadm := posAdmissible_of_mem_PosCardSet hc
  have hsub : ∀ j ∈ cardRange D kStar, j ∉ Finset.Icc 0 (kPlus D kStar) → c j = 0 := by
    intro j hjR hjI; rw [mem_cardRange] at hjR; rw [Finset.mem_Icc] at hjI
    exact hadm.1 j (by omega)
  have hIcc_sub : Finset.Icc 0 (kPlus D kStar) ⊆ cardRange D kStar := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; rw [mem_cardRange]
    exact ⟨(kMinus_le_zero habs).trans hj.1, hj.2⟩
  rw [← hadm.2.1, ← Finset.sum_subset hIcc_sub hsub]
  have hpart : Finset.Icc 0 (kPlus D kStar) =
      insert (kPlus D kStar) (Finset.Ico 0 (kPlus D kStar)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hpart, Finset.sum_insert (by simp)]

/-- `maxPosSeed D kStar` is the unique `cardPrec`-maximum element of `PosCardSet D kStar`. -/
theorem cardPrec_maxPosSeed_of_ne {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {c : VisitCounts D kStar} (hc : c ∈ PosCardSet D kStar) (hne : c ≠ maxPosSeed D kStar) :
    cardPrec c (maxPosSeed D kStar) := by
  have hs := maxPosSeed_mem_PosCardSet h0 hk
  rw [cardPrec_posCardSet_iff hc hs]
  have habs : |kStar| ≤ (D : ℤ) := abs_le.mpr ⟨by omega, hk⟩
  have hkp := zero_le_kPlus habs
  have hseed_kp : 0 < maxPosSeed D kStar (kPlus D kStar) := by
    rw [maxPosSeed_apply h0 hk]; unfold maxPosSeedCount; split_ifs <;> omega
  rcases Nat.eq_zero_or_pos (c (kPlus D kStar)) with hzero | hpos
  · exact ⟨kPlus D kStar, Finset.mem_Icc.mpr ⟨hkp, le_rfl⟩,
      fun j hj hkj ↦ by rw [Finset.mem_Icc] at hj; omega, hzero ▸ hseed_kp⟩
  · have hadm := posAdmissible_of_mem_PosCardSet hc
    obtain ⟨hlow, hmid, _⟩ := posAdmissible_bounds hadm h0
    have hkp_le_b : kPlus D kStar ≤ supportMax c := le_supportMax_of_pos hpos
    have hle_ico : ∀ j ∈ Finset.Ico 0 (kPlus D kStar), maxPosSeed D kStar j ≤ c j := by
      intro j hj; rw [Finset.mem_Ico] at hj; rw [maxPosSeed_apply h0 hk]; unfold maxPosSeedCount
      rcases lt_or_ge j kStar with hjk | hjk
      · simp only [show ¬j < 0 by omega, ↓reduceIte, hjk]; exact hlow j hj.1 hjk
      · simp only [show ¬j < 0 by omega, ↓reduceIte, not_lt.mpr hjk, hj.2]
        exact hmid j hjk (lt_of_lt_of_le hj.2 hkp_le_b)
    have hsum_c := sum_Ico_kPlus_eq h0 hk hc
    have hsum_s := sum_Ico_kPlus_eq h0 hk hs
    have hsum_le := Finset.sum_le_sum hle_ico
    rcases lt_or_ge (c (kPlus D kStar)) (maxPosSeed D kStar (kPlus D kStar)) with hlt | hge
    · exact ⟨kPlus D kStar, Finset.mem_Icc.mpr ⟨hkp, le_rfl⟩,
        fun j hj hkj ↦ by rw [Finset.mem_Icc] at hj; omega, hlt⟩
    · exfalso; have heq_kp : c (kPlus D kStar) = maxPosSeed D kStar (kPlus D kStar) := by omega
      have heq_ico := (Finset.sum_eq_sum_iff_of_le hle_ico).mp (by omega)
      apply hne; rw [VisitCounts.ext_iff_mem_cardRange]; intro j hj; rw [mem_cardRange] at hj
      rcases lt_or_ge j 0 with hj0 | hj0
      · exact (hadm.1 j hj0).trans ((posAdmissible_of_mem_PosCardSet hs).1 j hj0).symm
      · rcases eq_or_lt_of_le hj.2 with rfl | hj_lt
        · exact heq_kp
        · exact (heq_ico j (Finset.mem_Ico.mpr ⟨hj0, hj_lt⟩)).symm

/-! ### Positive Truncation -/

/-- Positive truncation `\mathrm{Tr}(\hat{c}) = (c_0, c_1, \dots, c_{k_+})` suppressing negative
positions. -/
def posTrunc {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : List ℕ :=
  (List.range (kPlus D kStar + 1).toNat).map fun k : ℕ ↦ c (k : ℤ)

/-- Inverse positive truncation restoring `0` on negative positions. -/
def posTruncInv (D : ℕ) (kStar : ℤ) (t : List ℕ) : VisitCounts D kStar :=
  VisitCounts.ofFn fun k ↦ if 0 ≤ k then t.getD k.toNat 0 else 0

/-- Length of `posTrunc c` equals `(kPlus D kStar + 1).toNat`. -/
@[simp]
theorem length_posTrunc {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) :
    (posTrunc c).length = (kPlus D kStar + 1).toNat := by
  simp [posTrunc]

/-- Left inverse property of `posTruncInv` on `PosCardSet D kStar`. -/
theorem posTruncInv_posTrunc {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ PosCardSet D kStar) : posTruncInv D kStar (posTrunc c) = c := by
  have h0ks := zero_le_kStar_le_of_mem_PosCardSet hc
  have hkp := zero_le_kPlus (abs_le.mpr ⟨by omega, h0ks.2⟩)
  have hneg := (mem_PosCardSet_iff_neg_eq_zero.mp hc).2
  rw [VisitCounts.ext_iff_mem_cardRange]; intro k hk; rw [mem_cardRange] at hk
  unfold posTruncInv; rw [VisitCounts.ofFn_apply_of_mem _ (mem_cardRange.mpr hk)]
  split_ifs with hk0
  · rw [List.getD_eq_getElem _ _ (by rw [length_posTrunc]; omega)]
    simp only [posTrunc, List.getElem_map, List.getElem_range]; congr 1; omega
  · exact (hneg k (not_le.mp hk0)).symm

/-- Right inverse property of `posTrunc` on its image. -/
theorem posTrunc_posTruncInv {D : ℕ} {kStar : ℤ} {t : List ℕ}
    (ht : t ∈ (PosCardSet D kStar).image posTrunc) :
    posTrunc (posTruncInv D kStar t) = t := by
  rw [Finset.mem_image] at ht; obtain ⟨c, hc, rfl⟩ := ht; rw [posTruncInv_posTrunc hc]

/-- Bijection between `PosCardSet D kStar` and its truncated image. -/
def posTruncEquiv (D : ℕ) (kStar : ℤ) :
    { c : VisitCounts D kStar // c ∈ PosCardSet D kStar } ≃
      { t : List ℕ // t ∈ (PosCardSet D kStar).image posTrunc } where
  toFun c := ⟨posTrunc c.1, Finset.mem_image_of_mem _ c.2⟩
  invFun t := ⟨posTruncInv D kStar t.1, by
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp t.2
    rw [← hce, posTruncInv_posTrunc hc]; exact hc⟩
  left_inv c := Subtype.ext (posTruncInv_posTrunc c.2)
  right_inv t := Subtype.ext (posTrunc_posTruncInv t.2)

private lemma list_lex_cons_cons {α : Type*} {r : α → α → Prop} (x y : α) (xs ys : List α) :
    List.Lex r (x :: xs) (y :: ys) ↔ r x y ∨ x = y ∧ List.Lex r xs ys :=
  ⟨fun h ↦ by cases h with | rel h => exact Or.inl h | cons h => exact Or.inr ⟨rfl, h⟩,
   fun h ↦ by rcases h with h | ⟨rfl, h⟩; exacts [List.Lex.rel h, List.Lex.cons h]⟩

/-- Lexicographic order of mapped descending lists reduces to the greatest differing coordinate. -/
theorem list_lex_map_iff_of_gt {l : List ℤ} (hl : List.Pairwise (· > ·) l) (f g : ℤ → ℕ) :
    List.Lex (· < ·) (l.map f) (l.map g) ↔
      ∃ k ∈ l, (∀ j ∈ l, k < j → f j = g j) ∧ f k < g k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hl; rw [List.map_cons, List.map_cons, list_lex_cons_cons, ih hl.2]
    refine ⟨?_, fun ⟨k, hk, hall, hlt⟩ ↦ (List.mem_cons.mp hk).elim (fun h ↦ Or.inl (h ▸ hlt))
      fun hk' ↦ Or.inr ⟨hall a List.mem_cons_self (hl.1 k hk'), k, hk',
        fun j hj hkj ↦ hall j (List.mem_cons_of_mem a hj) hkj, hlt⟩⟩
    rintro (hlt | ⟨heq, k, hk, hall, hlt⟩)
    · exact ⟨a, List.mem_cons_self, fun j hj h ↦ (List.mem_cons.mp hj).elim
        (fun e ↦ absurd (e ▸ h) (lt_irrefl _))
        (fun hj' ↦ absurd h (not_lt_of_gt (hl.1 j hj'))), hlt⟩
    · exact ⟨k, List.mem_cons_of_mem a hk, fun j hj hkj ↦ (List.mem_cons.mp hj).elim
        (fun e ↦ e ▸ heq) (fun hj' ↦ hall j hj' hkj), hlt⟩

/-- `posTrunc` preserves the strict cardinality order `cardPrec` on `PosCardSet D kStar`. -/
theorem cardPrec_iff_posTrunc_reverse {D : ℕ} {kStar : ℤ} {c₁ c₂ : VisitCounts D kStar}
    (hc₁ : c₁ ∈ PosCardSet D kStar) (hc₂ : c₂ ∈ PosCardSet D kStar) :
    cardPrec c₁ c₂ ↔ List.Lex (· < ·) (posTrunc c₁).reverse (posTrunc c₂).reverse := by
  have h0ks := zero_le_kStar_le_of_mem_PosCardSet hc₁
  have hkp := zero_le_kPlus (abs_le.mpr ⟨by omega, h0ks.2⟩)
  let n := (kPlus D kStar + 1).toNat
  let l : List ℤ := (List.range n).reverse.map (Nat.cast : ℕ → ℤ)
  have hpw : List.Pairwise (· > ·) l := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    dsimp [l] at hi hj ⊢; rw [List.length_map, List.length_reverse, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]; omega
  have hmap : ∀ c : VisitCounts D kStar, (posTrunc c).reverse = l.map c := fun c ↦ by
    simp [posTrunc, l, n, ← List.map_reverse, List.map_map, Function.comp_def]
  have hmem : ∀ k : ℤ, k ∈ l ↔ k ∈ Finset.Icc 0 (kPlus D kStar) := fun k ↦ by
    simp only [l, List.mem_map, List.mem_reverse, List.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ by omega, fun ⟨hk0, hkp'⟩ ↦ ⟨k.toNat, by omega, by omega⟩⟩
  rw [hmap c₁, hmap c₂, list_lex_map_iff_of_gt hpw, cardPrec_posCardSet_iff hc₁ hc₂]
  simp only [hmem]

end Papers.arxiv_2510_02727

end
