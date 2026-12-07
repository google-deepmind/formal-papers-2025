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
public import Papers.arxiv_2510_02727.PositiveSeed
public import Papers.arxiv_2510_02727.MassLayers

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Reflection Symmetry, First Mixed Endpoint, and Support Admissibility

Formalizes reflection symmetry, the `kStar = D - 2` case, and mixed support admissibility from
`arXiv:2510.02727v2`:

- Reflection symmetry: `walksAtEquivReflect`, `NonposWalksAt`,
  `posWalksAtEquivNonpos`, `cardReflect`, `cardEquivReflect`, `card_WalksAt_neg`,
  `card_cardSet_neg`.
- First mixed endpoint: `card_PosCardSet_eq_sub_two`, `card_MixedCardSet_eq_sub_two`,
  `card_cardSet_eq_sub_two`.
- Mixed lower bound and support admissibility: `minVisitZero`,
  `SupportAdmissible`, `mem_cardSet_iff_supportAdmissible_and_support`,
  `c_zero_ge_of_mem_MixedCardSet`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Shared Arithmetic, Walk, List, and Interval Helpers -/

/-- Upper bound `2 * kMinus D kStar ≤ kStar - D + 1`. -/
theorem two_mul_kMinus_le_succ (D : ℕ) (kStar : ℤ) :
    2 * kMinus D kStar ≤ kStar - (D : ℤ) + 1 := by
  have hnot : ¬kMinus D kStar ≤ kMinus D kStar - 1 := by omega
  rw [kMinus_le_iff] at hnot; omega

/-- Upper bound `D + kStar ≤ 2 * kPlus D kStar + 1`. -/
theorem le_two_mul_kPlus_add_one (D : ℕ) (kStar : ℤ) :
    (D : ℤ) + kStar ≤ 2 * kPlus D kStar + 1 := by
  have hnot : ¬kPlus D kStar + 1 ≤ kPlus D kStar := by omega
  rw [le_kPlus_iff] at hnot; omega

private lemma exists_posProj_eq_between {D : ℕ} (p : TrinomialWalk D) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ D) {k : ℤ}
    (hk : (p.posProj ⟨a, by omega⟩ ≤ k ∧ k ≤ p.posProj ⟨b, by omega⟩) ∨
      (p.posProj ⟨b, by omega⟩ ≤ k ∧ k ≤ p.posProj ⟨a, by omega⟩)) :
    ∃ d : Fin (D + 1), a ≤ d.1 ∧ d.1 ≤ b ∧ p.posProj d = k := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact ⟨⟨0, by omega⟩, le_rfl, le_rfl, by omega⟩
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨⟨b + 1, by omega⟩, le_rfl, le_rfl, by omega⟩
    · have hstep := p.posProj_step_abs_le ⟨b, by omega⟩; rw [abs_le] at hstep
      have h1 : -1 ≤ p.posProj ⟨b + 1, by omega⟩ - p.posProj ⟨b, by omega⟩ := hstep.1
      have h2 : p.posProj ⟨b + 1, by omega⟩ - p.posProj ⟨b, by omega⟩ ≤ 1 := hstep.2
      by_cases hmid : (p.posProj ⟨a, by omega⟩ ≤ k ∧ k ≤ p.posProj ⟨b, by omega⟩) ∨
          (p.posProj ⟨b, by omega⟩ ≤ k ∧ k ≤ p.posProj ⟨a, by omega⟩)
      · obtain ⟨d, hda, hdb, hd⟩ := ih (by omega) (by omega) hmid
        exact ⟨d, hda, Nat.le_succ_of_le hdb, hd⟩
      · exact ⟨⟨b + 1, by omega⟩, hab, le_rfl, by omega⟩

private lemma cardMap_eq_count_list {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) (l : List ℤ) (hl : l.length = D + 1)
    (hf : ∀ d : Fin (D + 1), p.posProj d = l[d.1]'(by omega)) (k : ℤ) :
    cardMap D kStar p k = l.count k := by
  have hlen : ∀ (xs : List ℤ) (x : ℤ),
      (Finset.univ.filter fun d : Fin xs.length ↦ xs[d.1] = x).card = xs.count x := by
    intro xs x; induction xs with
    | nil => simp
    | cons a t ih =>
      rw [Finset.card_filter]
      change (∑ d : Fin (t.length + 1), if (a :: t)[d.1] = x then 1 else 0) = (a :: t).count x
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        ← Finset.card_filter, ih, List.count_cons, beq_iff_eq]
      by_cases h : a = x <;> simp [h, add_comm]
  have hcard : (Finset.univ.filter fun d : Fin (D + 1) ↦ p.posProj d = k).card = l.count k := by
    rw [← hlen l k]
    refine Finset.card_bij (fun d _ ↦ ⟨d.1, by omega⟩)
      (fun d hd ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; rwa [← hf d])
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rw [hf, hj], Fin.ext rfl⟩)
  rw [cardMap_apply_of_mem hp, visitCount_def, hcard]

private lemma supportMin_eq_of_pos_of_lt {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    {a : ℤ} (hpos : 0 < c a) (hzero : ∀ k, k < a → c k = 0) : supportMin c = a := by
  refine le_antisymm (supportMin_le_of_pos hpos) ?_
  have hmin := apply_supportMin_pos ⟨a, mem_supportSet.mpr hpos⟩
  by_contra hlt; push Not at hlt; have hz := hzero (supportMin c) hlt; omega

/-- Cardinality of `(lo, hi]` inside `[a, b]` as an indicator sum. -/
theorem sum_Icc_ite_lt_le {a b lo hi : ℤ} (hlo : a ≤ lo) (hhi : hi ≤ b) (hle : lo ≤ hi) :
    ∑ k ∈ Finset.Icc a b, (if lo < k ∧ k ≤ hi then (1 : ℕ) else 0) = (hi - lo).toNat := by
  have hf : (Finset.Icc a b).filter (fun k ↦ lo < k ∧ k ≤ hi) = Finset.Icc (lo + 1) hi := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hf, Int.card_Icc,
    smul_eq_mul, mul_one]; omega

/-- Cardinality of `[lo, hi)` inside `[a, b]` as an indicator sum. -/
theorem sum_Icc_ite_le_lt {a b lo hi : ℤ} (hlo : a ≤ lo) (hhi : hi ≤ b) (hle : lo ≤ hi) :
    ∑ k ∈ Finset.Icc a b, (if lo ≤ k ∧ k < hi then (1 : ℕ) else 0) = (hi - lo).toNat := by
  have hf : (Finset.Icc a b).filter (fun k ↦ lo ≤ k ∧ k < hi) = Finset.Icc lo (hi - 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hf, Int.card_Icc,
    smul_eq_mul, mul_one]; omega

/-- Index-shift identity for integer interval sums. -/
theorem sum_Icc_shift (a b m : ℤ) (f : ℤ → ℕ) :
    ∑ k ∈ Finset.Icc a b, f (k + m) = ∑ j ∈ Finset.Icc (a + m) (b + m), f j :=
  Finset.sum_bij (fun k _ ↦ k + m)
    (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - m, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-! ### Reflection Symmetry -/

/-- Position reflection $k \mapsto -k$ gives a bijection between depth-`D` walks ending at `kStar`
and depth-`D` walks ending at `-kStar`. -/
def walksAtEquivReflect (D : ℕ) (kStar : ℤ) :
    { p : TrinomialWalk D // p ∈ WalksAt D kStar } ≃
      { p : TrinomialWalk D // p ∈ WalksAt D (-kStar) } where
  toFun p := ⟨p.1.reflect, by rw [mem_WalksAt, TrinomialWalk.endPos_reflect, mem_WalksAt.mp p.2]⟩
  invFun q :=
    ⟨q.1.reflect, by rw [mem_WalksAt, TrinomialWalk.endPos_reflect, mem_WalksAt.mp q.2, neg_neg]⟩
  left_inv p := Subtype.ext p.1.reflect_reflect
  right_inv q := Subtype.ext q.1.reflect_reflect

@[simp]
theorem walksAtEquivReflect_apply (D : ℕ) (kStar : ℤ)
    (p : { p : TrinomialWalk D // p ∈ WalksAt D kStar }) :
    (walksAtEquivReflect D kStar p).1 = p.1.reflect := rfl

@[simp]
theorem walksAtEquivReflect_symm_apply (D : ℕ) (kStar : ℤ)
    (q : { p : TrinomialWalk D // p ∈ WalksAt D (-kStar) }) :
    ((walksAtEquivReflect D kStar).symm q).1 = q.1.reflect := rfl

/-- Set of nonpositive depth-`D` walks ending at `kStar`. -/
noncomputable def NonposWalksAt (D : ℕ) (kStar : ℤ) : Finset (TrinomialWalk D) :=
  (WalksAt D kStar).filter fun p ↦ ∀ d : Fin (D + 1), p.posProj d ≤ 0

@[simp]
theorem mem_NonposWalksAt {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D} :
    p ∈ NonposWalksAt D kStar ↔ p.endPos = kStar ∧ ∀ d : Fin (D + 1), p.posProj d ≤ 0 := by
  simp [NonposWalksAt]

/-- Reflection restricts to a bijection from `PosWalksAt D kStar` onto `NonposWalksAt D
(-kStar)`. -/
def posWalksAtEquivNonpos (D : ℕ) (kStar : ℤ) :
    { p : TrinomialWalk D // p ∈ PosWalksAt D kStar } ≃
      { p : TrinomialWalk D // p ∈ NonposWalksAt D (-kStar) } where
  toFun p := ⟨p.1.reflect, mem_NonposWalksAt.mpr
    ⟨by rw [TrinomialWalk.endPos_reflect, (mem_PosWalksAt.mp p.2).1], fun d ↦ by
      rw [TrinomialWalk.posProj_reflect]; exact neg_nonpos.mpr ((mem_PosWalksAt.mp p.2).2 d)⟩⟩
  invFun q := ⟨q.1.reflect, mem_PosWalksAt.mpr
    ⟨by rw [TrinomialWalk.endPos_reflect, (mem_NonposWalksAt.mp q.2).1, neg_neg], fun d ↦ by
      rw [TrinomialWalk.posProj_reflect]; exact neg_nonneg.mpr ((mem_NonposWalksAt.mp q.2).2 d)⟩⟩
  left_inv p := Subtype.ext p.1.reflect_reflect
  right_inv q := Subtype.ext q.1.reflect_reflect

@[simp]
theorem posWalksAtEquivNonpos_apply (D : ℕ) (kStar : ℤ)
    (p : { p : TrinomialWalk D // p ∈ PosWalksAt D kStar }) :
    (posWalksAtEquivNonpos D kStar p).1 = p.1.reflect := rfl

/-- Coordinate reflection $(c_k)_{k=k_-}^{k_+} \mapsto (c_{-k})_{k=-k_+}^{-k_-}$ on visit-count
vectors. -/
def cardReflect {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : VisitCounts D (-kStar) :=
  VisitCounts.ofFn fun k ↦ c (-k)

@[simp]
theorem cardReflect_apply {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (k : ℤ) :
    cardReflect c k = c (-k) := by
  dsimp only [cardReflect]; rw [VisitCounts.ofFn_apply]; split_ifs with hmem
  · rfl
  · rw [mem_cardRange, kMinus_eq_neg_kPlus_neg, kPlus_eq_neg_kMinus_neg] at hmem
    exact (c.apply_eq_zero_of_not_mem (fun hk ↦ hmem (by
      rw [mem_cardRange] at hk; exact ⟨by omega, by omega⟩))).symm

theorem cardReflect_reflect {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) (k : ℤ) :
    cardReflect (cardReflect c) k = c k := by
  simp

/-- `cardReflect` commutes with `cardMap` and walk reflection on `WalksAt D kStar`. -/
theorem cardReflect_cardMap {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ WalksAt D kStar) :
    cardReflect (cardMap D kStar p) = cardMap D (-kStar) p.reflect := by
  apply VisitCounts.ext; ext k
  rw [VisitCounts.count_eq_apply, VisitCounts.count_eq_apply,
    cardReflect_apply, ← cardMap_reflect hp (-k), neg_neg]

/-- Induced reflection bijection between `cardSet D kStar` and `cardSet D (-kStar)`. -/
def cardEquivReflect (D : ℕ) (kStar : ℤ) :
    { c : VisitCounts D kStar // c ∈ cardSet D kStar } ≃
      { c' : VisitCounts D (-kStar) // c' ∈ cardSet D (-kStar) } where
  toFun c := ⟨cardReflect c.1, by
    obtain ⟨p, hp, hpc⟩ := mem_cardSet.mp c.2
    rw [← hpc, cardReflect_cardMap hp]
    exact cardMap_mem_cardSet (walksAtEquivReflect D kStar ⟨p, hp⟩).2⟩
  invFun c' := ⟨VisitCounts.ofFn fun k ↦ c'.1 (-k), by
    obtain ⟨p', hp', hpc'⟩ := mem_cardSet.mp c'.2
    have hp : p'.reflect ∈ WalksAt D kStar := ((walksAtEquivReflect D kStar).symm ⟨p', hp'⟩).2
    refine mem_cardSet.mpr ⟨p'.reflect, hp, VisitCounts.ext_iff_mem_cardRange.mpr fun k hkR ↦ ?_⟩
    rw [VisitCounts.ofFn_apply_of_mem _ hkR, ← hpc', cardMap_apply_of_mem hp,
      cardMap_apply_of_mem hp']
    simpa [neg_neg] using visitCount_reflect (-k) p'⟩
  left_inv c := Subtype.ext (VisitCounts.ext_iff_mem_cardRange.mpr fun k hkR ↦ by
    rw [VisitCounts.ofFn_apply_of_mem _ hkR, cardReflect_apply, neg_neg])
  right_inv c' := Subtype.ext (VisitCounts.ext_iff_mem_cardRange.mpr fun k hkR ↦ by
    have hk' : -k ∈ cardRange D kStar := by
      rw [mem_cardRange] at hkR ⊢
      rw [kMinus_eq_neg_kPlus_neg, kPlus_eq_neg_kMinus_neg] at hkR; omega
    rw [cardReflect_apply, VisitCounts.ofFn_apply_of_mem _ hk', neg_neg])

@[simp]
theorem cardEquivReflect_apply (D : ℕ) (kStar : ℤ)
    (c : { c : VisitCounts D kStar // c ∈ cardSet D kStar }) :
    (cardEquivReflect D kStar c).1 = cardReflect c.1 := rfl

/-- Raw path counts are symmetric under endpoint negation. -/
theorem card_WalksAt_neg (D : ℕ) (kStar : ℤ) :
    (WalksAt D (-kStar)).card = (WalksAt D kStar).card := by
  rw [← Fintype.card_coe (WalksAt D (-kStar)), ← Fintype.card_coe (WalksAt D kStar)]
  exact (Fintype.card_congr (walksAtEquivReflect D kStar)).symm

/-- Admissible cardinality-tuple counts are symmetric under endpoint negation. -/
theorem card_cardSet_neg (D : ℕ) (kStar : ℤ) :
    (cardSet D (-kStar)).card = (cardSet D kStar).card := by
  rw [← Fintype.card_coe (cardSet D (-kStar)), ← Fintype.card_coe (cardSet D kStar)]
  exact (Fintype.card_congr (cardEquivReflect D kStar)).symm

/-! ### First Mixed Endpoint `kStar = D - 2` -/

private def mixedCaseThreeWalk (D : ℕ) : TrinomialWalk D :=
  (TrinomialWalk.walkEquivPosSeq D).symm
    ⟨fun d ↦ if d.1 = 0 then 0 else (d.1 : ℤ) - 2, by simp, fun d ↦ by
      dsimp only; rw [abs_le]
      by_cases hd0 : d.1 = 0 <;> simp [hd0]⟩

/-- Positive cardinality-tuple count at `kStar = D - 2` for `2 ≤ D`:
`|\mathcal{C}^+_{D, D - 2}| = 1 + \binom{D}{2}`. -/
theorem card_PosCardSet_eq_sub_two {D : ℕ} (hD : 2 ≤ D) :
    (PosCardSet D ((D : ℤ) - 2)).card = 1 + D.choose 2 := by
  rw [card_PosCardSet_eq_layers (by omega) (by omega)]
  have hsub : D - ((D : ℤ) - 2).toNat = 2 := by omega
  have hkp : kPlus D ((D : ℤ) - 2) = (D : ℤ) - 1 := by
    have h1 := two_mul_kPlus_le D ((D : ℤ) - 2)
    have h2 := le_two_mul_kPlus_add_one D ((D : ℤ) - 2); omega
  have hb1 : betaTerm D ((D : ℤ) - 2) = 1 :=
    betaTerm_eq_one_iff.mpr (by rw [show (D : ℤ) + ((D : ℤ) - 2) = 2 * ((D : ℤ) - 1) by ring]; simp)
  have hav1 : availSlots D ((D : ℤ) - 2) 1 = D - 1 := by
    have h := availSlots_eq_uniform_delta (D := D) (kStar := (D : ℤ) - 2) (by omega)
      (by decide : 1 ≤ 1) (by omega)
    rw [hkp, hb1, deltaEven_def] at h; norm_num at h; omega
  have hav2 : availSlots D ((D : ℤ) - 2) 2 = D - 2 := by
    have h := availSlots_eq_uniform_delta (D := D) (kStar := (D : ℤ) - 2) (by omega)
      (by decide : 1 ≤ 2) (by omega)
    rw [hkp, hb1, deltaEven_def] at h; norm_num at h; omega
  rw [hsub, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hav1, hav2]
  simp only [binomZ_def]
  rcases eq_or_lt_of_le hD with rfl | hD3
  · decide
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
      show ((1 : ℕ) + ((D - 1 : ℕ) : ℤ) - 1).toNat = D - 1 by omega,
      show (((D - 1 : ℕ) : ℤ) - 1).toNat = D - 2 by omega,
      show ((2 : ℕ) + ((D - 2 : ℕ) : ℤ) - 1).toNat = D - 1 by omega,
      show (((D - 2 : ℕ) : ℤ) - 1).toNat = D - 3 by omega,
      show (D - 1).choose (D - 2) = (D - 1).choose 1 by
        rw [← Nat.choose_symm (by omega : D - 2 ≤ D - 1), show D - 1 - (D - 2) = 1 by omega],
      show (D - 1).choose (D - 3) = (D - 1).choose 2 by
        rw [← Nat.choose_symm (by omega : D - 3 ≤ D - 1), show D - 1 - (D - 3) = 2 by omega],
      ← Nat.choose_succ_succ (D - 1) 1,
      show (D - 1).succ.choose (Nat.succ 1) = D.choose 2 by
        rw [show (D - 1).succ = D by omega]]

/-- Unique mixed cardinality-tuple count at `kStar = D - 2` for `2 ≤ D`:
`|\mathcal{C}^-_{D, D - 2}| = 1`. -/
theorem card_MixedCardSet_eq_sub_two {D : ℕ} (hD : 2 ≤ D) :
    (MixedCardSet D ((D : ℤ) - 2)).card = 1 := by
  let p₀ := mixedCaseThreeWalk D
  have hp₀ : p₀ ∈ WalksAt D ((D : ℤ) - 2) := by
    rw [mem_WalksAt, ← p₀.posProj_last]
    simp only [p₀, mixedCaseThreeWalk, TrinomialWalk.walkEquivPosSeq_symm_posProj, Fin.val_last]
    rw [ite_eq_right (by omega)]
  have hkm : kMinus D ((D : ℤ) - 2) = -1 := by
    have h1 := two_mul_kMinus_ge D ((D : ℤ) - 2)
    have h2 := two_mul_kMinus_le_succ D ((D : ℤ) - 2); omega
  have hc₀_mem : cardMap D ((D : ℤ) - 2) p₀ ∈ MixedCardSet D ((D : ℤ) - 2) := by
    rw [mem_MixedCardSet_iff]
    refine ⟨cardMap_mem_cardSet hp₀, -1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
    rw [cardMap_apply_of_mem hp₀, visitCount_pos_iff]
    exact ⟨⟨1, by omega⟩, by simp [p₀, mixedCaseThreeWalk]⟩
  have huniq : MixedCardSet D ((D : ℤ) - 2) = {cardMap D ((D : ℤ) - 2) p₀} := by
    ext c; rw [Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, fun h ↦ h ▸ hc₀_mem⟩
    obtain ⟨hc_set, k, hkI, hck⟩ := mem_MixedCardSet_iff.mp hc
    rw [Finset.mem_Icc, hkm] at hkI; obtain rfl : k = -1 := by omega
    obtain ⟨p, hp, rfl⟩ := mem_cardSet.mp hc_set
    rw [cardMap_apply_of_mem hp, visitCount_pos_iff] at hck; obtain ⟨d₀, hd₀⟩ := hck
    have hd₀_ne : d₀.1 ≠ 0 := fun hz ↦ by
      have h' : d₀ = 0 := Fin.ext hz; rw [h', p.posProj_zero] at hd₀; omega
    have h0d := p.abs_posProj_le d₀; rw [hd₀, abs_le] at h0d
    have hrem0 := abs_endPos_sub_posProj_le p d₀
    rw [mem_WalksAt.mp hp, hd₀, abs_le] at hrem0
    have hd_le : d₀.1 ≤ 1 := by omega
    have hd1 : d₀.1 = 1 := by omega
    have hp_one : p.posProj ⟨1, by omega⟩ = -1 := by
      have heq : (⟨1, by omega⟩ : Fin (D + 1)) = d₀ := Fin.ext hd1.symm; rw [heq, hd₀]
    have hp_eq : p = p₀ := by
      apply TrinomialWalk.posProj_injective; ext d
      simp only [p₀, mixedCaseThreeWalk, TrinomialWalk.walkEquivPosSeq_symm_posProj]
      split_ifs with hd
      · have heq : d = 0 := Fin.ext hd; rw [heq, p.posProj_zero]
      · have hrem := abs_endPos_sub_posProj_le p d; rw [mem_WalksAt.mp hp, abs_le] at hrem
        have h1d := abs_posProj_sub_posProj_le p ⟨1, by omega⟩ d
        rw [hp_one, abs_le] at h1d; dsimp only at h1d
        have hd_ge1 : 1 ≤ d.1 := Nat.pos_of_ne_zero hd
        rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (d.1 : ℤ) - (1 : ℕ))] at h1d; omega
    rw [hp_eq]
  rw [huniq, Finset.card_singleton]

/-- Total cardinality-tuple count at `kStar = D - 2` for `2 ≤ D`:
`|\mathcal{C}_{D, D - 2}| = \binom{D}{2} + 2`. -/
theorem card_cardSet_eq_sub_two {D : ℕ} (hD : 2 ≤ D) :
    (cardSet D ((D : ℤ) - 2)).card = D.choose 2 + 2 := by
  rw [← PosCardSet_union_MixedCardSet D ((D : ℤ) - 2),
    Finset.card_union_of_disjoint (disjoint_PosCardSet_MixedCardSet D ((D : ℤ) - 2)),
    card_PosCardSet_eq_sub_two hD, card_MixedCardSet_eq_sub_two hD]; omega

/-! ### Mixed Lower Bound and Support Admissibility -/

/-- Minimum visit count at position `0` for a mixed tuple ending at `kStar` with maximum position
`b`. -/
def minVisitZero (kStar b : ℤ) : ℤ :=
  if 0 < kStar then 2 else if b = 0 then 2 else 3

/-- Admissibility conditions with prescribed support endpoints `[a, b]`. -/
def SupportAdmissible (D : ℕ) (kStar a b : ℤ) (c : VisitCounts D kStar) : Prop :=
  (∀ k ∈ cardRange D kStar, ¬(a ≤ k ∧ k ≤ b) → c k = 0) ∧
    (∑ k ∈ cardRange D kStar, c k = D + 1) ∧
    ∀ k, a ≤ k → k ≤ b →
      1 + (if a < k ∧ k ≤ 0 then 1 else 0) + (if kStar ≤ k ∧ k < b then 1 else 0) ≤ c k

private lemma card_pair_le_visitCount {D : ℕ} {p : TrinomialWalk D} {k : ℤ} {d₁ d₂ : Fin (D + 1)}
    (hne : d₁ ≠ d₂) (h₁ : p.posProj d₁ = k) (h₂ : p.posProj d₂ = k) : 2 ≤ visitCount k p := by
  rw [visitCount_def, ← Finset.card_pair hne]
  exact Finset.card_le_card fun d hd ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hd ⊢; rcases hd with rfl | rfl <;> assumption

private lemma card_triple_le_visitCount {D : ℕ} {p : TrinomialWalk D} {k : ℤ}
    {d₁ d₂ d₃ : Fin (D + 1)} (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃) (h23 : d₂ ≠ d₃)
    (h₁ : p.posProj d₁ = k) (h₂ : p.posProj d₂ = k) (h₃ : p.posProj d₃ = k) :
    3 ≤ visitCount k p := by
  rw [visitCount_def]
  have hcard := Finset.card_le_card (s := ({d₁, d₂, d₃} : Finset (Fin (D + 1))))
    (t := Finset.univ.filter fun d : Fin (D + 1) ↦ p.posProj d = k) (fun d hd ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hd ⊢; rcases hd with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hcard

private lemma supportAdmissible_necessity {D : ℕ} {kStar a b : ℤ}
    (h0 : 0 ≤ kStar) (hkb : kStar ≤ b) {c : VisitCounts D kStar}
    (hc : c ∈ cardSet D kStar) (hmin : supportMin c = a) (hmax : supportMax c = b) :
    SupportAdmissible D kStar a b c := by
  refine ⟨fun k _ hk ↦ ?_, sum_eq_succ_of_mem_cardSet hc, fun k hak hkb' ↦ ?_⟩
  · rcases lt_or_ge k a with hlt | hge
    · exact apply_eq_zero_of_lt_supportMin (hmin ▸ hlt)
    · exact apply_eq_zero_of_supportMax_lt (hmax ▸ by omega)
  · obtain ⟨p, hp, rfl⟩ := mem_cardSet.mp hc
    rw [cardMap_apply_of_mem hp]
    have hs := support_nonempty_of_mem_cardSet (cardMap_mem_cardSet hp)
    have hca := hmin ▸ apply_supportMin_pos hs
    have hcb := hmax ▸ apply_supportMax_pos hs
    rw [cardMap_apply_of_mem hp, visitCount_pos_iff] at hca hcb
    obtain ⟨da, hda⟩ := hca; obtain ⟨db, hdb⟩ := hcb
    have hlast : p.posProj ⟨D, Nat.lt_succ_self D⟩ = kStar := by
      rw [show (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) = Fin.last D from Fin.ext rfl,
        p.posProj_last, mem_WalksAt.mp hp]
    have hzero : p.posProj ⟨0, Nat.succ_pos D⟩ = 0 := p.posProj_zero
    have hda_pos : p.posProj ⟨da.1, da.2⟩ = a := by simpa using hda
    have hdb_pos : p.posProj ⟨db.1, db.2⟩ = b := by simpa using hdb
    by_cases hneg : a < k ∧ k ≤ 0 <;> by_cases hpos : kStar ≤ k ∧ k < b
    · obtain rfl : k = 0 := by omega
      obtain rfl : kStar = 0 := by omega
      have hda0 : 0 < da.1 := Nat.pos_of_ne_zero fun h ↦ by
        have h' : (⟨0, Nat.succ_pos D⟩ : Fin (D + 1)) = da := Fin.ext h.symm
        rw [h', hda] at hzero; omega
      have hdb0 : 0 < db.1 := Nat.pos_of_ne_zero fun h ↦ by
        have h' : (⟨0, Nat.succ_pos D⟩ : Fin (D + 1)) = db := Fin.ext h.symm
        rw [h', hdb] at hzero; omega
      have hdaD : da.1 < D := lt_of_le_of_ne (Nat.lt_succ_iff.mp da.2) fun h ↦ by
        have h' : (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) = da := Fin.ext h.symm
        rw [h', hda] at hlast; omega
      have hdbD : db.1 < D := lt_of_le_of_ne (Nat.lt_succ_iff.mp db.2) fun h ↦ by
        have h' : (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)) = db := Fin.ext h.symm
        rw [h', hdb] at hlast; omega
      have hex : ∃ dm : Fin (D + 1), 0 < dm.1 ∧ dm.1 < D ∧ p.posProj dm = 0 := by
        rcases le_total da.1 db.1 with hab | hba
        · obtain ⟨dm, _, _, hm⟩ := exists_posProj_eq_between p hab (Nat.lt_succ_iff.mp db.2)
            (Or.inl ⟨hda_pos ▸ hneg.1.le, hdb_pos ▸ hpos.2.le⟩)
          exact ⟨dm, by omega, by omega, hm⟩
        · obtain ⟨dm, _, _, hm⟩ := exists_posProj_eq_between p hba (Nat.lt_succ_iff.mp da.2)
            (Or.inr ⟨hda_pos ▸ hneg.1.le, hdb_pos ▸ hpos.2.le⟩)
          exact ⟨dm, by omega, by omega, hm⟩
      obtain ⟨dm, h0m, hmD, hm⟩ := hex
      simpa [hneg, hpos] using card_triple_le_visitCount
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hzero hm hlast
    · obtain ⟨d₁, _, hd₁a, hd₁⟩ := exists_posProj_eq_between p (Nat.zero_le da.1)
        (Nat.lt_succ_iff.mp da.2) (Or.inr ⟨hda_pos ▸ hneg.1.le, hzero ▸ hneg.2⟩)
      obtain ⟨d₂, hda₂, _, hd₂⟩ := exists_posProj_eq_between p (Nat.lt_succ_iff.mp da.2)
        le_rfl (Or.inl ⟨hda_pos ▸ hneg.1.le, hlast ▸ hneg.2.trans h0⟩)
      have hne : d₁ ≠ d₂ := fun heq ↦ by
        have hv := congrArg Fin.val heq
        have h1 : d₁.1 ≠ da.1 := fun h ↦ by
          have h' : d₁ = da := Fin.ext h; rw [h', hda] at hd₁; omega
        have h2 : da.1 ≠ d₂.1 := fun h ↦ by
          have h' : da = d₂ := Fin.ext h; rw [← h', hda] at hd₂; omega
        omega
      simpa [hneg, hpos] using card_pair_le_visitCount hne hd₁ hd₂
    · obtain ⟨d₁, _, hd₁b, hd₁⟩ := exists_posProj_eq_between p (Nat.zero_le db.1)
        (Nat.lt_succ_iff.mp db.2) (Or.inl ⟨hzero ▸ h0.trans hpos.1, hdb_pos ▸ hpos.2.le⟩)
      obtain ⟨d₂, hdb₂, _, hd₂⟩ := exists_posProj_eq_between p (Nat.lt_succ_iff.mp db.2)
        le_rfl (Or.inr ⟨hlast ▸ hpos.1, hdb_pos ▸ hpos.2.le⟩)
      have hne : d₁ ≠ d₂ := fun heq ↦ by
        have hv := congrArg Fin.val heq
        have h1 : d₁.1 ≠ db.1 := fun h ↦ by
          have h' : d₁ = db := Fin.ext h; rw [h', hdb] at hd₁; omega
        have h2 : db.1 ≠ d₂.1 := fun h ↦ by
          have h' : db = d₂ := Fin.ext h; rw [← h', hdb] at hd₂; omega
        omega
      simpa [hneg, hpos] using card_pair_le_visitCount hne hd₁ hd₂
    · have hex : ∃ d : Fin (D + 1), p.posProj d = k := by
        rcases le_or_gt k 0 with hk0 | hk0
        · obtain ⟨d, _, _, hd⟩ := exists_posProj_eq_between p (Nat.zero_le da.1)
            (Nat.lt_succ_iff.mp da.2) (Or.inr ⟨hda_pos ▸ hak, hzero ▸ hk0⟩)
          exact ⟨d, hd⟩
        · obtain ⟨d, _, _, hd⟩ := exists_posProj_eq_between p (Nat.zero_le db.1)
            (Nat.lt_succ_iff.mp db.2) (Or.inl ⟨hzero ▸ hk0.le, hdb_pos ▸ hkb'⟩)
          exact ⟨d, hd⟩
      obtain ⟨d, hd⟩ := hex
      have h1 : 1 ≤ visitCount k p := visitCount_pos_iff.mpr ⟨d, hd⟩
      simpa [hneg, hpos] using h1

private lemma count_map_sub (b : ℤ) (n : ℕ) (k : ℤ) :
    ((List.range n).map fun j : ℕ ↦ b - (j : ℤ)).count k =
      if b - (n : ℤ) < k ∧ k ≤ b then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append, ih,
      List.count_singleton]
    simp only [beq_iff_eq]; split_ifs <;> omega

private lemma count_upSeg_int (a : ℤ) (m : ℕ → ℕ) (n : ℕ) (k : ℤ) :
    ((List.range n).flatMap fun j : ℕ ↦ List.replicate (m j) (a + (j : ℤ))).count k =
      if a ≤ k ∧ k < a + (n : ℤ) then m (k - a).toNat else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append, ih,
      List.count_replicate]
    by_cases hkn : k = a + (n : ℤ)
    · rw [hkn, beq_self_eq_true, ite_eq_left rfl, show (a + (n : ℤ) - a).toNat = n by omega,
        ite_eq_right (by omega), zero_add, ite_eq_left (by omega)]
    · simp only [beq_iff_eq]; split_ifs <;> omega

private lemma length_upSeg_int (a : ℤ) (m : ℕ → ℕ) (n : ℕ) :
    ((List.range n).flatMap fun j ↦ List.replicate (m j) (a + (j : ℤ))).length =
      ∑ j ∈ Finset.range n, m j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      List.length_replicate, Finset.sum_range_succ, ih]

private lemma head?_upSeg_int (a : ℤ) (m : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hm : ∀ j < n, 1 ≤ m j) :
    ((List.range n).flatMap fun j ↦ List.replicate (m j) (a + (j : ℤ))).head? = some a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · rw [List.range_one, List.flatMap_singleton, List.head?_replicate]
      simp [show m 0 ≠ 0 by have := hm 0 (by omega); omega]
    · have hih := ih (by omega) (fun j hj ↦ hm j (by omega))
      rw [List.range_succ, List.flatMap_append,
        List.head?_append_of_ne_nil _ (fun hemp ↦ by simp [hemp] at hih)]
      exact hih

private lemma getLast?_upSeg_int (a : ℤ) (m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hm : 1 ≤ m (n - 1)) :
    ((List.range n).flatMap fun j ↦ List.replicate (m j) (a + (j : ℤ))).getLast? =
      some (a + ((n - 1 : ℕ) : ℤ)) := by
  rw [show n = (n - 1) + 1 by omega, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hne : List.replicate (m (n - 1)) (a + ((n - 1 : ℕ) : ℤ)) ≠ [] := by
    simp [show m (n - 1) ≠ 0 by omega]
  rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_replicate]
  simp [show m (n - 1) ≠ 0 by omega]

private lemma isChain_upSeg_int (a : ℤ) (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j) :
    ∀ n : ℕ, List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1)
      ((List.range n).flatMap fun j ↦ List.replicate (m j) (a + (j : ℤ)))
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.isChain_append]
    refine ⟨isChain_upSeg_int a m hm n, List.isChain_iff_getElem.mpr (fun _ _ ↦ by simp), ?_⟩
    intro x hx y hy; rcases n with _ | n
    · simp at hx
    · have hgl := getLast?_upSeg_int a m (n := n + 1) (by omega) (hm n)
      simp only [Nat.add_sub_cancel] at hgl; rw [hgl, Option.mem_def, Option.some.injEq] at hx
      have hhd : (List.replicate (m (n + 1)) (a + ((n + 1 : ℕ) : ℤ))).head? =
          some (a + ((n + 1 : ℕ) : ℤ)) := by
        rw [List.head?_replicate]; simp [show m (n + 1) ≠ 0 by have := hm (n + 1); omega]
      rw [hhd, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy]; push_cast; norm_num

private lemma isChain_map_sub (b : ℤ) (n : ℕ) :
    List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1) ((List.range n).map fun j : ℕ ↦ b - (j : ℤ)) :=
  List.isChain_iff_getElem.mpr fun j hj ↦ by
    rw [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range]; rw [abs_le]; omega

private lemma supportAdmissible_sufficiency {D : ℕ} {kStar a b : ℤ}
    (h0 : 0 ≤ kStar) (_hk : kStar ≤ D) (hka : kMinus D kStar ≤ a) (ha0 : a ≤ 0)
    (hkb : kStar ≤ b) (hbkp : b ≤ kPlus D kStar) {c : VisitCounts D kStar}
    (hadm : SupportAdmissible D kStar a b c) :
    c ∈ cardSet D kStar ∧ supportMin c = a ∧ supportMax c = b := by
  let negLen := (-a).toNat; let midLen := (b + 1 - a).toNat; let tailLen := (b - kStar).toNat
  let m : ℕ → ℕ := fun j ↦ c (a + (j : ℤ)) -
    (if a < a + (j : ℤ) ∧ a + (j : ℤ) ≤ 0 then 1 else 0) -
    (if kStar ≤ a + (j : ℤ) ∧ a + (j : ℤ) < b then 1 else 0)
  have hm_pos : ∀ j < midLen, 1 ≤ m j := fun j hj ↦ by
    have hlb := hadm.2.2 (a + (j : ℤ)) (by omega) (by dsimp [midLen] at hj; omega)
    dsimp [m]; omega
  let downSeg := (List.range negLen).map fun j : ℕ ↦ -(j : ℤ)
  let upSeg := (List.range midLen).flatMap fun j : ℕ ↦ List.replicate (m j) (a + (j : ℤ))
  let tailSeg := (List.range tailLen).map fun j : ℕ ↦ b - 1 - (j : ℤ)
  let posList := downSeg ++ upSeg ++ tailSeg
  have hcount : ∀ k : ℤ, posList.count k = c k := fun k ↦ by
    have hcd : downSeg.count k = if a < k ∧ k ≤ 0 then 1 else 0 := by
      have hc0 := count_map_sub 0 negLen k
      have hneg' : (0 : ℤ) - (negLen : ℤ) = a := by dsimp [negLen]; omega
      change ((List.range negLen).map fun j : ℕ ↦ -(j : ℤ)).count k = _
      have heq : ((List.range negLen).map fun j : ℕ ↦ -(j : ℤ)) =
          (List.range negLen).map fun j : ℕ ↦ (0 : ℤ) - (j : ℤ) :=
        List.map_congr_left fun _ _ ↦ by ring
      rw [heq, hc0, hneg']
    have hct : tailSeg.count k = if kStar ≤ k ∧ k < b then 1 else 0 := by
      have hc0 := count_map_sub (b - 1) tailLen k
      have heq : tailSeg = (List.range tailLen).map fun j : ℕ ↦ (b - 1) - (j : ℤ) :=
        List.map_congr_left fun _ _ ↦ by ring
      rw [heq, hc0]
      split_ifs <;> first | rfl | (exfalso; dsimp [tailLen] at *; omega)
    have hcu : upSeg.count k = if a ≤ k ∧ k ≤ b then m (k - a).toNat else 0 := by
      have hc0 := count_upSeg_int a m midLen k
      change upSeg.count k = _ at hc0
      rw [hc0]
      split_ifs <;> first | rfl | (exfalso; dsimp [midLen] at *; omega)
    simp only [posList, List.count_append, hcd, hcu, hct]
    by_cases hkI : a ≤ k ∧ k ≤ b
    · rw [ite_eq_left hkI]
      have hlb := hadm.2.2 k hkI.1 hkI.2
      dsimp [m]; rw [show a + ((k - a).toNat : ℤ) = k by omega]; omega
    · rw [ite_eq_right hkI, ite_eq_right (by omega), ite_eq_right (by omega), add_zero, zero_add]
      by_cases hkR : k ∈ cardRange D kStar
      · exact (hadm.1 k hkR hkI).symm
      · exact (c.apply_eq_zero_of_not_mem hkR).symm
  have hsum_Icc : ∑ k ∈ Finset.Icc a b, c k = D + 1 := by
    have hsub : Finset.Icc a b ⊆ cardRange D kStar := fun k hkI ↦
      mem_cardRange.mpr ⟨hka.trans (Finset.mem_Icc.mp hkI).1, (Finset.mem_Icc.mp hkI).2.trans hbkp⟩
    rw [← hadm.2.1, ← Finset.sum_subset hsub (fun k hkR hkI ↦ hadm.1 k hkR (by simpa using hkI))]
  have hlen : posList.length = D + 1 := by
    have hsum_c : ∑ j ∈ Finset.range midLen, c (a + (j : ℤ)) = D + 1 := by
      rw [← hsum_Icc]
      exact Finset.sum_bij (fun j _ ↦ a + (j : ℤ))
        (fun j hj ↦ Finset.mem_Icc.mpr (by
          rw [Finset.mem_range] at hj; dsimp [midLen] at hj; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun k hkI ↦ ⟨(k - a).toNat, Finset.mem_range.mpr (by
          rw [Finset.mem_Icc] at hkI; dsimp [midLen]; omega), by rw [Finset.mem_Icc] at hkI; omega⟩)
        (fun _ _ ↦ rfl)
    have hsum_neg : (∑ j ∈ Finset.range midLen,
        if a < a + (j : ℤ) ∧ a + (j : ℤ) ≤ 0 then 1 else 0) = negLen := by
      have hf : (Finset.range midLen).filter (fun j : ℕ ↦ a < a + (j : ℤ) ∧ a + (j : ℤ) ≤ 0) =
          Finset.Icc 1 negLen := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        dsimp [midLen, negLen]; omega
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hf, Nat.card_Icc,
        smul_eq_mul, mul_one]; omega
    have hsum_tail : (∑ j ∈ Finset.range midLen,
        if kStar ≤ a + (j : ℤ) ∧ a + (j : ℤ) < b then 1 else 0) = tailLen := by
      have hf : (Finset.range midLen).filter (fun j : ℕ ↦ kStar ≤ a + (j : ℤ) ∧ a + (j : ℤ) < b) =
          Finset.Ico (kStar - a).toNat (b - a).toNat := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        dsimp [midLen]; omega
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hf, Nat.card_Ico,
        smul_eq_mul, mul_one]; dsimp [tailLen]; omega
    have hsum_eq : ∑ j ∈ Finset.range midLen, (m j +
        (if a < a + (j : ℤ) ∧ a + (j : ℤ) ≤ 0 then 1 else 0) +
        (if kStar ≤ a + (j : ℤ) ∧ a + (j : ℤ) < b then 1 else 0)) =
        ∑ j ∈ Finset.range midLen, c (a + (j : ℤ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hlb := hadm.2.2 (a + (j : ℤ)) (by omega)
          (by rw [Finset.mem_range] at hj; dsimp [midLen] at hj; omega)
        dsimp [m]; omega
    dsimp [posList, downSeg, upSeg, tailSeg]
    rw [List.length_append, List.length_append, List.length_map, List.length_range,
      length_upSeg_int, List.length_map, List.length_range, ← hsum_neg, ← hsum_tail, ← hsum_c,
      ← hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  have hup_head : upSeg.head? = some a :=
    head?_upSeg_int a m midLen (by dsimp [midLen]; omega) hm_pos
  have hup_last : upSeg.getLast? = some b := by
    have h := getLast?_upSeg_int a m (n := midLen) (by dsimp [midLen]; omega)
      (hm_pos (midLen - 1) (by dsimp [midLen]; omega))
    simpa [midLen, show a + ((midLen - 1 : ℕ) : ℤ) = b by dsimp [midLen]; omega] using h
  have hchain : List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1) posList := by
    let m' := fun j ↦ if j < midLen then m j else 1
    have hup_eq : upSeg = (List.range midLen).flatMap fun j ↦ List.replicate (m' j) (a + (j : ℤ)) :=
      List.flatMap_congr fun j hj ↦ by
        rw [List.mem_range] at hj; dsimp [m']; rw [ite_eq_left hj]
    have hdown_chain : List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1) downSeg := by
      simpa [downSeg] using isChain_map_sub 0 negLen
    have htail_chain : List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1) tailSeg := by
      have heq : tailSeg = (List.range tailLen).map fun j : ℕ ↦ (b - 1) - (j : ℤ) :=
        List.map_congr_left fun _ _ ↦ by ring
      rw [heq]; exact isChain_map_sub (b - 1) tailLen
    have hdu : List.IsChain (fun x y : ℤ ↦ |y - x| ≤ 1) (downSeg ++ upSeg) := by
      rw [List.isChain_append]
      refine ⟨hdown_chain, hup_eq ▸ isChain_upSeg_int a m' (fun j ↦ by
        dsimp [m']; split_ifs with hj; exacts [hm_pos j hj, le_rfl]) midLen,
        fun x hx y hy ↦ ?_⟩
      rcases eq_or_lt_of_le ha0 with ha_zero | ha_neg
      · simp [downSeg, negLen, ha_zero] at hx
      · have hdl : downSeg.getLast? = some (-((negLen - 1 : ℕ) : ℤ)) := by
          dsimp [downSeg]; rw [show negLen = (negLen - 1) + 1 by dsimp [negLen]; omega,
            List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]; simp
        rw [hdl, Option.mem_def, Option.some.injEq] at hx
        rw [hup_head, Option.mem_def, Option.some.injEq] at hy
        rw [← hx, ← hy, abs_le]; dsimp [negLen]; omega
    rw [show posList = (downSeg ++ upSeg) ++ tailSeg from rfl, List.isChain_append]
    refine ⟨hdu, htail_chain, fun x hx y hy ↦ ?_⟩
    have hdu_last : (downSeg ++ upSeg).getLast? = some b := by
      rw [List.getLast?_append_of_ne_nil _ (fun hemp ↦ by simp [hemp] at hup_head), hup_last]
    rw [hdu_last, Option.mem_def, Option.some.injEq] at hx
    rcases eq_or_lt_of_le hkb with hbk | hbk
    · simp [tailSeg, tailLen, hbk] at hy
    · have hth : tailSeg.head? = some (b - 1) := by
        dsimp [tailSeg]; rw [show tailLen = (tailLen - 1) + 1 by dsimp [tailLen]; omega,
          List.range_succ_eq_map]; simp
      rw [hth, Option.mem_def, Option.some.injEq] at hy; rw [← hx, ← hy, abs_le]; omega
  let kseq : Fin (D + 1) → ℤ := fun d ↦ posList[d.1]'(by omega)
  have hkseq0 : kseq 0 = 0 := by
    have hh : posList.head? = some (0 : ℤ) := by
      dsimp [posList]
      rcases eq_or_lt_of_le ha0 with ha_zero | ha_neg
      · have hdn : downSeg = [] := by dsimp [downSeg, negLen]; simp [ha_zero]
        rw [hdn, List.nil_append, List.head?_append_of_ne_nil _ (fun hemp ↦ by
          simp [hemp] at hup_head), hup_head, ha_zero]
      · have hne : downSeg ≠ [] := by
          intro h; have hlen' := congrArg List.length h
          simp [downSeg, negLen] at hlen'; omega
        rw [List.append_assoc, List.head?_append_of_ne_nil _ hne]
        dsimp [downSeg]; rw [show negLen = (negLen - 1) + 1 by dsimp [negLen]; omega,
          List.range_succ_eq_map]; simp
    rw [List.head?_eq_some_iff] at hh; obtain ⟨_, ht⟩ := hh
    change posList[0]'(by omega) = 0; simp [ht]
  let p := (TrinomialWalk.walkEquivPosSeq D).symm
    ⟨kseq, hkseq0, fun d ↦ (List.isChain_iff_getElem.mp hchain) d.1 (by omega)⟩
  have hp_mem : p ∈ WalksAt D kStar := by
    rw [mem_WalksAt, ← p.posProj_last, TrinomialWalk.walkEquivPosSeq_symm_posProj]
    change posList[D]'(by omega) = kStar
    have hlast : posList.getLast? = some kStar := by
      dsimp [posList]
      rcases eq_or_lt_of_le hkb with hbk | hbk
      · have htn : tailSeg = [] := by dsimp [tailSeg, tailLen]; simp [hbk]
        rw [htn, List.append_nil, List.getLast?_append_of_ne_nil _
          (fun hemp ↦ by simp [hemp] at hup_head), hup_last, hbk]
      · have hne : tailSeg ≠ [] := by
          intro h; have hlen' := congrArg List.length h
          simp [tailSeg, tailLen] at hlen'; omega
        rw [List.getLast?_append_of_ne_nil _ hne]
        dsimp [tailSeg]; rw [show tailLen = (tailLen - 1) + 1 by dsimp [tailLen]; omega,
          List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
        simp only [Nat.cast_sub (by dsimp [tailLen]; omega : 1 ≤ tailLen), Nat.cast_one,
          Option.some.injEq]
        dsimp [tailLen]; omega
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
    exact hlast
  have hc_eq : cardMap D kStar p = c := VisitCounts.ext (funext fun k ↦ by
    rw [VisitCounts.count_eq_apply, VisitCounts.count_eq_apply, cardMap_eq_count_list hp_mem posList
      hlen (fun d ↦ TrinomialWalk.walkEquivPosSeq_symm_posProj _ d) k, hcount])
  refine ⟨mem_cardSet.mpr ⟨p, hp_mem, hc_eq⟩, ?_, ?_⟩
  · refine supportMin_eq_of_pos_of_lt
      (by have := hadm.2.2 a le_rfl (ha0.trans (h0.trans hkb)); omega) fun k hklt ↦ ?_
    exact if hkR : k ∈ cardRange D kStar then hadm.1 k hkR (by omega)
      else c.apply_eq_zero_of_not_mem hkR
  · refine supportMax_eq_of_pos_of_gt_zero
      (by have := hadm.2.2 b (ha0.trans (h0.trans hkb)) le_rfl; omega) fun k hkgt ↦ ?_
    exact if hkR : k ∈ cardRange D kStar then hadm.1 k hkR (by omega)
      else c.apply_eq_zero_of_not_mem hkR

/-- Admissibility characterization for arbitrary (possibly mixed) cardinality tuples with prescribed
support `[a, b]`. -/
theorem mem_cardSet_iff_supportAdmissible_and_support {D : ℕ} {kStar a b : ℤ}
    (h0 : 0 ≤ kStar) (hk : kStar ≤ D) (hka : kMinus D kStar ≤ a) (ha0 : a ≤ 0)
    (hkb : kStar ≤ b) (hbkp : b ≤ kPlus D kStar) (c : VisitCounts D kStar) :
    (c ∈ cardSet D kStar ∧ supportMin c = a ∧ supportMax c = b) ↔
      SupportAdmissible D kStar a b c :=
  ⟨fun ⟨hc, hmin, hmax⟩ ↦ supportAdmissible_necessity h0 hkb hc hmin hmax,
   supportAdmissible_sufficiency h0 hk hka ha0 hkb hbkp⟩

/-- Lower bound at position `0` for mixed cardinality tuples. -/
theorem c_zero_ge_of_mem_MixedCardSet {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    {c : VisitCounts D kStar} (hc : c ∈ MixedCardSet D kStar) :
    minVisitZero kStar (supportMax c) ≤ (c 0 : ℤ) := by
  have hcSet := MixedCardSet_subset_cardSet D kStar hc
  obtain ⟨p, hp, _⟩ := mem_cardSet.mp hcSet
  have hk : kStar ≤ D := (abs_le.mp (by simpa [mem_WalksAt.mp hp] using p.abs_endPos_le)).2
  have ha0 : supportMin c < 0 := (mem_MixedCardSet_iff_supportMin_lt_zero hcSet).mp hc
  have hs := support_nonempty_of_mem_cardSet hcSet
  have hadm := (mem_cardSet_iff_supportAdmissible_and_support h0 hk
    (mem_cardRange.mp (supportMin_mem_cardRange hs)).1 ha0.le (kStar_le_supportMax hcSet)
    (mem_cardRange.mp (supportMax_mem_cardRange hs)).2 c).mp ⟨hcSet, rfl, rfl⟩
  have hlb := hadm.2.2 0 ha0.le (h0.trans (kStar_le_supportMax hcSet))
  have hkb := kStar_le_supportMax hcSet
  unfold minVisitZero; split_ifs at hlb ⊢ <;> omega

end Papers.arxiv_2510_02727

end
