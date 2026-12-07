module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Carla Groenland, "Note on
   extremal problems about connected subgraph sums", arXiv:2507.10114,
   https://arxiv.org/abs/2507.10114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2507_10114.Defs
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.Additive.Sidon
import Mathlib.Data.Finset.Sort
import Papers.arxiv_2507_10114.SubgraphSumDistinct

/-!
# Optimal Subgraph-Sum-Distinct Weightings for Small Paths and Cycles

This module formalizes Figure 2 in Section 3 of Cambie and Groenland
(`arXiv:2507.10114v1`), proving exact optimality of the depicted vertex weightings for $P_6$ and
$C_4$.

## Main declarations

* `Papers.arxiv_2507_10114.isSSD_pathGraph_six_witness`,
  `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_six`,
  `Papers.arxiv_2507_10114.minSSDMax_pathGraph_six`: the weighting `![2, 1, 7, 6, 5, 4]` on
  `pathGraph 6` is SSD and attains $M(P_6) = 25$ and $m(P_6) = 7$.
* `Papers.arxiv_2507_10114.isSSD_cycleGraph_four_witness`,
  `Papers.arxiv_2507_10114.minSSDTotal_cycleGraph_four`,
  `Papers.arxiv_2507_10114.minSSDMax_cycleGraph_four`: the weighting `![2, 1, 4, 6]` on
  `cycleGraph 4` is SSD and attains $M(C_4) = 13$ and $m(C_4) = 6$.

## Source correspondence

Compiled Section 3 of `arXiv:2507.10114v1`:
* Section 3, Figure 2:
  `Papers.arxiv_2507_10114.isSSD_pathGraph_six_witness`,
  `Papers.arxiv_2507_10114.minSSDTotal_pathGraph_six`,
  `Papers.arxiv_2507_10114.minSSDMax_pathGraph_six`,
  `Papers.arxiv_2507_10114.isSSD_cycleGraph_four_witness`,
  `Papers.arxiv_2507_10114.minSSDTotal_cycleGraph_four`,
  `Papers.arxiv_2507_10114.minSSDMax_cycleGraph_four`

## Formalization notes

None in Figure 2.
-/

public section

namespace Papers.arxiv_2507_10114

open SimpleGraph

section PathSixOptimum

/-- The weighting `![2, 1, 7, 6, 5, 4]` on `pathGraph 6` is SSD. -/
theorem isSSD_pathGraph_six_witness : IsSSD (pathGraph 6) ![2, 1, 7, 6, 5, 4] := by
  rw [isSSD_iff]
  intro U₁ U₂ h₁ h₂ hsum
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := connected_induce_pathGraph_iff.mp h₁
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := connected_induce_pathGraph_iff.mp h₂
  let c : Fin 6 → ℕ+ := ![2, 1, 7, 6, 5, 4]
  let P : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let f : Fin 6 × Fin 6 → ℕ := fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, (c i : ℕ)
  have hinj : (P : Set (Fin 6 × Fin 6)).InjOn f := Finset.card_image_iff.mp (by decide)
  have hp1 : (a₁, b₁) ∈ (P : Set (Fin 6 × Fin 6)) := by simpa [P] using hab₁
  have hp2 : (a₂, b₂) ∈ (P : Set (Fin 6 × Fin 6)) := by simpa [P] using hab₂
  have heq : (a₁, b₁) = (a₂, b₂) := hinj hp1 hp2 hsum
  have ha : a₁ = a₂ := congrArg Prod.fst heq
  have hb : b₁ = b₂ := congrArg Prod.snd heq
  rw [ha, hb]

private def hasSidonFrom (rem last dMask elemMask : ℕ) : Bool :=
  match rem with
  | 0 => true
  | rem' + 1 =>
    let minRem := rem' * (rem' + 1) / 2
    let maxNext := if minRem ≤ 24 then 24 - minRem else 0
    (List.range' 1 (maxNext - last)).any fun d ↦
      let shifted := elemMask <<< d
      (dMask &&& shifted == 0) &&
      hasSidonFrom rem' (last + d) (dMask ||| shifted) (shifted ||| 1)

private def hasSidon7SymMask : Bool :=
  (List.range' 1 6).any fun s₁ ↦
    hasSidonFrom 5 s₁ (1 <<< s₁) ((1 <<< s₁) ||| 1)

private lemma hasSidon7SymMask_false : hasSidon7SymMask = false := by decide

private lemma sum_distinct_pos_ge_tri {D : Finset ℕ} (hpos : ∀ d ∈ D, 0 < d) :
    D.card * (D.card + 1) / 2 ≤ ∑ d ∈ D, d := by
  let r := D.card
  let f : Fin r ≃o D := D.orderIsoOfFin rfl
  have hle : ∀ i : Fin r, i.val + 1 ≤ (f i).1 := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => exact hpos _ (f ⟨0, hi⟩).2
    | succ i ih =>
      have hi' : i < r := by omega
      have hlt : (f ⟨i, hi'⟩).1 < (f ⟨i + 1, hi⟩).1 := f.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hih : i + 1 ≤ (f ⟨i, hi'⟩).1 := ih hi'
      change i + 1 + 1 ≤ (f ⟨i + 1, hi⟩).1
      omega
  have hsum_le : ∑ i : Fin r, (i.val + 1) ≤ ∑ d ∈ D, d := by
    calc
      ∑ i : Fin r, (i.val + 1) ≤ ∑ i : Fin r, (f i).1 := Finset.sum_le_sum fun i _ ↦ hle i
      _ = ∑ d ∈ D, d := by
        have hcomp : ∑ i : Fin r, (f.toEquiv i : ℕ) = ∑ x : D, (x : ℕ) :=
          f.toEquiv.sum_comp (fun x : D ↦ (x : ℕ))
        change ∑ i : Fin r, (f.toEquiv i : ℕ) = ∑ d ∈ D, d
        rw [hcomp, Finset.univ_eq_attach]
        exact Finset.sum_attach D (fun d ↦ d)
  have htri : ∑ i : Fin r, (i.val + 1) = r * (r + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) r, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one, Finset.sum_range_id]
    have h1 : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
    have hmul : 2 * (r * (r - 1) / 2 + r) = 2 * (r * (r + 1) / 2) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr
      · simp [hr0]
      · nlinarith [show r - 1 + 2 = r + 1 by omega]
    omega
  rw [← htri]
  exact hsum_le

private lemma hasSidonFrom_tail_sum_ge {s : Fin 7 → ℕ} (hsMono : StrictMono s)
    (hSid : Set.IsAddSidon (Set.range s)) {k rem' : ℕ} (hk : k + 1 + rem' = 6) :
    rem' * (rem' + 1) / 2 ≤ s 6 - s ⟨k + 1, by omega⟩ := by
  let J : Finset ℕ := Finset.Icc (k + 1) 5
  let g : ℕ → ℕ := fun j ↦
    if hj : j + 1 < 7 then s ⟨j + 1, hj⟩ - s ⟨j, by omega⟩ else 0
  let D : Finset ℕ := J.image g
  have hginj : (J : Set ℕ).InjOn g := by
    intro j₁ hj₁ j₂ hj₂ hge
    simp only [Finset.coe_Icc, Set.mem_Icc, J] at hj₁ hj₂
    have hj1 : j₁ + 1 < 7 := by omega
    have hj2 : j₂ + 1 < 7 := by omega
    dsimp [g] at hge
    simp only [hj1, ↓reduceDIte, hj2] at hge
    have hlt1 : s ⟨j₁, by omega⟩ < s ⟨j₁ + 1, hj1⟩ :=
      hsMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hlt2 : s ⟨j₂, by omega⟩ < s ⟨j₂ + 1, hj2⟩ :=
      hsMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    rcases hSid ⟨⟨j₁ + 1, hj1⟩, rfl⟩ ⟨⟨j₂, by omega⟩, rfl⟩
        ⟨⟨j₂ + 1, hj2⟩, rfl⟩ ⟨⟨j₁, by omega⟩, rfl⟩ (by omega) with
        ⟨_, hB⟩ | ⟨_, _⟩
    · exact (congrArg Fin.val (hsMono.injective hB)).symm
    · exact False.elim (by omega)
  have hDcard : D.card = rem' := by
    rw [Finset.card_image_of_injOn hginj, Nat.card_Icc]
    omega
  have hDpos : ∀ x ∈ D, 0 < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_Icc.mp hj
    have hj1 : j + 1 < 7 := by omega
    dsimp [g]
    simp only [hj1, ↓reduceDIte]
    have hlt : s ⟨j, by omega⟩ < s ⟨j + 1, hj1⟩ :=
      hsMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    omega
  have hDsum : ∑ x ∈ D, x = s 6 - s ⟨k + 1, by omega⟩ := by
    rw [Finset.sum_image hginj]
    have htel : ∀ m : ℕ, ∀ (hkm : k + 1 ≤ m) (hm6 : m ≤ 6),
        ∑ j ∈ Finset.Icc (k + 1) (m - 1), g j = s ⟨m, by omega⟩ - s ⟨k + 1, by omega⟩ := by
      intro m
      induction m with
      | zero => intro hkm; omega
      | succ m ihm =>
        intro hkm hm6
        rcases eq_or_lt_of_le (show k + 1 ≤ m + 1 from hkm) with heq | hlt
        · have he : Finset.Icc (k + 1) (m + 1 - 1) = ∅ := by
            rw [Finset.Icc_eq_empty_iff]
            omega
          have hm_eq : (⟨m + 1, by omega⟩ : Fin 7) = ⟨k + 1, by omega⟩ := Fin.ext heq.symm
          rw [he, Finset.sum_empty, hm_eq, tsub_self]
        · have hkm' : k + 1 ≤ m := by omega
          have hm6' : m ≤ 6 := by omega
          have hIcc : Finset.Icc (k + 1) m = insert m (Finset.Icc (k + 1) (m - 1)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : m ∉ Finset.Icc (k + 1) (m - 1) := by
            simp only [Finset.mem_Icc, not_and, not_le]
            intro _; omega
          rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ihm hkm' hm6']
          have hm1' : m + 1 < 7 := by omega
          dsimp [g]
          simp only [hm1', ↓reduceDIte]
          have hle1 : s ⟨k + 1, by omega⟩ ≤ s ⟨m, by omega⟩ :=
            hsMono.monotone (Fin.mk_le_mk.mpr hkm')
          have hle2 : s ⟨m, by omega⟩ ≤ s ⟨m + 1, hm1'⟩ :=
            hsMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ m))
          omega
    simpa [J] using htel 6 (by omega) (le_refl 6)
  have htri := hDcard ▸ sum_distinct_pos_ge_tri hDpos
  omega

private lemma hasSidonFrom_sound {s : Fin 7 → ℕ} (hsMono : StrictMono s)
    (hs24 : s 6 ≤ 24) (hSid : Set.IsAddSidon (Set.range s)) :
    ∀ rem k : ℕ, ∀ hk : k < 7, rem = 6 - k →
      ∀ dMask elemMask : ℕ,
        (∀ δ : ℕ, dMask.testBit δ = true ↔
          ∃ a b : Fin 7, a < b ∧ b.val ≤ k ∧ s b - s a = δ) →
        (∀ δ : ℕ, elemMask.testBit δ = true ↔
          ∃ i : Fin 7, i.val ≤ k ∧ s ⟨k, hk⟩ - s i = δ) →
        hasSidonFrom rem (s ⟨k, hk⟩) dMask elemMask = true := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ _ _
    rfl
  | succ rem' ih =>
    intro k hk hrem dMask elemMask hdInv heInv
    have hklt6 : k < 6 := by omega
    let kFin : Fin 7 := ⟨k, hk⟩
    let k1Fin : Fin 7 := ⟨k + 1, by omega⟩
    let d : ℕ := s k1Fin - s kFin
    have hd1 : 1 ≤ d := by
      have hlt : s kFin < s k1Fin := hsMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      omega
    have hk1_le6 : s k1Fin ≤ s 6 := hsMono.monotone (Fin.le_def.mpr (by
      have h6 : (6 : Fin 7).val = 6 := rfl
      have hk1 : k1Fin.val = k + 1 := rfl
      omega))
    have hsum_rem : rem' * (rem' + 1) / 2 ≤ s 6 - s k1Fin :=
      hasSidonFrom_tail_sum_ge hsMono hSid (by omega)
    have hmin_le : rem' * (rem' + 1) / 2 ≤ 24 := by omega
    have hmax_ge : s k1Fin ≤ 24 - rem' * (rem' + 1) / 2 := by omega
    have hd_mem : d ∈ List.range' 1
        ((if rem' * (rem' + 1) / 2 ≤ 24 then 24 - rem' * (rem' + 1) / 2 else 0) -
          s kFin) := by
      simp only [hmin_le, ↓reduceIte, List.mem_range']
      refine ⟨d - 1, by omega, by omega⟩
    have hshift_spec : ∀ δ : ℕ, (elemMask <<< d).testBit δ = true ↔
        ∃ i : Fin 7, i.val ≤ k ∧ s k1Fin - s i = δ := by
      intro δ
      rw [Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq, heInv]
      have hd_eq : d = s k1Fin - s ⟨k, hk⟩ := rfl
      have hk_le : s ⟨k, hk⟩ ≤ s k1Fin := hsMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
      constructor
      · rintro ⟨hdδ, i, hi, hsi⟩
        refine ⟨i, hi, ?_⟩
        have hle1 : s i ≤ s ⟨k, hk⟩ := hsMono.monotone (Fin.mk_le_mk.mpr hi)
        omega
      · rintro ⟨i, hi, hsi⟩
        have hle1 : s i ≤ s ⟨k, hk⟩ := hsMono.monotone (Fin.mk_le_mk.mpr hi)
        refine ⟨by omega, i, hi, by omega⟩
    have hzero : (dMask &&& (elemMask <<< d)) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro δ
      rw [Nat.zero_testBit]
      by_contra hnot
      have htrue : (dMask &&& (elemMask <<< d)).testBit δ = true := by
        cases h : (dMask &&& (elemMask <<< d)).testBit δ <;> simp_all
      rw [Nat.testBit_and, Bool.and_eq_true] at htrue
      obtain ⟨a, b, hab, hbk, hsab⟩ := (hdInv δ).mp htrue.1
      obtain ⟨i, hik, hsik⟩ := (hshift_spec δ).mp htrue.2
      have hle_ab : s a < s b := hsMono hab
      have hle_ik : s i < s k1Fin := hsMono (Fin.mk_lt_mk.mpr (by omega))
      rcases hSid ⟨b, rfl⟩ ⟨i, rfl⟩ ⟨k1Fin, rfl⟩ ⟨a, rfl⟩ (by omega) with
        ⟨hA, _⟩ | ⟨_, _⟩
      · have := congrArg Fin.val (hsMono.injective hA)
        dsimp [k1Fin] at this
        omega
      · exact False.elim (by omega)
    have hbeq : (dMask &&& (elemMask <<< d) == 0) = true := by simp [hzero]
    have hdInv' : ∀ δ : ℕ, (dMask ||| (elemMask <<< d)).testBit δ = true ↔
        ∃ a b : Fin 7, a < b ∧ b.val ≤ k + 1 ∧ s b - s a = δ := by
      intro δ
      rw [Nat.testBit_or, Bool.or_eq_true, hdInv δ, hshift_spec δ]
      constructor
      · rintro (⟨a, b, hab, hbk, h⟩ | ⟨i, hi, h⟩)
        · exact ⟨a, b, hab, by omega, h⟩
        · exact ⟨i, k1Fin, Fin.mk_lt_mk.mpr (by omega), le_refl (k + 1), h⟩
      · rintro ⟨a, b, hab, hbk1, h⟩
        rcases eq_or_lt_of_le hbk1 with hb | hb
        · have hb' : b = k1Fin := Fin.ext hb
          subst hb'
          exact Or.inr ⟨a, by have : a.val < k + 1 := hab; omega, h⟩
        · exact Or.inl ⟨a, b, hab, by omega, h⟩
    have heInv' : ∀ δ : ℕ, ((elemMask <<< d) ||| 1).testBit δ = true ↔
        ∃ i : Fin 7, i.val ≤ k + 1 ∧ s k1Fin - s i = δ := by
      intro δ
      rw [Nat.testBit_or, Bool.or_eq_true, hshift_spec δ]
      have h1 : (1 : ℕ).testBit δ = true ↔ δ = 0 := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_iff, eq_comm]
      rw [h1]
      constructor
      · rintro (⟨i, hi, h⟩ | rfl)
        · exact ⟨i, by omega, h⟩
        · exact ⟨k1Fin, le_refl _, tsub_self _⟩
      · rintro ⟨i, hi, h⟩
        rcases eq_or_lt_of_le hi with heq | _
        · have hik1 : i = k1Fin := Fin.ext heq
          exact Or.inr (by rw [← h, hik1, tsub_self])
        · exact Or.inl ⟨i, by omega, h⟩
    have hrec := ih (k + 1) (by omega) (by omega) (dMask ||| (elemMask <<< d))
      ((elemMask <<< d) ||| 1) hdInv' heInv'
    have hsum_k1 : s kFin + d = s k1Fin := by
      have hle : s kFin ≤ s k1Fin := hsMono.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
      dsimp [d]
      omega
    rw [hasSidonFrom, List.any_eq_true]
    refine ⟨d, hd_mem, ?_⟩
    simp only [Bool.and_eq_true, hbeq, true_and]
    simpa [kFin, k1Fin, hsum_k1] using hrec

/-- Exact value `M(P_6) = 25`. -/
theorem minSSDTotal_pathGraph_six : minSSDTotal (pathGraph 6) = 25 := by
  refine le_antisymm ?_ ?_
  · have h25 : ∑ i : Fin 6, ((![2, 1, 7, 6, 5, 4] : Fin 6 → ℕ+) i : ℕ) = 25 := by decide
    exact h25 ▸ isSSD_pathGraph_six_witness.minSSDTotal_le
  · refine le_minSSDTotal_of_forall fun c hc ↦ ?_
    by_contra hlt
    have hle24 : ∑ i : Fin 6, (c i : ℕ) ≤ 24 := by omega
    have hDistinct : ∀ i j : Fin 6, (c i : ℕ) = (c j : ℕ) → i = j := by
      intro i j hij
      have hi : ((pathGraph 6).induce (({i} : Finset (Fin 6)) : Set (Fin 6))).Connected :=
        connected_induce_pathGraph_iff.mpr ⟨i, i, le_rfl, (Finset.Icc_self i).symm⟩
      have hj : ((pathGraph 6).induce (({j} : Finset (Fin 6)) : Set (Fin 6))).Connected :=
        connected_induce_pathGraph_iff.mpr ⟨j, j, le_rfl, (Finset.Icc_self j).symm⟩
      exact Finset.singleton_injective (isSSD_iff.mp hc hi hj (by simpa using hij))
    wlog hc05 : (c 0 : ℕ) ≤ (c 5 : ℕ) generalizing c
    · let eRev : pathGraph 6 ≃g pathGraph 6 :=
        { toEquiv := Fin.revPerm
          map_rel_iff' := fun {u v} ↦ by
            simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
            omega }
      have hcRev : IsSSD (pathGraph 6) (c ∘ eRev) := (isSSD_comp_iff_of_iso eRev).mpr hc
      have hsumRev : ∑ i : Fin 6, ((c ∘ eRev) i : ℕ) ≤ 24 := by
        have heqSum : ∑ i : Fin 6, (c (eRev.toEquiv i) : ℕ) = ∑ i : Fin 6, (c i : ℕ) :=
          eRev.toEquiv.sum_comp (fun i : Fin 6 ↦ (c i : ℕ))
        change ∑ i : Fin 6, (c (eRev.toEquiv i) : ℕ) ≤ 24
        rw [heqSum]
        exact hle24
      have hc05' : ((c ∘ eRev) 0 : ℕ) ≤ ((c ∘ eRev) 5 : ℕ) := by
        change (c (Fin.rev 0) : ℕ) ≤ (c (Fin.rev 5) : ℕ)
        have h0 : Fin.rev (0 : Fin 6) = 5 := by decide
        have h5 : Fin.rev (5 : Fin 6) = 0 := by decide
        rw [h0, h5]
        omega
      exact this (c ∘ eRev) hcRev (by omega) hsumRev
        (fun i j hij ↦ eRev.injective (hDistinct _ _ hij)) hc05'
    have hc0_bnd : (c 0 : ℕ) ≤ 6 := by
      let mid : Finset ℕ := ({1, 2, 3, 4} : Finset (Fin 6)).image (fun i ↦ (c i : ℕ))
      have hmid_card : mid.card = 4 := by
        rw [Finset.card_image_of_injOn (fun i _ j _ h ↦ hDistinct i j h)]
        decide
      have hmid_pos : ∀ x ∈ mid, 0 < x := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact (c i).pos
      have hmid_sum : 10 ≤ ∑ x ∈ mid, x := by
        have h10 := hmid_card ▸ sum_distinct_pos_ge_tri hmid_pos
        simpa using h10
      have hmid_eq : ∑ x ∈ mid, x =
          (c 1 : ℕ) + (c 2 : ℕ) + (c 3 : ℕ) + (c 4 : ℕ) := by
        rw [Finset.sum_image (fun i _ j _ h ↦ hDistinct i j h)]
        have : ∑ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)), (c i : ℕ) =
            (c 1 : ℕ) + (c 2 : ℕ) + (c 3 : ℕ) + (c 4 : ℕ) := by
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          ring
        exact this
      have hsum6 : ∑ i : Fin 6, (c i : ℕ) =
          (c 0 : ℕ) + (c 1 : ℕ) + (c 2 : ℕ) + (c 3 : ℕ) + (c 4 : ℕ) + (c 5 : ℕ) := by
        rw [Fin.sum_univ_six]
      have hne05 : (c 0 : ℕ) ≠ (c 5 : ℕ) := fun h ↦ by
        have := hDistinct 0 5 h
        contradiction
      omega
    let s : Fin 7 → ℕ := pathPrefixSum c
    have hs0 : s 0 = 0 := by simp [s]
    have hsMono : StrictMono s := pathPrefixSum_strictMono c
    have hsSid : Set.IsAddSidon (Set.range s) := isAddSidon_range_pathPrefixSum hc
    have hs6 : s 6 ≤ 24 := by
      have hle : s 6 ≤ ∑ i : Fin 6, (c i : ℕ) := by
        change pathPrefixSum c 6 ≤ ∑ i : Fin 6, (c i : ℕ)
        rw [pathPrefixSum_def]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    have hs1_eq : s 1 = (c 0 : ℕ) := by
      have h1 : (1 : Fin 7) = (0 : Fin 6).succ := rfl
      have h0 : (0 : Fin 6).castSucc = (0 : Fin 7) := rfl
      rw [show s 1 = pathPrefixSum c (0 : Fin 6).succ from congrArg (pathPrefixSum c) h1,
        pathPrefixSum_succ, h0, pathPrefixSum_zero, zero_add]
    have hs1_lo : 1 ≤ s 1 := hs1_eq ▸ (c 0).pos
    have hs1_hi : s 1 ≤ 6 := hs1_eq ▸ hc0_bnd
    have hdInv1 : ∀ δ : ℕ, (1 <<< s 1).testBit δ = true ↔
        ∃ a b : Fin 7, a < b ∧ b.val ≤ 1 ∧ s b - s a = δ := by
      intro δ
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff]
      constructor
      · intro h
        exact ⟨0, 1, by decide, le_refl 1, by rw [hs0, tsub_zero, h]⟩
      · rintro ⟨a, b, hab, hb1, rfl⟩
        have hb : b = 1 := Fin.ext (by have : a.val < b.val := hab; omega)
        have ha : a = 0 := Fin.ext (by have : a.val < b.val := hab; omega)
        rw [ha, hb, hs0, tsub_zero]
    have heInv1 : ∀ δ : ℕ, (((1 <<< s 1) ||| 1)).testBit δ = true ↔
        ∃ i : Fin 7, i.val ≤ 1 ∧ s ⟨1, by decide⟩ - s i = δ := by
      intro δ
      rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_iff]
      have h1 : (1 : ℕ).testBit δ = true ↔ δ = 0 := by
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_iff, eq_comm]
      rw [h1]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, by rw [hs0, tsub_zero]; rfl⟩
        · exact ⟨1, by decide, tsub_self _⟩
      · rintro ⟨i, hi, rfl⟩
        have hi' : i.val = 0 ∨ i.val = 1 := by omega
        rcases hi' with h0 | h1'
        · have : i = 0 := Fin.ext h0
          rw [this, hs0, tsub_zero]
          exact Or.inl rfl
        · have : i = 1 := Fin.ext h1'
          rw [this]
          exact Or.inr (tsub_self _)
    have htrue : hasSidon7SymMask = true := by
      rw [hasSidon7SymMask, List.any_eq_true]
      refine ⟨s 1, ?_, hasSidonFrom_sound hsMono hs6 hsSid 5 1 (by decide) (by decide)
        (1 <<< s 1) (((1 <<< s 1) ||| 1)) hdInv1 heInv1⟩
      rw [List.mem_range']
      exact ⟨s 1 - 1, by omega, by omega⟩
    exact absurd htrue (by rw [hasSidon7SymMask_false]; decide)

/-- Exact value `m(P_6) = 7`. -/
theorem minSSDMax_pathGraph_six : minSSDMax (pathGraph 6) = 7 := by
  refine le_antisymm ?_ ?_
  · exact isSSD_pathGraph_six_witness.minSSDMax_le_of_forall_le fun i ↦ by fin_cases i <;> decide
  · refine le_minSSDMax_of_forall fun c hc ↦ ?_
    by_contra hlt
    have hle6 : ∀ i : Fin 6, (c i : ℕ) ≤ 6 := fun i ↦ by
      have := Finset.le_sup (f := fun v ↦ (c v : ℕ)) (Finset.mem_univ i)
      omega
    have hinj : Function.Injective (fun i : Fin 6 ↦ (c i : ℕ)) := by
      intro i j hij
      have hi : ((pathGraph 6).induce (({i} : Finset (Fin 6)) : Set (Fin 6))).Connected :=
        connected_induce_pathGraph_iff.mpr ⟨i, i, le_rfl, (Finset.Icc_self i).symm⟩
      have hj : ((pathGraph 6).induce (({j} : Finset (Fin 6)) : Set (Fin 6))).Connected :=
        connected_induce_pathGraph_iff.mpr ⟨j, j, le_rfl, (Finset.Icc_self j).symm⟩
      exact Finset.singleton_injective (isSSD_iff.mp hc hi hj (by simpa using hij))
    have himg : (Finset.univ : Finset (Fin 6)).image (fun i : Fin 6 ↦ (c i : ℕ)) =
        Finset.Icc 1 6 := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_Icc.mpr ⟨(c i).pos, hle6 i⟩
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Nat.card_Icc]
    have hsum21 : ∑ i : Fin 6, (c i : ℕ) = 21 := by
      have hsum_img : ∑ x ∈ Finset.Icc 1 6, x = ∑ i : Fin 6, (c i : ℕ) := by
        rw [← himg, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
      rw [← hsum_img]
      decide
    have h25 : 25 ≤ ∑ i : Fin 6, (c i : ℕ) :=
      minSSDTotal_pathGraph_six ▸ hc.minSSDTotal_le
    omega

end PathSixOptimum

section CycleFourOptimum

private lemma cycleGraph_four_adj_of_ne_of_ne_add_two {x y : Fin 4}
    (hne : y ≠ x) (hne2 : y ≠ x + 2) : (cycleGraph 4).Adj x y := by
  fin_cases x <;> fin_cases y <;>
    (try exact absurd rfl hne) <;>
    (try exact absurd (by decide) hne2) <;>
    decide

private lemma eq_add_two_of_ne_of_not_cycleGraph_four_adj {x y : Fin 4}
    (hne : x ≠ y) (hnadj : ¬ (cycleGraph 4).Adj x y) : y = x + 2 := by
  by_contra hne2
  exact hnadj (cycleGraph_four_adj_of_ne_of_ne_add_two hne.symm hne2)

private lemma isConn_cycleGraph_four {U : Finset (Fin 4)}
    (hne : U.Nonempty) (h02 : U ≠ {0, 2}) (h13 : U ≠ {1, 3}) :
    ((cycleGraph 4).induce (U : Set (Fin 4))).Connected := by
  have hcard : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by
    have h1 := Finset.one_le_card.mpr hne
    have h4 : U.card ≤ 4 := by simpa using U.card_le_univ
    omega
  rcases hcard with h1 | h2 | h3 | h4
  · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
    have : Nonempty (({v} : Finset (Fin 4)) : Set (Fin 4)) := ⟨⟨v, by simp⟩⟩
    have : Subsingleton (({v} : Finset (Fin 4)) : Set (Fin 4)) :=
      ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp b.2).symm)⟩
    exact ⟨Preconnected.of_subsingleton⟩
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hb2 : b ≠ a + 2 := by
      rintro rfl
      fin_cases a
      · exact h02 (by decide)
      · exact h13 (by decide)
      · exact h02 (by decide)
      · exact h13 (by decide)
    have hadj : (cycleGraph 4).Adj a b := cycleGraph_four_adj_of_ne_of_ne_add_two hab.symm hb2
    have hset : (({a, b} : Finset (Fin 4)) : Set (Fin 4)) = {a, b} := by ext; simp
    rw [hset]
    exact (cycleGraph 4).induce_pair_connected_of_adj hadj
  · have hcomp : (Finset.univ \ U).card = 1 := by
      have := Finset.card_sdiff_of_subset (Finset.subset_univ U)
      have hU4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
      omega
    rcases Finset.card_eq_one.mp hcomp with ⟨x, hx⟩
    have hxU : x ∉ U := by
      have : x ∈ Finset.univ \ U := hx ▸ Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp this).2
    have hAll : ∀ y : Fin 4, y ≠ x → y ∈ U := fun y hyx ↦ by
      by_contra hyU
      have hyS : y ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩
      rw [hx, Finset.mem_singleton] at hyS
      exact hyx hyS
    have hx2U : x + 2 ∈ U := hAll (x + 2) (by fin_cases x <;> decide)
    refine Connected.of_isUniversal (v := ⟨x + 2, hx2U⟩) fun ⟨y, hy⟩ hne' ↦ ?_
    have hyx : y ≠ x := fun h ↦ hxU (h ▸ hy)
    have hyne : y ≠ x + 2 := fun h ↦ hne' (Subtype.ext h.symm)
    have hx22 : x + 2 + 2 = x := by fin_cases x <;> decide
    exact cycleGraph_four_adj_of_ne_of_ne_add_two hyne (fun h ↦ hyx (h.trans hx22))
  · have hUeq : U = Finset.univ := Finset.eq_univ_of_card U h4
    subst hUeq
    have e : cycleGraph 4 ≃g (cycleGraph 4).induce ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
      { toFun := fun v ↦ ⟨v, by simp⟩
        invFun := fun v ↦ v.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.connected_iff e).mp (connected_cycleGraph_add_one (n := 3))

private lemma isConn_singleton_cycleGraph_four (k : Fin 4) :
    ((cycleGraph 4).induce (({k} : Finset (Fin 4)) : Set (Fin 4))).Connected :=
  isConn_cycleGraph_four ⟨k, by simp⟩ (by fin_cases k <;> decide) (by fin_cases k <;> decide)

private lemma mem_S13_of_connected_cycleGraph_four {U : Finset (Fin 4)}
    (hU : ((cycleGraph 4).induce (U : Set (Fin 4))).Connected) :
    U.Nonempty ∧ U ≠ {0, 2} ∧ U ≠ {1, 3} := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
    exact ⟨v, hv⟩
  · intro h02
    subst h02
    have hreach := hU.preconnected ⟨0, by simp⟩ ⟨2, by simp⟩
    obtain ⟨w⟩ := hreach
    obtain ⟨⟨x, hx⟩, hadj, _⟩ := w.exists_eq_cons_of_ne (by decide)
    have h' : (cycleGraph 4).Adj 0 x := hadj
    rcases Finset.mem_insert.mp hx with rfl | h2
    · exact absurd h' (by decide)
    · rcases Finset.mem_singleton.mp h2 with rfl
      exact absurd h' (by decide)
  · intro h13
    subst h13
    have hreach := hU.preconnected ⟨1, by simp⟩ ⟨3, by simp⟩
    obtain ⟨w⟩ := hreach
    obtain ⟨⟨x, hx⟩, hadj, _⟩ := w.exists_eq_cons_of_ne (by decide)
    have h' : (cycleGraph 4).Adj 1 x := hadj
    rcases Finset.mem_insert.mp hx with rfl | h3
    · exact absurd h' (by decide)
    · rcases Finset.mem_singleton.mp h3 with rfl
      exact absurd h' (by decide)

/-- The weighting `![2, 1, 4, 6]` on `cycleGraph 4` is SSD. -/
theorem isSSD_cycleGraph_four_witness : IsSSD (cycleGraph 4) ![2, 1, 4, 6] := by
  rw [isSSD_iff]
  intro U₁ U₂ h₁ h₂ hsum
  let c : Fin 4 → ℕ+ := ![2, 1, 4, 6]
  let S₁₃ : Finset (Finset (Fin 4)) :=
    Finset.univ.filter fun U ↦ U.Nonempty ∧ U ≠ {0, 2} ∧ U ≠ {1, 3}
  have hinj : (S₁₃ : Set (Finset (Fin 4))).InjOn (fun U ↦ ∑ i ∈ U, (c i : ℕ)) :=
    Finset.card_image_iff.mp (by decide)
  have hu₁ : U₁ ∈ (S₁₃ : Set (Finset (Fin 4))) := by
    simpa [S₁₃] using mem_S13_of_connected_cycleGraph_four h₁
  have hu₂ : U₂ ∈ (S₁₃ : Set (Finset (Fin 4))) := by
    simpa [S₁₃] using mem_S13_of_connected_cycleGraph_four h₂
  exact hinj hu₁ hu₂ hsum

/-- Exact value `M(C_4) = 13`. -/
theorem minSSDTotal_cycleGraph_four : minSSDTotal (cycleGraph 4) = 13 := by
  refine le_antisymm ?_ ?_
  · have h13 : ∑ i : Fin 4, ((![2, 1, 4, 6] : Fin 4 → ℕ+) i : ℕ) = 13 := by decide
    exact h13 ▸ isSSD_cycleGraph_four_witness.minSSDTotal_le
  · refine le_minSSDTotal_of_forall fun c hc ↦ ?_
    let S₁₃ : Finset (Finset (Fin 4)) :=
      Finset.univ.filter fun U ↦ U.Nonempty ∧ U ≠ {0, 2} ∧ U ≠ {1, 3}
    let f : Finset (Fin 4) → ℕ := fun U ↦ ∑ i ∈ U, (c i : ℕ)
    have hinj : (S₁₃ : Set (Finset (Fin 4))).InjOn f := by
      intro U₁ h1 U₂ h2 hsum
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S₁₃] at h1 h2
      exact isSSD_iff.mp hc (isConn_cycleGraph_four h1.1 h1.2.1 h1.2.2)
        (isConn_cycleGraph_four h2.1 h2.2.1 h2.2.2) hsum
    have himg : S₁₃.image f ⊆ Finset.Icc 1 (∑ i : Fin 4, (c i : ℕ)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨U, hU, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁₃] at hU
      obtain ⟨v, hv⟩ := hU.1
      rw [Finset.mem_Icc]
      exact ⟨le_trans (c v).pos (Finset.single_le_sum (f := fun i ↦ (c i : ℕ))
        (fun _ _ ↦ Nat.zero_le _) hv), Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)⟩
    have hcard : S₁₃.card = 13 := by decide
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, hcard, Nat.card_Icc] at hle
    omega

private lemma cycleGraph_four_pair_ne_single {c : Fin 4 → ℕ+} (hc : IsSSD (cycleGraph 4) c)
    {i j : Fin 4} (k : Fin 4) (hadj : (cycleGraph 4).Adj i j) :
    (c i : ℕ) + (c j : ℕ) ≠ (c k : ℕ) := by
  intro heq
  have hc1 : ((cycleGraph 4).induce (({i, j} : Finset (Fin 4)) : Set (Fin 4))).Connected := by
    have hset : (({i, j} : Finset (Fin 4)) : Set (Fin 4)) = {i, j} := by ext; simp
    rw [hset]
    exact (cycleGraph 4).induce_pair_connected_of_adj hadj
  have hc2 : ((cycleGraph 4).induce (({k} : Finset (Fin 4)) : Set (Fin 4))).Connected :=
    isConn_singleton_cycleGraph_four k
  have hU := isSSD_iff.mp hc hc1 hc2
    (by rw [Finset.sum_pair hadj.ne, Finset.sum_singleton]; exact heq)
  have hi : i ∈ ({k} : Finset (Fin 4)) := hU ▸ Finset.mem_insert_self i {j}
  have hj : j ∈ ({k} : Finset (Fin 4)) :=
    hU ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  rw [Finset.mem_singleton] at hi hj
  exact hadj.ne (hi.trans hj.symm)

private lemma cycleGraph_four_two_notMem {c : Fin 4 → ℕ+} (hc : IsSSD (cycleGraph 4) c)
    (hinj : Function.Injective (fun i : Fin 4 ↦ (c i : ℕ)))
    (hle5 : ∀ i : Fin 4, (c i : ℕ) ≤ 5) (h13 : 13 ≤ ∑ i : Fin 4, (c i : ℕ)) :
    2 ∉ Finset.univ.image (fun i : Fin 4 ↦ (c i : ℕ)) := by
  let S : Finset ℕ := Finset.univ.image (fun i : Fin 4 ↦ (c i : ℕ))
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hSsub : S ⊆ Finset.Icc 1 5 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨(c i).pos, hle5 i⟩
  intro h2
  rcases Finset.mem_image.mp h2 with ⟨i₂, _, hi2⟩
  have h1 : 1 ∈ S := by
    by_contra h1n
    have hS2 : S ⊆ Finset.Icc 2 5 := fun x hx ↦ by
      have hx' := Finset.mem_Icc.mp (hSsub hx)
      have hx1 : x ≠ 1 := fun h ↦ h1n (h ▸ hx)
      exact Finset.mem_Icc.mpr ⟨by omega, hx'.2⟩
    have hSc4 : (Finset.Icc 2 5).card = 4 := by decide
    have hSeq : S = Finset.Icc 2 5 := Finset.eq_of_subset_of_card_le hS2 (by omega)
    have h3 : 3 ∈ S := hSeq ▸ by decide
    have h4 : 4 ∈ S := hSeq ▸ by decide
    have h5 : 5 ∈ S := hSeq ▸ by decide
    rcases Finset.mem_image.mp h3 with ⟨i₃, _, hi3⟩
    rcases Finset.mem_image.mp h4 with ⟨i₄, _, hi4⟩
    rcases Finset.mem_image.mp h5 with ⟨i₅, _, hi5⟩
    have hnot23 : ¬ (cycleGraph 4).Adj i₂ i₃ := fun hadj ↦
      cycleGraph_four_pair_ne_single hc i₅ hadj (by omega)
    have hi23 : i₂ ≠ i₃ := fun h ↦ by subst h; omega
    have hi3_eq : i₃ = i₂ + 2 := eq_add_two_of_ne_of_not_cycleGraph_four_adj hi23 hnot23
    have hi5_adj : (cycleGraph 4).Adj i₂ i₅ := by
      refine cycleGraph_four_adj_of_ne_of_ne_add_two (fun h ↦ by subst h; omega) ?_
      intro h
      rw [← hi3_eq] at h
      subst h
      omega
    have hi4_adj : (cycleGraph 4).Adj i₃ i₄ := by
      refine cycleGraph_four_adj_of_ne_of_ne_add_two (fun h ↦ by subst h; omega) ?_
      intro h
      have hi32 : i₃ + 2 = i₂ := by
        rw [hi3_eq, add_assoc, show (2 + 2 : Fin 4) = 0 from rfl, add_zero]
      rw [hi32] at h
      subst h
      omega
    have hne_pairs : ({i₂, i₅} : Finset (Fin 4)) ≠ {i₃, i₄} := fun h ↦ by
      have hi2m : i₂ ∈ ({i₃, i₄} : Finset (Fin 4)) := h ▸ Finset.mem_insert_self i₂ {i₅}
      rw [Finset.mem_insert, Finset.mem_singleton] at hi2m
      rcases hi2m with heq | heq
      · subst heq; omega
      · subst heq; omega
    have hc1 : ((cycleGraph 4).induce (({i₂, i₅} : Finset (Fin 4)) : Set (Fin 4))).Connected := by
      have hset : (({i₂, i₅} : Finset (Fin 4)) : Set (Fin 4)) = {i₂, i₅} := by ext; simp
      rw [hset]
      exact (cycleGraph 4).induce_pair_connected_of_adj hi5_adj
    have hc2 : ((cycleGraph 4).induce (({i₃, i₄} : Finset (Fin 4)) : Set (Fin 4))).Connected := by
      have hset : (({i₃, i₄} : Finset (Fin 4)) : Set (Fin 4)) = {i₃, i₄} := by ext; simp
      rw [hset]
      exact (cycleGraph 4).induce_pair_connected_of_adj hi4_adj
    exact hne_pairs (isSSD_iff.mp hc hc1 hc2 (by
      rw [Finset.sum_pair hi5_adj.ne, Finset.sum_pair hi4_adj.ne]
      omega))
  have hSeqSum : ∑ x ∈ S, x = ∑ i : Fin 4, (c i : ℕ) :=
    Finset.sum_image (fun i _ j _ h ↦ hinj h)
  have hSsum13 : 13 ≤ ∑ x ∈ S, x := hSeqSum ▸ h13
  have hsumIcc : ∑ x ∈ Finset.Icc 1 5, x = 15 := by decide
  have hcomp : (Finset.Icc 1 5 \ S).card = 1 := by
    have := Finset.card_sdiff_of_subset hSsub
    have h5 : (Finset.Icc 1 5).card = 5 := by decide
    omega
  rcases Finset.card_eq_one.mp hcomp with ⟨missing, hmiss⟩
  have hmiss_val : ∑ x ∈ Finset.Icc 1 5, x = ∑ x ∈ S, x + missing := by
    rw [← Finset.sum_sdiff hSsub, hmiss, Finset.sum_singleton]
    omega
  have hm_le2 : missing ≤ 2 := by omega
  have hm_in : missing ∈ Finset.Icc 1 5 := by
    have : missing ∈ Finset.Icc 1 5 \ S := hmiss ▸ Finset.mem_singleton_self missing
    exact (Finset.mem_sdiff.mp this).1
  have hm1 : 1 ≤ missing := (Finset.mem_Icc.mp hm_in).1
  have hm_not : missing ∉ S := by
    have : missing ∈ Finset.Icc 1 5 \ S := hmiss ▸ Finset.mem_singleton_self missing
    exact (Finset.mem_sdiff.mp this).2
  rcases eq_or_lt_of_le hm_le2 with rfl | hlt1
  · exact hm_not h2
  · have : missing = 1 := by omega
    exact hm_not (this ▸ h1)

/-- Exact value `m(C_4) = 6`. -/
theorem minSSDMax_cycleGraph_four : minSSDMax (cycleGraph 4) = 6 := by
  refine le_antisymm ?_ ?_
  · exact isSSD_cycleGraph_four_witness.minSSDMax_le_of_forall_le fun i ↦ by fin_cases i <;> decide
  · refine le_minSSDMax_of_forall fun c hc ↦ ?_
    by_contra hlt
    have hle5 : ∀ i : Fin 4, (c i : ℕ) ≤ 5 := fun i ↦ by
      have := Finset.le_sup (f := fun v ↦ (c v : ℕ)) (Finset.mem_univ i)
      omega
    have hinj : Function.Injective (fun i : Fin 4 ↦ (c i : ℕ)) := by
      intro i j hij
      exact Finset.singleton_injective (isSSD_iff.mp hc (isConn_singleton_cycleGraph_four i)
        (isConn_singleton_cycleGraph_four j) (by simpa using hij))
    have h13 : 13 ≤ ∑ i : Fin 4, (c i : ℕ) :=
      minSSDTotal_cycleGraph_four ▸ hc.minSSDTotal_le
    let S : Finset ℕ := Finset.univ.image (fun i : Fin 4 ↦ (c i : ℕ))
    have hScard : S.card = 4 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hSsub : S ⊆ Finset.Icc 1 5 := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(c i).pos, hle5 i⟩
    have h2in : 2 ∉ S := cycleGraph_four_two_notMem hc hinj hle5 h13
    have hS_eq : S = {1, 3, 4, 5} := by
      have hSsub' : S ⊆ {1, 3, 4, 5} := fun x hx ↦ by
        have hx' := Finset.mem_Icc.mp (hSsub hx)
        have hx2 : x ≠ 2 := fun h ↦ h2in (h ▸ hx)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hc4 : ({1, 3, 4, 5} : Finset ℕ).card = 4 := by decide
      exact Finset.eq_of_subset_of_card_le hSsub' (by omega)
    have h1 : 1 ∈ S := hS_eq ▸ by decide
    have h3 : 3 ∈ S := hS_eq ▸ by decide
    have h4 : 4 ∈ S := hS_eq ▸ by decide
    have h5 : 5 ∈ S := hS_eq ▸ by decide
    rcases Finset.mem_image.mp h1 with ⟨i₁, _, hi1⟩
    rcases Finset.mem_image.mp h3 with ⟨i₃, _, hi3⟩
    rcases Finset.mem_image.mp h4 with ⟨i₄, _, hi4⟩
    rcases Finset.mem_image.mp h5 with ⟨i₅, _, hi5⟩
    have hadj13 : ¬ (cycleGraph 4).Adj i₁ i₃ := fun hadj ↦
      cycleGraph_four_pair_ne_single hc i₄ hadj (by omega)
    have hadj14 : ¬ (cycleGraph 4).Adj i₁ i₄ := fun hadj ↦
      cycleGraph_four_pair_ne_single hc i₅ hadj (by omega)
    have hi13 : i₁ ≠ i₃ := fun h ↦ by subst h; omega
    have hi14 : i₁ ≠ i₄ := fun h ↦ by subst h; omega
    have hi34 : i₃ ≠ i₄ := fun h ↦ by subst h; omega
    have h3eq : i₃ = i₁ + 2 := eq_add_two_of_ne_of_not_cycleGraph_four_adj hi13 hadj13
    have h4eq : i₄ = i₁ + 2 := eq_add_two_of_ne_of_not_cycleGraph_four_adj hi14 hadj14
    exact hi34 (h3eq.trans h4eq.symm)

end CycleFourOptimum

end Papers.arxiv_2507_10114
