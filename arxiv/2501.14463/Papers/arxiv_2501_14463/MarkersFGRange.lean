module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.MarkersFG

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repaired Range Lemmas and Finitely Generated Marker Theorem

This module formalizes the repaired range-marker lemmas, the multi-purpose `(B(r), B(37r))`-marker
proposition, and the finitely generated marker theorem from Section 3 (lines 720–921) of Barbieri,
Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly irreducible subshift on a
group"* (`arXiv:2501.14463v2`), under standard Lean axioms.

## Main declarations

* Pure-`ℕ` exponential dominance helpers: `two_pow_mul_pow_le_succ_pow`, `poly_lt_two_pow`, and
  `wordBall_card_le_pow`.
* Repaired range-marker lemmas: `lem_long_range_markers`,
  `lem_mid_range_markers_comm`, and
  `lem_short_range_markers_comm`.
* Multi-purpose marker proposition: `prop_non_overlapping_multiuso`.
* Finitely generated infinite groups: `thm_markers_for_G_fg`.

## Formalization Notes

See `Papers/arxiv_2501_14463/MarkersFG.lean` and `README.md#formalization-notes` for the five
Section 3 proof discrepancies in `main.tex:788-881` and their counterexamples.
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Pure-`ℕ` exponential dominance helpers -/

section NatGrowthHelpers

private theorem pow_add_mul_pow_le_succ_pow {C : ℕ} (hC : 1 ≤ C) :
    ∀ k : ℕ, C ^ k + k * C ^ (k - 1) ≤ (C + 1) ^ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := pow_add_mul_pow_le_succ_pow hC (k + 1)
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hmul : (C ^ (k + 1) + (k + 1) * C ^ k) * (C + 1) ≤ (C + 1) ^ (k + 2) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right (C + 1) ih
    have hexp : C ^ (k + 2) + (k + 2) * C ^ (k + 1) ≤
        (C ^ (k + 1) + (k + 1) * C ^ k) * (C + 1) := by
      have h1 : C ^ (k + 2) = C ^ (k + 1) * C := pow_succ C (k + 1)
      have h2 : C ^ (k + 1) = C ^ k * C := pow_succ C k
      rw [h1, h2]
      linarith [Nat.zero_le ((k + 1) * C ^ k)]
    exact hexp.trans hmul

private theorem two_mul_pow_le_succ_pow {C : ℕ} (hC : 1 ≤ C) :
    2 * C ^ C ≤ (C + 1) ^ C := by
  have h := pow_add_mul_pow_le_succ_pow hC C
  have hpow : C * C ^ (C - 1) = C ^ C := by
    cases C with
    | zero => omega
    | succ c => simp [pow_succ, mul_comm]
  linarith

/-- Exponential amplification `(1 + 1 / C)^m ≥ 2^t` whenever `C ≥ 1` and `C * t ≤ m`. -/
theorem two_pow_mul_pow_le_succ_pow {C m t : ℕ} (hC : 1 ≤ C) (hm : C * t ≤ m) :
    2 ^ t * C ^ m ≤ (C + 1) ^ m := by
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le hm
  calc 2 ^ t * C ^ (C * t + rem)
      = (2 * C ^ C) ^ t * C ^ rem := by rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ ((C + 1) ^ C) ^ t * C ^ rem :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (two_mul_pow_le_succ_pow hC) t)
    _ ≤ ((C + 1) ^ C) ^ t * (C + 1) ^ rem :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ C) rem)
    _ = (C + 1) ^ (C * t + rem) := by rw [← pow_mul, ← pow_add]

private theorem two_mul_succ_le_two_pow : ∀ {u : ℕ}, 3 ≤ u → 2 * (u + 1) ≤ 2 ^ u
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | u + 4, _ => by
    have ih := two_mul_succ_le_two_pow (u := u + 3) (by omega)
    have hstep : 2 * (u + 5) ≤ 2 * (2 * (u + 4)) := by omega
    calc 2 * (u + 5) ≤ 2 * (2 * (u + 4)) := hstep
      _ ≤ 2 * 2 ^ (u + 3) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (u + 4) := (pow_succ' 2 (u + 3)).symm

/-- Elementary polynomial-vs-exponential dominance in `ℕ`: for any `d, M : ℕ`,
`M * (t + 1) ^ d < 2 ^ t` holds for all sufficiently large `t`. -/
theorem poly_lt_two_pow :
    ∀ (d M : ℕ), ∃ T₀ : ℕ, ∀ t ≥ T₀, M * (t + 1) ^ d < 2 ^ t
  | 0, M => ⟨M + 1, fun t ht ↦ by
      have hlt : t < 2 ^ t := t.lt_two_pow_self
      simp only [pow_zero, mul_one]
      omega⟩
  | d + 1, M => by
    obtain ⟨T₁, hT₁⟩ := poly_lt_two_pow d (M * 2 ^ d)
    refine ⟨max (2 * T₁) 6, fun t ht ↦ ?_⟩
    have ht1 : T₁ ≤ t / 2 := by omega
    have hu3 : 3 ≤ t - t / 2 := by omega
    have hhalf1 : t + 1 ≤ 2 * (t / 2 + 1) := by omega
    have hhalf2 : t + 1 ≤ 2 * (t - t / 2 + 1) := by omega
    have hpow_le : M * (t + 1) ^ d < 2 ^ (t / 2) := by
      calc M * (t + 1) ^ d ≤ M * (2 * (t / 2 + 1)) ^ d :=
            Nat.mul_le_mul_left M (Nat.pow_le_pow_left hhalf1 d)
        _ = (M * 2 ^ d) * (t / 2 + 1) ^ d := by rw [mul_pow, mul_assoc]
        _ < 2 ^ (t / 2) := hT₁ (t / 2) ht1
    have hlin_le : t + 1 ≤ 2 ^ (t - t / 2) :=
      hhalf2.trans (two_mul_succ_le_two_pow hu3)
    have hpos : 0 < 2 ^ (t - t / 2) := by positivity
    calc M * (t + 1) ^ (d + 1) = (M * (t + 1) ^ d) * (t + 1) := by rw [pow_succ, mul_assoc]
      _ ≤ (M * (t + 1) ^ d) * 2 ^ (t - t / 2) := Nat.mul_le_mul_left _ hlin_le
      _ < 2 ^ (t / 2) * 2 ^ (t - t / 2) := Nat.mul_lt_mul_of_pos_right hpow_le hpos
      _ = 2 ^ t := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self t 2)]

/-- Trivial exponential upper bound `(Group.wordBall S r).card ≤ (1 + S.card) ^ r` for any
symmetric finite set `S`. -/
theorem wordBall_card_le_pow {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hS : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ r : ℕ, (Group.wordBall S r).card ≤ (1 + S.card) ^ r
  | 0 => by simp [Group.wordBall_zero]
  | r + 1 => by
    rw [Group.wordBall_add S r 1]
    have h1 : Group.wordBall S 1 ⊆ insert 1 S := by
      rw [Group.wordBall_one, Group.symmUnitFinset_def]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Finset.mem_insert_self 1 S
      · rcases Finset.mem_union.mp hxs with hs | hinv
        · exact Finset.mem_insert_of_mem hs
        · rcases Finset.mem_inv.mp hinv with ⟨u, hu, rfl⟩
          exact Finset.mem_insert_of_mem (hS u hu)
    have hcard1 : (Group.wordBall S 1).card ≤ 1 + S.card := by
      have hc := (Finset.card_le_card h1).trans (Finset.card_insert_le 1 S)
      omega
    calc (Group.wordBall S r * Group.wordBall S 1).card
        ≤ (Group.wordBall S r).card * (Group.wordBall S 1).card := Finset.card_mul_le
      _ ≤ (1 + S.card) ^ r * (1 + S.card) :=
          Nat.mul_le_mul (wordBall_card_le_pow S hS r) hcard1
      _ = (1 + S.card) ^ (r + 1) := (pow_succ (1 + S.card) r).symm

private theorem wordBall_pow_le_card {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) : ∀ m : ℕ, ∀ B : Finset G, (B ^ m * A).card ≤ B.card ^ m * A.card
  | 0, B => by simp
  | m + 1, B => by
    calc (B ^ (m + 1) * A).card = (B * (B ^ m * A)).card := by rw [pow_succ', mul_assoc]
      _ ≤ B.card * (B ^ m * A).card := Finset.card_mul_le
      _ ≤ B.card * (B.card ^ m * A.card) :=
          Nat.mul_le_mul_left _ (wordBall_pow_le_card A m B)
      _ = B.card ^ (m + 1) * A.card := by rw [pow_succ', mul_assoc]

private theorem wordBall_mul_eq {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (d : ℕ) :
    ∀ m : ℕ, (Group.wordBall S d) ^ m = Group.wordBall S (m * d)
  | 0 => by ext x; simp [Group.wordBall_zero, Finset.mem_one]
  | m + 1 => by
    rw [pow_succ', wordBall_mul_eq S d m, Nat.succ_mul, add_comm, Group.wordBall_add]

end NatGrowthHelpers

/-! ### 2. Repaired range lemmas, `prop_non_overlapping_multiuso`, and FG marker theorem -/

section FGMarkers

private theorem exists_nonOverlapping_wordRing_6_37 {G A : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (K W_R : Finset G)
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    (hKs : ∀ u ∈ K, u⁻¹ ∈ K) (hWR : IsRightFixWitness X K W_R)
    {k₀ : ℕ} (hMK : K ∪ W_R ⊆ Group.wordBall S k₀)
    {r : ℕ} (hr4 : 4 ≤ r) (hrk : 7 * k₀ ≤ r)
    (hdiam : ∃ z : G, 38 * r < Group.wordLength (S : Set G) z)
    (hcnt : (Group.wordBall S (38 * r)).card *
        (markerConst A (K ∪ W_R)) ^
          ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R)) <
      (markerConst A (K ∪ W_R) + 1) ^
        ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R))) :
    ∃ p₀ ∈ lang X (wordRing S (6 * r) (37 * r)),
      ∀ g ∈ Group.wordBall S (38 * r), g ∉ fixSubgroup X → ¬ IsGOverlapping g p₀ := by
  classical
  let F := wordRing S (6 * r) (37 * r)
  let M₀ := K ∪ W_R
  let C₀ := markerConst A M₀
  let m := (Group.wordBall S (r - 7 * k₀)).card / markerDivisor M₀
  let LF : Finset (F → A) := (finite_lang X F).toFinset
  obtain ⟨x₀, hx₀⟩ := hnt.nonempty
  have hLF_pos : 0 < LF.card := Finset.card_pos.mpr
    ⟨res F x₀, (Set.Finite.mem_toFinset _).mpr (res_mem_lang hx₀ F)⟩
  let Bad : Finset G := (Group.wordBall S (38 * r)).filter (fun g ↦ g ∉ fixSubgroup X)
  let Mg : G → Finset (F → A) := fun g ↦ LF.filter (fun p ↦ IsGOverlapping g p)
  by_contra hall
  push Not at hall
  have hcov : LF ⊆ Bad.biUnion Mg := fun p hp ↦ by
    have hpl : p ∈ lang X F := (Set.Finite.mem_toFinset _).mp hp
    obtain ⟨g, hgB, hgfix, hgov⟩ := hall p hpl
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hgB, hgfix⟩,
      Finset.mem_filter.mpr ⟨hp, hgov⟩⟩
  have hLF_le_sum : LF.card ≤ ∑ g ∈ Bad, (Mg g).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hLF_ncard : (lang X F).ncard = LF.card := by
    rw [← Set.ncard_coe_finset LF, Set.Finite.coe_toFinset]
  have hMg_bound : ∀ g ∈ Bad, (Mg g).card * (C₀ + 1) ^ m ≤ LF.card * C₀ ^ m := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgB, hgfix⟩
    have hb := ncard_isGOverlapping_wordRing_le S hS X K W_R hnt hSI hKs hWR hMK hr4 hrk
      hdiam hgB hgfix
    have hMg_ncard : (lang X F ∩ {p | IsGOverlapping g p}).ncard = (Mg g).card := by
      rw [← Set.ncard_coe_finset (Mg g)]
      congr 1; ext p; simp [Mg, LF]
    rwa [hMg_ncard, hLF_ncard] at hb
  have hBad_le : Bad.card ≤ (Group.wordBall S (38 * r)).card := Finset.card_filter_le _ _
  have hsum : LF.card * (C₀ + 1) ^ m ≤
      LF.card * ((Group.wordBall S (38 * r)).card * C₀ ^ m) := by
    calc LF.card * (C₀ + 1) ^ m ≤ (∑ g ∈ Bad, (Mg g).card) * (C₀ + 1) ^ m :=
          Nat.mul_le_mul_right _ hLF_le_sum
      _ = ∑ g ∈ Bad, (Mg g).card * (C₀ + 1) ^ m := Finset.sum_mul _ _ _
      _ ≤ ∑ _g ∈ Bad, LF.card * C₀ ^ m := Finset.sum_le_sum hMg_bound
      _ = Bad.card * (LF.card * C₀ ^ m) := by simp
      _ = LF.card * (Bad.card * C₀ ^ m) := by ring
      _ ≤ LF.card * ((Group.wordBall S (38 * r)).card * C₀ ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBad_le)
  have hlt : LF.card * ((Group.wordBall S (38 * r)).card * C₀ ^ m) <
      LF.card * (C₀ + 1) ^ m := Nat.mul_lt_mul_of_pos_left hcnt hLF_pos
  omega

/-- Repaired long-range marker lemma: under the binomial-flip
counting threshold, there exists a pattern on `wordRing S (6 * r) (37 * r)` that is
non-`g`-overlapping for all `g ∈ wordRing S (2 * r) (38 * r)`. -/
theorem lem_long_range_markers {G A : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (K W_R : Finset G)
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    (hKs : ∀ u ∈ K, u⁻¹ ∈ K) (hWR : IsRightFixWitness X K W_R)
    {k₀ : ℕ} (hMK : K ∪ W_R ⊆ Group.wordBall S k₀)
    {r : ℕ} (hr4 : 4 ≤ r) (hrk : 7 * k₀ ≤ r)
    (hdiam : ∃ z : G, 38 * r < Group.wordLength (S : Set G) z)
    (hcnt : (Group.wordBall S (38 * r)).card *
        (markerConst A (K ∪ W_R)) ^
          ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R)) <
      (markerConst A (K ∪ W_R) + 1) ^
        ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R))) :
    ∃ p ∈ lang X (wordRing S (6 * r) (37 * r)),
      ∀ g ∈ wordRing S (2 * r) (38 * r), ¬ IsGOverlapping g p := by
  obtain ⟨p₀, hp₀, hno⟩ := exists_nonOverlapping_wordRing_6_37 S hS X K W_R hnt hSI hKs hWR
    hMK hr4 hrk hdiam hcnt
  refine ⟨p₀, hp₀, fun g hg ↦ ?_⟩
  rw [mem_wordRing_iff_of_closure_eq_top hS.closure_eq_top] at hg
  have hgB : g ∈ Group.wordBall S (38 * r) :=
    Group.mem_wordBall_iff.mpr ⟨hS.closure_eq_top ▸ Subgroup.mem_top g, hg.2⟩
  have hgfix : g ∉ fixSubgroup X := fun hmem ↦ by
    have hgK : g ∈ K := lem_fix_subset_const hnt hSI hmem
    have hgB0 : g ∈ Group.wordBall S k₀ := hMK (Finset.mem_union_left _ hgK)
    have hle : Group.wordLength (S : Set G) g ≤ k₀ := (Group.mem_wordBall_iff.mp hgB0).2
    omega
  exact hno g hgB hgfix

/-- Abelian mid-range marker lemma (Lemma 3.12, repaired annulus
`wordRing S (r - 1) (5 * r)`): on a finitely generated abelian group `G`, there exists an
admissible pattern on `{g | r ≤ |g|_S ≤ 5 * r}` that is non-`g`-overlapping for all
`g ∈ B_S(2 * r) \ K ^ 3`. -/
theorem lem_mid_range_markers_comm {G A : Type*} [CommGroup G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (X : MulSubshift A G) (K : Finset G)
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    (hKs : ∀ u ∈ K, u⁻¹ ∈ K) {k r : ℕ} (hk : 1 ≤ k) (hKB : K ⊆ Group.wordBall S k)
    (hr : 3 * k + 1 ≤ r) (hdiam : ∃ z : G, 6 * r ≤ Group.wordLength (S : Set G) z) :
    ∃ p ∈ lang X (wordRing S (r - 1) (5 * r)),
      ∀ g ∈ Group.wordBall S (2 * r), g ∉ K ^ 3 → ¬ IsGOverlapping g p := by
  classical
  have hgen := hS.closure_eq_top
  have h1K : (1 : G) ∈ K := one_mem_of_isStronglyIrreducibleWith hnt hSI
  let D : Finset G := Group.wordBall S (2 * r) \ K ^ 3
  let sepPred : Finset G → Prop := fun U ↦
    ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∀ u ∈ K ^ 2, a * u ≠ b
  let cands : Finset (Finset G) := D.powerset.filter sepPred
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset D,
    fun _ ha ↦ absurd ha (Finset.notMem_empty _)⟩⟩
  obtain ⟨H, hHc, hHmax⟩ := cands.exists_max_image Finset.card hcands_ne
  have hHD : H ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hHc).1
  have hHsep : sepPred H := (Finset.mem_filter.mp hHc).2
  have hcov_D : ∀ g ∈ D, ∃ g' ∈ K ^ 2, g * g' ∈ H := by
    intro g hg
    by_cases hgH : g ∈ H
    · exact ⟨1, by rw [sq]; simpa using Finset.mul_mem_mul h1K h1K, by simpa using hgH⟩
    · by_contra hno
      push Not at hno
      have hsep' : sepPred (insert g H) := by
        intro a ha b hb hab u hu heq
        rcases Finset.mem_insert.mp ha with rfl | haH <;>
          rcases Finset.mem_insert.mp hb with rfl | hbH
        · exact hab rfl
        · exact hno u hu (heq ▸ hbH)
        · have hu' : u⁻¹ ∈ K ^ 2 := by
            rw [sq] at hu ⊢
            rcases Finset.mem_mul.mp hu with ⟨x, hx, y, hy, rfl⟩
            rw [mul_inv_rev]; exact Finset.mul_mem_mul (hKs y hy) (hKs x hx)
          exact hno u⁻¹ hu' (by rw [← heq]; group; exact haH)
        · exact hHsep a haH b hbH hab u hu heq
      have hmem' : insert g H ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hg hHD), hsep'⟩
      have hle := hHmax (insert g H) hmem'
      rw [Finset.card_insert_of_notMem hgH] at hle
      omega
  obtain ⟨x₀, hx₀⟩ := hnt.nonempty
  let q : (K ^ 2 : Finset G) → A := res (K ^ 2) x₀
  have hq : q ∈ lang X (K ^ 2) := res_mem_lang hx₀ (K ^ 2)
  obtain ⟨p_a, hp_a, p_b, hp_b, hp_ne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hnt
  let a₁ : A := p_a ⟨1, Finset.mem_singleton_self 1⟩
  let a₂ : A := p_b ⟨1, Finset.mem_singleton_self 1⟩
  have ha_ne : a₁ ≠ a₂ := hp_ne
  have hK2_sub : K ^ 2 ⊆ Group.wordBall S (2 * r) := fun u hu ↦ by
    rw [sq] at hu
    rcases Finset.mem_mul.mp hu with ⟨x, hx, y, hy, rfl⟩
    have hmem : x * y ∈ Group.wordBall S (k + k) :=
      (Group.wordBall_add S k k) ▸ Finset.mul_mem_mul (hKB hx) (hKB hy)
    exact Group.wordBall_mono (by omega) hmem
  have hex_pi : ∀ a : A, (fun _ : ({1} : Finset G) ↦ a) ∈ lang X {1} →
      ∃ p ∈ lang X (Group.wordBall S (2 * r)),
        patSub hK2_sub p = q ∧
        ∀ (h : G) (hh : h ∈ H), p ⟨h, (Finset.mem_sdiff.mp (hHD hh)).1⟩ = a := by
    intro a ha_lang
    let Supp : Option H → Finset G
      | none => K ^ 2
      | some h => {h.1}
    have hdisj : IsKDisjoint K Supp := by
      rw [isKDisjoint_iff]
      intro i j hij u hu s hs hus
      rcases i with _ | ⟨h₁, hh₁⟩ <;> rcases j with _ | ⟨h₂, hh₂⟩
      · exact hij rfl
      · rw [Finset.mem_singleton] at hus
        dsimp at hus
        have huK3 : u * s ∈ K ^ 3 := by rw [pow_succ]; exact Finset.mul_mem_mul hu hs
        exact (Finset.mem_sdiff.mp (hHD hh₂)).2 (hus ▸ huK3)
      · rw [Finset.mem_singleton] at hu
        dsimp at hu
        have hmem : h₁ ∈ K ^ 3 := by
          have h1 : h₁ = (u * s) * s⁻¹ := by rw [hu]; group
          rw [h1, pow_succ]; exact Finset.mul_mem_mul hus (hKs s hs)
        exact (Finset.mem_sdiff.mp (hHD hh₁)).2 hmem
      · rw [Finset.mem_singleton] at hu hus
        dsimp at hu hus
        have hne : h₁ ≠ h₂ := fun heq ↦ hij (by subst heq; rfl)
        have hsK2 : s ∈ K ^ 2 := by rw [sq]; simpa using Finset.mul_mem_mul hs h1K
        exact hHsep h₁ hh₁ h₂ hh₂ hne s hsK2 (by rw [← hu, hus])
    let pat : ∀ o : Option H, Supp o → A
      | none => q
      | some _ => fun _ ↦ a
    have hpat : ∀ o : Option H, pat o ∈ lang X (Supp o)
      | none => hq
      | some h => by
        obtain ⟨y, hy, hyres⟩ := mem_lang_iff.mp ha_lang
        refine mem_lang_iff.mpr ⟨leftShift h.1 y, mem_mulSubshift_leftShift_iff.mpr hy,
          funext fun u ↦ ?_⟩
        obtain hu : u.1 = h.1 := Finset.mem_singleton.mp u.2
        have hv := congrFun hyres ⟨1, Finset.mem_singleton_self 1⟩
        simp [pat, hu, ← hv]
    obtain ⟨z, hz, hzres⟩ := lem_k_irreducible_main hSI hnt.nonempty hdisj pat hpat
    refine ⟨res (Group.wordBall S (2 * r)) z, res_mem_lang hz _,
      by rw [patSub_res]; exact hzres none, fun h hh ↦ ?_⟩
    simpa [pat, res_apply] using
      congrFun (hzres (some ⟨h, hh⟩)) ⟨h, Finset.mem_singleton_self h⟩
  have ha₁_lang : (fun _ : ({1} : Finset G) ↦ a₁) ∈ lang X {1} := by
    convert hp_a using 1; funext u
    obtain rfl : u = ⟨1, Finset.mem_singleton_self 1⟩ := Subtype.ext (Finset.mem_singleton.mp u.2)
    rfl
  have ha₂_lang : (fun _ : ({1} : Finset G) ↦ a₂) ∈ lang X {1} := by
    convert hp_b using 1; funext u
    obtain rfl : u = ⟨1, Finset.mem_singleton_self 1⟩ := Subtype.ext (Finset.mem_singleton.mp u.2)
    rfl
  obtain ⟨p₁, hp₁, hp₁q, hp₁H⟩ := hex_pi a₁ ha₁_lang
  obtain ⟨p₂, hp₂, hp₂q, hp₂H⟩ := hex_pi a₂ ha₂_lang
  obtain ⟨z₀, hz₀⟩ := hdiam
  obtain ⟨w₆, hw₆⟩ := exists_wordLength_eq_of_le (z := z₀) hgen (m := 6 * r) hz₀
  obtain ⟨g₁, hg₁_len, hg₁w⟩ := exists_wordLength_split hgen w₆ (m := 3 * r) (by rw [hw₆]; omega)
  let g₂ : G := g₁ * w₆⁻¹
  have hg₂_len : Group.wordLength (S : Set G) g₂ = 3 * r := by
    have heq : g₂ = w₆⁻¹ * g₁ := mul_comm g₁ w₆⁻¹
    rw [heq, hg₁w, hw₆]
    omega
  have hg₁₂_dist : Group.wordLength (S : Set G) (g₁⁻¹ * g₂) = 6 * r := by
    have heq : g₁⁻¹ * g₂ = w₆⁻¹ := by dsimp [g₂]; group
    rw [heq, Group.wordLength_inv, hw₆]
  let F₁ : Finset G := g₁ • Group.wordBall S (2 * r)
  let F₂ : Finset G := g₂ • Group.wordBall S (2 * r)
  have hF₁_sub : F₁ ⊆ wordRing S (r - 1) (5 * r) := fun u hu ↦ by
    rcases Finset.mem_smul_finset.mp hu with ⟨b, hb, rfl⟩
    have hbl := (Group.mem_wordBall_iff.mp hb).2
    rw [smul_eq_mul, mem_wordRing_iff_of_closure_eq_top hgen]
    have h1 := wordLength_sub_le_mul_left hgen g₁ b
    have h2 := Group.wordLength_mul_le hgen g₁ b
    omega
  have hF₂_sub : F₂ ⊆ wordRing S (r - 1) (5 * r) := fun u hu ↦ by
    rcases Finset.mem_smul_finset.mp hu with ⟨b, hb, rfl⟩
    have hbl := (Group.mem_wordBall_iff.mp hb).2
    rw [smul_eq_mul, mem_wordRing_iff_of_closure_eq_top hgen]
    have h1 := wordLength_sub_le_mul_left hgen g₂ b
    have h2 := Group.wordLength_mul_le hgen g₂ b
    omega
  have hF_disj : ∀ u ∈ F₁, ∀ s ∈ K, u * s ∉ F₂ := by
    intro u hu s hs hmem
    rcases Finset.mem_smul_finset.mp hu with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_smul_finset.mp hmem with ⟨b₂, hb₂, heq⟩
    simp only [smul_eq_mul] at heq
    have hb₁l := (Group.mem_wordBall_iff.mp hb₁).2
    have hb₂l := (Group.mem_wordBall_iff.mp hb₂).2
    have hsl := (Group.mem_wordBall_iff.mp (hKB hs)).2
    have hrel : g₁⁻¹ * g₂ = b₁ * s * b₂⁻¹ := by
      calc g₁⁻¹ * g₂ = g₁⁻¹ * (g₂ * b₂) * b₂⁻¹ := by group
        _ = g₁⁻¹ * (g₁ * b₁ * s) * b₂⁻¹ := by rw [← heq]
        _ = b₁ * s * b₂⁻¹ := by group
    have hub : Group.wordLength (S : Set G) (b₁ * s * b₂⁻¹) ≤ 4 * r + k := by
      have h1 := Group.wordLength_mul_le hgen (b₁ * s) b₂⁻¹
      have h2 := Group.wordLength_mul_le hgen b₁ s
      rw [Group.wordLength_inv] at h1
      omega
    rw [← hrel, hg₁₂_dist] at hub
    omega
  have hsp₁ : shiftPat g₁ p₁ ∈ lang X F₁ := shiftPat_mem_lang_iff.mpr hp₁
  have hsp₂ : shiftPat g₂ p₂ ∈ lang X F₂ := shiftPat_mem_lang_iff.mpr hp₂
  obtain ⟨z, hzX, hz₁, hz₂⟩ := isStronglyIrreducibleWith_iff.mp hSI F₁ F₂ hF_disj _ hsp₁ _ hsp₂
  refine ⟨res (wordRing S (r - 1) (5 * r)) z, res_mem_lang hzX _, fun g hgB hgK3 hover ↦ ?_⟩
  have hgD : g ∈ D := Finset.mem_sdiff.mpr ⟨hgB, hgK3⟩
  obtain ⟨g', hg'K2, hgg'H⟩ := hcov_D g hgD
  have hgg'B : g * g' ∈ Group.wordBall S (2 * r) := (Finset.mem_sdiff.mp (hHD hgg'H)).1
  have hg'B : g' ∈ Group.wordBall S (2 * r) := hK2_sub hg'K2
  have hnonov : ∀ (gi : G) (pi : Group.wordBall S (2 * r) → A)
      (hsub : gi • Group.wordBall S (2 * r) ⊆ wordRing S (r - 1) (5 * r)),
      res (gi • Group.wordBall S (2 * r)) z = shiftPat gi pi →
      pi ⟨g * g', hgg'B⟩ ≠ pi ⟨g', hg'B⟩ → False := by
    intro gi pi hsub hzgi hne
    have hp_sub : patSub hsub (res (wordRing S (r - 1) (5 * r)) z) = shiftPat gi pi := by
      rw [patSub_res, hzgi]
    have hov_gi : IsGOverlapping g (shiftPat gi pi) := by
      rw [← hp_sub]; exact obs_monotony_of_overlappings hsub hover
    have hm1 : gi * (g * g') ∈ gi • Group.wordBall S (2 * r) :=
      Finset.mem_smul_finset.mpr ⟨g * g', hgg'B, rfl⟩
    have heq_comm : g⁻¹ * (gi * (g * g')) = gi * g' := by
      rw [mul_comm gi (g * g'), mul_assoc g g' gi, inv_mul_cancel_left, mul_comm g' gi]
    have hm2 : g⁻¹ * (gi * (g * g')) ∈ gi • Group.wordBall S (2 * r) := by
      rw [heq_comm]; exact Finset.mem_smul_finset.mpr ⟨g', hg'B, rfl⟩
    have hev := isGOverlapping_iff.mp hov_gi (gi * (g * g')) hm1 hm2
    have hev1 : shiftPat gi pi ⟨gi * (g * g'), hm1⟩ = pi ⟨g * g', hgg'B⟩ :=
      shiftPat_apply_mul gi pi ⟨g * g', hgg'B⟩ hm1
    have heq_arg : (⟨g⁻¹ * (gi * (g * g')), hm2⟩ : ↥(gi • Group.wordBall S (2 * r))) =
        ⟨gi * g', Finset.mem_smul_finset.mpr ⟨g', hg'B, rfl⟩⟩ :=
      Subtype.ext heq_comm
    rw [hev1, heq_arg, shiftPat_apply_mul gi pi ⟨g', hg'B⟩
      (Finset.mem_smul_finset.mpr ⟨g', hg'B, rfl⟩)] at hev
    exact hne hev
  by_cases hqa : q ⟨g', hg'K2⟩ ≠ a₁
  · apply hnonov g₁ p₁ hF₁_sub hz₁
    rw [hp₁H (g * g') hgg'H]
    have h1 := congrFun hp₁q ⟨g', hg'K2⟩
    simp only [patSub_apply] at h1
    rw [h1]
    exact hqa.symm
  · push Not at hqa
    apply hnonov g₂ p₂ hF₂_sub hz₂
    rw [hp₂H (g * g') hgg'H]
    have h1 := congrFun hp₂q ⟨g', hg'K2⟩
    simp only [patSub_apply] at h1
    rw [h1, hqa]
    exact ha_ne.symm

/-- Abelian short-range marker lemma: on a finitely generated
abelian group `G`, there exists an admissible pattern on `Group.wordBall S (8 * k * (K ^ 3).card)`
that is non-`g`-overlapping for all `g ∈ K ^ 3 \ fixSubgroup X`. -/
theorem lem_short_range_markers_comm {G A : Type*} [CommGroup G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    (X : MulSubshift A G) (K : Finset G)
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    {k : ℕ} (_ : 1 ≤ k) (hKB : K ⊆ Group.wordBall S k)
    (hdiam : ∃ z : G, 8 * k * (K ^ 3).card ≤ Group.wordLength (S : Set G) z) :
    ∃ p ∈ lang X (Group.wordBall S (8 * k * (K ^ 3).card)),
      ∀ g ∈ K ^ 3, g ∉ fixSubgroup X → ¬ IsGOverlapping g p := by
  classical
  have hgen := hS.closure_eq_top
  have h1K : (1 : G) ∈ K := one_mem_of_isStronglyIrreducibleWith hnt hSI
  have h1K3 : (1 : G) ∈ K ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
    simpa using Finset.mul_mem_mul (Finset.mul_mem_mul h1K h1K) h1K
  have hK3_sub : K ^ 3 ⊆ Group.wordBall S (3 * k) := by
    intro u hu
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq] at hu
    rcases Finset.mem_mul.mp hu with ⟨ab, hab, c, hc, rfl⟩
    rcases Finset.mem_mul.mp hab with ⟨a, ha, b, hb, rfl⟩
    have h12 : a * b ∈ Group.wordBall S (k + k) :=
      (Group.wordBall_add S k k) ▸ Finset.mul_mem_mul (hKB ha) (hKB hb)
    have h123 : a * b * c ∈ Group.wordBall S ((k + k) + k) :=
      (Group.wordBall_add S (k + k) k) ▸ Finset.mul_mem_mul h12 (hKB hc)
    exact Group.wordBall_mono (by omega) h123
  have hrf_eq : rightFixSubgroup X = fixSubgroup X :=
    eq_fixSubgroup_of_forall_conj_mem_rightFixSubgroup fun a ha w ↦ by
      have hcomm : w⁻¹ * a * w = a := by rw [mul_comm w⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]
      rwa [hcomm]
  let B := (K ^ 3).filter (fun g ↦ g ∉ fixSubgroup X)
  obtain ⟨n, ⟨eB⟩⟩ := Finite.exists_equiv_fin ↥B
  have hn_le : n ≤ (K ^ 3).card := by
    have hcard : B.card = n := by simpa using Fintype.card_congr eB
    rw [← hcard]; exact Finset.card_filter_le _ _
  obtain ⟨z₀, hz₀⟩ := hdiam
  have hex_hi : ∀ i : Fin n, ∃ h : G, Group.wordLength (S : Set G) h = 8 * k * i.1 :=
    fun i ↦ exists_wordLength_eq_of_le (z := z₀) hgen (m := 8 * k * i.1) (by
      have hi1 : i.1 ≤ (K ^ 3).card := le_trans (Nat.le_of_lt i.2) hn_le
      exact le_trans (Nat.mul_le_mul_left (8 * k) hi1) hz₀)
  let h_at : Fin n → G := fun i ↦ (hex_hi i).choose
  have hh_len : ∀ i : Fin n, Group.wordLength (S : Set G) (h_at i) = 8 * k * i.1 :=
    fun i ↦ (hex_hi i).choose_spec
  have hh_dist : ∀ i j : Fin n, i ≠ j →
      8 * k ≤ Group.wordLength (S : Set G) ((h_at i)⁻¹ * h_at j) := by
    intro i j hij
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Group.wordLength_mul_le hgen (h_at i) ((h_at i)⁻¹ * h_at j)
      have heq : h_at i * ((h_at i)⁻¹ * h_at j) = h_at j := mul_inv_cancel_left _ _
      rw [heq, hh_len i, hh_len j] at h1
      have hgap : 8 * k * i.1 + 8 * k ≤ 8 * k * j.1 := by
        calc 8 * k * i.1 + 8 * k = 8 * k * (i.1 + 1) := by ring
          _ ≤ 8 * k * j.1 := Nat.mul_le_mul_left _ hlt
      omega
    · have h1 := Group.wordLength_mul_le hgen (h_at j) ((h_at i)⁻¹ * h_at j)⁻¹
      have heq : h_at j * ((h_at i)⁻¹ * h_at j)⁻¹ = h_at i := by
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
      rw [heq, Group.wordLength_inv, hh_len i, hh_len j] at h1
      have hgap : 8 * k * j.1 + 8 * k ≤ 8 * k * i.1 := by
        calc 8 * k * j.1 + 8 * k = 8 * k * (j.1 + 1) := by ring
          _ ≤ 8 * k * i.1 := Nat.mul_le_mul_left _ hgt
      omega
  have hex_xi : ∀ i : Fin n, ∃ x ∈ X, x (eB.symm i).1 ≠ x 1 := by
    intro i
    have hnot : (eB.symm i).1 ∉ rightFixSubgroup X := by
      rw [hrf_eq]; exact (Finset.mem_filter.mp (eB.symm i).2).2
    rw [mem_rightFixSubgroup_iff] at hnot
    push Not at hnot
    exact hnot
  let x_at : Fin n → G → A := fun i ↦ (hex_xi i).choose
  have hx_mem : ∀ i : Fin n, x_at i ∈ X := fun i ↦ (hex_xi i).choose_spec.1
  have hx_ne : ∀ i : Fin n, x_at i (eB.symm i).1 ≠ x_at i 1 := fun i ↦ (hex_xi i).choose_spec.2
  let Supp : Fin n → Finset G := fun i ↦ h_at i • (K ^ 3)
  have hSupp_sub : ∀ i : Fin n, Supp i ⊆ Group.wordBall S (8 * k * (K ^ 3).card) := by
    intro i u hu
    rcases Finset.mem_smul_finset.mp hu with ⟨v, hv, rfl⟩
    rw [smul_eq_mul, Group.mem_wordBall_iff]
    refine ⟨hgen ▸ Subgroup.mem_top _, ?_⟩
    have hvl := (Group.mem_wordBall_iff.mp (hK3_sub hv)).2
    have hmul := Group.wordLength_mul_le hgen (h_at i) v
    rw [hh_len i] at hmul
    have hi1 : i.1 + 1 ≤ (K ^ 3).card := le_trans i.2 hn_le
    have hbd : 8 * k * i.1 + 3 * k ≤ 8 * k * (K ^ 3).card := by
      calc 8 * k * i.1 + 3 * k ≤ 8 * k * i.1 + 8 * k := by omega
        _ = 8 * k * (i.1 + 1) := by ring
        _ ≤ 8 * k * (K ^ 3).card := Nat.mul_le_mul_left _ hi1
    omega
  have hdisj : IsKDisjoint K Supp := by
    rw [isKDisjoint_iff]
    intro i j hij u₁ hu₁ s hs hu₂
    rcases Finset.mem_smul_finset.mp hu₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_smul_finset.mp hu₂ with ⟨v₂, hv₂, heq⟩
    simp only [smul_eq_mul] at heq
    have hv₁l := (Group.mem_wordBall_iff.mp (hK3_sub hv₁)).2
    have hv₂l := (Group.mem_wordBall_iff.mp (hK3_sub hv₂)).2
    have hsl := (Group.mem_wordBall_iff.mp (hKB hs)).2
    have hrel : (h_at i)⁻¹ * h_at j = v₁ * s * v₂⁻¹ := by
      calc (h_at i)⁻¹ * h_at j = (h_at i)⁻¹ * (h_at j * v₂) * v₂⁻¹ := by group
        _ = (h_at i)⁻¹ * (h_at i * v₁ * s) * v₂⁻¹ := by rw [← heq]
        _ = v₁ * s * v₂⁻¹ := by group
    have h1 := Group.wordLength_mul_le hgen (v₁ * s) v₂⁻¹
    have h2 := Group.wordLength_mul_le hgen v₁ s
    rw [Group.wordLength_inv] at h1
    have hlow := hh_dist i j hij
    rw [hrel] at hlow
    omega
  let pat : ∀ i : Fin n, Supp i → A := fun i ↦ shiftPat (h_at i) (res (K ^ 3) (x_at i))
  have hpat : ∀ i : Fin n, pat i ∈ lang X (Supp i) := fun i ↦
    shiftPat_mem_lang_iff.mpr (res_mem_lang (hx_mem i) _)
  obtain ⟨z, hzX, hz_res⟩ := lem_k_irreducible_main hSI hnt.nonempty hdisj pat hpat
  let WB := Group.wordBall S (8 * k * (K ^ 3).card)
  refine ⟨res WB z, res_mem_lang hzX WB, fun g hgK3 hgfix hover ↦ ?_⟩
  have hgB : g ∈ B := Finset.mem_filter.mpr ⟨hgK3, hgfix⟩
  let i : Fin n := eB ⟨g, hgB⟩
  have hgi : (eB.symm i).1 = g := by simp [i]
  have hm1_supp : h_at i * g ∈ Supp i := Finset.mem_smul_finset.mpr ⟨g, hgK3, rfl⟩
  have hm2_supp : h_at i * 1 ∈ Supp i := Finset.mem_smul_finset.mpr ⟨1, h1K3, rfl⟩
  have hm1 : h_at i * g ∈ WB := hSupp_sub i hm1_supp
  have hcomm_ig : g⁻¹ * (h_at i * g) = h_at i * 1 := by
    rw [mul_comm (h_at i) g, inv_mul_cancel_left, mul_one]
  have hm2 : g⁻¹ * (h_at i * g) ∈ WB := by rw [hcomm_ig]; exact hSupp_sub i hm2_supp
  have hev := isGOverlapping_iff.mp hover (h_at i * g) hm1 hm2
  simp only [res_apply] at hev
  have hz1 : z (h_at i * g) = x_at i g := by
    have h1 := congrFun (hz_res i) ⟨h_at i * g, hm1_supp⟩
    simp only [res_apply, pat] at h1
    rw [h1, shiftPat_apply_mul (h_at i) (res (K ^ 3) (x_at i)) ⟨g, hgK3⟩ hm1_supp, res_apply]
  have hz2 : z (g⁻¹ * (h_at i * g)) = x_at i 1 := by
    rw [hcomm_ig]
    have h1 := congrFun (hz_res i) ⟨h_at i * 1, hm2_supp⟩
    simp only [res_apply, pat] at h1
    rw [h1, shiftPat_apply_mul (h_at i) (res (K ^ 3) (x_at i)) ⟨1, h1K3⟩ hm2_supp, res_apply]
  rw [hz1, hz2, ← hgi] at hev
  exact hx_ne i hev

/-- Repaired multi-purpose `(B(r), B(37r))`-marker proposition: applies to both finite and
infinite finitely generated
groups endowed with a symmetric generating set `S`. -/
theorem prop_non_overlapping_multiuso {G A : Type*} [Group G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (K W_R : Finset G)
    (hnt : IsNonTrivialSubshift X) (hSI : IsStronglyIrreducibleWith X K)
    (hKs : ∀ u ∈ K, u⁻¹ ∈ K) (hWR : IsRightFixWitness X K W_R)
    {k₀ : ℕ} (hMK : K ∪ W_R ⊆ Group.wordBall S k₀)
    {r : ℕ} (hr4 : 4 ≤ r) (hrk : 7 * k₀ ≤ r)
    (hdiam : ∃ z : G, 38 * r < Group.wordLength (S : Set G) z)
    (hcnt : (Group.wordBall S (38 * r)).card *
        (markerConst A (K ∪ W_R)) ^
          ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R)) <
      (markerConst A (K ∪ W_R) + 1) ^
        ((Group.wordBall S (r - 7 * k₀)).card / markerDivisor (K ∪ W_R))) :
    ∃ p : finsetSdiff (Group.wordBall S (37 * r)) (Group.wordBall S r) → A,
      IsMarker X (Group.wordBall S r) (Group.wordBall S (37 * r)) p := by
  have hgen := hS.closure_eq_top
  obtain ⟨p₀, hp₀, hno⟩ := exists_nonOverlapping_wordRing_6_37 S hS X K W_R hnt hSI hKs hWR
    hMK hr4 hrk hdiam hcnt
  obtain ⟨z, hzX, rfl⟩ := mem_lang_iff.mp hp₀
  have hsub : wordRing S (6 * r) (37 * r) ⊆
      finsetSdiff (Group.wordBall S (37 * r)) (Group.wordBall S r) := by
    intro x hx
    rw [mem_wordRing_iff_of_closure_eq_top hgen] at hx
    rw [mem_finsetSdiff, Group.mem_wordBall_iff, Group.mem_wordBall_iff]
    refine ⟨⟨hgen ▸ Subgroup.mem_top x, hx.2⟩, fun hxr ↦ ?_⟩
    have := hxr.2
    omega
  have hssub : Group.wordBall S r ⊂ Group.wordBall S (37 * r) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Group.wordBall_mono (by omega), fun heq ↦ ?_⟩
    obtain ⟨z₀, hz₀⟩ := hdiam
    obtain ⟨w, hw⟩ := exists_wordLength_eq_of_le (z := z₀) hgen (m := 37 * r) (by omega)
    have hw37 : w ∈ Group.wordBall S (37 * r) :=
      Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top w, by omega⟩
    rw [← heq, Group.mem_wordBall_iff] at hw37
    omega
  let D := finsetSdiff (Group.wordBall S (37 * r)) (Group.wordBall S r)
  refine ⟨res D z, isMarker_iff.mpr ⟨hssub, res_mem_lang hzX D, ?_⟩⟩
  rintro g ⟨w, hw, y, hy, rfl⟩ hgfix
  have hwl := (Group.mem_wordBall_iff.mp hw).2
  have hyl := (Group.mem_wordBall_iff.mp hy).2
  have hgB : w * y⁻¹ ∈ Group.wordBall S (38 * r) := by
    rw [Group.mem_wordBall_iff]
    refine ⟨hgen ▸ Subgroup.mem_top _, ?_⟩
    have hmul := Group.wordLength_mul_le hgen w y⁻¹
    rw [Group.wordLength_inv] at hmul
    omega
  have hnot₀ : ¬ IsGOverlapping (w * y⁻¹) (patSub hsub (res D z)) := by
    rw [patSub_res]
    exact hno (w * y⁻¹) hgB hgfix
  exact not_isGOverlapping_of_patSub hsub hnot₀

private theorem exists_wordLength_gt_of_infinite {G : Type*} [Group G] [Infinite G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (N : ℕ) :
    ∃ z : G, N < Group.wordLength (S : Set G) z := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (Group.wordBall S N)
  refine ⟨z, ?_⟩
  by_contra hle
  push Not at hle
  exact hz (Group.mem_wordBall_iff.mpr ⟨hS.closure_eq_top ▸ Subgroup.mem_top z, hle⟩)

private theorem card_wordBall_ge_succ_of_infinite {G : Type*} [Group G] [Infinite G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (R : ℕ) :
    R + 1 ≤ (Group.wordBall S R).card := by
  obtain ⟨z, hz⟩ := exists_wordLength_gt_of_infinite S hS R
  have hex : ∀ j ∈ Finset.range (R + 1), ∃ w ∈ Group.wordBall S R,
      Group.wordLength (S : Set G) w = j := by
    intro j hj
    have hjR : j ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨w, hw⟩ := exists_wordLength_eq_of_le (z := z) hS.closure_eq_top (m := j) (by omega)
    exact ⟨w, Group.mem_wordBall_iff.mpr ⟨hS.closure_eq_top ▸ Subgroup.mem_top w, hw ▸ hjR⟩, hw⟩
  let f : ℕ → G := fun j ↦ if hj : j ∈ Finset.range (R + 1) then (hex j hj).choose else 1
  have hf_maps : Set.MapsTo f (Finset.range (R + 1) : Set ℕ) (Group.wordBall S R : Set G) := by
    intro j hj
    have hj' : j ∈ Finset.range (R + 1) := hj
    dsimp [f]
    rw [dite_eq_left hj']
    exact (hex j hj').choose_spec.1
  have hf_inj : Set.InjOn f (Finset.range (R + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i ∈ Finset.range (R + 1) := hi
    have hj' : j ∈ Finset.range (R + 1) := hj
    have hli : Group.wordLength (S : Set G) (f i) = i := by
      dsimp [f]
      rw [dite_eq_left hi']
      exact (hex i hi').choose_spec.2
    have hlj : Group.wordLength (S : Set G) (f j) = j := by
      dsimp [f]
      rw [dite_eq_left hj']
      exact (hex j hj').choose_spec.2
    rw [← hli, ← hlj, hij]
  simpa using Finset.card_le_card_of_injOn f hf_maps hf_inj

/-- Finitely generated marker theorem: every nonempty strongly irreducible subshift `X`
on a finitely generated infinite group `G` admits `(B_S(r), B_S(37r))`-markers for all sufficiently
large radii `r`. -/
theorem thm_markers_for_G_fg {G A : Type*} [Group G] [Infinite G] [DecidableEq G]
    (S : Finset G) (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (X : MulSubshift A G) (hne : (X : Set (G → A)).Nonempty) (hSI : IsStronglyIrreducible X) :
    ∃ R₀ : ℕ, ∀ r ≥ R₀,
      ∃ p : finsetSdiff (Group.wordBall S (37 * r)) (Group.wordBall S r) → A,
        IsMarker X (Group.wordBall S r) (Group.wordBall S (37 * r)) p := by
  classical
  have hgen := hS.closure_eq_top
  by_cases hsub : (X : Set (G → A)).Subsingleton
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨1, fun r hr ↦ ?_⟩
    obtain ⟨z, hz⟩ := exists_wordLength_gt_of_infinite S hS (37 * r)
    obtain ⟨w, hw⟩ := exists_wordLength_eq_of_le (z := z) hgen (m := 37 * r) (by omega)
    have hssub : Group.wordBall S r ⊂ Group.wordBall S (37 * r) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Group.wordBall_mono (by omega), fun heq ↦ ?_⟩
      have hw37 : w ∈ Group.wordBall S (37 * r) :=
        Group.mem_wordBall_iff.mpr ⟨hgen ▸ Subgroup.mem_top w, by omega⟩
      rw [← heq, Group.mem_wordBall_iff] at hw37
      omega
    refine ⟨res (finsetSdiff (Group.wordBall S (37 * r)) (Group.wordBall S r)) x₀,
      isMarker_iff.mpr ⟨hssub, res_mem_lang hx₀ _, fun g _ hgfix ↦ False.elim (hgfix ?_)⟩⟩
    rw [fixSubgroup_eq_top_of_subsingleton hsub]
    exact Subgroup.mem_top g
  · have hnt : IsNonTrivialSubshift X := by
      rw [Set.not_subsingleton_iff] at hsub
      rcases hsub with ⟨x₁, hx₁, x₂, hx₂, hne12⟩
      exact isNonTrivialSubshift_iff.mpr ⟨x₁, hx₁, x₂, hx₂, hne12⟩
    obtain ⟨K₀, hSI₀⟩ := isStronglyIrreducible_iff.mp hSI
    let K : Finset G := insert 1 (K₀ ∪ K₀⁻¹)
    have hSIK : IsStronglyIrreducibleWith X K :=
      hSI₀.mono (fun u hu ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
    have hKs : ∀ u ∈ K, u⁻¹ ∈ K := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp [K]
      · rcases Finset.mem_union.mp hu' with hu0 | huinv
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inv.mpr (by simpa)))
        · rcases Finset.mem_inv.mp huinv with ⟨v, hv, rfl⟩
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simpa using hv))
    obtain ⟨W_R, hWR, _, _⟩ := exists_rightFixWitness_wordBall hS hnt hSIK
    let M₀ : Finset G := K ∪ W_R
    let k₀ : ℕ := max 1 (M₀.sup (Group.wordLength (S : Set G)))
    have hMK : K ∪ W_R ⊆ Group.wordBall S k₀ := by
      intro u hu
      rw [Group.mem_wordBall_iff]
      exact ⟨hgen ▸ Subgroup.mem_top u,
        le_trans (Finset.le_sup (f := Group.wordLength (S : Set G)) hu) (le_max_right _ _)⟩
    let C₀ : ℕ := markerConst A M₀
    let D₀ : ℕ := markerDivisor M₀
    have h1M₀ : (1 : G) ∈ M₀ := Finset.mem_union_left _ (Finset.mem_insert_self 1 _)
    have hM₀_pos : 1 ≤ M₀.card := Finset.card_pos.mpr ⟨1, h1M₀⟩
    have hA_pos : 1 ≤ Nat.card A := by
      obtain ⟨x₀, _⟩ := hne
      have : Nonempty A := ⟨x₀ 1⟩
      exact Nat.succ_le_of_lt Nat.card_pos
    have hC₀_pos : 1 ≤ C₀ := by
      dsimp [C₀]; rw [markerConst_def]
      exact Nat.one_le_pow _ _ hA_pos
    have hD₀_pos : 1 ≤ D₀ := by
      dsimp [D₀]; rw [markerDivisor_def]
      have h1 : 0 < M₀.card ^ 16 := Nat.one_le_pow _ _ hM₀_pos
      exact Nat.mul_pos (Nat.mul_pos (by omega) h1) (by omega)
    let M_coeff : ℕ := (Group.wordBall S (266 * k₀)).card * (D₀ * C₀) ^ 38
    obtain ⟨T₀, hT₀⟩ := poly_lt_two_pow 38 M_coeff
    refine ⟨max 4 (7 * k₀ + D₀ * C₀ * T₀), fun r hr ↦ ?_⟩
    have hr4 : 4 ≤ r := le_trans (le_max_left _ _) hr
    have hrk_big : 7 * k₀ + D₀ * C₀ * T₀ ≤ r := le_trans (le_max_right _ _) hr
    have hrk : 7 * k₀ ≤ r := by omega
    obtain ⟨z_diam, hz_diam⟩ := exists_wordLength_gt_of_infinite S hS (38 * r)
    let b : ℕ := (Group.wordBall S (r - 7 * k₀)).card
    let m : ℕ := b / D₀
    let t : ℕ := m / C₀
    have hb_ge : D₀ * C₀ * T₀ + 1 ≤ b := by
      have hcard := card_wordBall_ge_succ_of_infinite S hS (r - 7 * k₀)
      omega
    have hDC_pos : 0 < D₀ * C₀ := Nat.mul_pos hD₀_pos hC₀_pos
    have ht_eq : t = b / (D₀ * C₀) := Nat.div_div_eq_div_mul b D₀ C₀
    have ht_ge : T₀ ≤ t := by
      rw [ht_eq]
      exact (Nat.le_div_iff_mul_le hDC_pos).mpr (by linarith)
    have hb_le : b ≤ (D₀ * C₀) * (t + 1) := by
      rw [ht_eq]
      have hlt : b < (b / (D₀ * C₀) + 1) * (D₀ * C₀) :=
        (Nat.div_lt_iff_lt_mul hDC_pos).mp (Nat.lt_succ_self _)
      linarith
    have hball38 : (Group.wordBall S (38 * r)).card ≤ M_coeff * (t + 1) ^ 38 := by
      have hsplit_r : 38 * r = 38 * (r - 7 * k₀) + 266 * k₀ := by omega
      have hsub_ball : Group.wordBall S (38 * r) =
          (Group.wordBall S (r - 7 * k₀)) ^ 38 * Group.wordBall S (266 * k₀) := by
        rw [hsplit_r, Group.wordBall_add, wordBall_mul_eq]
      calc (Group.wordBall S (38 * r)).card
          = ((Group.wordBall S (r - 7 * k₀)) ^ 38 * Group.wordBall S (266 * k₀)).card := by
            rw [hsub_ball]
        _ ≤ b ^ 38 * (Group.wordBall S (266 * k₀)).card := wordBall_pow_le_card _ 38 _
        _ ≤ ((D₀ * C₀) * (t + 1)) ^ 38 * (Group.wordBall S (266 * k₀)).card :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb_le 38)
        _ = M_coeff * (t + 1) ^ 38 := by dsimp [M_coeff]; ring
    have hpoly : (Group.wordBall S (38 * r)).card < 2 ^ t :=
      lt_of_le_of_lt hball38 (hT₀ t ht_ge)
    have hm_ge : C₀ * t ≤ m := Nat.mul_div_le m C₀
    have hexp : 2 ^ t * C₀ ^ m ≤ (C₀ + 1) ^ m := two_pow_mul_pow_le_succ_pow hC₀_pos hm_ge
    have hC₀m_pos : 0 < C₀ ^ m := by positivity
    have hcnt : (Group.wordBall S (38 * r)).card * C₀ ^ m < (C₀ + 1) ^ m :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpoly hC₀m_pos) hexp
    exact prop_non_overlapping_multiuso S hS X K W_R hnt hSIK hKs hWR hMK hr4 hrk
      ⟨z_diam, hz_diam⟩ hcnt

end FGMarkers

end Papers.arxiv_2501_14463
end
