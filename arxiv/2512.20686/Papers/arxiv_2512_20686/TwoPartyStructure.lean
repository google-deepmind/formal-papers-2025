module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, Brittany Ohlinger,
   Jennifer Wilson, "Sequential Apportionment from Stationary Divisor Methods", arXiv:2512.20686
   (v2), https://arxiv.org/abs/2512.20686. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20686.GeneralMethods
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-Party Apportionment Sequence Structure

This module formalizes Section 3 (first half) of `arXiv:2512.20686v2`:
1. Two-party vote vectors (`twoPartyVotes`, `twoPartyNatVotes`) and basic periodicity.
2. Lemma 1 (`twoParty_no_two_in_a_row`): party `1` never gets consecutive seats.
3. Periodic block words (`twoPartyWord`, `twoPartySeq`) and `SatisfiesGapBounds`.
4. Proposition 5: cut-point interval characterization
   (`seqApport_twoParty_eq_twoPartySeq_iff`), floor formulas (`twoParty_gap_formulas`),
   existence/uniqueness (`exists_twoPartySeq_of_seqApport`), repaired `c ∈ [0, 1]` equivalence
   (`exists_cutPoint_twoPartySeq_iff`), and `c ≥ 0` realization
   (`exists_nonneg_cutPoint_twoPartySeq_of_satisfiesGapBounds`).
5. Theorem 3: ceiling-jump and floor formulas (`twoParty_amax`).

## Main declarations
* `Papers.«arxiv-2512.20686».twoPartyVotes`, `twoPartyNatVotes`: two-party vote vectors.
* `Papers.«arxiv-2512.20686».twoParty_no_two_in_a_row`: Lemma 1.
* `Papers.«arxiv-2512.20686».twoPartyWord`, `twoPartySeq`: periodic block word and sequence.
* `Papers.«arxiv-2512.20686».SatisfiesGapBounds`, `gapInterval`: gap bounds and cut-point set.
* `Papers.«arxiv-2512.20686».seqApport_twoParty_eq_twoPartySeq_iff`: interval characterization.
* `Papers.«arxiv-2512.20686».twoParty_gap_formulas`: floor formulas in Proposition 5.
* `Papers.«arxiv-2512.20686».exists_cutPoint_twoPartySeq_iff`: repaired Proposition 5 iff.
* `Papers.«arxiv-2512.20686».twoParty_amax`: Theorem 3.

## Source correspondence
* `jones-wilson-arxiv2.tex`, Section 3:
  Lemma 1, Proposition 5, and Theorem 3.
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Two-Party Vote Vectors and Basic Periodicity -/

/-- Two-party real vote vector `(p₁, p₂)` on `Fin 2`. -/
def twoPartyVotes (p₁ p₂ : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then p₁ else p₂

lemma twoPartyVotes_def (p₁ p₂ : ℝ) :
    twoPartyVotes p₁ p₂ = fun i ↦ if i = 0 then p₁ else p₂ := by unfold twoPartyVotes; rfl

@[simp] lemma twoPartyVotes_zero (p₁ p₂ : ℝ) : twoPartyVotes p₁ p₂ 0 = p₁ := by
  simp [twoPartyVotes_def]
@[simp] lemma twoPartyVotes_one (p₁ p₂ : ℝ) : twoPartyVotes p₁ p₂ 1 = p₂ := by
  simp [twoPartyVotes_def]

/-- Two-party integer vote vector `(p₁, p₂)` on `Fin 2`. -/
def twoPartyNatVotes (p₁ p₂ : ℕ) : Fin 2 → ℕ := fun i ↦ if i = 0 then p₁ else p₂

lemma twoPartyNatVotes_def (p₁ p₂ : ℕ) :
    twoPartyNatVotes p₁ p₂ = fun i ↦ if i = 0 then p₁ else p₂ := by unfold twoPartyNatVotes; rfl

@[simp] lemma twoPartyNatVotes_zero (p₁ p₂ : ℕ) : twoPartyNatVotes p₁ p₂ 0 = p₁ := by
  simp [twoPartyNatVotes_def]
@[simp] lemma twoPartyNatVotes_one (p₁ p₂ : ℕ) : twoPartyNatVotes p₁ p₂ 1 = p₂ := by
  simp [twoPartyNatVotes_def]

lemma twoPartyVotes_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∀ k : Fin 2, 0 < twoPartyVotes p₁ p₂ k := fun k ↦ by fin_cases k <;> simpa using ‹_›

lemma twoPartyNatVotes_pos {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    ∀ k : Fin 2, 0 < twoPartyNatVotes p₁ p₂ k := fun k ↦ by fin_cases k <;> simpa using ‹_›

lemma twoPartyVotes_antitone {p₁ p₂ : ℝ} (hp : p₂ ≤ p₁) :
    Antitone (twoPartyVotes p₁ p₂) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoPartyVotes_zero,
      twoPartyVotes_one] at hij ⊢ <;>
    first | exact le_rfl | exact hp | exact absurd hij (by decide)

lemma twoPartyNatVotes_antitone {p₁ p₂ : ℕ} (hp : p₂ ≤ p₁) :
    Antitone (twoPartyNatVotes p₁ p₂) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoPartyNatVotes_zero,
      twoPartyNatVotes_one] at hij ⊢ <;>
    first | exact le_rfl | exact hp | exact absurd hij (by decide)

lemma cast_twoPartyNatVotes (p₁ p₂ : ℕ) :
    (fun i ↦ (twoPartyNatVotes p₁ p₂ i : ℝ)) = twoPartyVotes (p₁ : ℝ) p₂ := by
  ext i; fin_cases i <;> simp

private lemma twoParty_gcd_sum_eq {p₁ p₂ : ℕ} :
    let d := Finset.univ.gcd (twoPartyNatVotes p₁ p₂)
    d * ∑ i : Fin 2, twoPartyNatVotes p₁ p₂ i / d = p₁ + p₂ := by
  intro d
  have h0 : d * (p₁ / d) = p₁ := Nat.mul_div_cancel' <| by
    rw [← twoPartyNatVotes_zero p₁ p₂]; exact Finset.gcd_dvd (Finset.mem_univ 0)
  have h1 : d * (p₂ / d) = p₂ := Nat.mul_div_cancel' <| by
    rw [← twoPartyNatVotes_one p₁ p₂]; exact Finset.gcd_dvd (Finset.mem_univ 1)
  rw [Fin.sum_univ_two, twoPartyNatVotes_zero, twoPartyNatVotes_one, mul_add, h0, h1]

/-- After `p₁ + p₂` seats, two-party stationary apportionment allocates `(p₁, p₂)` seats
for any `0 < p₂ ≤ p₁` and `0 ≤ c ≤ 1`. -/
theorem seqApportCount_twoParty_period {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    seqApportCount (twoPartyVotes (p₁ : ℝ) p₂) c (p₁ + p₂) = twoPartyNatVotes p₁ p₂ := by
  have hp₁ : 0 < p₁ := lt_of_lt_of_le hp₂ hp
  set d := Finset.univ.gcd (twoPartyNatVotes p₁ p₂)
  have hper := seqApportCount_mul_period (twoPartyNatVotes_pos hp₁ hp₂)
    (twoPartyNatVotes_antitone hp) hc0 hc1 d
  change seqApportCount (fun i ↦ (twoPartyNatVotes p₁ p₂ i : ℝ)) c
      (d * ∑ i : Fin 2, twoPartyNatVotes p₁ p₂ i / d) =
    fun i ↦ d * (twoPartyNatVotes p₁ p₂ i / d) at hper
  rw [twoParty_gcd_sum_eq, cast_twoPartyNatVotes] at hper
  rw [hper]; ext i; exact Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))

/-- Two-party stationary apportionment is periodic with period `p₁ + p₂` for `0 < p₂ ≤ p₁`
and `0 ≤ c ≤ 1`. -/
theorem seqApport_twoParty_periodic {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Function.Periodic (seqApport (twoPartyVotes (p₁ : ℝ) p₂) c) (p₁ + p₂) := by
  have hp₁ : 0 < p₁ := lt_of_lt_of_le hp₂ hp
  set d := Finset.univ.gcd (twoPartyNatVotes p₁ p₂)
  have hper := (seqApport_periodic (twoPartyNatVotes_pos hp₁ hp₂)
    (twoPartyNatVotes_antitone hp) hc0 hc1).nat_mul d
  change Function.Periodic (seqApport (fun i ↦ (twoPartyNatVotes p₁ p₂ i : ℝ)) c)
    (d * ∑ i : Fin 2, twoPartyNatVotes p₁ p₂ i / d) at hper
  rwa [cast_twoPartyNatVotes, twoParty_gcd_sum_eq] at hper

private lemma stationaryWinner_twoParty_add_mul {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁)
    {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (a : Fin 2 → ℕ) :
    stationaryWinner (twoPartyVotes (p₁ : ℝ) p₂) c
        (fun i ↦ m * twoPartyNatVotes p₁ p₂ i + a i) =
      stationaryWinner (twoPartyVotes (p₁ : ℝ) p₂) c a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  have hp₁ : 0 < p₁ := lt_of_lt_of_le hp₂ hp
  have hp_pos := twoPartyVotes_pos (by exact_mod_cast hp₁ : (0 : ℝ) < p₁)
    (by exact_mod_cast hp₂ : (0 : ℝ) < p₂)
  have hp_anti := twoPartyVotes_antitone (by exact_mod_cast hp : (p₂ : ℝ) ≤ p₁)
  rw [stationaryWinner_eq_iff hc]; intro j hj
  set w := stationaryWinner (twoPartyVotes (p₁ : ℝ) p₂) c a
  have hbeats := stationaryBeats_of_stationaryWinner hc
    (p := twoPartyVotes (p₁ : ℝ) p₂) (a := a) hj
  have hpos_of : ∀ k : Fin 2, 0 < ((m * twoPartyNatVotes p₁ p₂ k + a k : ℕ) : ℝ) + c :=
    fun k ↦ by
      have : (1 : ℝ) ≤ ((m * twoPartyNatVotes p₁ p₂ k + a k : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right_of_le (Nat.mul_pos hm (twoPartyNatVotes_pos hp₁ hp₂ k))
      linarith
  rw [stationaryBeats_iff_of_pos (hpos_of w) (hpos_of j)]
  have hcancel : twoPartyVotes (p₁ : ℝ) p₂ j * (m : ℝ) * (twoPartyNatVotes p₁ p₂ w : ℝ) =
      twoPartyVotes (p₁ : ℝ) p₂ w * (m : ℝ) * (twoPartyNatVotes p₁ p₂ j : ℝ) := by
    have hcast := congrFun (cast_twoPartyNatVotes p₁ p₂)
    rw [hcast w, hcast j]; ring
  by_cases haw : (a w : ℝ) + c = 0 <;> by_cases haj : (a j : ℝ) + c = 0
  · have hwj := (stationaryBeats_zero_zero_iff hp_anti haw haj).mp hbeats
    have haw0 : (a w : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have hcz : c = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have haj0 : (a j : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a j)]
    right; refine ⟨?_, hwj⟩; push_cast; rw [haw0, haj0, hcz]; nlinarith [hcancel]
  · have haw0 : (a w : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have hcz : c = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a w)]
    have haj_pos : 0 < (a j : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (fun h ↦ haj (by linarith))
    left; push_cast; rw [haw0, hcz]; nlinarith [hcancel, hp_pos w]
  · exact absurd hbeats (not_stationaryBeats_of_pos_zero haw haj)
  · have haw_pos := lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hc) (Ne.symm haw)
    have haj_pos := lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hc) (Ne.symm haj)
    rw [stationaryBeats_iff_of_pos haw_pos haj_pos] at hbeats; push_cast
    rcases hbeats with hlt | ⟨_, hlt_idx⟩
    · left; nlinarith [hcancel]
    · right; exact ⟨by nlinarith [hcancel], hlt_idx⟩

/-! ### Lemma `two-in-a-row` -/

/-- **Lemma `two-in-a-row`**: For two parties with `0 < p₂ < p₁` and cut point `0 ≤ c`,
party `1` (the smaller party) never receives two consecutive seats. -/
theorem twoParty_no_two_in_a_row {p₁ p₂ : ℝ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ t : ℕ, ¬ (seqApport (twoPartyVotes p₁ p₂) c t = 1 ∧
      seqApport (twoPartyVotes p₁ p₂) c (t + 1) = 1) := by
  intro t ⟨ht0, ht1⟩
  have hp_pos := twoPartyVotes_pos (lt_trans hp₂ hp) hp₂
  have hp_anti := twoPartyVotes_antitone hp.le
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [seqApport_zero hp_anti hc] at ht0; exact Fin.zero_ne_one ht0
  · have hcnt1 : seqApportCount (twoPartyVotes p₁ p₂) c 1 0 = 1 := by
      rw [seqApportCount_succ_apply, seqApport_zero hp_anti hc,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), seqApportCount_zero]
    have ha0 : 1 ≤ seqApportCount (twoPartyVotes p₁ p₂) c t 0 :=
      le_of_eq_of_le hcnt1.symm (seqApportCount_mono (twoPartyVotes p₁ p₂) c 0 ht_pos)
    have hineq1 : p₂ * ((seqApportCount (twoPartyVotes p₁ p₂) c t 0 : ℝ) - 1 + c) ≤
        p₁ * ((seqApportCount (twoPartyVotes p₁ p₂) c t 1 : ℝ) + c) := by
      simpa using seat_priority_ineq hc hp_pos (i := (0 : Fin 2)) (j := 1) Fin.zero_ne_one ha0
    have hbeats := ht1 ▸ stationaryBeats_seqApport hc (t + 1) (ht1.symm ▸ Fin.zero_ne_one)
    have ha0_succ : (seqApportCount (twoPartyVotes p₁ p₂) c (t + 1) 0 : ℝ) + c ≠ 0 := by
      rw [seqApportCount_succ_apply, ht0, ite_eq_right_iff.mpr (fun h ↦ absurd h Fin.zero_ne_one)]
      have h1 : (1 : ℝ) ≤ seqApportCount (twoPartyVotes p₁ p₂) c t 0 := by exact_mod_cast ha0
      linarith
    have ha1_succ : (seqApportCount (twoPartyVotes p₁ p₂) c (t + 1) 1 : ℝ) + c ≠ 0 := by
      rw [seqApportCount_succ_apply, ht0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; positivity
    have hineq2 := mul_lt_mul_of_stationaryBeats_of_lt Fin.zero_lt_one ha1_succ ha0_succ hbeats
    rw [seqApportCount_succ_apply, seqApportCount_succ_apply, ht0,
      ite_eq_right_iff.mpr (fun h ↦ absurd h Fin.zero_ne_one),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hineq2
    simp only [twoPartyVotes_zero, twoPartyVotes_one, Nat.cast_add, Nat.cast_one] at hineq2
    linarith

/-! ### Periodic Block Representation (`twoPartyWord`, `twoPartySeq`) -/

/-- One period of the block pattern `1^{k_1} 2 1^{k_2} 2 ... 1^{k_{p_2}} 2 1^{p_1 - ∑ k}`
in 0-indexed `Fin 2` coordinates (`0` for party 1, `1` for party 2). -/
def twoPartyWord (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) : List (Fin 2) :=
  ((List.finRange p₂).flatMap fun i ↦ List.replicate (k i) 0 ++ [1]) ++
    List.replicate (p₁ - ∑ i : Fin p₂, k i) 0

lemma twoPartyWord_def (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) :
    twoPartyWord p₁ p₂ k =
      ((List.finRange p₂).flatMap fun i ↦ List.replicate (k i) 0 ++ [1]) ++
        List.replicate (p₁ - ∑ i : Fin p₂, k i) 0 := by unfold twoPartyWord; rfl

/-- Infinite periodic sequence generated by repeating `twoPartyWord p₁ p₂ k`. -/
def twoPartySeq (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) (t : ℕ) : Fin 2 :=
  (twoPartyWord p₁ p₂ k)[t % (p₁ + p₂)]?.getD 0

lemma twoPartySeq_def (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) (t : ℕ) :
    twoPartySeq p₁ p₂ k t = (twoPartyWord p₁ p₂ k)[t % (p₁ + p₂)]?.getD 0 := by
  unfold twoPartySeq; rfl

theorem twoPartySeq_periodic (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) :
    Function.Periodic (twoPartySeq p₁ p₂ k) (p₁ + p₂) := fun t ↦ by
  simp [twoPartySeq_def, Nat.add_mod_right]

private lemma Iic_zero_eq {p₂ : ℕ} (hp₂ : 0 < p₂) :
    Finset.Iic (⟨0, hp₂⟩ : Fin p₂) = {⟨0, hp₂⟩} := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega

private lemma Iic_last_eq {p₂ : ℕ} (hp₂ : 0 < p₂) :
    Finset.Iic (⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩ : Fin p₂) = Finset.univ := by
  ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega

private lemma Iio_eq_Iic_pred {n : ℕ} (i : Fin n) (hi : 0 < i.1) :
    Finset.Iio i = Finset.Iic ⟨i.1 - 1, by omega⟩ := by
  ext j; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]; omega

private lemma sum_Iic_eq_sum_Iio_add {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    ∑ j ∈ Finset.Iic i, f j = ∑ j ∈ Finset.Iio i, f j + f i := by
  have hIic : Finset.Iic i = insert i (Finset.Iio i) := by ext j; simp [le_iff_eq_or_lt]
  rw [hIic, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

private lemma sum_Iic_pred_add {n : ℕ} (f : Fin n → ℕ) (i : Fin n) (hi : 0 < i.1) :
    ∑ j ∈ Finset.Iic i, f j = ∑ j ∈ Finset.Iic ⟨i.1 - 1, by omega⟩, f j + f i := by
  rw [sum_Iic_eq_sum_Iio_add, Iio_eq_Iic_pred i hi]

private lemma sum_Iic_union_Ioc {n : ℕ} (f : Fin n → ℕ) {i i' : Fin n} (hii' : i < i') :
    ∑ j ∈ Finset.Iic i', f j = ∑ j ∈ Finset.Iic i, f j + ∑ j ∈ Finset.Ioc i i', f j := by
  have hdisj : Disjoint (Finset.Iic i) (Finset.Ioc i i') :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Finset.mem_Iic.mp h1) (Finset.mem_Ioc.mp h2).1
  have hunion : Finset.Iic i' = Finset.Iic i ∪ Finset.Ioc i i' := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]; omega
  rw [hunion, Finset.sum_union hdisj]

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

private lemma sum_fin_castLE_Iio {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    (∑ m : Fin i.1, f (Fin.castLE i.isLt.le m)) = ∑ j ∈ Finset.Iio i, f j := by
  refine Finset.sum_nbij (fun m ↦ Fin.castLE i.isLt.le m)
    (fun m _ ↦ Finset.mem_Iio.mpr m.isLt)
    (fun _ _ _ _ h ↦ Fin.castLE_injective i.isLt.le h) ?_ (fun _ _ ↦ rfl)
  intro j hj; rw [Finset.coe_Iio, Set.mem_Iio] at hj
  exact ⟨⟨j.1, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩

private lemma length_flatMap_blocks {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).flatMap fun i ↦ List.replicate (g i) (0 : Fin 2) ++ [1]).length =
      (∑ i : Fin n, g i) + n := by
  rw [List.length_flatMap]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  rw [list_sum_map_finRange, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

private lemma count_zero_flatMap_blocks {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).flatMap fun i ↦ List.replicate (g i) (0 : Fin 2) ++ [1]).count 0 =
      ∑ i : Fin n, g i := by
  rw [List.count_flatMap, list_sum_map_finRange]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [List.count_append]

private lemma count_one_flatMap_blocks {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).flatMap fun i ↦ List.replicate (g i) (0 : Fin 2) ++ [1]).count 1 = n := by
  rw [List.count_flatMap, list_sum_map_finRange]
  have h0 : ∀ m : ℕ, (List.replicate m (0 : Fin 2)).count 1 = 0 := fun m ↦
    List.count_eq_zero.mpr fun h ↦ Fin.zero_ne_one (List.mem_replicate.mp h).2.symm
  simp [List.count_append, h0]

lemma length_twoPartyWord_eq (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) :
    (twoPartyWord p₁ p₂ k).length = (∑ i : Fin p₂, k i) + p₂ + (p₁ - ∑ i : Fin p₂, k i) := by
  rw [twoPartyWord_def, List.length_append, length_flatMap_blocks, List.length_replicate]

theorem length_twoPartyWord {p₁ p₂ : ℕ} {k : Fin p₂ → ℕ} (hsum : ∑ i : Fin p₂, k i ≤ p₁) :
    (twoPartyWord p₁ p₂ k).length = p₁ + p₂ := by rw [length_twoPartyWord_eq]; omega

theorem count_one_twoPartyWord (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) :
    (twoPartyWord p₁ p₂ k).count 1 = p₂ := by
  rw [twoPartyWord_def, List.count_append, count_one_flatMap_blocks]; simp [List.count_replicate]

theorem count_zero_twoPartyWord {p₁ p₂ : ℕ} {k : Fin p₂ → ℕ} (hsum : ∑ i : Fin p₂, k i ≤ p₁) :
    (twoPartyWord p₁ p₂ k).count 0 = p₁ := by
  rw [twoPartyWord_def, List.count_append, count_zero_flatMap_blocks, List.count_replicate]
  simp only [beq_self_eq_true, ↓reduceIte]; omega

private lemma finRange_split {n : ℕ} (i : Fin n) :
    List.finRange n =
      (List.finRange i.1).map (Fin.castLE i.isLt.le) ++ [i] ++
        (List.finRange (n - (i.1 + 1))).map (fun m ↦ ⟨i.1 + 1 + m.1, by omega⟩) := by
  have hlenA : ((List.finRange i.1).map (Fin.castLE i.isLt.le)).length = i.1 := by simp
  have hlenAB : ((List.finRange i.1).map (Fin.castLE i.isLt.le) ++ [i]).length = i.1 + 1 := by
    simp
  apply List.ext_getElem
  · simp only [List.length_append, List.length_map, List.length_finRange, List.length_singleton]
    omega
  · intro t ht1 _
    rw [List.length_finRange] at ht1; rw [List.getElem_finRange]
    by_cases ht_lt : t < i.1
    · rw [List.getElem_append_left (hlenAB.symm ▸ Nat.lt_succ_of_lt ht_lt),
        List.getElem_append_left (hlenA.symm ▸ ht_lt)]; simp
    · by_cases ht_eq : t = i.1
      · subst ht_eq
        rw [List.getElem_append_left (hlenAB.symm ▸ Nat.lt_succ_self _),
          List.getElem_append_right (hlenA.symm ▸ le_rfl)]; simp
      · rw [List.getElem_append_right (hlenAB.symm ▸ (by omega : i.1 + 1 ≤ t))]
        simp only [List.getElem_map, List.getElem_finRange, hlenAB]
        ext; simp only [Fin.val_cast]; omega

private lemma twoPartyWord_split_at {p₁ p₂ : ℕ} (k : Fin p₂ → ℕ) (i : Fin p₂) :
    ∃ pre suf : List (Fin 2),
      twoPartyWord p₁ p₂ k = pre ++ List.replicate (k i) 0 ++ [1] ++ suf ∧
      pre.length = (∑ j ∈ Finset.Iio i, k j) + i.1 ∧
      pre.count 0 = ∑ j ∈ Finset.Iio i, k j ∧ pre.count 1 = i.1 := by
  let pre := (List.finRange i.1).flatMap fun m ↦
    List.replicate (k (Fin.castLE i.isLt.le m)) (0 : Fin 2) ++ [1]
  let suf := ((List.finRange (p₂ - (i.1 + 1))).flatMap fun m ↦
    List.replicate (k ⟨i.1 + 1 + m.1, by omega⟩) (0 : Fin 2) ++ [1]) ++
      List.replicate (p₁ - ∑ j : Fin p₂, k j) 0
  refine ⟨pre, suf, ?_, ?_, ?_, ?_⟩
  · rw [twoPartyWord_def]; conv_lhs => rw [finRange_split i]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_map, List.append_assoc, pre, suf]
  · dsimp [pre]; rw [length_flatMap_blocks, sum_fin_castLE_Iio]
  · dsimp [pre]; rw [count_zero_flatMap_blocks, sum_fin_castLE_Iio]
  · dsimp [pre]; exact count_one_flatMap_blocks _

lemma twoPartyWord_oneIdx_info {p₁ p₂ : ℕ} (k : Fin p₂ → ℕ) (i : Fin p₂) :
    let idx := (∑ j ∈ Finset.Iic i, k j) + i.1
    idx < (twoPartyWord p₁ p₂ k).length ∧ (twoPartyWord p₁ p₂ k)[idx]?.getD 0 = 1 ∧
      ((twoPartyWord p₁ p₂ k).take idx).count 0 = ∑ j ∈ Finset.Iic i, k j ∧
      ((twoPartyWord p₁ p₂ k).take idx).count 1 = i.1 := by
  intro idx
  obtain ⟨pre, suf, hword, hlen, hc0, hc1⟩ := twoPartyWord_split_at (p₁ := p₁) k i
  have hidx_eq : idx = pre.length + k i := by
    dsimp [idx]; rw [hlen, sum_Iic_eq_sum_Iio_add]; omega
  have hlen2 : (pre ++ List.replicate (k i) (0 : Fin 2)).length = idx := by simp [hidx_eq]
  have hword' : twoPartyWord p₁ p₂ k = (pre ++ List.replicate (k i) 0) ++ ([1] ++ suf) := by
    rw [hword]; simp only [List.append_assoc]
  have htake : (twoPartyWord p₁ p₂ k).take idx = pre ++ List.replicate (k i) 0 := by
    rw [hword', ← hlen2]; exact List.take_left
  have hlt : idx < (twoPartyWord p₁ p₂ k).length := by rw [hword, hidx_eq]; simp
  refine ⟨hlt, ?_,
    by rw [htake, List.count_append, hc0, List.count_replicate, sum_Iic_eq_sum_Iio_add]; simp,
    by rw [htake, List.count_append, hc1, List.count_replicate]; simp⟩
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp_rw [hword']; rw [List.getElem_append_right (by omega)]; simp [hlen2]

lemma twoPartyWord_zero_before_info {p₁ p₂ : ℕ} (k : Fin p₂ → ℕ) (i : Fin p₂)
    {r : ℕ} (hr : r < k i) :
    let idx := (∑ j ∈ Finset.Iio i, k j) + i.1 + r
    idx < (twoPartyWord p₁ p₂ k).length ∧ (twoPartyWord p₁ p₂ k)[idx]?.getD 0 = 0 ∧
      ((twoPartyWord p₁ p₂ k).take idx).count 0 = (∑ j ∈ Finset.Iio i, k j) + r ∧
      ((twoPartyWord p₁ p₂ k).take idx).count 1 = i.1 := by
  intro idx
  obtain ⟨pre, suf, hword, hlen, hc0, hc1⟩ := twoPartyWord_split_at (p₁ := p₁) k i
  have hidx_eq : idx = pre.length + r := by rw [hlen]
  have hsplit_rep : List.replicate (k i) (0 : Fin 2) =
      List.replicate r 0 ++ List.replicate (k i - r) 0 := by
    rw [← List.replicate_add]; congr 1; omega
  have hword' : twoPartyWord p₁ p₂ k =
      (pre ++ List.replicate r 0) ++ (List.replicate (k i - r) 0 ++ ([1] ++ suf)) := by
    rw [hword, hsplit_rep]; simp only [List.append_assoc]
  have hlen2 : (pre ++ List.replicate r (0 : Fin 2)).length = idx := by simp [hidx_eq]
  have htake : (twoPartyWord p₁ p₂ k).take idx = pre ++ List.replicate r 0 := by
    rw [hword', ← hlen2]; exact List.take_left
  have hlt : idx < (twoPartyWord p₁ p₂ k).length := by
    rw [hword, hidx_eq]
    simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
  refine ⟨hlt, ?_, by rw [htake, List.count_append, hc0, List.count_replicate]; simp,
    by rw [htake, List.count_append, hc1, List.count_replicate]; simp⟩
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]; simp_rw [hword']
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hlen2]; omega)]; simp

lemma twoPartyWord_tail_info {p₁ p₂ : ℕ} (k : Fin p₂ → ℕ)
    {r : ℕ} (hr : r < p₁ - ∑ j : Fin p₂, k j) :
    let idx := (∑ j : Fin p₂, k j) + p₂ + r
    idx < (twoPartyWord p₁ p₂ k).length ∧ (twoPartyWord p₁ p₂ k)[idx]?.getD 0 = 0 ∧
      ((twoPartyWord p₁ p₂ k).take idx).count 0 = (∑ j : Fin p₂, k j) + r ∧
      ((twoPartyWord p₁ p₂ k).take idx).count 1 = p₂ := by
  intro idx
  let blocks := (List.finRange p₂).flatMap fun i ↦ List.replicate (k i) (0 : Fin 2) ++ [1]
  have hsplit_rep : List.replicate (p₁ - ∑ j : Fin p₂, k j) (0 : Fin 2) =
      List.replicate r 0 ++ List.replicate (p₁ - ∑ j : Fin p₂, k j - r) 0 := by
    rw [← List.replicate_add]; congr 1; omega
  have hword' : twoPartyWord p₁ p₂ k =
      (blocks ++ List.replicate r 0) ++ List.replicate (p₁ - ∑ j : Fin p₂, k j - r) 0 := by
    rw [twoPartyWord_def, hsplit_rep, List.append_assoc]
  have hlen2 : (blocks ++ List.replicate r (0 : Fin 2)).length = idx := by
    rw [List.length_append, length_flatMap_blocks, List.length_replicate]
  have htake : (twoPartyWord p₁ p₂ k).take idx = blocks ++ List.replicate r 0 := by
    rw [hword', ← hlen2]; exact List.take_left
  have hlt : idx < (twoPartyWord p₁ p₂ k).length := by rw [length_twoPartyWord_eq]; omega
  refine ⟨hlt, ?_,
    by rw [htake, List.count_append, count_zero_flatMap_blocks, List.count_replicate]; simp,
    by rw [htake, List.count_append, count_one_flatMap_blocks, List.count_replicate]; simp⟩
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp_rw [hword']; rw [List.getElem_append_right (by omega)]; simp [List.getElem_replicate]

private lemma countPrefix_ofFn_twoPartySeq_le {p₁ p₂ : ℕ} {k : Fin p₂ → ℕ} {t : ℕ}
    (ht : t ≤ p₁ + p₂) (hlen : t ≤ (twoPartyWord p₁ p₂ k).length) (j : Fin 2) :
    (List.ofFn fun m : Fin t ↦ twoPartySeq p₁ p₂ k m).count j =
      ((twoPartyWord p₁ p₂ k).take t).count j := by
  have hlist : (List.ofFn fun m : Fin t ↦ twoPartySeq p₁ p₂ k m) =
      (twoPartyWord p₁ p₂ k).take t := by
    apply List.ext_getElem (by simp [hlen])
    intro m hm1 _; simp only [List.length_ofFn] at hm1
    simp only [List.getElem_ofFn, List.getElem_take, twoPartySeq_def,
      Nat.mod_eq_of_lt (lt_of_lt_of_le hm1 ht),
      List.getElem?_eq_getElem (lt_of_lt_of_le hm1 hlen), Option.getD_some]
  rw [hlist]

private lemma countPrefix_ofFn_twoPartySeq {p₁ p₂ : ℕ} {k : Fin p₂ → ℕ}
    (hsum : ∑ i : Fin p₂, k i ≤ p₁) {t : ℕ} (ht : t ≤ p₁ + p₂) (j : Fin 2) :
    (List.ofFn fun m : Fin t ↦ twoPartySeq p₁ p₂ k m).count j =
      ((twoPartyWord p₁ p₂ k).take t).count j :=
  countPrefix_ofFn_twoPartySeq_le ht ((length_twoPartyWord hsum).symm ▸ ht) j

private lemma twoPartySeq_ne_of_first_diff {p₁ p₂ : ℕ} {k k' : Fin p₂ → ℕ}
    (hk : ∑ i, k i ≤ p₁) {i : Fin p₂}
    (hIio : ∑ j ∈ Finset.Iio i, k j = ∑ j ∈ Finset.Iio i, k' j) (hlt : k i < k' i) :
    twoPartySeq p₁ p₂ k ≠ twoPartySeq p₁ p₂ k' := by
  intro heq
  have h1 := twoPartyWord_oneIdx_info (p₁ := p₁) k i
  have h0 := twoPartyWord_zero_before_info (p₁ := p₁) k' i hlt
  let idx := (∑ j ∈ Finset.Iic i, k j) + i.1
  have hidx_eq : idx = (∑ j ∈ Finset.Iio i, k' j) + i.1 + k i := by
    dsimp [idx]; rw [sum_Iic_eq_sum_Iio_add, hIio]; omega
  have hs := congrFun heq idx
  rw [twoPartySeq_def, twoPartySeq_def,
    Nat.mod_eq_of_lt ((length_twoPartyWord hk).symm ▸ h1.1), h1.2.1] at hs
  have hz : (twoPartyWord p₁ p₂ k')[idx]?.getD 0 = 0 := by simpa [hidx_eq] using h0.2.1
  rw [hz] at hs; exact Fin.zero_ne_one hs.symm

/-- `twoPartySeq` determines `k` uniquely when `∑ i, k i ≤ p₁` and `∑ i, k' i ≤ p₁`. -/
theorem twoPartySeq_injective {p₁ p₂ : ℕ} {k k' : Fin p₂ → ℕ}
    (hk : ∑ i, k i ≤ p₁) (hk' : ∑ i, k' i ≤ p₁)
    (heq : twoPartySeq p₁ p₂ k = twoPartySeq p₁ p₂ k') : k = k' := by
  have hstep : ∀ m : ℕ, ∀ hm : m < p₂, k ⟨m, hm⟩ = k' ⟨m, hm⟩ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; let i : Fin p₂ := ⟨m, hm⟩
      have hIio : ∑ j ∈ Finset.Iio i, k j = ∑ j ∈ Finset.Iio i, k' j :=
        Finset.sum_congr rfl fun j hj ↦ ih j.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) j.isLt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact twoPartySeq_ne_of_first_diff hk hIio hlt heq
      · exact twoPartySeq_ne_of_first_diff hk' hIio.symm hgt heq.symm
  ext i; exact hstep i.1 i.isLt

/-- `twoPartyWord` determines `k` uniquely when `∑ i, k i ≤ p₁` and `∑ i, k' i ≤ p₁`. -/
theorem twoPartyWord_injective {p₁ p₂ : ℕ} {k k' : Fin p₂ → ℕ}
    (hk : ∑ i, k i ≤ p₁) (hk' : ∑ i, k' i ≤ p₁)
    (heq : twoPartyWord p₁ p₂ k = twoPartyWord p₁ p₂ k') : k = k' :=
  twoPartySeq_injective hk hk' (funext fun t ↦ by simp [twoPartySeq_def, heq])

/-- Matching `seqApport` against `twoPartySeq` for `c ∈ [0, 1]` forces `1 ≤ k i` and
`∑ i, k i ≤ p₁`. -/
theorem twoPartySeq_eq_implies_bounds {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {k : Fin p₂ → ℕ}
    (heq : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k) :
    (∀ i : Fin p₂, 1 ≤ k i) ∧ ∑ i : Fin p₂, k i ≤ p₁ := by
  have hsum_le : ∑ i : Fin p₂, k i ≤ p₁ := by
    by_contra hnot
    have hgt : p₁ < ∑ i : Fin p₂, k i := lt_of_not_ge hnot
    have hcnt : seqApportCount (twoPartyVotes (p₁ : ℝ) p₂) c (p₁ + p₂) 1 = p₂ := by
      rw [seqApportCount_twoParty_period hp₂ hp.le hc0 hc1, twoPartyNatVotes_one]
    have hpre_cnt : seqApportCount (twoPartyVotes (p₁ : ℝ) p₂) c (p₁ + p₂) 1 =
        ((twoPartyWord p₁ p₂ k).take (p₁ + p₂)).count 1 := by
      rw [seqApportCount_eq_count, seqApportPrefix_def,
        congrArg (fun f ↦ List.count 1 (List.ofFn f)) (funext fun m ↦ congrFun heq m.1)]
      exact countPrefix_ofFn_twoPartySeq_le le_rfl (by rw [length_twoPartyWord_eq]; omega) 1
    let i_last : Fin p₂ := ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩
    have hinfo := twoPartyWord_oneIdx_info (p₁ := p₁) k i_last
    let idx := (∑ j ∈ Finset.Iic i_last, k j) + i_last.1
    have hidx_ge : p₁ + p₂ ≤ idx := by dsimp [idx]; rw [Iic_last_eq hp₂]; dsimp [i_last]; omega
    have hdrop_pos : 1 ≤ ((twoPartyWord p₁ p₂ k).drop (p₁ + p₂)).count 1 := by
      have hlt_drop : idx - (p₁ + p₂) < ((twoPartyWord p₁ p₂ k).drop (p₁ + p₂)).length := by
        rw [List.length_drop]; have := hinfo.1; omega
      have hget_drop : ((twoPartyWord p₁ p₂ k).drop (p₁ + p₂))[idx - (p₁ + p₂)] = 1 := by
        rw [List.getElem_drop]; have heq_idx : p₁ + p₂ + (idx - (p₁ + p₂)) = idx := by omega
        simp_rw [heq_idx]; have := hinfo.2.1
        rwa [List.getElem?_eq_getElem hinfo.1, Option.getD_some] at this
      exact List.count_pos_iff.mpr (hget_drop ▸ List.getElem_mem hlt_drop)
    have hsplit_cnt : ((twoPartyWord p₁ p₂ k).take (p₁ + p₂)).count 1 +
        ((twoPartyWord p₁ p₂ k).drop (p₁ + p₂)).count 1 = p₂ := by
      rw [← List.count_append, List.take_append_drop, count_one_twoPartyWord]
    omega
  refine ⟨fun i ↦ ?_, hsum_le⟩
  by_contra hk0
  have hkz : k i = 0 := Nat.eq_zero_of_not_pos hk0
  have hp_anti := twoPartyVotes_antitone (by exact_mod_cast hp.le : (p₂ : ℝ) ≤ p₁)
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · have hk0' : k ⟨0, hp₂⟩ = 0 := (Fin.ext hi0 : i = ⟨0, hp₂⟩) ▸ hkz
    have hinfo := twoPartyWord_oneIdx_info (p₁ := p₁) k ⟨0, hp₂⟩
    have hidx0 : (∑ j ∈ Finset.Iic (⟨0, hp₂⟩ : Fin p₂), k j) + (⟨0, hp₂⟩ : Fin p₂).1 = 0 := by
      rw [Iic_zero_eq hp₂, Finset.sum_singleton, hk0']; rfl
    have hs0 := congrFun heq 0
    rw [seqApport_zero hp_anti hc0, twoPartySeq_def, Nat.zero_mod] at hs0
    have hw0 : (twoPartyWord p₁ p₂ k)[0]?.getD 0 = 1 := by simpa [hidx0] using hinfo.2.1
    rw [hw0] at hs0; exact Fin.zero_ne_one hs0
  · let i_prev : Fin p₂ := ⟨i.1 - 1, by omega⟩
    have h1_prev := twoPartyWord_oneIdx_info (p₁ := p₁) k i_prev
    have h1_curr := twoPartyWord_oneIdx_info (p₁ := p₁) k i
    let idx_prev := (∑ j ∈ Finset.Iic i_prev, k j) + i_prev.1
    have hsucc_eq : idx_prev + 1 = (∑ j ∈ Finset.Iic i, k j) + i.1 := by
      dsimp [idx_prev]; rw [sum_Iic_pred_add k i hi_pos, hkz]; dsimp [i_prev]; omega
    have hs1 : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c idx_prev = 1 := by
      rw [heq, twoPartySeq_def, Nat.mod_eq_of_lt ((length_twoPartyWord hsum_le).symm ▸ h1_prev.1)]
      exact h1_prev.2.1
    have hs2 : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c (idx_prev + 1) = 1 := by
      rw [hsucc_eq, heq, twoPartySeq_def,
        Nat.mod_eq_of_lt ((length_twoPartyWord hsum_le).symm ▸ h1_curr.1)]
      exact h1_curr.2.1
    exact twoParty_no_two_in_a_row (by exact_mod_cast hp₂)
      (by exact_mod_cast hp) hc0 idx_prev ⟨hs1, hs2⟩

/-! ### Exponents Conditions and Cut-Point Intervals -/

/-- Gap bounds `(eq_k1)` and `(eq_ki)` from Proposition `prop:increasing`. -/
def SatisfiesGapBounds (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) : Prop :=
  (∀ h0 : 0 < p₂, 1 ≤ k ⟨0, h0⟩ ∧ k ⟨0, h0⟩ ≤ p₁ / p₂) ∧
    ∀ i i' : Fin p₂, i < i' →
      ((i'.1 - i.1) * p₁) / p₂ ≤ ∑ j ∈ Finset.Ioc i i', k j ∧
        ∑ j ∈ Finset.Ioc i i', k j ≤ ((i'.1 - i.1) * p₁) / p₂ + 1

lemma satisfiesGapBounds_def (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) :
    SatisfiesGapBounds p₁ p₂ k =
      ((∀ h0 : 0 < p₂, 1 ≤ k ⟨0, h0⟩ ∧ k ⟨0, h0⟩ ≤ p₁ / p₂) ∧
        ∀ i i' : Fin p₂, i < i' →
          ((i'.1 - i.1) * p₁) / p₂ ≤ ∑ j ∈ Finset.Ioc i i', k j ∧
            ∑ j ∈ Finset.Ioc i i', k j ≤ ((i'.1 - i.1) * p₁) / p₂ + 1) := by
  unfold SatisfiesGapBounds; rfl

private lemma floor_nat_div_eq (a b : ℕ) :
    ⌊(a : ℝ) / (b : ℝ)⌋ = ((a / b : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb; · simp
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hb_pos).mpr (by exact_mod_cast Nat.div_mul_le_self a b), ?_⟩
  have hlt : (a : ℝ) < ((a / b + 1 : ℕ) : ℝ) * (b : ℝ) := by
    simpa [mul_comm] using (by exact_mod_cast Nat.lt_mul_div_succ a hb :
      (a : ℝ) < (b : ℝ) * ((a / b + 1 : ℕ) : ℝ))
  push_cast at hlt ⊢; exact (div_lt_iff₀ hb_pos).mpr hlt

theorem satisfiesGapBounds_iff_floor {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (k : Fin p₂ → ℕ) :
    SatisfiesGapBounds p₁ p₂ k ↔
      (1 ≤ (k ⟨0, hp₂⟩ : ℤ) ∧ (k ⟨0, hp₂⟩ : ℤ) ≤ ⌊(p₁ : ℝ) / p₂⌋) ∧
        ∀ i i' : Fin p₂, i < i' →
          ⌊(((i'.1 - i.1 : ℕ) : ℝ) * p₁) / p₂⌋ ≤ (∑ j ∈ Finset.Ioc i i', k j : ℤ) ∧
            (∑ j ∈ Finset.Ioc i i', k j : ℤ) ≤
              ⌊(((i'.1 - i.1 : ℕ) : ℝ) * p₁) / p₂⌋ + 1 := by
  rw [satisfiesGapBounds_def]
  have h0 : ⌊(p₁ : ℝ) / p₂⌋ = ((p₁ / p₂ : ℕ) : ℤ) := floor_nat_div_eq p₁ p₂
  have hdiff : ∀ i i' : Fin p₂,
      ⌊(((i'.1 - i.1 : ℕ) : ℝ) * p₁) / p₂⌋ = (((i'.1 - i.1) * p₁ / p₂ : ℕ) : ℤ) := fun i i' ↦ by
    simpa [Nat.cast_mul] using floor_nat_div_eq ((i'.1 - i.1) * p₁) p₂
  constructor
  · rintro ⟨hk0, hki⟩
    refine ⟨⟨by exact_mod_cast (hk0 hp₂).1, by rw [h0]; exact_mod_cast (hk0 hp₂).2⟩,
      fun i i' hii' ↦ ?_⟩
    rw [hdiff i i']
    exact ⟨by exact_mod_cast (hki i i' hii').1, by exact_mod_cast (hki i i' hii').2⟩
  · rintro ⟨⟨hk1, hk2⟩, hki⟩
    refine ⟨fun _ ↦ ⟨by exact_mod_cast hk1, by rw [h0] at hk2; exact_mod_cast hk2⟩,
      fun i i' hii' ↦ ?_⟩
    have h1 := (hki i i' hii').1; have h2 := (hki i i' hii').2
    rw [hdiff i i'] at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem one_le_of_satisfiesGapBounds {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {k : Fin p₂ → ℕ} (hk : SatisfiesGapBounds p₁ p₂ k) (i : Fin p₂) :
    1 ≤ k i := by
  rw [satisfiesGapBounds_def] at hk
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · exact (Fin.ext hi0 : i = ⟨0, hp₂⟩) ▸ (hk.1 hp₂).1
  · let i_prev : Fin p₂ := ⟨i.1 - 1, by omega⟩
    have hIoc : Finset.Ioc i_prev i = {i} := by
      ext j; simp only [Finset.mem_Ioc, Finset.mem_singleton, Fin.lt_def, Fin.le_def, i_prev,
        Fin.ext_iff]; omega
    have hlow := (hk.2 i_prev i (by simp [Fin.lt_def, i_prev]; omega)).1
    rw [hIoc, Finset.sum_singleton, (by simp [i_prev]; omega : i.1 - i_prev.1 = 1), one_mul] at hlow
    exact Nat.lt_of_lt_of_le (Nat.div_pos hp.le hp₂) hlow

theorem sum_le_of_satisfiesGapBounds {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {k : Fin p₂ → ℕ} (hk : SatisfiesGapBounds p₁ p₂ k) :
    ∑ i : Fin p₂, k i ≤ p₁ := by
  rw [satisfiesGapBounds_def] at hk
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp₂) with hp2_one | hp2_gt
  · subst hp2_one; simpa using (hk.1 Nat.one_pos).2
  · let i₀ : Fin p₂ := ⟨0, hp₂⟩
    let i₁ : Fin p₂ := ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩
    have huniv : Finset.univ = insert i₀ (Finset.Ioc i₀ i₁) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioc, Fin.lt_def, Fin.le_def,
        i₀, i₁, Fin.ext_iff, true_iff]; omega
    have hsum_split : ∑ i : Fin p₂, k i = k i₀ + ∑ j ∈ Finset.Ioc i₀ i₁, k j := by
      rw [huniv, Finset.sum_insert (by simp [Finset.mem_Ioc])]
    have hk0 := (hk.1 hp₂).2
    have hki := (hk.2 i₀ i₁ (by simp [Fin.lt_def, i₀, i₁]; omega)).2
    rw [(by simp [i₀, i₁] : i₁.1 - i₀.1 = p₂ - 1)] at hki
    set q := p₁ / p₂; set r := p₁ % p₂
    have hndvd : ¬ p₂ ∣ p₁ := fun hdvd ↦ by
      have hd1 : p₂ ∣ Nat.gcd p₁ p₂ := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop] at hd1; exact absurd (Nat.le_of_dvd Nat.one_pos hd1) (not_le_of_gt hp2_gt)
    have hmod_pos : 0 < r := Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
    have hmod_lt : r < p₂ := Nat.mod_lt p₁ hp₂
    have hdiv_modZ : (p₁ : ℤ) = (p₂ : ℤ) * q + r := by exact_mod_cast (Nat.div_add_mod p₁ p₂).symm
    have hdecomp : (p₂ - 1) * p₁ = p₂ * ((p₂ - 1) * q + (r - 1)) + (p₂ - r) := by
      zify [Nat.succ_le_of_lt hp₂, Nat.succ_le_of_lt hmod_pos, hmod_lt.le]; rw [hdiv_modZ]; ring
    have hdiv_eq : ((p₂ - 1) * p₁) / p₂ = (p₂ - 1) * q + (r - 1) := by
      rw [hdecomp, Nat.mul_add_div hp₂, Nat.div_eq_of_lt (by omega : p₂ - r < p₂), add_zero]
    have htotal_aux : q + ((p₂ - 1) * q + (r - 1) + 1) = p₂ * q + r := by
      zify [Nat.succ_le_of_lt hp₂, Nat.succ_le_of_lt hmod_pos]; ring
    rw [hdiv_eq] at hki; change k i₀ ≤ q at hk0
    have hdiv_mod : p₁ = p₂ * q + r := (Nat.div_add_mod p₁ p₂).symm; omega

/-- Left endpoint of the `i`-th cut-point constraint in (`c_interval`). -/
noncomputable def gapLowerBound (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) (i : Fin p₂) : ℝ :=
  ((p₂ : ℝ) * ((∑ j ∈ Finset.Iic i, k j : ℕ) - 1 : ℝ) - (p₁ : ℝ) * (i.1 : ℝ)) / ((p₁ : ℝ) - p₂)

lemma gapLowerBound_def (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) (i : Fin p₂) :
    gapLowerBound p₁ p₂ k i =
      ((p₂ : ℝ) * ((∑ j ∈ Finset.Iic i, k j : ℕ) - 1 : ℝ) - (p₁ : ℝ) * (i.1 : ℝ)) /
        ((p₁ : ℝ) - p₂) := by unfold gapLowerBound; rfl

/-- Right endpoint of the `i`-th cut-point constraint in (`c_interval`). -/
noncomputable def gapUpperBound (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) (i : Fin p₂) : ℝ :=
  ((p₂ : ℝ) * (∑ j ∈ Finset.Iic i, k j : ℕ) - (p₁ : ℝ) * (i.1 : ℝ)) / ((p₁ : ℝ) - p₂)

lemma gapUpperBound_def (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) (i : Fin p₂) :
    gapUpperBound p₁ p₂ k i =
      ((p₂ : ℝ) * (∑ j ∈ Finset.Iic i, k j : ℕ) - (p₁ : ℝ) * (i.1 : ℝ)) /
        ((p₁ : ℝ) - p₂) := by unfold gapUpperBound; rfl

/-- Cut-point interval (`c_interval`) for block exponents `k`. -/
noncomputable def gapInterval (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) : Set ℝ :=
  ⋂ i : Fin p₂, Set.Ico (gapLowerBound p₁ p₂ k i) (gapUpperBound p₁ p₂ k i)

lemma gapInterval_def (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) :
    gapInterval p₁ p₂ k =
      ⋂ i : Fin p₂, Set.Ico (gapLowerBound p₁ p₂ k i) (gapUpperBound p₁ p₂ k i) := by
  unfold gapInterval; rfl

@[simp] lemma mem_gapInterval_iff (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) (c : ℝ) :
    c ∈ gapInterval p₁ p₂ k ↔
      ∀ i : Fin p₂, gapLowerBound p₁ p₂ k i ≤ c ∧ c < gapUpperBound p₁ p₂ k i := by
  simp [gapInterval_def]

theorem gapInterval_eq_Ico {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (k : Fin p₂ → ℕ) :
    gapInterval p₁ p₂ k =
      Set.Ico
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp₂⟩⟩) (gapLowerBound p₁ p₂ k))
        (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp₂⟩⟩) (gapUpperBound p₁ p₂ k)) := by
  ext c; rw [mem_gapInterval_iff, Set.mem_Ico]
  simp only [Finset.sup'_le_iff, Finset.lt_inf'_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

/-! ### Proposition `prop:increasing` -/

private lemma nat_add_real_eq_zero {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : (n : ℝ) + c = 0) :
    n = 0 ∧ c = 0 :=
  ⟨by exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) = 0),
    by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

private lemma stationaryBeats_twoParty_zero_one_iff {p₁ p₂ : ℕ} (hp : p₂ < p₁)
    {c : ℝ} (hc : 0 ≤ c) (a₀ a₁ : ℕ) :
    stationaryBeats (twoPartyVotes (p₁ : ℝ) p₂) c (twoPartyNatVotes a₀ a₁) 0 1 ↔
      ((a₀ = 0 ∧ a₁ = 0 ∧ c = 0) ∨
        (0 < (a₁ : ℝ) + c ∧ (p₂ : ℝ) * ((a₀ : ℝ) + c) ≤ (p₁ : ℝ) * ((a₁ : ℝ) + c))) := by
  have hp_anti := twoPartyVotes_antitone (by exact_mod_cast hp.le : (p₂ : ℝ) ≤ p₁)
  by_cases h0 : (a₀ : ℝ) + c = 0 <;> by_cases h1 : (a₁ : ℝ) + c = 0
  · obtain ⟨ha0, hc0⟩ := nat_add_real_eq_zero hc h0; obtain ⟨ha1, _⟩ := nat_add_real_eq_zero hc h1
    rw [stationaryBeats_zero_zero_iff hp_anti
      (by simpa using h0 : (twoPartyNatVotes a₀ a₁ 0 : ℝ) + c = 0)
      (by simpa using h1 : (twoPartyNatVotes a₀ a₁ 1 : ℝ) + c = 0)]; simp [ha0, ha1, hc0]
  · have hpos1 : 0 < (a₁ : ℝ) + c := lt_of_le_of_ne (by positivity) (Ne.symm h1)
    have hprod : (p₂ : ℝ) * ((a₀ : ℝ) + c) ≤ (p₁ : ℝ) * ((a₁ : ℝ) + c) := by
      rw [h0, mul_zero]; positivity
    have hs : stationaryBeats (twoPartyVotes (p₁ : ℝ) p₂) c (twoPartyNatVotes a₀ a₁) 0 1 :=
      stationaryBeats_of_zero_pos (by simpa using h0) (by simpa using h1)
    simp [hs, hpos1, hprod]
  · have hnot : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ c = 0) := fun ⟨ha0, _, hc0⟩ ↦ h0 (by simp [ha0, hc0])
    have hs : ¬ stationaryBeats (twoPartyVotes (p₁ : ℝ) p₂) c (twoPartyNatVotes a₀ a₁) 0 1 :=
      not_stationaryBeats_of_pos_zero (by simpa using h0) (by simpa using h1)
    simp [hs, h1, hnot]
  · have hpos0 : 0 < (a₀ : ℝ) + c := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hpos1 : 0 < (a₁ : ℝ) + c := lt_of_le_of_ne (by positivity) (Ne.symm h1)
    rw [stationaryBeats_iff_of_pos (by simpa using hpos0) (by simpa using hpos1)]
    have hnot : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ c = 0) := fun ⟨ha0, _, hc0⟩ ↦ h0 (by simp [ha0, hc0])
    simp only [twoPartyNatVotes_zero, twoPartyNatVotes_one, twoPartyVotes_one,
      twoPartyVotes_zero, Fin.zero_lt_one, and_true, hnot, false_or, hpos1, true_and]
    exact ⟨fun h ↦ h.elim le_of_lt le_of_eq, fun h ↦ lt_or_eq_of_le h⟩

private lemma gapLowerBound_le_iff {p₁ p₂ : ℕ} (hp : p₂ < p₁) (k : Fin p₂ → ℕ) (i : Fin p₂)
    (c : ℝ) :
    gapLowerBound p₁ p₂ k i ≤ c ↔
      (p₂ : ℝ) * (((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) - 1 + c) ≤
        (p₁ : ℝ) * ((i.1 : ℝ) + c) := by
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  rw [gapLowerBound_def, div_le_iff₀ hden]; constructor <;> intro h <;> linarith

private lemma lt_gapUpperBound_iff {p₁ p₂ : ℕ} (hp : p₂ < p₁) (k : Fin p₂ → ℕ) (i : Fin p₂)
    (c : ℝ) :
    c < gapUpperBound p₁ p₂ k i ↔
      (p₁ : ℝ) * ((i.1 : ℝ) + c) < (p₂ : ℝ) * ((∑ j ∈ Finset.Iic i, k j : ℕ) + c) := by
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  rw [gapUpperBound_def, lt_div_iff₀ hden]; constructor <;> intro h <;> linarith

private lemma twoPartySeq_count_mod {p₁ p₂ : ℕ} {k : Fin p₂ → ℕ}
    (hsum : ∑ i : Fin p₂, k i ≤ p₁) (t : ℕ) :
    (fun j : Fin 2 ↦ (List.ofFn fun m : Fin t ↦ twoPartySeq p₁ p₂ k m).count j) =
      fun j ↦ (t / (p₁ + p₂)) * twoPartyNatVotes p₁ p₂ j +
        (List.ofFn fun m : Fin (t % (p₁ + p₂)) ↦ twoPartySeq p₁ p₂ k m).count j := by
  let cnt : ℕ → Fin 2 → ℕ := fun u j ↦ (List.ofFn fun m : Fin u ↦ twoPartySeq p₁ p₂ k m).count j
  have hcnt_period : cnt (p₁ + p₂) = twoPartyNatVotes p₁ p₂ := by
    ext j; dsimp [cnt]
    rw [countPrefix_ofFn_twoPartySeq hsum le_rfl j,
      List.take_of_length_le (by rw [length_twoPartyWord hsum])]
    fin_cases j <;> [simpa using count_zero_twoPartyWord hsum;
      simpa using count_one_twoPartyWord p₁ p₂ k]
  have hcnt_add : ∀ u j, cnt ((p₁ + p₂) + u) j = twoPartyNatVotes p₁ p₂ j + cnt u j := fun u j ↦ by
    have hsplit : (List.ofFn fun m : Fin ((p₁ + p₂) + u) ↦ twoPartySeq p₁ p₂ k m) =
        (List.ofFn fun m : Fin (p₁ + p₂) ↦ twoPartySeq p₁ p₂ k m) ++
          (List.ofFn fun m : Fin u ↦ twoPartySeq p₁ p₂ k m) := by
      apply List.ext_getElem (by simp)
      intro v hv1 _; simp only [List.length_ofFn] at hv1; simp only [List.getElem_ofFn]
      by_cases hv : v < p₁ + p₂
      · rw [List.getElem_append_left (by simp [hv]), List.getElem_ofFn]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        have hper := twoPartySeq_periodic p₁ p₂ k (v - (p₁ + p₂))
        rwa [(by omega : v - (p₁ + p₂) + (p₁ + p₂) = v)] at hper
    dsimp [cnt]; rw [hsplit, List.count_append]
    exact congrArg (· + _) (congrFun hcnt_period j)
  have hdiv : ∀ q r, cnt (q * (p₁ + p₂) + r) =
      fun j ↦ q * twoPartyNatVotes p₁ p₂ j + cnt r j := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      ext j; rw [(by ring : (q + 1) * (p₁ + p₂) + r = (p₁ + p₂) + (q * (p₁ + p₂) + r)),
        hcnt_add, ih]; dsimp only; ring
  have hmod_eq := hdiv (t / (p₁ + p₂)) (t % (p₁ + p₂))
  rwa [Nat.div_add_mod' t (p₁ + p₂)] at hmod_eq

/-- Equivalence between `seqApport (twoPartyVotes p₁ p₂) c = twoPartySeq p₁ p₂ k`
and `c ∈ gapInterval p₁ p₂ k` (for all `0 ≤ c`). -/
theorem seqApport_twoParty_eq_twoPartySeq_iff {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} (hc : 0 ≤ c) {k : Fin p₂ → ℕ} (hk1 : ∀ i, 1 ≤ k i)
    (hsum : ∑ i : Fin p₂, k i ≤ p₁) :
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k ↔
      c ∈ gapInterval p₁ p₂ k := by
  have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
  have hp₁R : (p₂ : ℝ) < p₁ := by exact_mod_cast hp
  let cnt : ℕ → Fin 2 → ℕ := fun t j ↦
    (List.ofFn fun m : Fin t ↦ twoPartySeq p₁ p₂ k m).count j
  have hcnt_eq : ∀ t,
      (∀ m < t, seqApport (twoPartyVotes (p₁ : ℝ) p₂) c m = twoPartySeq p₁ p₂ k m) →
      seqApportCount (twoPartyVotes (p₁ : ℝ) p₂) c t = cnt t := fun t ht ↦ by
    ext j; rw [seqApportCount_eq_count, seqApportPrefix_def]
    exact congrArg (fun f ↦ List.count j (List.ofFn f)) (funext fun m ↦ ht m.1 m.isLt)
  have hmk_cnt : ∀ {u a₀ a₁}, u ≤ p₁ + p₂ → ((twoPartyWord p₁ p₂ k).take u).count 0 = a₀ →
      ((twoPartyWord p₁ p₂ k).take u).count 1 = a₁ → cnt u = twoPartyNatVotes a₀ a₁ := by
    intro u a₀ a₁ hu h0 h1; ext j; dsimp [cnt]; rw [countPrefix_ofFn_twoPartySeq hsum hu j]
    fin_cases j <;> [simpa using h0; simpa using h1]
  constructor
  · intro heq; rw [mem_gapInterval_iff]; intro i
    have h1 := twoPartyWord_oneIdx_info (p₁ := p₁) k i
    let t₁ := (∑ j ∈ Finset.Iic i, k j) + i.1
    have ht₁_lt : t₁ < p₁ + p₂ := (length_twoPartyWord hsum).symm ▸ h1.1
    have hcnt_t₁ : seqApportCount (twoPartyVotes (p₁ : ℝ) p₂) c t₁ =
        twoPartyNatVotes (∑ j ∈ Finset.Iic i, k j) i.1 := by
      rw [hcnt_eq t₁ (fun m _ ↦ congrFun heq m)]; exact hmk_cnt ht₁_lt.le h1.2.2.1 h1.2.2.2
    have hs₁ : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c t₁ = 1 := by
      rw [heq, twoPartySeq_def, Nat.mod_eq_of_lt ht₁_lt]; exact h1.2.1
    have hbeats₁ : stationaryBeats (twoPartyVotes (p₁ : ℝ) p₂) c
        (twoPartyNatVotes (∑ j ∈ Finset.Iic i, k j) i.1) 1 0 := by
      rw [← hcnt_t₁, ← hs₁]; exact stationaryBeats_seqApport hc t₁ (hs₁.symm ▸ Fin.zero_ne_one)
    have hS_pos : 1 ≤ ∑ j ∈ Finset.Iic i, k j :=
      le_trans (hk1 i) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
    have hup : c < gapUpperBound p₁ p₂ k i := by
      rw [lt_gapUpperBound_iff hp]
      by_cases hcz : (i.1 : ℝ) + c = 0
      · obtain ⟨hi0, hc0⟩ := nat_add_real_eq_zero hc hcz
        have hSR : (0 : ℝ) < (∑ j ∈ Finset.Iic i, k j : ℕ) := by exact_mod_cast hS_pos
        rw [hi0, hc0, Nat.cast_zero, add_zero, mul_zero]; positivity
      · have hden1 : (twoPartyNatVotes (∑ j ∈ Finset.Iic i, k j) i.1 1 : ℝ) + c ≠ 0 := by
          simpa using hcz
        have hdenS : (twoPartyNatVotes (∑ j ∈ Finset.Iic i, k j) i.1 0 : ℝ) + c ≠ 0 := by
          have : (1 : ℝ) ≤ (∑ j ∈ Finset.Iic i, k j : ℕ) := by exact_mod_cast hS_pos
          simp only [twoPartyNatVotes_zero]; linarith
        simpa using mul_lt_mul_of_stationaryBeats_of_lt Fin.zero_lt_one hden1 hdenS hbeats₁
    let t₀ := (∑ j ∈ Finset.Iio i, k j) + i.1 + (k i - 1)
    have h0 := twoPartyWord_zero_before_info (p₁ := p₁) k i (Nat.sub_lt (hk1 i) Nat.one_pos)
    have ht₀_lt : t₀ < p₁ + p₂ := (length_twoPartyWord hsum).symm ▸ h0.1
    have hsub_eq : (∑ j ∈ Finset.Iio i, k j) + (k i - 1) = (∑ j ∈ Finset.Iic i, k j) - 1 := by
      rw [sum_Iic_eq_sum_Iio_add]; have := hk1 i; omega
    have hcnt_t₀ : seqApportCount (twoPartyVotes (p₁ : ℝ) p₂) c t₀ =
        twoPartyNatVotes ((∑ j ∈ Finset.Iic i, k j) - 1) i.1 := by
      rw [hcnt_eq t₀ (fun m _ ↦ congrFun heq m)]
      exact hmk_cnt ht₀_lt.le (hsub_eq ▸ h0.2.2.1) h0.2.2.2
    have hs₀ : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c t₀ = 0 := by
      rw [heq, twoPartySeq_def, Nat.mod_eq_of_lt ht₀_lt]; exact h0.2.1
    have hbeats₀ : stationaryBeats (twoPartyVotes (p₁ : ℝ) p₂) c
        (twoPartyNatVotes ((∑ j ∈ Finset.Iic i, k j) - 1) i.1) 0 1 := by
      rw [← hcnt_t₀, ← hs₀]; exact stationaryBeats_seqApport hc t₀ (hs₀.symm ▸ Fin.zero_ne_one.symm)
    have hlow : gapLowerBound p₁ p₂ k i ≤ c := by
      rw [gapLowerBound_le_iff hp]
      have hcast_sub : (((∑ j ∈ Finset.Iic i, k j) - 1 : ℕ) : ℝ) =
          ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) - 1 := by rw [Nat.cast_sub hS_pos, Nat.cast_one]
      rw [stationaryBeats_twoParty_zero_one_iff hp hc] at hbeats₀
      rcases hbeats₀ with ⟨hS0, hi0, hc0⟩ | ⟨_, hineq⟩
      · rw [← hcast_sub, hS0, hi0, hc0]; simp
      · rwa [← hcast_sub]
    exact ⟨hlow, hup⟩
  · intro hc_mem; rw [mem_gapInterval_iff] at hc_mem
    refine funext fun t ↦ ?_
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rw [seqApport_def, hcnt_eq t ih,
        show cnt t = fun j ↦ (t / (p₁ + p₂)) * twoPartyNatVotes p₁ p₂ j +
          cnt (t % (p₁ + p₂)) j from twoPartySeq_count_mod hsum t,
        stationaryWinner_twoParty_add_mul hp₂ hp.le hc (t / (p₁ + p₂))]
      let u := t % (p₁ + p₂)
      have hu_lt : u < p₁ + p₂ := Nat.mod_lt t (by omega)
      rw [(by simp [twoPartySeq_def, u, Nat.mod_eq_of_lt hu_lt] :
        twoPartySeq p₁ p₂ k t = twoPartySeq p₁ p₂ k u)]
      by_cases htail : ∑ j : Fin p₂, k j + p₂ ≤ u
      · let r := u - (∑ j : Fin p₂, k j + p₂)
        have hinfo := twoPartyWord_tail_info (p₁ := p₁) k (by omega : r < p₁ - ∑ j : Fin p₂, k j)
        have hu_eq : (∑ j : Fin p₂, k j) + p₂ + r = u := by omega
        have hcnt_u : cnt u = twoPartyNatVotes (∑ j : Fin p₂, k j + r) p₂ :=
          hmk_cnt hu_lt.le (hu_eq ▸ hinfo.2.2.1) (hu_eq ▸ hinfo.2.2.2)
        have hseq_val : twoPartySeq p₁ p₂ k u = 0 := by
          rw [twoPartySeq_def, Nat.mod_eq_of_lt hu_lt, ← hu_eq]; exact hinfo.2.1
        rw [hcnt_u, hseq_val, stationaryWinner_eq_iff hc]; intro j hj
        have hj1 : j = 1 := by fin_cases j <;> [exact absurd rfl hj; rfl]
        subst hj1; rw [stationaryBeats_twoParty_zero_one_iff hp hc]; right
        have ha0_lt : ((∑ j : Fin p₂, k j + r : ℕ) : ℝ) < p₁ := by
          exact_mod_cast (by omega : ∑ j : Fin p₂, k j + r < p₁)
        exact ⟨by positivity, by nlinarith⟩
      · have hu_blocks : u < (∑ j : Fin p₂, k j) + p₂ := lt_of_not_ge htail
        let S : Finset (Fin p₂) :=
          Finset.univ.filter fun m : Fin p₂ ↦ u ≤ (∑ j ∈ Finset.Iic m, k j) + m.1
        have hS_ne : S.Nonempty := ⟨⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Iic_last_eq hp₂]; dsimp; omega⟩⟩
        let i := S.min' hS_ne
        have hi_le : u ≤ (∑ j ∈ Finset.Iic i, k j) + i.1 :=
          (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
        have hi_ge : (∑ j ∈ Finset.Iio i, k j) + i.1 ≤ u := by
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
          · have hIio0 : Finset.Iio i = ∅ := by
              ext j; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, Fin.lt_def]; omega
            rw [hIio0, Finset.sum_empty, hi0]; exact Nat.zero_le u
          · let i_prev : Fin p₂ := ⟨i.1 - 1, by omega⟩
            have hnot_mem : i_prev ∉ S := fun hmem ↦
              not_lt_of_ge (Finset.min'_le S i_prev hmem) (by simp [Fin.lt_def, i_prev]; omega)
            have hu_gt : (∑ j ∈ Finset.Iic i_prev, k j) + (i.1 - 1) < u := by
              by_contra hle
              exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
            rw [Iio_eq_Iic_pred i hi_pos]; change (∑ j ∈ Finset.Iic i_prev, k j) + i.1 ≤ u; omega
        rcases eq_or_lt_of_le hi_le with hu_eq | hu_lt_idx
        · have h1 := twoPartyWord_oneIdx_info (p₁ := p₁) k i
          have hcnt_u : cnt u = twoPartyNatVotes (∑ j ∈ Finset.Iic i, k j) i.1 :=
            hmk_cnt hu_lt.le (hu_eq ▸ h1.2.2.1) (hu_eq ▸ h1.2.2.2)
          have hseq_val : twoPartySeq p₁ p₂ k u = 1 := by
            rw [twoPartySeq_def, Nat.mod_eq_of_lt hu_lt, hu_eq]; exact h1.2.1
          rw [hcnt_u, hseq_val, stationaryWinner_eq_iff hc]; intro j hj
          have hj0 : j = 0 := by fin_cases j <;> [rfl; exact absurd rfl hj]
          subst hj0
          have hup := (lt_gapUpperBound_iff hp k i c).mp (hc_mem i).2
          have hS_pos : 1 ≤ ∑ j ∈ Finset.Iic i, k j := le_trans (hk1 i)
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl))
          have hpos0 : 0 < (twoPartyNatVotes (∑ j ∈ Finset.Iic i, k j) i.1 0 : ℝ) + c := by
            have : (1 : ℝ) ≤ (∑ j ∈ Finset.Iic i, k j : ℕ) := by exact_mod_cast hS_pos
            simp only [twoPartyNatVotes_zero]; linarith
          by_cases hcz : (twoPartyNatVotes (∑ j ∈ Finset.Iic i, k j) i.1 1 : ℝ) + c = 0
          · exact stationaryBeats_of_zero_pos hcz hpos0.ne'
          · have hpos1 := lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hc) (Ne.symm hcz)
            rw [stationaryBeats_iff_of_pos hpos1 hpos0]; left; simpa using hup
        · let r := u - ((∑ j ∈ Finset.Iio i, k j) + i.1)
          have hr_lt : r < k i := by have := sum_Iic_eq_sum_Iio_add k i; omega
          have h0 := twoPartyWord_zero_before_info (p₁ := p₁) k i hr_lt
          have hu_eq : (∑ j ∈ Finset.Iio i, k j) + i.1 + r = u := by omega
          have hcnt_u : cnt u = twoPartyNatVotes ((∑ j ∈ Finset.Iio i, k j) + r) i.1 :=
            hmk_cnt hu_lt.le (hu_eq ▸ h0.2.2.1) (hu_eq ▸ h0.2.2.2)
          have hseq_val : twoPartySeq p₁ p₂ k u = 0 := by
            rw [twoPartySeq_def, Nat.mod_eq_of_lt hu_lt, ← hu_eq]; exact h0.2.1
          rw [hcnt_u, hseq_val, stationaryWinner_eq_iff hc]; intro j hj
          have hj1 : j = 1 := by fin_cases j <;> [exact absurd rfl hj; rfl]
          subst hj1; rw [stationaryBeats_twoParty_zero_one_iff hp hc]
          have hlow := (gapLowerBound_le_iff hp k i c).mp (hc_mem i).1
          have ha0_le : ((∑ j ∈ Finset.Iio i, k j + r : ℕ) : ℝ) ≤
              ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) - 1 := by
            rw [sum_Iic_eq_sum_Iio_add]
            have h1 : (r : ℝ) ≤ ((k i - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt hr_lt
            rw [Nat.cast_sub (hk1 i), Nat.cast_one] at h1; push_cast; linarith
          by_cases hcz : (i.1 : ℝ) + c = 0
          · obtain ⟨hi0, hc0⟩ := nat_add_real_eq_zero hc hcz
            have hle0 : ((∑ j ∈ Finset.Iio i, k j + r : ℕ) : ℝ) ≤ 0 := by
              have : ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) - 1 ≤ 0 := by nlinarith [hlow, hi0, hc0]
              linarith
            exact Or.inl ⟨by exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _), hi0, hc0⟩
          · have hpos1 := lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hc) (Ne.symm hcz)
            exact Or.inr ⟨hpos1, (mul_le_mul_of_nonneg_left (by linarith) hp₂R.le).trans hlow⟩

/-- Explicit floor formulas (`ki_formulas`) for the block exponents when
`c ∈ gapInterval p₁ p₂ k`. -/
theorem twoParty_gap_formulas_of_mem {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} {k : Fin p₂ → ℕ} (hmem : c ∈ gapInterval p₁ p₂ k) :
    let C_c := ((p₁ : ℝ) - p₂) * c / p₂
    (∀ i : Fin p₂, (∑ j ∈ Finset.Iic i, k j : ℤ) = ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ + 1) ∧
      ((k ⟨0, hp₂⟩ : ℤ) = ⌊C_c⌋ + 1) ∧
      (∀ i : Fin p₂, 0 < i.1 →
        (k i : ℤ) = ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ -
          ⌊(p₁ : ℝ) / p₂ * ((i.1 : ℝ) - 1) + C_c⌋) ∧
      ((p₁ : ℤ) - (∑ i : Fin p₂, k i : ℕ) =
        (p₁ : ℤ) - ⌊(p₁ : ℝ) / p₂ * ((p₂ : ℝ) - 1) + C_c⌋ - 1) := by
  intro C_c; rw [mem_gapInterval_iff] at hmem
  have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
  have hprefix : ∀ i : Fin p₂,
      (∑ j ∈ Finset.Iic i, k j : ℤ) = ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ + 1 := fun i ↦ by
    have hlow := (gapLowerBound_le_iff hp k i c).mp (hmem i).1
    have hup := (lt_gapUpperBound_iff hp k i c).mp (hmem i).2
    have hdiv1 := (le_div_iff₀ hp₂R).mpr (by linarith :
      (((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) - 1 + c) * p₂ ≤ (p₁ : ℝ) * ((i.1 : ℝ) + c))
    have hdiv2 := (div_lt_iff₀ hp₂R).mpr (by linarith :
      (p₁ : ℝ) * ((i.1 : ℝ) + c) < (((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) + c) * p₂)
    have hCc_eq : (p₁ : ℝ) * ((i.1 : ℝ) + c) / p₂ - c = (p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c := by
      dsimp [C_c]; field_simp [hp₂R.ne']; ring
    have hfl : ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ = (∑ j ∈ Finset.Iic i, k j : ℤ) - 1 := by
      rw [Int.floor_eq_iff]; push_cast; rw [Nat.cast_sum] at hdiv1 hdiv2; constructor <;> linarith
    omega
  refine ⟨hprefix, ?_, ?_, ?_⟩
  · have h0 := hprefix ⟨0, hp₂⟩; rw [Iic_zero_eq hp₂, Finset.sum_singleton] at h0; simpa using h0
  · intro i hi_pos
    have h1 := hprefix i; have h2 := hprefix ⟨i.1 - 1, by omega⟩
    have hIicZ : ∑ j ∈ Finset.Iic i, (k j : ℤ) =
        ∑ j ∈ Finset.Iic (⟨i.1 - 1, by omega⟩ : Fin p₂), (k j : ℤ) + (k i : ℤ) := by
      exact_mod_cast sum_Iic_pred_add k i hi_pos
    have hcast_prev : ((⟨i.1 - 1, by omega⟩ : Fin p₂).1 : ℝ) = (i.1 : ℝ) - 1 := by
      rw [Nat.cast_sub hi_pos, Nat.cast_one]
    rw [hcast_prev] at h2; omega
  · have hlast := hprefix ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩
    rw [Iic_last_eq hp₂, (by dsimp; rw [Nat.cast_sub hp₂, Nat.cast_one] :
      ((⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩ : Fin p₂).1 : ℝ) = (p₂ : ℝ) - 1),
      ← Nat.cast_sum] at hlast
    omega

/-- **Proposition `prop:increasing`, Part 2 (`ki_formulas`)**: Explicit floor formulas
for block exponents when `seqApport (twoPartyVotes p₁ p₂) c = twoPartySeq p₁ p₂ k`
for `c ∈ [0, 1]`. -/
theorem twoParty_gap_formulas {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {k : Fin p₂ → ℕ}
    (heq : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k) :
    let C_c := ((p₁ : ℝ) - p₂) * c / p₂
    (∀ i : Fin p₂, (∑ j ∈ Finset.Iic i, k j : ℤ) = ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ + 1) ∧
      ((k ⟨0, hp₂⟩ : ℤ) = ⌊C_c⌋ + 1) ∧
      (∀ i : Fin p₂, 0 < i.1 →
        (k i : ℤ) = ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ -
          ⌊(p₁ : ℝ) / p₂ * ((i.1 : ℝ) - 1) + C_c⌋) ∧
      ((p₁ - ∑ i : Fin p₂, k i : ℕ) : ℤ) =
        (p₁ : ℤ) - ⌊(p₁ : ℝ) / p₂ * ((p₂ : ℝ) - 1) + C_c⌋ - 1 := by
  obtain ⟨hk1, hsum⟩ := twoPartySeq_eq_implies_bounds hp₂ hp hc0 hc1 heq
  have hforms := twoParty_gap_formulas_of_mem hp₂ hp
    ((seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hc0 hk1 hsum).mp heq)
  refine ⟨hforms.1, hforms.2.1, hforms.2.2.1, ?_⟩; rw [Nat.cast_sub hsum]; exact hforms.2.2.2

/-- Under `SatisfiesGapBounds p₁ p₂ k` (`0 < p₂ < p₁` and `Nat.Coprime p₁ p₂`),
`gapInterval p₁ p₂ k` is nonempty and contained in `[0, ∞)`. -/
theorem gapInterval_nonempty_of_satisfiesGapBounds {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {k : Fin p₂ → ℕ} (hk : SatisfiesGapBounds p₁ p₂ k) :
    (gapInterval p₁ p₂ k).Nonempty ∧ ∀ c ∈ gapInterval p₁ p₂ k, 0 ≤ c := by
  have hne : (Finset.univ : Finset (Fin p₂)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hp₂⟩⟩
  set L := Finset.univ.sup' hne (gapLowerBound p₁ p₂ k)
  set U := Finset.univ.inf' hne (gapUpperBound p₁ p₂ k)
  obtain ⟨i, _, hiL⟩ := Finset.exists_mem_eq_sup' hne (gapLowerBound p₁ p₂ k)
  obtain ⟨i', _, hi'U⟩ := Finset.exists_mem_eq_inf' hne (gapUpperBound p₁ p₂ k)
  have hden_pos : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  have hLU : L < U := by
    dsimp only [L, U]
    rw [hiL, hi'U, gapLowerBound_def, gapUpperBound_def, div_lt_div_iff_of_pos_right hden_pos]
    rcases lt_trichotomy i i' with hlt | rfl | hgt
    · have hreal_lt : ((i'.1 - i.1 : ℕ) : ℝ) * p₁ <
          (p₂ : ℝ) * ((∑ j ∈ Finset.Ioc i i', k j : ℕ) + 1) := by
        exact_mod_cast lt_of_lt_of_le
          (by simpa [mul_add] using Nat.lt_mul_div_succ ((i'.1 - i.1) * p₁) hp₂)
          (Nat.mul_le_mul_left p₂ (Nat.add_le_add_right (hk.2 i i' hlt).1 1))
      rw [Nat.cast_sub (Fin.lt_def.mp hlt).le] at hreal_lt
      have hsplitR : ((∑ j ∈ Finset.Iic i', k j : ℕ) : ℝ) =
          (∑ j ∈ Finset.Iic i, k j : ℕ) + (∑ j ∈ Finset.Ioc i i', k j : ℕ) := by
        exact_mod_cast sum_Iic_union_Ioc k hlt
      rw [hsplitR]; linarith
    · have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
      linarith
    · have hdiff_pos : 0 < i.1 - i'.1 := by have := Fin.lt_def.mp hgt; omega
      have hndvd : ¬ p₂ ∣ (i.1 - i'.1) * p₁ := fun hdvd ↦
        absurd (Nat.le_of_dvd hdiff_pos (hcop.symm.dvd_of_dvd_mul_right hdvd))
          (not_le_of_gt (by omega : i.1 - i'.1 < p₂))
      have hmod_pos : 0 < ((i.1 - i'.1) * p₁) % p₂ :=
        Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
      have hdiv_lt : p₂ * (((i.1 - i'.1) * p₁) / p₂) < (i.1 - i'.1) * p₁ := by
        have := Nat.div_add_mod ((i.1 - i'.1) * p₁) p₂; omega
      have hnat_lt : p₂ * (∑ j ∈ Finset.Ioc i' i, k j - 1) < (i.1 - i'.1) * p₁ :=
        lt_of_le_of_lt (Nat.mul_le_mul_left p₂ (Nat.sub_le_of_le_add (hk.2 i' i hgt).2)) hdiv_lt
      have hsum_pos : 1 ≤ ∑ j ∈ Finset.Ioc i' i, k j :=
        Nat.lt_of_lt_of_le (Nat.div_pos (le_trans hp.le (Nat.le_mul_of_pos_left p₁ hdiff_pos)) hp₂)
          (hk.2 i' i hgt).1
      have hreal_lt : (p₂ : ℝ) * (((∑ j ∈ Finset.Ioc i' i, k j : ℕ) : ℝ) - 1) <
          ((i.1 - i'.1 : ℕ) : ℝ) * p₁ := by
        rw [← (by rw [Nat.cast_sub hsum_pos, Nat.cast_one] :
          ((∑ j ∈ Finset.Ioc i' i, k j - 1 : ℕ) : ℝ) = (∑ j ∈ Finset.Ioc i' i, k j : ℕ) - 1)]
        exact_mod_cast hnat_lt
      rw [Nat.cast_sub (Fin.lt_def.mp hgt).le] at hreal_lt
      have hsplitR : ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) =
          (∑ j ∈ Finset.Iic i', k j : ℕ) + (∑ j ∈ Finset.Ioc i' i, k j : ℕ) := by
        exact_mod_cast sum_Iic_union_Ioc k hgt
      rw [hsplitR]; linarith
  have hnonneg : ∀ c ∈ gapInterval p₁ p₂ k, 0 ≤ c := fun c hc ↦ by
    rw [mem_gapInterval_iff] at hc
    have hlow0 : 0 ≤ gapLowerBound p₁ p₂ k ⟨0, hp₂⟩ := by
      rw [gapLowerBound_def, Iic_zero_eq hp₂, Finset.sum_singleton]
      have hk0R : (1 : ℝ) ≤ k ⟨0, hp₂⟩ := by exact_mod_cast (hk.1 hp₂).1
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hden_pos.le
    exact hlow0.trans (hc ⟨0, hp₂⟩).1
  exact ⟨⟨L, by rw [gapInterval_eq_Ico hp₂]; exact ⟨le_rfl, hLU⟩⟩, hnonneg⟩

/-- `SatisfiesGapBounds p₁ p₂ k` guarantees existence of a nonnegative cut point `c ≥ 0`
realizing `twoPartySeq p₁ p₂ k` (possibly with `c > 1`, as in
`gapBounds_counterexample_seven_three`). -/
theorem exists_nonneg_cutPoint_twoPartySeq_of_satisfiesGapBounds {p₁ p₂ : ℕ} (hp₂ : 0 < p₂)
    (hp : p₂ < p₁) (hcop : Nat.Coprime p₁ p₂) {k : Fin p₂ → ℕ} (hk : SatisfiesGapBounds p₁ p₂ k) :
    ∃ c : ℝ, 0 ≤ c ∧ seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k := by
  obtain ⟨⟨c, hc⟩, hnonneg⟩ := gapInterval_nonempty_of_satisfiesGapBounds hp₂ hp hcop hk
  exact ⟨c, hnonneg c hc, (seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp (hnonneg c hc)
    (one_le_of_satisfiesGapBounds hp₂ hp hk)
    (sum_le_of_satisfiesGapBounds hp₂ hp hcop hk)).mpr hc⟩

/-- **Proposition `prop:increasing`, Part 1 (repaired)**: A block sequence `twoPartySeq p₁ p₂ k`
corresponds to a stationary divisor method with `c ∈ [0, 1]` if and only if `k` satisfies
`SatisfiesGapBounds p₁ p₂ k` together with the prefix upper bounds
`∑ j ∈ Finset.Iic i, k j ≤ ((i.1 + 1) * p₁) / p₂`. -/
theorem exists_cutPoint_twoPartySeq_iff {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) (k : Fin p₂ → ℕ) :
    (∃ c ∈ Set.Icc (0 : ℝ) 1,
        seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k) ↔
      SatisfiesGapBounds p₁ p₂ k ∧
        ∀ i : Fin p₂, ∑ j ∈ Finset.Iic i, k j ≤ ((i.1 + 1) * p₁) / p₂ := by
  constructor
  · rintro ⟨c, ⟨hc0, hc1⟩, heq⟩
    obtain ⟨hk1, hsum⟩ := twoPartySeq_eq_implies_bounds hp₂ hp hc0 hc1 heq
    have hc_mem := (seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hc0 hk1 hsum).mp heq
    rw [mem_gapInterval_iff] at hc_mem
    have hpre : ∀ i : Fin p₂, ∑ j ∈ Finset.Iic i, k j ≤ ((i.1 + 1) * p₁) / p₂ := fun i ↦ by
      have hlow := (gapLowerBound_le_iff hp k i c).mp (hc_mem i).1
      have hle_R : (p₂ : ℝ) * (∑ j ∈ Finset.Iic i, k j : ℕ) ≤
          ((i.1 + 1 : ℕ) : ℝ) * (p₁ : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith [hc1, (by positivity : (0 : ℝ) ≤ p₂), (by exact_mod_cast hp : (p₂ : ℝ) < p₁)]
      rw [Nat.le_div_iff_mul_le hp₂, mul_comm]; exact_mod_cast hle_R
    have hk0 : ∀ h0 : 0 < p₂, 1 ≤ k ⟨0, h0⟩ ∧ k ⟨0, h0⟩ ≤ p₁ / p₂ := fun _ ↦
      ⟨hk1 ⟨0, hp₂⟩, by simpa [Iic_zero_eq hp₂] using hpre ⟨0, hp₂⟩⟩
    have hki : ∀ i i' : Fin p₂, i < i' →
        ((i'.1 - i.1) * p₁) / p₂ ≤ ∑ j ∈ Finset.Ioc i i', k j ∧
          ∑ j ∈ Finset.Ioc i i', k j ≤ ((i'.1 - i.1) * p₁) / p₂ + 1 := fun i i' hii' ↦ by
      have hsplitR : ((∑ j ∈ Finset.Iic i', k j : ℕ) : ℝ) =
          (∑ j ∈ Finset.Iic i, k j : ℕ) + (∑ j ∈ Finset.Ioc i i', k j : ℕ) := by
        exact_mod_cast sum_Iic_union_Ioc k hii'
      have hlow1 := (gapLowerBound_le_iff hp k i c).mp (hc_mem i).1
      have hup1 := (lt_gapUpperBound_iff hp k i' c).mp (hc_mem i').2
      rw [hsplitR] at hup1
      have hlt_low : ((i'.1 - i.1 : ℕ) : ℝ) * p₁ <
          (p₂ : ℝ) * ((∑ j ∈ Finset.Ioc i i', k j : ℕ) + 1) := by
        rw [Nat.cast_sub (Fin.lt_def.mp hii').le]; linarith
      have hlt_div : ((i'.1 - i.1) * p₁) / p₂ < ∑ j ∈ Finset.Ioc i i', k j + 1 :=
        (Nat.div_lt_iff_lt_mul hp₂).mpr
          (by simpa [mul_comm p₂] using (by exact_mod_cast hlt_low :
            (i'.1 - i.1) * p₁ < p₂ * (∑ j ∈ Finset.Ioc i i', k j + 1)))
      have hlow2 := (gapLowerBound_le_iff hp k i' c).mp (hc_mem i').1
      have hup2 := (lt_gapUpperBound_iff hp k i c).mp (hc_mem i).2
      rw [hsplitR] at hlow2
      have hsum_pos : 1 ≤ ∑ j ∈ Finset.Ioc i i', k j := le_trans (hk1 i')
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ioc.mpr ⟨hii', le_rfl⟩))
      have hlt_up : (p₂ : ℝ) * (((∑ j ∈ Finset.Ioc i i', k j : ℕ) : ℝ) - 1) <
          ((i'.1 - i.1 : ℕ) : ℝ) * p₁ := by
        rw [Nat.cast_sub (Fin.lt_def.mp hii').le]; linarith
      have hnat_up : p₂ * (∑ j ∈ Finset.Ioc i i', k j - 1) < (i'.1 - i.1) * p₁ := by
        rw [← (by rw [Nat.cast_sub hsum_pos, Nat.cast_one] :
          ((∑ j ∈ Finset.Ioc i i', k j - 1 : ℕ) : ℝ) = (∑ j ∈ Finset.Ioc i i', k j : ℕ) - 1)]
          at hlt_up
        exact_mod_cast hlt_up
      have hle_div : ∑ j ∈ Finset.Ioc i i', k j - 1 ≤ ((i'.1 - i.1) * p₁) / p₂ :=
        (Nat.le_div_iff_mul_le hp₂).mpr (by simpa [mul_comm p₂] using hnat_up.le)
      exact ⟨by omega, by omega⟩
    exact ⟨⟨hk0, hki⟩, hpre⟩
  · rintro ⟨hk, hpre⟩
    obtain ⟨⟨c₀, hc₀⟩, hnonneg⟩ := gapInterval_nonempty_of_satisfiesGapBounds hp₂ hp hcop hk
    have hne : (Finset.univ : Finset (Fin p₂)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hp₂⟩⟩
    set L := Finset.univ.sup' hne (gapLowerBound p₁ p₂ k)
    rw [gapInterval_eq_Ico hp₂] at hc₀
    have hL_mem : L ∈ gapInterval p₁ p₂ k := by
      rw [gapInterval_eq_Ico hp₂]; exact ⟨le_rfl, lt_of_le_of_lt hc₀.1 hc₀.2⟩
    have hL0 : 0 ≤ L := hnonneg L hL_mem
    have hL1 : L ≤ 1 := by
      rw [Finset.sup'_le_iff]; intro i _; rw [gapLowerBound_le_iff hp]
      have hR : (p₂ : ℝ) * ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) ≤ ((i.1 : ℝ) + 1) * (p₁ : ℝ) := by
        exact_mod_cast (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp₂).mp (hpre i) :
          p₂ * ∑ j ∈ Finset.Iic i, k j ≤ (i.1 + 1) * p₁)
      linarith
    exact ⟨L, ⟨hL0, hL1⟩, (seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hL0
      (one_le_of_satisfiesGapBounds hp₂ hp hk)
      (sum_le_of_satisfiesGapBounds hp₂ hp hcop hk)).mpr hL_mem⟩

private lemma floor_sub_le_sub_floor (x y : ℝ) :
    ⌊y - x⌋ ≤ ⌊y⌋ - ⌊x⌋ ∧ ⌊y⌋ - ⌊x⌋ ≤ ⌊y - x⌋ + 1 := by
  refine ⟨?_, ?_⟩
  · have := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (y - x), Int.floor_le x] :
      ((⌊y - x⌋ + ⌊x⌋ : ℤ) : ℝ) ≤ y); omega
  · have := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le y, Int.lt_floor_add_one x] :
      ((⌊y⌋ - ⌊x⌋ - 1 : ℤ) : ℝ) ≤ y - x); omega

private lemma floor_step_bounds (x y : ℝ) (h0 : 0 ≤ y - x) (h1 : y - x < 1) :
    ⌊x⌋ ≤ ⌊y⌋ ∧ ⌊y⌋ ≤ ⌊x⌋ + 1 := by
  refine ⟨Int.floor_mono (by linarith), ?_⟩
  have := Int.le_floor.mpr (by push_cast; linarith [Int.floor_le y] : ((⌊y⌋ - 1 : ℤ) : ℝ) ≤ x)
  omega

/-- Existence and uniqueness of the periodic block representation `twoPartySeq p₁ p₂ k`
for every `c ∈ [0, 1]` and `0 < p₂ < p₁`. -/
theorem exists_twoPartySeq_of_seqApport {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃! k : Fin p₂ → ℕ, SatisfiesGapBounds p₁ p₂ k ∧
      (∀ i : Fin p₂, ∑ j ∈ Finset.Iic i, k j ≤ ((i.1 + 1) * p₁) / p₂) ∧
      seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k := by
  let C_c := ((p₁ : ℝ) - p₂) * c / p₂
  have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
  have hp₁R : (p₂ : ℝ) < p₁ := by exact_mod_cast hp
  have hCc_nonneg : 0 ≤ C_c := div_nonneg (mul_nonneg (by linarith) hc0) hp₂R.le
  have hCc_upper : C_c ≤ (p₁ : ℝ) / p₂ - 1 := by
    have hdiv : ((p₁ : ℝ) / p₂ - 1) * p₂ = p₁ - p₂ := by field_simp [hp₂R.ne']
    dsimp [C_c]; rw [div_le_iff₀ hp₂R, hdiv]; nlinarith [hp₁R, hc1]
  let F : ℕ → ℤ := fun m ↦ ⌊(p₁ : ℝ) / p₂ * (m : ℝ) + C_c⌋ + 1
  have hF_step : ∀ m : ℕ, F m + 1 ≤ F (m + 1) := fun m ↦ by
    dsimp [F]; have h1 : (1 : ℝ) < (p₁ : ℝ) / p₂ := (one_lt_div hp₂R).mpr hp₁R
    have hfl := Int.floor_mono (by push_cast; linarith :
      (p₁ : ℝ) / p₂ * (m : ℝ) + C_c + (1 : ℤ) ≤ (p₁ : ℝ) / p₂ * ((m + 1 : ℕ) : ℝ) + C_c)
    rw [Int.floor_add_intCast] at hfl; omega
  have hF0_pos : 1 ≤ F 0 := by
    have : (0 : ℤ) ≤ ⌊(p₁ : ℝ) / p₂ * (0 : ℕ) + C_c⌋ := by
      rw [Int.floor_nonneg]; simpa using hCc_nonneg
    dsimp [F]; omega
  let k : Fin p₂ → ℕ := fun i ↦ if i.1 = 0 then (F 0).toNat else (F i.1 - F (i.1 - 1)).toNat
  have hsum_Iic : ∀ i : Fin p₂, ∑ j ∈ Finset.Iic i, (k j : ℤ) = F i.1 := by
    have haux : ∀ m : ℕ, ∀ hm : m < p₂,
        ∑ j ∈ Finset.Iic (⟨m, hm⟩ : Fin p₂), (k j : ℤ) = F m := fun m ↦ by
      induction m with
      | zero =>
        intro hm; rw [Iic_zero_eq hm, Finset.sum_singleton]; simp only [k, ↓reduceIte]; omega
      | succ m ih =>
        intro hm
        have hsplit : ∑ j ∈ Finset.Iic (⟨m + 1, hm⟩ : Fin p₂), (k j : ℤ) =
            ∑ j ∈ Finset.Iic (⟨m, by omega⟩ : Fin p₂), (k j : ℤ) + (k ⟨m + 1, hm⟩ : ℤ) := by
          exact_mod_cast sum_Iic_pred_add k ⟨m + 1, hm⟩ (Nat.succ_pos m)
        rw [hsplit, ih (by omega)]
        simp only [k, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have := hF_step m; omega
    intro i; exact haux i.1 i.isLt
  have hk1 : ∀ i : Fin p₂, 1 ≤ k i := fun i ↦ by
    dsimp [k]; split_ifs
    · omega
    · have := hF_step (i.1 - 1); rw [(by omega : i.1 - 1 + 1 = i.1)] at this; omega
  have hpre : ∀ i : Fin p₂, ∑ j ∈ Finset.Iic i, k j ≤ ((i.1 + 1) * p₁) / p₂ := fun i ↦ by
    have hfl_le : F i.1 ≤ (((i.1 + 1) * p₁ / p₂ : ℕ) : ℤ) := by
      rw [← floor_nat_div_eq]; dsimp [F]
      have hdiv_add : (((i.1 + 1) * p₁ : ℕ) : ℝ) / p₂ =
          (p₁ : ℝ) / p₂ * (i.1 : ℝ) + (p₁ : ℝ) / p₂ := by push_cast; field_simp [hp₂R.ne']
      have hfl := Int.floor_mono (by rw [hdiv_add]; linarith [hCc_upper] :
        (p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c + 1 ≤ (((i.1 + 1) * p₁ : ℕ) : ℝ) / p₂)
      have hfl1 : ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ + 1 =
          ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c + (1 : ℤ)⌋ := (Int.floor_add_intCast _ 1).symm
      push_cast at hfl1; omega
    have hsum_cast : ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℤ) = F i.1 := by
      rw [Nat.cast_sum]; exact hsum_Iic i
    omega
  have hsum : ∑ i : Fin p₂, k i ≤ p₁ := by
    have hlast := hpre ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩
    rw [Iic_last_eq hp₂] at hlast; dsimp at hlast
    rwa [(by omega : p₂ - 1 + 1 = p₂), Nat.mul_div_right p₁ hp₂] at hlast
  have hc_mem : c ∈ gapInterval p₁ p₂ k := by
    rw [mem_gapInterval_iff]; intro i
    have hS : ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℝ) =
        (⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ : ℝ) + 1 := by
      exact_mod_cast (by rw [Nat.cast_sum]; exact hsum_Iic i :
        ((∑ j ∈ Finset.Iic i, k j : ℕ) : ℤ) = F i.1)
    have hfl_lo := Int.floor_le ((p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c)
    have hfl_hi := Int.lt_floor_add_one ((p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c)
    have hCc_mul : (p₂ : ℝ) * C_c = ((p₁ : ℝ) - p₂) * c := by dsimp [C_c]; field_simp [hp₂R.ne']
    have hdiv_mul : (p₂ : ℝ) * ((p₁ : ℝ) / p₂ * (i.1 : ℝ)) = (p₁ : ℝ) * (i.1 : ℝ) := by
      field_simp [hp₂R.ne']
    refine ⟨?_, ?_⟩
    · rw [gapLowerBound_le_iff hp, hS]
      have hmul := mul_le_mul_of_nonneg_left (by linarith :
        (⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ : ℝ) + c ≤ (p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c + c)
        hp₂R.le
      linarith
    · rw [lt_gapUpperBound_iff hp, hS]
      have hmul := mul_lt_mul_of_pos_left (by linarith :
        (p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c + c < (⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ : ℝ) + 1 + c)
        hp₂R
      linarith
  have hseq := (seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hc0 hk1 hsum).mpr hc_mem
  have hgap : SatisfiesGapBounds p₁ p₂ k := by
    rw [satisfiesGapBounds_iff_floor hp₂]
    refine ⟨⟨by exact_mod_cast hk1 ⟨0, hp₂⟩, ?_⟩, fun i i' hii' ↦ ?_⟩
    · have h0 := hpre ⟨0, hp₂⟩
      rw [Iic_zero_eq hp₂, Finset.sum_singleton, zero_add, one_mul] at h0
      rw [floor_nat_div_eq]; exact_mod_cast h0
    · have hsplit_cast : ∑ j ∈ Finset.Iic i', (k j : ℤ) =
          ∑ j ∈ Finset.Iic i, (k j : ℤ) + ∑ j ∈ Finset.Ioc i i', (k j : ℤ) := by
        exact_mod_cast sum_Iic_union_Ioc k hii'
      have hsum_diff : ∑ j ∈ Finset.Ioc i i', (k j : ℤ) =
          ⌊(p₁ : ℝ) / p₂ * (i'.1 : ℝ) + C_c⌋ - ⌊(p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c⌋ := by
        have h1 := hsum_Iic i; have h2 := hsum_Iic i'; dsimp [F] at h1 h2; omega
      have hfl := floor_sub_le_sub_floor ((p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c)
        ((p₁ : ℝ) / p₂ * (i'.1 : ℝ) + C_c)
      have hsub_eq : ((p₁ : ℝ) / p₂ * (i'.1 : ℝ) + C_c) -
          ((p₁ : ℝ) / p₂ * (i.1 : ℝ) + C_c) = (((i'.1 - i.1 : ℕ) : ℝ) * p₁) / p₂ := by
        rw [Nat.cast_sub (Fin.lt_def.mp hii').le]; ring
      rwa [hsub_eq, ← hsum_diff] at hfl
  exact ⟨k, ⟨hgap, hpre, hseq⟩, fun k' ⟨_, _, heq'⟩ ↦
    twoPartySeq_injective (twoPartySeq_eq_implies_bounds hp₂ hp hc0 hc1 heq').2 hsum
      (heq'.symm.trans hseq)⟩

/-! ### Theorem `amax` (with Erratum Repaired) -/

lemma twoPartyJump_iff_floor_diff {p₂ b : ℕ} (hb0 : 0 < b) (hb : b < p₂)
    (fract : ℝ) (hf0 : 0 ≤ fract) (hf1 : fract < 1) {m : ℕ} (hm0 : 0 < m) (hm : m < p₂) :
    (∃ j ∈ Finset.Icc 1 b, (m : ℤ) = ⌈((j : ℝ) - fract) * ((p₂ : ℝ) / b)⌉) ↔
      ⌊(b : ℝ) / p₂ * (m : ℝ) + fract⌋ - ⌊(b : ℝ) / p₂ * ((m : ℝ) - 1) + fract⌋ = 1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast (lt_trans hb0 hb)
  have hstep_pos : (0 : ℝ) < (b : ℝ) / p₂ := div_pos hbR hp₂R
  have hstep_lt : (b : ℝ) / p₂ < 1 := (div_lt_one hp₂R).mpr (by exact_mod_cast hb)
  have hfl_le := (floor_step_bounds ((b : ℝ) / p₂ * ((m : ℝ) - 1) + fract)
    ((b : ℝ) / p₂ * (m : ℝ) + fract) (by linarith) (by linarith)).2
  have hlo_nonneg : 0 ≤ ⌊(b : ℝ) / p₂ * ((m : ℝ) - 1) + fract⌋ := by
    rw [Int.floor_nonneg]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith
  have hhi_le_b : ⌊(b : ℝ) / p₂ * (m : ℝ) + fract⌋ ≤ (b : ℤ) := by
    have hm_le : (m : ℝ) ≤ (p₂ : ℝ) - 1 := by linarith [(by exact_mod_cast hm : (m : ℝ) + 1 ≤ p₂)]
    have hmul := mul_le_mul_of_nonneg_left hm_le hstep_pos.le
    have hdiv : (b : ℝ) / p₂ * ((p₂ : ℝ) - 1) = (b : ℝ) - (b : ℝ) / p₂ := by
      field_simp [hp₂R.ne']
    have := Int.floor_lt.mpr (by push_cast; linarith :
      (b : ℝ) / p₂ * (m : ℝ) + fract < ((b + 1 : ℤ) : ℝ)); omega
  have hceil_iff : ∀ j : ℕ,
      (m : ℤ) = ⌈((j : ℝ) - fract) * ((p₂ : ℝ) / b)⌉ ↔
        ⌊(b : ℝ) / p₂ * ((m : ℝ) - 1) + fract⌋ < (j : ℤ) ∧
          (j : ℤ) ≤ ⌊(b : ℝ) / p₂ * (m : ℝ) + fract⌋ := fun j ↦ by
    rw [eq_comm, Int.ceil_eq_iff]
    have h1 : (m : ℝ) - 1 < ((j : ℝ) - fract) * ((p₂ : ℝ) / b) ↔
        ⌊(b : ℝ) / p₂ * ((m : ℝ) - 1) + fract⌋ < (j : ℤ) := by
      rw [Int.floor_lt, ← mul_div_assoc, lt_div_iff₀ hbR, ← lt_sub_iff_add_lt,
        div_mul_eq_mul_div, div_lt_iff₀ hp₂R]; push_cast; rw [mul_comm (b : ℝ)]
    have h2 : ((j : ℝ) - fract) * ((p₂ : ℝ) / b) ≤ m ↔
        (j : ℤ) ≤ ⌊(b : ℝ) / p₂ * m + fract⌋ := by
      rw [Int.le_floor, ← mul_div_assoc, div_le_iff₀ hbR, ← sub_le_iff_le_add,
        div_mul_eq_mul_div, le_div_iff₀ hp₂R]; push_cast; rw [mul_comm (b : ℝ)]
    constructor <;> rintro ⟨hlt, hle⟩
    · push_cast at hlt hle; exact ⟨h1.mp hlt, h2.mp hle⟩
    · push_cast; exact ⟨h1.mpr hlt, h2.mpr hle⟩
  constructor
  · rintro ⟨j, _, hceq⟩; obtain ⟨h1, h2⟩ := (hceil_iff j).mp hceq; omega
  · intro hdiff
    let j := ⌊(b : ℝ) / p₂ * (m : ℝ) + fract⌋.toNat
    have hj_eq : (j : ℤ) = ⌊(b : ℝ) / p₂ * (m : ℝ) + fract⌋ := by dsimp [j]; omega
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (hceil_iff j).mpr ⟨by omega, by omega⟩⟩

/-- **Theorem `amax`** (with repaired trailing sign): When `p₁ = a * p₂ + b` with
`0 < b < p₂`, `0 ≤ c ≤ 1`, and `seqApport (twoPartyVotes p₁ p₂) c = twoPartySeq p₁ p₂ k`:
* `k₁ = ⌊C_c⌋ + 1`
* for `0 < i.1`, `k i = a + 1` iff `i.1 = ⌈(j - fract C_c) * (p₂ / b)⌉` for some `j ∈ [1, b]`,
  and `k i = a` otherwise
* `p₁ - ∑ k = a + b - 1 - ⌊(b / p₂) * (p₂ - 1) + C_c⌋`. -/
theorem twoParty_amax {p₁ p₂ a b : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hb0 : 0 < b) (hb : b < p₂) (hp_eq : p₁ = a * p₂ + b)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {k : Fin p₂ → ℕ}
    (heq : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k) :
    let C_c := ((p₁ : ℝ) - p₂) * c / p₂
    let S_prop : Fin p₂ → Prop := fun i ↦
      ∃ j ∈ Finset.Icc 1 b,
        (i.1 : ℤ) = ⌈((j : ℝ) - Int.fract C_c) * ((p₂ : ℝ) / b)⌉
    (k ⟨0, hp₂⟩ : ℤ) = ⌊C_c⌋ + 1 ∧
      (∀ i : Fin p₂, 0 < i.1 →
        k i = @ite ℕ (S_prop i) (Classical.propDecidable _) (a + 1) a) ∧
      ((p₁ - ∑ i : Fin p₂, k i : ℕ) : ℤ) =
        (a : ℤ) + b - 1 - ⌊(b : ℝ) / p₂ * ((p₂ : ℝ) - 1) + C_c⌋ := by
  intro C_c S_prop
  obtain ⟨_, hk0, hki, htail⟩ := twoParty_gap_formulas hp₂ hp hc0 hc1 heq
  have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
  have hp_div_eq : (p₁ : ℝ) / p₂ = (a : ℝ) + (b : ℝ) / p₂ := by
    rw [(by exact_mod_cast hp_eq : (p₁ : ℝ) = (a : ℝ) * p₂ + b)]; field_simp [hp₂R.ne']
  refine ⟨hk0, fun i hi_pos ↦ ?_, ?_⟩
  · have hki_eq := hki i hi_pos; rw [hp_div_eq] at hki_eq
    have hf := Int.floor_add_fract C_c
    have hsplit1 : ((a : ℝ) + (b : ℝ) / p₂) * (i.1 : ℝ) + C_c =
        ((b : ℝ) / p₂ * (i.1 : ℝ) + Int.fract C_c) + (((a : ℤ) * i.1 + ⌊C_c⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    have hsplit2 : ((a : ℝ) + (b : ℝ) / p₂) * ((i.1 : ℝ) - 1) + C_c =
        ((b : ℝ) / p₂ * ((i.1 : ℝ) - 1) + Int.fract C_c) +
          (((a : ℤ) * (i.1 - 1) + ⌊C_c⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    rw [hsplit1, hsplit2, Int.floor_add_intCast, Int.floor_add_intCast] at hki_eq
    have hki_diff : (k i : ℤ) = (a : ℤ) +
        (⌊(b : ℝ) / p₂ * (i.1 : ℝ) + Int.fract C_c⌋ -
          ⌊(b : ℝ) / p₂ * ((i.1 : ℝ) - 1) + Int.fract C_c⌋) := by
      have : (a : ℤ) * i.1 - (a : ℤ) * (i.1 - 1) = a := by ring
      omega
    have hiff := twoPartyJump_iff_floor_diff hb0 hb (Int.fract C_c)
      (Int.fract_nonneg C_c) (Int.fract_lt_one C_c) hi_pos i.isLt
    have hstep_pos : (0 : ℝ) < (b : ℝ) / p₂ := by positivity
    have hstep_lt : (b : ℝ) / p₂ < 1 := (div_lt_one hp₂R).mpr (by exact_mod_cast hb)
    obtain ⟨hfl_ge, hfl_le⟩ := floor_step_bounds
      ((b : ℝ) / p₂ * ((i.1 : ℝ) - 1) + Int.fract C_c)
      ((b : ℝ) / p₂ * (i.1 : ℝ) + Int.fract C_c) (by linarith) (by linarith)
    by_cases hS : S_prop i
    · rw [(@ite_eq_left_iff _ (S_prop i) (Classical.propDecidable _) _ _).mpr
        (fun h ↦ absurd hS h)]
      have h1 := hiff.mp hS; omega
    · rw [(@ite_eq_right_iff _ (S_prop i) (Classical.propDecidable _) _ _).mpr
        (fun h ↦ absurd h hS)]
      have hnot1 : ⌊(b : ℝ) / p₂ * (i.1 : ℝ) + Int.fract C_c⌋ -
          ⌊(b : ℝ) / p₂ * ((i.1 : ℝ) - 1) + Int.fract C_c⌋ ≠ 1 := fun h ↦ hS (hiff.mpr h)
      omega
  · rw [hp_div_eq] at htail
    have hsplit : ((a : ℝ) + (b : ℝ) / p₂) * ((p₂ : ℝ) - 1) + C_c =
        ((b : ℝ) / p₂ * ((p₂ : ℝ) - 1) + C_c) + (((a : ℤ) * ((p₂ : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast; ring
    rw [hsplit, Int.floor_add_intCast] at htail
    have hpZ : (p₁ : ℤ) = (a : ℤ) * p₂ + b := by exact_mod_cast hp_eq
    linarith

/-! ### Source Discrepancy Counterexamples (`prop:increasing`) -/

private lemma gapBounds_fin3_eval (k : Fin 3 → ℕ) :
    (gapLowerBound 7 3 k 0 = (3 * ((k 0 : ℝ) - 1)) / 4 ∧
      gapUpperBound 7 3 k 0 = (3 * (k 0 : ℝ)) / 4) ∧
    (gapLowerBound 7 3 k 1 = (3 * ((k 0 + k 1 : ℝ) - 1) - 7) / 4 ∧
      gapUpperBound 7 3 k 1 = (3 * (k 0 + k 1 : ℝ) - 7) / 4) ∧
    (gapLowerBound 7 3 k 2 = (3 * ((k 0 + k 1 + k 2 : ℝ) - 1) - 14) / 4 ∧
      gapUpperBound 7 3 k 2 = (3 * (k 0 + k 1 + k 2 : ℝ) - 14) / 4) := by
  have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
  rw [gapLowerBound_def, gapUpperBound_def, gapLowerBound_def, gapUpperBound_def,
    gapLowerBound_def, gapUpperBound_def, h0, h1, h2, Finset.sum_singleton,
    Finset.sum_pair (by decide), Fin.sum_univ_three]
  norm_num

private lemma gapInterval_fin3_eq (k : Fin 3 → ℕ) {a₀ b₀ a₁ b₁ a₂ b₂ L U : ℝ}
    (h0 : gapLowerBound 7 3 k 0 = a₀ ∧ gapUpperBound 7 3 k 0 = b₀)
    (h1 : gapLowerBound 7 3 k 1 = a₁ ∧ gapUpperBound 7 3 k 1 = b₁)
    (h2 : gapLowerBound 7 3 k 2 = a₂ ∧ gapUpperBound 7 3 k 2 = b₂)
    (hL : L = max a₀ (max a₁ a₂)) (hU : U = min b₀ (min b₁ b₂)) :
    gapInterval 7 3 k = Set.Ico L U := by
  ext c; rw [mem_gapInterval_iff, Set.mem_Ico, hL, hU]
  refine ⟨fun hc ↦ ?_, fun ⟨hcL, hcU⟩ i ↦ ?_⟩
  · have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
    rw [h0.1, h0.2] at hc0; rw [h1.1, h1.2] at hc1; rw [h2.1, h2.2] at hc2
    exact ⟨max_le hc0.1 (max_le hc1.1 hc2.1), lt_min hc0.2 (lt_min hc1.2 hc2.2)⟩
  · rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [h0.1, h0.2]; exact ⟨le_trans (le_max_left _ _) hcL, lt_of_lt_of_le hcU (min_le_left _ _)⟩
    · rw [h1.1, h1.2]; exact ⟨le_trans (le_max_of_le_right (le_max_left _ _)) hcL,
        lt_of_lt_of_le hcU (le_trans (min_le_right _ _) (min_le_left _ _))⟩
    · rw [h2.1, h2.2]; exact ⟨le_trans (le_max_of_le_right (le_max_right _ _)) hcL,
        lt_of_lt_of_le hcU (le_trans (min_le_right _ _) (min_le_right _ _))⟩

/-- Counterexample showing `SatisfiesGapBounds p₁ p₂ k` is NOT sufficient for realization
by `c ∈ [0, 1]`: for `p₁ = 7, p₂ = 3` and `k = ![2, 3, 2]`, `SatisfiesGapBounds 7 3 k` holds
yet `gapInterval 7 3 k = [5/4, 6/4)` is disjoint from `[0, 1]`. -/
theorem gapBounds_counterexample_seven_three :
    let k : Fin 3 → ℕ := ![2, 3, 2]
    SatisfiesGapBounds 7 3 k ∧ (∀ i : Fin 3, 1 ≤ k i) ∧ ∑ i : Fin 3, k i ≤ 7 ∧
      gapInterval 7 3 k = Set.Ico (5 / 4) (6 / 4) ∧
      ¬ ∃ c ∈ Set.Icc (0 : ℝ) 1, seqApport (twoPartyVotes 7 3) c = twoPartySeq 7 3 k := by
  intro k
  have hk_gap : SatisfiesGapBounds 7 3 k := by
    rw [satisfiesGapBounds_def]
    refine ⟨fun _ ↦ by change 1 ≤ k 0 ∧ k 0 ≤ 7 / 3; decide, fun i i' hii' ↦ ?_⟩
    fin_cases i <;> fin_cases i' <;>
      first | exact absurd hii' (by decide) | (dsimp only [k]; decide)
  have hk1 : ∀ i : Fin 3, 1 ≤ k i := by decide
  have hsum : ∑ i : Fin 3, k i ≤ 7 := by decide
  have hinterval : gapInterval 7 3 k = Set.Ico (5 / 4) (6 / 4) := by
    obtain ⟨h0, h1, h2⟩ := gapBounds_fin3_eval ![2, 3, 2]
    norm_num at h0 h1 h2; exact gapInterval_fin3_eq k h0 h1 h2 (by norm_num) (by norm_num)
  refine ⟨hk_gap, hk1, hsum, hinterval, fun ⟨c, ⟨hc0, _⟩, heq⟩ ↦ ?_⟩
  have hmem := (seqApport_twoParty_eq_twoPartySeq_iff (by norm_num : 0 < 3)
    (by norm_num : 3 < 7) hc0 hk1 hsum).mp (by simpa using heq)
  rw [hinterval, Set.mem_Ico] at hmem; linarith

/-- Counterexample showing `gapInterval 7 3 k ⊆ Set.Icc 0 1` fails even when `c = 1 ∈ [0, 1]`
realizes `twoPartySeq 7 3 k` (at `k = ![2, 2, 3]`, `gapInterval 7 3 k = [1, 5/4)`). -/
theorem gapInterval_not_subset_unit_seven_three :
    let k : Fin 3 → ℕ := ![2, 2, 3]
    seqApport (twoPartyVotes 7 3) 1 = twoPartySeq 7 3 k ∧
      gapInterval 7 3 k = Set.Ico 1 (5 / 4) ∧ ¬ gapInterval 7 3 k ⊆ Set.Icc 0 1 := by
  intro k
  have hk1 : ∀ i : Fin 3, 1 ≤ k i := by decide
  have hsum : ∑ i : Fin 3, k i ≤ 7 := by decide
  have hinterval : gapInterval 7 3 k = Set.Ico 1 (5 / 4) := by
    obtain ⟨h0, h1, h2⟩ := gapBounds_fin3_eval ![2, 2, 3]
    norm_num at h0 h1 h2; exact gapInterval_fin3_eq k h0 h1 h2 (by norm_num) (by norm_num)
  refine ⟨by simpa using (seqApport_twoParty_eq_twoPartySeq_iff (by norm_num : 0 < 3)
    (by norm_num : 3 < 7) zero_le_one hk1 hsum).mpr (by rw [hinterval, Set.mem_Ico]; norm_num),
    hinterval, fun hsub ↦ ?_⟩
  have h := hsub (by rw [hinterval, Set.mem_Ico]; norm_num : (9 / 8 : ℝ) ∈ gapInterval 7 3 k)
  rw [Set.mem_Icc] at h; linarith

-- Suppress false-positive `defsWithUnderscore` triggered by the `arxiv_2512_20686` namespace.
attribute [nolint defsWithUnderscore]
  twoPartyVotes twoPartyNatVotes twoPartyWord twoPartySeq
  SatisfiesGapBounds gapLowerBound gapUpperBound gapInterval

end Papers.arxiv_2512_20686
