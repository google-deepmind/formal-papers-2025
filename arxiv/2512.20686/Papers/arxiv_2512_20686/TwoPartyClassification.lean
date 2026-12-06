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

public import Papers.arxiv_2512_20686.TwoPartyStructure
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Party Apportionment Classification, Counting, and Inverse Intervals

This module formalizes the second half of Section 3 of `arXiv:2512.20686v2`:
1. Proposition 6 (`seqApport_twoParty_diff_one_lt`, `seqApport_twoParty_diff_one_eq_one`,
   `twoParty_diff_one`) for `p₁ = p₂ + 1`, together with the `p = (2, 1)` verification
   (`diff_one_counterexample_two_one`) confirming the `c ∈ [0, 1)` vs. `c = 1` dichotomy.
2. Theorem 4 (`seqApport_twoParty_const_on_Ico`,
   `seqApport_twoParty_strictAnti_intervals`, `seqApport_twoParty_distinct_intervals`,
   `twoParty_constant_intervals`) covering all `0 ≤ ℓ ≤ p₁ - p₂` (including `p₂ = 1`).
3. Corollary 2 (`twoParty_corsimple`): explicit ceiling jump positions on each interval
   `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))`.
4. Proposition 7 (`twoParty_sum_eq_iff_cutPoint_eq_one`,
   `seqApport_twoParty_eq_one_iff`): `∑ i, k i = p₁` iff `c = 1`.
5. Corollary 3 (`twoParty_dhondt`): explicit formula at `c = 1`.
6. Corollary 4 (`twoParty_seqApport_image_finite`, `ncard_twoParty_seqApport`,
   `seqApport_twoParty_eq_iff`): exact cut-point equivalence relation and cardinality
   `p₁ - p₂ + 1` of distinct stationary apportionment sequences on `[0, 1]`.
7. Theorem 5 (`backwardsLPrime`, `backwardsEll`, `twoParty_backwards`) recovering
   the cut-point interval from the block exponents `k`, plus concrete counterexamples
   (`backwards_erratum_denom_sixteen_seven`, `backwards_erratum_neg_sixteen_seven`,
   `backwards_erratum_empty_seven_three`) documenting the formula errata in the source text.
8. General non-coprime two-party votes via `Nat.gcd p₁ p₂` (`seqApport_twoParty_div_gcd`,
   `seqApport_twoParty_eq_iff_general`, `ncard_twoParty_seqApport_general`).

## Source correspondence
* `jones-wilson-arxiv2.tex`, Section 3:
  Proposition 6, Theorem 4, Corollary 2, Proposition 7, Corollary 3, Corollary 4, and Theorem 5.
-/

public section

namespace Papers.arxiv_2512_20686

/-! ### Proposition `diff_one` (`p₁ = p₂ + 1`) and `(2, 1)` Erratum Counterexample -/

private lemma sum_Iic_const_one {p₂ : ℕ} (i : Fin p₂) :
    (∑ _j ∈ Finset.Iic i, (1 : ℕ)) = i.1 + 1 := by
  have hcard : (Finset.Iic i).card = i.1 + 1 := by
    have hbij : Finset.Iic i = (Finset.range (i.1 + 1)).attach.map
        ⟨fun x ↦ ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) i.isLt⟩,
          fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_range, Fin.le_def]
      exact ⟨fun h ↦ ⟨j.1, Nat.lt_succ_of_le h, Fin.ext rfl⟩,
        fun ⟨m, hm, heq⟩ ↦ heq ▸ Nat.le_of_lt_succ hm⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  simp [hcard]

/-- **Proposition `diff_one` (`c ∈ [0, 1)` case, repaired for all `0 < p₂`)**:
When `p₁ = p₂ + 1` with `0 < p₂` and `0 ≤ c < 1`, the stationary apportionment sequence
has unit party-1 blocks `k = (1, ..., 1)` (one period `1, 2, ..., 1, 2, 1`). -/
theorem seqApport_twoParty_diff_one_lt {p₂ : ℕ} (hp₂ : 0 < p₂) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    seqApport (twoPartyVotes ((p₂ + 1 : ℕ) : ℝ) p₂) c =
      twoPartySeq (p₂ + 1) p₂ (fun _ ↦ 1) := by
  have hp : p₂ < p₂ + 1 := Nat.lt_succ_self p₂
  have hk1 : ∀ _ : Fin p₂, 1 ≤ 1 := fun _ ↦ le_rfl
  have hsum : (∑ _ : Fin p₂, (1 : ℕ)) ≤ p₂ + 1 := by simp
  rw [seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hc0 hk1 hsum, mem_gapInterval_iff]
  intro i
  have hIic := sum_Iic_const_one i
  have hden : ((p₂ + 1 : ℕ) : ℝ) - (p₂ : ℝ) = 1 := by push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [gapLowerBound_def, hIic, hden, div_one]
    have hi_nonneg : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
    push_cast
    linarith
  · rw [gapUpperBound_def, hIic, hden, div_one]
    have hi_le : (i.1 : ℝ) + 1 ≤ p₂ := by exact_mod_cast i.isLt
    push_cast
    linarith

/-- **Proposition `diff_one` (`c = 1` case, for all `0 < p₂`)**:
When `p₁ = p₂ + 1` with `0 < p₂` and `c = 1` (D'Hondt's method), the stationary apportionment
sequence has `k i = 1` for `i.1 + 1 < p₂` and `k ⟨p₂ - 1, _⟩ = 2` (and `0` trailing `0`s). -/
theorem seqApport_twoParty_diff_one_eq_one {p₂ : ℕ} (hp₂ : 0 < p₂) :
    seqApport (twoPartyVotes ((p₂ + 1 : ℕ) : ℝ) p₂) 1 =
      twoPartySeq (p₂ + 1) p₂ (fun i : Fin p₂ ↦ if i.1 + 1 = p₂ then 2 else 1) := by
  let k : Fin p₂ → ℕ := fun i ↦ if i.1 + 1 = p₂ then 2 else 1
  have hp : p₂ < p₂ + 1 := Nat.lt_succ_self p₂
  have hk1 : ∀ i : Fin p₂, 1 ≤ k i := fun i ↦ by dsimp [k]; split_ifs <;> omega
  have hsum_Iic : ∀ i : Fin p₂,
      ∑ j ∈ Finset.Iic i, k j = if i.1 + 1 = p₂ then p₂ + 1 else i.1 + 1 := fun i ↦ by
    have hsplit : ∀ j ∈ Finset.Iic i,
        k j = 1 + if j = ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩ then 1 else 0 := fun j _ ↦ by
      dsimp [k]; simp only [Fin.ext_iff]; split_ifs <;> omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_Iic_const_one,
      Finset.sum_ite_eq']
    simp only [Finset.mem_Iic, Fin.le_def]
    split_ifs <;> omega
  have hsum : ∑ i : Fin p₂, k i ≤ p₂ + 1 := by
    let ilast : Fin p₂ := ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩
    have huniv : (Finset.univ : Finset (Fin p₂)) = Finset.Iic ilast := by
      ext j; simp only [Finset.mem_univ, Finset.mem_Iic, Fin.le_def, true_iff]
      dsimp [ilast]; omega
    rw [huniv, hsum_Iic ilast]
    simp [ilast, Nat.sub_add_cancel hp₂]
  rw [seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp zero_le_one hk1 hsum, mem_gapInterval_iff]
  intro i
  have hden : ((p₂ + 1 : ℕ) : ℝ) - (p₂ : ℝ) = 1 := by push_cast; ring
  rw [gapLowerBound_def, gapUpperBound_def, hsum_Iic i, hden, div_one, div_one]
  by_cases hi : i.1 + 1 = p₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hiR : (i.1 : ℝ) = (p₂ : ℝ) - 1 := by
      have : (i.1 : ℝ) + 1 = p₂ := by exact_mod_cast hi
      linarith
    have hp₂R : (1 : ℝ) ≤ p₂ := by exact_mod_cast hp₂
    rw [hiR]
    push_cast
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    have hi_lt : i.1 + 1 < p₂ := lt_of_le_of_ne i.isLt hi
    have hi_le : (i.1 : ℝ) + 2 ≤ p₂ := by exact_mod_cast hi_lt
    have hi_nonneg : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg i.1
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- **Proposition `diff_one` (combined statement for `c ∈ [0, 1]`)**:
Complete characterization of two-party stationary apportionment when `p₁ = p₂ + 1` (`0 < p₂`). -/
theorem twoParty_diff_one {p₂ : ℕ} (hp₂ : 0 < p₂) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    seqApport (twoPartyVotes ((p₂ + 1 : ℕ) : ℝ) p₂) c =
      if c < 1 then twoPartySeq (p₂ + 1) p₂ (fun _ ↦ 1)
      else twoPartySeq (p₂ + 1) p₂ (fun i : Fin p₂ ↦ if i.1 + 1 = p₂ then 2 else 1) := by
  split_ifs with hlt
  · exact seqApport_twoParty_diff_one_lt hp₂ hc0 hlt
  · have hce : c = 1 := le_antisymm hc1 (not_lt.mp hlt)
    subst hce
    exact seqApport_twoParty_diff_one_eq_one hp₂

/-- **Counterexample to the last sentence of Proposition `diff_one`**:
For `p₁ = 2, p₂ = 1`, `c ∈ [0, 1)` produces period-3 prefix `[0, 1, 0]` (`1, 2, 1`), NOT
`[0, 0, 1]` (`1^2, 2`), which occurs only at `c = 1`. -/
theorem diff_one_counterexample_two_one :
    (∀ c ∈ Set.Ico (0 : ℝ) 1,
      seqApportPrefix (twoPartyVotes 2 1) c 3 = [0, 1, 0] ∧
        seqApportPrefix (twoPartyVotes 2 1) c 3 ≠ [0, 0, 1]) ∧
      seqApportPrefix (twoPartyVotes 2 1) 1 3 = [0, 0, 1] := by
  refine ⟨fun c ⟨hc0, hc1⟩ ↦ ?_, ?_⟩
  · have hseq := seqApport_twoParty_diff_one_lt Nat.one_pos hc0 hc1
    norm_num at hseq
    have hpfx : seqApportPrefix (twoPartyVotes 2 1) c 3 = [0, 1, 0] := by
      rw [seqApportPrefix_def, hseq]
      simp_rw [twoPartySeq_def, twoPartyWord_def]
      decide
    exact ⟨hpfx, hpfx.symm ▸ by decide⟩
  · have hseq := seqApport_twoParty_diff_one_eq_one Nat.one_pos
    norm_num at hseq
    rw [seqApportPrefix_def, hseq]
    simp_rw [twoPartySeq_def, twoPartyWord_def]
    decide

/-! ### Canonical Block Exponents on `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))`
and Theorem `constant_intervals` -/

/-- Block exponent vector `k` associated with interval index `ℓ` for two-party votes `(p₁, p₂)`:
defined by prefix sums `∑_{j ≤ i} k_j = ⌊(p₁ i + ℓ) / p₂⌋ + 1`. -/
def twoPartyEllBlock (p₁ p₂ ℓ : ℕ) (i : Fin p₂) : ℕ :=
  if i.1 = 0 then ℓ / p₂ + 1
  else (p₁ * i.1 + ℓ) / p₂ - (p₁ * (i.1 - 1) + ℓ) / p₂

lemma twoPartyEllBlock_def (p₁ p₂ ℓ : ℕ) (i : Fin p₂) :
    twoPartyEllBlock p₁ p₂ ℓ i =
      if i.1 = 0 then ℓ / p₂ + 1
      else (p₁ * i.1 + ℓ) / p₂ - (p₁ * (i.1 - 1) + ℓ) / p₂ := by
  unfold twoPartyEllBlock; rfl

lemma twoPartyEllBlock_zero {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (ℓ : ℕ) :
    twoPartyEllBlock p₁ p₂ ℓ ⟨0, hp₂⟩ = ℓ / p₂ + 1 := by
  simp [twoPartyEllBlock_def]

private lemma div_step_le_of_lt {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁) (m ℓ : ℕ) :
    (p₁ * m + ℓ) / p₂ + 1 ≤ (p₁ * (m + 1) + ℓ) / p₂ := by
  have hle : (p₁ * m + ℓ) + p₂ ≤ p₁ * (m + 1) + ℓ := by
    have : p₁ * (m + 1) = p₁ * m + p₁ := Nat.mul_succ p₁ m
    omega
  calc (p₁ * m + ℓ) / p₂ + 1
      = ((p₁ * m + ℓ) + p₂) / p₂ := (Nat.add_div_right (p₁ * m + ℓ) hp₂).symm
    _ ≤ (p₁ * (m + 1) + ℓ) / p₂ := Nat.div_le_div_right hle

lemma one_le_twoPartyEllBlock {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁) (ℓ : ℕ) (i : Fin p₂) :
    1 ≤ twoPartyEllBlock p₁ p₂ ℓ i := by
  rw [twoPartyEllBlock_def]
  split_ifs with hi
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · have hstep := div_step_le_of_lt hp₂ hp (i.1 - 1) ℓ
    rw [(by omega : i.1 - 1 + 1 = i.1)] at hstep
    omega

lemma sum_Iic_twoPartyEllBlock {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁) (ℓ : ℕ) (i : Fin p₂) :
    ∑ j ∈ Finset.Iic i, twoPartyEllBlock p₁ p₂ ℓ j = (p₁ * i.1 + ℓ) / p₂ + 1 := by
  have haux : ∀ m : ℕ, ∀ hm : m < p₂,
      ∑ j ∈ Finset.Iic (⟨m, hm⟩ : Fin p₂), twoPartyEllBlock p₁ p₂ ℓ j =
        (p₁ * m + ℓ) / p₂ + 1 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hIic0 : Finset.Iic (⟨0, hm⟩ : Fin p₂) = {⟨0, hm⟩} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hIic0, Finset.sum_singleton, twoPartyEllBlock_def]
      simp
    | succ m ih =>
      intro hm
      have hIic : Finset.Iic (⟨m + 1, hm⟩ : Fin p₂) =
          insert (⟨m + 1, hm⟩ : Fin p₂) (Finset.Iic ⟨m, by omega⟩) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
        omega
      have hnotmem : (⟨m + 1, hm⟩ : Fin p₂) ∉ Finset.Iic (⟨m, by omega⟩ : Fin p₂) := by
        simp [Finset.mem_Iic, Fin.le_def]
      rw [hIic, Finset.sum_insert hnotmem, ih (by omega), twoPartyEllBlock_def]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hstep := div_step_le_of_lt hp₂ hp m ℓ
      omega
  exact haux i.1 i.isLt

lemma sum_twoPartyEllBlock_le {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁) {ℓ : ℕ}
    (hℓ : ℓ ≤ p₁ - p₂) :
    ∑ i : Fin p₂, twoPartyEllBlock p₁ p₂ ℓ i ≤ p₁ := by
  let ilast : Fin p₂ := ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩
  have huniv : (Finset.univ : Finset (Fin p₂)) = Finset.Iic ilast := by
    ext j; simp only [Finset.mem_univ, Finset.mem_Iic, Fin.le_def, true_iff]
    dsimp [ilast]; omega
  rw [huniv, sum_Iic_twoPartyEllBlock hp₂ hp ℓ ilast]
  have hnum_le : p₁ * (p₂ - 1) + ℓ ≤ (p₁ - 1) * p₂ := by
    zify [Nat.succ_le_of_lt hp₂, Nat.one_le_of_lt (lt_trans hp₂ hp), hp.le] at hℓ ⊢
    nlinarith
  have hdiv : (p₁ * (p₂ - 1) + ℓ) / p₂ ≤ p₁ - 1 := by
    calc (p₁ * (p₂ - 1) + ℓ) / p₂
        ≤ ((p₁ - 1) * p₂) / p₂ := Nat.div_le_div_right hnum_le
      _ = p₁ - 1 := Nat.mul_div_left (p₁ - 1) hp₂
  dsimp [ilast]
  omega

/-- Every cut point in `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))` lies in
`gapInterval p₁ p₂ (twoPartyEllBlock p₁ p₂ ℓ)`. -/
theorem Ico_subset_gapInterval_twoPartyEllBlock {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (ℓ : ℕ) :
    Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) ⊆
      gapInterval p₁ p₂ (twoPartyEllBlock p₁ p₂ ℓ) := by
  intro c ⟨hc_lo, hc_hi⟩
  rw [mem_gapInterval_iff]
  intro i
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  have hsum := sum_Iic_twoPartyEllBlock hp₂ hp ℓ i
  set q := (p₁ * i.1 + ℓ) / p₂
  set r := (p₁ * i.1 + ℓ) % p₂
  have hqr : p₂ * q + r = p₁ * i.1 + ℓ := Nat.div_add_mod (p₁ * i.1 + ℓ) p₂
  have hr_lt : r < p₂ := Nat.mod_lt _ hp₂
  have hqrR : (p₂ : ℝ) * (q : ℝ) + (r : ℝ) = (p₁ : ℝ) * (i.1 : ℝ) + (ℓ : ℝ) := by
    exact_mod_cast hqr
  have hr_ltR : (r : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast hr_lt
  have hr_nonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hc_lo
    rw [gapLowerBound_def, hsum, div_le_div_iff_of_pos_right hden]
    push_cast
    linarith
  · refine lt_of_lt_of_le hc_hi ?_
    rw [gapUpperBound_def, hsum, div_le_div_iff_of_pos_right hden]
    push_cast
    linarith

private lemma exists_fin_mul_add_dvd_of_coprime {p₁ p₂ : ℕ} (hp₂ : 0 < p₂)
    (hcop : Nat.Coprime p₁ p₂) (n : ℕ) :
    ∃ i : Fin p₂, p₂ ∣ p₁ * i.1 + n := by
  let f : Fin p₂ → Fin p₂ := fun i ↦ ⟨(p₁ * i.1) % p₂, Nat.mod_lt _ hp₂⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    have hmod : (p₁ * i₁.1) % p₂ = (p₁ * i₂.1) % p₂ := Fin.mk.inj heq
    wlog hle : i₁.1 ≤ i₂.1 generalizing i₁ i₂
    · exact (this heq.symm hmod.symm (le_of_not_ge hle)).symm
    have hdvd_diff : p₂ ∣ p₁ * (i₂.1 - i₁.1) := by
      have hmul_sub : p₁ * i₂.1 - p₁ * i₁.1 = p₁ * (i₂.1 - i₁.1) :=
        (Nat.mul_sub_left_distrib p₁ i₂.1 i₁.1).symm
      rw [← hmul_sub]
      have h1 := Nat.div_add_mod (p₁ * i₁.1) p₂
      have h2 := Nat.div_add_mod (p₁ * i₂.1) p₂
      have hq : p₂ * ((p₁ * i₂.1) / p₂ - (p₁ * i₁.1) / p₂) = p₁ * i₂.1 - p₁ * i₁.1 := by
        have hmono : p₁ * i₁.1 ≤ p₁ * i₂.1 := Nat.mul_le_mul_left p₁ hle
        have hq_le : (p₁ * i₁.1) / p₂ ≤ (p₁ * i₂.1) / p₂ := Nat.div_le_div_right hmono
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ⟨_, hq.symm⟩
    have hdvd_sub : p₂ ∣ i₂.1 - i₁.1 := hcop.symm.dvd_of_dvd_mul_left hdvd_diff
    have hzero : i₂.1 - i₁.1 = 0 := by
      by_contra hne
      have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_sub
      omega
    exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  let target : Fin p₂ := ⟨(p₂ - n % p₂) % p₂, Nat.mod_lt _ hp₂⟩
  obtain ⟨i, hi⟩ := hsurj target
  refine ⟨i, Nat.dvd_of_mod_eq_zero ?_⟩
  have hmod_eq : (p₁ * i.1) % p₂ = (p₂ - n % p₂) % p₂ := Fin.mk.inj hi
  rw [Nat.add_mod, hmod_eq]
  rcases Nat.eq_zero_or_pos (n % p₂) with h0 | hpos
  · simp [h0]
  · have hlt : p₂ - n % p₂ < p₂ := by omega
    rw [Nat.mod_eq_of_lt hlt, (by have := Nat.mod_lt n hp₂; omega : p₂ - n % p₂ + n % p₂ = p₂),
      Nat.mod_self]

/-- When `Nat.Coprime p₁ p₂` and `0 < p₂ < p₁`, the cut-point interval of
`twoPartyEllBlock p₁ p₂ ℓ` is `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))`. -/
theorem gapInterval_twoPartyEllBlock_eq_Ico {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) (ℓ : ℕ) :
    gapInterval p₁ p₂ (twoPartyEllBlock p₁ p₂ ℓ) =
      Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) := by
  refine Set.Subset.antisymm ?_ (Ico_subset_gapInterval_twoPartyEllBlock hp₂ hp ℓ)
  intro c hc
  rw [mem_gapInterval_iff] at hc
  obtain ⟨i₀, hdvd₀⟩ := exists_fin_mul_add_dvd_of_coprime hp₂ hcop ℓ
  obtain ⟨i₁, hdvd₁⟩ := exists_fin_mul_add_dvd_of_coprime hp₂ hcop (ℓ + 1)
  have hlo : ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) ≤ c := by
    have h0 := (hc i₀).1
    rw [gapLowerBound_def, sum_Iic_twoPartyEllBlock hp₂ hp ℓ i₀] at h0
    have hmul₀ : p₂ * ((p₁ * i₀.1 + ℓ) / p₂) = p₁ * i₀.1 + ℓ := Nat.mul_div_cancel' hdvd₀
    have hmul₀R : (p₂ : ℝ) * (((p₁ * i₀.1 + ℓ) / p₂ : ℕ) : ℝ) =
        (p₁ : ℝ) * (i₀.1 : ℝ) + (ℓ : ℝ) := by exact_mod_cast hmul₀
    have heq : (((p₂ : ℝ) * ((((p₁ * i₀.1 + ℓ) / p₂ + 1 : ℕ) : ℝ) - 1) -
        (p₁ : ℝ) * (i₀.1 : ℝ)) / ((p₁ : ℝ) - p₂)) = (ℓ : ℝ) / ((p₁ : ℝ) - p₂) := by
      congr 1; push_cast; linarith
    rwa [heq] at h0
  have hhi : c < (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) := by
    have h1 := (hc i₁).2
    rw [gapUpperBound_def, sum_Iic_twoPartyEllBlock hp₂ hp ℓ i₁] at h1
    have hdiv_eq : (p₁ * i₁.1 + ℓ) / p₂ + 1 = (p₁ * i₁.1 + (ℓ + 1)) / p₂ := by
      obtain ⟨q, hq⟩ := hdvd₁
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · omega
        · exact hpos
      have hpred : p₁ * i₁.1 + ℓ = p₂ * (q - 1) + (p₂ - 1) := by
        zify [Nat.succ_le_of_lt hp₂, Nat.succ_le_of_lt hq_pos] at hq ⊢
        linarith
      rw [hpred, hq, Nat.mul_add_div hp₂,
        Nat.div_eq_of_lt (Nat.sub_lt hp₂ Nat.one_pos), Nat.mul_div_right q hp₂]
      omega
    have hmul₁ : p₂ * ((p₁ * i₁.1 + ℓ) / p₂ + 1) = p₁ * i₁.1 + (ℓ + 1) := by
      rw [hdiv_eq]
      exact Nat.mul_div_cancel' hdvd₁
    have hmul₁R : (p₂ : ℝ) * (((p₁ * i₁.1 + ℓ) / p₂ + 1 : ℕ) : ℝ) =
        (p₁ : ℝ) * (i₁.1 : ℝ) + ((ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hmul₁
    have heq : (((p₂ : ℝ) * (((p₁ * i₁.1 + ℓ) / p₂ + 1 : ℕ) : ℝ) -
        (p₁ : ℝ) * (i₁.1 : ℝ)) / ((p₁ : ℝ) - p₂)) = ((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂) := by
      congr 1; linarith
    rwa [heq] at h1
  exact ⟨hlo, hhi⟩

/-- On `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))` for `ℓ ≤ p₁ - p₂`, `seqApport` equals
`twoPartySeq p₁ p₂ (twoPartyEllBlock p₁ p₂ ℓ)`. -/
theorem seqApport_twoParty_eq_twoPartyEllBlock {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {ℓ : ℕ} (hℓ : ℓ ≤ p₁ - p₂) {c : ℝ}
    (hc : c ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂))) :
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c =
      twoPartySeq p₁ p₂ (twoPartyEllBlock p₁ p₂ ℓ) := by
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  have hc0 : 0 ≤ c := le_trans (div_nonneg (Nat.cast_nonneg ℓ) hden.le) hc.1
  exact (seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hc0
    (one_le_twoPartyEllBlock hp₂ hp ℓ) (sum_twoPartyEllBlock_le hp₂ hp hℓ)).mpr
    (Ico_subset_gapInterval_twoPartyEllBlock hp₂ hp ℓ hc)

/-- **Theorem `constant_intervals` (constancy on each interval, including `ℓ = 0` and `p₂ = 1`)**:
For `0 < p₂ < p₁` and any `ℓ ≤ p₁ - p₂`, the two-party sequential apportionment is constant on
`[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))`. -/
theorem seqApport_twoParty_const_on_Ico {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {ℓ : ℕ} (hℓ : ℓ ≤ p₁ - p₂) {c c' : ℝ}
    (hc : c ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)))
    (hc' : c' ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂))) :
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = seqApport (twoPartyVotes (p₁ : ℝ) p₂) c' := by
  rw [seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp hℓ hc,
    seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp hℓ hc']

/-- **Theorem `constant_intervals` (strict lexicographical decrease across intervals)**:
For coprime `0 < p₂ < p₁` and `0 ≤ ℓ₁ < ℓ₂ ≤ p₁ - p₂`, the apportionment sequence at
`c₂ = ℓ₂ / (p₁ - p₂)` is strictly lexicographically smaller than at `c₁ = ℓ₁ / (p₁ - p₂)`. -/
theorem seqApport_twoParty_strictAnti_intervals {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂) (hℓ₂ : ℓ₂ ≤ p₁ - p₂) :
    let c₁ := (ℓ₁ : ℝ) / ((p₁ : ℝ) - p₂)
    let c₂ := (ℓ₂ : ℝ) / ((p₁ : ℝ) - p₂)
    toLex (seqApport (twoPartyVotes (p₁ : ℝ) p₂) c₂) <
      toLex (seqApport (twoPartyVotes (p₁ : ℝ) p₂) c₁) := by
  intro c₁ c₂
  have hp₁ : 0 < p₁ := lt_trans hp₂ hp
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  have hc₁0 : 0 ≤ c₁ := div_nonneg (Nat.cast_nonneg ℓ₁) hden.le
  have hc₁₂ : c₁ ≤ c₂ := div_le_div_of_nonneg_right (by exact_mod_cast hℓ.le) hden.le
  have hle := seqApport_antitone_cutPoint
    (twoPartyVotes_pos (by exact_mod_cast hp₁ : (0 : ℝ) < p₁)
      (by exact_mod_cast hp₂ : (0 : ℝ) < p₂))
    (twoPartyVotes_antitone (by exact_mod_cast hp.le : (p₂ : ℝ) ≤ p₁)) hc₁0 hc₁₂
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hs_eq : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c₂ =
      seqApport (twoPartyVotes (p₁ : ℝ) p₂) c₁ := congrArg ofLex heq
  have hc₁_mem : c₁ ∈ Set.Ico ((ℓ₁ : ℝ) / ((p₁ : ℝ) - p₂))
      (((ℓ₁ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ₁) hden⟩
  have hc₂_mem : c₂ ∈ Set.Ico ((ℓ₂ : ℝ) / ((p₁ : ℝ) - p₂))
      (((ℓ₂ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ₂) hden⟩
  have hs₁ := seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp (le_trans hℓ.le hℓ₂) hc₁_mem
  have hs₂ := seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp hℓ₂ hc₂_mem
  have hk_eq : twoPartyEllBlock p₁ p₂ ℓ₁ = twoPartyEllBlock p₁ p₂ ℓ₂ :=
    twoPartySeq_injective (sum_twoPartyEllBlock_le hp₂ hp (le_trans hℓ.le hℓ₂))
      (sum_twoPartyEllBlock_le hp₂ hp hℓ₂) (hs₁.symm.trans (hs_eq.symm.trans hs₂))
  have hc₁_in₂ : c₁ ∈ Set.Ico ((ℓ₂ : ℝ) / ((p₁ : ℝ) - p₂))
      (((ℓ₂ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) := by
    rw [← gapInterval_twoPartyEllBlock_eq_Ico hp₂ hp hcop ℓ₂, ← hk_eq,
      gapInterval_twoPartyEllBlock_eq_Ico hp₂ hp hcop ℓ₁]
    exact hc₁_mem
  have hlt_c : c₁ < (ℓ₂ : ℝ) / ((p₁ : ℝ) - p₂) :=
    div_lt_div_of_pos_right (by exact_mod_cast hℓ) hden
  exact not_le_of_gt hlt_c hc₁_in₂.1

/-- **Theorem `constant_intervals` (distinctness across all intervals `0 ≤ ℓ ≤ p₁ - p₂`)**:
Distinct interval indices `ℓ₁ ≠ ℓ₂ ≤ p₁ - p₂` yield distinct sequential apportionments. -/
theorem seqApport_twoParty_distinct_intervals {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁ ≤ p₁ - p₂) (hℓ₂ : ℓ₂ ≤ p₁ - p₂)
    (hne : ℓ₁ ≠ ℓ₂) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ Set.Ico ((ℓ₁ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ₁ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)))
    (hc₂ : c₂ ∈ Set.Ico ((ℓ₂ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ₂ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂))) :
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c₁ ≠ seqApport (twoPartyVotes (p₁ : ℝ) p₂) c₂ := by
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  have hm₁ : ((ℓ₁ : ℝ) / ((p₁ : ℝ) - p₂)) ∈
      Set.Ico ((ℓ₁ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ₁ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ₁) hden⟩
  have hm₂ : ((ℓ₂ : ℝ) / ((p₁ : ℝ) - p₂)) ∈
      Set.Ico ((ℓ₂ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ₂ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ₂) hden⟩
  rw [seqApport_twoParty_const_on_Ico hp₂ hp hℓ₁ hc₁ hm₁,
    seqApport_twoParty_const_on_Ico hp₂ hp hℓ₂ hc₂ hm₂]
  intro heq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (seqApport_twoParty_strictAnti_intervals hp₂ hp hcop hlt hℓ₂))
      (congrArg toLex heq.symm)
  · exact (ne_of_lt (seqApport_twoParty_strictAnti_intervals hp₂ hp hcop hgt hℓ₁))
      (congrArg toLex heq)

/-- **Theorem `constant_intervals` (repaired to include `ℓ = 0`, specialized to `p₂ + 1 < p₁`)**:
For coprime `0 < p₂` with `p₂ + 1 < p₁`, stationary sequential apportionments are constant on
each of the `p₁ - p₂` intervals `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))` for `ℓ < p₁ - p₂`, and
all `p₁ - p₂` resulting sequences are pairwise distinct. -/
theorem twoParty_constant_intervals {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ + 1 < p₁)
    (hcop : Nat.Coprime p₁ p₂) :
    (∀ ℓ < p₁ - p₂, ∀ c ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂))
        (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)),
      ∀ c' ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂))
        (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)),
      seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = seqApport (twoPartyVotes (p₁ : ℝ) p₂) c') ∧
    Pairwise fun ℓ₁ ℓ₂ : Fin (p₁ - p₂) ↦
      seqApport (twoPartyVotes (p₁ : ℝ) p₂) ((ℓ₁.1 : ℝ) / ((p₁ : ℝ) - p₂)) ≠
        seqApport (twoPartyVotes (p₁ : ℝ) p₂) ((ℓ₂.1 : ℝ) / ((p₁ : ℝ) - p₂)) := by
  have hp' : p₂ < p₁ := Nat.lt_of_succ_lt hp
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp')
  refine ⟨fun ℓ hℓ c hc c' hc' ↦ seqApport_twoParty_const_on_Ico hp₂ hp' hℓ.le hc hc',
    fun ℓ₁ ℓ₂ hne ↦ ?_⟩
  exact seqApport_twoParty_distinct_intervals hp₂ hp' hcop ℓ₁.isLt.le ℓ₂.isLt.le
    (fun h ↦ hne (Fin.ext h))
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ₁.1) hden⟩
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ₂.1) hden⟩

/-! ### Corollary `corsimple`: Explicit Jump Formula on `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))` -/

/-- Explicit evaluation of `twoPartyEllBlock p₁ p₂ ℓ` when `p₁ = a * p₂ + b` (`0 < b < p₂`)
and `ℓ = ν * p₂ + ℓ'` (`ℓ' < p₂`), valid for all `ℓ ≤ p₁ - p₂`. -/
theorem twoPartyEllBlock_eq_ite {p₁ p₂ a b ν ℓ ℓ' : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hb0 : 0 < b) (hb : b < p₂) (hp_eq : p₁ = a * p₂ + b)
    (hℓ_le : ℓ ≤ p₁ - p₂) (hℓ_eq : ℓ = ν * p₂ + ℓ') (hℓ' : ℓ' < p₂) :
    twoPartyEllBlock p₁ p₂ ℓ ⟨0, hp₂⟩ = ν + 1 ∧
      ∀ i : Fin p₂, 0 < i.1 →
        twoPartyEllBlock p₁ p₂ ℓ i =
          @ite ℕ (∃ j ∈ Finset.Icc 1 b,
            (i.1 : ℤ) = ⌈(((j * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉)
            (Classical.propDecidable _) (a + 1) a := by
  have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  let c₀ : ℝ := (ℓ : ℝ) / ((p₁ : ℝ) - p₂)
  have hc₀0 : 0 ≤ c₀ := div_nonneg (Nat.cast_nonneg ℓ) hden.le
  have hc₀1 : c₀ ≤ 1 := (div_le_one hden).mpr (by
    have hle : (ℓ : ℝ) ≤ ((p₁ - p₂ : ℕ) : ℝ) := by exact_mod_cast hℓ_le
    rwa [Nat.cast_sub hp.le] at hle)
  have hc₀_mem : c₀ ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂))
      (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
    ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ) hden⟩
  have hseq := seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp hℓ_le hc₀_mem
  obtain ⟨hk0, hki, _⟩ := twoParty_amax hp₂ hp hb0 hb hp_eq hc₀0 hc₀1 hseq
  have hCc : ((p₁ : ℝ) - p₂) * c₀ / p₂ = (ν : ℝ) + (ℓ' : ℝ) / p₂ := by
    dsimp [c₀]
    have hmul : ((p₁ : ℝ) - p₂) * ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) = (ℓ : ℝ) :=
      mul_div_cancel₀ _ hden.ne'
    rw [hmul, hℓ_eq]
    push_cast
    field_simp [hp₂R.ne']
  have hf_lt : (ℓ' : ℝ) / p₂ < 1 := (div_lt_one hp₂R).mpr (by exact_mod_cast hℓ')
  have hf_nonneg : 0 ≤ (ℓ' : ℝ) / p₂ := div_nonneg (Nat.cast_nonneg ℓ') hp₂R.le
  have hfl_Cc : ⌊((p₁ : ℝ) - p₂) * c₀ / p₂⌋ = (ν : ℤ) := by
    rw [hCc, add_comm, ← Int.cast_natCast ν, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr ⟨hf_nonneg, hf_lt⟩, zero_add]
  have hfr_Cc : Int.fract (((p₁ : ℝ) - p₂) * c₀ / p₂) = (ℓ' : ℝ) / p₂ := by
    rw [Int.fract, hCc, add_comm, ← Int.cast_natCast ν, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr ⟨hf_nonneg, hf_lt⟩, zero_add, Int.cast_natCast]
    ring
  refine ⟨by exact_mod_cast (hfl_Cc ▸ hk0 : (twoPartyEllBlock p₁ p₂ ℓ ⟨0, hp₂⟩ : ℤ) = ν + 1),
    fun i hi_pos ↦ ?_⟩
  rw [hki i hi_pos]
  have hiff : (∃ j ∈ Finset.Icc 1 b,
      (i.1 : ℤ) = ⌈((j : ℝ) - Int.fract (((p₁ : ℝ) - p₂) * c₀ / p₂)) * ((p₂ : ℝ) / b)⌉) ↔
      (∃ j ∈ Finset.Icc 1 b,
        (i.1 : ℤ) = ⌈(((j * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉) := by
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    rw [hfr_Cc]
    have harg : ((j : ℝ) - (ℓ' : ℝ) / p₂) * ((p₂ : ℝ) / b) =
        (((j * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ) := by
      push_cast; field_simp [hp₂R.ne', hbR.ne']
    rw [harg]
  by_cases hP : ∃ j ∈ Finset.Icc 1 b,
      (i.1 : ℤ) = ⌈(((j * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ absurd (hiff.mpr hP) h),
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd hP h)]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ absurd (hiff.mp h) hP),
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd h hP)]

/-- **Corollary `corsimple`**:
For `0 < p₂`, `p₂ + 1 < p₁`, `p₁ = a * p₂ + b` (`0 < b < p₂`), `ℓ < p₁ - p₂` with
`ℓ = ν * p₂ + ℓ'` (`ℓ' < p₂`), and `c ∈ [ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))`,
`seqApport (twoPartyVotes p₁ p₂) c = twoPartySeq p₁ p₂ k` where `k ⟨0, hp₂⟩ = ν + 1` and
for `0 < i.1`, `k i = a + 1` iff `i.1 = ⌈(j * p₂ - ℓ') / b⌉` for some `j ∈ [1, b]` (else `a`),
with trailing party-1 count `p₁ - ∑ i, k i`. -/
theorem twoParty_corsimple {p₁ p₂ a b ν ℓ ℓ' : ℕ} (hp₂ : 0 < p₂) (hp : p₂ + 1 < p₁)
    (hb0 : 0 < b) (hb : b < p₂) (hp_eq : p₁ = a * p₂ + b)
    (hℓ : ℓ < p₁ - p₂) (hℓ_eq : ℓ = ν * p₂ + ℓ') (hℓ' : ℓ' < p₂) {c : ℝ}
    (hc : c ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂))) :
    let k := twoPartyEllBlock p₁ p₂ ℓ
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k ∧
      k ⟨0, hp₂⟩ = ν + 1 ∧
      (∀ i : Fin p₂, 0 < i.1 →
        k i = @ite ℕ (∃ j ∈ Finset.Icc 1 b,
          (i.1 : ℤ) = ⌈(((j * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉)
          (Classical.propDecidable _) (a + 1) a) ∧
      ∑ i : Fin p₂, k i ≤ p₁ ∧
      (twoPartyWord p₁ p₂ k).drop ((∑ i : Fin p₂, k i) + p₂) =
        List.replicate (p₁ - ∑ i : Fin p₂, k i) 0 := by
  intro k
  have hp' : p₂ < p₁ := Nat.lt_of_succ_lt hp
  obtain ⟨hk0, hki⟩ := twoPartyEllBlock_eq_ite hp₂ hp' hb0 hb hp_eq hℓ.le hℓ_eq hℓ'
  refine ⟨seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp' hℓ.le hc, hk0, hki,
    sum_twoPartyEllBlock_le hp₂ hp' hℓ.le, ?_⟩
  rw [twoPartyWord_def]
  have hlen : ((List.finRange p₂).flatMap fun i ↦
      List.replicate (k i) (0 : Fin 2) ++ [1]).length = (∑ i : Fin p₂, k i) + p₂ := by
    have htot := length_twoPartyWord_eq p₁ p₂ k
    rw [twoPartyWord_def, List.length_append, List.length_replicate] at htot
    omega
  rw [← hlen, List.drop_left]

/-! ### Proposition `prop:c1` and Explicit D'Hondt (`c = 1`) Sequence -/

/-- **Proposition `prop:c1`**:
For `0 < p₂ < p₁` and `c ∈ [0, 1]` with `seqApport (twoPartyVotes p₁ p₂) c = twoPartySeq p₁ p₂ k`,
the party-1 block exponents sum to `p₁` (leaving `0` trailing party-1 seats) iff `c = 1`. -/
theorem twoParty_sum_eq_iff_cutPoint_eq_one {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {k : Fin p₂ → ℕ}
    (heq : seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k) :
    ∑ i : Fin p₂, k i = p₁ ↔ c = 1 := by
  obtain ⟨hk1, hsum_le⟩ := twoPartySeq_eq_implies_bounds hp₂ hp hc0 hc1 heq
  have hmem := (seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hc0 hk1 hsum_le).mp heq
  rw [mem_gapInterval_iff] at hmem
  let ilast : Fin p₂ := ⟨p₂ - 1, Nat.sub_lt hp₂ Nat.one_pos⟩
  have huniv : Finset.Iic ilast = (Finset.univ : Finset (Fin p₂)) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]
    dsimp [ilast]; omega
  obtain ⟨hlo, hhi⟩ := hmem ilast
  rw [gapLowerBound_def, huniv] at hlo
  rw [gapUpperBound_def, huniv] at hhi
  have hilastR : (ilast.1 : ℝ) = (p₂ : ℝ) - 1 := by
    dsimp [ilast]; rw [Nat.cast_sub hp₂, Nat.cast_one]
  rw [hilastR] at hlo hhi
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
  constructor
  · intro hsum_eq
    rw [hsum_eq] at hlo
    have h1 : (((p₂ : ℝ) * ((p₁ : ℝ) - 1) - (p₁ : ℝ) * ((p₂ : ℝ) - 1)) / ((p₁ : ℝ) - p₂)) = 1 :=
      (div_eq_one_iff_eq hden.ne').mpr (by ring)
    rw [h1] at hlo
    exact le_antisymm hc1 hlo
  · rintro rfl
    rw [lt_div_iff₀ hden, one_mul] at hhi
    have hgtR : (p₁ : ℝ) - 1 < (∑ j : Fin p₂, k j : ℕ) := by nlinarith
    have hgt : p₁ - 1 < ∑ j : Fin p₂, k j := by
      have hp₁_pos : 1 ≤ p₁ := Nat.one_le_of_lt (lt_trans hp₂ hp)
      rw [← Nat.cast_one, ← Nat.cast_sub hp₁_pos] at hgtR
      exact_mod_cast hgtR
    omega

/-- Consequence of Proposition `prop:c1`: D'Hondt (`c = 1`) is the unique cut point in `[0, 1]`
producing `seqApport (twoPartyVotes p₁ p₂) 1`. -/
theorem seqApport_twoParty_eq_one_iff {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c =
      seqApport (twoPartyVotes (p₁ : ℝ) p₂) 1 ↔ c = 1 := by
  constructor
  · intro heq
    obtain ⟨k, ⟨_, _, hk_seq⟩, _⟩ :=
      exists_twoPartySeq_of_seqApport hp₂ hp zero_le_one le_rfl (p₁ := p₁)
    have hsum1 := (twoParty_sum_eq_iff_cutPoint_eq_one hp₂ hp zero_le_one le_rfl hk_seq).mpr rfl
    exact (twoParty_sum_eq_iff_cutPoint_eq_one hp₂ hp hc0 hc1 (heq.trans hk_seq)).mp hsum1
  · rintro rfl; rfl

/-- **Proposition (D'Hondt `c = 1` explicit formula)**:
For `0 < p₂ < p₁` with `p₁ = a * p₂ + b` (`0 < b < p₂`), D'Hondt's sequential apportionment
(`c = 1`) equals `twoPartySeq p₁ p₂ k` with `k ⟨0, hp₂⟩ = a`, `k i = a + 1` iff
`i.1 + 1 = ⌈(j * p₂) / b⌉` for some `j ∈ [1, b]` (else `a`) for `0 < i.1`, and `0` trailing
party-1 seats (`p₁ - ∑ i, k i = 0`). -/
theorem twoParty_dhondt {p₁ p₂ a b : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hb0 : 0 < b) (hb : b < p₂) (hp_eq : p₁ = a * p₂ + b) :
    let k := twoPartyEllBlock p₁ p₂ (p₁ - p₂)
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) 1 = twoPartySeq p₁ p₂ k ∧
      k ⟨0, hp₂⟩ = a ∧
      (∀ i : Fin p₂, 0 < i.1 →
        k i = @ite ℕ (∃ j ∈ Finset.Icc 1 b,
          ((i.1 + 1 : ℕ) : ℤ) = ⌈((j * p₂ : ℕ) : ℝ) / (b : ℝ)⌉)
          (Classical.propDecidable _) (a + 1) a) ∧
      ∑ i : Fin p₂, k i = p₁ ∧
      p₁ - ∑ i : Fin p₂, k i = 0 := by
  intro k
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have haz : a = 0 := Nat.eq_zero_of_not_pos ha0
    subst haz; simp at hp_eq; omega
  have hℓ_eq : p₁ - p₂ = (a - 1) * p₂ + b := by
    zify [hp.le, ha_pos] at hp_eq ⊢
    linarith
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  have h1_mem : (1 : ℝ) ∈ Set.Ico (((p₁ - p₂ : ℕ) : ℝ) / ((p₁ : ℝ) - p₂))
      (((p₁ - p₂ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) := by
    have hdiv1 : (((p₁ - p₂ : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) = 1 := by
      rw [Nat.cast_sub hp.le, div_self hden.ne']
    have hdiv2 : (1 : ℝ) < (((p₁ - p₂ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) := by
      rw [lt_div_iff₀ hden, one_mul, Nat.cast_add, Nat.cast_sub hp.le, Nat.cast_one]
      linarith
    exact ⟨hdiv1.le, hdiv2⟩
  have hseq := seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp le_rfl h1_mem
  obtain ⟨hk0, hki⟩ := twoPartyEllBlock_eq_ite hp₂ hp hb0 hb hp_eq le_rfl hℓ_eq hb
  have hsum_eq := (twoParty_sum_eq_iff_cutPoint_eq_one hp₂ hp zero_le_one le_rfl hseq).mpr rfl
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hk0' : k ⟨0, hp₂⟩ = a := by dsimp [k]; omega
  have hsub0 : p₁ - ∑ i : Fin p₂, k i = 0 := by dsimp [k]; omega
  refine ⟨hseq, hk0', fun i hi_pos ↦ ?_, hsum_eq, hsub0⟩
  change twoPartyEllBlock p₁ p₂ (p₁ - p₂) i = _
  rw [hki i hi_pos]
  have hiff : (∃ j ∈ Finset.Icc 1 b,
      (i.1 : ℤ) = ⌈(((j * p₂ : ℕ) : ℝ) - (b : ℝ)) / (b : ℝ)⌉) ↔
      (∃ j ∈ Finset.Icc 1 b,
        ((i.1 + 1 : ℕ) : ℤ) = ⌈((j * p₂ : ℕ) : ℝ) / (b : ℝ)⌉) := by
    refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
    have hsub : (((j * p₂ : ℕ) : ℝ) - (b : ℝ)) / (b : ℝ) =
        ((j * p₂ : ℕ) : ℝ) / (b : ℝ) - (1 : ℤ) := by
      push_cast; field_simp [hbR.ne']
    rw [hsub, Int.ceil_sub_intCast]
    push_cast
    omega
  by_cases hP : ∃ j ∈ Finset.Icc 1 b, ((i.1 + 1 : ℕ) : ℤ) = ⌈((j * p₂ : ℕ) : ℝ) / (b : ℝ)⌉
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ absurd (hiff.mpr hP) h),
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd hP h)]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ absurd (hiff.mp h) hP),
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd h hP)]

/-! ### Corollary `pair-count`: Exact Cut-Point Equivalence and Sequence Count -/

/-- When `p₁ = p₂ > 0`, tie-breaking alternates seats `0, 1, 0, 1, ...` for every `0 ≤ c`. -/
theorem seqApport_twoParty_eq_votes {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
    seqApport (twoPartyVotes p p) c = fun t ↦ ⟨t % 2, Nat.mod_lt t (by decide)⟩ := by
  have hp_anti := twoPartyVotes_antitone (le_rfl : p ≤ p)
  have hstep : ∀ t : ℕ,
      seqApportCount (twoPartyVotes p p) c t =
        (fun j : Fin 2 ↦ if j = 0 then (t + 1) / 2 else t / 2) ∧
      seqApport (twoPartyVotes p p) c t = ⟨t % 2, Nat.mod_lt t (by decide)⟩ := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_⟩
      · ext j; fin_cases j <;> simp
      · simpa using seqApport_zero hp_anti hc
    | succ t ih =>
      obtain ⟨hcnt, hwin⟩ := ih
      have hcnt_succ : seqApportCount (twoPartyVotes p p) c (t + 1) =
          fun j : Fin 2 ↦ if j = 0 then (t + 2) / 2 else (t + 1) / 2 := by
        ext j
        rw [seqApportCount_succ_apply, hwin, hcnt]
        rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
        · have hw0 : (⟨t % 2, Nat.mod_lt t (by decide)⟩ : Fin 2) = 0 := Fin.ext ht0
          rw [hw0]; fin_cases j <;> simp <;> omega
        · have hw1 : (⟨t % 2, Nat.mod_lt t (by decide)⟩ : Fin 2) = 1 := Fin.ext ht1
          rw [hw1]; fin_cases j <;> simp <;> omega
      refine ⟨hcnt_succ, ?_⟩
      rw [seqApport_def, hcnt_succ, stationaryWinner_eq_iff hc]
      intro j hj
      rcases Nat.mod_two_eq_zero_or_one (t + 1) with hmod0 | hmod1
      · have hw0 : (⟨(t + 1) % 2, Nat.mod_lt (t + 1) (by decide)⟩ : Fin 2) = 0 := Fin.ext hmod0
        rw [hw0] at hj ⊢
        have hj1 : j = 1 := by fin_cases j <;> [exact absurd rfl hj; rfl]
        subst hj1
        have heq_cnt : (t + 2) / 2 = (t + 1) / 2 := by omega
        have hpos : (0 : ℝ) < (((t + 1) / 2 : ℕ) : ℝ) + c := by
          have hdiv_pos : 1 ≤ (t + 1) / 2 := by omega
          have : (1 : ℝ) ≤ (((t + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_pos
          linarith
        have hpos0 : (0 : ℝ) <
            ((if (0 : Fin 2) = 0 then (t + 2) / 2 else (t + 1) / 2 : ℕ) : ℝ) + c := by
          simpa [heq_cnt] using hpos
        have hpos1 : (0 : ℝ) <
            ((if (1 : Fin 2) = 0 then (t + 2) / 2 else (t + 1) / 2 : ℕ) : ℝ) + c := by
          simpa using hpos
        rw [stationaryBeats_iff_of_pos hpos0 hpos1]
        right
        simp [heq_cnt]
      · have hw1 : (⟨(t + 1) % 2, Nat.mod_lt (t + 1) (by decide)⟩ : Fin 2) = 1 := Fin.ext hmod1
        rw [hw1] at hj ⊢
        have hj0 : j = 0 := by fin_cases j <;> [rfl; exact absurd rfl hj]
        subst hj0
        have hlt_cnt : (t + 1) / 2 < (t + 2) / 2 := by omega
        have hpos0 : (0 : ℝ) <
            ((if (0 : Fin 2) = 0 then (t + 2) / 2 else (t + 1) / 2 : ℕ) : ℝ) + c := by
          have : (1 : ℝ) ≤ (((t + 2) / 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ (t + 2) / 2)
          simp only [↓reduceIte]; linarith
        by_cases hcz : (((t + 1) / 2 : ℕ) : ℝ) + c = 0
        · exact stationaryBeats_of_zero_pos (by simpa using hcz) hpos0.ne'
        · have hpos1 : (0 : ℝ) <
              ((if (1 : Fin 2) = 0 then (t + 2) / 2 else (t + 1) / 2 : ℕ) : ℝ) + c := by
            have := lt_of_le_of_ne (add_nonneg (Nat.cast_nonneg _) hc) (Ne.symm hcz)
            simpa using this
          rw [stationaryBeats_iff_of_pos hpos1 hpos0]
          left
          have h10 : ((1 : Fin 2) = 0) = False := by decide
          simp only [h10, ↓reduceIte, twoPartyVotes_zero, twoPartyVotes_one]
          have hltR : (((t + 1) / 2 : ℕ) : ℝ) < (((t + 2) / 2 : ℕ) : ℝ) := by
            exact_mod_cast hlt_cnt
          nlinarith
  funext t
  exact (hstep t).2

private lemma cutPoint_index_spec {p₁ p₂ : ℕ} (hp : p₂ < p₁) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    let ℓ : ℕ := if c = 1 then p₁ - p₂ else ⌊c * ((p₁ : ℝ) - p₂)⌋.toNat
    ℓ ≤ p₁ - p₂ ∧
      (ℓ = p₁ - p₂ ↔ c = 1) ∧
      (c < 1 → (ℓ : ℤ) = ⌊c * ((p₁ : ℝ) - p₂)⌋) ∧
      c ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) := by
  intro ℓ
  have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hp)
  by_cases hc1 : c = 1
  · subst hc1
    have hℓ_val : ℓ = p₁ - p₂ := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
    rw [hℓ_val]
    refine ⟨le_rfl, by simp, fun h ↦ absurd rfl h.ne, ?_⟩
    have hdiv1 : (((p₁ - p₂ : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) = 1 := by
      rw [Nat.cast_sub hp.le, div_self hden.ne']
    have hdiv2 : (1 : ℝ) < (((p₁ - p₂ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) := by
      rw [lt_div_iff₀ hden, one_mul, Nat.cast_add, Nat.cast_sub hp.le, Nat.cast_one]; linarith
    exact ⟨hdiv1.le, hdiv2⟩
  · have hlt1 : c < 1 := lt_of_le_of_ne hc.2 hc1
    have hℓ_val : ℓ = ⌊c * ((p₁ : ℝ) - p₂)⌋.toNat := ite_eq_right_iff.mpr (fun h ↦ absurd h hc1)
    have hfl_nonneg : 0 ≤ ⌊c * ((p₁ : ℝ) - p₂)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hc.1 hden.le)
    have hfl_lt : ⌊c * ((p₁ : ℝ) - p₂)⌋ < ((p₁ - p₂ : ℕ) : ℤ) := by
      rw [Int.floor_lt, Int.cast_natCast, Nat.cast_sub hp.le]
      nlinarith
    have hℓ_cast : (ℓ : ℤ) = ⌊c * ((p₁ : ℝ) - p₂)⌋ := by
      rw [hℓ_val]; exact Int.toNat_of_nonneg hfl_nonneg
    have hℓ_lt : ℓ < p₁ - p₂ := by omega
    refine ⟨hℓ_lt.le, ⟨fun h ↦ absurd h hℓ_lt.ne, fun h ↦ absurd h hc1⟩, fun _ ↦ hℓ_cast, ?_⟩
    have hlo : (ℓ : ℝ) ≤ c * ((p₁ : ℝ) - p₂) := by
      have := Int.floor_le (c * ((p₁ : ℝ) - p₂))
      rw [← hℓ_cast, Int.cast_natCast] at this
      exact this
    have hhi : c * ((p₁ : ℝ) - p₂) < ((ℓ + 1 : ℕ) : ℝ) := by
      have := Int.lt_floor_add_one (c * ((p₁ : ℝ) - p₂))
      rw [← hℓ_cast] at this
      push_cast at this ⊢
      exact this
    exact ⟨(div_le_iff₀ hden).mpr hlo, (lt_div_iff₀ hden).mpr hhi⟩

/-- Exact equivalence relation on cut points `c, c' ∈ [0, 1]` for coprime `0 < p₂ < p₁`:
two cut points produce the same apportionment sequence iff either both equal `1` or both lie in
`[0, 1)` with `⌊c * (p₁ - p₂)⌋ = ⌊c' * (p₁ - p₂)⌋`. -/
theorem seqApport_twoParty_eq_iff {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {c c' : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hc' : c' ∈ Set.Icc (0 : ℝ) 1) :
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = seqApport (twoPartyVotes (p₁ : ℝ) p₂) c' ↔
      (c = 1 ∧ c' = 1) ∨
        (c < 1 ∧ c' < 1 ∧ ⌊c * ((p₁ : ℝ) - p₂)⌋ = ⌊c' * ((p₁ : ℝ) - p₂)⌋) := by
  obtain ⟨hℓ_le, hℓ_one, hℓ_fl, hc_mem⟩ := cutPoint_index_spec hp hc
  obtain ⟨hℓ'_le, hℓ'_one, hℓ'_fl, hc'_mem⟩ := cutPoint_index_spec hp hc'
  set ℓ : ℕ := if c = 1 then p₁ - p₂ else ⌊c * ((p₁ : ℝ) - p₂)⌋.toNat
  set ℓ' : ℕ := if c' = 1 then p₁ - p₂ else ⌊c' * ((p₁ : ℝ) - p₂)⌋.toNat
  have heq_iff_idx :
      seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = seqApport (twoPartyVotes (p₁ : ℝ) p₂) c' ↔
        ℓ = ℓ' := by
    constructor
    · intro hs
      by_contra hne
      exact seqApport_twoParty_distinct_intervals hp₂ hp hcop hℓ_le hℓ'_le hne hc_mem hc'_mem hs
    · intro hidx
      rw [hidx] at hc_mem
      exact seqApport_twoParty_const_on_Ico hp₂ hp hℓ'_le hc_mem hc'_mem
  rw [heq_iff_idx]
  by_cases hc1 : c = 1 <;> by_cases hc'1 : c' = 1
  · simp [hℓ_one.mpr hc1, hℓ'_one.mpr hc'1, hc1, hc'1]
  · have hlt' : c' < 1 := lt_of_le_of_ne hc'.2 hc'1
    simp only [hc1, hc'1, and_false, lt_self_iff_false, false_and, or_false]
    exact ⟨fun h_eq ↦ hc'1 (hℓ'_one.mp (h_eq.symm.trans (hℓ_one.mpr hc1))), False.elim⟩
  · have hlt : c < 1 := lt_of_le_of_ne hc.2 hc1
    simp only [hc1, hc'1, false_and, lt_self_iff_false, and_false, or_false]
    exact ⟨fun h_eq ↦ hc1 (hℓ_one.mp (h_eq.trans (hℓ'_one.mpr hc'1))), False.elim⟩
  · have hlt : c < 1 := lt_of_le_of_ne hc.2 hc1
    have hlt' : c' < 1 := lt_of_le_of_ne hc'.2 hc'1
    simp only [hc1, hc'1, and_self, hlt, hlt', true_and, false_or]
    rw [← hℓ_fl hlt, ← hℓ'_fl hlt']
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- Finiteness of the set of two-party stationary apportionment sequences over `c ∈ [0, 1]`. -/
theorem twoParty_seqApport_image_finite {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁) :
    Set.Finite ((fun c : ℝ ↦ seqApport (twoPartyVotes (p₁ : ℝ) p₂) c) '' Set.Icc 0 1) := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · have hpR : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
    have himg : ((fun c : ℝ ↦ seqApport (twoPartyVotes (p₂ : ℝ) p₂) c) '' Set.Icc 0 1) =
        {fun t : ℕ ↦ ⟨t % 2, Nat.mod_lt t (by decide)⟩} := by
      ext s
      simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨c, ⟨hc0, _⟩, hs⟩ ↦ hs.symm.trans (seqApport_twoParty_eq_votes hpR hc0),
        fun hs ↦ ⟨0, ⟨le_rfl, zero_le_one⟩,
          (seqApport_twoParty_eq_votes hpR le_rfl).trans hs.symm⟩⟩
    rw [himg]
    exact Set.finite_singleton _
  · let g : Fin (p₁ - p₂ + 1) → (ℕ → Fin 2) :=
      fun m ↦ seqApport (twoPartyVotes (p₁ : ℝ) p₂) ((m.1 : ℝ) / ((p₁ : ℝ) - p₂))
    refine (Set.finite_range g).subset ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨hℓ_le, _, _, hc_mem⟩ := cutPoint_index_spec hlt hc
    set ℓ : ℕ := if c = 1 then p₁ - p₂ else ⌊c * ((p₁ : ℝ) - p₂)⌋.toNat
    have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hlt)
    have hm : ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) ∈
        Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
      ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ) hden⟩
    exact ⟨⟨ℓ, Nat.lt_succ_of_le hℓ_le⟩,
      (seqApport_twoParty_const_on_Ico hp₂ hlt hℓ_le hc_mem hm).symm⟩

/-- **Corollary `pair-count`**:
For coprime `0 < p₂ ≤ p₁`, there are `p₁ - p₂ + 1` distinct stationary apportionment sequences
as `c` ranges over `[0, 1]`. -/
theorem ncard_twoParty_seqApport {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁)
    (hcop : Nat.Coprime p₁ p₂) :
    Set.ncard ((fun c : ℝ ↦ seqApport (twoPartyVotes (p₁ : ℝ) p₂) c) '' Set.Icc 0 1) =
      p₁ - p₂ + 1 := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · have hpR : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
    have himg : ((fun c : ℝ ↦ seqApport (twoPartyVotes (p₂ : ℝ) p₂) c) '' Set.Icc 0 1) =
        {fun t : ℕ ↦ ⟨t % 2, Nat.mod_lt t (by decide)⟩} := by
      ext s
      simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨c, ⟨hc0, _⟩, hs⟩ ↦ hs.symm.trans (seqApport_twoParty_eq_votes hpR hc0),
        fun hs ↦ ⟨0, ⟨le_rfl, zero_le_one⟩,
          (seqApport_twoParty_eq_votes hpR le_rfl).trans hs.symm⟩⟩
    rw [himg, Set.ncard_singleton, Nat.sub_self, zero_add]
  · let g : Fin (p₁ - p₂ + 1) → (ℕ → Fin 2) :=
      fun m ↦ seqApport (twoPartyVotes (p₁ : ℝ) p₂) ((m.1 : ℝ) / ((p₁ : ℝ) - p₂))
    have hden : (0 : ℝ) < (p₁ : ℝ) - p₂ := sub_pos.mpr (by exact_mod_cast hlt)
    have himg : ((fun c : ℝ ↦ seqApport (twoPartyVotes (p₁ : ℝ) p₂) c) '' Set.Icc 0 1) =
        Set.range g := by
      ext s
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨hℓ_le, _, _, hc_mem⟩ := cutPoint_index_spec hlt hc
        set ℓ : ℕ := if c = 1 then p₁ - p₂ else ⌊c * ((p₁ : ℝ) - p₂)⌋.toNat
        have hm : ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) ∈
            Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
          ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self ℓ) hden⟩
        exact ⟨⟨ℓ, Nat.lt_succ_of_le hℓ_le⟩,
          (seqApport_twoParty_const_on_Ico hp₂ hlt hℓ_le hc_mem hm).symm⟩
      · rintro ⟨m, rfl⟩
        have hm_le : (m.1 : ℝ) ≤ (p₁ : ℝ) - p₂ := by
          have : m.1 ≤ p₁ - p₂ := Nat.le_of_lt_succ m.isLt
          have hR : (m.1 : ℝ) ≤ ((p₁ - p₂ : ℕ) : ℝ) := by exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hR
        exact ⟨(m.1 : ℝ) / ((p₁ : ℝ) - p₂),
          ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr hm_le⟩, rfl⟩
    have hinj : Function.Injective g := by
      intro m₁ m₂ heq
      by_contra hne
      have hm₁ : ((m₁.1 : ℝ) / ((p₁ : ℝ) - p₂)) ∈
          Set.Ico ((m₁.1 : ℝ) / ((p₁ : ℝ) - p₂)) (((m₁.1 + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
        ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m₁.1) hden⟩
      have hm₂ : ((m₂.1 : ℝ) / ((p₁ : ℝ) - p₂)) ∈
          Set.Ico ((m₂.1 : ℝ) / ((p₁ : ℝ) - p₂)) (((m₂.1 + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
        ⟨le_rfl, div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m₂.1) hden⟩
      exact seqApport_twoParty_distinct_intervals hp₂ hlt hcop
        (Nat.le_of_lt_succ m₁.isLt) (Nat.le_of_lt_succ m₂.isLt)
        (fun h ↦ hne (Fin.ext h)) hm₁ hm₂ heq
    rw [himg, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-! ### Theorem `prop:backwards`: Recovering the Cut-Point Interval from Block Exponents -/

/-- Sorted list of 0-indexed positions `0 < i.1 < p₂` where `k i = a + 1`
(corresponding to `{i_j - 1 | i_j ∈ S}` in Theorem `prop:backwards`). -/
def backwardsJumpList (p₂ a : ℕ) (k : Fin p₂ → ℕ) : List ℕ :=
  ((List.finRange p₂).drop 1).filterMap fun i ↦ if k i = a + 1 then some i.1 else none

lemma backwardsJumpList_def (p₂ a : ℕ) (k : Fin p₂ → ℕ) :
    backwardsJumpList p₂ a k =
      ((List.finRange p₂).drop 1).filterMap fun i ↦
        if k i = a + 1 then some i.1 else none := by
  unfold backwardsJumpList; rfl

private def backwardsLPrimeAux (p₂ b : ℕ) (S : List ℕ) : ℕ :=
  ((List.finRange S.length).map fun r : Fin S.length ↦
    ((p₂ : ℤ) * ((r.1 : ℤ) + 1) - (S[r.1] : ℤ) * (b : ℤ)).toNat).foldr max 0

private lemma backwardsLPrimeAux_def (p₂ b : ℕ) (S : List ℕ) :
    backwardsLPrimeAux p₂ b S =
      ((List.finRange S.length).map fun r : Fin S.length ↦
        ((p₂ : ℤ) * ((r.1 : ℤ) + 1) - (S[r.1] : ℤ) * (b : ℤ)).toNat).foldr max 0 := by
  unfold backwardsLPrimeAux; rfl

/-- Repaired remainder `ℓ'` in Theorem `prop:backwards`, clamped below at `0` so that empty or
all-negative jump lists yield `0`. -/
def backwardsLPrime (p₂ b a : ℕ) (k : Fin p₂ → ℕ) : ℕ :=
  backwardsLPrimeAux p₂ b (backwardsJumpList p₂ a k)

private lemma backwardsLPrime_eq_aux (p₂ b a : ℕ) (k : Fin p₂ → ℕ) :
    backwardsLPrime p₂ b a k = backwardsLPrimeAux p₂ b (backwardsJumpList p₂ a k) := by
  unfold backwardsLPrime; rfl

lemma backwardsLPrime_def (p₂ b a : ℕ) (k : Fin p₂ → ℕ) :
    backwardsLPrime p₂ b a k =
      let S := backwardsJumpList p₂ a k
      ((List.finRange S.length).map fun r : Fin S.length ↦
        ((p₂ : ℤ) * ((r.1 : ℤ) + 1) - (S[r.1] : ℤ) * (b : ℤ)).toNat).foldr max 0 := by
  unfold backwardsLPrime backwardsLPrimeAux; rfl

/-- Interval numerator `ℓ = (k₁ - 1) p₂ + ℓ'` recovered from block exponents `k`. -/
def backwardsEll (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) : ℕ :=
  if h0 : 0 < p₂ then
    (k ⟨0, h0⟩ - 1) * p₂ + backwardsLPrime p₂ (p₁ % p₂) (p₁ / p₂) k
  else 0

lemma backwardsEll_def (p₁ p₂ : ℕ) (k : Fin p₂ → ℕ) :
    backwardsEll p₁ p₂ k =
      if h0 : 0 < p₂ then
        (k ⟨0, h0⟩ - 1) * p₂ + backwardsLPrime p₂ (p₁ % p₂) (p₁ / p₂) k
      else 0 := by
  unfold backwardsEll; rfl

lemma backwardsEll_of_pos {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (k : Fin p₂ → ℕ) :
    backwardsEll p₁ p₂ k =
      (k ⟨0, hp₂⟩ - 1) * p₂ + backwardsLPrime p₂ (p₁ % p₂) (p₁ / p₂) k := by
  simp [backwardsEll_def, hp₂]

private lemma foldr_max_zero_le_iff (xs : List ℕ) (M : ℕ) :
    xs.foldr max 0 ≤ M ↔ ∀ x ∈ xs, x ≤ M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

private lemma le_foldr_max_zero_of_mem {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 :=
  (foldr_max_zero_le_iff xs _).mp le_rfl x hx

private lemma list_eq_of_pairwise_lt_iff_mem {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact False.elim ((List.not_mem_nil) ((hmem y).mpr List.mem_cons_self))
  | cons x xs ih =>
    cases l₂ with
    | nil => exact False.elim ((List.not_mem_nil) ((hmem x).mp List.mem_cons_self))
    | cons y ys =>
      rw [List.pairwise_cons] at h₁ h₂
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
        have hy_in : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx_in with rfl | hx_ys
        · rfl
        · rcases List.mem_cons.mp hy_in with rfl | hy_xs
          · rfl
          · exact absurd (lt_trans (h₂.1 x hx_ys) (h₁.1 y hy_xs)) (lt_irrefl y)
      subst hxy
      congr 1
      refine ih h₁.2 h₂.2 fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hne : z ≠ x := ne_of_gt (h₁.1 z hz)
        exact (List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem x hz))).resolve_left hne
      · have hne : z ≠ x := ne_of_gt (h₂.1 z hz)
        exact (List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem x hz))).resolve_left hne

private lemma pairwise_lt_backwardsJumpList (p₂ a : ℕ) (k : Fin p₂ → ℕ) :
    (backwardsJumpList p₂ a k).Pairwise (· < ·) := by
  rw [backwardsJumpList_def]
  have hfin : (List.finRange p₂).Pairwise (fun i j : Fin p₂ ↦ i.1 < j.1) := by
    rw [List.pairwise_iff_getElem]
    intro m₁ m₂ hm₁ hm₂ hlt
    simp [hlt]
  have hdrop : ((List.finRange p₂).drop 1).Pairwise (fun i j : Fin p₂ ↦ i.1 < j.1) := hfin.drop
  rw [List.pairwise_filterMap]
  refine hdrop.imp fun {i j} hij u hu v hv ↦ ?_
  split_ifs at hu hv with hi hj
  injection hu with hu'; injection hv with hv'; omega

private lemma mem_backwardsJumpList_iff {p₂ a : ℕ} (k : Fin p₂ → ℕ) (m : ℕ) :
    m ∈ backwardsJumpList p₂ a k ↔ ∃ hm : m < p₂, 0 < m ∧ k ⟨m, hm⟩ = a + 1 := by
  rw [backwardsJumpList_def, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi_mem, hi_eq⟩
    split_ifs at hi_eq with hki
    injection hi_eq with hm_eq
    subst hm_eq
    have hi_pos : 0 < i.1 := by
      rw [List.mem_iff_getElem] at hi_mem
      obtain ⟨idx, hidx, hget⟩ := hi_mem
      rw [List.getElem_drop, List.getElem_finRange] at hget
      have : 1 + idx = i.1 := congrArg Fin.val hget
      omega
    exact ⟨i.isLt, hi_pos, hki⟩
  · rintro ⟨hm, hm_pos, hki⟩
    refine ⟨⟨m, hm⟩, ?_, by simp [hki]⟩
    rw [List.mem_iff_getElem]
    have hlen : m - 1 < ((List.finRange p₂).drop 1).length := by simp; omega
    refine ⟨m - 1, hlen, ?_⟩
    rw [List.getElem_drop, List.getElem_finRange]
    ext; dsimp; omega

private lemma backwardsLPrime_twoPartyEllBlock {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {ℓ : ℕ} (hℓ : ℓ ≤ p₁ - p₂) :
    backwardsLPrime p₂ (p₁ % p₂) (p₁ / p₂) (twoPartyEllBlock p₁ p₂ ℓ) = ℓ % p₂ := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp₂) with hp2_one | hp2_gt
  · have hp2_eq : p₂ = 1 := hp2_one.symm
    subst hp2_eq
    have hS : backwardsJumpList 1 (p₁ / 1) (twoPartyEllBlock p₁ 1 ℓ) = [] := by
      rw [backwardsJumpList_def]; rfl
    rw [Nat.mod_one ℓ, backwardsLPrime_eq_aux, hS, backwardsLPrimeAux_def]; rfl
  · set a := p₁ / p₂
    set b := p₁ % p₂
    set ν := ℓ / p₂
    set ℓ' := ℓ % p₂
    have hp_eq : p₁ = a * p₂ + b := by
      rw [mul_comm a p₂]; exact (Nat.div_add_mod p₁ p₂).symm
    have hℓ_eq : ℓ = ν * p₂ + ℓ' := by
      rw [mul_comm ν p₂]; exact (Nat.div_add_mod ℓ p₂).symm
    have hb_lt : b < p₂ := Nat.mod_lt p₁ hp₂
    have hℓ'_lt : ℓ' < p₂ := Nat.mod_lt ℓ hp₂
    have hb_pos : 0 < b := by
      by_contra h0
      have hdvd : p₂ ∣ p₁ := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos h0)
      have hd1 : p₂ ∣ Nat.gcd p₁ p₂ := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop] at hd1
      exact absurd (Nat.le_of_dvd Nat.one_pos hd1) (not_le_of_gt hp2_gt)
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb_pos
    obtain ⟨_, hki⟩ := twoPartyEllBlock_eq_ite hp₂ hp hb_pos hb_lt hp_eq hℓ hℓ_eq hℓ'_lt
    let x : ℕ → ℤ := fun r ↦ ⌈((((r + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉
    have hx_pos : ∀ r : ℕ, 1 ≤ x r := fun r ↦ by
      dsimp [x]
      have hle1 : ℓ' + 1 ≤ (r + 1) * p₂ :=
        Nat.lt_of_lt_of_le hℓ'_lt (Nat.le_mul_of_pos_left p₂ (Nat.succ_pos r))
      have hle1R : (ℓ' : ℝ) + 1 ≤ (((r + 1) * p₂ : ℕ) : ℝ) := by exact_mod_cast hle1
      have hpos : (0 : ℤ) < ⌈((((r + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉ :=
        Int.ceil_pos.mpr (div_pos (by linarith) hbR)
      omega
    have hx_strict : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → x r₁ < x r₂ := fun {r₁ r₂} hr ↦ by
      dsimp [x]
      have hstep : (r₁ + 1) * p₂ + b ≤ (r₂ + 1) * p₂ := by
        have : (r₁ + 2) * p₂ ≤ (r₂ + 1) * p₂ := Nat.mul_le_mul_right p₂ (by omega)
        have : (r₁ + 1) * p₂ + p₂ = (r₁ + 2) * p₂ := by ring
        omega
      have hstepR : (((r₁ + 1) * p₂ : ℕ) : ℝ) + (b : ℝ) ≤ (((r₂ + 1) * p₂ : ℕ) : ℝ) := by
        exact_mod_cast hstep
      have hdiff : ((((r₁ + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ) + (1 : ℤ) ≤
          ((((r₂ + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ) := by
        rw [Int.cast_one, div_add_one hbR.ne', div_le_div_iff_of_pos_right hbR]
        linarith
      have hceil := Int.ceil_mono hdiff
      rw [Int.ceil_add_intCast] at hceil
      omega
    let m_len : ℕ := if b ≤ ℓ' then b else b - 1
    have hx_lt_iff : ∀ r < b, x r < (p₂ : ℤ) ↔ r < m_len := fun r hr ↦ by
      dsimp [x, m_len]
      have hle_iff : ⌈((((r + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉ ≤ (p₂ : ℤ) - 1 ↔
          (((r + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ) ≤ ((p₂ : ℝ) - 1) * (b : ℝ) := by
        rw [Int.ceil_le, div_le_iff₀ hbR]; push_cast; rfl
      constructor
      · intro hlt
        have hleR := hle_iff.mp (by omega)
        split_ifs with hbℓ
        · exact hr
        · by_contra hnot
          have hrb : r + 1 = b := by omega
          rw [hrb] at hleR; push_cast at hleR
          have hbℓR : (ℓ' : ℝ) < (b : ℝ) := by exact_mod_cast (lt_of_not_ge hbℓ)
          linarith
      · intro hrm
        suffices ⌈((((r + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉ ≤ (p₂ : ℤ) - 1 by omega
        rw [hle_iff]
        split_ifs at hrm with hbℓ
        · have hr_le : (r : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hr
          have hbℓR : (b : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hbℓ
          have hp₂R : (0 : ℝ) < p₂ := by exact_mod_cast hp₂
          push_cast; nlinarith
        · have hr_leNat : r + 2 ≤ b := by omega
          have hr_le : (r : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hr_leNat
          have hℓ_nn : (0 : ℝ) ≤ ℓ' := Nat.cast_nonneg ℓ'
          have hb_ltR : (b : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hb_lt.le
          push_cast; nlinarith
    have hm_le_b : m_len ≤ b := by dsimp [m_len]; split_ifs <;> omega
    let expected : List ℕ := (List.finRange m_len).map fun r ↦ (x r.1).toNat
    have hexp_pw : expected.Pairwise (· < ·) := by
      dsimp [expected]
      rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      simp only [List.length_map, List.length_finRange] at hu hv
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have h1 := hx_pos u; have h2 := hx_pos v; have hlt := hx_strict huv
      omega
    have hS_eq : backwardsJumpList p₂ a (twoPartyEllBlock p₁ p₂ ℓ) = expected := by
      refine list_eq_of_pairwise_lt_iff_mem (pairwise_lt_backwardsJumpList _ _ _) hexp_pw
        fun m ↦ ?_
      rw [mem_backwardsJumpList_iff]; dsimp [expected]; rw [List.mem_map]
      constructor
      · rintro ⟨hm, hm_pos, hkm⟩
        rw [hki ⟨m, hm⟩ hm_pos] at hkm
        by_cases hP : ∃ j ∈ Finset.Icc 1 b,
            (m : ℤ) = ⌈(((j * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉
        · obtain ⟨j, hj, hmj⟩ := hP
          rw [Finset.mem_Icc] at hj
          have hxr : x (j - 1) = (m : ℤ) := by
            dsimp [x]; rw [(by omega : j - 1 + 1 = j)]; exact hmj.symm
          have hrm : j - 1 < m_len :=
            (hx_lt_iff (j - 1) (by omega)).mp (by rw [hxr]; exact_mod_cast hm)
          exact ⟨⟨j - 1, hrm⟩, List.mem_finRange _, by rw [hxr, Int.toNat_natCast]⟩
        · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
            (fun h ↦ absurd h hP)] at hkm; omega
      · rintro ⟨r, _, rfl⟩
        have hx1 := hx_pos r.1
        have hx_lt := (hx_lt_iff r.1 (lt_of_lt_of_le r.isLt hm_le_b)).mpr r.isLt
        have hm_lt : (x r.1).toNat < p₂ := by omega
        have hm_pos : 0 < (x r.1).toNat := by omega
        refine ⟨hm_lt, hm_pos, ?_⟩
        rw [hki ⟨(x r.1).toNat, hm_lt⟩ hm_pos]
        have hP : ∃ j ∈ Finset.Icc 1 b,
            (((x r.1).toNat : ℕ) : ℤ) = ⌈(((j * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ)⌉ :=
          ⟨r.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by have := r.isLt; omega⟩,
            Int.toNat_of_nonneg (by omega)⟩
        exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ absurd hP h)
    rw [backwardsLPrime_eq_aux, hS_eq, backwardsLPrimeAux_def]
    have hlen_exp : expected.length = m_len := by simp [expected]
    have hupper : (((List.finRange expected.length).map fun r : Fin expected.length ↦
        ((p₂ : ℤ) * ((r.1 : ℤ) + 1) - (expected[r.1] : ℤ) * (b : ℤ)).toNat).foldr max 0) ≤
        ℓ' := by
      rw [foldr_max_zero_le_iff]
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨r, _, rfl⟩ := hv
      have hget : expected[r.1] = (x r.1).toNat := by simp [expected]
      have hx_cast : (((x r.1).toNat : ℕ) : ℤ) = x r.1 :=
        Int.toNat_of_nonneg (by have := hx_pos r.1; omega)
      rw [hget, hx_cast]
      have hmul_le : (((r.1 + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ) ≤ (x r.1 : ℝ) * (b : ℝ) :=
        (div_le_iff₀ hbR).mp (Int.le_ceil _)
      have hint : (p₂ : ℤ) * ((r.1 : ℤ) + 1) - x r.1 * (b : ℤ) ≤ (ℓ' : ℤ) := by
        have hR : ((p₂ : ℤ) * ((r.1 : ℤ) + 1) - x r.1 * (b : ℤ) : ℝ) ≤ (ℓ' : ℝ) := by
          push_cast at hmul_le ⊢; linarith
        exact_mod_cast hR
      omega
    rcases Nat.eq_zero_or_pos ℓ' with hℓ'0 | hℓ'_pos
    · exact le_antisymm hupper (by omega)
    · refine le_antisymm hupper ?_
      have hcop_bp : Nat.Coprime p₂ b := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec p₂ p₁]
        exact hcop.symm.gcd_eq_one
      obtain ⟨u, hdvd⟩ := exists_fin_mul_add_dvd_of_coprime hb_pos hcop_bp (p₂ + b - ℓ' % b)
      let j₀ := u.1 + 1
      have hj₀_ge : ℓ' ≤ j₀ * p₂ :=
        le_trans hℓ'_lt.le (Nat.le_mul_of_pos_left p₂ (Nat.succ_pos u.1))
      have hj₀_dvd : b ∣ j₀ * p₂ - ℓ' := by
        have hmod_u : (p₂ * u.1 + (p₂ + b - ℓ' % b)) % b = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hrew : p₂ * u.1 + (p₂ + b - ℓ' % b) = (j₀ * p₂ - ℓ') + b * (ℓ' / b + 1) := by
          have hdm := Nat.div_add_mod ℓ' b
          have hml := Nat.mod_lt ℓ' hb_pos
          have hj₀_mul : j₀ * p₂ = p₂ * u.1 + p₂ := by dsimp [j₀]; ring
          have hb_mul : b * (ℓ' / b + 1) = b * (ℓ' / b) + b := by ring
          omega
        rw [hrew, Nat.add_mul_mod_self_left] at hmod_u
        exact Nat.dvd_of_mod_eq_zero hmod_u
      have hu_lt_m : u.1 < m_len := by
        dsimp [m_len]; split_ifs with hbℓ
        · exact u.isLt
        · by_contra hnot
          have hj₀b : j₀ = b := by dsimp [j₀]; have := u.isLt; omega
          rw [hj₀b] at hj₀_dvd
          have hbp_ge : ℓ' ≤ b * p₂ :=
            le_trans (lt_of_not_ge hbℓ).le (Nat.le_mul_of_pos_right b hp₂)
          have hadd : b * p₂ - ℓ' + ℓ' = b * p₂ := Nat.sub_add_cancel hbp_ge
          have hdvd_ell : b ∣ ℓ' := (Nat.dvd_add_right hj₀_dvd).mp ⟨p₂, hadd⟩
          exact absurd (Nat.le_of_dvd hℓ'_pos hdvd_ell) (not_le_of_gt (lt_of_not_ge hbℓ))
      have hr_lt : u.1 < expected.length := hlen_exp.symm ▸ hu_lt_m
      set q₀ : ℕ := (j₀ * p₂ - ℓ') / b
      have hmul_div : b * q₀ = j₀ * p₂ - ℓ' := Nat.mul_div_cancel' hj₀_dvd
      have hx_exact : x u.1 = (q₀ : ℤ) := by
        dsimp [x]
        have hdivR : ((((u.1 + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ)) / (b : ℝ) = ((q₀ : ℤ) : ℝ) := by
          rw [div_eq_iff hbR.ne', Int.cast_natCast]
          have hR : (b : ℝ) * (q₀ : ℝ) = (((u.1 + 1) * p₂ : ℕ) : ℝ) - (ℓ' : ℝ) := by
            rw [← Nat.cast_sub hj₀_ge]; exact_mod_cast hmul_div
          linarith
        rw [hdivR, Int.ceil_intCast]
      have hval : ((p₂ : ℤ) * ((u.1 : ℤ) + 1) - (expected[u.1] : ℤ) * (b : ℤ)).toNat = ℓ' := by
        have hget : expected[u.1] = (x u.1).toNat := by simp [expected]
        have hx_cast : (((x u.1).toNat : ℕ) : ℤ) = x u.1 :=
          Int.toNat_of_nonneg (by have := hx_pos u.1; omega)
        rw [hget, hx_cast, hx_exact]
        have hZ : (p₂ : ℤ) * ((u.1 : ℤ) + 1) - (q₀ : ℤ) * (b : ℤ) = (ℓ' : ℤ) := by
          have h1 : (b : ℤ) * (q₀ : ℤ) = (j₀ : ℤ) * (p₂ : ℤ) - (ℓ' : ℤ) := by
            have := congrArg (Nat.cast (R := ℤ)) hmul_div
            rw [Nat.cast_mul, Nat.cast_sub hj₀_ge, Nat.cast_mul] at this
            exact this
          dsimp [j₀] at h1; linarith
        rw [hZ, Int.toNat_natCast]
      refine hval ▸ le_foldr_max_zero_of_mem ?_
      rw [List.mem_map]
      exact ⟨⟨u.1, hr_lt⟩, List.mem_finRange _, rfl⟩

/-- `backwardsEll` recovers `ℓ` identically on `twoPartyEllBlock p₁ p₂ ℓ` for coprime
`0 < p₂ < p₁` and `ℓ ≤ p₁ - p₂`. -/
theorem backwardsEll_twoPartyEllBlock {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {ℓ : ℕ} (hℓ : ℓ ≤ p₁ - p₂) :
    backwardsEll p₁ p₂ (twoPartyEllBlock p₁ p₂ ℓ) = ℓ := by
  rw [backwardsEll_of_pos hp₂, twoPartyEllBlock_zero hp₂,
    backwardsLPrime_twoPartyEllBlock hp₂ hp hcop hℓ, Nat.add_sub_cancel, mul_comm]
  exact Nat.div_add_mod ℓ p₂

/-- **Theorem `prop:backwards` (repaired)**:
For coprime `0 < p₂` with `p₂ < p₁` (in particular `p₂ + 1 < p₁`) and block exponents `k`
satisfying `SatisfiesGapBounds p₁ p₂ k` together with the prefix upper bounds
`∑_{j ≤ i} k_j ≤ ⌊(i + 1) p₁ / p₂⌋`, setting `ℓ := backwardsEll p₁ p₂ k` gives `ℓ ≤ p₁ - p₂`,
`gapInterval p₁ p₂ k = [ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))`, and for every `c ∈ [0, 1]`,
`seqApport (twoPartyVotes p₁ p₂) c = twoPartySeq p₁ p₂ k` iff
`c ∈ [ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ - p₂))`. -/
theorem twoParty_backwards {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    (hcop : Nat.Coprime p₁ p₂) {k : Fin p₂ → ℕ} (hgap : SatisfiesGapBounds p₁ p₂ k)
    (hpre : ∀ i : Fin p₂, ∑ j ∈ Finset.Iic i, k j ≤ ((i.1 + 1) * p₁) / p₂) :
    let ℓ := backwardsEll p₁ p₂ k
    ℓ ≤ p₁ - p₂ ∧
      gapInterval p₁ p₂ k =
        Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) ∧
      ∀ c ∈ Set.Icc (0 : ℝ) 1,
        (seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = twoPartySeq p₁ p₂ k ↔
          c ∈ Set.Ico ((ℓ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂))) := by
  obtain ⟨c₀, hc₀, hseq₀⟩ := (exists_cutPoint_twoPartySeq_iff hp₂ hp hcop k).mpr ⟨hgap, hpre⟩
  obtain ⟨hℓ₀_le, _, _, hc₀_mem⟩ := cutPoint_index_spec hp hc₀
  set ℓ₀ : ℕ := if c₀ = 1 then p₁ - p₂ else ⌊c₀ * ((p₁ : ℝ) - p₂)⌋.toNat
  have hseq_ell := seqApport_twoParty_eq_twoPartyEllBlock hp₂ hp hℓ₀_le hc₀_mem
  have hk_eq : k = twoPartyEllBlock p₁ p₂ ℓ₀ :=
    twoPartySeq_injective (sum_le_of_satisfiesGapBounds hp₂ hp hcop hgap)
      (sum_twoPartyEllBlock_le hp₂ hp hℓ₀_le) (hseq₀.symm.trans hseq_ell)
  have hback : backwardsEll p₁ p₂ k = ℓ₀ :=
    hk_eq ▸ backwardsEll_twoPartyEllBlock hp₂ hp hcop hℓ₀_le
  dsimp only
  rw [hback]
  have hgap_eq : gapInterval p₁ p₂ k =
      Set.Ico ((ℓ₀ : ℝ) / ((p₁ : ℝ) - p₂)) (((ℓ₀ + 1 : ℕ) : ℝ) / ((p₁ : ℝ) - p₂)) :=
    hk_eq ▸ gapInterval_twoPartyEllBlock_eq_Ico hp₂ hp hcop ℓ₀
  refine ⟨hℓ₀_le, hgap_eq, fun c hc ↦ ?_⟩
  rw [seqApport_twoParty_eq_twoPartySeq_iff hp₂ hp hc.1
    (one_le_of_satisfiesGapBounds hp₂ hp hgap)
    (sum_le_of_satisfiesGapBounds hp₂ hp hcop hgap), hgap_eq]

/-! ### Source Discrepancy Counterexamples for Theorem `prop:backwards` -/

/-- **Erratum 1 in Theorem `prop:backwards`**:
The printed right endpoint `(ℓ + 1) / (p₁ + p₂)` makes `[ℓ / (p₁ - p₂), (ℓ + 1) / (p₁ + p₂))`
empty at `p₁ = 16, p₂ = 7, ℓ = 1` (`[1/9, 2/23) = ∅`), whereas `[1/9, 2/9)` is nonempty. -/
theorem backwards_erratum_denom_sixteen_seven :
    Set.Ico ((1 : ℝ) / (16 - 7)) (((1 + 1 : ℕ) : ℝ) / (16 + 7)) = ∅ ∧
      (Set.Ico ((1 : ℝ) / (16 - 7)) (((1 + 1 : ℕ) : ℝ) / (16 - 7))).Nonempty :=
  ⟨Set.Ico_eq_empty (by norm_num), ⟨1 / 9, by rw [Set.mem_Ico]; norm_num⟩⟩

/-- **Erratum 2 in Theorem `prop:backwards`**:
At `p₁ = 16, p₂ = 7` and `k = ![1, 2, 2, 2, 3, 2, 2]` (realized at `c = 0`), `S = {5}`
(`backwardsJumpList 7 2 k = [4]`), so the unguarded expression `p₂ * 1 - (5 - 1) * b` equals
`7 - 8 = -1 < 0`, whereas `backwardsLPrime 7 2 2 k = 0` and `backwardsEll 16 7 k = 0`. -/
theorem backwards_erratum_neg_sixteen_seven :
    let k : Fin 7 → ℕ := ![1, 2, 2, 2, 3, 2, 2]
    seqApport (twoPartyVotes 16 7) 0 = twoPartySeq 16 7 k ∧
      backwardsJumpList 7 2 k = [4] ∧
      ((7 : ℤ) * 1 - (4 : ℤ) * 2) = -1 ∧
      backwardsLPrime 7 2 2 k = 0 ∧
      backwardsEll 16 7 k = 0 := by
  intro k
  have hk_ell : k = twoPartyEllBlock 16 7 0 := by ext i; fin_cases i <;> decide
  have hmem0 : (0 : ℝ) ∈ Set.Ico (((0 : ℕ) : ℝ) / ((16 : ℕ) - (7 : ℕ)))
      (((0 + 1 : ℕ) : ℝ) / ((16 : ℕ) - (7 : ℕ))) := by rw [Set.mem_Ico]; norm_num
  have hseq0 := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 16) (p₂ := 7) (ℓ := 0) (c := 0)
    (by decide) (by decide) (by decide) hmem0
  have hS : backwardsJumpList 7 2 k = [4] := by rw [backwardsJumpList_def]; decide
  have hLP : backwardsLPrime 7 2 2 k = 0 := by
    rw [backwardsLPrime_eq_aux, hS, backwardsLPrimeAux_def]; decide
  refine ⟨by simpa [hk_ell] using hseq0, hS, by norm_num, hLP, ?_⟩
  rw [backwardsEll_of_pos (by decide : 0 < 7)]
  change (k 0 - 1) * 7 + backwardsLPrime 7 2 2 k = 0
  rw [hLP]; decide

/-- **Erratum 3 in Theorem `prop:backwards`**:
At `p₁ = 7, p₂ = 3` and `k = ![1, 2, 2]` (realized at `c = 0`), no index `2 ≤ i ≤ 3` has
`k_i = 3`, so `S = ∅` (`backwardsJumpList 3 2 k = []`), while `backwardsLPrime 3 1 2 k = 0` and
`backwardsEll 7 3 k = 0`. -/
theorem backwards_erratum_empty_seven_three :
    let k : Fin 3 → ℕ := ![1, 2, 2]
    seqApport (twoPartyVotes 7 3) 0 = twoPartySeq 7 3 k ∧
      backwardsJumpList 3 2 k = [] ∧
      backwardsLPrime 3 1 2 k = 0 ∧
      backwardsEll 7 3 k = 0 := by
  intro k
  have hk_ell : k = twoPartyEllBlock 7 3 0 := by ext i; fin_cases i <;> decide
  have hmem0 : (0 : ℝ) ∈ Set.Ico (((0 : ℕ) : ℝ) / ((7 : ℕ) - (3 : ℕ)))
      (((0 + 1 : ℕ) : ℝ) / ((7 : ℕ) - (3 : ℕ))) := by rw [Set.mem_Ico]; norm_num
  have hseq0 := seqApport_twoParty_eq_twoPartyEllBlock (p₁ := 7) (p₂ := 3) (ℓ := 0) (c := 0)
    (by decide) (by decide) (by decide) hmem0
  have hS : backwardsJumpList 3 2 k = [] := by rw [backwardsJumpList_def]; decide
  have hLP : backwardsLPrime 3 1 2 k = 0 := by
    rw [backwardsLPrime_eq_aux, hS, backwardsLPrimeAux_def]; decide
  refine ⟨by simpa [hk_ell] using hseq0, hS, hLP, ?_⟩
  rw [backwardsEll_of_pos (by decide : 0 < 3)]
  change (k 0 - 1) * 3 + backwardsLPrime 3 1 2 k = 0
  rw [hLP]; decide

/-! ### General (Non-Coprime) Two-Party Votes via `Nat.gcd` -/

/-- Dividing integer votes `(p₁, p₂)` with `0 < p₁` by `d = Nat.gcd p₁ p₂`
leaves the sequential apportionment unchanged for every `0 ≤ c`. -/
theorem seqApport_twoParty_div_gcd {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) {c : ℝ} (hc : 0 ≤ c) :
    let d := Nat.gcd p₁ p₂
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c =
      seqApport (twoPartyVotes ((p₁ / d : ℕ) : ℝ) (p₂ / d : ℕ)) c := by
  intro d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left p₂ hp₁
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hscale : (fun i : Fin 2 ↦ (d : ℝ) * twoPartyVotes ((p₁ / d : ℕ) : ℝ) (p₂ / d : ℕ) i) =
      twoPartyVotes (p₁ : ℝ) p₂ := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, twoPartyVotes_zero]
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁ p₂)
    · simp only [Fin.mk_one, Fin.isValue, twoPartyVotes_one]
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁ p₂)
  rw [← hscale, seqApport_smul _ hc hdR]

/-- Cut-point equivalence relation on `[0, 1]` for arbitrary positive integer votes
`0 < p₂ < p₁` (not necessarily coprime), using `m = (p₁ - p₂) / Nat.gcd p₁ p₂`. -/
theorem seqApport_twoParty_eq_iff_general {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ < p₁)
    {c c' : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hc' : c' ∈ Set.Icc (0 : ℝ) 1) :
    let m := (p₁ - p₂) / Nat.gcd p₁ p₂
    seqApport (twoPartyVotes (p₁ : ℝ) p₂) c = seqApport (twoPartyVotes (p₁ : ℝ) p₂) c' ↔
      (c = 1 ∧ c' = 1) ∨
        (c < 1 ∧ c' < 1 ∧ ⌊c * (m : ℝ)⌋ = ⌊c' * (m : ℝ)⌋) := by
  intro m
  set d := Nat.gcd p₁ p₂
  have hp₁ : 0 < p₁ := lt_trans hp₂ hp
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left p₂ hp₁
  have hcop : Nat.Coprime (p₁ / d) (p₂ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hd1 : d * (p₁ / d) = p₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁ p₂)
  have hd2 : d * (p₂ / d) = p₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁ p₂)
  have hp₂_div : 0 < p₂ / d :=
    Nat.pos_of_ne_zero fun hz ↦ by rw [hz, mul_zero] at hd2; omega
  have hp_div : p₂ / d < p₁ / d := by
    by_contra hle
    have := Nat.mul_le_mul_left d (not_lt.mp hle); omega
  have hsub_div : p₁ / d - p₂ / d = m := by
    dsimp [m]
    rw [show p₁ - p₂ = d * (p₁ / d - p₂ / d) by rw [Nat.mul_sub_left_distrib, hd1, hd2],
      Nat.mul_div_right _ hd_pos]
  rw [seqApport_twoParty_div_gcd hp₁ hc.1, seqApport_twoParty_div_gcd hp₁ hc'.1,
    seqApport_twoParty_eq_iff hp₂_div hp_div hcop hc hc']
  have hmR : ((p₁ / d : ℕ) : ℝ) - ((p₂ / d : ℕ) : ℝ) = (m : ℝ) := by
    rw [← Nat.cast_sub hp_div.le, hsub_div]
  rw [hmR]

/-- **General two-party sequence count**:
For any integer votes `0 < p₂ ≤ p₁`, the number of distinct stationary apportionment sequences
over `c ∈ [0, 1]` is `(p₁ - p₂) / Nat.gcd p₁ p₂ + 1`. -/
theorem ncard_twoParty_seqApport_general {p₁ p₂ : ℕ} (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁) :
    Set.ncard ((fun c : ℝ ↦ seqApport (twoPartyVotes (p₁ : ℝ) p₂) c) '' Set.Icc 0 1) =
      (p₁ - p₂) / Nat.gcd p₁ p₂ + 1 := by
  set d := Nat.gcd p₁ p₂
  have hp₁ : 0 < p₁ := lt_of_lt_of_le hp₂ hp
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left p₂ hp₁
  have hcop : Nat.Coprime (p₁ / d) (p₂ / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hd2 : d * (p₂ / d) = p₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁ p₂)
  have hp₂_div : 0 < p₂ / d :=
    Nat.pos_of_ne_zero fun hz ↦ by rw [hz, mul_zero] at hd2; omega
  have hp_div : p₂ / d ≤ p₁ / d := Nat.div_le_div_right hp
  have himg_eq : ((fun c : ℝ ↦ seqApport (twoPartyVotes (p₁ : ℝ) p₂) c) '' Set.Icc 0 1) =
      ((fun c : ℝ ↦ seqApport (twoPartyVotes ((p₁ / d : ℕ) : ℝ) (p₂ / d : ℕ)) c) ''
        Set.Icc 0 1) :=
    Set.image_congr fun c hc ↦ seqApport_twoParty_div_gcd hp₁ hc.1
  have hsub_div : p₁ / d - p₂ / d = (p₁ - p₂) / d := by
    have hd1 : d * (p₁ / d) = p₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁ p₂)
    rw [show p₁ - p₂ = d * (p₁ / d - p₂ / d) by rw [Nat.mul_sub_left_distrib, hd1, hd2],
      Nat.mul_div_right _ hd_pos]
  rw [himg_eq, ncard_twoParty_seqApport hp₂_div hp_div hcop, hsub_div]

-- Suppress false-positive `defsWithUnderscore` triggered by the `arxiv_2512_20686` namespace.
attribute [nolint defsWithUnderscore]
  twoPartyEllBlock backwardsJumpList backwardsLPrime backwardsEll

end Papers.arxiv_2512_20686
