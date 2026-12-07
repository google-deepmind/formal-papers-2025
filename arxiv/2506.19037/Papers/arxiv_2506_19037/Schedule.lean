module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Haim Permuter, Eliya
   Nachmani, "Plan for Speed: Dilated Scheduling for Masked Diffusion Language Models",
   arXiv:2506.19037 (v5), https://arxiv.org/abs/2506.19037v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dilated Unmasking Schedule and Hybrid Spacing Post-Filter

Formalizes the Dilated Unmasking Scheduler (DUS), its clamped generalization, NFE speedup
formulas, and the hybrid dilated-spacing post-filter from `arXiv:2506.19037v5`.

## Main declarations

- Schedules & parameters: `dusRoundsReal`, `dusStepSize`, `dusStepSizeClamped`,
  `dusUnmaskedBy`, `dusBatchBy`, `dusBatch`, `dusUnmasked`, `dusBatchClamped`,
  `dusUnmaskedClamped`, `dusMergedBatch`.
- Partition, coverage & spacing: `dusBatchBy_subset_Icc`, `dusUnmaskedBy_subset_Icc`,
  `dusUnmaskedBy_mono`, `pairwiseDisjoint_dusBatchBy`, `biUnion_dusBatchBy_eq_dusUnmaskedBy`,
  `dusUnmaskedBy_eq_Icc_of_step_eq_one`, `dusBatchBy_pairwise_spacing`,
  `dusBatchBy_sep_unmasked`, `dusBatchBy_sep_past_of_two_le`,
  `pairwiseDisjoint_dusMergedBatch`, `biUnion_dusMergedBatch_eq_dusUnmaskedBy`.
- Power-of-`a` & clamped completeness: `dusRoundsReal_pow_eq`, `dusStepSize_pow_eq`,
  `dusUnmasked_pow_eq_filter`, `dusUnmasked_pow_complete`, `card_dusUnmasked_two_pow`,
  `card_dusBatch_two_pow_one`, `card_dusBatch_two_pow`, `no_merge_two_pow`,
  `dusBatch_pow_sep_unmasked`, `dusBatch_pow_sep_past_of_two_le`,
  `dusBatch_two_pow_sep_unmasked`, `dusBatch_two_pow_sep_past`, `one_le_dusRoundsReal`,
  `dusStepSizeClamped_rounds_eq_one`, `dusUnmaskedClamped_complete`.
- Worked example (`B = 8, a = 2`), NFE (`nBlocks`, `nfePerBlock`, `totalNFE`, `nfeSpeedup`,
  `nfeSpeedup_dus`, `totalNFE_dus`), and hybrid post-filter (`hybridGap`, `hybridPostFilter`,
  and properties).

## Source correspondence

- `sec:dus` (`eq:dus_settings`, `eq:dus_process`), `arXiv:2506.19037v5` lines 416–446.
- `eq:NFE`, `tab:appendix_symbols`, `arXiv:2506.19037v5` lines 519–525, 663–688.
- `sec:hybrid`, `eq:hybrid_gap`, `alg:hybrid_filter`, `arXiv:2506.19037v5` lines 594–600,
  785–802.

## Formalization Notes

- In `eq:dus_settings`, when `B ≥ 2` is not a power of `a > 1`, `s_R = ⌊B / a ^ R⌋ = 0` leaves
  positions masked (`dusStepSizeClamped` repairs coverage); when `B = 1`, `R = 0`.
- In `tab:appendix_symbols`, `NFE / NFE_block = B / k` conflates `NFE_block` with `k`;
  algebraically `G / NFE = k = B / NFE_block` while `NFE / NFE_block = G / B = n_blocks`.
-/

public section

namespace Papers.arxiv_2506_19037

/-! ### DUS Parameters and Unmasking Schedules -/

/-- Number of DUS denoising rounds `⌈log_a B⌉` for block size `B` and base `a`. -/
noncomputable def dusRoundsReal (a : ℝ) (B : ℕ) : ℕ := Nat.ceil (Real.log B / Real.log a)

theorem dusRoundsReal_def (a : ℝ) (B : ℕ) :
    dusRoundsReal a B = Nat.ceil (Real.log B / Real.log a) := by rfl

/-- Express `dusRoundsReal a B` in terms of `Real.logb a B`. -/
theorem dusRoundsReal_eq_logb (a : ℝ) (B : ℕ) :
    dusRoundsReal a B = Nat.ceil (Real.logb a B) := by rfl

/-- Unclamped DUS step size `⌊B / a ^ t⌋` at iteration `t`. -/
noncomputable def dusStepSize (B : ℕ) (a : ℝ) (t : ℕ) : ℕ := Nat.floor ((B : ℝ) / a ^ t)

theorem dusStepSize_def (B : ℕ) (a : ℝ) (t : ℕ) :
    dusStepSize B a t = Nat.floor ((B : ℝ) / a ^ t) := by rfl

/-- Clamped DUS step size `max 1 ⌊B / a ^ t⌋` at iteration `t`, ensuring positive stride. -/
noncomputable def dusStepSizeClamped (B : ℕ) (a : ℝ) (t : ℕ) : ℕ :=
  max 1 (Nat.floor ((B : ℝ) / a ^ t))

theorem dusStepSizeClamped_def (B : ℕ) (a : ℝ) (t : ℕ) :
    dusStepSizeClamped B a t = max 1 (dusStepSize B a t) := by rfl

/-- Clamped step sizes are always at least `1`. -/
theorem one_le_dusStepSizeClamped (B : ℕ) (a : ℝ) (t : ℕ) :
    1 ≤ dusStepSizeClamped B a t := le_max_left 1 _

/-- Cumulative unmasked positions in `{1, ..., B}` after `t` rounds under schedule `s`. -/
def dusUnmaskedBy (B : ℕ) (s : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 =>
    dusUnmaskedBy B s t ∪
      (Finset.Icc 1 B \ dusUnmaskedBy B s t).filter (fun k ↦ (k - 1) % s (t + 1) = 0)

@[simp] theorem dusUnmaskedBy_zero (B : ℕ) (s : ℕ → ℕ) : dusUnmaskedBy B s 0 = ∅ := by rfl

/-- Batch of positions in `{1, ..., B}` newly unmasked at round `t` under schedule `s`. -/
def dusBatchBy (B : ℕ) (s : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  match t with
  | 0 => ∅
  | t' + 1 => (Finset.Icc 1 B \ dusUnmaskedBy B s t').filter (fun k ↦ (k - 1) % s (t' + 1) = 0)

@[simp] theorem dusBatchBy_zero (B : ℕ) (s : ℕ → ℕ) : dusBatchBy B s 0 = ∅ := by rfl

theorem dusBatchBy_succ (B : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    dusBatchBy B s (t + 1) =
      (Finset.Icc 1 B \ dusUnmaskedBy B s t).filter (fun k ↦ (k - 1) % s (t + 1) = 0) := by rfl

theorem dusBatchBy_def (B : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    dusBatchBy B s t =
      if t = 0 then ∅
      else (Finset.Icc 1 B \ dusUnmaskedBy B s (t - 1)).filter (fun k ↦ (k - 1) % s t = 0) := by
  cases t <;> rfl

theorem dusUnmaskedBy_succ (B : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    dusUnmaskedBy B s (t + 1) = dusUnmaskedBy B s t ∪ dusBatchBy B s (t + 1) := by rfl

/-- Batch unmasked at round `t` by the unclamped DUS schedule. -/
noncomputable def dusBatch (B : ℕ) (a : ℝ) (t : ℕ) : Finset ℕ :=
  dusBatchBy B (dusStepSize B a) t

theorem dusBatch_def (B : ℕ) (a : ℝ) (t : ℕ) :
    dusBatch B a t = dusBatchBy B (dusStepSize B a) t := by rfl

/-- Cumulative unmasked positions after `t` rounds of the unclamped DUS schedule. -/
noncomputable def dusUnmasked (B : ℕ) (a : ℝ) (t : ℕ) : Finset ℕ :=
  dusUnmaskedBy B (dusStepSize B a) t

theorem dusUnmasked_def (B : ℕ) (a : ℝ) (t : ℕ) :
    dusUnmasked B a t = dusUnmaskedBy B (dusStepSize B a) t := by rfl

/-- Batch unmasked at round `t` by the clamped DUS schedule. -/
noncomputable def dusBatchClamped (B : ℕ) (a : ℝ) (t : ℕ) : Finset ℕ :=
  dusBatchBy B (dusStepSizeClamped B a) t

theorem dusBatchClamped_def (B : ℕ) (a : ℝ) (t : ℕ) :
    dusBatchClamped B a t = dusBatchBy B (dusStepSizeClamped B a) t := by rfl

/-- Cumulative unmasked positions after `t` rounds of the clamped DUS schedule. -/
noncomputable def dusUnmaskedClamped (B : ℕ) (a : ℝ) (t : ℕ) : Finset ℕ :=
  dusUnmaskedBy B (dusStepSizeClamped B a) t

theorem dusUnmaskedClamped_def (B : ℕ) (a : ℝ) (t : ℕ) :
    dusUnmaskedClamped B a t = dusUnmaskedBy B (dusStepSizeClamped B a) t := by rfl

/-- Last-step merge rule: for `2 ≤ R`, merges round `R` into `R - 1` when strictly smaller. -/
def dusMergedBatch (B : ℕ) (s : ℕ → ℕ) (R t : ℕ) : Finset ℕ :=
  if 2 ≤ R ∧ (dusBatchBy B s R).card < (dusBatchBy B s (R - 1)).card then
    if t = R - 1 then dusBatchBy B s (R - 1) ∪ dusBatchBy B s R
    else if t = R then ∅ else dusBatchBy B s t
  else dusBatchBy B s t

theorem dusMergedBatch_def (B : ℕ) (s : ℕ → ℕ) (R t : ℕ) :
    dusMergedBatch B s R t =
      if 2 ≤ R ∧ (dusBatchBy B s R).card < (dusBatchBy B s (R - 1)).card then
        if t = R - 1 then dusBatchBy B s (R - 1) ∪ dusBatchBy B s R
        else if t = R then ∅ else dusBatchBy B s t
      else dusBatchBy B s t := by rfl

/-! ### General Properties of `dusBatchBy`, `dusUnmaskedBy`, and `dusMergedBatch` -/

/-- Every batch produced by `dusBatchBy` is contained in `{1, ..., B}`. -/
theorem dusBatchBy_subset_Icc (B : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    dusBatchBy B s t ⊆ Finset.Icc 1 B := by
  cases t with
  | zero => exact Finset.empty_subset _
  | succ t' => rw [dusBatchBy_succ]; exact (Finset.filter_subset _ _).trans Finset.sdiff_subset

/-- Every cumulative unmasked set `dusUnmaskedBy` is contained in `{1, ..., B}`. -/
theorem dusUnmaskedBy_subset_Icc (B : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    dusUnmaskedBy B s t ⊆ Finset.Icc 1 B := by
  induction t with
  | zero => exact Finset.empty_subset _
  | succ t ih => rw [dusUnmaskedBy_succ]; exact Finset.union_subset ih (dusBatchBy_subset_Icc _ _ _)

/-- The cumulative unmasked set is monotone in the round index. -/
theorem dusUnmaskedBy_mono {B : ℕ} {s : ℕ → ℕ} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    dusUnmaskedBy B s t₁ ⊆ dusUnmaskedBy B s t₂ :=
  monotone_nat_of_le_succ (fun t ↦ by rw [dusUnmaskedBy_succ]; exact Finset.subset_union_left) h

/-- Each round's batch is contained in the cumulative unmasked set at that round. -/
theorem dusBatchBy_subset_dusUnmaskedBy (B : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    dusBatchBy B s t ⊆ dusUnmaskedBy B s t := by
  cases t with
  | zero => exact Finset.empty_subset _
  | succ t' => rw [dusUnmaskedBy_succ]; exact Finset.subset_union_right

/-- Any batch at round `t₂ > t₁` is disjoint from the cumulative unmasked set at `t₁`. -/
theorem disjoint_dusBatchBy_dusUnmaskedBy {B : ℕ} {s : ℕ → ℕ} {t₁ t₂ : ℕ} (h : t₁ < t₂) :
    Disjoint (dusBatchBy B s t₂) (dusUnmaskedBy B s t₁) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₂ ≠ 0)
  rw [Finset.disjoint_left]
  intro k hk hmem
  rw [dusBatchBy_succ, Finset.mem_filter, Finset.mem_sdiff] at hk
  exact hk.1.2 (dusUnmaskedBy_mono (Nat.lt_succ_iff.mp h) hmem)

/-- Batches from distinct rounds are pairwise disjoint across all round indices. -/
theorem pairwiseDisjoint_dusBatchBy (B : ℕ) (s : ℕ → ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dusBatchBy B s) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (disjoint_dusBatchBy_dusUnmaskedBy h).symm.mono_left
      (dusBatchBy_subset_dusUnmaskedBy _ _ _)
  · exact (disjoint_dusBatchBy_dusUnmaskedBy h).mono_right
      (dusBatchBy_subset_dusUnmaskedBy _ _ _)

/-- The cumulative unmasked set after `t` rounds equals the union of batches `1, ..., t`. -/
theorem biUnion_dusBatchBy_eq_dusUnmaskedBy (B : ℕ) (s : ℕ → ℕ) (t : ℕ) :
    (Finset.Icc 1 t).biUnion (dusBatchBy B s) = dusUnmaskedBy B s t := by
  induction t with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := by ext k; simp
    rw [hIcc, Finset.biUnion_empty, dusUnmaskedBy_zero]
  | succ t ih =>
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.biUnion_insert, ih, dusUnmaskedBy_succ, Finset.union_comm]

/-- If round `t₀` (`1 ≤ t₀ ≤ R`) has step size `1`, then round `R` unmasks all of `{1, ..., B}`. -/
theorem dusUnmaskedBy_eq_Icc_of_step_eq_one {B : ℕ} {s : ℕ → ℕ} {t₀ R : ℕ}
    (ht₀ : 1 ≤ t₀) (htR : t₀ ≤ R) (hs : s t₀ = 1) :
    dusUnmaskedBy B s R = Finset.Icc 1 B := by
  apply Finset.Subset.antisymm (dusUnmaskedBy_subset_Icc B s R)
  refine Finset.Subset.trans ?_ (dusUnmaskedBy_mono htR)
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
  intro k hk
  by_cases hprev : k ∈ dusUnmaskedBy B s t'
  · rw [dusUnmaskedBy_succ]; exact Finset.mem_union_left _ hprev
  · rw [dusUnmaskedBy_succ, dusBatchBy_succ]
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hk, hprev⟩, by simp [hs, Nat.mod_one]⟩)

private theorem mod_dvd_natAbs_le {d x y : ℕ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hx : (x - 1) % d = 0) (hy : (y - 1) % d = 0) (hne : x ≠ y) :
    d ≤ Int.natAbs ((x : ℤ) - y) := by
  have hdx : d ∣ x - 1 := Nat.dvd_of_mod_eq_zero hx
  have hdy : d ∣ y - 1 := Nat.dvd_of_mod_eq_zero hy
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdvd : d ∣ y - x := (by omega : (y - 1) - (x - 1) = y - x) ▸ Nat.dvd_sub hdy hdx
    have : d ≤ y - x := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hdvd : d ∣ x - y := (by omega : (x - 1) - (y - 1) = x - y) ▸ Nat.dvd_sub hdx hdy
    have : d ≤ x - y := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Distinct elements unmasked in round `t ≥ 1` are separated by at least `s t`. -/
theorem dusBatchBy_pairwise_spacing {B : ℕ} {s : ℕ → ℕ} {t : ℕ} (ht : 1 ≤ t) {x y : ℕ}
    (hx : x ∈ dusBatchBy B s t) (hy : y ∈ dusBatchBy B s t) (hxy : x ≠ y) :
    s t ≤ Int.natAbs ((x : ℤ) - y) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [dusBatchBy_succ, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hx hy
  exact mod_dvd_natAbs_le hx.1.1.1 hy.1.1.1 hx.2 hy.2 hxy

/-- For any block size `B`, schedule `s`, and round `1 ≤ t` such that `s t` divides `s r` for all
earlier rounds `1 ≤ r < t`, every element of `dusBatchBy B s t` is separated from every element of
`dusUnmaskedBy B s (t - 1)` by at least `s t`. -/
theorem dusBatchBy_sep_unmasked {B : ℕ} {s : ℕ → ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hdvd : ∀ r, 1 ≤ r → r < t → s t ∣ s r) {x u : ℕ}
    (hx : x ∈ dusBatchBy B s t) (hu : u ∈ dusUnmaskedBy B s (t - 1)) :
    s t ≤ Int.natAbs ((x : ℤ) - u) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hdvd hx hu ⊢
  have hdisj : Disjoint (dusBatchBy B s (t' + 1)) (dusUnmaskedBy B s t') :=
    disjoint_dusBatchBy_dusUnmaskedBy (Nat.lt_succ_self t')
  have hne : x ≠ u := fun hxu ↦ (Finset.disjoint_left.mp hdisj) hx (hxu ▸ hu)
  rw [← biUnion_dusBatchBy_eq_dusUnmaskedBy] at hu
  obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp hu
  have hr_icc := Finset.mem_Icc.mp hr
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [dusBatchBy_succ, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hx hur
  have hu_mod : (u - 1) % s (t' + 1) = 0 :=
    Nat.mod_eq_zero_of_dvd ((hdvd (r' + 1) hr_icc.1 (by omega)).trans
      (Nat.dvd_of_mod_eq_zero hur.2))
  exact mod_dvd_natAbs_le hx.1.1.1 hur.1.1.1 hx.2 hu_mod hne

/-- For `1 ≤ B`, any schedule `s`, and round `2 ≤ t`, every element of `dusBatchBy B s t` is
separated from any past index `p < 1` by at least `s t` (since position `1` is unmasked in round
`1`). -/
theorem dusBatchBy_sep_past_of_two_le {B : ℕ} {s : ℕ → ℕ} {t : ℕ} (hB : 1 ≤ B)
    (ht : 2 ≤ t) {x : ℕ} (hx : x ∈ dusBatchBy B s t) {p : ℤ} (hp : p < 1) :
    s t ≤ Int.natAbs ((x : ℤ) - p) := by
  have h1mem : 1 ∈ dusBatchBy B s 1 := by
    rw [dusBatchBy_succ, dusUnmaskedBy_zero, Finset.sdiff_empty, Finset.mem_filter,
      Finset.mem_Icc]
    exact ⟨⟨le_rfl, hB⟩, by simp⟩
  have h1unm : 1 ∈ dusUnmaskedBy B s (t - 1) :=
    dusUnmaskedBy_mono (by omega : 1 ≤ t - 1) (dusBatchBy_subset_dusUnmaskedBy B s 1 h1mem)
  have hdisj : Disjoint (dusBatchBy B s t) (dusUnmaskedBy B s (t - 1)) :=
    disjoint_dusBatchBy_dusUnmaskedBy (by omega : t - 1 < t)
  have hxne1 : x ≠ 1 := fun hxeq ↦ (Finset.disjoint_left.mp hdisj) hx (hxeq ▸ h1unm)
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [Nat.succ_eq_add_one] at hx ⊢
  rw [dusBatchBy_succ, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc] at hx
  have hle : s (t' + 1) ≤ x - 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hx.2)
  omega

/-- Every batch of `dusMergedBatch` is contained in `{1, ..., B}`. -/
theorem dusMergedBatch_subset_Icc (B : ℕ) (s : ℕ → ℕ) (R t : ℕ) :
    dusMergedBatch B s R t ⊆ Finset.Icc 1 B := by
  rw [dusMergedBatch_def]
  split_ifs
  · exact Finset.union_subset (dusBatchBy_subset_Icc _ _ _) (dusBatchBy_subset_Icc _ _ _)
  · exact Finset.empty_subset _
  · exact dusBatchBy_subset_Icc _ _ _
  · exact dusBatchBy_subset_Icc _ _ _

/-- Merged batches from distinct round indices remain pairwise disjoint. -/
theorem pairwiseDisjoint_dusMergedBatch (B : ℕ) (s : ℕ → ℕ) (R : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dusMergedBatch B s R) := by
  intro i _ j _ hij
  change Disjoint (dusMergedBatch B s R i) (dusMergedBatch B s R j)
  have hdisj := pairwiseDisjoint_dusBatchBy B s
  rw [dusMergedBatch_def, dusMergedBatch_def]
  by_cases hm : 2 ≤ R ∧ (dusBatchBy B s R).card < (dusBatchBy B s (R - 1)).card
  · simp only [hm, and_self, ↓reduceIte]
    split_ifs with hi1 hj1 hj2 hj1' hj2'
    · exfalso; exact hij (by omega)
    · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_union_left.mpr
        ⟨hdisj (Set.mem_univ _) (Set.mem_univ _) (by omega),
          hdisj (Set.mem_univ _) (Set.mem_univ _) (by omega)⟩
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_union_right.mpr
        ⟨hdisj (Set.mem_univ _) (Set.mem_univ _) (by omega),
          hdisj (Set.mem_univ _) (Set.mem_univ _) (by omega)⟩
    · exact Finset.disjoint_empty_right _
    · exact hdisj (Set.mem_univ _) (Set.mem_univ _) hij
  · simp only [hm, ↓reduceIte]
    exact hdisj (Set.mem_univ _) (Set.mem_univ _) hij

/-- Merging round `R` into `R - 1` preserves the cumulative unmasked union over `1, ..., R`. -/
theorem biUnion_dusMergedBatch_eq_dusUnmaskedBy (B : ℕ) (s : ℕ → ℕ) (R : ℕ) :
    (Finset.Icc 1 R).biUnion (dusMergedBatch B s R) = dusUnmaskedBy B s R := by
  rw [← biUnion_dusBatchBy_eq_dusUnmaskedBy]
  by_cases hm : 2 ≤ R ∧ (dusBatchBy B s R).card < (dusBatchBy B s (R - 1)).card
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, dusMergedBatch_def, hm, and_self, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, htR⟩, hx⟩
      split_ifs at hx
      · rcases Finset.mem_union.mp hx with h1 | h2
        · exact ⟨R - 1, ⟨by omega, by omega⟩, h1⟩
        · exact ⟨R, ⟨by omega, le_rfl⟩, h2⟩
      · exact False.elim (Finset.notMem_empty x hx)
      · exact ⟨t, ⟨ht1, htR⟩, hx⟩
    · rintro ⟨t, ⟨ht1, htR⟩, hx⟩
      by_cases hR : t = R
      · exact ⟨R - 1, ⟨by omega, by omega⟩, by simp [Finset.mem_union_right _ (hR ▸ hx)]⟩
      · by_cases hp : t = R - 1
        · exact ⟨R - 1, ⟨by omega, by omega⟩, by simp [Finset.mem_union_left _ (hp ▸ hx)]⟩
        · exact ⟨t, ⟨ht1, htR⟩, by simp [hp, hR, hx]⟩
  · exact Finset.biUnion_congr rfl fun t _ ↦ by simp [dusMergedBatch_def, hm]

/-! ### Power-of-`a` and Binary-Power Schedule Properties -/

/-- When `B = a ^ R` with `2 ≤ a`, the DUS round formula evaluates to `R`. -/
theorem dusRoundsReal_pow_eq {a : ℕ} (ha : 2 ≤ a) (R : ℕ) :
    dusRoundsReal (a : ℝ) (a ^ R) = R := by
  rw [dusRoundsReal_def]
  have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hcast : ((a ^ R : ℕ) : ℝ) = (a : ℝ) ^ R := by push_cast; rfl
  rw [hcast, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos ha1).ne', Nat.ceil_natCast]

/-- When `B = a ^ R` with `2 ≤ a` and `t ≤ R`, the DUS step size equals `a ^ (R - t)`. -/
theorem dusStepSize_pow_eq {a R t : ℕ} (ha : 2 ≤ a) (ht : t ≤ R) :
    dusStepSize (a ^ R) (a : ℝ) t = a ^ (R - t) := by
  rw [dusStepSize_def]
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hcast : ((a ^ R : ℕ) : ℝ) = (a : ℝ) ^ (R - t) * (a : ℝ) ^ t := by
    exact_mod_cast (show a ^ R = a ^ (R - t) * a ^ t by rw [← pow_add, Nat.sub_add_cancel ht])
  rw [hcast, mul_div_cancel_right₀ _ (pow_ne_zero t ha0)]
  exact_mod_cast Nat.floor_natCast (a ^ (R - t))

/-- Every step size in rounds `t ≤ R` for `B = a ^ R` (`2 ≤ a`) is at least `1`. -/
theorem one_le_dusStepSize_pow {a R t : ℕ} (ha : 2 ≤ a) (ht : t ≤ R) :
    1 ≤ dusStepSize (a ^ R) (a : ℝ) t := by
  rw [dusStepSize_pow_eq ha ht]; exact Nat.one_le_pow _ _ (by omega)

/-- For `B = a ^ R` (`2 ≤ a`) and `1 ≤ t ≤ R`, the cumulative unmasked set at round `t` is
`{k ∈ {1, ..., a ^ R} | (k - 1) % a ^ (R - t) = 0}`. -/
theorem dusUnmasked_pow_eq_filter {a R t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) (htR : t ≤ R) :
    dusUnmasked (a ^ R) (a : ℝ) t =
      (Finset.Icc 1 (a ^ R)).filter (fun k ↦ (k - 1) % a ^ (R - t) = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  induction m with
  | zero =>
    rw [dusUnmasked_def, dusUnmaskedBy_succ, dusUnmaskedBy_zero, Finset.empty_union,
      dusBatchBy_succ, dusUnmaskedBy_zero, Finset.sdiff_empty, dusStepSize_pow_eq ha htR]
  | succ m ih =>
    rw [dusUnmasked_def, dusUnmaskedBy_succ, ← dusUnmasked_def, ih (by omega) (by omega),
      dusBatchBy_succ, ← dusUnmasked_def, ih (by omega) (by omega), dusStepSize_pow_eq ha htR]
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro (⟨hk, hmod⟩ | ⟨⟨hk, _⟩, hmod⟩)
      · exact ⟨hk, Nat.mod_eq_zero_of_dvd
          ((Nat.pow_dvd_pow a (by omega)).trans (Nat.dvd_of_mod_eq_zero hmod))⟩
      · exact ⟨hk, hmod⟩
    · rintro ⟨hk, hmod⟩
      by_cases hprev : (k - 1) % a ^ (R - (m + 1)) = 0
      · exact Or.inl ⟨hk, hprev⟩
      · exact Or.inr ⟨⟨hk, fun hmem ↦ hprev hmem.2⟩, hmod⟩

/-- For `B = a ^ R` (`2 ≤ a`, `1 ≤ R`), `R` rounds unmask the full block `{1, ..., a ^ R}`. -/
theorem dusUnmasked_pow_complete {a R : ℕ} (ha : 2 ≤ a) (hR : 1 ≤ R) :
    dusUnmasked (a ^ R) (a : ℝ) R = Finset.Icc 1 (a ^ R) := by
  rw [dusUnmasked_pow_eq_filter ha hR le_rfl, Nat.sub_self, pow_zero]
  ext k; simp [Nat.mod_one]

/-- For `B = a ^ R` (`2 ≤ a`) and `1 ≤ t ≤ R`, `dusUnmasked (a ^ R) a t` has cardinality `a ^ t`. -/
theorem card_dusUnmasked_pow {a R t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) (htR : t ≤ R) :
    (dusUnmasked (a ^ R) (a : ℝ) t).card = a ^ t := by
  rw [dusUnmasked_pow_eq_filter ha ht htR]
  let d : ℕ := a ^ (R - t)
  have hd : 0 < d := Nat.pow_pos (by omega)
  have hmul : a ^ t * d = a ^ R := by dsimp [d]; rw [← pow_add, Nat.add_sub_cancel' htR]
  have himg : (Finset.Icc 1 (a ^ R)).filter (fun k ↦ (k - 1) % d = 0) =
      (Finset.range (a ^ t)).image (fun q ↦ q * d + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hk1, hkR⟩, hmod⟩
      have hqmul : (k - 1) / d * d = k - 1 := by
        rw [mul_comm]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hlt : (k - 1) / d * d < a ^ t * d := by rw [hqmul, hmul]; omega
      exact ⟨(k - 1) / d, Nat.lt_of_mul_lt_mul_right hlt, by omega⟩
    · rintro ⟨q, hq, rfl⟩
      have hq1 : (q + 1) * d ≤ a ^ t * d := Nat.mul_le_mul_right d hq
      rw [hmul, Nat.add_mul, one_mul] at hq1
      exact ⟨⟨by omega, by omega⟩, by simp⟩
  rw [himg, Finset.card_image_of_injective, Finset.card_range]
  exact fun q₁ q₂ hq ↦ Nat.eq_of_mul_eq_mul_right hd (Nat.succ.inj hq)

/-- In the binary-power case `B = 2 ^ R`, `dusUnmasked (2 ^ R) 2 t` (`1 ≤ t ≤ R`) has cardinality
`2 ^ t`. -/
theorem card_dusUnmasked_two_pow {R t : ℕ} (ht : 1 ≤ t) (htR : t ≤ R) :
    (dusUnmasked (2 ^ R) 2 t).card = 2 ^ t := by
  simpa using card_dusUnmasked_pow (a := 2) (by decide) ht htR

/-- In the binary-power case `B = 2 ^ R` (`1 ≤ R`), the first batch has cardinality `2`. -/
theorem card_dusBatch_two_pow_one {R : ℕ} (hR : 1 ≤ R) :
    (dusBatch (2 ^ R) 2 1).card = 2 := by
  have h1 : dusBatch (2 ^ R) 2 1 = dusUnmasked (2 ^ R) 2 1 := by
    rw [dusBatch_def, dusUnmasked_def, dusUnmaskedBy_succ, dusUnmaskedBy_zero, Finset.empty_union]
  rw [h1, card_dusUnmasked_two_pow le_rfl hR, pow_one]

/-- In the binary-power case `B = 2 ^ R`, batch `t` (`2 ≤ t ≤ R`) has cardinality `2 ^ (t - 1)`. -/
theorem card_dusBatch_two_pow {R t : ℕ} (ht : 2 ≤ t) (htR : t ≤ R) :
    (dusBatch (2 ^ R) 2 t).card = 2 ^ (t - 1) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hdisj : Disjoint (dusUnmasked (2 ^ R) 2 t') (dusBatch (2 ^ R) 2 (t' + 1)) := by
    rw [dusUnmasked_def, dusBatch_def]
    exact (disjoint_dusBatchBy_dusUnmaskedBy (Nat.lt_succ_self t')).symm
  have hunion : dusUnmasked (2 ^ R) 2 (t' + 1) =
      dusUnmasked (2 ^ R) 2 t' ∪ dusBatch (2 ^ R) 2 (t' + 1) := by
    rw [dusUnmasked_def, dusUnmasked_def, dusBatch_def, dusUnmaskedBy_succ]
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_dusUnmasked_two_pow (by omega) htR,
    card_dusUnmasked_two_pow (by omega : 1 ≤ t') (by omega)] at hcard
  have hpow : 2 ^ (t' + 1) = 2 ^ t' + 2 ^ t' := by rw [pow_succ, mul_two]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hcard ⊢
  omega

/-- For `B = 2 ^ R` (`2 ≤ R`), the final batch is at least as large as the penultimate batch. -/
theorem no_merge_two_pow {R : ℕ} (hR : 2 ≤ R) :
    (dusBatch (2 ^ R) 2 (R - 1)).card ≤ (dusBatch (2 ^ R) 2 R).card := by
  rw [card_dusBatch_two_pow hR le_rfl]
  by_cases hR2 : R = 2
  · subst hR2; rw [card_dusBatch_two_pow_one (by decide)]; decide
  · rw [card_dusBatch_two_pow (by omega) (by omega)]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For `B = 2 ^ R` (`2 ≤ R`), `dusMergedBatch` agrees identically with `dusBatch`. -/
theorem dusMergedBatch_two_pow_eq {R : ℕ} (hR : 2 ≤ R) (t : ℕ) :
    dusMergedBatch (2 ^ R) (dusStepSize (2 ^ R) 2) R t = dusBatch (2 ^ R) 2 t := by
  have hnm : ¬ (dusBatch (2 ^ R) 2 R).card < (dusBatch (2 ^ R) 2 (R - 1)).card :=
    Nat.not_lt.mpr (no_merge_two_pow hR)
  rw [dusMergedBatch_def, dusBatch_def]
  simp only [dusBatch_def] at hnm
  simp [hnm]

/-- For `B = a ^ R` (`2 ≤ a`, `1 ≤ t ≤ R`), every element of batch `t` is separated from every
element of `dusUnmasked (a ^ R) (a : ℝ) (t - 1)` by at least `dusStepSize (a ^ R) (a : ℝ) t`. -/
theorem dusBatch_pow_sep_unmasked {a R t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) (htR : t ≤ R)
    {x u : ℕ} (hx : x ∈ dusBatch (a ^ R) (a : ℝ) t)
    (hu : u ∈ dusUnmasked (a ^ R) (a : ℝ) (t - 1)) :
    dusStepSize (a ^ R) (a : ℝ) t ≤ Int.natAbs ((x : ℤ) - u) := by
  rw [dusBatch_def] at hx
  rw [dusUnmasked_def] at hu
  refine dusBatchBy_sep_unmasked ht (fun r hr hrt ↦ ?_) hx hu
  rw [dusStepSize_pow_eq ha htR, dusStepSize_pow_eq ha (by omega)]
  exact Nat.pow_dvd_pow a (by omega)

/-- For `B = a ^ R` (`2 ≤ a`, `2 ≤ t`), every element of batch `t` is separated from any
`p < 1` by at least `dusStepSize (a ^ R) (a : ℝ) t`. -/
theorem dusBatch_pow_sep_past_of_two_le {a R t : ℕ} (ha : 2 ≤ a) (ht : 2 ≤ t)
    {x : ℕ} (hx : x ∈ dusBatch (a ^ R) (a : ℝ) t) {p : ℤ} (hp : p < 1) :
    dusStepSize (a ^ R) (a : ℝ) t ≤ Int.natAbs ((x : ℤ) - p) := by
  rw [dusBatch_def] at hx
  exact dusBatchBy_sep_past_of_two_le (Nat.one_le_pow R a (by omega)) ht hx hp

/-- For `B = 2 ^ R` (`1 ≤ t ≤ R`), every element of batch `t` is separated from every element of
`dusUnmasked (2 ^ R) 2 (t - 1)` by at least `dusStepSize (2 ^ R) 2 t`. -/
theorem dusBatch_two_pow_sep_unmasked {R t : ℕ} (ht : 1 ≤ t) (htR : t ≤ R) {x u : ℕ}
    (hx : x ∈ dusBatch (2 ^ R) 2 t) (hu : u ∈ dusUnmasked (2 ^ R) 2 (t - 1)) :
    dusStepSize (2 ^ R) 2 t ≤ Int.natAbs ((x : ℤ) - u) := by
  simpa using dusBatch_pow_sep_unmasked (a := 2) (by decide) ht htR hx hu

/-- For `B = 2 ^ R` (`1 ≤ t ≤ R`), any `x` in batch `t` (with `x ≠ 1` when `t = 1`) is separated
from any past index `p < 1` by at least `dusStepSize (2 ^ R) 2 t`. -/
theorem dusBatch_two_pow_sep_past {R t : ℕ} (ht : 1 ≤ t) (htR : t ≤ R) {x : ℕ}
    (hx : x ∈ dusBatch (2 ^ R) 2 t) (hx1 : t = 1 → x ≠ 1) {p : ℤ} (hp : p < 1) :
    dusStepSize (2 ^ R) 2 t ≤ Int.natAbs ((x : ℤ) - p) := by
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hxU : x ∈ dusUnmasked (2 ^ R) 2 t := by
    rw [dusUnmasked_def]; rw [dusBatch_def] at hx; exact dusBatchBy_subset_dusUnmaskedBy _ _ t hx
  rw [← h2, dusUnmasked_pow_eq_filter (a := 2) (by decide) ht htR,
    Finset.mem_filter, Finset.mem_Icc] at hxU
  have hxne1 : x ≠ 1 := by
    by_cases ht1 : t = 1
    · exact hx1 ht1
    · have h1mem : 1 ∈ dusUnmasked (2 ^ R) 2 (t - 1) := by
        rw [← h2, dusUnmasked_pow_eq_filter (a := 2) (by decide) (by omega) (by omega),
          Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, Nat.one_le_pow _ _ (by decide)⟩, by simp⟩
      have hdisj : Disjoint (dusBatch (2 ^ R) 2 t) (dusUnmasked (2 ^ R) 2 (t - 1)) := by
        rw [dusBatch_def, dusUnmasked_def]; exact disjoint_dusBatchBy_dusUnmaskedBy (by omega)
      exact fun hxeq ↦ (Finset.disjoint_left.mp hdisj) hx (hxeq ▸ h1mem)
  have hle : 2 ^ (R - t) ≤ x - 1 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hxU.2)
  have hstep : dusStepSize (2 ^ R) 2 t = 2 ^ (R - t) := by
    simpa using dusStepSize_pow_eq (a := 2) (R := R) (t := t) (by decide) htR
  rw [hstep]
  omega

/-- For `B = 2 ^ R` (`2 ≤ t ≤ R`), every element of batch `t` is separated from any `p < 1` by at
least `dusStepSize (2 ^ R) 2 t`. -/
theorem dusBatch_two_pow_sep_past_of_two_le {R t : ℕ} (ht : 2 ≤ t) (htR : t ≤ R) {x : ℕ}
    (hx : x ∈ dusBatch (2 ^ R) 2 t) {p : ℤ} (hp : p < 1) :
    dusStepSize (2 ^ R) 2 t ≤ Int.natAbs ((x : ℤ) - p) :=
  dusBatch_two_pow_sep_past (by omega) htR hx (fun h ↦ by omega) hp

/-! ### Clamped Schedule Completeness for General `B ≥ 2` and `a > 1` -/

/-- For every block size `B ≥ 2` and base `a > 1`, `dusRoundsReal a B ≥ 1`. -/
theorem one_le_dusRoundsReal {B : ℕ} {a : ℝ} (hB : 2 ≤ B) (ha : 1 < a) :
    1 ≤ dusRoundsReal a B := by
  rw [dusRoundsReal_def, Nat.one_le_ceil_iff]
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  exact div_pos (Real.log_pos hB1) (Real.log_pos ha)

/-- At `R = dusRoundsReal a B` (`B ≥ 2`, `1 < a`), the clamped step size reaches `1`. -/
theorem dusStepSizeClamped_rounds_eq_one {B : ℕ} {a : ℝ} (hB : 2 ≤ B) (ha : 1 < a) :
    dusStepSizeClamped B a (dusRoundsReal a B) = 1 := by
  rw [dusStepSizeClamped_def, dusStepSize_def]
  have ha0 : 0 < a := by linarith
  have hB0 : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hceil : Real.log (B : ℝ) / Real.log a ≤ (dusRoundsReal a B : ℝ) := by
    rw [dusRoundsReal_def]; exact Nat.le_ceil _
  have hlog_le : Real.log (B : ℝ) ≤ Real.log (a ^ dusRoundsReal a B) := by
    rw [Real.log_pow]; exact (div_le_iff₀ (Real.log_pos ha)).mp hceil
  have hB_le : (B : ℝ) ≤ a ^ dusRoundsReal a B :=
    (Real.log_le_log_iff hB0 (pow_pos ha0 _)).mp hlog_le
  exact max_eq_left (Nat.floor_le_one_of_le_one ((div_le_one (pow_pos ha0 _)).mpr hB_le))

/-- For `B ≥ 2` and `a > 1`, the clamped DUS schedule unmasks `{1, ..., B}` in `dusRoundsReal a B`
rounds. -/
theorem dusUnmaskedClamped_complete {B : ℕ} {a : ℝ} (hB : 2 ≤ B) (ha : 1 < a) :
    dusUnmaskedClamped B a (dusRoundsReal a B) = Finset.Icc 1 B := by
  rw [dusUnmaskedClamped_def]
  exact dusUnmaskedBy_eq_Icc_of_step_eq_one (one_le_dusRoundsReal hB ha) le_rfl
    (dusStepSizeClamped_rounds_eq_one hB ha)

/-! ### Worked Example: `B = 8, a = 2` -/

/-- For `B = 8` and `a = 2`, `dusRoundsReal 2 8 = 3`. -/
theorem dusRoundsReal_eight_two : dusRoundsReal 2 8 = 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl]; simpa using dusRoundsReal_pow_eq (a := 2) (by decide) 3

/-- For `B = 8` and `a = 2`, the round-1 step size is `4`. -/
theorem dusStepSize_eight_two_one : dusStepSize 8 2 1 = 4 := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl]
  simpa using dusStepSize_pow_eq (a := 2) (R := 3) (t := 1) (by decide) (by decide)

/-- For `B = 8` and `a = 2`, the round-2 step size is `2`. -/
theorem dusStepSize_eight_two_two : dusStepSize 8 2 2 = 2 := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl]
  simpa using dusStepSize_pow_eq (a := 2) (R := 3) (t := 2) (by decide) (by decide)

/-- For `B = 8` and `a = 2`, the round-3 step size is `1`. -/
theorem dusStepSize_eight_two_three : dusStepSize 8 2 3 = 1 := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl]
  simpa using dusStepSize_pow_eq (a := 2) (R := 3) (t := 3) (by decide) (by decide)

/-- For `B = 8` and `a = 2`, round 1 unmasks `{1, 5}`. -/
theorem dusBatch_eight_two_one : dusBatch 8 2 1 = {1, 5} := by
  rw [dusBatch_def, dusBatchBy_succ, dusUnmaskedBy_zero, Finset.sdiff_empty,
    dusStepSize_eight_two_one]
  decide

/-- For `B = 8` and `a = 2`, round 2 unmasks `{3, 7}`. -/
theorem dusBatch_eight_two_two : dusBatch 8 2 2 = {3, 7} := by
  have hU1 : dusUnmaskedBy 8 (dusStepSize 8 2) 1 = {1, 5} := by
    rw [dusUnmaskedBy_succ, dusUnmaskedBy_zero, Finset.empty_union, ← dusBatch_def,
      dusBatch_eight_two_one]
  rw [dusBatch_def, dusBatchBy_succ, hU1, dusStepSize_eight_two_two]
  decide

/-- For `B = 8` and `a = 2`, round 3 unmasks `{2, 4, 6, 8}`. -/
theorem dusBatch_eight_two_three : dusBatch 8 2 3 = {2, 4, 6, 8} := by
  have hU1 : dusUnmaskedBy 8 (dusStepSize 8 2) 1 = {1, 5} := by
    rw [dusUnmaskedBy_succ, dusUnmaskedBy_zero, Finset.empty_union, ← dusBatch_def,
      dusBatch_eight_two_one]
  have hU2 : dusUnmaskedBy 8 (dusStepSize 8 2) 2 = {1, 5, 3, 7} := by
    rw [dusUnmaskedBy_succ, hU1, ← dusBatch_def, dusBatch_eight_two_two]; decide
  rw [dusBatch_def, dusBatchBy_succ, hU2, dusStepSize_eight_two_three]
  decide

/-- For `B = 8` and `a = 2`, round 3 completes unmasking of `{1, ..., 8}`. -/
theorem dusUnmasked_eight_two_three : dusUnmasked 8 2 3 = Finset.Icc 1 8 := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl]
  simpa using dusUnmasked_pow_complete (a := 2) (R := 3) (by decide) (by decide)

/-! ### NFE and Speedup Formulas -/

/-- Number of semi-autoregressive blocks `G / B` for generation length `G` and block size `B`. -/
noncomputable def nBlocks (G B : ℕ) : ℝ := (G : ℝ) / (B : ℝ)

theorem nBlocks_def (G B : ℕ) : nBlocks G B = (G : ℝ) / (B : ℝ) := by rfl

/-- Number of function evaluations per block `B / k` for average parallelism `k`. -/
noncomputable def nfePerBlock (B k : ℝ) : ℝ := B / k

theorem nfePerBlock_def (B k : ℝ) : nfePerBlock B k = B / k := by rfl

/-- Total number of function evaluations `(G / B) * (B / k)`. -/
noncomputable def totalNFE (G B k : ℝ) : ℝ := G / B * (B / k)

theorem totalNFE_def (G B k : ℝ) : totalNFE G B k = G / B * (B / k) := by rfl

/-- NFE speedup ratio `B / nfePerBlock B k` compared to token-by-token inference
(equals average parallelism `k` for `B ≠ 0, k ≠ 0`, and equals `G / totalNFE G B k` for
`G ≠ 0, B ≠ 0, k ≠ 0`). -/
noncomputable def nfeSpeedup (B k : ℝ) : ℝ := B / nfePerBlock B k

theorem nfeSpeedup_def (B k : ℝ) : nfeSpeedup B k = B / nfePerBlock B k := by rfl

/-- For `B ≠ 0` and `k ≠ 0`, `nfeSpeedup B k` equals the average parallelism `k`. -/
theorem nfeSpeedup_eq_self {B k : ℝ} (hB : B ≠ 0) (hk : k ≠ 0) : nfeSpeedup B k = k := by
  rw [nfeSpeedup_def, nfePerBlock_def]
  field_simp [hB, hk]

/-- For `G ≠ 0`, `B ≠ 0`, and `k ≠ 0`, `nfeSpeedup B k` equals the token-by-token-to-total NFE
ratio `G / totalNFE G B k`. -/
theorem nfeSpeedup_eq_tokenByToken_div_totalNFE {G B k : ℝ} (hG : G ≠ 0) (hB : B ≠ 0)
    (hk : k ≠ 0) : nfeSpeedup B k = G / totalNFE G B k := by
  rw [nfeSpeedup_def, nfePerBlock_def, totalNFE_def]
  field_simp [hG, hB, hk]

/-- When `0 < B`, `totalNFE G B k` simplifies to `G / k`. -/
theorem totalNFE_eq_div {G B k : ℝ} (hB : 0 < B) : totalNFE G B k = G / k := by
  rw [totalNFE_def]
  by_cases hk : k = 0
  · simp [hk]
  · field_simp [hB.ne', hk]

/-- Total NFE factors as `nBlocks G B * nfePerBlock B k`. -/
theorem totalNFE_eq_nBlocks_mul_nfePerBlock {G B : ℕ} (k : ℝ) :
    totalNFE (G : ℝ) (B : ℝ) k = nBlocks G B * nfePerBlock (B : ℝ) k := by
  rw [totalNFE_def, nBlocks_def, nfePerBlock_def]

/-- For `0 < G`, `0 < B`, and `0 < k`, `nBlocks G B * nfePerBlock B k / totalNFE G B k = 1`. -/
theorem nBlocks_mul_nfePerBlock_div_totalNFE {G B : ℕ} {k : ℝ}
    (hG : 0 < G) (hB : 0 < B) (hk : 0 < k) :
    nBlocks G B * nfePerBlock (B : ℝ) k / totalNFE (G : ℝ) (B : ℝ) k = 1 := by
  rw [← totalNFE_eq_nBlocks_mul_nfePerBlock, totalNFE_eq_div (by exact_mod_cast hB)]
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  exact div_self (div_pos hGpos hk).ne'

private theorem logb_two_ne_zero {B : ℕ} (hB : 2 ≤ B) : Real.logb 2 (B : ℝ) ≠ 0 := by
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  rw [Real.logb]
  exact div_ne_zero (Real.log_pos hB1).ne' (Real.log_pos (by norm_num)).ne'

/-- Under `k = B / log₂ B` (`2 ≤ B`), `nfePerBlock` equals `log₂ B`. -/
theorem nfePerBlock_dus {B : ℕ} (hB : 2 ≤ B) :
    nfePerBlock (B : ℝ) ((B : ℝ) / Real.logb 2 (B : ℝ)) = Real.logb 2 (B : ℝ) := by
  rw [nfePerBlock_def]
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  field_simp [hBpos.ne', (logb_two_ne_zero hB)]

/-- Under `k = B / log₂ B` (`2 ≤ B`), `totalNFE` equals `(G / B) * log₂ B`. -/
theorem totalNFE_dus {G B : ℕ} (hB : 2 ≤ B) :
    totalNFE (G : ℝ) (B : ℝ) ((B : ℝ) / Real.logb 2 (B : ℝ)) =
      ((G : ℝ) / (B : ℝ)) * Real.logb 2 (B : ℝ) := by
  rw [totalNFE_eq_nBlocks_mul_nfePerBlock, nBlocks_def, nfePerBlock_dus hB]

/-- For `0 < G` and `2 ≤ B`, the token-by-token vs. DUS NFE ratio equals `B / log₂ B`. -/
theorem tokenByToken_div_totalNFE_dus {G B : ℕ} (hG : 0 < G) (hB : 2 ≤ B) :
    (G : ℝ) / totalNFE (G : ℝ) (B : ℝ) ((B : ℝ) / Real.logb 2 (B : ℝ)) =
      (B : ℝ) / Real.logb 2 (B : ℝ) := by
  rw [totalNFE_dus hB]
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  field_simp [hGpos.ne', hBpos.ne', (logb_two_ne_zero hB)]

/-- Under `k = B / log₂ B` (`2 ≤ B`), `nfeSpeedup` equals `B / log₂ B`. -/
theorem nfeSpeedup_dus {B : ℕ} (hB : 2 ≤ B) :
    nfeSpeedup (B : ℝ) ((B : ℝ) / Real.logb 2 (B : ℝ)) =
      (B : ℝ) / Real.logb 2 (B : ℝ) := by
  rw [nfeSpeedup_def, nfePerBlock_dus hB]

/-! ### Hybrid Dilated Spacing Post-Filter -/

/-- Adaptive spacing threshold `max 1 ⌊mRem * g0 / B⌋` for the hybrid dilated-spacing filter. -/
def hybridGap (mRem g0 B : ℕ) : ℕ := max 1 (mRem * g0 / B)

theorem hybridGap_def (mRem g0 B : ℕ) : hybridGap mRem g0 B = max 1 (mRem * g0 / B) := by rfl

/-- The adaptive hybrid gap is always at least `1`. -/
theorem one_le_hybridGap (mRem g0 B : ℕ) : 1 ≤ hybridGap mRem g0 B := le_max_left 1 _

/-- When `mRem = B > 0` and `1 ≤ g0`, the hybrid gap equals `g0`. -/
theorem hybridGap_full {B g0 : ℕ} (hB : 0 < B) (hg0 : 1 ≤ g0) :
    hybridGap B g0 B = g0 := by
  rw [hybridGap_def, Nat.mul_div_cancel_left g0 hB, max_eq_right hg0]

/-- When `mRem * g0 < B`, the adaptive hybrid gap relaxes to `1`. -/
theorem hybridGap_eq_one_of_mul_lt {mRem g0 B : ℕ} (h : mRem * g0 < B) :
    hybridGap mRem g0 B = 1 := by
  rw [hybridGap_def, Nat.div_eq_of_lt h, max_eq_left (Nat.zero_le 1)]

private def hybridFilterAux (gap : ℕ) (acc rej : List ℕ) : List ℕ → List ℕ × List ℕ
  | [] => (acc, rej)
  | i :: rest =>
    if ∀ j ∈ acc, gap ≤ Int.natAbs ((i : ℤ) - j) then
      hybridFilterAux gap (acc ++ [i]) rej rest
    else
      hybridFilterAux gap acc (rej ++ [i]) rest

/-- Greedy order-preserving dilated-spacing post-filter partitioning `cand` into accepted
indices `.1` (pairwise separated by `gap`) and rejected indices `.2`. -/
def hybridPostFilter (gap : ℕ) (cand : List ℕ) : List ℕ × List ℕ :=
  hybridFilterAux gap [] [] cand

private theorem hybridFilterAux_perm (gap : ℕ) (acc rej rest : List ℕ) :
    ((hybridFilterAux gap acc rej rest).1 ++ (hybridFilterAux gap acc rej rest).2).Perm
      (acc ++ rej ++ rest) := by
  induction rest generalizing acc rej with
  | nil => simp [hybridFilterAux]
  | cons i rest ih =>
    dsimp [hybridFilterAux]
    split_ifs
    · refine (ih (acc ++ [i]) rej).trans ?_
      simpa [List.append_assoc] using
        ((List.perm_append_comm (l₁ := [i]) (l₂ := rej)).append_left acc).append_right rest
    · simpa [List.append_assoc] using ih acc (rej ++ [i])

/-- The accepted and rejected lists returned by `hybridPostFilter` permute `cand`. -/
theorem hybridPostFilter_perm (gap : ℕ) (cand : List ℕ) :
    ((hybridPostFilter gap cand).1 ++ (hybridPostFilter gap cand).2).Perm cand := by
  simpa [hybridPostFilter] using hybridFilterAux_perm gap [] [] cand

private theorem hybridFilterAux_sublist (gap : ℕ) (acc rej rest : List ℕ) :
    (∃ l₁, List.Sublist l₁ rest ∧ (hybridFilterAux gap acc rej rest).1 = acc ++ l₁) ∧
      (∃ l₂, List.Sublist l₂ rest ∧ (hybridFilterAux gap acc rej rest).2 = rej ++ l₂) := by
  induction rest generalizing acc rej with
  | nil =>
    exact ⟨⟨[], List.Sublist.refl [], by simp [hybridFilterAux]⟩,
      ⟨[], List.Sublist.refl [], by simp [hybridFilterAux]⟩⟩
  | cons i rest ih =>
    dsimp [hybridFilterAux]
    split_ifs
    · obtain ⟨⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩ := ih (acc ++ [i]) rej
      exact ⟨⟨i :: l₁, List.Sublist.cons_cons i hl₁, by simpa [List.append_assoc] using h1⟩,
        ⟨l₂, List.Sublist.cons i hl₂, h2⟩⟩
    · obtain ⟨⟨l₁, hl₁, h1⟩, ⟨l₂, hl₂, h2⟩⟩ := ih acc (rej ++ [i])
      exact ⟨⟨l₁, List.Sublist.cons i hl₁, h1⟩,
        ⟨i :: l₂, List.Sublist.cons_cons i hl₂, by simpa [List.append_assoc] using h2⟩⟩

/-- The accepted output list of `hybridPostFilter` is a sublist of `cand`. -/
theorem hybridPostFilter_sublist_fst (gap : ℕ) (cand : List ℕ) :
    List.Sublist (hybridPostFilter gap cand).1 cand := by
  obtain ⟨⟨l₁, hl₁, h1⟩, _⟩ := hybridFilterAux_sublist gap [] [] cand
  simpa [hybridPostFilter, h1] using hl₁

/-- The rejected output list of `hybridPostFilter` is a sublist of `cand`. -/
theorem hybridPostFilter_sublist_snd (gap : ℕ) (cand : List ℕ) :
    List.Sublist (hybridPostFilter gap cand).2 cand := by
  obtain ⟨_, ⟨l₂, hl₂, h2⟩⟩ := hybridFilterAux_sublist gap [] [] cand
  simpa [hybridPostFilter, h2] using hl₂

/-- For duplicate-free candidate lists, the accepted and rejected outputs are disjoint. -/
theorem hybridPostFilter_disjoint (gap : ℕ) {cand : List ℕ} (hnodup : cand.Nodup) :
    List.Disjoint (hybridPostFilter gap cand).1 (hybridPostFilter gap cand).2 :=
  List.disjoint_of_nodup_append ((hybridPostFilter_perm gap cand).nodup_iff.mpr hnodup)

private theorem hybridFilterAux_spacing (gap : ℕ) (acc rej rest : List ℕ)
    (hacc : ∀ x ∈ acc, ∀ y ∈ acc, x ≠ y → gap ≤ Int.natAbs ((x : ℤ) - y)) :
    ∀ x ∈ (hybridFilterAux gap acc rej rest).1,
      ∀ y ∈ (hybridFilterAux gap acc rej rest).1,
        x ≠ y → gap ≤ Int.natAbs ((x : ℤ) - y) := by
  induction rest generalizing acc rej with
  | nil => simpa [hybridFilterAux] using hacc
  | cons i rest ih =>
    dsimp [hybridFilterAux]
    split_ifs with hi
    · refine ih (acc ++ [i]) rej ?_
      intro x hx y hy hxy
      simp only [List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact hacc x hx y hy hxy
      · have := hi x hx; omega
      · exact hi y hy
      · exact False.elim (hxy rfl)
    · exact ih acc (rej ++ [i]) hacc

/-- Any two distinct indices accepted by `hybridPostFilter` are separated by at least `gap`. -/
theorem hybridPostFilter_spacing (gap : ℕ) (cand : List ℕ) :
    ∀ x ∈ (hybridPostFilter gap cand).1,
      ∀ y ∈ (hybridPostFilter gap cand).1,
        x ≠ y → gap ≤ Int.natAbs ((x : ℤ) - y) :=
  hybridFilterAux_spacing gap [] [] cand (fun _ hx ↦ by simp at hx)

/-- Whenever `cand` is nonempty, `hybridPostFilter` accepts at least the first candidate. -/
theorem hybridPostFilter_nonempty (gap : ℕ) {cand : List ℕ} (hne : cand ≠ []) :
    (hybridPostFilter gap cand).1 ≠ [] := by
  cases cand with
  | nil => exact False.elim (hne rfl)
  | cons i rest =>
    have haux : hybridPostFilter gap (i :: rest) = hybridFilterAux gap [i] [] rest := by
      simp [hybridPostFilter, hybridFilterAux]
    obtain ⟨⟨l₁, _, h1⟩, _⟩ := hybridFilterAux_sublist gap [i] [] rest
    rw [haux, h1]; simp

/-- Updating masked set `M` by removing `cand` and restoring rejected candidates `p.2` leaves
precisely `M \ p.1` for duplicate-free `cand ⊆ M`. -/
theorem hybridPostFilter_masked_update (gap : ℕ) {cand : List ℕ} {M : Finset ℕ}
    (hnodup : cand.Nodup) (hsub : cand.toFinset ⊆ M) :
    (M \ cand.toFinset) ∪ (hybridPostFilter gap cand).2.toFinset =
      M \ (hybridPostFilter gap cand).1.toFinset := by
  have hperm := hybridPostFilter_perm gap cand
  have hdisj := hybridPostFilter_disjoint gap hnodup
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
  have hmem : x ∈ cand ↔
      x ∈ (hybridPostFilter gap cand).1 ∨ x ∈ (hybridPostFilter gap cand).2 := by
    simpa [List.mem_append] using hperm.mem_iff.symm
  constructor
  · rintro (⟨hxM, hxc⟩ | hxr)
    · exact ⟨hxM, fun hx1 ↦ hxc (hmem.mpr (Or.inl hx1))⟩
    · exact ⟨hsub (List.mem_toFinset.mpr (hmem.mpr (Or.inr hxr))), fun hx1 ↦ hdisj hx1 hxr⟩
  · rintro ⟨hxM, hx1⟩
    by_cases hxr : x ∈ (hybridPostFilter gap cand).2
    · exact Or.inr hxr
    · refine Or.inl ⟨hxM, fun hxc ↦ ?_⟩
      rcases hmem.mp hxc with h1 | h2
      · exact hx1 h1
      · exact hxr h2

private theorem hybridFilterAux_gap_one (acc rej rest : List ℕ)
    (hnodup : (acc ++ rej ++ rest).Nodup) :
    hybridFilterAux 1 acc rej rest = (acc ++ rest, rej) := by
  induction rest generalizing acc rej with
  | nil => simp [hybridFilterAux]
  | cons i rest ih =>
    have hi : ∀ j ∈ acc, 1 ≤ Int.natAbs ((i : ℤ) - j) := by
      intro j hj
      have hdisj : List.Disjoint (acc ++ rej) (i :: rest) :=
        List.disjoint_of_nodup_append (by simpa [List.append_assoc] using hnodup)
      have hne : j ≠ i := fun hji ↦
        hdisj (List.mem_append_left rej (hji ▸ hj)) List.mem_cons_self
      omega
    have hperm : ((acc ++ [i]) ++ rej ++ rest).Perm (acc ++ rej ++ (i :: rest)) := by
      simpa [List.append_assoc] using
        ((List.perm_append_comm (l₁ := [i]) (l₂ := rej)).append_left acc).append_right rest
    have hstep : hybridFilterAux 1 acc rej (i :: rest) =
        hybridFilterAux 1 (acc ++ [i]) rej rest := by
      dsimp [hybridFilterAux]
      exact ite_eq_left hi
    rw [hstep, ih (acc ++ [i]) rej (hperm.nodup_iff.mpr hnodup)]
    simp [List.append_assoc]

/-- When `gap = 1` and `cand` is duplicate-free, `hybridPostFilter` accepts all candidates. -/
theorem hybridPostFilter_gap_one {cand : List ℕ} (hnodup : cand.Nodup) :
    hybridPostFilter 1 cand = (cand, []) := by
  simpa [hybridPostFilter] using hybridFilterAux_gap_one [] [] cand (by simpa using hnodup)

end Papers.arxiv_2506_19037
