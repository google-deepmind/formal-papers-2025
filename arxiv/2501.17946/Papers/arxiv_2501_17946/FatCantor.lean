module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. García-Saldaña, A. Gasull,
   S. Rebollo-Perdomo, "A new family of integrable differential systems in arbitrary dimension",
   arXiv:2501.17946 (v1), https://arxiv.org/abs/2501.17946v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Perfect

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symmetric Fat Cantor Set and $C^\infty$ Complementary Bump Function

This module constructs a closed, nowhere dense, perfect symmetric fat Cantor set
`fatCantorSet ⊆ [-1, 1]` containing `0` whose intersection with every open neighborhood `(-δ, δ)`
has strictly positive Lebesgue measure, together with a global $C^\infty$ nonnegative bump function
`fatBump : ℝ → ℝ` vanishing precisely on `fatCantorSet` and satisfying explicit scaling and
monotonicity laws on every complementary gap.

## Main declarations

- **Stage intervals, complementary gaps, and `fatCantorSet`**:
  - `stageLen`, `gapLen`, `stageLeft`, `stageRight`, `stageInterval`, `gapLeft`, `gapRight`,
    `gapInterval`, `stageSet`, `posCantor`, `fatCantorSet`, `IsComplementaryGap`.
  - `isClosed_fatCantorSet`, `zero_mem_fatCantorSet`, `fatCantorSet_subset_Icc`,
    `interior_fatCantorSet_eq_empty`, `dense_compl_fatCantorSet`, `perfect_fatCantorSet`,
    `exists_ne_mem_fatCantorSet_of_mem`, `exists_gap_mem_of_mem_fatCantorSet_inter_Ioo`,
    `exists_gap_mem_of_mem_fatCantorSet`, `exists_gap_mem_of_mem_Ioo_diff_fatCantorSet`,
    `volume_fatCantorSet_inter_Ioo_pos`.
- **Smooth bump function `fatBump`**:
  - `unitBump`, `gapScale`, `gapBump`, `posGapSum`, `fatBump`.
  - `contDiff_fatBump`, `fatBump_nonneg`, `fatBump_neg`, `fatBump_eq_zero_iff`,
    `fatBump_pos_iff`, `fatBump_eq_on_gap`, `fatBump_strictMonoOn_gap_left`,
    `fatBump_strictAntiOn_gap_right`, `fatBump_pos_of_mem_Ioo_gap`,
    `fatBump_pos_le_of_mem_gap_left`, `fatBump_pos_le_of_mem_gap_right`,
    `deriv_fatBump_eq_zero_of_mem`, `deriv_unitBump_pos_of_mem_Ioo`,
    `deriv_fatBump_pos_of_mem_gap_left`, `dense_deriv_fatBump_ne_zero`,
    `fatCantor_partialDeriv_zero_vanish`.

## Source correspondence

- Supporting $C^\infty$ fat-Cantor construction for `arXiv:2501.17946v1` (openness versus
  full-measure hypotheses in Theorem 1(ii)–(iii), Remarks 2–3, and Corollaries 1–2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17946

open MeasureTheory Set
open scoped ENNReal Topology

/-! ### Stage lengths and gap lengths -/

/-- Length of each stage-`n` closed interval: `2⁻¹ ^ (n + 1) + 2⁻¹ * 4⁻¹ ^ n`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stageLen (n : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ (n + 1) + (2⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ n

/-- Length of each stage-`n` open middle gap: `4⁻¹ ^ (n + 1)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def gapLen (n : ℕ) : ℝ := (4⁻¹ : ℝ) ^ (n + 1)

/-- Definitional unfolding of `stageLen`. -/
lemma stageLen_def (n : ℕ) : stageLen n = (2⁻¹ : ℝ) ^ (n + 1) + (2⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ n := rfl

/-- Definitional unfolding of `gapLen`. -/
lemma gapLen_def (n : ℕ) : gapLen n = (4⁻¹ : ℝ) ^ (n + 1) := rfl

/-- Exponential representation `gapLen n = 4 ^ (-(n + 1 : ℤ))`. -/
lemma gapLen_eq_zpow (n : ℕ) : gapLen n = (4 : ℝ) ^ (-(n + 1 : ℤ)) := by
  rw [gapLen, inv_pow, ← zpow_natCast, ← zpow_neg]; simp [Nat.cast_add]

/-- At stage `0`, the unique interval has length `1`. -/
@[simp] lemma stageLen_zero : stageLen 0 = 1 := by norm_num [stageLen]

/-- Every stage interval has strictly positive length. -/
lemma stageLen_pos (n : ℕ) : 0 < stageLen n := by dsimp [stageLen]; positivity

/-- Every complementary gap has strictly positive length. -/
lemma gapLen_pos (n : ℕ) : 0 < gapLen n := by dsimp [gapLen]; positivity

/-- Two stage-`(n + 1)` intervals plus one stage-`n` gap equal one stage-`n` interval. -/
lemma stageLen_succ (n : ℕ) : 2 * stageLen (n + 1) + gapLen n = stageLen n := by
  simp only [stageLen, gapLen, pow_succ']; ring

/-- The stage lengths converge to `0` as `n → ∞`. -/
lemma tendsto_stageLen_zero : Filter.Tendsto stageLen Filter.atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    (fun n ↦ (stageLen_pos n).le) fun n ↦ by
      have h4 : (4⁻¹ : ℝ) ^ n ≤ (2⁻¹ : ℝ) ^ n := by gcongr; norm_num
      have hpow : (2⁻¹ : ℝ) ^ (n + 1) = 2⁻¹ * (2⁻¹ : ℝ) ^ n := pow_succ' _ _
      dsimp [stageLen]; linarith

/-- For every `ε > 0`, some stage `n` has `stageLen n < ε`. -/
lemma exists_stageLen_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, stageLen n < ε :=
  (tendsto_stageLen_zero.eventually (gt_mem_nhds hε)).exists

/-! ### Stage intervals and complementary gaps on `[0, 1]` -/

/-- Left endpoint of the stage-`n` closed subinterval indexed by `w : Fin n → Bool`. -/
@[expose, nolint defsWithUnderscore] noncomputable def stageLeft : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w =>
    let parent := stageLeft n (Fin.init w)
    if w (Fin.last n) then parent + stageLen (n + 1) + gapLen n else parent

/-- Right endpoint of the stage-`n` closed subinterval indexed by `w : Fin n → Bool`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageRight (n : ℕ) (w : Fin n → Bool) : ℝ := stageLeft n w + stageLen n

/-- Closed subinterval at stage `n` indexed by `w : Fin n → Bool`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageInterval (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Set.Icc (stageLeft n w) (stageRight n w)

/-- Left endpoint of the open middle gap removed from `stageInterval n w`. -/
@[expose, nolint defsWithUnderscore] noncomputable def gapLeft (n : ℕ) (w : Fin n → Bool) : ℝ :=
  stageLeft n w + stageLen (n + 1)

/-- Right endpoint of the open middle gap removed from `stageInterval n w`. -/
@[expose, nolint defsWithUnderscore] noncomputable def gapRight (n : ℕ) (w : Fin n → Bool) : ℝ :=
  stageLeft n w + stageLen (n + 1) + gapLen n

/-- Open middle gap removed from `stageInterval n w`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gapInterval (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Set.Ioo (gapLeft n w) (gapRight n w)

/-- At stage `0`, the left endpoint is `0`. -/
@[simp, grind =] lemma stageLeft_zero (w : Fin 0 → Bool) : stageLeft 0 w = 0 := rfl

/-- Recursive formula for `stageLeft` at stage `n + 1`. -/
lemma stageLeft_succ (n : ℕ) (w : Fin (n + 1) → Bool) :
    stageLeft (n + 1) w =
      if w (Fin.last n) then stageLeft n (Fin.init w) + stageLen (n + 1) + gapLen n
      else stageLeft n (Fin.init w) := rfl

/-- Left endpoint of the left half of `stageInterval n w`. -/
@[simp, grind =] lemma stageLeft_snoc_false (n : ℕ) (w : Fin n → Bool) :
    stageLeft (n + 1) (Fin.snoc w false) = stageLeft n w := by simp [stageLeft_succ]

/-- Left endpoint of the right half of `stageInterval n w`. -/
@[simp, grind =] lemma stageLeft_snoc_true (n : ℕ) (w : Fin n → Bool) :
    stageLeft (n + 1) (Fin.snoc w true) = gapRight n w := by simp [stageLeft_succ, gapRight]

/-- Definitional unfolding of `stageRight`. -/
lemma stageRight_def (n : ℕ) (w : Fin n → Bool) : stageRight n w = stageLeft n w + stageLen n :=
  rfl

/-- Right endpoint of the left half of `stageInterval n w`. -/
@[simp, grind =] lemma stageRight_snoc_false (n : ℕ) (w : Fin n → Bool) :
    stageRight (n + 1) (Fin.snoc w false) = gapLeft n w := by simp [stageRight, gapLeft]

/-- Right endpoint of the right half of `stageInterval n w`. -/
@[simp, grind =] lemma stageRight_snoc_true (n : ℕ) (w : Fin n → Bool) :
    stageRight (n + 1) (Fin.snoc w true) = stageRight n w := by
  simp only [stageRight, stageLeft_snoc_true, gapRight]; linarith [stageLen_succ n]

/-- Definitional unfolding of `stageInterval`. -/
lemma stageInterval_def (n : ℕ) (w : Fin n → Bool) :
    stageInterval n w = Set.Icc (stageLeft n w) (stageRight n w) := rfl

/-- Definitional unfolding of `gapLeft`. -/
lemma gapLeft_def (n : ℕ) (w : Fin n → Bool) : gapLeft n w = stageLeft n w + stageLen (n + 1) := rfl

/-- Definitional unfolding of `gapRight`. -/
lemma gapRight_def (n : ℕ) (w : Fin n → Bool) :
    gapRight n w = stageLeft n w + stageLen (n + 1) + gapLen n := rfl

/-- Definitional unfolding of `gapInterval`. -/
lemma gapInterval_def (n : ℕ) (w : Fin n → Bool) :
    gapInterval n w = Set.Ioo (gapLeft n w) (gapRight n w) := rfl

/-- Width of `gapInterval n w` equals `gapLen n`. -/
@[simp, grind =] lemma gapRight_sub_gapLeft (n : ℕ) (w : Fin n → Bool) :
    gapRight n w - gapLeft n w = gapLen n := by simp [gapLeft, gapRight]

/-- Strict ordering `stageLeft n w < gapLeft n w`. -/
lemma stageLeft_lt_gapLeft (n : ℕ) (w : Fin n → Bool) : stageLeft n w < gapLeft n w := by
  dsimp [gapLeft]; linarith [stageLen_pos (n + 1)]

/-- Strict ordering `gapLeft n w < gapRight n w`. -/
lemma gapLeft_lt_gapRight (n : ℕ) (w : Fin n → Bool) : gapLeft n w < gapRight n w := by
  dsimp [gapLeft, gapRight]; linarith [gapLen_pos n]

/-- Strict ordering `gapRight n w < stageRight n w`. -/
lemma gapRight_lt_stageRight (n : ℕ) (w : Fin n → Bool) : gapRight n w < stageRight n w := by
  dsimp [gapRight, stageRight]; linarith [stageLen_succ n, stageLen_pos (n + 1)]

/-- Every stage interval has strictly ordered endpoints. -/
lemma stageLeft_lt_stageRight (n : ℕ) (w : Fin n → Bool) : stageLeft n w < stageRight n w :=
  (stageLeft_lt_gapLeft n w).trans ((gapLeft_lt_gapRight n w).trans (gapRight_lt_stageRight n w))

private lemma eq_snoc_init_last {n : ℕ} (w : Fin (n + 1) → Bool) :
    w = Fin.snoc (Fin.init w) (w (Fin.last n)) := by
  ext i; induction i using Fin.lastCases with | last => simp | cast j => rw [Fin.snoc_castSucc]; rfl
private lemma stageInterval_snoc_false (n : ℕ) (w : Fin n → Bool) :
    stageInterval (n + 1) (Fin.snoc w false) = Set.Icc (stageLeft n w) (gapLeft n w) := by
  simp [stageInterval]
private lemma stageInterval_snoc_true (n : ℕ) (w : Fin n → Bool) :
    stageInterval (n + 1) (Fin.snoc w true) = Set.Icc (gapRight n w) (stageRight n w) := by
  simp [stageInterval]

/-- Every stage-`(n + 1)` interval is contained in its parent stage-`n` interval. -/
lemma stageInterval_subset_parent (n : ℕ) (w : Fin (n + 1) → Bool) :
    stageInterval (n + 1) w ⊆ stageInterval n (Fin.init w) := by
  conv_lhs => rw [eq_snoc_init_last w]
  cases w (Fin.last n) with
  | false =>
    rw [stageInterval_snoc_false]
    exact Set.Icc_subset_Icc_right ((gapLeft_lt_gapRight n _).trans (gapRight_lt_stageRight n _)).le
  | true =>
    rw [stageInterval_snoc_true]
    exact Set.Icc_subset_Icc_left ((stageLeft_lt_gapLeft n _).trans (gapLeft_lt_gapRight n _)).le

/-- Every stage interval lies inside `[0, 1]`. -/
lemma stageInterval_subset_Icc (n : ℕ) (w : Fin n → Bool) :
    stageInterval n w ⊆ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => simp [stageInterval, stageRight]
  | succ n ih => exact (stageInterval_subset_parent n w).trans (ih (Fin.init w))

/-- Every `stageLeft n w` is nonnegative. -/
lemma stageLeft_nonneg (n : ℕ) (w : Fin n → Bool) : 0 ≤ stageLeft n w :=
  (stageInterval_subset_Icc n w ⟨le_rfl, (stageLeft_lt_stageRight n w).le⟩).1

/-- Every `stageRight n w` is at most `1`. -/
lemma stageRight_le_one (n : ℕ) (w : Fin n → Bool) : stageRight n w ≤ 1 :=
  (stageInterval_subset_Icc n w ⟨(stageLeft_lt_stageRight n w).le, le_rfl⟩).2

/-- Every gap interval is contained in its parent stage interval. -/
lemma gapInterval_subset_stageInterval (n : ℕ) (w : Fin n → Bool) :
    gapInterval n w ⊆ stageInterval n w :=
  Set.Ioo_subset_Icc_self.trans
    (Set.Icc_subset_Icc (stageLeft_lt_gapLeft n w).le (gapRight_lt_stageRight n w).le)

/-- Every gap interval lies strictly inside `(0, 1)`. -/
lemma gapInterval_subset_Ioo_zero_one (n : ℕ) (w : Fin n → Bool) :
    gapInterval n w ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (stageLeft_nonneg n w) ((stageLeft_lt_gapLeft n w).trans hx.1),
    lt_of_lt_of_le (hx.2.trans (gapRight_lt_stageRight n w)) (stageRight_le_one n w)⟩

private lemma stageInterval_diff_gapInterval (n : ℕ) (w : Fin n → Bool) :
    stageInterval n w \ gapInterval n w =
      stageInterval (n + 1) (Fin.snoc w false) ∪ stageInterval (n + 1) (Fin.snoc w true) := by
  rw [stageInterval_snoc_false, stageInterval_snoc_true, stageInterval, gapInterval]
  ext x; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union, not_and, not_lt]
  refine ⟨fun ⟨⟨hxL, hxR⟩, hgap⟩ ↦
    (le_or_gt x (gapLeft n w)).elim (fun h ↦ Or.inl ⟨hxL, h⟩) (fun h ↦ Or.inr ⟨hgap h, hxR⟩),
    fun h ↦ h.elim (fun ⟨hxL, hxR⟩ ↦ ⟨⟨hxL, hxR.trans ((gapLeft_lt_gapRight n w).trans
      (gapRight_lt_stageRight n w)).le⟩, fun hl ↦ (not_lt.mpr hxR hl).elim⟩)
      fun ⟨hxL, hxR⟩ ↦ ⟨⟨((stageLeft_lt_gapLeft n w).trans
        (gapLeft_lt_gapRight n w)).le.trans hxL, hxR⟩, fun _ ↦ hxL⟩⟩

/-- Stage-`n` intervals corresponding to distinct binary words are disjoint. -/
lemma stageInterval_disjoint_of_ne {n : ℕ} {w₁ w₂ : Fin n → Bool} (h : w₁ ≠ w₂) :
    Disjoint (stageInterval n w₁) (stageInterval n w₂) := by
  induction n with
  | zero => exact (h (Subsingleton.elim w₁ w₂)).elim
  | succ n ih =>
    by_cases hinit : Fin.init w₁ = Fin.init w₂
    · have hlast : w₁ (Fin.last n) ≠ w₂ (Fin.last n) := fun heq ↦ h <| by
        ext i; induction i using Fin.lastCases with
        | last => exact heq
        | cast j => exact congrFun hinit j
      have hw2 : w₂ = Fin.snoc (Fin.init w₁) (w₂ (Fin.last n)) :=
        hinit ▸ eq_snoc_init_last w₂
      rw [eq_snoc_init_last w₁, hw2]
      have hdisj : Disjoint (Set.Icc (stageLeft n (Fin.init w₁)) (gapLeft n (Fin.init w₁)))
          (Set.Icc (gapRight n (Fin.init w₁)) (stageRight n (Fin.init w₁))) :=
        Set.disjoint_left.2 fun _ h1 h2 ↦
          not_lt.mpr h1.2 ((gapLeft_lt_gapRight n _).trans_le h2.1)
      cases h1 : w₁ (Fin.last n) <;> cases h2 : w₂ (Fin.last n)
      · exact (hlast (h1.trans h2.symm)).elim
      · rwa [stageInterval_snoc_false, stageInterval_snoc_true]
      · rw [stageInterval_snoc_true, stageInterval_snoc_false]; exact hdisj.symm
      · exact (hlast (h1.trans h2.symm)).elim
    · exact (ih hinit).mono (stageInterval_subset_parent n w₁) (stageInterval_subset_parent n w₂)

/-! ### Stage sets, positive Cantor set, and gap disjointness -/

/-- Union of all closed subintervals at stage `n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stageSet (n : ℕ) : Set ℝ := ⋃ w : Fin n → Bool, stageInterval n w

/-- Positive-half fat Cantor set on `[0, 1]`: `[0, 1]` minus all open middle gaps. -/
@[expose, nolint defsWithUnderscore] noncomputable def posCantor : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ ⋃ (n : ℕ) (w : Fin n → Bool), gapInterval n w

/-- Definitional unfolding of `stageSet`. -/
lemma stageSet_def (n : ℕ) : stageSet n = ⋃ w : Fin n → Bool, stageInterval n w := rfl

/-- Definitional unfolding of `posCantor`. -/
lemma posCantor_def :
    posCantor = Set.Icc (0 : ℝ) 1 \ ⋃ (n : ℕ) (w : Fin n → Bool), gapInterval n w := rfl

/-- Membership characterization for `posCantor`. -/
@[simp, grind =] lemma mem_posCantor_iff {x : ℝ} :
    x ∈ posCantor ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ (n : ℕ) (w : Fin n → Bool), x ∉ gapInterval n w := by
  simp [posCantor]

/-- Stage `0` equals `[0, 1]`. -/
@[simp] lemma stageSet_zero : stageSet 0 = Set.Icc (0 : ℝ) 1 := by
  ext x; simp [stageSet, stageInterval, stageRight]

/-- Stage `n + 1` equals stage `n` minus all stage-`n` open gaps. -/
lemma stageSet_succ_eq_diff (n : ℕ) :
    stageSet (n + 1) = stageSet n \ ⋃ w : Fin n → Bool, gapInterval n w := by
  ext x; simp only [stageSet, Set.mem_sdiff, Set.mem_iUnion, not_exists]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨⟨w, hxw⟩, hnogap⟩ ↦ ?_⟩
  · rw [eq_snoc_init_last v] at hv
    have hxparent : x ∈ stageInterval n (Fin.init v) \ gapInterval n (Fin.init v) := by
      rw [stageInterval_diff_gapInterval]
      cases hb : v (Fin.last n) <;> rw [hb] at hv <;> [exact Or.inl hv; exact Or.inr hv]
    refine ⟨⟨Fin.init v, hxparent.1⟩, fun w hxw ↦ ?_⟩
    by_cases hw : w = Fin.init v
    · exact hw ▸ hxparent.2 <| hxw
    · exact (stageInterval_disjoint_of_ne hw).le_bot
        ⟨gapInterval_subset_stageInterval n w hxw, hxparent.1⟩
  · have hxsplit : x ∈ stageInterval n w \ gapInterval n w := ⟨hxw, hnogap w⟩
    rw [stageInterval_diff_gapInterval] at hxsplit
    rcases hxsplit with h | h <;> [exact ⟨Fin.snoc w false, h⟩; exact ⟨Fin.snoc w true, h⟩]

/-- Stage sets are antitone (`n ≤ m → stageSet m ⊆ stageSet n`). -/
lemma stageSet_antitone : Antitone stageSet :=
  antitone_nat_of_succ_le fun n ↦ by rw [stageSet_succ_eq_diff]; exact Set.sdiff_subset

private lemma stageSet_eq_diff_iUnion (n : ℕ) :
    stageSet n =
      Set.Icc (0 : ℝ) 1 \ ⋃ (k : ℕ) (_ : k < n) (w : Fin k → Bool), gapInterval k w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stageSet_succ_eq_diff, ih]; ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, Nat.lt_succ_iff, le_iff_lt_or_eq]
    exact ⟨fun ⟨⟨hx01, hlt⟩, hcur⟩ ↦ ⟨hx01, fun k hk ↦ hk.elim (hlt k) (fun heq ↦ heq ▸ hcur)⟩,
      fun ⟨hx01, h⟩ ↦ ⟨⟨hx01, fun k hk ↦ h k (Or.inl hk)⟩, h n (Or.inr rfl)⟩⟩

/-- `posCantor` equals the intersection of all `stageSet n`. -/
lemma posCantor_eq_iInter_stageSet : posCantor = ⋂ n : ℕ, stageSet n := by
  ext x; simp only [mem_posCantor_iff, Set.mem_iInter, stageSet_eq_diff_iUnion, Set.mem_sdiff,
    Set.mem_iUnion, not_exists]
  exact ⟨fun ⟨hx01, h⟩ n ↦ ⟨hx01, fun k _ w ↦ h k w⟩,
    fun h ↦ ⟨(h 0).1, fun k w ↦ (h (k + 1)).2 k (Nat.lt_succ_self k) w⟩⟩

/-- `posCantor` is a subset of `[0, 1]`. -/
lemma posCantor_subset_Icc : posCantor ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset

/-- `posCantor` is closed in `ℝ`. -/
lemma isClosed_posCantor : IsClosed posCantor :=
  isClosed_Icc.sdiff (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo)

/-- Distinct `(n, w)` pairs produce disjoint open gap intervals. -/
lemma gapInterval_disjoint_of_ne {n₁ n₂ : ℕ} {w₁ : Fin n₁ → Bool} {w₂ : Fin n₂ → Bool}
    (h : (⟨n₁, w₁⟩ : Σ n, Fin n → Bool) ≠ ⟨n₂, w₂⟩) :
    Disjoint (gapInterval n₁ w₁) (gapInterval n₂ w₂) := by
  have hlt_aux : ∀ {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}, a < b →
      Disjoint (gapInterval a u) (gapInterval b v) := fun {a b u v} hab ↦ by
    have hsub : gapInterval b v ⊆ stageSet (a + 1) :=
      (gapInterval_subset_stageInterval b v).trans ((Set.subset_iUnion _ v).trans
        (stageSet_antitone hab))
    rw [stageSet_succ_eq_diff] at hsub
    exact Set.disjoint_left.2 fun x hx1 hx2 ↦ (hsub hx2).2 (Set.mem_iUnion.2 ⟨u, hx1⟩)
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hlt
  · exact hlt_aux hlt
  · exact (stageInterval_disjoint_of_ne fun heq ↦ h (by subst heq; rfl)).mono
      (gapInterval_subset_stageInterval n₁ w₁) (gapInterval_subset_stageInterval n₁ w₂)
  · exact (hlt_aux hlt).symm

private lemma mem_posCantor_of_stageSet_add {x : ℝ} (n : ℕ)
    (hge : ∀ k : ℕ, x ∈ stageSet (n + k)) : x ∈ posCantor := by
  rw [posCantor_eq_iInter_stageSet, Set.mem_iInter]; intro m
  rcases le_total m n with hm | hm
  · exact stageSet_antitone hm (by simpa using hge 0)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hge k

/-- Every `stageLeft n w` belongs to `posCantor`. -/
lemma stageLeft_mem_posCantor (n : ℕ) (w : Fin n → Bool) : stageLeft n w ∈ posCantor := by
  refine mem_posCantor_of_stageSet_add n fun k ↦ ?_
  induction k generalizing n w with
  | zero => exact Set.mem_iUnion.2 ⟨w, le_rfl, (stageLeft_lt_stageRight n w).le⟩
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by ring]
    simpa only [stageLeft_snoc_false] using ih (n + 1) (Fin.snoc w false)

/-- Every `stageRight n w` belongs to `posCantor`. -/
lemma stageRight_mem_posCantor (n : ℕ) (w : Fin n → Bool) : stageRight n w ∈ posCantor := by
  refine mem_posCantor_of_stageSet_add n fun k ↦ ?_
  induction k generalizing n w with
  | zero => exact Set.mem_iUnion.2 ⟨w, (stageLeft_lt_stageRight n w).le, le_rfl⟩
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by ring]
    simpa only [stageRight_snoc_true] using ih (n + 1) (Fin.snoc w true)

/-- Every gap left endpoint belongs to `posCantor`. -/
lemma gapLeft_mem_posCantor (n : ℕ) (w : Fin n → Bool) : gapLeft n w ∈ posCantor := by
  simpa only [stageRight_snoc_false] using stageRight_mem_posCantor (n + 1) (Fin.snoc w false)

/-- Every gap right endpoint belongs to `posCantor`. -/
lemma gapRight_mem_posCantor (n : ℕ) (w : Fin n → Bool) : gapRight n w ∈ posCantor := by
  simpa only [stageLeft_snoc_true] using stageLeft_mem_posCantor (n + 1) (Fin.snoc w true)

/-- `0` belongs to `posCantor`. -/
lemma zero_mem_posCantor : (0 : ℝ) ∈ posCantor := by
  simpa using stageLeft_mem_posCantor 0 Fin.elim0

/-- `1` belongs to `posCantor`. -/
lemma one_mem_posCantor : (1 : ℝ) ∈ posCantor := by
  simpa [stageRight] using stageRight_mem_posCantor 0 Fin.elim0

/-! ### Symmetric fat Cantor set, topology, and Lebesgue measure -/

/-- Symmetric fat Cantor set on `[-1, 1]`: `posCantor ∪ Neg.neg '' posCantor`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fatCantorSet : Set ℝ := posCantor ∪ Neg.neg '' posCantor

/-- Definitional unfolding of `fatCantorSet`. -/
lemma fatCantorSet_def : fatCantorSet = posCantor ∪ Neg.neg '' posCantor := rfl

/-- Membership characterization for `fatCantorSet`. -/
@[simp, grind =] lemma mem_fatCantorSet_iff {x : ℝ} :
    x ∈ fatCantorSet ↔ x ∈ posCantor ∨ -x ∈ posCantor := by
  simp only [fatCantorSet, Set.mem_union, Set.mem_image]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using Or.inr hy,
    fun h ↦ h.elim Or.inl fun hx ↦ Or.inr ⟨-x, hx, neg_neg x⟩⟩

/-- Symmetry of `fatCantorSet` under negation. -/
lemma neg_mem_fatCantorSet_iff {x : ℝ} : -x ∈ fatCantorSet ↔ x ∈ fatCantorSet := by
  simp [mem_fatCantorSet_iff, or_comm]

/-- `posCantor` is contained in `fatCantorSet`. -/
lemma posCantor_subset_fatCantorSet : posCantor ⊆ fatCantorSet :=
  fun _ hx ↦ mem_fatCantorSet_iff.2 (Or.inl hx)

/-- `fatCantorSet` is closed in `ℝ`. -/
theorem isClosed_fatCantorSet : IsClosed fatCantorSet := by
  have himg : Neg.neg '' posCantor = Neg.neg ⁻¹' posCantor := by ext x; simp
  rw [fatCantorSet, himg]
  exact isClosed_posCantor.union (isClosed_posCantor.preimage continuous_neg)

/-- `0` belongs to `fatCantorSet`. -/
theorem zero_mem_fatCantorSet : (0 : ℝ) ∈ fatCantorSet :=
  posCantor_subset_fatCantorSet zero_mem_posCantor

/-- `fatCantorSet` is contained in `[-1, 1]`. -/
theorem fatCantorSet_subset_Icc : fatCantorSet ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hx ↦ by
  rcases mem_fatCantorSet_iff.1 hx with h | h
  · have h01 := posCantor_subset_Icc h; exact ⟨by linarith [h01.1], h01.2⟩
  · have h01 := posCantor_subset_Icc h; exact ⟨by linarith [h01.2], by linarith [h01.1]⟩

/-- Predicate identifying the bounded complementary open gaps `(a, b)` of `fatCantorSet`:
either `(gapLeft n w, gapRight n w)` or `(-gapRight n w, -gapLeft n w)`. -/
@[nolint defsWithUnderscore] def IsComplementaryGap (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → Bool),
    (a = gapLeft n w ∧ b = gapRight n w) ∨ (a = -gapRight n w ∧ b = -gapLeft n w)

/-- Positive-side gap intervals satisfy `IsComplementaryGap`. -/
lemma isComplementaryGap_pos (n : ℕ) (w : Fin n → Bool) :
    IsComplementaryGap (gapLeft n w) (gapRight n w) := ⟨n, w, Or.inl ⟨rfl, rfl⟩⟩

/-- Negated gap intervals satisfy `IsComplementaryGap`. -/
lemma isComplementaryGap_neg (n : ℕ) (w : Fin n → Bool) :
    IsComplementaryGap (-gapRight n w) (-gapLeft n w) := ⟨n, w, Or.inr ⟨rfl, rfl⟩⟩

private lemma isComplementaryGap_neg_symm {a b : ℝ} (h : IsComplementaryGap a b) :
    IsComplementaryGap (-b) (-a) := by
  rcases h with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact isComplementaryGap_neg n w
  · simp only [neg_neg]; exact isComplementaryGap_pos n w

/-- Endpoints of every complementary gap satisfy `a < b`. -/
lemma IsComplementaryGap.lt {a b : ℝ} (h : IsComplementaryGap a b) : a < b := by
  rcases h with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact gapLeft_lt_gapRight n w
  · exact neg_lt_neg (gapLeft_lt_gapRight n w)

/-- The left endpoint of every complementary gap lies in `fatCantorSet`. -/
lemma IsComplementaryGap.left_mem {a b : ℝ} (h : IsComplementaryGap a b) : a ∈ fatCantorSet := by
  rcases h with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact posCantor_subset_fatCantorSet (gapLeft_mem_posCantor n w)
  · exact neg_mem_fatCantorSet_iff.2 (posCantor_subset_fatCantorSet (gapRight_mem_posCantor n w))

/-- The right endpoint of every complementary gap lies in `fatCantorSet`. -/
lemma IsComplementaryGap.right_mem {a b : ℝ} (h : IsComplementaryGap a b) : b ∈ fatCantorSet := by
  rcases h with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact posCantor_subset_fatCantorSet (gapRight_mem_posCantor n w)
  · exact neg_mem_fatCantorSet_iff.2 (posCantor_subset_fatCantorSet (gapLeft_mem_posCantor n w))

/-- Every complementary open gap lies strictly inside `(-1, 1)`. -/
lemma IsComplementaryGap.Ioo_subset_Ioo {a b : ℝ} (h : IsComplementaryGap a b) :
    Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1 := by
  rcases h with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (gapInterval_subset_Ioo_zero_one n w).trans (Set.Ioo_subset_Ioo_left (by norm_num))
  · intro x hx
    have h01 := gapInterval_subset_Ioo_zero_one n w (⟨by linarith [hx.2], by linarith [hx.1]⟩ :
      -x ∈ gapInterval n w)
    exact ⟨by linarith [h01.2], by linarith [h01.1]⟩

/-- Every complementary open gap is disjoint from `fatCantorSet`. -/
lemma IsComplementaryGap.disjoint_fatCantorSet {a b : ℝ} (h : IsComplementaryGap a b) :
    Disjoint (Set.Ioo a b) fatCantorSet := by
  refine Set.disjoint_left.2 fun x hx hfc ↦ ?_
  rcases h with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hpos := (gapInterval_subset_Ioo_zero_one n w hx).1
    rcases mem_fatCantorSet_iff.1 hfc with hpc | hpc
    · exact (mem_posCantor_iff.1 hpc).2 n w hx
    · linarith [(posCantor_subset_Icc hpc).1]
  · have hneg : -x ∈ gapInterval n w := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hpos := (gapInterval_subset_Ioo_zero_one n w hneg).1
    rcases mem_fatCantorSet_iff.1 hfc with hpc | hpc
    · linarith [(posCantor_subset_Icc hpc).1]
    · exact (mem_posCantor_iff.1 hpc).2 n w hneg

/-- Every complementary open gap is contained in `(-1, 1) \ fatCantorSet`. -/
lemma IsComplementaryGap.Ioo_subset_sdiff {a b : ℝ} (h : IsComplementaryGap a b) :
    Set.Ioo a b ⊆ Set.Ioo (-1 : ℝ) 1 \ fatCantorSet :=
  fun _ hx ↦ ⟨h.Ioo_subset_Ioo hx, Set.disjoint_left.1 h.disjoint_fatCantorSet hx⟩

/-- Every point `x ∈ fatCantorSet ∩ (-r, r)` is approximated arbitrarily closely by endpoints
`a, b ∈ fatCantorSet` of a complementary gap `(a, b) ⊆ (-r, r) ∩ (x - δ, x + δ) \ fatCantorSet`.
-/
theorem exists_gap_mem_of_mem_fatCantorSet_inter_Ioo {x r δ : ℝ} (hx : x ∈ fatCantorSet)
    (hxr : x ∈ Set.Ioo (-r) r) (hδ : 0 < δ) :
    ∃ a b : ℝ, IsComplementaryGap a b ∧ a < b ∧ a ∈ fatCantorSet ∧ b ∈ fatCantorSet ∧
      Set.Icc a b ⊆ Set.Ioo (-r) r ∩ Set.Ioo (x - δ) (x + δ) ∧
      Set.Ioo a b ⊆ Set.Ioo (-1) 1 \ fatCantorSet := by
  have hpos_aux : ∀ {y : ℝ}, y ∈ posCantor → y ∈ Set.Ioo (-r) r →
      ∃ a b : ℝ, IsComplementaryGap a b ∧
        Set.Icc a b ⊆ Set.Ioo (-r) r ∩ Set.Ioo (y - δ) (y + δ) := by
    intro y hy hyr
    obtain ⟨n, hn⟩ := exists_stageLen_lt (lt_min hδ (sub_pos.2 hyr.2))
    rw [posCantor_eq_iInter_stageSet] at hy
    obtain ⟨w, hw⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hy n)
    refine ⟨gapLeft n w, gapRight n w, isComplementaryGap_pos n w, fun t ht ↦ ?_⟩
    have hL := stageLeft_lt_gapLeft n w; have hR := gapRight_lt_stageRight n w
    have h0L := stageLeft_nonneg n w; have hlen : stageRight n w - stageLeft n w = stageLen n := by
      simp [stageRight]
    have hn1 := lt_of_lt_of_le hn (min_le_left _ _)
    have hn2 := lt_of_lt_of_le hn (min_le_right _ _)
    exact ⟨⟨by linarith [ht.1, hyr.1, hyr.2], by linarith [ht.2, hw.1]⟩,
      ⟨by linarith [ht.1, hw.2], by linarith [ht.2, hw.1]⟩⟩
  rcases mem_fatCantorSet_iff.1 hx with h | h
  · obtain ⟨a, b, hgap, hsub⟩ := hpos_aux h hxr
    exact ⟨a, b, hgap, hgap.lt, hgap.left_mem, hgap.right_mem, hsub, hgap.Ioo_subset_sdiff⟩
  · obtain ⟨a₀, b₀, hgap₀, hsub₀⟩ := hpos_aux h ⟨by linarith [hxr.2], by linarith [hxr.1]⟩
    have hgap := isComplementaryGap_neg_symm hgap₀
    refine ⟨-b₀, -a₀, hgap, hgap.lt, hgap.left_mem, hgap.right_mem, fun t ht ↦ ?_,
      hgap.Ioo_subset_sdiff⟩
    have hnt : -t ∈ Set.Ioo (-r) r ∩ Set.Ioo (-x - δ) (-x + δ) :=
      hsub₀ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨⟨by linarith [hnt.1.2], by linarith [hnt.1.1]⟩,
      ⟨by linarith [hnt.2.2], by linarith [hnt.2.1]⟩⟩

/-- Every point `x ∈ fatCantorSet` has complementary open gaps `(a, b) ⊆ (-1, 1) ∩ (x - δ, x + δ)`
with endpoints `a, b ∈ fatCantorSet`. -/
theorem exists_gap_mem_of_mem_fatCantorSet {x δ : ℝ} (hx : x ∈ fatCantorSet) (hδ : 0 < δ) :
    ∃ a b : ℝ, IsComplementaryGap a b ∧ a < b ∧ a ∈ fatCantorSet ∧ b ∈ fatCantorSet ∧
      Set.Ioo a b ⊆ Set.Ioo (-1) 1 ∩ Set.Ioo (x - δ) (x + δ) ∧
      Set.Ioo a b ⊆ Set.Ioo (-1) 1 \ fatCantorSet := by
  obtain ⟨a, b, hgap, hlt, ha, hb, hIcc, hsdiff⟩ := exists_gap_mem_of_mem_fatCantorSet_inter_Ioo hx
    (⟨by linarith [(fatCantorSet_subset_Icc hx).1], by linarith [(fatCantorSet_subset_Icc hx).2]⟩ :
      x ∈ Set.Ioo (-2 : ℝ) 2) hδ
  exact ⟨a, b, hgap, hlt, ha, hb,
    fun _ ht ↦ ⟨hgap.Ioo_subset_Ioo ht, (hIcc (Set.Ioo_subset_Icc_self ht)).2⟩, hsdiff⟩

/-- `fatCantorSet` has no isolated points. -/
theorem exists_ne_mem_fatCantorSet_of_mem {x δ : ℝ} (hx : x ∈ fatCantorSet) (hδ : 0 < δ) :
    ∃ y ∈ fatCantorSet, y ≠ x ∧ y ∈ Set.Ioo (x - δ) (x + δ) := by
  obtain ⟨a, b, _, hlt, ha, hb, hIcc, _⟩ := exists_gap_mem_of_mem_fatCantorSet_inter_Ioo hx
    (⟨by linarith [(fatCantorSet_subset_Icc hx).1], by linarith [(fatCantorSet_subset_Icc hx).2]⟩ :
      x ∈ Set.Ioo (-2 : ℝ) 2) hδ
  by_cases hxa : x = a
  · exact ⟨b, hb, ne_of_gt (hxa ▸ hlt), (hIcc ⟨hlt.le, le_rfl⟩).2⟩
  · exact ⟨a, ha, Ne.symm hxa, (hIcc ⟨le_rfl, hlt.le⟩).2⟩

/-- `fatCantorSet` is a perfect subset of `ℝ` (closed and dense-in-itself). -/
theorem perfect_fatCantorSet : Perfect fatCantorSet := by
  refine ⟨isClosed_fatCantorSet, preperfect_iff_nhds.2 fun x hx U hU ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨y, hy, hne, hyIoo⟩ := exists_ne_mem_fatCantorSet_of_mem hx hδ
  rw [Real.ball_eq_Ioo] at hball; exact ⟨y, ⟨hball hyIoo, hy⟩, hne⟩

/-- `fatCantorSet` has empty interior (`interior fatCantorSet = ∅`). -/
theorem interior_fatCantorSet_eq_empty : interior fatCantorSet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨a, b, _, hlt, _, _, hIoo, hsdiff⟩ :=
    exists_gap_mem_of_mem_fatCantorSet (interior_subset hx) hδ
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  exact (hsdiff hmid).2 (hball (hIoo hmid).2)

/-- The complement `fatCantorSetᶜ` is dense in `ℝ`. -/
theorem dense_compl_fatCantorSet : Dense (fatCantorSetᶜ) :=
  interior_eq_empty_iff_dense_compl.1 interior_fatCantorSet_eq_empty

private def restrictWord {n k : ℕ} (h : n ≤ k) (v : Fin k → Bool) : Fin n → Bool :=
  fun i ↦ v (Fin.castLE h i)
private lemma stageInterval_subset_restrictWord (n j : ℕ) (v : Fin (n + j) → Bool) :
    stageInterval (n + j) v ⊆ stageInterval n (restrictWord (Nat.le_add_right n j) v) := by
  induction j with
  | zero => rw [show restrictWord (Nat.le_add_right n 0) v = v from by ext; rfl]; exact Subset.rfl
  | succ j ih =>
    rw [show restrictWord (Nat.le_add_right n (j + 1)) v =
      restrictWord (Nat.le_add_right n j) (Fin.init v) from by ext; rfl]
    exact (stageInterval_subset_parent (n + j) v).trans (ih (Fin.init v))
private lemma stageInterval_diff_posCantor_subset (n : ℕ) (w : Fin n → Bool) :
    stageInterval n w \ posCantor ⊆
      ⋃ (j : ℕ) (u : Fin j → Bool), gapInterval (n + j) (Fin.append w u) := by
  intro x ⟨hxw, hxpc⟩
  have hgap : ∃ k v, x ∈ gapInterval k v := by
    by_contra hnone; push Not at hnone
    exact hxpc (mem_posCantor_iff.2 ⟨stageInterval_subset_Icc n w hxw, hnone⟩)
  obtain ⟨k, v, hxv⟩ := hgap
  have hnk : n ≤ k := by
    by_contra hk
    have hst : x ∈ stageSet (k + 1) := stageSet_antitone (by omega) (Set.mem_iUnion.2 ⟨w, hxw⟩)
    rw [stageSet_succ_eq_diff] at hst; exact hst.2 (Set.mem_iUnion.2 ⟨v, hxv⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  have hres : restrictWord (Nat.le_add_right n j) v = w := by
    by_contra hne
    exact (stageInterval_disjoint_of_ne hne).le_bot
      ⟨stageInterval_subset_restrictWord n j v (gapInterval_subset_stageInterval (n + j) v hxv),
        hxw⟩
  let u : Fin j → Bool := fun i ↦ v (Fin.natAdd n i)
  have happ : Fin.append w u = v := by
    ext i; refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i
    · rw [Fin.append_left, show Fin.castAdd j i₀ = Fin.castLE (Nat.le_add_right n j) i₀ from
        Fin.ext rfl, ← hres]; rfl
    · rw [Fin.append_right]
  exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨u, happ.symm ▸ hxv⟩⟩

/-- Measure lower bound on each stage-`n` closed interval:
`(2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ volume (posCantor ∩ stageInterval n w)`. -/
lemma volume_posCantor_inter_stageInterval (n : ℕ) (w : Fin n → Bool) :
    ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) ≤ volume (posCantor ∩ stageInterval n w) := by
  classical
  have h2 : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h4 : ENNReal.ofReal (4⁻¹ : ℝ) = (4⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h42 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hvol_st : volume (stageInterval n w) =
      (2⁻¹ : ℝ≥0∞) ^ (n + 1) + 2⁻¹ * (4⁻¹ : ℝ≥0∞) ^ n := by
    rw [stageInterval, Real.volume_Icc, stageRight, add_sub_cancel_left, stageLen,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num), h2, h4]
  have hvol_diff : volume (stageInterval n w \ posCantor) ≤ 2⁻¹ * (4⁻¹ : ℝ≥0∞) ^ n := by
    refine (measure_mono (stageInterval_diff_posCantor_subset n w)).trans
      ((measure_iUnion_le _).trans ?_)
    calc
      ∑' j : ℕ, volume (⋃ u : Fin j → Bool, gapInterval (n + j) (Fin.append w u))
        ≤ ∑' j : ℕ, ∑' u : Fin j → Bool, volume (gapInterval (n + j) (Fin.append w u)) :=
          tsum_le_tsum fun j ↦ measure_iUnion_le _
      _ = ∑' j : ℕ, (4⁻¹ * (4⁻¹ : ℝ≥0∞) ^ n) * (2⁻¹ : ℝ≥0∞) ^ j := tsum_congr fun j ↦ by
          have hgap : ∀ u : Fin j → Bool,
              volume (gapInterval (n + j) (Fin.append w u)) = (4⁻¹ : ℝ≥0∞) ^ (n + j + 1) :=
            fun u ↦ by rw [gapInterval, Real.volume_Ioo, gapRight_sub_gapLeft, gapLen,
              ENNReal.ofReal_pow (by norm_num), h4]
          simp_rw [hgap, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [pow_succ, pow_add, show (2 : ℝ≥0∞) ^ j * ((4⁻¹ : ℝ≥0∞) ^ n * (4⁻¹ : ℝ≥0∞) ^ j * 4⁻¹)
            = 4⁻¹ * (4⁻¹ : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ j * (4⁻¹ : ℝ≥0∞) ^ j) from by ac_rfl,
            ← mul_pow, h42]
      _ = 2⁻¹ * (4⁻¹ : ℝ≥0∞) ^ n := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_assoc,
            mul_comm ((4⁻¹ : ℝ≥0∞) ^ n) 2, ← mul_assoc, mul_comm (4⁻¹ : ℝ≥0∞) 2, h42]
  have hcov : stageInterval n w ⊆
      (posCantor ∩ stageInterval n w) ∪ (stageInterval n w \ posCantor) := fun x hx ↦
    if hpc : x ∈ posCantor then Or.inl ⟨hpc, hx⟩ else Or.inr ⟨hx, hpc⟩
  exact ENNReal.le_of_add_le_add_right
    (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp)))
    (hvol_st ▸ (measure_mono hcov).trans ((measure_union_le _ _).trans
      (add_le_add_right hvol_diff _)))
private lemma stageLeft_const_false (n : ℕ) : stageLeft n (fun _ ↦ false) = 0 := by
  induction n with | zero => rfl | succ n ih =>
    change stageLeft (n + 1) (fun _ ↦ false) = 0
    rw [stageLeft_succ]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
/-- Every open neighborhood `(-δ, δ)` of `0` meets `fatCantorSet` in strictly positive Lebesgue
measure. -/
theorem volume_fatCantorSet_inter_Ioo_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < (volume : Measure ℝ) (fatCantorSet ∩ Set.Ioo (-δ) δ) := by
  obtain ⟨n, hn⟩ := exists_stageLen_lt hδ
  let w : Fin n → Bool := fun _ ↦ false
  have hsub : posCantor ∩ stageInterval n w ⊆ fatCantorSet ∩ Set.Ioo (-δ) δ := by
    intro x ⟨hpc, hxw⟩
    refine ⟨posCantor_subset_fatCantorSet hpc, ?_⟩
    have hL : stageLeft n w = 0 := stageLeft_const_false n
    have hR : stageRight n w = stageLen n := by simp [stageRight, hL]
    rw [stageInterval, hL, hR] at hxw; exact ⟨by linarith [hxw.1], by linarith [hxw.2]⟩
  exact lt_of_lt_of_le (ENNReal.pow_pos (by simp) _)
    ((volume_posCantor_inter_stageInterval n w).trans (measure_mono hsub))

/-! ### Unit smooth bump and global `fatBump` -/

/-- Standard $C^\infty$ bump function supported on `(0, 1)`:
`unitBump t = expNegInvGlue t * expNegInvGlue (1 - t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitBump (t : ℝ) : ℝ := expNegInvGlue t * expNegInvGlue (1 - t)

/-- Definitional unfolding of `unitBump`. -/
lemma unitBump_def (t : ℝ) : unitBump t = expNegInvGlue t * expNegInvGlue (1 - t) := rfl

/-- `unitBump` is smooth of arbitrary order. -/
@[fun_prop] lemma contDiff_unitBump {n : ℕ∞} : ContDiff ℝ n unitBump :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- `unitBump` is everywhere nonnegative. -/
lemma unitBump_nonneg (t : ℝ) : 0 ≤ unitBump t :=
  mul_nonneg (expNegInvGlue.nonneg t) (expNegInvGlue.nonneg (1 - t))

/-- `unitBump 0 = 0`. -/
@[simp] lemma unitBump_zero : unitBump 0 = 0 := by simp [unitBump]

/-- `unitBump 1 = 0`. -/
@[simp] lemma unitBump_one : unitBump 1 = 0 := by simp [unitBump]

/-- `unitBump t = 0` if and only if `t ∉ (0, 1)`. -/
@[simp, grind =] lemma unitBump_eq_zero_iff {t : ℝ} :
    unitBump t = 0 ↔ t ∉ Set.Ioo (0 : ℝ) 1 := by
  rw [unitBump, mul_eq_zero, expNegInvGlue.zero_iff_nonpos, expNegInvGlue.zero_iff_nonpos,
    sub_nonpos, Set.mem_Ioo, not_and_or, not_lt, not_lt]

/-- `0 < unitBump t` if and only if `t ∈ (0, 1)`. -/
@[simp, grind =] lemma unitBump_pos_iff {t : ℝ} :
    0 < unitBump t ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [← not_iff_not, not_lt, le_iff_lt_or_eq]
  simp only [(unitBump_nonneg t).not_gt, false_or, unitBump_eq_zero_iff]

/-- Reflection symmetry `unitBump (1 - t) = unitBump t`. -/
lemma unitBump_symm (t : ℝ) : unitBump (1 - t) = unitBump t := by simp [unitBump, mul_comm]

private lemma unitBump_eq_exp_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    unitBump t = Real.exp (-t⁻¹ - (1 - t)⁻¹) := by
  have h1 : expNegInvGlue t = Real.exp (-t⁻¹) := by simp [expNegInvGlue, ht.1.not_ge]
  have h2 : expNegInvGlue (1 - t) = Real.exp (-(1 - t)⁻¹) := by
    simp [expNegInvGlue, (sub_pos.2 ht.2).not_ge]
  rw [unitBump, h1, h2, ← Real.exp_add, ← sub_eq_add_neg]

/-- `unitBump` is strictly increasing on `[0, 1 / 2]`. -/
lemma unitBump_strictMonoOn : StrictMonoOn unitBump (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁pos
  · rw [unitBump_zero]; exact unitBump_pos_iff.2 ⟨hlt, by linarith [ht₂.2]⟩
  · have hIoo₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₁pos, by linarith [ht₁.2]⟩
    have hIoo₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₁pos.trans hlt, by linarith [ht₂.2]⟩
    have hinv_sum : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 → u⁻¹ + (1 - u)⁻¹ = (u * (1 - u))⁻¹ :=
      fun {u} hu ↦ by
        have hne1 : u ≠ 0 := hu.1.ne'; have hne2 : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
        field_simp; ring
    have hprod_lt : t₁ * (1 - t₁) < t₂ * (1 - t₂) := by
      have hdiff : t₂ * (1 - t₂) - t₁ * (1 - t₁) = (t₂ - t₁) * (1 - t₁ - t₂) := by ring
      linarith [mul_pos (sub_pos.2 hlt) (by linarith [ht₂.2] : 0 < 1 - t₁ - t₂)]
    rw [unitBump_eq_exp_of_mem_Ioo hIoo₁, unitBump_eq_exp_of_mem_Ioo hIoo₂, Real.exp_lt_exp]
    linarith [inv_strictAnti₀ (mul_pos ht₁pos (sub_pos.2 hIoo₁.2)) hprod_lt,
      hinv_sum hIoo₁, hinv_sum hIoo₂]

/-- `unitBump` is strictly decreasing on `[1 / 2, 1]`. -/
lemma unitBump_strictAntiOn : StrictAntiOn unitBump (Set.Icc (1 / 2 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [← unitBump_symm t₁, ← unitBump_symm t₂]
  exact unitBump_strictMonoOn ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩ (by linarith)

/-- Positive weight `(n !)⁻¹` scaling stage-`n` gap bumps. -/
@[nolint defsWithUnderscore] noncomputable def gapScale (n : ℕ) : ℝ := (Nat.factorial n : ℝ)⁻¹
private lemma gapScale_pos (n : ℕ) : 0 < gapScale n := by dsimp [gapScale]; positivity

/-- Smooth bump function supported on the single positive gap `gapInterval n w`. -/
@[nolint defsWithUnderscore] noncomputable def gapBump (n : ℕ) (w : Fin n → Bool) (x : ℝ) : ℝ :=
  gapScale n * unitBump ((x - gapLeft n w) / gapLen n)
private lemma contDiff_gapBump (n : ℕ) (w : Fin n → Bool) {m : ℕ∞} :
    ContDiff ℝ m (gapBump n w) :=
  contDiff_const.mul
    (contDiff_unitBump.comp ((contDiff_id.sub contDiff_const).div_const (gapLen n)))
private lemma gapBump_nonneg (n : ℕ) (w : Fin n → Bool) (x : ℝ) : 0 ≤ gapBump n w x :=
  mul_nonneg (gapScale_pos n).le (unitBump_nonneg _)
private lemma gapBump_eq_zero_of_notMem {n : ℕ} {w : Fin n → Bool} {x : ℝ}
    (hx : x ∉ gapInterval n w) : gapBump n w x = 0 := by
  have hnot : (x - gapLeft n w) / gapLen n ∉ Set.Ioo (0 : ℝ) 1 := fun hmem ↦ by
    have hpos : 0 < gapLen n := gapLen_pos n
    exact hx ⟨by linarith [(lt_div_iff₀ hpos).1 hmem.1],
      by linarith [(div_lt_iff₀ hpos).1 hmem.2, gapRight_sub_gapLeft n w]⟩
  simp [gapBump, unitBump_eq_zero_iff.2 hnot]

/-- Sum of all positive-side gap bumps across all stages `n` and words `w : Fin n → Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def posGapSum (x : ℝ) : ℝ := ∑' n : ℕ, ∑ w : Fin n → Bool, gapBump n w x
private lemma posGapSum_nonneg (x : ℝ) : 0 ≤ posGapSum x :=
  tsum_nonneg fun n ↦ Finset.sum_nonneg fun w _ ↦ gapBump_nonneg n w x
private lemma posGapSum_eq_zero_of_notMem {x : ℝ}
    (hx : ∀ (n : ℕ) (w : Fin n → Bool), x ∉ gapInterval n w) : posGapSum x = 0 := by
  have hzero : ∀ (n : ℕ) (w : Fin n → Bool), gapBump n w x = 0 :=
    fun n w ↦ gapBump_eq_zero_of_notMem (hx n w)
  simp [posGapSum, hzero]
private lemma posGapSum_eq_gapBump {n : ℕ} {w : Fin n → Bool} {x : ℝ} (hx : x ∈ gapInterval n w) :
    posGapSum x = gapBump n w x := by
  have hother : ∀ (m : ℕ), m ≠ n → (∑ u : Fin m → Bool, gapBump m u x) = 0 := fun m hm ↦
    Finset.sum_eq_zero fun u _ ↦ gapBump_eq_zero_of_notMem (Set.disjoint_left.1
      (gapInterval_disjoint_of_ne (n₁ := n) (n₂ := m) (w₁ := w) (w₂ := u)
        (by intro heq; cases heq; exact hm rfl)) hx)
  have hsame : (∑ u : Fin n → Bool, gapBump n u x) = gapBump n w x :=
    Finset.sum_eq_single w (fun u _ hu ↦ gapBump_eq_zero_of_notMem (Set.disjoint_left.1
      (gapInterval_disjoint_of_ne (n₁ := n) (n₂ := n) (w₁ := w) (w₂ := u)
        (by intro heq; exact hu (eq_of_heq (Sigma.ext_iff.1 heq).2).symm)) hx)) (by simp)
  rw [posGapSum, tsum_eq_single n hother, hsame]
private noncomputable def unitBumpDerivBound (k : ℕ) : ℝ :=
  sSup ((fun t ↦ ‖iteratedDeriv k unitBump t‖) '' Set.Icc (0 : ℝ) 1)
private lemma norm_iteratedDeriv_unitBump_le (k : ℕ) (t : ℝ) :
    ‖iteratedDeriv k unitBump t‖ ≤ unitBumpDerivBound k := by
  have hbdd : BddAbove ((fun s ↦ ‖iteratedDeriv k unitBump s‖) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image
      ((contDiff_unitBump (n := (⊤ : ℕ∞))).continuous_iteratedDeriv k (by simp)).norm.continuousOn
  have hnonneg : 0 ≤ unitBumpDerivBound k :=
    le_trans (norm_nonneg _) (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  rcases lt_or_ge t 0 with ht0 | ht0
  · have heq : Set.EqOn unitBump (fun _ ↦ (0 : ℝ)) (Set.Iio 0) :=
      fun s hs ↦ unitBump_eq_zero_iff.2 fun h ↦ lt_asymm hs h.1
    simp [heq.iteratedDeriv_of_isOpen isOpen_Iio k ht0, hnonneg]
  · rcases le_or_gt t 1 with ht1 | ht1
    · exact le_csSup hbdd ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · have heq : Set.EqOn unitBump (fun _ ↦ (0 : ℝ)) (Set.Ioi 1) :=
        fun s hs ↦ unitBump_eq_zero_iff.2 fun h ↦ lt_asymm hs h.2
      simp [heq.iteratedDeriv_of_isOpen isOpen_Ioi k ht1, hnonneg]
private lemma norm_iteratedDeriv_gapBump_le (k n : ℕ) (w : Fin n → Bool) (x : ℝ) :
    ‖iteratedDeriv k (gapBump n w) x‖ ≤
      gapScale n * ((4 : ℝ) ^ k) ^ (n + 1) * unitBumpDerivBound k := by
  have hfun : gapBump n w =
      fun z ↦ gapScale n * (fun y ↦ unitBump ((gapLen n)⁻¹ * y)) (z - gapLeft n w) := by
    ext z; simp [gapBump, div_eq_inv_mul]
  have hsub := congrFun
    (iteratedDeriv_comp_sub_const k (fun y ↦ unitBump ((gapLen n)⁻¹ * y)) (gapLeft n w)) x
  rw [hfun, iteratedDeriv_const_mul_field, hsub, iteratedDeriv_comp_const_mul contDiff_unitBump,
    show (gapLen n)⁻¹ = (4 : ℝ) ^ (n + 1) from by simp [gapLen, inv_pow], norm_mul, norm_mul,
    norm_pow, Real.norm_of_nonneg (gapScale_pos n).le,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ (n + 1)),
    show ((4 : ℝ) ^ (n + 1)) ^ k = ((4 : ℝ) ^ k) ^ (n + 1) from by
      rw [← pow_mul, ← pow_mul, mul_comm], ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_unitBump_le k _) (mul_nonneg
    (gapScale_pos n).le (pow_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k) (n + 1)))
private lemma contDiff_posGapSum : ContDiff ℝ (⊤ : ℕ∞) posGapSum := by
  let v : ℕ → ℕ → ℝ := fun k n ↦
    (unitBumpDerivBound k * (4 : ℝ) ^ k) * ((2 * (4 : ℝ) ^ k) ^ n / (Nat.factorial n : ℝ))
  refine contDiff_tsum (v := v) (fun n ↦ ContDiff.sum fun w _ ↦ contDiff_gapBump n w)
    (fun k _ ↦ (Real.summable_pow_div_factorial (2 * (4 : ℝ) ^ k)).mul_left _) fun k n x _ ↦ ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_fun_sum fun w _ ↦ (contDiff_gapBump n w).contDiffAt]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ ↦
    norm_iteratedDeriv_gapBump_le k n w x).trans_eq ?_)
  simp [Finset.sum_const, nsmul_eq_mul, v, gapScale, pow_succ', mul_pow, div_eq_mul_inv]; ring

/-- Global $C^\infty$ nonnegative bump function vanishing precisely on `fatCantorSet`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fatBump (x : ℝ) : ℝ :=
  expNegInvGlue (-1 - x) + expNegInvGlue (x - 1) + posGapSum x + posGapSum (-x)

/-- Definitional unfolding of `fatBump`. -/
lemma fatBump_def (x : ℝ) : fatBump x =
    expNegInvGlue (-1 - x) + expNegInvGlue (x - 1) + posGapSum x + posGapSum (-x) := rfl

/-- `fatBump` is an even function (`fatBump (-x) = fatBump x`). -/
@[simp] lemma fatBump_neg (x : ℝ) : fatBump (-x) = fatBump x := by
  have h1 : -1 - -x = x - 1 := by ring
  have h2 : -x - 1 = -1 - x := by ring
  simp only [fatBump, h1, h2, neg_neg]; ring

/-- `fatBump` is $C^\infty$ on `ℝ`. -/
theorem contDiff_fatBump : ContDiff ℝ (⊤ : ℕ∞) fatBump :=
  (((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).add
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))).add
    contDiff_posGapSum).add (contDiff_posGapSum.comp contDiff_neg)

/-- `fatBump` is everywhere nonnegative. -/
theorem fatBump_nonneg (x : ℝ) : 0 ≤ fatBump x := add_nonneg (add_nonneg
  (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) (posGapSum_nonneg x))
  (posGapSum_nonneg (-x))
private lemma posGapSum_neg_eq_zero {x : ℝ} (hx : 0 ≤ x) : posGapSum (-x) = 0 :=
  posGapSum_eq_zero_of_notMem fun n w hmem ↦ by
    linarith [(gapInterval_subset_Ioo_zero_one n w hmem).1, hx]
private lemma fatBump_eq_zero_of_mem_posCantor {x : ℝ} (hx : x ∈ posCantor) : fatBump x = 0 := by
  obtain ⟨hx01, hnogap⟩ := mem_posCantor_iff.1 hx
  rw [fatBump, expNegInvGlue.zero_of_nonpos (by linarith [hx01.1]),
    expNegInvGlue.zero_of_nonpos (by linarith [hx01.2]), posGapSum_eq_zero_of_notMem hnogap,
    posGapSum_neg_eq_zero hx01.1]; ring
private lemma fatBump_eq_gapBump_on_Icc {n : ℕ} {w : Fin n → Bool} {x : ℝ}
    (hx : x ∈ Set.Icc (gapLeft n w) (gapRight n w)) : fatBump x = gapBump n w x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxL
  · rw [fatBump_eq_zero_of_mem_posCantor (gapLeft_mem_posCantor n w),
      gapBump_eq_zero_of_notMem (by simp [gapInterval])]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxR
    · rw [fatBump_eq_zero_of_mem_posCantor (gapRight_mem_posCantor n w),
        gapBump_eq_zero_of_notMem (by simp [gapInterval])]
    · have hgap : x ∈ gapInterval n w := ⟨hxL, hxR⟩
      have h01 := gapInterval_subset_Ioo_zero_one n w hgap
      rw [fatBump, expNegInvGlue.zero_of_nonpos (by linarith [h01.1]),
        expNegInvGlue.zero_of_nonpos (by linarith [h01.2]), posGapSum_eq_gapBump hgap,
        posGapSum_neg_eq_zero h01.1.le]; ring

/-- `fatBump x = 0` if and only if `x ∈ fatCantorSet`. -/
theorem fatBump_eq_zero_iff (x : ℝ) : fatBump x = 0 ↔ x ∈ fatCantorSet := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → (fatBump y = 0 ↔ y ∈ fatCantorSet) by
    rcases le_or_gt 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← fatBump_neg x, ← neg_mem_fatCantorSet_iff]; exact hnonneg (-x) (by linarith)
  intro y hy0; refine ⟨fun hzero ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hnot
    rcases lt_or_ge 1 y with hy1 | hy1
    · have hpos := expNegInvGlue.pos_of_pos (by linarith : 0 < y - 1)
      have hge : 0 < fatBump y := by
        dsimp [fatBump]
        linarith [expNegInvGlue.nonneg (-1 - y), posGapSum_nonneg y, posGapSum_nonneg (-y)]
      exact hge.ne' hzero
    · have hgap : ∃ n w, y ∈ gapInterval n w := by
        by_contra hnone; push Not at hnone
        exact hnot (posCantor_subset_fatCantorSet (mem_posCantor_iff.2 ⟨⟨hy0, hy1⟩, hnone⟩))
      obtain ⟨n, w, hynw⟩ := hgap
      have heq := fatBump_eq_gapBump_on_Icc (Set.Ioo_subset_Icc_self hynw)
      have hpos : 0 < gapBump n w y := mul_pos (gapScale_pos n) (unitBump_pos_iff.2
        ⟨div_pos (sub_pos.2 hynw.1) (gapLen_pos n),
          (div_lt_one (gapLen_pos n)).2 (by linarith [hynw.2, gapRight_sub_gapLeft n w])⟩)
      linarith
  · exact (mem_fatCantorSet_iff.1 hy).elim fatBump_eq_zero_of_mem_posCantor
      fun h ↦ by rw [← fatBump_neg y]; exact fatBump_eq_zero_of_mem_posCantor h

/-- `0 < fatBump x` if and only if `x ∉ fatCantorSet`. -/
@[simp, grind =] theorem fatBump_pos_iff (x : ℝ) : 0 < fatBump x ↔ x ∉ fatCantorSet := by
  rw [← not_iff_not, not_lt, le_iff_lt_or_eq]
  simp only [(fatBump_nonneg x).not_gt, false_or, fatBump_eq_zero_iff, not_not]

/-- On every complementary closed gap `[a, b]`, `fatBump` equals a positive constant multiple of
`unitBump ((x - a) / (b - a))`. -/
theorem fatBump_eq_on_gap {a b : ℝ} (hgap : IsComplementaryGap a b) :
    ∃ c > 0, ∀ x ∈ Set.Icc a b, fatBump x = c * unitBump ((x - a) / (b - a)) := by
  rcases hgap with ⟨n, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨gapScale n, gapScale_pos n, fun x hx ↦ by
      rw [fatBump_eq_gapBump_on_Icc hx, gapBump, gapRight_sub_gapLeft]⟩
  · refine ⟨gapScale n, gapScale_pos n, fun x hx ↦ ?_⟩
    rw [← fatBump_neg x, fatBump_eq_gapBump_on_Icc ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      gapBump]
    have hne : gapLen n ≠ 0 := (gapLen_pos n).ne'
    have hlen : -gapLeft n w - -gapRight n w = gapLen n := by linarith [gapRight_sub_gapLeft n w]
    have hsymm : 1 - (-x - gapLeft n w) / gapLen n =
        (x - -gapRight n w) / (-gapLeft n w - -gapRight n w) := by
      rw [hlen]; field_simp; linarith [gapRight_sub_gapLeft n w]
    rw [← unitBump_symm ((-x - gapLeft n w) / gapLen n), hsymm]

/-- `fatBump` is strictly positive on every complementary open gap `(a, b)`. -/
theorem fatBump_pos_of_mem_Ioo_gap {a b x : ℝ} (hgap : IsComplementaryGap a b)
    (hx : x ∈ Set.Ioo a b) : 0 < fatBump x :=
  (fatBump_pos_iff x).2 (Set.disjoint_left.1 hgap.disjoint_fatCantorSet hx)

/-- On `[a, (a + b) / 2]` of any complementary gap, `fatBump` is strictly increasing. -/
theorem fatBump_strictMonoOn_gap_left {a b : ℝ} (hgap : IsComplementaryGap a b) :
    StrictMonoOn fatBump (Set.Icc a ((a + b) / 2)) := by
  obtain ⟨c, hcpos, hceq⟩ := fatBump_eq_on_gap hgap
  have hab : 0 < b - a := sub_pos.2 hgap.lt
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [hceq x₁ ⟨hx₁.1, hx₁.2.trans (by linarith [hgap.lt])⟩,
    hceq x₂ ⟨hx₂.1, hx₂.2.trans (by linarith [hgap.lt])⟩]
  exact mul_lt_mul_of_pos_left (unitBump_strictMonoOn
    ⟨div_nonneg (sub_nonneg.2 hx₁.1) hab.le, (div_le_iff₀ hab).2 (by linarith [hx₁.2])⟩
    ⟨div_nonneg (sub_nonneg.2 hx₂.1) hab.le, (div_le_iff₀ hab).2 (by linarith [hx₂.2])⟩
    (div_lt_div_of_pos_right (sub_lt_sub_right hlt a) hab)) hcpos

/-- On `[(a + b) / 2, b]` of any complementary gap, `fatBump` is strictly decreasing. -/
theorem fatBump_strictAntiOn_gap_right {a b : ℝ} (hgap : IsComplementaryGap a b) :
    StrictAntiOn fatBump (Set.Icc ((a + b) / 2) b) := by
  obtain ⟨c, hcpos, hceq⟩ := fatBump_eq_on_gap hgap
  have hab : 0 < b - a := sub_pos.2 hgap.lt
  intro x₁ hx₁ x₂ hx₂ hlt
  rw [hceq x₁ ⟨(by linarith [hgap.lt] : a ≤ (a + b) / 2).trans hx₁.1, hx₁.2⟩,
    hceq x₂ ⟨(by linarith [hgap.lt] : a ≤ (a + b) / 2).trans hx₂.1, hx₂.2⟩]
  exact mul_lt_mul_of_pos_left (unitBump_strictAntiOn
    ⟨(le_div_iff₀ hab).2 (by linarith [hx₁.1]), (div_le_one hab).2 (by linarith [hx₁.2])⟩
    ⟨(le_div_iff₀ hab).2 (by linarith [hx₂.1]), (div_le_one hab).2 (by linarith [hx₂.2])⟩
    (div_lt_div_of_pos_right (sub_lt_sub_right hlt a) hab)) hcpos

/-- For `t ∈ (a, (a + b) / 2]` and `s ∈ [t, (a + b) / 2]`, `0 < fatBump t ≤ fatBump s`. -/
theorem fatBump_pos_le_of_mem_gap_left {a b t s : ℝ} (hgap : IsComplementaryGap a b)
    (ht : t ∈ Set.Ioc a ((a + b) / 2)) (hs : s ∈ Set.Icc t ((a + b) / 2)) :
    0 < fatBump t ∧ fatBump t ≤ fatBump s :=
  ⟨fatBump_pos_of_mem_Ioo_gap hgap ⟨ht.1, ht.2.trans_lt (by linarith [hgap.lt])⟩,
    (fatBump_strictMonoOn_gap_left hgap).monotoneOn ⟨ht.1.le, ht.2⟩
      ⟨ht.1.le.trans hs.1, hs.2⟩ hs.1⟩

/-- For `t ∈ [(a + b) / 2, b)` and `s ∈ [(a + b) / 2, t]`, `0 < fatBump t ≤ fatBump s`. -/
theorem fatBump_pos_le_of_mem_gap_right {a b t s : ℝ} (hgap : IsComplementaryGap a b)
    (ht : t ∈ Set.Ico ((a + b) / 2) b) (hs : s ∈ Set.Icc ((a + b) / 2) t) :
    0 < fatBump t ∧ fatBump t ≤ fatBump s :=
  ⟨fatBump_pos_of_mem_Ioo_gap hgap ⟨(by linarith [hgap.lt] : a < (a + b) / 2).trans_le ht.1, ht.2⟩,
    (fatBump_strictAntiOn_gap_right hgap).antitoneOn ⟨hs.1, hs.2.trans ht.2.le⟩
      ⟨ht.1, ht.2.le⟩ hs.2⟩

/-- Every point `x ∈ (-1, 1) \ fatCantorSet` lies in a complementary open gap `(a, b)` of
`fatCantorSet`. -/
theorem exists_gap_mem_of_mem_Ioo_diff_fatCantorSet {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hx_not : x ∉ fatCantorSet) :
    ∃ a b : ℝ, IsComplementaryGap a b ∧ x ∈ Set.Ioo a b := by
  by_cases hx0 : 0 ≤ x
  · have hpos : x ∉ posCantor := fun h ↦ hx_not (posCantor_subset_fatCantorSet h)
    rw [mem_posCantor_iff] at hpos
    push Not at hpos
    obtain ⟨n, w, hxw⟩ := hpos ⟨hx0, hx.2.le⟩
    exact ⟨gapLeft n w, gapRight n w, isComplementaryGap_pos n w, hxw⟩
  · have hneg : -x ∉ posCantor := fun h ↦
      hx_not (neg_mem_fatCantorSet_iff.1 (posCantor_subset_fatCantorSet h))
    rw [mem_posCantor_iff] at hneg
    push Not at hneg
    obtain ⟨n, w, hxw⟩ := hneg ⟨by linarith, by linarith [hx.1]⟩
    exact ⟨-gapRight n w, -gapLeft n w, isComplementaryGap_neg n w,
      ⟨by linarith [hxw.2], by linarith [hxw.1]⟩⟩

/-- At every point `x ∈ fatCantorSet`, `deriv fatBump x = 0`. -/
theorem deriv_fatBump_eq_zero_of_mem {x : ℝ} (hx : x ∈ fatCantorSet) :
    deriv fatBump x = 0 := by
  have hfx : fatBump x = 0 := (fatBump_eq_zero_iff x).2 hx
  have hd : HasDerivAt fatBump (deriv fatBump x) x :=
    (contDiff_fatBump.differentiable (by norm_num) x).hasDerivAt
  have hs : Filter.Tendsto (slope fatBump x) (𝓝[≠] x) (𝓝 (deriv fatBump x)) :=
    hasDerivAt_iff_tendsto_slope.1 hd
  have hnonneg : 0 ≤ deriv fatBump x := by
    refine ge_of_tendsto (hs.mono_left (nhdsWithin_mono x fun y (hy : y ∈ Set.Ioi x) ↦
      ne_of_gt hy)) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    rw [slope_def_field, hfx, sub_zero]
    exact div_nonneg (fatBump_nonneg y) (sub_pos.2 hy).le
  have hnonpos : deriv fatBump x ≤ 0 := by
    refine le_of_tendsto (hs.mono_left (nhdsWithin_mono x fun y (hy : y ∈ Set.Iio x) ↦
      ne_of_lt hy)) ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    rw [slope_def_field, hfx, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (fatBump_nonneg y) (sub_neg.2 hy).le
  exact le_antisymm hnonpos hnonneg

/-- On `(0, 1 / 2)`, `unitBump` has strictly positive derivative. -/
theorem deriv_unitBump_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < deriv unitBump t := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
  have hev : unitBump =ᶠ[𝓝 t] fun u : ℝ ↦ Real.exp (-u⁻¹ - (1 - u)⁻¹) := by
    filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds ⟨ht.1, by linarith [ht.2]⟩]
      with u hu
    exact unitBump_eq_exp_of_mem_Ioo hu
  have hinv1 : HasDerivAt (fun u : ℝ ↦ -u⁻¹) ((t ^ 2)⁻¹) t := by
    convert (hasDerivAt_inv ht0).neg using 1
    rw [neg_neg]
  have hinv2 : HasDerivAt (fun u : ℝ ↦ -(1 - u)⁻¹) (-((1 - t) ^ 2)⁻¹) t := by
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) t := (hasDerivAt_id t).const_sub 1
    convert ((hasDerivAt_inv ht1).comp t hsub).neg using 1
    · ext u; simp
    · ring
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u⁻¹ - (1 - u)⁻¹))
      (Real.exp (-t⁻¹ - (1 - t)⁻¹) * ((t ^ 2)⁻¹ - ((1 - t) ^ 2)⁻¹)) t := by
    simpa [sub_eq_add_neg] using (hinv1.add hinv2).exp
  rw [hev.deriv_eq, hexp.deriv]
  have hsq : t ^ 2 < (1 - t) ^ 2 := by nlinarith [ht.1, ht.2]
  have hinv_lt : ((1 - t) ^ 2)⁻¹ < (t ^ 2)⁻¹ := inv_strictAnti₀ (sq_pos_of_pos ht.1) hsq
  exact mul_pos (Real.exp_pos _) (sub_pos.2 hinv_lt)

/-- On the left half `(a, (a + b) / 2)` of any complementary gap, `deriv fatBump x > 0`. -/
theorem deriv_fatBump_pos_of_mem_gap_left {a b x : ℝ} (hgap : IsComplementaryGap a b)
    (hx : x ∈ Set.Ioo a ((a + b) / 2)) : 0 < deriv fatBump x := by
  obtain ⟨c, hcpos, hceq⟩ := fatBump_eq_on_gap hgap
  have hab : 0 < b - a := sub_pos.2 hgap.lt
  have hev : fatBump =ᶠ[𝓝 x] fun y : ℝ ↦ c * unitBump ((y - a) / (b - a)) := by
    filter_upwards [(isOpen_Ioo (a := a) (b := b)).mem_nhds
      ⟨hx.1, hx.2.trans (by linarith [hgap.lt])⟩] with y hy
    exact hceq y (Set.Ioo_subset_Icc_self hy)
  have hu : (x - a) / (b - a) ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos (sub_pos.2 hx.1) hab, (div_lt_iff₀ hab).2 (by linarith [hx.2])⟩
  have hd_unit : HasDerivAt unitBump (deriv unitBump ((x - a) / (b - a))) ((x - a) / (b - a)) :=
    (contDiff_unitBump (n := (⊤ : ℕ∞)).differentiable (by norm_num) _).hasDerivAt
  have hd_aff : HasDerivAt (fun y : ℝ ↦ (y - a) / (b - a)) (b - a)⁻¹ x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have hd_comp : HasDerivAt (fun y : ℝ ↦ c * unitBump ((y - a) / (b - a)))
      (c * (deriv unitBump ((x - a) / (b - a)) * (b - a)⁻¹)) x := by
    simpa [Function.comp_def] using (hd_unit.comp x hd_aff).const_mul c
  rw [hev.deriv_eq, hd_comp.deriv]
  exact mul_pos hcpos (mul_pos (deriv_unitBump_pos_of_mem_Ioo hu) (inv_pos.2 hab))

/-- The set `{x : ℝ | deriv fatBump x ≠ 0}` is dense in `ℝ`. -/
theorem dense_deriv_fatBump_ne_zero : Dense {x : ℝ | deriv fatBump x ≠ 0} := by
  refine dense_iff_inter_open.2 fun U hU hUne ↦ ?_
  by_cases hIoo : (U ∩ Set.Ioo (-1 : ℝ) 1).Nonempty
  · have hopen : IsOpen (U ∩ Set.Ioo (-1 : ℝ) 1) := hU.inter isOpen_Ioo
    obtain ⟨x₀, hx₀_mem, hx₀_compl⟩ := dense_compl_fatCantorSet.inter_open_nonempty
      (U ∩ Set.Ioo (-1 : ℝ) 1) hopen hIoo
    obtain ⟨a, b, hgap, hx₀_gap⟩ := exists_gap_mem_of_mem_Ioo_diff_fatCantorSet hx₀_mem.2 hx₀_compl
    have hV_open : IsOpen (U ∩ Set.Ioo a b) := hU.inter isOpen_Ioo
    let x₁ := x₀
    have hx₁_mem : x₁ ∈ U ∩ Set.Ioo a b := ⟨hx₀_mem.1, hx₀_gap⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hV_open.mem_nhds hx₁_mem)
    have hpick : ∃ x₂ ∈ U ∩ Set.Ioo a b, x₂ ≠ (a + b) / 2 := by
      by_cases hmid : x₁ = (a + b) / 2
      · refine ⟨x₁ + ε / 2, hball ?_, by linarith⟩
        rw [Metric.mem_ball, Real.dist_eq]
        simpa [abs_of_pos (half_pos hε)] using half_lt_self hε
      · exact ⟨x₁, hx₁_mem, hmid⟩
    obtain ⟨x₂, ⟨hx₂_U, hx₂_gap⟩, hx₂_mid⟩ := hpick
    rcases lt_or_gt_of_ne hx₂_mid with hlt | hgt
    · exact ⟨x₂, hx₂_U, (deriv_fatBump_pos_of_mem_gap_left hgap ⟨hx₂_gap.1, hlt⟩).ne'⟩
    · have hgap_neg : IsComplementaryGap (-b) (-a) := isComplementaryGap_neg_symm hgap
      have hpos : 0 < deriv fatBump (-x₂) :=
        deriv_fatBump_pos_of_mem_gap_left hgap_neg ⟨by linarith [hx₂_gap.2], by linarith⟩
      have hneg_deriv : deriv fatBump x₂ = -deriv fatBump (-x₂) := by
        have hcomp : (fun y : ℝ ↦ fatBump (-y)) = fatBump := funext fun y ↦ fatBump_neg y
        have hd : HasDerivAt (fun y : ℝ ↦ fatBump (-y)) (-deriv fatBump (-x₂)) x₂ := by
          have hd_at := (contDiff_fatBump.differentiable (by norm_num) (-x₂)).hasDerivAt
          simpa [Function.comp_def] using hd_at.comp x₂ (hasDerivAt_id x₂).neg
        conv_lhs => rw [← hcomp]
        exact hd.deriv
      refine ⟨x₂, hx₂_U, ?_⟩
      change deriv fatBump x₂ ≠ 0
      rw [hneg_deriv]; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hIoo
    obtain ⟨x₀, hx₀⟩ := hUne
    have houtside : x₀ ≤ -1 ∨ 1 ≤ x₀ := by
      by_contra h
      push Not at h
      exact Set.eq_empty_iff_forall_notMem.1 hIoo x₀ ⟨hx₀, h.1, h.2⟩
    have hgt1 : ∃ x₁ ∈ U, 1 < |x₁| := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hx₀)
      rcases houtside with hle | hge
      · refine ⟨x₀ - ε / 2, hball ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq]
          simpa [abs_of_pos (half_pos hε)] using half_lt_self hε
        · rw [abs_of_neg (by linarith)]; linarith
      · refine ⟨x₀ + ε / 2, hball ?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq]
          simpa [abs_of_pos (half_pos hε)] using half_lt_self hε
        · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨x₁, hx₁_U, hx₁_abs⟩ := hgt1
    have hout_pos : ∀ {y : ℝ}, 1 < y → 0 < deriv fatBump y := by
      intro y hy
      have hev : fatBump =ᶠ[𝓝 y] fun t : ℝ ↦ Real.exp (-(t - 1)⁻¹) := by
        filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds hy] with t (ht : 1 < t)
        have ht1 : expNegInvGlue (-1 - t) = 0 :=
          expNegInvGlue.zero_iff_nonpos.2 (by linarith)
        have ht2 : expNegInvGlue (t - 1) = Real.exp (-(t - 1)⁻¹) := by
          simp [expNegInvGlue, (sub_pos.2 ht).not_ge]
        have ht3 : posGapSum t = 0 := posGapSum_eq_zero_of_notMem fun n w hgap ↦
          by linarith [(gapInterval_subset_Ioo_zero_one n w hgap).2]
        have ht4 : posGapSum (-t) = 0 := posGapSum_neg_eq_zero (by linarith)
        rw [fatBump_def, ht1, ht2, ht3, ht4]; ring
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - 1)⁻¹))
          (Real.exp (-(y - 1)⁻¹) * ((y - 1) ^ 2)⁻¹) y := by
        have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 y := (hasDerivAt_id y).sub_const 1
        have hinv : HasDerivAt (fun t : ℝ ↦ -(t - 1)⁻¹) (((y - 1) ^ 2)⁻¹) y := by
          convert ((hasDerivAt_inv (sub_pos.2 hy).ne').comp y hsub).neg using 1
          · ext t; simp
          · ring
        exact hinv.exp
      rw [hev.deriv_eq, hd.deriv]
      exact mul_pos (Real.exp_pos _) (inv_pos.2 (sq_pos_of_pos (sub_pos.2 hy)))
    rcases lt_or_ge x₁ 0 with hx₁_neg | hx₁_nonneg
    · have hy : 1 < -x₁ := by rwa [abs_of_neg hx₁_neg] at hx₁_abs
      have hpos := hout_pos hy
      have hneg_deriv : deriv fatBump x₁ = -deriv fatBump (-x₁) := by
        have hcomp : (fun y : ℝ ↦ fatBump (-y)) = fatBump := funext fun y ↦ fatBump_neg y
        have hd : HasDerivAt (fun y : ℝ ↦ fatBump (-y)) (-deriv fatBump (-x₁)) x₁ := by
          have hd_at := (contDiff_fatBump.differentiable (by norm_num) (-x₁)).hasDerivAt
          simpa [Function.comp_def] using hd_at.comp x₁ (hasDerivAt_id x₁).neg
        conv_lhs => rw [← hcomp]
        exact hd.deriv
      refine ⟨x₁, hx₁_U, ?_⟩
      change deriv fatBump x₁ ≠ 0
      rw [hneg_deriv]; linarith
    · have hy : 1 < x₁ := by rwa [abs_of_nonneg hx₁_nonneg] at hx₁_abs
      exact ⟨x₁, hx₁_U, (hout_pos hy).ne'⟩

private lemma fatCantor_gap_endpoints_eq
    {H : (Fin 2 → ℝ) → ℝ} {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) {δ : ℝ}
    (hΩ_sub : ∀ z : Fin 2 → ℝ, z 0 ∈ Set.Ioo (-δ) δ → z 1 ∈ Set.Ioo (-δ) δ → z ∈ Ω)
    (hH_cont : ContDiffOn ℝ 1 H Ω)
    (hH_orth : ∀ z ∈ Ω,
      fderiv ℝ H z (Pi.single 0 1) * (-deriv fatBump (z 1)) +
        fderiv ℝ H z (Pi.single 1 1) * deriv fatBump (z 0) = 0)
    {c d : ℝ} (hgap_y : IsComplementaryGap c d) (hcd_sub : Set.Icc c d ⊆ Set.Ioo (-δ) δ)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ioo c ((c + d) / 2))
    {a b : ℝ} (hgap_x : IsComplementaryGap a b) (hab_sub : Set.Icc a b ⊆ Set.Ioo (-δ) δ)
    (hlt : ∀ t ∈ Set.Icc a b, fatBump t < fatBump y₀) :
    H ![a, y₀] = H ![b, y₀] := by
  let S : Set ℝ := Set.Ioo c ((c + d) / 2)
  let M : ℝ := fatBump ((c + d) / 2)
  have hMy_lt : fatBump y₀ < M :=
    fatBump_strictMonoOn_gap_left hgap_y ⟨hy₀.1.le, hy₀.2.le⟩ ⟨by linarith [hgap_y.lt], le_rfl⟩
      hy₀.2
  let T : Set ℝ := Set.Ioo 0 M
  have himg : ∀ u ∈ T, ∃ y ∈ S, fatBump y = u := by
    intro u hu
    have hfa : fatBump c = 0 := (fatBump_eq_zero_iff c).2 hgap_y.left_mem
    have hcont : ContinuousOn fatBump (Set.Icc c ((c + d) / 2)) :=
      contDiff_fatBump.continuous.continuousOn
    have hmem := intermediate_value_Ioo (by linarith [hgap_y.lt] : c ≤ (c + d) / 2) hcont
    rw [hfa] at hmem
    exact hmem hu
  choose g_inv hg_mem hg_eq using fun u (hu : u ∈ T) ↦ himg u hu
  let gInv (u : ℝ) : ℝ := if hu : u ∈ T then g_inv u hu else 0
  have hgInv_mem : ∀ u ∈ T, gInv u ∈ S := fun u hu ↦ by simp [gInv, hu, hg_mem u hu]
  have hgInv_eq : ∀ u ∈ T, fatBump (gInv u) = u := fun u hu ↦ by simp [gInv, hu, hg_eq u hu]
  have hgInv_contAt : ∀ u₀ ∈ T, ContinuousAt gInv u₀ := by
    intro u₀ hu₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let y₁ := gInv u₀
    have hy₁S : y₁ ∈ S := hgInv_mem u₀ hu₀
    let r := min ε (min (y₁ - c) ((c + d) / 2 - y₁))
    have hr_pos : 0 < r := lt_min hε (lt_min (sub_pos.2 hy₁S.1) (sub_pos.2 hy₁S.2))
    have hr_le1 : r ≤ ε := min_le_left _ _
    have hr_le2 : r ≤ y₁ - c := (min_le_right _ _).trans (min_le_left _ _)
    have hr_le3 : r ≤ (c + d) / 2 - y₁ := (min_le_right _ _).trans (min_le_right _ _)
    have hyL_mem : y₁ - r ∈ Set.Icc c ((c + d) / 2) := ⟨by linarith, by linarith [hy₁S.2]⟩
    have hyR_mem : y₁ + r ∈ Set.Icc c ((c + d) / 2) := ⟨by linarith [hy₁S.1], by linarith⟩
    have hmono := fatBump_strictMonoOn_gap_left hgap_y
    have hltL : fatBump (y₁ - r) < u₀ := by
      rw [← hgInv_eq u₀ hu₀]
      exact hmono hyL_mem ⟨hy₁S.1.le, hy₁S.2.le⟩ (by linarith)
    have hltR : u₀ < fatBump (y₁ + r) := by
      rw [← hgInv_eq u₀ hu₀]
      exact hmono ⟨hy₁S.1.le, hy₁S.2.le⟩ hyR_mem (by linarith)
    let η := min (u₀ - fatBump (y₁ - r)) (fatBump (y₁ + r) - u₀)
    have hη_pos : 0 < η := lt_min (sub_pos.2 hltL) (sub_pos.2 hltR)
    refine ⟨min η (min u₀ (M - u₀)), lt_min hη_pos (lt_min hu₀.1 (sub_pos.2 hu₀.2)), ?_⟩
    intro u hu
    rw [Real.dist_eq] at hu ⊢
    have hu_bd : |u - u₀| < min u₀ (M - u₀) := lt_of_lt_of_le hu (min_le_right _ _)
    have hmin1 : min u₀ (M - u₀) ≤ u₀ := min_le_left _ _
    have hmin2 : min u₀ (M - u₀) ≤ M - u₀ := min_le_right _ _
    have huT : u ∈ T := ⟨by linarith [(abs_lt.1 hu_bd).1], by linarith [(abs_lt.1 hu_bd).2]⟩
    have hu_η : |u - u₀| < η := lt_of_lt_of_le hu (min_le_left _ _)
    have hη1 : η ≤ u₀ - fatBump (y₁ - r) := min_le_left _ _
    have hη2 : η ≤ fatBump (y₁ + r) - u₀ := min_le_right _ _
    have hbuL : fatBump (y₁ - r) < fatBump (gInv u) := by
      rw [hgInv_eq u huT]; linarith [(abs_lt.1 hu_η).1]
    have hbuR : fatBump (gInv u) < fatBump (y₁ + r) := by
      rw [hgInv_eq u huT]; linarith [(abs_lt.1 hu_η).2]
    have hyuS := hgInv_mem u huT
    have hyu_gt : y₁ - r < gInv u := by
      by_contra hle; push Not at hle
      exact hbuL.not_ge (hmono.monotoneOn ⟨hyuS.1.le, hyuS.2.le⟩ hyL_mem hle)
    have hyu_lt : gInv u < y₁ + r := by
      by_contra hle; push Not at hle
      exact hbuR.not_ge (hmono.monotoneOn hyR_mem ⟨hyuS.1.le, hyuS.2.le⟩ hle)
    exact (abs_lt.2 ⟨by linarith, by linarith⟩).trans_le hr_le1
  have hgInv_deriv : ∀ u₀ ∈ T, HasDerivAt gInv (deriv fatBump (gInv u₀))⁻¹ u₀ := by
    intro u₀ hu₀
    have hfa : HasDerivAt fatBump (deriv fatBump (gInv u₀)) (gInv u₀) :=
      (contDiff_fatBump.differentiable (by norm_num) _).hasDerivAt
    have hpos : deriv fatBump (gInv u₀) ≠ 0 :=
      (deriv_fatBump_pos_of_mem_gap_left hgap_y (hgInv_mem u₀ hu₀)).ne'
    have hev : ∀ᶠ u in 𝓝 u₀, fatBump (gInv u) = u := by
      filter_upwards [isOpen_Ioo.mem_nhds hu₀] with u hu
      exact hgInv_eq u hu
    exact hfa.of_local_left_inverse (hgInv_contAt u₀ hu₀) hpos hev
  let γ (t : ℝ) : ℝ := gInv (fatBump y₀ - fatBump t)
  have hγ_mem : ∀ t ∈ Set.Icc a b, fatBump y₀ - fatBump t ∈ T := fun t ht ↦
    ⟨sub_pos.2 (hlt t ht), by linarith [fatBump_nonneg t, hMy_lt]⟩
  have hγ_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt γ (-deriv fatBump t * (deriv fatBump (γ t))⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ fatBump y₀ - fatBump s) (-deriv fatBump t) t :=
      ((contDiff_fatBump.differentiable (by norm_num) t).hasDerivAt).const_sub (fatBump y₀)
    have h2 : HasDerivAt gInv (deriv fatBump (γ t))⁻¹ (fatBump y₀ - fatBump t) :=
      hgInv_deriv _ (hγ_mem t ht)
    dsimp only [γ]
    convert h2.comp t h1 using 1
    · rfl
    · ring
  have hγ_a : γ a = y₀ := by
    have hfa : fatBump a = 0 := (fatBump_eq_zero_iff a).2 hgap_x.left_mem
    have haT : fatBump y₀ - fatBump a ∈ T := hγ_mem a ⟨le_rfl, hgap_x.lt.le⟩
    have haT' : fatBump y₀ ∈ T := by simpa [hfa] using haT
    have h1 : fatBump (γ a) = fatBump y₀ := by simp [γ, hfa, hgInv_eq _ haT']
    have h2 : γ a ∈ S := hgInv_mem _ haT
    exact (fatBump_strictMonoOn_gap_left hgap_y).injOn ⟨h2.1.le, h2.2.le⟩
      ⟨hy₀.1.le, hy₀.2.le⟩ h1
  have hγ_b : γ b = y₀ := by
    have hfb : fatBump b = 0 := (fatBump_eq_zero_iff b).2 hgap_x.right_mem
    have hbT : fatBump y₀ - fatBump b ∈ T := hγ_mem b ⟨hgap_x.lt.le, le_rfl⟩
    have hbT' : fatBump y₀ ∈ T := by simpa [hfb] using hbT
    have h1 : fatBump (γ b) = fatBump y₀ := by simp [γ, hfb, hgInv_eq _ hbT']
    have h2 : γ b ∈ S := hgInv_mem _ hbT
    exact (fatBump_strictMonoOn_gap_left hgap_y).injOn ⟨h2.1.le, h2.2.le⟩
      ⟨hy₀.1.le, hy₀.2.le⟩ h1
  let φ (t : ℝ) : ℝ := H ![t, γ t]
  have hφ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt φ 0 t := by
    intro t ht
    have hγS : γ t ∈ S := hgInv_mem _ (hγ_mem t ht)
    have hγIcc : γ t ∈ Set.Icc c d := ⟨hγS.1.le, hγS.2.le.trans (by linarith [hgap_y.lt])⟩
    have hzΩ : ![t, γ t] ∈ Ω := hΩ_sub ![t, γ t] (hab_sub ht) (hcd_sub hγIcc)
    have hH_diff : DifferentiableAt ℝ H ![t, γ t] :=
      (hH_cont.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hzΩ)
    let v : Fin 2 → ℝ :=
      (1 : ℝ) • Pi.single (0 : Fin 2) (1 : ℝ) +
        (-deriv fatBump t * (deriv fatBump (γ t))⁻¹) • Pi.single (1 : Fin 2) (1 : ℝ)
    have hcurve : HasDerivAt (fun s : ℝ ↦ (![s, γ s] : Fin 2 → ℝ)) v t := by
      have hcurve_eq : (fun s : ℝ ↦ (![s, γ s] : Fin 2 → ℝ)) =
          fun s : ℝ ↦ s • Pi.single (0 : Fin 2) (1 : ℝ) +
            γ s • Pi.single (1 : Fin 2) (1 : ℝ) := by
        ext s i; fin_cases i <;> simp
      rw [hcurve_eq]
      exact ((hasDerivAt_id t).smul_const _).add ((hγ_deriv t ht).smul_const _)
    have hcomp := hH_diff.hasFDerivAt.comp_hasDerivAt t hcurve
    have hval : (fderiv ℝ H ![t, γ t]) v = 0 := by
      dsimp [v]
      rw [map_add, map_smul, map_smul]
      have horth := hH_orth ![t, γ t] hzΩ
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at horth
      have hpos : deriv fatBump (γ t) ≠ 0 :=
        (deriv_fatBump_pos_of_mem_gap_left hgap_y hγS).ne'
      simp only [smul_eq_mul, one_mul]
      field_simp
      linarith
    rw [hval] at hcomp
    exact hcomp
  have heq : φ a = φ b := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hφ_deriv t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc hgap_x.lt t ht)]
      simp)
    (Set.left_mem_Icc.mpr hgap_x.lt.le) (Set.right_mem_Icc.mpr hgap_x.lt.le)
  simpa [φ, hγ_a, hγ_b] using heq

/-- If `H` is `C^1` on an open set `Ω ⊇ (-δ, δ)²` and `∇H` is orthogonal to
`(-deriv fatBump y, deriv fatBump x)` on `Ω`, then `∂₀ H ![x, y] = 0` on
`(fatCantorSet ∩ (-δ, δ))²`. -/
theorem fatCantor_partialDeriv_zero_vanish
    {H : (Fin 2 → ℝ) → ℝ} {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) {δ : ℝ}
    (hΩ_sub : ∀ z : Fin 2 → ℝ, z 0 ∈ Set.Ioo (-δ) δ → z 1 ∈ Set.Ioo (-δ) δ → z ∈ Ω)
    (hH_cont : ContDiffOn ℝ 1 H Ω)
    (hH_orth : ∀ z ∈ Ω,
      fderiv ℝ H z (Pi.single 0 1) * (-deriv fatBump (z 1)) +
        fderiv ℝ H z (Pi.single 1 1) * deriv fatBump (z 0) = 0) :
    ∀ x ∈ fatCantorSet ∩ Set.Ioo (-δ) δ, ∀ y ∈ fatCantorSet ∩ Set.Ioo (-δ) δ,
      fderiv ℝ H ![x, y] (Pi.single 0 1) = 0 := by
  let pd0 : (Fin 2 → ℝ) → ℝ := fun z ↦ fderiv ℝ H z (Pi.single (0 : Fin 2) (1 : ℝ))
  have hpd_cont : ContinuousOn pd0 Ω :=
    (hH_cont.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hstepC : ∀ x ∈ fatCantorSet ∩ Set.Ioo (-δ) δ,
      ∀ {c d : ℝ}, IsComplementaryGap c d → Set.Icc c d ⊆ Set.Ioo (-δ) δ →
      ∀ y₀ ∈ Set.Ioo c ((c + d) / 2), pd0 ![x, y₀] = 0 := by
    intro x hx c d hgap_y hcd_sub y₀ hy₀
    have hy₀_Ioo : y₀ ∈ Set.Ioo (-δ) δ :=
      hcd_sub ⟨hy₀.1.le, hy₀.2.le.trans (by linarith [hgap_y.lt])⟩
    have hxy₀_Ω : ![x, y₀] ∈ Ω := hΩ_sub ![x, y₀] hx.2 hy₀_Ioo
    have hpd_at : ContinuousAt (fun t : ℝ ↦ pd0 ![t, y₀]) x := by
      have hcomp : ContinuousAt (fun t : ℝ ↦ (![t, y₀] : Fin 2 → ℝ)) x := by
        rw [continuousAt_pi]
        intro i; fin_cases i <;> [exact continuousAt_id; exact continuousAt_const]
      exact (hpd_cont.continuousAt (hΩ.mem_nhds hxy₀_Ω)).comp (f := fun t : ℝ ↦ ![t, y₀]) hcomp
    by_contra hne
    have hε : 0 < |pd0 ![x, y₀]| := abs_pos.2 hne
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.1 hpd_at _ hε
    have hy₀_pos : 0 < fatBump y₀ :=
      fatBump_pos_of_mem_Ioo_gap hgap_y ⟨hy₀.1, hy₀.2.trans (by linarith [hgap_y.lt])⟩
    obtain ⟨η₂, hη₂, hfb_ball⟩ := Metric.continuousAt_iff.1
      contDiff_fatBump.continuous.continuousAt (fatBump y₀) hy₀_pos
    obtain ⟨a, b, hgap_x, _, _, _, hab_sub, _⟩ :=
      exists_gap_mem_of_mem_fatCantorSet_inter_Ioo hx.1 hx.2 (lt_min hη hη₂)
    have hlt : ∀ t ∈ Set.Icc a b, fatBump t < fatBump y₀ := fun t ht ↦ by
      have ht_Ioo := (hab_sub ht).2
      have htx : dist t x < η₂ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht_Ioo.1, min_le_right η η₂],
          by linarith [ht_Ioo.2, min_le_right η η₂]⟩
      have hdist := hfb_ball htx
      rwa [(fatBump_eq_zero_iff x).2 hx.1, Real.dist_eq, sub_zero,
        abs_of_nonneg (fatBump_nonneg t)] at hdist
    have heq_ab : H ![a, y₀] = H ![b, y₀] :=
      fatCantor_gap_endpoints_eq hΩ hΩ_sub hH_cont hH_orth hgap_y hcd_sub hy₀ hgap_x
        (fun t ht ↦ (hab_sub ht).1) hlt
    have hslice_deriv : ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun s : ℝ ↦ H ![s, y₀]) (pd0 ![t, y₀]) t := fun t ht ↦ by
      have hzΩ : ![t, y₀] ∈ Ω := hΩ_sub ![t, y₀] (hab_sub ht).1 hy₀_Ioo
      have hH_diff : DifferentiableAt ℝ H ![t, y₀] :=
        (hH_cont.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hzΩ)
      have hcurve : HasDerivAt (fun s : ℝ ↦ (![s, y₀] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
        have heq : (fun s : ℝ ↦ (![s, y₀] : Fin 2 → ℝ)) =
            fun s : ℝ ↦ s • Pi.single (0 : Fin 2) (1 : ℝ) +
              y₀ • Pi.single (1 : Fin 2) (1 : ℝ) := by
          ext s i; fin_cases i <;> simp
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).add_const
          (y₀ • Pi.single (1 : Fin 2) (1 : ℝ))
      exact hH_diff.hasFDerivAt.comp_hasDerivAt t hcurve
    obtain ⟨ξ, hξ, hξ_deriv⟩ := exists_hasDerivAt_eq_zero hgap_x.lt
      (fun t ht ↦ (hslice_deriv t ht).continuousAt.continuousWithinAt) heq_ab
      fun t ht ↦ hslice_deriv t (Set.Ioo_subset_Icc_self ht)
    have hξ_dist : dist ξ x < η := by
      have hξ_Ioo := (hab_sub (Set.Ioo_subset_Icc_self hξ)).2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hξ_Ioo.1, min_le_left η η₂],
        by linarith [hξ_Ioo.2, min_le_left η η₂]⟩
    have hdist_pd := hη_ball hξ_dist
    rw [hξ_deriv, Real.dist_eq, zero_sub, abs_neg] at hdist_pd
    exact lt_irrefl _ hdist_pd
  intro x hx y hy
  have hxy_Ω : ![x, y] ∈ Ω := hΩ_sub ![x, y] hx.2 hy.2
  have hpd_at : ContinuousAt (fun s : ℝ ↦ pd0 ![x, s]) y := by
    have hcomp : ContinuousAt (fun s : ℝ ↦ (![x, s] : Fin 2 → ℝ)) y := by
      rw [continuousAt_pi]
      intro i; fin_cases i <;> [exact continuousAt_const; exact continuousAt_id]
    exact (hpd_cont.continuousAt (hΩ.mem_nhds hxy_Ω)).comp (f := fun s : ℝ ↦ ![x, s]) hcomp
  by_contra hne
  have hε : 0 < |pd0 ![x, y]| := abs_pos.2 hne
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.1 hpd_at _ hε
  obtain ⟨c, d, hgap_y, _, _, _, hcd_sub, _⟩ :=
    exists_gap_mem_of_mem_fatCantorSet_inter_Ioo hy.1 hy.2 hη
  let y₀ := (3 * c + d) / 4
  have hy₀_gap : y₀ ∈ Set.Ioo c ((c + d) / 2) :=
    ⟨by dsimp [y₀]; linarith [hgap_y.lt], by dsimp [y₀]; linarith [hgap_y.lt]⟩
  have hy₀_Icc : y₀ ∈ Set.Icc c d := ⟨hy₀_gap.1.le, hy₀_gap.2.le.trans (by linarith [hgap_y.lt])⟩
  have hy₀_dist : dist y₀ y < η := by
    have hy₀_Ioo := (hcd_sub hy₀_Icc).2
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy₀_Ioo.1], by linarith [hy₀_Ioo.2]⟩
  have hdist_pd := hη_ball hy₀_dist
  rw [hstepC x hx hgap_y (fun t ht ↦ (hcd_sub ht).1) y₀ hy₀_gap, Real.dist_eq, zero_sub, abs_neg]
    at hdist_pd
  exact lt_irrefl _ hdist_pd

end Papers.arxiv_2501_17946
