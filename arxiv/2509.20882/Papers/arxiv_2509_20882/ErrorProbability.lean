module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaze Tang, Tianren Peng, Shao-lun Huang,
   "On Theoretical Interpretations of Concept-Based In-Context Learning", arXiv:2509.20882 (v2),
   https://arxiv.org/abs/2509.20882v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20882.LabelPrediction

/-!
# Expected Label Predicting Error Probability Lower Bounds

This module formalizes the second part of Section 4.4 and
Appendix A.6 of *On Theoretical Interpretations of Concept-Based
In-Context Learning* (`arXiv:2509.20882v2`) by Huaze Tang, Tianren Peng, and Shao-lun Huang,
proving the secant-envelope inequality, extreme adjacent two-support property, and expected
posterior accuracy lower bounds in terms of conditional excessive risk:

1. **Secant-line lower envelope**:
   exact algebraic residual `sortedProb_sub_secantLowerBound_eq`, sign factorization
   `mul_sub_sortedProb_nonneg`, global secant lower bound `secantLowerBound_le_sortedProb`, and
   strict off-pair inequality `secantLowerBound_lt_of_ne`.
2. **Adjacent two-point support and convex combination**:
   strict extreme-point two-support theorem `lemma_extreme_two_support`, tie-safe adjacent
   two-support minimizer existence
   `exists_adjacent_two_support_minimizer_continuousAssignSet`, convex-weight formulas
   `two_point_convex_weight` and `two_point_convex_prob_eq`, and global
   continuous-relaxation lower bound `adjacent_two_point_lower_bound`.
3. **Excessive-risk error probability bounds**:
   Theorem 4.6 via `expected_predLabel_prob_ge`,
   `expected_predLabel_prob_ge_of_eq`, and interval formulation
   `expected_predLabel_prob_ge_of_strictMax`.

## Main declarations

* `Papers.arxiv_2509_20882.sortedProb_sub_secantLowerBound_eq`,
  `Papers.arxiv_2509_20882.mul_sub_sortedProb_nonneg`,
  `Papers.arxiv_2509_20882.secantLowerBound_le_sortedProb`,
  `Papers.arxiv_2509_20882.secantLowerBound_lt_of_ne`.
* `Papers.arxiv_2509_20882.lemma_extreme_two_support`,
  `Papers.arxiv_2509_20882.two_point_convex_weight`,
  `Papers.arxiv_2509_20882.two_point_convex_prob_eq`,
  `Papers.arxiv_2509_20882.adjacent_two_point_lower_bound`,
  `Papers.arxiv_2509_20882.exists_adjacent_two_support_minimizer_continuousAssignSet`.
* `Papers.arxiv_2509_20882.expected_predLabel_prob_ge`,
  `Papers.arxiv_2509_20882.expected_predLabel_prob_ge_of_eq`,
  `Papers.arxiv_2509_20882.expected_predLabel_prob_ge_of_strictMax`.

## Source correspondence

* Section 4.4 (`main.tex`, lines 306–321) and Appendix A.6
  (`\label{append:theorem4_proof}`, lines 1158–1235):
  - Secant lower envelope and Lemma A.19 (`\label{lem:extreme_two_support}`, lines 1158–1192):
    `sortedProb_sub_secantLowerBound_eq`, `mul_sub_sortedProb_nonneg`,
    `secantLowerBound_le_sortedProb`, `secantLowerBound_lt_of_ne`, `lemma_extreme_two_support`,
    `exists_adjacent_two_support_minimizer_continuousAssignSet`.
  - Lemma A.20 (`\label{lem:alpha}`, lines 1194–1234):
    `two_point_convex_weight`, `two_point_convex_prob_eq`, `adjacent_two_point_lower_bound`.
  - Theorem 4.6 (`\label{thm:error_prob}`, lines 306–321):
    `expected_predLabel_prob_ge`, `expected_predLabel_prob_ge_of_eq`,
    `expected_predLabel_prob_ge_of_strictMax`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Secant lower bound, extreme two-support, and excessive-risk error bounds -/

section ExcessiveRiskErrorBound

variable {X : Type*} {M K n : ℕ}

/-- Exact secant residual identity for the line through `(\ell_j, P_j)` and
`(\ell_{j+1}, P_{j+1})` evaluated at rank `t`:
`P_t - (P_j - 2 (\ell_t - \ell_j) / (2 P_1 - P_j - P_{j+1}))` equals
`(P_j - P_t)(P_{j+1} - P_t) / (2 P_1 - P_j - P_{j+1})`. -/
theorem sortedProb_sub_secantLowerBound_eq [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    (t : Fin M) :
    sortedProb P_Y x_Q t -
        (sortedProb P_Y x_Q j -
          2 * (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q j) /
            (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
              sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩)) =
      (sortedProb P_Y x_Q j - sortedProb P_Y x_Q t) *
        (sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ - sortedProb P_Y x_Q t) /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) := by
  have hden : 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
      sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ ≠ 0 :=
    ne_of_gt (two_mul_sortedProb_zero_sub_pos P_Y x_Q j hjl hP1)
  rw [thresholdLoss_def, thresholdLoss_def]
  field_simp
  ring

/-- The product `(P_j - P_t)(P_{j+1} - P_t)` is non-negative for every rank `t : Fin M` because `t`
lies either at or left of `j` (where `P_t ≥ P_j ≥ P_{j+1}`) or at or right of `j + 1` (where
`P_j ≥ P_{j+1} ≥ P_t`). -/
theorem mul_sub_sortedProb_nonneg (P_Y : X → Fin M → ℝ) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M) (t : Fin M) :
    0 ≤ (sortedProb P_Y x_Q j - sortedProb P_Y x_Q t) *
      (sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ - sortedProb P_Y x_Q t) := by
  let j₁ : Fin M := ⟨(j : ℕ) + 1, hjl⟩
  have hjj₁ : j ≤ j₁ := Nat.le_succ j.1
  by_cases htj : t ≤ j
  · have h1 : sortedProb P_Y x_Q j ≤ sortedProb P_Y x_Q t := antitone_sortedProb P_Y x_Q htj
    have h2 : sortedProb P_Y x_Q j₁ ≤ sortedProb P_Y x_Q t :=
      antitone_sortedProb P_Y x_Q (htj.trans hjj₁)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
  · have hj₁t : j₁ ≤ t := Nat.succ_le_of_lt (lt_of_not_ge htj)
    have h2 : sortedProb P_Y x_Q t ≤ sortedProb P_Y x_Q j₁ := antitone_sortedProb P_Y x_Q hj₁t
    have h1 : sortedProb P_Y x_Q t ≤ sortedProb P_Y x_Q j :=
      antitone_sortedProb P_Y x_Q (hjj₁.trans hj₁t)
    exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)

/-- Fundamental secant-line lower envelope inequality: for every rank `t : Fin M`, the point
`(\ell_t, P_t)` lies on or above the secant line passing through the adjacent pair
`(\ell_j, P_j)` and `(\ell_{j+1}, P_{j+1})`. -/
theorem secantLowerBound_le_sortedProb [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    (t : Fin M) :
    sortedProb P_Y x_Q j -
        2 * (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q j) /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) ≤
      sortedProb P_Y x_Q t := by
  rw [← sub_nonneg, sortedProb_sub_secantLowerBound_eq P_Y x_Q j hjl hP1 t]
  exact div_nonneg (mul_sub_sortedProb_nonneg P_Y x_Q j hjl t)
    (two_mul_sortedProb_zero_sub_pos P_Y x_Q j hjl hP1).le

/-- Strict secant lower-envelope property (adjacent two-point KKT support characterization): any
index `t` whose posterior probability differs from both `P_j` and `P_{j+1}` lies strictly above the
secant line through `(\ell_j, P_j)` and `(\ell_{j+1}, P_{j+1})`. -/
theorem secantLowerBound_lt_of_ne [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    {t : Fin M} (hne₁ : sortedProb P_Y x_Q t ≠ sortedProb P_Y x_Q j)
    (hne₂ : sortedProb P_Y x_Q t ≠ sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) :
    sortedProb P_Y x_Q j -
        2 * (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q j) /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) <
      sortedProb P_Y x_Q t := by
  have hle := secantLowerBound_le_sortedProb P_Y x_Q j hjl hP1 t
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsub : sortedProb P_Y x_Q t -
      (sortedProb P_Y x_Q j -
        2 * (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q j) /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩)) = 0 := by
    linarith
  rw [sortedProb_sub_secantLowerBound_eq P_Y x_Q j hjl hP1 t, div_eq_zero_iff] at hsub
  rcases hsub with hmul | hden
  · rcases mul_eq_zero.mp hmul with h1 | h2
    · exact hne₁ (sub_eq_zero.mp h1).symm
    · exact hne₂ (sub_eq_zero.mp h2).symm
  · exact ne_of_gt (two_mul_sortedProb_zero_sub_pos P_Y x_Q j hjl hP1) hden

/-- Adjacent two-point support property for continuous minimizers: under strictly decreasing
sorted probabilities `StrictAnti (sortedProb P_Y x_Q)`, any minimizer
`w ∈ continuousAssignSet P_Y x_Q B` has at most two nonzero components and any two nonzero
components are adjacent. -/
theorem lemma_extreme_two_support [NeZero M] {P_Y : X → Fin M → ℝ} {x_Q : X} {B : ℝ}
    (hAnti : StrictAnti (sortedProb P_Y x_Q)) {w : Fin M → ℝ}
    (hw : w ∈ continuousAssignSet P_Y x_Q B)
    (hmin : IsMinOn (fun u ↦ ∑ t : Fin M, u t * sortedProb P_Y x_Q t)
      (continuousAssignSet P_Y x_Q B) w) :
    (@Finset.filter (Fin M) (fun t : Fin M ↦ w t ≠ 0)
        (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) Finset.univ).card ≤ 2 ∧
      ∃ j : Fin M, ∀ t : Fin M, w t ≠ 0 → t = j ∨ (t : ℕ) = (j : ℕ) + 1 := by
  classical
  have hno_gap : ∀ i k : Fin M, w i ≠ 0 → w k ≠ 0 → (i : ℕ) + 2 ≤ (k : ℕ) → False := by
    intro i k hi0 hk0 hik2
    let r : Fin M := ⟨(i : ℕ) + 1, by omega⟩
    have hir : i < r := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
    have hrk : r < k := Fin.mk_lt_mk.mpr (by omega)
    have hik : i < k := hir.trans hrk
    have hPi0 : sortedProb P_Y x_Q i ≤ sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ :=
      sortedProb_le_sortedProb_zero P_Y x_Q i
    have hPir : sortedProb P_Y x_Q r < sortedProb P_Y x_Q i := hAnti hir
    have hPrk : sortedProb P_Y x_Q k < sortedProb P_Y x_Q r := hAnti hrk
    have hPik : sortedProb P_Y x_Q k < sortedProb P_Y x_Q i := hAnti hik
    have hℓ_kr :
        0 < thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q r := by
      rw [thresholdLoss_sub_thresholdLoss]
      have h1 : 0 < sortedProb P_Y x_Q r - sortedProb P_Y x_Q k := sub_pos.mpr hPrk
      have h2 : 0 < 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
          sortedProb P_Y x_Q r - sortedProb P_Y x_Q k := by linarith
      positivity
    have hℓ_ri :
        0 < thresholdLoss P_Y x_Q r - thresholdLoss P_Y x_Q i := by
      rw [thresholdLoss_sub_thresholdLoss]
      have h1 : 0 < sortedProb P_Y x_Q i - sortedProb P_Y x_Q r := sub_pos.mpr hPir
      have h2 : 0 < 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
          sortedProb P_Y x_Q i - sortedProb P_Y x_Q r := by linarith
      positivity
    have hℓ_ki :
        0 < thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q i := by linarith
    let θ : ℝ :=
      (thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q r) /
        (thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q i)
    have hθ_pos : 0 < θ := div_pos hℓ_kr hℓ_ki
    have hθ_lt : θ < 1 := (div_lt_one hℓ_ki).mpr (by linarith)
    have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
    have hwi_pos : 0 < w i := lt_of_le_of_ne (hw.nonneg i) (Ne.symm hi0)
    have hwk_pos : 0 < w k := lt_of_le_of_ne (hw.nonneg k) (Ne.symm hk0)
    let ε : ℝ := min (w i) (w k)
    have hε_pos : 0 < ε := lt_min hwi_pos hwk_pos
    have hε_wi : θ * ε ≤ w i := by
      nlinarith [min_le_left (w i) (w k)]
    have hε_wk : (1 - θ) * ε ≤ w k := by
      nlinarith [min_le_right (w i) (w k)]
    let u : Fin M → ℝ := fun t ↦
      w t + (Pi.single r ε : Fin M → ℝ) t - (Pi.single i (θ * ε) : Fin M → ℝ) t -
        (Pi.single k ((1 - θ) * ε) : Fin M → ℝ) t
    have hu_nonneg : ∀ t : Fin M, 0 ≤ u t := by
      intro t
      by_cases hti : t = i
      · subst hti
        simp [u, hir.ne, hik.ne]
        linarith
      · by_cases htr : t = r
        · subst htr
          simp [u, hti, hrk.ne]
          linarith [hw.nonneg r]
        · by_cases htk : t = k
          · subst htk
            simp [u, hti, htr]
            linarith
          · simp only [u, Pi.single_apply, hti, htr, htk, ↓reduceIte, add_zero, sub_zero]
            exact hw.nonneg t
    have hu_sum : ∑ t : Fin M, u t = 1 := by
      have h1 : ∑ t : Fin M, u t =
          (∑ t : Fin M, w t) + ε - θ * ε - (1 - θ) * ε := by
        simp [u, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]
      rw [hw.sum_eq_one] at h1
      linarith
    have hu_loss : ∑ t : Fin M, u t * thresholdLoss P_Y x_Q t ≤ B := by
      have hℓ_eq :
          thresholdLoss P_Y x_Q r -
              (θ * thresholdLoss P_Y x_Q i + (1 - θ) * thresholdLoss P_Y x_Q k) = 0 := by
        dsimp only [θ]
        field_simp [hℓ_ki.ne']
        ring
      have h1 : ∑ t : Fin M, u t * thresholdLoss P_Y x_Q t =
          (∑ t : Fin M, w t * thresholdLoss P_Y x_Q t) +
            ε * (thresholdLoss P_Y x_Q r -
              (θ * thresholdLoss P_Y x_Q i + (1 - θ) * thresholdLoss P_Y x_Q k)) := by
        simp only [u, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hℓ_eq, mul_zero, add_zero] at h1
      exact h1.trans_le hw.loss_le
    have hu_mem : u ∈ continuousAssignSet P_Y x_Q B := ⟨⟨hu_nonneg, hu_sum⟩, hu_loss⟩
    have hP_gap :
        0 < (thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q r) *
            (sortedProb P_Y x_Q i - sortedProb P_Y x_Q r) +
          (thresholdLoss P_Y x_Q r - thresholdLoss P_Y x_Q i) *
            (sortedProb P_Y x_Q k - sortedProb P_Y x_Q r) := by
      have hid :
          (thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q r) *
              (sortedProb P_Y x_Q i - sortedProb P_Y x_Q r) +
            (thresholdLoss P_Y x_Q r - thresholdLoss P_Y x_Q i) *
              (sortedProb P_Y x_Q k - sortedProb P_Y x_Q r) =
            (1 / 2 : ℝ) * (sortedProb P_Y x_Q i - sortedProb P_Y x_Q r) *
              (sortedProb P_Y x_Q r - sortedProb P_Y x_Q k) *
              (sortedProb P_Y x_Q i - sortedProb P_Y x_Q k) := by
        rw [thresholdLoss_def, thresholdLoss_def, thresholdLoss_def]
        ring
      rw [hid]
      have ha : 0 < sortedProb P_Y x_Q i - sortedProb P_Y x_Q r := sub_pos.mpr hPir
      have hb : 0 < sortedProb P_Y x_Q r - sortedProb P_Y x_Q k := sub_pos.mpr hPrk
      have hc : 0 < sortedProb P_Y x_Q i - sortedProb P_Y x_Q k := sub_pos.mpr hPik
      positivity
    have hobj_lt :
        ∑ t : Fin M, u t * sortedProb P_Y x_Q t <
          ∑ t : Fin M, w t * sortedProb P_Y x_Q t := by
      have hdiff :
          ∑ t : Fin M, w t * sortedProb P_Y x_Q t -
            ∑ t : Fin M, u t * sortedProb P_Y x_Q t =
            ε * ((θ * sortedProb P_Y x_Q i + (1 - θ) * sortedProb P_Y x_Q k) -
              sortedProb P_Y x_Q r) := by
        simp only [u, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hθ_gap :
          0 < (θ * sortedProb P_Y x_Q i + (1 - θ) * sortedProb P_Y x_Q k) -
            sortedProb P_Y x_Q r := by
        have hrew :
            (θ * sortedProb P_Y x_Q i + (1 - θ) * sortedProb P_Y x_Q k) -
              sortedProb P_Y x_Q r =
              ((thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q r) *
                  (sortedProb P_Y x_Q i - sortedProb P_Y x_Q r) +
                (thresholdLoss P_Y x_Q r - thresholdLoss P_Y x_Q i) *
                  (sortedProb P_Y x_Q k - sortedProb P_Y x_Q r)) /
                (thresholdLoss P_Y x_Q k - thresholdLoss P_Y x_Q i) := by
          dsimp only [θ]
          field_simp [hℓ_ki.ne']
          ring
        rw [hrew]
        exact div_pos hP_gap hℓ_ki
      have hsub_pos : 0 < ∑ t : Fin M, w t * sortedProb P_Y x_Q t -
          ∑ t : Fin M, u t * sortedProb P_Y x_Q t := by
        rw [hdiff]
        exact mul_pos hε_pos hθ_gap
      linarith
    exact not_le_of_gt hobj_lt (hmin hu_mem)
  let S : Finset (Fin M) := Finset.univ.filter fun t : Fin M ↦ w t ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hw0 : ∀ t : Fin M, w t = 0 := by
      intro t
      by_contra ht
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      rw [hEmp] at hmem
      exact Finset.notMem_empty t hmem
    have hsum : ∑ t : Fin M, w t = 0 := Finset.sum_eq_zero fun t _ ↦ hw0 t
    linarith [hw.sum_eq_one]
  let j : Fin M := S.min' hS_ne
  have hj_mem : w j ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS_ne)).2
  have hadj : ∀ t : Fin M, w t ≠ 0 → t = j ∨ (t : ℕ) = (j : ℕ) + 1 := by
    intro t ht
    have hjt : (j : ℕ) ≤ (t : ℕ) := S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
    have htj : (t : ℕ) ≤ (j : ℕ) + 1 := by
      by_contra! hgt
      exact hno_gap j t hj_mem ht hgt
    rcases Nat.eq_or_lt_of_le hjt with heq | hlt
    · exact Or.inl (Fin.ext heq.symm)
    · exact Or.inr (by omega)
  refine ⟨?_, j, hadj⟩
  by_cases hjl : (j : ℕ) + 1 < M
  · let j₁ : Fin M := ⟨(j : ℕ) + 1, hjl⟩
    have hsub : S ⊆ ({j, j₁} : Finset (Fin M)) := by
      intro t ht
      rcases hadj t (Finset.mem_filter.mp ht).2 with rfl | hval
      · simp
      · have : t = j₁ := Fin.ext hval
        simp [this]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : S ⊆ ({j} : Finset (Fin M)) := by
      intro t ht
      rcases hadj t (Finset.mem_filter.mp ht).2 with rfl | hval
      · simp
      · exact False.elim (hjl (hval ▸ t.isLt))
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Two-point convex combination weight formula: if mass `1 - α` is placed at `\ell_j` and mass `α`
at `\ell_{j+1}` with mean loss `(1 - α) \ell_j + α \ell_{j+1} = \ell_j + γ` and
`\ell_j ≠ \ell_{j+1}`, then `α = γ / (\ell_{j+1} - \ell_j)`. -/
theorem two_point_convex_weight {ℓ_j ℓ_j1 γ α : ℝ}
    (hmean : (1 - α) * ℓ_j + α * ℓ_j1 = ℓ_j + γ) (hne : ℓ_j ≠ ℓ_j1) :
    α = γ / (ℓ_j1 - ℓ_j) := by
  have hsub : ℓ_j1 - ℓ_j ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hmul : α * (ℓ_j1 - ℓ_j) = γ := by linarith
  exact eq_div_of_mul_eq hsub hmul

/-- Two-point convex combination value identity: when `α = γ / (\ell_{j+1} - \ell_j)`, the adjacent
two-point average `(1 - α) P_j + α P_{j+1}` equals `P_j - 2 γ / (2 P_1 - P_j - P_{j+1})`. -/
theorem two_point_convex_prob_eq [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    (hPj : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ ≠ sortedProb P_Y x_Q j)
    (γ : ℝ) :
    let j₁ : Fin M := ⟨(j : ℕ) + 1, hjl⟩
    let α : ℝ := γ / (thresholdLoss P_Y x_Q j₁ - thresholdLoss P_Y x_Q j)
    (1 - α) * sortedProb P_Y x_Q j + α * sortedProb P_Y x_Q j₁ =
      sortedProb P_Y x_Q j -
        2 * γ /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q j₁) := by
  intro j₁ α
  have hden : 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
      sortedProb P_Y x_Q j - sortedProb P_Y x_Q j₁ ≠ 0 :=
    ne_of_gt (two_mul_sortedProb_zero_sub_pos P_Y x_Q j hjl hP1)
  have hdiff : sortedProb P_Y x_Q j - sortedProb P_Y x_Q j₁ ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hPj)
  have hloss : thresholdLoss P_Y x_Q j₁ - thresholdLoss P_Y x_Q j =
      (1 / 2 : ℝ) * (sortedProb P_Y x_Q j - sortedProb P_Y x_Q j₁) *
        (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
          sortedProb P_Y x_Q j - sortedProb P_Y x_Q j₁) :=
    thresholdLoss_sub_thresholdLoss P_Y x_Q j j₁
  dsimp only [α]
  rw [hloss]
  field_simp
  ring

/-- Global lower bound on the continuous assignment relaxation problem: for any weight
vector `w : Fin M → ℝ` satisfying
`IsContinuousAssignWeight P_Y x_Q (thresholdLoss P_Y x_Q j + γ) w`,
the objective `∑_t w_t P_t` is at least `P_j - 2 γ / (2 P_1 - P_j - P_{j+1})`. -/
theorem adjacent_two_point_lower_bound [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    {γ : ℝ} {w : Fin M → ℝ}
    (hw : IsContinuousAssignWeight P_Y x_Q (thresholdLoss P_Y x_Q j + γ) w) :
    sortedProb P_Y x_Q j -
        2 * γ /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) ≤
      ∑ t : Fin M, w t * sortedProb P_Y x_Q t := by
  let D : ℝ := 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
    sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩
  have hD : 0 < D := two_mul_sortedProb_zero_sub_pos P_Y x_Q j hjl hP1
  have hstep1 :
      ∑ t : Fin M,
        w t * (sortedProb P_Y x_Q j -
          2 * (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q j) / D) ≤
        ∑ t : Fin M, w t * sortedProb P_Y x_Q t := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (secantLowerBound_le_sortedProb P_Y x_Q j hjl hP1 t)
      (hw.nonneg t)
  have hstep2 :
      ∑ t : Fin M,
        w t * (sortedProb P_Y x_Q j -
          2 * (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q j) / D) =
        sortedProb P_Y x_Q j -
          2 * ((∑ t : Fin M, w t * thresholdLoss P_Y x_Q t) - thresholdLoss P_Y x_Q j) / D := by
    have hlin : ∀ t : Fin M,
        w t * (sortedProb P_Y x_Q j -
          2 * (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q j) / D) =
        w t * sortedProb P_Y x_Q j -
          (2 / D) * (w t * thresholdLoss P_Y x_Q t) +
          (2 * thresholdLoss P_Y x_Q j / D) * w t := by
      intro t
      ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hw.sum_eq_one]
    ring
  have hstep3 :
      sortedProb P_Y x_Q j - 2 * γ / D ≤
        sortedProb P_Y x_Q j -
          2 * ((∑ t : Fin M, w t * thresholdLoss P_Y x_Q t) - thresholdLoss P_Y x_Q j) / D := by
    have hsub : (∑ t : Fin M, w t * thresholdLoss P_Y x_Q t) - thresholdLoss P_Y x_Q j ≤ γ := by
      linarith [hw.loss_le]
    have hdiv :
        2 * ((∑ t : Fin M, w t * thresholdLoss P_Y x_Q t) - thresholdLoss P_Y x_Q j) / D ≤
          2 * γ / D := by
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    linarith
  exact (hstep3.trans_eq hstep2.symm).trans hstep1

/-- Tie-safe adjacent two-point minimizer existence: without requiring `StrictAnti`, for any
`[NeZero M]` and `0 ≤ B`, there exists a minimizer `w ∈ continuousAssignSet P_Y x_Q B` whose
nonzero entries are supported on at most two adjacent indices `{j, j + 1}`. -/
theorem exists_adjacent_two_support_minimizer_continuousAssignSet [NeZero M]
    (P_Y : X → Fin M → ℝ) (x_Q : X) {B : ℝ} (hB : 0 ≤ B) :
    ∃ w ∈ continuousAssignSet P_Y x_Q B,
      IsMinOn (fun u ↦ ∑ t : Fin M, u t * sortedProb P_Y x_Q t)
        (continuousAssignSet P_Y x_Q B) w ∧
      (@Finset.filter (Fin M) (fun t : Fin M ↦ w t ≠ 0)
        (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _)) Finset.univ).card ≤ 2 ∧
      ∃ j : Fin M, ∀ t : Fin M, w t ≠ 0 → t = j ∨ (t : ℕ) = (j : ℕ) + 1 := by
  classical
  let last : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
  by_cases hlast : thresholdLoss P_Y x_Q last ≤ B
  · let w : Fin M → ℝ := Pi.single last (1 : ℝ)
    have hw_prob : IsProbDist w := isProbDist_pi_single last
    have hw_loss : ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B := by
      simpa [w, Pi.single_apply] using hlast
    have hw_mem : w ∈ continuousAssignSet P_Y x_Q B := ⟨hw_prob, hw_loss⟩
    have hw_min :
        IsMinOn (fun u ↦ ∑ t : Fin M, u t * sortedProb P_Y x_Q t)
          (continuousAssignSet P_Y x_Q B) w := by
      rw [isMinOn_iff]
      intro u hu
      have hw_obj : ∑ t : Fin M, w t * sortedProb P_Y x_Q t = sortedProb P_Y x_Q last := by
        simp [w, Pi.single_apply]
      rw [hw_obj]
      calc sortedProb P_Y x_Q last
          = ∑ t : Fin M, u t * sortedProb P_Y x_Q last := by
            rw [← Finset.sum_mul, hu.sum_eq_one, one_mul]
        _ ≤ ∑ t : Fin M, u t * sortedProb P_Y x_Q t := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            have hle : sortedProb P_Y x_Q last ≤ sortedProb P_Y x_Q t :=
              antitone_sortedProb P_Y x_Q (Nat.le_sub_one_of_lt t.isLt)
            exact mul_le_mul_of_nonneg_left hle (hu.nonneg t)
    have hsupp : ∀ t : Fin M, w t ≠ 0 → t = last ∨ (t : ℕ) = (last : ℕ) + 1 := by
      intro t ht
      by_contra! hne
      have htl : t ≠ last := hne.1
      exact ht (by simp [w, htl])
    have hcard : (Finset.univ.filter fun t : Fin M ↦ w t ≠ 0).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun t : Fin M ↦ w t ≠ 0) ⊆ ({last} : Finset (Fin M)) := by
        intro t ht
        rcases hsupp t (Finset.mem_filter.mp ht).2 with rfl | hbad
        · simp
        · have htle : (t : ℕ) ≤ (last : ℕ) := by
            dsimp [last]
            exact Nat.le_sub_one_of_lt t.isLt
          exact False.elim (by omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    exact ⟨w, hw_mem, hw_min, hcard, last, hsupp⟩
  · have hB_lt_last : B < thresholdLoss P_Y x_Q last := lt_of_not_ge hlast
    let J : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ thresholdLoss P_Y x_Q i ≤ B
    have hJ_ne : J.Nonempty := ⟨⟨0, NeZero.pos M⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [thresholdLoss_zero] using hB⟩⟩
    let j : Fin M := J.max' hJ_ne
    have hj_mem : thresholdLoss P_Y x_Q j ≤ B := (Finset.mem_filter.mp (J.max'_mem hJ_ne)).2
    have hj_ne_last : j ≠ last := by
      intro heq
      rw [heq] at hj_mem
      exact hlast hj_mem
    have hjl : (j : ℕ) + 1 < M := by
      have hj_lt : (j : ℕ) < M := j.isLt
      have hj_val_ne : (j : ℕ) ≠ M - 1 := fun hval ↦ hj_ne_last (Fin.ext hval)
      omega
    let j₁ : Fin M := ⟨(j : ℕ) + 1, hjl⟩
    have hj₁_not_mem : j₁ ∉ J := by
      intro hmem
      have hle : (j₁ : ℕ) ≤ (j : ℕ) := J.le_max' j₁ hmem
      exact Nat.not_succ_le_self j.1 hle
    have hB_lt_j₁ : B < thresholdLoss P_Y x_Q j₁ := by
      by_contra! hle
      exact hj₁_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hle⟩)
    have hj_lt_j₁_loss : thresholdLoss P_Y x_Q j < thresholdLoss P_Y x_Q j₁ :=
      hj_mem.trans_lt hB_lt_j₁
    have hP1 : sortedProb P_Y x_Q j₁ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ := by
      refine lt_of_le_of_ne (sortedProb_le_sortedProb_zero P_Y x_Q j₁) fun heq ↦ ?_
      have h0 : thresholdLoss P_Y x_Q j₁ = 0 := by
        rw [thresholdLoss_def, heq, sub_self]
        norm_num
      linarith
    have hPj : sortedProb P_Y x_Q j₁ ≠ sortedProb P_Y x_Q j := by
      intro heq
      have hloss_eq : thresholdLoss P_Y x_Q j₁ = thresholdLoss P_Y x_Q j := by
        rw [thresholdLoss_def, thresholdLoss_def, heq]
      linarith
    let γ : ℝ := B - thresholdLoss P_Y x_Q j
    let Δ : ℝ := thresholdLoss P_Y x_Q j₁ - thresholdLoss P_Y x_Q j
    have hΔ_pos : 0 < Δ := sub_pos.mpr hj_lt_j₁_loss
    have hγ_nonneg : 0 ≤ γ := sub_nonneg.mpr hj_mem
    have hγ_le_Δ : γ ≤ Δ := by dsimp only [γ, Δ]; linarith
    let α : ℝ := γ / Δ
    have hα_nonneg : 0 ≤ α := div_nonneg hγ_nonneg hΔ_pos.le
    have hα_le_one : α ≤ 1 := (div_le_one hΔ_pos).mpr hγ_le_Δ
    have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le_one
    let w : Fin M → ℝ := fun t ↦
      (Pi.single j (1 - α) : Fin M → ℝ) t + (Pi.single j₁ α : Fin M → ℝ) t
    have hw_nonneg : ∀ t : Fin M, 0 ≤ w t := fun t ↦ by
      dsimp only [w]
      simp only [Pi.single_apply]
      split_ifs <;> linarith
    have hw_sum : ∑ t : Fin M, w t = 1 := by
      simp only [w, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    have hw_loss : ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B := by
      have hsum_loss :
          ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t =
            (1 - α) * thresholdLoss P_Y x_Q j + α * thresholdLoss P_Y x_Q j₁ := by
        simp only [w, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hval : (1 - α) * thresholdLoss P_Y x_Q j + α * thresholdLoss P_Y x_Q j₁ = B := by
        dsimp only [α]
        have h1 : (1 - γ / Δ) * thresholdLoss P_Y x_Q j + (γ / Δ) * thresholdLoss P_Y x_Q j₁ =
            thresholdLoss P_Y x_Q j + (γ / Δ) * Δ := by
          dsimp only [Δ]
          ring
        rw [h1, div_mul_cancel₀ _ hΔ_pos.ne']
        dsimp only [γ]
        ring
      rw [hsum_loss, hval]
    have hw_mem : w ∈ continuousAssignSet P_Y x_Q B := ⟨⟨hw_nonneg, hw_sum⟩, hw_loss⟩
    have hw_min :
        IsMinOn (fun u ↦ ∑ t : Fin M, u t * sortedProb P_Y x_Q t)
          (continuousAssignSet P_Y x_Q B) w := by
      rw [isMinOn_iff]
      intro u hu
      have hw_obj :
          ∑ t : Fin M, w t * sortedProb P_Y x_Q t =
            (1 - α) * sortedProb P_Y x_Q j + α * sortedProb P_Y x_Q j₁ := by
        simp only [w, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have htwop := two_point_convex_prob_eq P_Y x_Q j hjl hP1 hPj γ
      dsimp only at htwop
      rw [hw_obj]
      change (1 - α) * sortedProb P_Y x_Q j + α * sortedProb P_Y x_Q j₁ ≤
        ∑ t : Fin M, u t * sortedProb P_Y x_Q t
      rw [htwop]
      have hB_eq : B = thresholdLoss P_Y x_Q j + γ := by dsimp only [γ]; ring
      rw [continuousAssignSet_def, Set.mem_ofPred_eq, hB_eq] at hu
      exact adjacent_two_point_lower_bound P_Y x_Q j hjl hP1 hu
    have hsupp : ∀ t : Fin M, w t ≠ 0 → t = j ∨ (t : ℕ) = (j : ℕ) + 1 := by
      intro t ht
      by_cases htj : t = j
      · exact Or.inl htj
      · by_cases htj₁ : t = j₁
        · exact Or.inr (congrArg Fin.val htj₁)
        · exact False.elim (ht (by simp [w, htj, htj₁]))
    have hcard : (Finset.univ.filter fun t : Fin M ↦ w t ≠ 0).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun t : Fin M ↦ w t ≠ 0) ⊆
          ({j, j₁} : Finset (Fin M)) := by
        intro t ht
        rcases hsupp t (Finset.mem_filter.mp ht).2 with rfl | hval
        · simp
        · have : t = j₁ := Fin.ext hval
          simp [this]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    exact ⟨w, hw_mem, hw_min, hcard, j, hsupp⟩

/-- Lower bound on the expected true posterior probability of any maximum-estimate label predictor
`y_hat` in terms of the conditional excessive risk: if the conditional excessive risk is at most
`\frac{1}{2}(P_1 - P_j)^2 + \gamma`, then the expected posterior accuracy is at least
`P_j - 2\gamma / (2 P_1 - P_j - P_{j+1})`. -/
theorem expected_predLabel_prob_ge [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    {y_hat : (Fin n → Fin M) → Fin M}
    (hPred : ∀ ySeq : Fin n → Fin M, IsPredLabel f xSeq ySeq x_Q (y_hat ySeq))
    {γ : ℝ}
    (hRisk : excessiveRisk P_Y f xSeq x_Q ≤ thresholdLoss P_Y x_Q j + γ) :
    sortedProb P_Y x_Q j -
        2 * γ /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) ≤
      condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (y_hat ySeq)) := by
  let σ : (Fin n → Fin M) → Fin M := fun ySeq ↦ (Tuple.sortDesc (P_Y x_Q)).symm (y_hat ySeq)
  have hobj :
      ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * sortedProb P_Y x_Q t =
        condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (y_hat ySeq)) := by
    rw [sum_discreteAssignWeight_mul]
    simp [σ]
  have hB :
      ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * thresholdLoss P_Y x_Q t ≤
        thresholdLoss P_Y x_Q j + γ := by
    rw [sum_discreteAssignWeight_mul]
    have hle : condExpectScalar P_Y xSeq (fun ySeq ↦ thresholdLoss P_Y x_Q (σ ySeq)) ≤
        excessiveRisk P_Y f xSeq x_Q := by
      rw [condExpectScalar_def, excessiveRisk_def, condExpectScalar_def]
      refine Finset.sum_le_sum fun ySeq _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (thresholdLoss_le_mseRisk_of_isPredLabel P_Y f xSeq ySeq x_Q (hPred ySeq))
        (hPY.demoLabelProb_nonneg xSeq ySeq)
    exact hle.trans hRisk
  rw [← hobj]
  exact continuous_relaxation_le_discreteAssign hPY xSeq x_Q σ hB
    (fun _ hw ↦ adjacent_two_point_lower_bound P_Y x_Q j hjl hP1 hw)

/-- Exact-equality formulation of the expected posterior accuracy bound for the canonical label
predictor `predLabel f xSeq ySeq x_Q`: if the conditional excessive risk equals
`\frac{1}{2}(P_1 - P_j)^2 + \gamma`, then the expected posterior accuracy is at least
`P_j - 2\gamma / (2 P_1 - P_j - P_{j+1})`. -/
theorem expected_predLabel_prob_ge_of_eq [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    {γ : ℝ}
    (hRisk : excessiveRisk P_Y f xSeq x_Q = thresholdLoss P_Y x_Q j + γ) :
    sortedProb P_Y x_Q j -
        2 * γ /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) ≤
      condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (predLabel f xSeq ySeq x_Q)) :=
  expected_predLabel_prob_ge hPY f xSeq x_Q j hjl hP1
    (fun ySeq ↦ isPredLabel_predLabel f xSeq ySeq x_Q) hRisk.le

/-- Formulation of the expected posterior accuracy bound under the standing strict-maximum
assumption `P_1 > P_t` for all `t ≠ 0` and interval condition
`0 ≤ γ < \frac{1}{2}(P_1 - P_{j+1})^2 - \frac{1}{2}(P_1 - P_j)^2`. -/
theorem expected_predLabel_prob_ge_of_strictMax [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X)
    (hStrictMax : ∀ t : Fin M, t ≠ ⟨0, NeZero.pos M⟩ →
      sortedProb P_Y x_Q t < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    {γ : ℝ} (hγ_nonneg : 0 ≤ γ)
    (hγ_lt : γ < thresholdLoss P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ - thresholdLoss P_Y x_Q j)
    (hRisk : excessiveRisk P_Y f xSeq x_Q = thresholdLoss P_Y x_Q j + γ) :
    sortedProb P_Y x_Q j -
        2 * γ /
          (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
            sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) ≤
      condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (predLabel f xSeq ySeq x_Q)) ∧
      excessiveRisk P_Y f xSeq x_Q ∈
        Set.Ico (thresholdLoss P_Y x_Q j) (thresholdLoss P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) := by
  have hj1_ne : (⟨(j : ℕ) + 1, hjl⟩ : Fin M) ≠ ⟨0, NeZero.pos M⟩ := by
    intro h
    have hval := congrArg Fin.val h
    exact Nat.succ_ne_zero j.1 hval
  refine ⟨expected_predLabel_prob_ge_of_eq hPY f xSeq x_Q j hjl
    (hStrictMax ⟨(j : ℕ) + 1, hjl⟩ hj1_ne) hRisk, ?_⟩
  rw [Set.mem_Ico, hRisk]
  constructor <;> linarith

end ExcessiveRiskErrorBound

end Papers.arxiv_2509_20882
