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

public import Papers.arxiv_2509_20882.Model
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Pointwise Label Prediction Thresholds and Discrete-to-Continuous Relaxation

This module formalizes the first part of Section 4.4 and
Appendices A.5–A.6 of *On Theoretical
Interpretations of Concept-Based In-Context Learning* (`arXiv:2509.20882v2`) by Huaze Tang,
Tianren Peng, and Shao-lun Huang:

1. **Sorted query posterior probabilities and threshold risk levels**:
   descending rearrangement `sortedProb` (`P_1 \ge P_2 \ge \dots \ge P_M`) via `Tuple.sortDesc`
   and threshold squared-risk levels `thresholdLoss` (`\ell_j = \frac{1}{2}(P_1 - P_j)^2`).
2. **Maximum-probability label predictor**:
   maximum-estimate predicate `IsPredLabel` and canonical
   tie-breaking selector `predLabel`.
3. **Pointwise mean-squared risk threshold guarantee**:
   pairwise risk bound `pair_sq_sub_le_mseRisk`, contrapositive threshold bound
   `thresholdLoss_le_mseRisk_of_isPredLabel`, pointwise rank guarantee
   `label_pred_prob_ge_of_mseRisk_lt`, specialization
   `predLabel_prob_ge_of_mseRisk_lt`, and Maximum a Posteriori (MAP) reduction
   `predLabel_prob_eq_max_of_mseRisk_lt`.
4. **Discrete-to-continuous relaxation and adjacent discrete slopes**:
   discrete assignment weights `discreteAssignWeight` and feasible set `discreteAssignSet`
   (`\label{prob:assign}`, `\mathcal{S}_1`), continuous simplex relaxation predicate
   `IsContinuousAssignWeight` and compact feasible set `continuousAssignSet`
   (`\label{prob:continus_assign}`, `\mathcal{S}_2`) backed by `ProbabilityTheory.IsProbDist`,
   inclusion, minimizer existence, minimum comparison, CB-ICL bridge,
   and strict monotonicity of adjacent discrete slopes `adjDiscreteSlope`.

## Main declarations

* `Papers.arxiv_2509_20882.sortedProb`, `Papers.arxiv_2509_20882.antitone_sortedProb`,
  `Papers.arxiv_2509_20882.sortedProb_le_sortedProb_zero`,
  `Papers.arxiv_2509_20882.le_sortedProb_zero`,
  `Papers.arxiv_2509_20882.thresholdLoss`, `Papers.arxiv_2509_20882.monotone_thresholdLoss`.
* `Papers.arxiv_2509_20882.IsPredLabel`, `Papers.arxiv_2509_20882.predLabel`,
  `Papers.arxiv_2509_20882.isPredLabel_predLabel`.
* `Papers.arxiv_2509_20882.thresholdLoss_le_mseRisk_of_isPredLabel`,
  `Papers.arxiv_2509_20882.label_pred_prob_ge_of_mseRisk_lt`,
  `Papers.arxiv_2509_20882.predLabel_prob_ge_of_mseRisk_lt`,
  `Papers.arxiv_2509_20882.predLabel_prob_eq_max_of_mseRisk_lt`.
* `Papers.arxiv_2509_20882.discreteAssignWeight`,
  `Papers.arxiv_2509_20882.IsCondProbDist.isProbDist_discreteAssignWeight`,
  `Papers.arxiv_2509_20882.IsContinuousAssignWeight`,
  `Papers.arxiv_2509_20882.discreteAssignSet`, `Papers.arxiv_2509_20882.continuousAssignSet`,
  `Papers.arxiv_2509_20882.discreteAssignSet_subset_continuousAssignSet`,
  `Papers.arxiv_2509_20882.isCompact_continuousAssignSet`,
  `Papers.arxiv_2509_20882.continuousAssignSet_nonempty`,
  `Papers.arxiv_2509_20882.exists_isMinOn_continuousAssignSet`,
  `Papers.arxiv_2509_20882.exists_isMinOn_discreteAssignSet`,
  `Papers.arxiv_2509_20882.discreteAssign_min_ge_continuousAssign_min`,
  `Papers.arxiv_2509_20882.discreteAssignSet_nonempty_of_excessiveRisk_le`,
  `Papers.arxiv_2509_20882.expected_predLabel_prob_ge_assign_min`,
  `Papers.arxiv_2509_20882.exists_discreteAssign_continuousAssign_min_le_expected_predLabel_prob`,
  `Papers.arxiv_2509_20882.isContinuousAssignWeight_discreteAssignWeight`,
  `Papers.arxiv_2509_20882.continuous_relaxation_le_discreteAssign`,
  `Papers.arxiv_2509_20882.discreteSlope_eq`,
  `Papers.arxiv_2509_20882.adjDiscreteSlope`, `Papers.arxiv_2509_20882.adjDiscreteSlope_eq`,
  `Papers.arxiv_2509_20882.strictMono_adjDiscreteSlope`,
  `Papers.arxiv_2509_20882.two_mul_sortedProb_zero_sub_pos`.

## Source correspondence

* Section 4.4 (`main.tex`, lines 287–305):
  - Label predictor Equation (24) (`\label{equ:label_predictor}`, lines 290–293):
    `sortedProb`, `antitone_sortedProb`, `IsPredLabel`, `predLabel`, `isPredLabel_predLabel`.
  - Lemma 4.5 (`\label{lem:lebel_pred_error}`, lines 295–305) and Appendix A.5
    (`\label{append:lemma2_proof}`, lines 1050–1090):
    `pair_sq_sub_le_mseRisk`, `thresholdLoss_le_mseRisk_of_isPredLabel`,
    `label_pred_prob_ge_of_mseRisk_lt`, `predLabel_prob_ge_of_mseRisk_lt`,
    `predLabel_prob_eq_max_of_mseRisk_lt`.
* Appendix A.6 (`\label{append:theorem4_proof}`, lines 1092–1190):
  `discreteAssignWeight`, `discreteAssignSet`,
  `IsContinuousAssignWeight`, `continuousAssignSet`,
  Lemma A.18 (`\label{lem:dis_2_con}`, lines 1119–1155), and discrete-slope monotonicity
  in Lemma A.19 (`\label{lem:extreme_two_support}`, lines 1181–1189).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators ProbabilityTheory

/-! ### 1. Sorted query posterior probabilities and threshold risk levels -/

section SortedProbabilities

variable {X : Type*} {M K n : ℕ}

/-- The `(j + 1)`-th largest conditional label probability `P_j` among
`{P_{Y|X}(y \mid x_Q)}_{y=1}^M`, indexed by `j : Fin M` in descending order via `Tuple.sortDesc`. -/
noncomputable def sortedProb (P_Y : X → Fin M → ℝ) (x_Q : X) (j : Fin M) : ℝ :=
  P_Y x_Q (Tuple.sortDesc (P_Y x_Q) j)

/-- Definitional unfolding of `sortedProb`. -/
theorem sortedProb_def (P_Y : X → Fin M → ℝ) (x_Q : X) (j : Fin M) :
    sortedProb P_Y x_Q j = P_Y x_Q (Tuple.sortDesc (P_Y x_Q) j) := rfl

/-- The sorted conditional probabilities `sortedProb P_Y x_Q` are antitone (non-increasing). -/
theorem antitone_sortedProb (P_Y : X → Fin M → ℝ) (x_Q : X) :
    Antitone (sortedProb P_Y x_Q) :=
  Tuple.antitone_sortDesc (P_Y x_Q)

/-- Evaluating `sortedProb P_Y x_Q` at the inverse sorting rank of `y` recovers `P_Y x_Q y`. -/
@[simp]
theorem sortedProb_symm_apply (P_Y : X → Fin M → ℝ) (x_Q : X) (y : Fin M) :
    sortedProb P_Y x_Q ((Tuple.sortDesc (P_Y x_Q)).symm y) = P_Y x_Q y := by
  simp [sortedProb_def]

/-- Every sorted probability `sortedProb P_Y x_Q j` is at most the largest probability
`P_1 = sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩`. -/
theorem sortedProb_le_sortedProb_zero [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (j : Fin M) :
    sortedProb P_Y x_Q j ≤ sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ :=
  antitone_sortedProb P_Y x_Q (Nat.zero_le j.1)

/-- Every conditional label probability `P_Y x_Q y` is at most the top sorted probability
`P_1 = sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩`. -/
theorem le_sortedProb_zero [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (y : Fin M) :
    P_Y x_Q y ≤ sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ := by
  rw [← sortedProb_symm_apply P_Y x_Q y]
  exact sortedProb_le_sortedProb_zero P_Y x_Q _

/-- Threshold mean-squared risk level `\ell_j = \frac{1}{2}(P_1 - P_j)^2` associated with the
`j`-th sorted posterior probability at query `x_Q`. -/
noncomputable def thresholdLoss [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (j : Fin M) : ℝ :=
  (1 / 2 : ℝ) * (sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ - sortedProb P_Y x_Q j) ^ 2

/-- Definitional unfolding of `thresholdLoss`. -/
theorem thresholdLoss_def [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (j : Fin M) :
    thresholdLoss P_Y x_Q j =
      (1 / 2 : ℝ) * (sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ - sortedProb P_Y x_Q j) ^ 2 := rfl

/-- The top threshold risk level `\ell_1` at index `0` vanishes. -/
@[simp]
theorem thresholdLoss_zero [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) :
    thresholdLoss P_Y x_Q 0 = 0 := by
  simp [thresholdLoss_def]

/-- Every threshold risk level `\ell_j` is non-negative. -/
theorem thresholdLoss_nonneg [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (j : Fin M) :
    0 ≤ thresholdLoss P_Y x_Q j := by
  rw [thresholdLoss_def]
  positivity

/-- The threshold risk levels `j ↦ thresholdLoss P_Y x_Q j` are monotone (non-decreasing). -/
theorem monotone_thresholdLoss [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) :
    Monotone (thresholdLoss P_Y x_Q) := by
  intro i j hij
  rw [thresholdLoss_def, thresholdLoss_def]
  have hji : sortedProb P_Y x_Q j ≤ sortedProb P_Y x_Q i := antitone_sortedProb P_Y x_Q hij
  have hi0 : sortedProb P_Y x_Q i ≤ sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ :=
    sortedProb_le_sortedProb_zero P_Y x_Q i
  nlinarith

/-- Factorization of the difference of two threshold risk levels:
`\ell_j - \ell_i = \frac{1}{2}(P_i - P_j)(2 P_1 - P_i - P_j)`. -/
theorem thresholdLoss_sub_thresholdLoss [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (i j : Fin M) :
    thresholdLoss P_Y x_Q j - thresholdLoss P_Y x_Q i =
      (1 / 2 : ℝ) * (sortedProb P_Y x_Q i - sortedProb P_Y x_Q j) *
        (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
          sortedProb P_Y x_Q i - sortedProb P_Y x_Q j) := by
  rw [thresholdLoss_def, thresholdLoss_def]
  ring

end SortedProbabilities

/-! ### 2. Maximum-probability label predictor -/

section LabelPredictor

variable {X : Type*} {M K n : ℕ}

/-- A label `y_hat : Fin M` is a predicted label maximizing the CB-ICL posterior estimate at query
`x_Q` (`\hat{y}_{\max} \in \arg\max_y \hat{P}_{Y|X}(y \mid x_Q)`) if
`\hat{P}_{Y|X}(y \mid x_Q) \le \hat{P}_{Y|X}(\hat{y}_{\max} \mid x_Q)` for all `y : Fin M`. -/
def IsPredLabel (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M)
    (x_Q : X) (y_hat : Fin M) : Prop :=
  ∀ y : Fin M, hatPY f xSeq ySeq x_Q y ≤ hatPY f xSeq ySeq x_Q y_hat

/-- Definitional unfolding of `IsPredLabel`. -/
theorem isPredLabel_def (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M)
    (x_Q : X) (y_hat : Fin M) :
    IsPredLabel f xSeq ySeq x_Q y_hat ↔
      ∀ y : Fin M, hatPY f xSeq ySeq x_Q y ≤ hatPY f xSeq ySeq x_Q y_hat := Iff.rfl

/-- Canonical maximum-probability predicted label
`\hat{y}_{\max} = \arg\max_y \hat{P}_{Y|X}(y \mid x_Q)` obtained by taking the top index of
`Tuple.sortDesc (hatPY f xSeq ySeq x_Q)`. -/
noncomputable def predLabel [NeZero M] (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) (x_Q : X) : Fin M :=
  Tuple.sortDesc (hatPY f xSeq ySeq x_Q) ⟨0, NeZero.pos M⟩

/-- Definitional unfolding of `predLabel`. -/
theorem predLabel_def [NeZero M] (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) (x_Q : X) :
    predLabel f xSeq ySeq x_Q = Tuple.sortDesc (hatPY f xSeq ySeq x_Q) ⟨0, NeZero.pos M⟩ := rfl

/-- The canonical predicted label `predLabel f xSeq ySeq x_Q` maximizes `hatPY f xSeq ySeq x_Q`. -/
theorem isPredLabel_predLabel [NeZero M] (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X)
    (ySeq : Fin n → Fin M) (x_Q : X) :
    IsPredLabel f xSeq ySeq x_Q (predLabel f xSeq ySeq x_Q) := by
  intro y
  exact le_sortedProb_zero (fun x ↦ hatPY f xSeq ySeq x) x_Q y

end LabelPredictor

/-! ### 3. Pointwise mean-squared risk threshold guarantee -/

section PointwiseErrorGuarantee

variable {X : Type*} {M K n : ℕ}

/-- Two-variable quadratic optimization lower bound: whenever `u ≤ v` and `P_s ≤ P₁`,
`\frac{1}{2}(P_1 - P_s)^2 \le (u - P_1)^2 + (v - P_s)^2`. -/
private theorem two_var_sq_sum_ge_half_sq_sub {P₁ P_s u v : ℝ} (huv : u ≤ v) (hP : P_s ≤ P₁) :
    (1 / 2 : ℝ) * (P₁ - P_s) ^ 2 ≤ (u - P₁) ^ 2 + (v - P_s) ^ 2 := by
  have h1 : 0 ≤ (u + v - P₁ - P_s) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (v - u) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (v - u) * (P₁ - P_s) := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hP)
  have hid : (u - P₁) ^ 2 + (v - P_s) ^ 2 - (1 / 2 : ℝ) * (P₁ - P_s) ^ 2 =
      (1 / 2 : ℝ) * (u + v - P₁ - P_s) ^ 2 + (1 / 2 : ℝ) * (v - u) ^ 2 +
        (v - u) * (P₁ - P_s) := by ring
  linarith

/-- The mean-squared risk `mseRisk P_Y f xSeq ySeq x_Q` is always non-negative. -/
theorem mseRisk_nonneg (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X) :
    0 ≤ mseRisk P_Y f xSeq ySeq x_Q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For any two distinct labels `y₁ ≠ y₂`, the sum of squared errors at `y₁` and `y₂` is at most
the full mean-squared risk `mseRisk P_Y f xSeq ySeq x_Q`. -/
theorem pair_sq_sub_le_mseRisk (P_Y : X → Fin M → ℝ) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X) {y₁ y₂ : Fin M} (hne : y₁ ≠ y₂) :
    (hatPY f xSeq ySeq x_Q y₁ - P_Y x_Q y₁) ^ 2 +
      (hatPY f xSeq ySeq x_Q y₂ - P_Y x_Q y₂) ^ 2 ≤ mseRisk P_Y f xSeq ySeq x_Q := by
  classical
  have hpair :=
    Finset.sum_pair (f := fun y : Fin M ↦ (hatPY f xSeq ySeq x_Q y - P_Y x_Q y) ^ 2) hne
  rw [mseRisk_def, ← hpair]
  exact Finset.sum_le_univ_sum_of_nonneg fun y ↦ sq_nonneg _

/-- If the estimated probability at sorted rank `s` is at least the estimated probability at the
true top label `Tuple.sortDesc (P_Y x_Q) ⟨0, NeZero.pos M⟩`, then the mean-squared risk is at
least `thresholdLoss P_Y x_Q s = \frac{1}{2}(P_1 - P_s)^2`. -/
theorem thresholdLoss_le_mseRisk_of_hatPY_le [NeZero M] (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X)
    (s : Fin M)
    (hhat : hatPY f xSeq ySeq x_Q (Tuple.sortDesc (P_Y x_Q) ⟨0, NeZero.pos M⟩) ≤
      hatPY f xSeq ySeq x_Q (Tuple.sortDesc (P_Y x_Q) s)) :
    thresholdLoss P_Y x_Q s ≤ mseRisk P_Y f xSeq ySeq x_Q := by
  by_cases hs : s = ⟨0, NeZero.pos M⟩
  · subst hs
    simp [thresholdLoss_zero, mseRisk_nonneg]
  · have hne : Tuple.sortDesc (P_Y x_Q) ⟨0, NeZero.pos M⟩ ≠ Tuple.sortDesc (P_Y x_Q) s :=
      (Tuple.sortDesc (P_Y x_Q)).injective.ne (Ne.symm hs)
    have hP : sortedProb P_Y x_Q s ≤ sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ :=
      sortedProb_le_sortedProb_zero P_Y x_Q s
    have hquad := two_var_sq_sum_ge_half_sq_sub hhat hP
    have hpair := pair_sq_sub_le_mseRisk P_Y f xSeq ySeq x_Q hne
    rw [thresholdLoss_def]
    exact hquad.trans hpair

/-- Contrapositive pointwise lower bound: for any predicted label `y_hat` maximizing
`hatPY f xSeq ySeq x_Q`, the threshold risk level at the sorted rank
`s = (Tuple.sortDesc (P_Y x_Q)).symm y_hat` of `y_hat` is at most `mseRisk P_Y f xSeq ySeq x_Q`. -/
theorem thresholdLoss_le_mseRisk_of_isPredLabel [NeZero M] (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X)
    {y_hat : Fin M} (hPred : IsPredLabel f xSeq ySeq x_Q y_hat) :
    thresholdLoss P_Y x_Q ((Tuple.sortDesc (P_Y x_Q)).symm y_hat) ≤
      mseRisk P_Y f xSeq ySeq x_Q := by
  apply thresholdLoss_le_mseRisk_of_hatPY_le
  rw [Equiv.apply_symm_apply]
  exact hPred _

/-- If the mean-squared risk satisfies
`\ell(x^n, y^n; x_Q) < \frac{1}{2}(P_1 - P_{j+1})^2`, then any predicted label `y_hat` maximizing
`\hat{P}_{Y|X}(\cdot \mid x_Q)` has true posterior probability at least `P_j`. -/
theorem label_pred_prob_ge_of_mseRisk_lt [NeZero M] (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M) {y_hat : Fin M}
    (hPred : IsPredLabel f xSeq ySeq x_Q y_hat)
    (hRisk : mseRisk P_Y f xSeq ySeq x_Q <
      (1 / 2 : ℝ) *
        (sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) ^ 2) :
    sortedProb P_Y x_Q j ≤ P_Y x_Q y_hat := by
  let s : Fin M := (Tuple.sortDesc (P_Y x_Q)).symm y_hat
  have hs_prob : sortedProb P_Y x_Q s = P_Y x_Q y_hat := sortedProb_symm_apply P_Y x_Q y_hat
  rw [← hs_prob]
  have hle : thresholdLoss P_Y x_Q s ≤ mseRisk P_Y f xSeq ySeq x_Q :=
    thresholdLoss_le_mseRisk_of_isPredLabel P_Y f xSeq ySeq x_Q hPred
  have hlt : thresholdLoss P_Y x_Q s < thresholdLoss P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ :=
    hle.trans_lt hRisk
  have hsj : s ≤ j := by
    by_contra! hgt
    have hj1s : (⟨(j : ℕ) + 1, hjl⟩ : Fin M) ≤ s := hgt
    exact not_le_of_gt hlt (monotone_thresholdLoss P_Y x_Q hj1s)
  exact antitone_sortedProb P_Y x_Q hsj

/-- Specialization of the pointwise mean-squared risk threshold guarantee to the canonical label
predictor `predLabel f xSeq ySeq x_Q`. -/
theorem predLabel_prob_ge_of_mseRisk_lt [NeZero M] (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hRisk : mseRisk P_Y f xSeq ySeq x_Q <
      (1 / 2 : ℝ) *
        (sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩) ^ 2) :
    sortedProb P_Y x_Q j ≤ P_Y x_Q (predLabel f xSeq ySeq x_Q) :=
  label_pred_prob_ge_of_mseRisk_lt P_Y f xSeq ySeq x_Q j hjl
    (isPredLabel_predLabel f xSeq ySeq x_Q) hRisk

/-- Reduction of the CB-ICL label predictor to the Maximum a Posteriori (MAP) decision when
`\ell(x^n, y^n; x_Q) < \frac{1}{2}(P_1 - P_2)^2`: the predicted label achieves the maximum true
posterior probability `P_1`. -/
theorem predLabel_prob_eq_max_of_mseRisk_lt [NeZero M] (P_Y : X → Fin M → ℝ)
    (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (ySeq : Fin n → Fin M) (x_Q : X)
    (hM : 1 < M)
    (hRisk : mseRisk P_Y f xSeq ySeq x_Q <
      (1 / 2 : ℝ) *
        (sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ - sortedProb P_Y x_Q ⟨1, hM⟩) ^ 2) :
    P_Y x_Q (predLabel f xSeq ySeq x_Q) = sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ := by
  apply le_antisymm (le_sortedProb_zero P_Y x_Q _)
  exact predLabel_prob_ge_of_mseRisk_lt P_Y f xSeq ySeq x_Q ⟨0, NeZero.pos M⟩ hM hRisk

end PointwiseErrorGuarantee

/-! ### 4. Discrete-to-continuous relaxation and adjacent discrete slopes -/

section DiscreteToContinuous

variable {X : Type*} {M K n : ℕ}

/-- Discrete assignment weight
`w_t = \sum_{y^n : \sigma(y^n) = t} P_{Y^n|X^n}(y^n \mid x^n)` induced by an assignment
`\sigma : (Fin n → Fin M) → Fin M` of demonstration label sequences to sorted rank indices. -/
def discreteAssignWeight (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (σ : (Fin n → Fin M) → Fin M) (t : Fin M) : ℝ :=
  ∑ ySeq ∈ Finset.univ.filter (fun ySeq ↦ σ ySeq = t), demoLabelProb P_Y xSeq ySeq

/-- Definitional unfolding of `discreteAssignWeight`. -/
theorem discreteAssignWeight_def (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (σ : (Fin n → Fin M) → Fin M) (t : Fin M) :
    discreteAssignWeight P_Y xSeq σ t =
      ∑ ySeq ∈ Finset.univ.filter (fun ySeq ↦ σ ySeq = t), demoLabelProb P_Y xSeq ySeq := rfl

/-- Under `IsCondProbDist P_Y`, every discrete assignment weight `discreteAssignWeight P_Y xSeq σ t`
is non-negative. -/
theorem IsCondProbDist.discreteAssignWeight_nonneg {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y)
    (xSeq : Fin n → X) (σ : (Fin n → Fin M) → Fin M) (t : Fin M) :
    0 ≤ discreteAssignWeight P_Y xSeq σ t :=
  Finset.sum_nonneg fun ySeq _ ↦ hPY.demoLabelProb_nonneg xSeq ySeq

/-- For any function `g : Fin M → ℝ`, the weighted sum of `g` against
`discreteAssignWeight P_Y xSeq σ` equals the conditional expectation of `ySeq ↦ g (σ ySeq)`. -/
theorem sum_discreteAssignWeight_mul (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (σ : (Fin n → Fin M) → Fin M) (g : Fin M → ℝ) :
    ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * g t =
      condExpectScalar P_Y xSeq (fun ySeq ↦ g (σ ySeq)) := by
  simp_rw [discreteAssignWeight_def, Finset.sum_mul, condExpectScalar_def]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Fin M))) (t := (Finset.univ : Finset (Fin M)))
    (g := σ) (fun _ _ ↦ Finset.mem_univ _)
    (fun ySeq ↦ demoLabelProb P_Y xSeq ySeq * g (σ ySeq))
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hfib
  refine Finset.sum_congr rfl fun ySeq hy ↦ ?_
  rw [(Finset.mem_filter.mp hy).2]

/-- Under `IsCondProbDist P_Y`, the discrete assignment weights sum to `1`. -/
@[simp]
theorem IsCondProbDist.sum_discreteAssignWeight_eq_one {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (xSeq : Fin n → X) (σ : (Fin n → Fin M) → Fin M) :
    ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t = 1 := by
  have h1 := sum_discreteAssignWeight_mul P_Y xSeq σ (fun _ ↦ (1 : ℝ))
  simp only [mul_one, condExpectScalar_def] at h1
  rw [h1, hPY.sum_demoLabelProb_eq_one]

/-- Under `IsCondProbDist P_Y`, the discrete assignment weights `discreteAssignWeight P_Y xSeq σ`
form a probability distribution on `Fin M`. -/
theorem IsCondProbDist.isProbDist_discreteAssignWeight {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (xSeq : Fin n → X) (σ : (Fin n → Fin M) → Fin M) :
    IsProbDist (discreteAssignWeight P_Y xSeq σ) :=
  ⟨hPY.discreteAssignWeight_nonneg xSeq σ, hPY.sum_discreteAssignWeight_eq_one xSeq σ⟩

/-- Feasibility predicate for the continuous assignment relaxation problem: `w : Fin M → ℝ` is a
finite probability distribution (`ProbabilityTheory.IsProbDist w`) satisfying the expected
threshold loss bound `∑_t w_t \ell_t ≤ B`. -/
def IsContinuousAssignWeight [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (B : ℝ) (w : Fin M → ℝ) : Prop :=
  IsProbDist w ∧ ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B

/-- Definitional unfolding of `IsContinuousAssignWeight`. -/
theorem isContinuousAssignWeight_def [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (B : ℝ) (w : Fin M → ℝ) :
    IsContinuousAssignWeight P_Y x_Q B w ↔
      IsProbDist w ∧ ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B := Iff.rfl

/-- Characterization of `IsContinuousAssignWeight` by coordinatewise non-negativity, unit
simplex sum, and expected threshold loss bound. -/
theorem isContinuousAssignWeight_iff [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (B : ℝ) (w : Fin M → ℝ) :
    IsContinuousAssignWeight P_Y x_Q B w ↔
      (∀ t : Fin M, 0 ≤ w t) ∧ (∑ t : Fin M, w t = 1) ∧
        ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B := by
  rw [isContinuousAssignWeight_def, isProbDist_iff, and_assoc]

/-- Every continuous feasible assignment weight vector satisfies `ProbabilityTheory.IsProbDist`. -/
theorem IsContinuousAssignWeight.isProbDist [NeZero M] {P_Y : X → Fin M → ℝ} {x_Q : X}
    {B : ℝ} {w : Fin M → ℝ} (hw : IsContinuousAssignWeight P_Y x_Q B w) :
    IsProbDist w :=
  hw.1

/-- Every coordinate of a continuous feasible assignment weight vector is non-negative. -/
theorem IsContinuousAssignWeight.nonneg [NeZero M] {P_Y : X → Fin M → ℝ} {x_Q : X}
    {B : ℝ} {w : Fin M → ℝ} (hw : IsContinuousAssignWeight P_Y x_Q B w) (t : Fin M) :
    0 ≤ w t :=
  hw.isProbDist.nonneg t

/-- The coordinates of a continuous feasible assignment weight vector sum to `1`. -/
theorem IsContinuousAssignWeight.sum_eq_one [NeZero M] {P_Y : X → Fin M → ℝ} {x_Q : X}
    {B : ℝ} {w : Fin M → ℝ} (hw : IsContinuousAssignWeight P_Y x_Q B w) :
    ∑ t : Fin M, w t = 1 :=
  hw.isProbDist.sum_eq_one

/-- Every continuous feasible assignment weight vector satisfies the threshold loss budget `B`. -/
theorem IsContinuousAssignWeight.loss_le [NeZero M] {P_Y : X → Fin M → ℝ} {x_Q : X}
    {B : ℝ} {w : Fin M → ℝ} (hw : IsContinuousAssignWeight P_Y x_Q B w) :
    ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B :=
  hw.2

/-- Feasible set `\mathcal{S}_1` of the discrete assignment optimization problem: weight vectors
induced by assignments `\sigma : (Fin n → Fin M) → Fin M` whose expected threshold loss is at
most `B`. -/
def discreteAssignSet [NeZero M] (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X)
    (B : ℝ) : Set (Fin M → ℝ) :=
  {w | ∃ σ : (Fin n → Fin M) → Fin M,
    w = discreteAssignWeight P_Y xSeq σ ∧
      ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B}

/-- Definitional unfolding of `discreteAssignSet`. -/
theorem discreteAssignSet_def [NeZero M] (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) (x_Q : X)
    (B : ℝ) :
    discreteAssignSet P_Y xSeq x_Q B =
      {w | ∃ σ : (Fin n → Fin M) → Fin M,
        w = discreteAssignWeight P_Y xSeq σ ∧
          ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B} := rfl

/-- Feasible set `\mathcal{S}_2` of the continuous simplex relaxation problem. -/
def continuousAssignSet [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (B : ℝ) : Set (Fin M → ℝ) :=
  {w | IsContinuousAssignWeight P_Y x_Q B w}

/-- Definitional unfolding of `continuousAssignSet`. -/
theorem continuousAssignSet_def [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (B : ℝ) :
    continuousAssignSet P_Y x_Q B = {w | IsContinuousAssignWeight P_Y x_Q B w} := rfl

/-- Inclusion `\mathcal{S}_1 \subseteq \mathcal{S}_2` of the discrete assignment feasible set into
the continuous simplex relaxation feasible set: every discrete assignment weight vector satisfying
the threshold risk bound `B` is feasible for the continuous relaxation. -/
theorem isContinuousAssignWeight_discreteAssignWeight [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (xSeq : Fin n → X) (x_Q : X)
    (σ : (Fin n → Fin M) → Fin M) {B : ℝ}
    (hB : ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * thresholdLoss P_Y x_Q t ≤ B) :
    IsContinuousAssignWeight P_Y x_Q B (discreteAssignWeight P_Y xSeq σ) :=
  ⟨hPY.isProbDist_discreteAssignWeight xSeq σ, hB⟩

/-- Relaxation lower bound principle: if `L` is a lower bound on the objective
`∑_t w_t P_t` over all continuous feasible weights `IsContinuousAssignWeight P_Y x_Q B w`, then `L`
is also a lower bound for every discrete assignment `σ` with expected threshold loss at most `B`. -/
theorem continuous_relaxation_le_discreteAssign [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (xSeq : Fin n → X) (x_Q : X)
    (σ : (Fin n → Fin M) → Fin M) {B L : ℝ}
    (hB : ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * thresholdLoss P_Y x_Q t ≤ B)
    (hL : ∀ w : Fin M → ℝ, IsContinuousAssignWeight P_Y x_Q B w →
      L ≤ ∑ t : Fin M, w t * sortedProb P_Y x_Q t) :
    L ≤ ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * sortedProb P_Y x_Q t :=
  hL _ (isContinuousAssignWeight_discreteAssignWeight hPY xSeq x_Q σ hB)

/-- Set inclusion `\mathcal{S}_1 \subseteq \mathcal{S}_2` under `IsCondProbDist P_Y`. -/
theorem discreteAssignSet_subset_continuousAssignSet [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (xSeq : Fin n → X) (x_Q : X) (B : ℝ) :
    discreteAssignSet P_Y xSeq x_Q B ⊆ continuousAssignSet P_Y x_Q B := by
  rintro w ⟨σ, rfl, hB⟩
  exact isContinuousAssignWeight_discreteAssignWeight hPY xSeq x_Q σ hB

/-- The continuous relaxation feasible set `continuousAssignSet P_Y x_Q B` (`\mathcal{S}_2`) is
compact in `Fin M → ℝ`. -/
theorem isCompact_continuousAssignSet [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (B : ℝ) :
    IsCompact (continuousAssignSet P_Y x_Q B) := by
  have heq : continuousAssignSet P_Y x_Q B =
      (Set.range fun t : Convexity.StdSimplex ℝ (Fin M) ↦ (t.weights : Fin M → ℝ)) ∩
        {w : Fin M → ℝ | ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t ≤ B} := by
    ext w
    simp only [continuousAssignSet_def, isContinuousAssignWeight_def,
      isProbDist_iff_mem_stdSimplex, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hsimplex :
      IsCompact (Set.range fun t : Convexity.StdSimplex ℝ (Fin M) ↦ (t.weights : Fin M → ℝ)) :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin M)).continuous
  have hcont : Continuous (fun w : Fin M → ℝ ↦ ∑ t : Fin M, w t * thresholdLoss P_Y x_Q t) := by
    fun_prop
  rw [heq]
  exact hsimplex.inter_right (isClosed_le hcont continuous_const)

/-- Whenever `0 ≤ B`, the continuous relaxation feasible set `continuousAssignSet P_Y x_Q B` is
nonempty (inhabited by the point-mass distribution at rank `0`). -/
theorem continuousAssignSet_nonempty [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    {B : ℝ} (hB : 0 ≤ B) :
    (continuousAssignSet P_Y x_Q B).Nonempty := by
  refine ⟨Pi.single (0 : Fin M) (1 : ℝ), ?_⟩
  refine ⟨isProbDist_pi_single (0 : Fin M), ?_⟩
  simpa [Pi.single_apply, thresholdLoss_zero] using hB

/-- Existence of a minimizer `w₂` of the continuous relaxation objective `∑_t w_t P_t` on
`continuousAssignSet P_Y x_Q B` (`\mathcal{S}_2`) whenever `0 ≤ B`. -/
theorem exists_isMinOn_continuousAssignSet [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ w₂ ∈ continuousAssignSet P_Y x_Q B,
      IsMinOn (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
        (continuousAssignSet P_Y x_Q B) w₂ := by
  have hcont : Continuous (fun w : Fin M → ℝ ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t) := by
    fun_prop
  exact (isCompact_continuousAssignSet P_Y x_Q B).exists_isMinOn
    (continuousAssignSet_nonempty P_Y x_Q hB) hcont.continuousOn

/-- Existence of a minimizer `w₁` of the discrete assignment objective `∑_t w_t P_t` on
`discreteAssignSet P_Y xSeq x_Q B` (`\mathcal{S}_1`) whenever `\mathcal{S}_1` is nonempty. -/
theorem exists_isMinOn_discreteAssignSet [NeZero M] (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (x_Q : X) {B : ℝ} (hne : (discreteAssignSet P_Y xSeq x_Q B).Nonempty) :
    ∃ w₁ ∈ discreteAssignSet P_Y xSeq x_Q B,
      IsMinOn (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
        (discreteAssignSet P_Y xSeq x_Q B) w₁ := by
  classical
  have hsub : discreteAssignSet P_Y xSeq x_Q B ⊆ Set.range (discreteAssignWeight P_Y xSeq) := by
    rintro w ⟨σ, rfl, -⟩
    exact ⟨σ, rfl⟩
  have hfin : (discreteAssignSet P_Y xSeq x_Q B).Finite :=
    (Set.finite_range (discreteAssignWeight P_Y xSeq)).subset hsub
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ :=
    hfin.toFinset.exists_min_image (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
      (hfin.toFinset_nonempty.mpr hne)
  refine ⟨w₁, hfin.mem_toFinset.mp hw₁_mem, ?_⟩
  rw [isMinOn_iff]
  intro w hw
  exact hw₁_min w (hfin.mem_toFinset.mpr hw)

/-- Any discrete feasible weight `w₁ ∈ discreteAssignSet P_Y xSeq x_Q B` (`\mathcal{S}_1`) has
objective at least the minimum objective value achieved by a continuous relaxation minimizer `w₂`
on `continuousAssignSet P_Y x_Q B` (`\mathcal{S}_2`). -/
theorem discreteAssign_min_ge_continuousAssign_min [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) {xSeq : Fin n → X} {x_Q : X} {B : ℝ} {w₁ w₂ : Fin M → ℝ}
    (hw₁ : w₁ ∈ discreteAssignSet P_Y xSeq x_Q B)
    (hmin₂ : IsMinOn (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
      (continuousAssignSet P_Y x_Q B) w₂) :
    ∑ t : Fin M, w₂ t * sortedProb P_Y x_Q t ≤ ∑ t : Fin M, w₁ t * sortedProb P_Y x_Q t :=
  hmin₂ (discreteAssignSet_subset_continuousAssignSet hPY xSeq x_Q B hw₁)

private theorem discreteAssignWeight_mem_of_isPredLabel [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X)
    {y_hat : (Fin n → Fin M) → Fin M}
    (hPred : ∀ ySeq : Fin n → Fin M, IsPredLabel f xSeq ySeq x_Q (y_hat ySeq))
    {B : ℝ} (hRisk : excessiveRisk P_Y f xSeq x_Q ≤ B) :
    let σ : (Fin n → Fin M) → Fin M := fun ySeq ↦ (Tuple.sortDesc (P_Y x_Q)).symm (y_hat ySeq)
    discreteAssignWeight P_Y xSeq σ ∈ discreteAssignSet P_Y xSeq x_Q B ∧
      ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * sortedProb P_Y x_Q t =
        condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (y_hat ySeq)) ∧
      0 ≤ B := by
  intro σ
  have hobj :
      ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * sortedProb P_Y x_Q t =
        condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (y_hat ySeq)) := by
    rw [sum_discreteAssignWeight_mul]
    simp [σ]
  have hloss :
      ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * thresholdLoss P_Y x_Q t ≤ B := by
    rw [sum_discreteAssignWeight_mul]
    have hle : condExpectScalar P_Y xSeq (fun ySeq ↦ thresholdLoss P_Y x_Q (σ ySeq)) ≤
        excessiveRisk P_Y f xSeq x_Q := by
      rw [condExpectScalar_def, excessiveRisk_def, condExpectScalar_def]
      refine Finset.sum_le_sum fun ySeq _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (thresholdLoss_le_mseRisk_of_isPredLabel P_Y f xSeq ySeq x_Q (hPred ySeq))
        (hPY.demoLabelProb_nonneg xSeq ySeq)
    exact hle.trans hRisk
  have hloss_nonneg :
      0 ≤ ∑ t : Fin M, discreteAssignWeight P_Y xSeq σ t * thresholdLoss P_Y x_Q t :=
    Finset.sum_nonneg fun t _ ↦
      mul_nonneg (hPY.discreteAssignWeight_nonneg xSeq σ t) (thresholdLoss_nonneg P_Y x_Q t)
  exact ⟨⟨σ, rfl, hloss⟩, hobj, hloss_nonneg.trans hloss⟩

/-- Under `IsCondProbDist P_Y`, any label predictor `y_hat` satisfying `IsPredLabel`, and
`excessiveRisk P_Y f xSeq x_Q ≤ B`, the budget `B` is non-negative and the discrete assignment
feasible set `discreteAssignSet P_Y xSeq x_Q B` is nonempty. -/
theorem discreteAssignSet_nonempty_of_excessiveRisk_le [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X)
    {y_hat : (Fin n → Fin M) → Fin M}
    (hPred : ∀ ySeq : Fin n → Fin M, IsPredLabel f xSeq ySeq x_Q (y_hat ySeq))
    {B : ℝ} (hRisk : excessiveRisk P_Y f xSeq x_Q ≤ B) :
    0 ≤ B ∧ (discreteAssignSet P_Y xSeq x_Q B).Nonempty := by
  obtain ⟨hmem, -, hB⟩ := discreteAssignWeight_mem_of_isPredLabel hPY f xSeq x_Q hPred hRisk
  exact ⟨hB, _, hmem⟩

/-- Bridge comparing expected posterior accuracy to arbitrary discrete `(P1)` and continuous `(P2)`
minimizers: under `IsCondProbDist P_Y`, `IsPredLabel`, and `excessiveRisk P_Y f xSeq x_Q ≤ B`, any
minimizers `w₁ ∈ discreteAssignSet` and `w₂` minimizing on `continuousAssignSet` satisfy
`∑_t w₂ t * P_t ≤ ∑_t w₁ t * P_t ≤ \mathbb{E}[P_{Y|X}(\hat{y}(Y^n) \mid x_Q)]`. -/
theorem expected_predLabel_prob_ge_assign_min [NeZero M] {P_Y : X → Fin M → ℝ}
    (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ) (xSeq : Fin n → X) (x_Q : X)
    {y_hat : (Fin n → Fin M) → Fin M}
    (hPred : ∀ ySeq : Fin n → Fin M, IsPredLabel f xSeq ySeq x_Q (y_hat ySeq))
    {B : ℝ} (hRisk : excessiveRisk P_Y f xSeq x_Q ≤ B) {w₁ w₂ : Fin M → ℝ}
    (hw₁ : w₁ ∈ discreteAssignSet P_Y xSeq x_Q B)
    (hmin₁ : IsMinOn (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
      (discreteAssignSet P_Y xSeq x_Q B) w₁)
    (hmin₂ : IsMinOn (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
      (continuousAssignSet P_Y x_Q B) w₂) :
    ∑ t : Fin M, w₂ t * sortedProb P_Y x_Q t ≤ ∑ t : Fin M, w₁ t * sortedProb P_Y x_Q t ∧
      ∑ t : Fin M, w₁ t * sortedProb P_Y x_Q t ≤
        condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (y_hat ySeq)) := by
  obtain ⟨hmem, hobj, -⟩ := discreteAssignWeight_mem_of_isPredLabel hPY f xSeq x_Q hPred hRisk
  refine ⟨discreteAssign_min_ge_continuousAssign_min hPY hw₁ hmin₂, ?_⟩
  exact (hmin₁ hmem).trans_eq hobj

/-- Existential discrete-to-continuous bridge: under `IsCondProbDist P_Y`, `IsPredLabel`, and
`excessiveRisk P_Y f xSeq x_Q ≤ B`, one has `0 ≤ B`, nonemptiness of `discreteAssignSet`, and
`(P1)` / `(P2)` minimizers `w₁`, `w₂` bounding the expected posterior accuracy from below. -/
theorem exists_discreteAssign_continuousAssign_min_le_expected_predLabel_prob [NeZero M]
    {P_Y : X → Fin M → ℝ} (hPY : IsCondProbDist P_Y) (f : X → Fin M → Fin K → ℝ)
    (xSeq : Fin n → X) (x_Q : X) {y_hat : (Fin n → Fin M) → Fin M}
    (hPred : ∀ ySeq : Fin n → Fin M, IsPredLabel f xSeq ySeq x_Q (y_hat ySeq))
    {B : ℝ} (hRisk : excessiveRisk P_Y f xSeq x_Q ≤ B) :
    0 ≤ B ∧
      (discreteAssignSet P_Y xSeq x_Q B).Nonempty ∧
      ∃ w₁ ∈ discreteAssignSet P_Y xSeq x_Q B,
        ∃ w₂ ∈ continuousAssignSet P_Y x_Q B,
          IsMinOn (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
            (discreteAssignSet P_Y xSeq x_Q B) w₁ ∧
          IsMinOn (fun w ↦ ∑ t : Fin M, w t * sortedProb P_Y x_Q t)
            (continuousAssignSet P_Y x_Q B) w₂ ∧
          ∑ t : Fin M, w₂ t * sortedProb P_Y x_Q t ≤
            ∑ t : Fin M, w₁ t * sortedProb P_Y x_Q t ∧
          ∑ t : Fin M, w₁ t * sortedProb P_Y x_Q t ≤
            condExpectScalar P_Y xSeq (fun ySeq ↦ P_Y x_Q (y_hat ySeq)) := by
  obtain ⟨hB, hne⟩ := discreteAssignSet_nonempty_of_excessiveRisk_le hPY f xSeq x_Q hPred hRisk
  obtain ⟨w₁, hw₁, hmin₁⟩ := exists_isMinOn_discreteAssignSet P_Y xSeq x_Q hne
  obtain ⟨w₂, hw₂, hmin₂⟩ := exists_isMinOn_continuousAssignSet P_Y x_Q hB
  obtain ⟨h12, hacc⟩ :=
    expected_predLabel_prob_ge_assign_min hPY f xSeq x_Q hPred hRisk hw₁ hmin₁ hmin₂
  exact ⟨hB, hne, w₁, hw₁, w₂, hw₂, hmin₁, hmin₂, h12, hacc⟩

/-- Explicit formula for the discrete slope between points `(\ell_t, P_t)` and
`(\ell_{t_1}, P_{t_1})` on the threshold-loss curve:
`(P_t - P_{t_1}) / (\ell_t - \ell_{t_1}) = - 2 / (2 P_1 - P_t - P_{t_1})`. -/
theorem discreteSlope_eq [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (t t₁ : Fin M)
    (hPt : sortedProb P_Y x_Q t ≠ sortedProb P_Y x_Q t₁)
    (hden : 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
      sortedProb P_Y x_Q t - sortedProb P_Y x_Q t₁ ≠ 0) :
    (sortedProb P_Y x_Q t - sortedProb P_Y x_Q t₁) /
        (thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q t₁) =
      -2 / (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
        sortedProb P_Y x_Q t - sortedProb P_Y x_Q t₁) := by
  have hsub : thresholdLoss P_Y x_Q t - thresholdLoss P_Y x_Q t₁ =
      -(1 / 2 : ℝ) * (sortedProb P_Y x_Q t - sortedProb P_Y x_Q t₁) *
        (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
          sortedProb P_Y x_Q t - sortedProb P_Y x_Q t₁) := by
    rw [thresholdLoss_def, thresholdLoss_def]
    ring
  have hne : sortedProb P_Y x_Q t - sortedProb P_Y x_Q t₁ ≠ 0 := sub_ne_zero.mpr hPt
  rw [hsub]
  field_simp

/-- Adjacent discrete slope `s_t = (P_t - P_{t+1}) / (\ell_t - \ell_{t+1})` between consecutive
sorted ranks `t` and `t + 1`. -/
noncomputable def adjDiscreteSlope [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (t : ℕ) (ht : t + 1 < M) : ℝ :=
  (sortedProb P_Y x_Q ⟨t, Nat.lt_of_succ_lt ht⟩ - sortedProb P_Y x_Q ⟨t + 1, ht⟩) /
    (thresholdLoss P_Y x_Q ⟨t, Nat.lt_of_succ_lt ht⟩ - thresholdLoss P_Y x_Q ⟨t + 1, ht⟩)

/-- Definitional unfolding of `adjDiscreteSlope`. -/
theorem adjDiscreteSlope_def [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (t : ℕ) (ht : t + 1 < M) :
    adjDiscreteSlope P_Y x_Q t ht =
      (sortedProb P_Y x_Q ⟨t, Nat.lt_of_succ_lt ht⟩ - sortedProb P_Y x_Q ⟨t + 1, ht⟩) /
        (thresholdLoss P_Y x_Q ⟨t, Nat.lt_of_succ_lt ht⟩ - thresholdLoss P_Y x_Q ⟨t + 1, ht⟩) :=
  rfl

/-- Explicit formula for the adjacent discrete slope `s_t = -2 / (2 P_1 - P_t - P_{t+1})`
whenever `P_t ≠ P_{t+1}`. -/
theorem adjDiscreteSlope_eq [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X) (t : ℕ)
    (ht : t + 1 < M)
    (hPt : sortedProb P_Y x_Q ⟨t, Nat.lt_of_succ_lt ht⟩ ≠ sortedProb P_Y x_Q ⟨t + 1, ht⟩) :
    adjDiscreteSlope P_Y x_Q t ht =
      -2 / (2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
        sortedProb P_Y x_Q ⟨t, Nat.lt_of_succ_lt ht⟩ -
        sortedProb P_Y x_Q ⟨t + 1, ht⟩) := by
  let i : Fin M := ⟨t, Nat.lt_of_succ_lt ht⟩
  let i₁ : Fin M := ⟨t + 1, ht⟩
  have hle : sortedProb P_Y x_Q i₁ ≤ sortedProb P_Y x_Q i :=
    antitone_sortedProb P_Y x_Q (Nat.le_succ t)
  have hlt : sortedProb P_Y x_Q i₁ < sortedProb P_Y x_Q i :=
    lt_of_le_of_ne hle (Ne.symm hPt)
  have hi0 : sortedProb P_Y x_Q i ≤ sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ :=
    sortedProb_le_sortedProb_zero P_Y x_Q i
  have hden : 0 < 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
      sortedProb P_Y x_Q i - sortedProb P_Y x_Q i₁ := by
    linarith
  exact discreteSlope_eq P_Y x_Q i i₁ hPt hden.ne'

/-- Strict monotonicity of the adjacent discrete slopes `s_1 < s_2 < \dots < s_{M-1}` under
strictly decreasing sorted probabilities `StrictAnti (sortedProb P_Y x_Q)`. -/
theorem strictMono_adjDiscreteSlope [NeZero M] {P_Y : X → Fin M → ℝ} {x_Q : X}
    (hAnti : StrictAnti (sortedProb P_Y x_Q)) {t₁ t₂ : ℕ} (ht₁ : t₁ + 1 < M)
    (ht₂ : t₂ + 1 < M) (h12 : t₁ < t₂) :
    adjDiscreteSlope P_Y x_Q t₁ ht₁ < adjDiscreteSlope P_Y x_Q t₂ ht₂ := by
  have hp1 : sortedProb P_Y x_Q ⟨t₁ + 1, ht₁⟩ <
      sortedProb P_Y x_Q ⟨t₁, Nat.lt_of_succ_lt ht₁⟩ :=
    hAnti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t₁))
  have hp2 : sortedProb P_Y x_Q ⟨t₂ + 1, ht₂⟩ <
      sortedProb P_Y x_Q ⟨t₂, Nat.lt_of_succ_lt ht₂⟩ :=
    hAnti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t₂))
  have h12a : sortedProb P_Y x_Q ⟨t₂, Nat.lt_of_succ_lt ht₂⟩ <
      sortedProb P_Y x_Q ⟨t₁, Nat.lt_of_succ_lt ht₁⟩ :=
    hAnti (Fin.mk_lt_mk.mpr h12)
  have h12b : sortedProb P_Y x_Q ⟨t₂ + 1, ht₂⟩ <
      sortedProb P_Y x_Q ⟨t₁ + 1, ht₁⟩ :=
    hAnti (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ h12))
  have h01 : sortedProb P_Y x_Q ⟨t₁, Nat.lt_of_succ_lt ht₁⟩ ≤
      sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ :=
    sortedProb_le_sortedProb_zero P_Y x_Q _
  have hD1 : 0 < 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
      sortedProb P_Y x_Q ⟨t₁, Nat.lt_of_succ_lt ht₁⟩ -
      sortedProb P_Y x_Q ⟨t₁ + 1, ht₁⟩ := by
    linarith
  have hD12 :
      2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
          sortedProb P_Y x_Q ⟨t₁, Nat.lt_of_succ_lt ht₁⟩ -
          sortedProb P_Y x_Q ⟨t₁ + 1, ht₁⟩ <
        2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
          sortedProb P_Y x_Q ⟨t₂, Nat.lt_of_succ_lt ht₂⟩ -
          sortedProb P_Y x_Q ⟨t₂ + 1, ht₂⟩ := by
    linarith
  rw [adjDiscreteSlope_eq P_Y x_Q t₁ ht₁ hp1.ne',
    adjDiscreteSlope_eq P_Y x_Q t₂ ht₂ hp2.ne']
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left two_pos hD1 hD12

/-- The denominator `2 P_1 - P_j - P_{j+1}` is strictly positive whenever `P_{j+1} < P_1`. -/
theorem two_mul_sortedProb_zero_sub_pos [NeZero M] (P_Y : X → Fin M → ℝ) (x_Q : X)
    (j : Fin M) (hjl : (j : ℕ) + 1 < M)
    (hP1 : sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ < sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩) :
    0 < 2 * sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ -
      sortedProb P_Y x_Q j - sortedProb P_Y x_Q ⟨(j : ℕ) + 1, hjl⟩ := by
  have hj0 : sortedProb P_Y x_Q j ≤ sortedProb P_Y x_Q ⟨0, NeZero.pos M⟩ :=
    sortedProb_le_sortedProb_zero P_Y x_Q j
  linarith

end DiscreteToContinuous

end Papers.arxiv_2509_20882
