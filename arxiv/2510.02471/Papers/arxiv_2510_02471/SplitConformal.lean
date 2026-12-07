module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rina Foygel Barber, Ashwin Pananjady,
   "Predictive inference for time series: why is split conformal effective despite temporal
   dependence?", arXiv:2510.02471 (v2), https://arxiv.org/abs/2510.02471. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02471.PretrainedConformal

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Coverage Guarantees for Split Conformal Prediction on Time Series

This module formalizes the split conformal prediction set (where the score function is trained
on the first `n_0` observations and calibrated on the subsequent `n_1` observations with memory
`L \ge 0`), the delayed score vector `\mathbf{S}_{\mathrm{split}, \tau_*}`, the augmented
deletion vectors `\Delta^{\mathrm{split}, j}_{k, \tau, \tau_*}(\mathbf{Z})`, and the finite-sample
coverage guarantees from Barber and Pananjady (`arXiv:2510.02471v2`, Section 1.3, Section 3.4,
and Appendix A.4, A.7).

## Main declarations

* `Papers.«arxiv-2510.02471».splitConformalSet`: split conformal prediction set trained on the
  first `n_0` observations and calibrated on the next `n_1` observations with memory `L \ge 0`.
* `Papers.«arxiv-2510.02471».splitScores`: the vector `\mathbf{S} = (S_{n_0 + L + 1}, \dots,
  S_{n+1})` of calibration and test scores.
* `Papers.«arxiv-2510.02471».splitScoresTail`: the delayed score vector
  `\mathbf{S}_{\mathrm{split}, \tau_*} = (S_{n_0 + L + \tau_* + 1}, \dots, S_{n+1})`.
* `Papers.«arxiv-2510.02471».splitDelZero`, `Papers.«arxiv-2510.02471».splitDelOne`: the
  augmented deletion vectors `\Delta^{\mathrm{split}, 0}_{k, \tau, \tau_*}(\mathbf{Z})` and
  `\Delta^{\mathrm{split}, 1}_{k, \tau, \tau_*}(\mathbf{Z})`.
* `Papers.«arxiv-2510.02471».splitConformal_coverage_lower`: split conformal coverage lower
  bound in terms of the delayed score vector `\mathbf{S}_{\mathrm{split}, \tau_*}`.
* `Papers.«arxiv-2510.02471».switchCoeff_splitScoresTail_le`,
  `Papers.«arxiv-2510.02471».splitDel_probTvDist_le`,
  `Papers.«arxiv-2510.02471».switchCoeff_splitScoresTail_le_betaMixing`: switch-coefficient
  and `\beta`-mixing bounds for `\mathbf{S}_{\mathrm{split}, \tau_*}`.
* `Papers.«arxiv-2510.02471».splitConformal_coverage_lower_betaMixing`: split conformal
  coverage lower bound in terms of `\beta(\tau)` and `\beta(\tau_*)`.

## Source correspondence

* Equation (4) (`main1.tex` line 167): `splitConformalSet`.
* Theorem 4 (`\label{thm:coverage_split}`, `main1.tex` line 383):
  `splitConformal_coverage_lower`.
* Proposition 3 (`\label{prop:switch_coefs_split_CP}`, `main1.tex` line 398):
  `switchCoeff_splitScoresTail_le_betaMixing`.
* Lemma 1 (`\label{lem:switch_coefs_split_CP_1}`, `main1.tex` line 610):
  `switchCoeff_splitScoresTail_le`.
* Lemma 2 (`\label{lem:switch_coefs_split_CP_2}`, `main1.tex` line 614):
  `splitDel_probTvDist_le`.
* Corollary 2 (`\label{cor:coverage_split}`, `main1.tex` line 403):
  `splitConformal_coverage_lower_betaMixing`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2510_02471

section Definitions

/-- Split conformal prediction set `\widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})` where the score
function `s = \mathcal{A}(Z_1, \dots, Z_{n_0})` is trained on the first `n_0` observations and
calibrated on the next `n_1` observations (`L \le n_1`). -/
noncomputable def splitConformalSet {n₀ n₁ L : ℕ} {X Y : Type*} (hL : L ≤ n₁)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (z : Fin (n₀ + n₁) → X × Y) (α : ℝ) (x : X) : Set Y :=
  let s := A (fun i : Fin n₀ ↦ z ⟨i.1, by omega⟩)
  {y : Y |
    ((s ((x, y), fun j : Fin L ↦ z ⟨n₀ + n₁ - 1 - j.1, by omega⟩) : ℝ) : EReal) ≤
      finQuantile
        (fun i : Fin (n₁ - L) ↦
          s (z ⟨n₀ + i.1 + L, by omega⟩,
            fun j : Fin L ↦ z ⟨n₀ + i.1 + L - 1 - j.1, by omega⟩))
        ((1 - α) * (1 + 1 / ((n₁ - L : ℕ) : ℝ)))}

/-- The vector `\mathbf{S} = (S_{n_0 + L + 1}, \dots, S_{n+1})` of calibration and test scores
in the split conformal setting (`n = n_0 + n_1`, `L \le n_1`). -/
def splitScores {n₀ n₁ L : ℕ} {X Y : Type*} (_hL : L ≤ n₁)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (z : Fin ((n₀ + n₁) + 1) → X × Y) : Fin (n₁ - L + 1) → ℝ :=
  fun i ↦
    A (fun r : Fin n₀ ↦ z ⟨r.1, by omega⟩)
      (z ⟨n₀ + i.1 + L, by omega⟩,
        fun j : Fin L ↦ z ⟨n₀ + i.1 + L - 1 - j.1, by omega⟩)

/-- Evaluation lemma for `splitScores`. -/
@[simp]
theorem splitScores_apply {n₀ n₁ L : ℕ} {X Y : Type*} (hL : L ≤ n₁)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (z : Fin ((n₀ + n₁) + 1) → X × Y) (i : Fin (n₁ - L + 1)) :
    splitScores hL A z i =
      A (fun r : Fin n₀ ↦ z ⟨r.1, by omega⟩)
        (z ⟨n₀ + i.1 + L, by omega⟩,
          fun j : Fin L ↦ z ⟨n₀ + i.1 + L - 1 - j.1, by omega⟩) :=
  rfl

/-- The delayed score vector `\mathbf{S}_{\mathrm{split}, \tau_*} = (S_{n_0 + L + \tau_* + 1},
\dots, S_{n+1})` obtained by deleting the first `\tau_*` scores from `splitScores`. -/
def splitScoresTail {n₀ n₁ L : ℕ} {X Y : Type*} (hL : L ≤ n₁)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (τ_star : ℕ) (hτ_star : τ_star ≤ n₁ - L)
    (z : Fin ((n₀ + n₁) + 1) → X × Y) : Fin (n₁ - L + 1 - τ_star) → ℝ :=
  fun i ↦ splitScores hL A z ⟨τ_star + i.1, by have := i.2; omega⟩

/-- Evaluation lemma for `splitScoresTail`. -/
@[simp]
theorem splitScoresTail_apply {n₀ n₁ L : ℕ} {X Y : Type*} (hL : L ≤ n₁)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (τ_star : ℕ) (hτ_star : τ_star ≤ n₁ - L)
    (z : Fin ((n₀ + n₁) + 1) → X × Y) (i : Fin (n₁ - L + 1 - τ_star)) :
    splitScoresTail hL A τ_star hτ_star z i =
      splitScores hL A z ⟨τ_star + i.1, by have := i.2; omega⟩ :=
  rfl

/-- Suffix of the time series starting at `n_0 + \tau_*`, of length `n_1 + 1 - \tau_*`. -/
def postTrainBlock {n₀ n₁ : ℕ} {α : Type*} (z : Fin ((n₀ + n₁) + 1) → α)
    (τ_star : ℕ) (_hτ_star : τ_star ≤ n₁) : Fin (n₁ + 1 - τ_star) → α :=
  fun i ↦ z ⟨n₀ + τ_star + i.1, by have := i.2; omega⟩

/-- The augmented deletion vector `\Delta^{\mathrm{split}, 0}_{k, \tau, \tau_*}(\mathbf{Z})`,
pairing the training prefix `(Z_1, \dots, Z_{n_0})` with `\Delta^0_{k, \tau}(Z_{n_0 + \tau_* + 1},
\dots, Z_{n+1})`. -/
def splitDelZero {n₀ n₁ : ℕ} {α : Type*} (k τ τ_star : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n₁ + 1 - τ_star) (hτ_sum : τ + τ_star ≤ n₁)
    (z : Fin ((n₀ + n₁) + 1) → α) :
    (Fin n₀ → α) × (Fin ((n₁ + 1 - τ_star) - τ) → α) :=
  (fun r : Fin n₀ ↦ z ⟨r.1, by omega⟩,
    delZero k τ hk1 hk2 (by omega) (postTrainBlock z τ_star (by omega)))

/-- The augmented deletion vector `\Delta^{\mathrm{split}, 1}_{k, \tau, \tau_*}(\mathbf{Z})`,
pairing the training prefix `(Z_1, \dots, Z_{n_0})` with `\Delta^1_{k, \tau}(Z_{n_0 + \tau_* + 1},
\dots, Z_{n+1})`. -/
def splitDelOne {n₀ n₁ : ℕ} {α : Type*} (k τ τ_star : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n₁ + 1 - τ_star) (hτ_sum : τ + τ_star ≤ n₁)
    (z : Fin ((n₀ + n₁) + 1) → α) :
    (Fin n₀ → α) × (Fin ((n₁ + 1 - τ_star) - τ) → α) :=
  (fun r : Fin n₀ ↦ z ⟨r.1, by omega⟩,
    delOne k τ hk1 hk2 (by omega) (postTrainBlock z τ_star (by omega)))

end Definitions

section SplitConformal

private lemma measurable_postTrainBlock {n₀ n₁ : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {Z : Ω → Fin ((n₀ + n₁) + 1) → α} (hZ : Measurable Z)
    (τ_star : ℕ) (hτ_star : τ_star ≤ n₁) :
    Measurable (fun ω ↦ postTrainBlock (Z ω) τ_star hτ_star) :=
  Measurable.of_eval fun i ↦
    (measurable_pi_apply (⟨n₀ + τ_star + i.1, by have := i.2; omega⟩ : Fin ((n₀ + n₁) + 1))).comp
      hZ

private lemma measurable_splitDelZero {n₀ n₁ : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {Z : Ω → Fin ((n₀ + n₁) + 1) → α} (hZ : Measurable Z)
    (k τ τ_star : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n₁ + 1 - τ_star) (hτ_sum : τ + τ_star ≤ n₁) :
    Measurable (fun ω ↦ splitDelZero k τ τ_star hk1 hk2 hτ_sum (Z ω)) :=
  (measurable_prefixBlock hZ n₀ (by omega)).prodMk
    ((measurable_delZero k τ hk1 hk2 (by omega)).comp
      (measurable_postTrainBlock hZ τ_star (by omega)))

private lemma measurable_splitDelOne {n₀ n₁ : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {Z : Ω → Fin ((n₀ + n₁) + 1) → α} (hZ : Measurable Z)
    (k τ τ_star : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n₁ + 1 - τ_star) (hτ_sum : τ + τ_star ≤ n₁) :
    Measurable (fun ω ↦ splitDelOne k τ τ_star hk1 hk2 hτ_sum (Z ω)) :=
  (measurable_prefixBlock hZ n₀ (by omega)).prodMk
    ((measurable_delOne k τ hk1 hk2 (by omega)).comp
      (measurable_postTrainBlock hZ τ_star (by omega)))

private lemma measurable_splitScores {n₀ n₁ L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {Z : Ω → Fin ((n₀ + n₁) + 1) → X × Y} (hZ : Measurable Z) (hL : L ≤ n₁)
    {A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ}
    (hA : Measurable (Function.uncurry A)) :
    Measurable (fun ω ↦ splitScores hL A (Z ω)) := by
  refine Measurable.of_eval fun i ↦ ?_
  have htr : Measurable (fun ω : Ω ↦ (fun r : Fin n₀ ↦ Z ω ⟨r.1, by omega⟩)) :=
    Measurable.of_eval fun r ↦
      (measurable_pi_apply (⟨r.1, by omega⟩ : Fin ((n₀ + n₁) + 1))).comp hZ
  have hcur : Measurable (fun ω : Ω ↦ Z ω ⟨n₀ + i.1 + L, by omega⟩) :=
    (measurable_pi_apply (⟨n₀ + i.1 + L, by omega⟩ : Fin ((n₀ + n₁) + 1))).comp hZ
  have hhist : Measurable (fun ω : Ω ↦ (fun j : Fin L ↦ Z ω ⟨n₀ + i.1 + L - 1 - j.1, by omega⟩)) :=
    Measurable.of_eval fun j ↦
      (measurable_pi_apply (⟨n₀ + i.1 + L - 1 - j.1, by omega⟩ : Fin ((n₀ + n₁) + 1))).comp hZ
  exact hA.comp (htr.prodMk (hcur.prodMk hhist))

/-- Split conformal coverage lower bound: for a training sample of size `n_0`, calibration
sample of size `n_1 \ge L`, and any `\alpha \ge 0`,
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})\} \ge
1 - \alpha - \min_{\tau, \tau_* \ge 0,\, \tau + \tau_* \le n_1 - L}
\{\frac{\tau + \alpha \tau_*}{n_1 - \tau_* - L + 1} +
\bar{\Psi}_\tau(\mathbf{S}_{\mathrm{split}, \tau_*})\}`. -/
theorem splitConformal_coverage_lower {n₀ n₁ L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin ((n₀ + n₁) + 1) → X × Y) (hZ : Measurable Z)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (hA : Measurable (Function.uncurry A))
    (hL : L ≤ n₁) {α : ℝ} (hα : 0 ≤ α) :
    let validPairs :=
      (Finset.univ : Finset (Fin (n₁ - L + 1) × Fin (n₁ - L + 1))).filter
        (fun p ↦ p.1.1 + p.2.1 ≤ n₁ - L)
    have hne : validPairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [validPairs]⟩
    1 - α -
      validPairs.inf' hne (fun p ↦
        if h_sum : p.1.1 + p.2.1 ≤ n₁ - L then
          ((p.1.1 : ℝ) + α * (p.2.1 : ℝ)) / ((n₁ - p.2.1 - L + 1 : ℕ) : ℝ) +
            avgSwitchCoeff μ
              (fun ω ↦ splitScoresTail hL A p.2.1 (by omega) (Z ω)) p.1.1 (by omega)
        else 0) ≤
    μ.real {ω : Ω |
      (Z ω ⟨n₀ + n₁, by omega⟩).2 ∈
        splitConformalSet hL A (fun i : Fin (n₀ + n₁) ↦ Z ω ⟨i.1, by omega⟩) α
          (Z ω ⟨n₀ + n₁, by omega⟩).1} := by
  intro validPairs hne
  let S : Ω → Fin (n₁ - L + 1) → ℝ := fun ω ↦ splitScores hL A (Z ω)
  have hS : Measurable S := measurable_splitScores hZ hL hA
  have h_cov_eq :
      {ω : Ω |
        (Z ω ⟨n₀ + n₁, by omega⟩).2 ∈
          splitConformalSet hL A (fun i : Fin (n₀ + n₁) ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n₀ + n₁, by omega⟩).1} =
      {ω : Ω | (S ω ⟨(n₁ - L + 1) - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} := by
    ext ω
    simp only [splitConformalSet, Set.mem_ofPred_eq]
    have h_init :
        ∀ i : Fin (n₁ - L),
          S ω ⟨i.1, by omega⟩ =
            A (fun r : Fin n₀ ↦ Z ω ⟨r.1, by omega⟩)
              (Z ω ⟨n₀ + i.1 + L, by omega⟩,
                fun j : Fin L ↦ Z ω ⟨n₀ + i.1 + L - 1 - j.1, by omega⟩) := by
      intro i
      rfl
    have h_last :
        S ω ⟨n₁ - L, by omega⟩ =
          A (fun r : Fin n₀ ↦ Z ω ⟨r.1, by omega⟩)
            (Z ω ⟨n₀ + n₁, by omega⟩,
              fun j : Fin L ↦ Z ω ⟨n₀ + n₁ - 1 - j.1, by omega⟩) := by
      simp only [S, splitScores_apply]
      congr 1
      refine Prod.ext (congrArg (Z ω) (Fin.ext (by dsimp; omega))) (funext fun j ↦ ?_)
      exact congrArg (Z ω) (Fin.ext (by dsimp; omega))
    have hcal := le_finQuantile_cal_iff
      (fun i : Fin (n₁ - L) ↦
        A (fun r : Fin n₀ ↦ Z ω ⟨r.1, by omega⟩)
          (Z ω ⟨n₀ + i.1 + L, by omega⟩,
            fun j : Fin L ↦ Z ω ⟨n₀ + i.1 + L - 1 - j.1, by omega⟩))
      (S ω)
      (A (fun r : Fin n₀ ↦ Z ω ⟨r.1, by omega⟩)
        (Z ω ⟨n₀ + n₁, by omega⟩,
          fun j : Fin L ↦ Z ω ⟨n₀ + n₁ - 1 - j.1, by omega⟩))
      α h_init h_last
    simp only [Prod.mk.eta]
    have h_idx : (⟨(n₁ - L + 1) - 1, by omega⟩ : Fin (n₁ - L + 1)) = ⟨n₁ - L, by omega⟩ := by
      ext; simp
    rw [h_idx, h_last]
    exact hcal
  rw [h_cov_eq]
  have h_pt :
      ∀ p ∈ validPairs,
        1 - α -
            μ.real {ω : Ω |
              (S ω ⟨(n₁ - L + 1) - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} ≤
          if h_sum : p.1.1 + p.2.1 ≤ n₁ - L then
            ((p.1.1 : ℝ) + α * (p.2.1 : ℝ)) / ((n₁ - p.2.1 - L + 1 : ℕ) : ℝ) +
              avgSwitchCoeff μ
                (fun ω ↦ splitScoresTail hL A p.2.1 (by omega) (Z ω)) p.1.1 (by omega)
          else 0 := by
    intro p hp
    simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [dite_eq_left hp]
    set τ := p.1.1
    set τ_star := p.2.1
    let m := n₁ - L + 1
    let r := n₁ - L + 1 - τ_star
    have hm : 1 ≤ m := by omega
    have hr : 1 ≤ r := by omega
    have hrm : r ≤ m := Nat.sub_le m τ_star
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    let S_tail : Ω → Fin r → ℝ := fun ω ↦ splitScoresTail hL A τ_star (by omega) (Z ω)
    have hS_tail : Measurable S_tail :=
      Measurable.of_eval fun i ↦
        (measurable_pi_apply (⟨τ_star + i.1, by have := i.2; omega⟩ : Fin (n₁ - L + 1))).comp hS
    let α' := α * ((m : ℝ) / (r : ℝ))
    have hα' : 0 ≤ α' := mul_nonneg hα (by positivity)
    have h_sub_ev :
        {ω : Ω | (S_tail ω ⟨r - 1, by omega⟩ : EReal) ≤ finQuantile (S_tail ω) (1 - α')} ⊆
          {ω : Ω | (S ω ⟨m - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h_last_eq : S_tail ω ⟨r - 1, by omega⟩ = S ω ⟨m - 1, by omega⟩ := by
        simp only [S_tail, S, splitScoresTail_apply]
        congr 1
        ext
        dsimp
        omega
      rw [h_last_eq] at hω
      let ι : Fin r → Fin m := fun j ↦ ⟨τ_star + j.1, by have := j.2; omega⟩
      have hι : Function.Injective ι := by
        intro a b hab
        ext
        have := Fin.mk.inj hab
        omega
      have hq := finQuantile_subvec_le hr hrm (v := S ω) (w := S_tail ω) ι hι (fun _ ↦ rfl) α'
      have hα'_mul : α' * ((r : ℝ) / (m : ℝ)) = α := by
        dsimp only [α']
        field_simp [hm_pos.ne', hr_pos.ne']
      rw [hα'_mul] at hq
      exact hω.trans hq
    have h_mono :
        μ.real {ω : Ω | (S_tail ω ⟨r - 1, by omega⟩ : EReal) ≤ finQuantile (S_tail ω) (1 - α')} ≤
          μ.real {ω : Ω | (S ω ⟨m - 1, by omega⟩ : EReal) ≤ finQuantile (S ω) (1 - α)} :=
      measureReal_mono h_sub_ev
    have h_core := prob_last_le_finQuantile_ge hr μ S_tail hS_tail hα' τ (by omega)
    have h_alg :
        1 - α' - (τ : ℝ) / (r : ℝ) =
          1 - α - ((τ : ℝ) + α * (τ_star : ℝ)) / ((n₁ - τ_star - L + 1 : ℕ) : ℝ) := by
      have hr_eq : (r : ℝ) = ((n₁ - τ_star - L + 1 : ℕ) : ℝ) := by
        congr 1
        omega
      have hm_sub : (m : ℝ) - (r : ℝ) = (τ_star : ℝ) := by
        have h_le : τ_star ≤ n₁ - L + 1 := by omega
        dsimp only [m, r]
        rw [Nat.cast_sub h_le]
        ring
      have h_mul : α * ((m : ℝ) - (r : ℝ)) = α * (τ_star : ℝ) := congrArg (α * ·) hm_sub
      dsimp only [α']
      rw [← hr_eq]
      field_simp [hr_pos.ne']
      linarith
    have h_avg_eq :
        avgSwitchCoeff μ S_tail τ (by omega) =
          avgSwitchCoeff μ (fun ω ↦ splitScoresTail hL A τ_star (by omega) (Z ω)) τ (by omega) :=
      rfl
    linarith
  have h_inf := Finset.le_inf' hne _ h_pt
  linarith

private lemma delZeroIdx_eq (m k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (i : Fin (m - τ)) :
    delZeroIdx m k τ hk hkm hτ i =
      if _h1 : k ≤ m - 1 - τ then
        if h2 : i.1 < m - τ - k then
          ⟨i.1, Nat.lt_trans (by omega : i.1 < m - k)
            (Nat.sub_lt (Nat.lt_of_lt_of_le hk hkm) hk)⟩
        else ⟨i.1 + τ, by have := i.2; omega⟩
      else ⟨i.1 + τ, by have := i.2; omega⟩ :=
  rfl

private lemma delOneIdx_eq (m k τ : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hτ : τ < m)
    (i : Fin (m - τ)) :
    delOneIdx m k τ hk hkm hτ i =
      if h1 : k ≤ m - 1 - τ then
        if h2 : i.1 < m - τ - k then
          ⟨k + τ + i.1, Nat.lt_of_lt_of_le
            (by have := i.2; omega : k + τ + i.1 < m - 1 + 1)
            (Nat.sub_add_cancel (Nat.le_trans hk hkm)).le⟩
        else ⟨i.1 - (m - τ - k), Nat.lt_of_lt_of_le
          (by have := i.2; omega : i.1 - (m - τ - k) < k) hkm⟩
      else ⟨k + τ - m + i.1, Nat.lt_of_lt_of_le
        (by have := i.2; omega : k + τ - m + i.1 < k) hkm⟩ :=
  rfl

private lemma delZeroIdx_heq (m₁ m₂ k τ : ℕ) (hm : m₁ = m₂)
    (hk₁ : 1 ≤ k) (hkm₁ : k ≤ m₁) (hτ₁ : τ < m₁)
    (hk₂ : 1 ≤ k) (hkm₂ : k ≤ m₂) (hτ₂ : τ < m₂)
    (i₁ : Fin (m₁ - τ)) (i₂ : Fin (m₂ - τ)) (hi : i₁.1 = i₂.1) :
    (delZeroIdx m₁ k τ hk₁ hkm₁ hτ₁ i₁).1 = (delZeroIdx m₂ k τ hk₂ hkm₂ hτ₂ i₂).1 := by
  subst hm
  have : i₁ = i₂ := Fin.ext hi
  subst this
  rfl

private lemma delOneIdx_heq (m₁ m₂ k τ : ℕ) (hm : m₁ = m₂)
    (hk₁ : 1 ≤ k) (hkm₁ : k ≤ m₁) (hτ₁ : τ < m₁)
    (hk₂ : 1 ≤ k) (hkm₂ : k ≤ m₂) (hτ₂ : τ < m₂)
    (i₁ : Fin (m₁ - τ)) (i₂ : Fin (m₂ - τ)) (hi : i₁.1 = i₂.1) :
    (delOneIdx m₁ k τ hk₁ hkm₁ hτ₁ i₁).1 = (delOneIdx m₂ k τ hk₂ hkm₂ hτ₂ i₂).1 := by
  subst hm
  have : i₁ = i₂ := Fin.ext hi
  subst this
  rfl

/-- Data-processing bound for delayed split conformal scores: for `L \le \tau \le n_1 - L - \tau_*`
and `1 \le k \le n_1 - L + 1 - \tau_*`, the switch coefficient of
`\mathbf{S}_{\mathrm{split}, \tau_*}` is bounded by the total variation distance between
`\Delta^{\mathrm{split}, 0}_{k+L, \tau-L, \tau_*}(\mathbf{Z})` and
`\Delta^{\mathrm{split}, 1}_{k+L, \tau-L, \tau_*}(\mathbf{Z})`. -/
theorem switchCoeff_splitScoresTail_le {n₀ n₁ L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Fin ((n₀ + n₁) + 1) → X × Y) (hZ : Measurable Z)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (hA : Measurable (Function.uncurry A))
    (hL : L ≤ n₁) (k τ τ_star : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n₁ - L + 1 - τ_star)
    (hτ1 : L ≤ τ) (hτ2 : τ ≤ n₁ - L - τ_star) :
    switchCoeff μ (fun ω ↦ splitScoresTail hL A τ_star (by omega) (Z ω)) k τ hk1 hk2 (by omega) ≤
      probTvDist
        (μ.map (fun ω ↦ splitDelZero (k + L) (τ - L) τ_star (by omega) (by omega) (by omega) (Z ω)))
        (μ.map (fun ω ↦
          splitDelOne (k + L) (τ - L) τ_star (by omega) (by omega) (by omega) (Z ω))) := by
  have hdel0_Z := measurable_splitDelZero hZ (k + L) (τ - L) τ_star (by omega) (by omega) (by omega)
  have hdel1_Z := measurable_splitDelOne hZ (k + L) (τ - L) τ_star (by omega) (by omega) (by omega)
  have h_nL : (n₁ - L) + L = n₁ := Nat.sub_add_cancel hL
  have h_τL : (τ - L) + L = τ := Nat.sub_add_cancel hτ1
  have h_τ_star : τ_star ≤ n₁ - L := by omega
  have h_m_eq : (n₁ - L + 1 - τ_star) + L = n₁ + 1 - τ_star := by omega
  have h_tail_eq :
      ∀ ω (i : Fin (n₁ - L + 1 - τ_star)),
        splitScoresTail hL A τ_star (by omega) (Z ω) i =
          lagScores (A (fun r : Fin n₀ ↦ Z ω ⟨r.1, by omega⟩))
            (postTrainBlock (Z ω) τ_star (by omega) ∘ Fin.cast (by omega)) i := by
    intro ω i
    simp only [splitScoresTail_apply, splitScores_apply, lagScores_apply, Function.comp_apply,
      Fin.cast_mk, postTrainBlock]
    congr 1
    refine Prod.ext (congrArg (Z ω) (Fin.ext (by dsimp; omega))) (funext fun j ↦ ?_)
    dsimp only
    rw [lagHistory_apply]
    simp only [Function.comp_apply, Fin.cast_mk]
    exact congrArg (Z ω) (Fin.ext (by dsimp; omega))
  let ZwType := (Fin n₀ → X × Y) × (Fin ((n₁ + 1 - τ_star) - (τ - L)) → X × Y)
  by_cases hk_case : k ≤ n₁ - L - τ - τ_star
  · let p₁ := n₁ - L + 1 - τ_star - τ - k
    have hp₁_add : p₁ + k + τ + τ_star = n₁ - L + 1 := by dsimp only [p₁]; omega
    have h_Z_thresh : (n₁ + 1 - τ_star) - (τ - L) - (k + L) = p₁ + L := by omega
    let F : ZwType → (Fin ((n₁ - L + 1 - τ_star) - τ) → ℝ) :=
      fun zw i ↦
        if hi : i.1 < p₁ then
          lagScores (A zw.1) (fun q : Fin (p₁ + L) ↦ zw.2 ⟨q.1, by have := q.2; omega⟩) ⟨i.1, hi⟩
        else
          lagScores (A zw.1)
            (fun q : Fin (k + L) ↦ zw.2 ⟨(p₁ + L) + q.1, by have := q.2; omega⟩)
            ⟨i.1 - p₁, by have := i.2; omega⟩
    have hF : Measurable F := by
      have h_lag1 :
          Measurable (fun zw : ZwType ↦
            lagScores (A zw.1) (fun q : Fin (p₁ + L) ↦ zw.2 ⟨q.1, by have := q.2; omega⟩)) := by
        refine Measurable.of_eval fun r ↦ ?_
        simp only [lagScores_apply]
        have hcur : Measurable (fun zw : ZwType ↦ zw.2 ⟨r.1 + L, by have := r.2; omega⟩) :=
          (measurable_pi_apply _).comp measurable_snd
        have hhist : Measurable (fun zw : ZwType ↦
            (fun j : Fin L ↦ zw.2 ⟨r.1 + L - 1 - j.1, by have := r.2; omega⟩)) :=
          Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp measurable_snd
        exact hA.comp (measurable_fst.prodMk (hcur.prodMk hhist))
      have h_lag2 :
          Measurable (fun zw : ZwType ↦
            lagScores (A zw.1)
              (fun q : Fin (k + L) ↦ zw.2 ⟨(p₁ + L) + q.1, by have := q.2; omega⟩)) := by
        refine Measurable.of_eval fun r ↦ ?_
        simp only [lagScores_apply]
        have hcur : Measurable (fun zw : ZwType ↦
            zw.2 ⟨(p₁ + L) + (r.1 + L), by have := r.2; omega⟩) :=
          (measurable_pi_apply _).comp measurable_snd
        have hhist : Measurable (fun zw : ZwType ↦
            (fun j : Fin L ↦ zw.2 ⟨(p₁ + L) + (r.1 + L - 1 - j.1), by have := r.2; omega⟩)) :=
          Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp measurable_snd
        exact hA.comp (measurable_fst.prodMk (hcur.prodMk hhist))
      refine Measurable.of_eval fun i ↦ ?_
      dsimp only [F]
      split_ifs with hi
      · exact (measurable_pi_apply ⟨i.1, hi⟩).comp h_lag1
      · exact (measurable_pi_apply ⟨i.1 - p₁, by have := i.2; omega⟩).comp h_lag2
    have hk_S : k ≤ (n₁ - L + 1 - τ_star) - 1 - τ := by omega
    have hk_Z : k + L ≤ (n₁ + 1 - τ_star) - 1 - (τ - L) := by omega
    have h0 :
        (fun ω ↦ delZero k τ hk1 hk2 (by omega)
          (splitScoresTail hL A τ_star (by omega) (Z ω))) =
        F ∘ (fun ω ↦
          splitDelZero (k + L) (τ - L) τ_star (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      rw [Function.comp_apply, delZero_apply]
      simp only [delZeroIdx_eq, dite_eq_left hk_S]
      rw [h_tail_eq ω]
      dsimp only [F, splitDelZero]
      split_ifs with hi
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delZero_apply, delZeroIdx_eq, dite_eq_left hk_Z]
        have hq0 : i.1 + L < (n₁ + 1 - τ_star) - (τ - L) - (k + L) := by
          rw [h_Z_thresh]; exact Nat.add_lt_add_right hi L
        rw [dite_eq_left hq0]
        congr 1
        refine Prod.ext rfl (funext fun j ↦ ?_)
        dsimp only
        rw [lagHistory_apply, lagHistory_apply]
        simp only [Function.comp_apply, Fin.cast_mk]
        have hqj : i.1 + L - 1 - j.1 < (n₁ + 1 - τ_star) - (τ - L) - (k + L) :=
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hq0
        rw [dite_eq_left hqj]
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delZero_apply, delZeroIdx_eq, dite_eq_left hk_Z]
        have hq0 : ¬ ((p₁ + L) + ((i.1 - p₁) + L) < (n₁ + 1 - τ_star) - (τ - L) - (k + L)) := by
          omega
        rw [dite_eq_right hq0]
        congr 1
        refine Prod.ext ?_ (funext fun j ↦ ?_)
        · exact congrArg (postTrainBlock (Z ω) τ_star (by omega)) (Fin.ext (by
            dsimp only
            have hp_sub : p₁ + (i.1 - p₁) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hi)
            linarith [hp_sub, h_τL]))
        · dsimp only
          rw [lagHistory_apply, lagHistory_apply]
          simp only [Function.comp_apply, Fin.cast_mk]
          have hqj : ¬ ((p₁ + L) + ((i.1 - p₁) + L - 1 - j.1) <
              (n₁ + 1 - τ_star) - (τ - L) - (k + L)) := by omega
          rw [dite_eq_right hqj]
          exact congrArg (postTrainBlock (Z ω) τ_star (by omega)) (Fin.ext (by
            dsimp only
            have hp_sub : p₁ + (i.1 - p₁) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt hi)
            have hj : j.1 < L := j.2
            omega))
    have h1 :
        (fun ω ↦ delOne k τ hk1 hk2 (by omega)
          (splitScoresTail hL A τ_star (by omega) (Z ω))) =
        F ∘ (fun ω ↦
          splitDelOne (k + L) (τ - L) τ_star (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      rw [Function.comp_apply, delOne_apply]
      simp only [delOneIdx_eq, dite_eq_left hk_S]
      rw [h_tail_eq ω]
      dsimp only [F, splitDelOne]
      split_ifs with hi
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delOne_apply, delOneIdx_eq, dite_eq_left hk_Z]
        have hq0 : i.1 + L < (n₁ + 1 - τ_star) - (τ - L) - (k + L) := by
          rw [h_Z_thresh]; exact Nat.add_lt_add_right hi L
        rw [dite_eq_left hq0]
        congr 1
        refine Prod.ext ?_ (funext fun j ↦ ?_)
        · exact congrArg (postTrainBlock (Z ω) τ_star (by omega))
            (Fin.ext (by dsimp only; linarith [h_τL]))
        · dsimp only
          rw [lagHistory_apply, lagHistory_apply]
          simp only [Function.comp_apply, Fin.cast_mk]
          have hqj : i.1 + L - 1 - j.1 < (n₁ + 1 - τ_star) - (τ - L) - (k + L) :=
            Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hq0
          rw [dite_eq_left hqj]
          exact congrArg (postTrainBlock (Z ω) τ_star (by omega)) (Fin.ext (by
            dsimp only
            have hj : j.1 < L := j.2
            have := h_τL
            omega))
      · simp only [lagScores_apply, Function.comp_apply, Fin.cast_mk,
          delOne_apply, delOneIdx_eq, dite_eq_left hk_Z]
        have hq0 : ¬ ((p₁ + L) + ((i.1 - p₁) + L) < (n₁ + 1 - τ_star) - (τ - L) - (k + L)) := by
          omega
        rw [dite_eq_right hq0]
        congr 1
        refine Prod.ext ?_ (funext fun j ↦ ?_)
        · exact congrArg (postTrainBlock (Z ω) τ_star (by omega)) (Fin.ext (by
            dsimp only
            rw [h_Z_thresh, Nat.add_sub_cancel_left]))
        · dsimp only
          rw [lagHistory_apply, lagHistory_apply]
          simp only [Function.comp_apply, Fin.cast_mk]
          have hqj : ¬ ((p₁ + L) + ((i.1 - p₁) + L - 1 - j.1) <
              (n₁ + 1 - τ_star) - (τ - L) - (k + L)) := by omega
          rw [dite_eq_right hqj]
          exact congrArg (postTrainBlock (Z ω) τ_star (by omega)) (Fin.ext (by
            dsimp only
            rw [h_Z_thresh, Nat.add_sub_cancel_left]))
    rw [switchCoeff_def, h0, h1, ← Measure.map_map hF hdel0_Z, ← Measure.map_map hF hdel1_Z]
    exact probTvDist_map_le hF _ _
  · have h_len_add : ((n₁ - L + 1 - τ_star) - τ) + L = n₁ + 1 - τ_star - τ := by omega
    let F : ZwType → (Fin ((n₁ - L + 1 - τ_star) - τ) → ℝ) :=
      fun zw i ↦
        lagScores (A zw.1)
          (fun q : Fin (((n₁ - L + 1 - τ_star) - τ) + L) ↦
            zw.2 ⟨L + q.1, by have hq := q.2; omega⟩)
          ⟨i.1, by have := i.2; omega⟩
    have hF : Measurable F := by
      refine Measurable.of_eval fun i ↦ ?_
      simp only [F, lagScores_apply]
      have hcur : Measurable (fun zw : ZwType ↦
          zw.2 ⟨L + (i.1 + L), by have := i.2; omega⟩) :=
        (measurable_pi_apply _).comp measurable_snd
      have hhist : Measurable (fun zw : ZwType ↦
          (fun j : Fin L ↦ zw.2 ⟨L + (i.1 + L - 1 - j.1), by have := i.2; omega⟩)) :=
        Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp measurable_snd
      exact hA.comp (measurable_fst.prodMk (hcur.prodMk hhist))
    have hk_S : ¬ k ≤ (n₁ - L + 1 - τ_star) - 1 - τ := by omega
    have h_del0_Z : ∀ (r : ℕ) (hr : r < n₁ + 1 - τ_star - τ),
        delZeroIdx (n₁ + 1 - τ_star) (k + L) (τ - L) (by omega) (by omega) (by omega)
          ⟨L + r, by omega⟩ = ⟨r + τ, by omega⟩ := by
      intro r hr
      rw [delZeroIdx_eq]
      split_ifs with h1 h2
      · exfalso
        dsimp only at h2
        omega
      · ext; dsimp; omega
      · ext; dsimp; omega
    have h_del1_Z : ∀ (r : ℕ) (hr : r < n₁ + 1 - τ_star - τ),
        delOneIdx (n₁ + 1 - τ_star) (k + L) (τ - L) (by omega) (by omega) (by omega)
          ⟨L + r, by omega⟩ = ⟨k + τ - (n₁ - L + 1 - τ_star) + r, by omega⟩ := by
      intro r hr
      rw [delOneIdx_eq]
      split_ifs with h1 h2
      · exfalso
        dsimp only at h2
        omega
      · ext; dsimp; omega
      · ext; dsimp; omega
    have h0 :
        (fun ω ↦ delZero k τ hk1 hk2 (by omega)
          (splitScoresTail hL A τ_star (by omega) (Z ω))) =
        F ∘ (fun ω ↦
          splitDelZero (k + L) (τ - L) τ_star (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      have hi : i.1 < (n₁ - L + 1 - τ_star) - τ := i.2
      have hiL : i.1 + L < n₁ + 1 - τ_star - τ := by omega
      rw [Function.comp_apply, delZero_apply]
      simp only [delZeroIdx_eq, dite_eq_right hk_S]
      rw [h_tail_eq ω]
      simp only [F, splitDelZero, lagScores_apply, Function.comp_apply, Fin.cast_mk, delZero_apply]
      rw [h_del0_Z (i.1 + L) hiL]
      congr 1
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · exact congrArg (postTrainBlock (Z ω) τ_star (by omega))
          (Fin.ext (Nat.add_right_comm i.1 τ L))
      · dsimp only
        rw [lagHistory_apply, lagHistory_apply]
        simp only [Function.comp_apply, Fin.cast_mk]
        have hjL : i.1 + L - 1 - j.1 < n₁ + 1 - τ_star - τ :=
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hiL
        rw [h_del0_Z (i.1 + L - 1 - j.1) hjL]
        exact congrArg (postTrainBlock (Z ω) τ_star (by omega)) (Fin.ext (by
          dsimp only
          have hj : j.1 < L := j.2
          omega))
    have h1 :
        (fun ω ↦ delOne k τ hk1 hk2 (by omega)
          (splitScoresTail hL A τ_star (by omega) (Z ω))) =
        F ∘ (fun ω ↦
          splitDelOne (k + L) (τ - L) τ_star (by omega) (by omega) (by omega) (Z ω)) := by
      funext ω i
      have hi : i.1 < (n₁ - L + 1 - τ_star) - τ := i.2
      have hiL : i.1 + L < n₁ + 1 - τ_star - τ := by omega
      rw [Function.comp_apply, delOne_apply]
      simp only [delOneIdx_eq, dite_eq_right hk_S]
      rw [h_tail_eq ω]
      simp only [F, splitDelOne, lagScores_apply, Function.comp_apply, Fin.cast_mk, delOne_apply]
      rw [h_del1_Z (i.1 + L) hiL]
      congr 1
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · exact congrArg (postTrainBlock (Z ω) τ_star (by omega))
          (Fin.ext (Nat.add_assoc _ i.1 L))
      · dsimp only
        rw [lagHistory_apply, lagHistory_apply]
        simp only [Function.comp_apply, Fin.cast_mk]
        have hjL : i.1 + L - 1 - j.1 < n₁ + 1 - τ_star - τ :=
          Nat.lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hiL
        rw [h_del1_Z (i.1 + L - 1 - j.1) hjL]
        exact congrArg (postTrainBlock (Z ω) τ_star (by omega)) (Fin.ext (by
          dsimp only
          have hj : j.1 < L := j.2
          omega))
    rw [switchCoeff_def, h0, h1, ← Measure.map_map hF hdel0_Z, ← Measure.map_map hF hdel1_Z]
    exact probTvDist_map_le hF _ _

/-- Total variation distance bound for augmented split-deletion vectors under stationarity and
`\beta`-mixing: for a stationary time series `Z` with `\beta`-mixing coefficients `\beta(\tau)`,
the total variation distance between `\Delta^{\mathrm{split}, 0}_{k, \tau, \tau_*}(\mathbf{Z})`
and `\Delta^{\mathrm{split}, 1}_{k, \tau, \tau_*}(\mathbf{Z})` is at most
`2\beta(\tau_*) + 2\beta(\tau)` for `1 \le k \le n_1 - \tau - \tau_*`, and at most
`2\beta(\tau_*)` for `n_1 - \tau - \tau_* < k \le n_1 + 1 - \tau_*`. -/
theorem splitDel_probTvDist_le {n₀ n₁ : ℕ} {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin ((n₀ + n₁) + 1) → α) (hstat : IsStationaryTimeSeries μ Z)
    (k τ τ_star : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n₁ + 1 - τ_star) (hτ_sum : τ + τ_star ≤ n₁) :
    probTvDist
        (μ.map (fun ω ↦ splitDelZero k τ τ_star hk1 hk2 hτ_sum (Z ω)))
        (μ.map (fun ω ↦ splitDelOne k τ τ_star hk1 hk2 hτ_sum (Z ω))) ≤
      if k ≤ n₁ - τ - τ_star then
        2 * betaMixingCoeff μ Z τ_star + 2 * betaMixingCoeff μ Z τ
      else
        2 * betaMixingCoeff μ Z τ_star := by
  have hZ : Measurable Z := hstat.1
  let Z_tr : Ω → Fin n₀ → α := prefixBlock Z n₀ (by omega)
  let Z_post : Ω → Fin ((n₁ - τ_star) + 1) → α :=
    fun ω i ↦ Z ω ⟨n₀ + τ_star + i.1, by have := i.2; omega⟩
  have hZ_tr : Measurable Z_tr := measurable_prefixBlock hZ n₀ (by omega)
  have hZ_post : Measurable Z_post :=
    Measurable.of_eval fun i ↦
      (measurable_pi_apply (⟨n₀ + τ_star + i.1, by have := i.2; omega⟩ : Fin ((n₀ + n₁) + 1))).comp
        hZ
  have hstat_post : IsStationaryTimeSeries μ Z_post := by
    refine ⟨hZ_post, fun len a b ha hb ↦ ?_⟩
    have h1 :
        (fun ω (i : Fin len) ↦ Z_post ω ⟨a + i.1, by have := i.2; omega⟩) =
          (fun ω (i : Fin len) ↦ Z ω ⟨(n₀ + τ_star + a) + i.1, by have := i.2; omega⟩) := by
      funext ω i; simp only [Z_post]; congr 1; ext; dsimp; omega
    have h2 :
        (fun ω (i : Fin len) ↦ Z_post ω ⟨b + i.1, by have := i.2; omega⟩) =
          (fun ω (i : Fin len) ↦ Z ω ⟨(n₀ + τ_star + b) + i.1, by have := i.2; omega⟩) := by
      funext ω i; simp only [Z_post]; congr 1; ext; dsimp; omega
    rw [h1, h2]
    exact hstat.2 len (n₀ + τ_star + a) (n₀ + τ_star + b) (by omega) (by omega)
  let W₀ : Ω → Fin ((n₁ - τ_star) + 1 - τ) → α :=
    fun ω ↦ delZero k τ hk1 (by omega) (by omega) (Z_post ω)
  let W₁ : Ω → Fin ((n₁ - τ_star) + 1 - τ) → α :=
    fun ω ↦ delOne k τ hk1 (by omega) (by omega) (Z_post ω)
  have hW₀ : Measurable W₀ := (measurable_delZero k τ hk1 (by omega) (by omega)).comp hZ_post
  have hW₁ : Measurable W₁ := (measurable_delOne k τ hk1 (by omega) (by omega)).comp hZ_post
  have hd0_indep :
      probTvDist (μ.map (fun ω ↦ (Z_tr ω, W₀ ω))) ((μ.map Z_tr).prod (μ.map W₀)) ≤
        betaMixingCoeff μ Z τ_star := by
    by_cases hn₀ : n₀ = 0
    · subst hn₀
      have h_tr_sub : ∀ ω : Ω, Z_tr ω = Fin.elim0 := fun ω ↦ funext fun i ↦ Fin.elim0 i
      let g : (Fin ((n₁ - τ_star) + 1 - τ) → α) → (Fin 0 → α) × (Fin ((n₁ - τ_star) + 1 - τ) → α) :=
        Prod.mk Fin.elim0
      have hg : Measurable g :=
        (Measurable.of_eval fun i ↦ Fin.elim0 i).prodMk measurable_id
      have h_eq1 : (fun ω ↦ (Z_tr ω, W₀ ω)) = g ∘ W₀ := by
        funext ω; exact Prod.ext (h_tr_sub ω) rfl
      have h_eq2 : (μ.map Z_tr).prod (μ.map W₀) = (μ.map W₀).map g := by
        have hZ_tr_const : Z_tr = fun _ ↦ Fin.elim0 := funext h_tr_sub
        rw [hZ_tr_const, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
      rw [h_eq1, ← Measure.map_map hg hW₀, h_eq2]
      have hzero : probTvDist ((μ.map W₀).map g) ((μ.map W₀).map g) = 0 := probTvDist_self _
      rw [hzero]
      exact betaMixingCoeff_nonneg μ Z τ_star
    · have hn₀_pos : 1 ≤ n₀ := Nat.pos_of_ne_zero hn₀
      let idx₁ : Fin n₀ → Fin ((n₀ + n₁) + 1) := fun r ↦ ⟨r.1, by omega⟩
      let idx₂ : Fin ((n₁ - τ_star) + 1 - τ) → Fin ((n₀ + n₁) + 1) := fun r ↦
        ⟨n₀ + τ_star + (delZeroIdx ((n₁ - τ_star) + 1) k τ hk1 (by omega) (by omega) r).1, by
          have := (delZeroIdx ((n₁ - τ_star) + 1) k τ hk1 (by omega) (by omega) r).2
          omega⟩
      have h_sub := probTvDist_subblock_le_betaMixingCoeff μ Z hZ τ_star n₀ hn₀_pos (by omega)
        idx₁ (fun r ↦ r.2) idx₂ (fun r ↦ by dsimp only [idx₂]; omega)
      have heq_pair :
          (fun ω ↦ (Z_tr ω, W₀ ω)) =
            (fun ω ↦ (fun r ↦ Z ω (idx₁ r), fun r ↦ Z ω (idx₂ r))) := by
        funext ω
        exact Prod.ext rfl (funext fun r ↦ rfl)
      rw [heq_pair]
      exact h_sub
  have hd1_indep :
      probTvDist ((μ.map Z_tr).prod (μ.map W₁)) (μ.map (fun ω ↦ (Z_tr ω, W₁ ω))) ≤
        betaMixingCoeff μ Z τ_star := by
    rw [probTvDist_comm]
    by_cases hn₀ : n₀ = 0
    · subst hn₀
      have h_tr_sub : ∀ ω : Ω, Z_tr ω = Fin.elim0 := fun ω ↦ funext fun i ↦ Fin.elim0 i
      let g : (Fin ((n₁ - τ_star) + 1 - τ) → α) → (Fin 0 → α) × (Fin ((n₁ - τ_star) + 1 - τ) → α) :=
        Prod.mk Fin.elim0
      have hg : Measurable g :=
        (Measurable.of_eval fun i ↦ Fin.elim0 i).prodMk measurable_id
      have h_eq1 : (fun ω ↦ (Z_tr ω, W₁ ω)) = g ∘ W₁ := by
        funext ω; exact Prod.ext (h_tr_sub ω) rfl
      have h_eq2 : (μ.map Z_tr).prod (μ.map W₁) = (μ.map W₁).map g := by
        have hZ_tr_const : Z_tr = fun _ ↦ Fin.elim0 := funext h_tr_sub
        rw [hZ_tr_const, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
      rw [h_eq1, ← Measure.map_map hg hW₁, h_eq2]
      have hzero : probTvDist ((μ.map W₁).map g) ((μ.map W₁).map g) = 0 := probTvDist_self _
      rw [hzero]
      exact betaMixingCoeff_nonneg μ Z τ_star
    · have hn₀_pos : 1 ≤ n₀ := Nat.pos_of_ne_zero hn₀
      let idx₁ : Fin n₀ → Fin ((n₀ + n₁) + 1) := fun r ↦ ⟨r.1, by omega⟩
      let idx₂ : Fin ((n₁ - τ_star) + 1 - τ) → Fin ((n₀ + n₁) + 1) := fun r ↦
        ⟨n₀ + τ_star + (delOneIdx ((n₁ - τ_star) + 1) k τ hk1 (by omega) (by omega) r).1, by
          have := (delOneIdx ((n₁ - τ_star) + 1) k τ hk1 (by omega) (by omega) r).2
          omega⟩
      have h_sub := probTvDist_subblock_le_betaMixingCoeff μ Z hZ τ_star n₀ hn₀_pos (by omega)
        idx₁ (fun r ↦ r.2) idx₂ (fun r ↦ by dsimp only [idx₂]; omega)
      have heq_pair :
          (fun ω ↦ (Z_tr ω, W₁ ω)) =
            (fun ω ↦ (fun r ↦ Z ω (idx₁ r), fun r ↦ Z ω (idx₂ r))) := by
        funext ω
        exact Prod.ext rfl (funext fun r ↦ rfl)
      rw [heq_pair]
      exact h_sub
  have h_mid :
      probTvDist ((μ.map Z_tr).prod (μ.map W₀)) ((μ.map Z_tr).prod (μ.map W₁)) =
        switchCoeff μ Z_post k τ hk1 (by omega) (by omega) := by
    rw [probTvDist_prod_left, switchCoeff_def]
  have h_tri :
      probTvDist
          (μ.map (fun ω ↦ splitDelZero k τ τ_star hk1 hk2 hτ_sum (Z ω)))
          (μ.map (fun ω ↦ splitDelOne k τ τ_star hk1 hk2 hτ_sum (Z ω))) ≤
        betaMixingCoeff μ Z τ_star + switchCoeff μ Z_post k τ hk1 (by omega) (by omega) +
          betaMixingCoeff μ Z τ_star := by
    have h_len_id : (n₁ + 1 - τ_star) - τ = (n₁ - τ_star) + 1 - τ := by omega
    let castPair : (Fin n₀ → α) × (Fin ((n₁ - τ_star) + 1 - τ) → α) →
        (Fin n₀ → α) × (Fin ((n₁ + 1 - τ_star) - τ) → α) :=
      Prod.map id (fun w i ↦ w ⟨i.1, by have := i.2; omega⟩)
    have hcast : Measurable castPair :=
      measurable_id.prodMap (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    have h0_eq :
        (fun ω ↦ splitDelZero k τ τ_star hk1 hk2 hτ_sum (Z ω)) =
          castPair ∘ (fun ω ↦ (Z_tr ω, W₀ ω)) := by
      funext ω
      refine Prod.ext rfl (funext fun i ↦ ?_)
      dsimp only [Function.comp_apply, splitDelZero, castPair, Prod.map, W₀,
        delZero_apply, postTrainBlock, Z_post]
      congr 1
      ext
      dsimp only
      exact congrArg ((n₀ + τ_star) + ·)
        (delZeroIdx_heq ((n₁ + 1) - τ_star) ((n₁ - τ_star) + 1) k τ (by omega)
          hk1 hk2 (by omega) hk1 (by omega) (by omega) i ⟨i.1, by have := i.2; omega⟩ rfl)
    have h1_eq :
        (fun ω ↦ splitDelOne k τ τ_star hk1 hk2 hτ_sum (Z ω)) =
          castPair ∘ (fun ω ↦ (Z_tr ω, W₁ ω)) := by
      funext ω
      refine Prod.ext rfl (funext fun i ↦ ?_)
      dsimp only [Function.comp_apply, splitDelOne, castPair, Prod.map, W₁,
        delOne_apply, postTrainBlock, Z_post]
      congr 1
      ext
      dsimp only
      exact congrArg ((n₀ + τ_star) + ·)
        (delOneIdx_heq ((n₁ + 1) - τ_star) ((n₁ - τ_star) + 1) k τ (by omega)
          hk1 hk2 (by omega) hk1 (by omega) (by omega) i ⟨i.1, by have := i.2; omega⟩ rfl)
    have hpair0_meas : Measurable (fun ω ↦ (Z_tr ω, W₀ ω)) := hZ_tr.prodMk hW₀
    have hpair1_meas : Measurable (fun ω ↦ (Z_tr ω, W₁ ω)) := hZ_tr.prodMk hW₁
    rw [h0_eq, h1_eq, ← Measure.map_map hcast hpair0_meas, ← Measure.map_map hcast hpair1_meas]
    refine (probTvDist_map_le hcast _ _).trans ?_
    have h_f0 : IsFiniteMeasure (μ.map (fun ω ↦ (Z_tr ω, W₀ ω))) := Measure.isFiniteMeasure_map _ _
    have h_fm : IsFiniteMeasure ((μ.map Z_tr).prod (μ.map W₀)) :=
      @Measure.prod.instIsFiniteMeasure _ _ _ _ (μ.map Z_tr) (μ.map W₀)
        (Measure.isFiniteMeasure_map _ _) (Measure.isFiniteMeasure_map _ _)
    have h_fn : IsFiniteMeasure ((μ.map Z_tr).prod (μ.map W₁)) :=
      @Measure.prod.instIsFiniteMeasure _ _ _ _ (μ.map Z_tr) (μ.map W₁)
        (Measure.isFiniteMeasure_map _ _) (Measure.isFiniteMeasure_map _ _)
    have h_f1 : IsFiniteMeasure (μ.map (fun ω ↦ (Z_tr ω, W₁ ω))) := Measure.isFiniteMeasure_map _ _
    calc probTvDist (μ.map (fun ω ↦ (Z_tr ω, W₀ ω))) (μ.map (fun ω ↦ (Z_tr ω, W₁ ω)))
      _ ≤ probTvDist (μ.map (fun ω ↦ (Z_tr ω, W₀ ω))) ((μ.map Z_tr).prod (μ.map W₀)) +
            probTvDist ((μ.map Z_tr).prod (μ.map W₀)) (μ.map (fun ω ↦ (Z_tr ω, W₁ ω))) :=
          probTvDist_triangle _ _ _
      _ ≤ probTvDist (μ.map (fun ω ↦ (Z_tr ω, W₀ ω))) ((μ.map Z_tr).prod (μ.map W₀)) +
            (probTvDist ((μ.map Z_tr).prod (μ.map W₀)) ((μ.map Z_tr).prod (μ.map W₁)) +
              probTvDist ((μ.map Z_tr).prod (μ.map W₁)) (μ.map (fun ω ↦ (Z_tr ω, W₁ ω)))) := by
          gcongr
          exact probTvDist_triangle _ _ _
      _ ≤ betaMixingCoeff μ Z τ_star + switchCoeff μ Z_post k τ hk1 (by omega) (by omega) +
            betaMixingCoeff μ Z τ_star := by
          rw [← h_mid]
          linarith
  split_ifs with hk_case
  · have h_post_beta : betaMixingCoeff μ Z_post τ ≤ betaMixingCoeff μ Z τ := by
      rw [betaMixingCoeff_def]
      rw [Finset.fold_max_le]
      refine ⟨betaMixingCoeff_nonneg μ Z τ, fun j hj ↦ ?_⟩
      simp only [Finset.mem_Icc] at hj
      have h_law :
          μ.map (fun ω ↦ (prefixBlock Z_post j (by omega) ω, suffixBlock Z_post j τ (by omega) ω)) =
            μ.map (fun ω ↦
              (fun r : Fin j ↦ Z ω ⟨r.1, by omega⟩,
                fun r : Fin ((n₁ - τ_star) + 1 - (j + τ)) ↦
                  Z ω ⟨j + τ + r.1, by have := r.2; omega⟩)) := by
        have h_shift :
            (fun ω ↦ (prefixBlock Z_post j (by omega) ω, suffixBlock Z_post j τ (by omega) ω)) =
              (fun (w : Fin ((n₁ - τ_star) + 1) → α) ↦
                (fun r : Fin j ↦ w ⟨r.1, by omega⟩,
                  fun r : Fin ((n₁ - τ_star) + 1 - (j + τ)) ↦
                    w ⟨j + τ + r.1, by have := r.2; omega⟩)) ∘
              (fun ω (i : Fin ((n₁ - τ_star) + 1)) ↦
                Z ω ⟨(n₀ + τ_star) + i.1, by have := i.2; omega⟩) := by
          funext ω
          exact Prod.ext rfl rfl
        have h_init :
            (fun ω ↦
              (fun r : Fin j ↦ Z ω ⟨r.1, by omega⟩,
                fun r : Fin ((n₁ - τ_star) + 1 - (j + τ)) ↦
                  Z ω ⟨j + τ + r.1, by have := r.2; omega⟩)) =
              (fun (w : Fin ((n₁ - τ_star) + 1) → α) ↦
                (fun r : Fin j ↦ w ⟨r.1, by omega⟩,
                  fun r : Fin ((n₁ - τ_star) + 1 - (j + τ)) ↦
                    w ⟨j + τ + r.1, by have := r.2; omega⟩)) ∘
              (fun ω (i : Fin ((n₁ - τ_star) + 1)) ↦ Z ω ⟨0 + i.1, by have := i.2; omega⟩) := by
          funext ω
          dsimp only [Function.comp_apply]
          refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
          · exact congrArg (Z ω) (Fin.ext (by dsimp; omega))
          · exact congrArg (Z ω) (Fin.ext (by dsimp; omega))
        have hproj :
            Measurable (fun (w : Fin ((n₁ - τ_star) + 1) → α) ↦
              (fun r : Fin j ↦ w ⟨r.1, by omega⟩,
                fun r : Fin ((n₁ - τ_star) + 1 - (j + τ)) ↦
                  w ⟨j + τ + r.1, by have := r.2; omega⟩)) :=
          (Measurable.of_eval fun r ↦ measurable_pi_apply _).prodMk
            (Measurable.of_eval fun r ↦ measurable_pi_apply _)
        rw [h_shift, h_init, ← Measure.map_map hproj (by fun_prop),
          ← Measure.map_map hproj (by fun_prop),
          hstat.2 ((n₁ - τ_star) + 1) (n₀ + τ_star) 0 (by omega) (by omega)]
      have h_law_m1 :
          μ.map (prefixBlock Z_post j (by omega)) =
            μ.map (fun ω (r : Fin j) ↦ Z ω ⟨r.1, by omega⟩) := by
        have h1 : prefixBlock Z_post j (by omega) =
            (fun (w : Fin ((n₁ - τ_star) + 1) → α) (r : Fin j) ↦ w ⟨r.1, by omega⟩) ∘
              (fun ω (i : Fin ((n₁ - τ_star) + 1)) ↦
                Z ω ⟨(n₀ + τ_star) + i.1, by have := i.2; omega⟩) :=
          rfl
        have h2 : (fun ω (r : Fin j) ↦ Z ω ⟨r.1, by omega⟩) =
            (fun (w : Fin ((n₁ - τ_star) + 1) → α) (r : Fin j) ↦ w ⟨r.1, by omega⟩) ∘
              (fun ω (i : Fin ((n₁ - τ_star) + 1)) ↦ Z ω ⟨0 + i.1, by have := i.2; omega⟩) := by
          funext ω r; congr 1; ext; dsimp; omega
        have hp :
            Measurable (fun (w : Fin ((n₁ - τ_star) + 1) → α) (r : Fin j) ↦ w ⟨r.1, by omega⟩) :=
          Measurable.of_eval fun r ↦ measurable_pi_apply _
        rw [h1, h2, ← Measure.map_map hp (by fun_prop), ← Measure.map_map hp (by fun_prop),
          hstat.2 ((n₁ - τ_star) + 1) (n₀ + τ_star) 0 (by omega) (by omega)]
      have h_law_m2 :
          μ.map (suffixBlock Z_post j τ (by omega)) =
            μ.map (fun ω (r : Fin ((n₁ - τ_star) + 1 - (j + τ))) ↦
              Z ω ⟨j + τ + r.1, by have := r.2; omega⟩) := by
        have h1 : suffixBlock Z_post j τ (by omega) =
            (fun (w : Fin ((n₁ - τ_star) + 1) → α) (r : Fin ((n₁ - τ_star) + 1 - (j + τ))) ↦
              w ⟨j + τ + r.1, by have := r.2; omega⟩) ∘
              (fun ω (i : Fin ((n₁ - τ_star) + 1)) ↦
                Z ω ⟨(n₀ + τ_star) + i.1, by have := i.2; omega⟩) :=
          rfl
        have h2 :
            (fun ω (r : Fin ((n₁ - τ_star) + 1 - (j + τ))) ↦
              Z ω ⟨j + τ + r.1, by have := r.2; omega⟩) =
            (fun (w : Fin ((n₁ - τ_star) + 1) → α) (r : Fin ((n₁ - τ_star) + 1 - (j + τ))) ↦
              w ⟨j + τ + r.1, by have := r.2; omega⟩) ∘
              (fun ω (i : Fin ((n₁ - τ_star) + 1)) ↦ Z ω ⟨0 + i.1, by have := i.2; omega⟩) := by
          funext ω r; congr 1; ext; dsimp; omega
        have hp : Measurable (fun (w : Fin ((n₁ - τ_star) + 1) → α)
            (r : Fin ((n₁ - τ_star) + 1 - (j + τ))) ↦ w ⟨j + τ + r.1, by have := r.2; omega⟩) :=
          Measurable.of_eval fun r ↦ measurable_pi_apply _
        rw [h1, h2, ← Measure.map_map hp (by fun_prop), ← Measure.map_map hp (by fun_prop),
          hstat.2 ((n₁ - τ_star) + 1) (n₀ + τ_star) 0 (by omega) (by omega)]
      rw [dite_eq_left hj, h_law, h_law_m1, h_law_m2]
      exact probTvDist_subblock_le_betaMixingCoeff μ Z hZ τ j hj.1 (by omega)
        (fun r ↦ ⟨r.1, by omega⟩) (fun r ↦ r.2)
        (fun r ↦ ⟨j + τ + r.1, by have := r.2; omega⟩) (fun r ↦ by dsimp; omega)
    have h_sw := switchCoeff_le_two_mul_betaMixing μ Z_post hstat_post k τ hk1 (by omega) (by omega)
    linarith
  · have h_sw0 := switchCoeff_eq_zero_of_gt_sub μ Z_post hstat_post k τ hk1 (by omega) (by omega)
      (by omega)
    linarith

/-- Switch-coefficient bound for delayed split conformal scores under stationarity and
`\beta`-mixing: for a stationary time series `Z` with `\beta`-mixing coefficients `\beta(\tau)`,
`\tau_* \ge 0`, `L \le \tau \le n_1 - L - \tau_*`, and `1 \le k \le n_1 - L + 1 - \tau_*`,
`\Psi_{k, \tau}(\mathbf{S}_{\mathrm{split}, \tau_*}) \le 2\beta(\tau_*) + 2\beta(\tau - L)`
for `1 \le k \le n_1 - \tau - \tau_*`, and `\le 2\beta(\tau_*)` for
`n_1 - \tau - \tau_* < k \le n_1 - L + 1 - \tau_*`. -/
theorem switchCoeff_splitScoresTail_le_betaMixing {n₀ n₁ L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin ((n₀ + n₁) + 1) → X × Y) (hstat : IsStationaryTimeSeries μ Z)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (hA : Measurable (Function.uncurry A))
    (hL : L ≤ n₁) (k τ τ_star : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n₁ - L + 1 - τ_star)
    (hτ1 : L ≤ τ) (hτ2 : τ ≤ n₁ - L - τ_star) :
    switchCoeff μ (fun ω ↦ splitScoresTail hL A τ_star (by omega) (Z ω)) k τ hk1 hk2 (by omega) ≤
      if k ≤ n₁ - τ - τ_star then
        2 * betaMixingCoeff μ Z τ_star + 2 * betaMixingCoeff μ Z (τ - L)
      else
        2 * betaMixingCoeff μ Z τ_star := by
  have h1 := switchCoeff_splitScoresTail_le μ Z hstat.1 A hA hL k τ τ_star hk1 hk2 hτ1 hτ2
  have h2 := splitDel_probTvDist_le μ Z hstat (k + L) (τ - L) τ_star
    (by omega) (by omega) (by omega)
  have h_cond : (k + L ≤ n₁ - (τ - L) - τ_star) ↔ (k ≤ n₁ - τ - τ_star) := by omega
  by_cases hk_case : k ≤ n₁ - τ - τ_star
  · rw [ite_eq_left hk_case]
    rw [ite_eq_left (h_cond.mpr hk_case)] at h2
    exact h1.trans h2
  · rw [ite_eq_right hk_case]
    rw [ite_eq_right (mt h_cond.mp hk_case)] at h2
    exact h1.trans h2

/-- Split conformal coverage lower bound under stationarity and `\beta`-mixing: for a stationary
time series `Z` with `\beta`-mixing coefficients `\beta(\tau)`, training size `n_0`, calibration
size `n_1 \ge 2L`, and `\alpha \ge 0`,
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1}; Z_n, \dots, Z_{n-L+1})\} \ge
1 - \alpha - \min_{\tau, \tau_* \ge 0,\, \tau + \tau_* \le n_1 - 2L}
\{\frac{\tau + \alpha \tau_* + L}{n_1 - \tau_* - L + 1} + 2\beta(\tau) + 2\beta(\tau_*)\}`. -/
theorem splitConformal_coverage_lower_betaMixing {n₀ n₁ L : ℕ} {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Fin ((n₀ + n₁) + 1) → X × Y) (hstat : IsStationaryTimeSeries μ Z)
    (A : (Fin n₀ → X × Y) → (X × Y) × (Fin L → X × Y) → ℝ)
    (hA : Measurable (Function.uncurry A))
    (h2L : 2 * L ≤ n₁) {α : ℝ} (hα : 0 ≤ α) :
    let validPairs2 :=
      (Finset.univ : Finset (Fin (n₁ - 2 * L + 1) × Fin (n₁ - 2 * L + 1))).filter
        (fun p ↦ p.1.1 + p.2.1 ≤ n₁ - 2 * L)
    have hne2 : validPairs2.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [validPairs2]⟩
    1 - α -
      validPairs2.inf' hne2 (fun p ↦
        ((p.1.1 : ℝ) + α * (p.2.1 : ℝ) + (L : ℝ)) / ((n₁ - p.2.1 - L + 1 : ℕ) : ℝ) +
          2 * betaMixingCoeff μ Z p.1.1 + 2 * betaMixingCoeff μ Z p.2.1) ≤
    μ.real {ω : Ω |
      (Z ω ⟨n₀ + n₁, by omega⟩).2 ∈
        splitConformalSet (by omega : L ≤ n₁) A (fun i : Fin (n₀ + n₁) ↦ Z ω ⟨i.1, by omega⟩) α
          (Z ω ⟨n₀ + n₁, by omega⟩).1} := by
  intro validPairs2 hne2
  have hL : L ≤ n₁ := by omega
  have h1 := splitConformal_coverage_lower μ Z hstat.1 A hA hL hα
  dsimp only at h1
  let validPairs :=
    (Finset.univ : Finset (Fin (n₁ - L + 1) × Fin (n₁ - L + 1))).filter
      (fun p ↦ p.1.1 + p.2.1 ≤ n₁ - L)
  have hne : validPairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [validPairs]⟩
  have h_pt :
      ∀ p ∈ validPairs2,
        1 - α -
            μ.real {ω : Ω |
              (Z ω ⟨n₀ + n₁, by omega⟩).2 ∈
                splitConformalSet hL A (fun i : Fin (n₀ + n₁) ↦ Z ω ⟨i.1, by omega⟩) α
                  (Z ω ⟨n₀ + n₁, by omega⟩).1} ≤
          ((p.1.1 : ℝ) + α * (p.2.1 : ℝ) + (L : ℝ)) / ((n₁ - p.2.1 - L + 1 : ℕ) : ℝ) +
            2 * betaMixingCoeff μ Z p.1.1 + 2 * betaMixingCoeff μ Z p.2.1 := by
    intro p hp
    simp only [validPairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let τ := p.1.1
    let τ_star := p.2.1
    let q : Fin (n₁ - L + 1) × Fin (n₁ - L + 1) := (⟨τ + L, by omega⟩, ⟨τ_star, by omega⟩)
    have hq_mem : q ∈ validPairs := by
      simp only [validPairs, Finset.mem_filter, Finset.mem_univ, true_and, q]
      omega
    have h_inf_le := Finset.inf'_le (f := fun r : Fin (n₁ - L + 1) × Fin (n₁ - L + 1) ↦
      if h_sum : r.1.1 + r.2.1 ≤ n₁ - L then
        ((r.1.1 : ℝ) + α * (r.2.1 : ℝ)) / ((n₁ - r.2.1 - L + 1 : ℕ) : ℝ) +
          avgSwitchCoeff μ
            (fun ω ↦ splitScoresTail hL A r.2.1 (by omega) (Z ω)) r.1.1 (by omega)
      else 0) hq_mem
    dsimp only [q] at h_inf_le
    rw [dite_eq_left (by omega)] at h_inf_le
    let S_tail : Ω → Fin (n₁ - L + 1 - τ_star) → ℝ :=
      fun ω ↦ splitScoresTail hL A τ_star (by omega) (Z ω)
    have h_avg_le :
        avgSwitchCoeff μ S_tail (τ + L) (by omega) ≤
          2 * betaMixingCoeff μ Z τ + 2 * betaMixingCoeff μ Z τ_star := by
      rw [avgSwitchCoeff_def]
      let m := n₁ - L + 1 - τ_star
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have h_sum_le :
          ∑ k : Fin m, switchCoeff μ S_tail (k.1 + 1) (τ + L) (Nat.succ_pos k.1) k.2 (by omega) ≤
            (m : ℝ) * (2 * betaMixingCoeff μ Z τ + 2 * betaMixingCoeff μ Z τ_star) := by
        calc ∑ k : Fin m, switchCoeff μ S_tail (k.1 + 1) (τ + L) (Nat.succ_pos k.1) k.2 (by omega)
          _ ≤ ∑ _ : Fin m, (2 * betaMixingCoeff μ Z τ + 2 * betaMixingCoeff μ Z τ_star) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hp3 := switchCoeff_splitScoresTail_le_betaMixing μ Z hstat A hA hL
                (k.1 + 1) (τ + L) τ_star (Nat.succ_pos k.1) k.2 (by omega) (by omega)
              have h_sub : (τ + L) - L = τ := Nat.add_sub_cancel τ L
              rw [h_sub] at hp3
              change switchCoeff μ (fun ω ↦ splitScoresTail hL A τ_star (by omega) (Z ω))
                (k.1 + 1) (τ + L) (Nat.succ_pos k.1) k.2 (by omega) ≤ _
              refine hp3.trans ?_
              split_ifs
              · linarith
              · have := betaMixingCoeff_nonneg μ Z τ; linarith
          _ = (m : ℝ) * (2 * betaMixingCoeff μ Z τ + 2 * betaMixingCoeff μ Z τ_star) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (1 / (m : ℝ)) *
            ∑ k : Fin m, switchCoeff μ S_tail (k.1 + 1) (τ + L) (Nat.succ_pos k.1) k.2 (by omega)
        _ ≤ (1 / (m : ℝ)) *
              ((m : ℝ) * (2 * betaMixingCoeff μ Z τ + 2 * betaMixingCoeff μ Z τ_star)) :=
            mul_le_mul_of_nonneg_left h_sum_le (by positivity)
        _ = 2 * betaMixingCoeff μ Z τ + 2 * betaMixingCoeff μ Z τ_star := by
            field_simp [hm_pos.ne']
    have h_cast_num :
        ((τ + L : ℕ) : ℝ) + α * (τ_star : ℝ) = (τ : ℝ) + α * (τ_star : ℝ) + (L : ℝ) := by
      push_cast; ring
    have h_avg_eq :
        avgSwitchCoeff μ (fun ω ↦ splitScoresTail hL A τ_star (by omega) (Z ω)) (τ + L) (by omega) =
          avgSwitchCoeff μ S_tail (τ + L) (by omega) := rfl
    rw [h_cast_num, h_avg_eq] at h_inf_le
    dsimp only [τ, τ_star] at h_inf_le h_avg_le
    linarith
  have h_inf := Finset.le_inf' hne2 _ h_pt
  linarith

end SplitConformal

end Papers.arxiv_2510_02471
