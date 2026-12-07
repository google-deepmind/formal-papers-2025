module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import PaperLib.Probability.SublinearExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# HJB Equations and Optimal Randomized Feedback Control under Knightian Uncertainty

This module formalizes the batch $\varphi$-max-mean lower and upper variance estimators, the
one-dimensional $G$-Brownian upper and lower nonlinear generators $G(\alpha)$ and
$\widetilde{G}[\gamma]$, the space $\mathcal{P}(U)$ of action probability densities with its
exploratory drift, volatility, reward, and Shannon differential entropy functionals, the
Hamilton–Jacobi–Bellman (HJB) constrained variational problem and Gibbs/Boltzmann optimal
randomized feedback control under Knightian uncertainty, and the closed-form quadratic-potential
bridge to canonical Gaussian policies `ProbabilityTheory.gaussianPDFReal` from `arXiv:2506.13207v2`.

## Main declarations

* **Batch $\varphi$-max-mean estimators**: `flatToBatch`, `batchSampleMean`, `batchSampleVariance`,
  `phiMaxMeanLowerVar`, `phiMaxMeanUpperVar`, `batchSampleVariance_nonneg`,
  `phiMaxMeanLowerVar_nonneg`, `phiMaxMeanLowerVar_le_batchSampleVariance`,
  `batchSampleVariance_le_phiMaxMeanUpperVar`, `phiMaxMeanLowerVar_le_phiMaxMeanUpperVar`,
  `phiMaxMeanLowerVar_const`, `phiMaxMeanUpperVar_const`.
* **$G$-Brownian nonlinear generators**: `gUpperGen`, `gLowerGen`, `gLowerGen_eq_neg_gUpperGen_neg`,
  `lowerExpectation_gUpperGen`, `gLowerGen_of_nonneg`, `gUpperGen_of_nonneg`, `gLowerGen_of_nonpos`,
  `gUpperGen_of_nonpos`, `gLowerGen_same`, `gUpperGen_same`, `half_mul_sq_mul_le_gUpperGen`,
  `gLowerGen_le_half_mul_sq_mul`, `exists_mem_Icc_half_mul_sq_mul_eq_gUpperGen`,
  `exists_mem_Icc_half_mul_sq_mul_eq_gLowerGen`, `isSublinear_gUpperGen`.
* **Action density space $\mathcal{P}(U)$ and exploratory operators**: `IsActionDensity`,
  `isActionDensity_univ_iff`, `exploratoryDrift`, `exploratoryVar`, `exploratoryVol`,
  `exploratoryVol_sq`, `exploratoryReward`, `actionEntropy`, `actionEntropy_eq_neg_integral`.
* **HJB variational objective, Gibbs optimal feedback control, and regime laws**: `hjbPotential`,
  `hjbObjectiveExploratory`, `hjbObjectiveIntegral`,
  `hjbObjectiveExploratory_eq_hjbObjectiveIntegral`, `gibbsPartition`, `gibbsFeedbackDensity`,
  `optimalFeedbackDensity`, `gibbsPartition_pos`, `isActionDensity_gibbsFeedbackDensity`,
  `integral_gibbsFeedbackDensity_objective`,
  `integral_objective_eq_log_gibbsPartition_sub_relEntropy`,
  `integral_objective_le_log_gibbsPartition`, `integral_objective_eq_log_gibbsPartition_iff`,
  `hjbObjectiveIntegral_le_log_gibbsPartition`, `hjbObjectiveIntegral_eq_log_gibbsPartition_iff`,
  `hjbObjectiveExploratory_eq_log_gibbsPartition_iff`, `hjb_equation_iff_eq_log_gibbsPartition`,
  `optimalFeedbackDensity_of_pos`, `optimalFeedbackDensity_of_neg`, `optimalFeedbackDensity_zero`,
  `hjbPotentialLoving`, `optimalFeedbackDensityLoving`, `optimalFeedbackDensityLoving_of_pos`,
  `optimalFeedbackDensityLoving_of_neg`, `optimalFeedbackDensityLoving_zero`.
* **Quadratic-potential Gaussian Gibbs bridge and Gaussian differential entropy**:
  `isActionDensity_gaussianPDFReal`, `integrableOn_exp_quadPotential`,
  `integrableOn_mul_exp_quadPotential`, `gibbsPartition_quadPotential`,
  `gibbsFeedbackDensity_quadPotential`, `mul_log_gibbsPartition_quadPotential`,
  `integrableOn_mul_log_gaussianPDFReal`, `integral_mul_log_gaussianPDFReal`,
  `actionEntropy_gaussianPDFReal`, `exists_gaussian_gibbsFeedbackDensity_univ_witness`.

## Source correspondence

Formalizes Section 2, Section 3, and the Gaussian Gibbs and differential-entropy bridges used in
Section 4 and Section 5 of `document.tex` (`arXiv:2506.13207v2`):

* Section 2.1, batch $\varphi$-max-mean estimators (`document.tex`, lines 153–162): `flatToBatch`,
  `batchSampleMean`, `batchSampleVariance`, `phiMaxMeanLowerVar`, `phiMaxMeanUpperVar`, and their
  order, nonnegativity, and constant-batch lemmas.
* Section 2.1 & Section 3, $G$-Brownian generators (`document.tex`, lines 163–169, 295, 363–365):
  `gUpperGen`, `gLowerGen`, `gLowerGen_eq_neg_gUpperGen_neg`, `lowerExpectation_gUpperGen`, regime
  evaluations, equal-volatility collapse, envelope bounds/attainment, and `isSublinear_gUpperGen`.
* Section 2.2 & Section 2.3, $\mathcal{P}(U)$, exploratory reward,
  and differential entropy (`document.tex`, lines 269–302, 366–367): `IsActionDensity`,
  `isActionDensity_univ_iff`, `exploratoryDrift`, `exploratoryVar`, `exploratoryVol`,
  `exploratoryVol_sq`, `exploratoryReward`, `actionEntropy`, `actionEntropy_eq_neg_integral`.
* Section 3, Theorem 1, and regime laws (`document.tex`, lines
  348–430): `hjbPotential`, `hjbObjectiveExploratory`, `hjbObjectiveIntegral`,
  `hjbObjectiveExploratory_eq_hjbObjectiveIntegral`, `gibbsPartition`, `gibbsFeedbackDensity`,
  `optimalFeedbackDensity`, `gibbsPartition_pos`, `isActionDensity_gibbsFeedbackDensity`,
  `integral_gibbsFeedbackDensity_objective`,
  `integral_objective_eq_log_gibbsPartition_sub_relEntropy`,
  `integral_objective_le_log_gibbsPartition`, `integral_objective_eq_log_gibbsPartition_iff`,
  `hjbObjectiveIntegral_le_log_gibbsPartition`, `hjbObjectiveIntegral_eq_log_gibbsPartition_iff`,
  `hjbObjectiveExploratory_le_log_gibbsPartition`,
  `hjbObjectiveExploratory_eq_log_gibbsPartition_iff`, `hjb_equation_iff_eq_log_gibbsPartition`,
  `optimalFeedbackDensity_of_pos`, `optimalFeedbackDensity_of_neg`, `optimalFeedbackDensity_zero`,
  `hjbPotentialLoving`, `optimalFeedbackDensityLoving`, `optimalFeedbackDensityLoving_of_pos`,
  `optimalFeedbackDensityLoving_of_neg`, `optimalFeedbackDensityLoving_zero`.
* Section 4 & Section 5, quadratic-potential Gaussian Gibbs reduction and Gaussian differential
  entropy (`document.tex`, Proposition 2, Proposition 3, lines 560–615, 736–818):
  `isActionDensity_gaussianPDFReal`, `integrableOn_exp_quadPotential`,
  `integrableOn_mul_exp_quadPotential`, `gibbsPartition_quadPotential`,
  `gibbsFeedbackDensity_quadPotential`, `mul_log_gibbsPartition_quadPotential`,
  `integrableOn_mul_log_gaussianPDFReal`, `integral_mul_log_gaussianPDFReal`,
  `actionEntropy_gaussianPDFReal`, `exists_gaussian_gibbsFeedbackDensity_univ_witness`.

## Formalization Notes

None (standard Lebesgue integrability hypotheses on $U$ are stated explicitly so that all Bochner
integrals and the Gibbs partition function are finite and strictly positive, and uniqueness of the
maximizer in $\mathcal{P}(U)$ holds up to `volume.restrict U`-almost-everywhere equality).
-/

public section

open ProbabilityTheory MeasureTheory Real Set TauCeti.Probability PaperLib
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_13207

/-! ### 1. Batch $\varphi$-max-mean variance estimators -/

section PhiMaxMean

/-- Flat-to-batch reindexing sending a flat sample `x : Fin (m * n) → ℝ` of `m` batches of size `n`
to the `(k, j)`-th observation `x ⟨n * k + j, ...⟩`. -/
def flatToBatch {m n : ℕ} (x : Fin (m * n) → ℝ) (k : Fin m) (j : Fin n) : ℝ :=
  x ⟨n * k.1 + j.1, by
    calc n * k.1 + j.1 < n * k.1 + n := Nat.add_lt_add_left j.2 _
      _ = n * (k.1 + 1) := by ring
      _ ≤ n * m := Nat.mul_le_mul_left n (Nat.succ_le_of_lt k.2)
      _ = m * n := Nat.mul_comm n m⟩
/-- Definitional unfolding of `flatToBatch`. -/
theorem flatToBatch_def {m n : ℕ} (x : Fin (m * n) → ℝ) (k : Fin m) (j : Fin n) :
    flatToBatch x k j = x ⟨n * k.1 + j.1, by
      calc n * k.1 + j.1 < n * k.1 + n := Nat.add_lt_add_left j.2 _
        _ = n * (k.1 + 1) := by ring
        _ ≤ n * m := Nat.mul_le_mul_left n (Nat.succ_le_of_lt k.2)
        _ = m * n := Nat.mul_comm n m⟩ := by rfl
@[simp, grind =] theorem flatToBatch_apply {m n : ℕ} (x : Fin (m * n) → ℝ) (k : Fin m) (j : Fin n) :
    flatToBatch x k j = x ⟨n * k.1 + j.1, by
      calc n * k.1 + j.1 < n * k.1 + n := Nat.add_lt_add_left j.2 _
        _ = n * (k.1 + 1) := by ring
        _ ≤ n * m := Nat.mul_le_mul_left n (Nat.succ_le_of_lt k.2)
        _ = m * n := Nat.mul_comm n m⟩ := by rfl
/-- Constant flat sample evaluates to `c` on every batch index. -/
theorem flatToBatch_const {m n : ℕ} (c : ℝ) (k : Fin m) (j : Fin n) :
    flatToBatch (fun _ : Fin (m * n) ↦ c) k j = c := by rfl

/-- Sample mean `(n : ℝ)⁻¹ * ∑ j : Fin n, x k j` of the `k`-th batch of size `n`. -/
noncomputable def batchSampleMean {m n : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, x k j
/-- Definitional unfolding of `batchSampleMean`. -/
theorem batchSampleMean_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin m) :
    batchSampleMean x k = (n : ℝ)⁻¹ * ∑ j : Fin n, x k j := by rfl
/-- Pointwise evaluation of `batchSampleMean`. -/
@[grind =] theorem batchSampleMean_apply {m n : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin m) :
    batchSampleMean x k = (n : ℝ)⁻¹ * ∑ j : Fin n, x k j := by rfl

/-- Sample mean of a batch with constant entries `c` equals `c` when `n ≠ 0`. -/
@[simp] theorem batchSampleMean_const {m n : ℕ} [NeZero n] (c : ℝ) (k : Fin m) :
    batchSampleMean (fun (_ : Fin m) (_ : Fin n) ↦ c) k = c := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [batchSampleMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Sample variance `(n : ℝ)⁻¹ * ∑ j : Fin n, (x k j - batchSampleMean x k) ^ 2` of the `k`-th
batch of size `n`. -/
noncomputable def batchSampleVariance {m n : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin m) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, (x k j - batchSampleMean x k) ^ 2
/-- Definitional unfolding of `batchSampleVariance`. -/
theorem batchSampleVariance_def {m n : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin m) :
    batchSampleVariance x k = (n : ℝ)⁻¹ * ∑ j : Fin n, (x k j - batchSampleMean x k) ^ 2 := by rfl
/-- Pointwise evaluation of `batchSampleVariance`. -/
@[grind =] theorem batchSampleVariance_apply {m n : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin m) :
    batchSampleVariance x k = (n : ℝ)⁻¹ * ∑ j : Fin n, (x k j - batchSampleMean x k) ^ 2 := by rfl

/-- The sample variance of every batch is nonnegative. -/
theorem batchSampleVariance_nonneg {m n : ℕ} (x : Fin m → Fin n → ℝ) (k : Fin m) :
    0 ≤ batchSampleVariance x k := by
  rw [batchSampleVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sample variance of a constant batch vanishes when `n ≠ 0`. -/
@[simp] theorem batchSampleVariance_const {m n : ℕ} [NeZero n] (c : ℝ) (k : Fin m) :
    batchSampleVariance (fun (_ : Fin m) (_ : Fin n) ↦ c) k = 0 := by
  rw [batchSampleVariance_def, batchSampleMean_const]; simp

/-- Sample variance of a batch whose `k`-th slice is constant vanishes when `n ≠ 0`. -/
theorem batchSampleVariance_eq_zero_of_const {m n : ℕ} [NeZero n] {x : Fin m → Fin n → ℝ}
    {k : Fin m} (c : ℝ) (hc : ∀ j : Fin n, x k j = c) :
    batchSampleVariance x k = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmean : batchSampleMean x k = c := by
    rw [batchSampleMean_def, Finset.sum_congr rfl fun j _ ↦ hc j, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [batchSampleVariance_def, hmean]; simp [hc]

/-- Peng's $\varphi$-max-mean lower variance estimator `min_{k} σ_k^2` across `m` batches
(`m ≠ 0`). -/
noncomputable def phiMaxMeanLowerVar {m n : ℕ} [NeZero m] (x : Fin m → Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (batchSampleVariance x)
/-- Definitional unfolding of `phiMaxMeanLowerVar`. -/
theorem phiMaxMeanLowerVar_def {m n : ℕ} [NeZero m] (x : Fin m → Fin n → ℝ) :
    phiMaxMeanLowerVar x = Finset.univ.inf' Finset.univ_nonempty (batchSampleVariance x) := by rfl

/-- Peng's $\varphi$-max-mean upper variance estimator `max_{k} σ_k^2` across `m` batches
(`m ≠ 0`). -/
noncomputable def phiMaxMeanUpperVar {m n : ℕ} [NeZero m] (x : Fin m → Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (batchSampleVariance x)
/-- Definitional unfolding of `phiMaxMeanUpperVar`. -/
theorem phiMaxMeanUpperVar_def {m n : ℕ} [NeZero m] (x : Fin m → Fin n → ℝ) :
    phiMaxMeanUpperVar x = Finset.univ.sup' Finset.univ_nonempty (batchSampleVariance x) := by rfl

/-- The $\varphi$-max-mean lower variance estimator bounds every batch sample variance below. -/
theorem phiMaxMeanLowerVar_le_batchSampleVariance {m n : ℕ} [NeZero m]
    (x : Fin m → Fin n → ℝ) (k : Fin m) :
    phiMaxMeanLowerVar x ≤ batchSampleVariance x k := by
  rw [phiMaxMeanLowerVar_def]; exact Finset.inf'_le (batchSampleVariance x) (Finset.mem_univ k)
/-- Every batch sample variance is bounded above by the $\varphi$-max-mean upper variance
estimator. -/
theorem batchSampleVariance_le_phiMaxMeanUpperVar {m n : ℕ} [NeZero m]
    (x : Fin m → Fin n → ℝ) (k : Fin m) :
    batchSampleVariance x k ≤ phiMaxMeanUpperVar x := by
  rw [phiMaxMeanUpperVar_def]; exact Finset.le_sup' (batchSampleVariance x) (Finset.mem_univ k)

/-- The $\varphi$-max-mean lower variance estimator is nonnegative. -/
theorem phiMaxMeanLowerVar_nonneg {m n : ℕ} [NeZero m] (x : Fin m → Fin n → ℝ) :
    0 ≤ phiMaxMeanLowerVar x := by
  rw [phiMaxMeanLowerVar_def, Finset.le_inf'_iff]; exact fun k _ ↦ batchSampleVariance_nonneg x k

/-- The $\varphi$-max-mean lower variance estimator does not exceed the upper variance estimator. -/
theorem phiMaxMeanLowerVar_le_phiMaxMeanUpperVar {m n : ℕ} [NeZero m]
    (x : Fin m → Fin n → ℝ) :
    phiMaxMeanLowerVar x ≤ phiMaxMeanUpperVar x := by
  have k : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  exact (phiMaxMeanLowerVar_le_batchSampleVariance x k).trans
    (batchSampleVariance_le_phiMaxMeanUpperVar x k)
/-- The $\varphi$-max-mean upper variance estimator is nonnegative. -/
theorem phiMaxMeanUpperVar_nonneg {m n : ℕ} [NeZero m] (x : Fin m → Fin n → ℝ) :
    0 ≤ phiMaxMeanUpperVar x :=
  (phiMaxMeanLowerVar_nonneg x).trans (phiMaxMeanLowerVar_le_phiMaxMeanUpperVar x)

/-- On constant batch data, `phiMaxMeanLowerVar` evaluates to `0`. -/
@[simp] theorem phiMaxMeanLowerVar_const {m n : ℕ} [NeZero m] [NeZero n] (c : ℝ) :
    phiMaxMeanLowerVar (fun (_ : Fin m) (_ : Fin n) ↦ c) = 0 := by
  rw [phiMaxMeanLowerVar_def]; exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩)).trans_eq
      (batchSampleVariance_const c _))
    ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ (batchSampleVariance_const c k).ge)
/-- On constant batch data, `phiMaxMeanUpperVar` evaluates to `0`. -/
@[simp] theorem phiMaxMeanUpperVar_const {m n : ℕ} [NeZero m] [NeZero n] (c : ℝ) :
    phiMaxMeanUpperVar (fun (_ : Fin m) (_ : Fin n) ↦ c) = 0 := by
  rw [phiMaxMeanUpperVar_def]; exact le_antisymm
    (Finset.sup'_le _ _ fun k _ ↦ (batchSampleVariance_const c k).le)
    ((batchSampleVariance_const c ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩).symm.trans_le
      (Finset.le_sup' _ (Finset.mem_univ _)))

end PhiMaxMean

/-! ### 2. $G$-Brownian nonlinear generators $G(\alpha)$ and $\widetilde{G}[\gamma]$ -/

section GBrownianGenerators

/-- Upper $G$-Brownian nonlinear generator
`G(α) = (1 / 2) * (σHigh ^ 2 * max α 0 - σLow ^ 2 * max (-α) 0)` associated with volatility
uncertainty `[σLow, σHigh]`. -/
noncomputable def gUpperGen (σLow σHigh α : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (σHigh ^ 2 * max α 0 - σLow ^ 2 * max (-α) 0)
/-- Definitional unfolding of `gUpperGen`. -/
theorem gUpperGen_def (σLow σHigh α : ℝ) :
    gUpperGen σLow σHigh α =
      (1 / 2 : ℝ) * (σHigh ^ 2 * max α 0 - σLow ^ 2 * max (-α) 0) := by rfl

/-- Lower (conjugate) $G$-Brownian nonlinear generator
`G̃[γ] = (1 / 2) * (σLow ^ 2 * max γ 0 - σHigh ^ 2 * max (-γ) 0)` governing ambiguity-averse
stochastic control under volatility uncertainty `[σLow, σHigh]`. -/
noncomputable def gLowerGen (σLow σHigh γ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (σLow ^ 2 * max γ 0 - σHigh ^ 2 * max (-γ) 0)
/-- Definitional unfolding of `gLowerGen`. -/
theorem gLowerGen_def (σLow σHigh γ : ℝ) :
    gLowerGen σLow σHigh γ =
      (1 / 2 : ℝ) * (σLow ^ 2 * max γ 0 - σHigh ^ 2 * max (-γ) 0) := by rfl
@[simp, grind =] theorem gUpperGen_zero (σLow σHigh : ℝ) : gUpperGen σLow σHigh 0 = 0 := by
  simp [gUpperGen_def]
@[simp, grind =] theorem gLowerGen_zero (σLow σHigh : ℝ) : gLowerGen σLow σHigh 0 = 0 := by
  simp [gLowerGen_def]

/-- Conjugacy identity `gLowerGen σLow σHigh γ = -gUpperGen σLow σHigh (-γ)` between the lower and
upper $G$-Brownian nonlinear generators. -/
theorem gLowerGen_eq_neg_gUpperGen_neg (σLow σHigh γ : ℝ) :
    gLowerGen σLow σHigh γ = -gUpperGen σLow σHigh (-γ) := by
  rw [gLowerGen_def, gUpperGen_def, neg_neg]; ring
/-- Dual conjugacy identity `gUpperGen σLow σHigh α = -gLowerGen σLow σHigh (-α)`. -/
theorem gUpperGen_eq_neg_gLowerGen_neg (σLow σHigh α : ℝ) :
    gUpperGen σLow σHigh α = -gLowerGen σLow σHigh (-α) := by
  rw [gLowerGen_eq_neg_gUpperGen_neg, neg_neg, neg_neg]

/-- Function-level bridge identifying `gLowerGen σLow σHigh` with `lowerExpectation` of
`gUpperGen σLow σHigh`. -/
@[simp, grind =] theorem lowerExpectation_gUpperGen (σLow σHigh : ℝ) :
    lowerExpectation (gUpperGen σLow σHigh) = gLowerGen σLow σHigh := by
  ext γ; rw [lowerExpectation_apply, gLowerGen_eq_neg_gUpperGen_neg]
/-- Evaluation of `gLowerGen` on nonnegative arguments `0 ≤ γ`. -/
theorem gLowerGen_of_nonneg (σLow σHigh : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    gLowerGen σLow σHigh γ = (1 / 2 : ℝ) * σLow ^ 2 * γ := by
  rw [gLowerGen_def, max_eq_left hγ, max_eq_right (neg_nonpos.mpr hγ)]; ring
/-- Evaluation of `gUpperGen` on nonnegative arguments `0 ≤ γ`. -/
theorem gUpperGen_of_nonneg (σLow σHigh : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    gUpperGen σLow σHigh γ = (1 / 2 : ℝ) * σHigh ^ 2 * γ := by
  rw [gUpperGen_def, max_eq_left hγ, max_eq_right (neg_nonpos.mpr hγ)]; ring
/-- Evaluation of `gLowerGen` on strictly positive arguments `0 < γ`. -/
theorem gLowerGen_of_pos (σLow σHigh : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    gLowerGen σLow σHigh γ = (1 / 2 : ℝ) * σLow ^ 2 * γ :=
  gLowerGen_of_nonneg σLow σHigh hγ.le
/-- Evaluation of `gUpperGen` on strictly positive arguments `0 < γ`. -/
theorem gUpperGen_of_pos (σLow σHigh : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    gUpperGen σLow σHigh γ = (1 / 2 : ℝ) * σHigh ^ 2 * γ :=
  gUpperGen_of_nonneg σLow σHigh hγ.le
/-- Evaluation of `gLowerGen` on nonpositive arguments `γ ≤ 0`. -/
theorem gLowerGen_of_nonpos (σLow σHigh : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    gLowerGen σLow σHigh γ = (1 / 2 : ℝ) * σHigh ^ 2 * γ := by
  rw [gLowerGen_def, max_eq_right hγ, max_eq_left (neg_nonneg.mpr hγ)]; ring
/-- Evaluation of `gUpperGen` on nonpositive arguments `γ ≤ 0`. -/
theorem gUpperGen_of_nonpos (σLow σHigh : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    gUpperGen σLow σHigh γ = (1 / 2 : ℝ) * σLow ^ 2 * γ := by
  rw [gUpperGen_def, max_eq_right hγ, max_eq_left (neg_nonneg.mpr hγ)]; ring
/-- Evaluation of `gLowerGen` on strictly negative arguments `γ < 0`. -/
theorem gLowerGen_of_neg (σLow σHigh : ℝ) {γ : ℝ} (hγ : γ < 0) :
    gLowerGen σLow σHigh γ = (1 / 2 : ℝ) * σHigh ^ 2 * γ :=
  gLowerGen_of_nonpos σLow σHigh hγ.le
/-- Evaluation of `gUpperGen` on strictly negative arguments `γ < 0`. -/
theorem gUpperGen_of_neg (σLow σHigh : ℝ) {γ : ℝ} (hγ : γ < 0) :
    gUpperGen σLow σHigh γ = (1 / 2 : ℝ) * σLow ^ 2 * γ :=
  gUpperGen_of_nonpos σLow σHigh hγ.le

/-- Equal-volatility collapse of `gLowerGen` when `σLow = σHigh = σ` (absence of Knightian
uncertainty). -/
@[simp, grind =] theorem gLowerGen_same (σ γ : ℝ) :
    gLowerGen σ σ γ = (1 / 2 : ℝ) * σ ^ 2 * γ := by
  rcases le_total 0 γ with hγ | hγ
  · exact gLowerGen_of_nonneg σ σ hγ
  · exact gLowerGen_of_nonpos σ σ hγ

/-- Equal-volatility collapse of `gUpperGen` when `σLow = σHigh = σ` (absence of Knightian
uncertainty). -/
@[simp, grind =] theorem gUpperGen_same (σ γ : ℝ) :
    gUpperGen σ σ γ = (1 / 2 : ℝ) * σ ^ 2 * γ := by
  rcases le_total 0 γ with hγ | hγ
  · exact gUpperGen_of_nonneg σ σ hγ
  · exact gUpperGen_of_nonpos σ σ hγ

private lemma sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  pow_le_pow_left₀ ha hab 2

/-- Upper envelope inequality: for every volatility `s ∈ [σLow, σHigh]` with `0 ≤ σLow`,
`(1 / 2) * s ^ 2 * γ ≤ gUpperGen σLow σHigh γ`. -/
theorem half_mul_sq_mul_le_gUpperGen {σLow σHigh s : ℝ} (hLow : 0 ≤ σLow)
    (hs : s ∈ Set.Icc σLow σHigh) (γ : ℝ) :
    (1 / 2 : ℝ) * s ^ 2 * γ ≤ gUpperGen σLow σHigh γ := by
  have hs0 : 0 ≤ s := hLow.trans hs.1
  rcases le_total 0 γ with hγ | hγ
  · rw [gUpperGen_of_nonneg σLow σHigh hγ]
    nlinarith [sq_le_sq_of_nonneg hs0 hs.2]
  · rw [gUpperGen_of_nonpos σLow σHigh hγ]
    nlinarith [sq_le_sq_of_nonneg hLow hs.1]
/-- Lower envelope inequality: for every volatility `s ∈ [σLow, σHigh]` with `0 ≤ σLow`,
`gLowerGen σLow σHigh γ ≤ (1 / 2) * s ^ 2 * γ`. -/
theorem gLowerGen_le_half_mul_sq_mul {σLow σHigh s : ℝ} (hLow : 0 ≤ σLow)
    (hs : s ∈ Set.Icc σLow σHigh) (γ : ℝ) :
    gLowerGen σLow σHigh γ ≤ (1 / 2 : ℝ) * s ^ 2 * γ := by
  have h := half_mul_sq_mul_le_gUpperGen hLow hs (-γ)
  rw [gLowerGen_eq_neg_gUpperGen_neg]; linarith

/-- Fundamental sandwich `gLowerGen σLow σHigh γ ≤ gUpperGen σLow σHigh γ` whenever
`0 ≤ σLow ≤ σHigh`. -/
theorem gLowerGen_le_gUpperGen {σLow σHigh : ℝ} (hLow : 0 ≤ σLow) (hLH : σLow ≤ σHigh) (γ : ℝ) :
    gLowerGen σLow σHigh γ ≤ gUpperGen σLow σHigh γ :=
  (gLowerGen_le_half_mul_sq_mul hLow ⟨le_rfl, hLH⟩ γ).trans
    (half_mul_sq_mul_le_gUpperGen hLow ⟨le_rfl, hLH⟩ γ)

/-- Pointwise attainment of `gUpperGen σLow σHigh γ` on `Set.Icc σLow σHigh` at one of the
endpoints `σLow` or `σHigh`. -/
theorem exists_mem_Icc_half_mul_sq_mul_eq_gUpperGen {σLow σHigh : ℝ} (hLH : σLow ≤ σHigh)
    (γ : ℝ) :
    ∃ s ∈ Set.Icc σLow σHigh, (1 / 2 : ℝ) * s ^ 2 * γ = gUpperGen σLow σHigh γ := by
  rcases le_total 0 γ with hγ | hγ
  · exact ⟨σHigh, ⟨hLH, le_rfl⟩, (gUpperGen_of_nonneg σLow σHigh hγ).symm⟩
  · exact ⟨σLow, ⟨le_rfl, hLH⟩, (gUpperGen_of_nonpos σLow σHigh hγ).symm⟩

/-- Pointwise attainment of `gLowerGen σLow σHigh γ` on `Set.Icc σLow σHigh` at one of the
endpoints `σLow` or `σHigh`. -/
theorem exists_mem_Icc_half_mul_sq_mul_eq_gLowerGen {σLow σHigh : ℝ} (hLH : σLow ≤ σHigh)
    (γ : ℝ) :
    ∃ s ∈ Set.Icc σLow σHigh, (1 / 2 : ℝ) * s ^ 2 * γ = gLowerGen σLow σHigh γ := by
  rcases le_total 0 γ with hγ | hγ
  · exact ⟨σLow, ⟨le_rfl, hLH⟩, (gLowerGen_of_nonneg σLow σHigh hγ).symm⟩
  · exact ⟨σHigh, ⟨hLH, le_rfl⟩, (gLowerGen_of_nonpos σLow σHigh hγ).symm⟩

/-- Exact representation of `gUpperGen σLow σHigh γ` as the pointwise maximum of the two endpoint
linear generators `(1 / 2) * σLow ^ 2 * γ` and `(1 / 2) * σHigh ^ 2 * γ` when `0 ≤ σLow ≤ σHigh`. -/
theorem gUpperGen_eq_max {σLow σHigh : ℝ} (hLow : 0 ≤ σLow) (hLH : σLow ≤ σHigh) (γ : ℝ) :
    gUpperGen σLow σHigh γ = max ((1 / 2 : ℝ) * σLow ^ 2 * γ) ((1 / 2 : ℝ) * σHigh ^ 2 * γ) := by
  apply le_antisymm
  · obtain ⟨s, hs, hseq⟩ := exists_mem_Icc_half_mul_sq_mul_eq_gUpperGen hLH γ
    rw [← hseq]
    have hs0 : 0 ≤ s := hLow.trans hs.1
    rcases le_total 0 γ with hγ | hγ
    · exact le_trans (by nlinarith [sq_le_sq_of_nonneg hs0 hs.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [sq_le_sq_of_nonneg hLow hs.1]) (le_max_left _ _)
  · exact max_le (half_mul_sq_mul_le_gUpperGen hLow ⟨le_rfl, hLH⟩ γ)
      (half_mul_sq_mul_le_gUpperGen hLow ⟨hLH, le_rfl⟩ γ)

/-- Exact representation of `gLowerGen σLow σHigh γ` as the pointwise minimum of the two endpoint
linear generators `(1 / 2) * σLow ^ 2 * γ` and `(1 / 2) * σHigh ^ 2 * γ` when `0 ≤ σLow ≤ σHigh`. -/
theorem gLowerGen_eq_min {σLow σHigh : ℝ} (hLow : 0 ≤ σLow) (hLH : σLow ≤ σHigh) (γ : ℝ) :
    gLowerGen σLow σHigh γ = min ((1 / 2 : ℝ) * σLow ^ 2 * γ) ((1 / 2 : ℝ) * σHigh ^ 2 * γ) := by
  rw [gLowerGen_eq_neg_gUpperGen_neg, gUpperGen_eq_max hLow hLH (-γ), ← min_neg_neg]
  congr 1 <;> ring

/-- Positive scalar homogeneity of `gUpperGen` for `0 ≤ c`. -/
theorem gUpperGen_mul_of_nonneg (σLow σHigh : ℝ) {c : ℝ} (hc : 0 ≤ c) (α : ℝ) :
    gUpperGen σLow σHigh (c * α) = c * gUpperGen σLow σHigh α := by
  rcases le_total 0 α with hα | hα
  · rw [gUpperGen_of_nonneg σLow σHigh (mul_nonneg hc hα), gUpperGen_of_nonneg σLow σHigh hα]
    ring
  · rw [gUpperGen_of_nonpos σLow σHigh (mul_nonpos_of_nonneg_of_nonpos hc hα),
      gUpperGen_of_nonpos σLow σHigh hα]
    ring
/-- Positive scalar homogeneity of `gLowerGen` for `0 ≤ c`. -/
theorem gLowerGen_mul_of_nonneg (σLow σHigh : ℝ) {c : ℝ} (hc : 0 ≤ c) (γ : ℝ) :
    gLowerGen σLow σHigh (c * γ) = c * gLowerGen σLow σHigh γ := by
  rw [gLowerGen_eq_neg_gUpperGen_neg, gLowerGen_eq_neg_gUpperGen_neg, ← mul_neg,
    gUpperGen_mul_of_nonneg σLow σHigh hc (-γ), mul_neg]

/-- Sublinearity (`Subadditive.IsSublinear`) of `gUpperGen σLow σHigh` whenever
`0 ≤ σLow ≤ σHigh`. -/
theorem isSublinear_gUpperGen {σLow σHigh : ℝ} (hLow : 0 ≤ σLow) (hLH : σLow ≤ σHigh) :
    Subadditive.IsSublinear (gUpperGen σLow σHigh) := by
  have hlin : ∀ a : ℝ, Subadditive.IsSublinear (fun γ : ℝ ↦ a * γ) := fun a ↦
    Subadditive.isSublinear_iff.mpr
      ⟨fun x y ↦ (mul_add a x y).le, fun c x _ ↦ by dsimp only [smul_eq_mul]; ring⟩
  have heq : gUpperGen σLow σHigh = fun γ ↦
      max (((1 / 2 : ℝ) * σLow ^ 2) * γ) (((1 / 2 : ℝ) * σHigh ^ 2) * γ) :=
    funext (gUpperGen_eq_max hLow hLH)
  rw [heq]; exact (hlin ((1 / 2 : ℝ) * σLow ^ 2)).max (hlin ((1 / 2 : ℝ) * σHigh ^ 2))

/-- Superadditivity of `gLowerGen σLow σHigh` whenever `0 ≤ σLow ≤ σHigh`. -/
theorem gLowerGen_add_ge {σLow σHigh : ℝ} (hLow : 0 ≤ σLow) (hLH : σLow ≤ σHigh) (γ₁ γ₂ : ℝ) :
    gLowerGen σLow σHigh γ₁ + gLowerGen σLow σHigh γ₂ ≤ gLowerGen σLow σHigh (γ₁ + γ₂) := by
  have hsub := (isSublinear_gUpperGen hLow hLH).subadditive (-γ₁) (-γ₂)
  rw [gLowerGen_eq_neg_gUpperGen_neg, gLowerGen_eq_neg_gUpperGen_neg,
    gLowerGen_eq_neg_gUpperGen_neg, neg_add]
  linarith

end GBrownianGenerators

/-! ### 3. Action density space $\mathcal{P}(U)$ and exploratory operators -/

section ActionDensitiesAndExploratory

/-- Membership in $\mathcal{P}(U)$: `θ : ℝ → ℝ` is a probability density on the action set
`U : Set ℝ` with respect to restricted Lebesgue measure `volume.restrict U` if it is a.e.
nonnegative on `U`, integrable on `U`, and integrates to `1` over `U`. -/
def IsActionDensity (U : Set ℝ) (θ : ℝ → ℝ) : Prop :=
  (∀ᵐ u ∂volume.restrict U, 0 ≤ θ u) ∧ Integrable θ (volume.restrict U) ∧ ∫ u in U, θ u = 1
/-- Definitional unfolding of `IsActionDensity`. -/
theorem isActionDensity_def (U : Set ℝ) (θ : ℝ → ℝ) :
    IsActionDensity U θ =
      ((∀ᵐ u ∂volume.restrict U, 0 ≤ θ u) ∧ Integrable θ (volume.restrict U) ∧
        ∫ u in U, θ u = 1) := by rfl
@[simp, grind =] theorem isActionDensity_iff {U : Set ℝ} {θ : ℝ → ℝ} :
    IsActionDensity U θ ↔
      (∀ᵐ u ∂volume.restrict U, 0 ≤ θ u) ∧ Integrable θ (volume.restrict U) ∧
        ∫ u in U, θ u = 1 := by rfl
/-- Almost-everywhere nonnegativity of an action density on `U`. -/
theorem IsActionDensity.ae_nonneg {U : Set ℝ} {θ : ℝ → ℝ} (hθ : IsActionDensity U θ) :
    ∀ᵐ u ∂volume.restrict U, 0 ≤ θ u := hθ.1
/-- Integrability of an action density on `U`. -/
theorem IsActionDensity.integrable {U : Set ℝ} {θ : ℝ → ℝ} (hθ : IsActionDensity U θ) :
    Integrable θ (volume.restrict U) := hθ.2.1
/-- Almost-everywhere measurability of an action density on `U`. -/
theorem IsActionDensity.aemeasurable {U : Set ℝ} {θ : ℝ → ℝ} (hθ : IsActionDensity U θ) :
    AEMeasurable θ (volume.restrict U) := hθ.integrable.aemeasurable
/-- Normalization `∫ u in U, θ u = 1` of an action density on `U`. -/
theorem IsActionDensity.integral_eq_one {U : Set ℝ} {θ : ℝ → ℝ} (hθ : IsActionDensity U θ) :
    ∫ u in U, θ u = 1 := hθ.2.2

/-- Equivalence between `IsActionDensity U θ` and `InformationTheory.IsProbDensity` wrt
`volume.restrict U`. -/
theorem isActionDensity_iff_isProbDensity {U : Set ℝ} {θ : ℝ → ℝ} :
    IsActionDensity U θ ↔ InformationTheory.IsProbDensity (volume.restrict U) θ := by
  rw [isActionDensity_iff, InformationTheory.isProbDensity_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2.aemeasurable, h1, h2, h3⟩, fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Every action density on `U` is an `InformationTheory.IsProbDensity` wrt `volume.restrict U`. -/
theorem IsActionDensity.isProbDensity {U : Set ℝ} {θ : ℝ → ℝ} (hθ : IsActionDensity U θ) :
    InformationTheory.IsProbDensity (volume.restrict U) θ :=
  isActionDensity_iff_isProbDensity.mp hθ
/-- Invariance of `IsActionDensity U` under `volume.restrict U`-a.e. equality. -/
theorem IsActionDensity.congr_ae {U : Set ℝ} {θ₁ θ₂ : ℝ → ℝ} (hθ : IsActionDensity U θ₁)
    (h : θ₁ =ᵐ[volume.restrict U] θ₂) : IsActionDensity U θ₂ :=
  isActionDensity_iff_isProbDensity.mpr (hθ.isProbDensity.congr_ae h)

/-- Characterization of `IsActionDensity Set.univ θ` on the unconstrained action space `ℝ`. -/
@[grind =] theorem isActionDensity_univ_iff {θ : ℝ → ℝ} :
    IsActionDensity Set.univ θ ↔
      (∀ᵐ u ∂(volume : Measure ℝ), 0 ≤ θ u) ∧ Integrable θ volume ∧ ∫ u, θ u = 1 := by
  simp [isActionDensity_iff, Measure.restrict_univ]

/-- Exploratory drift coefficient `b̃(y, θ) = ∫ u in U, b y u * θ u`. -/
noncomputable def exploratoryDrift (U : Set ℝ) (b : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ u in U, b y u * θ u
/-- Definitional unfolding of `exploratoryDrift`. -/
theorem exploratoryDrift_def (U : Set ℝ) (b : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryDrift U b y θ = ∫ u in U, b y u * θ u := by rfl
@[simp, grind =] theorem exploratoryDrift_zero_left (U : Set ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryDrift U (fun _ _ ↦ 0) y θ = 0 := by simp [exploratoryDrift_def]
@[simp, grind =] theorem exploratoryDrift_zero_right (U : Set ℝ) (b : ℝ → ℝ → ℝ) (y : ℝ) :
    exploratoryDrift U b y 0 = 0 := by simp [exploratoryDrift_def]
@[simp, grind =] theorem exploratoryDrift_univ (b : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryDrift Set.univ b y θ = ∫ u, b y u * θ u := by simp [exploratoryDrift_def]

/-- Exploratory squared-volatility integral `∫ u in U, (σ y u) ^ 2 * θ u`. -/
noncomputable def exploratoryVar (U : Set ℝ) (σ : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ u in U, (σ y u) ^ 2 * θ u
/-- Definitional unfolding of `exploratoryVar`. -/
theorem exploratoryVar_def (U : Set ℝ) (σ : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryVar U σ y θ = ∫ u in U, (σ y u) ^ 2 * θ u := by rfl
@[simp, grind =] theorem exploratoryVar_zero_left (U : Set ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryVar U (fun _ _ ↦ 0) y θ = 0 := by simp [exploratoryVar_def]
@[simp, grind =] theorem exploratoryVar_zero_right (U : Set ℝ) (σ : ℝ → ℝ → ℝ) (y : ℝ) :
    exploratoryVar U σ y 0 = 0 := by simp [exploratoryVar_def]
@[simp, grind =] theorem exploratoryVar_univ (σ : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryVar Set.univ σ y θ = ∫ u, (σ y u) ^ 2 * θ u := by simp [exploratoryVar_def]

/-- Nonnegativity of `exploratoryVar U σ y θ` whenever `0 ≤ᵐ[volume.restrict U] θ`. -/
theorem exploratoryVar_nonneg_of_ae_nonneg {U : Set ℝ} (σ : ℝ → ℝ → ℝ) (y : ℝ) {θ : ℝ → ℝ}
    (hθ : ∀ᵐ u ∂volume.restrict U, 0 ≤ θ u) :
    0 ≤ exploratoryVar U σ y θ := by
  rw [exploratoryVar_def]
  exact integral_nonneg_of_ae (hθ.mono fun u hu ↦ mul_nonneg (sq_nonneg (σ y u)) hu)
/-- Nonnegativity of `exploratoryVar U σ y θ` for any action density `θ ∈ 𝒫(U)`. -/
theorem IsActionDensity.exploratoryVar_nonneg {U : Set ℝ} {θ : ℝ → ℝ} (hθ : IsActionDensity U θ)
    (σ : ℝ → ℝ → ℝ) (y : ℝ) :
    0 ≤ exploratoryVar U σ y θ :=
  exploratoryVar_nonneg_of_ae_nonneg σ y hθ.ae_nonneg

/-- Exploratory volatility coefficient `σ̃(y, θ) = √(∫ u in U, (σ y u) ^ 2 * θ u)`. -/
noncomputable def exploratoryVol (U : Set ℝ) (σ : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) : ℝ :=
  Real.sqrt (exploratoryVar U σ y θ)
/-- Definitional unfolding of `exploratoryVol`. -/
theorem exploratoryVol_def (U : Set ℝ) (σ : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryVol U σ y θ = Real.sqrt (exploratoryVar U σ y θ) := by rfl
@[simp, grind =] theorem exploratoryVol_zero_left (U : Set ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryVol U (fun _ _ ↦ 0) y θ = 0 := by simp [exploratoryVol_def]
@[simp, grind =] theorem exploratoryVol_zero_right (U : Set ℝ) (σ : ℝ → ℝ → ℝ) (y : ℝ) :
    exploratoryVol U σ y 0 = 0 := by simp [exploratoryVol_def]

/-- Nonnegativity of `exploratoryVol`. -/
theorem exploratoryVol_nonneg (U : Set ℝ) (σ : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    0 ≤ exploratoryVol U σ y θ := by
  rw [exploratoryVol_def]; exact Real.sqrt_nonneg _

/-- Squaring `exploratoryVol` recovers `exploratoryVar` whenever `0 ≤ᵐ[volume.restrict U] θ`. -/
theorem exploratoryVol_sq_of_ae_nonneg {U : Set ℝ} (σ : ℝ → ℝ → ℝ) (y : ℝ) {θ : ℝ → ℝ}
    (hθ : ∀ᵐ u ∂volume.restrict U, 0 ≤ θ u) :
    (exploratoryVol U σ y θ) ^ 2 = exploratoryVar U σ y θ := by
  rw [exploratoryVol_def]; exact Real.sq_sqrt (exploratoryVar_nonneg_of_ae_nonneg σ y hθ)
/-- Squaring `exploratoryVol` recovers `exploratoryVar` for every action density `θ ∈ 𝒫(U)`. -/
theorem exploratoryVol_sq {U : Set ℝ} (σ : ℝ → ℝ → ℝ) (y : ℝ) {θ : ℝ → ℝ}
    (hθ : IsActionDensity U θ) :
    (exploratoryVol U σ y θ) ^ 2 = exploratoryVar U σ y θ :=
  exploratoryVol_sq_of_ae_nonneg σ y hθ.ae_nonneg

/-- Exploratory running reward `r̃(y, θ) = ∫ u in U, r y u * θ u`. -/
noncomputable def exploratoryReward (U : Set ℝ) (r : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ u in U, r y u * θ u
/-- Definitional unfolding of `exploratoryReward`. -/
theorem exploratoryReward_def (U : Set ℝ) (r : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryReward U r y θ = ∫ u in U, r y u * θ u := by rfl
@[simp, grind =] theorem exploratoryReward_zero_left (U : Set ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryReward U (fun _ _ ↦ 0) y θ = 0 := by simp [exploratoryReward_def]
@[simp, grind =] theorem exploratoryReward_zero_right (U : Set ℝ) (r : ℝ → ℝ → ℝ) (y : ℝ) :
    exploratoryReward U r y 0 = 0 := by simp [exploratoryReward_def]
@[simp, grind =] theorem exploratoryReward_univ (r : ℝ → ℝ → ℝ) (y : ℝ) (θ : ℝ → ℝ) :
    exploratoryReward Set.univ r y θ = ∫ u, r y u * θ u := by simp [exploratoryReward_def]

/-- Shannon differential entropy `ℋ(θ) = -∫ u in U, θ u * log (θ u)` of an action policy `θ` on
`U`, defined via `InformationTheory.densityDiffEntropy (volume.restrict U) θ`. -/
noncomputable def actionEntropy (U : Set ℝ) (θ : ℝ → ℝ) : ℝ :=
  InformationTheory.densityDiffEntropy (volume.restrict U) θ
/-- Definitional unfolding of `actionEntropy`. -/
theorem actionEntropy_def (U : Set ℝ) (θ : ℝ → ℝ) :
    actionEntropy U θ = InformationTheory.densityDiffEntropy (volume.restrict U) θ := by rfl

/-- Explicit negated-integral formula `actionEntropy U θ = -∫ u in U, θ u * Real.log (θ u)`. -/
theorem actionEntropy_eq_neg_integral (U : Set ℝ) (θ : ℝ → ℝ) :
    actionEntropy U θ = -∫ u in U, θ u * Real.log (θ u) := by
  rw [actionEntropy_def]; exact InformationTheory.densityDiffEntropy_def (volume.restrict U) θ
@[simp, grind =] theorem actionEntropy_zero (U : Set ℝ) :
    actionEntropy U 0 = 0 := by simp [actionEntropy_def]
@[simp, grind =] theorem actionEntropy_empty (θ : ℝ → ℝ) :
    actionEntropy ∅ θ = 0 := by simp [actionEntropy_def]
@[simp, grind =] theorem actionEntropy_univ (θ : ℝ → ℝ) :
    actionEntropy Set.univ θ = InformationTheory.densityDiffEntropy volume θ := by
  simp [actionEntropy_def]

/-- `actionEntropy U` depends only on the `volume.restrict U`-a.e. equivalence class of `θ`. -/
theorem actionEntropy_congr_ae {U : Set ℝ} {θ₁ θ₂ : ℝ → ℝ}
    (h : θ₁ =ᵐ[volume.restrict U] θ₂) :
    actionEntropy U θ₁ = actionEntropy U θ₂ := by
  rw [actionEntropy_def, actionEntropy_def]; exact InformationTheory.densityDiffEntropy_congr_ae h

end ActionDensitiesAndExploratory

/-! ### 4. HJB variational objective, Gibbs/Boltzmann optimal policy, and regime laws -/

section HJBAndGibbsOptimality

/-- Ambiguity-averse HJB Hamiltonian potential
`Ψ(x, u) = r(x, u) + σ(x, u)^2 * G̃[v''] + b(x, u) * v'`. -/
noncomputable def hjbPotential (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' v'' x u : ℝ) : ℝ :=
  r x u + (σ x u) ^ 2 * gLowerGen σLow σHigh v'' + b x u * v'
/-- Definitional unfolding of `hjbPotential`. -/
theorem hjbPotential_def (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) :
    hjbPotential σLow σHigh b σ r v' v'' x u =
      r x u + (σ x u) ^ 2 * gLowerGen σLow σHigh v'' + b x u * v' := by rfl
/-- Pointwise evaluation of `hjbPotential`. -/
@[grind =] theorem hjbPotential_apply (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' v'' x u : ℝ) :
    hjbPotential σLow σHigh b σ r v' v'' x u =
      r x u + (σ x u) ^ 2 * gLowerGen σLow σHigh v'' + b x u * v' := by rfl

/-- Exploratory-coefficient form of the HJB objective at state `x` for policy density `θ`:
`r̃(x, θ) + λ * ℋ(θ) + σ̃(x, θ)^2 * G̃[v''] + b̃(x, θ) * v'`. -/
noncomputable def hjbObjectiveExploratory (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x : ℝ) (θ : ℝ → ℝ) : ℝ :=
  exploratoryReward U r x θ + lam * actionEntropy U θ +
    (exploratoryVol U σ x θ) ^ 2 * gLowerGen σLow σHigh v'' + exploratoryDrift U b x θ * v'
/-- Definitional unfolding of `hjbObjectiveExploratory`. -/
theorem hjbObjectiveExploratory_def (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x : ℝ) (θ : ℝ → ℝ) :
    hjbObjectiveExploratory U σLow σHigh lam b σ r v' v'' x θ =
      exploratoryReward U r x θ + lam * actionEntropy U θ +
        (exploratoryVol U σ x θ) ^ 2 * gLowerGen σLow σHigh v'' +
        exploratoryDrift U b x θ * v' := by rfl

/-- Single-integral form of the HJB objective at state `x` for policy density `θ`:
`∫ u in U, (Ψ(x, u) - λ * log (θ u)) * θ u`. -/
noncomputable def hjbObjectiveIntegral (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ u in U, (hjbPotential σLow σHigh b σ r v' v'' x u - lam * Real.log (θ u)) * θ u
/-- Definitional unfolding of `hjbObjectiveIntegral`. -/
theorem hjbObjectiveIntegral_def (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x : ℝ) (θ : ℝ → ℝ) :
    hjbObjectiveIntegral U σLow σHigh lam b σ r v' v'' x θ =
      ∫ u in U, (hjbPotential σLow σHigh b σ r v' v'' x u - lam * Real.log (θ u)) * θ u := by rfl
@[simp, grind =] theorem hjbObjectiveIntegral_zero (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x : ℝ) :
    hjbObjectiveIntegral U σLow σHigh lam b σ r v' v'' x 0 = 0 := by
  simp [hjbObjectiveIntegral_def]

/-- Integrability of `u ↦ hjbPotential ... u * θ u` on `U` from integrability of the reward,
squared-volatility, and drift moments against `θ`. -/
theorem integrableOn_hjbPotential_mul {U : Set ℝ} (σLow σHigh : ℝ) {b σ r : ℝ → ℝ → ℝ}
    (v' v'' x : ℝ) {θ : ℝ → ℝ}
    (hr : IntegrableOn (fun u ↦ r x u * θ u) U volume)
    (hσ : IntegrableOn (fun u ↦ (σ x u) ^ 2 * θ u) U volume)
    (hb : IntegrableOn (fun u ↦ b x u * θ u) U volume) :
    IntegrableOn (fun u ↦ hjbPotential σLow σHigh b σ r v' v'' x u * θ u) U volume := by
  have heq : (fun u ↦ hjbPotential σLow σHigh b σ r v' v'' x u * θ u) =
      fun u ↦ r x u * θ u + gLowerGen σLow σHigh v'' * ((σ x u) ^ 2 * θ u) +
        v' * (b x u * θ u) := by
    ext u; rw [hjbPotential_def]; ring
  rw [heq]; exact (hr.add (hσ.const_mul _)).add (hb.const_mul _)

/-- Equivalence of the exploratory-coefficient HJB objective and the single-integral HJB objective
for any action density `θ ∈ 𝒫(U)` under moment and entropy integrability on `U`. -/
theorem hjbObjectiveExploratory_eq_hjbObjectiveIntegral {U : Set ℝ} (σLow σHigh lam : ℝ)
    {b σ r : ℝ → ℝ → ℝ} (v' v'' x : ℝ) {θ : ℝ → ℝ} (hθ : IsActionDensity U θ)
    (hr : IntegrableOn (fun u ↦ r x u * θ u) U volume)
    (hσ : IntegrableOn (fun u ↦ (σ x u) ^ 2 * θ u) U volume)
    (hb : IntegrableOn (fun u ↦ b x u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    hjbObjectiveExploratory U σLow σHigh lam b σ r v' v'' x θ =
      hjbObjectiveIntegral U σLow σHigh lam b σ r v' v'' x θ := by
  have hpot : Integrable (fun u ↦ hjbPotential σLow σHigh b σ r v' v'' x u * θ u)
      (volume.restrict U) := integrableOn_hjbPotential_mul σLow σHigh v' v'' x hr hσ hb
  have hσ_mul : Integrable (fun u ↦ gLowerGen σLow σHigh v'' * ((σ x u) ^ 2 * θ u))
      (volume.restrict U) := hσ.const_mul _
  have hb_mul : Integrable (fun u ↦ v' * (b x u * θ u)) (volume.restrict U) := hb.const_mul _
  have hpot_split : ∫ u in U, hjbPotential σLow σHigh b σ r v' v'' x u * θ u =
      exploratoryReward U r x θ + exploratoryVar U σ x θ * gLowerGen σLow σHigh v'' +
        exploratoryDrift U b x θ * v' := by
    have heq : (fun u ↦ hjbPotential σLow σHigh b σ r v' v'' x u * θ u) =
        fun u ↦ (r x u * θ u + gLowerGen σLow σHigh v'' * ((σ x u) ^ 2 * θ u)) +
          v' * (b x u * θ u) := by
      ext u; rw [hjbPotential_def]; ring
    have hrσ : Integrable (fun u ↦ r x u * θ u + gLowerGen σLow σHigh v'' * ((σ x u) ^ 2 * θ u))
        (volume.restrict U) := hr.add hσ_mul
    rw [heq, integral_add hrσ hb_mul, integral_add hr hσ_mul, integral_const_mul,
      integral_const_mul, exploratoryReward_def, exploratoryVar_def, exploratoryDrift_def]
    ring
  have hint_eq :
      (fun u ↦ (hjbPotential σLow σHigh b σ r v' v'' x u - lam * Real.log (θ u)) * θ u) =
        fun u ↦ hjbPotential σLow σHigh b σ r v' v'' x u * θ u -
          lam * (θ u * Real.log (θ u)) := by ext u; ring
  rw [hjbObjectiveIntegral_def, hint_eq, integral_sub hpot (hlog.const_mul lam),
    integral_const_mul, hpot_split, hjbObjectiveExploratory_def, exploratoryVol_sq σ x hθ,
    actionEntropy_eq_neg_integral]
  ring

/-- Gibbs partition function `Z = ∫ u in U, exp (Ψ u / lam)` over action set `U`. -/
noncomputable def gibbsPartition (U : Set ℝ) (lam : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  ∫ u in U, Real.exp (Ψ u / lam)
/-- Definitional unfolding of `gibbsPartition`. -/
theorem gibbsPartition_def (U : Set ℝ) (lam : ℝ) (Ψ : ℝ → ℝ) :
    gibbsPartition U lam Ψ = ∫ u in U, Real.exp (Ψ u / lam) := by rfl
@[simp, grind =] theorem gibbsPartition_empty (lam : ℝ) (Ψ : ℝ → ℝ) :
    gibbsPartition ∅ lam Ψ = 0 := by simp [gibbsPartition_def]
@[simp, grind =] theorem gibbsPartition_univ (lam : ℝ) (Ψ : ℝ → ℝ) :
    gibbsPartition Set.univ lam Ψ = ∫ u, Real.exp (Ψ u / lam) := by simp [gibbsPartition_def]

/-- Nonnegativity of `gibbsPartition U lam Ψ`. -/
theorem gibbsPartition_nonneg (U : Set ℝ) (lam : ℝ) (Ψ : ℝ → ℝ) :
    0 ≤ gibbsPartition U lam Ψ := by
  rw [gibbsPartition_def]; exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Gibbs/Boltzmann randomized policy density `exp (Ψ u / lam) / gibbsPartition U lam Ψ` on `U`. -/
noncomputable def gibbsFeedbackDensity (U : Set ℝ) (lam : ℝ) (Ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (Ψ u / lam) / gibbsPartition U lam Ψ
/-- Definitional unfolding of `gibbsFeedbackDensity`. -/
theorem gibbsFeedbackDensity_def (U : Set ℝ) (lam : ℝ) (Ψ : ℝ → ℝ) (u : ℝ) :
    gibbsFeedbackDensity U lam Ψ u = Real.exp (Ψ u / lam) / gibbsPartition U lam Ψ := by rfl
/-- Pointwise evaluation of `gibbsFeedbackDensity`. -/
@[grind =] theorem gibbsFeedbackDensity_apply (U : Set ℝ) (lam : ℝ) (Ψ : ℝ → ℝ) (u : ℝ) :
    gibbsFeedbackDensity U lam Ψ u = Real.exp (Ψ u / lam) / gibbsPartition U lam Ψ := by rfl

/-- Optimal ambiguity-averse randomized feedback control `θ*(u; x)` solving the HJB maximization
problem at state `x`. -/
noncomputable def optimalFeedbackDensity (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) : ℝ :=
  gibbsFeedbackDensity U lam (hjbPotential σLow σHigh b σ r v' v'' x) u
/-- Definitional unfolding of `optimalFeedbackDensity`. -/
theorem optimalFeedbackDensity_def (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) :
    optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam (hjbPotential σLow σHigh b σ r v' v'' x) u := by rfl
/-- Pointwise evaluation of `optimalFeedbackDensity`. -/
@[grind =] theorem optimalFeedbackDensity_apply (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) :
    optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam (hjbPotential σLow σHigh b σ r v' v'' x) u := by rfl

/-- Strict positivity of `gibbsPartition U lam Ψ` whenever `volume U ≠ 0` and `exp (Ψ · / lam)` is
integrable on `U`. -/
theorem gibbsPartition_pos {U : Set ℝ} (hU_pos : volume U ≠ 0) {lam : ℝ} {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) :
    0 < gibbsPartition U lam Ψ := by
  refine lt_of_le_of_ne (gibbsPartition_nonneg U lam Ψ) fun h0 ↦ ?_
  rw [gibbsPartition_def] at h0
  have hae0 : (fun u ↦ Real.exp (Ψ u / lam)) =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hexp).mp h0.symm
  have hfalse : ∀ᵐ _ : ℝ ∂volume.restrict U, False :=
    hae0.mono fun u hu ↦ (Real.exp_pos (Ψ u / lam)).ne' hu
  have hzero : (volume.restrict U) Set.univ = 0 := by simpa [ae_iff] using hfalse
  rw [Measure.restrict_apply_univ] at hzero; exact hU_pos hzero

/-- Pointwise strict positivity of `gibbsFeedbackDensity U lam Ψ u` when `volume U ≠ 0` and
`exp (Ψ · / lam)` is integrable on `U`. -/
theorem gibbsFeedbackDensity_pos {U : Set ℝ} (hU_pos : volume U ≠ 0) {lam : ℝ} {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) (u : ℝ) :
    0 < gibbsFeedbackDensity U lam Ψ u := by
  rw [gibbsFeedbackDensity_def]; exact div_pos (Real.exp_pos _) (gibbsPartition_pos hU_pos hexp)

/-- The Gibbs/Boltzmann density `gibbsFeedbackDensity U lam Ψ` belongs to the action density space
`𝒫(U)` whenever `volume U ≠ 0` and `exp (Ψ · / lam)` is integrable on `U`. -/
theorem isActionDensity_gibbsFeedbackDensity {U : Set ℝ} (hU_pos : volume U ≠ 0) {lam : ℝ}
    {Ψ : ℝ → ℝ} (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) :
    IsActionDensity U (gibbsFeedbackDensity U lam Ψ) := by
  have hZ : 0 < gibbsPartition U lam Ψ := gibbsPartition_pos hU_pos hexp
  rw [isActionDensity_iff]
  have hfn : gibbsFeedbackDensity U lam Ψ =
      fun u ↦ (gibbsPartition U lam Ψ)⁻¹ * Real.exp (Ψ u / lam) := by
    ext u; rw [gibbsFeedbackDensity_def, div_eq_inv_mul]
  rw [hfn]
  refine ⟨ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le,
    hexp.const_mul _, ?_⟩
  rw [integral_const_mul, ← gibbsPartition_def, inv_mul_cancel₀ hZ.ne']

/-- Pointwise logarithm of `gibbsFeedbackDensity U lam Ψ u` when `0 < gibbsPartition U lam Ψ`. -/
theorem log_gibbsFeedbackDensity {U : Set ℝ} {lam : ℝ} {Ψ : ℝ → ℝ}
    (hZ : 0 < gibbsPartition U lam Ψ) (u : ℝ) :
    Real.log (gibbsFeedbackDensity U lam Ψ u) =
      Ψ u / lam - Real.log (gibbsPartition U lam Ψ) := by
  rw [gibbsFeedbackDensity_def, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]

/-- Integrability of `Ψ * gibbsFeedbackDensity` and `gibbsFeedbackDensity * log` on `U` when
`volume U ≠ 0`, `lam ≠ 0`, and both `exp (Ψ / lam)` and `Ψ * exp (Ψ / lam)` are integrable on
`U`. -/
theorem integrableOn_gibbsFeedbackDensity_mul_and_log {U : Set ℝ} (hU_pos : volume U ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume)
    (hΨexp : IntegrableOn (fun u ↦ Ψ u * Real.exp (Ψ u / lam)) U volume) :
    IntegrableOn (fun u ↦ Ψ u * gibbsFeedbackDensity U lam Ψ u) U volume ∧
      IntegrableOn
        (fun u ↦ gibbsFeedbackDensity U lam Ψ u * Real.log (gibbsFeedbackDensity U lam Ψ u))
        U volume := by
  have hZ : 0 < gibbsPartition U lam Ψ := gibbsPartition_pos hU_pos hexp
  have hθ_int : IntegrableOn (gibbsFeedbackDensity U lam Ψ) U volume :=
    (isActionDensity_gibbsFeedbackDensity hU_pos hexp).integrable
  have hΨθ : IntegrableOn (fun u ↦ Ψ u * gibbsFeedbackDensity U lam Ψ u) U volume := by
    have heq : (fun u ↦ Ψ u * gibbsFeedbackDensity U lam Ψ u) =
        fun u ↦ (Ψ u * Real.exp (Ψ u / lam)) / gibbsPartition U lam Ψ := by
      ext u; rw [gibbsFeedbackDensity_def, mul_div_assoc]
    rw [heq]; exact hΨexp.div_const _
  refine ⟨hΨθ, ?_⟩
  have hlog_eq : (fun u ↦
      gibbsFeedbackDensity U lam Ψ u * Real.log (gibbsFeedbackDensity U lam Ψ u)) =
      fun u ↦ lam⁻¹ * (Ψ u * gibbsFeedbackDensity U lam Ψ u) -
        Real.log (gibbsPartition U lam Ψ) * gibbsFeedbackDensity U lam Ψ u := by
    ext u; rw [log_gibbsFeedbackDensity hZ u]; field_simp [hlam]
  rw [hlog_eq]; exact (hΨθ.const_mul lam⁻¹).sub (hθ_int.const_mul _)

/-- Softmax value identity at the Gibbs/Boltzmann density:
`∫ u in U, (Ψ u - lam * log (θ* u)) * θ* u = lam * log (gibbsPartition U lam Ψ)`. -/
theorem integral_gibbsFeedbackDensity_objective {U : Set ℝ} (hU_pos : volume U ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) :
    ∫ u in U,
        (Ψ u - lam * Real.log (gibbsFeedbackDensity U lam Ψ u)) *
          gibbsFeedbackDensity U lam Ψ u =
      lam * Real.log (gibbsPartition U lam Ψ) := by
  have hZ : 0 < gibbsPartition U lam Ψ := gibbsPartition_pos hU_pos hexp
  have hθ : IsActionDensity U (gibbsFeedbackDensity U lam Ψ) :=
    isActionDensity_gibbsFeedbackDensity hU_pos hexp
  have hsimp : (fun u ↦ (Ψ u - lam * Real.log (gibbsFeedbackDensity U lam Ψ u)) *
      gibbsFeedbackDensity U lam Ψ u) =
      fun u ↦ (lam * Real.log (gibbsPartition U lam Ψ)) * gibbsFeedbackDensity U lam Ψ u := by
    ext u; rw [log_gibbsFeedbackDensity hZ u, mul_sub, mul_div_cancel₀ _ hlam.ne']
    ring
  rw [hsimp, integral_const_mul, hθ.integral_eq_one, mul_one]

private lemma mul_log_div_gibbsFeedbackDensity {U : Set ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {Ψ : ℝ → ℝ} (hU_pos : volume U ≠ 0)
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) {θ : ℝ → ℝ} (u : ℝ) :
    θ u * Real.log (θ u / gibbsFeedbackDensity U lam Ψ u) =
      θ u * Real.log (θ u) - lam⁻¹ * (Ψ u * θ u) +
        Real.log (gibbsPartition U lam Ψ) * θ u := by
  have hZ : 0 < gibbsPartition U lam Ψ := gibbsPartition_pos hU_pos hexp
  have hpos : 0 < gibbsFeedbackDensity U lam Ψ u := gibbsFeedbackDensity_pos hU_pos hexp u
  by_cases hθu : θ u = 0
  · simp [hθu]
  · rw [Real.log_div hθu hpos.ne', log_gibbsFeedbackDensity hZ u]
    field_simp [hlam]; ring_nf

/-- Integrability of the KL integrand `u ↦ θ u * log (θ u / gibbsFeedbackDensity U lam Ψ u)` on `U`
for any action density `θ ∈ 𝒫(U)` with integrable potential moment and differential entropy. -/
theorem integrableOn_mul_log_div_gibbsFeedbackDensity {U : Set ℝ} (hU_pos : volume U ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) {θ : ℝ → ℝ}
    (hθ : IsActionDensity U θ)
    (hΨθ : IntegrableOn (fun u ↦ Ψ u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    IntegrableOn (fun u ↦ θ u * Real.log (θ u / gibbsFeedbackDensity U lam Ψ u)) U volume := by
  have heq : (fun u ↦ θ u * Real.log (θ u / gibbsFeedbackDensity U lam Ψ u)) =
      fun u ↦ (θ u * Real.log (θ u) - lam⁻¹ * (Ψ u * θ u)) +
        Real.log (gibbsPartition U lam Ψ) * θ u :=
    funext (mul_log_div_gibbsFeedbackDensity hlam hU_pos hexp)
  rw [heq]; exact (hlog.sub (hΨθ.const_mul lam⁻¹)).add (hθ.integrable.const_mul _)

/-- Exact Jaynes / KL-divergence variational identity: for every `θ ∈ 𝒫(U)` with integrable `Ψ * θ`
and `θ * log θ` on `U`, the entropy-regularized objective equals the log-partition value minus
`lam` times the relative entropy from `θ` to `gibbsFeedbackDensity U lam Ψ`. -/
theorem integral_objective_eq_log_gibbsPartition_sub_relEntropy {U : Set ℝ} (hU_pos : volume U ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) {θ : ℝ → ℝ}
    (hθ : IsActionDensity U θ)
    (hΨθ : IntegrableOn (fun u ↦ Ψ u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    ∫ u in U, (Ψ u - lam * Real.log (θ u)) * θ u =
      lam * Real.log (gibbsPartition U lam Ψ) -
        lam * InformationTheory.densityRelEntropy (volume.restrict U)
          θ (gibbsFeedbackDensity U lam Ψ) := by
  have hrel_eq : InformationTheory.densityRelEntropy (volume.restrict U)
      θ (gibbsFeedbackDensity U lam Ψ) =
      (∫ u in U, θ u * Real.log (θ u)) - lam⁻¹ * (∫ u in U, Ψ u * θ u) +
        Real.log (gibbsPartition U lam Ψ) := by
    have hdiff : Integrable (fun u ↦ θ u * Real.log (θ u) - lam⁻¹ * (Ψ u * θ u))
        (volume.restrict U) := hlog.sub (hΨθ.const_mul lam⁻¹)
    rw [InformationTheory.densityRelEntropy_def,
      show (fun u ↦ θ u * Real.log (θ u / gibbsFeedbackDensity U lam Ψ u)) =
        fun u ↦ (θ u * Real.log (θ u) - lam⁻¹ * (Ψ u * θ u)) +
          Real.log (gibbsPartition U lam Ψ) * θ u from
        funext (mul_log_div_gibbsFeedbackDensity hlam hU_pos hexp),
      integral_add hdiff (hθ.integrable.const_mul _),
      integral_sub hlog (hΨθ.const_mul lam⁻¹), integral_const_mul, integral_const_mul,
      hθ.integral_eq_one, mul_one]
  have hobj_eq : ∫ u in U, (Ψ u - lam * Real.log (θ u)) * θ u =
      (∫ u in U, Ψ u * θ u) - lam * (∫ u in U, θ u * Real.log (θ u)) := by
    rw [show (fun u ↦ (Ψ u - lam * Real.log (θ u)) * θ u) =
        fun u ↦ Ψ u * θ u - lam * (θ u * Real.log (θ u)) by ext u; ring,
      integral_sub (μ := volume.restrict U) hΨθ (hlog.const_mul lam), integral_const_mul]
  rw [hobj_eq, hrel_eq]
  have hmul : lam * (lam⁻¹ * ∫ u in U, Ψ u * θ u) = ∫ u in U, Ψ u * θ u := by
    rw [← mul_assoc, mul_inv_cancel₀ hlam, one_mul]
  linarith

/-- Global maximization of the entropy-regularized functional over `𝒫(U)`: for `0 < lam`, every
action density `θ ∈ 𝒫(U)` with integrable `Ψ * θ` and `θ * log θ` satisfies
`∫ u in U, (Ψ u - lam * log (θ u)) * θ u ≤ lam * log (gibbsPartition U lam Ψ)`. -/
theorem integral_objective_le_log_gibbsPartition {U : Set ℝ} (hU_pos : volume U ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) {θ : ℝ → ℝ}
    (hθ : IsActionDensity U θ)
    (hΨθ : IntegrableOn (fun u ↦ Ψ u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    ∫ u in U, (Ψ u - lam * Real.log (θ u)) * θ u ≤
      lam * Real.log (gibbsPartition U lam Ψ) := by
  have hθ_star := isActionDensity_gibbsFeedbackDensity hU_pos hexp
  have hpos_star : ∀ u, 0 < gibbsFeedbackDensity U lam Ψ u := gibbsFeedbackDensity_pos hU_pos hexp
  have hkl_int :=
    integrableOn_mul_log_div_gibbsFeedbackDensity hU_pos hlam.ne' hexp hθ hΨθ hlog
  have hkl_nonneg : 0 ≤ InformationTheory.densityRelEntropy (volume.restrict U)
      θ (gibbsFeedbackDensity U lam Ψ) :=
    InformationTheory.densityRelEntropy_nonneg hθ.ae_nonneg hθ_star.ae_nonneg
      (ae_of_all _ fun u h0 ↦ absurd h0 (hpos_star u).ne') hθ.integrable hθ_star.integrable
      (hθ.integral_eq_one.trans hθ_star.integral_eq_one.symm) hkl_int
  rw [integral_objective_eq_log_gibbsPartition_sub_relEntropy hU_pos hlam.ne' hexp hθ hΨθ hlog]
  linarith [mul_nonneg hlam.le hkl_nonneg]

/-- Global optimality inequality comparing any `θ ∈ 𝒫(U)` directly against the value attained by
`gibbsFeedbackDensity U lam Ψ`. -/
theorem integral_objective_le_gibbsFeedbackDensity {U : Set ℝ} (hU_pos : volume U ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) {θ : ℝ → ℝ}
    (hθ : IsActionDensity U θ)
    (hΨθ : IntegrableOn (fun u ↦ Ψ u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    ∫ u in U, (Ψ u - lam * Real.log (θ u)) * θ u ≤
      ∫ u in U, (Ψ u - lam * Real.log (gibbsFeedbackDensity U lam Ψ u)) *
        gibbsFeedbackDensity U lam Ψ u := by
  rw [integral_gibbsFeedbackDensity_objective hU_pos hlam hexp]
  exact integral_objective_le_log_gibbsPartition hU_pos hlam hexp hθ hΨθ hlog

/-- Unique maximizer characterization up to `volume.restrict U`-a.e. equality: for `0 < lam`,
`θ ∈ 𝒫(U)` attains the maximum `lam * log (gibbsPartition U lam Ψ)` if and only if
`θ =ᵐ[volume.restrict U] gibbsFeedbackDensity U lam Ψ`. -/
theorem integral_objective_eq_log_gibbsPartition_iff {U : Set ℝ} (hU_pos : volume U ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) {Ψ : ℝ → ℝ}
    (hexp : IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) U volume) {θ : ℝ → ℝ}
    (hθ : IsActionDensity U θ)
    (hΨθ : IntegrableOn (fun u ↦ Ψ u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    ∫ u in U, (Ψ u - lam * Real.log (θ u)) * θ u =
        lam * Real.log (gibbsPartition U lam Ψ) ↔
      θ =ᵐ[volume.restrict U] gibbsFeedbackDensity U lam Ψ := by
  have hθ_star := isActionDensity_gibbsFeedbackDensity hU_pos hexp
  have hpos_star : ∀ u, 0 < gibbsFeedbackDensity U lam Ψ u := gibbsFeedbackDensity_pos hU_pos hexp
  have hkl_int :=
    integrableOn_mul_log_div_gibbsFeedbackDensity hU_pos hlam.ne' hexp hθ hΨθ hlog
  have hkl_iff := InformationTheory.densityRelEntropy_eq_zero_iff hθ.ae_nonneg hθ_star.ae_nonneg
    (ae_of_all _ fun u h0 ↦ absurd h0 (hpos_star u).ne') hθ.integrable hθ_star.integrable
    (hθ.integral_eq_one.trans hθ_star.integral_eq_one.symm) hkl_int
  rw [integral_objective_eq_log_gibbsPartition_sub_relEntropy hU_pos hlam.ne' hexp hθ hΨθ hlog]
  refine ⟨fun heq ↦ hkl_iff.mp ?_, fun hae ↦ ?_⟩
  · have hmul0 : lam * InformationTheory.densityRelEntropy (volume.restrict U)
        θ (gibbsFeedbackDensity U lam Ψ) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hlam.ne'
  · rw [hkl_iff.mpr hae, mul_zero, sub_zero]

/-- Evaluation of `hjbObjectiveIntegral` at `optimalFeedbackDensity` equals
`lam * log (gibbsPartition U lam (hjbPotential ... x))`. -/
theorem hjbObjectiveIntegral_optimalFeedbackDensity {U : Set ℝ} (hU_pos : volume U ≠ 0)
    (σLow σHigh : ℝ) {lam : ℝ} (hlam : 0 < lam) (b σ r : ℝ → ℝ → ℝ) (v' v'' x : ℝ)
    (hexp : IntegrableOn
      (fun u ↦ Real.exp (hjbPotential σLow σHigh b σ r v' v'' x u / lam)) U volume) :
    hjbObjectiveIntegral U σLow σHigh lam b σ r v' v'' x
        (optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x) =
      lam * Real.log (gibbsPartition U lam (hjbPotential σLow σHigh b σ r v' v'' x)) := by
  rw [hjbObjectiveIntegral_def]
  have hopt : optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x =
      gibbsFeedbackDensity U lam (hjbPotential σLow σHigh b σ r v' v'' x) :=
    funext (optimalFeedbackDensity_def U σLow σHigh lam b σ r v' v'' x)
  rw [hopt]; exact integral_gibbsFeedbackDensity_objective hU_pos hlam hexp

/-- `optimalFeedbackDensity` belongs to `𝒫(U)` whenever `volume U ≠ 0` and the Gibbs exponential
of `hjbPotential` is integrable on `U`. -/
theorem isActionDensity_optimalFeedbackDensity {U : Set ℝ} (hU_pos : volume U ≠ 0)
    (σLow σHigh lam : ℝ) (b σ r : ℝ → ℝ → ℝ) (v' v'' x : ℝ)
    (hexp : IntegrableOn
      (fun u ↦ Real.exp (hjbPotential σLow σHigh b σ r v' v'' x u / lam)) U volume) :
    IsActionDensity U (optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x) := by
  rw [funext (optimalFeedbackDensity_def U σLow σHigh lam b σ r v' v'' x)]
  exact isActionDensity_gibbsFeedbackDensity hU_pos hexp

/-- Global HJB maximization bound in single-integral form: for `0 < lam`, every `θ ∈ 𝒫(U)` with
integrable Hamiltonian moment and entropy satisfies
`hjbObjectiveIntegral ... θ ≤ lam * log (gibbsPartition U lam (hjbPotential ... x))`. -/
theorem hjbObjectiveIntegral_le_log_gibbsPartition {U : Set ℝ} (hU_pos : volume U ≠ 0)
    (σLow σHigh : ℝ) {lam : ℝ} (hlam : 0 < lam) {b σ r : ℝ → ℝ → ℝ} (v' v'' x : ℝ)
    (hexp : IntegrableOn
      (fun u ↦ Real.exp (hjbPotential σLow σHigh b σ r v' v'' x u / lam)) U volume)
    {θ : ℝ → ℝ} (hθ : IsActionDensity U θ)
    (hΨθ : IntegrableOn (fun u ↦ hjbPotential σLow σHigh b σ r v' v'' x u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    hjbObjectiveIntegral U σLow σHigh lam b σ r v' v'' x θ ≤
      lam * Real.log (gibbsPartition U lam (hjbPotential σLow σHigh b σ r v' v'' x)) := by
  rw [hjbObjectiveIntegral_def]
  exact integral_objective_le_log_gibbsPartition hU_pos hlam hexp hθ hΨθ hlog

/-- Unique a.e. optimality of `optimalFeedbackDensity` for `hjbObjectiveIntegral`. -/
theorem hjbObjectiveIntegral_eq_log_gibbsPartition_iff {U : Set ℝ} (hU_pos : volume U ≠ 0)
    (σLow σHigh : ℝ) {lam : ℝ} (hlam : 0 < lam) {b σ r : ℝ → ℝ → ℝ} (v' v'' x : ℝ)
    (hexp : IntegrableOn
      (fun u ↦ Real.exp (hjbPotential σLow σHigh b σ r v' v'' x u / lam)) U volume)
    {θ : ℝ → ℝ} (hθ : IsActionDensity U θ)
    (hΨθ : IntegrableOn (fun u ↦ hjbPotential σLow σHigh b σ r v' v'' x u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    hjbObjectiveIntegral U σLow σHigh lam b σ r v' v'' x θ =
        lam * Real.log (gibbsPartition U lam (hjbPotential σLow σHigh b σ r v' v'' x)) ↔
      θ =ᵐ[volume.restrict U] optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x := by
  rw [hjbObjectiveIntegral_def,
    funext (optimalFeedbackDensity_def U σLow σHigh lam b σ r v' v'' x)]
  exact integral_objective_eq_log_gibbsPartition_iff hU_pos hlam hexp hθ hΨθ hlog

/-- Global HJB maximization bound in exploratory-coefficient form with `deriv v x` and
`deriv (deriv v) x`. -/
theorem hjbObjectiveExploratory_le_log_gibbsPartition {U : Set ℝ} (hU_pos : volume U ≠ 0)
    (σLow σHigh : ℝ) {lam : ℝ} (hlam : 0 < lam) {b σ r : ℝ → ℝ → ℝ} (v : ℝ → ℝ) (x : ℝ)
    (hexp : IntegrableOn
      (fun u ↦ Real.exp
        (hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x u / lam)) U volume)
    {θ : ℝ → ℝ} (hθ : IsActionDensity U θ)
    (hr : IntegrableOn (fun u ↦ r x u * θ u) U volume)
    (hσ : IntegrableOn (fun u ↦ (σ x u) ^ 2 * θ u) U volume)
    (hb : IntegrableOn (fun u ↦ b x u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    hjbObjectiveExploratory U σLow σHigh lam b σ r (deriv v x) (deriv (deriv v) x) x θ ≤
      lam * Real.log (gibbsPartition U lam
        (hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x)) := by
  rw [hjbObjectiveExploratory_eq_hjbObjectiveIntegral σLow σHigh lam (deriv v x)
    (deriv (deriv v) x) x hθ hr hσ hb hlog]
  exact hjbObjectiveIntegral_le_log_gibbsPartition hU_pos σLow σHigh hlam (deriv v x)
    (deriv (deriv v) x) x hexp hθ
    (integrableOn_hjbPotential_mul σLow σHigh (deriv v x) (deriv (deriv v) x) x hr hσ hb) hlog

/-- Unique a.e. optimality of `optimalFeedbackDensity` for `hjbObjectiveExploratory` with
`deriv v x` and `deriv (deriv v) x`. -/
theorem hjbObjectiveExploratory_eq_log_gibbsPartition_iff {U : Set ℝ} (hU_pos : volume U ≠ 0)
    (σLow σHigh : ℝ) {lam : ℝ} (hlam : 0 < lam) {b σ r : ℝ → ℝ → ℝ} (v : ℝ → ℝ) (x : ℝ)
    (hexp : IntegrableOn
      (fun u ↦ Real.exp
        (hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x u / lam)) U volume)
    {θ : ℝ → ℝ} (hθ : IsActionDensity U θ)
    (hr : IntegrableOn (fun u ↦ r x u * θ u) U volume)
    (hσ : IntegrableOn (fun u ↦ (σ x u) ^ 2 * θ u) U volume)
    (hb : IntegrableOn (fun u ↦ b x u * θ u) U volume)
    (hlog : IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume) :
    hjbObjectiveExploratory U σLow σHigh lam b σ r (deriv v x) (deriv (deriv v) x) x θ =
        lam * Real.log (gibbsPartition U lam
          (hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x)) ↔
      θ =ᵐ[volume.restrict U]
        optimalFeedbackDensity U σLow σHigh lam b σ r (deriv v x) (deriv (deriv v) x) x := by
  rw [hjbObjectiveExploratory_eq_hjbObjectiveIntegral σLow σHigh lam (deriv v x)
    (deriv (deriv v) x) x hθ hr hσ hb hlog]
  exact hjbObjectiveIntegral_eq_log_gibbsPartition_iff hU_pos σLow σHigh hlam (deriv v x)
    (deriv (deriv v) x) x hexp hθ
    (integrableOn_hjbPotential_mul σLow σHigh (deriv v x) (deriv (deriv v) x) x hr hσ hb) hlog

/-- Exact HJB equation characterization at state `x`: `ρ * v x` equals the maximized HJB objective
over admissible action densities if and only if
`ρ * v x = lam * log (gibbsPartition U lam (hjbPotential ... (deriv v x) (deriv (deriv v) x) x))`.
-/
theorem hjb_equation_iff_eq_log_gibbsPartition {U : Set ℝ} (hU_pos : volume U ≠ 0)
    (σLow σHigh ρ : ℝ) {lam : ℝ} (hlam : 0 < lam) {b σ r : ℝ → ℝ → ℝ} (v : ℝ → ℝ) (x : ℝ)
    (hexp : IntegrableOn
      (fun u ↦ Real.exp
        (hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x u / lam)) U volume)
    (hΨexp : IntegrableOn
      (fun u ↦ hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x u *
        Real.exp (hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x u / lam))
      U volume) :
    IsGreatest
        (hjbObjectiveIntegral U σLow σHigh lam b σ r (deriv v x) (deriv (deriv v) x) x ''
          {θ : ℝ → ℝ | IsActionDensity U θ ∧
            IntegrableOn
              (fun u ↦ hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x u * θ u)
              U volume ∧
            IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume})
        (ρ * v x) ↔
      ρ * v x = lam * Real.log (gibbsPartition U lam
        (hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x)) := by
  let Ψx := hjbPotential σLow σHigh b σ r (deriv v x) (deriv (deriv v) x) x
  let θStar := optimalFeedbackDensity U σLow σHigh lam b σ r (deriv v x) (deriv (deriv v) x) x
  have hθStar_eq : θStar = gibbsFeedbackDensity U lam Ψx :=
    funext (optimalFeedbackDensity_def U σLow σHigh lam b σ r _ _ x)
  have hθStar_mem : θStar ∈ {θ : ℝ → ℝ | IsActionDensity U θ ∧
      IntegrableOn (fun u ↦ Ψx u * θ u) U volume ∧
      IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume} := by
    obtain ⟨h1, h2⟩ := integrableOn_gibbsFeedbackDensity_mul_and_log hU_pos hlam.ne' hexp hΨexp
    rw [Set.mem_ofPred_eq, hθStar_eq]
    exact ⟨isActionDensity_gibbsFeedbackDensity hU_pos hexp, h1, h2⟩
  have hval : hjbObjectiveIntegral U σLow σHigh lam b σ r (deriv v x) (deriv (deriv v) x) x θStar =
      lam * Real.log (gibbsPartition U lam Ψx) :=
    hjbObjectiveIntegral_optimalFeedbackDensity hU_pos σLow σHigh hlam b σ r _ _ x hexp
  have hgreatest : IsGreatest
      (hjbObjectiveIntegral U σLow σHigh lam b σ r (deriv v x) (deriv (deriv v) x) x ''
        {θ : ℝ → ℝ | IsActionDensity U θ ∧
          IntegrableOn (fun u ↦ Ψx u * θ u) U volume ∧
          IntegrableOn (fun u ↦ θ u * Real.log (θ u)) U volume})
      (lam * Real.log (gibbsPartition U lam Ψx)) := by
    refine ⟨⟨θStar, hθStar_mem, hval⟩, ?_⟩
    rintro _ ⟨θ, ⟨hθ, hΨθ, hlog⟩, rfl⟩
    exact hjbObjectiveIntegral_le_log_gibbsPartition hU_pos σLow σHigh hlam _ _ x hexp hθ hΨθ hlog
  exact ⟨fun h ↦ h.unique hgreatest, fun heq ↦ heq ▸ hgreatest⟩

/-! ### 5. Qualitative Knightian regime laws (ambiguity-averse and ambiguity-loving) -/

/-- In a convex value region (`0 < v''`), the ambiguity-averse potential `hjbPotential` depends
only on the lower variance `σLow ^ 2`. -/
theorem hjbPotential_of_pos (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ) (v' : ℝ) {v'' : ℝ}
    (hv'' : 0 < v'') (x u : ℝ) :
    hjbPotential σLow σHigh b σ r v' v'' x u =
      r x u + (1 / 2 : ℝ) * σLow ^ 2 * v'' * (σ x u) ^ 2 + b x u * v' := by
  rw [hjbPotential_def, gLowerGen_of_pos σLow σHigh hv'']; ring
/-- In a concave value region (`v'' < 0`), the ambiguity-averse potential `hjbPotential` depends
only on the upper variance `σHigh ^ 2`. -/
theorem hjbPotential_of_neg (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ) (v' : ℝ) {v'' : ℝ}
    (hv'' : v'' < 0) (x u : ℝ) :
    hjbPotential σLow σHigh b σ r v' v'' x u =
      r x u + (1 / 2 : ℝ) * σHigh ^ 2 * v'' * (σ x u) ^ 2 + b x u * v' := by
  rw [hjbPotential_def, gLowerGen_of_neg σLow σHigh hv'']; ring

/-- When `v'' = 0`, `hjbPotential` reduces to the reward and drift terms `r x u + b x u * v'`,
independent of `[σLow, σHigh]` and `σ`. -/
@[simp, grind =] theorem hjbPotential_zero (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' x u : ℝ) :
    hjbPotential σLow σHigh b σ r v' 0 x u = r x u + b x u * v' := by simp [hjbPotential_def]

/-- In a convex value region (`0 < v''`), `optimalFeedbackDensity` depends only on the lower
variance `σLow ^ 2` (independent of `σHigh`). -/
theorem optimalFeedbackDensity_of_pos (U : Set ℝ) (σLow σHigh lam : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' : ℝ) {v'' : ℝ} (hv'' : 0 < v'') (x u : ℝ) :
    optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam
        (fun w ↦ r x w + (1 / 2 : ℝ) * σLow ^ 2 * v'' * (σ x w) ^ 2 + b x w * v') u := by
  rw [optimalFeedbackDensity_def]; congr 1; ext w
  exact hjbPotential_of_pos σLow σHigh b σ r v' hv'' x w
/-- In a concave value region (`v'' < 0`), `optimalFeedbackDensity` depends only on the upper
variance `σHigh ^ 2` (independent of `σLow`). -/
theorem optimalFeedbackDensity_of_neg (U : Set ℝ) (σLow σHigh lam : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' : ℝ) {v'' : ℝ} (hv'' : v'' < 0) (x u : ℝ) :
    optimalFeedbackDensity U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam
        (fun w ↦ r x w + (1 / 2 : ℝ) * σHigh ^ 2 * v'' * (σ x w) ^ 2 + b x w * v') u := by
  rw [optimalFeedbackDensity_def]; congr 1; ext w
  exact hjbPotential_of_neg σLow σHigh b σ r v' hv'' x w

/-- When `v'' = 0`, `optimalFeedbackDensity` depends only on the reward `r` and drift term
`b * v'`. -/
@[simp, grind =] theorem optimalFeedbackDensity_zero (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' x u : ℝ) :
    optimalFeedbackDensity U σLow σHigh lam b σ r v' 0 x u =
      gibbsFeedbackDensity U lam (fun w ↦ r x w + b x w * v') u := by
  rw [optimalFeedbackDensity_def]; congr 1; ext w
  exact hjbPotential_zero σLow σHigh b σ r v' x w

/-- Ambiguity-loving HJB Hamiltonian potential
`Ψ⁺(x, u) = r(x, u) + σ(x, u)^2 * G(v'') + b(x, u) * v'` governed by the upper generator
`gUpperGen`. -/
noncomputable def hjbPotentialLoving (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' v'' x u : ℝ) : ℝ :=
  r x u + (σ x u) ^ 2 * gUpperGen σLow σHigh v'' + b x u * v'
/-- Definitional unfolding of `hjbPotentialLoving`. -/
theorem hjbPotentialLoving_def (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) :
    hjbPotentialLoving σLow σHigh b σ r v' v'' x u =
      r x u + (σ x u) ^ 2 * gUpperGen σLow σHigh v'' + b x u * v' := by rfl
/-- Pointwise evaluation of `hjbPotentialLoving`. -/
@[grind =] theorem hjbPotentialLoving_apply (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' v'' x u : ℝ) :
    hjbPotentialLoving σLow σHigh b σ r v' v'' x u =
      r x u + (σ x u) ^ 2 * gUpperGen σLow σHigh v'' + b x u * v' := by rfl

/-- When `v'' = 0`, `hjbPotentialLoving` reduces to `r x u + b x u * v'`. -/
@[simp, grind =] theorem hjbPotentialLoving_zero (σLow σHigh : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' x u : ℝ) :
    hjbPotentialLoving σLow σHigh b σ r v' 0 x u = r x u + b x u * v' := by
  simp [hjbPotentialLoving_def]

/-- Optimal ambiguity-loving randomized feedback control governed by `gUpperGen σLow σHigh v''`. -/
noncomputable def optimalFeedbackDensityLoving (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) : ℝ :=
  gibbsFeedbackDensity U lam (hjbPotentialLoving σLow σHigh b σ r v' v'' x) u
/-- Definitional unfolding of `optimalFeedbackDensityLoving`. -/
theorem optimalFeedbackDensityLoving_def (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) :
    optimalFeedbackDensityLoving U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam (hjbPotentialLoving σLow σHigh b σ r v' v'' x) u := by rfl
/-- Pointwise evaluation of `optimalFeedbackDensityLoving`. -/
@[grind =] theorem optimalFeedbackDensityLoving_apply (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' v'' x u : ℝ) :
    optimalFeedbackDensityLoving U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam (hjbPotentialLoving σLow σHigh b σ r v' v'' x) u := by rfl

/-- Under equal volatilities `σLow = σHigh = s`, the ambiguity-averse and ambiguity-loving optimal
feedback controls coincide. -/
theorem optimalFeedbackDensityLoving_same (U : Set ℝ) (s lam : ℝ) (b σ r : ℝ → ℝ → ℝ)
    (v' v'' x u : ℝ) :
    optimalFeedbackDensityLoving U s s lam b σ r v' v'' x u =
      optimalFeedbackDensity U s s lam b σ r v' v'' x u := by
  have hpot : hjbPotentialLoving s s b σ r v' v'' x = hjbPotential s s b σ r v' v'' x := by
    ext w; simp [hjbPotentialLoving_def, hjbPotential_def]
  rw [optimalFeedbackDensityLoving_def, optimalFeedbackDensity_def, hpot]

/-- In a convex value region (`0 < v''`), the ambiguity-loving optimal feedback control depends
only on the upper variance `σHigh ^ 2`. -/
theorem optimalFeedbackDensityLoving_of_pos (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' : ℝ) {v'' : ℝ} (hv'' : 0 < v'') (x u : ℝ) :
    optimalFeedbackDensityLoving U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam
        (fun w ↦ r x w + (1 / 2 : ℝ) * σHigh ^ 2 * v'' * (σ x w) ^ 2 + b x w * v') u := by
  rw [optimalFeedbackDensityLoving_def]; congr 1; ext w
  rw [hjbPotentialLoving_def, gUpperGen_of_pos σLow σHigh hv'']; ring
/-- In a concave value region (`v'' < 0`), the ambiguity-loving control depends on the lower
variance `σLow ^ 2`. -/
theorem optimalFeedbackDensityLoving_of_neg (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' : ℝ) {v'' : ℝ} (hv'' : v'' < 0) (x u : ℝ) :
    optimalFeedbackDensityLoving U σLow σHigh lam b σ r v' v'' x u =
      gibbsFeedbackDensity U lam
        (fun w ↦ r x w + (1 / 2 : ℝ) * σLow ^ 2 * v'' * (σ x w) ^ 2 + b x w * v') u := by
  rw [optimalFeedbackDensityLoving_def]; congr 1; ext w
  rw [hjbPotentialLoving_def, gUpperGen_of_neg σLow σHigh hv'']; ring

/-- When `v'' = 0`, `optimalFeedbackDensityLoving` reduces to the reward and drift terms
`r x w + b x w * v'`. -/
@[simp, grind =] theorem optimalFeedbackDensityLoving_zero (U : Set ℝ) (σLow σHigh lam : ℝ)
    (b σ r : ℝ → ℝ → ℝ) (v' x u : ℝ) :
    optimalFeedbackDensityLoving U σLow σHigh lam b σ r v' 0 x u =
      gibbsFeedbackDensity U lam (fun w ↦ r x w + b x w * v') u := by
  rw [optimalFeedbackDensityLoving_def]; congr 1; ext w
  exact hjbPotentialLoving_zero σLow σHigh b σ r v' x w

end HJBAndGibbsOptimality

/-! ### 6. Quadratic-potential Gaussian Gibbs bridge and Gaussian differential entropy -/

section QuadraticGaussianGibbs

private lemma exp_quadPotential_eq_mul_gaussianPDFReal {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S)
    (μ C₀ : ℝ) {Ψ : ℝ → ℝ} (hΨ : ∀ u, Ψ u = -(1 / 2 : ℝ) * S * (u - μ) ^ 2 + C₀) (u : ℝ) :
    Real.exp (Ψ u / lam) =
      (Real.exp (C₀ / lam) * Real.sqrt (2 * Real.pi * (lam / S))) *
        gaussianPDFReal μ ⟨lam / S, (div_pos hlam hS).le⟩ u := by
  have hv_pos : 0 < 2 * Real.pi * (lam / S) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (div_pos hlam hS)
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (lam / S)) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  simp only [gaussianPDFReal]
  have hexp_arg : Ψ u / lam = C₀ / lam + (-(u - μ) ^ 2 / (2 * (lam / S))) := by
    rw [hΨ u]; field_simp [hlam.ne', hS.ne']; ring
  rw [hexp_arg, Real.exp_add]
  calc Real.exp (C₀ / lam) * Real.exp (-(u - μ) ^ 2 / (2 * (lam / S)))
      = Real.exp (C₀ / lam) *
          (Real.sqrt (2 * Real.pi * (lam / S)) * (Real.sqrt (2 * Real.pi * (lam / S)))⁻¹) *
          Real.exp (-(u - μ) ^ 2 / (2 * (lam / S))) := by
        rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
    _ = (Real.exp (C₀ / lam) * Real.sqrt (2 * Real.pi * (lam / S))) *
          ((Real.sqrt (2 * Real.pi * (lam / S)))⁻¹ *
            Real.exp (-(u - μ) ^ 2 / (2 * (lam / S)))) := by ring

private lemma integrable_and_integral_mul_sub_sq_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hv_pos : 0 < v) :
    Integrable (fun u ↦ gaussianPDFReal μ ⟨v, hv⟩ u * (u - μ) ^ 2) volume ∧
      ∫ u, gaussianPDFReal μ ⟨v, hv⟩ u * (u - μ) ^ 2 = v := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  have hcoe : (vNN : ℝ) = v := rfl
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hint_cent : Integrable (fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi * v))⁻¹ * (x ^ (2 : ℝ) * Real.exp (-(2 * v)⁻¹ * x ^ 2))) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr (mul_pos two_pos hv_pos))
      (by norm_num : (-1 : ℝ) < 2)).const_mul _
  have hint : Integrable (fun u ↦ gaussianPDFReal μ vNN u * (u - μ) ^ 2) volume := by
    refine (hint_cent.comp_sub_right μ).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [Function.comp_apply]; rw [gaussianPDFReal_def, Real.rpow_two, hcoe]
    have hexp : -(2 * v)⁻¹ * (u - μ) ^ 2 = -(u - μ) ^ 2 / (2 * v) := by
      field_simp [hv_pos.ne']
    rw [hexp]; ring
  refine ⟨hint, ?_⟩
  have hmom := integral_sub_pow_two_mul_gaussianReal μ vNN 1
  rw [integral_gaussianReal_eq_integral_smul hv_ne] at hmom
  have hdf : (2 * 1 - 1 : ℕ).doubleFactorial = 1 := rfl
  rw [mul_one, pow_one, hdf, Nat.cast_one, mul_one, hcoe] at hmom
  simpa only [smul_eq_mul] using hmom

/-- Every Gaussian density `gaussianPDFReal μ ⟨v, hv⟩` with strictly positive variance `0 < v`
belongs to the unconstrained action density space `IsActionDensity Set.univ`. -/
theorem isActionDensity_gaussianPDFReal (μ : ℝ) {v : ℝ} {hv : 0 ≤ v} (hv_pos : 0 < v) :
    IsActionDensity Set.univ (gaussianPDFReal μ ⟨v, hv⟩) := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  exact isActionDensity_univ_iff.mpr ⟨ae_of_all _ (gaussianPDFReal_nonneg μ vNN),
    integrable_gaussianPDFReal μ vNN, integral_gaussianPDFReal_eq_one μ hv_ne⟩

/-- Integrability of `u ↦ exp (Ψ u / lam)` on `Set.univ` for any concave quadratic potential
`Ψ u = -(1 / 2) * S * (u - μ) ^ 2 + C₀` with `0 < lam` and `0 < S`. -/
theorem integrableOn_exp_quadPotential {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (μ C₀ : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ∀ u, Ψ u = -(1 / 2 : ℝ) * S * (u - μ) ^ 2 + C₀) :
    IntegrableOn (fun u ↦ Real.exp (Ψ u / lam)) Set.univ volume := by
  let vNN : ℝ≥0 := ⟨lam / S, (div_pos hlam hS).le⟩
  rw [integrableOn_univ]; exact ((integrable_gaussianPDFReal μ vNN).const_mul
    (Real.exp (C₀ / lam) * Real.sqrt (2 * Real.pi * (lam / S)))).congr
    (ae_of_all _ fun u ↦ (exp_quadPotential_eq_mul_gaussianPDFReal hlam hS μ C₀ hΨ u).symm)

/-- Integrability of `u ↦ Ψ u * exp (Ψ u / lam)` on `Set.univ` for any concave quadratic potential
`Ψ u = -(1 / 2) * S * (u - μ) ^ 2 + C₀` with `0 < lam` and `0 < S`. -/
theorem integrableOn_mul_exp_quadPotential {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (μ C₀ : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ∀ u, Ψ u = -(1 / 2 : ℝ) * S * (u - μ) ^ 2 + C₀) :
    IntegrableOn (fun u ↦ Ψ u * Real.exp (Ψ u / lam)) Set.univ volume := by
  rw [integrableOn_univ]
  let Z₀ := Real.exp (C₀ / lam) * Real.sqrt (2 * Real.pi * (lam / S))
  let vNN : ℝ≥0 := ⟨lam / S, (div_pos hlam hS).le⟩
  have hsq : Integrable (fun u ↦ gaussianPDFReal μ vNN u * (u - μ) ^ 2) volume :=
    (integrable_and_integral_mul_sub_sq_gaussianPDFReal μ (div_pos hlam hS).le (div_pos hlam hS)).1
  have hp := integrable_gaussianPDFReal μ vNN
  refine ((hsq.const_mul (-(1 / 2 : ℝ) * S * Z₀)).add (hp.const_mul (C₀ * Z₀))).congr
    (ae_of_all _ fun u ↦ ?_)
  dsimp only [Pi.add_apply, Z₀, vNN]
  rw [exp_quadPotential_eq_mul_gaussianPDFReal hlam hS μ C₀ hΨ u, hΨ u]; ring

/-- Closed-form Gibbs partition function `exp (C₀ / lam) * √(2 * π * (lam / S))` on `Set.univ` for
any concave quadratic potential `Ψ u = -(1 / 2) * S * (u - μ) ^ 2 + C₀` (`0 < lam`, `0 < S`). -/
theorem gibbsPartition_quadPotential {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (μ C₀ : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ∀ u, Ψ u = -(1 / 2 : ℝ) * S * (u - μ) ^ 2 + C₀) :
    gibbsPartition Set.univ lam Ψ =
      Real.exp (C₀ / lam) * Real.sqrt (2 * Real.pi * (lam / S)) := by
  let vNN : ℝ≥0 := ⟨lam / S, (div_pos hlam hS).le⟩
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp (div_pos hlam hS).ne'
  rw [gibbsPartition_univ,
    show (fun u ↦ Real.exp (Ψ u / lam)) = fun u ↦
      (Real.exp (C₀ / lam) * Real.sqrt (2 * Real.pi * (lam / S))) * gaussianPDFReal μ vNN u from
      funext (exp_quadPotential_eq_mul_gaussianPDFReal hlam hS μ C₀ hΨ),
    integral_const_mul, integral_gaussianPDFReal_eq_one μ hv_ne, mul_one]

/-- Exact identification of `gibbsFeedbackDensity Set.univ lam Ψ` on a concave quadratic potential
`Ψ u = -(1 / 2) * S * (u - μ) ^ 2 + C₀` (`0 < lam`, `0 < S`) with `gaussianPDFReal μ ⟨lam / S, _⟩`.
-/
theorem gibbsFeedbackDensity_quadPotential {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (μ C₀ : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ∀ u, Ψ u = -(1 / 2 : ℝ) * S * (u - μ) ^ 2 + C₀) (u : ℝ) :
    gibbsFeedbackDensity Set.univ lam Ψ u =
      gaussianPDFReal μ ⟨lam / S, (div_pos hlam hS).le⟩ u := by
  have hv_pos : 0 < 2 * Real.pi * (lam / S) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (div_pos hlam hS)
  have hZ_ne : Real.exp (C₀ / lam) * Real.sqrt (2 * Real.pi * (lam / S)) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hv_pos).ne'
  rw [gibbsFeedbackDensity_def, gibbsPartition_quadPotential hlam hS μ C₀ hΨ,
    exp_quadPotential_eq_mul_gaussianPDFReal hlam hS μ C₀ hΨ u, mul_div_cancel_left₀ _ hZ_ne]

/-- Closed-form softmax log-partition value `C₀ + (lam / 2) * (log (2 * π * e * lam / S) - 1)` for
a concave quadratic potential `Ψ u = -(1 / 2) * S * (u - μ) ^ 2 + C₀` (`0 < lam`, `0 < S`). -/
theorem mul_log_gibbsPartition_quadPotential {lam S : ℝ} (hlam : 0 < lam) (hS : 0 < S) (μ C₀ : ℝ)
    {Ψ : ℝ → ℝ} (hΨ : ∀ u, Ψ u = -(1 / 2 : ℝ) * S * (u - μ) ^ 2 + C₀) :
    lam * Real.log (gibbsPartition Set.univ lam Ψ) =
      C₀ + (lam / 2) * (Real.log (2 * Real.pi * Real.exp 1 * lam / S) - 1) := by
  have hv_pos : 0 < 2 * Real.pi * (lam / S) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (div_pos hlam hS)
  have harg : 2 * Real.pi * Real.exp 1 * lam / S = Real.exp 1 * (2 * Real.pi * (lam / S)) := by
    ring
  rw [gibbsPartition_quadPotential hlam hS μ C₀ hΨ,
    Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hv_pos).ne', Real.log_exp,
    Real.log_sqrt hv_pos.le, harg, Real.log_mul (Real.exp_pos 1).ne' hv_pos.ne', Real.log_exp]
  field_simp [hlam.ne']; ring

private lemma mul_log_gaussianPDFReal_eq (μ : ℝ) {v : ℝ} (hv : 0 ≤ v) (hv_pos : 0 < v) (u : ℝ) :
    gaussianPDFReal μ ⟨v, hv⟩ u * Real.log (gaussianPDFReal μ ⟨v, hv⟩ u) =
      (-(1 / 2 : ℝ) * Real.log (2 * Real.pi * v)) * gaussianPDFReal μ ⟨v, hv⟩ u -
        (2 * v)⁻¹ * (gaussianPDFReal μ ⟨v, hv⟩ u * (u - μ) ^ 2) := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  have hcoe : (vNN : ℝ) = v := rfl
  have hv2_pos : 0 < 2 * Real.pi * v := mul_pos (mul_pos two_pos Real.pi_pos) hv_pos
  have hsqrt_ne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr hv2_pos).ne'
  have hlog : Real.log (gaussianPDFReal μ vNN u) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * v) - (2 * v)⁻¹ * (u - μ) ^ 2 := by
    rw [gaussianPDFReal_def]
    dsimp only
    rw [hcoe, Real.log_mul (inv_ne_zero hsqrt_ne) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt hv2_pos.le, Real.log_exp]
    field_simp [hv_pos.ne']; ring
  change gaussianPDFReal μ vNN u * Real.log (gaussianPDFReal μ vNN u) = _
  rw [hlog]; ring

/-- Integrability of `u ↦ gaussianPDFReal μ ⟨v, hv⟩ u * log (gaussianPDFReal μ ⟨v, hv⟩ u)` on
`Set.univ` whenever `0 < v`. -/
theorem integrableOn_mul_log_gaussianPDFReal (μ : ℝ) {v : ℝ} {hv : 0 ≤ v} (hv_pos : 0 < v) :
    IntegrableOn
      (fun u ↦ gaussianPDFReal μ ⟨v, hv⟩ u * Real.log (gaussianPDFReal μ ⟨v, hv⟩ u))
      Set.univ volume := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  rw [integrableOn_univ, funext (mul_log_gaussianPDFReal_eq μ hv hv_pos)]
  exact ((integrable_gaussianPDFReal μ vNN).const_mul _).sub
    ((integrable_and_integral_mul_sub_sq_gaussianPDFReal μ hv hv_pos).1.const_mul _)

/-- Exact negative-entropy integral `∫ u, θ(u) * log θ(u) = -(1 / 2) * log (2 * π * e * v)` for
`θ = gaussianPDFReal μ ⟨v, hv⟩` (`0 < v`). -/
theorem integral_mul_log_gaussianPDFReal (μ : ℝ) {v : ℝ} {hv : 0 ≤ v} (hv_pos : 0 < v) :
    ∫ u, gaussianPDFReal μ ⟨v, hv⟩ u * Real.log (gaussianPDFReal μ ⟨v, hv⟩ u) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  let vNN : ℝ≥0 := ⟨v, hv⟩
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hv2_pos : 0 < 2 * Real.pi * v := mul_pos (mul_pos two_pos Real.pi_pos) hv_pos
  have hmom := integrable_and_integral_mul_sub_sq_gaussianPDFReal μ hv hv_pos
  rw [funext (mul_log_gaussianPDFReal_eq μ hv hv_pos),
    integral_sub ((integrable_gaussianPDFReal μ vNN).const_mul _) (hmom.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one μ hv_ne, hmom.2,
    show 2 * Real.pi * Real.exp 1 * v = Real.exp 1 * (2 * Real.pi * v) by ring,
    Real.log_mul (Real.exp_pos 1).ne' hv2_pos.ne', Real.log_exp]
  field_simp [hv_pos.ne']; ring

/-- Shannon differential entropy `actionEntropy Set.univ (gaussianPDFReal μ ⟨v, hv⟩) =
(1 / 2) * log (2 * π * e * v)` of a 1D Gaussian action policy with strictly positive variance `v`.
-/
theorem actionEntropy_gaussianPDFReal (μ : ℝ) {v : ℝ} {hv : 0 ≤ v} (hv_pos : 0 < v) :
    actionEntropy Set.univ (gaussianPDFReal μ ⟨v, hv⟩) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  rw [actionEntropy_eq_neg_integral, Measure.restrict_univ,
    integral_mul_log_gaussianPDFReal μ hv_pos]
  ring

/-- Concrete intended-domain non-vacuity check on the unconstrained action space `U = Set.univ`
with Gaussian quadratic potential `Ψ(u) = -u ^ 2` and `lam = 1`: all hypotheses of the Gibbs HJB
optimality theorem hold simultaneously, `gibbsPartition Set.univ 1 (fun u ↦ -u ^ 2) = √π`, and
`gibbsFeedbackDensity` is a valid action density achieving the global maximum `(1 / 2) * log π`. -/
theorem exists_gaussian_gibbsFeedbackDensity_univ_witness :
    let Ψ : ℝ → ℝ := fun u ↦ -u ^ 2
    (volume (Set.univ : Set ℝ) ≠ 0) ∧
      IntegrableOn (fun u ↦ Real.exp (Ψ u / 1)) Set.univ volume ∧
      IntegrableOn (fun u ↦ Ψ u * Real.exp (Ψ u / 1)) Set.univ volume ∧
      gibbsPartition Set.univ 1 Ψ = √Real.pi ∧
      IsActionDensity Set.univ (gibbsFeedbackDensity Set.univ 1 Ψ) ∧
      ∫ u in Set.univ,
        (Ψ u - 1 * Real.log (gibbsFeedbackDensity Set.univ 1 Ψ u)) *
          gibbsFeedbackDensity Set.univ 1 Ψ u = Real.log (√Real.pi) := by
  intro Ψ
  have hvol : volume (Set.univ : Set ℝ) ≠ 0 := by simp
  have hΨ : ∀ u, Ψ u = -(1 / 2 : ℝ) * 2 * (u - 0) ^ 2 + 0 := fun u ↦ by dsimp only [Ψ]; ring
  have hexp := integrableOn_exp_quadPotential one_pos two_pos 0 0 hΨ
  have hpart : gibbsPartition Set.univ 1 Ψ = √Real.pi := by
    rw [gibbsPartition_quadPotential one_pos two_pos 0 0 hΨ, zero_div, Real.exp_zero, one_mul]
    congr 1; ring
  exact ⟨hvol, hexp, integrableOn_mul_exp_quadPotential one_pos two_pos 0 0 hΨ, hpart,
    isActionDensity_gibbsFeedbackDensity hvol hexp, by
      rw [integral_gibbsFeedbackDensity_objective hvol one_pos hexp, one_mul, hpart]⟩

end QuadraticGaussianGibbs

end Papers.arxiv_2506_13207
