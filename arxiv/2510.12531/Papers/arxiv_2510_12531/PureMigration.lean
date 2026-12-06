module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2510_12531.DeathMigration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Marginal

/-!
# Pure Migration Process and Death-Migration Particle Witness (Section 3.1)

Formalizes Remark 3.4 (`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 722–769)
and constructs a concrete particle-process witness for the homogeneous death-migration process:
- **Remark 3.4 (Pure migration)**: `(3.32)`–`(3.38)` (`pureMigB₁_eq_one_sub`,
  `pureMigB₂_eq_one_sub`), binomial convolution decomposition, stationary binomial limit,
  marginal Kolmogorov forward ODE `(3.37)`, and marginal PGF PDE `(3.38)`;
- **Non-vacuity witness**: explicit product-measure coupling of independent particles with
  right-continuous nonincreasing total population
  (`exists_isBirthDeathMigrationProcess_deathMigration`).

## Formalization Notes

- Equation `(3.32)` (line 725, `arXiv:2510.12531v1`): prints $\bar{B}_2(t) = 1 - \bar{A}_1(t)$
  instead of $\bar{B}_1(t) = 1 - \bar{A}_1(t)$ (`pureMigB₁_eq_one_sub`).
- Equation `(3.37)` (line 759, `arXiv:2510.12531v1`): prints $+\eta_2(n_1 + n_2 - k) p_{k-1}(t)$
  instead of $+\eta_2(n_1 + n_2 - (k - 1)) p_{k-1}(t)$ (`hasDerivWithinAt_pureMig_fst_prob`).
- Equation `(3.38)` (line 766, `arXiv:2510.12531v1`): prints $-\eta_2(n_1 + n_2)(u - 1)\bar G$ and
  $+u(\eta_1 + \eta_2)$; the true coefficients are $+\eta_2(n_1 + n_2)(u - 1)\bar G$ and
  $+u(\eta_1 - \eta_2)$ (`hasDerivWithinAt_pureMig_fst_pgf`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Remark 3.4: Pure Migration Process `(3.32)`–`(3.38)` -/

section Remark3_4

/-- Pure-migration weight
$\bar{A}_1(t) = \frac{\eta_2 + \eta_1 e^{-(\eta_1 + \eta_2)t}}{\eta_1 + \eta_2}$ from `(3.32)`
(with value `1` when $\eta_1 + \eta_2 = 0$). -/
def pureMigA₁ (eta₁ eta₂ t : ℝ) : ℝ :=
  if eta₁ + eta₂ = 0 then 1 else (eta₂ + eta₁ * Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂)

/-- Pure-migration weight $\bar{B}_1(t) = 1 - \bar{A}_1(t)$ from `(3.32)` (repairing line 725). -/
def pureMigB₁ (eta₁ eta₂ t : ℝ) : ℝ :=
  if eta₁ + eta₂ = 0 then 0 else eta₁ * (1 - Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂)

/-- Pure-migration weight
$\bar{A}_2(t) = \eta_2 \frac{1 - e^{-(\eta_1 + \eta_2)t}}{\eta_1 + \eta_2}$ from `(3.32)`. -/
def pureMigA₂ (eta₁ eta₂ t : ℝ) : ℝ := pureMigB₁ eta₂ eta₁ t

/-- Pure-migration weight $\bar{B}_2(t) = 1 - \bar{A}_2(t)$ from `(3.32)`. -/
def pureMigB₂ (eta₁ eta₂ t : ℝ) : ℝ := pureMigA₁ eta₂ eta₁ t

private lemma pureMigA₁_def (eta₁ eta₂ t : ℝ) :
    pureMigA₁ eta₁ eta₂ t = if eta₁ + eta₂ = 0 then 1
      else (eta₂ + eta₁ * Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂) := by rfl
private lemma pureMigB₁_def (eta₁ eta₂ t : ℝ) :
    pureMigB₁ eta₁ eta₂ t = if eta₁ + eta₂ = 0 then 0
      else eta₁ * (1 - Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂) := by rfl
private lemma pureMigA₂_def (eta₁ eta₂ t : ℝ) :
    pureMigA₂ eta₁ eta₂ t = pureMigB₁ eta₂ eta₁ t := by rfl
private lemma pureMigB₂_def (eta₁ eta₂ t : ℝ) :
    pureMigB₂ eta₁ eta₂ t = pureMigA₁ eta₂ eta₁ t := by rfl

private lemma dmR_zero_death_eq {eta₁ eta₂ : ℝ} (hsum : 0 ≤ eta₁ + eta₂) :
    dmR 0 0 eta₁ eta₂ = eta₁ + eta₂ := by
  rw [dmR_def, dmM_def]
  rw [show (0 - 0 + eta₁ - eta₂) ^ 2 + 4 * eta₁ * eta₂ = (eta₁ + eta₂) ^ 2 by ring,
    Real.sqrt_sq hsum]

private lemma pureMig_exp_ids (s t : ℝ) :
    Real.exp (-s * t / 2) * Real.exp (s * t / 2) = 1 ∧
      Real.exp (-s * t / 2) * Real.exp (-s * t / 2) = Real.exp (-s * t) :=
  ⟨by rw [← Real.exp_add]; convert Real.exp_zero using 2; ring,
   by rw [← Real.exp_add]; congr 1; ring⟩

private lemma dmA₁_zero_death {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    dmA₁ 0 0 eta₁ eta₂ t = pureMigA₁ eta₁ eta₂ t := by
  rw [dmA₁_def, pureMigA₁_def, dmL_def, dmM_def, dmR_zero_death_eq (add_nonneg he₁ he₂)]
  dsimp only; split_ifs with h0
  · have ha : eta₁ = 0 := by linarith
    have hb : eta₂ = 0 := by linarith
    simp [ha, hb]
  · obtain ⟨h1, h2⟩ := pureMig_exp_ids (eta₁ + eta₂) t
    rw [show -(0 + 0 + eta₁ + eta₂) * t / 2 = -(eta₁ + eta₂) * t / 2 by ring]
    calc Real.exp (-(eta₁ + eta₂) * t / 2) / (2 * (eta₁ + eta₂)) *
            ((eta₁ + eta₂ - (0 - 0 + eta₁ - eta₂)) * Real.exp ((eta₁ + eta₂) * t / 2) +
              (eta₁ + eta₂ + (0 - 0 + eta₁ - eta₂)) * Real.exp (-(eta₁ + eta₂) * t / 2))
        = (2 * eta₂ * (Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp ((eta₁ + eta₂) * t / 2)) +
            2 * eta₁ * (Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp (-(eta₁ + eta₂) * t / 2))) /
            (2 * (eta₁ + eta₂)) := by ring
      _ = (eta₂ + eta₁ * Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂) := by
          rw [h1, h2]; field_simp [h0]

private lemma dmB₁_zero_death {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    dmB₁ 0 0 eta₁ eta₂ t = pureMigB₁ eta₁ eta₂ t := by
  rw [dmB₁_def, pureMigB₁_def, dmL_def, dmR_zero_death_eq (add_nonneg he₁ he₂)]
  dsimp only; split_ifs with h0
  · have ha : eta₁ = 0 := by linarith
    simp [ha]
  · obtain ⟨h1, h2⟩ := pureMig_exp_ids (eta₁ + eta₂) t
    rw [show -(0 + 0 + eta₁ + eta₂) * t / 2 = -(eta₁ + eta₂) * t / 2 by ring]
    calc Real.exp (-(eta₁ + eta₂) * t / 2) / (eta₁ + eta₂) * eta₁ *
            (Real.exp ((eta₁ + eta₂) * t / 2) - Real.exp (-(eta₁ + eta₂) * t / 2))
        = eta₁ * (Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp ((eta₁ + eta₂) * t / 2) -
            Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp (-(eta₁ + eta₂) * t / 2)) /
            (eta₁ + eta₂) := by ring
      _ = eta₁ * (1 - Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂) := by rw [h1, h2]

private lemma dmA₂_zero_death {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    dmA₂ 0 0 eta₁ eta₂ t = pureMigA₂ eta₁ eta₂ t := by
  rw [pureMigA₂_def, pureMigB₁_def]
  by_cases hsum : eta₁ + eta₂ = 0
  · have h1 : eta₁ = 0 := by linarith
    have h2 : eta₂ = 0 := by linarith
    subst h1; subst h2; simp only [add_zero, ↓reduceIte]
    have hd : ∀ τ, HasDerivAt (dmA₂ 0 0 0 0) 0 τ := fun τ ↦ by
      simpa using hasDerivAt_dmA₂ (mu₁ := 0) (mu₂ := 0) le_rfl le_rfl τ
    simpa [dmA₂_zero] using is_const_of_deriv_eq_zero
      (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0
  · have hR_eq : dmR 0 0 eta₁ eta₂ = eta₁ + eta₂ := dmR_zero_death_eq (add_nonneg he₁ he₂)
    have hR_pos : 0 < dmR 0 0 eta₁ eta₂ :=
      hR_eq ▸ lt_of_le_of_ne (add_nonneg he₁ he₂) (Ne.symm hsum)
    obtain ⟨h1, h2⟩ := pureMig_exp_ids (eta₁ + eta₂) t
    simp only [show eta₂ + eta₁ ≠ 0 by linarith, ↓reduceIte]
    rw [dmA₂_of_pos hR_pos t, hR_eq, dmL_def, add_comm eta₂ eta₁,
      show -(0 + 0 + eta₁ + eta₂) * t / 2 = -(eta₁ + eta₂) * t / 2 by ring]
    calc Real.exp (-(eta₁ + eta₂) * t / 2) / (eta₁ + eta₂) * eta₂ *
            (Real.exp ((eta₁ + eta₂) * t / 2) - Real.exp (-(eta₁ + eta₂) * t / 2))
        = eta₂ * (Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp ((eta₁ + eta₂) * t / 2) -
            Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp (-(eta₁ + eta₂) * t / 2)) /
            (eta₁ + eta₂) := by ring
      _ = eta₂ * (1 - Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂) := by rw [h1, h2]

private lemma dmB₂_zero_death {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (t : ℝ) :
    dmB₂ 0 0 eta₁ eta₂ t = pureMigB₂ eta₁ eta₂ t := by
  rw [pureMigB₂_def, pureMigA₁_def]
  by_cases hsum : eta₁ + eta₂ = 0
  · have h1 : eta₁ = 0 := by linarith
    have h2 : eta₂ = 0 := by linarith
    subst h1; subst h2; simp only [add_zero, ↓reduceIte]
    have hd : ∀ τ, HasDerivAt (dmB₂ 0 0 0 0) 0 τ := fun τ ↦ by
      simpa using hasDerivAt_dmB₂ (mu₁ := 0) (mu₂ := 0) le_rfl le_rfl τ
    simpa [dmB₂_zero] using is_const_of_deriv_eq_zero
      (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0
  · have hR_eq : dmR 0 0 eta₁ eta₂ = eta₁ + eta₂ := dmR_zero_death_eq (add_nonneg he₁ he₂)
    have hR_pos : 0 < dmR 0 0 eta₁ eta₂ :=
      hR_eq ▸ lt_of_le_of_ne (add_nonneg he₁ he₂) (Ne.symm hsum)
    obtain ⟨h1, h2⟩ := pureMig_exp_ids (eta₁ + eta₂) t
    simp only [show eta₂ + eta₁ ≠ 0 by linarith, ↓reduceIte]
    rw [dmB₂_of_pos hR_pos t, hR_eq, dmL_def, dmM_def, add_comm eta₂ eta₁,
      show -(0 + 0 + eta₁ + eta₂) * t / 2 = -(eta₁ + eta₂) * t / 2 by ring]
    calc Real.exp (-(eta₁ + eta₂) * t / 2) / (2 * (eta₁ + eta₂)) *
            ((eta₁ + eta₂ + (0 - 0 + eta₁ - eta₂)) * Real.exp ((eta₁ + eta₂) * t / 2) +
              (eta₁ + eta₂ - (0 - 0 + eta₁ - eta₂)) * Real.exp (-(eta₁ + eta₂) * t / 2))
        = (2 * eta₁ * (Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp ((eta₁ + eta₂) * t / 2)) +
            2 * eta₂ * (Real.exp (-(eta₁ + eta₂) * t / 2) * Real.exp (-(eta₁ + eta₂) * t / 2))) /
            (2 * (eta₁ + eta₂)) := by ring
      _ = (eta₁ + eta₂ * Real.exp (-(eta₁ + eta₂) * t)) / (eta₁ + eta₂) := by
          rw [h1, h2]; field_simp [hsum]

/-- Pure-migration identity $\bar{B}_1(t) = 1 - \bar{A}_1(t)$ (repairing line 725). -/
lemma pureMigB₁_eq_one_sub (eta₁ eta₂ t : ℝ) :
    pureMigB₁ eta₁ eta₂ t = 1 - pureMigA₁ eta₁ eta₂ t := by
  rw [pureMigB₁_def, pureMigA₁_def]; split_ifs with h0
  · norm_num
  · field_simp [h0]; ring

/-- Pure-migration identity $\bar{B}_2(t) = 1 - \bar{A}_2(t)$ from `(3.32)`. -/
lemma pureMigB₂_eq_one_sub (eta₁ eta₂ t : ℝ) :
    pureMigB₂ eta₁ eta₂ t = 1 - pureMigA₂ eta₁ eta₂ t := by
  rw [pureMigB₂_def, pureMigA₂_def, pureMigB₁_eq_one_sub eta₂ eta₁ t]; ring

private lemma pureMigA₁_nonneg {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    0 ≤ pureMigA₁ eta₁ eta₂ t := by
  rw [← dmA₁_zero_death he₁ he₂ t]; exact dmA₁_nonneg he₁ he₂

private lemma pureMigA₁_le_one {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    pureMigA₁ eta₁ eta₂ t ≤ 1 := by
  have hB : 0 ≤ pureMigB₁ eta₁ eta₂ t := by
    rw [← dmB₁_zero_death he₁ he₂ t]; exact dmB₁_nonneg he₁ ht
  linarith [pureMigB₁_eq_one_sub eta₁ eta₂ t]

private lemma pureMigA₂_nonneg {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    0 ≤ pureMigA₂ eta₁ eta₂ t := by
  rw [← dmA₂_zero_death he₁ he₂ t]; exact dmA₂_nonneg he₂ ht

private lemma pureMigA₂_le_one {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    pureMigA₂ eta₁ eta₂ t ≤ 1 := by
  have hB : 0 ≤ pureMigB₂ eta₁ eta₂ t := by
    rw [← dmB₂_zero_death he₁ he₂ t]; exact dmB₂_nonneg he₁ he₂
  linarith [pureMigB₂_eq_one_sub eta₁ eta₂ t]

/-- Binomial parameter $\bar{A}_1(t) \in [0, 1]$ for `(3.33)` and pure-migration law. -/
def pureMigProb₁ {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) : unitInterval :=
  ⟨pureMigA₁ eta₁ eta₂ t, pureMigA₁_nonneg he₁ he₂, pureMigA₁_le_one he₁ he₂ ht⟩

/-- Binomial parameter $\bar{A}_2(t) \in [0, 1]$ for `(3.33)` and pure-migration law. -/
def pureMigProb₂ {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) : unitInterval :=
  ⟨pureMigA₂ eta₁ eta₂ t, pureMigA₂_nonneg he₁ he₂ ht, pureMigA₂_le_one he₁ he₂⟩

/-- Stationary binomial probability $\frac{\eta_2}{\eta_1 + \eta_2} \in [0, 1]$ for Remark 3.4. -/
def pureMigLimitProb {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (hsum : 0 < eta₁ + eta₂) :
    unitInterval :=
  ⟨eta₂ / (eta₁ + eta₂), div_nonneg he₂ hsum.le, (div_le_one hsum).mpr (by linarith)⟩

@[simp] lemma coe_pureMigProb₁ {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    (pureMigProb₁ he₁ he₂ ht : ℝ) = pureMigA₁ eta₁ eta₂ t := by rfl
@[simp] lemma coe_pureMigProb₂ {eta₁ eta₂ t : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (ht : 0 ≤ t) :
    (pureMigProb₂ he₁ he₂ ht : ℝ) = pureMigA₂ eta₁ eta₂ t := by rfl
@[simp] lemma coe_pureMigLimitProb {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂)
    (hsum : 0 < eta₁ + eta₂) :
    (pureMigLimitProb he₁ he₂ hsum : ℝ) = eta₂ / (eta₁ + eta₂) := by rfl

/-- **Pure-migration generating function `(3.33)`**: for $t \ge 0$ and all $u \in \mathbb{R}$,
$\mathbb{E}[u^{N_1(t)}] = G(t, u, 1) =
(1 - (1 - u)\bar{A}_1(t))^{n_1}(1 - (1 - u)\bar{A}_2(t))^{n_2}$,
and for $u \ne 0$,
$u^{n_1 + n_2} G(t, 1, u^{-1}) = \mathbb{E}[u^{n_1 + n_2 - N_2(t)}] = \mathbb{E}[u^{N_1(t)}]$. -/
theorem IsBirthDeathMigrationProcess.pureMig_bdmPGF_eval
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ((∫ ω, u ^ N₁ t ω ∂P) = bdmPGF P N₁ N₂ t u 1 ∧
      bdmPGF P N₁ N₂ t u 1 =
        (1 - (1 - u) * pureMigA₁ eta₁ eta₂ t) ^ n₁ *
          (1 - (1 - u) * pureMigA₂ eta₁ eta₂ t) ^ n₂) ∧
    (u ≠ 0 →
      u ^ (n₁ + n₂) * bdmPGF P N₁ N₂ t 1 u⁻¹ = ∫ ω, u ^ (n₁ + n₂ - N₂ t ω) ∂P ∧
        (∫ ω, u ^ (n₁ + n₂ - N₂ t ω) ∂P) = ∫ ω, u ^ N₁ t ω ∂P) := by
  have := hP.isProbabilityMeasure
  have heq := hP.ae_add_eq_of_zero_birth_death ht
  have hG1 : bdmPGF P N₁ N₂ t u 1 =
      (1 - (1 - u) * pureMigA₁ eta₁ eta₂ t) ^ n₁ *
        (1 - (1 - u) * pureMigA₂ eta₁ eta₂ t) ^ n₂ := by
    rw [hP.bdmPGF_deathMigration le_rfl le_rfl he₁ he₂ ht u 1,
      dmA₁_zero_death he₁ he₂ t, dmA₂_zero_death he₁ he₂ t]
    simp [sub_self, sub_zero, mul_comm]
  refine ⟨⟨by rw [bdmPGF_def]; simp, hG1⟩, fun hu ↦ ?_⟩
  have hae1 : (fun ω ↦ u ^ (n₁ + n₂) * ((1 : ℝ) ^ N₁ t ω * u⁻¹ ^ N₂ t ω)) =ᵐ[P]
      fun ω ↦ u ^ (n₁ + n₂ - N₂ t ω) := by
    filter_upwards [heq] with ω hω
    have hle : N₂ t ω ≤ n₁ + n₂ := by omega
    simp only [one_pow, one_mul, inv_pow]
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one, Nat.sub_add_cancel hle]
  have hae2 : (fun ω ↦ u ^ (n₁ + n₂ - N₂ t ω)) =ᵐ[P] fun ω ↦ u ^ N₁ t ω := by
    filter_upwards [heq] with ω hω; rw [show n₁ + n₂ - N₂ t ω = N₁ t ω by omega]
  rw [bdmPGF_def, ← integral_const_mul]
  exact ⟨integral_congr_ae hae1, integral_congr_ae hae2⟩

/-- **Pure-migration binomial decomposition (Remark 3.4)**:
$N_1(t) \sim \mathrm{Bin}(n_1, \bar{A}_1(t)) * \mathrm{Bin}(n_2, \bar{A}_2(t))$ for $t \ge 0$. -/
theorem IsBirthDeathMigrationProcess.hasLaw_pureMig_fst
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (N₁ t)
      (Bin(n₁, pureMigProb₁ he₁ he₂ ht) ∗ Bin(n₂, pureMigProb₂ he₁ he₂ ht)) P := by
  let s₁ := dmSimplex₁ le_rfl le_rfl he₁ he₂ ht
  let s₂ := dmSimplex₂ le_rfl le_rfl he₁ he₂ ht
  let μ₁ := TauCeti.Probability.multinomialMeasure n₁ s₁
  let μ₂ := TauCeti.Probability.multinomialMeasure n₂ s₂
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁ s₁
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ s₂
  have hp1 : s₁.multinomialCellProbability 0 = pureMigProb₁ he₁ he₂ ht := by
    ext; simp [s₁, dmA₁_zero_death he₁ he₂ t]
  have hp2 : s₂.multinomialCellProbability 0 = pureMigProb₂ he₁ he₂ ht := by
    ext; simp [s₂, dmA₂_zero_death he₁ he₂ t]
  have hL01 : HasLaw (fun k : Fin 3 → ℕ ↦ k 0) Bin(n₁, s₁.multinomialCellProbability 0) μ₁ :=
    ⟨(measurable_pi_apply 0).aemeasurable, TauCeti.Probability.map_eval_multinomialMeasure n₁ s₁ 0⟩
  have hL02 : HasLaw (fun k : Fin 3 → ℕ ↦ k 0) Bin(n₂, s₂.multinomialCellProbability 0) μ₂ :=
    ⟨(measurable_pi_apply 0).aemeasurable, TauCeti.Probability.map_eval_multinomialMeasure n₂ s₂ 0⟩
  have hL1 : HasLaw (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ p.1 0)
      Bin(n₁, pureMigProb₁ he₁ he₂ ht) (μ₁.prod μ₂) :=
    (hp1 ▸ hL01).fun_comp (measurePreserving_fst (μ := μ₁) (ν := μ₂)).hasLaw
  have hL2 : HasLaw (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ p.2 0)
      Bin(n₂, pureMigProb₂ he₁ he₂ ht) (μ₁.prod μ₂) :=
    (hp2 ▸ hL02).fun_comp (measurePreserving_snd (μ := μ₁) (ν := μ₂)).hasLaw
  have hind : IndepFun (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ p.1 0)
      (fun p ↦ p.2 0) (μ₁.prod μ₂) :=
    indepFun_prod₀ (X := fun k : Fin 3 → ℕ ↦ k 0) (Y := fun k : Fin 3 → ℕ ↦ k 0)
      (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 0).aemeasurable
  have hsum : HasLaw (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ p.1 0 + p.2 0)
      (Bin(n₁, pureMigProb₁ he₁ he₂ ht) ∗ Bin(n₂, pureMigProb₂ he₁ he₂ ht)) (μ₁.prod μ₂) :=
    hind.hasLaw_add hL1 hL2
  exact ((hP.identDistrib_deathMigration_multinomial le_rfl le_rfl he₁ he₂ ht).symm.comp
    measurable_fst).hasLaw hsum

/-- **Stationary binomial limit (Remark 3.4)**: when $\eta_1 + \eta_2 > 0$,
$P\{N_1(t) = k\} \to \mathrm{Bin}\!\left(n_1 + n_2, \frac{\eta_2}{\eta_1 + \eta_2}\right)\{k\}$
as $t \to \infty$ for every $k \in \mathbb{N}$. -/
theorem IsBirthDeathMigrationProcess.tendsto_pureMig_fst_prob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (hsum : 0 < eta₁ + eta₂) (k : ℕ) :
    Tendsto (fun t ↦ P.real {ω | N₁ t ω = k}) atTop
      (𝓝 (Bin(n₁ + n₂, pureMigLimitProb he₁ he₂ hsum).real {k})) := by
  let pLim := pureMigLimitProb he₁ he₂ hsum
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-((eta₁ + eta₂) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hsum))
  have hA1 : Tendsto (pureMigA₁ eta₁ eta₂) atTop (𝓝 (pLim : ℝ)) := by
    have h1 : Tendsto (fun t ↦ (eta₂ + eta₁ * Real.exp (-((eta₁ + eta₂) * t))) / (eta₁ + eta₂))
        atTop (𝓝 ((eta₂ + eta₁ * 0) / (eta₁ + eta₂))) :=
      ((tendsto_const_nhds.add (hexp0.const_mul eta₁)).div_const _)
    simpa [pureMigA₁_def, hsum.ne', pLim, mul_zero, add_zero] using h1.congr fun t ↦ by
      rw [pureMigA₁_def]; simp only [hsum.ne', ↓reduceIte]
      rw [show -(eta₁ + eta₂) * t = -((eta₁ + eta₂) * t) by ring]
  have hA2 : Tendsto (pureMigA₂ eta₁ eta₂) atTop (𝓝 (pLim : ℝ)) := by
    have h2 : Tendsto (fun t ↦ eta₂ * (1 - Real.exp (-((eta₁ + eta₂) * t))) / (eta₁ + eta₂))
        atTop (𝓝 (eta₂ * (1 - 0) / (eta₁ + eta₂))) :=
      (((tendsto_const_nhds.sub hexp0).const_mul eta₂).div_const _)
    simpa [pLim] using h2.congr fun t ↦ by
      have hne : eta₂ + eta₁ ≠ 0 := by linarith
      rw [pureMigA₂_def, pureMigB₁_def]; simp only [hne, ↓reduceIte]
      rw [show eta₂ + eta₁ = eta₁ + eta₂ by exact add_comm eta₂ eta₁,
        show -(eta₁ + eta₂) * t = -((eta₁ + eta₂) * t) by ring]
  have hbin : ∀ (n : ℕ) (p : ℝ → ℝ) (q : ℝ),
      Tendsto p atTop (𝓝 q) → ∀ j : ℕ,
      Tendsto (fun t ↦ (n.choose j : ℝ) * p t ^ j * (1 - p t) ^ (n - j)) atTop
        (𝓝 ((n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j))) := fun n p q hp j ↦
    (((hp.pow j).const_mul _).mul ((tendsto_const_nhds.sub hp).pow (n - j)))
  have hsum_lim : Tendsto (fun t ↦ ∑ j ∈ Finset.range (k + 1),
      ((n₁.choose j : ℝ) * pureMigA₁ eta₁ eta₂ t ^ j *
          (1 - pureMigA₁ eta₁ eta₂ t) ^ (n₁ - j)) *
        ((n₂.choose (k - j) : ℝ) * pureMigA₂ eta₁ eta₂ t ^ (k - j) *
          (1 - pureMigA₂ eta₁ eta₂ t) ^ (n₂ - (k - j)))) atTop
      (𝓝 (∑ j ∈ Finset.range (k + 1),
        ((n₁.choose j : ℝ) * (pLim : ℝ) ^ j * (1 - (pLim : ℝ)) ^ (n₁ - j)) *
          ((n₂.choose (k - j) : ℝ) * (pLim : ℝ) ^ (k - j) *
            (1 - (pLim : ℝ)) ^ (n₂ - (k - j))))) :=
    tendsto_finsetSum _ fun j _ ↦ (hbin n₁ _ _ hA1 j).mul (hbin n₂ _ _ hA2 (k - j))
  have hRHS : (∑ j ∈ Finset.range (k + 1),
      ((n₁.choose j : ℝ) * (pLim : ℝ) ^ j * (1 - (pLim : ℝ)) ^ (n₁ - j)) *
        ((n₂.choose (k - j) : ℝ) * (pLim : ℝ) ^ (k - j) *
          (1 - (pLim : ℝ)) ^ (n₂ - (k - j)))) =
      Bin(n₁ + n₂, pLim).real {k} := by
    have hp_nn : 0 ≤ (pLim : ℝ) := pLim.2.1
    have hp'_nn : 0 ≤ 1 - (pLim : ℝ) := sub_nonneg.mpr pLim.2.2
    rw [← TauCeti.Probability.binomial_conv_binomial n₁ n₂ pLim, measureReal_def,
      Measure.conv_apply_singleton_nat, ENNReal.toReal_sum (fun _ _ ↦ by
        simp [binomial_singleton, ENNReal.mul_ne_top])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [binomial_singleton, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [← hRHS]; refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
  have hlaw := hP.hasLaw_pureMig_fst he₁ he₂ ht
  rw [show P.real {ω | N₁ t ω = k} = (P.map (N₁ t)).real {k} from
        (map_measureReal_apply (hP.measurable_eval ht).1 (measurableSet_singleton k)).symm,
    hlaw.map_eq, measureReal_def, Measure.conv_apply_singleton_nat,
    ENNReal.toReal_sum (fun _ _ ↦ by simp [binomial_singleton, ENNReal.mul_ne_top])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp1 : 0 ≤ pureMigA₁ eta₁ eta₂ t := pureMigA₁_nonneg he₁ he₂
  have hp1' : 0 ≤ 1 - pureMigA₁ eta₁ eta₂ t := sub_nonneg.mpr (pureMigA₁_le_one he₁ he₂ ht)
  have hp2 : 0 ≤ pureMigA₂ eta₁ eta₂ t := pureMigA₂_nonneg he₁ he₂ ht
  have hp2' : 0 ≤ 1 - pureMigA₂ eta₁ eta₂ t := sub_nonneg.mpr (pureMigA₂_le_one he₁ he₂)
  simp only [binomial_singleton, ENNReal.toReal_mul, coe_pureMigProb₁, coe_pureMigProb₂]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- **Pure-migration marginal ODE `(3.37)`** (repairing line 759's $n_1 + n_2 - (k - 1)$): for
$0 \le k \le n_1 + n_2$ and $t \ge 0$,
$\frac{d}{dt} p_k(t) = -(\eta_1 k + \eta_2(n_1 + n_2 - k)) p_k(t) + \eta_1(k + 1) p_{k+1}(t) +
\mathbf{1}_{k \ge 1}\,\eta_2(n_1 + n_2 - (k - 1)) p_{k-1}(t)$. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_pureMig_fst_prob
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    {k : ℕ} (hk : k ≤ n₁ + n₂) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ P.real {ω | N₁ τ ω = k})
      (-(eta₁ * (k : ℝ) + eta₂ * ((n₁ + n₂ - k : ℕ) : ℝ)) * P.real {ω | N₁ t ω = k} +
        eta₁ * ((k + 1 : ℕ) : ℝ) * P.real {ω | N₁ t ω = k + 1} +
        if k = 0 then 0 else eta₂ * ((n₁ + n₂ - (k - 1) : ℕ) : ℝ) *
          P.real {ω | N₁ t ω = k - 1}) (Ici 0) t := by
  have := hP.isProbabilityMeasure
  have hpeq : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → ∀ j ≤ n₁ + n₂,
      P.real {ω | N₁ τ ω = j ∧ N₂ τ ω = n₁ + n₂ - j} = P.real {ω | N₁ τ ω = j} := by
    intro τ hτ j hj
    exact measureReal_congr (by
      filter_upwards [hP.ae_add_eq_of_zero_birth_death hτ] with ω hω
      constructor
      · rintro ⟨h1, _⟩; exact h1
      · intro h1; exact ⟨h1, by omega⟩)
  have hpk1 : P.real {ω | N₁ t ω = n₁ + n₂ + 1} = 0 := by
    have hae : ({ω | N₁ t ω = n₁ + n₂ + 1} : Set Ω) =ᵐ[P] ∅ := by
      filter_upwards [hP.ae_add_eq_of_zero_birth_death ht] with ω hω
      simp only [mem_empty_iff_false, iff_false]; omega
    rw [measureReal_congr hae, measureReal_empty]
  have hd := hP.hasDerivWithinAt_prob k (n₁ + n₂ - k) ht
  have hcongr : (fun τ ↦ P.real {ω | N₁ τ ω = k}) =ᶠ[𝓝[Ici 0] t]
      fun τ ↦ P.real {ω | N₁ τ ω = k ∧ N₂ τ ω = n₁ + n₂ - k} := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 ≤ τ); exact (hpeq hτ k hk).symm
  refine (hd.congr_of_eventuallyEq hcongr (hpeq ht k hk).symm).congr_deriv ?_
  rw [bdmStateRHS_def]; simp only [zero_add, add_zero, zero_mul, ite_self, hpeq ht k hk]
  have hterm1 : (if n₁ + n₂ - k = 0 then 0 else eta₁ * ((k + 1 : ℕ) : ℝ) *
      P.real {ω | N₁ t ω = k + 1 ∧ N₂ t ω = n₁ + n₂ - k - 1}) =
      eta₁ * ((k + 1 : ℕ) : ℝ) * P.real {ω | N₁ t ω = k + 1} := by
    split_ifs with h0
    · have hkM : k = n₁ + n₂ := by omega
      rw [hkM, hpk1, mul_zero]
    · rw [show n₁ + n₂ - k - 1 = n₁ + n₂ - (k + 1) by omega, hpeq ht (k + 1) (by omega)]
  have hterm2 : (if k = 0 then 0 else eta₂ * ((n₁ + n₂ - k + 1 : ℕ) : ℝ) *
      P.real {ω | N₁ t ω = k - 1 ∧ N₂ t ω = n₁ + n₂ - k + 1}) =
      if k = 0 then 0 else eta₂ * ((n₁ + n₂ - (k - 1) : ℕ) : ℝ) * P.real {ω | N₁ t ω = k - 1} := by
    split_ifs with hk0
    · rfl
    · rw [show n₁ + n₂ - k + 1 = n₁ + n₂ - (k - 1) by omega, hpeq ht (k - 1) (by omega)]
  rw [hterm1, hterm2]

/-- **Pure-migration marginal PGF PDE `(3.38)`** (repairing both signs on line 766): for all
$t \ge 0$ and $u \in \mathbb{R}$,
$\frac{\partial \bar G}{\partial t} = \eta_2(n_1 + n_2)(u - 1)\bar G -
(\eta_2 u^2 + u(\eta_1 - \eta_2) - \eta_1)\frac{\partial \bar G}{\partial u}$. -/
theorem IsBirthDeathMigrationProcess.hasDerivWithinAt_pureMig_fst_pgf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    HasDerivWithinAt (fun τ ↦ bdmPGF P N₁ N₂ τ u 1)
      (eta₂ * ((n₁ + n₂ : ℕ) : ℝ) * (u - 1) * bdmPGF P N₁ N₂ t u 1 -
        (eta₂ * u ^ 2 + u * (eta₁ - eta₂) - eta₁) *
          deriv (fun x ↦ bdmPGF P N₁ N₂ t x 1) u) (Ici 0) t := by
  have := hP.isProbabilityMeasure
  let M := n₁ + n₂
  have hM : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → ∀ᵐ ω ∂P, N₁ τ ω + N₂ τ ω ≤ M := fun _ hτ ↦
    hP.ae_add_le_of_zero_birth (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hτ
  have hG_poly : ∀ x y, bdmPGF P N₁ N₂ t x y =
      ∑ k ∈ Finset.range (M + 1), P.real {ω | N₁ t ω = k} * x ^ k * y ^ (M - k) := by
    intro x y; rw [bdmPGF_eq_sum_of_ae_add_le (fun _ hs ↦ hP.measurable_eval hs) hM ht x y]
    have hp0 : ∀ a b : ℕ, a + b ≠ M → P.real {ω | N₁ t ω = a ∧ N₂ t ω = b} = 0 := fun a b hab ↦
      measureReal_congr (by
        filter_upwards [hP.ae_add_eq_of_zero_birth_death ht] with ω hω
        simp only [mem_empty_iff_false, iff_false]; rintro ⟨rfl, rfl⟩
        exact hab hω) |>.trans measureReal_empty
    have hpeq : ∀ k ∈ Finset.range (M + 1),
        P.real {ω | N₁ t ω = k ∧ N₂ t ω = M - k} = P.real {ω | N₁ t ω = k} := fun k _ ↦
      measureReal_congr (by
        filter_upwards [hP.ae_add_eq_of_zero_birth_death ht] with ω hω
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩)
    have hprod : ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
        (fun p ↦ p.1 + p.2 ≤ M), P.real {ω | N₁ t ω = p.1 ∧ N₂ t ω = p.2} * x ^ p.1 * y ^ p.2 =
        ∑ k ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          P.real {ω | N₁ t ω = k ∧ N₂ t ω = b} * x ^ k * y ^ b := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only; split_ifs with hkb
      · rfl
      · rw [hp0 k b (by omega), zero_mul, zero_mul]
    rw [hprod]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.sum_eq_single (M - k) (fun b _ hb ↦ by rw [hp0 k b (by omega), zero_mul, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot), hpeq k hk]
  have hdu : deriv (fun x ↦ bdmPGF P N₁ N₂ t x 1) u =
      ∑ k ∈ Finset.range (M + 1), P.real {ω | N₁ t ω = k} * ((k : ℝ) * u ^ (k - 1)) := by
    rw [show (fun x ↦ bdmPGF P N₁ N₂ t x 1) = _ from funext fun x ↦ hG_poly x 1]
    exact (HasDerivAt.fun_sum fun k _ ↦ (((hasDerivAt_pow k u).const_mul _).mul_const
      ((1 : ℝ) ^ (M - k))).congr_deriv (by simp)).deriv
  have hdv : deriv (fun y ↦ bdmPGF P N₁ N₂ t u y) 1 =
      ∑ k ∈ Finset.range (M + 1), P.real {ω | N₁ t ω = k} * u ^ k * ((M - k : ℕ) : ℝ) := by
    rw [show (fun y ↦ bdmPGF P N₁ N₂ t u y) = _ from funext fun y ↦ hG_poly u y]
    exact (HasDerivAt.fun_sum fun k _ ↦ ((hasDerivAt_pow (M - k) (1 : ℝ)).const_mul _).congr_deriv
      (by simp)).deriv
  have hrel : u * deriv (fun x ↦ bdmPGF P N₁ N₂ t x 1) u +
      deriv (fun y ↦ bdmPGF P N₁ N₂ t u y) 1 = (M : ℝ) * bdmPGF P N₁ N₂ t u 1 := by
    rw [hdu, hdv, hG_poly u 1, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_sub hkM]; cases k with
    | zero => simp; ring
    | succ k => simp [pow_succ]; ring
  refine (hP.hasDerivWithinAt_bdmPGF_of_zero_birth (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) ht u
    1).congr_deriv ?_
  have hdv_eq : deriv (fun y ↦ bdmPGF P N₁ N₂ t u y) 1 =
      (M : ℝ) * bdmPGF P N₁ N₂ t u 1 - u * deriv (fun x ↦ bdmPGF P N₁ N₂ t x 1) u := by linarith
  rw [hdv_eq]; simp only [zero_mul, sub_self, zero_add]; ring

end Remark3_4

/-! ### 2. Concrete Particle-Process Witness for Death-Migration -/

section NonVacuityWitness

private lemma vandermonde_bivariate_extract {M : ℕ} (c : ℕ → ℕ → ℝ) {h k : ℕ} (hh : h ≤ M)
    (hk : k ≤ M) :
    let W := (Matrix.vandermonde (fun i : Fin (M + 1) ↦ (i : ℝ)))⁻¹
    ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), W ⟨h, Nat.lt_succ_of_le hh⟩ a *
      W ⟨k, Nat.lt_succ_of_le hk⟩ b *
      (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        c i j * (a : ℝ) ^ i * (b : ℝ) ^ j) = c h k := by
  intro W
  let V := Matrix.vandermonde (fun i : Fin (M + 1) ↦ (i : ℝ))
  have hunit : IsUnit V.det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ hij ↦
      Fin.ext (Nat.cast_injective (R := ℝ) hij)).isUnit
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V hunit
  have hrow : ∀ x y : Fin (M + 1), ∑ a : Fin (M + 1), W x a * (a : ℝ) ^ (y : ℕ) =
      if x = y then 1 else 0 := fun x y ↦ by
    have hxy := congrFun (congrFun hWV x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at hxy
    simpa only [V, Matrix.vandermonde_apply] using hxy
  have heq : ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), W ⟨h, Nat.lt_succ_of_le hh⟩ a *
      W ⟨k, Nat.lt_succ_of_le hk⟩ b *
      (∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
        c i j * (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (j : ℕ)) = c h k := by
    calc ∑ a : Fin (M + 1), ∑ b : Fin (M + 1), W ⟨h, Nat.lt_succ_of_le hh⟩ a *
            W ⟨k, Nat.lt_succ_of_le hk⟩ b *
            (∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
              c i j * (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (j : ℕ))
        = ∑ p : Fin (M + 1) × Fin (M + 1), ∑ q : Fin (M + 1) × Fin (M + 1),
            W ⟨h, Nat.lt_succ_of_le hh⟩ p.1 * W ⟨k, Nat.lt_succ_of_le hk⟩ p.2 *
              (c q.1 q.2 * (p.1 : ℝ) ^ (q.1 : ℕ) * (p.2 : ℝ) ^ (q.2 : ℕ)) := by
          simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Fintype.sum_prod_type]
      _ = ∑ q : Fin (M + 1) × Fin (M + 1), ∑ p : Fin (M + 1) × Fin (M + 1),
            W ⟨h, Nat.lt_succ_of_le hh⟩ p.1 * W ⟨k, Nat.lt_succ_of_le hk⟩ p.2 *
              (c q.1 q.2 * (p.1 : ℝ) ^ (q.1 : ℕ) * (p.2 : ℝ) ^ (q.2 : ℕ)) := Finset.sum_comm
      _ = ∑ q : Fin (M + 1) × Fin (M + 1),
            c q.1 q.2 * (∑ a : Fin (M + 1), W ⟨h, Nat.lt_succ_of_le hh⟩ a * (a : ℝ) ^ (q.1 : ℕ)) *
              (∑ b : Fin (M + 1), W ⟨k, Nat.lt_succ_of_le hk⟩ b * (b : ℝ) ^ (q.2 : ℕ)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = c h k := by
          simp_rw [hrow ⟨h, Nat.lt_succ_of_le hh⟩, hrow ⟨k, Nat.lt_succ_of_le hk⟩]
          rw [Fintype.sum_prod_type]; simp
  have hfin : ∀ g : ℕ → ℝ,
      (∑ i : Fin (M + 1), g (i : ℕ)) = ∑ i ∈ Finset.range (M + 1), g i := fun g ↦
    Finset.sum_bij (fun i _ ↦ (i : ℕ)) (fun i _ ↦ Finset.mem_range.mpr i.2)
      (fun _ _ _ _ he ↦ Fin.ext he)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  rw [← heq]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [hfin (fun i ↦ ∑ j : Fin (M + 1), c i (j : ℕ) * (a : ℝ) ^ i * (b : ℝ) ^ (j : ℕ))]
  exact Finset.sum_congr rfl fun i _ ↦ (hfin (fun j ↦ c i j * (a : ℝ) ^ i * (b : ℝ) ^ j)).symm

private lemma finite_bdmGen_eq_bdmStateRHS {M : ℕ} (mu₁ mu₂ eta₁ eta₂ u v : ℝ)
    (q : ℕ → ℕ → ℝ) (hq : ∀ h k, M < h + k → q h k = 0) :
    (mu₁ * (1 - u) + eta₁ * (v - u)) *
        (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          q h k * ((h : ℝ) * u ^ (h - 1)) * v ^ k) +
      (mu₂ * (1 - v) + eta₂ * (u - v)) *
        (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          q h k * u ^ h * ((k : ℝ) * v ^ (k - 1))) =
      ∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ eta₁) (fun _ ↦ eta₂) (fun _ ↦ q) 0 h k * u ^ h * v ^ k := by
  have hshift1 : ∀ (f : ℕ → ℝ), f 0 = 0 → f (M + 1) = 0 →
      ∑ i ∈ Finset.range (M + 1), f i = ∑ i ∈ Finset.range (M + 1), f (i + 1) := by
    intro f h0 hM1
    rw [Finset.sum_range_succ' f M, h0, add_zero, ← add_zero (∑ i ∈ Finset.range M, f (i + 1)),
      ← hM1, ← Finset.sum_range_succ (fun i ↦ f (i + 1)) M]
  have hshift2 : ∀ (w : ℝ) (g : ℕ → ℝ), g M = 0 →
      ∑ j ∈ Finset.range (M + 1), g j * w ^ (j + 1) =
        ∑ j ∈ Finset.range (M + 1), (if j = 0 then 0 else g (j - 1)) * w ^ j := by
    intro w g hM
    rw [Finset.sum_range_succ (fun j ↦ g j * w ^ (j + 1)) M, hM, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ' (fun j ↦ (if j = 0 then 0 else g (j - 1)) * w ^ j) M]
    simp only [↓reduceIte, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hd1 : (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
      mu₁ * q h k * (h : ℝ) * u ^ (h - 1) * v ^ k) =
      ∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        mu₁ * ((h + 1 : ℕ) : ℝ) * q (h + 1) k * u ^ h * v ^ k := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hshift1 (fun h ↦ mu₁ * q h k * (h : ℝ) * u ^ (h - 1) * v ^ k)
        (by simp) (by simp [hq (M + 1) k (by omega)])
  have hd2 : (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
      mu₂ * q h k * (k : ℝ) * u ^ h * v ^ (k - 1)) =
      ∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        mu₂ * ((k + 1 : ℕ) : ℝ) * q h (k + 1) * u ^ h * v ^ k := by
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hshift1 (fun k ↦ mu₂ * q h k * (k : ℝ) * u ^ h * v ^ (k - 1))
        (by simp) (by simp [hq h (M + 1) (by omega)])
  have hm1 : (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
      eta₁ * q h k * (h : ℝ) * u ^ (h - 1) * v ^ (k + 1)) =
      ∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        (if k = 0 then 0 else eta₁ * ((h + 1 : ℕ) : ℝ) * q (h + 1) (k - 1)) * u ^ h * v ^ k := by
    have hs1 : (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        eta₁ * q h k * (h : ℝ) * u ^ (h - 1) * v ^ (k + 1)) =
        ∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          (eta₁ * ((h + 1 : ℕ) : ℝ) * q (h + 1) k * u ^ h) * v ^ (k + 1) := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hshift1 (fun h ↦ eta₁ * q h k * (h : ℝ) * u ^ (h - 1) * v ^ (k + 1))
          (by simp) (by simp [hq (M + 1) k (by omega)])
    rw [hs1]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hshift2 v (fun k ↦ eta₁ * ((h + 1 : ℕ) : ℝ) * q (h + 1) k * u ^ h)
      (by simp [hq (h + 1) M (by omega)])]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hm2 : (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
      eta₂ * q h k * (k : ℝ) * u ^ (h + 1) * v ^ (k - 1)) =
      ∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        (if h = 0 then 0 else eta₂ * ((k + 1 : ℕ) : ℝ) * q (h - 1) (k + 1)) * u ^ h * v ^ k := by
    have hs2 : (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        eta₂ * q h k * (k : ℝ) * u ^ (h + 1) * v ^ (k - 1)) =
        ∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          (eta₂ * ((k + 1 : ℕ) : ℝ) * q h (k + 1) * v ^ k) * u ^ (h + 1) := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hshift1 (fun k ↦ eta₂ * q h k * (k : ℝ) * u ^ (h + 1) * v ^ (k - 1))
          (by simp) (by simp [hq h (M + 1) (by omega)])
    rw [hs2]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hshift2 u (fun h ↦ eta₂ * ((k + 1 : ℕ) : ℝ) * q h (k + 1) * v ^ k)
      (by simp [hq M (k + 1) (by omega)])]
    exact Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> ring
  have hdiag1 : ∀ h : ℕ, (mu₁ * (-u) + eta₁ * (-u)) * ((h : ℝ) * u ^ (h - 1)) =
      -(mu₁ + eta₁) * (h : ℝ) * u ^ h := fun h ↦ by
    cases h with
    | zero => simp
    | succ h => simp [pow_succ]; ring
  have hdiag2 : ∀ k : ℕ, (mu₂ * (-v) + eta₂ * (-v)) * ((k : ℝ) * v ^ (k - 1)) =
      -(mu₂ + eta₂) * (k : ℝ) * v ^ k := fun k ↦ by
    cases k with
    | zero => simp
    | succ k => simp [pow_succ]; ring
  have hsplit : (mu₁ * (1 - u) + eta₁ * (v - u)) *
        (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          q h k * ((h : ℝ) * u ^ (h - 1)) * v ^ k) +
      (mu₂ * (1 - v) + eta₂ * (u - v)) *
        (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          q h k * u ^ h * ((k : ℝ) * v ^ (k - 1))) =
      (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        (-((mu₁ + eta₁) * (h : ℝ) + (mu₂ + eta₂) * (k : ℝ)) * q h k) * u ^ h * v ^ k) +
      (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        mu₁ * q h k * (h : ℝ) * u ^ (h - 1) * v ^ k) +
      (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        mu₂ * q h k * (k : ℝ) * u ^ h * v ^ (k - 1)) +
      (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        eta₁ * q h k * (h : ℝ) * u ^ (h - 1) * v ^ (k + 1)) +
      (∑ h ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
        eta₂ * q h k * (k : ℝ) * u ^ (h + 1) * v ^ (k - 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have d1 := congrArg (q h k * · * v ^ k) (hdiag1 h)
    have d2 := congrArg (q h k * u ^ h * ·) (hdiag2 k)
    linear_combination d1 + d2
  rw [hsplit, hd1, hd2, hm1, hm2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bdmStateRHS_def]; simp only [zero_add, add_zero, zero_mul, ite_self]; ring

private lemma antitone_and_continuousWithinAt_indicator_Ico {s : ℝ → ℝ}
    (hs_anti : AntitoneOn s (Ici 0)) (hs_cont : Continuous s) (x : ℝ) :
    AntitoneOn (fun τ ↦ if x ∈ Ico 0 (s τ) then (1 : ℕ) else 0) (Ici 0) ∧
      ∀ t ≥ 0, ContinuousWithinAt (fun τ ↦ if x ∈ Ico 0 (s τ) then (1 : ℕ) else 0) (Ici t) t := by
  refine ⟨fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only; split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd ⟨h2.1, lt_of_lt_of_le h2.2 (hs_anti ht₁ ht₂ h12)⟩ h1
    · exact zero_le_one
    · exact le_rfl
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    by_cases hx : x ∈ Ico 0 (s t)
    · have hmem : {τ | x < s τ} ∈ 𝓝 t :=
        hs_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx.2)
      filter_upwards [nhdsWithin_le_nhds hmem] with τ (hτ : x < s τ)
      simp [mem_Ico, hx.1, hx.2, hτ]
    · filter_upwards [self_mem_nhdsWithin] with τ (hτ : t ≤ τ)
      simp only [mem_Ico, not_and, not_lt] at hx ⊢
      have hfalse1 : ¬ (0 ≤ x ∧ x < s τ) := fun ⟨h0, hlt⟩ ↦ by
        linarith [hs_anti ht (ht.trans hτ) hτ, hx h0, hlt]
      have hfalse2 : ¬ (0 ≤ x ∧ x < s t) := fun ⟨h0, hlt⟩ ↦ not_lt_of_ge (hx h0) hlt
      simp only [hfalse1, hfalse2, ↓reduceIte]

private lemma rho_Ico_eq (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Ico 0 a) = a := by
  have heq : Ico (0 : ℝ) a ∩ Ioo 0 1 = Ioo 0 a := by
    ext x; simp only [mem_inter_iff, mem_Ico, mem_Ioo]; exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩,
      fun h ↦ ⟨⟨h.1.le, h.2⟩, ⟨h.1, h.2.trans_le ha1⟩⟩⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ico, heq, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal ha0]

private lemma rho_Ico_shift_eq {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b ≤ 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Ico a (a + b)) = b := by
  have h1 : Ioo a (a + b) ⊆ Ico a (a + b) ∩ Ioo 0 1 := fun x hx ↦
    ⟨⟨hx.1.le, hx.2⟩, ⟨ha0.trans_lt hx.1, hx.2.trans_le hab⟩⟩
  have h2 : Ico a (a + b) ∩ Ioo 0 1 ⊆ Ico a (a + b) := inter_subset_left
  have hm : volume (Ico a (a + b) ∩ Ioo 0 1) = ENNReal.ofReal b := by
    refine le_antisymm ?_ ?_
    · exact (measure_mono h2).trans_eq (by rw [Real.volume_Ico]; ring_nf)
    · exact (by rw [Real.volume_Ioo]; ring_nf : ENNReal.ofReal b = volume (Ioo a (a + b))).trans_le
        (measure_mono h1)
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ico, hm, ENNReal.toReal_ofReal hb0]

/-- **Joint non-vacuity witness** for the homogeneous death-migration process: for any
$n_1, n_2 \in \mathbb{N}$ and $\mu_1, \mu_2, \eta_1, \eta_2 \ge 0$, there exists an explicit
probability space and process $(N_1, N_2)$ satisfying `IsBirthDeathMigrationProcess`, pathwise
nonincreasing total population `AntitoneOn (N₁ · ω + N₂ · ω) (Ici 0)`, and pathwise
right-continuity `ContinuousWithinAt (N₁ · ω + N₂ · ω) (Ici t) t` for all $t \ge 0$. -/
theorem exists_isBirthDeathMigrationProcess_deathMigration
    (n₁ n₂ : ℕ) {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N₁ N₂ : ℝ → Ω → ℕ),
      IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂) ∧
      (∀ ω, AntitoneOn (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici 0)) ∧
      (∀ ω, ∀ t ≥ 0, ContinuousWithinAt (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici t) t) := by
  let Ω := (Fin n₁ → ℝ) × (Fin n₂ → ℝ)
  let ρ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
  let P₁ : Measure (Fin n₁ → ℝ) := Measure.pi fun _ ↦ ρ
  let P₂ : Measure (Fin n₂ → ℝ) := Measure.pi fun _ ↦ ρ
  let P : Measure Ω := P₁.prod P₂
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let a₁ : ℝ → ℝ := fun τ ↦ dmA₁ mu₁ mu₂ eta₁ eta₂ (max τ 0)
  let b₁ : ℝ → ℝ := fun τ ↦ dmB₁ mu₁ mu₂ eta₁ eta₂ (max τ 0)
  let a₂ : ℝ → ℝ := fun τ ↦ dmA₂ mu₁ mu₂ eta₁ eta₂ (max τ 0)
  let b₂ : ℝ → ℝ := fun τ ↦ dmB₂ mu₁ mu₂ eta₁ eta₂ (max τ 0)
  let N₁ : ℝ → Ω → ℕ := fun τ ω ↦
    (∑ i : Fin n₁, if ω.1 i ∈ Ico 0 (a₁ τ) then 1 else 0) +
      (∑ j : Fin n₂, if ω.2 j ∈ Ico 0 (a₂ τ) then 1 else 0)
  let N₂ : ℝ → Ω → ℕ := fun τ ω ↦
    (∑ i : Fin n₁, if ω.1 i ∈ Ico (a₁ τ) (a₁ τ + b₁ τ) then 1 else 0) +
      (∑ j : Fin n₂, if ω.2 j ∈ Ico (a₂ τ) (a₂ τ + b₂ τ) then 1 else 0)
  have hmN : ∀ τ, Measurable (N₁ τ) ∧ Measurable (N₂ τ) := fun τ ↦ by
    refine ⟨?_, ?_⟩
    · refine (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        (((measurable_pi_apply i).comp measurable_fst) measurableSet_Ico)
        measurable_const measurable_const).add
        (Finset.measurable_sum _ fun j _ ↦ Measurable.ite
          (((measurable_pi_apply j).comp measurable_snd) measurableSet_Ico)
          measurable_const measurable_const)
    · refine (Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        (((measurable_pi_apply i).comp measurable_fst) measurableSet_Ico)
        measurable_const measurable_const).add
        (Finset.measurable_sum _ fun j _ ↦ Measurable.ite
          (((measurable_pi_apply j).comp measurable_snd) measurableSet_Ico)
          measurable_const measurable_const)
  have hzero : ∀ᵐ ω ∂P, N₁ 0 ω = n₁ ∧ N₂ 0 ω = n₂ := by
    have hρ_ae : ∀ᵐ x ∂ρ, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    have hpi1 : ∀ᵐ x : Fin n₁ → ℝ ∂P₁, ∀ i, x i ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n₁ ↦ ρ) i).quasiMeasurePreserving.ae hρ_ae
    have hpi2 : ∀ᵐ y : Fin n₂ → ℝ ∂P₂, ∀ j, y j ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : Fin n₂ ↦ ρ) j).quasiMeasurePreserving.ae hρ_ae
    filter_upwards [(measurePreserving_fst (μ := P₁) (ν := P₂)).quasiMeasurePreserving.ae hpi1,
      (measurePreserving_snd (μ := P₁) (ν := P₂)).quasiMeasurePreserving.ae hpi2] with ω h1 h2
    have ha0 : a₁ 0 = 1 ∧ b₁ 0 = 0 ∧ a₂ 0 = 0 ∧ b₂ 0 = 1 := by
      simp [a₁, b₁, a₂, b₂]
    simp only [N₁, N₂, ha0.1, ha0.2.1, ha0.2.2.1, ha0.2.2.2, add_zero, zero_add]
    have s1 : ∀ i, ω.1 i ∈ Ico (0 : ℝ) 1 := fun i ↦ ⟨(h1 i).1.le, (h1 i).2⟩
    have s2 : ∀ j, ω.2 j ∈ Ico (0 : ℝ) 1 := fun j ↦ ⟨(h2 j).1.le, (h2 j).2⟩
    simp [s1, s2]
  let G₀ : ℝ → ℝ → ℝ → ℝ := fun τ u v ↦
    (1 - dmA₁ mu₁ mu₂ eta₁ eta₂ τ * (1 - u) - dmB₁ mu₁ mu₂ eta₁ eta₂ τ * (1 - v)) ^ n₁ *
      (1 - dmA₂ mu₁ mu₂ eta₁ eta₂ τ * (1 - u) - dmB₂ mu₁ mu₂ eta₁ eta₂ τ * (1 - v)) ^ n₂
  have hPGF : ∀ {τ : ℝ}, 0 ≤ τ → ∀ u v : ℝ, (∫ ω, u ^ N₁ τ ω * v ^ N₂ τ ω ∂P) = G₀ τ u v := by
    intro τ hτ u v
    have hm_t : a₁ τ = dmA₁ mu₁ mu₂ eta₁ eta₂ τ ∧ b₁ τ = dmB₁ mu₁ mu₂ eta₁ eta₂ τ ∧
        a₂ τ = dmA₂ mu₁ mu₂ eta₁ eta₂ τ ∧ b₂ τ = dmB₂ mu₁ mu₂ eta₁ eta₂ τ := by
      simp [a₁, b₁, a₂, b₂, max_eq_left hτ]
    have hfactor : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1),
        (∫ x : ℝ, u ^ (if x ∈ Ico 0 a then 1 else 0) *
          v ^ (if x ∈ Ico a (a + b) then 1 else 0) ∂ρ) = 1 - a * (1 - u) - b * (1 - v) := by
      intro a b ha hb hab
      have heq : ∀ x : ℝ, u ^ (if x ∈ Ico 0 a then 1 else 0) *
          v ^ (if x ∈ Ico a (a + b) then 1 else 0) =
          1 + (Ico 0 a).indicator (fun _ ↦ u - 1) x +
            (Ico a (a + b)).indicator (fun _ ↦ v - 1) x := by
        intro x
        by_cases hxa : x ∈ Ico 0 a <;> by_cases hxb : x ∈ Ico a (a + b)
        · exact absurd hxb.1 (not_le_of_gt hxa.2)
        · simp [hxa, hxb]
        · simp [hxa, hxb]
        · simp [hxa, hxb]
      have hint1 : Integrable (fun x : ℝ ↦ (1 : ℝ) + (Ico 0 a).indicator (fun _ ↦ u - 1) x) ρ :=
        (integrable_const (1 : ℝ)).add ((integrable_const _).indicator measurableSet_Ico)
      have hint2 : Integrable (fun x : ℝ ↦ (Ico a (a + b)).indicator (fun _ ↦ v - 1) x) ρ :=
        (integrable_const _).indicator measurableSet_Ico
      have hint0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ρ := integrable_const 1
      have hint1' : Integrable (fun x : ℝ ↦ (Ico 0 a).indicator (fun _ ↦ u - 1) x) ρ :=
        (integrable_const _).indicator measurableSet_Ico
      rw [integral_congr_ae (Eventually.of_forall heq), integral_add hint1 hint2,
        integral_add hint0 hint1', integral_const, probReal_univ, one_smul,
        integral_indicator_const _ measurableSet_Ico,
        integral_indicator_const _ measurableSet_Ico, smul_eq_mul, smul_eq_mul,
        rho_Ico_eq a ha (by linarith), rho_Ico_shift_eq ha hb hab]
      ring
    have hprod : (fun ω : Ω ↦ u ^ N₁ τ ω * v ^ N₂ τ ω) =
        fun ω ↦ (∏ i : Fin n₁, u ^ (if ω.1 i ∈ Ico 0 (a₁ τ) then 1 else 0) *
            v ^ (if ω.1 i ∈ Ico (a₁ τ) (a₁ τ + b₁ τ) then 1 else 0)) *
          (∏ j : Fin n₂, u ^ (if ω.2 j ∈ Ico 0 (a₂ τ) then 1 else 0) *
            v ^ (if ω.2 j ∈ Ico (a₂ τ) (a₂ τ + b₂ τ) then 1 else 0)) := by
      ext ω
      simp only [N₁, N₂, pow_add, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
      ring
    rw [hprod, integral_prod_mul (μ := P₁) (ν := P₂)
        (f := fun x : Fin n₁ → ℝ ↦ ∏ i : Fin n₁,
          u ^ (if x i ∈ Ico 0 (a₁ τ) then 1 else 0) *
            v ^ (if x i ∈ Ico (a₁ τ) (a₁ τ + b₁ τ) then 1 else 0))
        (g := fun y : Fin n₂ → ℝ ↦ ∏ j : Fin n₂,
          u ^ (if y j ∈ Ico 0 (a₂ τ) then 1 else 0) *
            v ^ (if y j ∈ Ico (a₂ τ) (a₂ τ + b₂ τ) then 1 else 0))]
    dsimp only [P₁, P₂]
    have h2_le : dmA₂ mu₁ mu₂ eta₁ eta₂ τ + dmB₂ mu₁ mu₂ eta₁ eta₂ τ ≤ 1 := by
      have htot : (∑ i : Fin 3, ((dmSimplex₂ hm₁ hm₂ he₁ he₂ hτ).weights i : ℝ)) = 1 := by
        exact_mod_cast (dmSimplex₂ hm₁ hm₂ he₁ he₂ hτ).total_of_fintype
      rw [Fin.sum_univ_three, dmSimplex₂_weights_zero, dmSimplex₂_weights_one] at htot
      linarith [NNReal.coe_nonneg ((dmSimplex₂ hm₁ hm₂ he₁ he₂ hτ).weights 2)]
    rw [integral_fintype_prod_eq_pow
        (fun y : ℝ ↦ u ^ (if y ∈ Ico 0 (a₁ τ) then 1 else 0) *
          v ^ (if y ∈ Ico (a₁ τ) (a₁ τ + b₁ τ) then 1 else 0)) (μ := ρ),
      integral_fintype_prod_eq_pow
        (fun y : ℝ ↦ u ^ (if y ∈ Ico 0 (a₂ τ) then 1 else 0) *
          v ^ (if y ∈ Ico (a₂ τ) (a₂ τ + b₂ τ) then 1 else 0)) (μ := ρ),
      Fintype.card_fin, Fintype.card_fin,
      hfactor (a₁ τ) (b₁ τ) (hm_t.1 ▸ dmA₁_nonneg he₁ he₂) (hm_t.2.1 ▸ dmB₁_nonneg he₁ hτ)
        (hm_t.1 ▸ hm_t.2.1 ▸ dmA₁_add_dmB₁_le_one hm₁ hm₂ he₁ he₂ hτ),
      hfactor (a₂ τ) (b₂ τ) (hm_t.2.2.1 ▸ dmA₂_nonneg he₂ hτ) (hm_t.2.2.2 ▸ dmB₂_nonneg he₁ he₂)
        (hm_t.2.2.1 ▸ hm_t.2.2.2 ▸ h2_le)]
    simp [G₀, hm_t.1, hm_t.2.1, hm_t.2.2.1, hm_t.2.2.2]
  have hM : ∀ τ : ℝ, ∀ ω : Ω, N₁ τ ω + N₂ τ ω ≤ n₁ + n₂ := fun τ ω ↦ by
    have hadd : ∀ (a b : ℝ) (x : ℝ), (if x ∈ Ico 0 a then (1 : ℕ) else 0) +
        (if x ∈ Ico a (a + b) then 1 else 0) ≤ 1 := fun a b x ↦ by
      by_cases h1 : x ∈ Ico 0 a <;> by_cases h2 : x ∈ Ico a (a + b)
      · exact absurd h2.1 (not_le_of_gt h1.2)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have s1 : (∑ i : Fin n₁, if ω.1 i ∈ Ico 0 (a₁ τ) then 1 else 0) +
        (∑ i : Fin n₁, if ω.1 i ∈ Ico (a₁ τ) (a₁ τ + b₁ τ) then 1 else 0) ≤ n₁ := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum fun i _ ↦ hadd (a₁ τ) (b₁ τ) (ω.1 i)).trans (by simp)
    have s2 : (∑ j : Fin n₂, if ω.2 j ∈ Ico 0 (a₂ τ) then 1 else 0) +
        (∑ j : Fin n₂, if ω.2 j ∈ Ico (a₂ τ) (a₂ τ + b₂ τ) then 1 else 0) ≤ n₂ := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum fun j _ ↦ hadd (a₂ τ) (b₂ τ) (ω.2 j)).trans (by simp)
    dsimp [N₁, N₂]; omega
  let M := n₁ + n₂
  let p : ℝ → ℕ → ℕ → ℝ := fun τ h k ↦ P.real {ω | N₁ τ ω = h ∧ N₂ τ ω = k}
  have hp_zero : ∀ τ h k, M < h + k → p τ h k = 0 := fun τ h k hgt ↦
    measureReal_congr (Eventually.of_forall fun ω ↦ by
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩; exact absurd (hM τ ω) (not_le_of_gt hgt)) |>.trans measureReal_empty
  have hG_poly : ∀ {τ : ℝ}, 0 ≤ τ → ∀ u v, G₀ τ u v =
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1), p τ i j * u ^ i * v ^ j := by
    intro τ hτ u v
    rw [← hPGF hτ u v, ← bdmPGF_def P N₁ N₂ τ u v,
      bdmPGF_eq_sum_of_ae_add_le (fun s _ ↦ hmN s) (fun s _ ↦ Eventually.of_forall (hM s)) hτ u v,
      Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rfl
    · rw [hp_zero τ i j (not_le.mp hij)]; ring
  have hG_deriv : ∀ t u v : ℝ, HasDerivAt (fun τ ↦ G₀ τ u v)
      ((mu₁ * (1 - u) + eta₁ * (v - u)) * deriv (fun x ↦ G₀ t x v) u +
        (mu₂ * (1 - v) + eta₂ * (u - v)) * deriv (fun y ↦ G₀ t u y) v) t := by
    intro t u v
    let f₁ : ℝ → ℝ := fun τ ↦ 1 - dmA₁ mu₁ mu₂ eta₁ eta₂ τ * (1 - u) -
      dmB₁ mu₁ mu₂ eta₁ eta₂ τ * (1 - v)
    let f₂ : ℝ → ℝ := fun τ ↦ 1 - dmA₂ mu₁ mu₂ eta₁ eta₂ τ * (1 - u) -
      dmB₂ mu₁ mu₂ eta₁ eta₂ τ * (1 - v)
    have hf1_d : HasDerivAt f₁
        ((mu₁ * (1 - u) + eta₁ * (v - u)) * dmA₁ mu₁ mu₂ eta₁ eta₂ t +
          (mu₂ * (1 - v) + eta₂ * (u - v)) * dmB₁ mu₁ mu₂ eta₁ eta₂ t) t :=
      (((hasDerivAt_const t 1).sub ((hasDerivAt_dmA₁ he₁ he₂ t).mul_const (1 - u))).sub
        ((hasDerivAt_dmB₁ he₁ he₂ t).mul_const (1 - v))).congr_deriv (by ring)
    have hf2_d : HasDerivAt f₂
        ((mu₁ * (1 - u) + eta₁ * (v - u)) * dmA₂ mu₁ mu₂ eta₁ eta₂ t +
          (mu₂ * (1 - v) + eta₂ * (u - v)) * dmB₂ mu₁ mu₂ eta₁ eta₂ t) t :=
      (((hasDerivAt_const t 1).sub ((hasDerivAt_dmA₂ he₁ he₂ t).mul_const (1 - u))).sub
        ((hasDerivAt_dmB₂ he₁ he₂ t).mul_const (1 - v))).congr_deriv (by ring)
    have hGx : HasDerivAt (fun x ↦ G₀ t x v)
        ((n₁ : ℝ) * f₁ t ^ (n₁ - 1) * dmA₁ mu₁ mu₂ eta₁ eta₂ t * f₂ t ^ n₂ +
          f₁ t ^ n₁ * ((n₂ : ℝ) * f₂ t ^ (n₂ - 1) * dmA₂ mu₁ mu₂ eta₁ eta₂ t)) u := by
      have hx1 : HasDerivAt (fun x ↦ 1 - dmA₁ mu₁ mu₂ eta₁ eta₂ t * (1 - x) -
          dmB₁ mu₁ mu₂ eta₁ eta₂ t * (1 - v)) (dmA₁ mu₁ mu₂ eta₁ eta₂ t) u :=
        (((hasDerivAt_const u 1).sub (((hasDerivAt_id u).const_sub 1).const_mul _)).sub_const
          _).congr_deriv (by ring)
      have hx2 : HasDerivAt (fun x ↦ 1 - dmA₂ mu₁ mu₂ eta₁ eta₂ t * (1 - x) -
          dmB₂ mu₁ mu₂ eta₁ eta₂ t * (1 - v)) (dmA₂ mu₁ mu₂ eta₁ eta₂ t) u :=
        (((hasDerivAt_const u 1).sub (((hasDerivAt_id u).const_sub 1).const_mul _)).sub_const
          _).congr_deriv (by ring)
      exact ((hx1.pow n₁).mul (hx2.pow n₂)).congr_deriv (by dsimp [f₁, f₂])
    have hGy : HasDerivAt (fun y ↦ G₀ t u y)
        ((n₁ : ℝ) * f₁ t ^ (n₁ - 1) * dmB₁ mu₁ mu₂ eta₁ eta₂ t * f₂ t ^ n₂ +
          f₁ t ^ n₁ * ((n₂ : ℝ) * f₂ t ^ (n₂ - 1) * dmB₂ mu₁ mu₂ eta₁ eta₂ t)) v := by
      have hy1 : HasDerivAt (fun y ↦ 1 - dmA₁ mu₁ mu₂ eta₁ eta₂ t * (1 - u) -
          dmB₁ mu₁ mu₂ eta₁ eta₂ t * (1 - y)) (dmB₁ mu₁ mu₂ eta₁ eta₂ t) v :=
        ((hasDerivAt_const v _).sub (((hasDerivAt_id v).const_sub 1).const_mul _)).congr_deriv
          (by ring)
      have hy2 : HasDerivAt (fun y ↦ 1 - dmA₂ mu₁ mu₂ eta₁ eta₂ t * (1 - u) -
          dmB₂ mu₁ mu₂ eta₁ eta₂ t * (1 - y)) (dmB₂ mu₁ mu₂ eta₁ eta₂ t) v :=
        ((hasDerivAt_const v _).sub (((hasDerivAt_id v).const_sub 1).const_mul _)).congr_deriv
          (by ring)
      exact ((hy1.pow n₁).mul (hy2.pow n₂)).congr_deriv (by dsimp [f₁, f₂])
    rw [hGx.deriv, hGy.deriv]
    exact ((hf1_d.pow n₁).mul (hf2_d.pow n₂)).congr_deriv (by dsimp [f₁, f₂]; ring)
  have hstate : ∀ h k : ℕ, ∀ ⦃t : ℝ⦄, 0 ≤ t →
      HasDerivWithinAt (fun τ ↦ p τ h k)
        (bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ eta₁) (fun _ ↦ eta₂) p t h k) (Ici 0) t := by
    intro h k t ht
    by_cases hhk : h + k ≤ M
    · have hh : h ≤ M := by omega
      have hk : k ≤ M := by omega
      let W := (Matrix.vandermonde (fun i : Fin (M + 1) ↦ (i : ℝ)))⁻¹
      have hpeq : ∀ ⦃τ : ℝ⦄, 0 ≤ τ → p τ h k = ∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
          W ⟨h, Nat.lt_succ_of_le hh⟩ a * W ⟨k, Nat.lt_succ_of_le hk⟩ b * G₀ τ a b :=
        fun τ hτ ↦ by
          simp_rw [hG_poly hτ]
          exact (vandermonde_bivariate_extract (p τ) hh hk).symm
      have hd_sum : HasDerivWithinAt (fun τ ↦ ∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
          W ⟨h, Nat.lt_succ_of_le hh⟩ a * W ⟨k, Nat.lt_succ_of_le hk⟩ b * G₀ τ a b)
          (∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
            W ⟨h, Nat.lt_succ_of_le hh⟩ a * W ⟨k, Nat.lt_succ_of_le hk⟩ b *
              ((mu₁ * (1 - (a : ℝ)) + eta₁ * ((b : ℝ) - a)) * deriv (fun x ↦ G₀ t x b) a +
                (mu₂ * (1 - (b : ℝ)) + eta₂ * ((a : ℝ) - b)) * deriv (fun y ↦ G₀ t a y) b))
          (Ici 0) t :=
        HasDerivWithinAt.fun_sum fun a _ ↦ HasDerivWithinAt.fun_sum fun b _ ↦
          (hG_deriv t a b).hasDerivWithinAt.const_mul _
      have hrhs_match : (∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
          W ⟨h, Nat.lt_succ_of_le hh⟩ a * W ⟨k, Nat.lt_succ_of_le hk⟩ b *
            ((mu₁ * (1 - (a : ℝ)) + eta₁ * ((b : ℝ) - a)) * deriv (fun x ↦ G₀ t x b) a +
              (mu₂ * (1 - (b : ℝ)) + eta₂ * ((a : ℝ) - b)) * deriv (fun y ↦ G₀ t a y) b)) =
          bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
            (fun _ ↦ eta₁) (fun _ ↦ eta₂) p t h k := by
        have hderivs : ∀ a b : ℝ,
            (mu₁ * (1 - a) + eta₁ * (b - a)) * deriv (fun x ↦ G₀ t x b) a +
              (mu₂ * (1 - b) + eta₂ * (a - b)) * deriv (fun y ↦ G₀ t a y) b =
            ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
              bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
                (fun _ ↦ eta₁) (fun _ ↦ eta₂) (fun _ ↦ p t) 0 i j * a ^ i * b ^ j := by
          intro a b
          have hdx : deriv (fun x ↦ G₀ t x b) a = ∑ i ∈ Finset.range (M + 1),
              ∑ j ∈ Finset.range (M + 1), p t i j * ((i : ℝ) * a ^ (i - 1)) * b ^ j := by
            rw [show (fun x ↦ G₀ t x b) = _ from funext fun x ↦ hG_poly ht x b]
            exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
              (((hasDerivAt_pow i a).const_mul _).mul_const (b ^ j)).congr_deriv (by ring)).deriv
          have hdy : deriv (fun y ↦ G₀ t a y) b = ∑ i ∈ Finset.range (M + 1),
              ∑ j ∈ Finset.range (M + 1), p t i j * a ^ i * ((j : ℝ) * b ^ (j - 1)) := by
            rw [show (fun y ↦ G₀ t a y) = _ from funext fun y ↦ hG_poly ht a y]
            exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
              ((hasDerivAt_pow j b).const_mul _).congr_deriv (by ring)).deriv
          rw [hdx, hdy]
          exact finite_bdmGen_eq_bdmStateRHS mu₁ mu₂ eta₁ eta₂ a b (p t) (hp_zero t)
        simp_rw [hderivs]
        simpa only [bdmStateRHS_def] using vandermonde_bivariate_extract
          (bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
            (fun _ ↦ eta₁) (fun _ ↦ eta₂) p t) hh hk
      refine (hd_sum.congr_of_eventuallyEq ?_ (hpeq ht)).congr_deriv hrhs_match
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 ≤ τ); exact hpeq hτ
    · have hgt : M < h + k := not_le.mp hhk
      have hrhs0 : bdmStateRHS (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ mu₁) (fun _ ↦ mu₂)
          (fun _ ↦ eta₁) (fun _ ↦ eta₂) p t h k = 0 := by
        rw [bdmStateRHS_def]; simp [hp_zero t h k hgt, hp_zero t (h + 1) k (by omega),
          hp_zero t h (k + 1) (by omega), hp_zero t (h + 1) (k - 1) (by omega),
          hp_zero t (h - 1) (k + 1) (by omega)]
      rw [hrhs0]
      refine (hasDerivWithinAt_const t (Ici 0) 0).congr_of_eventuallyEq ?_ (hp_zero t h k hgt)
      filter_upwards [self_mem_nhdsWithin] with τ _; exact hp_zero τ h k hgt
  have hsum_anti : ∀ (f : ℝ → ℝ), Continuous f →
      (∀ τ ≥ 0, HasDerivAt f (deriv f τ) τ ∧ deriv f τ ≤ 0) →
      AntitoneOn (fun τ ↦ f (max τ 0)) (Ici 0) := by
    intro f hfc hfd t₁ ht₁ t₂ ht₂ h12
    dsimp only; rw [max_eq_left ht₁, max_eq_left ht₂]
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hfc.continuousOn
      (fun τ hτ ↦ (hfd τ (interior_subset hτ)).1.differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ (hfd τ (interior_subset hτ)).2) ht₁ ht₂ h12
  have hs1_c : Continuous (fun τ ↦ a₁ τ + b₁ τ) :=
    ((continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmA₁ he₁ he₂ τ).continuousAt).add
      (continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmB₁ he₁ he₂ τ).continuousAt)).comp
      (continuous_id.max continuous_const)
  have hs2_c : Continuous (fun τ ↦ a₂ τ + b₂ τ) :=
    ((continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmA₂ he₁ he₂ τ).continuousAt).add
      (continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmB₂ he₁ he₂ τ).continuousAt)).comp
      (continuous_id.max continuous_const)
  have hs1_a : AntitoneOn (fun τ ↦ a₁ τ + b₁ τ) (Ici 0) :=
    hsum_anti (fun τ ↦ dmA₁ mu₁ mu₂ eta₁ eta₂ τ + dmB₁ mu₁ mu₂ eta₁ eta₂ τ)
      ((continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmA₁ he₁ he₂ τ).continuousAt).add
        (continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmB₁ he₁ he₂ τ).continuousAt))
      fun τ hτ ↦ by
        have hd : HasDerivAt (fun x ↦ dmA₁ mu₁ mu₂ eta₁ eta₂ x + dmB₁ mu₁ mu₂ eta₁ eta₂ x)
            (-(mu₁ * dmA₁ mu₁ mu₂ eta₁ eta₂ τ + mu₂ * dmB₁ mu₁ mu₂ eta₁ eta₂ τ)) τ :=
          ((hasDerivAt_dmA₁ he₁ he₂ τ).add (hasDerivAt_dmB₁ he₁ he₂ τ)).congr_deriv (by ring)
        refine ⟨hd.deriv ▸ hd, hd.deriv ▸ neg_nonpos.mpr (add_nonneg
          (mul_nonneg hm₁ (dmA₁_nonneg he₁ he₂)) (mul_nonneg hm₂ (dmB₁_nonneg he₁ hτ)))⟩
  have hs2_a : AntitoneOn (fun τ ↦ a₂ τ + b₂ τ) (Ici 0) :=
    hsum_anti (fun τ ↦ dmA₂ mu₁ mu₂ eta₁ eta₂ τ + dmB₂ mu₁ mu₂ eta₁ eta₂ τ)
      ((continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmA₂ he₁ he₂ τ).continuousAt).add
        (continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_dmB₂ he₁ he₂ τ).continuousAt))
      fun τ hτ ↦ by
        have hd : HasDerivAt (fun x ↦ dmA₂ mu₁ mu₂ eta₁ eta₂ x + dmB₂ mu₁ mu₂ eta₁ eta₂ x)
            (-(mu₁ * dmA₂ mu₁ mu₂ eta₁ eta₂ τ + mu₂ * dmB₂ mu₁ mu₂ eta₁ eta₂ τ)) τ :=
          ((hasDerivAt_dmA₂ he₁ he₂ τ).add (hasDerivAt_dmB₂ he₁ he₂ τ)).congr_deriv (by ring)
        refine ⟨hd.deriv ▸ hd, hd.deriv ▸ neg_nonpos.mpr (add_nonneg
          (mul_nonneg hm₁ (dmA₂_nonneg he₂ hτ)) (mul_nonneg hm₂ (dmB₂_nonneg he₁ he₂)))⟩
  have hsum_eq : ∀ τ ω, N₁ τ ω + N₂ τ ω =
      (∑ i : Fin n₁, if ω.1 i ∈ Ico 0 (a₁ τ + b₁ τ) then 1 else 0) +
        (∑ j : Fin n₂, if ω.2 j ∈ Ico 0 (a₂ τ + b₂ τ) then 1 else 0) := by
    intro τ ω
    have hseg : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ),
        (if x ∈ Ico 0 a then (1 : ℕ) else 0) + (if x ∈ Ico a (a + b) then 1 else 0) =
          if x ∈ Ico 0 (a + b) then 1 else 0 := fun a b ha hb x ↦ by
      rcases lt_or_ge x 0 with hx0 | hx0
      · simp [mem_Ico, not_le_of_gt hx0, not_le_of_gt (hx0.trans_le ha)]
      · by_cases hxa : x < a
        · simp [mem_Ico, hx0, hxa, hxa.not_ge, lt_of_lt_of_le hxa (le_add_of_nonneg_right hb)]
        · have hax : a ≤ x := le_of_not_gt hxa
          by_cases hxab : x < a + b
          · simp [mem_Ico, hx0, hxa, hax, hxab]
          · simp [mem_Ico, hxa, hxab]
    have hτm : 0 ≤ max τ 0 := le_max_right τ 0
    dsimp only [N₁, N₂]
    rw [Nat.add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ hseg (a₁ τ) (b₁ τ)
        (dmA₁_nonneg he₁ he₂) (dmB₁_nonneg he₁ hτm) (ω.1 i)
    · refine Finset.sum_congr rfl fun j _ ↦ hseg (a₂ τ) (b₂ τ)
        (dmA₂_nonneg he₂ hτm) (dmB₂_nonneg he₁ he₂) (ω.2 j)
  refine ⟨Ω, inferInstance, P, N₁, N₂,
      (isBirthDeathMigrationProcess_iff P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂)).mpr
        ⟨hP_prob, fun τ _ ↦ hmN τ, hzero, hstate⟩, ?_, ?_⟩
  · intro ω t₁ ht₁ t₂ ht₂ h12
    dsimp only; rw [hsum_eq t₁ ω, hsum_eq t₂ ω]
    exact add_le_add
      (Finset.sum_le_sum fun i _ ↦
        (antitone_and_continuousWithinAt_indicator_Ico hs1_a hs1_c (ω.1 i)).1 ht₁ ht₂ h12)
      (Finset.sum_le_sum fun j _ ↦
        (antitone_and_continuousWithinAt_indicator_Ico hs2_a hs2_c (ω.2 j)).1 ht₁ ht₂ h12)
  · intro ω t ht
    rw [show (fun τ ↦ N₁ τ ω + N₂ τ ω) = fun τ ↦
        (∑ i : Fin n₁, if ω.1 i ∈ Ico 0 (a₁ τ + b₁ τ) then 1 else 0) +
          (∑ j : Fin n₂, if ω.2 j ∈ Ico 0 (a₂ τ + b₂ τ) then 1 else 0) from
      funext fun τ ↦ hsum_eq τ ω]
    exact (tendsto_finsetSum Finset.univ fun i _ ↦
        (antitone_and_continuousWithinAt_indicator_Ico hs1_a hs1_c (ω.1 i)).2 t ht).add
      (tendsto_finsetSum Finset.univ fun j _ ↦
        (antitone_and_continuousWithinAt_indicator_Ico hs2_a hs2_c (ω.2 j)).2 t ht)

end NonVacuityWitness

end Papers.arxiv_2510_12531
