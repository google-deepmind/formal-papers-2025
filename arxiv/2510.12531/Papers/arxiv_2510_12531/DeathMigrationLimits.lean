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

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2510_12531.Basic
public import Papers.arxiv_2510_12531.DeathMigration
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_12531.Appendix

/-!
# Extinction, First-Passage Times, and Symmetric Death-Migration Limits (Section 3.1)

Formalizes Remarks 3.2–3.3 (`CinqueOrsingher_InteractingPointProcesses_03.tex`, lines 668–719):
- **Remark 3.2 (Extinction and first-passage times)**: `(3.26)`–`(3.28)`, $t \to 0^+$ and
  $t \to \infty$ extinction limits, expected extinction time `(3.27)` and survival integral,
  independent-maximum law, and total-population first-passage PGF `(3.29)`;
- **Remark 3.3 (Symmetric, balanced, and non-homogeneous reductions)**: `(3.30)`–`(3.31)` and the
  non-homogeneous multinomial decomposition.

Pure migration (Remark 3.4) and the explicit particle-process witness are formalized in
`PureMigration.lean`.

## Formalization Notes

- Line 675 (`arXiv:2510.12531v1`): claims the extinction probability tends to $1$ as $t \to 0$;
  the true limit as $t \to 0^+$ is $1$ only when $n_1 = n_2 = 0$ and $0$ whenever $n_1 + n_2 > 0$,
  while the $t \to \infty$ limit is $1$ when $\mu_1, \mu_2 > 0$
  (`tendsto_prob_extinction_deathMigration_zero`, `tendsto_prob_extinction_deathMigration_atTop`).
- Line 694 (`arXiv:2510.12531v1`): evaluates `(3.29)` at $u = 1$ to obtain $1 - P\{N_1(t) = 0,
  N_2(t) = 0\}$; the complement of the extinction probability is the $u = 0$ specialization
  (`sum_firstPassage_deathMigration_zero`), while $u \to 1$ yields $\mathbb{E}[N_1(t) + N_2(t)]$
  (`tendsto_firstPassage_deathMigration_one`).
- Equation `(3.30)` (line 706, `arXiv:2510.12531v1`): prints exponent $n_1$ instead of $n_2$ on
  the second factor (`bdmPGF_deathMigration_symm_death`).
- Equation `(3.31)` (line 714, `arXiv:2510.12531v1`): prints an extra factor $t$ in
  $e^{-2\int_0^t \eta(s)\,ds\,t}$ in the first factor (`bdmPGF_sym_deathMigration`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 1. Remark 3.2: Extinction Probabilities, Expected Extinction Time, and First Passage -/

section Remark3_2

/-- **Extinction probability `(3.26)`** of the death-migration process at $t \ge 0$:
$P\{N_1(t) = 0, N_2(t) = 0\} = (1 - A_1(t) - B_1(t))^{n_1} (1 - A_2(t) - B_2(t))^{n_2}$. -/
theorem IsBirthDeathMigrationProcess.prob_extinction_deathMigration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} =
      (1 - dmA₁ mu₁ mu₂ eta₁ eta₂ t - dmB₁ mu₁ mu₂ eta₁ eta₂ t) ^ n₁ *
        (1 - dmA₂ mu₁ mu₂ eta₁ eta₂ t - dmB₂ mu₁ mu₂ eta₁ eta₂ t) ^ n₂ := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  have hind : (fun ω ↦ (0 : ℝ) ^ N₁ t ω * (0 : ℝ) ^ N₂ t ω) =
      ({ω | N₁ t ω = 0 ∧ N₂ t ω = 0} : Set Ω).indicator fun _ ↦ (1 : ℝ) := by
    ext ω; cases h1 : N₁ t ω <;> cases h2 : N₂ t ω <;> simp [h1, h2]
  have hmS : MeasurableSet {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} :=
    (hm.1 (measurableSet_singleton 0)).inter (hm.2 (measurableSet_singleton 0))
  have hG := hP.bdmPGF_deathMigration hm₁ hm₂ he₁ he₂ ht 0 0
  rw [bdmPGF_def, hind, integral_indicator_const 1 hmS, smul_eq_mul, mul_one] at hG
  simpa using hG

/-- Hyperbolic-function form `(3.26)` of the extinction probability when $R > 0$. -/
theorem IsBirthDeathMigrationProcess.prob_extinction_deathMigration_cosh_sinh
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂)
    (hR : 0 < dmR mu₁ mu₂ eta₁ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} =
      (1 - Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
          (Real.cosh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) +
            (mu₂ + eta₂ - mu₁ + eta₁) / dmR mu₁ mu₂ eta₁ eta₂ *
              Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2))) ^ n₁ *
        (1 - Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
          (Real.cosh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2) +
            (mu₁ + eta₁ - mu₂ + eta₂) / dmR mu₁ mu₂ eta₁ eta₂ *
              Real.sinh (dmR mu₁ mu₂ eta₁ eta₂ * t / 2))) ^ n₂ := by
  rw [hP.prob_extinction_deathMigration hm₁ hm₂ he₁ he₂ ht,
    dmA₁_cosh_sinh hR t, dmB₁_sinh hR t, dmA₂_sinh hR t, dmB₂_cosh_sinh hR t]
  rw [dmM_def]; congr 2 <;> ring

/-- Small-time limit as $t \to 0^+$ (repairing line 675): the extinction probability converges to
`1` iff $n_1 = n_2 = 0$, and to `0` whenever $n_1 + n_2 > 0$. -/
theorem IsBirthDeathMigrationProcess.tendsto_prob_extinction_deathMigration_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    Tendsto (fun t ↦ P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0}) (𝓝[≥] 0)
      (𝓝 (if n₁ = 0 ∧ n₂ = 0 then 1 else 0)) := by
  let g : ℝ → ℝ := fun t ↦
    (1 - dmA₁ mu₁ mu₂ eta₁ eta₂ t - dmB₁ mu₁ mu₂ eta₁ eta₂ t) ^ n₁ *
      (1 - dmA₂ mu₁ mu₂ eta₁ eta₂ t - dmB₂ mu₁ mu₂ eta₁ eta₂ t) ^ n₂
  have hcA1 := (hasDerivAt_dmA₁ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ 0).continuousAt
  have hcB1 := (hasDerivAt_dmB₁ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ 0).continuousAt
  have hcA2 := (hasDerivAt_dmA₂ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ 0).continuousAt
  have hcB2 := (hasDerivAt_dmB₂ (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ 0).continuousAt
  have hg : ContinuousAt g 0 :=
    (((continuousAt_const.sub hcA1).sub hcB1).pow n₁).mul
      (((continuousAt_const.sub hcA2).sub hcB2).pow n₂)
  have hg0 : g 0 = if n₁ = 0 ∧ n₂ = 0 then 1 else 0 := by
    dsimp [g]; simp only [dmA₁_zero, dmB₁_zero, dmA₂_zero, dmB₂_zero, sub_self, sub_zero]
    by_cases h1 : n₁ = 0 <;> by_cases h2 : n₂ = 0 <;> simp [h1, h2]
  have ht0 : Tendsto g (𝓝[≥] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine (ht0.congr' ?_).trans (by rw [hg0])
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
  exact (hP.prob_extinction_deathMigration hm₁ hm₂ he₁ he₂ ht).symm

private lemma exp_half_mul (a b t : ℝ) :
    Real.exp (-a * t / 2) * Real.exp (b * t / 2) = Real.exp ((-a + b) / 2 * t) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_half_sub (a b t : ℝ) :
    Real.exp (-a * t / 2) * Real.exp (-b * t / 2) = Real.exp ((-a - b) / 2 * t) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma dmA₂_and_dmB₂_eq_swap {mu₁ mu₂ eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂)
    (t : ℝ) :
    dmA₂ mu₁ mu₂ eta₁ eta₂ t = dmB₁ mu₂ mu₁ eta₂ eta₁ t ∧
      dmB₂ mu₁ mu₂ eta₁ eta₂ t = dmA₁ mu₂ mu₁ eta₂ eta₁ t := by
  by_cases hR0 : dmR mu₁ mu₂ eta₁ eta₂ = 0
  · let L := dmL mu₁ mu₂ eta₁ eta₂; let M := dmM mu₁ mu₂ eta₁ eta₂
    have hR_sq : dmR mu₁ mu₂ eta₁ eta₂ ^ 2 = M ^ 2 + 4 * eta₁ * eta₂ := by
      rw [dmR_def]; exact Real.sq_sqrt (by positivity)
    have he12 : eta₁ * eta₂ = 0 := by nlinarith [sq_nonneg M, mul_nonneg he₁ he₂]
    have hM0 : M = 0 := by nlinarith [sq_nonneg M, mul_nonneg he₁ he₂]
    have hmu1 : mu₁ + eta₁ = L / 2 := by dsimp [L, M] at hM0 ⊢; rw [dmL_def, dmM_def] at *; linarith
    have hmu2 : mu₂ + eta₂ = L / 2 := by dsimp [L, M] at hM0 ⊢; rw [dmL_def, dmM_def] at *; linarith
    let f : ℝ → ℝ := fun τ ↦ dmA₂ mu₁ mu₂ eta₁ eta₂ τ * Real.exp (L / 2 * τ)
    let g : ℝ → ℝ := fun τ ↦ dmB₂ mu₁ mu₂ eta₁ eta₂ τ * Real.exp (L / 2 * τ)
    have hfd : ∀ τ, HasDerivAt f (eta₂ * g τ) τ := fun τ ↦ by
      refine ((hasDerivAt_dmA₂ he₁ he₂ τ).mul (hasDerivAt_exp_lin (L / 2) τ)).congr_deriv ?_
      dsimp [g]; rw [hmu1]; ring
    have hgd : ∀ τ, HasDerivAt g (eta₁ * f τ) τ := fun τ ↦ by
      refine ((hasDerivAt_dmB₂ he₁ he₂ τ).mul (hasDerivAt_exp_lin (L / 2) τ)).congr_deriv ?_
      dsimp [f]; rw [hmu2]; ring
    have hf0 : f 0 = 0 := by simp [f]
    have hg0 : g 0 = 1 := by simp [g]
    have hfg : f t = eta₂ * t ∧ g t = 1 := by
      rcases mul_eq_zero.mp he12 with h1 | h2
      · have hg_const : g t = 1 := by
          have hg0' : ∀ τ, HasDerivAt g 0 τ := fun τ ↦ by simpa [h1] using hgd τ
          simpa [hg0] using is_const_of_deriv_eq_zero
            (fun τ ↦ (hg0' τ).differentiableAt) (fun τ ↦ (hg0' τ).deriv) t 0
        have hg_all : ∀ τ, g τ = 1 := fun τ ↦ by
          have hg0' : ∀ s, HasDerivAt g 0 s := fun s ↦ by simpa [h1] using hgd s
          simpa [hg0] using is_const_of_deriv_eq_zero
            (fun s ↦ (hg0' s).differentiableAt) (fun s ↦ (hg0' s).deriv) τ 0
        have hf_lin : ∀ τ, HasDerivAt (fun s ↦ f s - eta₂ * s) 0 τ := fun τ ↦
          ((hfd τ).sub ((hasDerivAt_id τ).const_mul eta₂)).congr_deriv (by simp [hg_all τ])
        have hf_eq := is_const_of_deriv_eq_zero
          (fun τ ↦ (hf_lin τ).differentiableAt) (fun τ ↦ (hf_lin τ).deriv) t 0
        simp only [mul_zero, sub_zero, hf0] at hf_eq
        exact ⟨sub_eq_zero.mp hf_eq, hg_const⟩
      · have hf0' : ∀ τ, HasDerivAt f 0 τ := fun τ ↦ by simpa [h2] using hfd τ
        have hf_all : ∀ τ, f τ = 0 := fun τ ↦ by
          simpa [hf0] using is_const_of_deriv_eq_zero
            (fun s ↦ (hf0' s).differentiableAt) (fun s ↦ (hf0' s).deriv) τ 0
        have hg0' : ∀ τ, HasDerivAt g 0 τ := fun τ ↦ by simpa [hf_all τ] using hgd τ
        have hg_const : g t = 1 := by
          simpa [hg0] using is_const_of_deriv_eq_zero
            (fun τ ↦ (hg0' τ).differentiableAt) (fun τ ↦ (hg0' τ).deriv) t 0
        exact ⟨by simp [h2, hf_all t], hg_const⟩
    have hexp_inv : Real.exp (L / 2 * t) * Real.exp (-L * t / 2) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    have hA2 : dmA₂ mu₁ mu₂ eta₁ eta₂ t = eta₂ * t * Real.exp (-L * t / 2) := by
      calc dmA₂ mu₁ mu₂ eta₁ eta₂ t
          = f t * Real.exp (-L * t / 2) := by
            dsimp [f]; rw [mul_assoc, hexp_inv, mul_one]
        _ = eta₂ * t * Real.exp (-L * t / 2) := by rw [hfg.1]
    have hB2 : dmB₂ mu₁ mu₂ eta₁ eta₂ t = Real.exp (-L * t / 2) := by
      calc dmB₂ mu₁ mu₂ eta₁ eta₂ t
          = g t * Real.exp (-L * t / 2) := by
            dsimp [g]; rw [mul_assoc, hexp_inv, mul_one]
        _ = Real.exp (-L * t / 2) := by rw [hfg.2, one_mul]
    rw [hA2, hB2, dmB₁_def, dmA₁_def]; dsimp only
    rw [dmL_swap, dmR_swap, hR0]; simp [L]
  · have hR : 0 < dmR mu₁ mu₂ eta₁ eta₂ :=
      lt_of_le_of_ne (dmR_def _ _ _ _ ▸ Real.sqrt_nonneg _) (Ne.symm hR0)
    have hRs : 0 < dmR mu₂ mu₁ eta₂ eta₁ := dmR_swap mu₁ mu₂ eta₁ eta₂ ▸ hR
    refine ⟨?_, ?_⟩
    · rw [dmA₂_of_pos hR t, dmB₁_of_pos hRs t, dmL_swap, dmR_swap]
    · rw [dmB₂_of_pos hR t, dmA₁_of_pos hRs t, dmL_swap, dmM_swap, dmR_swap]; ring

private lemma tendsto_dmA₁_atTop {mu₁ mu₂ eta₁ eta₂ : ℝ} (hm₁ : 0 < mu₁) (hm₂ : 0 < mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    Tendsto (dmA₁ mu₁ mu₂ eta₁ eta₂) atTop (𝓝 0) := by
  let L := dmL mu₁ mu₂ eta₁ eta₂; let M := dmM mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
  have hL_def : L = mu₁ + mu₂ + eta₁ + eta₂ := dmL_def _ _ _ _
  have hM_def : M = mu₁ - mu₂ + eta₁ - eta₂ := dmM_def _ _ _ _
  have hR_def : R = Real.sqrt (M ^ 2 + 4 * eta₁ * eta₂) := dmR_def _ _ _ _
  have hL_pos : 0 < L := by rw [hL_def]; linarith
  have hexp : ∀ {c : ℝ}, 0 < c → Tendsto (fun t ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
    fun {c} hc ↦
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hc))
  by_cases hR0 : R = 0
  · refine ((hexp (by positivity : 0 < L / 2)).congr fun t ↦ ?_)
    rw [dmA₁_def]; dsimp only
    rw [show dmL mu₁ mu₂ eta₁ eta₂ = L from rfl, show dmR mu₁ mu₂ eta₁ eta₂ = R from rfl]
    simp only [hR0, ↓reduceIte]; congr 1; ring
  · have hR_pos : 0 < R := lt_of_le_of_ne (hR_def ▸ Real.sqrt_nonneg _) (Ne.symm hR0)
    have hL2_gt : R ^ 2 < L ^ 2 := by
      have hsq : R ^ 2 = M ^ 2 + 4 * eta₁ * eta₂ := hR_def ▸ Real.sq_sqrt (by positivity)
      rw [hsq, hL_def, hM_def]
      nlinarith [mul_pos hm₁ hm₂, mul_nonneg hm₁.le he₂, mul_nonneg hm₂.le he₁]
    have hR_lt_L : R < L := (sq_lt_sq₀ hR_pos.le hL_pos.le).mp hL2_gt
    have hc1 : 0 < (L - R) / 2 := by linarith
    have hc2 : 0 < (L + R) / 2 := by linarith
    have hsum : Tendsto (fun t ↦ (R - M) / (2 * R) * Real.exp (-((L - R) / 2 * t)) +
        (R + M) / (2 * R) * Real.exp (-((L + R) / 2 * t))) atTop (𝓝 0) := by
      simpa using ((hexp hc1).const_mul _).add ((hexp hc2).const_mul _)
    refine hsum.congr fun t ↦ ?_
    rw [dmA₁_def]; dsimp only
    rw [show dmL mu₁ mu₂ eta₁ eta₂ = L from rfl, show dmM mu₁ mu₂ eta₁ eta₂ = M from rfl,
      show dmR mu₁ mu₂ eta₁ eta₂ = R from rfl]
    simp only [hR0, ↓reduceIte]
    rw [show Real.exp (-((L - R) / 2 * t)) = Real.exp ((-L + R) / 2 * t) by congr 1; ring,
      show Real.exp (-((L + R) / 2 * t)) = Real.exp ((-L - R) / 2 * t) by congr 1; ring]
    linear_combination -((R - M) / (2 * R)) * exp_half_mul L R t -
      (R + M) / (2 * R) * exp_half_sub L R t

private lemma tendsto_dmB₁_atTop {mu₁ mu₂ eta₁ eta₂ : ℝ} (hm₁ : 0 < mu₁) (hm₂ : 0 < mu₂)
    (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    Tendsto (dmB₁ mu₁ mu₂ eta₁ eta₂) atTop (𝓝 0) := by
  let L := dmL mu₁ mu₂ eta₁ eta₂; let M := dmM mu₁ mu₂ eta₁ eta₂; let R := dmR mu₁ mu₂ eta₁ eta₂
  have hL_def : L = mu₁ + mu₂ + eta₁ + eta₂ := dmL_def _ _ _ _
  have hM_def : M = mu₁ - mu₂ + eta₁ - eta₂ := dmM_def _ _ _ _
  have hR_def : R = Real.sqrt (M ^ 2 + 4 * eta₁ * eta₂) := dmR_def _ _ _ _
  have hL_pos : 0 < L := by rw [hL_def]; linarith
  have hexp : ∀ {c : ℝ}, 0 < c → Tendsto (fun t ↦ Real.exp (-(c * t))) atTop (𝓝 0) :=
    fun {c} hc ↦
      Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hc))
  by_cases hR0 : R = 0
  · have hlin : Tendsto (fun t ↦ eta₁ * (L / 2)⁻¹ * ((L / 2 * t) * Real.exp (-(L / 2 * t))))
        atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < L / 2))
      simpa only [mul_zero] using (h1.congr fun t ↦ by simp [pow_one]).const_mul (eta₁ * (L / 2)⁻¹)
    refine hlin.congr fun t ↦ ?_
    rw [dmB₁_def]; dsimp only
    rw [show dmL mu₁ mu₂ eta₁ eta₂ = L from rfl, show dmR mu₁ mu₂ eta₁ eta₂ = R from rfl]
    simp only [hR0, ↓reduceIte]
    have hne : L / 2 ≠ 0 := (by positivity : 0 < L / 2).ne'
    have hexp_eq : Real.exp (-(L / 2 * t)) = Real.exp (-L * t / 2) := by congr 1; ring
    rw [hexp_eq]; field_simp [hne]
  · have hR_pos : 0 < R := lt_of_le_of_ne (hR_def ▸ Real.sqrt_nonneg _) (Ne.symm hR0)
    have hL2_gt : R ^ 2 < L ^ 2 := by
      have hsq : R ^ 2 = M ^ 2 + 4 * eta₁ * eta₂ := hR_def ▸ Real.sq_sqrt (by positivity)
      rw [hsq, hL_def, hM_def]
      nlinarith [mul_pos hm₁ hm₂, mul_nonneg hm₁.le he₂, mul_nonneg hm₂.le he₁]
    have hR_lt_L : R < L := (sq_lt_sq₀ hR_pos.le hL_pos.le).mp hL2_gt
    have hc1 : 0 < (L - R) / 2 := by linarith
    have hc2 : 0 < (L + R) / 2 := by linarith
    have hsub : Tendsto (fun t ↦ eta₁ / R *
        (Real.exp (-((L - R) / 2 * t)) - Real.exp (-((L + R) / 2 * t)))) atTop (𝓝 0) := by
      simpa using ((hexp hc1).sub (hexp hc2)).const_mul (eta₁ / R)
    refine hsub.congr fun t ↦ ?_
    rw [dmB₁_def]; dsimp only
    rw [show dmL mu₁ mu₂ eta₁ eta₂ = L from rfl, show dmR mu₁ mu₂ eta₁ eta₂ = R from rfl]
    simp only [hR0, ↓reduceIte]
    rw [show Real.exp (-((L - R) / 2 * t)) = Real.exp ((-L + R) / 2 * t) by congr 1; ring,
      show Real.exp (-((L + R) / 2 * t)) = Real.exp ((-L - R) / 2 * t) by congr 1; ring]
    linear_combination -(eta₁ / R) * exp_half_mul L R t + eta₁ / R * exp_half_sub L R t

/-- Long-time extinction limit: when $\mu_1, \mu_2 > 0$, the extinction probability converges to
`1` as $t \to \infty$. -/
theorem IsBirthDeathMigrationProcess.tendsto_prob_extinction_deathMigration_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 < mu₁) (hm₂ : 0 < mu₂) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    Tendsto (fun t ↦ P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0}) atTop (𝓝 1) := by
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_dmA₁_atTop hm₁ hm₂ he₁ he₂)).sub
    (tendsto_dmB₁_atTop hm₁ hm₂ he₁ he₂)).pow n₁
  have h2 := ((tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_dmB₁_atTop hm₂ hm₁ he₂ he₁)).sub
    (tendsto_dmA₁_atTop hm₂ hm₁ he₂ he₁)).pow n₂
  have hm_mul := h1.mul h2
  simp only [sub_zero, one_pow, mul_one] at hm_mul
  refine hm_mul.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hsw := dmA₂_and_dmB₂_eq_swap (mu₁ := mu₁) (mu₂ := mu₂) he₁ he₂ t
  rw [hP.prob_extinction_deathMigration hm₁.le hm₂.le he₁ he₂ ht, hsw.1, hsw.2]

/-- Under equal death rates $\mu_1 = \mu_2 = \mu$, $A_1(t) + B_1(t) = e^{-\mu t}$ for all
$t \in \mathbb{R}$. -/
lemma dmA₁_add_dmB₁_eq_exp_of_eq (mu : ℝ) {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂)
    (t : ℝ) :
    dmA₁ mu mu eta₁ eta₂ t + dmB₁ mu mu eta₁ eta₂ t = Real.exp (-(mu * t)) := by
  let f : ℝ → ℝ := fun τ ↦ dmA₁ mu mu eta₁ eta₂ τ + dmB₁ mu mu eta₁ eta₂ τ
  let g : ℝ → ℝ := fun τ ↦ f τ * Real.exp (mu * τ)
  have hfd : ∀ τ, HasDerivAt f (-mu * f τ) τ := fun τ ↦
    ((hasDerivAt_dmA₁ he₁ he₂ τ).add (hasDerivAt_dmB₁ he₁ he₂ τ)).congr_deriv (by dsimp [f]; ring)
  have hgd : ∀ τ, HasDerivAt g 0 τ := fun τ ↦
    ((hfd τ).mul (hasDerivAt_exp_lin mu τ)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hgd τ).differentiableAt)
    (fun τ ↦ (hgd τ).deriv) t 0
  have hf0 : f 0 = 1 := by simp [f]
  have h0 : f t * Real.exp (mu * t) = 1 := by simpa [g, hf0] using hconst
  calc f t = f t * Real.exp (mu * t) * Real.exp (-(mu * t)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (-(mu * t)) := by rw [h0, one_mul]

private lemma dmA₂_add_dmB₂_eq_exp_of_eq (mu : ℝ) {eta₁ eta₂ : ℝ} (he₁ : 0 ≤ eta₁)
    (he₂ : 0 ≤ eta₂) (t : ℝ) :
    dmA₂ mu mu eta₁ eta₂ t + dmB₂ mu mu eta₁ eta₂ t = Real.exp (-(mu * t)) := by
  have hsw := dmA₂_and_dmB₂_eq_swap (mu₁ := mu) (mu₂ := mu) he₁ he₂ t
  rw [hsw.1, hsw.2, add_comm]; exact dmA₁_add_dmB₁_eq_exp_of_eq mu he₂ he₁ t

/-- **Equal-death extinction probability `(3.26)`**: when $\mu_1 = \mu_2 = \mu \ge 0$,
$P\{N_1(t) = 0, N_2(t) = 0\} = (1 - e^{-\mu t})^{n_1 + n_2}$ for all $t \ge 0$. -/
theorem IsBirthDeathMigrationProcess.prob_extinction_deathMigration_eq_deaths
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu) (fun _ ↦ mu) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm : 0 ≤ mu) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} = (1 - Real.exp (-(mu * t))) ^ (n₁ + n₂) := by
  rw [hP.prob_extinction_deathMigration hm hm he₁ he₂ ht, sub_sub, sub_sub,
    dmA₁_add_dmB₁_eq_exp_of_eq mu he₁ he₂ t, dmA₂_add_dmB₂_eq_exp_of_eq mu he₁ he₂ t, pow_add]

/-- **Expected extinction time `(3.27)`**: when $\mu_1 = \mu_2 = \mu > 0$ and $n_1 + n_2 \ge 1$,
$\int_0^\infty t \frac{d}{dt} P\{N_1(t) = 0, N_2(t) = 0\}\,dt = \frac{H_{n_1 + n_2}}{\mu}$. -/
theorem IsBirthDeathMigrationProcess.integral_extinctionTime_deathMigration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu) (fun _ ↦ mu) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm : 0 < mu) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (hn : 1 ≤ n₁ + n₂) :
    ∫ t in Ioi (0 : ℝ), t * deriv (fun τ ↦ P.real {ω | N₁ τ ω = 0 ∧ N₂ τ ω = 0}) t =
      (harmonic (n₁ + n₂) : ℝ) / mu := by
  have heq : EqOn (fun τ ↦ P.real {ω | N₁ τ ω = 0 ∧ N₂ τ ω = 0})
      (fun τ ↦ (1 - Real.exp (-(mu * τ))) ^ (n₁ + n₂)) (Ioi 0) := fun t ht ↦
    hP.prob_extinction_deathMigration_eq_deaths hm.le he₁ he₂ ht.le
  have hd : ∀ t ∈ Ioi (0 : ℝ), deriv (fun τ ↦ P.real {ω | N₁ τ ω = 0 ∧ N₂ τ ω = 0}) t =
      (n₁ + n₂ : ℝ) * mu * Real.exp (-(mu * t)) * (1 - Real.exp (-(mu * t))) ^ (n₁ + n₂ - 1) := by
    intro t (ht : 0 < t)
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-(mu * τ))) (-mu * Real.exp (-(mu * t))) t :=
      ((hasDerivAt_exp_lin (-mu) t).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by dsimp only; rw [neg_mul])).congr_deriv
        (by simp only [neg_mul])
    have hfn : HasDerivAt (fun τ ↦ (1 - Real.exp (-(mu * τ))) ^ (n₁ + n₂))
        (((n₁ + n₂ : ℕ) : ℝ) * (1 - Real.exp (-(mu * t))) ^ (n₁ + n₂ - 1) *
          (0 - -(mu * Real.exp (-(mu * t))))) t :=
      ((hasDerivAt_pow (n₁ + n₂) _).comp t
        ((hasDerivAt_const t 1).sub hexp_d)).congr_deriv (by simp only [Pi.sub_apply]; ring)
    have hloc : (fun τ ↦ P.real {ω | N₁ τ ω = 0 ∧ N₂ τ ω = 0}) =ᶠ[𝓝 t]
        fun τ ↦ (1 - Real.exp (-(mu * τ))) ^ (n₁ + n₂) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ heq hτ
    rw [hloc.deriv_eq, hfn.deriv]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hd t ht]]
  simpa [Nat.cast_add] using integral_Ioi_death_extinction_time hn hm

/-- **Survival-function integral** for the extinction time when $\mu_1 = \mu_2 = \mu > 0$:
$\int_0^\infty (1 - P\{N_1(t) = 0, N_2(t) = 0\})\,dt = \frac{H_{n_1 + n_2}}{\mu}$. -/
theorem IsBirthDeathMigrationProcess.integral_survival_deathMigration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu) (fun _ ↦ mu) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm : 0 < mu) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) :
    ∫ t in Ioi (0 : ℝ), (1 - P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0}) =
      (harmonic (n₁ + n₂) : ℝ) / mu := by
  by_cases hn0 : n₁ + n₂ = 0
  · have hz : EqOn (fun t ↦ 1 - P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0}) 0 (Ioi 0) :=
      fun t ht ↦ by
        simp [hP.prob_extinction_deathMigration_eq_deaths hm.le he₁ he₂ ht.le, hn0]
    rw [setIntegral_congr_fun measurableSet_Ioi hz, hn0]; simp
  · let n := n₁ + n₂
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hexp : ∀ t : ℝ, 1 - (1 - Real.exp (-(mu * t))) ^ n =
        ∑ k ∈ Finset.Icc 1 n, (-(Nat.choose n k : ℝ) * (-1 : ℝ) ^ k) *
          Real.exp (-((k : ℝ) * mu) * t) := by
      intro t
      rw [show (1 : ℝ) - Real.exp (-(mu * t)) = -Real.exp (-(mu * t)) + 1 by ring, add_pow,
        Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      simp only [pow_zero, Nat.choose_zero_right, one_pow, mul_one, Nat.cast_one, hIco]
      rw [show (1 : ℝ) - (1 + ∑ k ∈ Finset.Icc 1 n,
            (-Real.exp (-(mu * t))) ^ k * (n.choose k : ℝ)) =
          -(∑ k ∈ Finset.Icc 1 n,
            (-Real.exp (-(mu * t))) ^ k * (n.choose k : ℝ)) by ring,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_eq_neg_one_mul (Real.exp _), mul_pow, ← Real.exp_nat_mul,
        show (k : ℝ) * -(mu * t) = -((k : ℝ) * mu) * t by ring]
      ring
    have hint : ∀ k ∈ Finset.Icc 1 n,
        IntegrableOn (fun t : ℝ ↦ (-(Nat.choose n k : ℝ) * (-1 : ℝ) ^ k) *
          Real.exp (-((k : ℝ) * mu) * t)) (Ioi 0) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (integrableOn_exp_mul_Ioi (a := -((k : ℝ) * mu))
        (neg_lt_zero.mpr (mul_pos hk_pos hm)) 0).const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [hP.prob_extinction_deathMigration_eq_deaths hm.le he₁ he₂ ht.le, hexp t],
      integral_finsetSum (Finset.Icc 1 n) hint]
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        ∫ t in Ioi (0 : ℝ), (-(Nat.choose n k : ℝ) * (-1 : ℝ) ^ k) *
          Real.exp (-((k : ℝ) * mu) * t) =
          -((Nat.choose n k : ℝ) * (-1 : ℝ) ^ k / (k : ℝ)) / mu := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      rw [integral_const_mul,
        integral_exp_mul_Ioi (a := -((k : ℝ) * mu)) (neg_lt_zero.mpr (mul_pos hk_pos hm)) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [hm.ne', hk_pos.ne']
    have hhar := sum_Icc_choose_neg_one_div_eq_neg_harmonic_real n
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib, hhar, neg_neg]

/-- **Independent-maximum law (Remark 3.2)**: when $\mu_1 = \mu_2 = \mu \ge 0$, the extinction
probability $P\{N_1(t) = 0, N_2(t) = 0\}$ equals $Q\{\max(T_1, T_2) \le t\}$ for independent
extinction times $T_1, T_2$ of linear death processes with initial sizes $m_1 + m_2 = n_1 + n_2$. -/
theorem IsBirthDeathMigrationProcess.prob_extinction_eq_max_indep_death
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ m₁ m₂ : ℕ} {mu eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu) (fun _ ↦ mu) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm : 0 ≤ mu) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (hm_sum : m₁ + m₂ = n₁ + n₂)
    {T₁ T₂ : Ω' → ℝ} (hind : IndepFun T₁ T₂ Q) {t : ℝ} (ht : 0 ≤ t)
    (hT₁ : Q.real {ω' | T₁ ω' ≤ t} = (1 - Real.exp (-(mu * t))) ^ m₁)
    (hT₂ : Q.real {ω' | T₂ ω' ≤ t} = (1 - Real.exp (-(mu * t))) ^ m₂) :
    P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} = Q.real {ω' | max (T₁ ω') (T₂ ω') ≤ t} := by
  have hinter : {ω' | max (T₁ ω') (T₂ ω') ≤ t} = T₁ ⁻¹' Iic t ∩ T₂ ⁻¹' Iic t := by
    ext ω'; simp [max_le_iff]
  have hindm :=
    hind.measure_inter_preimage_eq_mul (Iic t) (Iic t) measurableSet_Iic measurableSet_Iic
  rw [hinter]; nth_rw 2 [measureReal_def]
  rw [hindm, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    show T₁ ⁻¹' Iic t = {ω' | T₁ ω' ≤ t} from rfl,
    show T₂ ⁻¹' Iic t = {ω' | T₂ ω' ≤ t} from rfl, hT₁, hT₂, ← pow_add, hm_sum,
    hP.prob_extinction_deathMigration_eq_deaths hm he₁ he₂ ht]

/-- First-passage time $T_k(\omega) = \inf\{t > 0 : N_1(t, \omega) + N_2(t, \omega) \le k\}$
valued in `EReal` (returning `⊤` if total population never drops to $\le k$). -/
def dmHittingTime {Ω : Type*} (N₁ N₂ : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) : EReal :=
  sInf {s : EReal | 0 < s.toReal ∧ N₁ s.toReal ω + N₂ s.toReal ω ≤ k}

/-- Definitional unfolding of `dmHittingTime`. -/
lemma dmHittingTime_def {Ω : Type*} (N₁ N₂ : ℝ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    dmHittingTime N₁ N₂ k ω =
      sInf {s : EReal | 0 < s.toReal ∧ N₁ s.toReal ω + N₂ s.toReal ω ≤ k} := by rfl

/-- Pathwise characterization of `{T_k > t}` for right-continuous nonincreasing total population:
for $t \ge 0$, $T_k(\omega) > t$ iff $N_1(t, \omega) + N_2(t, \omega) > k$. -/
theorem hittingTime_gt_iff_lt_total {Ω : Type*} {N₁ N₂ : ℝ → Ω → ℕ} {k : ℕ} {ω : Ω} {t : ℝ}
    (ht : 0 ≤ t) (hanti : AntitoneOn (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici 0))
    (hrc : ContinuousWithinAt (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici t) t) :
    (t : EReal) < dmHittingTime N₁ N₂ k ω ↔ k < N₁ t ω + N₂ t ω := by
  let S : Set EReal := {s : EReal | 0 < s.toReal ∧ N₁ s.toReal ω + N₂ s.toReal ω ≤ k}
  rw [dmHittingTime_def]
  constructor
  · intro hlt; by_contra hle; rw [not_lt] at hle
    have hupper : ∀ r : ℝ, t < r → sInf S ≤ (r : EReal) := fun r hr ↦ sInf_le ⟨by
      rw [EReal.toReal_coe]; exact ht.trans_lt hr, by
      rw [EReal.toReal_coe]; exact (hanti ht (ht.trans hr.le) hr.le).trans hle⟩
    have hle_t : sInf S ≤ (t : EReal) := by
      cases hx : sInf S using EReal.rec with
      | bot => exact bot_le
      | top =>
        exact absurd (hx ▸ hupper (t + 1) (by linarith))
          (not_le_of_gt (EReal.coe_lt_top (t + 1)))
      | coe a =>
        by_contra hta; rw [not_le, EReal.coe_lt_coe_iff] at hta
        have hmid := hx ▸ hupper ((t + a) / 2) (by linarith)
        rw [EReal.coe_le_coe_iff] at hmid; linarith
    exact not_lt_of_ge hle_t hlt
  · intro hgt
    have hev : {r : ℝ | N₁ r ω + N₂ r ω = N₁ t ω + N₂ t ω} ∈ 𝓝[Ici t] t := by
      have hopen : IsOpen ({N₁ t ω + N₂ t ω} : Set ℕ) := isOpen_discrete _
      exact hrc.eventually (hopen.mem_nhds (Set.mem_singleton _))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hlb : ((t + δ / 2 : ℝ) : EReal) ≤ sInf S := le_sInf fun s hs ↦ by
      have hs_ne_bot : s ≠ ⊥ := fun h ↦ by simp [S, h] at hs
      have hs_ne_top : s ≠ ⊤ := fun h ↦ by simp [S, h] at hs
      have hs_eq : (s.toReal : EReal) = s := EReal.coe_toReal hs_ne_top hs_ne_bot
      rw [← hs_eq, EReal.coe_le_coe_iff]; by_contra hslt; rw [not_le] at hslt
      rcases lt_or_ge s.toReal t with hst | hts
      · have ha := hanti hs.1.le ht hst.le; dsimp only at ha; have hs2 := hs.2; omega
      · have hmem : s.toReal ∈ Metric.ball t δ ∩ Ici t :=
          ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]; linarith,
            hts⟩
        have heq : N₁ s.toReal ω + N₂ s.toReal ω = N₁ t ω + N₂ t ω := hδ hmem
        have hs2 := hs.2; omega
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hlb

/-- **First-passage generating function `(3.29)`**: for right-continuous nonincreasing total
population, $\sum_{k=0}^{n_1 + n_2} u^k P\{T_k > t\} = \frac{1 - G(t, u, u)}{1 - u}$ for all
$t \ge 0$ and $u \ne 1$. -/
theorem IsBirthDeathMigrationProcess.sum_firstPassage_deathMigration_pgf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (hanti : ∀ᵐ ω ∂P, AntitoneOn (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici 0))
    {t u : ℝ} (ht : 0 ≤ t) (hu : u ≠ 1)
    (hrc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici t) t) :
    ∑ k ∈ Finset.range (n₁ + n₂ + 1), u ^ k * P.real {ω | (t : EReal) < dmHittingTime N₁ N₂ k ω} =
      (1 - bdmPGF P N₁ N₂ t u u) / (1 - u) := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  let M := n₁ + n₂
  have hM := hP.ae_add_le_of_zero_birth (fun _ _ ↦ hm₁) (fun _ _ ↦ hm₂) ht
  have hae_hit : ∀ k : ℕ, P.real {ω | (t : EReal) < dmHittingTime N₁ N₂ k ω} =
      P.real {ω | k < N₁ t ω + N₂ t ω} := fun k ↦ measureReal_congr (by
    filter_upwards [hanti, hrc] with ω hωa hωc
    exact hittingTime_gt_iff_lt_total ht hωa hωc)
  have htot : ∀ k : ℕ, P.real {ω | k < N₁ t ω + N₂ t ω} =
      ∑ m ∈ Finset.range (M + 1), if k < m then P.real {ω | N₁ t ω + N₂ t ω = m} else 0 := by
    intro k
    have hunion : {ω | k < N₁ t ω + N₂ t ω} =ᵐ[P]
        ⋃ m ∈ (Finset.range (M + 1)).filter (k < ·), {ω | N₁ t ω + N₂ t ω = m} := by
      filter_upwards [hM] with ω hω
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun hk ↦ ⟨N₁ t ω + N₂ t ω, ⟨by omega, hk⟩, rfl⟩, fun ⟨_, ⟨_, hk⟩, heq⟩ ↦ heq ▸ hk⟩
    have hdisj : Set.Pairwise (↑((Finset.range (M + 1)).filter (k < ·)) : Set ℕ)
        (fun a b ↦ Disjoint {ω | N₁ t ω + N₂ t ω = a} {ω | N₁ t ω + N₂ t ω = b}) :=
      fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
    rw [measureReal_congr hunion, measureReal_biUnion_finset hdisj fun m _ ↦
      (hm.1.add hm.2) (measurableSet_singleton m), Finset.sum_filter]
  have hpgf : ∀ x : ℝ, bdmPGF P N₁ N₂ t x x =
      ∑ m ∈ Finset.range (M + 1), x ^ m * P.real {ω | N₁ t ω + N₂ t ω = m} := by
    intro x
    have huniv : (Set.univ : Set Ω) =ᵐ[P] ⋃ m ∈ Finset.range (M + 1), {ω | N₁ t ω + N₂ t ω = m} :=
      (by filter_upwards [hM] with ω hω
          simp only [mem_univ, mem_iUnion, Finset.mem_range, true_iff]
          exact ⟨N₁ t ω + N₂ t ω, by omega, rfl⟩)
    have hdisj : Set.Pairwise (↑(Finset.range (M + 1)) : Set ℕ)
        (fun a b ↦ Disjoint {ω | N₁ t ω + N₂ t ω = a} {ω | N₁ t ω + N₂ t ω = b}) :=
      fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
    have hm_set : ∀ m, MeasurableSet {ω | N₁ t ω + N₂ t ω = m} := fun m ↦
      (hm.1.add hm.2) (measurableSet_singleton m)
    have heq : (fun ω ↦ x ^ N₁ t ω * x ^ N₂ t ω) = fun ω ↦ x ^ (N₁ t ω + N₂ t ω) :=
      funext fun _ ↦ (pow_add _ _ _).symm
    have hint : Integrable (fun ω ↦ x ^ (N₁ t ω + N₂ t ω)) P :=
      (integrable_const ((max |x| 1) ^ M)).mono'
        (Measurable.of_discrete.comp (hm.1.add hm.2)).aestronglyMeasurable
        (by filter_upwards [hM] with ω hω
            rw [Real.norm_eq_abs, abs_pow]
            exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _).trans
              (pow_le_pow_right₀ (le_max_right _ _) hω))
    rw [bdmPGF_def, heq, ← setIntegral_univ, setIntegral_congr_set huniv,
      integral_biUnion_finset (Finset.range (M + 1)) (fun m _ ↦ hm_set m) hdisj
        fun _ _ ↦ hint.integrableOn]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconst : EqOn (fun ω ↦ x ^ (N₁ t ω + N₂ t ω)) (fun _ ↦ x ^ m)
        {ω | N₁ t ω + N₂ t ω = m} := fun ω (hω : N₁ t ω + N₂ t ω = m) ↦ by
      dsimp only; rw [hω]
    rw [setIntegral_congr_fun (hm_set m) hconst, setIntegral_const, smul_eq_mul, mul_comm]
  have h1 : (1 : ℝ) = ∑ m ∈ Finset.range (M + 1), P.real {ω | N₁ t ω + N₂ t ω = m} := by
    have h0 := hpgf 1
    rw [bdmPGF_def] at h0
    simpa only [one_pow, one_mul, integral_const, probReal_univ, one_smul] using h0
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [hae_hit k, htot k, Finset.mul_sum]]
  rw [Finset.sum_comm]
  have hswap : ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
      u ^ k * (if k < m then P.real {ω | N₁ t ω + N₂ t ω = m} else 0) =
      ∑ m ∈ Finset.range (M + 1),
        ((1 - u ^ m) / (1 - u)) * P.real {ω | N₁ t ω + N₂ t ω = m} := by
    refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
    have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
    have hsplit : ∑ k ∈ Finset.range (M + 1),
        u ^ k * (if k < m then P.real {ω | N₁ t ω + N₂ t ω = m} else 0) =
        (∑ k ∈ Finset.range m, u ^ k) * P.real {ω | N₁ t ω + N₂ t ω = m} := by
      simp_rw [mul_ite, mul_zero, ← Finset.sum_filter,
        show (Finset.range (M + 1)).filter (· < m) = Finset.range m by ext k; simp; omega,
        Finset.sum_mul]
    rw [hsplit, geom_sum_eq hu, show (u ^ m - 1) / (u - 1) = (1 - u ^ m) / (1 - u) by
      have : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
      field_simp [sub_ne_zero.mpr hu, this]; ring]
  rw [hswap, hpgf u]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, one_mul, Finset.sum_sub_distrib, h1]

/-- Specialization of `(3.29)` at $u = 0$ (repairing line 694): the $u = 0$ evaluation equals
$P\{T_0 > t\} = 1 - P\{N_1(t) = 0, N_2(t) = 0\}$. -/
theorem IsBirthDeathMigrationProcess.sum_firstPassage_deathMigration_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hanti : ∀ᵐ ω ∂P, AntitoneOn (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hrc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici t) t) :
    P.real {ω | (t : EReal) < dmHittingTime N₁ N₂ 0 ω} =
      1 - P.real {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  have hmk : MeasurableSet {ω | (0 : ℕ) < N₁ t ω + N₂ t ω} :=
    (hm.1.add hm.2) measurableSet_Ioi
  have hae : ({ω | (t : EReal) < dmHittingTime N₁ N₂ 0 ω} : Set Ω) =ᵐ[P]
      {ω | (0 : ℕ) < N₁ t ω + N₂ t ω} := by
    filter_upwards [hanti, hrc] with ω hωa hωc
    exact hittingTime_gt_iff_lt_total ht hωa hωc
  have hcompl : {ω | N₁ t ω = 0 ∧ N₂ t ω = 0} = {ω | (0 : ℕ) < N₁ t ω + N₂ t ω}ᶜ := by
    ext ω; simp
  rw [measureReal_congr hae, hcompl, measureReal_compl hmk, probReal_univ]; ring

/-- Limit of `(3.29)` as $u \to 1$ (repairing line 694): $\frac{1 - G(t, u, u)}{1 - u}$ tends to
$\sum_{k=0}^{n_1 + n_2} P\{T_k > t\} = \mathbb{E}[N_1(t) + N_2(t)]$. -/
theorem IsBirthDeathMigrationProcess.tendsto_firstPassage_deathMigration_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂)
    (hanti : ∀ᵐ ω ∂P, AntitoneOn (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hrc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun τ ↦ N₁ τ ω + N₂ τ ω) (Ici t) t) :
    Tendsto (fun u ↦ (1 - bdmPGF P N₁ N₂ t u u) / (1 - u)) (𝓝[≠] (1 : ℝ))
      (𝓝 (∑ k ∈ Finset.range (n₁ + n₂ + 1),
        P.real {ω | (t : EReal) < dmHittingTime N₁ N₂ k ω})) := by
  let poly : ℝ → ℝ := fun u ↦ ∑ k ∈ Finset.range (n₁ + n₂ + 1),
    u ^ k * P.real {ω | (t : EReal) < dmHittingTime N₁ N₂ k ω}
  have hcont : Continuous poly := continuous_finsetSum _ fun k _ ↦
    (continuous_pow k).mul continuous_const
  have hev : (fun u ↦ (1 - bdmPGF P N₁ N₂ t u u) / (1 - u)) =ᶠ[𝓝[≠] (1 : ℝ)] poly := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 1)
    exact (hP.sum_firstPassage_deathMigration_pgf hm₁ hm₂ hanti ht hu hrc).symm
  simpa [poly] using (hcont.continuousAt (x := (1 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds).congr'
    hev.symm

end Remark3_2

/-! ### 2. Remark 3.3: Symmetric Death Rates, Balanced Rates, and Non-Homogeneous Case -/

section Remark3_3

/-- **Symmetric death rates `(3.30)`** (repairing exponent $n_2$ on the second factor): when
$\mu_1 = \mu_2 = \mu \ge 0$ and $\eta_1 + \eta_2 > 0$, the joint PGF simplifies to exponential
weights with decay rates $\mu$ and $\eta_1 + \eta_2$. -/
theorem IsBirthDeathMigrationProcess.bdmPGF_deathMigration_symm_death
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu) (fun _ ↦ mu) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm : 0 ≤ mu) (he₁ : 0 ≤ eta₁) (he₂ : 0 ≤ eta₂) (hsum : 0 < eta₁ + eta₂)
    {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    bdmPGF P N₁ N₂ t u v =
      (1 - Real.exp (-(mu * t)) / (eta₁ + eta₂) *
          ((1 - u) * (eta₂ + eta₁ * Real.exp (-((eta₁ + eta₂) * t))) +
            (1 - v) * eta₁ * (1 - Real.exp (-((eta₁ + eta₂) * t))))) ^ n₁ *
        (1 - Real.exp (-(mu * t)) / (eta₁ + eta₂) *
          ((1 - u) * eta₂ * (1 - Real.exp (-((eta₁ + eta₂) * t))) +
            (1 - v) * (eta₁ + eta₂ * Real.exp (-((eta₁ + eta₂) * t))))) ^ n₂ := by
  have hR_eq : dmR mu mu eta₁ eta₂ = eta₁ + eta₂ := by
    rw [dmR_def, dmM_def]
    have hsq : (mu - mu + eta₁ - eta₂) ^ 2 + 4 * eta₁ * eta₂ = (eta₁ + eta₂) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hsum.le]
  have hR_pos : 0 < dmR mu mu eta₁ eta₂ := hR_eq ▸ hsum
  have hexp_l : Real.exp (-(mu + mu + eta₁ + eta₂) * t / 2) =
      Real.exp (-(mu * t)) * Real.exp (-((eta₁ + eta₂) * t) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_p : Real.exp ((eta₁ + eta₂) * t / 2) = Real.exp (((eta₁ + eta₂) * t) / 2) := by
    congr 1
  have hexp_m : Real.exp (-(eta₁ + eta₂) * t / 2) = Real.exp (-((eta₁ + eta₂) * t) / 2) := by
    congr 1; ring
  have h1 : Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (((eta₁ + eta₂) * t) / 2) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  have h2 : Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (-((eta₁ + eta₂) * t) / 2) =
      Real.exp (-((eta₁ + eta₂) * t)) := by rw [← Real.exp_add]; congr 1; ring
  have hA1 : dmA₁ mu mu eta₁ eta₂ t =
      Real.exp (-(mu * t)) / (eta₁ + eta₂) * (eta₂ + eta₁ * Real.exp (-((eta₁ + eta₂) * t))) := by
    rw [dmA₁_of_pos hR_pos t, hR_eq, dmL_def, dmM_def, hexp_l, hexp_p, hexp_m]
    calc Real.exp (-(mu * t)) * Real.exp (-((eta₁ + eta₂) * t) / 2) / (2 * (eta₁ + eta₂)) *
            ((eta₁ + eta₂ - (mu - mu + eta₁ - eta₂)) * Real.exp (((eta₁ + eta₂) * t) / 2) +
              (eta₁ + eta₂ + (mu - mu + eta₁ - eta₂)) * Real.exp (-((eta₁ + eta₂) * t) / 2))
        = Real.exp (-(mu * t)) / (2 * (eta₁ + eta₂)) *
            (2 * eta₂ * (Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (((eta₁ + eta₂) * t) / 2)) +
              2 * eta₁ * (Real.exp (-((eta₁ + eta₂) * t) / 2) *
                Real.exp (-((eta₁ + eta₂) * t) / 2))) := by ring
      _ = Real.exp (-(mu * t)) / (eta₁ + eta₂) *
            (eta₂ + eta₁ * Real.exp (-((eta₁ + eta₂) * t))) := by
          rw [h1, h2]; field_simp [hsum.ne']
  have hB1 : dmB₁ mu mu eta₁ eta₂ t =
      Real.exp (-(mu * t)) / (eta₁ + eta₂) * eta₁ * (1 - Real.exp (-((eta₁ + eta₂) * t))) := by
    rw [dmB₁_of_pos hR_pos t, hR_eq, dmL_def, hexp_l, hexp_p, hexp_m]
    calc Real.exp (-(mu * t)) * Real.exp (-((eta₁ + eta₂) * t) / 2) / (eta₁ + eta₂) * eta₁ *
            (Real.exp (((eta₁ + eta₂) * t) / 2) - Real.exp (-((eta₁ + eta₂) * t) / 2))
        = Real.exp (-(mu * t)) / (eta₁ + eta₂) * eta₁ *
            (Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (((eta₁ + eta₂) * t) / 2) -
              Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (-((eta₁ + eta₂) * t) / 2)) := by ring
      _ = Real.exp (-(mu * t)) / (eta₁ + eta₂) * eta₁ *
            (1 - Real.exp (-((eta₁ + eta₂) * t))) := by rw [h1, h2]
  have hA2 : dmA₂ mu mu eta₁ eta₂ t =
      Real.exp (-(mu * t)) / (eta₁ + eta₂) * eta₂ * (1 - Real.exp (-((eta₁ + eta₂) * t))) := by
    rw [dmA₂_of_pos hR_pos t, hR_eq, dmL_def, hexp_l, hexp_p, hexp_m]
    calc Real.exp (-(mu * t)) * Real.exp (-((eta₁ + eta₂) * t) / 2) / (eta₁ + eta₂) * eta₂ *
            (Real.exp (((eta₁ + eta₂) * t) / 2) - Real.exp (-((eta₁ + eta₂) * t) / 2))
        = Real.exp (-(mu * t)) / (eta₁ + eta₂) * eta₂ *
            (Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (((eta₁ + eta₂) * t) / 2) -
              Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (-((eta₁ + eta₂) * t) / 2)) := by ring
      _ = Real.exp (-(mu * t)) / (eta₁ + eta₂) * eta₂ *
            (1 - Real.exp (-((eta₁ + eta₂) * t))) := by rw [h1, h2]
  have hB2 : dmB₂ mu mu eta₁ eta₂ t =
      Real.exp (-(mu * t)) / (eta₁ + eta₂) * (eta₁ + eta₂ * Real.exp (-((eta₁ + eta₂) * t))) := by
    rw [dmB₂_of_pos hR_pos t, hR_eq, dmL_def, dmM_def, hexp_l, hexp_p, hexp_m]
    calc Real.exp (-(mu * t)) * Real.exp (-((eta₁ + eta₂) * t) / 2) / (2 * (eta₁ + eta₂)) *
            ((eta₁ + eta₂ + (mu - mu + eta₁ - eta₂)) * Real.exp (((eta₁ + eta₂) * t) / 2) +
              (eta₁ + eta₂ - (mu - mu + eta₁ - eta₂)) * Real.exp (-((eta₁ + eta₂) * t) / 2))
        = Real.exp (-(mu * t)) / (2 * (eta₁ + eta₂)) *
            (2 * eta₁ * (Real.exp (-((eta₁ + eta₂) * t) / 2) * Real.exp (((eta₁ + eta₂) * t) / 2)) +
              2 * eta₂ * (Real.exp (-((eta₁ + eta₂) * t) / 2) *
                Real.exp (-((eta₁ + eta₂) * t) / 2))) := by ring
      _ = Real.exp (-(mu * t)) / (eta₁ + eta₂) *
            (eta₁ + eta₂ * Real.exp (-((eta₁ + eta₂) * t))) := by
          rw [h1, h2]; field_simp [hsum.ne']
  rw [hP.bdmPGF_deathMigration hm hm he₁ he₂ ht u v, hA1, hB1, hA2, hB2]
  congr 2 <;> ring

/-- Under balanced rates $\mu_1 + \eta_1 = \mu_2 + \eta_2$, the asymmetry $M$ vanishes. -/
lemma dmM_eq_zero_of_balanced {mu₁ mu₂ eta₁ eta₂ : ℝ} (hbal : mu₁ + eta₁ = mu₂ + eta₂) :
    dmM mu₁ mu₂ eta₁ eta₂ = 0 := by rw [dmM_def]; linarith

/-- Under balanced rates $\mu_1 + \eta_1 = \mu_2 + \eta_2$, $R = 2\sqrt{\eta_1 \eta_2}$. -/
lemma dmR_eq_of_balanced {mu₁ mu₂ eta₁ eta₂ : ℝ} (hbal : mu₁ + eta₁ = mu₂ + eta₂) :
    dmR mu₁ mu₂ eta₁ eta₂ = 2 * Real.sqrt (eta₁ * eta₂) := by
  rw [dmR_def, dmM_eq_zero_of_balanced hbal, zero_pow two_ne_zero, zero_add,
    show 4 * eta₁ * eta₂ = 2 ^ 2 * (eta₁ * eta₂) by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- **Balanced-rates hyperbolic simplification (Remark 3.3)**: when
$\mu_1 + \eta_1 = \mu_2 + \eta_2$ and $\eta_1, \eta_2 > 0$, the joint PGF expresses via
$\cosh(\sqrt{\eta_1\eta_2}t)$ and $\sinh(\sqrt{\eta_1\eta_2}t)$. -/
theorem IsBirthDeathMigrationProcess.bdmPGF_deathMigration_balanced
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu₁ mu₂ eta₁ eta₂ : ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ mu₁) (fun _ ↦ mu₂) (fun _ ↦ eta₁) (fun _ ↦ eta₂))
    (hm₁ : 0 ≤ mu₁) (hm₂ : 0 ≤ mu₂) (he₁ : 0 < eta₁) (he₂ : 0 < eta₂)
    (hbal : mu₁ + eta₁ = mu₂ + eta₂) {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    bdmPGF P N₁ N₂ t u v =
      (1 - Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
          ((1 - u) * Real.cosh (Real.sqrt (eta₁ * eta₂) * t) +
            (1 - v) * Real.sqrt (eta₁ / eta₂) * Real.sinh (Real.sqrt (eta₁ * eta₂) * t))) ^ n₁ *
        (1 - Real.exp (-dmL mu₁ mu₂ eta₁ eta₂ * t / 2) *
          ((1 - u) * Real.sqrt (eta₂ / eta₁) * Real.sinh (Real.sqrt (eta₁ * eta₂) * t) +
            (1 - v) * Real.cosh (Real.sqrt (eta₁ * eta₂) * t))) ^ n₂ := by
  have hR_eq := dmR_eq_of_balanced hbal
  have hR_pos : 0 < dmR mu₁ mu₂ eta₁ eta₂ :=
    hR_eq ▸ mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))
  have hr1 : 2 * eta₁ / dmR mu₁ mu₂ eta₁ eta₂ = Real.sqrt (eta₁ / eta₂) := by
    have hsq : Real.sqrt eta₁ * Real.sqrt eta₁ = eta₁ := Real.mul_self_sqrt he₁.le
    have hs1 : Real.sqrt eta₁ ≠ 0 := (Real.sqrt_pos.mpr he₁).ne'
    have hs2 : Real.sqrt eta₂ ≠ 0 := (Real.sqrt_pos.mpr he₂).ne'
    rw [hR_eq, mul_div_mul_left _ _ two_ne_zero, Real.sqrt_mul he₁.le, Real.sqrt_div he₁.le,
      div_eq_div_iff (mul_ne_zero hs1 hs2) hs2, ← mul_assoc, hsq]
  have hr2 : 2 * eta₂ / dmR mu₁ mu₂ eta₁ eta₂ = Real.sqrt (eta₂ / eta₁) := by
    have hsq : Real.sqrt eta₂ * Real.sqrt eta₂ = eta₂ := Real.mul_self_sqrt he₂.le
    have hs1 : Real.sqrt eta₁ ≠ 0 := (Real.sqrt_pos.mpr he₁).ne'
    have hs2 : Real.sqrt eta₂ ≠ 0 := (Real.sqrt_pos.mpr he₂).ne'
    rw [hR_eq, mul_div_mul_left _ _ two_ne_zero, Real.sqrt_mul he₁.le, Real.sqrt_div he₂.le,
      div_eq_div_iff (mul_ne_zero hs1 hs2) hs1, mul_left_comm, hsq, mul_comm]
  rw [hP.bdmPGF_deathMigration_cosh_sinh hm₁ hm₂ he₁.le he₂.le hR_pos ht u v,
    dmM_eq_zero_of_balanced hbal, zero_div, zero_mul, sub_zero, add_zero, hr1, hr2, hR_eq,
    show 2 * Real.sqrt (eta₁ * eta₂) * t / 2 = Real.sqrt (eta₁ * eta₂) * t by ring]
  congr 2 <;> ring

/-- Stay probability $\frac{1}{2} e^{-\int_0^t \mu(s)\,ds} (1 + e^{-2\int_0^t \eta(s)\,ds})$ for
the completely symmetric non-homogeneous death-migration process `(3.31)`. -/
def symDeathMigA (mu eta : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-cumulativeRate mu 0 t) * (1 + Real.exp (-2 * cumulativeRate eta 0 t)) / 2

/-- Migration probability $\frac{1}{2} e^{-\int_0^t \mu(s)\,ds} (1 - e^{-2\int_0^t \eta(s)\,ds})$
for the completely symmetric non-homogeneous death-migration process `(3.31)`. -/
def symDeathMigB (mu eta : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-cumulativeRate mu 0 t) * (1 - Real.exp (-2 * cumulativeRate eta 0 t)) / 2

lemma symDeathMigA_def (mu eta : ℝ → ℝ) (t : ℝ) :
    symDeathMigA mu eta t =
      Real.exp (-cumulativeRate mu 0 t) * (1 + Real.exp (-2 * cumulativeRate eta 0 t)) / 2 := by
  rfl
lemma symDeathMigB_def (mu eta : ℝ → ℝ) (t : ℝ) :
    symDeathMigB mu eta t =
      Real.exp (-cumulativeRate mu 0 t) * (1 - Real.exp (-2 * cumulativeRate eta 0 t)) / 2 := by
  rfl
@[simp] lemma symDeathMigA_zero (mu eta : ℝ → ℝ) : symDeathMigA mu eta 0 = 1 := by
  simp [symDeathMigA_def]
@[simp] lemma symDeathMigB_zero (mu eta : ℝ → ℝ) : symDeathMigB mu eta 0 = 0 := by
  simp [symDeathMigB_def]

lemma symDeathMigA_nonneg (mu eta : ℝ → ℝ) (t : ℝ) : 0 ≤ symDeathMigA mu eta t := by
  rw [symDeathMigA_def]; positivity

lemma symDeathMigB_nonneg {eta : ℝ → ℝ} (heta : ∀ τ ≥ 0, 0 ≤ eta τ) (mu : ℝ → ℝ) (t : ℝ) :
    0 ≤ symDeathMigB mu eta t := by
  rw [symDeathMigB_def]
  have hE : 0 ≤ cumulativeRate eta 0 t := cumulativeRate_nonneg_of_nonnegOn heta le_rfl t
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith)))) (by norm_num)

lemma symDeathMigA_add_B (mu eta : ℝ → ℝ) (t : ℝ) :
    symDeathMigA mu eta t + symDeathMigB mu eta t = Real.exp (-cumulativeRate mu 0 t) := by
  rw [symDeathMigA_def, symDeathMigB_def]; ring

lemma symDeathMigA_add_B_le_one {mu : ℝ → ℝ} (hmu : ∀ τ ≥ 0, 0 ≤ mu τ) (eta : ℝ → ℝ) (t : ℝ) :
    symDeathMigA mu eta t + symDeathMigB mu eta t ≤ 1 := by
  rw [symDeathMigA_add_B, Real.exp_le_one_iff, neg_nonpos]
  exact cumulativeRate_nonneg_of_nonnegOn hmu le_rfl t

/-- `Fin 3` standard simplex `(symDeathMigA t, symDeathMigB t, 1 - symDeathMigA t - symDeathMigB t)`
for the non-homogeneous symmetric process `(3.31)`. -/
def symDeathMigSimplex₁ {mu eta : ℝ → ℝ} (hmu : ∀ τ ≥ 0, 0 ≤ mu τ) (heta : ∀ τ ≥ 0, 0 ≤ eta τ)
    (t : ℝ) : Convexity.StdSimplex NNReal (Fin 3) :=
  mkFin3Simplex (symDeathMigA_nonneg mu eta t) (symDeathMigB_nonneg heta mu t)
    (symDeathMigA_add_B_le_one hmu eta t)

/-- Swapped `Fin 3` standard simplex `(symDeathMigB t, symDeathMigA t, ...)` for group 2. -/
def symDeathMigSimplex₂ {mu eta : ℝ → ℝ} (hmu : ∀ τ ≥ 0, 0 ≤ mu τ) (heta : ∀ τ ≥ 0, 0 ≤ eta τ)
    (t : ℝ) : Convexity.StdSimplex NNReal (Fin 3) :=
  mkFin3Simplex (symDeathMigB_nonneg heta mu t) (symDeathMigA_nonneg mu eta t)
    ((add_comm _ _).trans_le (symDeathMigA_add_B_le_one hmu eta t))

@[simp] lemma symDeathMigSimplex₁_weights_zero {mu eta : ℝ → ℝ} (hmu : ∀ τ ≥ 0, 0 ≤ mu τ)
    (heta : ∀ τ ≥ 0, 0 ≤ eta τ) (t : ℝ) :
    ((symDeathMigSimplex₁ hmu heta t).weights 0 : ℝ) = symDeathMigA mu eta t :=
  mkFin3Simplex_weights_zero _ _ _
@[simp] lemma symDeathMigSimplex₁_weights_one {mu eta : ℝ → ℝ} (hmu : ∀ τ ≥ 0, 0 ≤ mu τ)
    (heta : ∀ τ ≥ 0, 0 ≤ eta τ) (t : ℝ) :
    ((symDeathMigSimplex₁ hmu heta t).weights 1 : ℝ) = symDeathMigB mu eta t :=
  mkFin3Simplex_weights_one _ _ _
@[simp] lemma symDeathMigSimplex₂_weights_zero {mu eta : ℝ → ℝ} (hmu : ∀ τ ≥ 0, 0 ≤ mu τ)
    (heta : ∀ τ ≥ 0, 0 ≤ eta τ) (t : ℝ) :
    ((symDeathMigSimplex₂ hmu heta t).weights 0 : ℝ) = symDeathMigB mu eta t :=
  mkFin3Simplex_weights_zero _ _ _
@[simp] lemma symDeathMigSimplex₂_weights_one {mu eta : ℝ → ℝ} (hmu : ∀ τ ≥ 0, 0 ≤ mu τ)
    (heta : ∀ τ ≥ 0, 0 ≤ eta τ) (t : ℝ) :
    ((symDeathMigSimplex₂ hmu heta t).weights 1 : ℝ) = symDeathMigA mu eta t :=
  mkFin3Simplex_weights_one _ _ _

/-- **Non-homogeneous symmetric death-migration PGF `(3.31)`** (repairing stray `t` in the first
factor's exponent): for continuous nonnegative rate functions $\mu, \eta$ on $[0, \infty)$,
$G(t, u, v) = (1 - a(t)(1 - u) - b(t)(1 - v))^{n_1}(1 - b(t)(1 - u) - a(t)(1 - v))^{n_2}$. -/
theorem IsBirthDeathMigrationProcess.bdmPGF_sym_deathMigration
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu eta : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0) mu mu eta eta)
    (hmu_c : ContinuousOn mu (Ici 0)) (heta_c : ContinuousOn eta (Ici 0))
    (hmu : ∀ τ ≥ 0, 0 ≤ mu τ) {t : ℝ} (ht : 0 ≤ t) (u v : ℝ) :
    bdmPGF P N₁ N₂ t u v =
      (1 - symDeathMigA mu eta t * (1 - u) - symDeathMigB mu eta t * (1 - v)) ^ n₁ *
        (1 - symDeathMigB mu eta t * (1 - u) - symDeathMigA mu eta t * (1 - v)) ^ n₂ := by
  let M : ℝ → ℝ := fun s ↦ cumulativeRate mu 0 s
  let E : ℝ → ℝ := fun s ↦ cumulativeRate eta 0 s
  let e₁ : ℝ → ℝ := fun s ↦ Real.exp (-(M t - M s))
  let e₂ : ℝ → ℝ := fun s ↦ Real.exp (-(M t - M s) - 2 * (E t - E s))
  let a : ℝ → ℝ := fun s ↦ (e₁ s + e₂ s) / 2
  let b : ℝ → ℝ := fun s ↦ (e₁ s - e₂ s) / 2
  let U : ℝ → ℝ := fun s ↦ 1 - a s * (1 - u) - b s * (1 - v)
  let V : ℝ → ℝ := fun s ↦ 1 - b s * (1 - u) - a s * (1 - v)
  have hMc : ContinuousOn M (Ici 0) :=
    continuousOn_cumulativeRate fun τ _ ↦ integrableOn_Ioc_of_continuousOn_Ici hmu_c τ
  have hEc : ContinuousOn E (Ici 0) :=
    continuousOn_cumulativeRate fun τ _ ↦ integrableOn_Ioc_of_continuousOn_Ici heta_c τ
  have he1c : ContinuousOn e₁ (Icc 0 t) :=
    ((continuousOn_const.sub (hMc.mono Icc_subset_Ici_self)).neg).rexp
  have he2c : ContinuousOn e₂ (Icc 0 t) :=
    (((continuousOn_const.sub (hMc.mono Icc_subset_Ici_self)).neg).sub
      (continuousOn_const.mul (continuousOn_const.sub (hEc.mono Icc_subset_Ici_self)))).rexp
  have hac : ContinuousOn a (Icc 0 t) := (he1c.add he2c).div_const 2
  have hbc : ContinuousOn b (Icc 0 t) := (he1c.sub he2c).div_const 2
  have hUc : ContinuousOn U (Icc 0 t) :=
    (continuousOn_const.sub (hac.mul_const _)).sub (hbc.mul_const _)
  have hVc : ContinuousOn V (Icc 0 t) :=
    (continuousOn_const.sub (hbc.mul_const _)).sub (hac.mul_const _)
  have hde1 : ∀ s ∈ Ico 0 t, HasDerivWithinAt e₁ (mu s * e₁ s) (Ici s) s := fun s hs ↦ by
    have hM_d := (hasDerivWithinAt_cumulativeRate hmu_c hs.1).const_sub (M t) |>.neg
    exact ((Real.hasDerivAt_exp _).comp_hasDerivWithinAt s hM_d).congr_deriv
      (by dsimp [M, e₁]; ring)
  have hde2 : ∀ s ∈ Ico 0 t, HasDerivWithinAt e₂ ((mu s + 2 * eta s) * e₂ s) (Ici s) s :=
    fun s hs ↦ by
      have hM_d := (hasDerivWithinAt_cumulativeRate hmu_c hs.1).const_sub (M t) |>.neg
      have hE_d := ((hasDerivWithinAt_cumulativeRate heta_c hs.1).const_sub (E t)).const_mul 2
      exact ((Real.hasDerivAt_exp _).comp_hasDerivWithinAt s (hM_d.sub hE_d)).congr_deriv
        (by dsimp [M, E, e₂]; ring)
  have hda : ∀ s ∈ Ico 0 t, HasDerivWithinAt a (mu s * a s + eta s * (a s - b s)) (Ici s) s :=
    fun s hs ↦ (((hde1 s hs).add (hde2 s hs)).div_const 2).congr_deriv (by dsimp [a, b]; ring)
  have hdb : ∀ s ∈ Ico 0 t, HasDerivWithinAt b (mu s * b s - eta s * (a s - b s)) (Ici s) s :=
    fun s hs ↦ (((hde1 s hs).sub (hde2 s hs)).div_const 2).congr_deriv (by dsimp [a, b]; ring)
  have hdU : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt U (-(mu s * (1 - U s) + eta s * (V s - U s))) (Ici s) s := fun s hs ↦
    (((hasDerivWithinAt_const s (Ici s) 1).sub ((hda s hs).mul_const (1 - u))).sub
      ((hdb s hs).mul_const (1 - v))).congr_deriv (by dsimp [U, V]; ring)
  have hdV : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt V (-(mu s * (1 - V s) + eta s * (U s - V s))) (Ici s) s := fun s hs ↦
    (((hasDerivWithinAt_const s (Ici s) 1).sub ((hdb s hs).mul_const (1 - u))).sub
      ((hda s hs).mul_const (1 - v))).congr_deriv (by dsimp [U, V]; ring)
  have hUt : U t = u := by dsimp [U, a, b, e₁, e₂]; simp
  have hVt : V t = v := by dsimp [V, a, b, e₁, e₂]; simp
  have ha0 : a 0 = symDeathMigA mu eta t := by
    dsimp [a, e₁, e₂, M, E]; rw [symDeathMigA_def, cumulativeRate_self, cumulativeRate_self]
    simp only [sub_zero]
    rw [show -cumulativeRate mu 0 t - 2 * cumulativeRate eta 0 t =
      -cumulativeRate mu 0 t + (-2 * cumulativeRate eta 0 t) by ring, Real.exp_add]; ring
  have hb0 : b 0 = symDeathMigB mu eta t := by
    dsimp [b, e₁, e₂, M, E]; rw [symDeathMigB_def, cumulativeRate_self, cumulativeRate_self]
    simp only [sub_zero]
    rw [show -cumulativeRate mu 0 t - 2 * cumulativeRate eta 0 t =
      -cumulativeRate mu 0 t + (-2 * cumulativeRate eta 0 t) by ring, Real.exp_add]; ring
  simpa [U, V, ha0, hb0] using bdmPGF_eq_of_characteristic hP hmu hmu ht hUc hVc hUt hVt hdU hdV

/-- **Non-homogeneous multinomial decomposition (Remark 3.3)**: Theorem 3.1 extends to the
completely symmetric time-inhomogeneous death-migration process `(3.31)`. -/
theorem IsBirthDeathMigrationProcess.identDistrib_sym_deathMigration_multinomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N₁ N₂ : ℝ → Ω → ℕ} {n₁ n₂ : ℕ}
    {mu eta : ℝ → ℝ}
    (hP : IsBirthDeathMigrationProcess P N₁ N₂ n₁ n₂ (fun _ ↦ 0) (fun _ ↦ 0) mu mu eta eta)
    (hmu_c : ContinuousOn mu (Ici 0)) (heta_c : ContinuousOn eta (Ici 0))
    (hmu : ∀ τ ≥ 0, 0 ≤ mu τ) (heta : ∀ τ ≥ 0, 0 ≤ eta τ) {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ (N₁ t ω, N₂ t ω))
      (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ (p.1 0 + p.2 0, p.1 1 + p.2 1)) P
      ((TauCeti.Probability.multinomialMeasure n₁ (symDeathMigSimplex₁ hmu heta t)).prod
        (TauCeti.Probability.multinomialMeasure n₂ (symDeathMigSimplex₂ hmu heta t))) := by
  have := hP.isProbabilityMeasure; have hm := hP.measurable_eval ht
  let s₁ := symDeathMigSimplex₁ hmu heta t; let s₂ := symDeathMigSimplex₂ hmu heta t
  let μ₁ := TauCeti.Probability.multinomialMeasure n₁ s₁
  let μ₂ := TauCeti.Probability.multinomialMeasure n₂ s₂
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₁ s₁
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure n₂ s₂
  have hm_pair : Measurable (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ↦ (p.1 0 + p.2 0, p.1 1 + p.2 1)) :=
    (((measurable_pi_apply 0).comp measurable_fst).add
      ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (((measurable_pi_apply 1).comp measurable_fst).add
        ((measurable_pi_apply 1).comp measurable_snd))
  have hMY : ∀ᵐ p : (Fin 3 → ℕ) × (Fin 3 → ℕ) ∂μ₁.prod μ₂,
      (p.1 0 + p.2 0) + (p.1 1 + p.2 1) ≤ n₁ + n₂ := by
    filter_upwards [(measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
        (ae_sum_multinomialMeasure_fin3 n₁ _),
      (measurePreserving_snd (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
        (ae_sum_multinomialMeasure_fin3 n₂ _)] with p hp1 hp2
    rw [Fin.sum_univ_three] at hp1 hp2; omega
  refine identDistrib_nat_pair_of_pgf_eq (hm.1.prodMk hm.2) hm_pair
    (hP.ae_add_le_of_zero_birth hmu hmu ht) hMY fun u v ↦ ?_
  have hR : (∫ p : (Fin 3 → ℕ) × (Fin 3 → ℕ),
        u ^ (p.1 0 + p.2 0) * v ^ (p.1 1 + p.2 1) ∂μ₁.prod μ₂) =
      (∫ k : Fin 3 → ℕ, u ^ k 0 * v ^ k 1 ∂μ₁) * (∫ k : Fin 3 → ℕ, u ^ k 0 * v ^ k 1 ∂μ₂) := by
    rw [← integral_prod_mul (μ := μ₁) (ν := μ₂)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [pow_add]; ring)
  rw [(bdmPGF_def P N₁ N₂ t u v).symm, hR,
    hP.bdmPGF_sym_deathMigration hmu_c heta_c hmu ht u v,
    integral_multinomialMeasure_fin3_pow, integral_multinomialMeasure_fin3_pow]; simp [s₁, s₂]

end Remark3_3

end Papers.arxiv_2510_12531
