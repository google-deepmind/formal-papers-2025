module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Modified Euler Discretization and EDM Schedule Root-Finding

This module formalizes the standard and modified probability flow ODE Euler steps together with
the EDM schedule reduction and root-finding equation from Section 4 (`sec:implementation`) of
`arXiv:2509.24710v3`:

1. **Standard and Modified Euler Discretizations**:
   - The basic Euler step `standardEulerStep` (`eq:basic_Euler`),
   - The effective noise schedule `modifiedSigma`
     ($\sigma_\gamma(t) = \sqrt{a\sigma(t)^2 + b\gamma(t)}$) and general modified Euler update
     `generalModifiedEulerStep` (`eq:modified_inference`),
   - The exact reduction `generalModifiedEulerStep_one_zero` to `standardEulerStep` when
     $a = 1$, $b = 0$, and $m(t) = (1 + \gamma(t))^{-1}$.
2. **EDM Schedule Reduction and Root-Finding Equation**:
   - The schedule expression `schedulePoly` ($a \gamma^{2/p} + b \gamma$), its strict monotonicity
     and continuity on $[0, \infty)$, and the unique positive solution `solveScheduleGamma` to
     $a \gamma^{2/p} + b \gamma = t^2$ (equivalently $\sqrt{a \gamma^{2/p} + b \gamma} = t$) for
     $a, b, p, t > 0$,
   - The simplified modified inference step `modifiedInferenceStep` (`eq:modified_inference2`)
     under the schedule $\sigma_\gamma(t) = t$ and its chain-rule derivation
     `generalModifiedEulerStep_eq_modifiedInferenceStep`.

## Main declarations

- `Papers.«arxiv-2509.24710».standardEulerStep`
- `Papers.«arxiv-2509.24710».modifiedSigma`
- `Papers.«arxiv-2509.24710».generalModifiedEulerStep`
- `Papers.«arxiv-2509.24710».generalModifiedEulerStep_one_zero`
- `Papers.«arxiv-2509.24710».schedulePoly`
- `Papers.«arxiv-2509.24710».existsUnique_pos_schedulePoly_eq_sq`
- `Papers.«arxiv-2509.24710».solveScheduleGamma`
- `Papers.«arxiv-2509.24710».modifiedInferenceStep`
- `Papers.«arxiv-2509.24710».generalModifiedEulerStep_eq_modifiedInferenceStep`
- `Papers.«arxiv-2509.24710».solveScheduleGamma_sigma_rpow_eq`
- `Papers.«arxiv-2509.24710».modifiedSigma_solveScheduleGamma_eq`
- `Papers.«arxiv-2509.24710».modifiedSigma_solveScheduleGamma_eventuallyEq`
- `Papers.«arxiv-2509.24710».generalModifiedEulerStep_solveScheduleGamma_eq_modifiedInferenceStep`
- `Papers.«arxiv-2509.24710».eq_solveScheduleGamma_of_rpow_of_modifiedSigma_eq`

## Source correspondence

- `sec:implementation`, `eq:basic_Euler`: `standardEulerStep`.
- `sec:implementation`, `eq:modified_inference`: `modifiedSigma`, `generalModifiedEulerStep`,
  `generalModifiedEulerStep_one_zero`.
- `sec:implementation`, `eq:modified_inference2`: `schedulePoly`,
  `existsUnique_pos_schedulePoly_eq_sq`, `solveScheduleGamma`, `modifiedInferenceStep`,
  `generalModifiedEulerStep_eq_modifiedInferenceStep`, `solveScheduleGamma_sigma_rpow_eq`,
  `modifiedSigma_solveScheduleGamma_eq`, `modifiedSigma_solveScheduleGamma_eventuallyEq`,
  `generalModifiedEulerStep_solveScheduleGamma_eq_modifiedInferenceStep`,
  `eq_solveScheduleGamma_of_rpow_of_modifiedSigma_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2509_24710

open scoped Topology

/-! ### 1. Standard Euler Step and General Modified Inference Step -/

/-- One step of the standard Euler discretization of the probability flow ODE with score network
`Sθ` and noise schedule `σ`:
$$x_{i+1} = x_i - (t_{i+1} - t_i) \dot{\sigma}(t_i) \sigma(t_i) S_\theta(\sigma(t_i), x_i).$$ -/
noncomputable def standardEulerStep {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - ((t_next - t_curr) * deriv σ t_curr * σ t_curr) • Sθ (σ t_curr) x

theorem standardEulerStep_def {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    standardEulerStep Sθ σ t_curr t_next x =
      x - ((t_next - t_curr) * deriv σ t_curr * σ t_curr) • Sθ (σ t_curr) x :=
  rfl

@[simp]
theorem standardEulerStep_same {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    standardEulerStep Sθ σ t t x = x := by
  simp [standardEulerStep]

/-- Effective noise level $\sigma_\gamma(t) = \sqrt{a \sigma(t)^2 + b \gamma(t)}$ combining the
base noise schedule $\sigma(t)$ and the Gaussian smoothing schedule $\gamma(t)$ with weights
$a, b \in \mathbb{R}$. -/
noncomputable def modifiedSigma (a b : ℝ) (σ γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (a * σ t ^ 2 + b * γ t)

theorem modifiedSigma_def (a b : ℝ) (σ γ : ℝ → ℝ) (t : ℝ) :
    modifiedSigma a b σ γ t = Real.sqrt (a * σ t ^ 2 + b * γ t) :=
  rfl

@[simp]
theorem modifiedSigma_nonneg (a b : ℝ) (σ γ : ℝ → ℝ) (t : ℝ) :
    0 ≤ modifiedSigma a b σ γ t :=
  Real.sqrt_nonneg _

theorem sq_modifiedSigma {a b : ℝ} {σ γ : ℝ → ℝ} {t : ℝ}
    (h : 0 ≤ a * σ t ^ 2 + b * γ t) :
    modifiedSigma a b σ γ t ^ 2 = a * σ t ^ 2 + b * γ t :=
  Real.sq_sqrt h

/-- When $a = 1$, $b = 0$, and $\sigma(t) \ge 0$, the effective noise schedule $\sigma_\gamma(t)$
reduces to $\sigma(t)$. -/
theorem modifiedSigma_one_zero {σ : ℝ → ℝ} (γ : ℝ → ℝ) {t : ℝ} (hσ : 0 ≤ σ t) :
    modifiedSigma 1 0 σ γ t = σ t := by
  simp [modifiedSigma, Real.sqrt_sq hσ]

/-- One step of the general modified Euler inference scheme based on the extended score:
$$x_{i+1} = x_i - m(t_i)(t_{i+1} - t_i)\dot{\sigma}_\gamma(t_i)\sigma_\gamma(t_i)
  \Big((1 + \gamma(t_i)) S_\theta(\sigma_\gamma(t_i), x_i) +
    \gamma(t_i) \frac{\mathrm{d}}{\mathrm{d}\gamma} S_\theta(\sigma_\gamma(t_i), x_i)\Big).$$ -/
noncomputable def generalModifiedEulerStep {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (σ γ m : ℝ → ℝ) (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - (m t_curr * (t_next - t_curr) * deriv (modifiedSigma a b σ γ) t_curr *
      modifiedSigma a b σ γ t_curr) •
    ((1 + γ t_curr) • Sθ (modifiedSigma a b σ γ t_curr) x +
      γ t_curr • deriv (fun g ↦ Sθ (Real.sqrt (a * σ t_curr ^ 2 + b * g)) x) (γ t_curr))

theorem generalModifiedEulerStep_def {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (σ γ m : ℝ → ℝ) (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    generalModifiedEulerStep Sθ a b σ γ m t_curr t_next x =
      x - (m t_curr * (t_next - t_curr) * deriv (modifiedSigma a b σ γ) t_curr *
          modifiedSigma a b σ γ t_curr) •
        ((1 + γ t_curr) • Sθ (modifiedSigma a b σ γ t_curr) x +
          γ t_curr • deriv (fun g ↦ Sθ (Real.sqrt (a * σ t_curr ^ 2 + b * g)) x) (γ t_curr)) :=
  rfl

@[simp]
theorem generalModifiedEulerStep_same {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (σ γ m : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    generalModifiedEulerStep Sθ a b σ γ m t t x = x := by
  simp [generalModifiedEulerStep]

/-- For $a = 1$, $b = 0$, and $m(t) = (1 + \gamma(t))^{-1}$, the general modified Euler step
`generalModifiedEulerStep` reduces identically to `standardEulerStep` whenever $\sigma \ge 0$ near
`t_curr` and $1 + \gamma(t_{\mathrm{curr}}) \ne 0$. -/
theorem generalModifiedEulerStep_one_zero {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {σ γ : ℝ → ℝ} {t_curr : ℝ}
    (hσ : ∀ᶠ t in nhds t_curr, 0 ≤ σ t) (hγ : 1 + γ t_curr ≠ 0)
    (t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    generalModifiedEulerStep Sθ 1 0 σ γ (fun t ↦ (1 + γ t)⁻¹) t_curr t_next x =
      standardEulerStep Sθ σ t_curr t_next x := by
  have hσ_curr : 0 ≤ σ t_curr := hσ.self_of_nhds
  have heq : modifiedSigma 1 0 σ γ =ᶠ[nhds t_curr] σ :=
    hσ.mono (fun t ht ↦ modifiedSigma_one_zero γ ht)
  have hderiv : deriv (modifiedSigma 1 0 σ γ) t_curr = deriv σ t_curr :=
    heq.deriv_eq
  have hmod_curr : modifiedSigma 1 0 σ γ t_curr = σ t_curr :=
    modifiedSigma_one_zero γ hσ_curr
  have hconst : (fun g : ℝ ↦ Sθ (Real.sqrt (1 * σ t_curr ^ 2 + 0 * g)) x) =
      fun _ ↦ Sθ (Real.sqrt (σ t_curr ^ 2)) x := by
    ext g
    simp
  rw [generalModifiedEulerStep, standardEulerStep, hderiv, hmod_curr, hconst, deriv_const,
    smul_zero, add_zero, smul_smul]
  have hscalar :
      (1 + γ t_curr)⁻¹ * (t_next - t_curr) * deriv σ t_curr * σ t_curr * (1 + γ t_curr) =
        (t_next - t_curr) * deriv σ t_curr * σ t_curr := by
    calc
      (1 + γ t_curr)⁻¹ * (t_next - t_curr) * deriv σ t_curr * σ t_curr * (1 + γ t_curr) =
          ((1 + γ t_curr)⁻¹ * (1 + γ t_curr)) *
            ((t_next - t_curr) * deriv σ t_curr * σ t_curr) := by ring
      _ = (t_next - t_curr) * deriv σ t_curr * σ t_curr := by
          rw [inv_mul_cancel₀ hγ, one_mul]
  rw [hscalar]

/-! ### 2. EDM Schedule Reduction and Root-Finding Equation -/

/-- The schedule expression $P_{a,b,p}(\gamma) = a \gamma^{2/p} + b \gamma$ whose root
$P_{a,b,p}(\gamma_i) = t_i^2$ determines the smoothing level $\gamma_i = \gamma(t_i)$ under
$\sigma_\gamma(t) = t$ and $\gamma(t) = \sigma(t)^p$. -/
noncomputable def schedulePoly (a b p γ : ℝ) : ℝ :=
  a * γ ^ (2 / p) + b * γ

theorem schedulePoly_def (a b p γ : ℝ) :
    schedulePoly a b p γ = a * γ ^ (2 / p) + b * γ :=
  rfl

@[simp]
theorem schedulePoly_zero {a b p : ℝ} (hp : 0 < p) :
    schedulePoly a b p 0 = 0 := by
  have hp2 : (2 / p : ℝ) ≠ 0 := div_ne_zero two_ne_zero hp.ne'
  simp [schedulePoly, Real.zero_rpow hp2]

theorem schedulePoly_nonneg {a b p γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) :
    0 ≤ schedulePoly a b p γ :=
  add_nonneg (mul_nonneg ha (Real.rpow_nonneg hγ _)) (mul_nonneg hb hγ)

theorem schedulePoly_pos {a b p γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ) :
    0 < schedulePoly a b p γ :=
  add_pos (mul_pos ha (Real.rpow_pos_of_pos hγ _)) (mul_pos hb hγ)

/-- For $a \ge 0$, $b > 0$, and $p > 0$, `schedulePoly a b p` is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_schedulePoly {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hp : 0 < p) :
    StrictMonoOn (schedulePoly a b p) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hpow : x ^ (2 / p) ≤ y ^ (2 / p) :=
    Real.rpow_le_rpow hx hxy.le (div_nonneg zero_le_two hp.le)
  have h1 : a * x ^ (2 / p) ≤ a * y ^ (2 / p) :=
    mul_le_mul_of_nonneg_left hpow ha
  have h2 : b * x < b * y :=
    mul_lt_mul_of_pos_left hxy hb
  exact add_lt_add_of_le_of_lt h1 h2

/-- For $p > 0$, `schedulePoly a b p` is continuous on $\mathbb{R}$. -/
theorem continuous_schedulePoly {a b p : ℝ} (hp : 0 < p) :
    Continuous (schedulePoly a b p) := by
  have hpow : Continuous (fun γ : ℝ ↦ γ ^ (2 / p)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (div_nonneg zero_le_two hp.le))
  exact (continuous_const.mul hpow).add (continuous_const.mul continuous_id)

/-- For $a, b, p, t > 0$, there exists a unique positive real $\gamma > 0$ solving the schedule
equation $a \gamma^{2/p} + b \gamma = t^2$. -/
theorem existsUnique_pos_schedulePoly_eq_sq {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    ∃! γ : ℝ, 0 < γ ∧ schedulePoly a b p γ = t ^ 2 := by
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  set U : ℝ := t ^ 2 / b
  have hU : 0 < U := div_pos ht2 hb
  have hcont : ContinuousOn (schedulePoly a b p) (Set.Icc 0 U) :=
    (continuous_schedulePoly hp).continuousOn
  have h0_le : schedulePoly a b p 0 ≤ t ^ 2 := by
    rw [schedulePoly_zero hp]
    exact ht2.le
  have hU_ge : t ^ 2 ≤ schedulePoly a b p U := by
    have hU_eval : schedulePoly a b p U = a * U ^ (2 / p) + t ^ 2 := by
      simp only [schedulePoly, U]
      rw [mul_div_cancel₀ _ hb.ne']
    rw [hU_eval]
    linarith [mul_pos ha (Real.rpow_pos_of_pos hU (2 / p))]
  have hmem : t ^ 2 ∈ Set.Icc (schedulePoly a b p 0) (schedulePoly a b p U) :=
    ⟨h0_le, hU_ge⟩
  obtain ⟨γ, hγIcc, hγeq⟩ := intermediate_value_Icc hU.le hcont hmem
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγIcc.1 with rfl | hpos
    · exfalso
      rw [schedulePoly_zero hp] at hγeq
      exact ht2.ne hγeq
    · exact hpos
  refine ⟨γ, ⟨hγ_pos, hγeq⟩, ?_⟩
  rintro γ' ⟨hγ'_pos, hγ'eq⟩
  exact (strictMonoOn_schedulePoly ha.le hb hp).injOn
    (Set.mem_Ici.mpr hγ'_pos.le) (Set.mem_Ici.mpr hγ_pos.le) (hγ'eq.trans hγeq.symm)

/-- For $a, b, p, t > 0$, there exists a unique positive real $\gamma > 0$ solving
$\sqrt{a \gamma^{2/p} + b \gamma} = t$. -/
theorem existsUnique_pos_sqrt_schedulePoly_eq {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    ∃! γ : ℝ, 0 < γ ∧ Real.sqrt (schedulePoly a b p γ) = t := by
  have hiff : ∀ γ : ℝ, (0 < γ ∧ Real.sqrt (schedulePoly a b p γ) = t) ↔
      (0 < γ ∧ schedulePoly a b p γ = t ^ 2) := by
    intro γ
    refine and_congr_right (fun hγ ↦ ?_)
    have hpos : 0 ≤ schedulePoly a b p γ := (schedulePoly_pos ha hb hγ).le
    constructor
    · intro h
      rw [← h, Real.sq_sqrt hpos]
    · intro h
      rw [h, Real.sqrt_sq ht.le]
  simp_rw [hiff]
  exact existsUnique_pos_schedulePoly_eq_sq ha hb hp ht

/-- The unique positive solution $\gamma > 0$ to the schedule equation
$a \gamma^{2/p} + b \gamma = t^2$ when $a, b, p, t > 0$, and $0$ otherwise. -/
noncomputable def solveScheduleGamma (a b p t : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < t then
    (existsUnique_pos_schedulePoly_eq_sq h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else
    0

/-- For $a, b, p, t > 0$, `solveScheduleGamma a b p t` is strictly positive. -/
theorem solveScheduleGamma_pos {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    0 < solveScheduleGamma a b p t := by
  have h : 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < t := ⟨ha, hb, hp, ht⟩
  simp only [solveScheduleGamma, h]
  exact (existsUnique_pos_schedulePoly_eq_sq ha hb hp ht).exists.choose_spec.1

theorem solveScheduleGamma_nonneg (a b p t : ℝ) :
    0 ≤ solveScheduleGamma a b p t := by
  by_cases h : 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < t
  · exact (solveScheduleGamma_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le
  · simp only [solveScheduleGamma, h, ↓reduceDIte, le_refl]

/-- For $a, b, p, t > 0$, `solveScheduleGamma a b p t` satisfies
$a \gamma^{2/p} + b \gamma = t^2$. -/
@[simp]
theorem schedulePoly_solveScheduleGamma {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    schedulePoly a b p (solveScheduleGamma a b p t) = t ^ 2 := by
  have h : 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < t := ⟨ha, hb, hp, ht⟩
  simp only [solveScheduleGamma, h]
  exact (existsUnique_pos_schedulePoly_eq_sq ha hb hp ht).exists.choose_spec.2

/-- For $a, b, p, t > 0$, `solveScheduleGamma a b p t` satisfies
$\sqrt{a \gamma^{2/p} + b \gamma} = t$. -/
theorem sqrt_schedulePoly_solveScheduleGamma {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    Real.sqrt (schedulePoly a b p (solveScheduleGamma a b p t)) = t := by
  rw [schedulePoly_solveScheduleGamma ha hb hp ht, Real.sqrt_sq ht.le]

/-- Any positive solution $\gamma > 0$ to $a \gamma^{2/p} + b \gamma = t^2$ with
$a, b, p, t > 0$ is equal to `solveScheduleGamma a b p t`. -/
theorem eq_solveScheduleGamma_of_schedulePoly_eq_sq {a b p t γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t)
    (hγ : 0 < γ) (h : schedulePoly a b p γ = t ^ 2) :
    γ = solveScheduleGamma a b p t := by
  have huniq := existsUnique_pos_schedulePoly_eq_sq ha hb hp ht
  exact huniq.unique ⟨hγ, h⟩
    ⟨solveScheduleGamma_pos ha hb hp ht, schedulePoly_solveScheduleGamma ha hb hp ht⟩

/-- Upper bound $\gamma(t) \le t^2 / b$ for the schedule solution `solveScheduleGamma a b p t`. -/
theorem solveScheduleGamma_le_sq_div {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    solveScheduleGamma a b p t ≤ t ^ 2 / b := by
  have hγ : 0 < solveScheduleGamma a b p t := solveScheduleGamma_pos ha hb hp ht
  have heq := schedulePoly_solveScheduleGamma ha hb hp ht
  have hle : b * solveScheduleGamma a b p t ≤ t ^ 2 := by
    rw [← heq, schedulePoly]
    linarith [mul_pos ha (Real.rpow_pos_of_pos hγ (2 / p))]
  exact (le_div_iff₀' hb).mpr hle

/-- Simplified modified inference step under the EDM schedule $\sigma_\gamma(t) = t$:
$$x_{i+1} = x_i - m(t_i)(t_{i+1} - t_i) t_i \Big((1 + \gamma(t_i)) S_\theta(t_i, x_i) +
  \frac{b \gamma(t_i)}{2 t_i} \frac{\mathrm{d}}{\mathrm{d}\sigma} S_\theta(t_i, x_i)\Big).$$ -/
noncomputable def modifiedInferenceStep {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b m_val γ_val t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - (m_val * (t_next - t_curr) * t_curr) •
    ((1 + γ_val) • Sθ t_curr x +
      (b * γ_val / (2 * t_curr)) • deriv (fun s ↦ Sθ s x) t_curr)

theorem modifiedInferenceStep_def {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b m_val γ_val t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedInferenceStep Sθ b m_val γ_val t_curr t_next x =
      x - (m_val * (t_next - t_curr) * t_curr) •
        ((1 + γ_val) • Sθ t_curr x +
          (b * γ_val / (2 * t_curr)) • deriv (fun s ↦ Sθ s x) t_curr) :=
  rfl

@[simp]
theorem modifiedInferenceStep_same {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b m_val γ_val t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedInferenceStep Sθ b m_val γ_val t t x = x := by
  simp [modifiedInferenceStep]

/-- Chain-rule identity relating the $\gamma$-derivative of
$g \mapsto S_\theta(\sqrt{a \sigma^2 + b g}, x)$ to the $\sigma$-derivative of $S_\theta$:
$$\frac{\mathrm{d}}{\mathrm{d}g}\Big|_{g = \gamma} S_\theta(\sqrt{a \sigma^2 + b g}, x) =
  \frac{b}{2 \sqrt{a \sigma^2 + b \gamma}}
  \frac{\mathrm{d}}{\mathrm{d}s}\Big|_{s = \sqrt{a \sigma^2 + b \gamma}} S_\theta(s, x).$$ -/
theorem deriv_score_sqrt_add_mul {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b σ_val γ_val : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hpos : 0 < a * σ_val ^ 2 + b * γ_val)
    (hS : DifferentiableAt ℝ (fun s ↦ Sθ s x) (Real.sqrt (a * σ_val ^ 2 + b * γ_val))) :
    deriv (fun g ↦ Sθ (Real.sqrt (a * σ_val ^ 2 + b * g)) x) γ_val =
      (b / (2 * Real.sqrt (a * σ_val ^ 2 + b * γ_val))) •
        deriv (fun s ↦ Sθ s x) (Real.sqrt (a * σ_val ^ 2 + b * γ_val)) := by
  have hinner : HasDerivAt (fun g : ℝ ↦ a * σ_val ^ 2 + b * g) b γ_val := by
    simpa using (hasDerivAt_id γ_val).const_mul b |>.const_add (a * σ_val ^ 2)
  have hsqrt : HasDerivAt (fun g : ℝ ↦ Real.sqrt (a * σ_val ^ 2 + b * g))
      (b / (2 * Real.sqrt (a * σ_val ^ 2 + b * γ_val))) γ_val :=
    hinner.sqrt hpos.ne'
  exact (hS.hasDerivAt.scomp γ_val hsqrt).deriv

/-- Under the EDM schedule condition $\sigma_\gamma(t) = t$ near $t_{\mathrm{curr}} > 0$, the
general modified Euler step `generalModifiedEulerStep` simplifies to `modifiedInferenceStep`. -/
theorem generalModifiedEulerStep_eq_modifiedInferenceStep {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a b : ℝ) (σ γ m : ℝ → ℝ) {t_curr : ℝ} (ht : 0 < t_curr)
    (hsched : modifiedSigma a b σ γ =ᶠ[nhds t_curr] id)
    (t_next : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hS : DifferentiableAt ℝ (fun s ↦ Sθ s x) t_curr) :
    generalModifiedEulerStep Sθ a b σ γ m t_curr t_next x =
      modifiedInferenceStep Sθ b (m t_curr) (γ t_curr) t_curr t_next x := by
  have hmod_curr : modifiedSigma a b σ γ t_curr = t_curr := hsched.self_of_nhds
  have hderiv_mod : deriv (modifiedSigma a b σ γ) t_curr = 1 := by
    rw [hsched.deriv_eq, deriv_id t_curr]
  have hpos : 0 < a * σ t_curr ^ 2 + b * γ t_curr := by
    by_contra hle
    push Not at hle
    have hzero : modifiedSigma a b σ γ t_curr = 0 :=
      Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hS' : DifferentiableAt ℝ (fun s ↦ Sθ s x)
      (Real.sqrt (a * σ t_curr ^ 2 + b * γ t_curr)) := by
    rwa [← modifiedSigma_def, hmod_curr]
  have hchain := deriv_score_sqrt_add_mul Sθ a b (σ t_curr) (γ t_curr) x hpos hS'
  rw [← modifiedSigma_def, hmod_curr] at hchain
  rw [generalModifiedEulerStep, modifiedInferenceStep, hmod_curr, hderiv_mod, mul_one, hchain,
    smul_smul]
  have hscalar : γ t_curr * (b / (2 * t_curr)) = b * γ t_curr / (2 * t_curr) := by ring
  rw [hscalar]

/-- For $a, b, p, t > 0$, the base noise schedule $\sigma(t) = \gamma(t)^{1/p}$ obtained from
`solveScheduleGamma a b p t` satisfies $\sigma(t)^p = \gamma(t)$. -/
theorem solveScheduleGamma_sigma_rpow_eq {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    ((solveScheduleGamma a b p t) ^ (1 / p)) ^ p = solveScheduleGamma a b p t := by
  have hγ : 0 ≤ solveScheduleGamma a b p t := (solveScheduleGamma_pos ha hb hp ht).le
  rw [← Real.rpow_mul hγ, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- For $a, b, p, t > 0$, the EDM schedule $\gamma(t) = \mathrm{solveScheduleGamma}\;a\;b\;p\;t$
and $\sigma(t) = \gamma(t)^{1/p}$ satisfies $\sigma_\gamma(t) = t$. -/
theorem modifiedSigma_solveScheduleGamma_eq {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    modifiedSigma a b (fun s ↦ (solveScheduleGamma a b p s) ^ (1 / p))
      (solveScheduleGamma a b p) t = t := by
  have hγ : 0 ≤ solveScheduleGamma a b p t := (solveScheduleGamma_pos ha hb hp ht).le
  have hsq : ((solveScheduleGamma a b p t) ^ (1 / p)) ^ 2 =
      (solveScheduleGamma a b p t) ^ (2 / p) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hγ]
    congr 1
    ring
  rw [modifiedSigma_def, hsq]
  exact sqrt_schedulePoly_solveScheduleGamma ha hb hp ht

/-- For $a, b, p, t_{\mathrm{curr}} > 0$, the effective schedule $\sigma_\gamma$ associated with
`solveScheduleGamma a b p` and $\sigma(t) = \gamma(t)^{1/p}$ agrees with the identity function in a
neighborhood of $t_{\mathrm{curr}}$. -/
theorem modifiedSigma_solveScheduleGamma_eventuallyEq {a b p t_curr : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t_curr) :
    modifiedSigma a b (fun s ↦ (solveScheduleGamma a b p s) ^ (1 / p))
      (solveScheduleGamma a b p) =ᶠ[nhds t_curr] id := by
  filter_upwards [lt_mem_nhds ht] with s hs
  exact modifiedSigma_solveScheduleGamma_eq ha hb hp hs

/-- Wiring the EDM schedule $\gamma(t) = \mathrm{solveScheduleGamma}\;a\;b\;p\;t$ and
$\sigma(t) = \gamma(t)^{1/p}$ directly into `generalModifiedEulerStep` yields
`modifiedInferenceStep` whenever $a, b, p, t_{\mathrm{curr}} > 0$ and $s \mapsto S_\theta(s, x)$ is
differentiable at $t_{\mathrm{curr}}$. -/
theorem generalModifiedEulerStep_solveScheduleGamma_eq_modifiedInferenceStep {d : ℕ}
    (Sθ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (m : ℝ → ℝ) {t_curr : ℝ} (ht : 0 < t_curr) (t_next : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hS : DifferentiableAt ℝ (fun s ↦ Sθ s x) t_curr) :
    generalModifiedEulerStep Sθ a b
      (fun t ↦ (solveScheduleGamma a b p t) ^ (1 / p)) (solveScheduleGamma a b p) m
      t_curr t_next x =
    modifiedInferenceStep Sθ b (m t_curr) (solveScheduleGamma a b p t_curr) t_curr t_next x :=
  generalModifiedEulerStep_eq_modifiedInferenceStep Sθ a b
    (fun t ↦ (solveScheduleGamma a b p t) ^ (1 / p)) (solveScheduleGamma a b p) m ht
    (modifiedSigma_solveScheduleGamma_eventuallyEq ha hb hp ht) t_next x hS

/-- Uniqueness of the EDM schedule pair $(\gamma, \sigma)$: for $a, b, p, t, \sigma > 0$
satisfying $\gamma = \sigma^p$ and $\sqrt{a \sigma^2 + b \gamma} = t$, we have
$\gamma = \mathrm{solveScheduleGamma}\;a\;b\;p\;t$ and
$\sigma = (\mathrm{solveScheduleGamma}\;a\;b\;p\;t)^{1/p}$. -/
theorem eq_solveScheduleGamma_of_rpow_of_modifiedSigma_eq {a b p t σ γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t)
    (hσ : 0 < σ) (hγ : γ = σ ^ p) (h : Real.sqrt (a * σ ^ 2 + b * γ) = t) :
    γ = solveScheduleGamma a b p t ∧ σ = (solveScheduleGamma a b p t) ^ (1 / p) := by
  have hγ_pos : 0 < γ := hγ ▸ Real.rpow_pos_of_pos hσ p
  have hσ_sq : σ ^ 2 = γ ^ (2 / p) := by
    calc
      σ ^ 2 = σ ^ (2 : ℝ) := (Real.rpow_two σ).symm
      _ = σ ^ (p * (2 / p)) := by
          congr 1
          exact (mul_div_cancel₀ 2 hp.ne').symm
      _ = (σ ^ p) ^ (2 / p) := Real.rpow_mul hσ.le p (2 / p)
      _ = γ ^ (2 / p) := by rw [← hγ]
  have hpoly_nonneg : 0 ≤ a * σ ^ 2 + b * γ :=
    add_nonneg (mul_nonneg ha.le (sq_nonneg σ)) (mul_nonneg hb.le hγ_pos.le)
  have hpoly_eq : schedulePoly a b p γ = t ^ 2 := by
    rw [schedulePoly, ← hσ_sq, ← Real.sq_sqrt hpoly_nonneg, h]
  have hγ_solve : γ = solveScheduleGamma a b p t :=
    eq_solveScheduleGamma_of_schedulePoly_eq_sq ha hb hp ht hγ_pos hpoly_eq
  have hσ_solve : σ = (solveScheduleGamma a b p t) ^ (1 / p) := by
    calc
      σ = σ ^ (1 : ℝ) := (Real.rpow_one σ).symm
      _ = σ ^ (p * (1 / p)) := by
          congr 1
          exact (mul_one_div_cancel hp.ne').symm
      _ = (σ ^ p) ^ (1 / p) := Real.rpow_mul hσ.le p (1 / p)
      _ = γ ^ (1 / p) := by rw [← hγ]
      _ = (solveScheduleGamma a b p t) ^ (1 / p) := by rw [hγ_solve]
  exact ⟨hγ_solve, hσ_solve⟩

end Papers.arxiv_2509_24710

end
