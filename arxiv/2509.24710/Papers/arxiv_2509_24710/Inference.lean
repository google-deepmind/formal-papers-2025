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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2509_24710.Schedule

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Dirac Trajectory Analysis and Correction Factor Asymptotics

This module formalizes the Dirac delta geometric convergence analysis, the correction factor
derivation (`eq:correction_factor`), and its small-time asymptotic analysis from Section 4
(`sec:implementation`) and Section B (`sec:proofs`) of `arXiv:2509.24710v3`:

1. **Dirac Score Trajectory and Correction Factor Derivation**:
   - The Dirac delta score network `diracScoreModel` ($S_\theta(\sigma, x) = -(x - \mu)/\sigma^2$),
     the standard Dirac Euler update `standardDiracUpdate` (`eq:standard_score_Dirac`), the
     multi-step geometric contraction bounds `norm_standardDiracTrajectory_sub_le` and
     `norm_standardDiracTrajectory_sub_le_of_pos`, and a concrete non-degenerate witness
     `exists_standardDiracTrajectory_pos_witness`,
   - The $\sigma$-derivative `deriv_diracScoreModel_sigma`, the evaluation
     `modifiedInferenceStep_diracScoreModel`, the correction factor `correctionFactor`
     ($m(t_i) = (1 + \gamma(t_i) - b\gamma(t_i)/t_i^2)^{-1}$, `eq:correction_factor`), strict
     positivity under `solveScheduleGamma`, exact matching
     `modifiedInferenceStep_diracScoreModel_correctionFactor` (`sec:proofs`), and multi-step
     trajectory contraction bounds `norm_modifiedInferenceTrajectory_sub_le` and
     `norm_generalModifiedEulerTrajectory_sub_le`.
2. **Small-Time Asymptotics of the Correction Factor**:
   - Convergence $\lim_{t \to 0^+} m(t) = 1$ under $\gamma(t) \in o(t^2)$
     (`tendsto_correctionFactor_one_of_isLittleO_sq`), and in particular for the schedule
     `solveScheduleGamma a b p` whenever $p > 2$
     (`tendsto_correctionFactor_solveScheduleGamma_one_of_two_lt`),
   - Counterexamples (`tendsto_correctionFactor_two_counterexample`,
     `not_tendsto_correctionFactor_one_solveScheduleGamma_p_eq_one`, and the threshold sharpness
     witness `tendsto_correctionFactor_p_eq_two_counterexample` at $p = 2$) showing that the
     condition $\gamma(t_i) \in o(t_i^{-2})$ does not imply $\lim_{t \to 0^+} m(t) = 1$ and that
     $p > 2$ is sharp.

## Main declarations

- `Papers.«arxiv-2509.24710».diracScoreModel`
- `Papers.«arxiv-2509.24710».standardDiracUpdate`
- `Papers.«arxiv-2509.24710».norm_standardDiracTrajectory_sub_le`
- `Papers.«arxiv-2509.24710».norm_standardDiracTrajectory_sub_le_of_pos`
- `Papers.«arxiv-2509.24710».exists_standardDiracTrajectory_pos_witness`
- `Papers.«arxiv-2509.24710».correctionFactor`
- `Papers.«arxiv-2509.24710».correctionFactor_denom_pos_solveScheduleGamma`
- `Papers.«arxiv-2509.24710».correctionFactor_pos_solveScheduleGamma`
- `Papers.«arxiv-2509.24710».modifiedInferenceStep_diracScoreModel_correctionFactor`
- `Papers.«arxiv-2509.24710».norm_modifiedInferenceTrajectory_sub_le`
- `Papers.«arxiv-2509.24710».norm_generalModifiedEulerTrajectory_sub_le`
- `Papers.«arxiv-2509.24710».tendsto_correctionFactor_one_of_isLittleO_sq`
- `Papers.«arxiv-2509.24710».tendsto_correctionFactor_solveScheduleGamma_one_of_two_lt`
- `Papers.«arxiv-2509.24710».tendsto_correctionFactor_p_eq_two_counterexample`

## Source correspondence

- `sec:implementation`, `eq:standard_score_Dirac`: `diracScoreModel`, `standardDiracUpdate`,
  `standardEulerStep_diracScoreModel`, `standardDiracUpdate_eq_convex_comb`,
  `norm_standardDiracTrajectory_sub_le`, `norm_standardDiracTrajectory_sub_le_of_pos`,
  `exists_standardDiracTrajectory_pos_witness`.
- `sec:implementation`, `eq:correction_factor` and `sec:proofs` (Derivation of Equation (7)):
  `hasDerivAt_diracScoreModel_sigma`, `modifiedInferenceStep_diracScoreModel`,
  `correctionFactor`, `correctionFactor_denom_pos_of_schedulePoly`,
  `correctionFactor_denom_pos_solveScheduleGamma`, `correctionFactor_pos_solveScheduleGamma`,
  `modifiedInferenceStep_diracScoreModel_correctionFactor`,
  `modifiedInferenceStep_diracScoreModel_of_schedulePoly`,
  `norm_modifiedInferenceTrajectory_sub_le`, `norm_generalModifiedEulerTrajectory_sub_le`,
  `tendsto_correctionFactor_one_of_isLittleO_sq`,
  `tendsto_correctionFactor_solveScheduleGamma_one_of_two_lt`,
  `tendsto_correctionFactor_two_counterexample`,
  `not_tendsto_correctionFactor_one_solveScheduleGamma_p_eq_one`,
  `solveScheduleGamma_two`, `tendsto_correctionFactor_p_eq_two_counterexample`.

## Formalization notes

- In Section 4 (`sec:implementation`), the prose remark following `eq:correction_factor` writes
  $\gamma(t_i) \in o(t_i^{-2})$ for the condition ensuring $\lim_{t \to 0} m(t) = 1$. Because
  $m(t) = (1 + \gamma(t) - b \gamma(t) / t^2)^{-1}$ divides $\gamma(t)$ by $t^2$, convergence of
  $b \gamma(t) / t^2$ to $0$ as $t \to 0^+$ requires $\gamma(t) \in o(t^2)$ (exponent $+2$,
  corresponding to $p > 2$ under the schedule $a \gamma^{2/p} + b \gamma = t^2$) rather than
  $o(t^{-2})$. We formalize both the positive asymptotic statement under $\gamma(t) \in o(t^2)$
  (`tendsto_correctionFactor_one_of_isLittleO_sq` and
  `tendsto_correctionFactor_solveScheduleGamma_one_of_two_lt`) and explicit counterexamples
  (`tendsto_correctionFactor_two_counterexample`,
  `not_tendsto_correctionFactor_one_solveScheduleGamma_p_eq_one`, and
  `tendsto_correctionFactor_p_eq_two_counterexample`, covering $p = 1$ and $p = 2$) showing that
  $\gamma(t) \to 0$ and $\gamma(t) \in o(t^{-2})$ do not suffice for $\lim_{t \to 0^+} m(t) = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2509_24710

open scoped Asymptotics Topology

/-! ### 1. Dirac Score Trajectory and Correction Factor Derivation -/

/-- The score network $S_\theta(\sigma, x) = -(x - \mu)/\sigma^2$ corresponding to a Dirac delta
initial distribution centered at $\mu \in \mathbb{R}^d$. -/
noncomputable def diracScoreModel {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((σ ^ 2)⁻¹ • (x - μ))

theorem diracScoreModel_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diracScoreModel μ σ x = -((σ ^ 2)⁻¹ • (x - μ)) :=
  rfl

@[simp]
theorem diracScoreModel_self {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    diracScoreModel μ σ μ = 0 := by
  simp [diracScoreModel]

/-- One step of the standard score Euler discretization for a Dirac delta centered at $\mu$ under
the schedule $\sigma(t) = t$:
$$x_{i+1} = x_i - \frac{t_i - t_{i+1}}{t_i} (x_i - \mu).$$ -/
noncomputable def standardDiracUpdate {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - ((t_curr - t_next) / t_curr) • (x - μ)

theorem standardDiracUpdate_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    standardDiracUpdate μ t_curr t_next x = x - ((t_curr - t_next) / t_curr) • (x - μ) :=
  rfl

@[simp]
theorem standardDiracUpdate_self {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (t_curr t_next : ℝ) :
    standardDiracUpdate μ t_curr t_next μ = μ := by
  simp [standardDiracUpdate]

@[simp]
theorem standardDiracUpdate_same {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    standardDiracUpdate μ t t x = x := by
  simp [standardDiracUpdate]

/-- For the Dirac score model $S_\theta(\sigma, x) = -(x - \mu)/\sigma^2$ with $\sigma(t) = t$ and
$t_{\mathrm{curr}} \ne 0$, `standardEulerStep` evaluates to `standardDiracUpdate`. -/
theorem standardEulerStep_diracScoreModel {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {t_curr : ℝ} (ht : t_curr ≠ 0)
    (t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    standardEulerStep (diracScoreModel μ) id t_curr t_next x =
      standardDiracUpdate μ t_curr t_next x := by
  rw [standardEulerStep_def, diracScoreModel, standardDiracUpdate, deriv_id, id_eq,
    smul_neg, sub_neg_eq_add, smul_smul]
  have hscalar : (t_next - t_curr) * 1 * t_curr * (t_curr ^ 2)⁻¹ =
      -((t_curr - t_next) / t_curr) := by
    field_simp [ht]
    ring
  rw [hscalar, neg_smul, ← sub_eq_add_neg]

/-- Convex-combination form of `standardDiracUpdate`:
$$x_{i+1} = \left(1 - \frac{t_i - t_{i+1}}{t_i}\right) x_i + \frac{t_i - t_{i+1}}{t_i} \mu.$$ -/
theorem standardDiracUpdate_eq_convex_comb {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    standardDiracUpdate μ t_curr t_next x =
      (1 - (t_curr - t_next) / t_curr) • x + ((t_curr - t_next) / t_curr) • μ := by
  rw [standardDiracUpdate, smul_sub, sub_smul, one_smul]
  abel

/-- Displacement of `standardDiracUpdate` from the Dirac center $\mu$:
$$x_{i+1} - \mu = \left(1 - \frac{t_i - t_{i+1}}{t_i}\right) (x_i - \mu).$$ -/
theorem standardDiracUpdate_sub_center {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (t_curr t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    standardDiracUpdate μ t_curr t_next x - μ =
      (1 - (t_curr - t_next) / t_curr) • (x - μ) := by
  rw [standardDiracUpdate, sub_smul, one_smul]
  abel

/-- One-step contraction bound for `standardDiracUpdate`: if
$\Delta \le (t_{\mathrm{curr}} - t_{\mathrm{next}}) / t_{\mathrm{curr}} \le 1$, then
$\|x_{\mathrm{next}} - \mu\| \le (1 - \Delta) \|x - \mu\|$. -/
theorem norm_standardDiracUpdate_sub_le {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {t_curr t_next Δ : ℝ}
    (hΔ : Δ ≤ (t_curr - t_next) / t_curr) (hle : (t_curr - t_next) / t_curr ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖standardDiracUpdate μ t_curr t_next x - μ‖ ≤ (1 - Δ) * ‖x - μ‖ := by
  rw [standardDiracUpdate_sub_center, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hΔ 1) (norm_nonneg _)

/-- Multi-step geometric convergence bound for a Dirac trajectory $(x_m)_{m \in \mathbb{N}}$
evolving via `standardDiracUpdate`: if $\Delta \le (t_m - t_{m+1}) / t_m \le 1$ for all $m$, then
$$\|x_{i+k} - \mu\| \le (1 - \Delta)^k \|x_i - \mu\|.$$ -/
theorem norm_standardDiracTrajectory_sub_le {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (hx : ∀ m, x (m + 1) = standardDiracUpdate μ (t m) (t (m + 1)) (x m))
    (hΔ : ∀ m, Δ ≤ (t m - t (m + 1)) / t m)
    (hle : ∀ m, (t m - t (m + 1)) / t m ≤ 1) (i k : ℕ) :
    ‖x (i + k) - μ‖ ≤ (1 - Δ) ^ k * ‖x i - μ‖ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1mc : 0 ≤ 1 - Δ := sub_nonneg.mpr ((hΔ (i + k)).trans (hle (i + k)))
    rw [← Nat.add_assoc, hx (i + k)]
    calc
      ‖standardDiracUpdate μ (t (i + k)) (t (i + k + 1)) (x (i + k)) - μ‖ ≤
          (1 - Δ) * ‖x (i + k) - μ‖ :=
        norm_standardDiracUpdate_sub_le μ (hΔ (i + k)) (hle (i + k)) (x (i + k))
      _ ≤ (1 - Δ) * ((1 - Δ) ^ k * ‖x i - μ‖) :=
        mul_le_mul_of_nonneg_left ih h1mc
      _ = (1 - Δ) ^ (k + 1) * ‖x i - μ‖ := by
        rw [pow_succ', mul_assoc]

/-- Multi-step geometric convergence bound for a Dirac trajectory under a strictly positive time
schedule $t_m > 0$: positivity automatically yields $(t_m - t_{m+1}) / t_m \le 1$, so
$\Delta \le (t_m - t_{m+1}) / t_m$ suffices for $\|x_{i+k} - \mu\| \le (1 - \Delta)^k \|x_i -
  \mu\|$. -/
theorem norm_standardDiracTrajectory_sub_le_of_pos {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (ht : ∀ m, 0 < t m)
    (hx : ∀ m, x (m + 1) = standardDiracUpdate μ (t m) (t (m + 1)) (x m))
    (hΔ : ∀ m, Δ ≤ (t m - t (m + 1)) / t m) (i k : ℕ) :
    ‖x (i + k) - μ‖ ≤ (1 - Δ) ^ k * ‖x i - μ‖ := by
  refine norm_standardDiracTrajectory_sub_le μ t x Δ hx hΔ (fun m ↦ ?_) i k
  have hpos : 0 < t m := ht m
  have hnext : 0 < t (m + 1) := ht (m + 1)
  rw [div_le_one hpos]
  linarith

/-- Non-degenerate witness for `norm_standardDiracTrajectory_sub_le_of_pos` in dimension $d = 1$
with geometric time schedule $t_m = 2^{-m}$, contraction rate $\Delta = 1/2$, center $\mu = 0$,
and nonzero initial state $x_0 = (1)$. -/
theorem exists_standardDiracTrajectory_pos_witness :
    ∃ (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 1)),
      x 0 ≠ 0 ∧
      (∀ m, 0 < t m) ∧
      (∀ m, x (m + 1) = standardDiracUpdate 0 (t m) (t (m + 1)) (x m)) ∧
      (∀ m, (1 / 2 : ℝ) ≤ (t m - t (m + 1)) / t m) ∧
      ∀ k, ‖x k - 0‖ ≤ (1 / 2 : ℝ) ^ k := by
  let t : ℕ → ℝ := fun m ↦ (2 : ℝ)⁻¹ ^ m
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec x₀ (fun m xm ↦ standardDiracUpdate (0 : EuclideanSpace ℝ (Fin 1)) (t m) (t (m + 1)) xm)
  have ht : ∀ m, 0 < t m := fun m ↦ by positivity
  have hx : ∀ m, x (m + 1) = standardDiracUpdate 0 (t m) (t (m + 1)) (x m) := fun _ ↦ rfl
  have hΔ : ∀ m, (1 / 2 : ℝ) ≤ (t m - t (m + 1)) / t m := by
    intro m
    have htm : t m ≠ 0 := (ht m).ne'
    have hsucc : t (m + 1) = t m * (2 : ℝ)⁻¹ := pow_succ (2 : ℝ)⁻¹ m
    rw [hsucc]
    have heq : (t m - t m * (2 : ℝ)⁻¹) / t m = 1 / 2 := by
      field_simp [htm]
      ring
    linarith
  have hx0_norm : ‖x 0‖ = 1 := by
    change ‖x₀‖ = 1
    rw [EuclideanSpace.norm_eq]
    simp [x₀]
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx0_norm
    exact zero_ne_one hx0_norm
  refine ⟨t, x, hx0_ne, ht, hx, hΔ, fun k ↦ ?_⟩
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hbound := norm_standardDiracTrajectory_sub_le_of_pos 0 t x (1 / 2) ht hx hΔ 0 k
  simp only [zero_add, h12, sub_zero, hx0_norm, mul_one] at hbound
  rw [sub_zero]
  exact hbound

/-- The $\sigma$-derivative of the Dirac score model $S_\theta(\sigma, x) = -(x - \mu)/\sigma^2$
for $\sigma \ne 0$ is
$$\frac{\mathrm{d}}{\mathrm{d}\sigma} S_\theta(\sigma, x) = \frac{2(x - \mu)}{\sigma^3}.$$ -/
theorem hasDerivAt_diracScoreModel_sigma {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ diracScoreModel μ s x) ((2 / σ ^ 3) • (x - μ)) σ := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by
    simpa using hasDerivAt_pow 2 σ
  have hinv : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-(2 * σ) / (σ ^ 2) ^ 2) σ :=
    hpow.inv (pow_ne_zero 2 hσ)
  have hneg : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) (-(-(2 * σ) / (σ ^ 2) ^ 2)) σ :=
    hinv.neg
  have hscalar : -(-(2 * σ) / (σ ^ 2) ^ 2) = 2 / σ ^ 3 := by
    field_simp [hσ]
  rw [hscalar] at hneg
  have hsmul := hneg.smul_const (x - μ)
  simpa [diracScoreModel, neg_smul] using hsmul

/-- For $\sigma \ne 0$, the derivative $\frac{\mathrm{d}}{\mathrm{d}\sigma} S_\theta(\sigma, x)$ of
`diracScoreModel` is $(2 / \sigma^3) \cdot (x - \mu)$. -/
theorem deriv_diracScoreModel_sigma {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ diracScoreModel μ s x) σ = (2 / σ ^ 3) • (x - μ) :=
  (hasDerivAt_diracScoreModel_sigma μ hσ x).deriv

/-- For $\sigma \ne 0$, `diracScoreModel μ (·) x` is differentiable at $\sigma$. -/
theorem differentiableAt_diracScoreModel_sigma {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun s ↦ diracScoreModel μ s x) σ :=
  (hasDerivAt_diracScoreModel_sigma μ hσ x).differentiableAt

/-- Explicit evaluation of `modifiedInferenceStep` on `diracScoreModel`:
$$x_{i+1} = x_i - m(t_i) \frac{t_i - t_{i+1}}{t_i}
  \left(1 + \gamma(t_i) - \frac{b \gamma(t_i)}{t_i^2}\right) (x_i - \mu).$$ -/
theorem modifiedInferenceStep_diracScoreModel {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (b m_val γ_val : ℝ) {t_curr : ℝ} (ht : t_curr ≠ 0)
    (t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedInferenceStep (diracScoreModel μ) b m_val γ_val t_curr t_next x =
      x - (m_val * ((t_curr - t_next) / t_curr) *
        (1 + γ_val - b * γ_val / t_curr ^ 2)) • (x - μ) := by
  rw [modifiedInferenceStep_def, deriv_diracScoreModel_sigma μ ht x, diracScoreModel,
    smul_neg, smul_smul, smul_smul, ← neg_smul, ← add_smul, smul_smul]
  have hscalar :
      m_val * (t_next - t_curr) * t_curr *
          (-((1 + γ_val) * (t_curr ^ 2)⁻¹) + b * γ_val / (2 * t_curr) * (2 / t_curr ^ 3)) =
        m_val * ((t_curr - t_next) / t_curr) * (1 + γ_val - b * γ_val / t_curr ^ 2) := by
    field_simp [ht]
    ring
  rw [hscalar]

/-- The correction factor
$$m(t_i) = \left(1 + \gamma(t_i) - \frac{b \gamma(t_i)}{t_i^2}\right)^{-1}$$
chosen so that `modifiedInferenceStep` matches `standardDiracUpdate` on Dirac delta
distributions. -/
noncomputable def correctionFactor (b γ_val t_curr : ℝ) : ℝ :=
  (1 + γ_val - b * γ_val / t_curr ^ 2)⁻¹

theorem correctionFactor_def (b γ_val t_curr : ℝ) :
    correctionFactor b γ_val t_curr = (1 + γ_val - b * γ_val / t_curr ^ 2)⁻¹ :=
  rfl

@[simp]
theorem correctionFactor_zero_gamma (b t_curr : ℝ) :
    correctionFactor b 0 t_curr = 1 := by
  simp [correctionFactor]

/-- Under the schedule relation $a \gamma^{2/p} + b \gamma = t^2$ with $t \ne 0$, the denominator
of `correctionFactor` satisfies the identity
$$1 + \gamma - \frac{b \gamma}{t^2} = \frac{a \gamma^{2/p}}{t^2} + \gamma.$$ -/
theorem correctionFactor_denom_eq_of_schedulePoly {a b p γ t : ℝ}
    (ht : t ≠ 0) (hsched : schedulePoly a b p γ = t ^ 2) :
    1 + γ - b * γ / t ^ 2 = a * γ ^ (2 / p) / t ^ 2 + γ := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hbγ : b * γ = t ^ 2 - a * γ ^ (2 / p) := by
    rw [← hsched, schedulePoly_def]
    ring
  rw [hbγ]
  field_simp [ht2]
  ring

/-- Under the schedule relation $a \gamma^{2/p} + b \gamma = t^2$ with $a, \gamma, t > 0$, the
denominator $1 + \gamma - b \gamma / t^2$ of `correctionFactor` is strictly positive. -/
theorem correctionFactor_denom_pos_of_schedulePoly {a b p γ t : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (ht : 0 < t) (hsched : schedulePoly a b p γ = t ^ 2) :
    0 < 1 + γ - b * γ / t ^ 2 := by
  rw [correctionFactor_denom_eq_of_schedulePoly ht.ne' hsched]
  exact add_pos (div_pos (mul_pos ha (Real.rpow_pos_of_pos hγ _)) (sq_pos_of_pos ht)) hγ

/-- Under the schedule relation $a \gamma^{2/p} + b \gamma = t^2$ with $a, \gamma, t > 0$,
`correctionFactor b γ t` is strictly positive. -/
theorem correctionFactor_pos_of_schedulePoly {a b p γ t : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (ht : 0 < t) (hsched : schedulePoly a b p γ = t ^ 2) :
    0 < correctionFactor b γ t :=
  inv_pos.mpr (correctionFactor_denom_pos_of_schedulePoly ha hγ ht hsched)

/-- For $a, b, p, t > 0$, the denominator $1 + \gamma(t) - b \gamma(t) / t^2$ of
`correctionFactor b (solveScheduleGamma a b p t) t` is strictly positive. -/
theorem correctionFactor_denom_pos_solveScheduleGamma {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    0 < 1 + solveScheduleGamma a b p t - b * solveScheduleGamma a b p t / t ^ 2 :=
  correctionFactor_denom_pos_of_schedulePoly ha (solveScheduleGamma_pos ha hb hp ht) ht
    (schedulePoly_solveScheduleGamma ha hb hp ht)

/-- For $a, b, p, t > 0$, the correction factor `correctionFactor b (solveScheduleGamma a b p t) t`
is strictly positive. -/
theorem correctionFactor_pos_solveScheduleGamma {a b p t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (ht : 0 < t) :
    0 < correctionFactor b (solveScheduleGamma a b p t) t :=
  inv_pos.mpr (correctionFactor_denom_pos_solveScheduleGamma ha hb hp ht)

/-- Choosing $m(t_i) = \mathrm{correctionFactor}\;b\;\gamma_i\;t_i$ forces `modifiedInferenceStep`
on the Dirac score model `diracScoreModel μ` to match `standardDiracUpdate μ` whenever
$t_i \ne 0$ and $1 + \gamma_i - b \gamma_i / t_i^2 \ne 0$. -/
theorem modifiedInferenceStep_diracScoreModel_correctionFactor {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (b γ_val : ℝ) {t_curr : ℝ} (ht : t_curr ≠ 0)
    (hdenom : 1 + γ_val - b * γ_val / t_curr ^ 2 ≠ 0)
    (t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedInferenceStep (diracScoreModel μ) b (correctionFactor b γ_val t_curr)
        γ_val t_curr t_next x =
      standardDiracUpdate μ t_curr t_next x := by
  rw [modifiedInferenceStep_diracScoreModel μ b _ γ_val ht t_next x, correctionFactor,
    standardDiracUpdate]
  have hscalar :
      (1 + γ_val - b * γ_val / t_curr ^ 2)⁻¹ * ((t_curr - t_next) / t_curr) *
          (1 + γ_val - b * γ_val / t_curr ^ 2) =
        (t_curr - t_next) / t_curr := by
    calc
      (1 + γ_val - b * γ_val / t_curr ^ 2)⁻¹ * ((t_curr - t_next) / t_curr) *
          (1 + γ_val - b * γ_val / t_curr ^ 2) =
          ((1 + γ_val - b * γ_val / t_curr ^ 2)⁻¹ * (1 + γ_val - b * γ_val / t_curr ^ 2)) *
            ((t_curr - t_next) / t_curr) := by ring
      _ = (t_curr - t_next) / t_curr := by
          rw [inv_mul_cancel₀ hdenom, one_mul]
  rw [hscalar]

/-- Whenever $\gamma_i > 0$ satisfies the schedule equation $a \gamma_i^{2/p} + b \gamma_i = t_i^2$
with $a, t_i > 0$, `modifiedInferenceStep` on `diracScoreModel μ` with
$m_i = \mathrm{correctionFactor}\;b\;\gamma_i\;t_i$ coincides with `standardDiracUpdate μ`. -/
theorem modifiedInferenceStep_diracScoreModel_of_schedulePoly {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {a b p γ_val t_curr : ℝ}
    (ha : 0 < a) (hγ : 0 < γ_val) (ht : 0 < t_curr)
    (hsched : schedulePoly a b p γ_val = t_curr ^ 2)
    (t_next : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    modifiedInferenceStep (diracScoreModel μ) b (correctionFactor b γ_val t_curr)
        γ_val t_curr t_next x =
      standardDiracUpdate μ t_curr t_next x :=
  modifiedInferenceStep_diracScoreModel_correctionFactor μ b γ_val ht.ne'
    (correctionFactor_denom_pos_of_schedulePoly ha hγ ht hsched).ne' t_next x

/-- Multi-step geometric convergence bound for a Dirac trajectory $(x_m)_{m \in \mathbb{N}}$
evolving via `modifiedInferenceStep` with `solveScheduleGamma a b p` and `correctionFactor`
over a strictly positive time grid $t_m > 0$. -/
theorem norm_modifiedInferenceTrajectory_sub_le {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (ht : ∀ m, 0 < t m)
    (hx : ∀ m, x (m + 1) = modifiedInferenceStep (diracScoreModel μ) b
      (correctionFactor b (solveScheduleGamma a b p (t m)) (t m))
      (solveScheduleGamma a b p (t m)) (t m) (t (m + 1)) (x m))
    (hΔ : ∀ m, Δ ≤ (t m - t (m + 1)) / t m) (i k : ℕ) :
    ‖x (i + k) - μ‖ ≤ (1 - Δ) ^ k * ‖x i - μ‖ := by
  refine norm_standardDiracTrajectory_sub_le_of_pos μ t x Δ ht (fun m ↦ ?_) hΔ i k
  rw [hx m]
  exact modifiedInferenceStep_diracScoreModel_of_schedulePoly μ ha
    (solveScheduleGamma_pos ha hb hp (ht m)) (ht m)
    (schedulePoly_solveScheduleGamma ha hb hp (ht m)) (t (m + 1)) (x m)

/-- Multi-step geometric convergence bound for a Dirac trajectory $(x_m)_{m \in \mathbb{N}}$
evolving via `generalModifiedEulerStep` under the EDM schedule $\sigma(t) = \gamma(t)^{1/p}$,
$\gamma(t) = \mathrm{solveScheduleGamma}\;a\;b\;p\;t$, and `correctionFactor` over a strictly
positive time grid $t_m > 0$. -/
theorem norm_generalModifiedEulerTrajectory_sub_le {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (t : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (Δ : ℝ)
    (ht : ∀ m, 0 < t m)
    (hx : ∀ m, x (m + 1) = generalModifiedEulerStep (diracScoreModel μ) a b
      (fun s ↦ (solveScheduleGamma a b p s) ^ (1 / p))
      (solveScheduleGamma a b p)
      (fun s ↦ correctionFactor b (solveScheduleGamma a b p s) s)
      (t m) (t (m + 1)) (x m))
    (hΔ : ∀ m, Δ ≤ (t m - t (m + 1)) / t m) (i k : ℕ) :
    ‖x (i + k) - μ‖ ≤ (1 - Δ) ^ k * ‖x i - μ‖ := by
  refine norm_modifiedInferenceTrajectory_sub_le μ ha hb hp t x Δ ht (fun m ↦ ?_) hΔ i k
  rw [hx m]
  exact generalModifiedEulerStep_solveScheduleGamma_eq_modifiedInferenceStep
    (diracScoreModel μ) ha hb hp
    (fun s ↦ correctionFactor b (solveScheduleGamma a b p s) s)
    (ht m) (t (m + 1)) (x m) (differentiableAt_diracScoreModel_sigma μ (ht m).ne' (x m))

/-! ### 2. Small-Time Asymptotics of the Correction Factor -/

/-- If $\gamma(t) \in o(t^2)$ as $t \to 0^+$, then $\lim_{t \to 0^+} \gamma(t) = 0$ and the
correction factor $m(t) = (1 + \gamma(t) - b \gamma(t) / t^2)^{-1}$ satisfies
$\lim_{t \to 0^+} m(t) = 1$. -/
theorem tendsto_correctionFactor_one_of_isLittleO_sq (b : ℝ) {γ : ℝ → ℝ}
    (ho : γ =o[nhdsWithin 0 (Set.Ioi 0)] (fun t : ℝ ↦ t ^ 2)) :
    Filter.Tendsto (fun t ↦ correctionFactor b (γ t) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hsq0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hγ0 : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    ho.trans_tendsto hsq0
  have hdiv : Filter.Tendsto (fun t ↦ γ t / t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    ho.tendsto_div_nhds_zero
  have hmul : Filter.Tendsto (fun t ↦ b * γ t / t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul' : Filter.Tendsto (fun t ↦ b * (γ t / t ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (b * 0)) :=
      tendsto_const_nhds.mul hdiv
    simpa [mul_div_assoc] using hmul'
  have hdenom : Filter.Tendsto (fun t ↦ 1 + γ t - b * γ t / t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds.add hγ0).sub hmul
  simpa [correctionFactor] using hdenom.inv₀ one_ne_zero

/-- For $a, b, p > 0$, the schedule solution `solveScheduleGamma a b p t` converges to $0$ as
$t \to 0^+$. -/
theorem tendsto_solveScheduleGamma_zero {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    Filter.Tendsto (solveScheduleGamma a b p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hupper : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq : Filter.Tendsto (fun t : ℝ ↦ t ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hsq.div_const b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall (fun t ↦ solveScheduleGamma_nonneg a b p t)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact solveScheduleGamma_le_sq_div ha hb hp ht

/-- For $a, b > 0$ and $p > 2$, the schedule solution `solveScheduleGamma a b p` satisfies
$\gamma(t) \in o(t^2)$ as $t \to 0^+$. -/
theorem isLittleO_solveScheduleGamma_sq_of_two_lt {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 2 < p) :
    (solveScheduleGamma a b p) =o[nhdsWithin 0 (Set.Ioi 0)] (fun t : ℝ ↦ t ^ 2) := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hexp : 0 < 1 - 2 / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hγ0 := tendsto_solveScheduleGamma_zero ha hb hp0
    have hrpow : Filter.Tendsto (fun t : ℝ ↦ a⁻¹ * (solveScheduleGamma a b p t) ^ (1 - 2 / p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : Continuous (fun x : ℝ ↦ a⁻¹ * x ^ (1 - 2 / p)) :=
        continuous_const.mul (continuous_id.rpow_const (fun _ ↦ Or.inr hexp.le))
      have h0 : a⁻¹ * (0 : ℝ) ^ (1 - 2 / p) = 0 := by
        rw [Real.zero_rpow hexp.ne', mul_zero]
      have hcomp : Filter.Tendsto (fun t : ℝ ↦ a⁻¹ * (solveScheduleGamma a b p t) ^ (1 - 2 / p))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (a⁻¹ * (0 : ℝ) ^ (1 - 2 / p))) :=
        hcont.continuousAt.tendsto.comp hγ0
      rwa [h0] at hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (solveScheduleGamma_nonneg a b p t) (sq_nonneg t)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      set γ := solveScheduleGamma a b p t
      have hγ : 0 < γ := solveScheduleGamma_pos ha hb hp0 ht
      have hsched := schedulePoly_solveScheduleGamma ha hb hp0 ht
      have hle_t2 : a * γ ^ (2 / p) ≤ t ^ 2 := by
        rw [← hsched, schedulePoly_def]
        linarith [mul_pos hb hγ]
      have hγ_split : γ = γ ^ (2 / p) * γ ^ (1 - 2 / p) := by
        rw [← Real.rpow_add hγ, add_sub_cancel, Real.rpow_one]
      have hpos_aγ : 0 < a * γ ^ (2 / p) := mul_pos ha (Real.rpow_pos_of_pos hγ _)
      calc
        γ / t ^ 2 ≤ γ / (a * γ ^ (2 / p)) :=
          div_le_div_of_nonneg_left hγ.le hpos_aγ hle_t2
        _ = (γ ^ (2 / p) * γ ^ (1 - 2 / p)) / (a * γ ^ (2 / p)) := by
          rw [← hγ_split]
        _ = a⁻¹ * γ ^ (1 - 2 / p) := by
          have hne : γ ^ (2 / p) ≠ 0 := (Real.rpow_pos_of_pos hγ _).ne'
          field_simp [ha.ne', hne]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) hsq
    exact absurd hsq (sq_pos_of_pos ht).ne'

/-- Under the schedule $\gamma(t) = \mathrm{solveScheduleGamma}\;a\;b\;p\;t$ with
$a, b > 0$ and $p > 2$, the correction factor converges to $1$ as $t \to 0^+$. -/
theorem tendsto_correctionFactor_solveScheduleGamma_one_of_two_lt {a b p : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 2 < p) :
    Filter.Tendsto (fun t ↦ correctionFactor b (solveScheduleGamma a b p t) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  tendsto_correctionFactor_one_of_isLittleO_sq b
    (isLittleO_solveScheduleGamma_sq_of_two_lt ha hb hp)

/-- Counterexample to the literal exponent $-2$ in $\gamma(t) \in o(t^{-2})$: for $b > 0$, the
schedule $\gamma(t) = t^2 / (2b)$ satisfies $\lim_{t \to 0^+} \gamma(t) = 0$ and
$\gamma(t) \in o(t^{-2})$ as $t \to 0^+$, yet $\lim_{t \to 0^+} m(t) = 2 \ne 1$. -/
theorem tendsto_correctionFactor_two_counterexample {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / (2 * b)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (fun t : ℝ ↦ t ^ 2 / (2 * b)) =o[nhdsWithin 0 (Set.Ioi 0)] (fun t : ℝ ↦ t ^ (-2 : ℤ)) ∧
    Filter.Tendsto (fun t : ℝ ↦ correctionFactor b (t ^ 2 / (2 * b)) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have hsq0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hγ0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / (2 * b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hsq0.div_const (2 * b)
  refine ⟨hγ0, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff_tendsto']
    · have h4 : Filter.Tendsto (fun t : ℝ ↦ (t ^ 2 / (2 * b)) * t ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * 0)) := hγ0.mul hsq0
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [zpow_neg, div_inv_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (zpow_ne_zero (-2) ht.ne')
  · have hdenom : Filter.Tendsto (fun t : ℝ ↦ (2 : ℝ)⁻¹ + t ^ 2 / (2 * b))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 : ℝ)⁻¹) := by
      simpa using tendsto_const_nhds.add hγ0
    have hinv : Filter.Tendsto (fun t : ℝ ↦ ((2 : ℝ)⁻¹ + t ^ 2 / (2 * b))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 : ℝ)) := by
      simpa using hdenom.inv₀ (inv_ne_zero two_ne_zero)
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [correctionFactor]
    congr 1
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    field_simp [hb.ne', ht2]
    ring

/-- Under the schedule $\gamma(t) = \mathrm{solveScheduleGamma}\;a\;b\;1\;t$ with $p = 1$
and $a, b > 0$, we have $\lim_{t \to 0^+} \gamma(t) = 0$ and $\gamma(t) \in o(t^{-2})$, yet
$\lim_{t \to 0^+} (1 + \gamma(t) - b \gamma(t) / t^2) = 0$ and the correction factor does not
converge to $1$. -/
theorem not_tendsto_correctionFactor_one_solveScheduleGamma_p_eq_one
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.Tendsto (solveScheduleGamma a b 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (solveScheduleGamma a b 1) =o[nhdsWithin 0 (Set.Ioi 0)] (fun t : ℝ ↦ t ^ (-2 : ℤ)) ∧
    Filter.Tendsto (fun t : ℝ ↦ 1 + solveScheduleGamma a b 1 t -
        b * solveScheduleGamma a b 1 t / t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ¬ Filter.Tendsto (fun t : ℝ ↦ correctionFactor b (solveScheduleGamma a b 1 t) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hγ0 : Filter.Tendsto (solveScheduleGamma a b 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_solveScheduleGamma_zero ha hb zero_lt_one
  have hsq0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have ho : (solveScheduleGamma a b 1) =o[nhdsWithin 0 (Set.Ioi 0)]
      (fun t : ℝ ↦ t ^ (-2 : ℤ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hprod : Filter.Tendsto (fun t : ℝ ↦ solveScheduleGamma a b 1 t * t ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * 0)) := hγ0.mul hsq0
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [zpow_neg, div_inv_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (zpow_ne_zero (-2) ht.ne')
  have hdenom0 : Filter.Tendsto (fun t : ℝ ↦ 1 + solveScheduleGamma a b 1 t -
        b * solveScheduleGamma a b 1 t / t ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hupper : Filter.Tendsto (fun t : ℝ ↦ (a / b + 1) * solveScheduleGamma a b 1 t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_const_nhds.mul hγ0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (correctionFactor_denom_pos_of_schedulePoly ha
        (solveScheduleGamma_pos ha hb zero_lt_one ht) ht
        (schedulePoly_solveScheduleGamma ha hb zero_lt_one ht)).le
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      set γ := solveScheduleGamma a b 1 t
      have hγ : 0 < γ := solveScheduleGamma_pos ha hb zero_lt_one ht
      have hsched := schedulePoly_solveScheduleGamma ha hb zero_lt_one ht
      rw [correctionFactor_denom_eq_of_schedulePoly ht.ne' hsched]
      have hrpow2 : γ ^ (2 / (1 : ℝ)) = γ ^ 2 := by
        rw [div_one]
        exact Real.rpow_two γ
      rw [hrpow2]
      have hbt2 : b * γ ≤ t ^ 2 := by
        rw [← hsched, schedulePoly_def, hrpow2]
        linarith [mul_pos ha (sq_pos_of_pos hγ)]
      have hdiv_le : a * γ ^ 2 / t ^ 2 ≤ a * γ ^ 2 / (b * γ) :=
        div_le_div_of_nonneg_left (mul_nonneg ha.le (sq_nonneg γ)) (mul_pos hb hγ) hbt2
      have hsimp : a * γ ^ 2 / (b * γ) + γ = (a / b + 1) * γ := by
        field_simp [hb.ne', hγ.ne']
      linarith
  refine ⟨hγ0, ho, hdenom0, ?_⟩
  intro hcorr1
  have hmul0 : Filter.Tendsto
      (fun t : ℝ ↦ (1 + solveScheduleGamma a b 1 t - b * solveScheduleGamma a b 1 t / t ^ 2) *
        correctionFactor b (solveScheduleGamma a b 1 t) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * 1)) :=
    hdenom0.mul hcorr1
  rw [mul_one] at hmul0
  have hmul1 : Filter.Tendsto
      (fun t : ℝ ↦ (1 + solveScheduleGamma a b 1 t - b * solveScheduleGamma a b 1 t / t ^ 2) *
        correctionFactor b (solveScheduleGamma a b 1 t) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpos := correctionFactor_denom_pos_of_schedulePoly ha
      (solveScheduleGamma_pos ha hb zero_lt_one ht) ht
      (schedulePoly_solveScheduleGamma ha hb zero_lt_one ht)
    rw [correctionFactor, mul_inv_cancel₀ hpos.ne']
  exact zero_ne_one (tendsto_nhds_unique hmul0 hmul1)

/-- For $a, b, t > 0$ and threshold exponent $p = 2$, the schedule equation
$a \gamma + b \gamma = t^2$ has the explicit solution $\gamma(t) = t^2 / (a + b)$. -/
theorem solveScheduleGamma_two {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    solveScheduleGamma a b 2 t = t ^ 2 / (a + b) := by
  have hab : 0 < a + b := add_pos ha hb
  have hγ : 0 < t ^ 2 / (a + b) := div_pos (sq_pos_of_pos ht) hab
  have hsched : schedulePoly a b 2 (t ^ 2 / (a + b)) = t ^ 2 := by
    rw [schedulePoly_def, div_self two_ne_zero, Real.rpow_one]
    field_simp [hab.ne']
  exact (eq_solveScheduleGamma_of_schedulePoly_eq_sq ha hb zero_lt_two ht hγ hsched).symm

/-- Sharpness witness for the $p > 2$ threshold: for $a, b > 0$ and $p = 2$, the schedule solution
satisfies $\gamma(t) = t^2 / (a + b)$ for all $t > 0$, and the correction factor converges to
$(a + b) / a \ne 1$ as $t \to 0^+$. -/
theorem tendsto_correctionFactor_p_eq_two_counterexample {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ t : ℝ, 0 < t → solveScheduleGamma a b 2 t = t ^ 2 / (a + b)) ∧
    Filter.Tendsto (fun t : ℝ ↦ correctionFactor b (solveScheduleGamma a b 2 t) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((a + b) / a)) ∧
    (a + b) / a ≠ 1 := by
  have hab : 0 < a + b := add_pos ha hb
  refine ⟨fun t ht ↦ solveScheduleGamma_two ha hb ht, ?_, ?_⟩
  · have hsq0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hγ0 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / (a + b))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using hsq0.div_const (a + b)
    have hdenom : Filter.Tendsto (fun t : ℝ ↦ a / (a + b) + t ^ 2 / (a + b))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (a / (a + b))) := by
      simpa using tendsto_const_nhds.add hγ0
    have hne : a / (a + b) ≠ 0 := div_ne_zero ha.ne' hab.ne'
    have hinv : Filter.Tendsto (fun t : ℝ ↦ (a / (a + b) + t ^ 2 / (a + b))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((a + b) / a)) := by
      simpa [inv_div] using hdenom.inv₀ hne
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [solveScheduleGamma_two ha hb ht, correctionFactor]
    congr 1
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    field_simp [hab.ne', ht2]
    ring
  · intro h
    have h1 : a + b = a := (div_eq_one_iff_eq ha.ne').mp h
    linarith

end Papers.arxiv_2509_24710

end
