module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13017.ExactPenalty
public import Papers.arxiv_2512_13017.Recurrence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance-Reduced Hinge-Proximal SGD (VR-HPS): Algorithm, Dual Tracking, and Variance Bounds

Formalization of the Variance-Reduced Hinge-Proximal Stochastic Gradient Descent (VR-HPS)
algorithm, its decoupled dual subgradient tracking recursion (Lemma 1 and Appendix B), and its
SVRG gradient estimator unbiasedness, variance bound, checkpoint recursion, and Lyapunov
potential for Rajoriya, Pradhan, and Rajawat, *Hinge-Proximal Stochastic Gradient Methods for
Convex Optimization with Functional Constraints* (`arXiv:2512.13017`), proved under standard Lean
axioms. See `Papers/arxiv_2512_13017/VRHPSRates.lean` for the single-step Lyapunov contraction,
`O((m^2 + m + n) / T^2)` convergence rates, and `O(n + (m + √(m + n)) / √ε)` SFO complexity.

## Main declarations

* `Papers.arxiv_2512_13017.vrhpsGradEst`, `Papers.arxiv_2512_13017.vrhpsStepPMF`,
  `Papers.arxiv_2512_13017.vrhpsStep`, `Papers.arxiv_2512_13017.vrhpsStep_yAvg_eq`,
  `Papers.arxiv_2512_13017.vrhpsPenaltyParam`, `Papers.arxiv_2512_13017.vrhpsCheckL`,
  `Papers.arxiv_2512_13017.vrhpsStepsize`,
  `Papers.arxiv_2512_13017.vrhpsStepsize_eq_reclemStepsize`,
  `Papers.arxiv_2512_13017.vrhpsTraj`: SVRG gradient estimator, product sampling law,
  primal-dual state transition, running-average identity, exact-penalty parameter, diminishing
  step-size schedule, and multi-step trajectory of VR-HPS.
* `Papers.arxiv_2512_13017.vrhps_yComp_norm_sq_sub_eq`,
  `Papers.arxiv_2512_13017.vrhps_yjt1term_eq`,
  `Papers.arxiv_2512_13017.vrhps_yComp_expected_sq_dist_le`: deterministic dual-update
  identity, coordinate-decoupling expectation identity, and full expectation inequality for the
  auxiliary dual components.
* `Papers.arxiv_2512_13017.vrhps_gradEst_unbiased`,
  `Papers.arxiv_2512_13017.vrhps_gradEst_variance_le`,
  `Papers.arxiv_2512_13017.vrhps_checkpoint_rec`,
  `Papers.arxiv_2512_13017.vrhpsLyapunovPhi`: SVRG unbiasedness, variance bound,
  probabilistic checkpoint recursion, and Lyapunov potential.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Section 4 (`\label{sec:vrhps}`, `\eqref{yupdate}`–`\eqref{yjtupdate}`,
  lines 502–540): `vrhpsGradEst`, `vrhpsStepPMF`, `vrhpsStep`, `vrhpsStep_yAvg_eq`,
  `vrhpsTraj`.
* Lemma `\ref{lem1}` (`\eqref{eqlem1}`, lines 544–551) and Supplementary Section B
  (`\label{prooflem1}`, `\eqref{norm-y}`–`\eqref{yjt1term}`, lines 1063–1096):
  `vrhps_yComp_norm_sq_sub_eq`, `vrhps_yjt1term_eq`, `vrhps_yComp_j_step_diff_eq`,
  `vrhps_yComp_step_sum_norm_sq_le`, `vrhps_yComp_expected_sq_dist_le`.
* Theorem `\ref{vrhps-thm}` (`\eqref{vrhps-proof1}`–`\eqref{mainrec-vr}`, lines 554–607):
  `vrhpsPenaltyParam`, `vrhpsCheckL`, `vrhpsStepsize`, `vrhpsStepsize_eq_reclemStepsize`,
  `vrhps_gradEst_unbiased`, `vrhps_gradEst_variance_le`, `vrhps_checkpoint_rec`,
  `vrhpsLyapunovPhi`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Algorithm Definitions, Step-Size Schedule, and Trajectory API -/

section Definitions

/-- SVRG variance-reduced gradient estimator
`v_t = df i x - df i xBar + (n : ℝ)⁻¹ • ∑ k, df k xBar` at current iterate `x`, checkpoint
`xBar`, and sampled objective index `i : Fin n`. -/
@[expose] def vrhpsGradEst {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (df : Fin n → H → H) (x xBar : H) (i : Fin n) : H :=
  df i x - df i xBar + (n : ℝ)⁻¹ • ∑ k : Fin n, df k xBar

/-- Defining formula for `vrhpsGradEst`. -/
theorem vrhpsGradEst_def {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (df : Fin n → H → H) (x xBar : H) (i : Fin n) :
    vrhpsGradEst df x xBar i = df i x - df i xBar + (n : ℝ)⁻¹ • ∑ k : Fin n, df k xBar :=
  rfl

/-- Single-iteration product PMF on `Fin n × Fin m × Fin n` for VR-HPS: independent uniform
samples `(i_t, j_t, b_t)` where `b_t = 0` triggers a checkpoint refresh (`xBar' = x`) with
probability `1 / n`. -/
@[expose] def vrhpsStepPMF {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    PMF (Fin n × Fin m × Fin n) :=
  (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩).prod
    ((@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩).prod (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩))

/-- Defining formula for `vrhpsStepPMF`. -/
theorem vrhpsStepPMF_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    vrhpsStepPMF hn hm =
      (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩).prod
        ((@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩).prod
          (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩)) :=
  rfl

/-- Real probability mass of `vrhpsStepPMF hn hm` at every triple `(i, j, b)`. -/
theorem vrhpsStepPMF_apply_toReal {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ijb : Fin n × Fin m × Fin n) :
    (vrhpsStepPMF hn hm ijb).toReal = (n : ℝ)⁻¹ * ((m : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
  rw [vrhpsStepPMF_def, pmf_prod_apply_toReal, pmf_prod_apply_toReal,
    @uniformFintype_fin_apply_toReal n ⟨⟨0, hn⟩⟩, @uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩,
    @uniformFintype_fin_apply_toReal n ⟨⟨0, hn⟩⟩]

/-- Single iteration of VR-HPS (`\eqref{eq-vrhps-up1}`, `\eqref{yjtupdate}`),
mapping `(x, xBar, yComp)` and random triple `(i, j, b)` to `(xNext, xBarNext, yCompNext)`. -/
@[expose] def vrhpsStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (state : H × H × (Fin m → H)) (ijb : Fin n × Fin m × Fin n) :
    H × H × (Fin m → H) :=
  let x := state.1
  let xBar := state.2.1
  let yComp := state.2.2
  let i := ijb.1
  let j := ijb.2.1
  let b := ijb.2.2
  let v := vrhpsGradEst df x xBar i
  let yAvg := (m : ℝ)⁻¹ • ∑ k : Fin m, yComp k
  let xNext := hingeProxStep h γ g dg j η x (x - (η : ℝ) • v - (η : ℝ) • yAvg + (η : ℝ) • yComp j)
  let xBarNext := if b.val = 0 then x else xBar
  let yCompNext :=
    Function.update yComp j (yComp j + (2 * (η : ℝ))⁻¹ • (x - xNext) - (v + yAvg))
  (xNext, xBarNext, yCompNext)

/-- Defining formula for `vrhpsStep`. -/
theorem vrhpsStep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (state : H × H × (Fin m → H)) (ijb : Fin n × Fin m × Fin n) :
    vrhpsStep df h γ g dg η state ijb =
      let x := state.1
      let xBar := state.2.1
      let yComp := state.2.2
      let i := ijb.1
      let j := ijb.2.1
      let b := ijb.2.2
      let v := vrhpsGradEst df x xBar i
      let yAvg := (m : ℝ)⁻¹ • ∑ k : Fin m, yComp k
      let xNext :=
        hingeProxStep h γ g dg j η x (x - (η : ℝ) • v - (η : ℝ) • yAvg + (η : ℝ) • yComp j)
      let xBarNext := if b.val = 0 then x else xBar
      let yCompNext :=
        Function.update yComp j (yComp j + (2 * (η : ℝ))⁻¹ • (x - xNext) - (v + yAvg))
      (xNext, xBarNext, yCompNext) :=
  rfl

/-- Primal iterate produced by `vrhpsStep` (`\eqref{eq-vrhps-up1}`). -/
theorem vrhpsStep_fst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (state : H × H × (Fin m → H)) (ijb : Fin n × Fin m × Fin n) :
    (vrhpsStep df h γ g dg η state ijb).1 =
      hingeProxStep h γ g dg ijb.2.1 η state.1
        (state.1 - (η : ℝ) • vrhpsGradEst df state.1 state.2.1 ijb.1 -
          (η : ℝ) • ((m : ℝ)⁻¹ • ∑ k : Fin m, state.2.2 k) +
          (η : ℝ) • state.2.2 ijb.2.1) :=
  rfl

/-- Checkpoint iterate produced by `vrhpsStep`. -/
theorem vrhpsStep_snd_fst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (state : H × H × (Fin m → H)) (ijb : Fin n × Fin m × Fin n) :
    (vrhpsStep df h γ g dg η state ijb).2.1 =
      if ijb.2.2.val = 0 then state.1 else state.2.1 :=
  rfl

/-- Updated `j`-th dual component produced by `vrhpsStep` (`\eqref{yjtupdate}`). -/
@[simp, grind =]
theorem vrhpsStep_snd_snd_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m : ℕ} (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (η : ℝ≥0) (state : H × H × (Fin m → H))
    (ijb : Fin n × Fin m × Fin n) :
    (vrhpsStep df h γ g dg η state ijb).2.2 ijb.2.1 =
      state.2.2 ijb.2.1 +
        (2 * (η : ℝ))⁻¹ • (state.1 - (vrhpsStep df h γ g dg η state ijb).1) -
        (vrhpsGradEst df state.1 state.2.1 ijb.1 + (m : ℝ)⁻¹ • ∑ k : Fin m, state.2.2 k) := by
  simp [vrhpsStep_def]

/-- Unchanged `k`-th dual component produced by `vrhpsStep` for `k ≠ ijb.2.1`. -/
@[simp, grind =]
theorem vrhpsStep_snd_snd_of_ne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m : ℕ} (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ)
    (dg : Fin m → H → H) (η : ℝ≥0) (state : H × H × (Fin m → H))
    (ijb : Fin n × Fin m × Fin n) {k : Fin m} (hk : k ≠ ijb.2.1) :
    (vrhpsStep df h γ g dg η state ijb).2.2 k = state.2.2 k := by
  simp [vrhpsStep_def, hk]

/-- **Running-average identity (`\eqref{yupdate}`):** updating only the `j`-th coordinate of
`yComp` updates the average `(m : ℝ)⁻¹ • ∑ k, yComp k` by `(m : ℝ)⁻¹ • (yNew - yComp j)`. -/
theorem avg_function_update_eq {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
    (yComp : Fin m → H) (j : Fin m) (yNew : H) :
    (m : ℝ)⁻¹ • ∑ k : Fin m, Function.update yComp j yNew k =
      ((m : ℝ)⁻¹ • ∑ k : Fin m, yComp k) + (m : ℝ)⁻¹ • (yNew - yComp j) := by
  have hsum_upd :
      ∑ k : Fin m, Function.update yComp j yNew k =
        yNew + ∑ k ∈ Finset.univ.erase j, yComp k := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
  have hsum_orig :
      yComp j + ∑ k ∈ Finset.univ.erase j, yComp k = ∑ k : Fin m, yComp k :=
    Finset.add_sum_erase Finset.univ yComp (Finset.mem_univ j)
  have hdiff :
      ∑ k : Fin m, Function.update yComp j yNew k =
        (∑ k : Fin m, yComp k) + (yNew - yComp j) := by
    rw [hsum_upd, ← hsum_orig]
    abel
  rw [hdiff, smul_add]

/-- Running-average update identity (`\eqref{yupdate}`) applied to `vrhpsStep`. -/
theorem vrhpsStep_yAvg_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (state : H × H × (Fin m → H)) (ijb : Fin n × Fin m × Fin n) :
    (m : ℝ)⁻¹ • ∑ k : Fin m, (vrhpsStep df h γ g dg η state ijb).2.2 k =
      ((m : ℝ)⁻¹ • ∑ k : Fin m, state.2.2 k) +
        (m : ℝ)⁻¹ • ((vrhpsStep df h γ g dg η state ijb).2.2 ijb.2.1 - state.2.2 ijb.2.1) := by
  simpa [vrhpsStep_def] using
    avg_function_update_eq state.2.2 ijb.2.1
      (state.2.2 ijb.2.1 + (2 * (η : ℝ))⁻¹ • (state.1 - (vrhpsStep df h γ g dg η state ijb).1) -
        (vrhpsGradEst df state.1 state.2.1 ijb.1 + (m : ℝ)⁻¹ • ∑ k : Fin m, state.2.2 k))

/-- Exact-penalty parameter `γ = 2 * m * Btilde / ν` in Theorem `\ref{vrhps-thm}`. -/
@[expose] def vrhpsPenaltyParam (m : ℕ) (Btilde ν : ℝ) : ℝ :=
  2 * (m : ℝ) * Btilde / ν

/-- Defining formula for `vrhpsPenaltyParam`. -/
theorem vrhpsPenaltyParam_def (m : ℕ) (Btilde ν : ℝ) :
    vrhpsPenaltyParam m Btilde ν = 2 * (m : ℝ) * Btilde / ν :=
  rfl

/-- `vrhpsPenaltyParam m Btilde ν` is nonnegative when `0 ≤ Btilde` and `0 ≤ ν`. -/
theorem vrhpsPenaltyParam_nonneg (m : ℕ) {Btilde ν : ℝ} (hB : 0 ≤ Btilde) (hν : 0 ≤ ν) :
    0 ≤ vrhpsPenaltyParam m Btilde ν := by
  rw [vrhpsPenaltyParam_def]; positivity

/-- For `0 ≤ Btilde` and `0 < ν`, `(m : ℝ) * (Btilde / ν) ≤ vrhpsPenaltyParam m Btilde ν`. -/
theorem mul_div_le_vrhpsPenaltyParam (m : ℕ) {Btilde ν : ℝ} (hB : 0 ≤ Btilde) (hν : 0 < ν) :
    (m : ℝ) * (Btilde / ν) ≤ vrhpsPenaltyParam m Btilde ν := by
  rw [vrhpsPenaltyParam_def, mul_div_assoc', le_div_iff₀ hν, div_mul_cancel₀ _ hν.ne']
  linarith [mul_nonneg (Nat.cast_nonneg m) hB]

/-- Effective smoothness threshold `Ľ = 2 * max (γ * Lg) (2 * (μ + Lf))` for VR-HPS
(Theorem `\ref{vrhps-thm}`). -/
@[expose] def vrhpsCheckL (γ Lg μ Lf : ℝ) : ℝ :=
  2 * max (γ * Lg) (2 * (μ + Lf))

/-- Defining formula for `vrhpsCheckL`. -/
theorem vrhpsCheckL_def (γ Lg μ Lf : ℝ) :
    vrhpsCheckL γ Lg μ Lf = 2 * max (γ * Lg) (2 * (μ + Lf)) := rfl

/-- `vrhpsCheckL γ Lg μ Lf` is strictly positive whenever `0 < μ + Lf`. -/
theorem vrhpsCheckL_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμLf : 0 < μ + Lf) :
    0 < vrhpsCheckL γ Lg μ Lf := by
  rw [vrhpsCheckL_def]
  exact mul_pos zero_lt_two (lt_of_lt_of_le (by positivity : 0 < 2 * (μ + Lf)) (le_max_right _ _))

/-- Diminishing step-size schedule
`η_t = (μ + Lf) / (μ * Lf * t + vrhpsCheckL γ Lg μ Lf * (μ + Lf))` for VR-HPS. -/
@[expose] def vrhpsStepsize (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ :=
  (μ + Lf) / (μ * Lf * (t : ℝ) + vrhpsCheckL γ Lg μ Lf * (μ + Lf))

/-- Defining formula for `vrhpsStepsize`. -/
theorem vrhpsStepsize_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    vrhpsStepsize γ Lg μ Lf t =
      (μ + Lf) / (μ * Lf * (t : ℝ) + vrhpsCheckL γ Lg μ Lf * (μ + Lf)) := rfl

/-- Algebraic equivalence between `vrhpsStepsize` and `reclemStepsize`: for `0 < μ + Lf`,
`vrhpsStepsize γ Lg μ Lf t = reclemStepsize (2 * μ * Lf / (μ + Lf)) (vrhpsCheckL γ Lg μ Lf) t`.
-/
theorem vrhpsStepsize_eq_reclemStepsize (γ Lg : ℝ) {μ Lf : ℝ} (hμLf : 0 < μ + Lf) (t : ℕ) :
    vrhpsStepsize γ Lg μ Lf t =
      reclemStepsize (2 * μ * Lf / (μ + Lf)) (vrhpsCheckL γ Lg μ Lf) t := by
  rw [vrhpsStepsize_def, reclemStepsize_def]; field_simp [hμLf.ne']

/-- For `0 < μ` and `0 < Lf`, `vrhpsStepsize γ Lg μ Lf t` is strictly positive for all `t`. -/
theorem vrhpsStepsize_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < vrhpsStepsize γ Lg μ Lf t := by
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  rw [vrhpsStepsize_eq_reclemStepsize γ Lg hμLf t]
  exact reclemStepsize_pos (by positivity) (vrhpsCheckL_pos γ Lg hμLf) t

/-- For `0 < μ` and `0 < Lf`, `vrhpsStepsize γ Lg μ Lf t ≤ (vrhpsCheckL γ Lg μ Lf)⁻¹`. -/
theorem vrhpsStepsize_le_inv (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    vrhpsStepsize γ Lg μ Lf t ≤ (vrhpsCheckL γ Lg μ Lf)⁻¹ := by
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  rw [vrhpsStepsize_eq_reclemStepsize γ Lg hμLf t]
  exact reclemStepsize_le_inv (by positivity) (vrhpsCheckL_pos γ Lg hμLf) t

/-- Nonnegative-real step-size schedule `vrhpsStepsizeNN` for `hingeProxStep`. -/
@[expose] def vrhpsStepsizeNN (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ≥0 :=
  Real.toNNReal (vrhpsStepsize γ Lg μ Lf t)

/-- Defining formula for `vrhpsStepsizeNN`. -/
theorem vrhpsStepsizeNN_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    vrhpsStepsizeNN γ Lg μ Lf t = Real.toNNReal (vrhpsStepsize γ Lg μ Lf t) := rfl

/-- Real coercion of `vrhpsStepsizeNN` when `0 < μ` and `0 < Lf`. -/
theorem coe_vrhpsStepsizeNN (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    (vrhpsStepsizeNN γ Lg μ Lf t : ℝ) = vrhpsStepsize γ Lg μ Lf t :=
  Real.coe_toNNReal _ (vrhpsStepsize_pos γ Lg hμ hLf t).le

/-- Positivity of `vrhpsStepsizeNN` when `0 < μ` and `0 < Lf`. -/
theorem vrhpsStepsizeNN_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < vrhpsStepsizeNN γ Lg μ Lf t :=
  NNReal.coe_pos.1 ((coe_vrhpsStepsizeNN γ Lg hμ hLf t).symm ▸ vrhpsStepsize_pos γ Lg hμ hLf t)

/-- Multi-step stochastic trajectory of VR-HPS over `k` random triples
`(i_1, j_1, b_1), ..., (i_k, j_k, b_k)` starting from `(x₁, xBar₁, yComp₁)` and using step
sizes `η 1, ..., η k` (so `k = T - 1` produces the `T`-th state `(x_T, xBar_T, yComp_T)`). -/
@[expose] def vrhpsTraj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (x₁ xBar₁ : H) (yComp₁ : Fin m → H) :
    ∀ k : ℕ, (Fin k → Fin n × Fin m × Fin n) → H × H × (Fin m → H)
  | 0 => fun _ ↦ (x₁, xBar₁, yComp₁)
  | k + 1 => fun ω ↦
      vrhpsStep df h γ g dg (η (k + 1))
        (vrhpsTraj df h γ g dg η x₁ xBar₁ yComp₁ k (Fin.init ω)) (ω (Fin.last k))

/-- At `k = 0` steps, `vrhpsTraj` returns the initial state `(x₁, xBar₁, yComp₁)`. -/
@[simp, grind =]
theorem vrhpsTraj_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (x₁ xBar₁ : H) (yComp₁ : Fin m → H)
    (ω : Fin 0 → Fin n × Fin m × Fin n) :
    vrhpsTraj df h γ g dg η x₁ xBar₁ yComp₁ 0 ω = (x₁, xBar₁, yComp₁) := rfl

/-- One-step recursion formula for `vrhpsTraj` at step `k + 1`. -/
@[simp, grind =]
theorem vrhpsTraj_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m : ℕ}
    (df : Fin n → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (x₁ xBar₁ : H) (yComp₁ : Fin m → H) (k : ℕ)
    (ω : Fin (k + 1) → Fin n × Fin m × Fin n) :
    vrhpsTraj df h γ g dg η x₁ xBar₁ yComp₁ (k + 1) ω =
      vrhpsStep df h γ g dg (η (k + 1))
        (vrhpsTraj df h γ g dg η x₁ xBar₁ yComp₁ k (Fin.init ω)) (ω (Fin.last k)) := rfl

/-- Every primal iterate produced by `vrhpsStep` belongs to `{u | h u ≠ ⊤}` when `0 < η`. -/
theorem h_vrhpsStep_ne_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n m : ℕ} {df : Fin n → H → H} {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η)
    (state : H × H × (Fin m → H)) (ijb : Fin n × Fin m × Fin n) :
    h (vrhpsStep df h γ g dg η state ijb).1 ≠ ⊤ := by
  rw [vrhpsStep_fst]; exact h_hingeProxStep_ne_top hh_prop hh_conv hh_lsc hγ hη state.1 _

/-- Every primal iterate along `vrhpsTraj` belongs to `{u | h u ≠ ⊤}` when `h x₁ ≠ ⊤` and step
sizes are positive. -/
theorem h_vrhpsTraj_ne_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n m : ℕ} {df : Fin n → H → H} {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℕ → ℝ≥0} {x₁ xBar₁ : H}
    {yComp₁ : Fin m → H} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hh_lsc : LowerSemicontinuous h)
    (hγ : 0 ≤ γ) (hx₁ : h x₁ ≠ ⊤) {k : ℕ} (hη : ∀ t, 1 ≤ t → t ≤ k → 0 < η t)
    (ω : Fin k → Fin n × Fin m × Fin n) :
    h (vrhpsTraj df h γ g dg η x₁ xBar₁ yComp₁ k ω).1 ≠ ⊤ := by
  induction k with
  | zero => rw [vrhpsTraj_zero]; exact hx₁
  | succ k ih =>
    rw [vrhpsTraj_succ]
    exact h_vrhpsStep_ne_top hh_prop hh_conv hh_lsc hγ (hη (k + 1) (Nat.succ_pos k) le_rfl) _ _

end Definitions

/-! ### Section 2: Dual Update Identities and Lemma 1 (Supplementary Section B) -/

section DualUpdateAndLemma1

/-- Expectation identity for any function on `Fin n × Fin m × Fin n` under `vrhpsStepPMF hn hm`. -/
theorem sum_vrhpsStepPMF_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (φ : Fin n × Fin m × Fin n → ℝ) :
    ∑ ijb : Fin n × Fin m × Fin n, (vrhpsStepPMF hn hm ijb).toReal * φ ijb =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m, (n : ℝ)⁻¹ * ∑ b : Fin n, φ (i, j, b) := by
  have h1 := sum_pmf_prod_toReal (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩)
    ((@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩).prod (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩))
    φ
  simp only [smul_eq_mul, @uniformFintype_fin_apply_toReal n ⟨⟨0, hn⟩⟩] at h1
  rw [vrhpsStepPMF_def, h1, ← Finset.mul_sum]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h2 := sum_pmf_prod_toReal (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩) (fun jb ↦ φ (i, jb))
  simp only [smul_eq_mul, @uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩,
    @uniformFintype_fin_apply_toReal n ⟨⟨0, hn⟩⟩] at h2
  rw [h2, ← Finset.mul_sum]
  refine congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← Finset.mul_sum]

/-- Marginal expectation identity over `(i, j)` under `vrhpsStepPMF hn hm` for functions
independent of `b`. -/
theorem sum_vrhpsStepPMF_const_b {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (φ : Fin n → Fin m → ℝ) :
    ∑ ijb : Fin n × Fin m × Fin n, (vrhpsStepPMF hn hm ijb).toReal * φ ijb.1 ijb.2.1 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m, φ i j := by
  rw [sum_vrhpsStepPMF_eq hn hm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn_ne]

/-- Marginal expectation identity over `i` under `vrhpsStepPMF hn hm` for functions independent
of `(j, b)`. -/
theorem sum_vrhpsStepPMF_const_jb {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (φ : Fin n → ℝ) :
    ∑ ijb : Fin n × Fin m × Fin n, (vrhpsStepPMF hn hm ijb).toReal * φ ijb.1 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, φ i := by
  rw [sum_vrhpsStepPMF_const_b hn hm (fun i _ ↦ φ i)]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hm_ne]

/-- Marginal expectation identity over `b` under `vrhpsStepPMF hn hm` for functions independent
of `(i, j)`. -/
theorem sum_vrhpsStepPMF_const_ij {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (φ : Fin n → ℝ) :
    ∑ ijb : Fin n × Fin m × Fin n, (vrhpsStepPMF hn hm ijb).toReal * φ ijb.2.2 =
      (n : ℝ)⁻¹ * ∑ b : Fin n, φ b := by
  rw [sum_vrhpsStepPMF_eq hn hm]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hm_ne, inv_mul_cancel_left₀ hn_ne]

/-- **Deterministic dual-update identity (`\eqref{norm-y}`):** for `0 < η`, the updated dual
component `y_{j, t+1} = y_{j, t} + (2 * η)⁻¹ • (x_t - x_{t+1}) - (v_t + y_t)` satisfies
`‖y_{j, t+1} - y_{j, ⋆}‖ ^ 2 - ‖y_{j, t} - y_{j, ⋆}‖ ^ 2 = (4 * η ^ 2)⁻¹ * ‖x_t - x_{t+1}‖ ^ 2 +
  ‖v_t + y_t‖ ^ 2 - 2 * ⟪y_{j, t} - y_{j, ⋆}, v_t + y_t⟫_ℝ +
  η⁻¹ * ⟪y_{j, t} - y_{j, ⋆} - y_t - v_t, x_t - x_{t+1}⟫_ℝ`. -/
theorem vrhps_yComp_norm_sq_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {η : ℝ} (hη : 0 < η) (x xNext v yAvg yj yjStar : H) :
    let yjNext := yj + (2 * η)⁻¹ • (x - xNext) - (v + yAvg)
    ‖yjNext - yjStar‖ ^ 2 - ‖yj - yjStar‖ ^ 2 =
      (4 * η ^ 2)⁻¹ * ‖x - xNext‖ ^ 2 + ‖v + yAvg‖ ^ 2 -
        2 * ⟪yj - yjStar, v + yAvg⟫_ℝ +
        η⁻¹ * ⟪yj - yjStar - yAvg - v, x - xNext⟫_ℝ := by
  intro yjNext
  have hη_ne : η ≠ 0 := hη.ne'
  set d : H := yj - yjStar
  set w : H := (2 * η)⁻¹ • (x - xNext) - (v + yAvg)
  have hsplit : yjNext - yjStar = d + w := by dsimp only [yjNext, d, w]; abel
  rw [hsplit, norm_add_sq_real]
  have hinner_dw : ⟪d, w⟫_ℝ = (2 * η)⁻¹ * ⟪d, x - xNext⟫_ℝ - ⟪d, v + yAvg⟫_ℝ := by
    dsimp only [w]; rw [inner_sub_right, real_inner_smul_right]
  have hnorm_w : ‖w‖ ^ 2 =
      (4 * η ^ 2)⁻¹ * ‖x - xNext‖ ^ 2 - η⁻¹ * ⟪v + yAvg, x - xNext⟫_ℝ + ‖v + yAvg‖ ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 * η)⁻¹),
      real_inner_smul_left, real_inner_comm (x - xNext) (v + yAvg), mul_pow]
    have hc1 : ((2 * η)⁻¹) ^ 2 = (4 * η ^ 2)⁻¹ := by field_simp [hη_ne]; ring
    have hc2 : 2 * (2 * η)⁻¹ = η⁻¹ := by field_simp [hη_ne]
    rw [hc1, ← mul_assoc, hc2]
  have hinner_comb :
      2 * ((2 * η)⁻¹ * ⟪d, x - xNext⟫_ℝ) - η⁻¹ * ⟪v + yAvg, x - xNext⟫_ℝ =
        η⁻¹ * ⟪d - yAvg - v, x - xNext⟫_ℝ := by
    have hc : 2 * (2 * η)⁻¹ = η⁻¹ := by field_simp [hη_ne]
    have hinner_sub : ⟪d - yAvg - v, x - xNext⟫_ℝ =
        ⟪d, x - xNext⟫_ℝ - ⟪yAvg, x - xNext⟫_ℝ - ⟪v, x - xNext⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
    rw [← mul_assoc, hc, inner_add_left, hinner_sub]
    ring
  rw [hinner_dw, hnorm_w]; dsimp only [d] at hinner_comb ⊢; linarith

/-- **Coordinate-decoupling expectation identity (`\eqref{yjt1term}`):** when `0 < m` and
`yUpdate j k = yComp k` for all `k ≠ j`, the uniform average of `‖yUpdate j j - yStarComp j‖ ^ 2`
over `j : Fin m` equals `(m : ℝ)⁻¹ * ∑ j, ∑ k, ‖yUpdate j k - yStarComp k‖ ^ 2 -
(1 - (m : ℝ)⁻¹) * ∑ k, ‖yComp k - yStarComp k‖ ^ 2`. -/
theorem vrhps_yjt1term_eq {H : Type*} [NormedAddCommGroup H] {m : ℕ} (hm : 0 < m)
    (yComp yStarComp : Fin m → H) (yUpdate : Fin m → Fin m → H)
    (hunchanged : ∀ j k : Fin m, k ≠ j → yUpdate j k = yComp k) :
    (m : ℝ)⁻¹ * ∑ j : Fin m, ‖yUpdate j j - yStarComp j‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ k : Fin m, ‖yUpdate j k - yStarComp k‖ ^ 2 -
        (1 - (m : ℝ)⁻¹) * ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hrow (j : Fin m) :
      (∑ k : Fin m, ‖yUpdate j k - yStarComp k‖ ^ 2) - ‖yUpdate j j - yStarComp j‖ ^ 2 =
        (∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2) - ‖yComp j - yStarComp j‖ ^ 2 := by
    have h1 := Finset.add_sum_erase Finset.univ
      (fun k : Fin m ↦ ‖yUpdate j k - yStarComp k‖ ^ 2) (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun k : Fin m ↦ ‖yComp k - yStarComp k‖ ^ 2) (Finset.mem_univ j)
    have herase :
        ∑ k ∈ Finset.univ.erase j, ‖yUpdate j k - yStarComp k‖ ^ 2 =
          ∑ k ∈ Finset.univ.erase j, ‖yComp k - yStarComp k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hunchanged j k (Finset.ne_of_mem_erase hk)]
    linarith
  have hsum_rows :
      (∑ j : Fin m, ∑ k : Fin m, ‖yUpdate j k - yStarComp k‖ ^ 2) -
          ∑ j : Fin m, ‖yUpdate j j - yStarComp j‖ ^ 2 =
        (m : ℝ) * (∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2) -
          ∑ j : Fin m, ‖yComp j - yStarComp j‖ ^ 2 := by
    simp_rw [← Finset.sum_sub_distrib, hrow, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := congrArg ((m : ℝ)⁻¹ * ·) hsum_rows
  have hcancel : (m : ℝ)⁻¹ * ((m : ℝ) * ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2) =
      ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2 := by field_simp [hm_ne]
  linarith

/-- Uniform `j`-expectation difference identity for coordinate-sparse dual updates
(Supplementary Section B, lines 1091–1094). -/
theorem vrhps_yComp_j_step_diff_eq {H : Type*} [NormedAddCommGroup H] {m : ℕ} (hm : 0 < m)
    (yComp yStarComp : Fin m → H) (yUpdate : Fin m → Fin m → H)
    (hunchanged : ∀ j k : Fin m, k ≠ j → yUpdate j k = yComp k) :
    (m : ℝ)⁻¹ * ∑ j : Fin m,
        (‖yUpdate j j - yStarComp j‖ ^ 2 - ‖yComp j - yStarComp j‖ ^ 2) =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ k : Fin m, ‖yUpdate j k - yStarComp k‖ ^ 2 -
        ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2 := by
  have hdec := vrhps_yjt1term_eq hm yComp yStarComp yUpdate hunchanged
  rw [Finset.sum_sub_distrib, mul_sub]; linarith

/-- Single-step expected dual-component recursion (step-expectation form of Lemma `\ref{lem1}`).
-/
theorem vrhps_yComp_step_sum_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (df : Fin n → H → H) (h : H → EReal) (γ : ℝ)
    (g : Fin m → H → ℝ) (dg : Fin m → H → H) {η : ℝ≥0} (hη : 0 < η) {xStar : H}
    {yStarComp : Fin m → H}
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (state : H × H × (Fin m → H)) :
    let pStep := vrhpsStepPMF hn hm
    let x := state.1
    let xBar := state.2.1
    let yComp := state.2.2
    let yAvg := (m : ℝ)⁻¹ • ∑ k : Fin m, yComp k
    2 * (η : ℝ) ^ 2 *
        (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ∑ k : Fin m, ‖(vrhpsStep df h γ g dg η state ijb).2.2 k - yStarComp k‖ ^ 2) -
      2 * (η : ℝ) ^ 2 * ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2 ≤
      2⁻¹ * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ‖x - (vrhpsStep df h γ g dg η state ijb).1‖ ^ 2) +
        2 * (η : ℝ) ^ 2 * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ‖vrhpsGradEst df x xBar ijb.1 - (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar‖ ^ 2) -
        2 * (η : ℝ) * (∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
            x - (vrhpsStep df h γ g dg η state ijb).1⟫_ℝ) := by
  intro pStep x xBar yComp yAvg
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  set dfStarAvg : H := (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar
  set yStarAvg : H := (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j
  have hyStarAvg : yStarAvg = -dfStarAvg := eq_neg_of_add_eq_zero_right hkkt
  set xNext : Fin n → Fin m → H := fun i j ↦
    hingeProxStep h γ g dg j η x
      (x - (η : ℝ) • vrhpsGradEst df x xBar i - (η : ℝ) • yAvg + (η : ℝ) • yComp j)
  set yUpd : Fin n → Fin m → Fin m → H := fun i j ↦
    Function.update yComp j
      (yComp j + (2 * (η : ℝ))⁻¹ • (x - xNext i j) - (vrhpsGradEst df x xBar i + yAvg))
  have hpStep1 :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ∑ k : Fin m, ‖(vrhpsStep df h γ g dg η state ijb).2.2 k - yStarComp k‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m,
          ∑ k : Fin m, ‖yUpd i j k - yStarComp k‖ ^ 2 := by
    simpa [pStep, x, xBar, yComp, yAvg, xNext, yUpd, vrhpsStep_def] using
      sum_vrhpsStepPMF_const_b hn hm
        (fun i j ↦ ∑ k : Fin m, ‖yUpd i j k - yStarComp k‖ ^ 2)
  have hpStep2 :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ‖x - (vrhpsStep df h γ g dg η state ijb).1‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m, ‖x - xNext i j‖ ^ 2 := by
    simpa [pStep, x, xBar, yComp, yAvg, xNext, vrhpsStep_def] using
      sum_vrhpsStepPMF_const_b hn hm (fun i j ↦ ‖x - xNext i j‖ ^ 2)
  have hpStep3 :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ‖vrhpsGradEst df x xBar ijb.1 - dfStarAvg‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖vrhpsGradEst df x xBar i - dfStarAvg‖ ^ 2 := by
    simpa [pStep, x, xBar, dfStarAvg] using
      sum_vrhpsStepPMF_const_jb hn hm (fun i ↦ ‖vrhpsGradEst df x xBar i - dfStarAvg‖ ^ 2)
  have hpStep4 :
      ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
            x - (vrhpsStep df h γ g dg η state ijb).1⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m,
          ⟪vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j, x - xNext i j⟫_ℝ := by
    simpa [pStep, x, xBar, yComp, yAvg, xNext, vrhpsStep_def] using
      sum_vrhpsStepPMF_const_b hn hm
        (fun i j ↦ ⟪vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j, x - xNext i j⟫_ℝ)
  have hdec (i : Fin n) :
      (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ k : Fin m, ‖yUpd i j k - yStarComp k‖ ^ 2 -
          ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2 =
        (m : ℝ)⁻¹ * ∑ j : Fin m,
          (‖yUpd i j j - yStarComp j‖ ^ 2 - ‖yComp j - yStarComp j‖ ^ 2) :=
    (vrhps_yComp_j_step_diff_eq hm yComp yStarComp (yUpd i)
      (fun j k hk ↦ Function.update_of_ne hk _ _)).symm
  have hterm_i (i : Fin n) :
      2 * (η : ℝ) ^ 2 *
          ((m : ℝ)⁻¹ * ∑ j : Fin m, ∑ k : Fin m, ‖yUpd i j k - yStarComp k‖ ^ 2 -
            ∑ k : Fin m, ‖yComp k - yStarComp k‖ ^ 2) ≤
        2⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖x - xNext i j‖ ^ 2) +
          2 * (η : ℝ) ^ 2 * ‖vrhpsGradEst df x xBar i - dfStarAvg‖ ^ 2 -
          2 * (η : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m,
            ⟪vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j, x - xNext i j⟫_ℝ) := by
    set vi : H := vrhpsGradEst df x xBar i
    rw [hdec i]
    have hpt (j : Fin m) :
        2 * (η : ℝ) ^ 2 * (‖yUpd i j j - yStarComp j‖ ^ 2 - ‖yComp j - yStarComp j‖ ^ 2) =
          2⁻¹ * ‖x - xNext i j‖ ^ 2 + 2 * (η : ℝ) ^ 2 * ‖vi + yAvg‖ ^ 2 -
            4 * (η : ℝ) ^ 2 * ⟪yComp j - yStarComp j, vi + yAvg⟫_ℝ -
            2 * (η : ℝ) * ⟪vi + yAvg - yComp j + yStarComp j, x - xNext i j⟫_ℝ := by
      have hyj_eq : yUpd i j j = yComp j + (2 * (η : ℝ))⁻¹ • (x - xNext i j) - (vi + yAvg) := by
        simp [yUpd, vi]
      rw [hyj_eq, vrhps_yComp_norm_sq_sub_eq hη_pos x (xNext i j) vi yAvg (yComp j) (yStarComp j)]
      have hc1 : 2 * (η : ℝ) ^ 2 * (4 * (η : ℝ) ^ 2)⁻¹ = 2⁻¹ := by field_simp [hη_ne]; norm_num
      have hc2 :
          2 * (η : ℝ) ^ 2 * ((η : ℝ)⁻¹ * ⟪yComp j - yStarComp j - yAvg - vi, x - xNext i j⟫_ℝ) =
            -2 * (η : ℝ) * ⟪vi + yAvg - yComp j + yStarComp j, x - xNext i j⟫_ℝ := by
        have hneg : yComp j - yStarComp j - yAvg - vi = -(vi + yAvg - yComp j + yStarComp j) := by
          abel
        rw [hneg, inner_neg_left]; field_simp [hη_ne]
      calc 2 * (η : ℝ) ^ 2 * ((4 * (η : ℝ) ^ 2)⁻¹ * ‖x - xNext i j‖ ^ 2 + ‖vi + yAvg‖ ^ 2 -
              2 * ⟪yComp j - yStarComp j, vi + yAvg⟫_ℝ +
              (η : ℝ)⁻¹ * ⟪yComp j - yStarComp j - yAvg - vi, x - xNext i j⟫_ℝ)
          = (2 * (η : ℝ) ^ 2 * (4 * (η : ℝ) ^ 2)⁻¹) * ‖x - xNext i j‖ ^ 2 +
              2 * (η : ℝ) ^ 2 * ‖vi + yAvg‖ ^ 2 -
              4 * (η : ℝ) ^ 2 * ⟪yComp j - yStarComp j, vi + yAvg⟫_ℝ +
              2 * (η : ℝ) ^ 2 *
                ((η : ℝ)⁻¹ * ⟪yComp j - yStarComp j - yAvg - vi, x - xNext i j⟫_ℝ) := by ring
        _ = 2⁻¹ * ‖x - xNext i j‖ ^ 2 + 2 * (η : ℝ) ^ 2 * ‖vi + yAvg‖ ^ 2 -
              4 * (η : ℝ) ^ 2 * ⟪yComp j - yStarComp j, vi + yAvg⟫_ℝ -
              2 * (η : ℝ) * ⟪vi + yAvg - yComp j + yStarComp j, x - xNext i j⟫_ℝ := by
            rw [hc1, hc2]; ring
    have hinner_avg :
        (m : ℝ)⁻¹ * ∑ j : Fin m, ⟪yComp j - yStarComp j, vi + yAvg⟫_ℝ =
          ⟪yAvg - yStarAvg, vi + yAvg⟫_ℝ := by
      rw [← sum_inner, ← real_inner_smul_left, Finset.sum_sub_distrib, smul_sub]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have havg_j :
        (m : ℝ)⁻¹ * ∑ j : Fin m,
            (2 * (η : ℝ) ^ 2 * (‖yUpd i j j - yStarComp j‖ ^ 2 - ‖yComp j - yStarComp j‖ ^ 2)) =
          2⁻¹ * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖x - xNext i j‖ ^ 2) +
            2 * (η : ℝ) ^ 2 * ‖vi + yAvg‖ ^ 2 -
            4 * (η : ℝ) ^ 2 * ⟪yAvg - yStarAvg, vi + yAvg⟫_ℝ -
            2 * (η : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m,
              ⟪vi + yAvg - yComp j + yStarComp j, x - xNext i j⟫_ℝ) := by
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_add, ← Finset.mul_sum]
      have hmul_sum :
          (m : ℝ)⁻¹ * (4 * (η : ℝ) ^ 2 * ∑ j : Fin m, ⟪yComp j - yStarComp j, vi + yAvg⟫_ℝ) =
            4 * (η : ℝ) ^ 2 * ⟪yAvg - yStarAvg, vi + yAvg⟫_ℝ := by
        rw [← mul_assoc, mul_comm ((m : ℝ)⁻¹), mul_assoc, hinner_avg]
      rw [hmul_sum]; field_simp [hm_ne]
    have hnorm_shift :
        2 * (η : ℝ) ^ 2 * ‖vi + yAvg‖ ^ 2 - 4 * (η : ℝ) ^ 2 * ⟪yAvg - yStarAvg, vi + yAvg⟫_ℝ =
          2 * (η : ℝ) ^ 2 * ‖vi - dfStarAvg‖ ^ 2 - 2 * (η : ℝ) ^ 2 * ‖yAvg - yStarAvg‖ ^ 2 := by
      have h1 : vi + yAvg = (vi - dfStarAvg) + (yAvg - yStarAvg) := by rw [hyStarAvg]; abel
      rw [h1, norm_add_sq_real, inner_add_right, real_inner_comm (yAvg - yStarAvg) (vi - dfStarAvg),
        real_inner_self_eq_norm_sq]; ring
    have hlhs_eq :
        2 * (η : ℝ) ^ 2 *
            ((m : ℝ)⁻¹ * ∑ j : Fin m,
              (‖yUpd i j j - yStarComp j‖ ^ 2 - ‖yComp j - yStarComp j‖ ^ 2)) =
          (m : ℝ)⁻¹ * ∑ j : Fin m,
            (2 * (η : ℝ) ^ 2 * (‖yUpd i j j - yStarComp j‖ ^ 2 - ‖yComp j - yStarComp j‖ ^ 2)) := by
      rw [← Finset.mul_sum]; ring
    linarith [havg_j, hnorm_shift, hlhs_eq,
      mul_nonneg (by positivity : 0 ≤ 2 * (η : ℝ) ^ 2) (sq_nonneg ‖yAvg - yStarAvg‖)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_i i
  have hmul_n := mul_le_mul_of_nonneg_left hsum_i (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [hpStep1, hpStep2, hpStep3, hpStep4]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_add, ← Finset.mul_sum]
    at hmul_n ⊢
  rw [inv_mul_cancel_left₀ hn_ne] at hmul_n; ring_nf at hmul_n ⊢; linarith

/-- **Lemma `\ref{lem1}` (`\eqref{eqlem1}`):** full trajectory expectation inequality for the
decoupled dual subgradient estimates `y_{j, t}` at iteration `t + 1`. -/
theorem vrhps_yComp_expected_sq_dist_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (df : Fin n → H → H) (h : H → EReal) (γ : ℝ)
    (g : Fin m → H → ℝ) (dg : Fin m → H → H) (η : ℕ → ℝ≥0) (x₁ xBar₁ : H)
    (yComp₁ : Fin m → H) {xStar : H} {yStarComp : Fin m → H}
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (t : ℕ) (hη : 0 < η (t + 1)) :
    let pStep := vrhpsStepPMF hn hm
    let μt := Measure.pi (fun _ : Fin t ↦ pStep.toMeasure)
    let μt1 := Measure.pi (fun _ : Fin (t + 1) ↦ pStep.toMeasure)
    let st (k : ℕ) (ω : Fin k → Fin n × Fin m × Fin n) :=
      vrhpsTraj df h γ g dg η x₁ xBar₁ yComp₁ k ω
    let yAvgOf (s : H × H × (Fin m → H)) : H := (m : ℝ)⁻¹ • ∑ k : Fin m, s.2.2 k
    let vOf (s : H × H × (Fin m → H)) (i : Fin n) : H := vrhpsGradEst df s.1 s.2.1 i
    2 * (η (t + 1) : ℝ) ^ 2 *
        (∫ ω, ∑ j : Fin m, ‖(st (t + 1) ω).2.2 j - yStarComp j‖ ^ 2 ∂μt1) -
      2 * (η (t + 1) : ℝ) ^ 2 *
        (∫ ω, ∑ j : Fin m, ‖(st t ω).2.2 j - yStarComp j‖ ^ 2 ∂μt) ≤
      2⁻¹ * (∫ ω, ‖(st t (Fin.init ω)).1 - (st (t + 1) ω).1‖ ^ 2 ∂μt1) +
        2 * (η (t + 1) : ℝ) ^ 2 *
          (∫ ω, ‖vOf (st t (Fin.init ω)) (ω (Fin.last t)).1 -
            (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar‖ ^ 2 ∂μt1) -
        2 * (η (t + 1) : ℝ) *
          (∫ ω, ⟪vOf (st t (Fin.init ω)) (ω (Fin.last t)).1 +
              yAvgOf (st t (Fin.init ω)) - (st t (Fin.init ω)).2.2 (ω (Fin.last t)).2.1 +
              yStarComp (ω (Fin.last t)).2.1,
            (st t (Fin.init ω)).1 - (st (t + 1) ω).1⟫_ℝ ∂μt1) := by
  intro pStep μt μt1 st yAvgOf vOf
  have h1 :
      ∫ ω, ∑ j : Fin m, ‖(st (t + 1) ω).2.2 j - yStarComp j‖ ^ 2 ∂μt1 =
        ∫ ω, ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ∑ j : Fin m, ‖(vrhpsStep df h γ g dg (η (t + 1)) (st t ω) ijb).2.2 j -
            yStarComp j‖ ^ 2 ∂μt := by
    dsimp only [μt1, μt]; rw [integral_pi_toMeasure_succ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Finset.sum_congr rfl fun ijb _ ↦ by simp [st]
  have h2 :
      ∫ ω, ‖(st t (Fin.init ω)).1 - (st (t + 1) ω).1‖ ^ 2 ∂μt1 =
        ∫ ω, ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ‖(st t ω).1 - (vrhpsStep df h γ g dg (η (t + 1)) (st t ω) ijb).1‖ ^ 2 ∂μt := by
    dsimp only [μt1, μt]; rw [integral_pi_toMeasure_succ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Finset.sum_congr rfl fun ijb _ ↦ by simp [st]
  have h3 :
      ∫ ω, ‖vOf (st t (Fin.init ω)) (ω (Fin.last t)).1 -
          (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar‖ ^ 2 ∂μt1 =
        ∫ ω, ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ‖vrhpsGradEst df (st t ω).1 (st t ω).2.1 ijb.1 -
            (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar‖ ^ 2 ∂μt := by
    dsimp only [μt1, μt]; rw [integral_pi_toMeasure_succ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Finset.sum_congr rfl fun ijb _ ↦ by simp [vOf]
  have h4 :
      ∫ ω, ⟪vOf (st t (Fin.init ω)) (ω (Fin.last t)).1 +
            yAvgOf (st t (Fin.init ω)) - (st t (Fin.init ω)).2.2 (ω (Fin.last t)).2.1 +
            yStarComp (ω (Fin.last t)).2.1,
          (st t (Fin.init ω)).1 - (st (t + 1) ω).1⟫_ℝ ∂μt1 =
        ∫ ω, ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
          ⟪vrhpsGradEst df (st t ω).1 (st t ω).2.1 ijb.1 +
              yAvgOf (st t ω) - (st t ω).2.2 ijb.2.1 + yStarComp ijb.2.1,
            (st t ω).1 - (vrhpsStep df h γ g dg (η (t + 1)) (st t ω) ijb).1⟫_ℝ ∂μt := by
    dsimp only [μt1, μt]; rw [integral_pi_toMeasure_succ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact Finset.sum_congr rfl fun ijb _ ↦ by simp [st, vOf, yAvgOf]
  rw [h1, h2, h3, h4]
  have hmono := integral_pi_toMeasure_mono pStep t
    (fun ω ↦ vrhps_yComp_step_sum_norm_sq_le hn hm df h γ g dg hη hkkt (st t ω))
  dsimp only [pStep, yAvgOf]
  rw [integral_pi_toMeasure_sub, integral_pi_toMeasure_const_mul, integral_pi_toMeasure_const_mul,
    integral_pi_toMeasure_sub, integral_pi_toMeasure_add, integral_pi_toMeasure_const_mul,
    integral_pi_toMeasure_const_mul, integral_pi_toMeasure_const_mul] at hmono
  exact hmono

end DualUpdateAndLemma1

/-! ### Section 3: SVRG Variance Reduction and Lyapunov Potential -/

section VarianceReduction

/-- **Unbiasedness of SVRG gradient estimator (`\eqref{svexpeq}`):** under uniform sampling
`vrhpsStepPMF hn hm` and KKT stationarity `(n : ℝ)⁻¹ • ∑ i, df i xStar + yStar = 0`, the expected
inner product `⟪v_t + y_t - y_{j_t, t} + y_{j_t, ⋆}, xStar - x⟫_ℝ` equals
`(n : ℝ)⁻¹ * ∑ i, ⟪df i x - df i xStar, xStar - x⟫_ℝ`. -/
theorem vrhps_gradEst_unbiased {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (df : Fin n → H → H) {xStar : H}
    {yStarComp : Fin m → H}
    (hkkt : (n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (x xBar : H) (yComp : Fin m → H) :
    let pStep := vrhpsStepPMF hn hm
    let yAvg := (m : ℝ)⁻¹ • ∑ k : Fin m, yComp k
    ∑ ijb : Fin n × Fin m × Fin n, (pStep ijb).toReal *
        ⟪vrhpsGradEst df x xBar ijb.1 + yAvg - yComp ijb.2.1 + yStarComp ijb.2.1,
          xStar - x⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪df i x - df i xStar, xStar - x⟫_ℝ := by
  intro pStep yAvg
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  dsimp only [pStep]
  rw [sum_vrhpsStepPMF_const_b hn hm
    (fun i j ↦ ⟪vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j, xStar - x⟫_ℝ)]
  have hsum_v :
      (n : ℝ)⁻¹ • ∑ i : Fin n, vrhpsGradEst df x xBar i =
        (n : ℝ)⁻¹ • ∑ i : Fin n, df i x := by
    simp_rw [vrhpsGradEst_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_sub,
      smul_inv_smul₀ hn_ne]
    abel
  have hsum_y :
      (m : ℝ)⁻¹ • ∑ j : Fin m, (yAvg - yComp j + yStarComp j) =
        (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_sub, inv_smul_smul₀ hm_ne]
    dsimp only [yAvg]; abel
  have havg_ij :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m,
          ⟪vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j, xStar - x⟫_ℝ =
        ⟪((n : ℝ)⁻¹ • ∑ i : Fin n, df i x) + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j,
          xStar - x⟫_ℝ := by
    have hinner_j (i : Fin n) :
        (m : ℝ)⁻¹ * ∑ j : Fin m,
            ⟪vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j, xStar - x⟫_ℝ =
          ⟪vrhpsGradEst df x xBar i + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j, xStar - x⟫_ℝ := by
      rw [← sum_inner, ← real_inner_smul_left]
      have hvec :
          (m : ℝ)⁻¹ • ∑ j : Fin m, (vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j) =
            vrhpsGradEst df x xBar i + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j := by
        have hadd :
            ∑ j : Fin m, (vrhpsGradEst df x xBar i + yAvg - yComp j + yStarComp j) =
              (∑ _ : Fin m, vrhpsGradEst df x xBar i) +
                ∑ j : Fin m, (yAvg - yComp j + yStarComp j) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by abel
        rw [hadd, smul_add, hsum_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm_ne]
      rw [hvec]
    simp_rw [hinner_j]; rw [← sum_inner, ← real_inner_smul_left]
    have hvec2 :
        (n : ℝ)⁻¹ • ∑ i : Fin n,
            (vrhpsGradEst df x xBar i + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j) =
          ((n : ℝ)⁻¹ • ∑ i : Fin n, df i x) + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j := by
      rw [Finset.sum_add_distrib, smul_add, hsum_v, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn_ne]
    rw [hvec2]
  rw [havg_ij]
  have hkkt_sub :
      ((n : ℝ)⁻¹ • ∑ i : Fin n, df i x) + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (df i x - df i xStar) := by
    have hyStar :
        (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = -((n : ℝ)⁻¹ • ∑ i : Fin n, df i xStar) :=
      eq_neg_of_add_eq_zero_right hkkt
    rw [hyStar, Finset.sum_sub_distrib, smul_sub, sub_eq_add_neg]
  rw [hkkt_sub, real_inner_smul_left, sum_inner]

/-- **SVRG gradient estimator variance bound (`\eqref{vtdiff}`):** for `0 < n`,
`(n : ℝ)⁻¹ * ∑ i, ‖vrhpsGradEst df x xBar i - (n : ℝ)⁻¹ • ∑ k, df k xStar‖ ^ 2 ≤
  (2 / (n : ℝ)) * ∑ i, ‖df i x - df i xStar‖ ^ 2 +
  (2 / (n : ℝ)) * ∑ i, ‖df i xBar - df i xStar‖ ^ 2`. -/
theorem vrhps_gradEst_variance_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) (df : Fin n → H → H) (x xBar xStar : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖vrhpsGradEst df x xBar i - (n : ℝ)⁻¹ • ∑ k : Fin n, df k xStar‖ ^ 2 ≤
      (2 / (n : ℝ)) * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 +
        (2 / (n : ℝ)) * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 := by
  set dfStarAvg : H := (n : ℝ)⁻¹ • ∑ k : Fin n, df k xStar
  set dfBarAvg : H := (n : ℝ)⁻¹ • ∑ k : Fin n, df k xBar
  have h1 :
      ∑ i : Fin n, ‖vrhpsGradEst df x xBar i - dfStarAvg‖ ^ 2 ≤
        2 * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 +
          2 * ∑ i : Fin n, ‖(df i xStar - df i xBar) - (dfStarAvg - dfBarAvg)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsplit :
        vrhpsGradEst df x xBar i - dfStarAvg =
          (df i x - df i xStar) + ((df i xStar - df i xBar) - (dfStarAvg - dfBarAvg)) := by
      dsimp only [vrhpsGradEst, dfStarAvg, dfBarAvg]; abel
    rw [hsplit]; exact norm_add_sq_le_two_mul _ _
  have hvar :=
    pmf_sum_norm_sub_mean_sq_le (@PMF.uniformFintype (Fin n) _ ⟨⟨0, hn⟩⟩)
      (fun i : Fin n ↦ df i xStar - df i xBar)
  simp only [@uniformFintype_fin_apply_toReal n ⟨⟨0, hn⟩⟩, ← Finset.mul_sum,
    ← Finset.smul_sum] at hvar
  have hmean_eq :
      (n : ℝ)⁻¹ • ∑ k : Fin n, (df k xStar - df k xBar) = dfStarAvg - dfBarAvg := by
    simp only [dfStarAvg, dfBarAvg, Finset.sum_sub_distrib, smul_sub]
  rw [hmean_eq] at hvar
  have hnorm_symm :
      ∑ i : Fin n, ‖df i xStar - df i xBar‖ ^ 2 = ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  rw [hnorm_symm] at hvar
  have hmul1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ)⁻¹)
  have h1_rew :
      (n : ℝ)⁻¹ * (2 * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 +
        2 * ∑ i : Fin n, ‖(df i xStar - df i xBar) - (dfStarAvg - dfBarAvg)‖ ^ 2) =
      (2 / (n : ℝ)) * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(df i xStar - df i xBar) - (dfStarAvg - dfBarAvg)‖ ^ 2) := by ring
  have hvar_rew :
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2) =
        (2 / (n : ℝ)) * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 := by ring
  linarith

/-- **Probabilistic checkpoint recursion (`\eqref{rec2}`):** updating `xBar' = x` with probability
`1 / n` and keeping `xBar' = xBar` otherwise yields
`(n : ℝ)⁻¹ * ∑ b : Fin n, ∑ i : Fin n, ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2 =
  (n : ℝ)⁻¹ * ∑ i, ‖df i x - df i xStar‖ ^ 2 + (1 - (n : ℝ)⁻¹) * ∑ i, ‖df i xBar - df i xStar‖ ^ 2`.
-/
theorem vrhps_checkpoint_split {H : Type*} [NormedAddCommGroup H] {n : ℕ} (hn : 0 < n)
    (df : Fin n → H → H) (x xBar xStar : H) :
    (n : ℝ)⁻¹ * ∑ b : Fin n, ∑ i : Fin n,
        ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 +
        (1 - (n : ℝ)⁻¹) * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let b₀ : Fin n := ⟨0, hn⟩
  have hsum_b :
      ∑ b : Fin n, ∑ i : Fin n, ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2 =
        (∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2) +
          ((n : ℝ) - 1) * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)]
    have hb₀ :
        ∑ i : Fin n, ‖df i (if b₀.val = 0 then x else xBar) - df i xStar‖ ^ 2 =
          ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 := by simp [b₀]
    have herase :
        ∑ b ∈ Finset.univ.erase b₀, ∑ i : Fin n,
            ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2 =
          ((n : ℝ) - 1) * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 := by
      have hterm (b : Fin n) (hb : b ∈ Finset.univ.erase b₀) :
          ∑ i : Fin n, ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2 =
            ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 := by
        have hne0 : b.val ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hb (Fin.ext h0)
        simp [hne0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
    rw [hb₀, herase]
  rw [hsum_b]; field_simp [hn_ne]

/-- **Combined SVRG checkpoint and gradient variance bound (`\eqref{vtrec}`):** combining
`vrhps_checkpoint_split` and `vrhps_gradEst_variance_le` cancels the `O(1 / n)` checkpoint
variance term. -/
theorem vrhps_checkpoint_rec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) (df : Fin n → H → H) (x xBar xStar : H) :
    2 * ((n : ℝ)⁻¹ * ∑ b : Fin n, ∑ i : Fin n,
          ‖df i (if b.val = 0 then x else xBar) - df i xStar‖ ^ 2) +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖vrhpsGradEst df x xBar i - (n : ℝ)⁻¹ • ∑ k : Fin n, df k xStar‖ ^ 2 ≤
      2 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 +
        (4 / (n : ℝ)) * ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2 := by
  have hchk := vrhps_checkpoint_split hn df x xBar xStar
  have hvar := vrhps_gradEst_variance_le hn df x xBar xStar
  set Sx : ℝ := ∑ i : Fin n, ‖df i x - df i xStar‖ ^ 2
  set Sbar : ℝ := ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2
  have h1 :
      2 * ((n : ℝ)⁻¹ * Sx + (1 - (n : ℝ)⁻¹) * Sbar) +
        (2 / (n : ℝ) * Sx + 2 / (n : ℝ) * Sbar) =
      2 * Sbar + (4 / (n : ℝ)) * Sx := by ring
  linarith

/-- Lyapunov potential `Φ(xBar, yComp) = 2 * ∑ j, ‖yComp j - yStarComp j‖ ^ 2 +
4 * ∑ i, ‖df i xBar - df i xStar‖ ^ 2` (Theorem `\ref{vrhps-thm}`, lines 606–607). -/
@[expose] def vrhpsLyapunovPhi {H : Type*} [NormedAddCommGroup H] {n m : ℕ}
    (df : Fin n → H → H) (xStar : H) (yStarComp : Fin m → H)
    (xBar : H) (yComp : Fin m → H) : ℝ :=
  2 * ∑ j : Fin m, ‖yComp j - yStarComp j‖ ^ 2 +
    4 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2

/-- Defining formula for `vrhpsLyapunovPhi`. -/
theorem vrhpsLyapunovPhi_def {H : Type*} [NormedAddCommGroup H] {n m : ℕ}
    (df : Fin n → H → H) (xStar : H) (yStarComp : Fin m → H)
    (xBar : H) (yComp : Fin m → H) :
    vrhpsLyapunovPhi df xStar yStarComp xBar yComp =
      2 * ∑ j : Fin m, ‖yComp j - yStarComp j‖ ^ 2 +
        4 * ∑ i : Fin n, ‖df i xBar - df i xStar‖ ^ 2 := rfl

/-- `vrhpsLyapunovPhi` is always nonnegative. -/
theorem vrhpsLyapunovPhi_nonneg {H : Type*} [NormedAddCommGroup H] {n m : ℕ}
    (df : Fin n → H → H) (xStar : H) (yStarComp : Fin m → H)
    (xBar : H) (yComp : Fin m → H) :
    0 ≤ vrhpsLyapunovPhi df xStar yStarComp xBar yComp := by
  rw [vrhpsLyapunovPhi_def]; positivity

end VarianceReduction

end Papers.arxiv_2512_13017

end
