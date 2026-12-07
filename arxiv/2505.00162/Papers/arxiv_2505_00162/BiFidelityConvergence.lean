module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuojin Cheng, Alireza Doostan, Stephen
   Becker, "Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search",
   arXiv:2505.00162 (v2), https://arxiv.org/abs/2505.00162. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_00162.Surrogate

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bi-Fidelity Armijo Backtracking Line Search and Global Convergence Analysis

Formalization under standard Lean axioms of the bi-fidelity-adjusted Armijo backtracking line
search, step-size and backtracking-iteration bounds, explicit trajectory dynamics, global nonconvex
`O(L / ε)` stationarity convergence, monotone objective descent, convex iterate and objective
convergence to a global minimizer, Polyak–Łojasiewicz sublinear and linear rates, and cumulative
high-fidelity evaluation complexity on `EuclideanSpace ℝ (Fin D)`.

## Main declarations

* `Papers.arxiv_2505_00162.BiFidelityArmijo`,
  `Papers.arxiv_2505_00162.bfBacktrackingExp`,
  `Papers.arxiv_2505_00162.bfBacktrackingStep`,
  `Papers.arxiv_2505_00162.bfBacktrackingStep_mem_Icc`,
  `Papers.arxiv_2505_00162.bfBacktrackingExp_le_log_add_one`:
  bi-fidelity-adjusted Armijo condition, backtracking exponent and step size, step-size lower and
  upper bounds `[c / ((1 + c) * L), αMax]`, and logarithmic upper bound on backtracking steps per
  iteration.
* `Papers.arxiv_2505_00162.bfLineSearchTrajectory`,
  `Papers.arxiv_2505_00162.fHF_sub_bfBacktrackingStep_le`,
  `Papers.arxiv_2505_00162.fHF_bfLineSearchTrajectory_succ_le`,
  `Papers.arxiv_2505_00162.fHF_bfLineSearchTrajectory_antitone`,
  `Papers.arxiv_2505_00162.beta_mul_sum_norm_grad_sq_le`,
  `Papers.arxiv_2505_00162.thm_convergence`,
  `Papers.arxiv_2505_00162.exists_norm_grad_sq_le_eps_of_iter_bound`:
  explicit bi-fidelity line-search iterate trajectory, per-step high-fidelity objective decrease,
  monotone descent, telescoping gradient-norm sum bound, and end-to-end `O(L / ε)` stationarity
  convergence rate.
* `Papers.arxiv_2505_00162.tendsto_bfLineSearchTrajectory_of_convexOn`,
  `Papers.arxiv_2505_00162.fHF_sub_fStar_le_of_isPolyakLojasiewicz`,
  `Papers.arxiv_2505_00162.fHF_sub_fStar_le_geom_of_isPolyakLojasiewicz`,
  `Papers.arxiv_2505_00162.totalHFEvaluations`,
  `Papers.arxiv_2505_00162.totalHFEvaluations_canonicalSampleCount_le`,
  `Papers.arxiv_2505_00162.exists_eps_stationary_and_totalHFEvaluations_le`,
  `Papers.arxiv_2505_00162.singleFidelity_backtrackingStep_mem_Icc_and_armijo`,
  `Papers.arxiv_2505_00162.singleFidelity_backtrackingExp_le_log_add_one`,
  `Papers.arxiv_2505_00162.bf_eval_bound_le_gd_eval_bound`,
  `Papers.arxiv_2505_00162.bf_eval_bound_repaired_le_gd_eval_bound`,
  `Papers.arxiv_2505_00162.bf_eval_bound_repaired_le_paper`:
  convex `O(1 / (K + 1))` objective decay and iterate convergence to a global minimizer,
  Polyak–Łojasiewicz sublinear and geometric convergence rates, trajectory-coupled and end-to-end
  high-fidelity evaluation complexity, and single-fidelity backtracking complexity comparisons.

## Source correspondence

Read against `main.tex` (arXiv:2505.00162v2):

* `\label{ssec:algorithm}`,
  `\label{rmk:gd_N}`:
  `BiFidelityArmijo`, `quadratic_armijo_factor_le_neg_half`, `biFidelityArmijo_of_mem_window`,
  `bfBacktrackingExp`, `bfBacktrackingStep`, `biFidelityArmijo_bfBacktrackingStep`,
  `bfBacktrackingStep_mem_Icc_and_armijo`, `bfBacktrackingStep_mem_Icc`,
  `bfBacktrackingExp_le_log_add_one`, `singleFidelityArmijo_of_mem_Icc`,
  `singleFidelity_backtrackingStep_mem_Icc_and_armijo`,
  `singleFidelity_backtrackingExp_le_log_add_one`, `bfLineSearchTrajectory`.
* `\label{thm:convergence}`, `\label{eq:K-bd}`:
  `phiTilde_le_fHF_sub_of_biFidelityArmijo`, `fHF_sub_smul_le_of_biFidelityArmijo`,
  `fHF_sub_bfBacktrackingStep_le`, `fHF_sub_bfBacktrackingStep_bfSurrogate_le`,
  `fHF_bfLineSearchTrajectory_succ_le`, `beta_mul_sum_norm_grad_sq_le`, `thm_convergence`,
  `exists_norm_grad_sq_le_eps_of_iter_bound`.
* `\label{eq:total-evaluations}`, `\label{eq:total-evaluations-gd}` and post-proof remarks on
  monotonic descent, convexity, and the Polyak–Łojasiewicz condition (lines 441–447):
  `fHF_bfLineSearchTrajectory_antitone`, `tendsto_bfLineSearchTrajectory_of_convexOn`,
  `fHF_sub_fStar_le_of_isPolyakLojasiewicz`, `fHF_sub_fStar_le_geom_of_isPolyakLojasiewicz`,
  `totalHFEvaluations`, `totalHFEvaluations_canonicalSampleCount_le`,
  `exists_eps_stationary_and_totalHFEvaluations_le`, `bf_eval_bound_le_gd_eval_bound`,
  `bf_eval_bound_repaired_le_gd_eval_bound`, `bf_eval_bound_repaired_le_paper`.

## Formalization Notes

End-to-end convergence theorems on unnormalized gradient directions `v_k = gHF (x_k)` use the
norm-consistent sample-count bound `BiFidelitySampleBound` documented in
`Papers.arxiv_2505_00162.Surrogate`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2505_00162

/-! ### Bi-fidelity-adjusted Armijo backtracking and step-size bounds -/

section Backtracking

variable {D : ℕ}

/-- Bi-fidelity-adjusted Armijo sufficient-decrease condition on a 1D surrogate `φTilde`:
`φTilde α ≤ fHF_x - β * α * ‖v‖ ^ 2`. -/
def BiFidelityArmijo (φTilde : ℝ → ℝ) (fHF_x β α : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : Prop := φTilde α ≤ fHF_x - β * α * ‖v‖ ^ 2

/-- Defining formula for `BiFidelityArmijo`. -/
theorem biFidelityArmijo_def (φTilde : ℝ → ℝ) (fHF_x β α : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    BiFidelityArmijo φTilde fHF_x β α v = (φTilde α ≤ fHF_x - β * α * ‖v‖ ^ 2) := rfl

/-- Unfolding equivalence for `BiFidelityArmijo`. -/
@[simp, grind =] theorem biFidelityArmijo_iff {φTilde : ℝ → ℝ} {fHF_x β α : ℝ}
    {v : EuclideanSpace ℝ (Fin D)} :
    BiFidelityArmijo φTilde fHF_x β α v ↔ φTilde α ≤ fHF_x - β * α * ‖v‖ ^ 2 := Iff.rfl

/-- Quadratic step-size inequality on the Armijo acceptance window
`[c / ((1 + c) * L), 1 / ((1 + c) * L)]`:
`-α + α ^ 2 * L / 2 + c / (2 * (1 + c) ^ 2 * L) ≤ -α / 2`. -/
theorem quadratic_armijo_factor_le_neg_half {L c α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hα : α ∈ Icc (c / ((1 + c) * L)) (1 / ((1 + c) * L))) :
    -α + α ^ 2 * L / 2 + c / (2 * (1 + c) ^ 2 * L) ≤ -α / 2 := by
  have h1c : 0 < 1 + c := by linarith
  have h1c_ne : 1 + c ≠ 0 := h1c.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hfac : (-α + α ^ 2 * L / 2 + c / (2 * (1 + c) ^ 2 * L)) - (-α / 2) =
      (L / 2) * (α - c / ((1 + c) * L)) * (α - 1 / ((1 + c) * L)) := by field_simp; ring
  have hprod : (L / 2) * (α - c / ((1 + c) * L)) * (α - 1 / ((1 + c) * L)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (sub_nonneg.2 hα.1))
      (sub_nonpos.2 hα.2)
  linarith

private theorem exists_pow_mul_mem_Icc_armijo_window {L c αMax : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hαMax : c / ((1 + c) * L) ≤ αMax) :
    ∃ m : ℕ, c ^ m * αMax ∈ Icc (c / ((1 + c) * L)) (1 / ((1 + c) * L)) ∧
      ∀ j < m, 1 / ((1 + c) * L) < c ^ j * αMax := by
  classical
  set U := 1 / ((1 + c) * L)
  have h1c : 0 < 1 + c := by linarith
  have hU_pos : 0 < U := div_pos one_pos (mul_pos h1c hL)
  have hcU : c / ((1 + c) * L) = c * U := by dsimp only [U]; ring
  have hlim : Tendsto (fun m : ℕ ↦ c ^ m * αMax) atTop (𝓝 (0 * αMax)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1).mul_const αMax
  rw [zero_mul] at hlim
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hU_pos)).exists
  have hex : ∃ m : ℕ, c ^ m * αMax ≤ U := ⟨M, hM.le⟩
  let m := Nat.find hex
  have hm_le : c ^ m * αMax ≤ U := Nat.find_spec hex
  have hm_min : ∀ j < m, U < c ^ j * αMax := fun j hj ↦ not_le.1 (Nat.find_min hex hj)
  refine ⟨m, ⟨?_, hm_le⟩, hm_min⟩; rw [hcU]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0, pow_zero, one_mul, ← hcU]; exact hαMax
  · obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hgt : U < c ^ k * αMax := hm_min k (hmk ▸ Nat.lt_succ_self k)
    have hmul : c * U < c * (c ^ k * αMax) := mul_lt_mul_of_pos_left hgt hc
    rw [hmk, pow_succ']; linarith

/-- **Bi-fidelity-adjusted Armijo satisfaction inside the step-size window.** If `fHF` is
`L`-smooth with gradient `gHF` (`TauCeti.HasLipschitzGrad L fHF gHF`),
`α ∈ Set.Icc (c / ((1 + c) * L)) (1 / ((1 + c) * L))`, and the surrogate error at `α` satisfies
`|φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)`, then
`BiFidelityArmijo φTilde (fHF x) β α (gHF x)`. -/
theorem biFidelityArmijo_of_mem_window
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φTilde : ℝ → ℝ} {L c β α : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : β ≤ 1 / 2)
    (hα : α ∈ Icc (c / ((1 + c) * L)) (1 / ((1 + c) * L)))
    (hsurr : |φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)) :
    BiFidelityArmijo φTilde (fHF x) β α (gHF x) := by
  rw [biFidelityArmijo_iff]
  have h1c : 0 < 1 + c := by linarith
  have hα_pos : 0 < α := (div_pos hc (mul_pos h1c hL)).trans_le hα.1
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - α • gHF x)
  have hsub : (x - α • gHF x) - x = -(α • gHF x) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow] at hdesc
  have hsurr_up : φTilde α ≤ fHF (x - α • gHF x) + c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L) := by
    have h1 := (abs_le.1 hsurr).2; rw [hfLineObj_def] at h1; linarith
  have hβ_le_c : c * β / (2 * (1 + c) * L) ≤ c / (2 * (1 + c) ^ 2 * L) := by
    have hβ1c : β * (1 + c) ≤ 1 := by nlinarith
    have hdiv : c * β / (2 * (1 + c) * L) = c * (β * (1 + c)) / (2 * (1 + c) ^ 2 * L) := by
      have h1c_ne : 1 + c ≠ 0 := h1c.ne'; field_simp
    rw [hdiv]
    have hden2 : 0 < 2 * (1 + c) ^ 2 * L := mul_pos (mul_pos two_pos (sq_pos_of_pos h1c)) hL
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hβ1c hc.le).trans_eq (mul_one c))
      hden2.le
  have hsurr_up2 : φTilde α ≤ fHF (x - α • gHF x) + c / (2 * (1 + c) ^ 2 * L) * ‖gHF x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hβ_le_c (sq_nonneg ‖gHF x‖)
    have heq : c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L) =
        (c * β / (2 * (1 + c) * L)) * ‖gHF x‖ ^ 2 := by ring
    linarith
  have hquad_mul := mul_le_mul_of_nonneg_right
    (quadratic_armijo_factor_le_neg_half hL hc hα) (sq_nonneg ‖gHF x‖)
  have hβ_mul : -α / 2 * ‖gHF x‖ ^ 2 ≤ -β * α * ‖gHF x‖ ^ 2 := by
    have h1 : -(1 / 2 : ℝ) ≤ -β := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hα_pos.le (sq_nonneg ‖gHF x‖))
    linarith
  linarith

/-- Backtracking exponent
`m_k = min {m ∈ ℕ | BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v}`
(defaulting to `0` if no such exponent exists). -/
def bfBacktrackingExp (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v
    then Nat.find h else 0

/-- Defining formula for `bfBacktrackingExp`. -/
theorem bfBacktrackingExp_def (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    bfBacktrackingExp φTilde fHF_x β c αMax v =
      by
        classical
        exact if h : ∃ m : ℕ, BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v
          then Nat.find h else 0 := rfl

/-- Bi-fidelity backtracking step size `α_k = c ^ m_k * αMax`, corresponding to
`max_{m ∈ ℕ} {c ^ m * αMax | φTilde (c ^ m * αMax) ≤ fHF_x - β * c ^ m * αMax * ‖v‖ ^ 2}`. -/
def bfBacktrackingStep (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  c ^ bfBacktrackingExp φTilde fHF_x β c αMax v * αMax

/-- Defining formula for `bfBacktrackingStep`. -/
theorem bfBacktrackingStep_def (φTilde : ℝ → ℝ) (fHF_x β c αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    bfBacktrackingStep φTilde fHF_x β c αMax v =
      c ^ bfBacktrackingExp φTilde fHF_x β c αMax v * αMax := rfl

/-- Whenever some exponent `m : ℕ` satisfies `BiFidelityArmijo`, the selected backtracking step
size `bfBacktrackingStep` satisfies `BiFidelityArmijo`. -/
theorem biFidelityArmijo_bfBacktrackingStep
    {φTilde : ℝ → ℝ} {fHF_x β c αMax : ℝ} {v : EuclideanSpace ℝ (Fin D)}
    (hex : ∃ m : ℕ, BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v) :
    BiFidelityArmijo φTilde fHF_x β
      (bfBacktrackingStep φTilde fHF_x β c αMax v) v := by
  classical
  rw [bfBacktrackingStep_def, bfBacktrackingExp_def]; split_ifs; exact Nat.find_spec hex

/-- Minimality of `bfBacktrackingExp`: for every `m : ℕ` satisfying `BiFidelityArmijo`,
`bfBacktrackingExp φTilde fHF_x β c αMax v ≤ m`. -/
theorem bfBacktrackingExp_le_of_biFidelityArmijo
    {φTilde : ℝ → ℝ} {fHF_x β c αMax : ℝ} {v : EuclideanSpace ℝ (Fin D)} {m : ℕ}
    (hm : BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v) :
    bfBacktrackingExp φTilde fHF_x β c αMax v ≤ m := by
  classical
  rw [bfBacktrackingExp_def]; split_ifs with h
  · exact Nat.find_min' h hm
  · exact False.elim (h ⟨m, hm⟩)

/-- Maximality of `bfBacktrackingStep`: for `0 ≤ c ≤ 1` and `0 ≤ αMax`, `bfBacktrackingStep` is the
maximum of `c ^ m * αMax` over all `m : ℕ` satisfying `BiFidelityArmijo`. -/
theorem bfBacktrackingStep_ge_of_biFidelityArmijo
    {φTilde : ℝ → ℝ} {fHF_x β c αMax : ℝ} {v : EuclideanSpace ℝ (Fin D)} {m : ℕ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hαMax : 0 ≤ αMax)
    (hm : BiFidelityArmijo φTilde fHF_x β (c ^ m * αMax) v) :
    c ^ m * αMax ≤ bfBacktrackingStep φTilde fHF_x β c αMax v := by
  rw [bfBacktrackingStep_def]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hc0 hc1 (bfBacktrackingExp_le_of_biFidelityArmijo hm)) hαMax

/-- For `0 ≤ c ≤ 1` and `0 ≤ αMax`, `bfBacktrackingStep` never exceeds `αMax`. -/
theorem bfBacktrackingStep_le_alphaMax
    (φTilde : ℝ → ℝ) (fHF_x β : ℝ) {c αMax : ℝ} (v : EuclideanSpace ℝ (Fin D))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hαMax : 0 ≤ αMax) :
    bfBacktrackingStep φTilde fHF_x β c αMax v ≤ αMax := by
  rw [bfBacktrackingStep_def]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hc0 hc1) hαMax).trans_eq (one_mul αMax)

/-- **Termination and step-size lower bound of bi-fidelity Armijo backtracking.** Under
`TauCeti.HasLipschitzGrad L fHF gHF` and the surrogate accuracy bound on `[0, αMax]`, backtracking
terminates at an exponent whose step size satisfies
`bfBacktrackingStep φTilde (fHF x) β c αMax (gHF x) ∈ Set.Icc (c / ((1 + c) * L)) αMax` and
`BiFidelityArmijo φTilde (fHF x) β (bfBacktrackingStep ...) (gHF x)`. -/
theorem bfBacktrackingStep_mem_Icc_and_armijo
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φTilde : ℝ → ℝ} {L c β αMax : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hsurr : ∀ α ∈ Icc 0 αMax,
      |φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)) :
    bfBacktrackingStep φTilde (fHF x) β c αMax (gHF x) ∈ Icc (c / ((1 + c) * L)) αMax ∧
      BiFidelityArmijo φTilde (fHF x) β
        (bfBacktrackingStep φTilde (fHF x) β c αMax (gHF x)) (gHF x) := by
  have h1c : 0 < 1 + c := by linarith
  have hαMax_pos : 0 < αMax := (div_pos hc (mul_pos h1c hL)).trans_le hαMax
  obtain ⟨m, hm_win, _⟩ := exists_pow_mul_mem_Icc_armijo_window hL hc hc1 hαMax
  have hm_Icc : c ^ m * αMax ∈ Icc 0 αMax :=
    ⟨mul_nonneg (pow_nonneg hc.le m) hαMax_pos.le,
      (mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc1.le) hαMax_pos.le).trans_eq (one_mul αMax)⟩
  have hm_armijo : BiFidelityArmijo φTilde (fHF x) β (c ^ m * αMax) (gHF x) :=
    biFidelityArmijo_of_mem_window hsmooth hL hc hc1 hβ hm_win (hsurr (c ^ m * αMax) hm_Icc)
  have hge := bfBacktrackingStep_ge_of_biFidelityArmijo hc.le hc1.le hαMax_pos.le hm_armijo
  have hle := bfBacktrackingStep_le_alphaMax φTilde (fHF x) β (gHF x) hc.le hc1.le hαMax_pos.le
  exact ⟨⟨hm_win.1.trans hge, hle⟩, biFidelityArmijo_bfBacktrackingStep ⟨m, hm_armijo⟩⟩

/-- **Backtracking step-size interval bound.** Under `TauCeti.HasLipschitzGrad L fHF gHF` and the
surrogate accuracy bound on `[0, αMax]`,
`bfBacktrackingStep φTilde (fHF x) β c αMax (gHF x) ∈ Set.Icc (c / ((1 + c) * L)) αMax`. -/
theorem bfBacktrackingStep_mem_Icc
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φTilde : ℝ → ℝ} {L c β αMax : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hsurr : ∀ α ∈ Icc 0 αMax,
      |φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)) :
    bfBacktrackingStep φTilde (fHF x) β c αMax (gHF x) ∈ Icc (c / ((1 + c) * L)) αMax :=
  (bfBacktrackingStep_mem_Icc_and_armijo hsmooth hL hc hc1 hβ hαMax hsurr).1

/-- **Logarithmic upper bound on backtracking steps per iteration.** Under
`TauCeti.HasLipschitzGrad L fHF gHF` and the surrogate accuracy bound on `[0, αMax]` (`0 < L`,
`0 < c < 1`, `β ≤ 1 / 2`, `c / ((1 + c) * L) ≤ αMax`), the backtracking exponent satisfies
`0 < αMax * (1 + c) * L`, `0 < Real.log (c⁻¹)`, and
`(bfBacktrackingExp φTilde (fHF x) β c αMax (gHF x) : ℝ) ≤
  Real.log (αMax * (1 + c) * L) / Real.log (c⁻¹) + 1`. -/
theorem bfBacktrackingExp_le_log_add_one
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φTilde : ℝ → ℝ} {L c β αMax : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hsurr : ∀ α ∈ Icc 0 αMax,
      |φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)) :
    0 < αMax * (1 + c) * L ∧ 0 < Real.log (c⁻¹) ∧
      (bfBacktrackingExp φTilde (fHF x) β c αMax (gHF x) : ℝ) ≤
        Real.log (αMax * (1 + c) * L) / Real.log (c⁻¹) + 1 := by
  have h1c : 0 < 1 + c := by linarith
  have h1cL_pos : 0 < (1 + c) * L := mul_pos h1c hL
  have hc_le_arg : c ≤ αMax * (1 + c) * L :=
    ((div_le_iff₀ h1cL_pos).1 hαMax).trans_eq (by ring)
  have harg_pos : 0 < αMax * (1 + c) * L := hc.trans_le hc_le_arg
  have hcinv_gt_one : 1 < c⁻¹ := (one_lt_inv₀ hc).2 hc1
  have hlog_pos : 0 < Real.log (c⁻¹) := Real.log_pos hcinv_gt_one
  set m := bfBacktrackingExp φTilde (fHF x) β c αMax (gHF x)
  have hstep_low : c / ((1 + c) * L) ≤ c ^ m * αMax := by
    simpa only [bfBacktrackingStep_def] using
      (bfBacktrackingStep_mem_Icc hsmooth hL hc hc1 hβ hαMax hsurr).1
  have hcm : c ≤ c ^ m * (αMax * (1 + c) * L) :=
    ((div_le_iff₀ h1cL_pos).1 hstep_low).trans_eq (by ring)
  have hpow_le : (c⁻¹) ^ m ≤ (αMax * (1 + c) * L) * c⁻¹ := by
    have hcinv_pos : 0 < c⁻¹ := inv_pos.2 hc
    have hmul1 := mul_le_mul_of_nonneg_left hcm (pow_nonneg hcinv_pos.le m)
    have hcancel : (c⁻¹) ^ m * (c ^ m * (αMax * (1 + c) * L)) = αMax * (1 + c) * L := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    rw [hcancel] at hmul1
    calc
      (c⁻¹) ^ m = (c⁻¹) ^ m * c * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
      _ ≤ (αMax * (1 + c) * L) * c⁻¹ := mul_le_mul_of_nonneg_right hmul1 hcinv_pos.le
  have hlog_le : (m : ℝ) * Real.log (c⁻¹) ≤ Real.log (αMax * (1 + c) * L) + Real.log (c⁻¹) := by
    have h := Real.log_le_log (pow_pos (inv_pos.2 hc) m) hpow_le
    rwa [Real.log_pow, Real.log_mul harg_pos.ne' (inv_pos.2 hc).ne'] at h
  have hm_bound : (m : ℝ) ≤ Real.log (αMax * (1 + c) * L) / Real.log (c⁻¹) + 1 := by
    have hdiv := (le_div_iff₀ hlog_pos).2 hlog_le
    rwa [add_div, div_self hlog_pos.ne'] at hdiv
  exact ⟨harg_pos, hlog_pos, hm_bound⟩

/-- **Single-fidelity Armijo satisfaction on `[0, 1 / L]`.** When `φTilde` is the exact
high-fidelity line objective `hfLineObj fHF x (gHF x)` (zero surrogate error), `L`-smoothness
(`TauCeti.HasLipschitzGrad L fHF gHF`) with `0 < L` and `β ≤ 1 / 2` guarantees
`BiFidelityArmijo (hfLineObj fHF x (gHF x)) (fHF x) β α (gHF x)` for every `α ∈ Set.Icc 0 (1 / L)`.
-/
theorem singleFidelityArmijo_of_mem_Icc
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {L β α : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hβ : β ≤ 1 / 2) (hα : α ∈ Icc 0 (1 / L)) :
    BiFidelityArmijo (hfLineObj fHF x (gHF x)) (fHF x) β α (gHF x) := by
  rw [biFidelityArmijo_iff, hfLineObj_def]
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - α • gHF x)
  have hsub : (x - α • gHF x) - x = -(α • gHF x) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg hα.1, mul_pow] at hdesc
  have hLα : α * L ≤ 1 := (le_div_iff₀ hL).1 hα.2
  have hquad : -α + L / 2 * α ^ 2 ≤ -β * α := by nlinarith [hα.1, hβ, hLα]
  have hmul := mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖gHF x‖)
  linarith

private theorem exists_pow_mul_mem_Icc_singleFidelity_window {L c αMax : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hαMax : c / L ≤ αMax) :
    ∃ m : ℕ, c ^ m * αMax ∈ Icc (c / L) (1 / L) := by
  classical
  set U := 1 / L
  have hU_pos : 0 < U := div_pos one_pos hL
  have hcU : c / L = c * U := by dsimp only [U]; ring
  have hlim : Tendsto (fun m : ℕ ↦ c ^ m * αMax) atTop (𝓝 (0 * αMax)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1).mul_const αMax
  rw [zero_mul] at hlim
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hU_pos)).exists
  have hex : ∃ m : ℕ, c ^ m * αMax ≤ U := ⟨M, hM.le⟩
  let m := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex⟩; rw [hcU]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0, pow_zero, one_mul, ← hcU]; exact hαMax
  · obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hgt : U < c ^ k * αMax :=
      not_le.1 (Nat.find_min hex (show k < m from hmk ▸ Nat.lt_succ_self k))
    have hmul : c * U < c * (c ^ k * αMax) := mul_lt_mul_of_pos_left hgt hc
    rw [hmk, pow_succ']; linarith

/-- **Single-fidelity Armijo backtracking step-size bound.** For exact high-fidelity backtracking
on `hfLineObj fHF x (gHF x)` under `TauCeti.HasLipschitzGrad L fHF gHF` (`0 < L`, `0 < c < 1`,
`β ≤ 1 / 2`, `c / L ≤ αMax`), the selected step size lies in `Set.Icc (c / L) αMax` and satisfies
`BiFidelityArmijo`. -/
theorem singleFidelity_backtrackingStep_mem_Icc_and_armijo
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {L c β αMax : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : β ≤ 1 / 2) (hαMax : c / L ≤ αMax) :
    bfBacktrackingStep (hfLineObj fHF x (gHF x)) (fHF x) β c αMax (gHF x) ∈ Icc (c / L) αMax ∧
      BiFidelityArmijo (hfLineObj fHF x (gHF x)) (fHF x) β
        (bfBacktrackingStep (hfLineObj fHF x (gHF x)) (fHF x) β c αMax (gHF x)) (gHF x) := by
  have hαMax_pos : 0 < αMax := (div_pos hc hL).trans_le hαMax
  obtain ⟨m, hm_win⟩ := exists_pow_mul_mem_Icc_singleFidelity_window hL hc hc1 hαMax
  have hm_armijo :
      BiFidelityArmijo (hfLineObj fHF x (gHF x)) (fHF x) β (c ^ m * αMax) (gHF x) :=
    singleFidelityArmijo_of_mem_Icc hsmooth hL hβ ⟨(div_pos hc hL).le.trans hm_win.1, hm_win.2⟩
  have hge := bfBacktrackingStep_ge_of_biFidelityArmijo hc.le hc1.le hαMax_pos.le hm_armijo
  have hle := bfBacktrackingStep_le_alphaMax
    (hfLineObj fHF x (gHF x)) (fHF x) β (gHF x) hc.le hc1.le hαMax_pos.le
  exact ⟨⟨hm_win.1.trans hge, hle⟩, biFidelityArmijo_bfBacktrackingStep ⟨m, hm_armijo⟩⟩

/-- **Logarithmic per-step HF evaluation bound for single-fidelity GD backtracking (Remark 2.6).**
Under `TauCeti.HasLipschitzGrad L fHF gHF` (`0 < L`, `0 < c < 1`, `β ≤ 1 / 2`, `c / L ≤ αMax`),
exact single-fidelity Armijo backtracking requires at most `log_{c⁻¹}(αMax * L) + 1` backtracking
steps per iteration. -/
theorem singleFidelity_backtrackingExp_le_log_add_one
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {L c β αMax : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : β ≤ 1 / 2) (hαMax : c / L ≤ αMax) :
    0 < αMax * L ∧ 0 < Real.log (c⁻¹) ∧
      (bfBacktrackingExp (hfLineObj fHF x (gHF x)) (fHF x) β c αMax (gHF x) : ℝ) ≤
        Real.log (αMax * L) / Real.log (c⁻¹) + 1 := by
  have hc_le_arg : c ≤ αMax * L := (div_le_iff₀ hL).1 hαMax
  have harg_pos : 0 < αMax * L := hc.trans_le hc_le_arg
  have hlog_pos : 0 < Real.log (c⁻¹) := Real.log_pos ((one_lt_inv₀ hc).2 hc1)
  set m := bfBacktrackingExp (hfLineObj fHF x (gHF x)) (fHF x) β c αMax (gHF x)
  have hstep_low : c / L ≤ c ^ m * αMax := by
    simpa only [bfBacktrackingStep_def] using
      (singleFidelity_backtrackingStep_mem_Icc_and_armijo hsmooth hL hc hc1 hβ hαMax).1.1
  have hcm : c ≤ c ^ m * (αMax * L) := ((div_le_iff₀ hL).1 hstep_low).trans_eq (by ring)
  have hpow_le : (c⁻¹) ^ m ≤ (αMax * L) * c⁻¹ := by
    have hcinv_pos : 0 < c⁻¹ := inv_pos.2 hc
    have hmul1 := mul_le_mul_of_nonneg_left hcm (pow_nonneg hcinv_pos.le m)
    have hcancel : (c⁻¹) ^ m * (c ^ m * (αMax * L)) = αMax * L := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    rw [hcancel] at hmul1
    calc
      (c⁻¹) ^ m = (c⁻¹) ^ m * c * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
      _ ≤ (αMax * L) * c⁻¹ := mul_le_mul_of_nonneg_right hmul1 hcinv_pos.le
  have hlog_le : (m : ℝ) * Real.log (c⁻¹) ≤ Real.log (αMax * L) + Real.log (c⁻¹) := by
    have h := Real.log_le_log (pow_pos (inv_pos.2 hc) m) hpow_le
    rwa [Real.log_pow, Real.log_mul harg_pos.ne' (inv_pos.2 hc).ne'] at h
  have hm_bound : (m : ℝ) ≤ Real.log (αMax * L) / Real.log (c⁻¹) + 1 := by
    have hdiv := (le_div_iff₀ hlog_pos).2 hlog_le
    rwa [add_div, div_self hlog_pos.ne'] at hdiv
  exact ⟨harg_pos, hlog_pos, hm_bound⟩

end Backtracking

/-! ### Per-step objective descent, explicit trajectory, and convergence rates -/

section Convergence

variable {D : ℕ}

/-- **Surrogate decrease bound.** For any step size `α ≥ c / ((1 + c) * L)` satisfying
`BiFidelityArmijo φTilde (fHF x) β α v` (`0 ≤ β`, `c / ((1 + c) * L) ≤ αMax`),
`φTilde α ≤ fHF x - β * ‖v‖ ^ 2 * min (c / ((1 + c) * L)) αMax` and
`φTilde α ≤ fHF x - β * c / ((1 + c) * L) * ‖v‖ ^ 2`. -/
theorem phiTilde_le_fHF_sub_of_biFidelityArmijo
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ} {φTilde : ℝ → ℝ} {L c β αMax α : ℝ}
    {x v : EuclideanSpace ℝ (Fin D)}
    (hβ0 : 0 ≤ β) (hαMax : c / ((1 + c) * L) ≤ αMax) (hα : c / ((1 + c) * L) ≤ α)
    (harm : BiFidelityArmijo φTilde (fHF x) β α v) :
    φTilde α ≤ fHF x - β * ‖v‖ ^ 2 * min (c / ((1 + c) * L)) αMax ∧
      φTilde α ≤ fHF x - β * c / ((1 + c) * L) * ‖v‖ ^ 2 := by
  rw [biFidelityArmijo_iff] at harm
  have hmin : min (c / ((1 + c) * L)) αMax = c / ((1 + c) * L) := min_eq_left hαMax
  have hmul : β * (c / ((1 + c) * L)) * ‖v‖ ^ 2 ≤ β * α * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hβ0) (sq_nonneg ‖v‖)
  have heq : β * (c / ((1 + c) * L)) * ‖v‖ ^ 2 = β * c / ((1 + c) * L) * ‖v‖ ^ 2 := by ring
  have hbound : φTilde α ≤ fHF x - β * c / ((1 + c) * L) * ‖v‖ ^ 2 := by linarith
  refine ⟨?_, hbound⟩; rw [hmin]; exact hbound.trans_eq (by ring)

/-- **Per-step high-fidelity objective decrease for any valid step size.** If
`α ≥ c / ((1 + c) * L)` satisfies `BiFidelityArmijo φTilde (fHF x) β α (gHF x)` and the surrogate
accuracy bound `|φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)`,
then `fHF (x - α • gHF x) ≤ fHF x - β * c / (2 * (1 + c) * L) * ‖gHF x‖ ^ 2`. -/
theorem fHF_sub_smul_le_of_biFidelityArmijo
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φTilde : ℝ → ℝ} {L c β α : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hβ0 : 0 ≤ β) (hα : c / ((1 + c) * L) ≤ α)
    (harm : BiFidelityArmijo φTilde (fHF x) β α (gHF x))
    (hsurr : |φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)) :
    fHF (x - α • gHF x) ≤ fHF x - β * c / (2 * (1 + c) * L) * ‖gHF x‖ ^ 2 := by
  rw [biFidelityArmijo_iff] at harm
  have hmul : β * (c / ((1 + c) * L)) * ‖gHF x‖ ^ 2 ≤ β * α * ‖gHF x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hβ0) (sq_nonneg ‖gHF x‖)
  have hdiv2 : ∀ u : ℝ, u / (2 * (1 + c) * L) = u / ((1 + c) * L) / 2 := fun u ↦ by
    rw [mul_assoc, div_mul_eq_div_div_swap]
  have heq : β * (c / ((1 + c) * L)) * ‖gHF x‖ ^ 2 - c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L) =
      β * c / (2 * (1 + c) * L) * ‖gHF x‖ ^ 2 := by rw [hdiv2, hdiv2]; ring
  have h1 := (abs_le.1 hsurr).1; rw [hfLineObj_def] at h1; linarith

/-- **One-step high-fidelity objective decrease under `bfBacktrackingStep`.** -/
theorem fHF_sub_bfBacktrackingStep_le
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {φTilde : ℝ → ℝ} {L c β αMax : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hsurr : ∀ α ∈ Icc 0 αMax,
      |φTilde α - hfLineObj fHF x (gHF x) α| ≤ c * β * ‖gHF x‖ ^ 2 / (2 * (1 + c) * L)) :
    fHF (x - bfBacktrackingStep φTilde (fHF x) β c αMax (gHF x) • gHF x) ≤
      fHF x - β * c / (2 * (1 + c) * L) * ‖gHF x‖ ^ 2 := by
  have h1c : 0 < 1 + c := by linarith
  have hlow_pos : 0 < c / ((1 + c) * L) := div_pos hc (mul_pos h1c hL)
  obtain ⟨hmem, harm⟩ := bfBacktrackingStep_mem_Icc_and_armijo hsmooth hL hc hc1 hβ hαMax hsurr
  exact fHF_sub_smul_le_of_biFidelityArmijo hβ0 hmem.1 harm
    (hsurr _ ⟨hlow_pos.le.trans hmem.1, hmem.2⟩)

/-- **One-step high-fidelity objective decrease from `HasBiFidelityLipschitz` and
`BiFidelitySampleBound`.** -/
theorem fHF_sub_bfBacktrackingStep_bfSurrogate_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ρ W L c β αMax : ℝ} {x : EuclideanSpace ℝ (Fin D)} {n : ℕ}
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF) (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hn : BiFidelitySampleBound W L c β αMax (gHF x) n)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax) :
    let φTilde := bfSurrogate fHF fLF ρ x (gHF x) αMax n
    fHF (x - bfBacktrackingStep φTilde (fHF x) β c αMax (gHF x) • gHF x) ≤
      fHF x - β * c / (2 * (1 + c) * L) * ‖gHF x‖ ^ 2 := by
  intro φTilde
  refine fHF_sub_bfBacktrackingStep_le hsmooth hL hc hc1 hβ.le hβ_half hαMax (fun α hα ↦ ?_)
  exact (abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound hLip hn
    hL hc hc1 hβ hβ_half hαMax hα).2

/-- Explicit iterate sequence generated by the bi-fidelity backtracking line-search algorithm
starting from `x₀`, updating `x_{k+1} = x_k - α_k • gHF x_k` where `α_k` is chosen by
`bfBacktrackingStep` on `bfSurrogate fHF fLF ρ x_k (gHF x_k) αMax (n k)`. -/
def bfLineSearchTrajectory (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ β c αMax : ℝ) (n : ℕ → ℕ) (x₀ : EuclideanSpace ℝ (Fin D)) :
    ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => x₀
  | k + 1 =>
      let xk := bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k
      let φTilde := bfSurrogate fHF fLF ρ xk (gHF xk) αMax (n k)
      xk - bfBacktrackingStep φTilde (fHF xk) β c αMax (gHF xk) • gHF xk

/-- Initial point of `bfLineSearchTrajectory` at `k = 0`. -/
@[simp, grind =] theorem bfLineSearchTrajectory_zero
    (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ β c αMax : ℝ) (n : ℕ → ℕ) (x₀ : EuclideanSpace ℝ (Fin D)) :
    bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ 0 = x₀ := rfl

/-- One-step recursion formula for `bfLineSearchTrajectory` at `k + 1`. -/
@[simp, grind =] theorem bfLineSearchTrajectory_succ
    (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (ρ β c αMax : ℝ) (n : ℕ → ℕ) (x₀ : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ (k + 1) =
      let xk := bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k
      let φTilde := bfSurrogate fHF fLF ρ xk (gHF xk) αMax (n k)
      xk - bfBacktrackingStep φTilde (fHF xk) β c αMax (gHF xk) • gHF xk := rfl

/-- Per-step high-fidelity descent along `bfLineSearchTrajectory`. -/
theorem fHF_bfLineSearchTrajectory_succ_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ρ W L c β αMax : ℝ} {n : ℕ → ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax) {k : ℕ}
    (hn : BiFidelitySampleBound W L c β αMax
      (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k)) :
    fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ (k + 1)) ≤
      fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k) -
        β * c / (2 * (1 + c) * L) *
          ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2 := by
  rw [bfLineSearchTrajectory_succ]
  exact fHF_sub_bfBacktrackingStep_bfSurrogate_le hsmooth hLip hn hL hc hc1 hβ hβ_half hαMax

private theorem fHF_iterate_antitone_aux
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : ℕ → EuclideanSpace ℝ (Fin D)} {L c β : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hstep : ∀ k : ℕ,
      fHF (x (k + 1)) ≤ fHF (x k) - β * c / (2 * (1 + c) * L) * ‖gHF (x k)‖ ^ 2) :
    (∀ k : ℕ, fHF (x (k + 1)) ≤ fHF (x k)) ∧ Antitone (fun k : ℕ ↦ fHF (x k)) := by
  have h1 : ∀ k : ℕ, fHF (x (k + 1)) ≤ fHF (x k) := fun k ↦ by
    have hnonneg : 0 ≤ β * c / (2 * (1 + c) * L) * ‖gHF (x k)‖ ^ 2 := by positivity
    linarith [hstep k]
  exact ⟨h1, antitone_nat_of_succ_le h1⟩

private theorem beta_mul_sum_norm_grad_sq_le_aux
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : ℕ → EuclideanSpace ℝ (Fin D)} {L c β fStar : ℝ} (hfStar : ∀ k : ℕ, fStar ≤ fHF (x k))
    (hstep : ∀ k : ℕ,
      fHF (x (k + 1)) ≤ fHF (x k) - β * c / (2 * (1 + c) * L) * ‖gHF (x k)‖ ^ 2) (K : ℕ) :
    β * c / (2 * (1 + c) * L) * ∑ k ∈ Finset.Iic K, ‖gHF (x k)‖ ^ 2 ≤ fHF (x 0) - fStar := by
  have hIic : Finset.Iic K = Finset.range (K + 1) := by ext k; simp
  rw [hIic, Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range (K + 1), (β * c / (2 * (1 + c) * L) * ‖gHF (x k)‖ ^ 2) ≤
      ∑ k ∈ Finset.range (K + 1), (fHF (x k) - fHF (x (k + 1))) :=
    Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
  have htel : ∑ k ∈ Finset.range (K + 1), (fHF (x k) - fHF (x (k + 1))) =
      fHF (x 0) - fHF (x (K + 1)) := by
    simpa using Finset.sum_range_sub' (fun k ↦ fHF (x k)) (K + 1)
  linarith [hfStar (K + 1)]

private theorem thm_convergence_min_grad_sq_le_aux
    {fHF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : ℕ → EuclideanSpace ℝ (Fin D)} {L c β fStar : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hβ : 0 < β) (hfStar : ∀ k : ℕ, fStar ≤ fHF (x k))
    (hstep : ∀ k : ℕ,
      fHF (x (k + 1)) ≤ fHF (x k) - β * c / (2 * (1 + c) * L) * ‖gHF (x k)‖ ^ 2) (K : ℕ) :
    ((Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦ ‖gHF (x k)‖ ^ 2) ≤
        2 * L * (1 + c) * (fHF (x 0) - fStar) / (((K : ℝ) + 1) * c * β) ∧
      ∃ k ≤ K, ‖gHF (x k)‖ ^ 2 ≤
        2 * L * (1 + c) * (fHF (x 0) - fStar) / (((K : ℝ) + 1) * c * β) := by
  have h1c : 0 < 1 + c := by linarith
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hcoeff_pos : 0 < β * c / (2 * (1 + c) * L) :=
    div_pos (mul_pos hβ hc) (mul_pos (mul_pos two_pos h1c) hL)
  set m := (Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦ ‖gHF (x k)‖ ^ 2
  have hm_le_sum : ((K : ℝ) + 1) * m ≤ ∑ k ∈ Finset.Iic K, ‖gHF (x k)‖ ^ 2 := by
    have hcard : ((Finset.Iic K).card : ℝ) = (K : ℝ) + 1 := by rw [Nat.card_Iic]; push_cast; ring
    rw [← hcard, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum (Finset.Iic K) _ _
      (fun k hk ↦ Finset.inf'_le (fun j ↦ ‖gHF (x j)‖ ^ 2) hk)
  have htel := beta_mul_sum_norm_grad_sq_le_aux hfStar hstep K
  have hmul : β * c / (2 * (1 + c) * L) * (((K : ℝ) + 1) * m) ≤ fHF (x 0) - fStar :=
    (mul_le_mul_of_nonneg_left hm_le_sum hcoeff_pos.le).trans htel
  have hden_pos : 0 < ((K : ℝ) + 1) * c * β := mul_pos (mul_pos hK1 hc) hβ
  have h2L1c_pos : 0 < 2 * (1 + c) * L := mul_pos (mul_pos two_pos h1c) hL
  have hm_bound : m ≤ 2 * L * (1 + c) * (fHF (x 0) - fStar) / (((K : ℝ) + 1) * c * β) := by
    rw [le_div_iff₀ hden_pos]
    have hmul2 := (div_le_iff₀ h2L1c_pos).1
      (show (β * c * (((K : ℝ) + 1) * m)) / (2 * (1 + c) * L) ≤ fHF (x 0) - fStar by
        simpa [mul_div_right_comm] using hmul)
    linarith
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    Finset.exists_mem_eq_inf' Finset.nonempty_Iic (fun j ↦ ‖gHF (x j)‖ ^ 2)
  rw [Finset.mem_Iic] at hk_mem
  exact ⟨hm_bound, k, hk_mem, hk_eq.symm.trans_le hm_bound⟩

/-- **Monotone high-fidelity objective descent along `bfLineSearchTrajectory`.** Even for nonconvex
`fHF`, the high-fidelity objective values along `bfLineSearchTrajectory` decrease monotonically at
every iteration (`fHF (x_{k+1}) ≤ fHF (x_k)` and `Antitone (fHF ∘ traj)`). -/
theorem fHF_bfLineSearchTrajectory_antitone
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ρ W L c β αMax : ℝ} {n : ℕ → ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hn : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k)) :
    (∀ k : ℕ,
      fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ (k + 1)) ≤
        fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) ∧
      Antitone (fun k : ℕ ↦ fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) :=
  fHF_iterate_antitone_aux hL.le hc.le hβ.le fun k ↦
    fHF_bfLineSearchTrajectory_succ_le x₀ hsmooth hLip hL hc hc1 hβ hβ_half hαMax (hn k)

/-- **Telescoping cumulative squared-gradient bound along `bfLineSearchTrajectory`.** Under the
standing bi-fidelity line-search assumptions, for every horizon `K : ℕ`,
`β * c / (2 * (1 + c) * L) * ∑ k ∈ Finset.Iic K, ‖gHF (x_k)‖ ^ 2 ≤ fHF x₀ - fHF xStar`. -/
theorem beta_mul_sum_norm_grad_sq_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xStar : EuclideanSpace ℝ (Fin D)} {n : ℕ → ℕ} {ρ W L c β αMax : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hmin : IsMinOn fHF univ xStar)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hn : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k))
    (K : ℕ) :
    β * c / (2 * (1 + c) * L) *
        ∑ k ∈ Finset.Iic K,
          ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2 ≤
      fHF x₀ - fHF xStar := by
  simpa only [bfLineSearchTrajectory_zero] using
    beta_mul_sum_norm_grad_sq_le_aux (fun k ↦ hmin (mem_univ _))
      (fun k ↦ fHF_bfLineSearchTrajectory_succ_le x₀ hsmooth hLip hL hc hc1 hβ hβ_half hαMax (hn k))
      K

/-- **End-to-end bi-fidelity line search convergence on `bfLineSearchTrajectory`.** Given an
initial point `x₀`, an `L`-smooth high-fidelity objective `fHF` attaining its global minimum at
`xStar`, a low-fidelity objective `fLF` satisfying `HasBiFidelityLipschitz fHF fLF ρ W`,
line-search parameters `0 < L`, `0 < c < 1`, `0 < β ≤ 1 / 2`, `c / ((1 + c) * L) ≤ αMax`, and
sample counts `n` satisfying `BiFidelitySampleBound` along `bfLineSearchTrajectory`, for every
horizon `K : ℕ` the minimum squared gradient norm over `{0, ..., K}` is at most
`2 * L * (1 + c) * (fHF x₀ - fHF xStar) / ((K + 1) * c * β)`. -/
theorem thm_convergence
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xStar : EuclideanSpace ℝ (Fin D)} {n : ℕ → ℕ} {ρ W L c β αMax : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hmin : IsMinOn fHF univ xStar)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hn : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k))
    (K : ℕ) :
    ((Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦
        ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2) ≤
        2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (((K : ℝ) + 1) * c * β) ∧
      ∃ k ≤ K,
        ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2 ≤
          2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (((K : ℝ) + 1) * c * β) := by
  simpa only [bfLineSearchTrajectory_zero] using
    thm_convergence_min_grad_sq_le_aux hL hc hβ (fun k ↦ hmin (mem_univ _))
      (fun k ↦ fHF_bfLineSearchTrajectory_succ_le x₀ hsmooth hLip hL hc hc1 hβ hβ_half hαMax (hn k))
      K

/-- **Iteration complexity bound `K_ε = O(L / ε)` on `bfLineSearchTrajectory`.** Under the
assumptions of `thm_convergence`, for any `0 < ε`, whenever
`2 * (fHF x₀ - fHF xStar) * (1 + c) * L / (β * c * ε) ≤ (K : ℝ) + 1` (in particular when it is
at most `(K : ℝ)`), `min_{0 ≤ k ≤ K} ‖gHF (x_k)‖ ^ 2 ≤ ε`. -/
theorem exists_norm_grad_sq_le_eps_of_iter_bound
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xStar : EuclideanSpace ℝ (Fin D)} {n : ℕ → ℕ} {ρ W L c β αMax ε : ℝ} {K : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hmin : IsMinOn fHF univ xStar)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hn : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k))
    (hε : 0 < ε)
    (hK : 2 * (fHF x₀ - fHF xStar) * (1 + c) * L / (β * c * ε) ≤ (K : ℝ) + 1) :
    ((Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦
        ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2) ≤ ε ∧
      ∃ k ≤ K,
        ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2 ≤ ε := by
  obtain ⟨hinf, k, hkK, hk_le⟩ :=
    thm_convergence x₀ hsmooth hmin hLip hL hc hc1 hβ hβ_half hαMax hn K
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hden1_pos : 0 < β * c * ε := mul_pos (mul_pos hβ hc) hε
  have hden2_pos : 0 < ((K : ℝ) + 1) * c * β := mul_pos (mul_pos hK1_pos hc) hβ
  have hmul : 2 * (fHF x₀ - fHF xStar) * (1 + c) * L ≤ ((K : ℝ) + 1) * (β * c * ε) :=
    (div_le_iff₀ hden1_pos).1 hK
  have hbound_le_eps :
      2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (((K : ℝ) + 1) * c * β) ≤ ε := by
    rw [div_le_iff₀ hden2_pos]; linarith
  exact ⟨hinf.trans hbound_le_eps, k, hkK, hk_le.trans hbound_le_eps⟩

private theorem norm_traj_sub_minimizer_sq_step_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {n : ℕ → ℕ} {ρ W L c β αMax : ℝ} (x₀ z : EuclideanSpace ℝ (Fin D))
    (hconv : ConvexOn ℝ univ fHF) (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hz : IsMinOn fHF univ z) (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax) {k : ℕ}
    (hnk : BiFidelitySampleBound W L c β αMax
      (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k)) :
    let traj := bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀
    ‖traj (k + 1) - z‖ ^ 2 ≤
      ‖traj k - z‖ ^ 2 - 2 * (c / ((1 + c) * L)) * (fHF (traj k) - fHF z) +
        αMax ^ 2 * ‖gHF (traj k)‖ ^ 2 := by
  intro traj
  set xk := traj k
  set φTilde := bfSurrogate fHF fLF ρ xk (gHF xk) αMax (n k)
  set αk := bfBacktrackingStep φTilde (fHF xk) β c αMax (gHF xk)
  have h1c : 0 < 1 + c := by linarith
  have hlow_pos : 0 < c / ((1 + c) * L) := div_pos hc (mul_pos h1c hL)
  have hmem : αk ∈ Icc (c / ((1 + c) * L)) αMax :=
    bfBacktrackingStep_mem_Icc hsmooth hL hc hc1 hβ_half hαMax fun α hα ↦
      (abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound hLip hnk
        hL hc hc1 hβ hβ_half hαMax hα).2
  have hαk_nonneg : 0 ≤ αk := hlow_pos.le.trans hmem.1
  have hstep_eq : traj (k + 1) - z = (xk - z) - αk • gHF xk := by
    dsimp only [traj, xk, φTilde, αk]; rw [bfLineSearchTrajectory_succ, sub_right_comm]
  have hexp : ‖traj (k + 1) - z‖ ^ 2 =
      ‖xk - z‖ ^ 2 - 2 * αk * ⟪gHF xk, xk - z⟫ + αk ^ 2 * ‖gHF xk‖ ^ 2 := by
    rw [hstep_eq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (xk - z) (gHF xk),
      norm_smul, Real.norm_of_nonneg hαk_nonneg, mul_pow]
    ring
  have hsupp := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt xk) z
  have hinner : fHF xk - fHF z ≤ ⟪gHF xk, xk - z⟫ := by
    have hneg : z - xk = -(xk - z) := by abel
    rw [hneg, inner_neg_right] at hsupp; linarith
  have hsub_nonneg : 0 ≤ fHF xk - fHF z := sub_nonneg.2 (hz (mem_univ xk))
  have hdec1 : 2 * (c / ((1 + c) * L)) * (fHF xk - fHF z) ≤ 2 * αk * (fHF xk - fHF z) :=
    mul_le_mul_of_nonneg_right (by linarith [hmem.1]) hsub_nonneg
  have hdec2 : 2 * αk * (fHF xk - fHF z) ≤ 2 * αk * ⟪gHF xk, xk - z⟫ :=
    mul_le_mul_of_nonneg_left hinner (by positivity)
  have hsq : αk ^ 2 * ‖gHF xk‖ ^ 2 ≤ αMax ^ 2 * ‖gHF xk‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hαk_nonneg hmem.2 2) (sq_nonneg _)
  linarith

/-- **Global minimizer convergence of `bfLineSearchTrajectory` for convex objectives.** Under the
assumptions of `thm_convergence` together with convexity of `fHF` (`ConvexOn ℝ univ fHF`), with no
bounded-sublevel hypothesis:
1. the high-fidelity suboptimality decays at `O(1 / (K + 1))` for all `K : ℕ`;
2. `fHF (bfLineSearchTrajectory ... K) → fHF xStar` as `K → ∞`; and
3. the iterates `bfLineSearchTrajectory ...` converge to a global minimizer `xBar` of `fHF`. -/
theorem tendsto_bfLineSearchTrajectory_of_convexOn
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xStar : EuclideanSpace ℝ (Fin D)} {n : ℕ → ℕ} {ρ W L c β αMax : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (hconv : ConvexOn ℝ univ fHF)
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hmin : IsMinOn fHF univ xStar)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hn : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k)) :
    (∀ K : ℕ,
      fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ K) - fHF xStar ≤
        (1 + c) * L * (‖x₀ - xStar‖ ^ 2 +
            2 * αMax ^ 2 * (1 + c) * L / (β * c) * (fHF x₀ - fHF xStar)) /
          (2 * c * ((K : ℝ) + 1))) ∧
      Tendsto (fun K : ℕ ↦ fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ K))
        atTop (𝓝 (fHF xStar)) ∧
      ∃ xBar : EuclideanSpace ℝ (Fin D),
        IsMinOn fHF univ xBar ∧
          Tendsto (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀) atTop (𝓝 xBar) := by
  let traj := bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀
  have h1c : 0 < 1 + c := by linarith
  have hαmin_pos : 0 < c / ((1 + c) * L) := div_pos hc (mul_pos h1c hL)
  obtain ⟨_, hanti⟩ :=
    fHF_bfLineSearchTrajectory_antitone x₀ hsmooth hLip hL hc hc1 hβ hβ_half hαMax hn
  let C₁ : ℝ := 2 * αMax ^ 2 * (1 + c) * L / (β * c) * (fHF x₀ - fHF xStar)
  have hC₁_nonneg : 0 ≤ C₁ := by
    have hsub0 : 0 ≤ fHF x₀ - fHF xStar := sub_nonneg.2 (hmin (mem_univ x₀))
    dsimp only [C₁]; positivity
  let εSeq : ℕ → ℝ := fun k ↦ αMax ^ 2 * ‖gHF (traj k)‖ ^ 2
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, εSeq k
  have hS_le : ∀ N : ℕ, S N ≤ C₁ := by
    intro N; cases N with
    | zero => simpa [S] using hC₁_nonneg
    | succ K =>
      have htel := beta_mul_sum_norm_grad_sq_le x₀ hsmooth hmin hLip hL hc hc1 hβ hβ_half hαMax hn K
      have hcoeff_pos : 0 < β * c / (2 * (1 + c) * L) :=
        div_pos (mul_pos hβ hc) (mul_pos (mul_pos two_pos h1c) hL)
      have hsum_le : ∑ k ∈ Finset.Iic K, ‖gHF (traj k)‖ ^ 2 ≤
          2 * (1 + c) * L / (β * c) * (fHF x₀ - fHF xStar) := by
        have h1 := (le_div_iff₀' hcoeff_pos).2 htel
        exact h1.trans_eq (by
          have hbc : β * c ≠ 0 := (mul_pos hβ hc).ne'
          have h21cL : 2 * (1 + c) * L ≠ 0 := (mul_pos (mul_pos two_pos h1c) hL).ne'
          field_simp)
      have hIic : Finset.range (K + 1) = Finset.Iic K := by ext k; simp
      have hS_eq : S (K + 1) = αMax ^ 2 * ∑ k ∈ Finset.Iic K, ‖gHF (traj k)‖ ^ 2 := by
        dsimp only [S, εSeq]; rw [hIic, Finset.mul_sum]
      rw [hS_eq]
      exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg αMax)).trans_eq (by dsimp only [C₁]; ring)
  have hrate : ∀ K : ℕ,
      fHF (traj K) - fHF xStar ≤
        (1 + c) * L * (‖x₀ - xStar‖ ^ 2 + C₁) / (2 * c * ((K : ℝ) + 1)) := fun K ↦ by
    have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hstep_sum : ∑ k ∈ Finset.range (K + 1),
          (2 * (c / ((1 + c) * L)) * (fHF (traj k) - fHF xStar)) ≤
        ∑ k ∈ Finset.range (K + 1),
          ((‖traj k - xStar‖ ^ 2 - ‖traj (k + 1) - xStar‖ ^ 2) + εSeq k) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hq := norm_traj_sub_minimizer_sq_step_le x₀ xStar hconv hsmooth hmin hLip
          hL hc hc1 hβ hβ_half hαMax (hn k)
        dsimp only [traj, εSeq] at hq ⊢; linarith
    rw [Finset.sum_add_distrib] at hstep_sum
    have htel_dist : ∑ k ∈ Finset.range (K + 1),
          (‖traj k - xStar‖ ^ 2 - ‖traj (k + 1) - xStar‖ ^ 2) =
        ‖x₀ - xStar‖ ^ 2 - ‖traj (K + 1) - xStar‖ ^ 2 := by
      simpa [traj] using Finset.sum_range_sub' (fun k ↦ ‖traj k - xStar‖ ^ 2) (K + 1)
    have hlb : ((K : ℝ) + 1) * (2 * (c / ((1 + c) * L)) * (fHF (traj K) - fHF xStar)) ≤
        ∑ k ∈ Finset.range (K + 1), (2 * (c / ((1 + c) * L)) * (fHF (traj k) - fHF xStar)) := by
      have hcard : ((Finset.range (K + 1)).card : ℝ) = (K : ℝ) + 1 := by simp
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (by linarith [hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]) (by positivity)
    have hprod_le : ((K : ℝ) + 1) * (2 * (c / ((1 + c) * L)) * (fHF (traj K) - fHF xStar)) ≤
        ‖x₀ - xStar‖ ^ 2 + C₁ := by
      change _ ≤ _ + S (K + 1) at hstep_sum
      linarith [hlb, hstep_sum, htel_dist, sq_nonneg ‖traj (K + 1) - xStar‖, hS_le (K + 1)]
    rw [le_div_iff₀ (by positivity : 0 < 2 * c * ((K : ℝ) + 1))]
    have hmul := mul_le_mul_of_nonneg_right hprod_le (mul_pos h1c hL).le
    have hlhs : ((K : ℝ) + 1) * (2 * (c / ((1 + c) * L)) * (fHF (traj K) - fHF xStar)) *
        ((1 + c) * L) = (fHF (traj K) - fHF xStar) * (2 * c * ((K : ℝ) + 1)) := by
      have h1cL_ne : (1 + c) * L ≠ 0 := (mul_pos h1c hL).ne'
      field_simp
    linarith
  have hf_tendsto : Tendsto (fun K : ℕ ↦ fHF (traj K)) atTop (𝓝 (fHF xStar)) := by
    set M₀ := (1 + c) * L * (‖x₀ - xStar‖ ^ 2 + C₁) / (2 * c)
    have hK_atTop : Tendsto (fun K : ℕ ↦ (K : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hzero : Tendsto (fun K : ℕ ↦ M₀ / ((K : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hK_atTop
    have hupp : Tendsto (fun K : ℕ ↦ fHF xStar + M₀ / ((K : ℝ) + 1)) atTop (𝓝 (fHF xStar)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun K ↦ hmin (mem_univ (traj K))) fun K ↦ ?_
    have hrew : (1 + c) * L * (‖x₀ - xStar‖ ^ 2 + C₁) / (2 * c * ((K : ℝ) + 1)) =
        M₀ / ((K : ℝ) + 1) := by dsimp only [M₀]; rw [← div_div]
    linarith [hrate K, hrew]
  have hquasi_tel : ∀ z : EuclideanSpace ℝ (Fin D), IsMinOn fHF univ z →
      ∀ {m N : ℕ}, m ≤ N → ‖traj N - z‖ ^ 2 ≤ ‖traj m - z‖ ^ 2 + (S N - S m) := by
    intro z hz m N hm
    induction N with
    | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; simp
    | succ k ih =>
      rcases Nat.of_le_succ hm with hmk | rfl
      · have hstep := norm_traj_sub_minimizer_sq_step_le x₀ z hconv hsmooth hz hLip
          hL hc hc1 hβ hβ_half hαMax (hn k)
        have hnonneg : 0 ≤ 2 * (c / ((1 + c) * L)) * (fHF (traj k) - fHF z) :=
          mul_nonneg (by positivity) (sub_nonneg.2 (hz (mem_univ (traj k))))
        have hS_succ : S (k + 1) = S k + εSeq k := Finset.sum_range_succ εSeq k
        dsimp only [traj, εSeq] at hstep ⊢
        linarith [ih hmk, hstep, hS_succ]
      · simp
  let R₀ : ℝ := Real.sqrt (‖x₀ - xStar‖ ^ 2 + C₁)
  have htraj_bdd : ∀ N : ℕ, traj N ∈ closedBall xStar R₀ := fun N ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖traj N - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 + C₁ := by
      have h0 := hquasi_tel xStar hmin (Nat.zero_le N)
      have hS0 : S 0 = 0 := by simp [S]
      have ht0 : traj 0 = x₀ := rfl
      rw [ht0, hS0, sub_zero] at h0
      linarith [h0, hS_le N]
    rw [← Real.sqrt_sq (norm_nonneg (traj N - xStar))]
    exact Real.sqrt_le_sqrt hsq
  obtain ⟨xBar, _, φ, hφ, hxBar_sub⟩ :=
    tendsto_subseq_of_bounded isBounded_closedBall htraj_bdd
  have hf_cont : Continuous fHF :=
    Differentiable.continuous fun y ↦ (hsmooth.hasFDerivAt y).differentiableAt
  have hfxBar_eq : fHF xBar = fHF xStar :=
    tendsto_nhds_unique ((hf_cont.tendsto xBar).comp hxBar_sub)
      (hf_tendsto.comp hφ.tendsto_atTop)
  have hxBar_min : IsMinOn fHF univ xBar := fun y hy ↦ hfxBar_eq.trans_le (hmin hy)
  have hS_mono : Monotone S := fun m N hm ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun k _ _ ↦ by
      dsimp only [εSeq]; positivity
  have hS_bddAbove : BddAbove (range S) := ⟨C₁, by rintro _ ⟨N, rfl⟩; exact hS_le N⟩
  let sLim : ℝ := ⨆ N : ℕ, S N
  have hS_tendsto : Tendsto S atTop (𝓝 sLim) := tendsto_atTop_ciSup hS_mono hS_bddAbove
  have hS_le_lim : ∀ N : ℕ, S N ≤ sLim := le_ciSup hS_bddAbove
  have hsub_err_zero :
      Tendsto (fun j : ℕ ↦ ‖traj (φ j) - xBar‖ ^ 2 + (sLim - S (φ j))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ ‖traj (φ j) - xBar‖ ^ 2) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun j : ℕ ↦ ‖(traj ∘ φ) j - xBar‖) atTop (𝓝 0) := by
        simpa using (hxBar_sub.sub_const xBar).norm
      simpa using hnorm.pow 2
    have h2 : Tendsto (fun j : ℕ ↦ sLim - S (φ j)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := sLim)).sub (hS_tendsto.comp hφ.tendsto_atTop)
    simpa using h1.add h2
  refine ⟨hrate, hf_tendsto, xBar, hxBar_min, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  obtain ⟨j, hj⟩ := (hsub_err_zero.eventually (gt_mem_nhds hδ2)).exists
  refine ⟨φ j, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq_lt : ‖traj N - xBar‖ ^ 2 < δ ^ 2 := by
    linarith [hquasi_tel xBar hxBar_min hN, hS_le_lim N, hj]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq_lt

/-- **Sublinear `O(1 / (K + 1))` objective suboptimality bound on `bfLineSearchTrajectory` under
Polyak–Łojasiewicz.** Combining `thm_convergence`, `fHF_bfLineSearchTrajectory_antitone`, and
`TauCeti.IsPolyakLojasiewicz μ fStar fHF gHF` yields
`fHF (x_K) - fStar ≤ L * (1 + c) * (fHF x₀ - fStar) / (((K : ℝ) + 1) * μ * c * β)`. -/
theorem fHF_sub_fStar_le_of_isPolyakLojasiewicz
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {n : ℕ → ℕ} {ρ W L c β αMax μ fStar : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hn : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k))
    (K : ℕ) :
    fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ K) - fStar ≤
      L * (1 + c) * (fHF x₀ - fStar) / (((K : ℝ) + 1) * μ * c * β) := by
  let traj := bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀
  have hstep : ∀ k : ℕ,
      fHF (traj (k + 1)) ≤ fHF (traj k) - β * c / (2 * (1 + c) * L) * ‖gHF (traj k)‖ ^ 2 :=
    fun k ↦ fHF_bfLineSearchTrajectory_succ_le x₀ hsmooth hLip hL hc hc1 hβ hβ_half hαMax (hn k)
  obtain ⟨_, hanti⟩ := fHF_iterate_antitone_aux hL.le hc.le hβ.le hstep
  obtain ⟨_, k, hkK, hk_grad⟩ :=
    thm_convergence_min_grad_sq_le_aux hL hc hβ (fun j ↦ hpl.le_apply (traj j)) hstep K
  have hmono : fHF (traj K) ≤ fHF (traj k) := hanti hkK
  have hpl_k : 2 * μ * (fHF (traj k) - fStar) ≤ ‖gHF (traj k)‖ ^ 2 :=
    hpl.two_mul_sub_le_norm_sq (traj k)
  have hchain : 2 * μ * (fHF (traj K) - fStar) ≤
      2 * L * (1 + c) * (fHF x₀ - fStar) / (((K : ℝ) + 1) * c * β) := by
    have ht0 : traj 0 = x₀ := rfl
    rw [ht0] at hk_grad
    exact ((mul_le_mul_of_nonneg_left (by linarith) (mul_pos two_pos hpl.pos).le).trans hpl_k).trans
      hk_grad
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hden1_pos : 0 < ((K : ℝ) + 1) * c * β := mul_pos (mul_pos hK1_pos hc) hβ
  have hden2_pos : 0 < ((K : ℝ) + 1) * μ * c * β :=
    mul_pos (mul_pos (mul_pos hK1_pos hpl.pos) hc) hβ
  have hmul : 2 * μ * (fHF (traj K) - fStar) * (((K : ℝ) + 1) * c * β) ≤
      2 * L * (1 + c) * (fHF x₀ - fStar) := (le_div_iff₀ hden1_pos).1 hchain
  rw [le_div_iff₀ hden2_pos]; linarith

/-- **Geometric (linear) objective contraction on `bfLineSearchTrajectory` under Polyak–Łojasiewicz
(cf. Karimi et al. 2016).** Combining per-step high-fidelity descent along `bfLineSearchTrajectory`
directly with `TauCeti.IsPolyakLojasiewicz μ fStar fHF gHF` gives one-step contraction
`fHF (x_{k+1}) - fStar ≤ (1 - μ * β * c / ((1 + c) * L)) * (fHF (x_k) - fStar)` and geometric decay
`fHF (x_K) - fStar ≤ (1 - μ * β * c / ((1 + c) * L)) ^ K * (fHF x₀ - fStar)`. -/
theorem fHF_sub_fStar_le_geom_of_isPolyakLojasiewicz
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {n : ℕ → ℕ} {ρ W L c β αMax μ fStar : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar fHF gHF)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hn : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k)) :
    (∀ k : ℕ,
      fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ (k + 1)) - fStar ≤
        (1 - μ * β * c / ((1 + c) * L)) *
          (fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k) - fStar)) ∧
    ∀ K : ℕ,
      fHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ K) - fStar ≤
        (1 - μ * β * c / ((1 + c) * L)) ^ K * (fHF x₀ - fStar) := by
  let traj := bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀
  have h1c : 0 < 1 + c := by linarith
  have hcoeff_pos : 0 < β * c / (2 * (1 + c) * L) :=
    div_pos (mul_pos hβ hc) (mul_pos (mul_pos two_pos h1c) hL)
  have hone : ∀ k : ℕ,
      fHF (traj (k + 1)) - fStar ≤ (1 - μ * β * c / ((1 + c) * L)) * (fHF (traj k) - fStar) :=
    fun k ↦ by
      have hstep :=
        fHF_bfLineSearchTrajectory_succ_le x₀ hsmooth hLip hL hc hc1 hβ hβ_half hαMax (hn k)
      have hpl_k := mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (traj k)) hcoeff_pos.le
      have halg : β * c / (2 * (1 + c) * L) * (2 * μ * (fHF (traj k) - fStar)) =
          (μ * β * c / ((1 + c) * L)) * (fHF (traj k) - fStar) := by
        have h1c_ne : 1 + c ≠ 0 := h1c.ne'
        have hL_ne : L ≠ 0 := hL.ne'
        field_simp
      rw [halg] at hpl_k; dsimp only [traj] at hpl_k ⊢; linarith
  refine ⟨hone, fun K ↦ ?_⟩
  rcases (hpl.sub_nonneg x₀).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    induction K with
    | zero => simpa [traj] using h0.symm.le
    | succ k ih =>
      have hk := hone k; rwa [le_antisymm ih (hpl.sub_nonneg (traj k)), mul_zero] at hk
  · have hrate_nonneg : 0 ≤ 1 - μ * β * c / ((1 + c) * L) :=
      nonneg_of_mul_nonneg_left ((hpl.sub_nonneg (traj 1)).trans (hone 0)) hpos
    induction K with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]; exact (hone k).trans (mul_le_mul_of_nonneg_left ih hrate_nonneg)

/-! ### High-fidelity evaluation complexity and comparison with zeroth-order gradient descent -/

/-- Cumulative number of high-fidelity objective evaluations over `K` iterations, where iteration
`k` uses `n k` high-fidelity surrogate samples and `gradSamples` high-fidelity gradient-estimation
queries. -/
def totalHFEvaluations (n : ℕ → ℕ) (gradSamples K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, (n k + gradSamples)

/-- Defining formula for `totalHFEvaluations`. -/
theorem totalHFEvaluations_def (n : ℕ → ℕ) (gradSamples K : ℕ) :
    totalHFEvaluations n gradSamples K = ∑ k ∈ Finset.range K, (n k + gradSamples) := rfl

/-- At `K = 0` iterations, `totalHFEvaluations n gradSamples 0 = 0`. -/
@[simp, grind =] theorem totalHFEvaluations_zero (n : ℕ → ℕ) (gradSamples : ℕ) :
    totalHFEvaluations n gradSamples 0 = 0 := by simp [totalHFEvaluations_def]

/-- When the per-step surrogate sample count is constant `n k = n₀`,
`totalHFEvaluations (fun _ ↦ n₀) gradSamples K = K * (n₀ + gradSamples)`. -/
@[simp] theorem totalHFEvaluations_const (n₀ gradSamples K : ℕ) :
    totalHFEvaluations (fun _ ↦ n₀) gradSamples K = K * (n₀ + gradSamples) := by
  simp [totalHFEvaluations_def]

/-- Upper bound on cumulative high-fidelity evaluations when `n k ≤ nMax` for all `k < K`:
`totalHFEvaluations n gradSamples K ≤ K * nMax + K * gradSamples`. -/
theorem totalHFEvaluations_le_of_le
    {n : ℕ → ℕ} {nMax gradSamples K : ℕ} (hn : ∀ k < K, n k ≤ nMax) :
    totalHFEvaluations n gradSamples K ≤ K * nMax + K * gradSamples := by
  rw [totalHFEvaluations_def]
  calc
    ∑ k ∈ Finset.range K, (n k + gradSamples)
        ≤ ∑ _k ∈ Finset.range K, (nMax + gradSamples) :=
          Finset.sum_le_sum fun k hk ↦ Nat.add_le_add_right (hn k (Finset.mem_range.1 hk)) _
    _ = K * (nMax + gradSamples) := by simp
    _ = K * nMax + K * gradSamples := Nat.mul_add K nMax gradSamples

/-- **Trajectory-coupled cumulative HF evaluation bound (Remark 2.5).** Along
`bfLineSearchTrajectory` with adaptive sample counts
`n k = canonicalSampleCount W L c β αMax (gHF (x_k))`, if `ε ≤ ‖gHF (x_k)‖ ^ 2` for every
`k < K` (`0 ≤ W`, `0 < L`, `0 < c`, `0 < β`, `0 ≤ αMax`, `0 < ε`), then
`(totalHFEvaluations n gradSamples K : ℝ) ≤
  (K : ℝ) * (W * L * (1 + c) * αMax / (c * β * Real.sqrt ε) + 1 + (gradSamples : ℝ))`. -/
theorem totalHFEvaluations_canonicalSampleCount_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {n : ℕ → ℕ} {ρ W L c β αMax ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin D))
    (hW : 0 ≤ W) (hL : 0 < L) (hc : 0 < c) (hβ : 0 < β) (hαMax : 0 ≤ αMax) (hε : 0 < ε)
    (gradSamples K : ℕ)
    (hn : ∀ k < K,
      n k = canonicalSampleCount W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)))
    (hgrad : ∀ k < K,
      ε ≤ ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2) :
    (totalHFEvaluations n gradSamples K : ℝ) ≤
      (K : ℝ) * (W * L * (1 + c) * αMax / (c * β * Real.sqrt ε) + 1 + (gradSamples : ℝ)) := by
  have h1c : 0 < 1 + c := by linarith
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  set B : ℝ := W * L * (1 + c) * αMax / (c * β * Real.sqrt ε)
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  rw [totalHFEvaluations_def, Nat.cast_sum]
  calc
    ∑ k ∈ Finset.range K, ((n k + gradSamples : ℕ) : ℝ)
        ≤ ∑ _k ∈ Finset.range K, (B + 1 + (gradSamples : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkK : k < K := Finset.mem_range.1 hk
          rw [Nat.cast_add, hn k hkK, canonicalSampleCount_def]
          set v := gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)
          have hv_ge : Real.sqrt ε ≤ ‖v‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg v, hgrad k hkK⟩
          have hv_pos : 0 < ‖v‖ := hsqrt_pos.trans_le hv_ge
          have hfrac_le : W * L * (1 + c) * αMax / (c * β * ‖v‖) ≤ B := by
            dsimp only [B]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hv_ge (by positivity))
          have hceil_le : (⌈W * L * (1 + c) * αMax / (c * β * ‖v‖)⌉₊ : ℝ) ≤ B + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
          have hmax_le : ((max 1 ⌈W * L * (1 + c) * αMax / (c * β * ‖v‖)⌉₊ : ℕ) : ℝ) ≤ B + 1 := by
            rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) hceil_le
          linarith
    _ = (K : ℝ) * (B + 1 + (gradSamples : ℝ)) := by simp; ring

/-- **End-to-end `ε`-stationarity and cumulative HF evaluation complexity.** Under the standing
hypotheses of `thm_convergence` with adaptive canonical sample counts
`n k = canonicalSampleCount W L c β αMax (gHF (x_k))`, for every `0 < ε` and `gradSamples : ℕ`
there exists a first `ε`-stationary iterate `k₀ : ℕ` satisfying:
1. `k₀ ≤ ⌈2 * (fHF x₀ - fHF xStar) * (1 + c) * L / (β * c * ε)⌉₊`,
2. `(k₀ : ℝ) ≤ 2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (c * β * ε) + 1`,
3. `‖gHF (x_{k₀})‖ ^ 2 ≤ ε`,
4. `ε < ‖gHF (x_k)‖ ^ 2` for every `k < k₀`, and
5. `(totalHFEvaluations n gradSamples k₀ : ℝ) ≤
   (2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (c * β * ε) + 1) *
     (W * L * (1 + c) * αMax / (c * β * Real.sqrt ε) + 1 + (gradSamples : ℝ))`. -/
theorem exists_eps_stationary_and_totalHFEvaluations_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ}
    {gHF : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {xStar : EuclideanSpace ℝ (Fin D)} {n : ℕ → ℕ} {ρ W L c β αMax ε : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin D))
    (hsmooth : TauCeti.HasLipschitzGrad L fHF gHF)
    (hmin : IsMinOn fHF univ xStar)
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax)
    (hε : 0 < ε) (gradSamples : ℕ)
    (hn : ∀ k : ℕ,
      n k = canonicalSampleCount W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k))) :
    ∃ k₀ : ℕ,
      k₀ ≤ ⌈2 * (fHF x₀ - fHF xStar) * (1 + c) * L / (β * c * ε)⌉₊ ∧
      (k₀ : ℝ) ≤ 2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (c * β * ε) + 1 ∧
      ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k₀)‖ ^ 2 ≤ ε ∧
      (∀ k < k₀,
        ε < ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2) ∧
      (totalHFEvaluations n gradSamples k₀ : ℝ) ≤
        (2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (c * β * ε) + 1) *
          (W * L * (1 + c) * αMax / (c * β * Real.sqrt ε) + 1 + (gradSamples : ℝ)) := by
  classical
  have h1c : 0 < 1 + c := by linarith
  have hW : 0 ≤ W := hLip.1
  have hαMax_nonneg : 0 ≤ αMax := (div_pos hc (mul_pos h1c hL)).le.trans hαMax
  have hf_nonneg : 0 ≤ fHF x₀ - fHF xStar := sub_nonneg.2 (hmin (mem_univ x₀))
  have hn_bound : ∀ k : ℕ,
      BiFidelitySampleBound W L c β αMax
        (gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)) (n k) := fun k ↦ by
    rw [hn k]; exact biFidelitySampleBound_canonicalSampleCount _ _ _ _ _ _
  set K : ℕ := ⌈2 * (fHF x₀ - fHF xStar) * (1 + c) * L / (β * c * ε)⌉₊
  have hK_ge : 2 * (fHF x₀ - fHF xStar) * (1 + c) * L / (β * c * ε) ≤ (K : ℝ) + 1 :=
    (Nat.le_ceil _).trans (by linarith)
  obtain ⟨_, k₁, hk₁K, hk₁_le⟩ :=
    exists_norm_grad_sq_le_eps_of_iter_bound x₀ hsmooth hmin hLip hL hc hc1 hβ hβ_half hαMax
      hn_bound hε hK_ge
  have hex : ∃ k : ℕ,
      ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2 ≤ ε := ⟨k₁, hk₁_le⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_le_K : k₀ ≤ K := (Nat.find_min' hex hk₁_le).trans hk₁K
  have hval_nonneg : 0 ≤ 2 * (fHF x₀ - fHF xStar) * (1 + c) * L / (β * c * ε) := by positivity
  have hK_le : (K : ℝ) ≤ 2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (c * β * ε) + 1 :=
    (Nat.ceil_lt_add_one hval_nonneg).le.trans_eq (by ring)
  have hk₀_cast_le : (k₀ : ℝ) ≤ 2 * L * (1 + c) * (fHF x₀ - fHF xStar) / (c * β * ε) + 1 :=
    (Nat.cast_le.2 hk₀_le_K).trans hK_le
  have hk₀_spec : ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k₀)‖ ^ 2 ≤ ε :=
    Nat.find_spec hex
  have hk₀_min : ∀ k < k₀,
      ε < ‖gHF (bfLineSearchTrajectory fHF fLF gHF ρ β c αMax n x₀ k)‖ ^ 2 :=
    fun k hk ↦ lt_of_not_ge (Nat.find_min hex hk)
  have htot := totalHFEvaluations_canonicalSampleCount_le x₀ hW hL hc hβ hαMax_nonneg hε
    gradSamples k₀ (fun k _ ↦ hn k) (fun k hk ↦ (hk₀_min k hk).le)
  have hfactor_nonneg :
      0 ≤ W * L * (1 + c) * αMax / (c * β * Real.sqrt ε) + 1 + (gradSamples : ℝ) := by
    positivity
  exact ⟨k₀, hk₀_le_K, hk₀_cast_le, hk₀_spec, hk₀_min,
    htot.trans (mul_le_mul_of_nonneg_right hk₀_cast_le hfactor_nonneg)⟩

/-- **Sample-complexity comparison with zeroth-order gradient descent.** For `0 ≤ W`, `1 < L`
(so `0 < Real.log L`), and `0 < ε`, when the bi-fidelity residual Lipschitz constant satisfies
`W * L ≤ ε * Real.log L`, both complexity bounds are nonnegative (`0 < L * Real.log L / ε`) and the
bi-fidelity complexity bound `W * L ^ 2 / ε ^ 2 + D * L / ε` is at most the single-fidelity
backtracking complexity bound `L * Real.log L / ε + D * L / ε`. -/
theorem bf_eval_bound_le_gd_eval_bound
    {W L ε : ℝ} (D : ℕ) (hW : 0 ≤ W) (hL : 1 < L) (hε : 0 < ε) (hWL : W * L ≤ ε * Real.log L) :
    0 ≤ W * L ^ 2 / ε ^ 2 + (D : ℝ) * L / ε ∧
      0 < L * Real.log L / ε ∧
      W * L ^ 2 / ε ^ 2 + (D : ℝ) * L / ε ≤ L * Real.log L / ε + (D : ℝ) * L / ε := by
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hlog_pos : 0 < Real.log L := Real.log_pos hL
  have hnonneg : 0 ≤ W * L ^ 2 / ε ^ 2 + (D : ℝ) * L / ε :=
    add_nonneg (div_nonneg (mul_nonneg hW (sq_nonneg L)) (sq_nonneg ε))
      (div_nonneg (mul_nonneg (Nat.cast_nonneg D) hL_pos.le) hε.le)
  have hgd_pos : 0 < L * Real.log L / ε := div_pos (mul_pos hL_pos hlog_pos) hε
  have hmul : (W * L) * L ≤ (ε * Real.log L) * L := mul_le_mul_of_nonneg_right hWL hL_pos.le
  have hdiv : (W * L * L) / ε ^ 2 ≤ (ε * Real.log L * L) / ε ^ 2 :=
    div_le_div_of_nonneg_right hmul (sq_nonneg ε)
  have hrhs : (ε * Real.log L * L) / ε ^ 2 = L * Real.log L / ε := by
    have hε_ne : ε ≠ 0 := hε.ne'; field_simp
  have hlead : W * L ^ 2 / ε ^ 2 ≤ L * Real.log L / ε := by
    calc
      W * L ^ 2 / ε ^ 2 = (W * L * L) / ε ^ 2 := by ring
      _ ≤ (ε * Real.log L * L) / ε ^ 2 := hdiv
      _ = L * Real.log L / ε := hrhs
  exact ⟨hnonneg, hgd_pos, by linarith⟩

/-- **Repaired `ε ^ (-3 / 2)` sample-complexity comparison with zeroth-order gradient descent.**
For `0 ≤ W`, `1 < L` (so `0 < Real.log L`), and `0 < ε`, when the bi-fidelity residual Lipschitz
constant satisfies `W * L ≤ Real.sqrt ε * Real.log L`, both complexity bounds are nonnegative
(`0 < L * Real.log L / ε`) and the norm-consistent bi-fidelity complexity bound
`W * L ^ 2 / (ε * Real.sqrt ε) + D * L / ε` is at most the single-fidelity backtracking complexity
bound `L * Real.log L / ε + D * L / ε`. -/
theorem bf_eval_bound_repaired_le_gd_eval_bound
    {W L ε : ℝ} (D : ℕ) (hW : 0 ≤ W) (hL : 1 < L) (hε : 0 < ε)
    (hWL : W * L ≤ Real.sqrt ε * Real.log L) :
    0 ≤ W * L ^ 2 / (ε * Real.sqrt ε) + (D : ℝ) * L / ε ∧
      0 < L * Real.log L / ε ∧
      W * L ^ 2 / (ε * Real.sqrt ε) + (D : ℝ) * L / ε ≤
        L * Real.log L / ε + (D : ℝ) * L / ε := by
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hlog_pos : 0 < Real.log L := Real.log_pos hL
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hden_pos : 0 < ε * Real.sqrt ε := mul_pos hε hsqrt_pos
  have hnonneg : 0 ≤ W * L ^ 2 / (ε * Real.sqrt ε) + (D : ℝ) * L / ε := by positivity
  have hgd_pos : 0 < L * Real.log L / ε := div_pos (mul_pos hL_pos hlog_pos) hε
  have hmul : (W * L) * L ≤ (Real.sqrt ε * Real.log L) * L :=
    mul_le_mul_of_nonneg_right hWL hL_pos.le
  have hdiv :
      (W * L * L) / (ε * Real.sqrt ε) ≤ (Real.sqrt ε * Real.log L * L) / (ε * Real.sqrt ε) :=
    div_le_div_of_nonneg_right hmul hden_pos.le
  have hrhs : (Real.sqrt ε * Real.log L * L) / (ε * Real.sqrt ε) = L * Real.log L / ε := by
    have hε_ne : ε ≠ 0 := hε.ne'
    have hs_ne : Real.sqrt ε ≠ 0 := hsqrt_pos.ne'
    field_simp
  have hlead : W * L ^ 2 / (ε * Real.sqrt ε) ≤ L * Real.log L / ε := by
    calc
      W * L ^ 2 / (ε * Real.sqrt ε) = (W * L * L) / (ε * Real.sqrt ε) := by ring
      _ ≤ (Real.sqrt ε * Real.log L * L) / (ε * Real.sqrt ε) := hdiv
      _ = L * Real.log L / ε := hrhs
  exact ⟨hnonneg, hgd_pos, by linarith⟩

/-- **Improvement of the repaired `ε ^ (-3 / 2)` bound over the `ε ^ (-2)` bound.** For `0 ≤ W`,
`0 ≤ L`, and `0 < ε ≤ 1`, the norm-consistent bi-fidelity complexity bound
`W * L ^ 2 / (ε * Real.sqrt ε) + D * L / ε` is at most `W * L ^ 2 / ε ^ 2 + D * L / ε`. -/
theorem bf_eval_bound_repaired_le_paper
    {W L ε : ℝ} (D : ℕ) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    W * L ^ 2 / (ε * Real.sqrt ε) + (D : ℝ) * L / ε ≤
      W * L ^ 2 / ε ^ 2 + (D : ℝ) * L / ε := by
  have hsqrt_ge : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
  have hden_le : ε ^ 2 ≤ ε * Real.sqrt ε := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsqrt_ge hε.le
  have hWL2_nonneg : 0 ≤ W * L ^ 2 := by rw [sq]; exact mul_nonneg hW (mul_nonneg hL hL)
  have hlead : W * L ^ 2 / (ε * Real.sqrt ε) ≤ W * L ^ 2 / ε ^ 2 :=
    div_le_div_of_nonneg_left hWL2_nonneg (sq_pos_of_pos hε) hden_le
  linarith

end Convergence

end Papers.arxiv_2505_00162

end
