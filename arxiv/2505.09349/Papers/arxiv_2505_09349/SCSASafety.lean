/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ilnura Usmanova and Kfir Yehuda Levy, "Safe Primal-Dual Optimization with a Single Smooth
Constraint", arXiv:2505.09349v1, https://arxiv.org/abs/2505.09349. Original paper copyright
(c) 2025 Ilnura Usmanova and Kfir Yehuda Levy, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_09349.Defs
public import Papers.arxiv_2505_09349.DualProperties
public import Papers.arxiv_2505_09349.SafetySet

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Safety Analysis of the Strongly-Convex Safe Algorithm (SCSA)

Dual update operator, dual feasibility preservation, safe dual-step confinement in the approximate
safety ball, two-sided constraint-estimate sandwich bounds, single-step inductive safety, and the
deterministic and probabilistic multi-step safety theorems for the Strongly-Convex Safe Algorithm
(SCSA) on arbitrary complete real inner product spaces `E`, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_09349.scsaDualStep`, `Papers.arxiv_2505_09349.scsaDualStep_nonneg`,
  `Papers.arxiv_2505_09349.scsaDualStep_le`, `Papers.arxiv_2505_09349.sub_scsaDualStep_le`,
  `Papers.arxiv_2505_09349.sub_scsaDualStep_eq_of_pos`: projected dual gradient ascent step with
  step size `μ_f / (8 * L_g ^ 2)` and its monotonicity and step-length API.
* `Papers.arxiv_2505_09349.lamStar_le_scsaDualStep`,
  `Papers.arxiv_2505_09349.neg_gHat_le_two_mul_neg_g_primalOpt_of_eta`: dual feasibility
  preservation `lamStar ≤ scsaDualStep ...` and constraint-value domination under accurate primal
  minimization.
* `Papers.arxiv_2505_09349.norm_primalOpt_next_sub_le_of_eta_curr`,
  `Papers.arxiv_2505_09349.norm_primalOpt_scsaDualStep_sub_le_of_eta_curr`: confinement of the
  next unconstrained primal optimum `primalOpt f g lamNext` inside
  `approxSafetySetHalf gHat L_g x` and equivalence of constrained and unconstrained Lagrangian
  minimization on `approxSafetySet gHat L_g x`.
* `Papers.arxiv_2505_09349.neg_gHat_sandwich_of_prev`: two-sided comparison
  `-g (primalOpt f g lam) / 2 ≤ -gHat ≤ 2 * (-g (primalOpt f g lam))` from the previous-iterate
  half-radius invariant and primal/UCB accuracies.
* `Papers.arxiv_2505_09349.scsa_inductive_safety_step`: one-step inductive closure preserving
  primal feasibility, strict negativity of `gHat`, dual feasibility `lamStar ≤ lamNext ≤ lam`,
  the half-radius invariant for `primalOpt f g lamNext`, and safety of all points in
  `approxSafetySet gHat L_g x`.
* `Papers.arxiv_2505_09349.scsa_deterministic_safety`,
  `Papers.arxiv_2505_09349.scsa_prob_safety`: finite-horizon deterministic and high-probability
  safety guarantees for all outer iterates, inner projected queries, and initialization descent
  queries.
* `Papers.arxiv_2505_09349.scsa_safety_planar_witness`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` instantiating `norm_primalOpt_next_sub_le_of_eta_curr`,
  `norm_primalOpt_scsaDualStep_sub_le_of_eta_curr`, and `scsa_inductive_safety_step`.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Algorithm 1 (`main.tex:878-917`, Step 3): `Papers.arxiv_2505_09349.scsaDualStep`.
* Lemma 11 (`main.tex:1089-1098`, Appendix proof `main.tex:1913`):
  `Papers.arxiv_2505_09349.lamStar_le_scsaDualStep`,
  `Papers.arxiv_2505_09349.norm_primalOpt_next_sub_le_of_eta_curr`,
  `Papers.arxiv_2505_09349.norm_primalOpt_scsaDualStep_sub_le_of_eta_curr`.
* Lemma 22 (constraint-estimate sandwich lemma, `main.tex:2072-2081`):
  `Papers.arxiv_2505_09349.neg_gHat_sandwich_of_prev`,
  `Papers.arxiv_2505_09349.scsa_inductive_safety_step`.
* Theorem 12 (`main.tex:1104-1111`, SCSA safety theorem):
  `Papers.arxiv_2505_09349.scsa_deterministic_safety`,
  `Papers.arxiv_2505_09349.scsa_prob_safety`.

## Formalization Notes

See `Papers/arxiv_2505_09349/Errata.lean` for the minibatch UCB factor
`8 * σ^2 / ε^2 * log (2T/δ)` used in `scsa_prob_safety` and the counterexample to `1 / 32` in
Lemma 11 (`main.tex:1093`, whereas Algorithm 1 / Theorem 13's exact factor `1 / 128` closes the
half-radius induction in `scsa_inductive_safety_step`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2505_09349

/-! ### SCSA dual update operator -/

section SCSADualStep

/-- Projected dual gradient ascent step with step size `μ_f / (8 * L_g ^ 2)`:
`max (lam + (μ_f / (8 * L_g ^ 2)) * gHat) 0`. -/
@[expose]
def scsaDualStep (μ_f L_g lam gHat : ℝ) : ℝ :=
  max (lam + (μ_f / (8 * L_g ^ 2)) * gHat) 0

/-- Definitional formula for `Papers.arxiv_2505_09349.scsaDualStep`. -/
theorem scsaDualStep_def (μ_f L_g lam gHat : ℝ) :
    scsaDualStep μ_f L_g lam gHat = max (lam + (μ_f / (8 * L_g ^ 2)) * gHat) 0 := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.scsaDualStep`. -/
@[simp, grind =]
theorem scsaDualStep_apply (μ_f L_g lam gHat : ℝ) :
    scsaDualStep μ_f L_g lam gHat = max (lam + (μ_f / (8 * L_g ^ 2)) * gHat) 0 := rfl

/-- The projected dual update is always nonnegative. -/
theorem scsaDualStep_nonneg (μ_f L_g lam gHat : ℝ) :
    0 ≤ scsaDualStep μ_f L_g lam gHat :=
  le_max_right _ _

/-- For `0 ≤ lam`, `0 ≤ μ_f`, and `gHat ≤ 0`, the projected dual update is non-increasing. -/
theorem scsaDualStep_le {μ_f L_g lam gHat : ℝ} (hlam : 0 ≤ lam) (hμ : 0 ≤ μ_f)
    (hg : gHat ≤ 0) : scsaDualStep μ_f L_g lam gHat ≤ lam := by
  rw [scsaDualStep_apply]
  refine max_le ?_ hlam
  have hnonpos : (μ_f / (8 * L_g ^ 2)) * gHat ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg hμ (by positivity)) hg
  linarith

/-- The dual decrement `lam - scsaDualStep μ_f L_g lam gHat` is always bounded above by
`(μ_f / (8 * L_g ^ 2)) * (-gHat)`. -/
theorem sub_scsaDualStep_le (μ_f L_g lam gHat : ℝ) :
    lam - scsaDualStep μ_f L_g lam gHat ≤ (μ_f / (8 * L_g ^ 2)) * (-gHat) := by
  rw [scsaDualStep_apply]
  have hle : lam + (μ_f / (8 * L_g ^ 2)) * gHat ≤ max (lam + (μ_f / (8 * L_g ^ 2)) * gHat) 0 :=
    le_max_left _ _
  linarith

/-- Whenever `0 < scsaDualStep μ_f L_g lam gHat`, the projection at `0` is inactive and
`lam - scsaDualStep μ_f L_g lam gHat = (μ_f / (8 * L_g ^ 2)) * (-gHat)`. -/
theorem sub_scsaDualStep_eq_of_pos {μ_f L_g lam gHat : ℝ}
    (hpos : 0 < scsaDualStep μ_f L_g lam gHat) :
    lam - scsaDualStep μ_f L_g lam gHat = (μ_f / (8 * L_g ^ 2)) * (-gHat) := by
  rw [scsaDualStep_apply] at hpos ⊢
  have hterm : 0 < lam + (μ_f / (8 * L_g ^ 2)) * gHat := by
    by_contra hle
    push Not at hle
    rw [max_eq_right hle] at hpos
    exact lt_irrefl 0 hpos
  rw [max_eq_left hterm.le]
  ring

end SCSADualStep

/-! ### Private Hilbert-space helpers -/

section PrivateHelpers

private lemma scsa_lagrangian_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ_f lam : ℝ} {f g : E → ℝ}
    (hlam : 0 ≤ lam) (hf : StrongConvexOn univ μ_f f) (hg : ConvexOn ℝ univ g) :
    StrongConvexOn univ μ_f (fun z ↦ lagrangian f g z lam) := by
  simpa [mul_zero, add_zero] using strongConvexOn_lagrangian hlam hf (strongConvexOn_zero.2 hg)

private lemma norm_sub_primalOpt_le_of_eta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ_f lam η r : ℝ} {f g : E → ℝ} {x : E}
    (hμ : 0 < μ_f) (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ η)
    (hη : η ≤ μ_f / 2 * r ^ 2) :
    ‖x - primalOpt f g lam‖ ≤ r := by
  have hsc := scsa_lagrangian_strongConvex hlam hf_conv hg_conv
  have hcont : Continuous (fun z ↦ lagrangian f g z lam) :=
    hf_cont.add (continuous_const.mul hg_cont)
  have hquad := half_mul_norm_sub_primalOpt_sq_le hμ hsc hcont x
  have hmul : μ_f / 2 * ‖x - primalOpt f g lam‖ ^ 2 ≤ μ_f / 2 * r ^ 2 :=
    hquad.trans (hL_eta.trans hη)
  have hsq : ‖x - primalOpt f g lam‖ ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_left hmul (half_pos hμ)
  exact (sq_le_sq₀ (norm_nonneg _) hr).1 hsq

private lemma mem_feasibleSet_of_init_descent {E : Type*} {lam fMin : ℝ} {f g : E → ℝ}
    {x₀ y : E} (hx₀ : g x₀ < 0) (hlam_pos : 0 < lam) (hlam_init : (f x₀ - fMin) / (-g x₀) ≤ lam)
    (hfMin : fMin ≤ f y) (hdesc : lagrangian f g y lam ≤ lagrangian f g x₀ lam) :
    y ∈ feasibleSet g := by
  rw [mem_feasibleSet_iff]
  simp only [lagrangian_apply] at hdesc
  have hneg_pos : 0 < -g x₀ := neg_pos.2 hx₀
  have hmul : f x₀ - fMin ≤ lam * (-g x₀) := (div_le_iff₀ hneg_pos).1 hlam_init
  have hlamg : lam * g y ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hlamg hlam_pos

end PrivateHelpers

/-! ### Dual feasibility preservation -/

section DualFeasibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Dual feasibility preservation under the SCSA dual step**:
if `lamStar ≤ lam` maximizes `dualFun f g` on `Ici 0` with complementary slackness
`lamStar * g (primalOpt f g lamStar) = 0`, and `-gHat ≤ 8 * (-g (primalOpt f g lam))`, then
`lamStar ≤ scsaDualStep μ_f L_g lam gHat` and `primalOpt f g (scsaDualStep μ_f L_g lam gHat)`
remains primal feasible. -/
theorem lamStar_le_scsaDualStep {μ_f L_g lamStar lam gHat : ℝ} {f g : E → ℝ}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar) (hlam : lamStar ≤ lam)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hgHat_bd : -gHat ≤ 8 * (-g (primalOpt f g lam))) :
    lamStar ≤ scsaDualStep μ_f L_g lam gHat ∧
      g (primalOpt f g (scsaDualStep μ_f L_g lam gHat)) ≤ 0 := by
  have hlamNext : lamStar ≤ scsaDualStep μ_f L_g lam gHat := by
    rcases hlamStar0.eq_or_lt with rfl | hpos
    · exact scsaDualStep_nonneg _ _ _ _
    · have hgStar : g (primalOpt f g lamStar) = 0 :=
        (mul_eq_zero.1 hcompl).resolve_left hpos.ne'
      have hg_lam : g (primalOpt f g lam) ≤ 0 :=
        g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam hd_max hf_conv hf_cont hg_conv hg_cont
      have hlip := abs_g_primalOpt_sub_le_of_feasible hμ hlamStar0 hlam le_rfl hd_max hf_conv
        hf_cont hg_conv hg_cont hg_lip
      rw [hgStar, sub_zero, abs_of_nonpos hg_lam, abs_of_nonneg (sub_nonneg.2 hlam)] at hlip
      have hstep : (μ_f / (8 * L_g ^ 2)) * (-gHat) ≤ lam - lamStar := by
        have hstep_pos : 0 ≤ μ_f / (8 * L_g ^ 2) := by positivity
        calc (μ_f / (8 * L_g ^ 2)) * (-gHat)
            ≤ (μ_f / (8 * L_g ^ 2)) * (8 * (-g (primalOpt f g lam))) :=
              mul_le_mul_of_nonneg_left hgHat_bd hstep_pos
          _ ≤ (μ_f / (8 * L_g ^ 2)) * (8 * ((L_g ^ 2 / μ_f) * (lam - lamStar))) := by
              gcongr
          _ = lam - lamStar := by field_simp [hμ.ne', hL.ne']
      have hle_raw : lamStar ≤ lam + (μ_f / (8 * L_g ^ 2)) * gHat := by linarith
      exact hle_raw.trans (le_max_left _ _)
  exact ⟨hlamNext, g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlamNext hd_max hf_conv hf_cont
    hg_conv hg_cont⟩

/-- If `x` minimizes `lagrangian f g · lam` to accuracy `η ≤ μ_f * (-gHat) ^ 2 / (8 * L_g ^ 2)`
with `g x ≤ gHat ≤ 0` and `primalOpt f g lam ∈ feasibleSet g`, then
`-gHat ≤ 2 * (-g (primalOpt f g lam))`. -/
theorem neg_gHat_le_two_mul_neg_g_primalOpt_of_eta {μ_f L_g lam gHat η : ℝ} {f g : E → ℝ} {x : E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlam : 0 ≤ lam)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hup : g x ≤ gHat) (hgHat_nonpos : gHat ≤ 0) (hxOpt : primalOpt f g lam ∈ feasibleSet g)
    (hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ η)
    (hη : η ≤ μ_f * (-gHat) ^ 2 / (8 * L_g ^ 2)) :
    -gHat ≤ 2 * (-g (primalOpt f g lam)) := by
  have hr_nn : 0 ≤ -gHat / (2 * L_g) := div_nonneg (neg_nonneg.2 hgHat_nonpos) (by positivity)
  have hη' : η ≤ μ_f / 2 * (-gHat / (2 * L_g)) ^ 2 := by
    refine hη.trans_eq ?_
    field_simp [hL.ne']
    ring
  have hnorm : ‖x - primalOpt f g lam‖ ≤ -gHat / (2 * L_g) :=
    norm_sub_primalOpt_le_of_eta hμ hlam hr_nn hf_conv hf_cont hg_conv hg_cont hL_eta hη'
  have hx_feas : x ∈ feasibleSet g := mem_feasibleSet_iff.2 (hup.trans hgHat_nonpos)
  have hlip := (abs_le.1 (hg_lip.2 (primalOpt f g lam) hxOpt x hx_feas)).2
  rw [norm_sub_rev] at hlip
  have hL_norm : L_g * ‖x - primalOpt f g lam‖ ≤ -gHat / 2 := by
    calc L_g * ‖x - primalOpt f g lam‖ ≤ L_g * (-gHat / (2 * L_g)) :=
          mul_le_mul_of_nonneg_left hnorm hL.le
      _ = -gHat / 2 := by field_simp [hL.ne']
  linarith

end DualFeasibility

/-! ### Safe dual update -/

section SafeDualUpdate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Safe dual update (current-iterate sharp form)**:
if `lamStar ≤ lamNext ≤ lam`, `lam - lamNext ≤ μ_f * (-gHat) / (8 * L_g ^ 2)` with `gHat ≤ 0`,
and `x` minimizes `lagrangian f g · lam` to accuracy `η ≤ μ_f * (-gHat) ^ 2 / (32 * L_g ^ 2)`,
then the next primal optimum `primalOpt f g lamNext` satisfies
`‖primalOpt f g lamNext - x‖ ≤ -gHat / (2 * L_g)`, lies in both `approxSafetySetHalf gHat L_g x`
and `approxSafetySet gHat L_g x`, and minimizes `lagrangian f g · lamNext` over
`approxSafetySet gHat L_g x`. -/
theorem norm_primalOpt_next_sub_le_of_eta_curr {μ_f L_g lamStar lam lamNext gHat η : ℝ}
    {f g : E → ℝ} {x : E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hlamNext_ge : lamStar ≤ lamNext) (hlamNext_le : lamNext ≤ lam)
    (hstep : lam - lamNext ≤ μ_f * (-gHat) / (8 * L_g ^ 2))
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hgHat_nonpos : gHat ≤ 0)
    (hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ η)
    (hη : η ≤ μ_f * (-gHat) ^ 2 / (32 * L_g ^ 2)) :
    ‖primalOpt f g lamNext - x‖ ≤ -gHat / (2 * L_g) ∧
      primalOpt f g lamNext ∈ approxSafetySetHalf gHat L_g x ∧
      primalOpt f g lamNext ∈ approxSafetySet gHat L_g x ∧
      IsMinOn (fun z ↦ lagrangian f g z lamNext) (approxSafetySet gHat L_g x)
        (primalOpt f g lamNext) := by
  have hlam : lamStar ≤ lam := hlamNext_ge.trans hlamNext_le
  have hlam0 : 0 ≤ lam := hlamStar0.trans hlam
  have hlamNext0 : 0 ≤ lamNext := hlamStar0.trans hlamNext_ge
  have hr_nn : 0 ≤ -gHat / (4 * L_g) := div_nonneg (neg_nonneg.2 hgHat_nonpos) (by positivity)
  have hη' : η ≤ μ_f / 2 * (-gHat / (4 * L_g)) ^ 2 := by
    refine hη.trans_eq ?_
    field_simp [hL.ne']
    ring
  have h1 : ‖x - primalOpt f g lam‖ ≤ -gHat / (4 * L_g) :=
    norm_sub_primalOpt_le_of_eta hμ hlam0 hr_nn hf_conv hf_cont hg_conv hg_cont hL_eta hη'
  have h2_raw := norm_primalOpt_sub_le_of_feasible hμ hlamStar0 hlamNext_ge hlam hd_max hf_conv
    hf_cont hg_conv hg_cont hg_lip
  have habs : |lamNext - lam| = lam - lamNext := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlamNext_le)]
  rw [habs] at h2_raw
  have h2 : ‖primalOpt f g lamNext - primalOpt f g lam‖ ≤ -gHat / (8 * L_g) := by
    calc ‖primalOpt f g lamNext - primalOpt f g lam‖
        ≤ (L_g / μ_f) * (lam - lamNext) := h2_raw
      _ ≤ (L_g / μ_f) * (μ_f * (-gHat) / (8 * L_g ^ 2)) :=
          mul_le_mul_of_nonneg_left hstep (div_nonneg hL.le hμ.le)
      _ = -gHat / (8 * L_g) := by field_simp [hμ.ne', hL.ne']
  have htri : ‖primalOpt f g lamNext - x‖ ≤
      ‖primalOpt f g lamNext - primalOpt f g lam‖ + ‖x - primalOpt f g lam‖ := by
    have hsplit : primalOpt f g lamNext - x =
        (primalOpt f g lamNext - primalOpt f g lam) - (x - primalOpt f g lam) := by abel
    rw [hsplit]
    exact norm_sub_le _ _
  have hneg_nn : 0 ≤ -gHat / L_g := div_nonneg (neg_nonneg.2 hgHat_nonpos) hL.le
  have hnorm_half : ‖primalOpt f g lamNext - x‖ ≤ -gHat / (2 * L_g) := by
    have hsum : -gHat / (8 * L_g) + -gHat / (4 * L_g) ≤ -gHat / (2 * L_g) := by
      have hid1 : -gHat / (8 * L_g) + -gHat / (4 * L_g) = (3 / 8) * (-gHat / L_g) := by ring
      have hid2 : -gHat / (2 * L_g) = (1 / 2) * (-gHat / L_g) := by ring
      linarith
    linarith
  have hmem_half : primalOpt f g lamNext ∈ approxSafetySetHalf gHat L_g x :=
    mem_approxSafetySetHalf_iff_norm.2 hnorm_half
  have hmem_full : primalOpt f g lamNext ∈ approxSafetySet gHat L_g x := by
    rw [mem_approxSafetySet_iff_norm]
    have hle : -gHat / (2 * L_g) ≤ -gHat / L_g := by
      have hid : -gHat / (2 * L_g) = (1 / 2) * (-gHat / L_g) := by ring
      linarith
    exact hnorm_half.trans hle
  have hmin_univ : IsMinOn (fun z ↦ lagrangian f g z lamNext) univ (primalOpt f g lamNext) :=
    isMinOn_primalOpt hμ (scsa_lagrangian_strongConvex hlamNext0 hf_conv hg_conv)
      (hf_cont.add (continuous_const.mul hg_cont))
  exact ⟨hnorm_half, hmem_half, hmem_full, fun y _ ↦ hmin_univ (mem_univ y)⟩

/-- Direct corollary of `norm_primalOpt_next_sub_le_of_eta_curr` for the SCSA dual update
`lamNext = scsaDualStep μ_f L_g lam gHat`, deriving `lamStar ≤ lamNext ≤ lam` automatically from
complementary slackness of `lamStar` and `g x ≤ gHat ≤ 0`. -/
theorem norm_primalOpt_scsaDualStep_sub_le_of_eta_curr {μ_f L_g lamStar lam gHat η : ℝ}
    {f g : E → ℝ} {x : E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar) (hlam : lamStar ≤ lam)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hup : g x ≤ gHat) (hgHat_nonpos : gHat ≤ 0)
    (hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ η)
    (hη : η ≤ μ_f * (-gHat) ^ 2 / (32 * L_g ^ 2)) :
    let lamNext := scsaDualStep μ_f L_g lam gHat
    lamStar ≤ lamNext ∧ lamNext ≤ lam ∧
      ‖primalOpt f g lamNext - x‖ ≤ -gHat / (2 * L_g) ∧
      primalOpt f g lamNext ∈ approxSafetySetHalf gHat L_g x ∧
      primalOpt f g lamNext ∈ approxSafetySet gHat L_g x ∧
      IsMinOn (fun z ↦ lagrangian f g z lamNext) (approxSafetySet gHat L_g x)
        (primalOpt f g lamNext) := by
  intro lamNext
  have hlam0 : 0 ≤ lam := hlamStar0.trans hlam
  have hg_opt : g (primalOpt f g lam) ≤ 0 :=
    g_primalOpt_nonpos_of_isMaxOn hμ hlamStar0 hlam hd_max hf_conv hf_cont hg_conv hg_cont
  have hη8 : η ≤ μ_f * (-gHat) ^ 2 / (8 * L_g ^ 2) := by
    have hnn : 0 ≤ μ_f * (-gHat) ^ 2 / L_g ^ 2 := by positivity
    have h1 : μ_f * (-gHat) ^ 2 / (32 * L_g ^ 2) = (1 / 32) * (μ_f * (-gHat) ^ 2 / L_g ^ 2) := by
      ring
    have h2 : μ_f * (-gHat) ^ 2 / (8 * L_g ^ 2) = (1 / 8) * (μ_f * (-gHat) ^ 2 / L_g ^ 2) := by
      ring
    linarith
  have h2g := neg_gHat_le_two_mul_neg_g_primalOpt_of_eta hμ hL hlam0 hf_conv hf_cont hg_conv
    hg_cont hg_lip hup hgHat_nonpos (mem_feasibleSet_iff.2 hg_opt) hL_eta hη8
  have h8g : -gHat ≤ 8 * (-g (primalOpt f g lam)) := by linarith
  have hge : lamStar ≤ lamNext := (lamStar_le_scsaDualStep hμ hL hlamStar0 hlam hd_max hcompl
    hf_conv hf_cont hg_conv hg_cont hg_lip h8g).1
  have hle : lamNext ≤ lam := scsaDualStep_le hlam0 hμ.le hgHat_nonpos
  have hstep : lam - lamNext ≤ μ_f * (-gHat) / (8 * L_g ^ 2) := by
    have hsub := sub_scsaDualStep_le μ_f L_g lam gHat
    linarith [show (μ_f / (8 * L_g ^ 2)) * (-gHat) = μ_f * (-gHat) / (8 * L_g ^ 2) by ring]
  obtain ⟨hn, hh, hf, hm⟩ := norm_primalOpt_next_sub_le_of_eta_curr hμ hL hlamStar0 hge hle hstep
    hd_max hf_conv hf_cont hg_conv hg_cont hg_lip hgHat_nonpos hL_eta hη
  exact ⟨hge, hle, hn, hh, hf, hm⟩

end SafeDualUpdate

/-! ### Constraint-estimate two-sided bound and inductive safety step -/

section ConstraintEstimateAndInduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Two-sided constraint-estimate sandwich from the previous-iterate half-radius invariant**:
if `primalOpt f g lam ∈ approxSafetySetHalf gHatPrev L_g xPrev` with `g xPrev ≤ gHatPrev < 0`,
`x ∈ feasibleSet g` solves `min L(·, lam)` to accuracy
`η ≤ μ_f * (-gHatPrev) ^ 2 / (128 * L_g ^ 2)`, and `g x ≤ gHat ≤ g x + ε` with
`ε ≤ -gHatPrev / 8`, then `-gHatPrev / 2 ≤ -g (primalOpt f g lam)`,
`-g (primalOpt f g lam) / 2 ≤ -gHat ≤ 2 * (-g (primalOpt f g lam))`,
`-gHatPrev / 4 ≤ -gHat`, and `gHat < 0`. -/
theorem neg_gHat_sandwich_of_prev {μ_f L_g lam gHatPrev gHat η ε : ℝ} {f g : E → ℝ}
    {xPrev x : E} (hμ : 0 < μ_f) (hL : 0 < L_g) (hlam : 0 ≤ lam)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hupPrev : g xPrev ≤ gHatPrev) (hgHatPrev : gHatPrev < 0)
    (hxOptPrev : primalOpt f g lam ∈ approxSafetySetHalf gHatPrev L_g xPrev)
    (hx_feas : x ∈ feasibleSet g)
    (hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ η)
    (hη : η ≤ μ_f * (-gHatPrev) ^ 2 / (128 * L_g ^ 2))
    (hε : ε ≤ -gHatPrev / 8) (hsand : g x ≤ gHat ∧ gHat ≤ g x + ε) :
    -gHatPrev / 2 ≤ -g (primalOpt f g lam) ∧
      -g (primalOpt f g lam) / 2 ≤ -gHat ∧
      -gHat ≤ 2 * (-g (primalOpt f g lam)) ∧
      -gHatPrev / 4 ≤ -gHat ∧
      gHat < 0 := by
  obtain ⟨hg_opt_le, _, hxOpt_feas⟩ := g_le_half_of_mem_approxSafetySetHalf hL hg_cont hg_lip
    hupPrev hgHatPrev hxOptPrev
  have hhalf : -gHatPrev / 2 ≤ -g (primalOpt f g lam) := by linarith
  have hr_nn : 0 ≤ -gHatPrev / (8 * L_g) := div_nonneg (by linarith) (by positivity)
  have hη' : η ≤ μ_f / 2 * (-gHatPrev / (8 * L_g)) ^ 2 := by
    refine hη.trans_eq ?_
    field_simp [hL.ne']
    ring
  have hnorm : ‖x - primalOpt f g lam‖ ≤ -gHatPrev / (8 * L_g) :=
    norm_sub_primalOpt_le_of_eta hμ hlam hr_nn hf_conv hf_cont hg_conv hg_cont hL_eta hη'
  have hlip := abs_le.1 (hg_lip.2 x hx_feas (primalOpt f g lam) hxOpt_feas)
  have hL_norm : L_g * ‖x - primalOpt f g lam‖ ≤ -gHatPrev / 8 := by
    calc L_g * ‖x - primalOpt f g lam‖ ≤ L_g * (-gHatPrev / (8 * L_g)) :=
          mul_le_mul_of_nonneg_left hnorm hL.le
      _ = -gHatPrev / 8 := by field_simp [hL.ne']
  have hlow : -g (primalOpt f g lam) / 2 ≤ -gHat := by linarith [hsand.2, hlip.2]
  have hupp : -gHat ≤ 2 * (-g (primalOpt f g lam)) := by linarith [hsand.1, hlip.1]
  have hquarter : -gHatPrev / 4 ≤ -gHat := by linarith
  exact ⟨hhalf, hlow, hupp, hquarter, by linarith⟩

/-- **Single-step inductive safety closure for SCSA (exact `1 / 128` constant)**:
from the previous-iterate half-radius invariant
`primalOpt f g lam ∈ approxSafetySetHalf gHatPrev L_g xPrev`, Algorithm 1 / Theorem 13's primal
accuracy `η ≤ μ_f * (-gHatPrev) ^ 2 / (128 * L_g ^ 2)`, UCB accuracy `ε ≤ -gHatPrev / 8`, and
`x ∈ approxSafetySet gHatPrev L_g xPrev`, the next iterate `(x, gHat)` and dual update
`lamNext = scsaDualStep μ_f L_g lam gHat` satisfy:
1. `x ∈ feasibleSet g`, `gHat < 0`, and `(1 / 4) * (-gHatPrev) ≤ -gHat`;
2. `-g (primalOpt f g lam) / 2 ≤ -gHat ≤ 2 * (-g (primalOpt f g lam))`;
3. `lamStar ≤ lamNext ≤ lam`;
4. `primalOpt f g lamNext ∈ approxSafetySetHalf gHat L_g x`;
5. `∀ y ∈ approxSafetySet gHat L_g x, y ∈ feasibleSet g`. -/
theorem scsa_inductive_safety_step {μ_f L_g lamStar lam gHatPrev gHat η ε : ℝ} {f g : E → ℝ}
    {xPrev x : E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar) (hlam : lamStar ≤ lam)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hupPrev : g xPrev ≤ gHatPrev) (hgHatPrev : gHatPrev < 0)
    (hxOptPrev : primalOpt f g lam ∈ approxSafetySetHalf gHatPrev L_g xPrev)
    (hxPrev : x ∈ approxSafetySet gHatPrev L_g xPrev)
    (hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ η)
    (hη : η ≤ μ_f * (-gHatPrev) ^ 2 / (128 * L_g ^ 2))
    (hε : ε ≤ -gHatPrev / 8) (hsand : g x ≤ gHat ∧ gHat ≤ g x + ε) :
    let lamNext := scsaDualStep μ_f L_g lam gHat
    (x ∈ feasibleSet g ∧ gHat < 0 ∧ (1 / 4 : ℝ) * (-gHatPrev) ≤ -gHat) ∧
      (-g (primalOpt f g lam) / 2 ≤ -gHat ∧ -gHat ≤ 2 * (-g (primalOpt f g lam))) ∧
      (lamStar ≤ lamNext ∧ lamNext ≤ lam) ∧
      primalOpt f g lamNext ∈ approxSafetySetHalf gHat L_g x ∧
      (∀ y ∈ approxSafetySet gHat L_g x, y ∈ feasibleSet g) := by
  intro lamNext
  have hlam0 : 0 ≤ lam := hlamStar0.trans hlam
  have hx_feas : x ∈ feasibleSet g :=
    mem_feasibleSet_of_mem_approxSafetySet hL hg_cont hg_lip hupPrev hgHatPrev.le hxPrev
  obtain ⟨hhalf, hlow, hupp, hquarter, hgHat_neg⟩ :=
    neg_gHat_sandwich_of_prev hμ hL hlam0 hf_conv hf_cont hg_conv hg_cont hg_lip hupPrev hgHatPrev
      hxOptPrev hx_feas hL_eta hη hε hsand
  have hgHat_bd8 : -gHat ≤ 8 * (-g (primalOpt f g lam)) := by linarith
  obtain ⟨hge, hg_z_nonpos⟩ := lamStar_le_scsaDualStep hμ hL hlamStar0 hlam hd_max hcompl hf_conv
    hf_cont hg_conv hg_cont hg_lip hgHat_bd8
  have hle : lamNext ≤ lam := scsaDualStep_le hlam0 hμ.le hgHat_neg.le
  have hlamNext0 : 0 ≤ lamNext := hlamStar0.trans hge
  have hΔ_nn : 0 ≤ lam - lamNext := sub_nonneg.2 hle
  have hΔ_le : lam - lamNext ≤ μ_f * (-gHat) / (8 * L_g ^ 2) := by
    have hsub := sub_scsaDualStep_le μ_f L_g lam gHat
    have heq : μ_f / (8 * L_g ^ 2) * (-gHat) = μ_f * (-gHat) / (8 * L_g ^ 2) := by ring
    linarith
  obtain ⟨hg_y_le, _, hy_feas⟩ := g_le_half_of_mem_approxSafetySetHalf hL hg_cont hg_lip hupPrev
    hgHatPrev hxOptPrev
  have hz_feas : primalOpt f g lamNext ∈ feasibleSet g := mem_feasibleSet_iff.2 hg_z_nonpos
  have hmem_half : primalOpt f g lamNext ∈ approxSafetySetHalf gHat L_g x := by
    rw [mem_approxSafetySetHalf_iff_norm]
    set y := primalOpt f g lam
    set z := primalOpt f g lamNext
    set M := -gHatPrev
    set s := -gHat
    have hM_pos : 0 < M := by linarith
    have hs_pos : 0 < s := by linarith
    by_cases hcase : M ≤ 3 * s
    · have hr8_nn : 0 ≤ M / (8 * L_g) := by positivity
      have hη8 : η ≤ μ_f / 2 * (M / (8 * L_g)) ^ 2 := by
        refine hη.trans_eq ?_
        field_simp [hL.ne']; ring
      have hxy : ‖x - y‖ ≤ M / (8 * L_g) :=
        norm_sub_primalOpt_le_of_eta hμ hlam0 hr8_nn hf_conv hf_cont hg_conv hg_cont hL_eta hη8
      have hzy_raw := norm_primalOpt_sub_le_of_hasLipschitzOn hμ hlamNext0 hlam0 hf_conv hf_cont
        hg_conv hg_cont hg_lip hz_feas hy_feas
      rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hzy_raw
      have hzy : ‖z - y‖ ≤ s / (8 * L_g) := by
        calc ‖z - y‖ ≤ (L_g / μ_f) * (lam - lamNext) := hzy_raw
          _ ≤ (L_g / μ_f) * (μ_f * s / (8 * L_g ^ 2)) :=
              mul_le_mul_of_nonneg_left hΔ_le (by positivity)
          _ = s / (8 * L_g) := by field_simp [hμ.ne', hL.ne']
      have hxy_le : ‖x - y‖ ≤ 3 * s / (8 * L_g) :=
        hxy.trans (div_le_div_of_nonneg_right hcase (by positivity))
      have htri : ‖z - x‖ ≤ ‖z - y‖ + ‖x - y‖ := by
        have h := norm_sub_le (z - y) (x - y)
        simpa [sub_sub_sub_cancel_right] using h
      have hsum : s / (8 * L_g) + 3 * s / (8 * L_g) = s / (2 * L_g) := by
        field_simp [hL.ne']; ring
      linarith
    · push Not at hcase
      have hsc_z := scsa_lagrangian_strongConvex hlamNext0 hf_conv hg_conv
      have hcont_z : Continuous (fun w ↦ lagrangian f g w lamNext) :=
        hf_cont.add (continuous_const.mul hg_cont)
      have hsc_y := scsa_lagrangian_strongConvex hlam0 hf_conv hg_conv
      have hcont_y : Continuous (fun w ↦ lagrangian f g w lam) :=
        hf_cont.add (continuous_const.mul hg_cont)
      have hquad_xz : μ_f / 2 * ‖x - z‖ ^ 2 ≤
          lagrangian f g x lamNext - lagrangian f g z lamNext :=
        half_mul_norm_sub_primalOpt_sq_le hμ hsc_z hcont_z x
      have hquad_zy : μ_f / 2 * ‖z - y‖ ^ 2 ≤
          lagrangian f g z lam - lagrangian f g y lam :=
        half_mul_norm_sub_primalOpt_sq_le hμ hsc_y hcont_y z
      have hid_L :
          (lagrangian f g x lamNext - lagrangian f g z lamNext) +
            (lagrangian f g z lam - lagrangian f g y lam) =
            (lagrangian f g x lam - lagrangian f g y lam) +
              (lam - lamNext) * (g z - g y) + (lam - lamNext) * (g y - g x) := by
        simp only [lagrangian_apply]; ring
      have hlip_zy : g z - g y ≤ L_g * ‖z - y‖ := (abs_le.1 (hg_lip.2 z hz_feas y hy_feas)).2
      have hcs : (lam - lamNext) * (L_g * ‖z - y‖) - μ_f / 2 * ‖z - y‖ ^ 2 ≤
          ((lam - lamNext) * L_g) ^ 2 / (2 * μ_f) := by
        have hsq : 0 ≤ (μ_f * ‖z - y‖ - (lam - lamNext) * L_g) ^ 2 := sq_nonneg _
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hΔsq : ((lam - lamNext) * L_g) ^ 2 / (2 * μ_f) ≤ (lam - lamNext) * (s / 16) := by
        have hmul_le : ((lam - lamNext) * L_g) ^ 2 ≤
            (lam - lamNext) * (μ_f * s / (8 * L_g ^ 2)) * L_g ^ 2 := by
          have h1 : (lam - lamNext) ^ 2 ≤ (lam - lamNext) * (μ_f * s / (8 * L_g ^ 2)) := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hΔ_le hΔ_nn
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg L_g)
          linarith [show ((lam - lamNext) * L_g) ^ 2 = (lam - lamNext) ^ 2 * L_g ^ 2 by ring]
        have hsimpl : (lam - lamNext) * (μ_f * s / (8 * L_g ^ 2)) * L_g ^ 2 / (2 * μ_f) =
            (lam - lamNext) * (s / 16) := by
          field_simp [hμ.ne', hL.ne']; ring
        exact (div_le_div_of_nonneg_right hmul_le (by positivity)).trans_eq hsimpl
      have hgy_gx : g y - g x ≤ s - 3 * M / 8 := by linarith [hsand.2]
      have hcomb_nonpos : (lam - lamNext) * (s / 16 + (g y - g x)) ≤ 0 := by
        have hneg_fac : s / 16 + (g y - g x) ≤ 0 := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos hΔ_nn hneg_fac
      have hΔ_gz_gy : (lam - lamNext) * (g z - g y) ≤ (lam - lamNext) * (L_g * ‖z - y‖) :=
        mul_le_mul_of_nonneg_left hlip_zy hΔ_nn
      have hxz_sq_le : μ_f / 2 * ‖x - z‖ ^ 2 ≤ η := by linarith
      have hM_le_4s : M ≤ 4 * s := by linarith
      have hη_le_r : η ≤ μ_f / 2 * (s / (2 * L_g)) ^ 2 := by
        have hsqM : M ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ hM_pos.le hM_le_4s 2
        calc η ≤ μ_f * M ^ 2 / (128 * L_g ^ 2) := hη
          _ ≤ μ_f * (4 * s) ^ 2 / (128 * L_g ^ 2) := by gcongr
          _ = μ_f / 2 * (s / (2 * L_g)) ^ 2 := by field_simp [hL.ne']; ring
      have hsq_xz : ‖x - z‖ ^ 2 ≤ (s / (2 * L_g)) ^ 2 :=
        le_of_mul_le_mul_left (hxz_sq_le.trans hη_le_r) (half_pos hμ)
      rw [norm_sub_rev]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_xz
  have hsafe_ball : ∀ y ∈ approxSafetySet gHat L_g x, y ∈ feasibleSet g := fun y hy ↦
    mem_feasibleSet_of_mem_approxSafetySet hL hg_cont hg_lip hsand.1 hgHat_neg.le hy
  exact ⟨⟨hx_feas, hgHat_neg, by linarith⟩, ⟨hlow, hupp⟩, ⟨hge, hle⟩, hmem_half, hsafe_ball⟩

end ConstraintEstimateAndInduction

/-! ### Finite-horizon deterministic and probabilistic SCSA safety theorems -/

section SCSASafetyTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem scsa_deterministic_safety_aux {T : ℕ} {μ_f L_g lamStar fMin : ℝ}
    {f g : E → ℝ} {x₀ : E} {x : ℕ → E} {lam gHat eps eta : ℕ → ℝ}
    {innerQueries : ℕ → ℕ → E} {initQueries : ℕ → E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hx₀ : g x₀ < 0) (hlam1_pos : 0 < lam 1) (hlam1_init : (f x₀ - fMin) / (-g x₀) ≤ lam 1)
    (hfMin : ∀ τ, fMin ≤ f (initQueries τ))
    (hinit_desc : ∀ τ, lagrangian f g (initQueries τ) (lam 1) ≤ lagrangian f g x₀ (lam 1))
    (hlam1 : lamStar ≤ lam 1) (hup1 : g (x 1) ≤ gHat 1) (hgHat1 : gHat 1 < 0)
    (hL_eta1 : lagrangian f g (x 1) (lam 1) - lagrangian f g (primalOpt f g (lam 1)) (lam 1) ≤
      eta 1)
    (heta1 : eta 1 ≤ μ_f * (-gHat 1) ^ 2 / (32 * L_g ^ 2))
    (hlam_step : ∀ t ∈ Ico 1 T, lam (t + 1) = scsaDualStep μ_f L_g (lam t) (gHat t))
    (hinner : ∀ t ∈ Ico 1 T, gHat t < 0 →
      ∀ τ, innerQueries t τ ∈ approxSafetySet (gHat t) L_g (x t))
    (hx_step : ∀ t ∈ Ico 1 T, gHat t < 0 → x (t + 1) ∈ approxSafetySet (gHat t) L_g (x t))
    (hL_eta : ∀ t ∈ Ico 1 T, gHat t < 0 →
      lagrangian f g (x (t + 1)) (lam (t + 1)) -
        lagrangian f g (primalOpt f g (lam (t + 1))) (lam (t + 1)) ≤ eta (t + 1))
    (heta : ∀ t ∈ Ico 1 T, gHat t < 0 → eta (t + 1) ≤ μ_f * (-gHat t) ^ 2 / (128 * L_g ^ 2))
    (heps : ∀ t ∈ Ico 1 T, gHat t < 0 → eps (t + 1) ≤ -gHat t / 8)
    (hsand : ∀ t ∈ Ico 1 T,
      g (x (t + 1)) ≤ gHat (t + 1) ∧ gHat (t + 1) ≤ g (x (t + 1)) + eps (t + 1)) :
    (∀ t ∈ Icc 1 T, x t ∈ feasibleSet g ∧ gHat t < 0) ∧
      (∀ t ∈ Icc 1 T, lamStar ≤ lam t ∧ lam t ≤ lam 1) ∧
      (∀ t ∈ Ico 1 T, ∀ τ, innerQueries t τ ∈ feasibleSet g) ∧
      (∀ t ∈ Ico 1 T, primalOpt f g (lam (t + 1)) ∈ approxSafetySetHalf (gHat t) L_g (x t)) ∧
      (∀ t ∈ Icc 2 T, -g (primalOpt f g (lam t)) / 2 ≤ -gHat t ∧
        -gHat t ≤ 2 * (-g (primalOpt f g (lam t)))) ∧
      (∀ τ, initQueries τ ∈ feasibleSet g) := by
  let P : ℕ → Prop := fun t ↦
    x t ∈ feasibleSet g ∧ gHat t < 0 ∧ g (x t) ≤ gHat t ∧ lamStar ≤ lam t ∧ lam t ≤ lam 1 ∧
      (t < T → primalOpt f g (lam (t + 1)) ∈ approxSafetySetHalf (gHat t) L_g (x t) ∧
        lamStar ≤ lam (t + 1) ∧ lam (t + 1) ≤ lam t) ∧
      (2 ≤ t → -g (primalOpt f g (lam t)) / 2 ≤ -gHat t ∧
        -gHat t ≤ 2 * (-g (primalOpt f g (lam t))))
  have hP : ∀ k : ℕ, k + 1 ≤ T → P (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨mem_feasibleSet_iff.2 (hup1.trans hgHat1.le), hgHat1, hup1, hlam1, le_rfl, ?_, ?_⟩
      · intro h1T
        have ht1 : (1 : ℕ) ∈ Ico 1 T := ⟨le_rfl, h1T⟩
        obtain ⟨hge, hle, _, hhalf, _, _⟩ := norm_primalOpt_scsaDualStep_sub_le_of_eta_curr hμ hL
          hlamStar0 hlam1 hd_max hcompl hf_conv hf_cont hg_conv hg_cont hg_lip hup1 hgHat1.le
          hL_eta1 heta1
        rw [← hlam_step 1 ht1] at hge hle hhalf
        exact ⟨hhalf, hge, hle⟩
      · intro h2; omega
    | succ k ih =>
      intro hkT
      set t := k + 1
      have ht_le : t ≤ T := by omega
      have ht_Ico : t ∈ Ico 1 T := ⟨by omega, by omega⟩
      obtain ⟨_, hgHat_t, hup_t, _, hlam_t_le, hnext_t, _⟩ := ih ht_le
      obtain ⟨hxOpt_t, hlam_succ_ge, hlam_succ_le⟩ := hnext_t ht_Ico.2
      obtain ⟨⟨hx_succ, hgHat_succ, _⟩, hsand_succ, ⟨hge_next, hle_next⟩, hhalf_next, _⟩ :=
        scsa_inductive_safety_step hμ hL hlamStar0 hlam_succ_ge hd_max hcompl hf_conv hf_cont
          hg_conv hg_cont hg_lip hup_t hgHat_t hxOpt_t (hx_step t ht_Ico hgHat_t)
          (hL_eta t ht_Ico hgHat_t) (heta t ht_Ico hgHat_t) (heps t ht_Ico hgHat_t)
          (hsand t ht_Ico)
      refine ⟨hx_succ, hgHat_succ, (hsand t ht_Ico).1, hlam_succ_ge, hlam_succ_le.trans hlam_t_le,
        ?_, fun _ ↦ hsand_succ⟩
      intro ht1_lt
      have ht1_Ico : t + 1 ∈ Ico 1 T := ⟨by omega, ht1_lt⟩
      rw [← hlam_step (t + 1) ht1_Ico] at hge_next hle_next hhalf_next
      exact ⟨hhalf_next, hge_next, hle_next⟩
  have hP_Icc : ∀ t ∈ Icc 1 T, P t := fun t ht ↦ by
    have ht1 : 1 ≤ t := ht.1
    have ht2 : t ≤ T := ht.2
    have heq : t - 1 + 1 = t := Nat.sub_add_cancel ht1
    rw [← heq]
    exact hP (t - 1) (by omega)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht τ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun τ ↦ ?_⟩
  · obtain ⟨hx, hg, _, _, _, _, _⟩ := hP_Icc t ht
    exact ⟨hx, hg⟩
  · obtain ⟨_, _, _, hge, hle, _, _⟩ := hP_Icc t ht
    exact ⟨hge, hle⟩
  · obtain ⟨_, hg, hup, _, _, _, _⟩ := hP_Icc t ⟨ht.1, ht.2.le⟩
    exact mem_feasibleSet_of_mem_approxSafetySet hL hg_cont hg_lip hup hg.le (hinner t ht hg τ)
  · obtain ⟨_, _, _, _, _, hnext, _⟩ := hP_Icc t ⟨ht.1, ht.2.le⟩
    exact (hnext ht.2).1
  · have ht1 : 2 ≤ t := ht.1
    obtain ⟨_, _, _, _, _, _, hsand_t⟩ := hP_Icc t ⟨by omega, ht.2⟩
    exact hsand_t ht1
  · exact mem_feasibleSet_of_init_descent hx₀ hlam1_pos hlam1_init (hfMin τ) (hinit_desc τ)

/-- **Deterministic multi-step SCSA safety theorem**:
over any finite horizon `T`, if the initialization descent method starts at strictly feasible `x₀`
with `(f x₀ - fMin) / (-g x₀) ≤ lam 1` (`0 < lam 1`), the initial pair `(x 1, lam 1)` satisfies
`lamStar ≤ lam 1`, `g (x 1) ≤ gHat 1 < 0`, and primal accuracy
`eta 1 ≤ μ_f * (-gHat 1) ^ 2 / (32 * L_g ^ 2)`, and every step `1 ≤ t < T` applies the SCSA dual
update `scsaDualStep`, keeps inner queries and `x (t + 1)` inside
`approxSafetySet (gHat t) L_g (x t)`, solves the primal subproblem to accuracy
`eta (t + 1) ≤ μ_f * (-gHat t) ^ 2 / (128 * L_g ^ 2)`, and observes
`g (x (t + 1)) ≤ gHat (t + 1) ≤ g (x (t + 1)) + eps (t + 1)` with `eps (t + 1) ≤ -gHat t / 8`,
then all outer iterates, all inner queries, and all initialization queries remain primal feasible,
`lamStar ≤ lam t ≤ lam 1`, every next unconstrained primal optimum lies in
`approxSafetySetHalf (gHat t) L_g (x t)`, and the two-sided estimate sandwich holds for all
`2 ≤ t ≤ T`. -/
theorem scsa_deterministic_safety {T : ℕ} {μ_f L_g lamStar fMin : ℝ}
    {f g : E → ℝ} {x₀ : E} {x : ℕ → E} {lam gHat eps eta : ℕ → ℝ}
    {innerQueries : ℕ → ℕ → E} {initQueries : ℕ → E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hx₀ : g x₀ < 0) (hlam1_pos : 0 < lam 1) (hlam1_init : (f x₀ - fMin) / (-g x₀) ≤ lam 1)
    (hfMin : ∀ τ, fMin ≤ f (initQueries τ))
    (hinit_desc : ∀ τ, lagrangian f g (initQueries τ) (lam 1) ≤ lagrangian f g x₀ (lam 1))
    (hlam1 : lamStar ≤ lam 1) (hup1 : g (x 1) ≤ gHat 1) (hgHat1 : gHat 1 < 0)
    (hL_eta1 : lagrangian f g (x 1) (lam 1) - lagrangian f g (primalOpt f g (lam 1)) (lam 1) ≤
      eta 1)
    (heta1 : eta 1 ≤ μ_f * (-gHat 1) ^ 2 / (32 * L_g ^ 2))
    (hlam_step : ∀ t ∈ Ico 1 T, lam (t + 1) = scsaDualStep μ_f L_g (lam t) (gHat t))
    (hinner : ∀ t ∈ Ico 1 T, ∀ τ, innerQueries t τ ∈ approxSafetySet (gHat t) L_g (x t))
    (hx_step : ∀ t ∈ Ico 1 T, x (t + 1) ∈ approxSafetySet (gHat t) L_g (x t))
    (hL_eta : ∀ t ∈ Ico 1 T,
      lagrangian f g (x (t + 1)) (lam (t + 1)) -
        lagrangian f g (primalOpt f g (lam (t + 1))) (lam (t + 1)) ≤ eta (t + 1))
    (heta : ∀ t ∈ Ico 1 T, eta (t + 1) ≤ μ_f * (-gHat t) ^ 2 / (128 * L_g ^ 2))
    (heps : ∀ t ∈ Ico 1 T, eps (t + 1) ≤ -gHat t / 8)
    (hsand : ∀ t ∈ Ico 1 T,
      g (x (t + 1)) ≤ gHat (t + 1) ∧ gHat (t + 1) ≤ g (x (t + 1)) + eps (t + 1)) :
    (∀ t ∈ Icc 1 T, x t ∈ feasibleSet g ∧ gHat t < 0) ∧
      (∀ t ∈ Icc 1 T, lamStar ≤ lam t ∧ lam t ≤ lam 1) ∧
      (∀ t ∈ Ico 1 T, ∀ τ, innerQueries t τ ∈ feasibleSet g) ∧
      (∀ t ∈ Ico 1 T, primalOpt f g (lam (t + 1)) ∈ approxSafetySetHalf (gHat t) L_g (x t)) ∧
      (∀ t ∈ Icc 2 T, -g (primalOpt f g (lam t)) / 2 ≤ -gHat t ∧
        -gHat t ≤ 2 * (-g (primalOpt f g (lam t)))) ∧
      (∀ τ, initQueries τ ∈ feasibleSet g) :=
  scsa_deterministic_safety_aux hμ hL hlamStar0 hd_max hcompl hf_conv hf_cont hg_conv hg_cont
    hg_lip hx₀ hlam1_pos hlam1_init hfMin hinit_desc hlam1 hup1 hgHat1 hL_eta1 heta1 hlam_step
    (fun t ht _ ↦ hinner t ht) (fun t ht _ ↦ hx_step t ht) (fun t ht _ ↦ hL_eta t ht)
    (fun t ht _ ↦ heta t ht) (fun t ht _ ↦ heps t ht) hsand

/-- **Probabilistic SCSA safety theorem**:
combining `scsa_deterministic_safety` with the finite-horizon minibatch UCB concentration bound
`measureReal_exists_ucbEstimate_not_sandwich_le` on a probability space `(Ω, μ)`, if
`gHat t ω = ucbEstimate (G t) (n t) sigma T delta ω` with minibatch sizes
`8 * sigma ^ 2 / (eps t) ^ 2 * log (2 * T / delta) ≤ n t` for `1 ≤ t ≤ T` and independent
`sigma`-sub-Gaussian measurement noise `G t i ω - g (x t ω)`, then the failure event where any
safety, UCB sandwich, dual-feasibility, half-ball confinement, or two-sided estimate guarantee
fails has probability at most `delta`. -/
theorem scsa_prob_safety {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} (hT : 0 < T)
    {μ_f L_g lamStar fMin sigma delta : ℝ} {f g : E → ℝ} {x₀ : E}
    {x : ℕ → Ω → E} {lam gHat eta : ℕ → Ω → ℝ} {eps : ℕ → ℝ} {n : ℕ → ℕ}
    {G : ℕ → ℕ → Ω → ℝ} {innerQueries : ℕ → ℕ → Ω → E} {initQueries : ℕ → Ω → E}
    (hμ : 0 < μ_f) (hL : 0 < L_g) (hlamStar0 : 0 ≤ lamStar)
    (hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar)
    (hcompl : lamStar * g (primalOpt f g lamStar) = 0)
    (hf_conv : StrongConvexOn univ μ_f f) (hf_cont : Continuous f)
    (hg_conv : ConvexOn ℝ univ g) (hg_cont : Continuous g)
    (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hgHat_eq : ∀ t ∈ Icc 1 T, ∀ ω, gHat t ω = ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω)
    (hn : ∀ t ∈ Icc 1 T, 0 < n t) (hsigma : 0 < sigma)
    (heps_pos : ∀ t ∈ Icc 1 T, 0 < eps t) (hdelta : 0 < delta) (hdelta_le : delta ≤ 2 * (T : ℝ))
    (hn_large : ∀ t ∈ Icc 1 T,
      8 * sigma ^ 2 / (eps t) ^ 2 * Real.log (2 * (T : ℝ) / delta) ≤ (n t : ℝ))
    (h_indep : ∀ t ∈ Icc 1 T,
      iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - g (x t ω)) μ)
    (h_sub : ∀ t ∈ Icc 1 T, ∀ i : Fin (n t),
      HasSubgaussianMGF (fun ω ↦ G t i.1 ω - g (x t ω)) ⟨sigma ^ 2, sq_nonneg sigma⟩ μ)
    (hx₀ : g x₀ < 0) (hlam1_pos : ∀ ω, 0 < lam 1 ω)
    (hlam1_init : ∀ ω, (f x₀ - fMin) / (-g x₀) ≤ lam 1 ω)
    (hfMin : ∀ ω τ, fMin ≤ f (initQueries τ ω))
    (hinit_desc : ∀ ω τ,
      lagrangian f g (initQueries τ ω) (lam 1 ω) ≤ lagrangian f g x₀ (lam 1 ω))
    (hlam1 : ∀ ω, lamStar ≤ lam 1 ω) (hg1_eps : ∀ ω, g (x 1 ω) + eps 1 < 0)
    (hL_eta1 : ∀ ω,
      lagrangian f g (x 1 ω) (lam 1 ω) - lagrangian f g (primalOpt f g (lam 1 ω)) (lam 1 ω) ≤
        eta 1 ω)
    (heta1 : ∀ ω, gHat 1 ω < 0 → eta 1 ω ≤ μ_f * (-gHat 1 ω) ^ 2 / (32 * L_g ^ 2))
    (hlam_step : ∀ ω, ∀ t ∈ Ico 1 T, lam (t + 1) ω = scsaDualStep μ_f L_g (lam t ω) (gHat t ω))
    (hinner : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      ∀ τ, innerQueries t τ ω ∈ approxSafetySet (gHat t ω) L_g (x t ω))
    (hx_step : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      x (t + 1) ω ∈ approxSafetySet (gHat t ω) L_g (x t ω))
    (hL_eta : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      lagrangian f g (x (t + 1) ω) (lam (t + 1) ω) -
        lagrangian f g (primalOpt f g (lam (t + 1) ω)) (lam (t + 1) ω) ≤ eta (t + 1) ω)
    (heta : ∀ ω, ∀ t ∈ Ico 1 T, gHat t ω < 0 →
      eta (t + 1) ω ≤ μ_f * (-gHat t ω) ^ 2 / (128 * L_g ^ 2))
    (heps : ∀ ω, (∀ s ∈ Icc 1 T, g (x s ω) ≤ gHat s ω ∧ gHat s ω ≤ g (x s ω) + eps s) →
      ∀ t ∈ Ico 1 T, eps (t + 1) ≤ -gHat t ω / 8) :
    μ.real {ω : Ω | ¬ (
      (∀ t ∈ Icc 1 T, x t ω ∈ feasibleSet g ∧ gHat t ω < 0 ∧
        g (x t ω) ≤ gHat t ω ∧ gHat t ω ≤ g (x t ω) + eps t) ∧
      (∀ t ∈ Icc 1 T, lamStar ≤ lam t ω ∧ lam t ω ≤ lam 1 ω) ∧
      (∀ t ∈ Ico 1 T, ∀ τ, innerQueries t τ ω ∈ feasibleSet g) ∧
      (∀ t ∈ Ico 1 T, primalOpt f g (lam (t + 1) ω) ∈
        approxSafetySetHalf (gHat t ω) L_g (x t ω)) ∧
      (∀ t ∈ Icc 2 T, -g (primalOpt f g (lam t ω)) / 2 ≤ -gHat t ω ∧
        -gHat t ω ≤ 2 * (-g (primalOpt f g (lam t ω)))) ∧
      (∀ τ, initQueries τ ω ∈ feasibleSet g))} ≤ delta := by
  have : IsProbabilityMeasure μ := (h_indep 1 ⟨le_rfl, hT⟩).isProbabilityMeasure
  let G' : Fin T → ℕ → Ω → ℝ := fun t i ω ↦ G (t.1 + 1) i ω - g (x (t.1 + 1) ω)
  let mean' : Fin T → ℝ := fun _ ↦ 0
  let eps' : Fin T → ℝ := fun t ↦ eps (t.1 + 1)
  let n' : Fin T → ℕ := fun t ↦ n (t.1 + 1)
  have hmem : ∀ t : Fin T, t.1 + 1 ∈ Icc 1 T := fun t ↦ ⟨by omega, by omega⟩
  have hucb := measureReal_exists_ucbEstimate_not_sandwich_le hT (G := G') (mean := mean')
    (eps := eps') (n := n') (sigma := sigma) (delta := delta)
    (fun t ↦ hn (t.1 + 1) (hmem t)) hsigma (fun t ↦ heps_pos (t.1 + 1) (hmem t)) hdelta hdelta_le
    (fun t ↦ hn_large (t.1 + 1) (hmem t))
    (fun t ↦ by simpa [G', mean'] using h_indep (t.1 + 1) (hmem t))
    (fun t i ↦ by simpa [G', mean'] using h_sub (t.1 + 1) (hmem t) i)
  have hshift : ∀ (t : Fin T) (ω : Ω),
      ucbEstimate (G (t.1 + 1)) (n (t.1 + 1)) sigma (T : ℝ) delta ω =
        g (x (t.1 + 1) ω) + ucbEstimate (G' t) (n' t) sigma (T : ℝ) delta ω := fun t ω ↦ by
    rw [ucbEstimate_apply, ucbEstimate_apply, ucbMean_apply, ucbMean_apply]
    dsimp only [n']
    have hn_ne : ((n (t.1 + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hn (t.1 + 1) (hmem t)).ne'
    have hsum : ∑ i ∈ Finset.range (n (t.1 + 1)), G' t i ω =
        (∑ i ∈ Finset.range (n (t.1 + 1)), G (t.1 + 1) i ω) -
          (n (t.1 + 1) : ℝ) * g (x (t.1 + 1) ω) := by
      simp [G', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hdiv : ((∑ i ∈ Finset.range (n (t.1 + 1)), G (t.1 + 1) i ω) -
          (n (t.1 + 1) : ℝ) * g (x (t.1 + 1) ω)) / (n (t.1 + 1) : ℝ) =
        (∑ i ∈ Finset.range (n (t.1 + 1)), G (t.1 + 1) i ω) / (n (t.1 + 1) : ℝ) -
          g (x (t.1 + 1) ω) := by
      field_simp [hn_ne]
    rw [hdiv]
    ring
  have hsub_set :
      {ω : Ω | ¬ (
        (∀ t ∈ Icc 1 T, x t ω ∈ feasibleSet g ∧ gHat t ω < 0 ∧
          g (x t ω) ≤ gHat t ω ∧ gHat t ω ≤ g (x t ω) + eps t) ∧
        (∀ t ∈ Icc 1 T, lamStar ≤ lam t ω ∧ lam t ω ≤ lam 1 ω) ∧
        (∀ t ∈ Ico 1 T, ∀ τ, innerQueries t τ ω ∈ feasibleSet g) ∧
        (∀ t ∈ Ico 1 T, primalOpt f g (lam (t + 1) ω) ∈
          approxSafetySetHalf (gHat t ω) L_g (x t ω)) ∧
        (∀ t ∈ Icc 2 T, -g (primalOpt f g (lam t ω)) / 2 ≤ -gHat t ω ∧
          -gHat t ω ≤ 2 * (-g (primalOpt f g (lam t ω)))) ∧
        (∀ τ, initQueries τ ω ∈ feasibleSet g))} ⊆
      {ω : Ω | ¬ ∀ t : Fin T, mean' t ≤ ucbEstimate (G' t) (n' t) sigma (T : ℝ) delta ω ∧
        ucbEstimate (G' t) (n' t) sigma (T : ℝ) delta ω ≤ mean' t + eps' t} := by
    intro ω hbad hgood_fin
    have hgood : ∀ t ∈ Icc 1 T, g (x t ω) ≤ gHat t ω ∧ gHat t ω ≤ g (x t ω) + eps t := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1
      have ht2 : t ≤ T := ht.2
      let tf : Fin T := ⟨t - 1, by omega⟩
      have hteq : tf.1 + 1 = t := Nat.sub_add_cancel ht1
      have hfg := hgood_fin tf
      have hsh := hshift tf ω
      rw [hteq] at hsh
      rw [hgHat_eq t ht ω, hsh]
      dsimp only [mean', eps'] at hfg
      rw [hteq] at hfg
      exact ⟨by linarith [hfg.1], by linarith [hfg.2]⟩
    have h1_mem : (1 : ℕ) ∈ Icc 1 T := ⟨le_rfl, hT⟩
    obtain ⟨hup1, hle1⟩ := hgood 1 h1_mem
    have hgHat1 : gHat 1 ω < 0 := hle1.trans_lt (hg1_eps ω)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := scsa_deterministic_safety_aux (T := T)
      (x := fun t ↦ x t ω) (lam := fun t ↦ lam t ω) (gHat := fun t ↦ gHat t ω)
      (eps := eps) (eta := fun t ↦ eta t ω)
      (innerQueries := fun t τ ↦ innerQueries t τ ω) (initQueries := fun τ ↦ initQueries τ ω)
      hμ hL hlamStar0 hd_max hcompl hf_conv hf_cont hg_conv hg_cont hg_lip hx₀ (hlam1_pos ω)
      (hlam1_init ω) (hfMin ω) (hinit_desc ω) (hlam1 ω) hup1 hgHat1 (hL_eta1 ω) (heta1 ω hgHat1)
      (hlam_step ω) (hinner ω) (hx_step ω) (hL_eta ω) (heta ω)
      (fun t ht _ ↦ heps ω hgood t ht)
      (fun t ht ↦ hgood (t + 1) ⟨by have := ht.1; omega, by have := ht.2; omega⟩)
    refine hbad ⟨fun t ht ↦ ?_, h2, h3, h4, h5, h6⟩
    exact ⟨(h1 t ht).1, (h1 t ht).2, (hgood t ht).1, (hgood t ht).2⟩
  exact (measureReal_mono hsub_set).trans hucb

end SCSASafetyTheorems

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for
`norm_primalOpt_next_sub_le_of_eta_curr`, `norm_primalOpt_scsaDualStep_sub_le_of_eta_curr`, and
`scsa_inductive_safety_step` on the strongly convex quadratic benchmark
`f(x) = ‖x - (0, 5)‖^2`, `g(x) = x₀^2 + (2 x₁ - 1)^2 - 4`, with exact dual optimum
`lamStar = 7 / 8`, current multiplier `lam = 2`, perturbed iterate `x = (0, 129 / 128)`, and
noisy upper confidence estimate `gHat = -11 / 4`. -/
theorem scsa_safety_planar_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x - WithLp.toLp 2 ![0, (5 : ℝ)]‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (2 * x 1 - 1) ^ 2 - 4
    let xPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 7 / 8]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 129 / 128]
    let lamStar : ℝ := 7 / 8
    let lam : ℝ := 2
    let gHatPrev : ℝ := -3
    let gHat : ℝ := -11 / 4
    let lamNext : ℝ := scsaDualStep 2 8 lam gHat
    IsMaxOn (dualFun f g) (Ici 0) lamStar ∧
      lamStar * g (primalOpt f g lamStar) = 0 ∧
      x ∈ approxSafetySet gHatPrev 8 xPrev ∧
      x ∈ feasibleSet g ∧ gHat < 0 ∧ (1 / 4 : ℝ) * (-gHatPrev) ≤ -gHat ∧
      lamStar ≤ lamNext ∧ lamNext ≤ lam ∧
      ‖primalOpt f g lamNext - x‖ ≤ -gHat / (2 * 8) ∧
      primalOpt f g lamNext ∈ approxSafetySetHalf gHat 8 x ∧
      IsMinOn (fun z ↦ lagrangian f g z lamNext) (approxSafetySet gHat 8 x)
        (primalOpt f g lamNext) ∧
      (∀ y ∈ approxSafetySet gHat 8 x, y ∈ feasibleSet g) := by
  intro f g xPrev x lamStar lam gHatPrev gHat lamNext
  obtain ⟨_, hf_sc, hf_sm, hg_conv, hg_sm, _⟩ := dual_properties_planar_witness
  obtain ⟨hg_lip, _, _⟩ := safety_set_planar_witness
  have hf_cont : Continuous f := hf_sm.continuous
  have hg_cont : Continuous g := hg_sm.continuous
  have hμ : (0 : ℝ) < 2 := by norm_num
  have hL : (0 : ℝ) < 8 := by norm_num
  have hlamStar0 : (0 : ℝ) ≤ lamStar := by norm_num [lamStar]
  have hlam : lamStar ≤ lam := by norm_num [lamStar, lam]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 3 / 2]
  have hL_star_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      lagrangian f g z lamStar =
        (15 / 8 : ℝ) * (z 0) ^ 2 + (9 / 2) * (z 1 - 3 / 2) ^ 2 + 49 / 4 := fun z ↦ by
    rw [lagrangian_apply]
    dsimp only [f, g, lamStar]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
    ring
  have hmin_star : IsMinOn (fun z ↦ lagrangian f g z lamStar) univ xStar := fun z _ ↦ by
    change lagrangian f g xStar lamStar ≤ lagrangian f g z lamStar
    rw [hL_star_eq z, hL_star_eq xStar]
    rw [show xStar 0 = 0 from rfl, show xStar 1 = 3 / 2 from rfl]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 3 / 2)]
  have hopt_star : primalOpt f g lamStar = xStar :=
    primalOpt_eq_of_isMinOn hμ (scsa_lagrangian_strongConvex hlamStar0 hf_sc hg_conv)
      (hf_cont.add (continuous_const.mul hg_cont)) hmin_star
  have hgxStar : g xStar = 0 := by
    simp only [g, show xStar 0 = 0 from rfl, show xStar 1 = 3 / 2 from rfl]; norm_num
  have hcompl : lamStar * g (primalOpt f g lamStar) = 0 := by rw [hopt_star, hgxStar, mul_zero]
  have hd_max : IsMaxOn (dualFun f g) (Ici 0) lamStar := fun mu hmu ↦ by
    have hmin_mu := isMinOn_primalOpt hμ (scsa_lagrangian_strongConvex hmu hf_sc hg_conv)
      (hf_cont.add (continuous_const.mul hg_cont))
    have hbdd : BddBelow (range fun z : EuclideanSpace ℝ (Fin 2) ↦ lagrangian f g z mu) :=
      ⟨lagrangian f g (primalOpt f g mu) mu, by rintro _ ⟨z, rfl⟩; exact hmin_mu (mem_univ z)⟩
    have hle := dualFun_le hbdd xStar
    change dualFun f g mu ≤ dualFun f g lamStar
    rw [dualFun_eq_of_isMinOn hmin_star]
    simp only [lagrangian_apply, hgxStar, mul_zero, add_zero] at hle ⊢
    exact hle
  let xOpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hL_lam_eq : ∀ z : EuclideanSpace ℝ (Fin 2),
      lagrangian f g z lam = 3 * (z 0) ^ 2 + 9 * (z 1 - 1) ^ 2 + 10 := fun z ↦ by
    rw [lagrangian_apply]
    dsimp only [f, g, lam]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
    ring
  have hmin_lam : IsMinOn (fun z ↦ lagrangian f g z lam) univ xOpt := fun z _ ↦ by
    change lagrangian f g xOpt lam ≤ lagrangian f g z lam
    rw [hL_lam_eq z, hL_lam_eq xOpt]
    rw [show xOpt 0 = 0 from rfl, show xOpt 1 = 1 from rfl]
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1 - 1)]
  have hopt_lam : primalOpt f g lam = xOpt :=
    primalOpt_eq_of_isMinOn hμ (scsa_lagrangian_strongConvex (by norm_num [lam]) hf_sc hg_conv)
      (hf_cont.add (continuous_const.mul hg_cont)) hmin_lam
  have hupPrev : g xPrev ≤ gHatPrev := by
    simp only [g, gHatPrev, show xPrev 0 = 0 from rfl, show xPrev 1 = 7 / 8 from rfl]; norm_num
  have hgHatPrev : gHatPrev < 0 := by norm_num [gHatPrev]
  have hxOptPrev : primalOpt f g lam ∈ approxSafetySetHalf gHatPrev 8 xPrev := by
    rw [hopt_lam, mem_approxSafetySetHalf_iff_norm,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num [gHatPrev]), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [xOpt, xPrev, gHatPrev]; norm_num
  have hxPrev : x ∈ approxSafetySet gHatPrev 8 xPrev := by
    rw [mem_approxSafetySet_iff_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num [gHatPrev]),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x, xPrev, gHatPrev]; norm_num
  have hL_eta : lagrangian f g x lam - lagrangian f g (primalOpt f g lam) lam ≤ 9 / 16384 := by
    rw [hopt_lam, hL_lam_eq x, hL_lam_eq xOpt, show x 0 = 0 from rfl,
      show x 1 = 129 / 128 from rfl, show xOpt 0 = 0 from rfl, show xOpt 1 = 1 from rfl]
    norm_num
  have hsand : g x ≤ gHat ∧ gHat ≤ g x + 3 / 8 := by
    simp only [g, gHat, show x 0 = 0 from rfl, show x 1 = 129 / 128 from rfl]
    constructor <;> norm_num
  obtain ⟨⟨hx_feas, hgHat_neg, h516⟩, _, ⟨hge, hle⟩, hhalf, hsafe⟩ :=
    scsa_inductive_safety_step hμ hL hlamStar0 hlam hd_max hcompl hf_sc hf_cont hg_conv hg_cont
      hg_lip hupPrev hgHatPrev hxOptPrev hxPrev hL_eta (by norm_num [gHatPrev])
      (by norm_num [gHatPrev]) hsand
  obtain ⟨_, _, hnorm, _, _, hmin_ball⟩ :=
    norm_primalOpt_scsaDualStep_sub_le_of_eta_curr hμ hL hlamStar0 hlam hd_max hcompl hf_sc
      hf_cont hg_conv hg_cont hg_lip hsand.1 hgHat_neg.le hL_eta (by norm_num [gHat])
  exact ⟨hd_max, hcompl, hxPrev, hx_feas, hgHat_neg, h516, hge, hle, hnorm, hhalf,
    hmin_ball, hsafe⟩

end Witness

end Papers.arxiv_2505_09349

end
