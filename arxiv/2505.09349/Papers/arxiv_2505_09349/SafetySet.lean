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
public import TauCeti.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Safety Sets, Connectedness-Based Feasibility, and Sub-Gaussian UCB Concentration

Deterministic safety balls around strictly feasible points under constraint Lipschitz continuity
restricted only to the feasible set `feasibleSet g` (`HasLipschitzOn L_g g (feasibleSet g)`),
together with the sub-Gaussian second-moment bound and finite-horizon upper-confidence-bound (UCB)
concentration guarantees needed for noisy zeroth-order constraint estimation in SCSA:

1. **Safety regions (`safetySet`, `approxSafetySet`, `approxSafetySetHalf`)**:
   closed Euclidean balls `closedBall x (-g x / (2 * L_g))`, `closedBall x (-gHat / L_g)`, and
   `closedBall x (-gHat / (2 * L_g))`, with convexity, center-membership, and connectedness/IVT
   proofs showing that every ball of radius `-g x₀ / L_g` lies inside `feasibleSet g` when `g` is
   continuous and `L_g`-Lipschitz on `feasibleSet g` alone.
2. **Sub-Gaussian variance & minibatch UCB (`ucbMean`, `ucbEstimate`)**:
   sharp second-moment inequality `∫ ω, X ω ^ 2 ∂μ ≤ c` from `HasSubgaussianMGF X c μ`, Hoeffding
   concentration for `ucbMean`, and the corrected `8 * σ^2 / ε^2 * log (2 * T / δ)` finite-horizon
   simultaneous UCB bound across `t : Fin T`.

## Main declarations

* `Papers.arxiv_2505_09349.safetySet`, `Papers.arxiv_2505_09349.approxSafetySet`,
  `Papers.arxiv_2505_09349.approxSafetySetHalf`: exact and approximate safety balls with
  `_def`, `mem_*_iff`, `mem_*_iff_norm`, convexity, and center-membership lemmas.
* `Papers.arxiv_2505_09349.mem_feasibleSet_of_mem_closedBall_hasLipschitzOn`,
  `Papers.arxiv_2505_09349.g_le_half_of_mem_safetySet`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_mem_approxSafetySet`,
  `Papers.arxiv_2505_09349.g_le_half_of_mem_approxSafetySetHalf`: safety guarantees assuming
  only `Continuous g` and `HasLipschitzOn L_g g (feasibleSet g)`.
* `Papers.arxiv_2505_09349.integral_sq_le_of_hasSubgaussianMGF`: sharp second-moment bound
  `∫ ω, X ω ^ 2 ∂μ ≤ c`.
* `Papers.arxiv_2505_09349.ucbMean`, `Papers.arxiv_2505_09349.ucbEstimate`,
  `Papers.arxiv_2505_09349.measureReal_abs_ucbMean_sub_ge_le`,
  `Papers.arxiv_2505_09349.measureReal_ucbEstimate_not_sandwich_le`,
  `Papers.arxiv_2505_09349.measureReal_exists_ucbEstimate_not_sandwich_le`: minibatch
  empirical average, UCB estimator, and corrected finite-horizon simultaneous sandwich bound.

## Source correspondence

From `Ilnura Usmanova and Kfir Yehuda Levy, Safe Primal-Dual Optimization with a Single Smooth`
`Constraint, arXiv:2505.09349v1`:

* Section 2 (Feedback, `main.tex:601`):
  `Papers.arxiv_2505_09349.integral_sq_le_of_hasSubgaussianMGF`.
* Section 3 (Preliminaries — Safety set, Lemma 7 at `main.tex:767-778`):
  `Papers.arxiv_2505_09349.safetySet`, `Papers.arxiv_2505_09349.approxSafetySet`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_mem_closedBall_hasLipschitzOn`,
  `Papers.arxiv_2505_09349.g_le_half_of_mem_safetySet`,
  `Papers.arxiv_2505_09349.mem_feasibleSet_of_mem_approxSafetySet`.
* Algorithm 1 (Step 1) and concentration bound:
  `Papers.arxiv_2505_09349.ucbMean`, `Papers.arxiv_2505_09349.ucbEstimate`,
  `Papers.arxiv_2505_09349.measureReal_ucbEstimate_not_sandwich_le`,
  `Papers.arxiv_2505_09349.measureReal_exists_ucbEstimate_not_sandwich_le`.

## Formalization Notes

See `Papers/arxiv_2505_09349/Errata.lean` regarding the minibatch factor `2` and `2 * T / δ`
union-bound correction in `ucbEstimate` and `measureReal_ucbEstimate_not_sandwich_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2505_09349

/-! ### Deterministic and approximate safety sets -/

section SafetySetDefs

variable {E : Type*}

/-- Exact safety ball `S(x) = closedBall x (-g x / (2 * L_g))` around a strictly feasible
point `x`. -/
@[expose]
def safetySet [PseudoMetricSpace E] (g : E → ℝ) (L_g : ℝ) (x : E) : Set E :=
  closedBall x (-g x / (2 * L_g))

/-- Definitional formula for `Papers.arxiv_2505_09349.safetySet`. -/
theorem safetySet_def [PseudoMetricSpace E] (g : E → ℝ) (L_g : ℝ) (x : E) :
    safetySet g L_g x = closedBall x (-g x / (2 * L_g)) := rfl

/-- Distance characterization for membership in `Papers.arxiv_2505_09349.safetySet`. -/
@[simp, grind =]
theorem mem_safetySet_iff [PseudoMetricSpace E] {g : E → ℝ} {L_g : ℝ} {x y : E} :
    y ∈ safetySet g L_g x ↔ dist y x ≤ -g x / (2 * L_g) := Iff.rfl

/-- Norm characterization for membership in `Papers.arxiv_2505_09349.safetySet`. -/
theorem mem_safetySet_iff_norm [SeminormedAddCommGroup E] {g : E → ℝ} {L_g : ℝ} {x y : E} :
    y ∈ safetySet g L_g x ↔ ‖y - x‖ ≤ -g x / (2 * L_g) :=
  mem_closedBall_iff_norm

/-- Approximate full-radius safety ball `closedBall x (-gHat / L_g)` constructed from an
upper confidence bound `gHat` on `g x`. -/
@[expose]
def approxSafetySet [PseudoMetricSpace E] (gHat L_g : ℝ) (x : E) : Set E :=
  closedBall x (-gHat / L_g)

/-- Definitional formula for `Papers.arxiv_2505_09349.approxSafetySet`. -/
theorem approxSafetySet_def [PseudoMetricSpace E] (gHat L_g : ℝ) (x : E) :
    approxSafetySet gHat L_g x = closedBall x (-gHat / L_g) := rfl

/-- Distance characterization for membership in `Papers.arxiv_2505_09349.approxSafetySet`. -/
@[simp, grind =]
theorem mem_approxSafetySet_iff [PseudoMetricSpace E] {gHat L_g : ℝ} {x y : E} :
    y ∈ approxSafetySet gHat L_g x ↔ dist y x ≤ -gHat / L_g := Iff.rfl

/-- Norm characterization for membership in `Papers.arxiv_2505_09349.approxSafetySet`. -/
theorem mem_approxSafetySet_iff_norm [SeminormedAddCommGroup E] {gHat L_g : ℝ} {x y : E} :
    y ∈ approxSafetySet gHat L_g x ↔ ‖y - x‖ ≤ -gHat / L_g :=
  mem_closedBall_iff_norm

/-- Half-radius approximate safety ball `closedBall x (-gHat / (2 * L_g))`. -/
@[expose]
def approxSafetySetHalf [PseudoMetricSpace E] (gHat L_g : ℝ) (x : E) : Set E :=
  closedBall x (-gHat / (2 * L_g))

/-- Definitional formula for `Papers.arxiv_2505_09349.approxSafetySetHalf`. -/
theorem approxSafetySetHalf_def [PseudoMetricSpace E] (gHat L_g : ℝ) (x : E) :
    approxSafetySetHalf gHat L_g x = closedBall x (-gHat / (2 * L_g)) := rfl

/-- Distance characterization for membership in `approxSafetySetHalf`. -/
@[simp, grind =]
theorem mem_approxSafetySetHalf_iff [PseudoMetricSpace E] {gHat L_g : ℝ} {x y : E} :
    y ∈ approxSafetySetHalf gHat L_g x ↔ dist y x ≤ -gHat / (2 * L_g) := Iff.rfl

/-- Norm characterization for membership in `approxSafetySetHalf`. -/
theorem mem_approxSafetySetHalf_iff_norm [SeminormedAddCommGroup E] {gHat L_g : ℝ} {x y : E} :
    y ∈ approxSafetySetHalf gHat L_g x ↔ ‖y - x‖ ≤ -gHat / (2 * L_g) :=
  mem_closedBall_iff_norm

/-- The center `x` lies in `safetySet g L_g x` whenever `0 < L_g` and `g x ≤ 0`. -/
theorem center_mem_safetySet [PseudoMetricSpace E] {g : E → ℝ} {L_g : ℝ} {x : E}
    (hL : 0 < L_g) (hx : g x ≤ 0) : x ∈ safetySet g L_g x := by
  rw [mem_safetySet_iff, dist_self]
  exact div_nonneg (neg_nonneg.2 hx) (by positivity)

/-- The center `x` lies in `approxSafetySet gHat L_g x` whenever `0 < L_g` and `gHat ≤ 0`. -/
theorem center_mem_approxSafetySet [PseudoMetricSpace E] {gHat L_g : ℝ} {x : E}
    (hL : 0 < L_g) (hg : gHat ≤ 0) : x ∈ approxSafetySet gHat L_g x := by
  rw [mem_approxSafetySet_iff, dist_self]
  exact div_nonneg (neg_nonneg.2 hg) hL.le

/-- The center `x` lies in `approxSafetySetHalf gHat L_g x` whenever `0 < L_g` and `gHat ≤ 0`. -/
theorem center_mem_approxSafetySetHalf [PseudoMetricSpace E] {gHat L_g : ℝ} {x : E}
    (hL : 0 < L_g) (hg : gHat ≤ 0) : x ∈ approxSafetySetHalf gHat L_g x := by
  rw [mem_approxSafetySetHalf_iff, dist_self]
  exact div_nonneg (neg_nonneg.2 hg) (by positivity)

/-- Convexity of `safetySet g L_g x` in any real seminormed space. -/
theorem convex_safetySet [SeminormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) (L_g : ℝ)
    (x : E) : Convex ℝ (safetySet g L_g x) :=
  convex_closedBall x _

/-- Convexity of `approxSafetySet gHat L_g x` in any real seminormed space. -/
theorem convex_approxSafetySet [SeminormedAddCommGroup E] [NormedSpace ℝ E] (gHat L_g : ℝ)
    (x : E) : Convex ℝ (approxSafetySet gHat L_g x) :=
  convex_closedBall x _

/-- Convexity of `approxSafetySetHalf gHat L_g x` in any real seminormed space. -/
theorem convex_approxSafetySetHalf [SeminormedAddCommGroup E] [NormedSpace ℝ E] (gHat L_g : ℝ)
    (x : E) : Convex ℝ (approxSafetySetHalf gHat L_g x) :=
  convex_closedBall x _

end SafetySetDefs

section SafetyGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Connectedness safety ball theorem**: if `g` is continuous and `L_g`-Lipschitz on
`feasibleSet g` (`0 < L_g`), and `g x₀ ≤ 0`, then the entire closed ball
`closedBall x₀ (-g x₀ / L_g)` lies inside `feasibleSet g`. -/
theorem mem_feasibleSet_of_mem_closedBall_hasLipschitzOn {L_g : ℝ} {g : E → ℝ} {x₀ y : E}
    (hL : 0 < L_g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hx₀ : g x₀ ≤ 0) (hy : y ∈ closedBall x₀ (-g x₀ / L_g)) :
    y ∈ feasibleSet g := by
  rw [mem_closedBall_iff_norm] at hy
  rcases hx₀.eq_or_lt with hg0 | hg_lt
  · have hnorm0 : ‖y - x₀‖ ≤ 0 := by simpa [hg0] using hy
    have heq : y = x₀ := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _)))
    simp [heq, hg0]
  · by_contra hy_not
    rw [mem_feasibleSet_iff, not_le] at hy_not
    let γ : ℝ → E := fun t ↦ (1 - t) • x₀ + t • y
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let S : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ g (γ t)}
    have h1_mem : (1 : ℝ) ∈ S := ⟨right_mem_Icc.2 zero_le_one, by simpa [γ] using hy_not.le⟩
    have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hS_cl : IsClosed S :=
      isClosed_Icc.inter ((isClosed_Ici (a := (0 : ℝ))).preimage (hg_cont.comp hγ_cont))
    let tStar : ℝ := sInf S
    have htStar_mem : tStar ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have htStar_ne0 : tStar ≠ 0 := by
      intro h0
      have hge := htStar_mem.2
      rw [h0] at hge
      simp only [γ, sub_zero, one_smul, zero_smul, add_zero] at hge
      linarith
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1.1 (Ne.symm htStar_ne0)
    have htStar_le : g (γ tStar) ≤ 0 := by
      let seq : ℕ → ℝ := fun n ↦ tStar * (1 - 1 / ((n : ℝ) + 2))
      have hseq_lt : ∀ n : ℕ, seq n < tStar := fun n ↦ by
        have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 :=
          sub_lt_self 1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))
        dsimp only [seq]
        nlinarith
      have hseq_nonneg : ∀ n : ℕ, 0 ≤ seq n := fun n ↦ by
        have hge0 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have hle1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          linarith
        dsimp only [seq]
        exact mul_nonneg htStar_pos.le hge0
      have hseq_not_mem : ∀ n : ℕ, seq n ∉ S := fun n hmem ↦
        (hseq_lt n).not_ge (csInf_le hS_bdd hmem)
      have hseq_neg : ∀ n : ℕ, g (γ (seq n)) ≤ 0 := fun n ↦ by
        have hIcc : seq n ∈ Icc (0 : ℝ) 1 :=
          ⟨hseq_nonneg n, (hseq_lt n).le.trans htStar_mem.1.2⟩
        by_contra hgt
        exact hseq_not_mem n ⟨hIcc, (not_le.1 hgt).le⟩
      have hdiv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h1.congr fun n ↦ ?_
        push_cast
        ring
      have hseq_tend : Tendsto seq atTop (𝓝 tStar) := by
        have h1 : Tendsto (fun n : ℕ ↦ tStar * (1 - 1 / ((n : ℝ) + 2))) atTop
            (𝓝 (tStar * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv_tend)
        simpa [seq] using h1
      exact le_of_tendsto ((hg_cont.comp hγ_cont).continuousAt.tendsto.comp hseq_tend)
        (Eventually.of_forall hseq_neg)
    have htStar_eq0 : g (γ tStar) = 0 := le_antisymm htStar_le htStar_mem.2
    have htStar_ne1 : tStar ≠ 1 := by
      intro h1
      rw [h1] at htStar_eq0
      simp only [γ, sub_self, zero_smul, one_smul, zero_add] at htStar_eq0
      linarith
    have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_mem.1.2 htStar_ne1
    have hγ_feas : γ tStar ∈ feasibleSet g := mem_feasibleSet_iff.2 htStar_le
    have hx₀_feas : x₀ ∈ feasibleSet g := mem_feasibleSet_iff.2 hx₀
    have hlip := hg_lip.2 (γ tStar) hγ_feas x₀ hx₀_feas
    have hdiff : γ tStar - x₀ = tStar • (y - x₀) := by
      dsimp only [γ]
      module
    rw [htStar_eq0, zero_sub, abs_neg, abs_of_neg hg_lt, hdiff, norm_smul,
      Real.norm_of_nonneg htStar_pos.le] at hlip
    have hLy : L_g * ‖y - x₀‖ ≤ -g x₀ := (le_div_iff₀' hL).1 hy
    have hmul : L_g * (tStar * ‖y - x₀‖) ≤ tStar * (-g x₀) := by
      calc L_g * (tStar * ‖y - x₀‖) = tStar * (L_g * ‖y - x₀‖) := by ring
        _ ≤ tStar * (-g x₀) := mul_le_mul_of_nonneg_left hLy htStar_pos.le
    have hlt_neg : tStar * (-g x₀) < -g x₀ := by nlinarith
    linarith

/-- **Strict feasibility of the safety ball**: if `Continuous g` and
`HasLipschitzOn L_g g (feasibleSet g)` with `0 < L_g`, every point `y` in the safety ball
`safetySet g L_g x₀` around a strictly feasible point `x₀` (`g x₀ < 0`) satisfies
`g y ≤ g x₀ / 2 < 0` and `y ∈ feasibleSet g`. -/
theorem g_le_half_of_mem_safetySet {L_g : ℝ} {g : E → ℝ} {x₀ y : E}
    (hL : 0 < L_g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hx₀ : g x₀ < 0) (hy : y ∈ safetySet g L_g x₀) :
    g y ≤ g x₀ / 2 ∧ g y < 0 ∧ y ∈ feasibleSet g := by
  rw [mem_safetySet_iff_norm] at hy
  have hy_full : y ∈ closedBall x₀ (-g x₀ / L_g) := by
    rw [mem_closedBall_iff_norm]
    have hneg0 : 0 ≤ -g x₀ := by linarith
    have hnn : 0 ≤ -g x₀ / (2 * L_g) := div_nonneg hneg0 (by positivity)
    linarith [show -g x₀ / L_g = 2 * (-g x₀ / (2 * L_g)) by ring]
  have hy_feas : y ∈ feasibleSet g :=
    mem_feasibleSet_of_mem_closedBall_hasLipschitzOn hL hg_cont hg_lip hx₀.le hy_full
  have hx₀_feas : x₀ ∈ feasibleSet g := mem_feasibleSet_iff.2 hx₀.le
  have hlip := (abs_le.1 (hg_lip.2 y hy_feas x₀ hx₀_feas)).2
  have hL_norm : L_g * ‖y - x₀‖ ≤ -g x₀ / 2 := by
    calc L_g * ‖y - x₀‖ ≤ L_g * (-g x₀ / (2 * L_g)) := mul_le_mul_of_nonneg_left hy hL.le
      _ = -g x₀ / 2 := by field_simp [hL.ne']
  have hgy : g y ≤ g x₀ / 2 := by linarith
  exact ⟨hgy, hgy.trans_lt (by linarith), hy_feas⟩

/-- Approximate safety set feasibility guarantee: if `g x₀ ≤ gHat ≤ 0`, then every point in
`approxSafetySet gHat L_g x₀` lies in `feasibleSet g`. -/
theorem mem_feasibleSet_of_mem_approxSafetySet {L_g gHat : ℝ} {g : E → ℝ} {x₀ y : E}
    (hL : 0 < L_g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hup : g x₀ ≤ gHat) (hnonpos : gHat ≤ 0) (hy : y ∈ approxSafetySet gHat L_g x₀) :
    y ∈ feasibleSet g := by
  rw [mem_approxSafetySet_iff_norm] at hy
  have hy_full : y ∈ closedBall x₀ (-g x₀ / L_g) := by
    rw [mem_closedBall_iff_norm]
    have hdiv : -gHat / L_g ≤ -g x₀ / L_g := div_le_div_of_nonneg_right (neg_le_neg hup) hL.le
    exact hy.trans hdiv
  exact mem_feasibleSet_of_mem_closedBall_hasLipschitzOn hL hg_cont hg_lip (hup.trans hnonpos)
    hy_full

/-- Half-radius approximate safety set strict feasibility: if `g x₀ ≤ gHat < 0`, every point in
`approxSafetySetHalf gHat L_g x₀` satisfies `g y ≤ gHat / 2 < 0` and `y ∈ feasibleSet g`. -/
theorem g_le_half_of_mem_approxSafetySetHalf {L_g gHat : ℝ} {g : E → ℝ} {x₀ y : E}
    (hL : 0 < L_g) (hg_cont : Continuous g) (hg_lip : HasLipschitzOn L_g g (feasibleSet g))
    (hup : g x₀ ≤ gHat) (hneg : gHat < 0) (hy : y ∈ approxSafetySetHalf gHat L_g x₀) :
    g y ≤ gHat / 2 ∧ g y < 0 ∧ y ∈ feasibleSet g := by
  rw [mem_approxSafetySetHalf_iff_norm] at hy
  have hy_full : y ∈ closedBall x₀ (-g x₀ / L_g) := by
    rw [mem_closedBall_iff_norm]
    have hneg_hat : 0 ≤ -gHat := by linarith
    have hnn : 0 ≤ -gHat / (2 * L_g) := div_nonneg hneg_hat (by positivity)
    have h1 : -gHat / (2 * L_g) ≤ -gHat / L_g := by
      linarith [show -gHat / L_g = 2 * (-gHat / (2 * L_g)) by ring]
    have h2 : -gHat / L_g ≤ -g x₀ / L_g := div_le_div_of_nonneg_right (neg_le_neg hup) hL.le
    exact hy.trans (h1.trans h2)
  have hy_feas : y ∈ feasibleSet g :=
    mem_feasibleSet_of_mem_closedBall_hasLipschitzOn hL hg_cont hg_lip (hup.trans hneg.le) hy_full
  have hx₀_feas : x₀ ∈ feasibleSet g := mem_feasibleSet_iff.2 (hup.trans hneg.le)
  have hlip := (abs_le.1 (hg_lip.2 y hy_feas x₀ hx₀_feas)).2
  have hL_norm : L_g * ‖y - x₀‖ ≤ -gHat / 2 := by
    calc L_g * ‖y - x₀‖ ≤ L_g * (-gHat / (2 * L_g)) := mul_le_mul_of_nonneg_left hy hL.le
      _ = -gHat / 2 := by field_simp [hL.ne']
  have hgy : g y ≤ gHat / 2 := by linarith
  exact ⟨hgy, hgy.trans_lt (by linarith), hy_feas⟩

end SafetyGeometry

/-! ### Sub-Gaussian second moment and minibatch UCB concentration -/

section SubGaussianAndUCB

private lemma one_add_sq_div_two_le_avg_exp (u : ℝ) :
    1 + u ^ 2 / 2 ≤ (Real.exp u + Real.exp (-u)) / 2 := by
  let ψ : ℝ → ℝ := fun v ↦ Real.exp v - Real.exp (-v) - 2 * v
  let φ : ℝ → ℝ := fun v ↦ Real.exp v + Real.exp (-v) - 2 - v ^ 2
  have hψ_deriv : ∀ v : ℝ, HasDerivAt ψ (Real.exp v + Real.exp (-v) - 2) v := fun v ↦ by
    have h1 := Real.hasDerivAt_exp v
    have h2 := (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)
    have h3 := (hasDerivAt_id v).const_mul (2 : ℝ)
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp only [mul_neg, mul_one, sub_neg_eq_add]
  have hψ_nonneg_deriv : ∀ v : ℝ, 0 ≤ Real.exp v + Real.exp (-v) - 2 := fun v ↦ by
    have hexp_pos : 0 < Real.exp v := Real.exp_pos v
    have hmul : Real.exp v * (Real.exp v + Real.exp (-v) - 2) = (Real.exp v - 1) ^ 2 := by
      rw [Real.exp_neg]
      field_simp [hexp_pos.ne']
      ring
    exact nonneg_of_mul_nonneg_right (hmul ▸ sq_nonneg (Real.exp v - 1)) hexp_pos
  have hψ_mono : Monotone ψ := monotone_of_deriv_nonneg
    (fun v ↦ (hψ_deriv v).differentiableAt)
    (fun v ↦ by rw [(hψ_deriv v).deriv]; exact hψ_nonneg_deriv v)
  have hψ_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ ψ v := fun v hv ↦ by
    have h0 : ψ 0 = 0 := by simp [ψ]
    exact h0 ▸ hψ_mono hv
  have hφ_deriv : ∀ v : ℝ, HasDerivAt φ (ψ v) v := fun v ↦ by
    have h1 := Real.hasDerivAt_exp v
    have h2 := (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)
    have h3 := (hasDerivAt_id v).pow 2
    refine (((h1.add h2).sub (hasDerivAt_const v (2 : ℝ))).sub h3).congr_deriv ?_
    simp only [ψ, mul_neg, mul_one, sub_zero, Nat.cast_ofNat, id_eq]
    ring
  have hφ_nonneg : ∀ v : ℝ, 0 ≤ φ v := fun v ↦ by
    have hnonneg_on : ∀ w : ℝ, 0 ≤ w → 0 ≤ φ w := fun w hw ↦ by
      have hmono_on : MonotoneOn φ (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun z _ ↦ (hφ_deriv z).continuousAt.continuousWithinAt)
          (fun z _ ↦ (hφ_deriv z).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ by
            rw [(hφ_deriv z).deriv]
            exact hψ_nonneg z (interior_subset hz))
      have h0 : φ 0 = 0 := by
        simp only [φ, Real.exp_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero]
        norm_num
      exact h0 ▸ hmono_on (mem_Ici.2 le_rfl) hw hw
    rcases le_total 0 v with hv | hv
    · exact hnonneg_on v hv
    · have heven : φ (-v) = φ v := by
        dsimp only [φ]
        rw [neg_neg, neg_sq, add_comm (Real.exp (-v)) (Real.exp v)]
      rw [← heven]
      exact hnonneg_on (-v) (neg_nonneg.2 hv)
  linarith [hφ_nonneg u]

/-- **Sub-Gaussian second-moment inequality**: if `HasSubgaussianMGF X c μ` on a probability
space `μ`, then `X ^ 2` is integrable and `∫ ω, X ω ^ 2 ∂μ ≤ (c : ℝ)`. -/
theorem integral_sq_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) :
    Integrable (fun ω ↦ X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤ (c : ℝ) := by
  have h_sq_int : Integrable (fun ω ↦ X ω ^ 2) μ := (hX.memLp 2).integrable_sq
  refine ⟨h_sq_int, ?_⟩
  have h_slope_bound : ∀ u ∈ Ioi (0 : ℝ),
      ∫ ω, X ω ^ 2 ∂μ ≤ slope (fun s : ℝ ↦ Real.exp ((c : ℝ) * s)) 0 u := fun u hu ↦ by
    have hu_pos : 0 < u := mem_Ioi.1 hu
    let t : ℝ := Real.sqrt (2 * u)
    have ht_sq : t ^ 2 / 2 = u := by
      dsimp only [t]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hpt : ∀ ω : Ω, 1 + u * X ω ^ 2 ≤
        (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2 := fun ω ↦ by
      have hbase := one_add_sq_div_two_le_avg_exp (t * X ω)
      have hsq_eq : (t * X ω) ^ 2 / 2 = u * X ω ^ 2 := by
        calc (t * X ω) ^ 2 / 2 = (t ^ 2 / 2) * X ω ^ 2 := by ring
          _ = u * X ω ^ 2 := by rw [ht_sq]
      simpa only [hsq_eq, neg_mul] using hbase
    have hint_lhs : Integrable (fun ω ↦ 1 + u * X ω ^ 2) μ :=
      (integrable_const (1 : ℝ)).add (h_sq_int.const_mul u)
    have hint_rhs : Integrable (fun ω ↦ (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2) μ :=
      ((hX.integrable_exp_mul t).add (hX.integrable_exp_mul (-t))).div_const 2
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    have hlhs_eq : ∫ ω, (1 + u * X ω ^ 2) ∂μ = 1 + u * ∫ ω, X ω ^ 2 ∂μ := by
      rw [integral_add (integrable_const (1 : ℝ)) (h_sq_int.const_mul u), integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]
    have hrhs_eq : ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) / 2 ∂μ =
        (mgf X μ t + mgf X μ (-t)) / 2 := by
      rw [integral_div, integral_add (hX.integrable_exp_mul t) (hX.integrable_exp_mul (-t))]
      rfl
    have hmgf_bound : (mgf X μ t + mgf X μ (-t)) / 2 ≤ Real.exp ((c : ℝ) * u) := by
      have h1 : mgf X μ t ≤ Real.exp ((c : ℝ) * u) := by
        simpa [show (c : ℝ) * t ^ 2 / 2 = (c : ℝ) * u by rw [← ht_sq]; ring] using hX.mgf_le t
      have h2 : mgf X μ (-t) ≤ Real.exp ((c : ℝ) * u) := by
        simpa [neg_sq, show (c : ℝ) * t ^ 2 / 2 = (c : ℝ) * u by rw [← ht_sq]; ring] using
          hX.mgf_le (-t)
      linarith
    have h_u_le : u * ∫ ω, X ω ^ 2 ∂μ ≤ Real.exp ((c : ℝ) * u) - 1 := by linarith
    have hdiv : ∫ ω, X ω ^ 2 ∂μ ≤ (Real.exp ((c : ℝ) * u) - 1) / u :=
      (le_div_iff₀' hu_pos).2 h_u_le
    simpa [slope_def_field, mul_zero, Real.exp_zero, sub_zero] using hdiv
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp ((c : ℝ) * s)) (c : ℝ) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (c : ℝ) * s) (c : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ)
    simpa [mul_zero, Real.exp_zero] using hlin.exp
  have htend : Tendsto (slope (fun s : ℝ ↦ Real.exp ((c : ℝ) * s)) 0) (𝓝[>] 0) (𝓝 (c : ℝ)) :=
    (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt (mem_Ioi.1 ht))
  exact ge_of_tendsto htend (mem_of_superset self_mem_nhdsWithin h_slope_bound)

/-- Empirical average `(∑ i ∈ Finset.range n, G i ω) / n` of `n` noisy constraint samples. -/
@[expose]
def ucbMean {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, G i ω) / (n : ℝ)

/-- Definitional formula for `Papers.arxiv_2505_09349.ucbMean`. -/
theorem ucbMean_def {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ucbMean G n ω = (∑ i ∈ Finset.range n, G i ω) / (n : ℝ) := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.ucbMean`. -/
@[simp, grind =]
theorem ucbMean_apply {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ucbMean G n ω = (∑ i ∈ Finset.range n, G i ω) / (n : ℝ) := rfl

/-- Minibatch Upper Confidence Bound (UCB) constraint estimator with the two-sided union-bound
factor `2` and `2 * T / δ`:
`ucbMean G n ω + (sigma / √n) * √(2 * log (2 * T / delta))`. -/
@[expose]
def ucbEstimate {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (sigma T delta : ℝ) (ω : Ω) : ℝ :=
  ucbMean G n ω + (sigma / Real.sqrt n) * Real.sqrt (2 * Real.log (2 * T / delta))

/-- Definitional formula for `Papers.arxiv_2505_09349.ucbEstimate`. -/
theorem ucbEstimate_def {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (sigma T delta : ℝ) (ω : Ω) :
    ucbEstimate G n sigma T delta ω =
      ucbMean G n ω + (sigma / Real.sqrt n) * Real.sqrt (2 * Real.log (2 * T / delta)) := rfl

/-- Evaluation simplification for `Papers.arxiv_2505_09349.ucbEstimate`. -/
@[simp, grind =]
theorem ucbEstimate_apply {Ω : Type*} (G : ℕ → Ω → ℝ) (n : ℕ) (sigma T delta : ℝ) (ω : Ω) :
    ucbEstimate G n sigma T delta ω =
      ucbMean G n ω + (sigma / Real.sqrt n) * Real.sqrt (2 * Real.log (2 * T / delta)) := rfl

/-- Two-sided sub-Gaussian concentration for the minibatch empirical mean `ucbMean G n`:
for `n ≥ 1`, `μ.real {ω | t ≤ |ucbMean G n ω - mean|} ≤ 2 * exp (-n * t^2 / (2 * sigma^2))`. -/
theorem measureReal_abs_ucbMean_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → Ω → ℝ} {mean sigma t : ℝ} {n : ℕ} (hn : 0 < n) (hsigma : 0 < sigma) (ht : 0 ≤ t)
    (h_indep : iIndepFun (fun i : Fin n ↦ fun ω ↦ G i.1 ω - mean) μ)
    (h_sub : ∀ i : Fin n,
      HasSubgaussianMGF (fun ω ↦ G i.1 ω - mean) ⟨sigma ^ 2, sq_nonneg sigma⟩ μ) :
    μ.real {ω | t ≤ |ucbMean G n ω - mean|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * sigma ^ 2))) := by
  let a : Fin n → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
  let c : ℝ≥0 := ⟨sigma ^ 2, sq_nonneg sigma⟩
  have h_sub' : ∀ i : Fin n, HasSubgaussianMGF (fun ω ↦ G i.1 ω - mean) c μ := h_sub
  have hconc := iIndepFun.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const h_indep h_sub' a ht
  have hsum_eq : ∀ ω : Ω, ∑ i : Fin n, a i * (G i.1 ω - mean) = ucbMean G n ω - mean := fun ω ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    calc ∑ i : Fin n, a i * (G i.1 ω - mean)
        = ((1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, (G i.1 ω - mean) := by
          simp only [a, Finset.mul_sum]
      _ = ((∑ i : Fin n, G i.1 ω) - (n : ℝ) * mean) / (n : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            one_div_mul_eq_div]
      _ = (∑ i ∈ Finset.range n, G i ω) / (n : ℝ) - mean := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ G i ω)]
          field_simp [hn_ne]
      _ = ucbMean G n ω - mean := rfl
  have hcoef : (c : ℝ) * ∑ i : Fin n, a i ^ 2 = sigma ^ 2 / (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hc_coe : (c : ℝ) = sigma ^ 2 := rfl
    rw [hc_coe]
    change sigma ^ 2 * ∑ _i : Fin n, ((1 : ℝ) / (n : ℝ)) ^ 2 = sigma ^ 2 / (n : ℝ)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hexp : -t ^ 2 / (2 * (sigma ^ 2 / (n : ℝ))) =
      -((n : ℝ) * t ^ 2 / (2 * sigma ^ 2)) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hs_ne : sigma ≠ 0 := hsigma.ne'
    field_simp [hn_ne, hs_ne]
  simp only [hsum_eq] at hconc
  rw [hcoef, hexp] at hconc
  exact hconc

/-- Single-step minibatch UCB sandwich guarantee (with the corrected sample size
`8 * sigma^2 / eps^2 * log (2 * T / delta)`): with failure probability at most `delta / T`,
`mean ≤ ucbEstimate G n sigma T delta ω ∧ ucbEstimate G n sigma T delta ω ≤ mean + eps`. -/
theorem measureReal_ucbEstimate_not_sandwich_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℕ → Ω → ℝ} {mean sigma eps T delta : ℝ} {n : ℕ}
    (hn : 0 < n) (hsigma : 0 < sigma) (heps : 0 < eps) (hdelta : 0 < delta)
    (hT : 0 < T) (hdelta_le : delta ≤ 2 * T)
    (hn_large : 8 * sigma ^ 2 / eps ^ 2 * Real.log (2 * T / delta) ≤ (n : ℝ))
    (h_indep : iIndepFun (fun i : Fin n ↦ fun ω ↦ G i.1 ω - mean) μ)
    (h_sub : ∀ i : Fin n,
      HasSubgaussianMGF (fun ω ↦ G i.1 ω - mean) ⟨sigma ^ 2, sq_nonneg sigma⟩ μ) :
    μ.real {ω | ¬ (mean ≤ ucbEstimate G n sigma T delta ω ∧
        ucbEstimate G n sigma T delta ω ≤ mean + eps)} ≤
      delta / T := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hratio_ge : 1 ≤ 2 * T / delta := (one_le_div hdelta).2 hdelta_le
  have hlog_nn : 0 ≤ Real.log (2 * T / delta) := Real.log_nonneg hratio_ge
  let u : ℝ := (sigma / Real.sqrt n) * Real.sqrt (2 * Real.log (2 * T / delta))
  have hu_nn : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 = 2 * sigma ^ 2 * Real.log (2 * T / delta) / (n : ℝ) := by
    dsimp only [u]
    rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity)]
    ring
  have hu_le_half : u ≤ eps / 2 := by
    have hmul : 2 * sigma ^ 2 * Real.log (2 * T / delta) ≤ eps ^ 2 / 4 * (n : ℝ) := by
      have h1 : 8 * sigma ^ 2 * Real.log (2 * T / delta) ≤ eps ^ 2 * (n : ℝ) := by
        have hpos_eps2 : 0 < eps ^ 2 := sq_pos_of_pos heps
        have h2 := mul_le_mul_of_nonneg_left hn_large hpos_eps2.le
        have hid : eps ^ 2 * (8 * sigma ^ 2 / eps ^ 2 * Real.log (2 * T / delta)) =
            8 * sigma ^ 2 * Real.log (2 * T / delta) := by
          field_simp [heps.ne']
        linarith
      linarith
    have hdiv_sq : u ^ 2 ≤ (eps / 2) ^ 2 := by
      rw [hu_sq, div_le_iff₀ hn_pos]
      linarith [show (eps / 2) ^ 2 * (n : ℝ) = eps ^ 2 / 4 * (n : ℝ) by ring]
    exact (sq_le_sq₀ hu_nn (by positivity)).1 hdiv_sq
  have hsub_set : {ω | ¬ (mean ≤ ucbEstimate G n sigma T delta ω ∧
      ucbEstimate G n sigma T delta ω ≤ mean + eps)} ⊆ {ω | u ≤ |ucbMean G n ω - mean|} := by
    intro ω hω
    by_contra hlt
    rw [mem_ofPred_eq, not_le] at hlt
    have habs := abs_le.1 hlt.le
    have h1 : mean ≤ ucbMean G n ω + u := by linarith
    have h2 : ucbMean G n ω + u ≤ mean + eps := by linarith
    exact hω ⟨by simpa [ucbEstimate_apply, u] using h1,
      by simpa [ucbEstimate_apply, u] using h2⟩
  have hconc := measureReal_abs_ucbMean_sub_ge_le hn hsigma hu_nn h_indep h_sub
  have hexp_eq : -((n : ℝ) * u ^ 2 / (2 * sigma ^ 2)) = -Real.log (2 * T / delta) := by
    rw [hu_sq]
    have hs_ne : sigma ≠ 0 := hsigma.ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hs_ne, hn_ne]
  have hratio_pos : 0 < 2 * T / delta := by positivity
  have hrhs_eq : 2 * Real.exp (-((n : ℝ) * u ^ 2 / (2 * sigma ^ 2))) = delta / T := by
    rw [hexp_eq, Real.exp_neg, Real.exp_log hratio_pos]
    have hT_ne : T ≠ 0 := hT.ne'
    have hd_ne : delta ≠ 0 := hdelta.ne'
    field_simp [hT_ne, hd_ne]
  exact (measureReal_mono hsub_set).trans (hconc.trans_eq hrhs_eq)

/-- Finite-horizon simultaneous UCB guarantee over `T` outer steps (`t : Fin T`):
with probability at least `1 - delta`, every iterate `t : Fin T` satisfies
`mean t ≤ ucbEstimate (G t) (n t) sigma T delta ω ≤ mean t + eps t`. -/
theorem measureReal_exists_ucbEstimate_not_sandwich_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : ℕ} (hT : 0 < T) {G : Fin T → ℕ → Ω → ℝ} {mean eps : Fin T → ℝ}
    {n : Fin T → ℕ} {sigma delta : ℝ}
    (hn : ∀ t : Fin T, 0 < n t) (hsigma : 0 < sigma) (heps : ∀ t : Fin T, 0 < eps t)
    (hdelta : 0 < delta) (hdelta_le : delta ≤ 2 * (T : ℝ))
    (hn_large : ∀ t : Fin T,
      8 * sigma ^ 2 / (eps t) ^ 2 * Real.log (2 * (T : ℝ) / delta) ≤ (n t : ℝ))
    (h_indep : ∀ t : Fin T, iIndepFun (fun i : Fin (n t) ↦ fun ω ↦ G t i.1 ω - mean t) μ)
    (h_sub : ∀ (t : Fin T) (i : Fin (n t)),
      HasSubgaussianMGF (fun ω ↦ G t i.1 ω - mean t) ⟨sigma ^ 2, sq_nonneg sigma⟩ μ) :
    μ.real {ω | ¬ ∀ t : Fin T, mean t ≤ ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω ∧
        ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω ≤ mean t + eps t} ≤
      delta := by
  have : IsProbabilityMeasure μ := (h_indep ⟨0, hT⟩).isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  let B : Fin T → Set Ω := fun t ↦
    {ω | ¬ (mean t ≤ ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω ∧
      ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω ≤ mean t + eps t)}
  have hsub_union : {ω | ¬ ∀ t : Fin T, mean t ≤ ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω ∧
      ucbEstimate (G t) (n t) sigma (T : ℝ) delta ω ≤ mean t + eps t} ⊆
      ⋃ t : Fin T, B t := by
    intro ω hω
    rw [mem_ofPred_eq, not_forall] at hω
    rcases hω with ⟨t, ht⟩
    exact mem_iUnion.2 ⟨t, ht⟩
  have hunion := measureReal_iUnion_fintype_le (μ := μ) B
  have hterm : ∀ t : Fin T, μ.real (B t) ≤ delta / (T : ℝ) := fun t ↦
    measureReal_ucbEstimate_not_sandwich_le (hn t) hsigma (heps t) hdelta hT_pos hdelta_le
      (hn_large t) (h_indep t) (h_sub t)
  have hsum : ∑ t : Fin T, μ.real (B t) ≤ ∑ _t : Fin T, delta / (T : ℝ) :=
    Finset.sum_le_sum fun t _ ↦ hterm t
  have hsum_eq : ∑ _t : Fin T, delta / (T : ℝ) = delta := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hT_pos.ne']
  exact (measureReal_mono hsub_union).trans (hunion.trans (hsum.trans_eq hsum_eq))

end SubGaussianAndUCB

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `safetySet` and `approxSafetySet`
on the quadratic constraint `g(x) = x₀^2 + (2x₁ - 1)^2 - 4`: at `x₀ = (0, 1/2)` (`g x₀ = -4`)
all points in `safetySet` and `approxSafetySet` remain strictly feasible even though `g` is
only Lipschitz on `feasibleSet g`. -/
theorem safety_set_planar_witness :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (2 * x 1 - 1) ^ 2 - 4
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
    HasLipschitzOn 8 g (feasibleSet g) ∧
      (∀ y ∈ safetySet g 8 x₀, g y ≤ -2 ∧ y ∈ feasibleSet g) ∧
      (∀ y ∈ approxSafetySet (-2) 8 x₀, y ∈ feasibleSet g) := by
  intro g x₀
  have hgx₀ : g x₀ = -4 := by
    have hx0 : x₀ 0 = 0 := rfl
    have hx1 : x₀ 1 = 1 / 2 := rfl
    simp only [g, hx0, hx1]; norm_num
  have hlip : HasLipschitzOn 8 g (feasibleSet g) := by
    refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
    rw [mem_feasibleSet_iff] at hx hy
    dsimp only [g] at hx hy
    have hdiff : g x - g y = (x 0 + y 0) * (x 0 - y 0) +
        2 * ((2 * x 1 - 1) + (2 * y 1 - 1)) * (x 1 - y 1) := by
      dsimp only [g]
      ring
    let u : ℝ := x 0 + y 0
    let v : ℝ := (2 * x 1 - 1) + (2 * y 1 - 1)
    have hcs : (u * (x 0 - y 0) + 2 * v * (x 1 - y 1)) ^ 2 ≤
        (u ^ 2 + 4 * v ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      nlinarith [sq_nonneg (u * (x 1 - y 1) - 2 * v * (x 0 - y 0))]
    have hcoef_bd : u ^ 2 + 4 * v ^ 2 ≤ 64 := by
      dsimp only [u, v]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg ((2 * x 1 - 1) - (2 * y 1 - 1)),
        sq_nonneg (x 0), sq_nonneg (y 0), hx, hy]
    have hnorm_sq : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hsq_le : (g x - g y) ^ 2 ≤ (8 * ‖x - y‖) ^ 2 := by
      rw [hdiff]
      have hmul : (u ^ 2 + 4 * v ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) ≤
          64 * ‖x - y‖ ^ 2 := by
        rw [hnorm_sq]
        exact mul_le_mul_of_nonneg_right hcoef_bd (sq_nonneg _)
      calc (u * (x 0 - y 0) + 2 * v * (x 1 - y 1)) ^ 2
          ≤ (u ^ 2 + 4 * v ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := hcs
        _ ≤ 64 * ‖x - y‖ ^ 2 := hmul
        _ = (8 * ‖x - y‖) ^ 2 := by ring
    rw [← sq_abs (g x - g y)] at hsq_le
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 hsq_le
  have hg_cont : Continuous g := by fun_prop
  refine ⟨hlip, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨h1, _, h3⟩ := g_le_half_of_mem_safetySet (by norm_num : (0 : ℝ) < 8) hg_cont hlip
      (by linarith [hgx₀]) hy
    exact ⟨by linarith [hgx₀], h3⟩
  · exact mem_feasibleSet_of_mem_approxSafetySet (by norm_num : (0 : ℝ) < 8) hg_cont hlip
      (by linarith [hgx₀]) (by norm_num) hy

end Witness

end Papers.arxiv_2505_09349

end
