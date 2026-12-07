module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Liu, Rahul Mazumder, "MOSS:
   Multi-Objective Optimization for Stable Rule Sets", arXiv:2506.08030 (v2),
   https://arxiv.org/abs/2506.08030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2506_08030.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coordinate Descent Heuristic and Local Optimality

Formalization of the unconstrained Lagrangian reformulation, separable one-dimensional coordinate
subproblem, exact closed-form two-case update, monotone cyclic sweeps, objective convergence, and
local optimality of coordinatewise minimizers from Section 3.5 and
Appendix B of Brian Liu and Rahul Mazumder, *MOSS: Multi-Objective
Optimization for Stable Rule Sets* (`arXiv:2506.08030v2`), proved under standard Lean axioms.

## Main declarations

- **Lagrangian reformulation**: `cdLagrangian_eq_expanded`, `ridge_term_le_cdLagrangian`,
  `cdLagrangian_nonneg`.
- **Coordinate subproblem & exact update**: `cdLagrangian_update_sub`,
  `cdCoordSubproblem_smooth_sq`, `cdCoordSubproblem_smooth_zero`, `cdCoordUpdateVal_isMinOn`,
  `cdLagrangian_cdCoordStep_le_update`, `cdLagrangian_cdCoordStep_le`.
- **Cyclic sweeps & convergence**: `cdSweep`, `cdIterates`, `cdLagrangian_cdSweep_le`,
  `cdIterates_obj_antitone`, `cdIterates_obj_converges`, `cdIterates_norm_sq_le`.
- **Local optimality**: `isCoordMinimizer`, `cdSweep_eq_self_iff`,
  `isCoordMinimizer_of_cdCoordStep_fixed`, `isCoordMinimizer_of_cdSweep_fixed`,
  `isCoordMinimizer_of_cdSweep_eq_obj`, `isLocalMin_of_isCoordMinimizer`.
- **Boundary counterexample**: `cd_negative_penalty_no_local_min`,
  `cd_negative_penalty_subproblem_no_min` (showing that the nonnegativity condition
  `0 ≤ lam₁ - π i * lam₂` is necessary for both subproblem minimizers and local minima to exist).
-/

public section

namespace Papers.arxiv_2506_08030

open scoped InnerProductSpace Matrix

noncomputable section

/-! ### Unconstrained Lagrangian Reformulation -/

section LagrangianReformulation

/-- Expanded form of the coordinate descent Lagrangian separating the sparsity and stability
indicator sums via the active support `activeSupport w`. -/
theorem cdLagrangian_eq_expanded {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    cdLagrangian M y γ π lam₁ lam₂ w =
      (1 / 2 : ℝ) * ‖y - M.toEuclideanLin w‖ ^ 2 + (1 / (2 * γ)) * ‖w‖ ^ 2 +
        lam₁ * ((activeSupport w).card : ℝ) -
        lam₂ * inSampleStability π (binaryIndicator (activeSupport w)) := by
  classical
  rw [cdLagrangian_def, inSampleStability_binaryIndicator]
  have hpen_sum :
      ∑ i : Fin m, (if w i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂) =
        lam₁ * ((activeSupport w).card : ℝ) -
          lam₂ * (∑ i ∈ activeSupport w, π i) := by
    have hcard : ((activeSupport w).card : ℝ) = ∑ i : Fin m, if w i ≠ 0 then (1 : ℝ) else 0 := by
      rw [← sum_binaryIndicator (activeSupport w)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [binaryIndicator_apply, mem_activeSupport_iff]
    have hstab : ∑ i ∈ activeSupport w, π i =
        ∑ i : Fin m, π i * (if w i ≠ 0 then (1 : ℝ) else 0) := by
      rw [← inSampleStability_binaryIndicator π (activeSupport w), inSampleStability_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [binaryIndicator_apply, mem_activeSupport_iff]
    rw [hcard, hstab, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : w i = 0
    · simp [hi]
    · simp [hi]; ring
  have hridge : (1 / 2 : ℝ) * ((1 / γ) * ‖w‖ ^ 2) = (1 / (2 * γ)) * ‖w‖ ^ 2 := by
    rw [← mul_assoc, one_div_mul_one_div]
  rw [mul_add, hridge, hpen_sum]
  ring

/-- When every effective indicator penalty `lam₁ - π i * lam₂` is nonnegative, the ridge term
`(1 / (2 * γ)) * ‖w‖ ^ 2` lower-bounds the coordinate descent Lagrangian. -/
theorem ridge_term_le_cdLagrangian {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) (w : EuclideanSpace ℝ (Fin m)) :
    (1 / (2 * γ)) * ‖w‖ ^ 2 ≤ cdLagrangian M y γ π lam₁ lam₂ w := by
  classical
  rw [cdLagrangian_def, mul_add]
  have hridge : (1 / 2 : ℝ) * ((1 / γ) * ‖w‖ ^ 2) = (1 / (2 * γ)) * ‖w‖ ^ 2 := by
    rw [← mul_assoc, one_div_mul_one_div]
  rw [hridge]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖y - M.toEuclideanLin w‖ ^ 2 := by positivity
  have hsum :
      0 ≤ ∑ i : Fin m, (if w i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hi : w i = 0
    · simp [hi]
    · simp [hi, hpen i]
  linarith

/-- For `0 < γ` and nonnegative effective penalties `0 ≤ lam₁ - π i * lam₂`, the coordinate
descent Lagrangian is nonnegative everywhere. -/
theorem cdLagrangian_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) (w : EuclideanSpace ℝ (Fin m)) :
    0 ≤ cdLagrangian M y γ π lam₁ lam₂ w := by
  have h0 : 0 ≤ (1 / (2 * γ)) * ‖w‖ ^ 2 := by positivity
  exact h0.trans (ridge_term_le_cdLagrangian M y γ π lam₁ lam₂ hpen w)

end LagrangianReformulation

/-! ### Separable Coordinate Subproblem and Exact Closed-Form Update -/

section CoordinateSubproblem

private lemma update_self_eq {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    WithLp.toLp 2 (Function.update w.ofLp j (w j)) = w := by
  ext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma residual_update_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t : ℝ) :
    y - M.toEuclideanLin (WithLp.toLp 2 (Function.update w.ofLp j t)) =
      cdResidual M y w j - t • colVec M j := by
  rw [toEuclideanLin_eq_sum_smul_colVec, cdResidual_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hsum :
      ∑ i ∈ Finset.univ.erase j,
          (WithLp.toLp 2 (Function.update w.ofLp j t)) i • colVec M i =
        ∑ i ∈ Finset.univ.erase j, w i • colVec M i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [hij]
  rw [hsum]
  simp only [Function.update_self]
  abel

private lemma norm_sq_euclidean {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ ^ 2 = ∑ i : Fin m, (u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma cdLagrangian_update_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t : ℝ) :
    cdLagrangian M y γ π lam₁ lam₂ (WithLp.toLp 2 (Function.update w.ofLp j t)) =
      cdCoordSubproblem M y γ π lam₁ lam₂ w j t +
        ((1 / (2 * γ)) * ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 +
          ∑ i ∈ Finset.univ.erase j,
            (if w i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂)) := by
  set u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update w.ofLp j t)
  rw [cdLagrangian_def, cdCoordSubproblem_def, residual_update_eq, norm_sq_euclidean u]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (u i) ^ 2) (Finset.mem_univ j)]
  have hnorm_sum :
      ∑ i ∈ Finset.univ.erase j, (u i) ^ 2 = ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [u, hij]
  have hu_self : u j = t := by simp [u]
  rw [hnorm_sum, hu_self]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ (if u i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂)) (Finset.mem_univ j)]
  have hpen_sum :
      ∑ i ∈ Finset.univ.erase j,
          (if u i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂) =
        ∑ i ∈ Finset.univ.erase j,
          (if w i ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π i * lam₂) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have hui : u i = w i := by simp [u, hij]
    rw [hui]
  rw [hpen_sum, hu_self]
  have hγ_split :
      (1 / 2 : ℝ) * ((1 / γ) * (t ^ 2 + ∑ i ∈ Finset.univ.erase j, (w i) ^ 2)) =
        (1 / (2 * γ)) * t ^ 2 + (1 / (2 * γ)) * ∑ i ∈ Finset.univ.erase j, (w i) ^ 2 := by
    rw [← mul_assoc, one_div_mul_one_div, mul_add]
  rw [mul_add, hγ_split]
  ring

/-- Difference of the full Lagrangian across two values of coordinate `j` equals the difference
of the separable one-dimensional coordinate subproblem objective. -/
theorem cdLagrangian_update_sub {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t₁ t₂ : ℝ) :
    cdLagrangian M y γ π lam₁ lam₂ (WithLp.toLp 2 (Function.update w.ofLp j t₁)) -
        cdLagrangian M y γ π lam₁ lam₂ (WithLp.toLp 2 (Function.update w.ofLp j t₂)) =
      cdCoordSubproblem M y γ π lam₁ lam₂ w j t₁ -
        cdCoordSubproblem M y γ π lam₁ lam₂ w j t₂ := by
  rw [cdLagrangian_update_eq, cdLagrangian_update_eq]
  ring

private lemma smooth_quad_expand {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t : ℝ) :
    (1 / 2 : ℝ) * ‖cdResidual M y w j - t • colVec M j‖ ^ 2 + (1 / (2 * γ)) * t ^ 2 =
      (1 / 2 : ℝ) * ‖cdResidual M y w j‖ ^ 2 -
        t * ⟪colVec M j, cdResidual M y w j⟫_ℝ +
        ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * t ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (cdResidual M y w j), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hγ : (1 / (2 * γ)) = (1 / γ) / 2 := by ring
  rw [hγ]
  ring

/-- Completing-the-square identity for the smooth quadratic part of the one-dimensional
coordinate subproblem around its unconstrained minimizer. -/
theorem cdCoordSubproblem_smooth_sq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (t : ℝ) :
    (1 / 2 : ℝ) * ‖cdResidual M y w j - t • colVec M j‖ ^ 2 + (1 / (2 * γ)) * t ^ 2 =
      (1 / 2 : ℝ) * ‖cdResidual M y w j - cdUnconstrainedOpt M y γ w j • colVec M j‖ ^ 2 +
        (1 / (2 * γ)) * (cdUnconstrainedOpt M y γ w j) ^ 2 +
        ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (t - cdUnconstrainedOpt M y γ w j) ^ 2 := by
  set a : ℝ := ‖colVec M j‖ ^ 2 + 1 / γ
  set wStar : ℝ := cdUnconstrainedOpt M y γ w j
  have ha : 0 < a := by positivity
  have hinner : ⟪colVec M j, cdResidual M y w j⟫_ℝ = a * wStar := by
    simp only [wStar, cdUnconstrainedOpt_def, a]
    exact (mul_div_cancel₀ _ ha.ne').symm
  rw [smooth_quad_expand, smooth_quad_expand, hinner]
  ring

/-- Specialization of the completing-the-square identity at `t = 0`. -/
theorem cdCoordSubproblem_smooth_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (1 / 2 : ℝ) * ‖cdResidual M y w j‖ ^ 2 =
      (1 / 2 : ℝ) * ‖cdResidual M y w j - cdUnconstrainedOpt M y γ w j • colVec M j‖ ^ 2 +
        (1 / (2 * γ)) * (cdUnconstrainedOpt M y γ w j) ^ 2 +
        ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (cdUnconstrainedOpt M y γ w j) ^ 2 := by
  have h := cdCoordSubproblem_smooth_sq M y hγ w j 0
  simpa using h

/-- For `0 < γ` and `0 ≤ lam₁ - π j * lam₂`, the closed-form two-case coordinate update value is
a global minimizer of the one-dimensional coordinate subproblem over `ℝ`. -/
theorem cdCoordUpdateVal_isMinOn {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (hpen : 0 ≤ lam₁ - π j * lam₂) (t : ℝ) :
    cdCoordSubproblem M y γ π lam₁ lam₂ w j (cdCoordUpdateVal M y γ π lam₁ lam₂ w j) ≤
      cdCoordSubproblem M y γ π lam₁ lam₂ w j t := by
  set wStar : ℝ := cdUnconstrainedOpt M y γ w j
  set obj0 : ℝ := (1 / 2 : ℝ) * ‖cdResidual M y w j‖ ^ 2
  set objNZ : ℝ :=
    (1 / 2 : ℝ) * ‖cdResidual M y w j - wStar • colVec M j‖ ^ 2 +
      (1 / (2 * γ)) * wStar ^ 2 + (lam₁ - π j * lam₂)
  have hsub0 : cdCoordSubproblem M y γ π lam₁ lam₂ w j 0 = obj0 := by
    rw [cdCoordSubproblem_def]
    simp [obj0]
  have hsub_nz : ∀ s : ℝ, s ≠ 0 → objNZ ≤ cdCoordSubproblem M y γ π lam₁ lam₂ w j s := by
    intro s hs
    rw [cdCoordSubproblem_def, ite_eq_left_iff.mpr (fun h ↦ (h hs).elim), one_mul]
    rw [cdCoordSubproblem_smooth_sq M y hγ w j s]
    have hquad : 0 ≤ ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (s - wStar) ^ 2 := by positivity
    simp only [objNZ, wStar]
    linarith
  rw [cdCoordUpdateVal_def]
  change cdCoordSubproblem M y γ π lam₁ lam₂ w j (if objNZ < obj0 then wStar else 0) ≤
    cdCoordSubproblem M y γ π lam₁ lam₂ w j t
  split_ifs with hcmp
  · have hwStar_ne : wStar ≠ 0 := by
      intro h0
      have hobj : objNZ = obj0 + (lam₁ - π j * lam₂) := by
        simp [objNZ, obj0, h0]
      linarith
    have hval : cdCoordSubproblem M y γ π lam₁ lam₂ w j wStar = objNZ := by
      rw [cdCoordSubproblem_def, ite_eq_left_iff.mpr (fun h ↦ (h hwStar_ne).elim), one_mul]
    rw [hval]
    by_cases ht : t = 0
    · rw [ht, hsub0]
      exact hcmp.le
    · exact hsub_nz t ht
  · rw [hsub0]
    by_cases ht : t = 0
    · rw [ht, hsub0]
    · exact (not_lt.mp hcmp).trans (hsub_nz t ht)

/-- Under `0 < γ` and `0 ≤ lam₁ - π j * lam₂`, a single coordinate step achieves the minimum
Lagrangian value over all replacements of coordinate `j`. -/
theorem cdLagrangian_cdCoordStep_le_update {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (hpen : 0 ≤ lam₁ - π j * lam₂) (t : ℝ) :
    cdLagrangian M y γ π lam₁ lam₂ (cdCoordStep M y γ π lam₁ lam₂ w j) ≤
      cdLagrangian M y γ π lam₁ lam₂ (WithLp.toLp 2 (Function.update w.ofLp j t)) := by
  rw [cdCoordStep_def]
  have hsub := cdLagrangian_update_sub M y γ π lam₁ lam₂ w j
    (cdCoordUpdateVal M y γ π lam₁ lam₂ w j) t
  have hmin := cdCoordUpdateVal_isMinOn M y hγ π lam₁ lam₂ w j hpen t
  linarith

/-- Under `0 < γ` and `0 ≤ lam₁ - π j * lam₂`, a single coordinate step does not increase the
coordinate descent Lagrangian. -/
theorem cdLagrangian_cdCoordStep_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) (hpen : 0 ≤ lam₁ - π j * lam₂) :
    cdLagrangian M y γ π lam₁ lam₂ (cdCoordStep M y γ π lam₁ lam₂ w j) ≤
      cdLagrangian M y γ π lam₁ lam₂ w := by
  have h := cdLagrangian_cdCoordStep_le_update M y hγ π lam₁ lam₂ w j hpen (w j)
  rwa [update_self_eq] at h

end CoordinateSubproblem

/-! ### Cyclic Sweeps, Objective Convergence, and Local Optimality -/

section CyclicSweepsAndLocalOptimality

/-- One full cyclic coordinate descent sweep updating coordinates `0, 1, ..., m - 1` in order. -/
def cdSweep {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (List.finRange m).foldl (cdCoordStep M y γ π lam₁ lam₂) w

/-- Definitional unfolding lemma for `cdSweep`. -/
lemma cdSweep_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    cdSweep M y γ π lam₁ lam₂ w =
      (List.finRange m).foldl (cdCoordStep M y γ π lam₁ lam₂) w := by
  rfl

/-- Iterate obtained after `k` repeated cyclic coordinate descent sweeps starting from `w₀`. -/
def cdIterates {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  (cdSweep M y γ π lam₁ lam₂)^[k] w₀

/-- Definitional unfolding lemma for `cdIterates`. -/
lemma cdIterates_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    cdIterates M y γ π lam₁ lam₂ w₀ k = (cdSweep M y γ π lam₁ lam₂)^[k] w₀ := by
  rfl

/-- Zero cyclic sweeps leave the initial point unchanged. -/
@[simp]
lemma cdIterates_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m)) :
    cdIterates M y γ π lam₁ lam₂ w₀ 0 = w₀ := by
  rfl

/-- Step recurrence for repeated cyclic coordinate descent sweeps. -/
@[simp]
lemma cdIterates_succ {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    cdIterates M y γ π lam₁ lam₂ w₀ (k + 1) =
      cdSweep M y γ π lam₁ lam₂ (cdIterates M y γ π lam₁ lam₂ w₀ k) := by
  rw [cdIterates_def, cdIterates_def, Function.iterate_succ_apply']

private lemma cdLagrangian_foldl_cdCoordStep_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) (l : List (Fin m))
    (w : EuclideanSpace ℝ (Fin m)) :
    cdLagrangian M y γ π lam₁ lam₂ (l.foldl (cdCoordStep M y γ π lam₁ lam₂) w) ≤
      cdLagrangian M y γ π lam₁ lam₂ w := by
  induction l generalizing w with
  | nil => exact le_rfl
  | cons j js ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (cdLagrangian_cdCoordStep_le M y hγ π lam₁ lam₂ w j (hpen j))

/-- For `0 < γ` and nonnegative effective penalties, a full cyclic sweep does not increase the
coordinate descent Lagrangian. -/
theorem cdLagrangian_cdSweep_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) (w : EuclideanSpace ℝ (Fin m)) :
    cdLagrangian M y γ π lam₁ lam₂ (cdSweep M y γ π lam₁ lam₂ w) ≤
      cdLagrangian M y γ π lam₁ lam₂ w := by
  rw [cdSweep_def]
  exact cdLagrangian_foldl_cdCoordStep_le M y hγ π lam₁ lam₂ hpen (List.finRange m) w

/-- Along cyclic coordinate descent sweeps, the Lagrangian objective values form a
monotonically nonincreasing sequence. -/
theorem cdIterates_obj_antitone {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) (w₀ : EuclideanSpace ℝ (Fin m)) :
    Antitone (fun k ↦
      cdLagrangian M y γ π lam₁ lam₂ (cdIterates M y γ π lam₁ lam₂ w₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [cdIterates_succ]
    exact cdLagrangian_cdSweep_le M y hγ π lam₁ lam₂ hpen _

/-- For `0 < γ` and nonnegative effective penalties, the objective values along cyclic coordinate
descent sweeps converge to a finite limit. -/
theorem cdIterates_obj_converges {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) (w₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ LInf : ℝ, Filter.Tendsto
      (fun k ↦ cdLagrangian M y γ π lam₁ lam₂ (cdIterates M y γ π lam₁ lam₂ w₀ k))
      Filter.atTop (nhds LInf) := by
  refine ⟨⨅ k, cdLagrangian M y γ π lam₁ lam₂ (cdIterates M y γ π lam₁ lam₂ w₀ k), ?_⟩
  refine tendsto_atTop_ciInf (cdIterates_obj_antitone M y hγ π lam₁ lam₂ hpen w₀) ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact cdLagrangian_nonneg M y hγ π lam₁ lam₂ hpen _

/-- All cyclic coordinate descent iterates remain inside the closed ball of squared radius
`2 * γ * cdLagrangian M y γ π lam₁ lam₂ w₀`. -/
theorem cdIterates_norm_sq_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) (w₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ‖cdIterates M y γ π lam₁ lam₂ w₀ k‖ ^ 2 ≤
      2 * γ * cdLagrangian M y γ π lam₁ lam₂ w₀ := by
  have h1 := ridge_term_le_cdLagrangian M y γ π lam₁ lam₂ hpen
    (cdIterates M y γ π lam₁ lam₂ w₀ k)
  have h2 := cdIterates_obj_antitone M y hγ π lam₁ lam₂ hpen w₀ (Nat.zero_le k)
  dsimp only at h2
  rw [cdIterates_zero] at h2
  have h3 : (1 / (2 * γ)) * ‖cdIterates M y γ π lam₁ lam₂ w₀ k‖ ^ 2 ≤
      cdLagrangian M y γ π lam₁ lam₂ w₀ := h1.trans h2
  have h2γ : 0 < 2 * γ := by positivity
  calc ‖cdIterates M y γ π lam₁ lam₂ w₀ k‖ ^ 2
      = (2 * γ) * ((1 / (2 * γ)) * ‖cdIterates M y γ π lam₁ lam₂ w₀ k‖ ^ 2) := by
        field_simp
    _ ≤ (2 * γ) * cdLagrangian M y γ π lam₁ lam₂ w₀ :=
        mul_le_mul_of_nonneg_left h3 h2γ.le

/-- Predicate asserting that no single-coordinate perturbation of `w` strictly reduces the
coordinate descent Lagrangian. -/
def isCoordMinimizer {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ (j : Fin m) (t : ℝ),
    cdLagrangian M y γ π lam₁ lam₂ w ≤
      cdLagrangian M y γ π lam₁ lam₂ (WithLp.toLp 2 (Function.update w.ofLp j t))

/-- Definitional unfolding lemma for `isCoordMinimizer`. -/
lemma isCoordMinimizer_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    isCoordMinimizer M y γ π lam₁ lam₂ w =
      (∀ (j : Fin m) (t : ℝ),
        cdLagrangian M y γ π lam₁ lam₂ w ≤
          cdLagrangian M y γ π lam₁ lam₂ (WithLp.toLp 2 (Function.update w.ofLp j t))) := by
  rfl

/-- Characterization of `isCoordMinimizer`. -/
@[simp]
lemma isCoordMinimizer_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {π : Fin m → ℝ} {lam₁ lam₂ : ℝ}
    {w : EuclideanSpace ℝ (Fin m)} :
    isCoordMinimizer M y γ π lam₁ lam₂ w ↔
      ∀ (j : Fin m) (t : ℝ),
        cdLagrangian M y γ π lam₁ lam₂ w ≤
          cdLagrangian M y γ π lam₁ lam₂ (WithLp.toLp 2 (Function.update w.ofLp j t)) := by
  rfl

private lemma foldl_cdCoordStep_apply_of_not_mem {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (l : List (Fin m)) (w : EuclideanSpace ℝ (Fin m)) {i : Fin m} (hi : i ∉ l) :
    (l.foldl (cdCoordStep M y γ π lam₁ lam₂) w) i = w i := by
  induction l generalizing w with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [List.foldl_cons]
    rw [ih _ hi.2, cdCoordStep_apply_ne M y γ π lam₁ lam₂ w hi.1]

private lemma foldl_cdCoordStep_eq_self_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (l : List (Fin m)) (hl : l.Nodup) (w : EuclideanSpace ℝ (Fin m)) :
    l.foldl (cdCoordStep M y γ π lam₁ lam₂) w = w ↔
      ∀ j ∈ l, cdCoordStep M y γ π lam₁ lam₂ w j = w := by
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hl
    constructor
    · intro hfix
      simp only [List.foldl_cons] at hfix
      have hj_coord : (cdCoordStep M y γ π lam₁ lam₂ w j) j = w j := by
        have h := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u j) hfix
        rwa [foldl_cdCoordStep_apply_of_not_mem M y γ π lam₁ lam₂ js _ hl.1] at h
      have hj_eq : cdCoordStep M y γ π lam₁ lam₂ w j = w := by
        ext i
        by_cases hij : i = j
        · subst hij; exact hj_coord
        · exact cdCoordStep_apply_ne M y γ π lam₁ lam₂ w hij
      rw [hj_eq] at hfix
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact hj_eq
      · exact (ih hl.2).mp hfix k hmem
    · intro hall
      simp only [List.foldl_cons]
      rw [hall j List.mem_cons_self]
      exact (ih hl.2).mpr fun k hk ↦ hall k (List.mem_cons_of_mem j hk)

/-- A vector is fixed by a full cyclic coordinate descent sweep if and only if it is fixed by
every individual coordinate step. -/
theorem cdSweep_eq_self_iff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) :
    cdSweep M y γ π lam₁ lam₂ w = w ↔
      ∀ j : Fin m, cdCoordStep M y γ π lam₁ lam₂ w j = w := by
  rw [cdSweep_def,
    foldl_cdCoordStep_eq_self_iff M y γ π lam₁ lam₂ (List.finRange m) (List.nodup_finRange m)]
  simp

/-- A simultaneous fixed point of all single-coordinate updates is a coordinatewise minimizer. -/
theorem isCoordMinimizer_of_cdCoordStep_fixed {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) {w : EuclideanSpace ℝ (Fin m)}
    (hfix : ∀ j : Fin m, cdCoordStep M y γ π lam₁ lam₂ w j = w) :
    isCoordMinimizer M y γ π lam₁ lam₂ w := by
  rw [isCoordMinimizer_iff]
  intro j t
  conv_lhs => rw [← hfix j]
  exact cdLagrangian_cdCoordStep_le_update M y hγ π lam₁ lam₂ w j (hpen j) t

/-- Any fixed point of a full cyclic coordinate descent sweep is a coordinatewise minimizer. -/
theorem isCoordMinimizer_of_cdSweep_fixed {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) {w : EuclideanSpace ℝ (Fin m)}
    (hfix : cdSweep M y γ π lam₁ lam₂ w = w) :
    isCoordMinimizer M y γ π lam₁ lam₂ w :=
  isCoordMinimizer_of_cdCoordStep_fixed M y hγ π lam₁ lam₂ hpen
    ((cdSweep_eq_self_iff M y γ π lam₁ lam₂ w).mp hfix)

private lemma cdCoordStep_eq_or_support_ssubset_of_obj_eq {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (π : Fin m → ℝ) (lam₁ lam₂ : ℝ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin m)
    (hpen : 0 ≤ lam₁ - π j * lam₂)
    (hobj : cdLagrangian M y γ π lam₁ lam₂ (cdCoordStep M y γ π lam₁ lam₂ w j) =
      cdLagrangian M y γ π lam₁ lam₂ w) :
    activeSupport (cdCoordStep M y γ π lam₁ lam₂ w j) ⊆ activeSupport w ∧
      (cdCoordStep M y γ π lam₁ lam₂ w j = w ∨
        (activeSupport (cdCoordStep M y γ π lam₁ lam₂ w j)).card < (activeSupport w).card) := by
  set t₁ := cdCoordUpdateVal M y γ π lam₁ lam₂ w j
  have hsub_eq :
      cdCoordSubproblem M y γ π lam₁ lam₂ w j t₁ =
        cdCoordSubproblem M y γ π lam₁ lam₂ w j (w j) := by
    have hdiff := cdLagrangian_update_sub M y γ π lam₁ lam₂ w j t₁ (w j)
    rw [update_self_eq, ← cdCoordStep_def] at hdiff
    linarith
  have hstep_eq_of_val : t₁ = w j → cdCoordStep M y γ π lam₁ lam₂ w j = w := fun ht ↦ by
    rw [cdCoordStep_def, show cdCoordUpdateVal M y γ π lam₁ lam₂ w j = w j from ht,
      update_self_eq]
  set wStar : ℝ := cdUnconstrainedOpt M y γ w j
  set obj0 : ℝ := (1 / 2 : ℝ) * ‖cdResidual M y w j‖ ^ 2
  set objNZ : ℝ :=
    (1 / 2 : ℝ) * ‖cdResidual M y w j - wStar • colVec M j‖ ^ 2 +
      (1 / (2 * γ)) * wStar ^ 2 + (lam₁ - π j * lam₂)
  have ht₁_def : t₁ = if objNZ < obj0 then wStar else 0 := cdCoordUpdateVal_def ..
  by_cases hcmp : objNZ < obj0
  · have ht₁ : t₁ = wStar := by rw [ht₁_def, ite_eq_left_iff.mpr fun h ↦ (h hcmp).elim]
    have hwStar_ne : wStar ≠ 0 := by
      intro h0
      have : objNZ = obj0 + (lam₁ - π j * lam₂) := by simp [objNZ, obj0, h0]
      linarith
    have hsub_t₁ : cdCoordSubproblem M y γ π lam₁ lam₂ w j t₁ = objNZ := by
      rw [ht₁, cdCoordSubproblem_def, ite_eq_left_iff.mpr (fun h ↦ (h hwStar_ne).elim), one_mul]
    have hwj_ne : w j ≠ 0 := by
      intro h0
      rw [hsub_t₁, h0, cdCoordSubproblem_def] at hsub_eq
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, zero_smul, sub_zero,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hsub_eq
      change objNZ = obj0 at hsub_eq
      linarith
    rw [hsub_t₁, cdCoordSubproblem_def, ite_eq_left_iff.mpr (fun h ↦ (h hwj_ne).elim), one_mul,
      cdCoordSubproblem_smooth_sq M y hγ w j (w j)] at hsub_eq
    have ha : 0 < (‖colVec M j‖ ^ 2 + 1 / γ) / 2 := by positivity
    have hsq : ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (w j - wStar) ^ 2 = 0 := by
      simp only [objNZ, wStar] at hsub_eq; linarith
    have hwj_eq : w j = wStar := by
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left ha.ne')]
    have hfix : cdCoordStep M y γ π lam₁ lam₂ w j = w := hstep_eq_of_val (ht₁.trans hwj_eq.symm)
    exact ⟨by rw [hfix], Or.inl hfix⟩
  · have ht₁ : t₁ = 0 := by rw [ht₁_def, ite_eq_right_iff.mpr fun h ↦ (hcmp h).elim]
    by_cases hwj : w j = 0
    · have hfix : cdCoordStep M y γ π lam₁ lam₂ w j = w := hstep_eq_of_val (ht₁.trans hwj.symm)
      exact ⟨by rw [hfix], Or.inl hfix⟩
    · have hsub : activeSupport (cdCoordStep M y γ π lam₁ lam₂ w j) ⊆ activeSupport w := by
        intro i hi
        rw [mem_activeSupport_iff] at hi ⊢
        by_cases hij : i = j
        · subst hij; rw [cdCoordStep_apply_self] at hi; exact (hi ht₁).elim
        · rwa [cdCoordStep_apply_ne M y γ π lam₁ lam₂ w hij] at hi
      have hssub : activeSupport (cdCoordStep M y γ π lam₁ lam₂ w j) ⊂ activeSupport w := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
        have hj_mem : j ∈ activeSupport w := mem_activeSupport_iff.mpr hwj
        rw [← heq, mem_activeSupport_iff, cdCoordStep_apply_self] at hj_mem
        exact hj_mem ht₁
      exact ⟨hsub, Or.inr (Finset.card_lt_card hssub)⟩

private lemma foldl_cdCoordStep_eq_self_of_obj_eq_and_card_eq {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (π : Fin m → ℝ) (lam₁ lam₂ : ℝ) (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂)
    (l : List (Fin m)) (w : EuclideanSpace ℝ (Fin m))
    (hobj : cdLagrangian M y γ π lam₁ lam₂ (l.foldl (cdCoordStep M y γ π lam₁ lam₂) w) =
      cdLagrangian M y γ π lam₁ lam₂ w) :
    activeSupport (l.foldl (cdCoordStep M y γ π lam₁ lam₂) w) ⊆ activeSupport w ∧
      ((activeSupport (l.foldl (cdCoordStep M y γ π lam₁ lam₂) w)).card =
        (activeSupport w).card →
        l.foldl (cdCoordStep M y γ π lam₁ lam₂) w = w) := by
  induction l generalizing w with
  | nil => exact ⟨Finset.Subset.rfl, fun _ ↦ rfl⟩
  | cons j js ih =>
    simp only [List.foldl_cons] at hobj ⊢
    set w₁ := cdCoordStep M y γ π lam₁ lam₂ w j
    have hle₁ := cdLagrangian_cdCoordStep_le M y hγ π lam₁ lam₂ w j (hpen j)
    have hle₂ := cdLagrangian_foldl_cdCoordStep_le M y hγ π lam₁ lam₂ hpen js w₁
    have hobj₁ : cdLagrangian M y γ π lam₁ lam₂ w₁ = cdLagrangian M y γ π lam₁ lam₂ w :=
      le_antisymm hle₁ (hobj ▸ hle₂)
    have hobj₂ :
        cdLagrangian M y γ π lam₁ lam₂ (js.foldl (cdCoordStep M y γ π lam₁ lam₂) w₁) =
          cdLagrangian M y γ π lam₁ lam₂ w₁ := by linarith
    obtain ⟨hsub₁, hstep₁⟩ :=
      cdCoordStep_eq_or_support_ssubset_of_obj_eq M y hγ π lam₁ lam₂ w j (hpen j) hobj₁
    obtain ⟨hsub₂, hcard₂⟩ := ih w₁ hobj₂
    refine ⟨hsub₂.trans hsub₁, fun hcard ↦ ?_⟩
    have hle_card₂ := Finset.card_le_card hsub₂
    have hle_card₁ : (activeSupport w₁).card ≤ (activeSupport w).card := Finset.card_le_card hsub₁
    have hw₁_eq : w₁ = w := by
      rcases hstep₁ with hfix | hlt
      · exact hfix
      · change (activeSupport w₁).card < (activeSupport w).card at hlt; omega
    exact (hcard₂ (by omega)).trans hw₁_eq

/-- If a full cyclic coordinate descent sweep leaves both the objective value and the active
support cardinality unchanged, then the point is a coordinatewise minimizer. -/
theorem isCoordMinimizer_of_cdSweep_eq_obj {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) {w : EuclideanSpace ℝ (Fin m)}
    (hobj : cdLagrangian M y γ π lam₁ lam₂ (cdSweep M y γ π lam₁ lam₂ w) =
      cdLagrangian M y γ π lam₁ lam₂ w)
    (hsupp : (activeSupport (cdSweep M y γ π lam₁ lam₂ w)).card = (activeSupport w).card) :
    isCoordMinimizer M y γ π lam₁ lam₂ w := by
  have hfix : cdSweep M y γ π lam₁ lam₂ w = w := by
    rw [cdSweep_def] at hobj hsupp ⊢
    exact (foldl_cdCoordStep_eq_self_of_obj_eq_and_card_eq M y hγ π lam₁ lam₂ hpen
      (List.finRange m) w hobj).2 hsupp
  exact isCoordMinimizer_of_cdSweep_fixed M y hγ π lam₁ lam₂ hpen hfix

private lemma smooth_quad_diff {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (w δ : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) * (‖y - M.toEuclideanLin (w + δ)‖ ^ 2 + (1 / γ) * ‖w + δ‖ ^ 2) -
        (1 / 2 : ℝ) * (‖y - M.toEuclideanLin w‖ ^ 2 + (1 / γ) * ‖w‖ ^ 2) =
      (∑ j : Fin m, (⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ + (1 / γ) * w j) * δ j) +
        (1 / 2 : ℝ) * ‖M.toEuclideanLin δ‖ ^ 2 + (1 / (2 * γ)) * ‖δ‖ ^ 2 := by
  have hlin : y - M.toEuclideanLin (w + δ) = (y - M.toEuclideanLin w) - M.toEuclideanLin δ := by
    rw [map_add]
    abel
  rw [hlin, norm_sub_sq_real, norm_add_sq_real]
  have hinner_M :
      -⟪y - M.toEuclideanLin w, M.toEuclideanLin δ⟫_ℝ =
        ∑ j : Fin m, ⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ * δ j := by
    have hneg : -(y - M.toEuclideanLin w) = M.toEuclideanLin w - y := by abel
    rw [← inner_neg_left, hneg, real_inner_comm, toEuclideanLin_eq_sum_smul_colVec, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
    ring
  have hinner_w : ⟪w, δ⟫_ℝ = ∑ j : Fin m, w j * δ j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hsum_split :
      ∑ j : Fin m, (⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ + (1 / γ) * w j) * δ j =
        (∑ j : Fin m, ⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ * δ j) +
          (1 / γ) * ∑ j : Fin m, w j * δ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_split, ← hinner_M, ← hinner_w]
  have hγ : (1 / (2 * γ)) = (1 / 2) * (1 / γ) := by
    rw [one_div_mul_one_div]
  rw [hγ]
  ring

private lemma grad_eq_mul_sub_unconstrainedOpt {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (w : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    ⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ + (1 / γ) * w j =
      (‖colVec M j‖ ^ 2 + 1 / γ) * (w j - cdUnconstrainedOpt M y γ w j) := by
  have hres : M.toEuclideanLin w - y = w j • colVec M j - cdResidual M y w j := by
    have h := residual_update_eq M y w j (w j)
    rw [update_self_eq] at h
    calc M.toEuclideanLin w - y
        = -(y - M.toEuclideanLin w) := by abel
      _ = -(cdResidual M y w j - w j • colVec M j) := by rw [h]
      _ = w j • colVec M j - cdResidual M y w j := by abel
  have ha : 0 < ‖colVec M j‖ ^ 2 + 1 / γ := by positivity
  have hopt :
      (‖colVec M j‖ ^ 2 + 1 / γ) * cdUnconstrainedOpt M y γ w j =
        ⟪colVec M j, cdResidual M y w j⟫_ℝ := by
    rw [cdUnconstrainedOpt_def]
    exact mul_div_cancel₀ _ ha.ne'
  rw [hres, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, mul_sub, hopt]
  ring

private lemma coordMinimizer_grad_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : isCoordMinimizer M y γ π lam₁ lam₂ w)
    {j : Fin m} (hj : w j ≠ 0 ∨ lam₁ - π j * lam₂ = 0) :
    ⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ + (1 / γ) * w j = 0 := by
  rw [grad_eq_mul_sub_unconstrainedOpt M y hγ w j]
  set wStar : ℝ := cdUnconstrainedOpt M y γ w j
  have ha : 0 < (‖colVec M j‖ ^ 2 + 1 / γ) / 2 := by positivity
  have hmin : ∀ t : ℝ,
      cdCoordSubproblem M y γ π lam₁ lam₂ w j (w j) ≤
        cdCoordSubproblem M y γ π lam₁ lam₂ w j t := fun t ↦ by
    have hle := (isCoordMinimizer_iff.mp hw) j t
    have hdiff := cdLagrangian_update_sub M y γ π lam₁ lam₂ w j (w j) t
    rw [update_self_eq] at hdiff
    linarith
  have hw_eq : w j = wStar := by
    by_cases hzero : wStar = 0 ∧ w j ≠ 0
    · obtain ⟨hwStar, hwj⟩ := hzero
      have hhalf : w j / 2 ≠ 0 := div_ne_zero hwj two_ne_zero
      have hle := hmin (w j / 2)
      rw [cdCoordSubproblem_def, cdCoordSubproblem_def,
        ite_eq_left_iff.mpr (fun h ↦ (h hwj).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hhalf).elim),
        cdCoordSubproblem_smooth_sq M y hγ w j (w j),
        cdCoordSubproblem_smooth_sq M y hγ w j (w j / 2)] at hle
      change _ + _ + ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (w j - wStar) ^ 2 + _ ≤
        _ + _ + ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (w j / 2 - wStar) ^ 2 + _ at hle
      rw [hwStar, sub_zero, sub_zero] at hle
      have hsq_pos : 0 < (w j) ^ 2 := sq_pos_of_ne_zero hwj
      have hcontr : 0 < ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * ((w j) ^ 2 - (w j / 2) ^ 2) :=
        mul_pos ha (by nlinarith)
      linarith
    · have hpen_eq :
          (if w j ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π j * lam₂) =
            (if wStar ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π j * lam₂) := by
        rcases hj with hwj | hpen0
        · have hwStar : wStar ≠ 0 := fun h ↦ hzero ⟨h, hwj⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hwj).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hwStar).elim)]
        · rw [hpen0, mul_zero, mul_zero]
      have hle := hmin wStar
      rw [cdCoordSubproblem_def, cdCoordSubproblem_def, hpen_eq,
        cdCoordSubproblem_smooth_sq M y hγ w j (w j),
        cdCoordSubproblem_smooth_sq M y hγ w j wStar] at hle
      change _ + _ + ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (w j - wStar) ^ 2 + _ ≤
        _ + _ + ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (wStar - wStar) ^ 2 + _ at hle
      rw [sub_self, zero_pow two_ne_zero, mul_zero] at hle
      have hsq_nonpos : ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (w j - wStar) ^ 2 ≤ 0 := by linarith
      have hsq_nonneg : 0 ≤ ((‖colVec M j‖ ^ 2 + 1 / γ) / 2) * (w j - wStar) ^ 2 := by positivity
      have h0 : (w j - wStar) ^ 2 = 0 :=
        (mul_eq_zero.mp (le_antisymm hsq_nonpos hsq_nonneg)).resolve_left ha.ne'
      linarith [sq_eq_zero_iff.mp h0]
  rw [hw_eq, sub_self, mul_zero]

/-- For `0 < γ` and nonnegative effective penalties `0 ≤ lam₁ - π i * lam₂`, every coordinatewise
minimizer of the coordinate descent Lagrangian is a local minimizer. -/
theorem isLocalMin_of_isCoordMinimizer {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hpen : ∀ i : Fin m, 0 ≤ lam₁ - π i * lam₂) {w : EuclideanSpace ℝ (Fin m)}
    (hw : isCoordMinimizer M y γ π lam₁ lam₂ w) :
    IsLocalMin (cdLagrangian M y γ π lam₁ lam₂) w := by
  let g : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ ⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ + (1 / γ) * w j
  have hg_zero : ∀ j : Fin m, w j ≠ 0 ∨ lam₁ - π j * lam₂ = 0 → g j = 0 := fun j hj ↦
    coordMinimizer_grad_zero M y hγ π lam₁ lam₂ hw hj
  let r₁ : Fin m → ℝ := fun j ↦ if w j ≠ 0 then |w j| else 1
  let r₂ : Fin m → ℝ :=
    fun j ↦ if 0 < lam₁ - π j * lam₂ then (lam₁ - π j * lam₂) / (‖g‖ + 1) else 1
  let S : Finset ℝ := insert 1 (Finset.univ.image fun j ↦ min (r₁ j) (r₂ j))
  have hS : S.Nonempty := Finset.insert_nonempty 1 _
  let r : ℝ := S.min' hS
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · norm_num
    · rcases Finset.mem_image.mp hmem with ⟨j, -, rfl⟩
      refine lt_min ?_ ?_
      · by_cases hj : w j = 0
        · simp [r₁, hj]
        · rw [show r₁ j = |w j| by simp [r₁, hj]]
          exact abs_pos.mpr hj
      · dsimp [r₂]; split_ifs with hj
        · positivity
        · norm_num
  have hr_le_r₁ : ∀ j : Fin m, r ≤ r₁ j := fun j ↦
    (Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))).trans (min_le_left _ _)
  have hr_le_r₂ : ∀ j : Fin m, r ≤ r₂ j := fun j ↦
    (Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))).trans (min_le_right _ _)
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun w' hw' ↦ ?_⟩
  set δ : EuclideanSpace ℝ (Fin m) := w' - w
  have hw'_eq : w' = w + δ := by simp [δ]
  have hδ_lt : ‖δ‖ < r := by simpa [dist_eq_norm, δ] using hw'
  have hcoord_lt : ∀ j : Fin m, |δ j| < r := fun j ↦ by
    have hle : ‖δ j‖ ≤ ‖δ‖ := PiLp.norm_apply_le δ j
    rw [Real.norm_eq_abs] at hle
    exact hle.trans_lt hδ_lt
  have hdiff :
      cdLagrangian M y γ π lam₁ lam₂ w' - cdLagrangian M y γ π lam₁ lam₂ w =
        (∑ j : Fin m, g j * δ j) + (1 / 2 : ℝ) * ‖M.toEuclideanLin δ‖ ^ 2 +
          (1 / (2 * γ)) * ‖δ‖ ^ 2 +
          ∑ j : Fin m,
            ((if w' j ≠ 0 then (1 : ℝ) else 0) - (if w j ≠ 0 then (1 : ℝ) else 0)) *
              (lam₁ - π j * lam₂) := by
    rw [cdLagrangian_def, cdLagrangian_def, hw'_eq]
    have hq := smooth_quad_diff M y γ w δ
    have hpen_diff :
        (∑ j : Fin m, (if (w + δ) j ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π j * lam₂)) -
            (∑ j : Fin m, (if w j ≠ 0 then (1 : ℝ) else 0) * (lam₁ - π j * lam₂)) =
          ∑ j : Fin m,
            ((if (w + δ) j ≠ 0 then (1 : ℝ) else 0) - (if w j ≠ 0 then (1 : ℝ) else 0)) *
              (lam₁ - π j * lam₂) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hg_coord :
        ∑ j : Fin m, (⟪colVec M j, M.toEuclideanLin w - y⟫_ℝ + (1 / γ) * w j) * δ j =
          ∑ j : Fin m, g j * δ j := rfl
    rw [hg_coord] at hq
    linarith
  have hquad_nonneg :
      0 ≤ (1 / 2 : ℝ) * ‖M.toEuclideanLin δ‖ ^ 2 + (1 / (2 * γ)) * ‖δ‖ ^ 2 := by positivity
  have hΔp_nonneg : ∀ j : Fin m,
      0 ≤ ((if w' j ≠ 0 then (1 : ℝ) else 0) - (if w j ≠ 0 then (1 : ℝ) else 0)) *
        (lam₁ - π j * lam₂) := by
    intro j
    by_cases hwj : w j = 0
    · simp only [hwj, ne_eq, not_true_eq_false, ↓reduceIte, sub_zero]
      by_cases hw'j : w' j = 0
      · simp [hw'j]
      · simp [hw'j, hpen j]
    · have hr₁_eq : r₁ j = |w j| := by simp [r₁, hwj]
      have hw'j_ne : w' j ≠ 0 := by
        intro h0
        have hlt := (hcoord_lt j).trans_le (hr₁_eq ▸ hr_le_r₁ j)
        have hδj : δ j = -w j := by simp [δ, h0]
        rw [hδj, abs_neg] at hlt
        exact lt_irrefl _ hlt
      simp [hwj, hw'j_ne]
  by_cases hcase : ∀ j : Fin m, (w j = 0 ∧ 0 < lam₁ - π j * lam₂) → δ j = 0
  · have hlin_zero : ∑ j : Fin m, g j * δ j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : w j ≠ 0 ∨ lam₁ - π j * lam₂ = 0
      · rw [hg_zero j hj, zero_mul]
      · push Not at hj
        have hpos : 0 < lam₁ - π j * lam₂ := lt_of_le_of_ne (hpen j) (Ne.symm hj.2)
        rw [hcase j ⟨hj.1, hpos⟩, mul_zero]
    have hpen_nonneg :
        0 ≤ ∑ j : Fin m,
          ((if w' j ≠ 0 then (1 : ℝ) else 0) - (if w j ≠ 0 then (1 : ℝ) else 0)) *
            (lam₁ - π j * lam₂) := Finset.sum_nonneg fun j _ ↦ hΔp_nonneg j
    linarith
  · push Not at hcase
    obtain ⟨j₀, ⟨hwj₀, hpen₀⟩, hδj₀⟩ := hcase
    have hw'j₀ : w' j₀ ≠ 0 := by
      rw [hw'_eq]
      simpa [hwj₀] using hδj₀
    have hpen_ge :
        lam₁ - π j₀ * lam₂ ≤
          ∑ j : Fin m,
            ((if w' j ≠ 0 then (1 : ℝ) else 0) - (if w j ≠ 0 then (1 : ℝ) else 0)) *
              (lam₁ - π j * lam₂) := by
      have hsingle := Finset.single_le_sum (fun j _ ↦ hΔp_nonneg j) (Finset.mem_univ j₀)
      simpa [hwj₀, hw'j₀] using hsingle
    have hinner_eq : ∑ j : Fin m, g j * δ j = ⟪g, δ⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    have hcs : |∑ j : Fin m, g j * δ j| ≤ ‖g‖ * ‖δ‖ := by
      rw [hinner_eq]
      exact abs_real_inner_le_norm g δ
    have hr₂_eq : r₂ j₀ = (lam₁ - π j₀ * lam₂) / (‖g‖ + 1) := by
      dsimp only [r₂]
      exact ite_eq_left_iff.mpr fun h ↦ (h hpen₀).elim
    have hg1 : 0 < ‖g‖ + 1 := by positivity
    have hbound : ‖g‖ * ‖δ‖ < lam₁ - π j₀ * lam₂ := by
      have h1 : ‖g‖ * ‖δ‖ ≤ (‖g‖ + 1) * ‖δ‖ := by
        have hδ0 : 0 ≤ ‖δ‖ := norm_nonneg δ
        linarith
      have h2 : (‖g‖ + 1) * ‖δ‖ < (‖g‖ + 1) * ((lam₁ - π j₀ * lam₂) / (‖g‖ + 1)) :=
        mul_lt_mul_of_pos_left (hδ_lt.trans_le (hr₂_eq ▸ hr_le_r₂ j₀)) hg1
      rw [mul_div_cancel₀ _ hg1.ne'] at h2
      exact h1.trans_lt h2
    have hlin_gt : -(lam₁ - π j₀ * lam₂) < ∑ j : Fin m, g j * δ j := by
      linarith [(abs_le.mp hcs).1]
    linarith

end CyclicSweepsAndLocalOptimality

/-! ### Negative Effective Penalty Counterexample -/

section NegativePenaltyCounterexample

private lemma counterexample_lagrangian_eval (w : EuclideanSpace ℝ (Fin 1)) :
    cdLagrangian (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 1 (fun _ ↦ 1) 0 1 w =
      (w 0) ^ 2 - (if w 0 ≠ 0 then (1 : ℝ) else 0) := by
  rw [cdLagrangian_def]
  have hM : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)).toEuclideanLin w = w := by
    rw [toEuclideanLin_eq_sum_smul_colVec]
    ext i
    fin_cases i
    simp [colVec_apply]
  rw [hM, zero_sub, norm_neg, norm_sq_euclidean]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, div_one, one_mul,
    zero_sub]
  ring

private lemma counterexample_subproblem_eval (t : ℝ) :
    cdCoordSubproblem (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 1 (fun _ ↦ 1) 0 1 0 0 t =
      t ^ 2 - (if t ≠ 0 then (1 : ℝ) else 0) := by
  rw [cdCoordSubproblem_def, cdResidual_def]
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [herase, Finset.sum_empty, sub_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hcol : ‖colVec (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean]
    simp [colVec_apply]
  rw [hcol]
  ring

/-- When `lam₁ - π i * lam₂ < 0` (even with `0 < γ`, `π i ∈ [0, 1]`, and `0 ≤ lam₁, lam₂`), the
coordinate descent Lagrangian can fail to admit any local minimum anywhere in `ℝ^m`. -/
theorem cd_negative_penalty_no_local_min (w : EuclideanSpace ℝ (Fin 1)) :
    ¬ IsLocalMin
      (cdLagrangian (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 1 (fun _ ↦ 1) 0 1) w := by
  intro hmin
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨r, hr_pos, hr⟩ := hmin
  by_cases hw0 : w 0 = 0
  · set t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have ht_lt_r : t < r := (min_le_left _ _).trans_lt (by linarith)
    have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
    let w' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ t
    have hdist : dist w' w < r := by
      have hsq : ‖w' - w‖ ^ 2 = t ^ 2 := by
        rw [norm_sq_euclidean]
        simp [w', hw0]
      have hnorm : ‖w' - w‖ = t := by
        nlinarith [norm_nonneg (w' - w)]
      rwa [dist_eq_norm, hnorm]
    have hle := hr hdist
    rw [counterexample_lagrangian_eval, counterexample_lagrangian_eval] at hle
    have hw'0 : w' 0 = t := rfl
    rw [hw0, hw'0] at hle
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_pow two_ne_zero, sub_zero,
      ite_eq_left_iff.mpr (fun h ↦ (h ht_ne).elim)] at hle
    nlinarith
  · set θ : ℝ := min (1 / 2) (r / (2 * |w 0|))
    have habs_pos : 0 < |w 0| := abs_pos.mpr hw0
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
    have hθ_le_r : θ ≤ r / (2 * |w 0|) := min_le_right _ _
    let w' : EuclideanSpace ℝ (Fin 1) := (1 - θ) • w
    have h1θ_pos : 0 < 1 - θ := by linarith
    have hw'0_ne : w' 0 ≠ 0 := by
      simp only [w', PiLp.smul_apply, smul_eq_mul]
      exact mul_ne_zero h1θ_pos.ne' hw0
    have hnorm_w : ‖w‖ = |w 0| := by
      have hsq : ‖w‖ ^ 2 = |w 0| ^ 2 := by
        rw [norm_sq_euclidean, sq_abs]
        simp
      nlinarith [norm_nonneg w, abs_nonneg (w 0)]
    have hdist : dist w' w < r := by
      have hsub : w' - w = (-θ) • w := by
        simp only [w', sub_smul, one_smul, neg_smul]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hθ_pos, hnorm_w]
      calc θ * |w 0|
          ≤ (r / (2 * |w 0|)) * |w 0| := mul_le_mul_of_nonneg_right hθ_le_r habs_pos.le
        _ = r / 2 := by field_simp
        _ < r := by linarith
    have hle := hr hdist
    rw [counterexample_lagrangian_eval, counterexample_lagrangian_eval,
      ite_eq_left_iff.mpr (fun h ↦ (h hw0).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hw'0_ne).elim)] at hle
    have hw'0 : w' 0 = (1 - θ) * w 0 := rfl
    rw [hw'0, mul_pow] at hle
    have hsq_pos : 0 < (w 0) ^ 2 := sq_pos_of_ne_zero hw0
    have hfactor : (1 - θ) ^ 2 < 1 := by nlinarith
    nlinarith

/-- In the same negative-penalty instance, the one-dimensional coordinate subproblem at `w = 0`
has no global minimizer over `ℝ`. -/
theorem cd_negative_penalty_subproblem_no_min (t : ℝ) :
    ∃ t' : ℝ,
      cdCoordSubproblem (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 1 (fun _ ↦ 1) 0 1 0 0 t' <
        cdCoordSubproblem (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 1 (fun _ ↦ 1) 0 1 0 0 t := by
  by_cases ht : t = 0
  · refine ⟨1 / 2, ?_⟩
    rw [counterexample_subproblem_eval, counterexample_subproblem_eval, ht]
    norm_num
  · refine ⟨t / 2, ?_⟩
    have hhalf : t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
    rw [counterexample_subproblem_eval, counterexample_subproblem_eval,
      ite_eq_left_iff.mpr (fun h ↦ (h hhalf).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)]
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    nlinarith

end NegativePenaltyCounterexample

end

end Papers.arxiv_2506_08030
