module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Stella, Dario Bauso, Franco
   Blanchini, and Patrizio Colaneri, "Characterization of Invariance, Periodic Solutions and
   Optimization of Dynamic Financial Networks", arXiv:2501.12156 (v1),
   https://arxiv.org/abs/2501.12156. Original paper copyright (c) 2025 Leonardo Stella, Dario
   Bauso, Franco Blanchini, and Patrizio Colaneri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_12156.Invariance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dynamic Financial Networks: Planar Phase Portrait and Uncertain Cross-Holdings

This module formalizes Example 1 and Subsection IV-A (The Uncertain Case) of the source paper,
covering the planar four-quadrant phase portrait with invariant rectangles in quadrants 2 and 4,
and the time-varying uncertain cross-holding system $x(t + 1) = C(t) x(t) + r$ with entrywise
bounds $C^- \le C(t) \le C^+$.

## Main declarations

* `Papers.arxiv_2501_12156.ex1C`, `Papers.arxiv_2501_12156.ex1D`,
  `Papers.arxiv_2501_12156.ex1p`, `Papers.arxiv_2501_12156.ex1β`,
  `Papers.arxiv_2501_12156.ex1UbarV`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_zero`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_one`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_two`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_three`,
  `Papers.arxiv_2501_12156.ex1_quadrant_one_invariant`,
  `Papers.arxiv_2501_12156.ex1_quadrant_three_invariant`,
  `Papers.arxiv_2501_12156.ex1_quadrant_two_rect_invariant`,
  `Papers.arxiv_2501_12156.ex1_quadrant_four_rect_invariant`: planar two-organization example.
* `Papers.arxiv_2501_12156.uncertainTraj`,
  `Papers.arxiv_2501_12156.IsAdmissibleMatrixSeq`,
  `Papers.arxiv_2501_12156.healthyInvariantSet`,
  `Papers.arxiv_2501_12156.robustHealthyInvariantSet`: time-varying uncertain cross-holding
  system and robust invariant sets.
* `Papers.arxiv_2501_12156.theorem6_robust_invariant_eq`,
  `Papers.arxiv_2501_12156.theorem6_traj_sandwich`,
  `Papers.arxiv_2501_12156.theorem6_asymptotic_hypercube`,
  `Papers.arxiv_2501_12156.theorem6_asymptotic_hypercube_liminf_limsup`,
  `Papers.arxiv_2501_12156.theorem6_last_hope_set`: equality $\mathcal{R} = \mathcal{P}^-$,
  trajectory sandwiching and asymptotic convergence to the hypercube
  $[\bar{x}^-, \bar{x}^+]$, and failure characterization outside the last-hope set
  $\mathcal{P}^+$.

## Source correspondence

* Section IV (Example 1, lines 771–785):
  `Papers.arxiv_2501_12156.ex1C`, `Papers.arxiv_2501_12156.ex1D`,
  `Papers.arxiv_2501_12156.ex1p`, `Papers.arxiv_2501_12156.ex1β`,
  `Papers.arxiv_2501_12156.ex1UbarV`,
  `Papers.arxiv_2501_12156.ex1C_isCrossHoldingMatrix`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_zero`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_one`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_two`,
  `Papers.arxiv_2501_12156.ex1_orthantEquilibriumV_three`,
  `Papers.arxiv_2501_12156.ex1_quadrant_one_invariant`,
  `Papers.arxiv_2501_12156.ex1_quadrant_three_invariant`,
  `Papers.arxiv_2501_12156.ex1_quadrant_two_rect_invariant`,
  `Papers.arxiv_2501_12156.ex1_quadrant_four_rect_invariant`.
* Subsection IV-A (The Uncertain Case, Eq. (11), Theorem 6, lines 789–865):
  `Papers.arxiv_2501_12156.uncertainTraj`,
  `Papers.arxiv_2501_12156.IsAdmissibleMatrixSeq`,
  `Papers.arxiv_2501_12156.healthyInvariantSet`,
  `Papers.arxiv_2501_12156.robustHealthyInvariantSet`,
  `Papers.arxiv_2501_12156.theorem6_robust_invariant_eq`,
  `Papers.arxiv_2501_12156.theorem6_traj_sandwich`,
  `Papers.arxiv_2501_12156.theorem6_asymptotic_hypercube`,
  `Papers.arxiv_2501_12156.theorem6_asymptotic_hypercube_liminf_limsup`,
  `Papers.arxiv_2501_12156.theorem6_last_hope_set`.

## Formalization Notes

* In Subsection IV-A, Eq. (11) writes $0 < c_{ij}^- \le c_{ij}(t) \le c_{ij}^+$; the formalization
  only requires $0 \le C^-_{ij}$, which strictly generalizes the model and accommodates
  cross-holding matrices ($C^-_{ii} = 0$). Additionally, the prose preceding Theorem 6 swaps the
  labels $C^+$ and $C^-$ and item 3 refers to $\mathcal{P}^+$ as a robust invariant set rather than
  the invariant set of the upper extremal system $x(t + 1) = C^+ x(t) + r$; the formalization uses
  the mathematically intended definitions ($C^-$ lower bound, $C^+$ upper bound,
  `healthyInvariantSet Cplus r`). Item 2 is formalized in both the $\varepsilon$-$T$ neighborhood
  form (`theorem6_asymptotic_hypercube`) and the literal $\liminf$/$\limsup$ form
  (`theorem6_asymptotic_hypercube_liminf_limsup`).
-/

public section

namespace Papers.arxiv_2501_12156

open Matrix BigOperators


/-- Cross-holding matrix $C = \begin{bmatrix} 0 & 1/2 \\ 1/2 & 0 \end{bmatrix}$ of the planar
two-organization example. -/
noncomputable def ex1C : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]]

/-- Asset-holding matrix $D = \begin{bmatrix} 1/2 & 1/4 \\ 1/4 & 1/2 \end{bmatrix}$ of the planar
two-organization example. -/
noncomputable def ex1D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), (1 / 4 : ℝ)], ![(1 / 4 : ℝ), (1 / 2 : ℝ)]]

/-- Primitive asset price vector $p = 4 \mathbb{1}_2$ of the planar two-organization example. -/
def ex1p : Fin 2 → ℝ := (4 : ℝ) • oneVec 2

/-- Failure cost vector $\beta = \mathbb{1}_2$ of the planar two-organization example. -/
def ex1β : Fin 2 → ℝ := oneVec 2

/-- Failure threshold vector $\underline{V} = 5 \mathbb{1}_2$ of the planar two-organization
example. -/
def ex1UbarV : Fin 2 → ℝ := (5 : ℝ) • oneVec 2

/-- The planar example matrix `ex1C` is a valid cross-holding matrix. -/
theorem ex1C_isCrossHoldingMatrix : IsCrossHoldingMatrix ex1C := by
  rw [isCrossHoldingMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ex1C]
  · fin_cases i <;> norm_num [ex1C]
  · fin_cases j <;> norm_num [ex1C, Fin.sum_univ_two]

/-- The primitive asset return vector in the planar example is $D p = [3, 3]^\top$. -/
theorem ex1D_mulVec_ex1p : ex1D *ᵥ ex1p = ![3, 3] := by
  ext i
  fin_cases i <;> norm_num [ex1D, ex1p, mulVec, dotProduct, Fin.sum_univ_two]

/-- The shifted drift vector in the planar example is
$r = (C - I_2)\underline{V} + D p = [1/2, 1/2]^\top$. -/
theorem ex1_driftVec_eq : driftVec ex1C ex1D ex1p ex1UbarV = ![(1 / 2 : ℝ), (1 / 2 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [driftVec_apply, ex1C, ex1D, ex1p, ex1UbarV, mulVec, dotProduct, Fin.sum_univ_two]

/-- In quadrant 1 ($k = 0$), the planar example equilibrium is
$\overline{V}^{[0]} = [6, 6]^\top$. -/
theorem ex1_orthantEquilibriumV_zero :
    orthantEquilibriumV ex1C ex1D ex1p ex1β 0 = ![6, 6] := by
  apply mulVec_one_sub_injective ex1C_isCrossHoldingMatrix
  rw [one_sub_mulVec_orthantEquilibriumV ex1C_isCrossHoldingMatrix]
  ext i
  simp only [Pi.sub_apply, sub_mulVec, one_mulVec, failureMatrix_mulVec_apply, phiVec_two_zero]
  fin_cases i <;>
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]

/-- In quadrant 4 ($k = 1$), the planar example equilibrium is
$\overline{V}^{[1]} = [16/3, 14/3]^\top$. -/
theorem ex1_orthantEquilibriumV_one :
    orthantEquilibriumV ex1C ex1D ex1p ex1β 1 = ![(16 / 3 : ℝ), (14 / 3 : ℝ)] := by
  apply mulVec_one_sub_injective ex1C_isCrossHoldingMatrix
  rw [one_sub_mulVec_orthantEquilibriumV ex1C_isCrossHoldingMatrix]
  ext i
  simp only [Pi.sub_apply, sub_mulVec, one_mulVec, failureMatrix_mulVec_apply, phiVec_two_one]
  fin_cases i <;>
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]

/-- In quadrant 2 ($k = 2$), the planar example equilibrium is
$\overline{V}^{[2]} = [14/3, 16/3]^\top$. -/
theorem ex1_orthantEquilibriumV_two :
    orthantEquilibriumV ex1C ex1D ex1p ex1β 2 = ![(14 / 3 : ℝ), (16 / 3 : ℝ)] := by
  apply mulVec_one_sub_injective ex1C_isCrossHoldingMatrix
  rw [one_sub_mulVec_orthantEquilibriumV ex1C_isCrossHoldingMatrix]
  ext i
  simp only [Pi.sub_apply, sub_mulVec, one_mulVec, failureMatrix_mulVec_apply, phiVec_two_two]
  fin_cases i <;>
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]

/-- In quadrant 3 ($k = 3$), the planar example equilibrium is
$\overline{V}^{[3]} = [4, 4]^\top$. -/
theorem ex1_orthantEquilibriumV_three :
    orthantEquilibriumV ex1C ex1D ex1p ex1β 3 = ![4, 4] := by
  apply mulVec_one_sub_injective ex1C_isCrossHoldingMatrix
  rw [one_sub_mulVec_orthantEquilibriumV ex1C_isCrossHoldingMatrix]
  ext i
  simp only [Pi.sub_apply, sub_mulVec, one_mulVec, failureMatrix_mulVec_apply, phiVec_two_three]
  fin_cases i <;>
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]

/-- The first quadrant ($k = 0$, $x \ge 0$) is forward-invariant in the planar example. -/
theorem ex1_quadrant_one_invariant :
    IsForwardInvariantX ex1C (driftVec ex1C ex1D ex1p ex1UbarV) ex1β (closedOrthant 2 0) := by
  rw [theorem2_orthant_zero_invariant_iff ex1C_isCrossHoldingMatrix.nonneg,
    ← driftVec_def, ex1_driftVec_eq]
  intro i
  fin_cases i <;> norm_num

/-- The third quadrant ($k = 3$, $x < 0$) is forward-invariant in the planar example. -/
theorem ex1_quadrant_three_invariant :
    IsForwardInvariantX ex1C (driftVec ex1C ex1D ex1p ex1UbarV) ex1β (switchOrthant 2 3) := by
  refine (theorem3_orthant_neg_invariant_of_lt_beta ex1C_isCrossHoldingMatrix.nonneg
    ex1D ex1p ex1β ex1UbarV ?_).1
  rw [← driftVec_def, ex1_driftVec_eq]
  intro i
  fin_cases i <;> norm_num [ex1β]

/-- In quadrant 2 ($k = 2$) of the planar example, the open rectangle
$\{V \in \mathbb{R}^2 \mid 4 < V_1 < 5 \text{ and } 5 < V_2 < 6\}$ is forward-invariant under the
equity dynamics. -/
theorem ex1_quadrant_two_rect_invariant :
    IsForwardInvariantV ex1C ex1D ex1p ex1β ex1UbarV
      {V | 4 < V 0 ∧ V 0 < 5 ∧ 5 < V 1 ∧ V 1 < 6} := by
  rw [isForwardInvariantV_iff]
  rintro V ⟨hV0_gt, hV0_lt, hV1_gt, hV1_lt⟩
  have hphi0 : phi (V - ex1UbarV) 0 = 1 := by
    rw [phi_apply]
    have hneg : (V - ex1UbarV) 0 < 0 := by
      simp only [Pi.sub_apply, ex1UbarV, Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one]
      linarith
    split_ifs; rfl
  have hphi1 : phi (V - ex1UbarV) 1 = 0 := by
    rw [phi_apply]
    have hnonneg : ¬ (V - ex1UbarV) 1 < 0 := by
      simp only [Pi.sub_apply, ex1UbarV, Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one]
      linarith
    split_ifs; rfl
  have hstep0 : equityStep ex1C ex1D ex1p ex1β ex1UbarV V 0 = (1 / 2 : ℝ) * V 1 + 2 := by
    rw [equityStep_apply, hphi0]
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hstep1 : equityStep ex1C ex1D ex1p ex1β ex1UbarV V 1 = (1 / 2 : ℝ) * V 0 + 3 := by
    rw [equityStep_apply, hphi1]
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Set.mem_ofPred_eq, hstep0, hstep1]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- In quadrant 4 ($k = 1$) of the planar example, the open rectangle
$\{V \in \mathbb{R}^2 \mid 5 < V_1 < 6 \text{ and } 4 < V_2 < 5\}$ is forward-invariant under the
equity dynamics. -/
theorem ex1_quadrant_four_rect_invariant :
    IsForwardInvariantV ex1C ex1D ex1p ex1β ex1UbarV
      {V | 5 < V 0 ∧ V 0 < 6 ∧ 4 < V 1 ∧ V 1 < 5} := by
  rw [isForwardInvariantV_iff]
  rintro V ⟨hV0_gt, hV0_lt, hV1_gt, hV1_lt⟩
  have hphi0 : phi (V - ex1UbarV) 0 = 0 := by
    rw [phi_apply]
    have hnonneg : ¬ (V - ex1UbarV) 0 < 0 := by
      simp only [Pi.sub_apply, ex1UbarV, Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one]
      linarith
    split_ifs; rfl
  have hphi1 : phi (V - ex1UbarV) 1 = 1 := by
    rw [phi_apply]
    have hneg : (V - ex1UbarV) 1 < 0 := by
      simp only [Pi.sub_apply, ex1UbarV, Pi.smul_apply, oneVec_apply, smul_eq_mul, mul_one]
      linarith
    split_ifs; rfl
  have hstep0 : equityStep ex1C ex1D ex1p ex1β ex1UbarV V 0 = (1 / 2 : ℝ) * V 1 + 3 := by
    rw [equityStep_apply, hphi0]
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]
  have hstep1 : equityStep ex1C ex1D ex1p ex1β ex1UbarV V 1 = (1 / 2 : ℝ) * V 0 + 2 := by
    rw [equityStep_apply, hphi1]
    norm_num [ex1C, ex1D, ex1p, ex1β, mulVec, dotProduct, Fin.sum_univ_two]; ring
  simp only [Set.mem_ofPred_eq, hstep0, hstep1]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Subsection IV-A: The Uncertain Case -/

/-- Trajectory $x(t)$ of the time-varying uncertain linear system
$x(t + 1) = C(t) x(t) + r$ in the healthy orthant starting from $x(0) = x_0$. -/
def uncertainTraj {n : ℕ} (Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (r x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => Cseq t *ᵥ uncertainTraj Cseq r x₀ t + r

@[simp, grind =]
theorem uncertainTraj_zero {n : ℕ} (Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (r x₀ : Fin n → ℝ) :
    uncertainTraj Cseq r x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem uncertainTraj_succ {n : ℕ} (Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (r x₀ : Fin n → ℝ) (t : ℕ) :
    uncertainTraj Cseq r x₀ (t + 1) = Cseq t *ᵥ uncertainTraj Cseq r x₀ t + r := by rfl

/-- For a constant matrix sequence $C(t) \equiv C$, `uncertainTraj` coincides with the mode-$0$
affine shifted trajectory `modeTrajX C r β 0`. -/
theorem uncertainTraj_const_eq_modeTrajX_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r β x₀ : Fin n → ℝ) (t : ℕ) :
    uncertainTraj (fun _ ↦ C) r x₀ t = modeTrajX C r β 0 x₀ t := by
  induction t with
  | zero => simp
  | succ t ih => simp [modeStepX_def, ih]

/-- Closed-form representation
$x(t) = C^t(x_0 - (I_n - C)^{-1} r) + (I_n - C)^{-1} r$ for the time-invariant healthy trajectory
with cross-holding matrix $C$. -/
theorem uncertainTraj_const_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r x₀ : Fin n → ℝ) (t : ℕ) :
    uncertainTraj (fun _ ↦ C) r x₀ t =
      (C ^ t) *ᵥ (x₀ - (1 - C)⁻¹ *ᵥ r) + (1 - C)⁻¹ *ᵥ r := by
  rw [uncertainTraj_const_eq_modeTrajX_zero C r 0 x₀ t, modeTrajX_eq hC]
  simp [orthantEquilibriumX_def]

/-- For a cross-holding matrix $C$, the time-invariant healthy trajectory converges to
$\bar{x} = (I_n - C)^{-1} r$ as $t \to \infty$. -/
theorem tendsto_uncertainTraj_const_atTop {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsCrossHoldingMatrix C) (r x₀ : Fin n → ℝ) :
    Filter.Tendsto (fun t ↦ uncertainTraj (fun _ ↦ C) r x₀ t) Filter.atTop
      (nhds ((1 - C)⁻¹ *ᵥ r)) := by
  have hEq : (fun t ↦ uncertainTraj (fun _ ↦ C) r x₀ t) =
      fun t ↦ modeTrajX C r 0 0 x₀ t :=
    funext (uncertainTraj_const_eq_modeTrajX_zero C r 0 x₀)
  have horth : orthantEquilibriumX C r 0 0 = (1 - C)⁻¹ *ᵥ r := by
    simp [orthantEquilibriumX_def]
  rw [hEq, ← horth]
  exact tendsto_modeTrajX_atTop hC r 0 0 x₀

/-- A time-varying cross-holding matrix sequence $C(t)$ is admissible with respect to lower and
upper matrix bounds $C^-, C^+$ if $C^-_{ij} \le C_{ij}(t) \le C^+_{ij}$ for all $t, i, j$. -/
def IsAdmissibleMatrixSeq {n : ℕ} (Cminus Cplus : Matrix (Fin n) (Fin n) ℝ)
    (Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t i j, Cminus i j ≤ Cseq t i j ∧ Cseq t i j ≤ Cplus i j

@[grind =]
theorem isAdmissibleMatrixSeq_iff {n : ℕ} (Cminus Cplus : Matrix (Fin n) (Fin n) ℝ)
    (Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsAdmissibleMatrixSeq Cminus Cplus Cseq ↔
      ∀ t i j, Cminus i j ≤ Cseq t i j ∧ Cseq t i j ≤ Cplus i j := by rfl

theorem isAdmissibleMatrixSeq_const_left {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hble : ∀ i j, Cminus i j ≤ Cplus i j) :
    IsAdmissibleMatrixSeq Cminus Cplus (fun _ ↦ Cminus) :=
  fun _ i j ↦ ⟨le_rfl, hble i j⟩

theorem isAdmissibleMatrixSeq_const_right {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hble : ∀ i j, Cminus i j ≤ Cplus i j) :
    IsAdmissibleMatrixSeq Cminus Cplus (fun _ ↦ Cplus) :=
  fun _ i j ↦ ⟨hble i j, le_rfl⟩

/-- The largest invariant set $\mathcal{P} = \{x_0 \in \mathbb{R}^n \mid \forall t,\; x(t) \ge 0\}$
inside the healthy orthant $\mathcal{X}^0$ for the time-invariant linear system
$x(t + 1) = C x(t) + r$. -/
def healthyInvariantSet {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x₀ | ∀ t, 0 ≤ uncertainTraj (fun _ ↦ C) r x₀ t}

theorem healthyInvariantSet_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) :
    healthyInvariantSet C r = {x₀ | ∀ t, 0 ≤ uncertainTraj (fun _ ↦ C) r x₀ t} := by rfl

@[simp, grind =]
theorem mem_healthyInvariantSet_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {r x₀ : Fin n → ℝ} :
    x₀ ∈ healthyInvariantSet C r ↔ ∀ t, 0 ≤ uncertainTraj (fun _ ↦ C) r x₀ t := by rfl

/-- The largest robust invariant set
$\mathcal{R} = \{x_0 \mid \forall C(\cdot) \in [C^-, C^+],\; \forall t,\; x(t) \ge 0\}$
inside the healthy orthant $\mathcal{X}^0$ for the uncertain time-varying system
$x(t + 1) = C(t) x(t) + r$. -/
def robustHealthyInvariantSet {n : ℕ} (Cminus Cplus : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x₀ | ∀ Cseq, IsAdmissibleMatrixSeq Cminus Cplus Cseq → ∀ t, 0 ≤ uncertainTraj Cseq r x₀ t}

theorem robustHealthyInvariantSet_def {n : ℕ} (Cminus Cplus : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) :
    robustHealthyInvariantSet Cminus Cplus r =
      {x₀ | ∀ Cseq, IsAdmissibleMatrixSeq Cminus Cplus Cseq →
        ∀ t, 0 ≤ uncertainTraj Cseq r x₀ t} := by rfl

@[simp, grind =]
theorem mem_robustHealthyInvariantSet_iff {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    {r x₀ : Fin n → ℝ} :
    x₀ ∈ robustHealthyInvariantSet Cminus Cplus r ↔
      ∀ Cseq, IsAdmissibleMatrixSeq Cminus Cplus Cseq →
        ∀ t, 0 ≤ uncertainTraj Cseq r x₀ t := by rfl

private lemma mulVec_le_mulVec_of_entry_le_of_nonneg {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hAB : ∀ i j, A i j ≤ B i j)
    {x : Fin n → ℝ} (hx : 0 ≤ x) :
    A *ᵥ x ≤ B *ᵥ x := fun i ↦ by
  simp only [mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hx j)

/-- For any initial state $x_0 \in \mathcal{P}^-$ and any admissible matrix sequence
$C(t) \in [C^-, C^+]$, the lower extremal trajectory $x^-(t)$ satisfies
$0 \le x^-(t) \le x(t)$ for all $t \in \mathbb{N}$. -/
theorem uncertainTraj_const_left_le {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hCminus : ∀ i j, 0 ≤ Cminus i j) {r x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ healthyInvariantSet Cminus r)
    {Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : IsAdmissibleMatrixSeq Cminus Cplus Cseq) (t : ℕ) :
    uncertainTraj (fun _ ↦ Cminus) r x₀ t ≤ uncertainTraj Cseq r x₀ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [uncertainTraj_succ, uncertainTraj_succ]
    have hnonneg_minus : 0 ≤ uncertainTraj (fun _ ↦ Cminus) r x₀ t := hx₀ t
    have hnonneg_seq : 0 ≤ uncertainTraj Cseq r x₀ t := le_trans hnonneg_minus ih
    have h1 : Cminus *ᵥ uncertainTraj (fun _ ↦ Cminus) r x₀ t ≤
        Cminus *ᵥ uncertainTraj Cseq r x₀ t :=
      mulVec_mono_of_nonneg hCminus ih
    have h2 : Cminus *ᵥ uncertainTraj Cseq r x₀ t ≤
        Cseq t *ᵥ uncertainTraj Cseq r x₀ t :=
      mulVec_le_mulVec_of_entry_le_of_nonneg (fun i j ↦ (hadm t i j).1) hnonneg_seq
    exact add_le_add (le_trans h1 h2) le_rfl

/-- If an uncertain trajectory $x(s)$ remains nonnegative for all $0 \le s < t$, then at time $t$
it is bounded above by the upper extremal trajectory $x^+(t)$. -/
theorem uncertainTraj_le_const_right_of_forall_nonneg {n : ℕ}
    {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hCplus : ∀ i j, 0 ≤ Cplus i j) (r x₀ : Fin n → ℝ)
    {Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : IsAdmissibleMatrixSeq Cminus Cplus Cseq) {t : ℕ}
    (hnonneg : ∀ s < t, 0 ≤ uncertainTraj Cseq r x₀ s) :
    uncertainTraj Cseq r x₀ t ≤ uncertainTraj (fun _ ↦ Cplus) r x₀ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [uncertainTraj_succ, uncertainTraj_succ]
    have ht_le := ih (fun s hs ↦ hnonneg s (Nat.lt_succ_of_lt hs))
    have ht_nonneg := hnonneg t (Nat.lt_succ_self t)
    have h1 : Cseq t *ᵥ uncertainTraj Cseq r x₀ t ≤
        Cplus *ᵥ uncertainTraj Cseq r x₀ t :=
      mulVec_le_mulVec_of_entry_le_of_nonneg (fun i j ↦ (hadm t i j).2) ht_nonneg
    have h2 : Cplus *ᵥ uncertainTraj Cseq r x₀ t ≤
        Cplus *ᵥ uncertainTraj (fun _ ↦ Cplus) r x₀ t :=
      mulVec_mono_of_nonneg hCplus ht_le
    exact add_le_add (le_trans h1 h2) le_rfl

/-- When $0 \le C^- \le C^+$, the largest robust invariant set $\mathcal{R}$ inside the healthy
orthant for the uncertain system $x(t + 1) = C(t) x(t) + r$ coincides with the largest invariant
set $\mathcal{P}^-$ of the lower extremal system $x(t + 1) = C^- x(t) + r$. -/
theorem theorem6_robust_invariant_eq {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hCminus : ∀ i j, 0 ≤ Cminus i j) (hble : ∀ i j, Cminus i j ≤ Cplus i j)
    (r : Fin n → ℝ) :
    robustHealthyInvariantSet Cminus Cplus r = healthyInvariantSet Cminus r := by
  ext x₀
  rw [mem_robustHealthyInvariantSet_iff, mem_healthyInvariantSet_iff]
  refine ⟨fun h ↦ h (fun _ ↦ Cminus) (isAdmissibleMatrixSeq_const_left hble),
    fun hx₀ Cseq hadm t ↦ le_trans (hx₀ t) (uncertainTraj_const_left_le hCminus hx₀ hadm t)⟩

/-- For any initial state $x_0 \in \mathcal{R}$ and any admissible matrix sequence
$C(t) \in [C^-, C^+]$, the trajectory $x(t)$ is sandwiched between the extremal trajectories:
$0 \le x^-(t) \le x(t) \le x^+(t)$ for all $t \in \mathbb{N}$. -/
theorem theorem6_traj_sandwich {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hCminus : ∀ i j, 0 ≤ Cminus i j) (hble : ∀ i j, Cminus i j ≤ Cplus i j)
    (r : Fin n → ℝ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ robustHealthyInvariantSet Cminus Cplus r)
    {Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : IsAdmissibleMatrixSeq Cminus Cplus Cseq) (t : ℕ) :
    0 ≤ uncertainTraj (fun _ ↦ Cminus) r x₀ t ∧
    uncertainTraj (fun _ ↦ Cminus) r x₀ t ≤ uncertainTraj Cseq r x₀ t ∧
    uncertainTraj Cseq r x₀ t ≤ uncertainTraj (fun _ ↦ Cplus) r x₀ t := by
  have hx₀_minus : x₀ ∈ healthyInvariantSet Cminus r := by
    rwa [← theorem6_robust_invariant_eq hCminus hble r]
  have hCplus : ∀ i j, 0 ≤ Cplus i j := fun i j ↦ le_trans (hCminus i j) (hble i j)
  refine ⟨hx₀_minus t, uncertainTraj_const_left_le hCminus hx₀_minus hadm t,
    uncertainTraj_le_const_right_of_forall_nonneg hCplus r x₀ hadm (fun s _ ↦ hx₀ Cseq hadm s)⟩

/-- For any initial state $x_0 \in \mathcal{R}$ and any admissible sequence
$C(t) \in [C^-, C^+]$ with cross-holding bounds $C^-, C^+$, the trajectory $x(t)$ converges
asymptotically to the hypercube $[\bar{x}^-, \bar{x}^+]$ where
$\bar{x}^- = (I_n - C^-)^{-1} r$ and $\bar{x}^+ = (I_n - C^+)^{-1} r$: for every $\varepsilon > 0$,
there exists $T \in \mathbb{N}$ such that
$\bar{x}^-_i - \varepsilon \le x_i(t) \le \bar{x}^+_i + \varepsilon$ for all $t \ge T$ and all
$i$. -/
theorem theorem6_asymptotic_hypercube {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hCminus : IsCrossHoldingMatrix Cminus) (hCplus : IsCrossHoldingMatrix Cplus)
    (hble : ∀ i j, Cminus i j ≤ Cplus i j) (r : Fin n → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ robustHealthyInvariantSet Cminus Cplus r)
    {Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : IsAdmissibleMatrixSeq Cminus Cplus Cseq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ i : Fin n,
      ((1 - Cminus)⁻¹ *ᵥ r) i - ε ≤ uncertainTraj Cseq r x₀ t i ∧
      uncertainTraj Cseq r x₀ t i ≤ ((1 - Cplus)⁻¹ *ᵥ r) i + ε := by
  have hlim_minus := tendsto_pi_nhds.mp (tendsto_uncertainTraj_const_atTop hCminus r x₀)
  have hlim_plus := tendsto_pi_nhds.mp (tendsto_uncertainTraj_const_atTop hCplus r x₀)
  have hev : ∀ᶠ t : ℕ in Filter.atTop, ∀ i : Fin n,
      ((1 - Cminus)⁻¹ *ᵥ r) i - ε ≤ uncertainTraj (fun _ ↦ Cminus) r x₀ t i ∧
      uncertainTraj (fun _ ↦ Cplus) r x₀ t i ≤ ((1 - Cplus)⁻¹ *ᵥ r) i + ε := by
    rw [Filter.eventually_all]
    intro i
    have h1 : ∀ᶠ t : ℕ in Filter.atTop,
        ((1 - Cminus)⁻¹ *ᵥ r) i - ε ≤ uncertainTraj (fun _ ↦ Cminus) r x₀ t i :=
      (hlim_minus i).eventually (eventually_ge_nhds (by linarith))
    have h2 : ∀ᶠ t : ℕ in Filter.atTop,
        uncertainTraj (fun _ ↦ Cplus) r x₀ t i ≤ ((1 - Cplus)⁻¹ *ᵥ r) i + ε :=
      (hlim_plus i).eventually (eventually_le_nhds (by linarith))
    exact h1.and h2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  refine ⟨T, fun t ht i ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hT t ht i
  have hsand := theorem6_traj_sandwich hCminus.nonneg hble r hx₀ hadm t
  exact ⟨le_trans hlow (hsand.2.1 i), le_trans (hsand.2.2 i) hhigh⟩

/-- Literal $\liminf$/$\limsup$ formulation of Theorem 6 item 2: for any initial state
$x_0 \in \mathcal{R}$ and any admissible sequence $C(t) \in [C^-, C^+]$ with cross-holding bounds
$C^-, C^+$, componentwise $\bar{x}^-_i \le \liminf_{t \to \infty} x_i(t)$ and
$\limsup_{t \to \infty} x_i(t) \le \bar{x}^+_i$. -/
theorem theorem6_asymptotic_hypercube_liminf_limsup {n : ℕ}
    {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hCminus : IsCrossHoldingMatrix Cminus) (hCplus : IsCrossHoldingMatrix Cplus)
    (hble : ∀ i j, Cminus i j ≤ Cplus i j) (r : Fin n → ℝ)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ robustHealthyInvariantSet Cminus Cplus r)
    {Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : IsAdmissibleMatrixSeq Cminus Cplus Cseq) (i : Fin n) :
    ((1 - Cminus)⁻¹ *ᵥ r) i ≤
      Filter.liminf (fun t ↦ uncertainTraj Cseq r x₀ t i) Filter.atTop ∧
    Filter.limsup (fun t ↦ uncertainTraj Cseq r x₀ t i) Filter.atTop ≤
      ((1 - Cplus)⁻¹ *ᵥ r) i := by
  have hlim_minus := tendsto_pi_nhds.mp (tendsto_uncertainTraj_const_atTop hCminus r x₀) i
  have hlim_plus := tendsto_pi_nhds.mp (tendsto_uncertainTraj_const_atTop hCplus r x₀) i
  obtain ⟨T₁, hT₁⟩ := theorem6_asymptotic_hypercube hCminus hCplus hble r hx₀ hadm one_pos
  have hbdd_above :
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ uncertainTraj Cseq r x₀ t i) :=
    ⟨((1 - Cplus)⁻¹ *ᵥ r) i + 1, Filter.eventually_atTop.mpr ⟨T₁, fun t ht ↦ (hT₁ t ht i).2⟩⟩
  have hbdd_below :
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun t ↦ uncertainTraj Cseq r x₀ t i) :=
    ⟨((1 - Cminus)⁻¹ *ᵥ r) i - 1, Filter.eventually_atTop.mpr ⟨T₁, fun t ht ↦ (hT₁ t ht i).1⟩⟩
  refine ⟨?_, ?_⟩
  · rw [← hlim_minus.liminf_eq]
    exact Filter.liminf_le_liminf
      (Filter.Eventually.of_forall fun t ↦
        (theorem6_traj_sandwich hCminus.nonneg hble r hx₀ hadm t).2.1 i)
      hlim_minus.isBoundedUnder_ge hbdd_above.isCoboundedUnder_ge
  · rw [← hlim_plus.limsup_eq]
    exact Filter.limsup_le_limsup
      (Filter.Eventually.of_forall fun t ↦
        (theorem6_traj_sandwich hCminus.nonneg hble r hx₀ hadm t).2.2 i)
      hbdd_below.isCoboundedUnder_le hlim_plus.isBoundedUnder_le

/-- The set $\mathcal{P}^+ = \mathrm{healthyInvariantSet}(C^+, r)$ is the last-hope set: for any
initial condition $x_0 \ge 0$ with $x_0 \notin \mathcal{P}^+$ and any admissible sequence
$C(t) \in [C^-, C^+]$, there exist a future time $t > 0$ and an organization $i$ such that
$x_i(t) < 0$. -/
theorem theorem6_last_hope_set {n : ℕ} {Cminus Cplus : Matrix (Fin n) (Fin n) ℝ}
    (hCminus : ∀ i j, 0 ≤ Cminus i j) (hble : ∀ i j, Cminus i j ≤ Cplus i j)
    (r : Fin n → ℝ) {x₀ : Fin n → ℝ} (hx₀ : 0 ≤ x₀)
    (hnot : x₀ ∉ healthyInvariantSet Cplus r)
    {Cseq : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hadm : IsAdmissibleMatrixSeq Cminus Cplus Cseq) :
    ∃ t > 0, ∃ i : Fin n, uncertainTraj Cseq r x₀ t i < 0 := by
  have hCplus : ∀ i j, 0 ≤ Cplus i j := fun i j ↦ le_trans (hCminus i j) (hble i j)
  by_contra! hnonneg
  apply hnot
  rw [mem_healthyInvariantSet_iff]
  have hall : ∀ t, 0 ≤ uncertainTraj Cseq r x₀ t := by
    intro t
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simpa using hx₀
    · exact hnonneg t hpos
  intro t
  exact le_trans (hall t)
    (uncertainTraj_le_const_right_of_forall_nonneg hCplus r x₀ hadm (fun s _ ↦ hall s))

attribute [nolint defsWithUnderscore]
  ex1C ex1D ex1p ex1β ex1UbarV uncertainTraj IsAdmissibleMatrixSeq healthyInvariantSet
  robustHealthyInvariantSet

end Papers.arxiv_2501_12156
