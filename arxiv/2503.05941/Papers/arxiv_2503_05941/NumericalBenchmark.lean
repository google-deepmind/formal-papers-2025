module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Avinash Kumar,
"Choosing Augmentation Parameters in OSQP- A New Approach based on Conjugate Directions",
arXiv:2503.05941 (v2), https://arxiv.org/abs/2503.05941v2.
Original paper copyright (c) 2025 Avinash Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2503_05941.AugmentationSelection

import Mathlib.Algebra.Order.Star.Real

/-!
# Four-Dimensional OSQP Numerical Benchmark and Cached-Direction / Conjugate-Gradient Comparison

Lean 4 formalization of the four-dimensional (`Fin 4`) box-constrained quadratic program,
offline/online augmentation parameters, active-bound Karush–Kuhn–Tucker global optimum, Euclidean
$\ell^2$ termination criterion, printed four-decimal conjugate directions, initial residual scaling,
and exact cached-conjugate-direction versus Hestenes–Stiefel conjugate-gradient trajectory
comparison from Section IV of Avinash Kumar, *Choosing Augmentation Parameters in OSQP- A New
Approach based on Conjugate Directions* (`v1.tex`,
`arXiv:2503.05941v2`):

1. **Section IV benchmark problem data and algorithmic parameters**: concrete `4 × 4` positive
   definite Hessian `kumarBenchP`, identity constraint matrix `kumarBenchA = 1`, linear cost
   `kumarBenchQ`, box bounds `kumarBenchL` and `kumarBenchU`, regularization `kumarBenchSigma =
   1 / 10000`, relaxation parameter `kumarBenchGamma = 13 / 10`, adaptive update horizon
   `kumarBenchNc = 5`, Euclidean $\ell^2$ residual tolerance `kumarBenchTol = 1 / 10000`,
   Stellato–Boyd baseline parameter `kumarBenchRhoBar = 1 / 5`, offline diagonal weights
   `kumarBenchRhoOff`, printed four-decimal search directions `kumarBenchPrintedDirs`, and initial
   primal vector `kumarBenchInitX0 = ![1, 2, 3, 4]`.
2. **Structural and parameter validity**: positive definiteness, positive semidefiniteness,
   symmetry, and determinant `kumarBenchP.det = 6` of `kumarBenchP`, parameter admissibility
   `kumarBench_bounds_and_params`, and Stellato–Boyd initialization evaluation
   `boydInitRho_kumarBench_eq` (`![1 / 5, 1 / 5, 1 / 5, 1 / 5]`) with diagonal positive
   definiteness `posDef_diagonal_boydInitRho_kumarBench`.
3. **Active-bound global optimum, strict uniqueness, and Euclidean $\ell^2$ termination**:
   unconstrained minimizer `kumarBenchUnconstrainedMin = ![0, -3 / 2, 1 / 2, -1 / 2]` and its
   lower-bound violation at coordinate `1`
   (`kumarBenchUnconstrainedMin_stationary_and_infeasible`), exact active-bound primal-dual KKT
   state `kumarBenchOptState` (`kumarBenchOptX = ![-1 / 13, -1, 5 / 13, -6 / 13]`,
   `kumarBenchOptY = ![0, -3 / 13, 0, 0]`), Euclidean $\ell^2$ norm `vecL2Norm`, strict unique
   global optimality on both the box-constrained QP and split ADMM QP, exact zero primal/dual
   residuals satisfying the $10^{-4}$ $\ell^2$ termination criterion, and fixed-point stationarity
   under `osqpIndirectStep` for every positive augmentation vector
   (`kumarBench_unique_global_opt_and_fixedPoint`).
4. **Printed four-decimal directions, initial scaling, and CG vs. cached-CD comparison**:
   linear independence `linearIndependent_kumarBenchPrintedDirs`, positive diagonal energies
   `kumarBenchPrintedDirs_diag_energy_gt`, and quantitative off-diagonal decoupling bounds
   `kumarBenchPrintedDirs_approx_decoupled` (`< 10^{-3}` and `< 3 × 10^{-4}`) on the rounded
   printed directions; exact nonzero initial residuals and positive adaptive scaling at
   `kumarBenchInitX0` (`kumarBenchInitX0_residuals_and_update`); and the conjugate-gradient online
   OSQP trajectory `osqpCgOnlineStep` / `osqpCgOnlineIter` together with exact all-iteration
   iterate and termination agreement with `osqpOnlineIter` (`osqpOnlineIter_eq_osqpCgOnlineIter`,
   `kumarBench_offline_and_cg_comparison`, `kumarBench_boydInit_cg_trajectory`).

## Main declarations

- **Concrete Section IV benchmark data and parameters**:
  `kumarBenchP`, `kumarBenchP_def`, `kumarBenchA`, `kumarBenchA_def`, `kumarBenchQ`,
  `kumarBenchQ_def`, `kumarBenchL`, `kumarBenchL_def`, `kumarBenchU`, `kumarBenchU_def`,
  `kumarBenchSigma`, `kumarBenchSigma_def`, `kumarBenchGamma`, `kumarBenchGamma_def`,
  `kumarBenchNc`, `kumarBenchNc_def`, `kumarBenchTol`, `kumarBenchTol_def`, `kumarBenchRhoBar`,
  `kumarBenchRhoBar_def`, `kumarBenchRhoOff`, `kumarBenchRhoOff_def`, `kumarBenchPrintedDirs`,
  `kumarBenchPrintedDirs_def`, `kumarBenchInitX0`, `kumarBenchInitX0_def`.
- **Structural and parameter validity**:
  `isSymm_kumarBenchP`, `posDef_kumarBenchP`, `posSemidef_kumarBenchP`,
  `det_kumarBenchP`, `kumarBench_bounds_and_params`, `kumarBenchL_lt_kumarBenchU`,
  `boydInitRho_kumarBench_eq`, `posDef_diagonal_boydInitRho_kumarBench`.
- **Active-bound global optimum, Euclidean $\ell^2$ norm, and fixed-point stationarity**:
  `kumarBenchUnconstrainedMin`, `kumarBenchUnconstrainedMin_def`,
  `mulVec_kumarBenchUnconstrainedMin_add_q`, `not_isOsqpBoxFeasible_kumarBenchUnconstrainedMin`,
  `kumarBenchUnconstrainedMin_stationary_and_infeasible`, `kumarBenchOptX`, `kumarBenchOptX_def`,
  `kumarBenchOptY`, `kumarBenchOptY_def`, `kumarBenchOptState`, `kumarBenchOptState_def`,
  `kumarBenchOptState_x`, `kumarBenchOptState_z`, `kumarBenchOptState_y`, `vecL2Norm`,
  `vecL2Norm_def`, `vecL2Norm_nonneg`, `vecL2Norm_zero`, `vecL2Norm_eq_zero_iff`,
  `isOsqpBoxFeasible_kumarBenchOptX`, `qpObj_kumarBenchOptX_lt_of_ne`,
  `osqpIndirectStep_kumarBenchOptState`, `kumarBench_unique_global_opt_and_fixedPoint`.
- **Printed directions, initial adaptive scaling, and CG vs. cached-CD comparison**:
  `kumarBenchPrintedDirs_ne_zero`, `linearIndependent_kumarBenchPrintedDirs`,
  `kumarBenchPrintedDirs_diag_energy_gt`, `kumarBenchPrintedDirs_approx_decoupled`,
  `kumarBenchInitState0`, `kumarBenchInitState0_def`, `kumarBenchInitStateBox`,
  `kumarBenchInitStateBox_def`, `kumarBenchInitX0_residuals_and_update`, `osqpCgOnlineStep`,
  `osqpCgOnlineStep_def`, `osqpCgOnlineStep_state`, `osqpCgOnlineStep_ρ`, `osqpCgOnlineIter`,
  `osqpCgOnlineIter_zero`, `osqpCgOnlineIter_succ`, `osqpOnlineIter_eq_osqpCgOnlineIter`,
  `kumarBench_offline_and_cg_comparison`, `kumarBench_boydInit_cg_trajectory`.

## Source correspondence

Anchored to `v1.tex` (`arXiv:2503.05941v2`, Section IV, lines
398–494):

- Section IV problem matrices and bounds (`\label{COP}`, lines 405–414):
  `kumarBenchP`, `kumarBenchA`, `kumarBenchQ`, `kumarBenchL`, `kumarBenchU`,
  `posDef_kumarBenchP`, `posSemidef_kumarBenchP`, `det_kumarBenchP`,
  `kumarBenchUnconstrainedMin`, `kumarBenchUnconstrainedMin_stationary_and_infeasible`,
  `kumarBenchOptX`, `kumarBenchOptY`, `kumarBenchOptState`,
  `kumarBench_unique_global_opt_and_fixedPoint`.
- Case 1 offline conjugate directions, $\varrho_{\mathrm{off}}$, and $\ell^2$ termination
  (lines 416–450): `kumarBenchSigma`, `kumarBenchGamma`, `kumarBenchNc`, `kumarBenchTol`,
  `kumarBenchRhoOff`, `kumarBenchPrintedDirs`, `kumarBench_bounds_and_params`, `vecL2Norm`,
  `linearIndependent_kumarBenchPrintedDirs`, `kumarBenchPrintedDirs_diag_energy_gt`,
  `kumarBenchPrintedDirs_approx_decoupled`.
- Case 2 Stellato–Boyd initialization with $\bar{\rho} = 0.2$ and initial condition
  $\mathbf{x}_0 = [1, 2, 3, 4]^\top$ (`\label{rho_init_boyd}`,
  lines 453–458, 482–494): `kumarBenchRhoBar`, `kumarBenchInitX0`, `boydInitRho_kumarBench_eq`,
  `posDef_diagonal_boydInitRho_kumarBench`, `kumarBenchInitState0`, `kumarBenchInitStateBox`,
  `kumarBenchInitX0_residuals_and_update`, `kumarBench_boydInit_cg_trajectory`.
- Table I comparison of Hestenes–Stiefel CG versus proposed cached-CD OSQP on
  `\label{eq_inv}` (`\label{tab:my_label}`, lines 399–403, 448–450, 460–481): `osqpCgOnlineStep`,
  `osqpCgOnlineIter`, `osqpOnlineIter_eq_osqpCgOnlineIter`,
  `kumarBench_offline_and_cg_comparison`.

## Formalization Notes

See `README.md#formalization-notes` for four-decimal rounding verification of the printed
Section IV vectors $d_1, \dots, d_4$ and $\varrho_{\mathrm{off}}$.
-/

@[expose] public section

namespace Papers.arxiv_2503_05941

open Optimization PaperLib.Optimization Matrix PaperLib.Matrix Set

/-! ### 1. Concrete Section IV Problem Data and Algorithmic Parameters (`Fin 4`) -/

section BenchmarkData

/-- Four-by-four symmetric positive-definite Hessian $P$ of the numerical benchmark QP. -/
def kumarBenchP : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![3, 1, 3, 2], ![1, 1, 2, 1], ![3, 2, 8, 4], ![2, 1, 4, 3]]
/-- Definitional expansion of `kumarBenchP`. -/
theorem kumarBenchP_def :
    kumarBenchP = Matrix.of ![![3, 1, 3, 2], ![1, 1, 2, 1], ![3, 2, 8, 4], ![2, 1, 4, 3]] := rfl

/-- Constraint matrix $A = I_4$ of the numerical benchmark quadratic program. -/
def kumarBenchA : Matrix (Fin 4) (Fin 4) ℝ := 1
/-- Definitional expansion of `kumarBenchA`. -/
theorem kumarBenchA_def : kumarBenchA = 1 := rfl
/-- Linear cost vector $\mathbf{q} = [1, 1, 1, 1]^\top$ of the numerical benchmark QP. -/
def kumarBenchQ : Fin 4 → ℝ := ![1, 1, 1, 1]
/-- Definitional expansion of `kumarBenchQ`. -/
theorem kumarBenchQ_def : kumarBenchQ = ![1, 1, 1, 1] := rfl
/-- Lower box bound vector $\mathbf{l} = [-2, -1, -3, -4]^\top$ of the numerical benchmark QP. -/
def kumarBenchL : Fin 4 → ℝ := ![-2, -1, -3, -4]
/-- Definitional expansion of `kumarBenchL`. -/
theorem kumarBenchL_def : kumarBenchL = ![-2, -1, -3, -4] := rfl
/-- Upper box bound vector $\mathbf{u} = [10, 1, 3, 0]^\top$ of the numerical benchmark QP. -/
def kumarBenchU : Fin 4 → ℝ := ![10, 1, 3, 0]
/-- Definitional expansion of `kumarBenchU`. -/
theorem kumarBenchU_def : kumarBenchU = ![10, 1, 3, 0] := rfl
/-- Primal regularization parameter $\sigma = 0.0001 = 1 / 10000$ of the numerical benchmark. -/
noncomputable def kumarBenchSigma : ℝ := 1 / 10000
/-- Definitional expansion of `kumarBenchSigma`. -/
theorem kumarBenchSigma_def : kumarBenchSigma = 1 / 10000 := rfl
/-- Over-relaxation parameter $\gamma = 1.3 = 13 / 10 \in (0, 2)$ of the numerical benchmark. -/
noncomputable def kumarBenchGamma : ℝ := 13 / 10
/-- Definitional expansion of `kumarBenchGamma`. -/
theorem kumarBenchGamma_def : kumarBenchGamma = 13 / 10 := rfl
/-- Cutoff iteration count $N_c = 5$ after which adaptive updates of $\varrho$ stop. -/
def kumarBenchNc : ℕ := 5
/-- Definitional expansion of `kumarBenchNc`. -/
theorem kumarBenchNc_def : kumarBenchNc = 5 := rfl
/-- Euclidean $\ell^2$ residual stopping tolerance $10^{-4} = 1 / 10000$ of the benchmark. -/
noncomputable def kumarBenchTol : ℝ := 1 / 10000
/-- Definitional expansion of `kumarBenchTol`. -/
theorem kumarBenchTol_def : kumarBenchTol = 1 / 10000 := rfl
/-- Scalar baseline parameter $\bar{\rho} = 0.2 = 1 / 5$ for Stellato–Boyd initialization. -/
noncomputable def kumarBenchRhoBar : ℝ := 1 / 5
/-- Definitional expansion of `kumarBenchRhoBar`. -/
theorem kumarBenchRhoBar_def : kumarBenchRhoBar = 1 / 5 := rfl

/-- Offline diagonal augmentation vector $\varrho_{\mathrm{off}} = \mathrm{diag}(0.1000, 0.1087,
0.1757, 0.1631)$ of the numerical benchmark. -/
noncomputable def kumarBenchRhoOff : Fin 4 → ℝ :=
  ![1 / 10, 1087 / 10000, 1757 / 10000, 1631 / 10000]
/-- Definitional expansion of `kumarBenchRhoOff`. -/
theorem kumarBenchRhoOff_def :
    kumarBenchRhoOff = ![1 / 10, 1087 / 10000, 1757 / 10000, 1631 / 10000] := rfl

/-- Four-decimal offline conjugate direction vectors $(\mathbf{d}_1, \mathbf{d}_2, \mathbf{d}_3,
\mathbf{d}_4)$ printed in the numerical benchmark. -/
noncomputable def kumarBenchPrintedDirs : Fin 4 → Fin 4 → ℝ :=
  ![![2605 / 10000, 25954 / 10000, 4708 / 10000, -23267 / 10000],
    ![3084 / 10000, 1520 / 10000, 3328 / 10000, 2067 / 10000],
    ![24128 / 10000, -1005 / 10000, -11522 / 10000, -1601 / 10000],
    ![-3493 / 10000, 11900 / 10000, -5754 / 10000, 7348 / 10000]]
/-- Definitional expansion of `kumarBenchPrintedDirs`. -/
theorem kumarBenchPrintedDirs_def :
    kumarBenchPrintedDirs =
      ![![2605 / 10000, 25954 / 10000, 4708 / 10000, -23267 / 10000],
        ![3084 / 10000, 1520 / 10000, 3328 / 10000, 2067 / 10000],
        ![24128 / 10000, -1005 / 10000, -11522 / 10000, -1601 / 10000],
        ![-3493 / 10000, 11900 / 10000, -5754 / 10000, 7348 / 10000]] := rfl

/-- Initial primal vector $\mathbf{x}_0 = [1, 2, 3, 4]^\top$ of the residual comparison plots. -/
def kumarBenchInitX0 : Fin 4 → ℝ := ![1, 2, 3, 4]
/-- Definitional expansion of `kumarBenchInitX0`. -/
theorem kumarBenchInitX0_def : kumarBenchInitX0 = ![1, 2, 3, 4] := rfl

end BenchmarkData

/-! ### 2. Structural and Parameter Validity Proofs -/

section StructuralValidity

/-- Symmetry (`Matrix.IsSymm`) of the benchmark Hessian `kumarBenchP`. -/
theorem isSymm_kumarBenchP : kumarBenchP.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [kumarBenchP_def]

/-- Positive definiteness (`Matrix.PosDef`) of the `4 × 4` benchmark Hessian `kumarBenchP`, proved
via $x^\top P x = (x_0 + x_1 + 2 x_2 + x_3)^2 + (x_0 + x_2 + x_3)^2 + (x_2 + x_3)^2 + x_0^2 +
2 x_2^2$. -/
theorem posDef_kumarBenchP : kumarBenchP.PosDef := by
  have hHerm : kumarBenchP.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [kumarBenchP_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (kumarBenchP *ᵥ x) =
      (x 0 + x 1 + 2 * x 2 + x 3) ^ 2 + (x 0 + x 2 + x 3) ^ 2 +
        (x 2 + x 3) ^ 2 + x 0 ^ 2 + 2 * x 2 ^ 2 := by
    simp only [kumarBenchP_def, star_trivial, dotProduct, mulVec, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hquad]; by_contra! hle
  have hnn1 := sq_nonneg (x 0 + x 1 + 2 * x 2 + x 3); have hnn2 := sq_nonneg (x 0 + x 2 + x 3)
  have hnn3 := sq_nonneg (x 2 + x 3); have hnn4 := sq_nonneg (x 0); have hnn5 := sq_nonneg (x 2)
  have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h23 : x 2 + x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h0123 : x 0 + x 1 + 2 * x 2 + x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  apply hx; ext i; fin_cases i <;>
    [change x 0 = 0; change x 1 = 0; change x 2 = 0; change x 3 = 0] <;> linarith

/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `kumarBenchP`. -/
theorem posSemidef_kumarBenchP : kumarBenchP.PosSemidef := posDef_kumarBenchP.posSemidef

/-- Exact determinant `kumarBenchP.det = 6` of the `4 × 4` benchmark Hessian. -/
theorem det_kumarBenchP : kumarBenchP.det = 6 := by
  simp only [kumarBenchP_def, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.val_zero, Fin.val_succ, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.succAbove_zero]
  norm_num [Fin.succAbove]

/-- Strict coordinatewise inequality `kumarBenchL i < kumarBenchU i` for all `i : Fin 4`. -/
theorem kumarBenchL_lt_kumarBenchU (i : Fin 4) : kumarBenchL i < kumarBenchU i := by
  fin_cases i <;> norm_num [kumarBenchL_def, kumarBenchU_def]

/-- Admissibility of the benchmark bounds and algorithmic parameters: `kumarBenchL ≤ kumarBenchU`,
`0 < kumarBenchSigma`, `kumarBenchGamma ∈ Set.Ioo 0 2`, `2 < kumarBenchNc`, `0 < kumarBenchTol`,
`0 < kumarBenchRhoBar`, and `(Matrix.diagonal kumarBenchRhoOff).PosDef`. -/
theorem kumarBench_bounds_and_params :
    kumarBenchL ≤ kumarBenchU ∧ 0 < kumarBenchSigma ∧ kumarBenchGamma ∈ Set.Ioo 0 2 ∧
      2 < kumarBenchNc ∧ 0 < kumarBenchTol ∧ 0 < kumarBenchRhoBar ∧
      (Matrix.diagonal kumarBenchRhoOff).PosDef := by
  refine ⟨fun i ↦ (kumarBenchL_lt_kumarBenchU i).le, by norm_num [kumarBenchSigma_def],
    by rw [Set.mem_Ioo]; norm_num [kumarBenchGamma_def], by decide,
    by norm_num [kumarBenchTol_def], by norm_num [kumarBenchRhoBar_def], ?_⟩
  rw [posDef_osqpAugMatrix_iff]; intro i; fin_cases i <;> norm_num [kumarBenchRhoOff_def]

/-- Because `kumarBenchL i ≠ kumarBenchU i` for every `i : Fin 4`, Stellato–Boyd initialization
`boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar` evaluates to the constant vector
`![1 / 5, 1 / 5, 1 / 5, 1 / 5]`. -/
theorem boydInitRho_kumarBench_eq :
    boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar = ![1 / 5, 1 / 5, 1 / 5, 1 / 5] := by
  ext i
  rw [boydInitRho_of_ne kumarBenchRhoBar (kumarBenchL_lt_kumarBenchU i).ne, kumarBenchRhoBar_def]
  fin_cases i <;> rfl

/-- Positive definiteness of the Stellato–Boyd diagonal augmentation matrix
`Matrix.diagonal (boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar)`. -/
theorem posDef_diagonal_boydInitRho_kumarBench :
    (Matrix.diagonal (boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar)).PosDef :=
  posDef_diagonal_boydInitRho kumarBenchL kumarBenchU (by norm_num [kumarBenchRhoBar_def])

end StructuralValidity

/-! ### 3. Active-Bound Constrained Optimum, Uniqueness, and Euclidean $\ell^2$ Termination -/

section GlobalOptimumAndTermination

/-- Exact unconstrained minimizer $\mathbf{x}_{\mathrm{unc}} = -P^{-1}\mathbf{q} =
[0, -3/2, 1/2, -1/2]^\top$ of `qpObj kumarBenchP kumarBenchQ` on `ℝ⁴`. -/
noncomputable def kumarBenchUnconstrainedMin : Fin 4 → ℝ := ![0, -3 / 2, 1 / 2, -1 / 2]
/-- Definitional expansion of `kumarBenchUnconstrainedMin`. -/
theorem kumarBenchUnconstrainedMin_def :
    kumarBenchUnconstrainedMin = ![0, -3 / 2, 1 / 2, -1 / 2] := rfl

/-- Unconstrained stationarity `kumarBenchP *ᵥ kumarBenchUnconstrainedMin + kumarBenchQ = 0`. -/
theorem mulVec_kumarBenchUnconstrainedMin_add_q :
    kumarBenchP *ᵥ kumarBenchUnconstrainedMin + kumarBenchQ = 0 := by
  ext i; fin_cases i <;>
    norm_num [kumarBenchP_def, kumarBenchQ_def, kumarBenchUnconstrainedMin_def,
      mulVec, dotProduct, Fin.sum_univ_four]

/-- Box infeasibility of the unconstrained minimizer `kumarBenchUnconstrainedMin`: coordinate `1`
equals `-3 / 2 < -1 = kumarBenchL 1`, proving that the box constraints are genuinely active. -/
theorem not_isOsqpBoxFeasible_kumarBenchUnconstrainedMin :
    ¬ IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU kumarBenchUnconstrainedMin := by
  rw [isOsqpBoxFeasible_iff_forall]
  intro h
  have h1 := (h 1).1
  norm_num [kumarBenchA_def, kumarBenchL_def, kumarBenchUnconstrainedMin_def] at h1

/-- Complete characterization of `kumarBenchUnconstrainedMin`: it satisfies `P x + q = 0`, equals
`qpUnconstrainedMin kumarBenchP kumarBenchQ`, globally minimizes `qpObj kumarBenchP kumarBenchQ`
over `Set.univ`, and violates `IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU`. -/
theorem kumarBenchUnconstrainedMin_stationary_and_infeasible :
    kumarBenchP *ᵥ kumarBenchUnconstrainedMin + kumarBenchQ = 0 ∧
      qpUnconstrainedMin kumarBenchP kumarBenchQ = kumarBenchUnconstrainedMin ∧
      IsMinOn (qpObj kumarBenchP kumarBenchQ) Set.univ kumarBenchUnconstrainedMin ∧
      ¬ IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU kumarBenchUnconstrainedMin := by
  have hstat := mulVec_kumarBenchUnconstrainedMin_add_q
  have hmin_univ : IsMinOn (qpObj kumarBenchP kumarBenchQ) Set.univ kumarBenchUnconstrainedMin := by
    intro x _
    change qpObj kumarBenchP kumarBenchQ kumarBenchUnconstrainedMin ≤
      qpObj kumarBenchP kumarBenchQ x
    have hdiff := qpObj_sub_eq isSymm_kumarBenchP kumarBenchQ kumarBenchUnconstrainedMin x
    have hgrad : kumarBenchQ + kumarBenchP *ᵥ kumarBenchUnconstrainedMin = 0 := by
      rw [add_comm, hstat]
    have hquad : 0 ≤ (x - kumarBenchUnconstrainedMin) ⬝ᵥ
        (kumarBenchP *ᵥ (x - kumarBenchUnconstrainedMin)) := by
      simpa using posSemidef_kumarBenchP.dotProduct_mulVec_nonneg (x - kumarBenchUnconstrainedMin)
    rw [hgrad, zero_dotProduct, zero_add] at hdiff
    linarith
  have heq_unc : qpUnconstrainedMin kumarBenchP kumarBenchQ = kumarBenchUnconstrainedMin :=
    (eq_qpUnconstrainedMin_of_isMin posDef_kumarBenchP hmin_univ).symm
  exact ⟨hstat, heq_unc, hmin_univ, not_isOsqpBoxFeasible_kumarBenchUnconstrainedMin⟩

/-- Exact primal global minimizer $\mathbf{x}^* = [-1/13, -1, 5/13, -6/13]^\top$ of the benchmark
box-constrained quadratic program (attaining the active lower bound $x^*_2 = l_2 = -1$). -/
noncomputable def kumarBenchOptX : Fin 4 → ℝ := ![-1 / 13, -1, 5 / 13, -6 / 13]
/-- Definitional expansion of `kumarBenchOptX`. -/
theorem kumarBenchOptX_def : kumarBenchOptX = ![-1 / 13, -1, 5 / 13, -6 / 13] := rfl

/-- Exact optimal Lagrange multiplier $\mathbf{y}^* = [0, -3/13, 0, 0]^\top$ associated with
$A \mathbf{x} = \mathbf{z}$ for the benchmark quadratic program. -/
noncomputable def kumarBenchOptY : Fin 4 → ℝ := ![0, -3 / 13, 0, 0]
/-- Definitional expansion of `kumarBenchOptY`. -/
theorem kumarBenchOptY_def : kumarBenchOptY = ![0, -3 / 13, 0, 0] := rfl

/-- Exact primal-slack-dual KKT state $(\mathbf{x}^*, \mathbf{x}^*, \mathbf{y}^*)$ of the
numerical benchmark. -/
noncomputable def kumarBenchOptState : OsqpState (Fin 4) (Fin 4) :=
  ⟨kumarBenchOptX, kumarBenchOptX, kumarBenchOptY⟩
/-- Definitional expansion of `kumarBenchOptState`. -/
theorem kumarBenchOptState_def :
    kumarBenchOptState = ⟨kumarBenchOptX, kumarBenchOptX, kumarBenchOptY⟩ := rfl
@[simp, grind =] theorem kumarBenchOptState_x : kumarBenchOptState.x = kumarBenchOptX := rfl
@[simp, grind =] theorem kumarBenchOptState_z : kumarBenchOptState.z = kumarBenchOptX := rfl
@[simp, grind =] theorem kumarBenchOptState_y : kumarBenchOptState.y = kumarBenchOptY := rfl

/-- Euclidean $\ell^2$ norm $\|\mathbf{v}\|_2 = \sqrt{\mathbf{v}^\top \mathbf{v}}$ on
`Fin n → ℝ`, used in the residual stopping criterion
$\|\mathbf{r}_{\mathrm{dual}}\|_2 < 10^{-4}$ and $\|\mathbf{r}_{\mathrm{prim}}\|_2 < 10^{-4}$. -/
noncomputable def vecL2Norm {n : ℕ} (v : Fin n → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)
/-- Definitional expansion of `vecL2Norm`. -/
theorem vecL2Norm_def {n : ℕ} (v : Fin n → ℝ) : vecL2Norm v = Real.sqrt (v ⬝ᵥ v) := rfl
/-- Nonnegativity `0 ≤ vecL2Norm v` of the Euclidean $\ell^2$ norm. -/
theorem vecL2Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecL2Norm v := Real.sqrt_nonneg _
@[simp, grind =] theorem vecL2Norm_zero {n : ℕ} : vecL2Norm (0 : Fin n → ℝ) = 0 := by
  rw [vecL2Norm_def, zero_dotProduct, Real.sqrt_zero]
@[simp, grind =] theorem vecL2Norm_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} :
    vecL2Norm v = 0 ↔ v = 0 := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  rw [vecL2Norm_def, Real.sqrt_eq_zero hnn, dotProduct_self_eq_zero]

/-- Primal box feasibility `IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU kumarBenchOptX`
with active lower bound `kumarBenchOptX 1 = kumarBenchL 1` at coordinate `1`. -/
theorem isOsqpBoxFeasible_kumarBenchOptX :
    IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU kumarBenchOptX ∧
      kumarBenchOptX 1 = kumarBenchL 1 := by
  refine ⟨?_, by norm_num [kumarBenchOptX_def, kumarBenchL_def]⟩
  rw [isOsqpBoxFeasible_iff_forall]; intro i; fin_cases i <;>
    norm_num [kumarBenchA_def, kumarBenchL_def, kumarBenchU_def, kumarBenchOptX_def]

/-- Strict global optimality of `kumarBenchOptX`: every feasible vector `x ≠ kumarBenchOptX` has
strictly larger objective value `qpObj kumarBenchP kumarBenchQ kumarBenchOptX <
qpObj kumarBenchP kumarBenchQ x`. -/
theorem qpObj_kumarBenchOptX_lt_of_ne {x : Fin 4 → ℝ}
    (hx : IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x) (hne : x ≠ kumarBenchOptX) :
    qpObj kumarBenchP kumarBenchQ kumarBenchOptX < qpObj kumarBenchP kumarBenchQ x := by
  have hdiff := qpObj_sub_eq isSymm_kumarBenchP kumarBenchQ kumarBenchOptX x
  have hgrad : kumarBenchQ + kumarBenchP *ᵥ kumarBenchOptX = ![0, 3 / 13, 0, 0] := by
    ext i; fin_cases i <;> norm_num [kumarBenchP_def, kumarBenchQ_def, kumarBenchOptX_def,
      mulVec, dotProduct, Fin.sum_univ_four]
  have hx1 : -1 ≤ x 1 := by
    simpa [kumarBenchA_def, kumarBenchL_def] using ((isOsqpBoxFeasible_iff_forall.mp hx) 1).1
  have hlin : 0 ≤ (kumarBenchQ + kumarBenchP *ᵥ kumarBenchOptX) ⬝ᵥ (x - kumarBenchOptX) := by
    rw [hgrad]
    have hdot : (![(0 : ℝ), 3 / 13, 0, 0] : Fin 4 → ℝ) ⬝ᵥ (x - kumarBenchOptX) =
        (3 / 13 : ℝ) * (x 1 + 1) := by
      simp only [kumarBenchOptX_def, dotProduct, Fin.sum_univ_four, Pi.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    rw [hdot]; linarith
  have hquad : 0 < (x - kumarBenchOptX) ⬝ᵥ (kumarBenchP *ᵥ (x - kumarBenchOptX)) := by
    simpa using posDef_kumarBenchP.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

private lemma kumarBenchOptState_residuals_zero :
    osqpPrimalResidual kumarBenchA kumarBenchOptState = 0 ∧
      osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA kumarBenchOptState = 0 := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [osqpPrimalResidual_apply, kumarBenchA_def, kumarBenchOptX_def]
  · ext i; fin_cases i <;>
      norm_num [osqpDualResidual_apply, kumarBenchP_def, kumarBenchQ_def, kumarBenchA_def,
        kumarBenchOptX_def, kumarBenchOptY_def, mulVec, dotProduct, Fin.sum_univ_four]

private lemma clampBox_kumarBenchOptState_of_nonneg {ρ : Fin 4 → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    AugmentedLagrangian.clampBox kumarBenchL kumarBenchU
      (kumarBenchOptState.z + fun i ↦ (ρ i)⁻¹ * kumarBenchOptState.y i) =
        kumarBenchOptState.z := by
  ext i
  rw [AugmentedLagrangian.clampBox_def]; dsimp only
  rw [Pi.add_apply, kumarBenchOptState_z, kumarBenchOptState_y]
  fin_cases i
  · norm_num [kumarBenchL_def, kumarBenchU_def, kumarBenchOptX_def, kumarBenchOptY_def]
  · have hinv : 0 ≤ (ρ 1)⁻¹ := inv_nonneg.mpr (hρ 1)
    have hl1 : kumarBenchL 1 = -1 := by norm_num [kumarBenchL_def]
    have hu1 : kumarBenchU 1 = 1 := by norm_num [kumarBenchU_def]
    have hx1 : kumarBenchOptX 1 = -1 := by norm_num [kumarBenchOptX_def]
    have hy1 : kumarBenchOptY 1 = -3 / 13 := by norm_num [kumarBenchOptY_def]
    change max (kumarBenchL 1) (min (kumarBenchU 1)
      (kumarBenchOptX 1 + (ρ 1)⁻¹ * kumarBenchOptY 1)) = kumarBenchOptX 1
    rw [hl1, hu1, hx1, hy1]
    have hval : (-1 : ℝ) + (ρ 1)⁻¹ * (-3 / 13) ≤ -1 := by linarith
    rw [min_eq_right (by linarith), max_eq_left hval]
  · norm_num [kumarBenchL_def, kumarBenchU_def, kumarBenchOptX_def, kumarBenchOptY_def]
  · norm_num [kumarBenchL_def, kumarBenchU_def, kumarBenchOptX_def, kumarBenchOptY_def]

private lemma osqpIndirectStep_kumarBenchOptState_of_nonneg (γ : ℝ) {ρ : Fin 4 → ℝ}
    (hρ : ∀ i, 0 ≤ ρ i) :
    osqpIndirectStep kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
      kumarBenchSigma γ ρ kumarBenchOptState = kumarBenchOptState := by
  have hσ : 0 < kumarBenchSigma := kumarBench_bounds_and_params.2.1
  have hR_pd := posDef_osqpReducedMatrix posSemidef_kumarBenchP (A := kumarBenchA) hσ hρ
  obtain ⟨hprim0, hdual0⟩ := kumarBenchOptState_residuals_zero
  have hAx : kumarBenchA *ᵥ kumarBenchOptState.x = kumarBenchOptState.z := sub_eq_zero.mp hprim0
  have hR_sol : osqpReducedMatrix kumarBenchP kumarBenchA kumarBenchSigma ρ *ᵥ
      kumarBenchOptState.x =
      osqpReducedRhs kumarBenchQ kumarBenchA kumarBenchSigma ρ kumarBenchOptState := by
    rw [osqpReducedMatrix_def, osqpReducedRhs_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_sub]
    ext i; have hi := congr_fun hdual0 i
    simp only [osqpDualResidual_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hxTilde :
      (osqpReducedMatrix kumarBenchP kumarBenchA kumarBenchSigma ρ)⁻¹ *ᵥ
        osqpReducedRhs kumarBenchQ kumarBenchA kumarBenchSigma ρ kumarBenchOptState =
        kumarBenchOptState.x :=
    ((posDef_mulVec_eq_iff_eq_inv_mulVec hR_pd kumarBenchOptState.x _).mp hR_sol).symm
  have hproj := clampBox_kumarBenchOptState_of_nonneg hρ
  have hconv_x : γ • kumarBenchOptState.x + (1 - γ) • kumarBenchOptState.x =
      kumarBenchOptState.x := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hconv_z : γ • kumarBenchOptState.z + (1 - γ) • kumarBenchOptState.z =
      kumarBenchOptState.z := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [osqpIndirectStep_def]
  change osqpRelaxProjectDual kumarBenchL kumarBenchU γ ρ kumarBenchOptState
      ((osqpReducedMatrix kumarBenchP kumarBenchA kumarBenchSigma ρ)⁻¹ *ᵥ
        osqpReducedRhs kumarBenchQ kumarBenchA kumarBenchSigma ρ kumarBenchOptState)
      (kumarBenchA *ᵥ ((osqpReducedMatrix kumarBenchP kumarBenchA kumarBenchSigma ρ)⁻¹ *ᵥ
        osqpReducedRhs kumarBenchQ kumarBenchA kumarBenchSigma ρ kumarBenchOptState)) =
    kumarBenchOptState
  rw [hxTilde, hAx]
  ext i <;>
    [rw [osqpRelaxProjectDual_x, hconv_x];
     rw [osqpRelaxProjectDual_z, hconv_z, hproj];
     (rw [osqpRelaxProjectDual_y, hconv_z, hproj]; simp only [Pi.add_apply]; ring)]

/-- Exact fixed-point stationarity of `kumarBenchOptState` under `osqpIndirectStep` for every
relaxation parameter `γ : ℝ` and every strictly positive augmentation vector `ρ : Fin 4 → ℝ`. -/
theorem osqpIndirectStep_kumarBenchOptState (γ : ℝ) {ρ : Fin 4 → ℝ} (hρ : ∀ i, 0 < ρ i) :
    osqpIndirectStep kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
      kumarBenchSigma γ ρ kumarBenchOptState = kumarBenchOptState :=
  osqpIndirectStep_kumarBenchOptState_of_nonneg γ fun i ↦ (hρ i).le

/-- Unique global optimality, Euclidean $\ell^2$ termination, and OSQP fixed-point theorem for the
four-dimensional numerical benchmark:
1. `kumarBenchOptX` is box-feasible with active lower bound `kumarBenchOptX 1 = kumarBenchL 1`;
2. `kumarBenchOptX` globally minimizes `qpObj kumarBenchP kumarBenchQ` over the feasible box with
   strict uniqueness (`qpObj ... kumarBenchOptX < qpObj ... x` for all feasible `x ≠
   kumarBenchOptX`), yielding unique global minimizers for both the primal QP and the split ADMM
   reformulation;
3. `kumarBenchOptState` has identically zero primal and dual residuals and satisfies both Euclidean
   $\ell^2$ termination bounds `< kumarBenchTol`;
4. `kumarBenchOptState` is an exact fixed point of `osqpIndirectStep` for every positive diagonal
   augmentation vector `ρ` (in particular for both `kumarBenchRhoOff` and
   `boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar`). -/
theorem kumarBench_unique_global_opt_and_fixedPoint :
    IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU kumarBenchOptX ∧
      kumarBenchOptX 1 = kumarBenchL 1 ∧
      IsMinOn (qpObj kumarBenchP kumarBenchQ)
        {x | IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x} kumarBenchOptX ∧
      (∀ x, IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x → x ≠ kumarBenchOptX →
        qpObj kumarBenchP kumarBenchQ kumarBenchOptX < qpObj kumarBenchP kumarBenchQ x) ∧
      (∃! x, IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x ∧
        IsMinOn (qpObj kumarBenchP kumarBenchQ)
          {x' | IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x'} x) ∧
      (∃! p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
        IsOsqpSplitFeasible kumarBenchA kumarBenchL kumarBenchU p.1 p.2 ∧
          IsMinOn (fun p' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ qpObj kumarBenchP kumarBenchQ p'.1)
            {p' | IsOsqpSplitFeasible kumarBenchA kumarBenchL kumarBenchU p'.1 p'.2} p) ∧
      osqpPrimalResidual kumarBenchA kumarBenchOptState = 0 ∧
      osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA kumarBenchOptState = 0 ∧
      vecL2Norm (osqpPrimalResidual kumarBenchA kumarBenchOptState) < kumarBenchTol ∧
      vecL2Norm (osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA kumarBenchOptState) <
        kumarBenchTol ∧
      (∀ ρ : Fin 4 → ℝ, (∀ i, 0 < ρ i) →
        osqpIndirectStep kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
          kumarBenchSigma kumarBenchGamma ρ kumarBenchOptState = kumarBenchOptState) ∧
      osqpIndirectStep kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
        kumarBenchSigma kumarBenchGamma kumarBenchRhoOff kumarBenchOptState =
          kumarBenchOptState ∧
      osqpIndirectStep kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
        kumarBenchSigma kumarBenchGamma (boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar)
          kumarBenchOptState = kumarBenchOptState := by
  obtain ⟨hfeas, hact⟩ := isOsqpBoxFeasible_kumarBenchOptX
  obtain ⟨hprim0, hdual0⟩ := kumarBenchOptState_residuals_zero
  have hmin : IsMinOn (qpObj kumarBenchP kumarBenchQ)
      {x | IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x} kumarBenchOptX := by
    intro x hx
    change qpObj kumarBenchP kumarBenchQ kumarBenchOptX ≤ qpObj kumarBenchP kumarBenchQ x
    rcases eq_or_ne x kumarBenchOptX with rfl | hne
    · exact le_rfl
    · exact (qpObj_kumarBenchOptX_lt_of_ne hx hne).le
  have hex_uniq : ∃! x, IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x ∧
      IsMinOn (qpObj kumarBenchP kumarBenchQ)
        {x' | IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x'} x := by
    refine ⟨kumarBenchOptX, ⟨hfeas, hmin⟩, fun x ⟨hx_feas, hx_min⟩ ↦ ?_⟩
    by_contra hne
    linarith [qpObj_kumarBenchOptX_lt_of_ne hx_feas hne,
      show qpObj kumarBenchP kumarBenchQ x ≤ qpObj kumarBenchP kumarBenchQ kumarBenchOptX from
        hx_min hfeas]
  have hsplit_uniq : ∃! p : (Fin 4 → ℝ) × (Fin 4 → ℝ),
      IsOsqpSplitFeasible kumarBenchA kumarBenchL kumarBenchU p.1 p.2 ∧
        IsMinOn (fun p' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ qpObj kumarBenchP kumarBenchQ p'.1)
          {p' | IsOsqpSplitFeasible kumarBenchA kumarBenchL kumarBenchU p'.1 p'.2} p := by
    have hAx_opt : kumarBenchA *ᵥ kumarBenchOptX = kumarBenchOptX := by
      rw [kumarBenchA_def, Matrix.one_mulVec]
    have hsplit_feas :
        IsOsqpSplitFeasible kumarBenchA kumarBenchL kumarBenchU kumarBenchOptX kumarBenchOptX :=
      ⟨hAx_opt, by simpa only [isOsqpBoxFeasible_def, hAx_opt] using hfeas⟩
    have hsplit_min :
        IsMinOn (fun p' : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ qpObj kumarBenchP kumarBenchQ p'.1)
          {p' | IsOsqpSplitFeasible kumarBenchA kumarBenchL kumarBenchU p'.1 p'.2}
            (kumarBenchOptX, kumarBenchOptX) := by
      simpa only [hAx_opt] using (isMinOn_osqpBox_iff_isMinOn_osqpSplit
        kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU kumarBenchOptX).mp hmin
    refine ⟨(kumarBenchOptX, kumarBenchOptX), ⟨hsplit_feas, hsplit_min⟩, ?_⟩
    rintro ⟨x, z⟩ ⟨⟨hxz, hz⟩, hxz_min⟩
    have hx_eq_z : z = kumarBenchA *ᵥ x := hxz.symm; subst hx_eq_z
    have hx_feas : IsOsqpBoxFeasible kumarBenchA kumarBenchL kumarBenchU x := by
      rwa [isOsqpBoxFeasible_def]
    have hx_min := (isMinOn_osqpBox_iff_isMinOn_osqpSplit
      kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU x).mpr hxz_min
    have hx_eq : x = kumarBenchOptX := hex_uniq.unique ⟨hx_feas, hx_min⟩ ⟨hfeas, hmin⟩
    rw [hx_eq, hAx_opt]
  have htol_pos : 0 < kumarBenchTol := kumarBench_bounds_and_params.2.2.2.2.1
  have hprim_tol : vecL2Norm (osqpPrimalResidual kumarBenchA kumarBenchOptState) < kumarBenchTol :=
    by rw [hprim0, vecL2Norm_zero]; exact htol_pos
  have hdual_tol :
      vecL2Norm (osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA kumarBenchOptState) <
        kumarBenchTol := by rw [hdual0, vecL2Norm_zero]; exact htol_pos
  have hρOff_pos := posDef_osqpAugMatrix_iff.mp kumarBench_bounds_and_params.2.2.2.2.2.2
  have hboyd_pos := posDef_osqpAugMatrix_iff.mp posDef_diagonal_boydInitRho_kumarBench
  exact ⟨hfeas, hact, hmin, fun _ hx hne ↦ qpObj_kumarBenchOptX_lt_of_ne hx hne, hex_uniq,
    hsplit_uniq, hprim0, hdual0, hprim_tol, hdual_tol,
    fun _ hρ ↦ osqpIndirectStep_kumarBenchOptState kumarBenchGamma hρ,
    osqpIndirectStep_kumarBenchOptState kumarBenchGamma hρOff_pos,
    osqpIndirectStep_kumarBenchOptState kumarBenchGamma hboyd_pos⟩

end GlobalOptimumAndTermination

/-! ### 4. Printed 4-Decimal Conjugate Directions and Initial Condition Analysis -/

section PrintedDirectionsAndInitialCondition

private lemma primalCoordQuad_kumarBench (u v : Fin 4 → ℝ) :
    primalCoordQuad kumarBenchP kumarBenchSigma u v =
      u ⬝ᵥ (kumarBenchP *ᵥ v) + kumarBenchSigma * (u ⬝ᵥ v) := by
  rw [primalCoordQuad_eq_dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma augCoordQuad_kumarBench (u v : Fin 4 → ℝ) :
    augCoordQuad kumarBenchA kumarBenchRhoOff u v =
      ∑ i : Fin 4, kumarBenchRhoOff i * u i * v i := by
  rw [augCoordQuad_eq_dotProduct, kumarBenchA_def, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal]; ring

/-- Every printed direction vector `kumarBenchPrintedDirs p` (`p : Fin 4`) is nonzero. -/
theorem kumarBenchPrintedDirs_ne_zero (p : Fin 4) : kumarBenchPrintedDirs p ≠ 0 := by
  fin_cases p <;>
    (intro h0; have h := congr_fun h0 0; norm_num [kumarBenchPrintedDirs_def] at h)

/-- Linear independence over `ℝ` of the four printed direction vectors `kumarBenchPrintedDirs`. -/
theorem linearIndependent_kumarBenchPrintedDirs :
    LinearIndependent ℝ kumarBenchPrintedDirs := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
  have h2 := congr_fun hc 2; have h3 := congr_fun hc 3
  simp only [kumarBenchPrintedDirs_def, Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
  intro i; fin_cases i <;>
    [change c 0 = 0; change c 1 = 0; change c 2 = 0; change c 3 = 0] <;> linarith

/-- Strict diagonal energy lower bounds for `kumarBenchPrintedDirs`: every printed direction `p`
satisfies `1 < primalCoordQuad kumarBenchP kumarBenchSigma (kumarBenchPrintedDirs p)
(kumarBenchPrintedDirs p)` and `3 / 100 < augCoordQuad kumarBenchA kumarBenchRhoOff
(kumarBenchPrintedDirs p) (kumarBenchPrintedDirs p)`. -/
theorem kumarBenchPrintedDirs_diag_energy_gt (p : Fin 4) :
    1 < primalCoordQuad kumarBenchP kumarBenchSigma
          (kumarBenchPrintedDirs p) (kumarBenchPrintedDirs p) ∧
      3 / 100 < augCoordQuad kumarBenchA kumarBenchRhoOff
          (kumarBenchPrintedDirs p) (kumarBenchPrintedDirs p) := by
  rw [primalCoordQuad_kumarBench, augCoordQuad_kumarBench]
  fin_cases p <;> constructor <;>
    norm_num [kumarBenchP_def, kumarBenchSigma_def, kumarBenchRhoOff_def,
      kumarBenchPrintedDirs_def, dotProduct, mulVec, Fin.sum_univ_four]

/-- Quantitative four-decimal rounding verification on `kumarBenchPrintedDirs`: for all `p ≠ q`,
`|primalCoordQuad kumarBenchP kumarBenchSigma (kumarBenchPrintedDirs p) (kumarBenchPrintedDirs q)|
< 1 / 1000` and `|augCoordQuad kumarBenchA kumarBenchRhoOff (kumarBenchPrintedDirs p)
(kumarBenchPrintedDirs q)| < 3 / 10000`. -/
theorem kumarBenchPrintedDirs_approx_decoupled {p q : Fin 4} (hpq : p ≠ q) :
    |primalCoordQuad kumarBenchP kumarBenchSigma
        (kumarBenchPrintedDirs p) (kumarBenchPrintedDirs q)| < 1 / 1000 ∧
      |augCoordQuad kumarBenchA kumarBenchRhoOff
        (kumarBenchPrintedDirs p) (kumarBenchPrintedDirs q)| < 3 / 10000 := by
  rw [primalCoordQuad_kumarBench, augCoordQuad_kumarBench]
  fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | (constructor <;>
    norm_num [kumarBenchP_def, kumarBenchSigma_def, kumarBenchRhoOff_def,
      kumarBenchPrintedDirs_def, dotProduct, mulVec, Fin.sum_univ_four])

/-- Zero-slack initial OSQP state `⟨kumarBenchInitX0, 0, 0⟩` at `kumarBenchInitX0`. -/
def kumarBenchInitState0 : OsqpState (Fin 4) (Fin 4) := ⟨kumarBenchInitX0, 0, 0⟩
/-- Definitional expansion of `kumarBenchInitState0`. -/
theorem kumarBenchInitState0_def : kumarBenchInitState0 = ⟨kumarBenchInitX0, 0, 0⟩ := rfl
@[simp, grind =] theorem kumarBenchInitState0_x : kumarBenchInitState0.x = kumarBenchInitX0 := rfl
@[simp, grind =] theorem kumarBenchInitState0_z : kumarBenchInitState0.z = 0 := rfl
@[simp, grind =] theorem kumarBenchInitState0_y : kumarBenchInitState0.y = 0 := rfl

/-- Box-slack initial OSQP state `⟨kumarBenchInitX0, kumarBenchL, 0⟩` at `kumarBenchInitX0`. -/
def kumarBenchInitStateBox : OsqpState (Fin 4) (Fin 4) := ⟨kumarBenchInitX0, kumarBenchL, 0⟩
/-- Definitional expansion of `kumarBenchInitStateBox`. -/
theorem kumarBenchInitStateBox_def :
    kumarBenchInitStateBox = ⟨kumarBenchInitX0, kumarBenchL, 0⟩ := rfl
@[simp, grind =] theorem kumarBenchInitStateBox_x :
    kumarBenchInitStateBox.x = kumarBenchInitX0 := rfl
@[simp, grind =] theorem kumarBenchInitStateBox_z : kumarBenchInitStateBox.z = kumarBenchL := rfl
@[simp, grind =] theorem kumarBenchInitStateBox_y : kumarBenchInitStateBox.y = 0 := rfl

private lemma norm_fin4_eq_max (v : Fin 4 → ℝ) :
    ‖v‖ = max (max |v 0| |v 1|) (max |v 2| |v 3|) := by
  refine le_antisymm ?_ (max_le (max_le (le_norm_pi_abs v 0) (le_norm_pi_abs v 1))
    (max_le (le_norm_pi_abs v 2) (le_norm_pi_abs v 3)))
  rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg (v 0))
    (le_trans (le_max_left _ _) (le_max_left _ _)))]
  intro i; fin_cases i <;> simp only [Real.norm_eq_abs] <;>
    [exact le_trans (le_max_left _ _) (le_max_left _ _);
     exact le_trans (le_max_right _ _) (le_max_left _ _);
     exact le_trans (le_max_left _ _) (le_max_right _ _);
     exact le_trans (le_max_right _ _) (le_max_right _ _)]

/-- Exact initial residual evaluation and adaptive augmentation scaling at
`kumarBenchInitX0 = ![1, 2, 3, 4]` for both `s₀ = kumarBenchInitState0` (`⟨x₀, 0, 0⟩`) and
`s₀' = kumarBenchInitStateBox` (`⟨x₀, l, 0⟩`):
- both primal and dual residuals are nonzero and strictly exceed `kumarBenchTol` in `vecL2Norm`;
- the adaptive scaling factors equal `Real.sqrt (47 / 48) > 0` and `Real.sqrt (47 / 24) > 0`;
- one step of `osqpUpdateRho` preserves diagonal positive definiteness for both `kumarBenchRhoOff`
  and `boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar`. -/
theorem kumarBenchInitX0_residuals_and_update :
    let s₀ := kumarBenchInitState0
    let s₀' := kumarBenchInitStateBox
    let ρBoyd := boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar
    osqpPrimalResidual kumarBenchA s₀ = ![1, 2, 3, 4] ∧
      osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀ = ![23, 14, 48, 29] ∧
      osqpPrimalResidual kumarBenchA s₀ ≠ 0 ∧
      osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀ ≠ 0 ∧
      kumarBenchTol < vecL2Norm (osqpPrimalResidual kumarBenchA s₀) ∧
      kumarBenchTol < vecL2Norm (osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀) ∧
      osqpAugUpdateScale kumarBenchP kumarBenchQ kumarBenchA s₀ = Real.sqrt (47 / 48) ∧
      0 < osqpAugUpdateScale kumarBenchP kumarBenchQ kumarBenchA s₀ ∧
      (Matrix.diagonal (osqpUpdateRho kumarBenchP kumarBenchQ kumarBenchA s₀
        kumarBenchRhoOff)).PosDef ∧
      (Matrix.diagonal (osqpUpdateRho kumarBenchP kumarBenchQ kumarBenchA s₀ ρBoyd)).PosDef ∧
      s₀'.z ∈ osqpBoxSet kumarBenchL kumarBenchU ∧
      osqpPrimalResidual kumarBenchA s₀' ≠ 0 ∧
      osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀' ≠ 0 ∧
      osqpAugUpdateScale kumarBenchP kumarBenchQ kumarBenchA s₀' = Real.sqrt (47 / 24) ∧
      0 < osqpAugUpdateScale kumarBenchP kumarBenchQ kumarBenchA s₀' ∧
      (Matrix.diagonal (osqpUpdateRho kumarBenchP kumarBenchQ kumarBenchA s₀'
        kumarBenchRhoOff)).PosDef ∧
      (Matrix.diagonal (osqpUpdateRho kumarBenchP kumarBenchQ kumarBenchA s₀' ρBoyd)).PosDef := by
  intro s₀ s₀' ρBoyd
  have hprim0 : osqpPrimalResidual kumarBenchA s₀ = ![1, 2, 3, 4] := by
    ext i; fin_cases i <;>
      norm_num [s₀, osqpPrimalResidual_apply, kumarBenchA_def, kumarBenchInitX0_def]
  have hdual0 : osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀ = ![23, 14, 48, 29] := by
    ext i; fin_cases i <;> norm_num [s₀, osqpDualResidual_apply, kumarBenchP_def, kumarBenchQ_def,
      kumarBenchA_def, kumarBenchInitX0_def, mulVec, dotProduct, Fin.sum_univ_four]
  have hprim0_ne : osqpPrimalResidual kumarBenchA s₀ ≠ 0 := by
    rw [hprim0]; intro h; have h0 := congr_fun h 0; norm_num at h0
  have hdual0_ne : osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀ ≠ 0 := by
    rw [hdual0]; intro h; have h0 := congr_fun h 0; norm_num at h0
  have htol_sq : kumarBenchTol = Real.sqrt ((1 / 10000 : ℝ) ^ 2) := by
    rw [kumarBenchTol_def, Real.sqrt_sq (by norm_num)]
  have hprim0_tol : kumarBenchTol < vecL2Norm (osqpPrimalResidual kumarBenchA s₀) := by
    rw [hprim0, vecL2Norm_def, htol_sq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [dotProduct, Fin.sum_univ_four])
  have hdual0_tol :
      kumarBenchTol < vecL2Norm (osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀) := by
    rw [hdual0, vecL2Norm_def, htol_sq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num [dotProduct, Fin.sum_univ_four])
  have hPx0 : kumarBenchP *ᵥ kumarBenchInitX0 = ![22, 13, 47, 28] := by
    ext i; fin_cases i <;>
      norm_num [kumarBenchP_def, kumarBenchInitX0_def, mulVec, dotProduct, Fin.sum_univ_four]
  have hscale0 : osqpAugUpdateScale kumarBenchP kumarBenchQ kumarBenchA s₀ =
      Real.sqrt (47 / 48) := by
    rw [osqpAugUpdateScale_def, hprim0, hdual0]
    change Real.sqrt ((‖![(1 : ℝ), 2, 3, 4]‖ /
        max ‖kumarBenchA *ᵥ kumarBenchInitState0.x‖ ‖kumarBenchInitState0.z‖) /
      (‖![(23 : ℝ), 14, 48, 29]‖ / max ‖kumarBenchP *ᵥ kumarBenchInitState0.x‖
        (max ‖kumarBenchAᵀ *ᵥ kumarBenchInitState0.y‖ ‖kumarBenchQ‖))) = Real.sqrt (47 / 48)
    rw [kumarBenchInitState0_x, kumarBenchInitState0_z, kumarBenchInitState0_y, hPx0,
      kumarBenchA_def, Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec,
      norm_fin4_eq_max ![(1 : ℝ), 2, 3, 4], norm_fin4_eq_max ![(23 : ℝ), 14, 48, 29],
      norm_fin4_eq_max kumarBenchInitX0, norm_zero,
      norm_fin4_eq_max ![(22 : ℝ), 13, 47, 28], norm_fin4_eq_max kumarBenchQ]
    congr 1; norm_num [kumarBenchInitX0_def, kumarBenchQ_def]
  have hρOff_pd := kumarBench_bounds_and_params.2.2.2.2.2.2
  have hboyd_pd := posDef_diagonal_boydInitRho_kumarBench
  have hprim_box : osqpPrimalResidual kumarBenchA s₀' = ![3, 3, 6, 8] := by
    ext i; fin_cases i <;> norm_num [s₀', osqpPrimalResidual_apply, kumarBenchA_def,
      kumarBenchInitX0_def, kumarBenchL_def]
  have hdual_box : osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀' = ![23, 14, 48, 29] :=
    hdual0
  have hprim_box_ne : osqpPrimalResidual kumarBenchA s₀' ≠ 0 := by
    rw [hprim_box]; intro h; have h0 := congr_fun h 0; norm_num at h0
  have hdual_box_ne : osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA s₀' ≠ 0 := hdual0_ne
  have hz_box : s₀'.z ∈ osqpBoxSet kumarBenchL kumarBenchU := by
    rw [mem_osqpBoxSet_iff]; exact ⟨le_rfl, kumarBench_bounds_and_params.1⟩
  have hscale_box : osqpAugUpdateScale kumarBenchP kumarBenchQ kumarBenchA s₀' =
      Real.sqrt (47 / 24) := by
    rw [osqpAugUpdateScale_def, hprim_box, hdual_box]
    change Real.sqrt ((‖![(3 : ℝ), 3, 6, 8]‖ /
        max ‖kumarBenchA *ᵥ kumarBenchInitStateBox.x‖ ‖kumarBenchInitStateBox.z‖) /
      (‖![(23 : ℝ), 14, 48, 29]‖ / max ‖kumarBenchP *ᵥ kumarBenchInitStateBox.x‖
        (max ‖kumarBenchAᵀ *ᵥ kumarBenchInitStateBox.y‖ ‖kumarBenchQ‖))) = Real.sqrt (47 / 24)
    rw [kumarBenchInitStateBox_x, kumarBenchInitStateBox_z, kumarBenchInitStateBox_y, hPx0,
      kumarBenchA_def, Matrix.transpose_one, Matrix.one_mulVec, Matrix.one_mulVec,
      norm_fin4_eq_max ![(3 : ℝ), 3, 6, 8], norm_fin4_eq_max ![(23 : ℝ), 14, 48, 29],
      norm_fin4_eq_max kumarBenchInitX0, norm_fin4_eq_max kumarBenchL,
      norm_fin4_eq_max ![(22 : ℝ), 13, 47, 28], norm_zero, norm_fin4_eq_max kumarBenchQ]
    congr 1; norm_num [kumarBenchInitX0_def, kumarBenchL_def, kumarBenchQ_def]
  exact ⟨hprim0, hdual0, hprim0_ne, hdual0_ne, hprim0_tol, hdual0_tol, hscale0,
    osqpAugUpdateScale_pos hprim0_ne hdual0_ne,
    posDef_diagonal_osqpUpdateRho hρOff_pd hprim0_ne hdual0_ne,
    posDef_diagonal_osqpUpdateRho hboyd_pd hprim0_ne hdual0_ne,
    hz_box, hprim_box_ne, hdual_box_ne, hscale_box,
    osqpAugUpdateScale_pos hprim_box_ne hdual_box_ne,
    posDef_diagonal_osqpUpdateRho hρOff_pd hprim_box_ne hdual_box_ne,
    posDef_diagonal_osqpUpdateRho hboyd_pd hprim_box_ne hdual_box_ne⟩

end PrintedDirectionsAndInitialCondition

/-! ### 5. Conjugate-Gradient Online OSQP and End-to-End Comparison Theorem -/

section ComparisonTheorem

/-- Single iteration of the conventional conjugate-gradient-based online OSQP solver: solves the
reduced Schur-complement linear system via `n` steps of Hestenes–Stiefel conjugate gradients
`cgIter`, sets `z̃ = A *ᵥ x̃`, applies `osqpRelaxProjectDual`, and updates `os.ρ` via
`osqpUpdateRho` while `k < Nc`. -/
noncomputable def osqpCgOnlineStep {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) : OsqpOnlineState (Fin n) (Fin m) :=
  let xTilde := (cgIter (osqpReducedMatrix P A σ os.ρ)
    (osqpReducedRhs q A σ os.ρ os.state) os.state.x n).x
  let zTilde := A *ᵥ xTilde
  { state := osqpRelaxProjectDual l u γ os.ρ os.state xTilde zTilde
    ρ := if k < Nc then osqpUpdateRho P q A os.state os.ρ else os.ρ }
/-- Definitional expansion of `osqpCgOnlineStep`. -/
theorem osqpCgOnlineStep_def {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) :
    osqpCgOnlineStep P q A l u σ γ Nc k os =
      let xTilde := (cgIter (osqpReducedMatrix P A σ os.ρ)
        (osqpReducedRhs q A σ os.ρ os.state) os.state.x n).x
      let zTilde := A *ᵥ xTilde
      { state := osqpRelaxProjectDual l u γ os.ρ os.state xTilde zTilde
        ρ := if k < Nc then osqpUpdateRho P q A os.state os.ρ else os.ρ } := rfl
@[simp, grind =] theorem osqpCgOnlineStep_state {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) :
    (osqpCgOnlineStep P q A l u σ γ Nc k os).state =
      let xTilde := (cgIter (osqpReducedMatrix P A σ os.ρ)
        (osqpReducedRhs q A σ os.ρ os.state) os.state.x n).x
      osqpRelaxProjectDual l u γ os.ρ os.state xTilde (A *ᵥ xTilde) := rfl
@[simp, grind =] theorem osqpCgOnlineStep_ρ {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) :
    (osqpCgOnlineStep P q A l u σ γ Nc k os).ρ =
      if k < Nc then osqpUpdateRho P q A os.state os.ρ else os.ρ := rfl

/-- Trajectory `k ↦ osqpCgOnlineIter ... k` of the conjugate-gradient-based online OSQP solver
initialized at `⟨s₀, ρInit⟩`. -/
noncomputable def osqpCgOnlineIter {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (s₀ : OsqpState (Fin n) (Fin m)) (ρInit : Fin m → ℝ) :
    ℕ → OsqpOnlineState (Fin n) (Fin m)
  | 0 => ⟨s₀, ρInit⟩
  | k + 1 => osqpCgOnlineStep P q A l u σ γ Nc k (osqpCgOnlineIter P q A l u σ γ Nc s₀ ρInit k)
@[simp, grind =] theorem osqpCgOnlineIter_zero {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (s₀ : OsqpState (Fin n) (Fin m)) (ρInit : Fin m → ℝ) :
    osqpCgOnlineIter P q A l u σ γ Nc s₀ ρInit 0 = ⟨s₀, ρInit⟩ := rfl
/-- Single-step recurrence for `osqpCgOnlineIter`. -/
theorem osqpCgOnlineIter_succ {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (s₀ : OsqpState (Fin n) (Fin m)) (ρInit : Fin m → ℝ) (k : ℕ) :
    osqpCgOnlineIter P q A l u σ γ Nc s₀ ρInit (k + 1) =
      osqpCgOnlineStep P q A l u σ γ Nc k (osqpCgOnlineIter P q A l u σ γ Nc s₀ ρInit k) := rfl

/-- Exact all-iteration trajectory identity between the proposed cached-conjugate-direction online
OSQP solver `osqpOnlineIter` and the conjugate-gradient-based online OSQP solver
`osqpCgOnlineIter` when both are initialized from `(s₀, ρOff)` with an exact decoupled conjugate
direction family `α`. -/
theorem osqpOnlineIter_eq_osqpCgOnlineIter {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (Nc : ℕ) {α : Fin n → Fin n → ℝ}
    (hdir : ∀ p, coordVec (α p) ≠ 0) {ρOff : Fin m → ℝ} (hρOff : ∀ i, 0 < ρOff i)
    (hoff : IsDecoupledConjugate P A σ ρOff α) (s₀ : OsqpState (Fin n) (Fin m)) (k : ℕ) :
    osqpOnlineIter P q A l u σ γ Nc (fun p ↦ coordVec (α p)) s₀ ρOff k =
      osqpCgOnlineIter P q A l u σ γ Nc s₀ ρOff k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hinv := osqpOnlineIter_invariance_and_exact_step hP q A l u hσ γ Nc hdir hρOff hoff s₀ k
    have hx_eq := hinv.2.2.2.2
    rw [osqpOnlineIter_succ, osqpCgOnlineIter_succ, ← ih]
    refine OsqpOnlineState.ext ?_ rfl
    rw [osqpOnlineStep_state, osqpCgOnlineStep_state]; dsimp only at hx_eq ⊢; rw [hx_eq]

/-- End-to-end offline/online comparison theorem on the four-dimensional numerical benchmark:
there exists an exact offline decoupled conjugate direction family `α : Fin 4 → Fin 4 → ℝ` for
`(kumarBenchP, kumarBenchA, kumarBenchSigma, kumarBenchRhoOff)` such that:
1. `fun p ↦ coordVec (α p)` is nonzero and linearly independent over `ℝ`;
2. `IsDecoupledConjugate kumarBenchP kumarBenchA kumarBenchSigma kumarBenchRhoOff α` holds;
3. from any initial OSQP state `s₀` (including `kumarBenchInitState0` and `kumarBenchInitStateBox`)
   and at every outer iteration `k : ℕ`, the cached-direction inner solver `cdIterate ... 4` and
   the Hestenes–Stiefel conjugate-gradient solver `cgIter ... 4` compute the identical exact
   solution `Rk⁻¹ *ᵥ rhsk` of the reduced Schur system, produce the identical trajectory state
   `osqpOnlineIter ... k = osqpCgOnlineIter ... k`, satisfy the Euclidean $\ell^2$ termination
   criterion at the exact same iterations, freeze `ρ^k` for `k ≥ kumarBenchNc`, and fix
   `kumarBenchOptState`. -/
theorem kumarBench_offline_and_cg_comparison :
    ∃ α : Fin 4 → Fin 4 → ℝ,
      (∀ p, coordVec (α p) ≠ 0) ∧
      LinearIndependent ℝ (fun p ↦ coordVec (α p)) ∧
      IsDecoupledConjugate kumarBenchP kumarBenchA kumarBenchSigma kumarBenchRhoOff α ∧
      ∀ (s₀ : OsqpState (Fin 4) (Fin 4)) (k : ℕ),
        let d := fun p ↦ coordVec (α p)
        let osk := osqpOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
          kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ kumarBenchRhoOff k
        let cgk := osqpCgOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
          kumarBenchSigma kumarBenchGamma kumarBenchNc s₀ kumarBenchRhoOff k
        let Rk := osqpReducedMatrix kumarBenchP kumarBenchA kumarBenchSigma osk.ρ
        let rhsk := osqpReducedRhs kumarBenchQ kumarBenchA kumarBenchSigma osk.ρ osk.state
        IsDecoupledConjugate kumarBenchP kumarBenchA kumarBenchSigma osk.ρ α ∧
          Rk.PosDef ∧
          Rk.IsConjugateDirections d ∧
          cdIterate Rk rhsk d osk.state.x 4 = Rk⁻¹ *ᵥ rhsk ∧
          (cgIter Rk rhsk osk.state.x 4).x = Rk⁻¹ *ᵥ rhsk ∧
          osk = cgk ∧
          ((vecL2Norm (osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA osk.state) <
              kumarBenchTol ∧
            vecL2Norm (osqpPrimalResidual kumarBenchA osk.state) < kumarBenchTol) ↔
           (vecL2Norm (osqpDualResidual kumarBenchP kumarBenchQ kumarBenchA cgk.state) <
              kumarBenchTol ∧
            vecL2Norm (osqpPrimalResidual kumarBenchA cgk.state) < kumarBenchTol)) ∧
          (kumarBenchNc ≤ k → osk.ρ =
            (osqpOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
              kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ kumarBenchRhoOff
              kumarBenchNc).ρ) ∧
          (osqpOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
            kumarBenchSigma kumarBenchGamma kumarBenchNc d kumarBenchOptState kumarBenchRhoOff
            k).state = kumarBenchOptState := by
  have hσ : 0 < kumarBenchSigma := kumarBench_bounds_and_params.2.1
  have hρOff := posDef_osqpAugMatrix_iff.mp kumarBench_bounds_and_params.2.2.2.2.2.2
  obtain ⟨α, -, hdir, hdec, hcd0⟩ :=
    exists_offline_decoupledConjugate posSemidef_kumarBenchP kumarBenchA hσ hρOff
  have hR0_pd := posDef_osqpReducedMatrix posSemidef_kumarBenchP (A := kumarBenchA) hσ
    fun i ↦ (hρOff i).le
  refine ⟨α, hdir, IsConjugateDirections.linearIndependent hcd0 hR0_pd, hdec, fun s₀ k ↦ ?_⟩
  let d := fun p ↦ coordVec (α p)
  have hinv := osqpOnlineIter_invariance_and_exact_step posSemidef_kumarBenchP kumarBenchQ
    kumarBenchA kumarBenchL kumarBenchU hσ kumarBenchGamma kumarBenchNc hdir hρOff hdec s₀ k
  have htraj := osqpOnlineIter_eq_osqpCgOnlineIter posSemidef_kumarBenchP kumarBenchQ kumarBenchA
    kumarBenchL kumarBenchU hσ kumarBenchGamma kumarBenchNc hdir hρOff hdec s₀ k
  let osk := osqpOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
    kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ kumarBenchRhoOff k
  let Rk := osqpReducedMatrix kumarBenchP kumarBenchA kumarBenchSigma osk.ρ
  let rhsk := osqpReducedRhs kumarBenchQ kumarBenchA kumarBenchSigma osk.ρ osk.state
  have hx_cd := cdIterate_fin_eq_inv_mulVec hinv.2.1 rhsk hinv.2.2.1 osk.state.x
  have hx_cg := cgIter_fin_x_eq_inv_mulVec hinv.2.1 rhsk osk.state.x
  have hopt_stay : ∀ j : ℕ,
      (osqpOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
        kumarBenchSigma kumarBenchGamma kumarBenchNc d kumarBenchOptState kumarBenchRhoOff
        j).state = kumarBenchOptState := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hstep_j := (osqpOnlineIter_invariance_and_exact_step posSemidef_kumarBenchP kumarBenchQ
        kumarBenchA kumarBenchL kumarBenchU hσ kumarBenchGamma kumarBenchNc hdir hρOff hdec
        kumarBenchOptState j).2.2.2.1
      rw [hstep_j, ih]
      obtain ⟨c, hc, hρj⟩ := exists_nonneg_smul_osqpOnlineIter_rho kumarBenchP kumarBenchQ
        kumarBenchA kumarBenchL kumarBenchU kumarBenchSigma kumarBenchGamma kumarBenchNc d
        kumarBenchOptState kumarBenchRhoOff j
      exact osqpIndirectStep_kumarBenchOptState_of_nonneg kumarBenchGamma fun i ↦ by
        rw [hρj, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hρOff i).le
  exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hx_cd, hx_cg, htraj, by rw [htraj],
    fun hk ↦ osqpOnlineIter_rho_eq_of_le kumarBenchP kumarBenchQ kumarBenchA kumarBenchL
      kumarBenchU kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ kumarBenchRhoOff hk,
    hopt_stay k⟩

/-- Stellato–Boyd initialization (`boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar` with
`kumarBenchRhoBar = 1 / 5`) trajectory properties for `osqpCgOnlineIter`:
from any initial state `s₀` and at every step `k : ℕ`, the augmentation vector remains
coordinatewise nonnegative, the reduced Schur matrix `Rk` is positive definite, the inner
`4`-step `cgIter` solve computes `Rk⁻¹ *ᵥ rhsk`, the state update equals `osqpIndirectStep`, and
the augmentation vector freezes for all `k ≥ kumarBenchNc`. -/
theorem kumarBench_boydInit_cg_trajectory (s₀ : OsqpState (Fin 4) (Fin 4)) (k : ℕ) :
    let ρBoyd := boydInitRho kumarBenchL kumarBenchU kumarBenchRhoBar
    let cgk := osqpCgOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
      kumarBenchSigma kumarBenchGamma kumarBenchNc s₀ ρBoyd k
    let Rk := osqpReducedMatrix kumarBenchP kumarBenchA kumarBenchSigma cgk.ρ
    let rhsk := osqpReducedRhs kumarBenchQ kumarBenchA kumarBenchSigma cgk.ρ cgk.state
    (∀ i, 0 ≤ cgk.ρ i) ∧ Rk.PosDef ∧ (cgIter Rk rhsk cgk.state.x 4).x = Rk⁻¹ *ᵥ rhsk ∧
      (osqpCgOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
        kumarBenchSigma kumarBenchGamma kumarBenchNc s₀ ρBoyd (k + 1)).state =
        osqpIndirectStep kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
          kumarBenchSigma kumarBenchGamma cgk.ρ cgk.state ∧
      (kumarBenchNc ≤ k → cgk.ρ =
        (osqpCgOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
          kumarBenchSigma kumarBenchGamma kumarBenchNc s₀ ρBoyd kumarBenchNc).ρ) := by
  intro ρBoyd cgk Rk rhsk
  have hσ : 0 < kumarBenchSigma := kumarBench_bounds_and_params.2.1
  have hboyd_pos : ∀ i, 0 < ρBoyd i :=
    posDef_osqpAugMatrix_iff.mp posDef_diagonal_boydInitRho_kumarBench
  obtain ⟨α, -, hdir, hdec, -⟩ :=
    exists_offline_decoupledConjugate posSemidef_kumarBenchP kumarBenchA hσ hboyd_pos
  let d := fun p ↦ coordVec (α p)
  have htraj : osqpOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
      kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ ρBoyd k = cgk :=
    osqpOnlineIter_eq_osqpCgOnlineIter posSemidef_kumarBenchP kumarBenchQ kumarBenchA
      kumarBenchL kumarBenchU hσ kumarBenchGamma kumarBenchNc hdir hboyd_pos hdec s₀ k
  have htraj_Nc : osqpOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
      kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ ρBoyd kumarBenchNc =
        osqpCgOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
          kumarBenchSigma kumarBenchGamma kumarBenchNc s₀ ρBoyd kumarBenchNc :=
    osqpOnlineIter_eq_osqpCgOnlineIter posSemidef_kumarBenchP kumarBenchQ kumarBenchA
      kumarBenchL kumarBenchU hσ kumarBenchGamma kumarBenchNc hdir hboyd_pos hdec s₀ kumarBenchNc
  obtain ⟨c, hc, hρk⟩ := exists_nonneg_smul_osqpOnlineIter_rho kumarBenchP kumarBenchQ
    kumarBenchA kumarBenchL kumarBenchU kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ ρBoyd k
  have hρ_nn : ∀ i, 0 ≤ cgk.ρ i := fun i ↦ by
    rw [← htraj, hρk, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hboyd_pos i).le
  have hRk_pd : Rk.PosDef := posDef_osqpReducedMatrix posSemidef_kumarBenchP hσ hρ_nn
  have hx_cg := cgIter_fin_x_eq_inv_mulVec hRk_pd rhsk cgk.state.x
  have hstep :
      (osqpCgOnlineIter kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
        kumarBenchSigma kumarBenchGamma kumarBenchNc s₀ ρBoyd (k + 1)).state =
        osqpIndirectStep kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
          kumarBenchSigma kumarBenchGamma cgk.ρ cgk.state := by
    rw [osqpCgOnlineIter_succ, osqpCgOnlineStep_state, osqpIndirectStep_def]
    change osqpRelaxProjectDual kumarBenchL kumarBenchU kumarBenchGamma cgk.ρ cgk.state
        ((cgIter Rk rhsk cgk.state.x 4).x) (kumarBenchA *ᵥ (cgIter Rk rhsk cgk.state.x 4).x) =
      osqpRelaxProjectDual kumarBenchL kumarBenchU kumarBenchGamma cgk.ρ cgk.state
        (Rk⁻¹ *ᵥ rhsk) (kumarBenchA *ᵥ (Rk⁻¹ *ᵥ rhsk))
    rw [hx_cg]
  refine ⟨hρ_nn, hRk_pd, hx_cg, hstep, fun hk ↦ ?_⟩
  rw [← htraj, ← htraj_Nc]
  exact osqpOnlineIter_rho_eq_of_le kumarBenchP kumarBenchQ kumarBenchA kumarBenchL kumarBenchU
    kumarBenchSigma kumarBenchGamma kumarBenchNc d s₀ ρBoyd hk

end ComparisonTheorem

end Papers.arxiv_2503_05941
