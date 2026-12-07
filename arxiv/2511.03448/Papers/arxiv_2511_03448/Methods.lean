module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhaval Pujara, Ankur Sinha, "A Review of
   Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements",
   arXiv:2511.03448 (v2), https://arxiv.org/abs/2511.03448v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03448.Formulation
public import PaperLib.Optimization.Bilevel.SingleLevelReduction
public import PaperLib.Optimization.Bilevel.SteepestDescent
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Bilevel Problem Solving Methods (`arXiv:2511.03448v2`, Section 3)

Formalizes Section 3 ("Bilevel Problem Solving Methods") of Dhaval Pujara and Ankur Sinha,
*"A Review of Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements"*
(`arXiv:2511.03448v2`), under standard Lean axioms on canonical `Optimization.Bilevel` carriers:

- **KKT single-level reduction**: coordinate partial-derivative stationarity of the lower
  Lagrangian, `kktReducedSet`, `IsKKTReducedOptimum`, and KKT single-level reduction under
  lower-level MFCQ or Slater's condition.
- **Duality-based single-level reduction**: `EuclideanLinearBilevelProgram`, lower dual LP
  (`lowerDualObj`, `IsLowerDualFeasible`, `IsLowerDualOptimal`), weak/strong duality, and dual
  reduction.
- **Value-function single-level reduction**: `valueFunctionReducedSet`,
  `IsValueFunctionReducedOptimum`, `EReal` and real `φ`-mapping reductions, and automatic
  `BddBelow` under uncoupled compact `Φ`.
- **Savard–Gauvin steepest descent**: `bindingLowerConstraints`, `savardGauvinAux`,
  `savardGauvinAuxToBilevelProgram`, partial directional-derivative decomposition of `upperObj`,
  linearized complementarity, tangent feasibility, lower-level QP optimality, and strict descent.
- **Exterior penalty & witnesses**: `IsExteriorPenalty`, `lowerViolationPenalty`,
  `complementarityPenalty`, and concrete witnesses for Slater KKT, LP duality, and descent.

## Main declarations

- `lowerLagrangian_fderiv_eq_zero_iff_coord_deriv`, `kktReducedSet`, `IsKKTReducedOptimum`,
  `kkt_single_level_reduction_iff`, `kkt_single_level_reduction_iff_of_slater`
- `EuclideanLinearBilevelProgram`, `lowerDualObj`, `IsLowerDualFeasible`, `IsLowerDualOptimal`,
  `lower_lp_weak_duality`, `lower_lp_strong_duality`, `linear_bilevel_dual_inducible_iff`,
  `linear_bilevel_dual_reduction_iff`
- `valueFunctionReducedSet`, `IsValueFunctionReducedOptimum`,
  `value_function_ereal_inducible_iff`, `value_function_inducible_iff`,
  `value_function_reduction_iff`, `bddBelow_lowerObj_of_uncoupled_compact`,
  `value_function_reduction_iff_of_uncoupled_compact`
- `bindingLowerConstraints`, `savardGauvinAux`, `savardGauvinAuxToBilevelProgram`,
  `savardGauvinAux_upperObj_eq_partial_sum`, `savardGauvin_eq_constraint_iff_compl`,
  `savardGauvin_tangent_feasible`, `savardGauvin_tangent_isLowerOptimal`,
  `savardGauvin_strict_descent`, `IsExteriorPenalty`, `lowerViolationPenalty`,
  `complementarityPenalty`

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.03448v2`):
- Section 3.1 (`main.tex:313-328`, Eqs. (16)–(21)):
  `lowerLagrangian_fderiv_eq_zero_iff_coord_deriv`, `kktReducedSet`, `IsKKTReducedOptimum`,
  `kkt_single_level_reduction_iff`, `kkt_single_level_reduction_iff_of_slater`.
- Section 3.2 (`main.tex:329-350`, Eqs. (22)–(29)): `lowerDualObj`, `IsLowerDualFeasible`,
  `IsLowerDualOptimal`, `lower_lp_weak_duality`, `lower_lp_strong_duality`,
  `linear_bilevel_dual_inducible_iff`, `linear_bilevel_dual_reduction_iff`.
- Section 3.3 (`main.tex:352-363`, Eqs. (30)–(33)): `valueFunctionReducedSet`,
  `IsValueFunctionReducedOptimum`, `value_function_reduction_iff`,
  `bddBelow_lowerObj_of_uncoupled_compact`, `value_function_reduction_iff_of_uncoupled_compact`.
- Sections 3.4–3.5 (`main.tex:364-395`): `bindingLowerConstraints`,
  `savardGauvinAux`, `savardGauvinAuxToBilevelProgram`,
  `savardGauvinAux_upperObj_eq_partial_sum`, `savardGauvin_eq_constraint_iff_compl`,
  `savardGauvin_tangent_feasible`, `savardGauvin_tangent_isLowerOptimal`,
  `savardGauvin_strict_descent`, `IsExteriorPenalty`, `lowerViolationPenalty`,
  `complementarityPenalty`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_03448

open Set Filter Matrix Optimization Optimization.Bilevel
open scoped Topology BigOperators

public section

/-! ### 1. KKT Conditions-Based Single-Level Reduction -/

section KKTReduction
private lemma coord_deriv_eq_fderiv_single {k : ℕ} {ϕ : (Fin k → ℝ) → ℝ} {y : Fin k → ℝ}
    (hϕ : DifferentiableAt ℝ ϕ y) (j : Fin k) :
    deriv (fun t ↦ ϕ (Function.update y j t)) (y j) = fderiv ℝ ϕ y (Pi.single j 1) := by
  have hbase : HasFDerivAt ϕ (fderiv ℝ ϕ y) (Function.update y j (y j)) := by
    simpa only [Function.update_eq_self] using hϕ.hasFDerivAt
  exact (hbase.comp_hasDerivAt (y j) (hasDerivAt_update y j (y j))).deriv

/-- On `EuclideanBilevelProgram n m P Q`, Fréchet stationarity of the lower Lagrangian in `y`
is equivalent to vanishing of all `m` coordinate partial derivatives `∂L/∂y_j(x, y, λ) = 0`. -/
theorem lowerLagrangian_fderiv_eq_zero_iff_coord_deriv {n m P Q : ℕ}
    (prob : EuclideanBilevelProgram n m P Q) (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ)
    (hL : DifferentiableAt ℝ (fun y' ↦ prob.lowerLagrangian x y' lam) y) :
    fderiv ℝ (fun y' ↦ prob.lowerLagrangian x y' lam) y = 0 ↔ ∀ j : Fin m,
      deriv (fun t ↦ prob.lowerLagrangian x (Function.update y j t) lam) (y j) = 0 := by
  refine ⟨fun h0 j ↦ by rw [coord_deriv_eq_fderiv_single hL j, h0]; simp, fun hj ↦ ?_⟩
  ext w; have hw : w = ∑ j : Fin m, w j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, ← coord_deriv_eq_fderiv_single hL, hj, mul_zero,
    Finset.sum_const_zero, zero_apply]

variable {U L ιU ιL : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Fintype ιL]

/-- KKT-reduced single-level feasible set `{(x, y, λ) | (x, y) ∈ Φ ∧ IsLowerKKT x y λ}`. -/
def kktReducedSet (prob : BilevelProgram U L ιU ιL) : Set (U × L × (ιL → ℝ)) :=
  {w | (w.1, w.2.1) ∈ prob.constraintSet ∧ prob.IsLowerKKT w.1 w.2.1 w.2.2}
theorem kktReducedSet_def (prob : BilevelProgram U L ιU ιL) : kktReducedSet prob =
    {w | (w.1, w.2.1) ∈ prob.constraintSet ∧ prob.IsLowerKKT w.1 w.2.1 w.2.2} := by rfl
@[simp] lemma mem_kktReducedSet_iff {prob : BilevelProgram U L ιU ιL} {w : U × L × (ιL → ℝ)} :
    w ∈ kktReducedSet prob ↔
      (w.1, w.2.1) ∈ prob.constraintSet ∧ prob.IsLowerKKT w.1 w.2.1 w.2.2 := by rfl

/-- Explicit equivalence between `kktReducedSet` and `G_p(x, y) ≤ 0`, `D_y L(x, y, λ) = 0`,
`g_q(x, y) ≤ 0`, `λ_q g_q(x, y) = 0`, and `λ_q ≥ 0`. -/
theorem mem_kktReducedSet_iff_kkt_system (prob : BilevelProgram U L ιU ιL)
    (x : U) (y : L) (lam : ιL → ℝ) : (x, y, lam) ∈ kktReducedSet prob ↔
      (∀ p, prob.upperCon p x y ≤ 0) ∧ fderiv ℝ (fun y' ↦ prob.lowerLagrangian x y' lam) y = 0 ∧
        (∀ q, prob.lowerCon q x y ≤ 0) ∧ (∀ q, lam q * prob.lowerCon q x y = 0) ∧
        (∀ q, 0 ≤ lam q) := by
  simp only [mem_kktReducedSet_iff, BilevelProgram.mem_constraintSet_iff,
    BilevelProgram.isLowerKKT_iff, BilevelProgram.mem_lowerFeasibleSet_iff]; tauto

/-- Global optimality of `(x, y, λ)` for the KKT-reduced single-level optimization problem. -/
def IsKKTReducedOptimum (prob : BilevelProgram U L ιU ιL) (w : U × L × (ιL → ℝ)) : Prop :=
  w ∈ kktReducedSet prob ∧
    ∀ w' ∈ kktReducedSet prob, prob.upperObj w.1 w.2.1 ≤ prob.upperObj w'.1 w'.2.1
theorem isKKTReducedOptimum_def (prob : BilevelProgram U L ιU ιL) (w : U × L × (ιL → ℝ)) :
    IsKKTReducedOptimum prob w = (w ∈ kktReducedSet prob ∧
      ∀ w' ∈ kktReducedSet prob, prob.upperObj w.1 w.2.1 ≤ prob.upperObj w'.1 w'.2.1) := by rfl
@[simp] lemma isKKTReducedOptimum_iff {prob : BilevelProgram U L ιU ιL} {w : U × L × (ιL → ℝ)} :
    IsKKTReducedOptimum prob w ↔ w ∈ kktReducedSet prob ∧
      ∀ w' ∈ kktReducedSet prob, prob.upperObj w.1 w.2.1 ≤ prob.upperObj w'.1 w'.2.1 := by rfl

/-- **KKT single-level reduction under lower-level MFCQ**: under lower convexity,
differentiability, and MFCQ, optimistic bilevel optimality is equivalent to KKT-reduced
optimality for some `λ`. -/
theorem kkt_single_level_reduction_iff [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace L]
    (prob : BilevelProgram U L ιU ιL) (hf_conv : ∀ x, ConvexOn ℝ Set.univ (prob.lowerObj x))
    (hg_conv : ∀ x q, ConvexOn ℝ Set.univ (fun w ↦ prob.lowerCon q x w))
    (hf_diff : ∀ x y, DifferentiableAt ℝ (prob.lowerObj x) y)
    (hg_diff : ∀ q x y, DifferentiableAt ℝ (Function.uncurry (prob.lowerCon q)) (x, y))
    (hmfcq : ∀ x y, (x, y) ∈ prob.constraintSet → y ∈ prob.reactionSet x → prob.HasLowerMFCQ x y)
    (x : U) (y : L) :
    prob.IsOptimisticOptimum (x, y) ↔ ∃ lam : ιL → ℝ, IsKKTReducedOptimum prob (x, y, lam) := by
  rw [prob.isOptimisticOptimum_iff_kkt hf_conv hg_conv hf_diff hg_diff hmfcq (x, y)]
  exact ⟨fun ⟨lam, hΦ, hkkt, hmin⟩ ↦ ⟨lam, ⟨hΦ, hkkt⟩, fun w' hw' ↦ hmin _ w'.2.2 hw'.1 hw'.2⟩,
    fun ⟨lam, ⟨hΦ, hkkt⟩, hmin⟩ ↦ ⟨lam, hΦ, hkkt, fun w lam' hwΦ hwkkt ↦
      hmin (w.1, w.2, lam') ⟨hwΦ, hwkkt⟩⟩⟩

/-- **KKT single-level reduction under Slater's condition**: parametric Slater strict feasibility
on `pr₁(Φ)` discharges `HasLowerMFCQ` in `kkt_single_level_reduction_iff`. -/
theorem kkt_single_level_reduction_iff_of_slater [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace L] (prob : BilevelProgram U L ιU ιL)
    (hf_conv : ∀ x, ConvexOn ℝ Set.univ (prob.lowerObj x))
    (hg_conv : ∀ x q, ConvexOn ℝ Set.univ (fun w ↦ prob.lowerCon q x w))
    (hf_diff : ∀ x y, DifferentiableAt ℝ (prob.lowerObj x) y)
    (hg_diff : ∀ q x y, DifferentiableAt ℝ (Function.uncurry (prob.lowerCon q)) (x, y))
    (hslater : ∀ x ∈ Prod.fst '' prob.constraintSet,
      ∃ yStrict, ∀ q, prob.lowerCon q x yStrict < 0) (x : U) (y : L) :
    prob.IsOptimisticOptimum (x, y) ↔ ∃ lam : ιL → ℝ, IsKKTReducedOptimum prob (x, y, lam) :=
  kkt_single_level_reduction_iff prob hf_conv hg_conv hf_diff hg_diff
    (fun x' y' hΦ _ ↦ prob.hasLowerMFCQ_of_slater
      (prob.mem_lowerFeasibleSet_of_mem_constraintSet hΦ) (hg_conv x')
      (fun q ↦ hg_diff q x' y') (hslater x' ⟨(x', y'), hΦ, rfl⟩)) x y
end KKTReduction

/-! ### 2. Duality-Based Single-Level Reduction -/

section DualityReduction

/-- Continuous Euclidean linear bilevel program on `ℝ^n × ℝ^m` with `P` upper and `Q` lower
inequality rows. -/
abbrev EuclideanLinearBilevelProgram (n m P Q : ℕ) : Type :=
  LinearBilevelProgram (Fin n) (Fin m) (Fin P) (Fin Q)

variable {ιX ιY ιU ιL : Type*} [Fintype ιL]

/-- Objective `(b - B_x x)^⊤ λ` of the parametric lower-level dual LP at `x`. -/
def lowerDualObj [Fintype ιX] (lp : LinearBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ)
    (lam : ιL → ℝ) : ℝ := (lp.lowerRhs - lp.lowerMatX *ᵥ x) ⬝ᵥ lam
theorem lowerDualObj_def [Fintype ιX] (lp : LinearBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ)
    (lam : ιL → ℝ) : lowerDualObj lp x lam = (lp.lowerRhs - lp.lowerMatX *ᵥ x) ⬝ᵥ lam := by rfl
@[simp] lemma lowerDualObj_apply [Fintype ιX] (lp : LinearBilevelProgram ιX ιY ιU ιL)
    (x : ιX → ℝ) (lam : ιL → ℝ) :
    lowerDualObj lp x lam = (lp.lowerRhs - lp.lowerMatX *ᵥ x) ⬝ᵥ lam := by rfl

/-- Dual feasibility `B_y^⊤ λ = d` and `λ ≥ 0` for the lower-level linear program. -/
def IsLowerDualFeasible (lp : LinearBilevelProgram ιX ιY ιU ιL) (lam : ιL → ℝ) : Prop :=
  lp.lowerMatYᵀ *ᵥ lam = lp.lowerCost ∧ ∀ q, 0 ≤ lam q
theorem isLowerDualFeasible_def (lp : LinearBilevelProgram ιX ιY ιU ιL) (lam : ιL → ℝ) :
    IsLowerDualFeasible lp lam = (lp.lowerMatYᵀ *ᵥ lam = lp.lowerCost ∧ ∀ q, 0 ≤ lam q) := by rfl
@[simp] lemma isLowerDualFeasible_iff {lp : LinearBilevelProgram ιX ιY ιU ιL} {lam : ιL → ℝ} :
    IsLowerDualFeasible lp lam ↔ lp.lowerMatYᵀ *ᵥ lam = lp.lowerCost ∧ ∀ q, 0 ≤ lam q := by rfl

/-- Optimality of `λ` for `max_λ { (b - B_x x)^⊤ λ | B_y^⊤ λ = d, λ ≥ 0 }`. -/
def IsLowerDualOptimal [Fintype ιX] (lp : LinearBilevelProgram ιX ιY ιU ιL)
    (x : ιX → ℝ) (lam : ιL → ℝ) : Prop :=
  IsLowerDualFeasible lp lam ∧
    ∀ lam', IsLowerDualFeasible lp lam' → lowerDualObj lp x lam' ≤ lowerDualObj lp x lam
theorem isLowerDualOptimal_def [Fintype ιX] (lp : LinearBilevelProgram ιX ιY ιU ιL)
    (x : ιX → ℝ) (lam : ιL → ℝ) : IsLowerDualOptimal lp x lam = (IsLowerDualFeasible lp lam ∧
      ∀ lam', IsLowerDualFeasible lp lam' → lowerDualObj lp x lam' ≤ lowerDualObj lp x lam) := by
  rfl
@[simp] lemma isLowerDualOptimal_iff [Fintype ιX] {lp : LinearBilevelProgram ιX ιY ιU ιL}
    {x : ιX → ℝ} {lam : ιL → ℝ} : IsLowerDualOptimal lp x lam ↔ IsLowerDualFeasible lp lam ∧
      ∀ lam', IsLowerDualFeasible lp lam' → lowerDualObj lp x lam' ≤ lowerDualObj lp x lam := by
  rfl

section FiniteVars
variable [Fintype ιX] [Fintype ιY] (lp : LinearBilevelProgram ιX ιY ιU ιL)

/-- **Lower-level LP weak duality**: if `y ∈ Ω(x)` and `IsLowerDualFeasible lp λ`, then
`(b - B_x x)^⊤ λ ≤ d^⊤ y`. -/
theorem lower_lp_weak_duality {x : ιX → ℝ} {y : ιY → ℝ} {lam : ιL → ℝ}
    (hy : y ∈ lp.toBilevelProgram.lowerFeasibleSet x) (hlam : IsLowerDualFeasible lp lam) :
    lowerDualObj lp x lam ≤ lp.lowerCost ⬝ᵥ y := by
  have hy_le := (lp.toBilevelProgram_lowerFeas_iff x y).mp hy
  rcases isLowerDualFeasible_iff.mp hlam with ⟨heq, hnn⟩
  calc lowerDualObj lp x lam
      ≤ (lp.lowerMatY *ᵥ y) ⬝ᵥ lam := Finset.sum_le_sum fun q _ ↦
          mul_le_mul_of_nonneg_right (by have := hy_le q; dsimp at this ⊢; linarith) (hnn q)
    _ = (lp.lowerMatYᵀ *ᵥ lam) ⬝ᵥ y := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = lp.lowerCost ⬝ᵥ y := by rw [heq]

/-- **Lower-level LP strong duality**: `y ∈ Ψ(x)` iff `y ∈ Ω(x)` and there exists a dual-optimal
`λ` with zero duality gap `d^⊤ y = (b - B_x x)^⊤ λ`. -/
theorem lower_lp_strong_duality (x : ιX → ℝ) (y : ιY → ℝ) :
    y ∈ lp.toBilevelProgram.reactionSet x ↔ y ∈ lp.toBilevelProgram.lowerFeasibleSet x ∧
      ∃ lam, IsLowerDualOptimal lp x lam ∧ lp.lowerCost ⬝ᵥ y = lowerDualObj lp x lam := by
  rw [BilevelProgram.mem_reactionSet_iff]
  refine ⟨fun ⟨hyΩ, hymin⟩ ↦ ?_, fun ⟨hyΩ, lam, hopt, hgap⟩ ↦ ⟨hyΩ, fun y' hy' ↦ ?_⟩⟩
  · have hy_le := (lp.toBilevelProgram_lowerFeas_iff x y).mp hyΩ
    have hb_le : lp.lowerRhs - lp.lowerMatX *ᵥ x ≤ lp.lowerMatY *ᵥ y := fun q ↦ by
      have := hy_le q; dsimp at this ⊢; linarith
    have hy_opt : ∀ y', lp.lowerRhs - lp.lowerMatX *ᵥ x ≤ lp.lowerMatY *ᵥ y' →
        lp.lowerCost ⬝ᵥ y ≤ lp.lowerCost ⬝ᵥ y' := fun y' hy' ↦ by
      simpa only [lp.toBilevelProgram_lowerObj] using hymin y'
        ((lp.toBilevelProgram_lowerFeas_iff x y').mpr fun q ↦ by
          have := hy' q; dsimp at this ⊢; linarith)
    obtain ⟨lam, hnn, heq, hgap⟩ := LinearBilevelProgram.exists_dual_eq_of_isLowerOptimal
      lp.lowerMatY (lp.lowerRhs - lp.lowerMatX *ᵥ x) lp.lowerCost y hb_le hy_opt
    exact ⟨hyΩ, lam, ⟨⟨heq, hnn⟩, fun _ hlam' ↦
      (lower_lp_weak_duality lp hyΩ hlam').trans hgap.symm.le⟩, hgap.symm⟩
  · rw [lp.toBilevelProgram_lowerObj, lp.toBilevelProgram_lowerObj, hgap]
    exact lower_lp_weak_duality lp hy' hopt.1

private lemma singleLevelDualFeasible_iff_dual (x : ιX → ℝ) (y : ιY → ℝ) (lam : ιL → ℝ) :
    lp.IsSingleLevelDualFeasible x y lam ↔
      lp.upperRhs ≤ lp.upperMatX *ᵥ x + lp.upperMatY *ᵥ y ∧
        lp.lowerRhs ≤ lp.lowerMatX *ᵥ x + lp.lowerMatY *ᵥ y ∧
        IsLowerDualFeasible lp lam ∧ lp.lowerCost ⬝ᵥ y ≤ lowerDualObj lp x lam := by
  simp only [LinearBilevelProgram.isSingleLevelDualFeasible_iff, isLowerDualFeasible_iff,
    lowerDualObj_apply]; tauto

/-- **Duality-based inducible-region equivalence**: `(x, y)` lies in the inducible region of `lp`
iff there exists `λ` satisfying the primal-dual single-level system. -/
theorem linear_bilevel_dual_inducible_iff (x : ιX → ℝ) (y : ιY → ℝ) :
    (x, y) ∈ lp.toBilevelProgram.inducibleRegion ↔
      ∃ lam : ιL → ℝ, lp.upperRhs ≤ lp.upperMatX *ᵥ x + lp.upperMatY *ᵥ y ∧
        lp.lowerRhs ≤ lp.lowerMatX *ᵥ x + lp.lowerMatY *ᵥ y ∧
        IsLowerDualFeasible lp lam ∧ lp.lowerCost ⬝ᵥ y ≤ lowerDualObj lp x lam := by
  rw [lp.mem_inducibleRegion_iff_exists_dual]
  exact exists_congr fun lam ↦ singleLevelDualFeasible_iff_dual lp x y lam

/-- **Duality-based single-level reduction**: `(x, y)` is an optimistic bilevel optimum of `lp`
iff `(x, y, λ)` minimizes `c_x^⊤ x + c_y^⊤ y` over all primal-dual feasible triples. -/
theorem linear_bilevel_dual_reduction_iff (x : ιX → ℝ) (y : ιY → ℝ) :
    lp.toBilevelProgram.IsOptimisticOptimum (x, y) ↔
      ∃ lam : ιL → ℝ,
        (lp.upperRhs ≤ lp.upperMatX *ᵥ x + lp.upperMatY *ᵥ y ∧
          lp.lowerRhs ≤ lp.lowerMatX *ᵥ x + lp.lowerMatY *ᵥ y ∧
          IsLowerDualFeasible lp lam ∧ lp.lowerCost ⬝ᵥ y ≤ lowerDualObj lp x lam) ∧
        ∀ x' y' lam', lp.upperRhs ≤ lp.upperMatX *ᵥ x' + lp.upperMatY *ᵥ y' →
          lp.lowerRhs ≤ lp.lowerMatX *ᵥ x' + lp.lowerMatY *ᵥ y' → IsLowerDualFeasible lp lam' →
          lp.lowerCost ⬝ᵥ y' ≤ lowerDualObj lp x' lam' →
            lp.upperCostX ⬝ᵥ x + lp.upperCostY ⬝ᵥ y ≤
              lp.upperCostX ⬝ᵥ x' + lp.upperCostY ⬝ᵥ y' := by
  rw [lp.isOptimisticOptimum_iff_exists_dual]; refine exists_congr fun lam ↦ ?_
  rw [singleLevelDualFeasible_iff_dual]
  refine and_congr_right fun _ ↦ ⟨fun h x' y' lam' hU hL hD hG ↦
    h x' y' lam' ((singleLevelDualFeasible_iff_dual lp x' y' lam').mpr ⟨hU, hL, hD, hG⟩),
    fun h x' y' lam' hf ↦ ?_⟩
  rcases (singleLevelDualFeasible_iff_dual lp x' y' lam').mp hf with ⟨hU, hL, hD, hG⟩
  exact h x' y' lam' hU hL hD hG

end FiniteVars
end DualityReduction

/-! ### 3. Value-Function (`φ`-Mapping) Single-Level Reduction -/

section ValueFunctionReduction
variable {U L ιU ιL : Type*}

/-- Feasible set `{(x, y) ∈ Φ | f(x, y) ≤ φ(x)}` of the `φ`-mapping single-level reduction. -/
def valueFunctionReducedSet (prob : BilevelProgram U L ιU ιL) : Set (U × L) :=
  {z ∈ prob.constraintSet | prob.lowerObj z.1 z.2 ≤ prob.lowerValue z.1}
theorem valueFunctionReducedSet_def (prob : BilevelProgram U L ιU ιL) :
    valueFunctionReducedSet prob =
      {z ∈ prob.constraintSet | prob.lowerObj z.1 z.2 ≤ prob.lowerValue z.1} := by rfl
@[simp] lemma mem_valueFunctionReducedSet_iff {prob : BilevelProgram U L ιU ιL} {z : U × L} :
    z ∈ valueFunctionReducedSet prob ↔
      z ∈ prob.constraintSet ∧ prob.lowerObj z.1 z.2 ≤ prob.lowerValue z.1 := by rfl

/-- Explicit correspondence of `valueFunctionReducedSet` with `f(x, y) ≤ φ(x)`, `g_q ≤ 0`, and
`G_p ≤ 0`. -/
theorem mem_valueFunctionReducedSet_iff_phi_system (prob : BilevelProgram U L ιU ιL)
    (x : U) (y : L) : (x, y) ∈ valueFunctionReducedSet prob ↔
      prob.lowerObj x y ≤ prob.lowerValue x ∧
        (∀ q, prob.lowerCon q x y ≤ 0) ∧ (∀ p, prob.upperCon p x y ≤ 0) := by
  simp only [mem_valueFunctionReducedSet_iff, BilevelProgram.mem_constraintSet_iff]; tauto

/-- Global optimality of `(x, y)` for the value-function single-level reduction. -/
def IsValueFunctionReducedOptimum (prob : BilevelProgram U L ιU ιL) (z : U × L) : Prop :=
  z ∈ valueFunctionReducedSet prob ∧
    ∀ w ∈ valueFunctionReducedSet prob, prob.upperObj z.1 z.2 ≤ prob.upperObj w.1 w.2
theorem isValueFunctionReducedOptimum_def (prob : BilevelProgram U L ιU ιL) (z : U × L) :
    IsValueFunctionReducedOptimum prob z = (z ∈ valueFunctionReducedSet prob ∧
      ∀ w ∈ valueFunctionReducedSet prob, prob.upperObj z.1 z.2 ≤ prob.upperObj w.1 w.2) := by rfl
@[simp] lemma isValueFunctionReducedOptimum_iff {prob : BilevelProgram U L ιU ιL} {z : U × L} :
    IsValueFunctionReducedOptimum prob z ↔ z ∈ valueFunctionReducedSet prob ∧
      ∀ w ∈ valueFunctionReducedSet prob, prob.upperObj z.1 z.2 ≤ prob.upperObj w.1 w.2 := by rfl

/-- Unconditional extended-real value-function characterization of the inducible region. -/
theorem value_function_ereal_inducible_iff (prob : BilevelProgram U L ιU ιL) (z : U × L) :
    z ∈ prob.inducibleRegion ↔
      z ∈ prob.constraintSet ∧ (prob.lowerObj z.1 z.2 : EReal) ≤ prob.lowerValueEReal z.1 :=
  prob.mem_inducibleRegion_iff_lowerValueEReal z

/-- Real-valued `φ`-mapping inducible-region characterization under slice boundedness below. -/
theorem value_function_inducible_iff (prob : BilevelProgram U L ιU ιL)
    (hbdd : ∀ x ∈ Prod.fst '' prob.constraintSet,
      BddBelow (prob.lowerObj x '' prob.lowerFeasibleSet x)) (z : U × L) :
    z ∈ prob.inducibleRegion ↔ z ∈ valueFunctionReducedSet prob := by
  rw [prob.mem_inducibleRegion_iff_lowerValue hbdd, mem_valueFunctionReducedSet_iff]

/-- **Value-function single-level reduction** under slice boundedness below on `pr₁(Φ)`. -/
theorem value_function_reduction_iff (prob : BilevelProgram U L ιU ιL)
    (hbdd : ∀ x ∈ Prod.fst '' prob.constraintSet,
      BddBelow (prob.lowerObj x '' prob.lowerFeasibleSet x)) (z : U × L) :
    prob.IsOptimisticOptimum z ↔ IsValueFunctionReducedOptimum prob z := by
  simp only [BilevelProgram.isOptimisticOptimum_iff, isValueFunctionReducedOptimum_iff,
    value_function_inducible_iff prob hbdd]

/-- Automatic slice `BddBelow` for uncoupled upper constraints with continuous `f` and compact
constraint set `Φ`. -/
theorem bddBelow_lowerObj_of_uncoupled_compact [TopologicalSpace U] [TopologicalSpace L]
    (prob : BilevelProgram U L ιU ιL) (hunc : prob.IsUncoupled)
    (hf : Continuous (Function.uncurry prob.lowerObj)) (hΦ_comp : IsCompact prob.constraintSet) :
    ∀ x ∈ Prod.fst '' prob.constraintSet,
      BddBelow (prob.lowerObj x '' prob.lowerFeasibleSet x) := fun x hx ↦ by
  refine (hΦ_comp.image hf).bddBelow.mono ?_; rintro _ ⟨y, hyΩ, rfl⟩
  exact ⟨(x, y),
    (prob.mem_constraintSet_iff_mem_lowerFeasibleSet_of_uncoupled hunc hx y).mpr hyΩ, rfl⟩

/-- **Value-function single-level reduction under uncoupled compact `Φ`**. -/
theorem value_function_reduction_iff_of_uncoupled_compact [TopologicalSpace U]
    [TopologicalSpace L] (prob : BilevelProgram U L ιU ιL) (hunc : prob.IsUncoupled)
    (hf : Continuous (Function.uncurry prob.lowerObj)) (hΦ_comp : IsCompact prob.constraintSet)
    (z : U × L) : prob.IsOptimisticOptimum z ↔ IsValueFunctionReducedOptimum prob z :=
  value_function_reduction_iff prob
    (bddBelow_lowerObj_of_uncoupled_compact prob hunc hf hΦ_comp) z

end ValueFunctionReduction

/-! ### 4. Savard–Gauvin Steepest Descent Method -/

section SavardGauvin

/-- Index set `ℐ(x) = {q | g_q(x, y) = 0}` of binding lower-level constraints at `(x, y)`. -/
noncomputable def bindingLowerConstraints {U L ιU ιL : Type*} [Fintype ιL]
    (prob : BilevelProgram U L ιU ιL) (x : U) (y : L) : Finset ιL :=
  @Finset.filter ιL (fun q ↦ prob.lowerCon q x y = 0) (Classical.decPred _) Finset.univ
theorem bindingLowerConstraints_def {U L ιU ιL : Type*} [Fintype ιL]
    (prob : BilevelProgram U L ιU ιL) (x : U) (y : L) :
    bindingLowerConstraints prob x y =
      @Finset.filter ιL (fun q ↦ prob.lowerCon q x y = 0) (Classical.decPred _) Finset.univ := by
  rfl
@[simp] lemma mem_bindingLowerConstraints_iff {U L ιU ιL : Type*} [Fintype ιL]
    {prob : BilevelProgram U L ιU ιL} {x : U} {y : L} {q : ιL} :
    q ∈ bindingLowerConstraints prob x y ↔ prob.lowerCon q x y = 0 := by
  simp [bindingLowerConstraints_def]

variable {n m P Q : ℕ} (prob : EuclideanBilevelProgram n m P Q)

/-- Savard–Gauvin auxiliary linear-quadratic bilevel subproblem at `(x, y, λ)` with active index
set `bindingLowerConstraints prob x y`. -/
noncomputable def savardGauvinAux (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    SavardGauvinSubproblem (Fin P) (Fin Q) (Fin m → ℝ) (n := n) :=
  { prog := prob, baseX := x, baseY := y,
    activeIdx := bindingLowerConstraints prob x y, multipliers := lam }
theorem savardGauvinAux_def (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    savardGauvinAux prob x y lam =
      { prog := prob, baseX := x, baseY := y,
        activeIdx := bindingLowerConstraints prob x y, multipliers := lam } := by rfl
@[simp] lemma savardGauvinAux_prog (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    (savardGauvinAux prob x y lam).prog = prob := by rfl
@[simp] lemma savardGauvinAux_baseX (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    (savardGauvinAux prob x y lam).baseX = x := by rfl
@[simp] lemma savardGauvinAux_baseY (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    (savardGauvinAux prob x y lam).baseY = y := by rfl
@[simp] lemma savardGauvinAux_activeIdx (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    (savardGauvinAux prob x y lam).activeIdx = bindingLowerConstraints prob x y := by rfl
@[simp] lemma savardGauvinAux_multipliers (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    (savardGauvinAux prob x y lam).multipliers = lam := by rfl

private lemma hasFDerivAt_inl_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (y : F) :
    HasFDerivAt (fun x' : E ↦ (x', y)) (ContinuousLinearMap.inl ℝ E F) x :=
  (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
private lemma hasFDerivAt_inr_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) (y : F) :
    HasFDerivAt (fun y' : F ↦ (x, y')) (ContinuousLinearMap.inr ℝ E F) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)

/-- Partial Fréchet decomposition of the Savard–Gauvin auxiliary upper-level objective:
`D F(x, y)(z, w) = D_x F(x, y) z + D_y F(x, y) w`. -/
theorem savardGauvinAux_upperObj_eq_partial_sum (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ)
    (hF : DifferentiableAt ℝ (Function.uncurry prob.upperObj) (x, y))
    (z : Fin n → ℝ) (w : Fin m → ℝ) :
    (savardGauvinAux prob x y lam).upperObj z w =
      fderiv ℝ (fun x' ↦ prob.upperObj x' y) x z +
        fderiv ℝ (fun y' ↦ prob.upperObj x y') y w := by
  rw [SavardGauvinSubproblem.upperObj_apply, savardGauvinAux_prog, savardGauvinAux_baseX,
    savardGauvinAux_baseY]
  have hx : HasFDerivAt (fun x' ↦ prob.upperObj x' y)
      ((fderiv ℝ (Function.uncurry prob.upperObj) (x, y)).comp
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ))) x := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hF.hasFDerivAt.comp x (hasFDerivAt_inl_slice x y)
  have hy : HasFDerivAt (fun y' ↦ prob.upperObj x y')
      ((fderiv ℝ (Function.uncurry prob.upperObj) (x, y)).comp
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))) y := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hF.hasFDerivAt.comp y (hasFDerivAt_inr_slice x y)
  rw [hx.fderiv, hy.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← map_add]; congr 1; ext <;> simp

/-- Under lower Lagrangian stationarity on `ℐ(x)`, the equality constraint of `savardGauvinAux`
is equivalent to linearized complementarity `∑ q ∈ ℐ(x), λ_q D g_q(x, y)(z, w) = 0`. -/
theorem savardGauvin_eq_constraint_iff_compl {x : Fin n → ℝ} {y : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry prob.lowerObj) (x, y))
    (hg : ∀ q ∈ bindingLowerConstraints prob x y,
      DifferentiableAt ℝ (Function.uncurry (prob.lowerCon q)) (x, y))
    (hstat : fderiv ℝ (fun y' ↦
      activeLagrangian prob (bindingLowerConstraints prob x y) x y' lam) y = 0)
    (z : Fin n → ℝ) (w : Fin m → ℝ) :
    fderiv ℝ (fun y' ↦ prob.lowerObj x y') y w =
      -(fderiv ℝ (fun x' ↦ prob.lowerObj x' y) x z) +
        fderiv ℝ (fun x' ↦
          activeLagrangian prob (bindingLowerConstraints prob x y) x' y lam) x z ↔
      ∑ q ∈ bindingLowerConstraints prob x y,
        lam q * fderiv ℝ (Function.uncurry (prob.lowerCon q)) (x, y) (z, w) = 0 :=
  (savardGauvinAux prob x y lam).eq_constraint_iff_linearized_compl hf hg hstat z w

/-- **Savard–Gauvin reaction-path tangent feasibility**: along a right-differentiable
lower-feasible path `(x(t), y(t))` with multipliers `λ(t) → λ` satisfying complementarity near
`0⁺`, `(z, w)` is lower-level feasible in `savardGauvinAux prob x y lam`. -/
theorem savardGauvin_tangent_feasible {x : Fin n → ℝ} {y : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry prob.lowerObj) (x, y))
    (hg : ∀ q ∈ bindingLowerConstraints prob x y,
      DifferentiableAt ℝ (Function.uncurry (prob.lowerCon q)) (x, y))
    (hstat : fderiv ℝ (fun y' ↦
      activeLagrangian prob (bindingLowerConstraints prob x y) x y' lam) y = 0)
    (hlam_nn : ∀ q ∈ bindingLowerConstraints prob x y, 0 ≤ lam q)
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → Fin m → ℝ} {z : Fin n → ℝ} {w : Fin m → ℝ}
    (hx0 : xPath 0 = x) (hy0 : yPath 0 = y)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hfeas_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), yPath t ∈ prob.lowerFeasibleSet (xPath t))
    {lamPath : ℝ → Fin Q → ℝ} (hlam_lim : Tendsto lamPath (𝓝[>] (0 : ℝ)) (𝓝 lam))
    (hcomp_ev : ∀ q ∈ bindingLowerConstraints prob x y, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath t q * prob.lowerCon q (xPath t) (yPath t) = 0) :
    (savardGauvinAux prob x y lam).IsLowerFeasible z w :=
  (savardGauvinAux prob x y lam).isLowerFeasible_along_path hf hg
    (fun _ hq ↦ mem_bindingLowerConstraints_iff.mp hq) hstat hlam_nn hx0 hy0 hx_deriv hy_deriv
    hfeas_ev hlam_lim hcomp_ev

/-- Canonical `BilevelProgram` embedding of `savardGauvinAux prob x y lam`. -/
noncomputable def savardGauvinAuxToBilevelProgram
    (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) :
    BilevelProgram (Fin n → ℝ) (Fin m → ℝ) (Fin n ⊕ Fin n)
      ({q // q ∈ bindingLowerConstraints prob x y} ⊕ Bool) :=
  (savardGauvinAux prob x y lam).toBilevelProgram

/-- Optimistic optimality in `savardGauvinAuxToBilevelProgram` coincides with minimizing
`upperObj` over unit-box directions `z` and lower-optimal shifts `w`. -/
theorem savardGauvinAux_toBilevelProgram_isOptimisticOptimum_iff
    (x : Fin n → ℝ) (y : Fin m → ℝ) (lam : Fin Q → ℝ) (z : Fin n → ℝ) (w : Fin m → ℝ) :
    (savardGauvinAuxToBilevelProgram prob x y lam).IsOptimisticOptimum (z, w) ↔
      (SavardGauvinSubproblem.IsUnitBoxDir z ∧
        (savardGauvinAux prob x y lam).IsLowerOptimal z w) ∧
      ∀ z' w', SavardGauvinSubproblem.IsUnitBoxDir z' →
        (savardGauvinAux prob x y lam).IsLowerOptimal z' w' →
          (savardGauvinAux prob x y lam).upperObj z w ≤
            (savardGauvinAux prob x y lam).upperObj z' w' :=
  (savardGauvinAux prob x y lam).toBilevelProgram_isOptimisticOptimum_iff

/-- **Savard–Gauvin reaction-path lower-level QP optimality**: along a right-differentiable
`C^2` lower-KKT path `(x(t), y(t), λ(t))` satisfying second-order nonnegativity on the strongly
active subspace, the tangent shift `w` is lower-optimal in `savardGauvinAux prob x y lam`. -/
theorem savardGauvin_tangent_isLowerOptimal {x : Fin n → ℝ} {y : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hf_c2 : ContDiffAt ℝ 2 (Function.uncurry prob.lowerObj) (x, y))
    (hg_c2 : ∀ q ∈ bindingLowerConstraints prob x y,
      ContDiffAt ℝ 2 (Function.uncurry (prob.lowerCon q)) (x, y))
    (hsosc : ∀ δ : Fin m → ℝ,
      (∀ q ∈ bindingLowerConstraints prob x y, lam q ≠ 0 →
        fderiv ℝ (fun y' ↦ prob.lowerCon q x y') y δ = 0) →
      0 ≤ fderiv ℝ (fderiv ℝ (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        activeLagrangian prob (bindingLowerConstraints prob x y) p.1 p.2 lam))
        (x, y) (0, δ) (0, δ))
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → Fin m → ℝ} {lamPath : ℝ → Fin Q → ℝ}
    {z : Fin n → ℝ} {w : Fin m → ℝ} {mu : Fin Q → ℝ}
    (hx0 : xPath 0 = x) (hy0 : yPath 0 = y)
    (hlam0 : ∀ q ∈ bindingLowerConstraints prob x y, lamPath 0 q = lam q)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hlam_deriv : ∀ q ∈ bindingLowerConstraints prob x y,
      HasDerivWithinAt (fun t ↦ lamPath t q) (mu q) (Set.Ici 0) 0)
    (hfeas_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), yPath t ∈ prob.lowerFeasibleSet (xPath t))
    (hlam_ev_nn : ∀ q ∈ bindingLowerConstraints prob x y, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ lamPath t q)
    (hcomp_ev : ∀ q ∈ bindingLowerConstraints prob x y, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      lamPath t q * prob.lowerCon q (xPath t) (yPath t) = 0)
    (hstat_ev : ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      fderiv ℝ (fun y' ↦ activeLagrangian prob (bindingLowerConstraints prob x y)
        (xPath t) y' (lamPath t)) (yPath t) = 0) :
    (savardGauvinAux prob x y lam).IsLowerOptimal z w :=
  (savardGauvinAux prob x y lam).isLowerOptimal_along_kkt_path hf_c2 hg_c2
    (fun _ hq ↦ mem_bindingLowerConstraints_iff.mp hq) hsosc hx0 hy0 hlam0 hx_deriv hy_deriv
    hlam_deriv hfeas_ev hlam_ev_nn hcomp_ev hstat_ev

/-- **Savard–Gauvin first-order strict decrease**: if `(savardGauvinAux prob x y lam).upperObj`
is negative at `(z, w)`, any right-differentiable path through `(x, y)` with tangent `(z, w)`
strictly decreases `F` near `0⁺`. -/
theorem savardGauvin_strict_descent {x : Fin n → ℝ} {y : Fin m → ℝ} {lam : Fin Q → ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry prob.upperObj) (x, y))
    {xPath : ℝ → Fin n → ℝ} {yPath : ℝ → Fin m → ℝ} {z : Fin n → ℝ} {w : Fin m → ℝ}
    (hx0 : xPath 0 = x) (hy0 : yPath 0 = y)
    (hx_deriv : HasDerivWithinAt xPath z (Set.Ici 0) 0)
    (hy_deriv : HasDerivWithinAt yPath w (Set.Ici 0) 0)
    (hdesc : (savardGauvinAux prob x y lam).upperObj z w < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), prob.upperObj (xPath t) (yPath t) < prob.upperObj x y :=
  (savardGauvinAux prob x y lam).strict_decrease_along_path_of_savardGauvin hF hx0 hy0 hx_deriv
    hy_deriv hdesc

end SavardGauvin

/-! ### 5. Exterior Penalty & Penalized KKT Complementarity -/

section PenaltyMethods
/-- Exterior penalty predicate for `S ⊆ α`: zero on `S` and strictly positive outside `S`. -/
def IsExteriorPenalty {α : Type*} (S : Set α) (π : α → ℝ) : Prop :=
  (∀ a ∈ S, π a = 0) ∧ (∀ a ∉ S, 0 < π a)
theorem isExteriorPenalty_def {α : Type*} (S : Set α) (π : α → ℝ) :
    IsExteriorPenalty S π = ((∀ a ∈ S, π a = 0) ∧ (∀ a ∉ S, 0 < π a)) := by rfl
@[simp] lemma isExteriorPenalty_iff {α : Type*} {S : Set α} {π : α → ℝ} :
    IsExteriorPenalty S π ↔ (∀ a ∈ S, π a = 0) ∧ (∀ a ∉ S, 0 < π a) := by rfl

variable {U L ιU ιL : Type*} [Fintype ιL] (prob : BilevelProgram U L ιU ιL)

/-- Exact `ℓ₁` lower-constraint violation penalty `∑ q, max 0 (g_q(x, y))`. -/
def lowerViolationPenalty (x : U) (y : L) : ℝ := ∑ q : ιL, max 0 (prob.lowerCon q x y)
theorem lowerViolationPenalty_def (x : U) (y : L) :
    lowerViolationPenalty prob x y = ∑ q : ιL, max 0 (prob.lowerCon q x y) := by rfl
@[simp] lemma lowerViolationPenalty_apply (x : U) (y : L) :
    lowerViolationPenalty prob x y = ∑ q : ιL, max 0 (prob.lowerCon q x y) := by rfl

/-- `lowerViolationPenalty prob x` is a genuine exterior penalty for `prob.lowerFeasibleSet x`. -/
theorem isExteriorPenalty_lowerViolationPenalty (x : U) :
    IsExteriorPenalty (prob.lowerFeasibleSet x) (lowerViolationPenalty prob x) := by
  refine ⟨fun y hy ↦ Finset.sum_eq_zero fun q _ ↦
    max_eq_left (prob.mem_lowerFeasibleSet_iff.mp hy q), fun y hy ↦ ?_⟩
  rw [BilevelProgram.mem_lowerFeasibleSet_iff] at hy; push Not at hy; rcases hy with ⟨q₀, hq₀⟩
  exact Finset.sum_pos' (fun _ _ ↦ le_max_left 0 _)
    ⟨q₀, Finset.mem_univ q₀, lt_max_of_lt_right hq₀⟩

/-- Complementarity slackness penalty `∑ q, (-λ_q g_q(x, y))` for penalized KKT reductions. -/
def complementarityPenalty (x : U) (y : L) (lam : ιL → ℝ) : ℝ :=
  ∑ q : ιL, (-lam q * prob.lowerCon q x y)
theorem complementarityPenalty_def (x : U) (y : L) (lam : ιL → ℝ) :
    complementarityPenalty prob x y lam = ∑ q : ιL, (-lam q * prob.lowerCon q x y) := by rfl
@[simp] lemma complementarityPenalty_apply (x : U) (y : L) (lam : ιL → ℝ) :
    complementarityPenalty prob x y lam = ∑ q : ιL, (-lam q * prob.lowerCon q x y) := by rfl

/-- For `y ∈ Ω(x)` and `λ ≥ 0`, `complementarityPenalty prob x y lam` is nonnegative. -/
theorem complementarityPenalty_nonneg {x : U} {y : L} {lam : ιL → ℝ}
    (hy : y ∈ prob.lowerFeasibleSet x) (hlam : ∀ q, 0 ≤ lam q) :
    0 ≤ complementarityPenalty prob x y lam :=
  Finset.sum_nonneg fun q _ ↦ by
    have := mul_nonpos_of_nonneg_of_nonpos (hlam q)
      (prob.mem_lowerFeasibleSet_iff.mp hy q); linarith

/-- For `y ∈ Ω(x)` and `λ ≥ 0`, `complementarityPenalty = 0` iff `∀ q, λ_q g_q(x, y) = 0`. -/
theorem complementarityPenalty_eq_zero_iff {x : U} {y : L} {lam : ιL → ℝ}
    (hy : y ∈ prob.lowerFeasibleSet x) (hlam : ∀ q, 0 ≤ lam q) :
    complementarityPenalty prob x y lam = 0 ↔ ∀ q, lam q * prob.lowerCon q x y = 0 := by
  rw [complementarityPenalty_apply, Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, neg_mul, neg_eq_zero, forall_true_left]
  · intro q _
    have := mul_nonpos_of_nonneg_of_nonpos (hlam q)
      (prob.mem_lowerFeasibleSet_iff.mp hy q); linarith
end PenaltyMethods

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses
/-- Concrete convex bilevel program on `ℝ¹ × ℝ¹`: minimize `x₀ + y₀` subject to `x₀ ≥ 0` and
`y ∈ argmin { (y₀ - x₀)² | y₀ ≥ x₀ + 1 }`. -/
def slaterWitnessProgram : EuclideanBilevelProgram 1 1 1 1 :=
  { upperObj := fun x y ↦ x 0 + y 0, lowerObj := fun x y ↦ (y 0 - x 0) ^ 2,
    upperCon := fun _ x _ ↦ -x 0, lowerCon := fun _ x y ↦ x 0 + 1 - y 0 }

/-- Concrete witness instantiating `kkt_single_level_reduction_iff_of_slater` at `(0, 1)`. -/
theorem slaterWitness_kkt_reduction :
    slaterWitnessProgram.IsOptimisticOptimum (fun _ ↦ 0, fun _ ↦ 1) ∧
      ∃ lam, IsKKTReducedOptimum slaterWitnessProgram (fun _ ↦ 0, fun _ ↦ 1, lam) := by
  let e0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  let pX : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ := e0.comp (ContinuousLinearMap.fst ℝ _ _)
  let pY : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ := e0.comp (ContinuousLinearMap.snd ℝ _ _)
  have hf_conv : ∀ x, ConvexOn ℝ Set.univ (slaterWitnessProgram.lowerObj x) := fun x ↦ by
    refine ⟨convex_univ, fun y _ z _ a b ha _ hab ↦ ?_⟩
    have hb' : b = 1 - a := by linarith
    dsimp [slaterWitnessProgram]; rw [hb']
    have hid : a * (y 0 - x 0) ^ 2 + (1 - a) * (z 0 - x 0) ^ 2 -
        (a * y 0 + (1 - a) * z 0 - x 0) ^ 2 = a * (1 - a) * (y 0 - z 0) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha (show 0 ≤ 1 - a by linarith)) (sq_nonneg (y 0 - z 0))]
  have hg_conv : ∀ x q, ConvexOn ℝ Set.univ (fun w ↦ slaterWitnessProgram.lowerCon q x w) :=
    fun x _ ↦ ⟨convex_univ, fun y _ z _ a b _ _ hab ↦ by
      have hb' : b = 1 - a := by linarith
      rw [hb']; dsimp [slaterWitnessProgram]; linarith⟩
  have hf_diff : ∀ x y, DifferentiableAt ℝ (slaterWitnessProgram.lowerObj x) y := fun x _ ↦
    (e0.differentiableAt.sub (differentiableAt_const (x 0))).pow 2
  have hg_diff : ∀ q x y,
      DifferentiableAt ℝ (Function.uncurry (slaterWitnessProgram.lowerCon q)) (x, y) :=
    fun _ _ _ ↦ (pX.differentiableAt.add (differentiableAt_const 1)).sub pY.differentiableAt
  have hslater : ∀ x ∈ Prod.fst '' slaterWitnessProgram.constraintSet,
      ∃ yStrict, ∀ q, slaterWitnessProgram.lowerCon q x yStrict < 0 := fun x _ ↦
    ⟨fun _ ↦ x 0 + 2, fun _ ↦ by dsimp [slaterWitnessProgram]; linarith⟩
  have hopt : slaterWitnessProgram.IsOptimisticOptimum (fun _ ↦ 0, fun _ ↦ 1) := by
    rw [BilevelProgram.isOptimisticOptimum_iff]; refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [BilevelProgram.mem_inducibleRegion_iff, BilevelProgram.mem_constraintSet_iff,
        BilevelProgram.mem_reactionSet_iff, BilevelProgram.mem_lowerFeasibleSet_iff]
      refine ⟨⟨fun _ ↦ by norm_num [slaterWitnessProgram],
        fun _ ↦ by norm_num [slaterWitnessProgram]⟩,
        fun _ ↦ by norm_num [slaterWitnessProgram], fun z hz ↦ ?_⟩
      have hz0 := slaterWitnessProgram.mem_lowerFeasibleSet_iff.mp hz 0
      dsimp [slaterWitnessProgram] at hz0 ⊢; nlinarith
    · rcases slaterWitnessProgram.mem_inducibleRegion_iff.mp hw with ⟨hwΦ, _⟩
      rcases slaterWitnessProgram.mem_constraintSet_iff.mp hwΦ with ⟨hU, hL⟩
      have hx0 := hU 0; have hy0 := hL 0; dsimp [slaterWitnessProgram] at hx0 hy0 ⊢; linarith
  exact ⟨hopt, (kkt_single_level_reduction_iff_of_slater slaterWitnessProgram hf_conv hg_conv
    hf_diff hg_diff hslater _ _).mp hopt⟩

/-- Concrete linear bilevel program on `ℝ¹ × ℝ¹`: minimize `x₀ + 2 y₀` subject to `0 ≤ x₀ ≤ 1`
and `y ∈ argmin { y₀ | x₀ + 1 ≤ y₀ ≤ 3 }`. -/
def linearDualWitnessProgram : EuclideanLinearBilevelProgram 1 1 2 2 :=
  { upperCostX := ![1], upperCostY := ![2],
    upperMatX := Matrix.of ![![1], ![-1]], upperMatY := Matrix.of ![![0], ![0]],
    upperRhs := ![0, -1], lowerCost := ![1],
    lowerMatX := Matrix.of ![![-1], ![0]], lowerMatY := Matrix.of ![![1], ![-1]],
    lowerRhs := ![1, -3] }

/-- Concrete witness instantiating `linear_bilevel_dual_reduction_iff` at `(0, 1)` with optimal
dual vector `λ⋆ = (1, 0)`. -/
theorem linearDualWitness_reduction :
    linearDualWitnessProgram.toBilevelProgram.IsOptimisticOptimum (![0], ![1]) ∧
      IsLowerDualOptimal linearDualWitnessProgram ![0] ![1, 0] ∧
      linearDualWitnessProgram.IsSingleLevelDualFeasible ![0] ![1] ![1, 0] := by
  have hdual_eq : linearDualWitnessProgram.lowerMatYᵀ *ᵥ ![1, 0] =
      linearDualWitnessProgram.lowerCost := by
    ext j; fin_cases j
    norm_num [linearDualWitnessProgram, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hfeas : linearDualWitnessProgram.IsSingleLevelDualFeasible ![0] ![1] ![1, 0] := by
    rw [LinearBilevelProgram.isSingleLevelDualFeasible_iff]
    refine ⟨fun p ↦ by fin_cases p <;> norm_num [linearDualWitnessProgram, Matrix.mulVec,
        dotProduct],
      fun q ↦ by fin_cases q <;> norm_num [linearDualWitnessProgram, Matrix.mulVec, dotProduct],
      hdual_eq, fun q ↦ by fin_cases q <;> norm_num,
      by norm_num [linearDualWitnessProgram, Matrix.mulVec, dotProduct]⟩
  have hopt : linearDualWitnessProgram.toBilevelProgram.IsOptimisticOptimum (![0], ![1]) := by
    rw [linearDualWitnessProgram.isOptimisticOptimum_iff_exists_dual]
    refine ⟨![1, 0], hfeas, fun x' y' lam' hf ↦ ?_⟩
    rcases LinearBilevelProgram.isSingleLevelDualFeasible_iff.mp hf with ⟨hU, hL, _, _, _⟩
    have hx0 := hU 0; have hy0 := hL 0
    simp [linearDualWitnessProgram, dotProduct] at hx0 hy0 ⊢; linarith
  have hdual : IsLowerDualOptimal linearDualWitnessProgram ![0] ![1, 0] := by
    refine ⟨⟨hdual_eq, fun q ↦ by fin_cases q <;> norm_num⟩, fun lam' hlam' ↦ ?_⟩
    rcases isLowerDualFeasible_iff.mp hlam' with ⟨heq, hnn⟩
    have heq0 := congr_fun heq 0; have hnn1 := hnn 1
    simp [linearDualWitnessProgram, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_two] at heq0 ⊢; linarith
  exact ⟨hopt, hdual, hfeas⟩

/-- Concrete witness instantiating `savardGauvin_tangent_isLowerOptimal` and
`savardGauvin_strict_descent` on `slaterWitnessProgram` at `(1, 2)` with `λ = (2)`. -/
theorem savardGauvinWitness_strict_descent :
    let x0 : Fin 1 → ℝ := fun _ ↦ 1; let y0 : Fin 1 → ℝ := fun _ ↦ 2
    let z : Fin 1 → ℝ := fun _ ↦ -1
    SavardGauvinSubproblem.IsUnitBoxDir z ∧
      (0 : Fin 1) ∈ bindingLowerConstraints slaterWitnessProgram x0 y0 ∧
      (savardGauvinAux slaterWitnessProgram x0 y0 (fun _ ↦ 2)).IsLowerOptimal z z ∧
      (savardGauvinAux slaterWitnessProgram x0 y0 (fun _ ↦ 2)).upperObj z z = -2 ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), (y0 + t • z) ∈ slaterWitnessProgram.reactionSet (x0 + t • z)) ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ), slaterWitnessProgram.upperObj (x0 + t • z) (y0 + t • z) <
        slaterWitnessProgram.upperObj x0 y0) := by
  intro x0 y0 z
  let e0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  let pX : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ := e0.comp (ContinuousLinearMap.fst ℝ _ _)
  let pY : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ := e0.comp (ContinuousLinearMap.snd ℝ _ _)
  have hF_fd : HasFDerivAt (Function.uncurry slaterWitnessProgram.upperObj) (pX + pY) (x0, y0) :=
    (pX + pY).hasFDerivAt
  have hval : (savardGauvinAux slaterWitnessProgram x0 y0 (fun _ ↦ 2)).upperObj z z = -2 := by
    rw [SavardGauvinSubproblem.upperObj_apply, savardGauvinAux_prog, savardGauvinAux_baseX,
      savardGauvinAux_baseY, hF_fd.fderiv]; norm_num [pX, pY, e0, z]
  have hx_d : HasDerivWithinAt (fun t : ℝ ↦ x0 + t • z) z (Set.Ici 0) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add x0).hasDerivWithinAt
  have hy_d : HasDerivWithinAt (fun t : ℝ ↦ y0 + t • z) z (Set.Ici 0) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add y0).hasDerivWithinAt
  have hreact : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (y0 + t • z) ∈ slaterWitnessProgram.reactionSet (x0 + t • z) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [BilevelProgram.mem_reactionSet_iff, BilevelProgram.mem_lowerFeasibleSet_iff]
    refine ⟨fun _ ↦ by dsimp [slaterWitnessProgram, x0, y0, z]; linarith, fun y' hy' ↦ ?_⟩
    have hy'0 := slaterWitnessProgram.mem_lowerFeasibleSet_iff.mp hy' 0
    dsimp [slaterWitnessProgram, x0, y0, z] at hy'0 ⊢; nlinarith
  have hact0 : (0 : Fin 1) ∈ bindingLowerConstraints slaterWitnessProgram x0 y0 := by
    simp [slaterWitnessProgram, x0, y0]; norm_num
  have hact_univ : bindingLowerConstraints slaterWitnessProgram x0 y0 = {0} := by
    ext q; fin_cases q; simpa using hact0
  have hf_c2 : ContDiffAt ℝ 2 (Function.uncurry slaterWitnessProgram.lowerObj) (x0, y0) := by
    have hfun : Function.uncurry slaterWitnessProgram.lowerObj = fun p ↦ (pY p - pX p) ^ 2 := by
      ext ⟨_, _⟩; rfl
    rw [hfun]; exact ((pY.contDiff.sub pX.contDiff).pow 2).contDiffAt
  have hg_c2 : ∀ q ∈ bindingLowerConstraints slaterWitnessProgram x0 y0,
      ContDiffAt ℝ 2 (Function.uncurry (slaterWitnessProgram.lowerCon q)) (x0, y0) := fun q _ ↦ by
    have hfun : Function.uncurry (slaterWitnessProgram.lowerCon q) =
        fun p ↦ (pX p + 1) - pY p := by ext ⟨_, _⟩; rfl
    rw [hfun]; exact ((pX.contDiff.add contDiff_const).sub pY.contDiff).contDiffAt
  have hopt_z : (savardGauvinAux slaterWitnessProgram x0 y0 (fun _ ↦ 2)).IsLowerOptimal z z := by
    refine savardGauvin_tangent_isLowerOptimal slaterWitnessProgram hf_c2 hg_c2
      (fun δ hδ ↦ ?_) (by simp) (by simp) (fun _ _ ↦ rfl) hx_d hy_d
      (fun _ _ ↦ hasDerivWithinAt_const 0 (Set.Ici 0) 2)
      (hreact.mono fun _ ht ↦ (slaterWitnessProgram.mem_reactionSet_iff.mp ht).1)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by norm_num)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        dsimp [slaterWitnessProgram, x0, y0, z]; ring)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    · have hg0 : HasFDerivAt (fun y' ↦ slaterWitnessProgram.lowerCon 0 x0 y') (0 - e0) y0 :=
        (hasFDerivAt_const (x0 0 + 1) y0).sub e0.hasFDerivAt
      have h0 := hδ 0 hact0 (by norm_num); rw [hg0.fderiv] at h0
      have hδ0 : δ = 0 := by ext i; fin_cases i; simpa [e0] using h0
      rw [hδ0, Prod.mk_zero_zero, map_zero]
    · have hLt : (fun y' ↦ activeLagrangian slaterWitnessProgram
          (bindingLowerConstraints slaterWitnessProgram x0 y0) (x0 + t • z) y' (fun _ ↦ 2)) =
          fun y' ↦ (e0 y' - (2 - t)) ^ 2 + 1 := by
        ext y'; rw [hact_univ]; simp [activeLagrangian_apply, slaterWitnessProgram, x0, z, e0]
        ring
      have hd := ((e0.hasFDerivAt (x := y0 + t • z).sub_const (2 - t)).pow 2).add_const (1 : ℝ)
      rw [hLt, hd.fderiv]; ext w'; simp [e0, y0, z]
  exact ⟨SavardGauvinSubproblem.isUnitBoxDir_iff.mpr fun _ ↦ by norm_num [z], hact0, hopt_z,
    hval, hreact, savardGauvin_strict_descent slaterWitnessProgram hF_fd.differentiableAt
      (by simp) (by simp) hx_d hy_d (by linarith [hval])⟩
end NonVacuityWitnesses
end
end Papers.arxiv_2511_03448
