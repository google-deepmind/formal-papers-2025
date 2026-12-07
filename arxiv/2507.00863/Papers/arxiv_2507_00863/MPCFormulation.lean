module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh, "REAP-T:
   A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control",
   arXiv:2507.00863, https://arxiv.org/abs/2507.00863v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00863.SystemAndConstraints
public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.CondensedLQR

import TauCeti.Analysis.Matrix.QuadraticBounds
import Mathlib.Topology.Order.Compact

/-!
# Weighted Quadratic Forms and Finite-Horizon MPC Formulation

This module formalizes the weighted quadratic norms, finite-horizon Model Predictive Control
(MPC) cost functional, feasibility, region of attraction, convexity, existence, and uniqueness
results from Amiri and Hosseinzadeh (*REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early
Termination Model Predictive Control*, `arXiv:2507.00863`, Sections 2.1 and 3.4):

1. **Weighted quadratic forms**: `quadWeightNormSq`, `quadWeightNormSq_nonneg`,
   `quadWeightNormSq_pos`, `exists_pos_mul_dotProduct_le_quadWeightNormSq`.
2. **MPC problem**: `mpcPredState`, `mpcCost`, `IsMPCFeasible`, `regionOfAttraction`,
   `IsMPCOptimal`, convexity (`convex_mpcFeasibleSet`, `convex_regionOfAttraction`), existence
   (`exists_mpcOptimal_of_mem_regionOfAttraction`), and uniqueness (`mpcOptimal_unique_on_horizon`).

## Main declarations

- `quadWeightNormSq`, `quadWeightNormSq_def`, `quadWeightNormSq_apply`, `quadWeightNormSq_nonneg`,
  `quadWeightNormSq_pos`, `exists_pos_mul_dotProduct_le_quadWeightNormSq`.
- `mpcPredState`, `mpcPredState_def`, `mpcPredState_zero`, `mpcPredState_succ`,
  `mpcPredState_sub_steadyState`, `mpcCost`, `mpcCost_def`, `mpcCost_zero`, `mpcCost_succ`,
  `mpcCost_eq_lqrFiniteCost`, `mpcCost_nonneg`, `mpcCost_eq_zero_at_steadyState`.
- `IsMPCFeasible`, `isMPCFeasible_def`, `isMPCFeasible_iff`, `regionOfAttraction`,
  `regionOfAttraction_def`, `mem_regionOfAttraction_iff`, `IsMPCOptimal`, `isMPCOptimal_def`,
  `isMPCOptimal_iff`, `convex_mpcFeasibleSet`, `convex_regionOfAttraction`,
  `exists_mpcOptimal_of_mem_regionOfAttraction`, `mpcOptimal_unique_on_horizon`.
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2507_00863

section WeightedQuadratic

/-- Weighted squared Euclidean norm $\|v\|_Q^2 = v^\top Q v$ on `d → ℝ`. -/
@[expose] def quadWeightNormSq {d : Type*} [Fintype d] (Q : Matrix d d ℝ) (v : d → ℝ) : ℝ :=
  v ⬝ᵥ (Q *ᵥ v)

/-- Definitional unfolding of `quadWeightNormSq`. -/
theorem quadWeightNormSq_def {d : Type*} [Fintype d] (Q : Matrix d d ℝ) (v : d → ℝ) :
    quadWeightNormSq Q v = v ⬝ᵥ (Q *ᵥ v) := rfl

/-- Pointwise evaluation of `quadWeightNormSq`. -/
@[simp, grind =]
lemma quadWeightNormSq_apply {d : Type*} [Fintype d] (Q : Matrix d d ℝ) (v : d → ℝ) :
    quadWeightNormSq Q v = v ⬝ᵥ (Q *ᵥ v) := rfl

lemma quadWeightNormSq_zero {d : Type*} [Fintype d] (Q : Matrix d d ℝ) :
    quadWeightNormSq Q 0 = 0 := by simp [quadWeightNormSq_apply]

lemma quadWeightNormSq_zero_matrix {d : Type*} [Fintype d] (v : d → ℝ) :
    quadWeightNormSq (0 : Matrix d d ℝ) v = 0 := by simp [quadWeightNormSq_apply]

lemma posDef_one_fin (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  have hex : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  simpa [dotProduct] using Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Nonnegativity of `quadWeightNormSq Q v` when `Q` is positive semidefinite. -/
theorem quadWeightNormSq_nonneg {d : Type*} [Fintype d] {Q : Matrix d d ℝ}
    (hQ : Q.PosSemidef) (v : d → ℝ) : 0 ≤ quadWeightNormSq Q v := by
  simpa only [quadWeightNormSq_apply, star_trivial] using hQ.dotProduct_mulVec_nonneg v

/-- Strict positivity of `quadWeightNormSq Q v` when `Q` is positive definite and `v ≠ 0`. -/
theorem quadWeightNormSq_pos {d : Type*} [Fintype d] {Q : Matrix d d ℝ}
    (hQ : Q.PosDef) {v : d → ℝ} (hv : v ≠ 0) : 0 < quadWeightNormSq Q v := by
  simpa only [quadWeightNormSq_apply, star_trivial] using hQ.dotProduct_mulVec_pos hv

/-- Uniform positive coercivity lower bound $\mu (v \cdot v) \le \|v\|_Q^2$ for a positive
definite matrix `Q`. -/
theorem exists_pos_mul_dotProduct_le_quadWeightNormSq {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.PosDef) :
    ∃ μ > 0, ∀ v : d → ℝ, μ * (v ⬝ᵥ v) ≤ quadWeightNormSq Q v := by
  classical
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Q) continuous_const fun _ ↦ hQ
  refine ⟨μ, hμ, fun v ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ ^ 2 = v ⬝ᵥ v := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  simpa [quadWeightNormSq_apply, hnorm_sq, Matrix.toQuadraticForm'_apply] using
    (hbds () (WithLp.toLp 2 v)).1

lemma quadWeightNormSq_mulVec {a b : Type*} [Fintype a] [Fintype b]
    (S : Matrix a a ℝ) (M : Matrix a b ℝ) (v : b → ℝ) :
    quadWeightNormSq S (M *ᵥ v) = quadWeightNormSq (Mᵀ * S * M) v := by
  rw [quadWeightNormSq_apply, quadWeightNormSq_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Mᵀ (S *ᵥ (M *ᵥ v)),
    Matrix.vecMul_transpose]

private lemma quadWeightNormSq_convex_combo_eq {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.IsSymm) (u v : d → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * quadWeightNormSq Q u + b * quadWeightNormSq Q v -
        quadWeightNormSq Q (a • u + b • v) =
      a * b * quadWeightNormSq Q (u - v) := by
  have hsym : u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := hQ.dotProduct_mulVec_comm
  simp only [quadWeightNormSq_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hsym]
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  subst ha
  ring

lemma continuous_mulVec_comp {a b E : Type*} [Fintype b] [TopologicalSpace E]
    (M : Matrix a b ℝ) {g : E → b → ℝ} (hg : Continuous g) : Continuous (fun z ↦ M *ᵥ g z) :=
  continuous_pi fun _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hg)

lemma continuous_quadWeightNormSq_comp {d E : Type*} [Fintype d] [TopologicalSpace E]
    (Q : Matrix d d ℝ) {g : E → d → ℝ} (hg : Continuous g) :
    Continuous (fun z ↦ quadWeightNormSq Q (g z)) := by
  simp only [quadWeightNormSq_apply]
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp hg).mul ((continuous_apply i).comp (continuous_mulVec_comp Q hg))

end WeightedQuadratic

section MPCProblem

/-- Predicted state $\hat{x}(s|k)$ at horizon step `s` starting from initial state `x₀` under
control sequence `u`. -/
@[expose] def mpcPredState {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) : n → ℝ :=
  sys.stateTraj x₀ u s

/-- Definitional unfolding of `mpcPredState`. -/
theorem mpcPredState_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    mpcPredState sys x₀ u s = sys.stateTraj x₀ u s := rfl

/-- Initial condition $\hat{x}(0|k) = x_0$ for `mpcPredState`. -/
@[simp, grind =]
lemma mpcPredState_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcPredState sys x₀ u 0 = x₀ := rfl

/-- One-step prediction recursion $\hat{x}(s+1|k) = A \hat{x}(s|k) + B u(s|k)$ for
`mpcPredState`. -/
@[simp, grind =]
lemma mpcPredState_succ {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    mpcPredState sys x₀ u (s + 1) = sys.A *ᵥ mpcPredState sys x₀ u s + sys.B *ᵥ u s := rfl

/-- Relative to a steady-state configuration `(xr, ur)`, the predicted state error
`mpcPredState sys x₀ u s - xr` equals the linear trajectory from `x₀ - xr` driven by
`k ↦ u k - ur`. -/
theorem mpcPredState_sub_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (x₀ : n → ℝ) (u : ℕ → p → ℝ) (s : ℕ) :
    mpcPredState sys x₀ u s - xr =
      Matrix.controlTrajectory sys.A sys.B (x₀ - xr) (fun k ↦ u k - ur) s := by
  have hconst := stateTraj_eq_const_of_isSteadyState hss s
  rw [mpcPredState_def]; nth_rw 1 [← hconst]
  rw [DiscreteLTISystem.stateTraj_def, DiscreteLTISystem.stateTraj_def]
  exact (Matrix.controlTrajectory_sub sys.A sys.B x₀ xr u (fun _ ↦ ur) s).symm

private lemma mpcPredState_convex_comb {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₁ x₂ : n → ℝ) (u₁ u₂ : ℕ → p → ℝ) (a b : ℝ) (s : ℕ) :
    mpcPredState sys (a • x₁ + b • x₂) (a • u₁ + b • u₂) s =
      a • mpcPredState sys x₁ u₁ s + b • mpcPredState sys x₂ u₂ s := by
  simp only [mpcPredState_def, DiscreteLTISystem.stateTraj_def, Matrix.controlTrajectory_add,
    Matrix.controlTrajectory_smul]

lemma mpcPredState_congr {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (x₀ : n → ℝ) {u v : ℕ → p → ℝ} {s : ℕ}
    (huv : ∀ k < s, u k = v k) : mpcPredState sys x₀ u s = mpcPredState sys x₀ v s :=
  Matrix.controlTrajectory_congr (A := sys.A) (B := sys.B) huv

/-- Finite-horizon MPC tracking cost functional with horizon `N`, state weight `Qx`, input weight
`Qu`, terminal weight `QN`, and target steady-state configuration `(xr, ur)`. -/
@[expose] def mpcCost {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) : ℝ :=
  (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) +
    (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) +
    quadWeightNormSq QN (mpcPredState sys x₀ u N - xr)

/-- Definitional unfolding of `mpcCost`. -/
theorem mpcCost_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N x₀ xr ur u =
      (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) +
        (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) +
        quadWeightNormSq QN (mpcPredState sys x₀ u N - xr) := rfl

/-- At horizon `N = 0`, `mpcCost` reduces to the terminal weighted norm squared
`quadWeightNormSq QN (x₀ - xr)`. -/
@[simp, grind =]
lemma mpcCost_zero {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN 0 x₀ xr ur u = quadWeightNormSq QN (x₀ - xr) := by simp [mpcCost_def]

/-- Horizon-extension recursion for `mpcCost` at `N + 1`. -/
theorem mpcCost_succ {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN (N + 1) x₀ xr ur u =
      (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) +
        quadWeightNormSq Qx (mpcPredState sys x₀ u N - xr) +
        ((∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) +
          quadWeightNormSq Qu (u N - ur)) +
        quadWeightNormSq QN (mpcPredState sys x₀ u (N + 1) - xr) := by
  rw [mpcCost_def, Finset.sum_range_succ, Finset.sum_range_succ]

/-- At any steady-state configuration `(r, xr, ur)`, `mpcCost` equals `Matrix.lqrFiniteCost` on the
shifted error state `x₀ - xr` and shifted control sequence `fun k ↦ u k - ur`. -/
theorem mpcCost_eq_lqrFiniteCost {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → p → ℝ) :
    mpcCost sys Qx Qu QN N x₀ xr ur u =
      Matrix.lqrFiniteCost sys.A sys.B Qx Qu QN N (x₀ - xr) (fun k ↦ u k - ur) := by
  rw [mpcCost_def, Matrix.lqrFiniteCost_def, ← Finset.sum_add_distrib]
  simp_rw [mpcPredState_sub_steadyState hss, quadWeightNormSq_apply]

/-- Nonnegativity of `mpcCost` whenever `Qx`, `Qu`, and `QN` are positive semidefinite. -/
theorem mpcCost_nonneg {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosSemidef) (hQN : QN.PosSemidef)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u : ℕ → p → ℝ) :
    0 ≤ mpcCost sys Qx Qu QN N x₀ xr ur u := by
  rw [mpcCost_def]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ quadWeightNormSq_nonneg hQx _)
    (Finset.sum_nonneg fun _ _ ↦ quadWeightNormSq_nonneg hQu _)) (quadWeightNormSq_nonneg hQN _)

/-- At a steady-state configuration `(r, xr, ur)` under constant input `ur`, `mpcCost` vanishes. -/
theorem mpcCost_eq_zero_at_steadyState {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) : mpcCost sys Qx Qu QN N xr xr ur (fun _ ↦ ur) = 0 := by
  have hpred : ∀ s, mpcPredState sys xr (fun _ ↦ ur) s = xr := fun s ↦
    mpcPredState_def sys xr (fun _ ↦ ur) s ▸ stateTraj_eq_const_of_isSteadyState hss s
  simp [mpcCost_def, hpred]

private lemma mpcCost_congr {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) {u v : ℕ → p → ℝ} (huv : ∀ s < N, u s = v s) :
    mpcCost sys Qx Qu QN N x₀ xr ur u = mpcCost sys Qx Qu QN N x₀ xr ur v := by
  rw [mpcCost_def, mpcCost_def]
  have hstate : ∀ s ≤ N, mpcPredState sys x₀ u s = mpcPredState sys x₀ v s := fun s hs ↦
    mpcPredState_congr sys x₀ fun k hk ↦ huv k (lt_of_lt_of_le hk hs)
  have h1 : (∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ u s - xr)) =
      ∑ s ∈ Finset.range N, quadWeightNormSq Qx (mpcPredState sys x₀ v s - xr) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [hstate s (Finset.mem_range.mp hs).le]
  have h2 : (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u s - ur)) =
      ∑ s ∈ Finset.range N, quadWeightNormSq Qu (v s - ur) :=
    Finset.sum_congr rfl fun s hs ↦ by rw [huv s (Finset.mem_range.mp hs)]
  rw [h1, h2, hstate N le_rfl]

private lemma sum_quadWeightNormSq_convex_combo_eq {d : Type*} [Fintype d]
    {Q : Matrix d d ℝ} (hQ : Q.IsSymm) (f g : ℕ → d → ℝ) (N : ℕ) {a b : ℝ} (hab : a + b = 1) :
    a * (∑ s ∈ Finset.range N, quadWeightNormSq Q (f s)) +
        b * (∑ s ∈ Finset.range N, quadWeightNormSq Q (g s)) -
        (∑ s ∈ Finset.range N, quadWeightNormSq Q (a • f s + b • g s)) =
      a * b * ∑ s ∈ Finset.range N, quadWeightNormSq Q (f s - g s) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ quadWeightNormSq_convex_combo_eq hQ _ _ hab

private lemma mpcCost_convex_combo_eq {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} (hQx : Qx.IsSymm) (hQu : Qu.IsSymm) (hQN : QN.IsSymm)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (u₁ u₂ : ℕ → p → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    a * mpcCost sys Qx Qu QN N x₀ xr ur u₁ + b * mpcCost sys Qx Qu QN N x₀ xr ur u₂ -
        mpcCost sys Qx Qu QN N x₀ xr ur (a • u₁ + b • u₂) =
      a * b *
        ((∑ s ∈ Finset.range N,
            quadWeightNormSq Qx (mpcPredState sys x₀ u₁ s - mpcPredState sys x₀ u₂ s)) +
          (∑ s ∈ Finset.range N, quadWeightNormSq Qu (u₁ s - u₂ s)) +
          quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - mpcPredState sys x₀ u₂ N)) := by
  have hx_comb : ∀ s, mpcPredState sys x₀ (a • u₁ + b • u₂) s - xr =
      a • (mpcPredState sys x₀ u₁ s - xr) + b • (mpcPredState sys x₀ u₂ s - xr) := fun s ↦ by
    have hx₀ : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
    have hxr : xr = a • xr + b • xr := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [hx₀, hxr]; rw [mpcPredState_convex_comb, smul_sub, smul_sub]; abel
  have hu_comb : ∀ s, (a • u₁ + b • u₂) s - ur = a • (u₁ s - ur) + b • (u₂ s - ur) := fun s ↦ by
    have hur : ur = a • ur + b • ur := by rw [← add_smul, hab, one_smul]
    simp only [Pi.add_apply, Pi.smul_apply]; nth_rw 1 [hur]; rw [smul_sub, smul_sub]; abel
  have hstate := sum_quadWeightNormSq_convex_combo_eq hQx
    (fun s ↦ mpcPredState sys x₀ u₁ s - xr) (fun s ↦ mpcPredState sys x₀ u₂ s - xr) N hab
  have hinput := sum_quadWeightNormSq_convex_combo_eq hQu
    (fun s ↦ u₁ s - ur) (fun s ↦ u₂ s - ur) N hab
  simp_rw [← hx_comb, sub_sub_sub_cancel_right] at hstate
  simp_rw [← hu_comb, sub_sub_sub_cancel_right] at hinput
  have hterm :
      a * quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - xr) +
          b * quadWeightNormSq QN (mpcPredState sys x₀ u₂ N - xr) -
          quadWeightNormSq QN (mpcPredState sys x₀ (a • u₁ + b • u₂) N - xr) =
        a * b * quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - mpcPredState sys x₀ u₂ N) := by
    rw [hx_comb N, quadWeightNormSq_convex_combo_eq hQN _ _ hab, sub_sub_sub_cancel_right]
  rw [mpcCost_def, mpcCost_def, mpcCost_def]
  linarith

/-- Feasibility predicate for the finite-horizon MPC problem at initial state `x₀` and reference
`r`: stage states lie in `X`, stage inputs lie in `U`, and `(x(N|k), r) ∈ Ω`. -/
@[expose] def IsMPCFeasible {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (x₀ : n → ℝ) (r : m → ℝ) (u : ℕ → p → ℝ) : Prop :=
  (∀ s < N, mpcPredState sys x₀ u s ∈ X ∧ u s ∈ U) ∧ (mpcPredState sys x₀ u N, r) ∈ Ω

/-- Definitional unfolding of `IsMPCFeasible`. -/
theorem isMPCFeasible_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (x₀ : n → ℝ) (r : m → ℝ) (u : ℕ → p → ℝ) :
    IsMPCFeasible sys X U Ω N x₀ r u =
      ((∀ s < N, mpcPredState sys x₀ u s ∈ X ∧ u s ∈ U) ∧ (mpcPredState sys x₀ u N, r) ∈ Ω) := rfl

/-- Equivalence characterization of `IsMPCFeasible`. -/
@[simp, grind =]
lemma isMPCFeasible_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {N : ℕ} {x₀ : n → ℝ} {r : m → ℝ} {u : ℕ → p → ℝ} :
    IsMPCFeasible sys X U Ω N x₀ r u ↔
      (∀ s < N, mpcPredState sys x₀ u s ∈ X ∧ u s ∈ U) ∧ (mpcPredState sys x₀ u N, r) ∈ Ω := Iff.rfl

/-- Region of attraction of the finite-horizon MPC problem: the set of initial states `x₀`
admitting at least one feasible control sequence `u`. -/
@[expose] def regionOfAttraction {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (r : m → ℝ) : Set (n → ℝ) :=
  {x₀ | ∃ u, IsMPCFeasible sys X U Ω N x₀ r u}

/-- Definitional unfolding of `regionOfAttraction`. -/
theorem regionOfAttraction_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (N : ℕ) (r : m → ℝ) :
    regionOfAttraction sys X U Ω N r = {x₀ | ∃ u, IsMPCFeasible sys X U Ω N x₀ r u} := rfl

/-- Membership characterization for `regionOfAttraction`. -/
@[simp, grind =]
lemma mem_regionOfAttraction_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {N : ℕ} {r : m → ℝ} {x₀ : n → ℝ} :
    x₀ ∈ regionOfAttraction sys X U Ω N r ↔ ∃ u, IsMPCFeasible sys X U Ω N x₀ r u := Iff.rfl

/-- Global optimality predicate for the finite-horizon MPC problem. -/
@[expose] def IsMPCOptimal {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (r : m → ℝ) (uStar : ℕ → p → ℝ) : Prop :=
  IsMPCFeasible sys X U Ω N x₀ r uStar ∧
    ∀ u, IsMPCFeasible sys X U Ω N x₀ r u →
      mpcCost sys Qx Qu QN N x₀ xr ur uStar ≤ mpcCost sys Qx Qu QN N x₀ xr ur u

/-- Definitional unfolding of `IsMPCOptimal`. -/
theorem isMPCOptimal_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (X : Set (n → ℝ)) (U : Set (p → ℝ))
    (Ω : Set ((n → ℝ) × (m → ℝ))) (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ) (QN : Matrix n n ℝ)
    (N : ℕ) (x₀ xr : n → ℝ) (ur : p → ℝ) (r : m → ℝ) (uStar : ℕ → p → ℝ) :
    IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r uStar =
      (IsMPCFeasible sys X U Ω N x₀ r uStar ∧
        ∀ u, IsMPCFeasible sys X U Ω N x₀ r u →
          mpcCost sys Qx Qu QN N x₀ xr ur uStar ≤ mpcCost sys Qx Qu QN N x₀ xr ur u) := rfl

/-- Equivalence characterization of `IsMPCOptimal`. -/
@[simp, grind =]
lemma isMPCOptimal_iff {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ}
    {QN : Matrix n n ℝ} {N : ℕ} {x₀ xr : n → ℝ} {ur : p → ℝ} {r : m → ℝ}
    {uStar : ℕ → p → ℝ} :
    IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r uStar ↔
      IsMPCFeasible sys X U Ω N x₀ r uStar ∧
        ∀ u, IsMPCFeasible sys X U Ω N x₀ r u →
          mpcCost sys Qx Qu QN N x₀ xr ur uStar ≤ mpcCost sys Qx Qu QN N x₀ xr ur u := Iff.rfl

private lemma isMPCFeasible_convex_comb {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {r : m → ℝ}
    (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω})
    {N : ℕ} {x₁ x₂ : n → ℝ} {u₁ u₂ : ℕ → p → ℝ}
    (h₁ : IsMPCFeasible sys X U Ω N x₁ r u₁) (h₂ : IsMPCFeasible sys X U Ω N x₂ r u₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsMPCFeasible sys X U Ω N (a • x₁ + b • x₂) r (a • u₁ + b • u₂) := by
  rw [isMPCFeasible_iff] at h₁ h₂ ⊢
  refine ⟨fun s hs ↦ ⟨?_, hU (h₁.1 s hs).2 (h₂.1 s hs).2 ha hb hab⟩, ?_⟩
  · rw [mpcPredState_convex_comb]
    exact hX (h₁.1 s hs).1 (h₂.1 s hs).1 ha hb hab
  · change mpcPredState sys (a • x₁ + b • x₂) (a • u₁ + b • u₂) N ∈ {x | (x, r) ∈ Ω}
    rw [mpcPredState_convex_comb]
    exact hΩ h₁.2 h₂.2 ha hb hab

/-- Convexity of the MPC feasible control set at a fixed initial state `x₀`. -/
theorem convex_mpcFeasibleSet {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (N : ℕ) (x₀ : n → ℝ) {r : m → ℝ}
    (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω}) :
    Convex ℝ {u : ℕ → p → ℝ | IsMPCFeasible sys X U Ω N x₀ r u} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hx₀ : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
  have hcomb := isMPCFeasible_convex_comb sys hX hU hΩ hu₁ hu₂ ha hb hab
  rwa [hx₀] at hcomb

/-- Convexity of the MPC region of attraction `regionOfAttraction sys X U Ω N r`. -/
theorem convex_regionOfAttraction {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (N : ℕ) {r : m → ℝ}
    (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω}) :
    Convex ℝ (regionOfAttraction sys X U Ω N r) := by
  rintro x₁ ⟨u₁, hu₁⟩ x₂ ⟨u₂, hu₂⟩ a b ha hb hab
  exact ⟨a • u₁ + b • u₂, isMPCFeasible_convex_comb sys hX hU hΩ hu₁ hu₂ ha hb hab⟩

private def unstackFinControl {p : Type*} (N : ℕ) (v : Fin N → p → ℝ) (s : ℕ) : p → ℝ :=
  PaperLib.Optimization.unstackControl N (fun q ↦ v q.1 q.2) s

private lemma unstackFinControl_apply_of_lt {p : Type*} {N : ℕ} (v : Fin N → p → ℝ)
    {s : ℕ} (hs : s < N) : unstackFinControl N v s = v ⟨s, hs⟩ := by
  simp [unstackFinControl, PaperLib.Optimization.unstackControl_apply_of_lt _ hs]

private lemma unstackFinControl_apply_of_ge {p : Type*} {N : ℕ} (v : Fin N → p → ℝ)
    {s : ℕ} (hs : N ≤ s) : unstackFinControl N v s = 0 := by
  simp [unstackFinControl, PaperLib.Optimization.unstackControl_apply_of_ge _ hs]

private lemma continuous_unstackFinControl {p : Type*} (N s : ℕ) :
    Continuous (fun v : Fin N → p → ℝ ↦ unstackFinControl N v s) := by
  by_cases hs : s < N
  · have heq : (fun v : Fin N → p → ℝ ↦ unstackFinControl N v s) =
        fun v ↦ v (⟨s, hs⟩ : Fin N) := funext fun v ↦ unstackFinControl_apply_of_lt v hs
    exact heq ▸ continuous_apply (⟨s, hs⟩ : Fin N)
  · have heq : (fun v : Fin N → p → ℝ ↦ unstackFinControl N v s) = fun _ ↦ 0 :=
      funext fun v ↦ unstackFinControl_apply_of_ge v (Nat.le_of_not_lt hs)
    exact heq ▸ continuous_const

/-- Existence of a globally optimal MPC control sequence for any initial state in the region of
attraction when `X` is closed, `U` is compact, and the terminal slice `{x | (x, r) ∈ Ω}` is closed.
-/
theorem exists_mpcOptimal_of_mem_regionOfAttraction {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DiscreteLTISystem n p m) {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} (Qx : Matrix n n ℝ) (Qu : Matrix p p ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {x₀ : n → ℝ} (xr : n → ℝ) (ur : p → ℝ) {r : m → ℝ}
    (hX : IsClosed X) (hU : IsCompact U) (hΩ : IsClosed {x | (x, r) ∈ Ω})
    (hx₀ : x₀ ∈ regionOfAttraction sys X U Ω N r) :
    ∃ uStar : ℕ → p → ℝ, IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r uStar := by
  have hcont_state : ∀ s : ℕ,
      Continuous (fun v : Fin N → p → ℝ ↦ mpcPredState sys x₀ (unstackFinControl N v) s) := by
    intro s; induction s with
    | zero => simpa only [mpcPredState_zero] using continuous_const
    | succ s ih =>
      simp only [mpcPredState_succ]
      exact (continuous_mulVec_comp sys.A ih).add
        (continuous_mulVec_comp sys.B (continuous_unstackFinControl N s))
  let K₀ : Set (Fin N → p → ℝ) := Set.univ.pi fun _ : Fin N ↦ U
  let F : Set (Fin N → p → ℝ) :=
    {v | (∀ s : Fin N, mpcPredState sys x₀ (unstackFinControl N v) s.1 ∈ X) ∧
      (mpcPredState sys x₀ (unstackFinControl N v) N, r) ∈ Ω}
  have hF : IsClosed F := by
    have hF1 : IsClosed {v : Fin N → p → ℝ |
        ∀ s : Fin N, mpcPredState sys x₀ (unstackFinControl N v) s.1 ∈ X} := by
      rw [Set.ofPred_forall]; exact isClosed_iInter fun s : Fin N ↦ hX.preimage (hcont_state s.1)
    exact hF1.inter (hΩ.preimage (hcont_state N))
  have hK : IsCompact (K₀ ∩ F) := (isCompact_univ_pi fun _ ↦ hU).inter_right hF
  have hmem_iff : ∀ u : ℕ → p → ℝ, IsMPCFeasible sys X U Ω N x₀ r u →
      (fun s : Fin N ↦ u s.1) ∈ K₀ ∩ F := by
    intro u hu; let v : Fin N → p → ℝ := fun s ↦ u s.1
    have hstate : ∀ s ≤ N, mpcPredState sys x₀ (unstackFinControl N v) s =
        mpcPredState sys x₀ u s := fun s hs ↦
      mpcPredState_congr sys x₀ fun k hk ↦ unstackFinControl_apply_of_lt v (lt_of_lt_of_le hk hs)
    refine ⟨Set.mem_univ_pi.mpr fun s ↦ (hu.1 s.1 s.2).2, ⟨fun s ↦ ?_, ?_⟩⟩
    · rw [hstate s.1 s.2.le]; exact (hu.1 s.1 s.2).1
    · rw [hstate N le_rfl]; exact hu.2
  obtain ⟨u₀, hu₀⟩ := mem_regionOfAttraction_iff.mp hx₀
  let J : (Fin N → p → ℝ) → ℝ :=
    fun v ↦ mpcCost sys Qx Qu QN N x₀ xr ur (unstackFinControl N v)
  have hJ : Continuous J := by
    simp only [J, mpcCost_def]
    exact ((continuous_finsetSum _ fun s _ ↦
      continuous_quadWeightNormSq_comp Qx ((hcont_state s).sub continuous_const)).add
      (continuous_finsetSum _ fun s _ ↦
        continuous_quadWeightNormSq_comp Qu
          ((continuous_unstackFinControl N s).sub continuous_const))).add
      (continuous_quadWeightNormSq_comp QN ((hcont_state N).sub continuous_const))
  obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
    hK.exists_isMinOn ⟨fun s : Fin N ↦ u₀ s.1, hmem_iff u₀ hu₀⟩ hJ.continuousOn
  refine ⟨unstackFinControl N vStar, ⟨fun s hs ↦ ⟨hvStar_mem.2.1 ⟨s, hs⟩, ?_⟩, hvStar_mem.2.2⟩,
    fun u hu ↦ ?_⟩
  · rw [unstackFinControl_apply_of_lt vStar hs]
    exact Set.mem_univ_pi.mp hvStar_mem.1 ⟨s, hs⟩
  · have hcongr : J (fun s : Fin N ↦ u s.1) = mpcCost sys Qx Qu QN N x₀ xr ur u :=
      mpcCost_congr sys Qx Qu QN N x₀ xr ur fun s hs ↦
        unstackFinControl_apply_of_lt (fun k : Fin N ↦ u k.1) hs
    exact hcongr ▸ hvStar_min (hmem_iff u hu)

/-- Uniqueness of optimal MPC control inputs on the prediction horizon `s < N` when `Qu` is
positive definite and `Qx`, `QN` are positive semidefinite over convex constraint sets. -/
theorem mpcOptimal_unique_on_horizon {n p m : Type*} [Fintype n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {X : Set (n → ℝ)} {U : Set (p → ℝ)}
    {Ω : Set ((n → ℝ) × (m → ℝ))} {Qx : Matrix n n ℝ} {Qu : Matrix p p ℝ} {QN : Matrix n n ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hQN : QN.PosSemidef)
    {r : m → ℝ} (hX : Convex ℝ X) (hU : Convex ℝ U) (hΩ : Convex ℝ {x | (x, r) ∈ Ω})
    {N : ℕ} {x₀ xr : n → ℝ} {ur : p → ℝ} {u₁ u₂ : ℕ → p → ℝ}
    (hu₁ : IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r u₁)
    (hu₂ : IsMPCOptimal sys X U Ω Qx Qu QN N x₀ xr ur r u₂) :
    ∀ s < N, u₁ s = u₂ s := by
  intro s hs
  have hu_mid : IsMPCFeasible sys X U Ω N x₀ r ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) :=
    convex_mpcFeasibleSet sys N x₀ (r := r) hX hU hΩ hu₁.1 hu₂.1
      (by norm_num) (by norm_num) (by norm_num)
  have hcost1 := hu₁.2 _ hu_mid; have hcost2 := hu₂.2 _ hu_mid
  have hcomb := mpcCost_convex_combo_eq sys hQx.isHermitian.isSymm hQu.isHermitian.isSymm
    hQN.isHermitian.isSymm N x₀ xr ur u₁ u₂ (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
  have hsingle : quadWeightNormSq Qu (u₁ s - u₂ s) ≤
      ∑ k ∈ Finset.range N, quadWeightNormSq Qu (u₁ k - u₂ k) :=
    Finset.single_le_sum (f := fun k ↦ quadWeightNormSq Qu (u₁ k - u₂ k))
      (fun k _ ↦ quadWeightNormSq_nonneg hQu.posSemidef _) (Finset.mem_range.mpr hs)
  have h1 : 0 ≤ ∑ k ∈ Finset.range N,
      quadWeightNormSq Qx (mpcPredState sys x₀ u₁ k - mpcPredState sys x₀ u₂ k) :=
    Finset.sum_nonneg fun k _ ↦ quadWeightNormSq_nonneg hQx _
  have h3 : 0 ≤ quadWeightNormSq QN (mpcPredState sys x₀ u₁ N - mpcPredState sys x₀ u₂ N) :=
    quadWeightNormSq_nonneg hQN _
  have hq_le : quadWeightNormSq Qu (u₁ s - u₂ s) ≤ 0 := by linarith
  by_contra hne
  exact absurd (quadWeightNormSq_pos hQu (sub_ne_zero.mpr hne)) (not_lt.mpr hq_le)

end MPCProblem

end Papers.arxiv_2507_00863

end
