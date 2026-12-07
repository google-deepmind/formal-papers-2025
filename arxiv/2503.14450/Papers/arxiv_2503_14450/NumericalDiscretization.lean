module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14450.ControlAffineFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Explicit Euler Discretization, Phase-Invariant Objective, and Benchmark States

This module formalizes under standard Lean axioms Section 4 of Eugenio Pozzoli and Alessandro
Scagliotti, *Approximation of diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`):
the piecewise-constant control subspace $\mathcal{U}^M \subset L^2([0, 1], \mathbb{R}^3)$, the
explicit Euler evolution recurrence and terminal circle diffeomorphism
$F_u^1 \in \mathrm{Diff}^0(\mathbb{T})$, uniform convergence of explicit Euler to the exact
Carathéodory flow, the discretized ensemble objective functional $\mathcal{J}_N^\alpha$ and
$\theta = 0$ global-phase optimality for nonnegative real-valued states, and the normalized
benchmark states $\psi_0, \psi_1', \psi_1''$.

## Main declarations

* `Papers.«arxiv-2503.14450».paperGridSteps`, `Papers.«arxiv-2503.14450».paperStepSize`,
  `Papers.«arxiv-2503.14450».paperLatticeSize`, `Papers.«arxiv-2503.14450».paperAlpha`,
  `Papers.«arxiv-2503.14450».paperStepEta`: numerical experiment parameters from Section 4
  (`main.tex:442, 462, 466, 476`; `paperStepEta` is preserved from an earlier preprint revision).
* `Papers.«arxiv-2503.14450».piecewiseGridCtrlFun`, `Papers.«arxiv-2503.14450».piecewiseGridCtrl`,
  `Papers.«arxiv-2503.14450».piecewiseGridSubspace`,
  `Papers.«arxiv-2503.14450».isClosed_piecewiseGridSubspace`: piecewise-constant control embedding
  and finite-dimensional closed subspace $\mathcal{U}^M \subset L^2([0, 1], \mathbb{R}^3)$.
* `Papers.«arxiv-2503.14450».eulerStepLift`, `Papers.«arxiv-2503.14450».eulerFlowLiftPartial`,
  `Papers.«arxiv-2503.14450».eulerFlowLift`, `Papers.«arxiv-2503.14450».deriv_eulerFlowLift`,
  `Papers.«arxiv-2503.14450».eulerFlowDiffZero`,
  `Papers.«arxiv-2503.14450».tendsto_eulerFlowLift_piecewiseGridCtrl`: explicit Euler evolution,
  product Jacobian formula, terminal diffeomorphism $F_u^1 \in \mathrm{Diff}^0(\mathbb{T})$, and
  uniform convergence on $\mathbb{R}$ as $h = 1/N \to 0$.
* `Papers.«arxiv-2503.14450».empiricalTorusMeasure`,
  `Papers.«arxiv-2503.14450».numDiscreteFunctional`,
  `Papers.«arxiv-2503.14450».isMinOn_zero_phase_mismatch_of_nonneg`: discretized ensemble
  objective functional $\mathcal{J}_N^\alpha$ and global-phase optimality at $\theta = 0$ for
  nonnegative real-valued wavefunctions.
* `Papers.«arxiv-2503.14450».groundStateCMap`, `Papers.«arxiv-2503.14450».targetStateCosAbs`,
  `Papers.«arxiv-2503.14450».targetStateCos3x`, `Papers.«arxiv-2503.14450».nonTrivialDiffZero`,
  `Papers.«arxiv-2503.14450».nonZeroPiecewiseCtrl`: normalized benchmark quantum states and
  non-identity diffeomorphism / non-zero control witnesses.

## Source correspondence

* `main.tex`, Section 4 (lines 435–516):
  Section 4.1 (Eq. (4.1), lines 440–463) and Section 4.2 (Eq. (4.2),
  Remark 6, Eq. (4.3), Eq. (4.4), lines 465–516).

## Formalization notes

In Section 4.1 (`main.tex:442, 462`), the discretization is stated with $M = 961$ equi-spaced nodes
$t_0 = 0, \dots, t_M = 1$ and step size $h = t_k - t_{k-1} = 2^{-6}/15$
(whereas $960 \cdot (2^{-6}/15) = 1$). All definitions and theorems here are parameterized over
general $(M, h)$ so that every statement is exact. `paperStepEta` ($\eta = 1.25 \cdot 10^{-4}$)
from an earlier preprint revision is preserved for API continuity, whereas `arXiv:2503.14450v3`
(`main.tex:482`) uses Damped-BFGS with Wolfe line-search conditions.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2503_14450

/-! ### 1. Experimental Constants and Piecewise-Constant Control Subspace $\mathcal{U}^M$ -/

/-- Number of grid steps $M = 961$ used in the numerical discretization (`main.tex:442`). -/
@[expose] def paperGridSteps : ℕ := 961

/-- Time step size $h = 2^{-6}/15$ used in the explicit Euler scheme (`main.tex:442, 462`). -/
@[expose] def paperStepSize : ℝ := (2 : ℝ) ^ (-6 : ℤ) / 15

/-- Positivity of `paperStepSize`. -/
theorem paperStepSize_pos : 0 < paperStepSize := by
  dsimp [paperStepSize]
  positivity

/-- Number of lattice points $N = 628$ on $\mathbb{T}$ (`main.tex:466`). -/
@[expose] def paperLatticeSize : ℕ := 628

/-- $L^2$-regularization weight $\alpha = 10^{-7}$ (`main.tex:476`). -/
@[expose] def paperAlpha : ℝ := (10 : ℝ) ^ (-7 : ℤ)

/-- Positivity of `paperAlpha`. -/
theorem paperAlpha_pos : 0 < paperAlpha := by
  dsimp [paperAlpha]
  positivity

/-- Legacy fixed gradient-descent step size $\eta = 1.25 \cdot 10^{-4}$ from an earlier preprint
revision (preserved for API compatibility; `arXiv:2503.14450v3` at `main.tex:482` uses Damped-BFGS
with Wolfe line-search conditions). -/
@[expose] def paperStepEta : ℝ := 125 / 1000000

/-- Positivity of `paperStepEta`. -/
theorem paperStepEta_pos : 0 < paperStepEta := by
  dsimp [paperStepEta]
  norm_num

/-- Piecewise-constant control representative on $\mathbb{R}$ taking the value `w k` on
$[k h, (k + 1) h)$ for each `k : Fin M` and `0` elsewhere. -/
@[expose] def piecewiseGridCtrlFun (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ k : Fin M, (Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)).indicator (fun _ ↦ w k) t

/-- Pointwise evaluation of `piecewiseGridCtrlFun`. -/
@[simp, grind =]
theorem piecewiseGridCtrlFun_apply (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    piecewiseGridCtrlFun M h w t =
      ∑ k : Fin M, (Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)).indicator (fun _ ↦ w k) t := rfl

/-- For `0 < h` and `t ∈ [k * h, (k + 1) * h)`, `piecewiseGridCtrlFun M h w t` equals `w k`. -/
theorem piecewiseGridCtrlFun_apply_of_mem_Ico {M : ℕ} {h : ℝ} (hh : 0 < h)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (k : Fin M) {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) :
    piecewiseGridCtrlFun M h w t = w k := by
  rw [piecewiseGridCtrlFun_apply, Finset.sum_eq_single k]
  · exact indicator_of_mem ht _
  · intro j _ hjk
    refine indicator_of_notMem (fun htj ↦ hjk ?_) _
    ext
    have hlt_or : (j : ℕ) < (k : ℕ) ∨ (k : ℕ) < (j : ℕ) :=
      Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk)
    rcases hlt_or with hlt | hgt
    · have hjk1 : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hlt
      have hmul : ((j : ℝ) + 1) * h ≤ (k : ℝ) * h := mul_le_mul_of_nonneg_right hjk1 hh.le
      linarith [htj.2, ht.1]
    · have hkj1 : ((k : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hgt
      have hmul : ((k : ℝ) + 1) * h ≤ (j : ℝ) * h := mul_le_mul_of_nonneg_right hkj1 hh.le
      linarith [ht.2, htj.1]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Outside the union of the grid intervals `[k * h, (k + 1) * h)`,
`piecewiseGridCtrlFun` is `0`. -/
theorem piecewiseGridCtrlFun_apply_of_not_mem (M : ℕ) (h : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : ∀ k : Fin M, t ∉ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) :
    piecewiseGridCtrlFun M h w t = 0 := by
  rw [piecewiseGridCtrlFun_apply]
  exact Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (ht k) _

private lemma memLp_piecewiseGridCtrlFun (M : ℕ) (h : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) :
    MemLp (piecewiseGridCtrlFun M h w) 2 ControlMeasure := by
  refine MemLp.of_bound
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      aestronglyMeasurable_const.indicator measurableSet_Ico)
    (∑ k : Fin M, ‖w k‖)
    (Eventually.of_forall fun t ↦ ?_)
  rw [piecewiseGridCtrlFun_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases ht : t ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)
  · simp [ht]
  · simp [ht]

/-- Linear embedding of discrete grid controls `Fin M → EuclideanSpace ℝ (Fin 3)` into
`ControlSpace = L²([0, 1], ℝ³)`. -/
def piecewiseGridCtrl (M : ℕ) (h : ℝ) : (Fin M → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ControlSpace where
  toFun w := (memLp_piecewiseGridCtrlFun M h w).toLp (piecewiseGridCtrlFun M h w)
  map_add' w₁ w₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_piecewiseGridCtrlFun M h (w₁ + w₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_piecewiseGridCtrlFun M h w₁).toLp _)
        ((memLp_piecewiseGridCtrlFun M h w₂).toLp _),
      (memLp_piecewiseGridCtrlFun M h w₁).coeFn_toLp,
      (memLp_piecewiseGridCtrlFun M h w₂).coeFn_toLp] with t h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    simp only [piecewiseGridCtrlFun_apply, Pi.add_apply, indicator_add, Finset.sum_add_distrib]
  map_smul' c w := by
    refine Lp.ext ?_
    filter_upwards [(memLp_piecewiseGridCtrlFun M h (c • w)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_piecewiseGridCtrlFun M h w).toLp _),
      (memLp_piecewiseGridCtrlFun M h w).coeFn_toLp] with t hc hsmul h1
    rw [RingHom.id_apply, hc, hsmul, Pi.smul_apply, h1]
    simp only [piecewiseGridCtrlFun_apply, Pi.smul_apply, indicator_smul, Finset.smul_sum]

/-- Almost-everywhere evaluation of `piecewiseGridCtrl M h w` on `[0, 1]`. -/
theorem piecewiseGridCtrl_coeFn (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3)) :
    ∀ᵐ t ∂ControlMeasure, piecewiseGridCtrl M h w t = piecewiseGridCtrlFun M h w t :=
  (memLp_piecewiseGridCtrlFun M h w).coeFn_toLp

/-- Zero grid weights map to `0 : ControlSpace`. -/
@[simp]
theorem piecewiseGridCtrl_zero (M : ℕ) (h : ℝ) : piecewiseGridCtrl M h 0 = 0 :=
  map_zero (piecewiseGridCtrl M h)

/-- Finite-dimensional piecewise-constant control subspace
$\mathcal{U}^M \subset L^2([0, 1], \mathbb{R}^3)$ (`main.tex:443–451`). -/
@[expose] def piecewiseGridSubspace (M : ℕ) (h : ℝ) : Submodule ℝ ControlSpace :=
  LinearMap.range (piecewiseGridCtrl M h)

/-- Membership characterization for `piecewiseGridSubspace`. -/
@[simp, grind =]
theorem mem_piecewiseGridSubspace_iff (M : ℕ) (h : ℝ) (u : ControlSpace) :
    u ∈ piecewiseGridSubspace M h ↔
      ∃ w : Fin M → EuclideanSpace ℝ (Fin 3), piecewiseGridCtrl M h w = u :=
  Iff.rfl

/-- The finite-dimensional piecewise-constant control subspace $\mathcal{U}^M$ is topologically
closed in $L^2([0, 1], \mathbb{R}^3)$ (`main.tex:307, 443`). -/
theorem isClosed_piecewiseGridSubspace (M : ℕ) (h : ℝ) :
    IsClosed (piecewiseGridSubspace M h : Set ControlSpace) :=
  Submodule.isClosed_of_finiteDimensional (LinearMap.range (piecewiseGridCtrl M h))

/-! ### 2. Explicit Euler Evolution Scheme and Terminal Diffeomorphism $F_u^1$ -/

/-- Single explicit Euler step lift $x \mapsto x + h\,G(x, w)$ on $\mathbb{R}$
(Eq. (4.1)). -/
@[expose] def eulerStepLift (h : ℝ) (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) : ℝ :=
  x + h * ctrlAffineField w x

/-- Pointwise evaluation of `eulerStepLift`. -/
@[simp, grind =]
theorem eulerStepLift_apply (h : ℝ) (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    eulerStepLift h w x = x + h * ctrlAffineField w x := rfl

/-- Spatial $2\pi$-equivariance of a single explicit Euler step. -/
theorem eulerStepLift_add_two_pi (h : ℝ) (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    eulerStepLift h w (x + 2 * Real.pi) = eulerStepLift h w x + 2 * Real.pi := by
  simp only [eulerStepLift_apply, ctrlAffineField_apply]
  have hsum : ∑ i : Fin 3, w i * ctrlField i (x + 2 * Real.pi) =
      ∑ i : Fin 3, w i * ctrlField i x :=
    Finset.sum_congr rfl fun i _ ↦ by rw [(isSmoothPeriodicVec_ctrlField i).2 x]
  rw [hsum]
  ring

private lemma contDiff_ctrlAffineField (w : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (ctrlAffineField w) := by
  have hfun : ctrlAffineField w = fun y : ℝ ↦ ∑ i : Fin 3, w i * ctrlField i y :=
    funext fun y ↦ by simp [ctrlAffineField_apply]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (isSmoothPeriodicVec_ctrlField i).1

private lemma hasDerivAt_ctrlAffineField (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    HasDerivAt (ctrlAffineField w) (w 1 * Real.cos x + 2 * w 2 * Real.cos (2 * x)) x := by
  have hfun : (∑ i : Fin 3, fun y : ℝ ↦ w i * ctrlField i y) = ctrlAffineField w :=
    funext fun y ↦ by simp [ctrlAffineField_apply]
  have hd : HasDerivAt (∑ i : Fin 3, fun y : ℝ ↦ w i * ctrlField i y)
      (∑ i : Fin 3, w i * deriv (ctrlField i) x) x :=
    HasDerivAt.sum fun i _ ↦
      (((isSmoothPeriodicVec_ctrlField i).1.differentiable (by simp) x).hasDerivAt).const_mul (w i)
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [Fin.sum_univ_three]
  simp only [deriv_ctrlField_zero, deriv_ctrlField_one, deriv_ctrlField_two, Pi.zero_apply]
  ring

private lemma deriv_ctrlAffineField_eq (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    deriv (ctrlAffineField w) x = w 1 * Real.cos x + 2 * w 2 * Real.cos (2 * x) :=
  (hasDerivAt_ctrlAffineField w x).deriv

private lemma abs_deriv_ctrlAffineField_le (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    |deriv (ctrlAffineField w) x| ≤ |w 1| + 2 * |w 2| := by
  rw [deriv_ctrlAffineField_eq]
  calc |w 1 * Real.cos x + 2 * w 2 * Real.cos (2 * x)|
    _ ≤ |w 1 * Real.cos x| + |2 * w 2 * Real.cos (2 * x)| := abs_add_le _ _
    _ = |w 1| * |Real.cos x| + 2 * |w 2| * |Real.cos (2 * x)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    _ ≤ |w 1| * 1 + 2 * |w 2| * 1 := by
        gcongr
        · exact Real.abs_cos_le_one x
        · exact Real.abs_cos_le_one (2 * x)
    _ = |w 1| + 2 * |w 2| := by ring

/-- $C^\infty$-smoothness of a single explicit Euler step $x \mapsto x + h\,G(x, w)$. -/
theorem contDiff_eulerStepLift (h : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (eulerStepLift h w) :=
  contDiff_id.add (contDiff_const.mul (contDiff_ctrlAffineField w))

/-- Derivative of a single explicit Euler step at `x`. -/
theorem hasDerivAt_eulerStepLift (h : ℝ) (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    HasDerivAt (eulerStepLift h w) (1 + h * deriv (ctrlAffineField w) x) x :=
  (hasDerivAt_id x).add
    ((((contDiff_ctrlAffineField w).differentiable (by simp) x).hasDerivAt).const_mul h)

/-- Spatial derivative formula for `eulerStepLift`. -/
theorem deriv_eulerStepLift (h : ℝ) (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    deriv (eulerStepLift h w) x = 1 + h * deriv (ctrlAffineField w) x :=
  (hasDerivAt_eulerStepLift h w x).deriv

/-- Strict positivity of `deriv (eulerStepLift h w) x` when `0 ≤ h` and
`h * (|w 1| + 2 * |w 2|) < 1`. -/
theorem deriv_eulerStepLift_pos {h : ℝ} {w : EuclideanSpace ℝ (Fin 3)} (hh : 0 ≤ h)
    (hw : h * (|w 1| + 2 * |w 2|) < 1) (x : ℝ) :
    0 < deriv (eulerStepLift h w) x := by
  rw [deriv_eulerStepLift]
  have habs : |h * deriv (ctrlAffineField w) x| < 1 := by
    rw [abs_mul, abs_of_nonneg hh]
    exact (mul_le_mul_of_nonneg_left (abs_deriv_ctrlAffineField_le w x) hh).trans_lt hw
  linarith [(abs_lt.mp habs).1]

/-- Partial $k$-step explicit Euler lift $x_k$ (Eq. (4.1)) starting from $x_0$. -/
@[expose] def eulerFlowLiftPartial (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3)) :
    ℕ → ℝ → ℝ
  | 0, x₀ => x₀
  | k + 1, x₀ =>
      if hk : k < M then
        eulerStepLift h (w ⟨k, hk⟩) (eulerFlowLiftPartial M h w k x₀)
      else
        eulerFlowLiftPartial M h w k x₀

/-- At step `k = 0`, `eulerFlowLiftPartial` equals the initial position `x₀`. -/
@[simp]
theorem eulerFlowLiftPartial_zero (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (x₀ : ℝ) :
    eulerFlowLiftPartial M h w 0 x₀ = x₀ := rfl

/-- Step recurrence `x_{k+1} = x_k + h G(x_k, w_k)` for `k < M` (Eq. (4.1)). -/
@[simp]
theorem eulerFlowLiftPartial_succ_of_lt {M : ℕ} (h : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) {k : ℕ} (hk : k < M) (x₀ : ℝ) :
    eulerFlowLiftPartial M h w (k + 1) x₀ =
      eulerStepLift h (w ⟨k, hk⟩) (eulerFlowLiftPartial M h w k x₀) := by
  simp [eulerFlowLiftPartial, hk]

/-- Terminal $M$-step explicit Euler lift $x_M$ (Eq. (4.1), `main.tex:458–463`). -/
@[expose] def eulerFlowLift (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (x₀ : ℝ) : ℝ :=
  eulerFlowLiftPartial M h w M x₀

/-- Defining formula for `eulerFlowLift`. -/
theorem eulerFlowLift_def (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3)) (x₀ : ℝ) :
    eulerFlowLift M h w x₀ = eulerFlowLiftPartial M h w M x₀ := rfl

/-- Spatial $2\pi$-equivariance of the $k$-step explicit Euler lift. -/
theorem eulerFlowLiftPartial_add_two_pi (M : ℕ) (h : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (k : ℕ) (x₀ : ℝ) :
    eulerFlowLiftPartial M h w k (x₀ + 2 * Real.pi) =
      eulerFlowLiftPartial M h w k x₀ + 2 * Real.pi := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk : k < M
      · simp only [eulerFlowLiftPartial_succ_of_lt h w hk, ih, eulerStepLift_add_two_pi]
      · simp only [eulerFlowLiftPartial, hk, ↓reduceDIte, ih]

/-- Spatial $2\pi$-equivariance of the terminal explicit Euler lift. -/
theorem eulerFlowLift_add_two_pi (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (x₀ : ℝ) :
    eulerFlowLift M h w (x₀ + 2 * Real.pi) = eulerFlowLift M h w x₀ + 2 * Real.pi :=
  eulerFlowLiftPartial_add_two_pi M h w M x₀

/-- Spatial $C^\infty$-smoothness of the $k$-step explicit Euler lift. -/
theorem contDiff_eulerFlowLiftPartial (M : ℕ) (h : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    ContDiff ℝ ∞ (eulerFlowLiftPartial M h w k) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih =>
      by_cases hk : k < M
      · have hfun : eulerFlowLiftPartial M h w (k + 1) =
            eulerStepLift h (w ⟨k, hk⟩) ∘ eulerFlowLiftPartial M h w k :=
          funext fun x₀ ↦ eulerFlowLiftPartial_succ_of_lt h w hk x₀
        rw [hfun]
        exact (contDiff_eulerStepLift h (w ⟨k, hk⟩)).comp ih
      · have hfun : eulerFlowLiftPartial M h w (k + 1) = eulerFlowLiftPartial M h w k :=
          funext fun x₀ ↦ by simp [eulerFlowLiftPartial, hk]
        rw [hfun]
        exact ih

/-- Spatial $C^\infty$-smoothness of the terminal explicit Euler lift. -/
theorem contDiff_eulerFlowLift (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (eulerFlowLift M h w) :=
  contDiff_eulerFlowLiftPartial M h w M

/-- Product Jacobian formula for the $k$-step explicit Euler lift ($k \le M$):
$\partial_{x_0} x_k = \prod_{j < k} (1 + h\,\partial_x G(x_j, w_j))$. -/
theorem deriv_eulerFlowLiftPartial (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    {k : ℕ} (hk : k ≤ M) (x₀ : ℝ) :
    deriv (eulerFlowLiftPartial M h w k) x₀ =
      ∏ j : Fin k, deriv (eulerStepLift h (w ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩))
        (eulerFlowLiftPartial M h w j.1 x₀) := by
  induction k with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact deriv_id x₀
  | succ k ih =>
      have hk_lt : k < M := Nat.lt_of_succ_le hk
      have hfun : eulerFlowLiftPartial M h w (k + 1) =
          eulerStepLift h (w ⟨k, hk_lt⟩) ∘ eulerFlowLiftPartial M h w k :=
        funext fun x ↦ eulerFlowLiftPartial_succ_of_lt h w hk_lt x
      rw [hfun,
        deriv_comp x₀
          ((contDiff_eulerStepLift h (w ⟨k, hk_lt⟩)).differentiable (by simp) _)
          ((contDiff_eulerFlowLiftPartial M h w k).differentiable (by simp) x₀),
        ih hk_lt.le, Fin.prod_univ_castSucc, mul_comm]
      rfl

/-- Product Jacobian formula for the terminal explicit Euler lift (`main.tex:476`):
$\partial_{x_0} \tilde{F}_u^1(x_0) = \prod_{j=0}^{M-1} (1 + h\,\partial_x G(x_j, w_j))$. -/
theorem deriv_eulerFlowLift (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3)) (x₀ : ℝ) :
    deriv (eulerFlowLift M h w) x₀ =
      ∏ j : Fin M, deriv (eulerStepLift h (w j)) (eulerFlowLiftPartial M h w j.1 x₀) :=
  deriv_eulerFlowLiftPartial M h w le_rfl x₀

/-- Strict positivity of the $k$-step explicit Euler Jacobian ($k \le M$) under the step-size
CFL condition `h * (|w j 1| + 2 * |w j 2|) < 1`. -/
theorem deriv_eulerFlowLiftPartial_pos (M : ℕ) {h : ℝ}
    {w : Fin M → EuclideanSpace ℝ (Fin 3)} (hh : 0 ≤ h)
    (hw : ∀ j : Fin M, h * (|w j 1| + 2 * |w j 2|) < 1) {k : ℕ} (hk : k ≤ M) (x₀ : ℝ) :
    0 < deriv (eulerFlowLiftPartial M h w k) x₀ := by
  rw [deriv_eulerFlowLiftPartial M h w hk x₀]
  exact Finset.prod_pos fun j _ ↦
    deriv_eulerStepLift_pos hh (hw ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) _

/-- Strict positivity of the terminal explicit Euler Jacobian everywhere on $\mathbb{R}$. -/
theorem deriv_eulerFlowLift_pos (M : ℕ) {h : ℝ} {w : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hh : 0 ≤ h) (hw : ∀ j : Fin M, h * (|w j 1| + 2 * |w j 2|) < 1) (x₀ : ℝ) :
    0 < deriv (eulerFlowLift M h w) x₀ :=
  deriv_eulerFlowLiftPartial_pos M hh hw le_rfl x₀

/-- Discrete terminal-time circle diffeomorphism $F_u^1 \in \mathrm{Diff}^0(\mathbb{T})$ induced by
the explicit Euler scheme Eq. (4.1) (`main.tex:463`). -/
@[expose] def eulerFlowDiffZero (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (hh : 0 ≤ h) (hw : ∀ k : Fin M, h * (|w k 1| + 2 * |w k 2|) < 1) : DiffZero :=
  diffZeroOfLift (eulerFlowLift M h w) (contDiff_eulerFlowLift M h w)
    (eulerFlowLift_add_two_pi M h w) (deriv_eulerFlowLift_pos M hh hw)

/-- Defining formula for `eulerFlowDiffZero`. -/
theorem eulerFlowDiffZero_def (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (hh : 0 ≤ h) (hw : ∀ k : Fin M, h * (|w k 1| + 2 * |w k 2|) < 1) :
    eulerFlowDiffZero M h w hh hw =
      diffZeroOfLift (eulerFlowLift M h w) (contDiff_eulerFlowLift M h w)
        (eulerFlowLift_add_two_pi M h w) (deriv_eulerFlowLift_pos M hh hw) := rfl

/-- Evaluating `eulerFlowDiffZero` on `(x : Torus1)` yields `(eulerFlowLift M h w x : Torus1)`. -/
@[simp, grind =]
theorem eulerFlowDiffZero_coe (M : ℕ) (h : ℝ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (hh : 0 ≤ h) (hw : ∀ k : Fin M, h * (|w k 1| + 2 * |w k 2|) < 1) (x : ℝ) :
    (eulerFlowDiffZero M h w hh hw).1 (x : Torus1) = (eulerFlowLift M h w x : Torus1) :=
  diffZeroOfLift_apply_coe _ _ _ _ x

/-- Evaluating `jacobianDiffZero (eulerFlowDiffZero ...)` on `(x : Torus1)` yields
`deriv (eulerFlowLift M h w) x`. -/
@[simp, grind =]
theorem jacobianDiffZero_eulerFlowDiffZero_coe (M : ℕ) (h : ℝ)
    (w : Fin M → EuclideanSpace ℝ (Fin 3)) (hh : 0 ≤ h)
    (hw : ∀ k : Fin M, h * (|w k 1| + 2 * |w k 2|) < 1) (x : ℝ) :
    jacobianDiffZero (eulerFlowDiffZero M h w hh hw) (x : Torus1) =
      deriv (eulerFlowLift M h w) x :=
  jacobianDiffZero_diffZeroOfLift_coe _ _ _ _ x

/-! ### 3. Uniform Convergence of Explicit Euler Discretization -/

private def extendContinuousCtrl (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3)))
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if ht : t ∈ Icc (0 : ℝ) 1 then w_cont ⟨t, ht⟩ else 0

private lemma memLp_extendContinuousCtrl (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) :
    MemLp (extendContinuousCtrl w_cont) 2 ControlMeasure := by
  have haesm : AEStronglyMeasurable (extendContinuousCtrl w_cont) ControlMeasure := by
    have hcontOn : ContinuousOn (extendContinuousCtrl w_cont) (Icc (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres : (Icc (0 : ℝ) 1).domRestrict (extendContinuousCtrl w_cont) = w_cont := by
        ext ⟨t, ht⟩
        simp [Set.domRestrict, extendContinuousCtrl, ht]
      rw [hres]
      exact w_cont.continuous
    exact hcontOn.aestronglyMeasurable measurableSet_Icc
  refine MemLp.of_bound haesm ‖w_cont‖ (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · simp [extendContinuousCtrl, ht, w_cont.norm_coe_le_norm]
  · simp [extendContinuousCtrl, ht]

/-- Canonical embedding of a continuous control `w_cont : C(Icc 0 1, EuclideanSpace ℝ (Fin 3))`
into `ControlSpace = L²([0, 1], ℝ³)`. -/
def continuousCtrlToLp (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) :
    ControlSpace :=
  (memLp_extendContinuousCtrl w_cont).toLp (extendContinuousCtrl w_cont)

/-- Almost-everywhere evaluation of `continuousCtrlToLp w_cont` on `[0, 1]`. -/
theorem continuousCtrlToLp_coeFn (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) :
    ∀ᵐ t ∂ControlMeasure, ∀ ht : t ∈ Icc (0 : ℝ) 1,
      continuousCtrlToLp w_cont t = w_cont ⟨t, ht⟩ := by
  filter_upwards [(memLp_extendContinuousCtrl w_cont).coeFn_toLp] with t hteq ht
  rw [continuousCtrlToLp, hteq]
  simp [extendContinuousCtrl, ht]

/-- Left-endpoint grid sampling `w_N k = w_cont(k / N)` for `N : ℕ` steps on `[0, 1]`. -/
@[expose] def sampleGridCtrl (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) (N : ℕ)
    (k : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  w_cont ⟨(k : ℝ) / (N : ℝ),
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast k.2.le) (Nat.cast_nonneg N)⟩⟩

/-- Pointwise evaluation of `sampleGridCtrl`. -/
@[simp, grind =]
theorem sampleGridCtrl_apply (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) (N : ℕ)
    (k : Fin N) :
    sampleGridCtrl w_cont N k =
      w_cont ⟨(k : ℝ) / (N : ℝ),
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast k.2.le) (Nat.cast_nonneg N)⟩⟩ :=
  rfl

private lemma abs_coord_le_norm3 (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |w i| ≤ ‖w‖ := by
  have hsq : w i ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg w)] using Real.sqrt_le_sqrt hsq

private lemma abs_ctrlAffineField_le_three_norm (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    |ctrlAffineField w x| ≤ 3 * ‖w‖ := by
  rw [ctrlAffineField_apply]
  calc |∑ i : Fin 3, w i * ctrlField i x|
    _ ≤ ∑ i : Fin 3, |w i * ctrlField i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖w‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        have hgi : |ctrlField i x| ≤ 1 := by
          fin_cases i <;> dsimp
          · simp
          · exact Real.abs_sin_le_one x
          · exact Real.abs_sin_le_one (2 * x)
        exact (mul_le_mul_of_nonneg_left hgi (abs_nonneg _)).trans
          ((mul_one _).trans_le (abs_coord_le_norm3 w i))
    _ = 3 * ‖w‖ := by simp

private lemma abs_ctrlAffineField_sub_state_le (w : EuclideanSpace ℝ (Fin 3)) (x y : ℝ) :
    |ctrlAffineField w x - ctrlAffineField w y| ≤ (6 * ‖w‖) * |x - y| := by
  let L : ℝ≥0 := ⟨6 * ‖w‖, by positivity⟩
  have hlip : LipschitzWith L (ctrlAffineField w) :=
    lipschitzWith_of_nnNorm_deriv_le ((contDiff_ctrlAffineField w).differentiable (by simp))
      fun z ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
        change |deriv (ctrlAffineField w) z| ≤ 6 * ‖w‖
        have hsum : |w 1| + 2 * |w 2| ≤ 3 * ‖w‖ := by
          linarith [abs_coord_le_norm3 w 1, abs_coord_le_norm3 w 2]
        exact (abs_deriv_ctrlAffineField_le w z).trans (by linarith [norm_nonneg w])
  have hd : |ctrlAffineField w x - ctrlAffineField w y| ≤ (L : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hlip.dist_le_mul x y
  exact hd

private lemma abs_ctrlAffineField_sub_ctrl_le (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) (x : ℝ) :
    |ctrlAffineField w₁ x - ctrlAffineField w₂ x| ≤ 3 * ‖w₁ - w₂‖ := by
  have hsub : ctrlAffineField w₁ x - ctrlAffineField w₂ x = ctrlAffineField (w₁ - w₂) x := by
    simp only [ctrlAffineField_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  exact abs_ctrlAffineField_le_three_norm (w₁ - w₂) x

private lemma discrete_gronwall_bound_le {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {e : ℕ → ℝ} (he0 : e 0 = 0) (hstep : ∀ k < N, e (k + 1) ≤ (1 + a) * e k + b) :
    ∀ k ≤ N, e k ≤ (k : ℝ) * b * (1 + a) ^ k := by
  intro k hk
  induction k with
  | zero => simp [he0]
  | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have h1a : 1 ≤ (1 + a) ^ (k + 1) := one_le_pow₀ (by linarith)
      have hb_le : b ≤ b * (1 + a) ^ (k + 1) := by nlinarith
      calc e (k + 1)
        _ ≤ (1 + a) * e k + b := hstep k hk_lt
        _ ≤ (1 + a) * ((k : ℝ) * b * (1 + a) ^ k) + b := by
            gcongr
            exact ih hk_lt.le
        _ = (k : ℝ) * b * (1 + a) ^ (k + 1) + b := by rw [pow_succ']; ring
        _ ≤ (k : ℝ) * b * (1 + a) ^ (k + 1) + b * (1 + a) ^ (k + 1) := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * b * (1 + a) ^ (k + 1) := by push_cast; ring

/-- Quantitative global truncation error bound for explicit Euler discretization of a continuous
control `w_cont` on `[0, 1]`: if `‖w_cont s - w_cont t‖ ≤ δ` whenever `|s - t| ≤ 1 / N`, then for
every initial condition `x₀ : ℝ`,
`|eulerFlowLift N (1/N) (sampleGridCtrl w_cont N) x₀ -
  ctrlFlowLift (continuousCtrlToLp w_cont) 1 x₀| ≤
  (18 * ‖w_cont‖ ^ 2 / N + 3 * δ) * exp (6 * ‖w_cont‖)`. -/
theorem abs_eulerFlowLift_sub_ctrlFlowLift_le
    (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ_nn : 0 ≤ δ)
    (hδ : ∀ s t : Icc (0 : ℝ) 1, |(s : ℝ) - (t : ℝ)| ≤ (N : ℝ)⁻¹ → ‖w_cont s - w_cont t‖ ≤ δ)
    (x₀ : ℝ) :
    |eulerFlowLift N ((N : ℝ)⁻¹) (sampleGridCtrl w_cont N) x₀ -
      ctrlFlowLift (continuousCtrlToLp w_cont) 1 x₀| ≤
      (18 * ‖w_cont‖ ^ 2 * (N : ℝ)⁻¹ + 3 * δ) * Real.exp (6 * ‖w_cont‖) := by
  let u := continuousCtrlToLp w_cont
  let h : ℝ := (N : ℝ)⁻¹
  have hh_pos : 0 < h := inv_pos.mpr (by exact_mod_cast hN)
  have hNh : (N : ℝ) * h = 1 := mul_inv_cancel₀ (by positivity)
  set W := ‖w_cont‖
  have hW_nn : 0 ≤ W := norm_nonneg w_cont
  let L_G : ℝ := 6 * W
  let η : ℝ := 18 * W ^ 2 * h + 3 * δ
  have hL_nn : 0 ≤ L_G := by positivity
  have hη_nn : 0 ≤ η := by positivity
  let e : ℕ → ℝ := fun k ↦
    |eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀ -
      ctrlFlowLift u ((k : ℝ) * h) x₀|
  have he0 : e 0 = 0 := by simp [e]
  have hstep : ∀ k < N, e (k + 1) ≤ (1 + h * L_G) * e k + h * η := by
    intro k hk
    let tk : ℝ := (k : ℝ) * h
    let tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have htk_le : tk ≤ 1 := by
      dsimp [tk, h]
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by exact_mod_cast hk.le) (by positivity)
    have htk_mem : tk ∈ Icc (0 : ℝ) 1 := ⟨by positivity, htk_le⟩
    have htk1_le : tk1 ≤ 1 := by
      dsimp [tk1, h]
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)
    have htk1_mem : tk1 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, htk1_le⟩
    have htk_le_tk1 : tk ≤ tk1 := by
      dsimp [tk, tk1]; push_cast; nlinarith [hh_pos]
    have htk1_sub_tk : tk1 - tk = h := by
      dsimp [tk, tk1]; push_cast; ring
    let wk := sampleGridCtrl w_cont N ⟨k, hk⟩
    have hwk_norm : ‖wk‖ ≤ W := w_cont.norm_coe_le_norm _
    have hy_diff : ctrlFlowLift u tk1 x₀ - ctrlFlowLift u tk x₀ =
        ∫ s in tk..tk1, ctrlAffineField (u s) (ctrlFlowLift u s x₀) := by
      have h1 := ctrlFlowLift_eq_add_intervalIntegral u htk1_mem x₀
      have h0 := ctrlFlowLift_eq_add_intervalIntegral u htk_mem x₀
      have hc := isCaratheodoryLipschitzOn_ctrlAffineField u
      have hint_all := hc.integrableOn_comp (continuousOn_ctrlFlowLift_time u x₀)
      have hi_0_tk : IntervalIntegrable (fun s ↦ ctrlAffineField (u s) (ctrlFlowLift u s x₀))
          volume 0 tk :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le htk_mem.1).mpr
          (hint_all.mono_set (Icc_subset_Icc_right htk_le))
      have hi_tk_tk1 : IntervalIntegrable (fun s ↦ ctrlAffineField (u s) (ctrlFlowLift u s x₀))
          volume tk tk1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le htk_le_tk1).mpr
          (hint_all.mono_set (Icc_subset_Icc htk_mem.1 htk1_le))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0_tk hi_tk_tk1
      linarith
    have hconst : h * ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) =
        ∫ _s in tk..tk1,
          ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, htk1_sub_tk]
    have hsub_eq :
        eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) (k + 1) x₀ -
          ctrlFlowLift u tk1 x₀ =
        (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀ - ctrlFlowLift u tk x₀) +
          ∫ s in tk..tk1,
            (ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
              ctrlAffineField (u s) (ctrlFlowLift u s x₀)) := by
      rw [eulerFlowLiftPartial_succ_of_lt h (sampleGridCtrl w_cont N) hk x₀,
        eulerStepLift_apply, hconst]
      have hi_c : IntervalIntegrable (fun _s : ℝ ↦
          ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀))
          volume tk tk1 := intervalIntegrable_const
      have hc := isCaratheodoryLipschitzOn_ctrlAffineField u
      have hi_u : IntervalIntegrable (fun s ↦ ctrlAffineField (u s) (ctrlFlowLift u s x₀))
          volume tk tk1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le htk_le_tk1).mpr
          ((hc.integrableOn_comp (continuousOn_ctrlFlowLift_time u x₀)).mono_set
            (Icc_subset_Icc htk_mem.1 htk1_le))
      have hsub_int := intervalIntegral.integral_sub hi_c hi_u
      linarith [hy_diff, hsub_int]
    have hae_bnd : ∀ᵐ s ∂volume, s ∈ Ioc tk tk1 →
        ‖ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
          ctrlAffineField (u s) (ctrlFlowLift u s x₀)‖ ≤ L_G * e k + η := by
      have hsub_icc : Ioc tk tk1 ⊆ Icc (0 : ℝ) 1 :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc htk_mem.1 htk1_mem.2)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (continuousCtrlToLp_coeFn w_cont)] with s hs_icc hs_ioc
      have hs_mem : s ∈ Icc (0 : ℝ) 1 := hsub_icc hs_ioc
      have hus : u s = w_cont ⟨s, hs_mem⟩ := hs_icc hs_mem hs_mem
      have hy_s_tk : |ctrlFlowLift u s x₀ - ctrlFlowLift u tk x₀| ≤ (3 * W) * h := by
        have hs_eq : ctrlFlowLift u s x₀ - ctrlFlowLift u tk x₀ =
            ∫ r in tk..s, ctrlAffineField (u r) (ctrlFlowLift u r x₀) := by
          have h1 := ctrlFlowLift_eq_add_intervalIntegral u hs_mem x₀
          have h0 := ctrlFlowLift_eq_add_intervalIntegral u htk_mem x₀
          have hc := isCaratheodoryLipschitzOn_ctrlAffineField u
          have hint_all := hc.integrableOn_comp (continuousOn_ctrlFlowLift_time u x₀)
          have hi_0_tk : IntervalIntegrable (fun r ↦ ctrlAffineField (u r) (ctrlFlowLift u r x₀))
              volume 0 tk :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le htk_mem.1).mpr
              (hint_all.mono_set (Icc_subset_Icc_right htk_le))
          have hi_tk_s : IntervalIntegrable (fun r ↦ ctrlAffineField (u r) (ctrlFlowLift u r x₀))
              volume tk s :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hs_ioc.1.le).mpr
              (hint_all.mono_set (Icc_subset_Icc htk_mem.1 hs_mem.2))
          have hsp := intervalIntegral.integral_add_adjacent_intervals hi_0_tk hi_tk_s
          linarith
        rw [hs_eq, ← Real.norm_eq_abs]
        have hsub_r : Ioc tk s ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc htk_mem.1 hs_mem.2)
        calc ‖∫ r in tk..s, ctrlAffineField (u r) (ctrlFlowLift u r x₀)‖
          _ ≤ (3 * W) * |s - tk| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
              have hae_r := (ae_restrict_iff' measurableSet_Icc).mp
                (continuousCtrlToLp_coeFn w_cont)
              filter_upwards [hae_r] with r hr hru
              rw [uIoc_of_le hs_ioc.1.le] at hru
              have hr_mem : r ∈ Icc (0 : ℝ) 1 := hsub_r hru
              rw [Real.norm_eq_abs, hr hr_mem hr_mem]
              exact (abs_ctrlAffineField_le_three_norm _ _).trans
                (mul_le_mul_of_nonneg_left (w_cont.norm_coe_le_norm _) (by positivity))
          _ = (3 * W) * (s - tk) := by rw [abs_of_nonneg (sub_nonneg.mpr hs_ioc.1.le)]
          _ ≤ (3 * W) * h := by
              have hst : s - tk ≤ h := by linarith [hs_ioc.2, htk1_sub_tk]
              exact mul_le_mul_of_nonneg_left hst (by positivity)
      have h1 := abs_ctrlAffineField_sub_state_le wk
        (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) (ctrlFlowLift u tk x₀)
      have h2 := abs_ctrlAffineField_sub_state_le wk (ctrlFlowLift u tk x₀) (ctrlFlowLift u s x₀)
      have h3 := abs_ctrlAffineField_sub_ctrl_le wk (u s) (ctrlFlowLift u s x₀)
      have hw_dist : ‖wk - u s‖ ≤ δ := by
        rw [hus]
        refine hδ ⟨(k : ℝ) / (N : ℝ), _⟩ ⟨s, hs_mem⟩ ?_
        change |(k : ℝ) / (N : ℝ) - s| ≤ (N : ℝ)⁻¹
        have htk_div : (k : ℝ) / (N : ℝ) = tk := div_eq_mul_inv (k : ℝ) (N : ℝ)
        rw [htk_div, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_ioc.1.le)]
        linarith [hs_ioc.2, htk1_sub_tk]
      rw [Real.norm_eq_abs]
      have htri :
          |ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
            ctrlAffineField (u s) (ctrlFlowLift u s x₀)| ≤
          |ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
            ctrlAffineField wk (ctrlFlowLift u tk x₀)| +
          |ctrlAffineField wk (ctrlFlowLift u tk x₀) -
            ctrlAffineField wk (ctrlFlowLift u s x₀)| +
          |ctrlAffineField wk (ctrlFlowLift u s x₀) -
            ctrlAffineField (u s) (ctrlFlowLift u s x₀)| := by
        linarith [abs_sub_le
          (ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀))
          (ctrlAffineField wk (ctrlFlowLift u tk x₀))
          (ctrlAffineField (u s) (ctrlFlowLift u s x₀)),
          abs_sub_le
            (ctrlAffineField wk (ctrlFlowLift u tk x₀))
            (ctrlAffineField wk (ctrlFlowLift u s x₀))
            (ctrlAffineField (u s) (ctrlFlowLift u s x₀))]
      calc |ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
            ctrlAffineField (u s) (ctrlFlowLift u s x₀)|
        _ ≤ (6 * ‖wk‖) * |eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀ -
              ctrlFlowLift u tk x₀| +
            (6 * ‖wk‖) * |ctrlFlowLift u tk x₀ - ctrlFlowLift u s x₀| +
            3 * ‖wk - u s‖ := htri.trans (add_le_add (add_le_add h1 h2) h3)
        _ ≤ L_G * e k + L_G * ((3 * W) * h) + 3 * δ := by
            have h6w : 6 * ‖wk‖ ≤ L_G := mul_le_mul_of_nonneg_left hwk_norm (by positivity)
            have hdiff_symm : |ctrlFlowLift u tk x₀ - ctrlFlowLift u s x₀| ≤ (3 * W) * h := by
              rwa [abs_sub_comm]
            change (6 * ‖wk‖) * e k +
              (6 * ‖wk‖) * |ctrlFlowLift u tk x₀ - ctrlFlowLift u s x₀| + 3 * ‖wk - u s‖ ≤ _
            nlinarith [abs_nonneg (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀ -
              ctrlFlowLift u tk x₀), abs_nonneg (ctrlFlowLift u tk x₀ - ctrlFlowLift u s x₀)]
        _ = L_G * e k + η := by dsimp [L_G, η]; ring
    have hint_bnd : ‖∫ s in tk..tk1,
        (ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
          ctrlAffineField (u s) (ctrlFlowLift u s x₀))‖ ≤ h * (L_G * e k + η) := by
      calc ‖∫ s in tk..tk1,
          (ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
            ctrlAffineField (u s) (ctrlFlowLift u s x₀))‖
        _ ≤ (L_G * e k + η) * |tk1 - tk| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
            filter_upwards [hae_bnd] with s hs hsu
            rw [uIoc_of_le htk_le_tk1] at hsu
            exact hs hsu
        _ = h * (L_G * e k + η) := by
            rw [abs_of_nonneg (sub_nonneg.mpr htk_le_tk1), htk1_sub_tk]; ring
    change |eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) (k + 1) x₀ -
      ctrlFlowLift u tk1 x₀| ≤ (1 + h * L_G) * e k + h * η
    rw [hsub_eq]
    calc |(eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀ - ctrlFlowLift u tk x₀) +
          ∫ s in tk..tk1,
            (ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
              ctrlAffineField (u s) (ctrlFlowLift u s x₀))|
      _ ≤ e k + ‖∫ s in tk..tk1,
            (ctrlAffineField wk (eulerFlowLiftPartial N h (sampleGridCtrl w_cont N) k x₀) -
              ctrlAffineField (u s) (ctrlFlowLift u s x₀))‖ := by
          simpa only [Real.norm_eq_abs] using abs_add_le _ _
      _ ≤ e k + h * (L_G * e k + η) := by gcongr
      _ = (1 + h * L_G) * e k + h * η := by ring
  have hgr := discrete_gronwall_bound_le (by positivity : 0 ≤ h * L_G)
    (by positivity : 0 ≤ h * η) he0 hstep N le_rfl
  have hexp_pow : (1 + h * L_G) ^ N ≤ Real.exp L_G := by
    have h1exp : 1 + h * L_G ≤ Real.exp (h * L_G) := by
      linarith [Real.add_one_le_exp (h * L_G)]
    calc (1 + h * L_G) ^ N
      _ ≤ (Real.exp (h * L_G)) ^ N := pow_le_pow_left₀ (by positivity) h1exp N
      _ = Real.exp ((N : ℝ) * (h * L_G)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp L_G := by rw [← mul_assoc, hNh, one_mul]
  have heN_eq : e N = |eulerFlowLift N ((N : ℝ)⁻¹) (sampleGridCtrl w_cont N) x₀ -
      ctrlFlowLift (continuousCtrlToLp w_cont) 1 x₀| := by
    dsimp [e, eulerFlowLift]
    rw [hNh]
  rw [← heN_eq]
  calc e N
    _ ≤ (N : ℝ) * (h * η) * (1 + h * L_G) ^ N := hgr
    _ = η * (1 + h * L_G) ^ N := by rw [← mul_assoc, hNh, one_mul]
    _ ≤ η * Real.exp L_G := mul_le_mul_of_nonneg_left hexp_pow hη_nn
    _ = (18 * ‖w_cont‖ ^ 2 * (N : ℝ)⁻¹ + 3 * δ) * Real.exp (6 * ‖w_cont‖) := rfl

/-- **Uniform convergence of explicit Euler on $\mathbb{R}$**: for any continuous control
`w_cont : C(Icc 0 1, EuclideanSpace ℝ (Fin 3))`, as the number of grid steps $N \to \infty$
(with step size $h = 1/N$), the terminal explicit Euler lift converges uniformly on all of
$\mathbb{R}$ to the exact Carathéodory flow lift `ctrlFlowLift (continuousCtrlToLp w_cont) 1`. -/
theorem tendsto_eulerFlowLift_piecewiseGridCtrl
    (w_cont : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) :
    TendstoUniformly
      (fun N : ℕ ↦ eulerFlowLift N ((N : ℝ)⁻¹) (sampleGridCtrl w_cont N))
      (ctrlFlowLift (continuousCtrlToLp w_cont) 1) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set W := ‖w_cont‖
  set E := Real.exp (6 * W)
  have hE_pos : 0 < E := Real.exp_pos _
  set δ := ε / (6 * E)
  have hδ_pos : 0 < δ := by positivity
  have huc : UniformContinuous w_cont :=
    CompactSpace.uniformContinuous_of_continuous w_cont.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := huc δ hδ_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (η₀⁻¹)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((36 * W ^ 2 * E) / ε)
  refine Filter.eventually_atTop.mpr ⟨max 1 (max N₁ N₂), fun N hN x₀ ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_gt1 : η₀⁻¹ < (N : ℝ) :=
    hN₁.trans_le (by exact_mod_cast (le_max_right _ _).trans hN |>.trans' (le_max_left _ _))
  have hN_gt2 : (36 * W ^ 2 * E) / ε < (N : ℝ) :=
    hN₂.trans_le (by exact_mod_cast (le_max_right _ _).trans hN |>.trans' (le_max_right _ _))
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN_ge1
  have hinv_lt_η₀ : (N : ℝ)⁻¹ < η₀ := by
    rw [inv_lt_comm₀ hN_pos hη₀_pos]
    exact hN_gt1
  have hδ_step : ∀ s t : Icc (0 : ℝ) 1, |(s : ℝ) - (t : ℝ)| ≤ (N : ℝ)⁻¹ →
      ‖w_cont s - w_cont t‖ ≤ δ := fun s t hst ↦ by
    have hd : dist s t < η₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact hst.trans_lt hinv_lt_η₀
    exact (hη₀ hd).le
  have herr := abs_eulerFlowLift_sub_ctrlFlowLift_le w_cont hN_ge1 hδ_pos.le hδ_step x₀
  have hterm1 : 18 * W ^ 2 * (N : ℝ)⁻¹ * E < ε / 2 := by
    have hmul : 36 * W ^ 2 * E < ε * (N : ℝ) := by
      rw [mul_comm ε (N : ℝ)]
      exact (div_lt_iff₀ hε).mp hN_gt2
    have hdiv : 18 * W ^ 2 * (N : ℝ)⁻¹ * E = (36 * W ^ 2 * E) / (2 * (N : ℝ)) := by ring
    rw [hdiv, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hterm2 : 3 * δ * E = ε / 2 := by
    dsimp [δ]
    field_simp [hE_pos.ne']
    ring
  rw [dist_comm, Real.dist_eq]
  calc |eulerFlowLift N ((N : ℝ)⁻¹) (sampleGridCtrl w_cont N) x₀ -
        ctrlFlowLift (continuousCtrlToLp w_cont) 1 x₀|
    _ ≤ (18 * W ^ 2 * (N : ℝ)⁻¹ + 3 * δ) * E := herr
    _ = 18 * W ^ 2 * (N : ℝ)⁻¹ * E + 3 * δ * E := by ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-! ### 4. Discretized Objective Functional $\mathcal{J}_N^\alpha$ and Remark 6
($\theta = 0$ Phase Optimality) -/

/-- Empirical lattice measure $\mu_N = \frac{1}{N} \sum_{j=1}^N \delta_{x_j}$ on $\mathbb{T}$
(`main.tex:392, 466`). -/
@[expose] def empiricalTorusMeasure (N : ℕ) (pts : Fin N → Torus1) : Measure Torus1 :=
  ((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (pts j)

/-- Defining formula for `empiricalTorusMeasure`. -/
theorem empiricalTorusMeasure_def (N : ℕ) (pts : Fin N → Torus1) :
    empiricalTorusMeasure N pts = ((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (pts j) := rfl

/-- Integration against `empiricalTorusMeasure N pts` averages over the $N$ lattice points. -/
theorem integral_empiricalTorusMeasure (N : ℕ) (pts : Fin N → Torus1) (f : Torus1 → ℝ) :
    ∫ x, f x ∂(empiricalTorusMeasure N pts) = (N : ℝ)⁻¹ * ∑ j : Fin N, f (pts j) := by
  rw [empiricalTorusMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  classical
  have hint_sum : ∀ s : Finset (Fin N), Integrable f (∑ j ∈ s, Measure.dirac (pts j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ihs =>
        rw [Finset.sum_insert ha]
        exact (integrable_dirac (by simp)).add_measure ihs
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        integral_add_measure (integrable_dirac (by simp)) (hint_sum s),
        integral_dirac, ih]

/-- Equi-spaced lattice points $x_j = j \cdot \mathrm{step} \bmod 2\pi$ on $\mathbb{T}$
(`main.tex:466`). -/
@[expose] def equiSpacedTorusLattice (N : ℕ) (step : ℝ) (j : Fin N) : Torus1 :=
  (((j : ℝ) * step : ℝ) : Torus1)

/-- Pointwise evaluation of `equiSpacedTorusLattice`. -/
@[simp, grind =]
theorem equiSpacedTorusLattice_apply (N : ℕ) (step : ℝ) (j : Fin N) :
    equiSpacedTorusLattice N step j = (((j : ℝ) * step : ℝ) : Torus1) := rfl

/-- Discretized ensemble optimal control objective functional
$\mathcal{J}_N^\alpha(u) = \frac{\alpha}{2} \|u\|_{L^2}^2 +
\int_{\mathbb{T}} \big\lvert \lvert D F_u^1 \rvert^{1/2} (\psi_0 \circ F_u^1) -
\psi_1 \big\rvert^2 \, d\nu$ without the global-phase minimization
(Eq. (4.2), `main.tex:469–476`). -/
@[expose] def numDiscreteFunctional (M : ℕ) (h α : ℝ) (ν : Measure Torus1)
    (ψ₀ ψ₁ : Torus1 → ℂ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (hh : 0 ≤ h) (hw : ∀ k : Fin M, h * (|w k 1| + 2 * |w k 2|) < 1) : ℝ :=
  (α / 2) * ‖piecewiseGridCtrl M h w‖ ^ 2 +
    ∫ x, ‖halfDensityFun (eulerFlowDiffZero M h w hh hw) ψ₀ x - ψ₁ x‖ ^ 2 ∂ν

/-- Pointwise evaluation of `numDiscreteFunctional`. -/
@[simp, grind =]
theorem numDiscreteFunctional_apply (M : ℕ) (h α : ℝ) (ν : Measure Torus1)
    (ψ₀ ψ₁ : Torus1 → ℂ) (w : Fin M → EuclideanSpace ℝ (Fin 3))
    (hh : 0 ≤ h) (hw : ∀ k : Fin M, h * (|w k 1| + 2 * |w k 2|) < 1) :
    numDiscreteFunctional M h α ν ψ₀ ψ₁ w hh hw =
      (α / 2) * ‖piecewiseGridCtrl M h w‖ ^ 2 +
        ∫ x, ‖halfDensityFun (eulerFlowDiffZero M h w hh hw) ψ₀ x - ψ₁ x‖ ^ 2 ∂ν := rfl

private lemma norm_sq_real_sub_exp_mul_real (u v θ : ℝ) :
    ‖((u : ℝ) : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * ((v : ℝ) : ℂ)‖ ^ 2 =
      u ^ 2 - 2 * u * v * Real.cos θ + v ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm]
    exact Complex.exp_mul_I θ
  have hre : (((u : ℝ) : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * ((v : ℝ) : ℂ)).re =
      u - v * Real.cos θ := by
    rw [hexp]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, mul_comm]
  have him : (((u : ℝ) : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * ((v : ℝ) : ℂ)).im =
      -(v * Real.sin θ) := by
    rw [hexp]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, mul_comm]
  rw [hre, him]
  calc (u - v * Real.cos θ) * (u - v * Real.cos θ) + -(v * Real.sin θ) * -(v * Real.sin θ)
    _ = u ^ 2 - 2 * u * v * Real.cos θ + v ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = u ^ 2 - 2 * u * v * Real.cos θ + v ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- **Remark 6 (`main.tex:477–480`)**: for any measure $\nu$ on $\mathbb{T}$ and any nonnegative
real-valued measurable functions $a, b \colon \mathbb{T} \to [0, \infty)$ with
$a^2, b^2 \in L^1(\nu)$, the phase-shifted $L^2(\nu)$ mismatch
$\int_{\mathbb{T}} \lvert a(x) - e^{i\theta} b(x) \rvert^2 \, d\nu(x)$ attains its global minimum
at $\theta = 0$. -/
theorem isMinOn_zero_phase_mismatch_of_nonneg (ν : Measure Torus1)
    {a b : Torus1 → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_nn : ∀ x : Torus1, 0 ≤ a x) (hb_nn : ∀ x : Torus1, 0 ≤ b x)
    (ha_int : Integrable (fun x ↦ a x ^ 2) ν) (hb_int : Integrable (fun x ↦ b x ^ 2) ν)
    (θ : ℝ) :
    ∫ x, ‖((a x : ℝ) : ℂ) - ((b x : ℝ) : ℂ)‖ ^ 2 ∂ν ≤
      ∫ x, ‖((a x : ℝ) : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * ((b x : ℝ) : ℂ)‖ ^ 2 ∂ν := by
  have hpt : ∀ x : Torus1,
      ‖((a x : ℝ) : ℂ) - ((b x : ℝ) : ℂ)‖ ^ 2 ≤
        ‖((a x : ℝ) : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * ((b x : ℝ) : ℂ)‖ ^ 2 := by
    intro x
    have h0 := norm_sq_real_sub_exp_mul_real (a x) (b x) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Real.cos_zero,
      mul_one] at h0
    rw [h0, norm_sq_real_sub_exp_mul_real]
    have hab_nn : 0 ≤ 2 * a x * b x := by
      have ha0 := ha_nn x
      have hb0 := hb_nn x
      positivity
    nlinarith [Real.cos_le_one θ]
  have hdom : Integrable (fun x : Torus1 ↦ 2 * (a x ^ 2 + b x ^ 2)) ν :=
    (ha_int.add hb_int).const_mul 2
  have hint0 : Integrable (fun x : Torus1 ↦ ‖((a x : ℝ) : ℂ) - ((b x : ℝ) : ℂ)‖ ^ 2) ν := by
    refine hdom.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (((Complex.continuous_ofReal.measurable.comp ha_meas).sub
        (Complex.continuous_ofReal.measurable.comp hb_meas)).norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (a x + b x)]
  have hintθ : Integrable (fun x : Torus1 ↦
      ‖((a x : ℝ) : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * ((b x : ℝ) : ℂ)‖ ^ 2) ν := by
    refine hdom.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((Complex.continuous_ofReal.measurable.comp ha_meas).sub
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hb_meas))).norm.pow_const
        2 |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_real_sub_exp_mul_real]
      have hab_nn : 0 ≤ 2 * a x * b x := by
        have ha0 := ha_nn x
        have hb0 := hb_nn x
        positivity
      nlinarith [Real.neg_one_le_cos θ, sq_nonneg (a x - b x)]
  exact integral_mono hint0 hintθ hpt

/-- `IsMinOn` formulation of Remark 6: $\theta = 0$ minimizes the phase-shifted $L^2(\nu)$
mismatch over $\theta \in \mathbb{R}$ for nonnegative real-valued wavefunctions. -/
theorem isMinOn_phase_mismatch_zero (ν : Measure Torus1)
    {a b : Torus1 → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b)
    (ha_nn : ∀ x : Torus1, 0 ≤ a x) (hb_nn : ∀ x : Torus1, 0 ≤ b x)
    (ha_int : Integrable (fun x ↦ a x ^ 2) ν) (hb_int : Integrable (fun x ↦ b x ^ 2) ν) :
    IsMinOn (fun θ : ℝ ↦
      ∫ x, ‖((a x : ℝ) : ℂ) - Complex.exp (Complex.I * (θ : ℂ)) * ((b x : ℝ) : ℂ)‖ ^ 2 ∂ν)
      univ 0 := by
  intro θ _
  simpa using isMinOn_zero_phase_mismatch_of_nonneg ν ha_meas hb_meas ha_nn hb_nn ha_int hb_int θ

/-! ### 5. Benchmark Quantum States $\psi_0, \psi_1', \psi_1''$ and Non-Vacuity Witnesses -/

private lemma norm_sq_toLp_torus1_vol_eq_intervalIntegral (g : C(Torus1, ℂ)) :
    ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g‖ ^ 2 =
      ∫ x in (0 : ℝ)..2 * Real.pi, ‖g (x : Torus1)‖ ^ 2 := by
  have h := congrArg RCLike.re
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (x := ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g))
  rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _)] at h
  have hre : RCLike.re
      ((RCLike.ofReal ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g‖ : ℂ) ^ 2) =
      ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g‖ ^ 2 := by
    rw [← map_pow, RCLike.ofReal_re]
  have hint_vol :
      ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g‖ ^ 2 =
        ∫ x : Torus1, ‖g x‖ ^ 2 ∂(volume : Measure Torus1) := by
    refine hre.symm.trans (h.symm.trans (integral_congr_ae ?_))
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure Torus1))
      (𝕜 := ℂ) g] with x hx
    change RCLike.re
      ⟪(ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g) x,
        (ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ g) x⟫_ℂ = ‖g x‖ ^ 2
    rw [hx, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
  rw [hint_vol]
  have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun x : Torus1 ↦ ‖g x‖ ^ 2)
  rw [zero_add] at hp
  exact hp.symm

/-- Ground state $\psi_0(x) = \frac{1}{\sqrt{2\pi}}$ on $\mathbb{T}$ (`main.tex:467`). -/
@[expose] def groundStateCMap : C(Torus1, ℂ) :=
  ContinuousMap.const Torus1 (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)

/-- Pointwise evaluation of `groundStateCMap`. -/
@[simp, grind =]
theorem groundStateCMap_apply (x : Torus1) :
    groundStateCMap x = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) := rfl

/-- Imaginary part of `groundStateCMap` is identically `0`. -/
theorem groundStateCMap_im (x : Torus1) : (groundStateCMap x).im = 0 := by simp

/-- Real part of `groundStateCMap` is strictly positive everywhere on $\mathbb{T}$. -/
theorem groundStateCMap_re_pos (x : Torus1) : 0 < (groundStateCMap x).re := by
  simp only [groundStateCMap_apply, Complex.ofReal_re]
  exact inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)

/-- Real part of `groundStateCMap` is nonnegative everywhere on $\mathbb{T}$. -/
theorem groundStateCMap_re_nonneg (x : Torus1) : 0 ≤ (groundStateCMap x).re :=
  (groundStateCMap_re_pos x).le

/-- Unit $L^2(\mathbb{T}, \mathrm{vol})$ normalization $\|\psi_0\|_{L^2} = 1$ for
`groundStateCMap`. -/
theorem norm_groundStateCMap_toLp :
    ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ groundStateCMap‖ = 1 := by
  have hsq : ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ groundStateCMap‖ ^ 2 = 1 := by
    rw [norm_sq_toLp_torus1_vol_eq_intervalIntegral]
    simp only [groundStateCMap_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)), inv_pow,
      Real.sq_sqrt Real.two_pi_pos.le, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_inv_cancel₀ Real.two_pi_pos.ne'
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)

private def targetStateCosAbsLift (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * |Real.cos x|

private lemma targetStateCosAbsLift_periodic :
    Function.Periodic targetStateCosAbsLift (2 * Real.pi) := fun x ↦ by
  simp [targetStateCosAbsLift, Real.cos_periodic x]

private lemma targetStateCosAbsComplexLift_periodic :
    Function.Periodic (fun x : ℝ ↦ (targetStateCosAbsLift x : ℂ)) (2 * Real.pi) := fun x ↦ by
  simp [targetStateCosAbsLift_periodic x]

private lemma continuous_targetStateCosAbsLift : Continuous targetStateCosAbsLift :=
  continuous_const.mul (continuous_abs.comp Real.continuous_cos)

/-- First benchmark target state $\psi_1'(x) = \frac{1}{\sqrt{\pi}} \lvert \cos(x) \rvert$ on
$\mathbb{T}$ (Eq. (4.3), `main.tex:487–489`). -/
def targetStateCosAbs : C(Torus1, ℂ) where
  toFun := targetStateCosAbsComplexLift_periodic.lift
  continuous_toFun :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
      (Complex.continuous_ofReal.comp continuous_targetStateCosAbsLift)

/-- Evaluating `targetStateCosAbs` at `(x : Torus1)` gives
$\frac{1}{\sqrt{\pi}} \lvert \cos(x) \rvert$. -/
@[simp, grind =]
theorem targetStateCosAbs_coe (x : ℝ) :
    targetStateCosAbs (x : Torus1) = (((Real.sqrt Real.pi)⁻¹ * |Real.cos x| : ℝ) : ℂ) :=
  targetStateCosAbsComplexLift_periodic.lift_coe x

/-- Imaginary part of `targetStateCosAbs` is identically `0`. -/
@[simp]
theorem targetStateCosAbs_im (x : Torus1) : (targetStateCosAbs x).im = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp

/-- Real part of `targetStateCosAbs` is nonnegative everywhere on $\mathbb{T}$. -/
theorem targetStateCosAbs_re_nonneg (x : Torus1) : 0 ≤ (targetStateCosAbs x).re := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [targetStateCosAbs_coe, Complex.ofReal_re]
  positivity

/-- Unit $L^2(\mathbb{T}, \mathrm{vol})$ normalization $\|\psi_1'\|_{L^2} = 1$ for
`targetStateCosAbs` (Eq. (4.3)). -/
theorem norm_targetStateCosAbs_toLp :
    ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ targetStateCosAbs‖ = 1 := by
  have hcos_int : ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ 2 = Real.pi := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun y : ℝ ↦ y / 2 + Real.sin (2 * y) / 4) (Real.cos x ^ 2) x := by
      intro x _
      have hd1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2 : ℝ) x := by
        simpa using (hasDerivAt_id x).div_const (2 : ℝ)
      have hd2 : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * y) / 4) (Real.cos (2 * x) * 2 / 4) x := by
        have hsin := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul (2 : ℝ))
        simpa using hsin.div_const (4 : ℝ)
      refine (hd1.add hd2).congr_deriv ?_
      rw [Real.cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.pow 2).intervalIntegrable 0 (2 * Real.pi))]
    simp only [zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero]
    have h4pi : 2 * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [h4pi, Real.sin_nat_mul_pi]
    ring
  have hsq : ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ targetStateCosAbs‖ ^ 2 = 1 := by
    rw [norm_sq_toLp_torus1_vol_eq_intervalIntegral]
    have heq : ∫ x in (0 : ℝ)..2 * Real.pi, ‖targetStateCosAbs (x : Torus1)‖ ^ 2 =
        Real.pi⁻¹ * ∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [targetStateCosAbs_coe, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, sq_abs]
    rw [heq, hcos_int, inv_mul_cancel₀ Real.pi_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)

private def targetStateCos3xRealLift (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (1 + (4 / 5 : ℝ) * Real.cos (3 * x))

private lemma one_add_four_fifths_cos_pos (x : ℝ) :
    0 < 1 + (4 / 5 : ℝ) * Real.cos (3 * x) := by
  linarith [Real.neg_one_le_cos (3 * x)]

private lemma targetStateCos3xRealLift_periodic :
    Function.Periodic targetStateCos3xRealLift (2 * Real.pi) := fun x ↦ by
  dsimp [targetStateCos3xRealLift]
  have h3 : 3 * (x + 2 * Real.pi) = 3 * x + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [h3, Real.cos_add_nat_mul_two_pi]

private lemma contDiff_targetStateCos3xRealLift :
    ContDiff ℝ ∞ targetStateCos3xRealLift := by
  have hinner : ContDiff ℝ ∞ (fun x : ℝ ↦ 1 + (4 / 5 : ℝ) * Real.cos (3 * x)) :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hsqrt : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.sqrt (1 + (4 / 5 : ℝ) * Real.cos (3 * x))) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Real.contDiffAt_sqrt (one_add_four_fifths_cos_pos x).ne').comp x hinner.contDiffAt
  exact contDiff_const.mul hsqrt

/-- Real-valued version of the second benchmark target state
$\psi_1''(x) = \frac{1}{\sqrt{2\pi}} \sqrt{1 + \frac{4}{5}\cos(3x)}$ on $\mathbb{T}$
(Eq. (4.4), `main.tex:491–493`). -/
def targetStateCos3xReal : C(Torus1, ℝ) where
  toFun := targetStateCos3xRealLift_periodic.lift
  continuous_toFun :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
      contDiff_targetStateCos3xRealLift.continuous

/-- Evaluating `targetStateCos3xReal` at `(x : Torus1)`. -/
@[simp, grind =]
theorem targetStateCos3xReal_coe (x : ℝ) :
    targetStateCos3xReal (x : Torus1) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (1 + (4 / 5 : ℝ) * Real.cos (3 * x)) :=
  targetStateCos3xRealLift_periodic.lift_coe x

/-- $C^\infty$-smoothness of `targetStateCos3xReal` on $\mathbb{T}$. -/
theorem contMDiff_targetStateCos3xReal : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ targetStateCos3xReal := by
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl]
  have hcomp : (targetStateCos3xReal ∘ ((↑) : ℝ → Torus1)) = targetStateCos3xRealLift :=
    funext targetStateCos3xReal_coe
  rw [hcomp]
  exact contDiff_targetStateCos3xRealLift.contMDiff

/-- Strict positivity of `targetStateCos3xReal` everywhere on $\mathbb{T}$. -/
theorem targetStateCos3xReal_pos (x : Torus1) : 0 < targetStateCos3xReal x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [targetStateCos3xReal_coe]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos))
    (Real.sqrt_pos.mpr (one_add_four_fifths_cos_pos t))

/-- Complex-valued second benchmark target state
$\psi_1''(x) = \frac{1}{\sqrt{2\pi}} \sqrt{1 + \frac{4}{5}\cos(3x)}$ on $\mathbb{T}$
(Eq. (4.4), `main.tex:491–493`). -/
def targetStateCos3x : C(Torus1, ℂ) where
  toFun x := (targetStateCos3xReal x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp targetStateCos3xReal.continuous

/-- Evaluating `targetStateCos3x` at `(x : Torus1)`. -/
@[simp, grind =]
theorem targetStateCos3x_coe (x : ℝ) :
    targetStateCos3x (x : Torus1) =
      (((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (1 + (4 / 5 : ℝ) * Real.cos (3 * x)) : ℝ) : ℂ) :=
  congrArg Complex.ofReal (targetStateCos3xReal_coe x)

/-- Imaginary part of `targetStateCos3x` is identically `0`. -/
@[simp]
theorem targetStateCos3x_im (x : Torus1) : (targetStateCos3x x).im = 0 := by simp [targetStateCos3x]

/-- Real part of `targetStateCos3x` is strictly positive everywhere on $\mathbb{T}$. -/
theorem targetStateCos3x_re_pos (x : Torus1) : 0 < (targetStateCos3x x).re :=
  targetStateCos3xReal_pos x

/-- Unit $L^2(\mathbb{T}, \mathrm{vol})$ normalization $\|\psi_1''\|_{L^2} = 1$ for
`targetStateCos3x` (Eq. (4.4)). -/
theorem norm_targetStateCos3x_toLp :
    ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ targetStateCos3x‖ = 1 := by
  have hint_cos3 :
      ∫ x in (0 : ℝ)..2 * Real.pi, (1 + (4 / 5 : ℝ) * Real.cos (3 * x)) = 2 * Real.pi := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun y : ℝ ↦ y + (4 / 15 : ℝ) * Real.sin (3 * y))
          (1 + (4 / 5 : ℝ) * Real.cos (3 * x)) x := by
      intro x _
      have hsin := ((Real.hasDerivAt_sin (3 * x)).comp x
        ((hasDerivAt_id x).const_mul (3 : ℝ))).const_mul (4 / 15 : ℝ)
      refine ((hasDerivAt_id x).add hsin).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        0 (2 * Real.pi))]
    simp only [mul_zero, Real.sin_zero, add_zero, sub_zero]
    have h6pi : 3 * (2 * Real.pi) = ((6 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [h6pi, Real.sin_nat_mul_pi]
    ring
  have hsq : ‖ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ targetStateCos3x‖ ^ 2 = 1 := by
    rw [norm_sq_toLp_torus1_vol_eq_intervalIntegral]
    have heq : ∫ x in (0 : ℝ)..2 * Real.pi, ‖targetStateCos3x (x : Torus1)‖ ^ 2 =
        (2 * Real.pi)⁻¹ *
          ∫ x in (0 : ℝ)..2 * Real.pi, (1 + (4 / 5 : ℝ) * Real.cos (3 * x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [targetStateCos3x_coe, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos))
          (Real.sqrt_pos.mpr (one_add_four_fifths_cos_pos x))),
        mul_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le,
        Real.sq_sqrt (one_add_four_fifths_cos_pos x).le]
    rw [heq, hint_cos3, inv_mul_cancel₀ Real.two_pi_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)

/-- Moser's theorem guarantees an exact diffeomorphism $P \in \mathrm{Diff}^0(\mathbb{T})$ steering
the ground state $\psi_0$ to the smooth positive benchmark state $\psi_1''$ (`main.tex:468`). -/
theorem exists_diffZero_ground_to_targetStateCos3x :
    ∃ P : DiffZero, ∀ x : Torus1,
      (jacobianDiffZero P x).sqrt * (groundStateCMap (P.1 x)).re = targetStateCos3xReal x := by
  have hnorm0 : ∫ x : Torus1, ((groundStateCMap x).re) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) norm_groundStateCMap_toLp
    rw [norm_sq_toLp_torus1_vol_eq_intervalIntegral, one_pow] at h
    have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun x : Torus1 ↦ ((groundStateCMap x).re) ^ 2)
    rw [zero_add] at hp
    rw [← hp, ← h]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [groundStateCMap_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hnorm1 : ∫ x : Torus1, (targetStateCos3xReal x) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) norm_targetStateCos3x_toLp
    rw [norm_sq_toLp_torus1_vol_eq_intervalIntegral, one_pow] at h
    have hp := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun x : Torus1 ↦ (targetStateCos3xReal x) ^ 2)
    rw [zero_add] at hp
    rw [← hp, ← h]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [targetStateCos3x_coe, targetStateCos3xReal_coe, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  exact exists_diffZero_smooth_moser_vol
    (by simpa [groundStateCMap] using contMDiff_const)
    contMDiff_targetStateCos3xReal
    groundStateCMap_re_pos
    targetStateCos3xReal_pos
    (hnorm0.trans hnorm1.symm)

/-! #### Intended-Domain Non-Vacuity Witnesses -/

private lemma coe_half_ne_zero_torus1 : ((1 / 2 : ℝ) : Torus1) ≠ 0 := by
  intro hzero
  rw [QuotientAddGroup.eq_zero_iff] at hzero
  obtain ⟨n, hn⟩ := hzero
  change n • (2 * Real.pi) = 1 / 2 at hn
  rw [zsmul_eq_mul] at hn
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rcases le_or_gt n 0 with hn_le | hn_gt
  · have hn_real : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn_le
    nlinarith [Real.two_pi_pos]
  · have hn_ge1 : (1 : ℤ) ≤ n := hn_gt
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Int.cast_one_le_of_pos hn_gt
    nlinarith [Real.two_pi_pos]

private def nonTrivialLift (x : ℝ) : ℝ :=
  x + (1 / 2 : ℝ) * Real.sin x

private lemma contDiff_nonTrivialLift : ContDiff ℝ ∞ nonTrivialLift :=
  contDiff_id.add (contDiff_const.mul Real.contDiff_sin)

private lemma nonTrivialLift_add_two_pi (x : ℝ) :
    nonTrivialLift (x + 2 * Real.pi) = nonTrivialLift x + 2 * Real.pi := by
  dsimp [nonTrivialLift]
  rw [Real.sin_periodic x]
  ring

private lemma deriv_nonTrivialLift_pos (x : ℝ) : 0 < deriv nonTrivialLift x := by
  have hd : HasDerivAt nonTrivialLift (1 + (1 / 2 : ℝ) * Real.cos x) x :=
    (hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))
  rw [hd.deriv]
  linarith [Real.neg_one_le_cos x]

/-- Concrete non-identity element of $\mathrm{Diff}^0(\mathbb{T})$ lifted by
$x \mapsto x + \frac{1}{2}\sin(x)$. -/
def nonTrivialDiffZero : DiffZero :=
  diffZeroOfLift nonTrivialLift contDiff_nonTrivialLift nonTrivialLift_add_two_pi
    deriv_nonTrivialLift_pos

/-- Evaluating `nonTrivialDiffZero` at `(x : Torus1)`. -/
@[simp, grind =]
theorem nonTrivialDiffZero_coe (x : ℝ) :
    nonTrivialDiffZero.1 (x : Torus1) = ((x + (1 / 2 : ℝ) * Real.sin x : ℝ) : Torus1) :=
  diffZeroOfLift_apply_coe _ _ _ _ x

/-- Intended-domain witness that $\mathrm{Diff}^0(\mathbb{T})$ is nontrivial
(`nonTrivialDiffZero ≠ 1`). -/
theorem nonTrivialDiffZero_ne_one : nonTrivialDiffZero ≠ 1 := by
  intro h1
  have heval := congrArg (fun P : DiffZero ↦ P.1 ((Real.pi / 2 : ℝ) : Torus1)) h1
  rw [nonTrivialDiffZero_coe, Real.sin_pi_div_two, mul_one, Subgroup.coe_one,
    Diffeomorph.coe_one, id_eq, AddCircle.coe_add] at heval
  have hsub := congrArg (fun z : Torus1 ↦ z - ((Real.pi / 2 : ℝ) : Torus1)) heval
  simp only [add_sub_cancel_left, sub_self] at hsub
  exact coe_half_ne_zero_torus1 hsub

/-- Non-zero piecewise-constant grid weights `w 0 = (1, 0, 0)` on `Fin 1`. -/
def nonZeroGridWeights : Fin 1 → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)

/-- `nonZeroGridWeights` satisfies the explicit Euler diffeomorphism step-size condition for
`h = 1 / 2`. -/
theorem nonZeroGridWeights_euler_cond :
    ∀ k : Fin 1, (1 / 2 : ℝ) * (|nonZeroGridWeights k 1| + 2 * |nonZeroGridWeights k 2|) < 1 := by
  intro k
  fin_cases k
  simp [nonZeroGridWeights]

/-- Non-zero piecewise-constant control in $\mathcal{U}^1 \subset L^2([0, 1], \mathbb{R}^3)$. -/
def nonZeroPiecewiseCtrl : ControlSpace :=
  piecewiseGridCtrl 1 (1 / 2) nonZeroGridWeights

/-- The terminal explicit Euler diffeomorphism generated by `nonZeroGridWeights` at step size
`h = 1 / 2` is not the identity diffeomorphism `1 : DiffZero`. -/
theorem eulerFlowDiffZero_nonZeroGridWeights_ne_one :
    eulerFlowDiffZero 1 (1 / 2) nonZeroGridWeights (by norm_num) nonZeroGridWeights_euler_cond ≠
      1 := by
  intro h1
  have heval := congrArg (fun P : DiffZero ↦ P.1 ((0 : ℝ) : Torus1)) h1
  rw [eulerFlowDiffZero_coe, Subgroup.coe_one, Diffeomorph.coe_one, id_eq] at heval
  have hlift : eulerFlowLift 1 (1 / 2) nonZeroGridWeights 0 = 1 / 2 := by
    simp [eulerFlowLift, eulerFlowLiftPartial, eulerStepLift, nonZeroGridWeights, PiLp.single_apply]
  rw [hlift] at heval
  exact coe_half_ne_zero_torus1 heval

/-- `nonZeroPiecewiseCtrl` is a non-zero element of `ControlSpace`. -/
theorem nonZeroPiecewiseCtrl_ne_zero : nonZeroPiecewiseCtrl ≠ 0 := by
  intro hz
  have hflow := congrArg ctrlFlowDiffZero hz
  rw [ctrlFlowDiffZero_zero] at hflow
  have heval := congrArg (fun P : DiffZero ↦ P.1 ((0 : ℝ) : Torus1)) hflow
  rw [ctrlFlowDiffZero_coe, Subgroup.coe_one, Diffeomorph.coe_one, id_eq] at heval
  have h1 : ctrlFlowLift nonZeroPiecewiseCtrl 1 0 = 1 / 2 := by
    have hsol : EqOn (fun t : ℝ ↦ min t (1 / 2))
        (fun t ↦ ctrlFlowLift nonZeroPiecewiseCtrl t 0) (Icc (0 : ℝ) 1) := by
      refine eqOn_ctrlFlowLift_of_eq_add_intervalIntegral
        (continuous_id.min continuous_const).continuousOn fun t ht ↦ ?_
      have hi1 : IntervalIntegrable (fun s : ℝ ↦
          ctrlAffineField (nonZeroPiecewiseCtrl s) (min s (1 / 2))) volume 0 t := by
        have hc := isCaratheodoryLipschitzOn_ctrlAffineField nonZeroPiecewiseCtrl
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (hc.integrableOn_comp (continuous_id.min continuous_const).continuousOn)).mono_set
            (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      have hi2 : IntervalIntegrable (fun s : ℝ ↦
          Set.indicator (Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) s) volume 0 t :=
        ((integrable_indicator_iff measurableSet_Ico).mpr
          (integrableOn_const (hs := measure_Ico_lt_top.ne)
            (hC := ENNReal.coe_ne_top))).intervalIntegrable
      have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 t →
          ctrlAffineField (nonZeroPiecewiseCtrl s) (min s (1 / 2)) =
            Set.indicator (Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) s := by
        rw [uIoc_of_le ht.1]
        have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 :=
          Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
          (piecewiseGridCtrl_coeFn 1 (1 / 2) nonZeroGridWeights)] with s hs hs_ioc
        have hpw : nonZeroPiecewiseCtrl s = piecewiseGridCtrlFun 1 (1 / 2) nonZeroGridWeights s :=
          hs (hsub hs_ioc)
        rw [hpw]
        by_cases hmem : s ∈ Ico (0 : ℝ) (1 / 2)
        · have hmem' :
              s ∈ Ico ((0 : Fin 1).1 * (1 / 2 : ℝ)) (((0 : Fin 1).1 + 1) * (1 / 2 : ℝ)) := by
            simpa using hmem
          rw [piecewiseGridCtrlFun_apply_of_mem_Ico (by norm_num) nonZeroGridWeights 0 hmem',
            indicator_of_mem hmem]
          simp [nonZeroGridWeights, PiLp.single_apply]
        · have hnot :
              ∀ k : Fin 1, s ∉ Ico ((k : ℝ) * (1 / 2 : ℝ)) (((k : ℝ) + 1) * (1 / 2 : ℝ)) := by
            intro k
            fin_cases k
            simpa using hmem
          rw [piecewiseGridCtrlFun_apply_of_not_mem 1 (1 / 2) nonZeroGridWeights hnot,
            indicator_of_notMem hmem]
          simp
      rw [intervalIntegral.integral_congr_ae hae, zero_add,
        intervalIntegral.integral_of_le ht.1, setIntegral_indicator measurableSet_Ico,
        MeasureTheory.integral_const, smul_eq_mul, mul_one]
      simp only [Measure.real, Measure.restrict_apply_univ]
      by_cases ht2 : t < 1 / 2
      · have hset : Ioc (0 : ℝ) t ∩ Ico (0 : ℝ) (1 / 2) = Ioc 0 t := by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ico]; constructor
          · exact fun h ↦ h.1
          · exact fun h ↦ ⟨h, h.1.le, h.2.trans_lt ht2⟩
        rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1), sub_zero,
          min_eq_left ht2.le]
      · push Not at ht2
        have hset : Ioc (0 : ℝ) t ∩ Ico (0 : ℝ) (1 / 2) = Ioo 0 (1 / 2) := by
          ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ico, mem_Ioo]; constructor
          · exact fun h ↦ ⟨h.1.1, h.2.2⟩
          · exact fun h ↦ ⟨⟨h.1, h.2.le.trans ht2⟩, h.1.le, h.2⟩
        rw [hset, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero, min_eq_right ht2]
    have hres := hsol (right_mem_Icc.mpr zero_le_one)
    have hmin : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
    dsimp only at hres
    rw [hmin] at hres
    exact hres.symm
  rw [h1] at heval
  exact coe_half_ne_zero_torus1 heval

end Papers.arxiv_2503_14450

end
