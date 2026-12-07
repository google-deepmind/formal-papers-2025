module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling-Zhe Zai, Lei-Lei Guo, Zhi-Yong Zhang,
   "HANN: Homotopy auxiliary neural network for solving nonlinear algebraic equations",
   arXiv:2509.26358 (v2), https://arxiv.org/abs/2509.26358. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_26358.Methods

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# HANN-1 Feedforward Network Architecture, Universality, and HANN-2 Refinement

This module formalizes under standard Lean axioms the feedforward neural-network parameterization
$\widehat{\mathbf{x}}(\Theta; t)$, initial-condition and collocation mean-squared loss
$\mathcal{L}(\Theta) = \varpi_i \mathcal{L}_{iv}(\Theta) + \varpi_h \mathcal{L}_h(\Theta)$,
universal approximation consistency (HANN-1, Algorithm 1), and the multi-stage iterative refinement
state machine and accuracy dominance theorem (HANN-2, Algorithm 2) from Section 2 of Ling-Zhe Zai,
Lei-Lei Guo, and Zhi-Yong Zhang, *"HANN: Homotopy auxiliary neural network for solving nonlinear
algebraic equations"* (`arXiv:2509.26358v2`).

## Main declarations

* `hannRealize`, `hannRealize_def`, `hannRealize_apply`, `continuous_hannRealize`,
  `contDiff_hannRealize`, `hannRealize_single`, `hannRealize_cons`, `hannRealize_two_layer`:
  vector-valued realization on `EuclideanSpace ℝ (Fin n)` of scalar-input feedforward neural
  networks `NeuralNetwork.ANN` and explicit layer evaluation formulas.
* `hannInitialLoss`, `hannCollocationLoss`, `hannLoss`, `hannLoss_eq_pinnLoss`,
  `hannLoss_nonneg`, `hannLoss_eq_zero_iff`, `hannPosHomotopy_root_of_hannLoss_eq_zero`,
  `hannHomotopy_root_of_hannLoss_eq_zero`: initial-anchor and collocation losses, exact
  equivalence with `NeuralNetwork.pinnLoss`, and zero-loss root extraction.
* `exists_hann_net_loss_and_residual_lt` and `exists_hann_net_of_homotopy_continuation`:
  logistic-sigmoid universal approximation guarantee showing that any continuous or Krantz–Parks
  homotopy continuation branch can be approximated to arbitrary accuracy in both `hannLoss` and
  terminal $\ell^1$ `systemResidual` by a single-hidden-layer network.
* `Hann2State`, `hann2InitState`, `hann2Step`, `hann2Run`, `hann2Step_ansF_le`,
  `hann2Run_numT_le`, `hann2Run_stopped_numT_lt`, `hann2Run_numT_lt_of_early_break`,
  `hann2Run_spec_of_first_stage_le`: formal semantics of HANN-2 iterative refinement, iteration
  bounds, patience early stopping (`numL > 10`), and monotone accuracy dominance over HANN-1.

## Source correspondence

* Section 2 (`HANN0723.tex`, lines 137–171, equations `\label{loss}` and `\label{eq:MSE_f}`,
  Algorithm `\label{alg:HANN_framework}`): `hannRealize`, `hannInitialLoss`,
  `hannCollocationLoss`, `hannLoss`, `hannLoss_eq_pinnLoss`,
  `exists_hann_net_loss_and_residual_lt`, `exists_hann_net_of_homotopy_continuation`.
* Section 2 (`HANN0723.tex`, lines 173–200, Algorithm `\label{alg:HANN-2}`): `Hann2State`,
  `hann2InitState`, `hann2Step`, `hann2Run`, `hann2Step_ansF_le`, `hann2Run_numT_le`,
  `hann2Run_stopped_numT_lt`, `hann2Run_numT_lt_of_early_break`,
  `hann2Run_spec_of_first_stage_le`.

## Formalization Notes

None in the neural-network architecture, loss definition, or HANN-2 iteration rules (see
`Methods.lean` for the $\gamma(t - 1)$ vs $\gamma(1 - t)$ sign discrepancy in `\label{h-model}`
and `HighDimAndTimeVarying.lean` for the Subsection 3.4 time-varying system discrepancy).
-/

@[expose] public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2509_26358

/-! ### 1. HANN-1 Feedforward Network Architecture, Collocation Loss, and Universality -/

section Hann1NetworkAndLoss

/-- Vector-valued realization $\widehat{\mathbf{x}}(\Theta; t)$ on `EuclideanSpace ℝ (Fin n)` of
a scalar-input feedforward neural network `Φ : NeuralNetwork.ANN` with activation `σ`. -/
def hannRealize {n : ℕ} (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Φ.realizeAt σ hin hout (fun _ ↦ t))

/-- Unfolding identity for `hannRealize`. -/
lemma hannRealize_def {n : ℕ} (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = n) (t : ℝ) :
    hannRealize Φ σ hin hout t = WithLp.toLp 2 (Φ.realizeAt σ hin hout (fun _ ↦ t)) := rfl

/-- Coordinatewise evaluation formula for `hannRealize`. -/
@[simp, grind =]
lemma hannRealize_apply {n : ℕ} (Φ : NeuralNetwork.ANN) (σ : ℝ → ℝ) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = n) (t : ℝ) (i : Fin n) :
    (hannRealize Φ σ hin hout t).ofLp i = Φ.realizeAt σ hin hout (fun _ ↦ t) i := rfl

/-- Continuity of `hannRealize Φ σ hin hout` whenever the activation `σ` is continuous. -/
theorem continuous_hannRealize {n : ℕ} (Φ : NeuralNetwork.ANN) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) : Continuous (hannRealize Φ σ hin hout) :=
  (PiLp.continuous_toLp 2 _).comp
    ((Φ.continuous_realizeAt hσ hin hout).comp (continuous_pi fun _ ↦ continuous_id))

/-- $C^k$ smoothness of `hannRealize Φ σ hin hout` whenever the activation `σ` is `ContDiff ℝ k`. -/
theorem contDiff_hannRealize {n : ℕ} (Φ : NeuralNetwork.ANN) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (hin : Φ.inDim = 1) (hout : Φ.outDim = n) :
    ContDiff ℝ k (hannRealize Φ σ hin hout) :=
  (PiLp.contDiff_toLp (p := 2)).comp
    ((Φ.contDiff_realizeAt hσ hin hout).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- Single-layer evaluation formula for `hannRealize` on `ANN.single L` (`K = 1` layer, zero
hidden layers). -/
@[simp, grind =]
theorem hannRealize_single {n : ℕ} (L : NeuralNetwork.AffineLayer 1 n) (σ : ℝ → ℝ) (t : ℝ)
    (i : Fin n) :
    (hannRealize (NeuralNetwork.ANN.single L) σ rfl rfl t).ofLp i =
      L.weight i 0 * t + L.bias i := by
  change L.eval (fun _ ↦ t) i = L.weight i 0 * t + L.bias i
  rw [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

/-- Recursive layer-composition formula for `hannRealize` on `ANNChain.cons head tail`. -/
theorem hannRealize_cons {m n : ℕ} (head : NeuralNetwork.AffineLayer 1 m)
    (tail : NeuralNetwork.ANNChain m n) (σ : ℝ → ℝ) (t : ℝ) :
    hannRealize ⟨1, n, NeuralNetwork.ANNChain.cons head tail⟩ σ rfl rfl t =
      WithLp.toLp 2 (tail.realize σ (NeuralNetwork.multidimAct σ (head.eval (fun _ ↦ t)))) := rfl

/-- Explicit single-hidden-layer (`K = 2`) evaluation formula matching
$\mathcal{F}_2(\sigma(\mathbf{w}_1 t + \mathbf{b}_1))$. -/
@[grind =]
theorem hannRealize_two_layer {m n : ℕ} (L₁ : NeuralNetwork.AffineLayer 1 m)
    (L₂ : NeuralNetwork.AffineLayer m n) (σ : ℝ → ℝ) (t : ℝ) (i : Fin n) :
    (hannRealize ⟨1, n, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩
      σ rfl rfl t).ofLp i =
      (∑ k : Fin m, L₂.weight i k * σ (L₁.weight k 0 * t + L₁.bias k)) + L₂.bias i := by
  simp [hannRealize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    NeuralNetwork.multidimAct_apply]

/-- Initial-condition mean-squared error $\mathcal{L}_{iv}(\Theta) = \|\widehat{\mathbf{x}}(0) -
\mathbf{x}_0\|^2$. -/
noncomputable def hannInitialLoss {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ := ‖xHat 0 - x₀‖ ^ 2

/-- Unfolding identity for `hannInitialLoss`. -/
lemma hannInitialLoss_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : hannInitialLoss x₀ xHat = ‖xHat 0 - x₀‖ ^ 2 := rfl

/-- Coordinate sum-of-squares formula for `hannInitialLoss`. -/
theorem hannInitialLoss_eq_sum_sq {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    hannInitialLoss x₀ xHat = ∑ i : Fin n, |(xHat 0).ofLp i - x₀.ofLp i| ^ 2 := by
  rw [hannInitialLoss_def, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, sq_abs]

/-- `hannInitialLoss` is always nonnegative. -/
theorem hannInitialLoss_nonneg {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : 0 ≤ hannInitialLoss x₀ xHat := sq_nonneg _

/-- `hannInitialLoss` vanishes if and only if `xHat 0 = x₀`. -/
@[simp, grind =]
theorem hannInitialLoss_eq_zero_iff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : hannInitialLoss x₀ xHat = 0 ↔ xHat 0 = x₀ := by
  rw [hannInitialLoss_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Collocation residual loss
$\mathcal{L}_h(\Theta) = \frac{1}{N_f} \sum_{j=1}^{N_f} \sum_{i=1}^n |H_i(\widehat{\mathbf{x}}(t_j),
t_j)|^2$ over `pts : Fin N_f → ℝ`. When `N_f = 0`, real division by `0` totalizes to `0`. -/
noncomputable def hannCollocationLoss {n N_f : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (pts : Fin N_f → ℝ) (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ j : Fin N_f, ∑ i : Fin n, |(H (xHat (pts j), pts j)).ofLp i| ^ 2) / (N_f : ℝ)

/-- Unfolding identity for `hannCollocationLoss`. -/
lemma hannCollocationLoss_def {n N_f : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    hannCollocationLoss H pts xHat =
      (∑ j : Fin N_f, ∑ i : Fin n, |(H (xHat (pts j), pts j)).ofLp i| ^ 2) / (N_f : ℝ) := rfl

/-- Coordinate-norm equivalence for `hannCollocationLoss`. -/
theorem hannCollocationLoss_eq_sum_norm_sq {n N_f : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    hannCollocationLoss H pts xHat =
      (∑ j : Fin N_f, ‖H (xHat (pts j), pts j)‖ ^ 2) / (N_f : ℝ) := by
  rw [hannCollocationLoss_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ sq_abs _

/-- `hannCollocationLoss` is always nonnegative. -/
theorem hannCollocationLoss_nonneg {n N_f : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : 0 ≤ hannCollocationLoss H pts xHat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Totalization guard: when `N_f = 0`, `hannCollocationLoss` evaluates identically to `0`. -/
@[simp, grind =]
theorem hannCollocationLoss_eq_zero_of_zero {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (pts : Fin 0 → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : hannCollocationLoss H pts xHat = 0 := by
  simp [hannCollocationLoss_def]

/-- On a nonempty collocation grid (`0 < N_f`), `hannCollocationLoss` vanishes iff
`H (xHat (pts j), pts j) = 0` at every collocation point `pts j`. -/
theorem hannCollocationLoss_eq_zero_iff {n N_f : ℕ} (hN : 0 < N_f)
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (pts : Fin N_f → ℝ)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    hannCollocationLoss H pts xHat = 0 ↔ ∀ j : Fin N_f, H (xHat (pts j), pts j) = 0 := by
  rw [hannCollocationLoss_eq_sum_norm_sq, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr hN.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]

/-- Weighted total HANN-1 loss $\mathcal{L}(\Theta) = \varpi_i \mathcal{L}_{iv}(\Theta) +
\varpi_h \mathcal{L}_h(\Theta)$. -/
noncomputable def hannLoss {n N_f : ℕ} (w_i w_h : ℝ)
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (pts : Fin N_f → ℝ) (xHat : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  w_i * hannInitialLoss x₀ xHat + w_h * hannCollocationLoss H pts xHat

/-- Unfolding identity for `hannLoss`. -/
lemma hannLoss_def {n N_f : ℕ} (w_i w_h : ℝ)
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (pts : Fin N_f → ℝ) (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    hannLoss w_i w_h H x₀ pts xHat =
      w_i * hannInitialLoss x₀ xHat + w_h * hannCollocationLoss H pts xHat := rfl

/-- Exact equivalence between `hannLoss` and `NeuralNetwork.pinnLoss`. -/
theorem hannLoss_eq_pinnLoss {n N_f : ℕ} (w_i w_h : ℝ)
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (pts : Fin N_f → ℝ) (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    hannLoss w_i w_h H x₀ pts xHat =
      NeuralNetwork.pinnLoss w_h w_i (fun u t ↦ H (u t, t)) 0 id (fun _ ↦ x₀)
        pts (fun _ : Fin 1 ↦ (0 : ℝ)) xHat := by
  rw [hannLoss_def, NeuralNetwork.pinnLoss_def, add_comm]
  congr 1
  · congr 1; rw [hannCollocationLoss_eq_sum_norm_sq, NeuralNetwork.physicsLoss_def]
    simp [NeuralNetwork.physicsResidual_apply]
  · congr 1; rw [hannInitialLoss_def, NeuralNetwork.boundaryLoss_def]; simp

/-- `hannLoss` is nonnegative whenever both loss weights `w_i` and `w_h` are nonnegative. -/
theorem hannLoss_nonneg {n N_f : ℕ} {w_i w_h : ℝ} (hwi : 0 ≤ w_i) (hwh : 0 ≤ w_h)
    (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)) (x₀ : EuclideanSpace ℝ (Fin n))
    (pts : Fin N_f → ℝ) (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ hannLoss w_i w_h H x₀ pts xHat :=
  add_nonneg (mul_nonneg hwi (hannInitialLoss_nonneg x₀ xHat))
    (mul_nonneg hwh (hannCollocationLoss_nonneg H pts xHat))

/-- On a nonempty grid (`0 < N_f`) with `0 < w_i` and `0 < w_h`, `hannLoss` vanishes iff
`xHat 0 = x₀` and `H (xHat (pts j), pts j) = 0` at every collocation point. -/
@[simp, grind =]
theorem hannLoss_eq_zero_iff {n N_f : ℕ} {w_i w_h : ℝ} (hwi : 0 < w_i) (hwh : 0 < w_h)
    (hN : 0 < N_f) (H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (pts : Fin N_f → ℝ) (xHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    hannLoss w_i w_h H x₀ pts xHat = 0 ↔
      xHat 0 = x₀ ∧ ∀ j : Fin N_f, H (xHat (pts j), pts j) = 0 := by
  rw [hannLoss_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hwi.le (hannInitialLoss_nonneg x₀ xHat))
      (mul_nonneg hwh.le (hannCollocationLoss_nonneg H pts xHat)),
    mul_eq_zero, mul_eq_zero, or_iff_right hwi.ne', or_iff_right hwh.ne',
    hannInitialLoss_eq_zero_iff, hannCollocationLoss_eq_zero_iff hN]

/-- If `xHat` achieves zero `hannLoss` for `hannPosHomotopy F x₀ γ` on a nonempty grid containing
`1`, then `xHat 1` is an exact root `F (xHat 1) = 0`. -/
theorem hannPosHomotopy_root_of_hannLoss_eq_zero {n N_f : ℕ} {w_i w_h γ : ℝ} (hwi : 0 < w_i)
    (hwh : 0 < w_h) (hN : 0 < N_f) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (pts : Fin N_f → ℝ) (h1 : ∃ j : Fin N_f, pts j = 1)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n))
    (hzero : hannLoss w_i w_h (hannPosHomotopy F x₀ γ) x₀ pts xHat = 0) : F (xHat 1) = 0 := by
  obtain ⟨_, hall⟩ := (hannLoss_eq_zero_iff hwi hwh hN _ x₀ pts xHat).mp hzero
  obtain ⟨j, hj⟩ := h1; have hjt := hall j; rwa [hj, hannPosHomotopy_one_right] at hjt

/-- If `xHat` achieves zero `hannLoss` for `hannHomotopy F x₀ γ` on a nonempty grid containing
`1`, then `xHat 1` is an exact root `F (xHat 1) = 0`. -/
theorem hannHomotopy_root_of_hannLoss_eq_zero {n N_f : ℕ} {w_i w_h γ : ℝ} (hwi : 0 < w_i)
    (hwh : 0 < w_h) (hN : 0 < N_f) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (pts : Fin N_f → ℝ) (h1 : ∃ j : Fin N_f, pts j = 1)
    (xHat : ℝ → EuclideanSpace ℝ (Fin n))
    (hzero : hannLoss w_i w_h (hannHomotopy F x₀ γ) x₀ pts xHat = 0) : F (xHat 1) = 0 := by
  obtain ⟨_, hall⟩ := (hannLoss_eq_zero_iff hwi hwh hN _ x₀ pts xHat).mp hzero
  obtain ⟨j, hj⟩ := h1; have hjt := hall j; rwa [hj, hannHomotopy_one_right] at hjt

private noncomputable def sigmaFinEquiv {n : ℕ} (N : Fin n → ℕ) :
    ((i : Fin n) × Fin (N i)) ≃ Fin (Fintype.card ((i : Fin n) × Fin (N i))) :=
  Fintype.equivFin _

private noncomputable def stackSingleHidden1D {n : ℕ} (N : Fin n → ℕ)
    (w₁ b₁ w₂ : (i : Fin n) → Fin (N i) → ℝ) (b₂ : Fin n → ℝ) : NeuralNetwork.ANN :=
  let e := sigmaFinEquiv N
  let M := Fintype.card ((i : Fin n) × Fin (N i))
  let W₁ : Matrix (Fin M) (Fin 1) ℝ := Matrix.of fun p _ ↦ w₁ (e.symm p).1 (e.symm p).2
  let b₁' : Fin M → ℝ := fun p ↦ b₁ (e.symm p).1 (e.symm p).2
  let W₂ : Matrix (Fin n) (Fin M) ℝ := Matrix.of fun i p ↦
    if (e.symm p).1 = i then w₂ (e.symm p).1 (e.symm p).2 else 0
  ⟨1, n, NeuralNetwork.ANNChain.cons ⟨W₁, b₁'⟩ (NeuralNetwork.ANNChain.single ⟨W₂, b₂⟩)⟩

private lemma hannRealize_stackSingleHidden1D {n : ℕ} (N : Fin n → ℕ)
    (w₁ b₁ w₂ : (i : Fin n) → Fin (N i) → ℝ) (b₂ : Fin n → ℝ)
    (σ : ℝ → ℝ) (t : ℝ) (i : Fin n) :
    (hannRealize (stackSingleHidden1D N w₁ b₁ w₂ b₂) σ rfl rfl t).ofLp i =
      (NeuralNetwork.ANN.singleHiddenLayer1D (w₁ i) (b₁ i) (w₂ i) (b₂ i)).realize
        σ (fun _ ↦ t) 0 := by
  dsimp only [stackSingleHidden1D]
  rw [hannRealize_two_layer, NeuralNetwork.ANN.realize_singleHiddenLayer1D]
  congr 1
  rw [← Equiv.sum_comp (sigmaFinEquiv N), Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.of_apply]
      rw [Equiv.symm_apply_apply]
      simp only [↓reduceIte]
  · intro j _ hji; exact Finset.sum_eq_zero fun k _ ↦ by
      simp only [Matrix.of_apply]
      rw [Equiv.symm_apply_apply]
      simp only [hji, ↓reduceIte, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Cybenko universal approximation consistency of HANN-1**: whenever a continuous path
`x : [0, 1] → U` solves `H (x t, t) = 0` on `[0, 1]` with `x 0 = x₀` and `F (x 1) = 0`, where `H`
is continuous on `U ×ˢ Set.Icc 0 1` (`U` open) and `F` is continuous at `x 1`, for every `ε > 0`,
nonnegative weights `w_i, w_h ≥ 0`, and collocation grid `pts : Fin N_f → ℝ` inside `[0, 1]`,
there exists a single-hidden-layer logistic-sigmoid network `Φ : NeuralNetwork.ANN` (`inDim = 1`,
`outDim = n`, `hiddenLength = 1`) whose HANN-1 realization simultaneously achieves loss `< ε`,
endpoint distance `< ε`, and `systemResidual F (xHat 1) < ε`. -/
theorem exists_hann_net_loss_and_residual_lt {n N_f : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hH_cont : ContinuousOn H (U ×ˢ Set.Icc 0 1)) (hF_cont : ContinuousAt F (x 1))
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = x₀)
    (hx_path : ∀ t ∈ Set.Icc 0 1, x t ∈ U ∧ H (x t, t) = 0) (hF1 : F (x 1) = 0)
    {ε w_i w_h : ℝ} (hε : 0 < ε) (hwi : 0 ≤ w_i) (hwh : 0 ≤ w_h)
    (pts : Fin N_f → ℝ) (hpts : ∀ j, pts j ∈ Set.Icc 0 1) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = n),
      Φ.hiddenLength = 1 ∧
      hannLoss w_i w_h H x₀ pts (hannRealize Φ Real.sigmoid hin hout) < ε ∧
      ‖hannRealize Φ Real.sigmoid hin hout 1 - x 1‖ < ε ∧
      systemResidual F (hannRealize Φ Real.sigmoid hin hout 1) < ε := by
  have hres_ev : ∀ᶠ y in 𝓝 (x 1), systemResidual F y < ε := by
    have hlim : Filter.Tendsto (systemResidual F) (𝓝 (x 1)) (𝓝 0) := by
      simpa [(systemResidual_eq_zero_iff F (x 1)).mpr hF1] using
        (continuousAt_systemResidual hF_cont).tendsto
    exact hlim.eventually (gt_mem_nhds hε)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hres_ev
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) := x '' Set.Icc 0 1
  have hK₀_comp : IsCompact K₀ := isCompact_Icc.image_of_continuousOn hx_cont
  have hK₀_sub : K₀ ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact (hx_path t ht).1
  obtain ⟨r_safe, hr_safe_pos, hr_sub⟩ := hK₀_comp.exists_cthickening_subset_open hU hK₀_sub
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening r_safe K₀
  have hC_comp : IsCompact C := by
    have : ProperSpace (EuclideanSpace ℝ (Fin n)) := FiniteDimensional.proper ℝ _
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨Metric.isClosed_cthickening, (hK₀_comp.isBounded.thickening (δ := r_safe + 1)).subset
      (Metric.cthickening_subset_thickening' (by positivity) (by linarith) K₀)⟩
  have hH_unif : UniformContinuousOn H (C ×ˢ Set.Icc 0 1) :=
    (hC_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hH_cont.mono (Set.prod_mono hr_sub Set.Subset.rfl))
  let η_H : ℝ := Real.sqrt (ε / (4 * (w_h + 1)))
  have hη_H_pos : 0 < η_H := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hH_unif η_H hη_H_pos
  let δ_init : ℝ := Real.sqrt (ε / (4 * (w_i + 1)))
  have hδ_init_pos : 0 < δ_init := Real.sqrt_pos.mpr (by positivity)
  let δ₀ : ℝ := min ε (min δ₁ (min r_safe (min δ₂ δ_init)))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min hε (lt_min hδ₁_pos (lt_min hr_safe_pos (lt_min hδ₂_pos hδ_init_pos)))
  let tol : ℝ := δ₀ / ((n : ℝ) + 1)
  have htol_pos : 0 < tol := by positivity
  have h1D_all : ∀ i : Fin n, ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize Real.sigmoid
          (fun _ ↦ t) 0 - (x t).ofLp i| < tol := fun i ↦
    NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont) htol_pos
  choose N w₁ b₁ w₂ b₂ h1D using h1D_all
  let Φ : NeuralNetwork.ANN := stackSingleHidden1D N w₁ b₁ w₂ b₂
  let xHat : ℝ → EuclideanSpace ℝ (Fin n) := hannRealize Φ Real.sigmoid rfl rfl
  have hxHat_close : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖xHat t - x t‖ < δ₀ := fun t ht ↦ by
    have hle_sum : ‖xHat t - x t‖ ≤ ∑ i : Fin n, |(xHat t - x t).ofLp i| := by
      simpa only [systemResidual_def] using norm_le_systemResidual (fun y ↦ y - x t) (xHat t)
    have hcoord : ∀ i : Fin n, |(xHat t - x t).ofLp i| ≤ tol := fun i ↦ by
      rw [PiLp.sub_apply]
      change |(hannRealize (stackSingleHidden1D N w₁ b₁ w₂ b₂) Real.sigmoid rfl rfl t).ofLp i -
        (x t).ofLp i| ≤ tol
      rw [hannRealize_stackSingleHidden1D]; exact (h1D i t ht).le
    have hsum_le : (∑ i : Fin n, |(xHat t - x t).ofLp i|) ≤ (n : ℝ) * tol :=
      (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp)
    have hn_lt : (n : ℝ) * tol < δ₀ := by
      dsimp [tol]; have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hden]; nlinarith
    exact lt_of_le_of_lt (hle_sum.trans hsum_le) hn_lt
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ₀_le_ε : δ₀ ≤ ε := min_le_left _ _
  have hδ₀_le_δ₁ : δ₀ ≤ δ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₀_le_rsafe : δ₀ ≤ r_safe :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ₀_le_δ₂ : δ₀ ≤ δ₂ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_left _ _)))
  have hδ₀_le_δinit : δ₀ ≤ δ_init :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (min_le_right _ _)))
  have hinit_loss : w_i * hannInitialLoss x₀ xHat < ε / 2 := by
    have hnorm0 : ‖xHat 0 - x₀‖ < δ_init := by
      rw [← hx0]; exact (hxHat_close 0 h0_mem).trans_le hδ₀_le_δinit
    have hsq0 : hannInitialLoss x₀ xHat < δ_init ^ 2 := by
      rw [hannInitialLoss_def]; exact pow_lt_pow_left₀ hnorm0 (norm_nonneg _) (by norm_num)
    have hwi_eq : w_i * (ε / (4 * (w_i + 1))) = (w_i / (w_i + 1)) * (ε / 4) := by
      have : w_i + 1 ≠ 0 := by linarith
      field_simp
    calc w_i * hannInitialLoss x₀ xHat ≤ w_i * δ_init ^ 2 := mul_le_mul_of_nonneg_left hsq0.le hwi
      _ = (w_i / (w_i + 1)) * (ε / 4) := by rw [Real.sq_sqrt (by positivity), hwi_eq]
      _ ≤ 1 * (ε / 4) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ < ε / 2 := by linarith
  have hcolloc_loss : w_h * hannCollocationLoss H pts xHat < ε / 2 := by
    by_cases hN0 : N_f = 0
    · subst hN0; simp only [hannCollocationLoss_eq_zero_of_zero, mul_zero]; linarith
    · have hN_real : (0 : ℝ) < (N_f : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hpt_bound : ∀ j : Fin N_f, ‖H (xHat (pts j), pts j)‖ ^ 2 ≤ η_H ^ 2 := fun j ↦ by
        have ht := hpts j
        have hdist_j : dist (xHat (pts j)) (x (pts j)) < δ₀ := by
          simpa [dist_eq_norm] using hxHat_close (pts j) ht
        have hxHat_C : xHat (pts j) ∈ C :=
          Metric.mem_cthickening_of_dist_le (xHat (pts j)) (x (pts j)) r_safe K₀
            ⟨pts j, ht, rfl⟩ (hdist_j.le.trans hδ₀_le_rsafe)
        have hx_C : x (pts j) ∈ C := Metric.self_subset_cthickening K₀ ⟨pts j, ht, rfl⟩
        have hp_dist : dist (xHat (pts j), pts j) (x (pts j), pts j) < δ₂ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist_j.trans_le hδ₀_le_δ₂
        have hH_lt := hδ₂ (xHat (pts j), pts j) ⟨hxHat_C, ht⟩ (x (pts j), pts j) ⟨hx_C, ht⟩
          hp_dist
        rw [dist_eq_norm, (hx_path (pts j) ht).2, sub_zero] at hH_lt
        exact (pow_lt_pow_left₀ hH_lt (norm_nonneg _) (by norm_num)).le
      have hloss_le : hannCollocationLoss H pts xHat ≤ η_H ^ 2 := by
        rw [hannCollocationLoss_eq_sum_norm_sq, div_le_iff₀ hN_real]
        exact (Finset.sum_le_sum fun j _ ↦ hpt_bound j).trans_eq (by simp [mul_comm])
      have hwh_eq : w_h * (ε / (4 * (w_h + 1))) = (w_h / (w_h + 1)) * (ε / 4) := by
        have : w_h + 1 ≠ 0 := by linarith
        field_simp
      calc w_h * hannCollocationLoss H pts xHat ≤ w_h * η_H ^ 2 :=
            mul_le_mul_of_nonneg_left hloss_le hwh
        _ = (w_h / (w_h + 1)) * (ε / 4) := by rw [Real.sq_sqrt (by positivity), hwh_eq]
        _ ≤ 1 * (ε / 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ < ε / 2 := by linarith
  refine ⟨Φ, rfl, rfl, rfl, ?_, (hxHat_close 1 h1_mem).trans_le hδ₀_le_ε, ?_⟩
  · rw [hannLoss_def]; exact (add_lt_add hinit_loss hcolloc_loss).trans_eq (add_halves ε)
  · exact hδ₁ (by simpa [dist_eq_norm] using (hxHat_close 1 h1_mem).trans_le hδ₀_le_δ₁)

/-- Combined continuation-and-universality corollary: whenever the global implicit homotopy
continuation hypotheses (`exists_contDiffOn_homotopy_zero`) hold and `∀ z ∈ U, H (z, 1) = F z`,
for every `ε > 0`, nonnegative weights `w_i, w_h ≥ 0`, and collocation grid inside `[0, 1]`, there
exists a single-hidden-layer logistic-sigmoid network `Φ : NeuralNetwork.ANN` achieving HANN-1
loss `< ε` and system residual `< ε`. -/
theorem exists_hann_net_of_homotopy_continuation {n N_f : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {W : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {H : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ×ˢ Set.Icc 0 1 ⊆ W)
    (hH : ContDiffOn ℝ 1 H W) (hH_one : ∀ z ∈ U, H (z, 1) = F z)
    (hx₀ : x₀ ∈ U) (hH0 : H (x₀, 0) = 0)
    (hd : 0 < d) (hball : {x : EuclideanSpace ℝ (Fin n) | ‖x - x₀‖ < d} ⊆ U)
    (hdet : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1, IsUnit (jacobianX H x t).det)
    (hvel : ∀ x ∈ U, ∀ t ∈ Set.Icc 0 1,
      ‖WithLp.toLp 2 ((jacobianX H x t)⁻¹ *ᵥ partialT H x t)‖ < d)
    {ε w_i w_h : ℝ} (hε : 0 < ε) (hwi : 0 ≤ w_i) (hwh : 0 ≤ w_h)
    (pts : Fin N_f → ℝ) (hpts : ∀ j, pts j ∈ Set.Icc 0 1) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = n),
      Φ.hiddenLength = 1 ∧
      hannLoss w_i w_h H x₀ pts (hannRealize Φ Real.sigmoid hin hout) < ε ∧
      systemResidual F (hannRealize Φ Real.sigmoid hin hout 1) < ε := by
  obtain ⟨x, hx_cd, hx0, hx_path, hx1⟩ :=
    exists_contDiffOn_homotopy_zero hU hW hUW hH hx₀ hH0 hd hball hdet hvel
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx1_U : x 1 ∈ U := (hx_path 1 h1_mem).1
  have hF1 : F (x 1) = 0 := by rw [← hH_one (x 1) hx1_U, hx1]
  have hF_cont : ContinuousAt F (x 1) := by
    have hpair : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z, (1 : ℝ))) (x 1) :=
      continuousAt_id.prodMk continuousAt_const
    have hH1_cont : ContinuousAt (fun z ↦ H (z, 1)) (x 1) :=
      (hH.continuousOn.continuousAt (hW.mem_nhds (hUW ⟨hx1_U, h1_mem⟩))).comp hpair
    exact hH1_cont.congr
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hx1_U) fun z hz ↦ (hH_one z hz).symm).symm
  obtain ⟨Φ, hin, hout, hlen, hloss, _, hres⟩ :=
    exists_hann_net_loss_and_residual_lt hU (hH.continuousOn.mono hUW) hF_cont hx_cd.continuousOn
      hx0 hx_path hF1 hε hwi hwh pts hpts
  exact ⟨Φ, hin, hout, hlen, hloss, hres⟩

end Hann1NetworkAndLoss

/-! ### 2. HANN-2 Iterative Refinement Framework -/

section Hann2Algorithm

/-- Iteration state of the HANN-2 iterative refinement loop (`ansX`, `xCurr`, `ansF`, `numT`,
`numL`, and `stopped`). -/
structure Hann2State (n : ℕ) where
  /-- Best accepted approximate solution so far. -/
  ansX : Option (EuclideanSpace ℝ (Fin n))
  /-- Current initial point for the next refinement call. -/
  xCurr : EuclideanSpace ℝ (Fin n)
  /-- Best $\ell^1$ system residual observed so far. -/
  ansF : ℝ
  /-- Number of loop iterations executed. -/
  numT : ℕ
  /-- Number of consecutive non-improving iterations. -/
  numL : ℕ
  /-- Early-termination indicator when `numL > 10`. -/
  stopped : Bool

/-- Initial state `⟨none, x₀, 1000, 0, 0, false⟩` of HANN-2 starting at `x₀`. -/
def hann2InitState {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) : Hann2State n :=
  ⟨none, x₀, 1000, 0, 0, false⟩

/-- Unfolding identity for `hann2InitState`. -/
lemma hann2InitState_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    hann2InitState x₀ = ⟨none, x₀, 1000, 0, 0, false⟩ := rfl

@[simp, grind =] lemma ansX_hann2InitState {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    (hann2InitState x₀).ansX = none := rfl
@[simp, grind =] lemma xCurr_hann2InitState {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    (hann2InitState x₀).xCurr = x₀ := rfl
@[simp, grind =] lemma ansF_hann2InitState {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    (hann2InitState x₀).ansF = 1000 := rfl
@[simp, grind =] lemma numT_hann2InitState {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    (hann2InitState x₀).numT = 0 := rfl
@[simp, grind =] lemma numL_hann2InitState {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    (hann2InitState x₀).numL = 0 := rfl
@[simp, grind =] lemma stopped_hann2InitState {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    (hann2InitState x₀).stopped = false := rfl

/-- Single iteration step of HANN-2 given a target system `F` and a HANN-1 stage solver
`stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` mapping `(numT, xCurr)` to
its predicted terminal vector `x₁`. -/
noncomputable def hann2Step {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : Hann2State n) : Hann2State n :=
  if s.stopped then s
  else
    let x₁ := stage s.numT s.xCurr
    let res := systemResidual F x₁
    if res ≤ s.ansF then ⟨some x₁, x₁, res, s.numT + 1, 0, decide ((0 : ℕ) > 10)⟩
    else ⟨s.ansX, s.xCurr, s.ansF, s.numT + 1, s.numL + 1, decide (s.numL + 1 > 10)⟩

/-- Unfolding identity for `hann2Step`. -/
lemma hann2Step_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (s : Hann2State n) :
    hann2Step F stage s =
      if s.stopped then s
      else
        let x₁ := stage s.numT s.xCurr
        let res := systemResidual F x₁
        if res ≤ s.ansF then ⟨some x₁, x₁, res, s.numT + 1, 0, decide ((0 : ℕ) > 10)⟩
        else ⟨s.ansX, s.xCurr, s.ansF, s.numT + 1, s.numL + 1, decide (s.numL + 1 > 10)⟩ := rfl

/-- Once `s.stopped = true`, `hann2Step` acts as the identity. -/
@[simp, grind =]
theorem hann2Step_of_stopped {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {s : Hann2State n} (hs : s.stopped = true) : hann2Step F stage s = s := by
  simp [hann2Step_def, hs]

/-- Monotonicity of `ansF`: every step of HANN-2 satisfies `(hann2Step F stage s).ansF ≤ s.ansF`. -/
theorem hann2Step_ansF_le {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (s : Hann2State n) :
    (hann2Step F stage s).ansF ≤ s.ansF := by
  by_cases hstop : s.stopped
  · rw [hann2Step_of_stopped F stage hstop]
  · by_cases hle : systemResidual F (stage s.numT s.xCurr) ≤ s.ansF <;>
      simp [hann2Step_def, hstop, hle]

/-- Full execution of HANN-2 with maximal iteration index `N_m` (`while num_t ≤ N_m`, i.e., up to
`N_m + 1` steps starting from `num_t = 0`). -/
noncomputable def hann2Run {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (N_m : ℕ) : Hann2State n :=
  ((hann2Step F stage)^[N_m + 1]) (hann2InitState x₀)

/-- Unfolding identity for `hann2Run`. -/
lemma hann2Run_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (N_m : ℕ) :
    hann2Run F stage x₀ N_m = ((hann2Step F stage)^[N_m + 1]) (hann2InitState x₀) := rfl

private lemma hann2Step_iterate_numT_le {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : Hann2State n) (k : ℕ) : (((hann2Step F stage)^[k]) s).numT ≤ s.numT + k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : (hann2Step F stage s).numT ≤ s.numT + 1 := by
      by_cases hstop : s.stopped
      · rw [hann2Step_of_stopped F stage hstop]; omega
      · by_cases hle : systemResidual F (stage s.numT s.xCurr) ≤ s.ansF <;>
          simp [hann2Step_def, hstop, hle]
    exact (ih (hann2Step F stage s)).trans (by omega)

private lemma hann2Step_iterate_of_stopped {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {s : Hann2State n} (hs : s.stopped = true) (m : ℕ) : ((hann2Step F stage)^[m]) s = s := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hann2Step_of_stopped F stage hs]

private lemma hann2Step_iterate_ansF_le {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : Hann2State n) (m : ℕ) : (((hann2Step F stage)^[m]) s).ansF ≤ s.ansF := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (hann2Step F stage s)).trans (hann2Step_ansF_le F stage s)

/-- Total number of executed HANN-2 iterations never exceeds `N_m + 1`. -/
theorem hann2Run_numT_le {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (N_m : ℕ) : (hann2Run F stage x₀ N_m).numT ≤ N_m + 1 := by
  rw [hann2Run_def]; simpa using hann2Step_iterate_numT_le F stage (hann2InitState x₀) (N_m + 1)

/-- If HANN-2 enters the stopped state by step `k ≤ N_m`, then the final iteration count is
strictly below `N_m + 1` (in fact `≤ k`). -/
theorem hann2Run_stopped_numT_lt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {N_m k : ℕ} (hk : k ≤ N_m)
    (hstop : (((hann2Step F stage)^[k]) (hann2InitState x₀)).stopped = true) :
    (hann2Run F stage x₀ N_m).stopped = true ∧ (hann2Run F stage x₀ N_m).numT < N_m + 1 := by
  rw [hann2Run_def, show N_m + 1 = (N_m + 1 - k) + k by omega, Function.iterate_add_apply,
    hann2Step_iterate_of_stopped F stage hstop]
  have hle := hann2Step_iterate_numT_le F stage (hann2InitState x₀) k
  rw [numT_hann2InitState, zero_add] at hle
  exact ⟨hstop, by omega⟩

/-- If early-break condition `numL + 1 > 10` triggers at some unstopped iteration `k < N_m`, then
HANN-2 terminates early with `stopped = true` and `numT < N_m + 1`. -/
theorem hann2Run_numT_lt_of_early_break {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) {N_m k : ℕ} (hk : k < N_m)
    (hbreak :
      let s_k := ((hann2Step F stage)^[k]) (hann2InitState x₀)
      s_k.stopped = false ∧ s_k.ansF < systemResidual F (stage s_k.numT s_k.xCurr) ∧
      10 < s_k.numL + 1) :
    (hann2Run F stage x₀ N_m).stopped = true ∧ (hann2Run F stage x₀ N_m).numT < N_m + 1 := by
  obtain ⟨hs_k, hgt, hpatience⟩ := hbreak
  have hstop_succ : (((hann2Step F stage)^[k + 1]) (hann2InitState x₀)).stopped = true := by
    rw [Function.iterate_succ_apply', hann2Step_def, hs_k]; simp [not_le.mpr hgt, hpatience]
  exact hann2Run_stopped_numT_lt F stage x₀ (Nat.succ_le_of_lt hk) hstop_succ

private def Hann2Inv {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (s : Hann2State n) : Prop :=
  ∀ xOut, s.ansX = some xOut → s.ansF = systemResidual F xOut

private lemma hann2Step_iterate_preserves_inv {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {s : Hann2State n} (hs : Hann2Inv F s) (m : ℕ) :
    Hann2Inv F (((hann2Step F stage)^[m]) s) := by
  induction m generalizing s with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply]; refine ih ?_
    by_cases hstop : s.stopped
    · rwa [hann2Step_of_stopped F stage hstop]
    · by_cases hle : systemResidual F (stage s.numT s.xCurr) ≤ s.ansF
      · intro xOut hxOut
        simp only [hann2Step_def, hstop, hle, ↓reduceIte, Bool.false_eq_true, Option.some.injEq]
          at hxOut ⊢
        subst hxOut; rfl
      · intro xOut hxOut
        simp only [hann2Step_def, hstop, hle, ↓reduceIte, Bool.false_eq_true] at hxOut ⊢
        exact hs xOut hxOut

private lemma hann2Step_iterate_isSome_of_isSome {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {s : Hann2State n} (hs : s.ansX.isSome = true) (m : ℕ) :
    (((hann2Step F stage)^[m]) s).ansX.isSome = true := by
  induction m generalizing s with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply]; refine ih ?_
    by_cases hstop : s.stopped
    · rwa [hann2Step_of_stopped F stage hstop]
    · by_cases hle : systemResidual F (stage s.numT s.xCurr) ≤ s.ansF <;>
        simp [hann2Step_def, hstop, hle, hs]

/-- **HANN-2 Accuracy Dominance Theorem**: whenever the initial HANN-1 call achieves $\ell^1$
residual `systemResidual F (stage 0 x₀) ≤ 1000`, `hann2Run F stage x₀ N_m` produces an output
`ansX = some xOut` such that:
1. `(hann2Run F stage x₀ N_m).ansF = systemResidual F xOut` (exact residual tracking invariant),
2. `systemResidual F xOut ≤ systemResidual F (stage 0 x₀)` (HANN-2 residual never exceeds HANN-1's
   initial residual), and
3. if any executed unstopped iteration `k ≤ N_m` obtains residual strictly below
   `systemResidual F (stage 0 x₀)`, then `systemResidual F xOut < systemResidual F (stage 0 x₀)`. -/
theorem hann2Run_spec_of_first_stage_le {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (stage : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (N_m : ℕ)
    (hinit : systemResidual F (stage 0 x₀) ≤ 1000) :
    ∃ xOut : EuclideanSpace ℝ (Fin n),
      (hann2Run F stage x₀ N_m).ansX = some xOut ∧
      (hann2Run F stage x₀ N_m).ansF = systemResidual F xOut ∧
      systemResidual F xOut ≤ systemResidual F (stage 0 x₀) ∧
      ((∃ k : ℕ, k ≤ N_m ∧
        (let s_k := ((hann2Step F stage)^[k]) (hann2InitState x₀)
         s_k.stopped = false ∧
         systemResidual F (stage s_k.numT s_k.xCurr) < systemResidual F (stage 0 x₀))) →
        systemResidual F xOut < systemResidual F (stage 0 x₀)) := by
  let s₁ := hann2Step F stage (hann2InitState x₀)
  have hs₁_eq : s₁ =
      ⟨some (stage 0 x₀), stage 0 x₀, systemResidual F (stage 0 x₀), 1, 0, false⟩ := by
    simp [s₁, hann2Step_def, hann2InitState_def, hinit]
  have hs₁_inv : Hann2Inv F s₁ := by
    rw [hs₁_eq]; intro xOut hxOut; simp only [Option.some.injEq] at hxOut; subst hxOut; rfl
  have hs₁_some : s₁.ansX.isSome = true := by rw [hs₁_eq]; rfl
  have hrun_eq : hann2Run F stage x₀ N_m = ((hann2Step F stage)^[N_m]) s₁ := by
    rw [hann2Run_def, Function.iterate_succ_apply]
  have hrun_some : (hann2Run F stage x₀ N_m).ansX.isSome = true := by
    rw [hrun_eq]; exact hann2Step_iterate_isSome_of_isSome F stage hs₁_some N_m
  obtain ⟨xOut, hxOut⟩ := Option.isSome_iff_exists.mp hrun_some
  have hansF_eq : (hann2Run F stage x₀ N_m).ansF = systemResidual F xOut := by
    have hinv : Hann2Inv F (hann2Run F stage x₀ N_m) := by
      rw [hrun_eq]; exact hann2Step_iterate_preserves_inv F stage hs₁_inv N_m
    exact hinv xOut hxOut
  have hansF_le : (hann2Run F stage x₀ N_m).ansF ≤ systemResidual F (stage 0 x₀) := by
    rw [hrun_eq]
    calc (((hann2Step F stage)^[N_m]) s₁).ansF ≤ s₁.ansF :=
          hann2Step_iterate_ansF_le F stage s₁ N_m
      _ = systemResidual F (stage 0 x₀) := by rw [hs₁_eq]
  refine ⟨xOut, hxOut, hansF_eq, hansF_eq ▸ hansF_le, ?_⟩
  rintro ⟨k, hk, hs_k_stop, hstrict⟩
  let s_k := ((hann2Step F stage)^[k]) (hann2InitState x₀)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp at hstrict
  have hs_k_le : s_k.ansF ≤ systemResidual F (stage 0 x₀) := by
    dsimp [s_k]; rw [show k = (k - 1) + 1 by omega, Function.iterate_add_apply]
    calc (((hann2Step F stage)^[k - 1]) s₁).ansF ≤ s₁.ansF :=
          hann2Step_iterate_ansF_le F stage s₁ (k - 1)
      _ = systemResidual F (stage 0 x₀) := by rw [hs₁_eq]
  have hs_succ_lt : (hann2Step F stage s_k).ansF < systemResidual F (stage 0 x₀) := by
    rcases lt_or_ge s_k.ansF (systemResidual F (stage 0 x₀)) with hlt | hge
    · exact lt_of_le_of_lt (hann2Step_ansF_le F stage s_k) hlt
    · have hlt_sk : systemResidual F (stage s_k.numT s_k.xCurr) ≤ s_k.ansF :=
        (lt_of_lt_of_le hstrict hge).le
      simpa [s_k, hann2Step_def, hs_k_stop, hlt_sk] using hstrict
  have hrun_lt : (hann2Run F stage x₀ N_m).ansF < systemResidual F (stage 0 x₀) := by
    rw [hann2Run_def, show N_m + 1 = (N_m - k) + (k + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply']
    exact lt_of_le_of_lt (hann2Step_iterate_ansF_le F stage (hann2Step F stage s_k) (N_m - k))
      hs_succ_lt
  rwa [← hansF_eq]

end Hann2Algorithm

end Papers.arxiv_2509_26358
