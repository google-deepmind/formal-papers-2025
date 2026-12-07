module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuesong Zhou, Taehooie Kim, Mostafa Ameli,
   Henan Zhu, Yudai Honma, Ram M. Pendyala, "Flow-Through Tensors: A Unified Computational Graph
   Architecture for Multi-Layer Transportation Network Optimization", arXiv:2507.02961v2,
   https://arxiv.org/abs/2507.02961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neural Network Constrained Optimization and Backpropagation Adjoints

This module formalizes the neural network constrained optimization and adjoint backpropagation
equations `(B.1)`–`(B.4c)` from Appendix B ("Backpropagation and the Method of Adjoints in
Flow-Through-Tensor Networks") of Xuesong Zhou, Taehooie Kim, Mostafa Ameli, Henan Zhu, Yudai
Honma, and Ram M. Pendyala, *"Flow-Through Tensors: A Unified Computational Graph Architecture
for Multi-Layer Transportation Network Optimization"* (`arXiv:2507.02961`), under standard Lean
axioms.

## Main declarations

* `nnForwardAt`, `nnForward`, `IsNNForwardTrace`, `isNNForwardTrace_iff_eq_nnForwardAt`:
  forward propagation across `ℓ` parameterized layers on real Hilbert spaces `E : Fin (ℓ + 1) →
  Type*` and `P : Fin ℓ → Type*`, characterizing the layer recursion constraints
  `z^{(0)} = x`, `z^{(i)} = f_i(z^{(i-1)}, ϑ_i)`.
* `nnEmpiricalLoss`, `nnConstrainedLoss`, `nnConstrained_image_eq_nnEmpirical_image`,
  `isMin_nnEmpiricalLoss_iff_isMinOn_nnConstrained`: equivalence between unconstrained empirical
  risk minimization `(B.1)` and the constrained activation-parameter formulation `(B.2a)`–`(B.2b)`.
* `nnLagrangian`, `hasGradientAt_nnLagrangian_activation`, `hasGradientAt_nnLagrangian_output`,
  `hasGradientAt_nnLagrangian_param`: the neural network Lagrangian `(B.3)` and its exact Hilbert-
  space gradients `(B.4a)` with respect to hidden activations `z^{(i)}`, `(B.4b)` with respect to
  the output activation `z^{(ℓ)}`, and `(B.4c)` with respect to layer parameters `ϑ_i`.
* `nnAdjointBackward`, `nnAdjointBackward_stationarity_iff`, `hasFDerivAt_nnForwardAt`,
  `hasGradientAt_nnSampleLoss`, `hasGradientAt_nnEmpiricalLoss`: backward adjoint recursion
  solving `(B.4a)`–`(B.4b)` = `0`, linearized forward-backward adjoint duality, and the end-to-end
  backpropagation gradient theorem for single-sample and empirical risk objectives.
* `twoLayerMap1`, `twoLayerMap2`, `twoLayerLoss`, `twoLayer_backprop_witness`:
  concrete non-vacuous 2-layer Euclidean neural network witness with nonlinear activation
  `u ↦ z + (w * z)^2 / 2`, quadratic MSE loss, and exact composite gradient matching `(B.4c)`.

## Source correspondence

* Appendix B (`(B.1)`–`(B.2b)`, lines 1240–1251 of `main.tex`):
  `nnForwardAt`, `nnForward`, `IsNNForwardTrace`, `nnEmpiricalLoss`, `nnConstrainedLoss`,
  `nnConstrained_image_eq_nnEmpirical_image`, `isMin_nnEmpiricalLoss_iff_isMinOn_nnConstrained`.
* Appendix B (`(B.3)`, line 1255): `nnLagrangian`, `nnBatchLagrangian`.
* Appendix B (`(B.4a)`–`(B.4c)`, lines 1261–1265):
  `hasGradientAt_nnLagrangian_activation`, `hasGradientAt_nnLagrangian_output`,
  `hasGradientAt_nnLagrangian_param`, `nnAdjointBackward`, `nnAdjointBackward_stationarity_iff`,
  `hasGradientAt_nnSampleLoss`, `hasGradientAt_nnEmpiricalLoss`, `twoLayer_backprop_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2507_02961

open scoped InnerProductSpace

/-! ### 1. Multi-Layer Forward Propagation and Constrained Reformulation `(B.1)`–`(B.2b)` -/

section ConstrainedNN

variable {ℓ : ℕ} {E : Fin (ℓ + 1) → Type*} {P : Fin ℓ → Type*} {Y : Type*}

/-- Forward pass generating all layer activations `z^{(0)}, z^{(1)}, ..., z^{(ℓ)}` from input
`x : E 0` and layer parameters `ϑ : ∀ i : Fin ℓ, P i`. -/
def nnForwardAt (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (ϑ : ∀ i : Fin ℓ, P i) (x : E 0) (j : Fin (ℓ + 1)) : E j :=
  Fin.induction (motive := fun k : Fin (ℓ + 1) ↦ E k) x (fun i acc ↦ f i acc (ϑ i)) j

/-- Definitional unfolding of `nnForwardAt`. -/
theorem nnForwardAt_def (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (ϑ : ∀ i : Fin ℓ, P i) (x : E 0) (j : Fin (ℓ + 1)) :
    nnForwardAt f ϑ x j =
      Fin.induction (motive := fun k : Fin (ℓ + 1) ↦ E k) x (fun i acc ↦ f i acc (ϑ i)) j :=
  rfl

/-- Initial input activation `z^{(0)} = x` of `nnForwardAt`. -/
@[simp, grind =]
theorem nnForwardAt_zero (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (ϑ : ∀ i : Fin ℓ, P i) (x : E 0) :
    nnForwardAt f ϑ x 0 = x := by
  simp [nnForwardAt]

/-- Layer transition `z^{(i+1)} = f_{i+1}(z^{(i)}, ϑ_{i+1})` of `nnForwardAt`. -/
@[simp, grind =]
theorem nnForwardAt_succ (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (ϑ : ∀ i : Fin ℓ, P i) (x : E 0) (i : Fin ℓ) :
    nnForwardAt f ϑ x i.succ = f i (nnForwardAt f ϑ x i.castSucc) (ϑ i) := by
  simp [nnForwardAt]

/-- Composite network output `ψ(x; ϑ) = (f_ℓ ∘ ... ∘ f_1)(x)` at the final layer `Fin.last ℓ`. -/
def nnForward (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (ϑ : ∀ i : Fin ℓ, P i) (x : E 0) : E (Fin.last ℓ) :=
  nnForwardAt f ϑ x (Fin.last ℓ)

/-- Definitional unfolding of `nnForward`. -/
theorem nnForward_def (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (ϑ : ∀ i : Fin ℓ, P i) (x : E 0) :
    nnForward f ϑ x = nnForwardAt f ϑ x (Fin.last ℓ) :=
  rfl

/-- Feasibility predicate `(B.2b)` asserting that activation trajectory `z` satisfies
`z^{(0)} = x` and `z^{(i)} = f_i(z^{(i-1)}, ϑ_i)` for every layer `i`. -/
def IsNNForwardTrace (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : E 0) (ϑ : ∀ i : Fin ℓ, P i) (z : ∀ j : Fin (ℓ + 1), E j) : Prop :=
  z 0 = x ∧ ∀ i : Fin ℓ, z i.succ = f i (z i.castSucc) (ϑ i)

/-- Definitional unfolding of `IsNNForwardTrace`. -/
theorem isNNForwardTrace_def (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : E 0) (ϑ : ∀ i : Fin ℓ, P i) (z : ∀ j : Fin (ℓ + 1), E j) :
    IsNNForwardTrace f x ϑ z ↔ z 0 = x ∧ ∀ i : Fin ℓ, z i.succ = f i (z i.castSucc) (ϑ i) :=
  Iff.rfl

/-- The forward pass `nnForwardAt f ϑ x` satisfies `IsNNForwardTrace`. -/
theorem isNNForwardTrace_nnForwardAt (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : E 0) (ϑ : ∀ i : Fin ℓ, P i) :
    IsNNForwardTrace f x ϑ (nnForwardAt f ϑ x) :=
  ⟨nnForwardAt_zero f ϑ x, fun i ↦ nnForwardAt_succ f ϑ x i⟩

/-- Characterization of `IsNNForwardTrace`: a trajectory `z` satisfies `(B.2b)` iff it equals the
unique forward trajectory `nnForwardAt f ϑ x`. -/
@[simp, grind =]
theorem isNNForwardTrace_iff_eq_nnForwardAt (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : E 0) (ϑ : ∀ i : Fin ℓ, P i) (z : ∀ j : Fin (ℓ + 1), E j) :
    IsNNForwardTrace f x ϑ z ↔ z = nnForwardAt f ϑ x := by
  constructor
  · rintro ⟨hz0, hz_succ⟩
    ext j
    refine Fin.induction (motive := fun k : Fin (ℓ + 1) ↦ z k = nnForwardAt f ϑ x k) ?_ ?_ j
    · simpa using hz0
    · intro i hi
      rw [hz_succ i, nnForwardAt_succ, hi]
  · rintro rfl
    exact isNNForwardTrace_nnForwardAt f x ϑ

/-- Unconstrained empirical risk objective `(1 / n) ∑ k, loss(ψ(x_k; ϑ), y_k)` in `(B.1)`. -/
noncomputable def nnEmpiricalLoss {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ) (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : ι → E 0) (y : ι → Y) (ϑ : ∀ i : Fin ℓ, P i) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, loss (nnForward f ϑ (x k)) (y k)

/-- Definitional unfolding of `nnEmpiricalLoss`. -/
theorem nnEmpiricalLoss_def {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ) (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : ι → E 0) (y : ι → Y) (ϑ : ∀ i : Fin ℓ, P i) :
    nnEmpiricalLoss loss f x y ϑ =
      (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, loss (nnForward f ϑ (x k)) (y k) :=
  rfl

/-- Constrained activation-level empirical objective `(1 / n) ∑ k, loss(z_k^{(ℓ)}, y_k)` in
`(B.2a)`. -/
noncomputable def nnConstrainedLoss {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ) (y : ι → Y)
    (z : ι → ∀ j : Fin (ℓ + 1), E j) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, loss (z k (Fin.last ℓ)) (y k)

/-- Definitional unfolding of `nnConstrainedLoss`. -/
theorem nnConstrainedLoss_def {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ) (y : ι → Y)
    (z : ι → ∀ j : Fin (ℓ + 1), E j) :
    nnConstrainedLoss loss y z =
      (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, loss (z k (Fin.last ℓ)) (y k) :=
  rfl

/-- On any feasible forward trajectories `(z_k)_{k ∈ ι}`, the constrained objective `(B.2a)`
equals the unconstrained empirical risk `(B.1)`. -/
theorem nnEmpiricalLoss_eq_nnConstrainedLoss {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ) (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : ι → E 0) (y : ι → Y) (ϑ : ∀ i : Fin ℓ, P i)
    {z : ι → ∀ j : Fin (ℓ + 1), E j} (hz : ∀ k : ι, IsNNForwardTrace f (x k) ϑ (z k)) :
    nnConstrainedLoss loss y z = nnEmpiricalLoss loss f x y ϑ := by
  have hz_eq : ∀ k : ι, z k = nnForwardAt f ϑ (x k) := fun k ↦
    (isNNForwardTrace_iff_eq_nnForwardAt f (x k) ϑ (z k)).mp (hz k)
  simp only [nnConstrainedLoss_def, nnEmpiricalLoss_def, nnForward_def]
  congr 2
  ext k
  rw [hz_eq k]

/-- Exact value-set equality between the unconstrained formulation `(B.1)` and the constrained
formulation `(B.2a)`–`(B.2b)`. -/
theorem nnConstrained_image_eq_nnEmpirical_image {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ) (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : ι → E 0) (y : ι → Y) :
    (fun p : (∀ i : Fin ℓ, P i) × (ι → ∀ j : Fin (ℓ + 1), E j) ↦ nnConstrainedLoss loss y p.2) ''
        {p | ∀ k : ι, IsNNForwardTrace f (x k) p.1 (p.2 k)} =
      (nnEmpiricalLoss loss f x y) '' Set.univ := by
  ext r
  constructor
  · rintro ⟨⟨ϑ, z⟩, hz, rfl⟩
    exact ⟨ϑ, Set.mem_univ _, (nnEmpiricalLoss_eq_nnConstrainedLoss loss f x y ϑ hz).symm⟩
  · rintro ⟨ϑ, _, rfl⟩
    refine ⟨(ϑ, fun k ↦ nnForwardAt f ϑ (x k)), fun k ↦ isNNForwardTrace_nnForwardAt f (x k) ϑ,
      ?_⟩
    exact nnEmpiricalLoss_eq_nnConstrainedLoss loss f x y ϑ
      (fun k ↦ isNNForwardTrace_nnForwardAt f (x k) ϑ)

/-- Global minimizer equivalence between the unconstrained empirical risk minimization `(B.1)`
and the constrained activation-parameter program `(B.2a)`–`(B.2b)`. -/
theorem isMin_nnEmpiricalLoss_iff_isMinOn_nnConstrained {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ) (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : ι → E 0) (y : ι → Y) (ϑ : ∀ i : Fin ℓ, P i) :
    IsMinOn (nnEmpiricalLoss loss f x y) Set.univ ϑ ↔
      IsMinOn
        (fun p : (∀ i : Fin ℓ, P i) × (ι → ∀ j : Fin (ℓ + 1), E j) ↦
          nnConstrainedLoss loss y p.2)
        {p | ∀ k : ι, IsNNForwardTrace f (x k) p.1 (p.2 k)}
        (ϑ, fun k ↦ nnForwardAt f ϑ (x k)) := by
  constructor
  · intro hmin ⟨ϑ', z'⟩ hz'
    change nnConstrainedLoss loss y (fun k ↦ nnForwardAt f ϑ (x k)) ≤
      nnConstrainedLoss loss y z'
    rw [nnEmpiricalLoss_eq_nnConstrainedLoss loss f x y ϑ' hz',
      nnEmpiricalLoss_eq_nnConstrainedLoss loss f x y ϑ
        (fun k ↦ isNNForwardTrace_nnForwardAt f (x k) ϑ)]
    exact hmin (Set.mem_univ ϑ')
  · intro hmin ϑ' _
    have hle := @hmin (ϑ', fun k ↦ nnForwardAt f ϑ' (x k))
      (fun k ↦ isNNForwardTrace_nnForwardAt f (x k) ϑ')
    change nnConstrainedLoss loss y (fun k ↦ nnForwardAt f ϑ (x k)) ≤
      nnConstrainedLoss loss y (fun k ↦ nnForwardAt f ϑ' (x k)) at hle
    rwa [nnEmpiricalLoss_eq_nnConstrainedLoss loss f x y ϑ
        (fun k ↦ isNNForwardTrace_nnForwardAt f (x k) ϑ),
      nnEmpiricalLoss_eq_nnConstrainedLoss loss f x y ϑ'
        (fun k ↦ isNNForwardTrace_nnForwardAt f (x k) ϑ')] at hle

end ConstrainedNN

/-! ### 2. Neural Network Lagrangian `(B.3)` and Exact Partial Gradients `(B.4a)`–`(B.4c)` -/

section LagrangianDef

variable {ℓ : ℕ} {E : Fin (ℓ + 1) → Type*} {P : Fin ℓ → Type*} {Y : Type*}
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]

/-- Neural network constrained-optimization Lagrangian `(B.3)`:
`L(z, ϑ, p) = loss(z^{(ℓ)}, y) - ∑ i, ⟪p_i, z^{(i)} - f_i(z^{(i-1)}, ϑ_i)⟫_ℝ`. -/
noncomputable def nnLagrangian (loss : E (Fin.last ℓ) → Y → ℝ)
    (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (y : Y) (z : ∀ j : Fin (ℓ + 1), E j) (ϑ : ∀ i : Fin ℓ, P i)
    (p : ∀ i : Fin ℓ, E i.succ) : ℝ :=
  loss (z (Fin.last ℓ)) y - ∑ i : Fin ℓ, ⟪p i, z i.succ - f i (z i.castSucc) (ϑ i)⟫_ℝ

/-- Definitional unfolding of `nnLagrangian`. -/
theorem nnLagrangian_def (loss : E (Fin.last ℓ) → Y → ℝ)
    (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (y : Y) (z : ∀ j : Fin (ℓ + 1), E j) (ϑ : ∀ i : Fin ℓ, P i)
    (p : ∀ i : Fin ℓ, E i.succ) :
    nnLagrangian loss f y z ϑ p =
      loss (z (Fin.last ℓ)) y - ∑ i : Fin ℓ, ⟪p i, z i.succ - f i (z i.castSucc) (ϑ i)⟫_ℝ :=
  rfl

/-- Batch-averaged neural network Lagrangian `(1 / n) ∑ k, L_k(z_k, ϑ, p_k)` matching the empirical
objective `(B.2a)`–`(B.2b)`. -/
noncomputable def nnBatchLagrangian {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ)
    (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (y : ι → Y) (z : ι → ∀ j : Fin (ℓ + 1), E j) (ϑ : ∀ i : Fin ℓ, P i)
    (p : ι → ∀ i : Fin ℓ, E i.succ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, nnLagrangian loss f (y k) (z k) ϑ (p k)

/-- Definitional unfolding of `nnBatchLagrangian`. -/
theorem nnBatchLagrangian_def {ι : Type*} [Fintype ι]
    (loss : E (Fin.last ℓ) → Y → ℝ)
    (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (y : ι → Y) (z : ι → ∀ j : Fin (ℓ + 1), E j) (ϑ : ∀ i : Fin ℓ, P i)
    (p : ι → ∀ i : Fin ℓ, E i.succ) :
    nnBatchLagrangian loss f y z ϑ p =
      (1 / (Fintype.card ι : ℝ)) * ∑ k : ι, nnLagrangian loss f (y k) (z k) ϑ (p k) :=
  rfl

/-- On feasible trajectories `(B.2b)`, all multiplier penalty terms vanish and `nnLagrangian`
reduces to `loss (z (Fin.last ℓ)) y`. -/
theorem nnLagrangian_of_isNNForwardTrace (loss : E (Fin.last ℓ) → Y → ℝ)
    (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : E 0) (y : Y) {z : ∀ j : Fin (ℓ + 1), E j} {ϑ : ∀ i : Fin ℓ, P i}
    (hz : IsNNForwardTrace f x ϑ z) (p : ∀ i : Fin ℓ, E i.succ) :
    nnLagrangian loss f y z ϑ p = loss (z (Fin.last ℓ)) y := by
  have hzero : ∀ i : Fin ℓ, z i.succ - f i (z i.castSucc) (ϑ i) = 0 := fun i ↦
    sub_eq_zero.mpr (hz.2 i)
  simp [nnLagrangian_def, hzero]

end LagrangianDef

section LagrangianGradients

variable {Y : Type*}

private lemma hasGradientAt_inner_adjoint {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {g : E₁ → E₂} {Dg : E₁ →L[ℝ] E₂} {x : E₁} (hg : HasFDerivAt g Dg x) (p : E₂) :
    HasGradientAt (fun u : E₁ ↦ ⟪p, g u⟫_ℝ) (ContinuousLinearMap.adjoint Dg p) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : (InnerProductSpace.toDual ℝ E₁) (ContinuousLinearMap.adjoint Dg p) =
      ((InnerProductSpace.toDual ℝ E₂) p).comp Dg := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hid]
  exact ((InnerProductSpace.toDual ℝ E₂ p).hasFDerivAt).comp x hg

/-- Exact hidden-layer activation gradient `(B.4a)` for `ℓ = m + 1` layers and `j : Fin m`
(`1 ≤ i < ℓ` in 1-based indexing):
`∇_{z^{(i)}} L = -p_i + (∇_{z^{(i)}} f_{i+1}(z^{(i)}, ϑ_{i+1}))† p_{i+1}`. -/
theorem hasGradientAt_nnLagrangian_activation {m : ℕ} {E : Fin (m + 2) → Type*}
    {P : Fin (m + 1) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    (loss : E (Fin.last (m + 1)) → Y → ℝ)
    (f : ∀ i : Fin (m + 1), E i.castSucc → P i → E i.succ)
    (y : Y) (z : ∀ k : Fin (m + 2), E k) (ϑ : ∀ i : Fin (m + 1), P i)
    (p : ∀ i : Fin (m + 1), E i.succ) (j : Fin m)
    {DzNext : E j.succ.castSucc →L[ℝ] E j.succ.succ}
    (hf : HasFDerivAt (fun u : E j.succ.castSucc ↦ f j.succ u (ϑ j.succ)) DzNext
      (z j.succ.castSucc)) :
    HasGradientAt
      (fun u : E j.castSucc.succ ↦ nnLagrangian loss f y (Function.update z j.castSucc.succ u) ϑ p)
      (-p j.castSucc + @id (E j.castSucc.succ) (ContinuousLinearMap.adjoint DzNext (p j.succ)))
      (z j.castSucc.succ) := by
  have hlast_ne : Fin.last (m + 1) ≠ j.castSucc.succ := by
    intro heq
    have hval := congr_arg Fin.val heq
    simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at hval
    omega
  have hterm_val : ∀ (r : Fin (m + 1)) (u : E j.castSucc.succ),
      ⟪p r, Function.update z j.castSucc.succ u r.succ -
        f r (Function.update z j.castSucc.succ u r.castSucc) (ϑ r)⟫_ℝ =
        if r = j.castSucc then
          ⟪p j.castSucc, u - f j.castSucc (z j.castSucc.castSucc) (ϑ j.castSucc)⟫_ℝ
        else if r = j.succ then
          ⟪p j.succ, z j.succ.succ - f j.succ (@id (E j.succ.castSucc) u) (ϑ j.succ)⟫_ℝ
        else
          ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ := by
    intro r u
    by_cases hr1 : r = j.castSucc
    · subst hr1
      have hne_cs : j.castSucc.castSucc ≠ j.castSucc.succ := by
        intro h
        have hv := congr_arg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega
      rw [Function.update_self, Function.update_of_ne hne_cs]
      simp
    · have hne_succ : r.succ ≠ j.castSucc.succ := fun h ↦ hr1 (Fin.succ_injective _ h)
      by_cases hr2 : r = j.succ
      · subst hr2
        have hu : Function.update z j.castSucc.succ u j.succ.castSucc =
            @id (E j.succ.castSucc) u :=
          Function.update_self j.castSucc.succ u z
        rw [Function.update_of_ne hne_succ, hu]
        simp [hr1]
      · have hne_cs : r.castSucc ≠ j.castSucc.succ := by
          intro h
          apply hr2
          ext
          have hv := congr_arg Fin.val h
          simpa [Fin.val_castSucc, Fin.val_succ] using hv
        rw [Function.update_of_ne hne_succ, Function.update_of_ne hne_cs]
        simp [hr1, hr2]
  have hfun_eq : (fun u : E j.castSucc.succ ↦
      nnLagrangian loss f y (Function.update z j.castSucc.succ u) ϑ p) =
      fun u ↦
        (loss (z (Fin.last (m + 1))) y -
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ j.castSucc ∧ r ≠ j.succ),
            ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ) -
          ⟪p j.castSucc, u - f j.castSucc (z j.castSucc.castSucc) (ϑ j.castSucc)⟫_ℝ -
          ⟪p j.succ, z j.succ.succ - f j.succ (@id (E j.succ.castSucc) u) (ϑ j.succ)⟫_ℝ := by
    ext u
    have hne_ij : j.castSucc ≠ j.succ := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    have hsum_split :
        (∑ r : Fin (m + 1), ⟪p r, Function.update z j.castSucc.succ u r.succ -
          f r (Function.update z j.castSucc.succ u r.castSucc) (ϑ r)⟫_ℝ) =
        ⟪p j.castSucc, u - f j.castSucc (z j.castSucc.castSucc) (ϑ j.castSucc)⟫_ℝ +
          ⟪p j.succ, z j.succ.succ - f j.succ (@id (E j.succ.castSucc) u) (ϑ j.succ)⟫_ℝ +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ j.castSucc ∧ r ≠ j.succ),
            ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ := by
      have huniv : Finset.univ = insert j.castSucc (insert j.succ
          (Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ j.castSucc ∧ r ≠ j.succ))) := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        tauto
      have hsum1 :
          (∑ r : Fin (m + 1), ⟪p r, Function.update z j.castSucc.succ u r.succ -
            f r (Function.update z j.castSucc.succ u r.castSucc) (ϑ r)⟫_ℝ) =
          ⟪p j.castSucc, Function.update z j.castSucc.succ u j.castSucc.succ -
            f j.castSucc (Function.update z j.castSucc.succ u j.castSucc.castSucc)
              (ϑ j.castSucc)⟫_ℝ +
          (⟪p j.succ, Function.update z j.castSucc.succ u j.succ.succ -
            f j.succ (Function.update z j.castSucc.succ u j.succ.castSucc) (ϑ j.succ)⟫_ℝ +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ j.castSucc ∧ r ≠ j.succ),
            ⟪p r, Function.update z j.castSucc.succ u r.succ -
              f r (Function.update z j.castSucc.succ u r.castSucc) (ϑ r)⟫_ℝ) := by
        conv_lhs => rw [huniv, Finset.sum_insert (by simp [hne_ij]), Finset.sum_insert (by simp)]
      rw [hsum1, hterm_val j.castSucc u, hterm_val j.succ u]
      have hrest :
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ j.castSucc ∧ r ≠ j.succ),
            ⟪p r, Function.update z j.castSucc.succ u r.succ -
              f r (Function.update z j.castSucc.succ u r.castSucc) (ϑ r)⟫_ℝ =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ j.castSucc ∧ r ≠ j.succ),
            ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [hterm_val r u]
        simp [hr.1, hr.2]
      rw [hrest]
      simp [hne_ij.symm, add_assoc]
    rw [nnLagrangian_def, Function.update_of_ne hlast_ne, hsum_split]
    ring
  rw [hfun_eq]
  have h1 : HasGradientAt (fun _ : E j.castSucc.succ ↦
      loss (z (Fin.last (m + 1))) y -
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ j.castSucc ∧ r ≠ j.succ),
          ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ) 0 (z j.castSucc.succ) := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_const _ _
  have h2 : HasGradientAt (fun u : E j.castSucc.succ ↦
      ⟪p j.castSucc, u - f j.castSucc (z j.castSucc.castSucc) (ϑ j.castSucc)⟫_ℝ)
      (p j.castSucc) (z j.castSucc.succ) := by
    have heq : (fun u : E j.castSucc.succ ↦
        ⟪p j.castSucc, u - f j.castSucc (z j.castSucc.castSucc) (ϑ j.castSucc)⟫_ℝ) =
        fun u ↦ ⟪p j.castSucc, u⟫_ℝ -
          ⟪p j.castSucc, f j.castSucc (z j.castSucc.castSucc) (ϑ j.castSucc)⟫_ℝ := by
      ext u
      exact inner_sub_right _ _ _
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    exact ((InnerProductSpace.toDual ℝ (E j.castSucc.succ) (p j.castSucc)).hasFDerivAt).sub_const _
  have h3 : HasGradientAt (fun u : E j.castSucc.succ ↦
      ⟪p j.succ, z j.succ.succ - f j.succ (@id (E j.succ.castSucc) u) (ϑ j.succ)⟫_ℝ)
      (-@id (E j.castSucc.succ) (ContinuousLinearMap.adjoint DzNext (p j.succ)))
      (z j.castSucc.succ) := by
    have heq : (fun u : E j.castSucc.succ ↦
        ⟪p j.succ, z j.succ.succ - f j.succ (@id (E j.succ.castSucc) u) (ϑ j.succ)⟫_ℝ) =
        fun u ↦ ⟪p j.succ, z j.succ.succ⟫_ℝ -
          ⟪p j.succ, f j.succ (@id (E j.succ.castSucc) u) (ϑ j.succ)⟫_ℝ := by
      ext u
      exact inner_sub_right _ _ _
    rw [heq, hasGradientAt_iff_hasFDerivAt, map_neg]
    have hgrad_f : HasFDerivAt
        (fun u : E j.castSucc.succ ↦
          ⟪p j.succ, f j.succ (@id (E j.succ.castSucc) u) (ϑ j.succ)⟫_ℝ)
        (InnerProductSpace.toDual ℝ (E j.castSucc.succ)
          (@id (E j.castSucc.succ) (ContinuousLinearMap.adjoint DzNext (p j.succ))))
        (z j.castSucc.succ) := by
      have hf' := hasGradientAt_inner_adjoint hf (p j.succ)
      exact hf'.hasFDerivAt
    exact ((hasFDerivAt_const _ (z j.castSucc.succ)).sub hgrad_f).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have htot := (h1.hasFDerivAt.sub h2.hasFDerivAt).sub h3.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_zero_left, inner_add_left,
    inner_neg_left]
  ring

/-- Exact final-layer activation gradient `(B.4b)` for `ℓ = m + 1` layers:
`∇_{z^{(ℓ)}} L = -p_ℓ + ∇_{z^{(ℓ)}} loss(z^{(ℓ)}, y)`. -/
theorem hasGradientAt_nnLagrangian_output {m : ℕ} {E : Fin (m + 2) → Type*}
    {P : Fin (m + 1) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    (loss : E (Fin.last (m + 1)) → Y → ℝ)
    (f : ∀ i : Fin (m + 1), E i.castSucc → P i → E i.succ)
    (y : Y) (z : ∀ k : Fin (m + 2), E k) (ϑ : ∀ i : Fin (m + 1), P i)
    (p : ∀ i : Fin (m + 1), E i.succ)
    {gLoss : E (Fin.last (m + 1))}
    (hLoss : HasGradientAt (fun u : E (Fin.last (m + 1)) ↦ loss u y) gLoss
      (z (Fin.last (m + 1)))) :
    HasGradientAt
      (fun u : E (Fin.last (m + 1)) ↦ nnLagrangian loss f y (Function.update z (Fin.last (m + 1)) u)
        ϑ p)
      (-@id (E (Fin.last (m + 1))) (p (Fin.last m)) + gLoss) (z (Fin.last (m + 1))) := by
  have hfun_eq : (fun u : E (Fin.last (m + 1)) ↦
      nnLagrangian loss f y (Function.update z (Fin.last (m + 1)) u) ϑ p) =
      fun u ↦ loss u y -
        (⟪@id (E (Fin.last (m + 1))) (p (Fin.last m)),
          u - @id (E (Fin.last (m + 1)))
            (f (Fin.last m) (z (Fin.last m).castSucc) (ϑ (Fin.last m)))⟫_ℝ +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ Fin.last m),
            ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ) := by
    ext u
    have hcs_ne : ∀ r : Fin (m + 1), r.castSucc ≠ Fin.last (m + 1) := fun r h ↦ by
      have hv := congr_arg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      omega
    have huniv : Finset.univ = insert (Fin.last m)
        (Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ Fin.last m)) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    have hsum_split :
        (∑ r : Fin (m + 1),
          ⟪p r, Function.update z (Fin.last (m + 1)) u r.succ -
            f r (Function.update z (Fin.last (m + 1)) u r.castSucc) (ϑ r)⟫_ℝ) =
        ⟪p (Fin.last m), Function.update z (Fin.last (m + 1)) u (Fin.last m).succ -
          f (Fin.last m) (Function.update z (Fin.last (m + 1)) u (Fin.last m).castSucc)
            (ϑ (Fin.last m))⟫_ℝ +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ Fin.last m),
            ⟪p r, Function.update z (Fin.last (m + 1)) u r.succ -
              f r (Function.update z (Fin.last (m + 1)) u r.castSucc) (ϑ r)⟫_ℝ := by
      conv_lhs => rw [huniv, Finset.sum_insert (by simp)]
    rw [nnLagrangian_def, Function.update_self, hsum_split]
    have hterm_last :
        ⟪p (Fin.last m), Function.update z (Fin.last (m + 1)) u (Fin.last m).succ -
          f (Fin.last m) (Function.update z (Fin.last (m + 1)) u (Fin.last m).castSucc)
            (ϑ (Fin.last m))⟫_ℝ =
        ⟪@id (E (Fin.last (m + 1))) (p (Fin.last m)),
          u - @id (E (Fin.last (m + 1)))
            (f (Fin.last m) (z (Fin.last m).castSucc) (ϑ (Fin.last m)))⟫_ℝ := by
      rw [Function.update_of_ne (hcs_ne (Fin.last m))]
      have hu : Function.update z (Fin.last (m + 1)) u (Fin.last m).succ =
          @id (E (Fin.last m).succ) u :=
        Function.update_self (Fin.last (m + 1)) u z
      rw [hu]
      rfl
    rw [hterm_last]
    congr 2
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hsucc_ne : r.succ ≠ Fin.last (m + 1) := fun h ↦ by
      apply hr
      ext
      have hv := congr_arg Fin.val h
      simpa [Fin.val_succ, Fin.val_last] using hv
    rw [Function.update_of_ne hsucc_ne, Function.update_of_ne (hcs_ne r)]
  rw [hfun_eq]
  have hsub : HasGradientAt (fun u : E (Fin.last (m + 1)) ↦
      ⟪@id (E (Fin.last (m + 1))) (p (Fin.last m)),
        u - @id (E (Fin.last (m + 1)))
          (f (Fin.last m) (z (Fin.last m).castSucc) (ϑ (Fin.last m)))⟫_ℝ +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ Fin.last m),
          ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ)
      (@id (E (Fin.last (m + 1))) (p (Fin.last m))) (z (Fin.last (m + 1))) := by
    have heq : (fun u : E (Fin.last (m + 1)) ↦
        ⟪@id (E (Fin.last (m + 1))) (p (Fin.last m)),
          u - @id (E (Fin.last (m + 1)))
            (f (Fin.last m) (z (Fin.last m).castSucc) (ϑ (Fin.last m)))⟫_ℝ +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ Fin.last m),
            ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ) =
        fun u ↦ ⟪@id (E (Fin.last (m + 1))) (p (Fin.last m)), u⟫_ℝ +
          (-⟪@id (E (Fin.last (m + 1))) (p (Fin.last m)),
              @id (E (Fin.last (m + 1)))
                (f (Fin.last m) (z (Fin.last m).castSucc) (ϑ (Fin.last m)))⟫_ℝ +
            ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ Fin.last m),
              ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ) := by
      ext u
      rw [inner_sub_right]
      ring
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    exact ((InnerProductSpace.toDual ℝ (E (Fin.last (m + 1)))
      (@id (E (Fin.last (m + 1))) (p (Fin.last m)))).hasFDerivAt).add_const _
  rw [hasGradientAt_iff_hasFDerivAt]
  have htot := hLoss.hasFDerivAt.sub hsub.hasFDerivAt
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_add_left, inner_neg_left]
  ring

/-- Exact parameter gradient `(B.4c)` for any layer `i : Fin ℓ`:
`∇_{ϑ_i} L = (∇_{ϑ_i} f_i(z^{(i-1)}, ϑ_i))† p_i`. -/
theorem hasGradientAt_nnLagrangian_param {ℓ : ℕ} {E : Fin (ℓ + 1) → Type*} {P : Fin ℓ → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, InnerProductSpace ℝ (P i)]
    [∀ i, CompleteSpace (P i)]
    (loss : E (Fin.last ℓ) → Y → ℝ)
    (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (y : Y) (z : ∀ j : Fin (ℓ + 1), E j) (ϑ : ∀ i : Fin ℓ, P i)
    (p : ∀ i : Fin ℓ, E i.succ) (i : Fin ℓ)
    {Dϑ : P i →L[ℝ] E i.succ}
    (hf : HasFDerivAt (fun u : P i ↦ f i (z i.castSucc) u) Dϑ (ϑ i)) :
    HasGradientAt
      (fun u : P i ↦ nnLagrangian loss f y z (Function.update ϑ i u) p)
      (ContinuousLinearMap.adjoint Dϑ (p i)) (ϑ i) := by
  have hfun_eq : (fun u : P i ↦ nnLagrangian loss f y z (Function.update ϑ i u) p) =
      fun u ↦
        (loss (z (Fin.last ℓ)) y -
          ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ r ≠ i),
            ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ -
          ⟪p i, z i.succ⟫_ℝ) +
        ⟪p i, f i (z i.castSucc) u⟫_ℝ := by
    ext u
    have huniv : Finset.univ = insert i (Finset.univ.filter (fun r : Fin ℓ ↦ r ≠ i)) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      tauto
    have hsum_split :
        (∑ r : Fin ℓ, ⟪p r, z r.succ - f r (z r.castSucc) (Function.update ϑ i u r)⟫_ℝ) =
        ⟪p i, z i.succ - f i (z i.castSucc) (Function.update ϑ i u i)⟫_ℝ +
          ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ r ≠ i),
            ⟪p r, z r.succ - f r (z r.castSucc) (Function.update ϑ i u r)⟫_ℝ := by
      conv_lhs => rw [huniv, Finset.sum_insert (by simp)]
    rw [nnLagrangian_def, hsum_split, Function.update_self, inner_sub_right]
    have hrest :
        ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ r ≠ i),
          ⟪p r, z r.succ - f r (z r.castSucc) (Function.update ϑ i u r)⟫_ℝ =
        ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ ↦ r ≠ i),
          ⟪p r, z r.succ - f r (z r.castSucc) (ϑ r)⟫_ℝ := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Function.update_of_ne hr]
    rw [hrest]
    ring
  rw [hfun_eq, hasGradientAt_iff_hasFDerivAt]
  exact ((hasFDerivAt_const _ (ϑ i)).add
    (hasGradientAt_inner_adjoint hf (p i)).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp)

end LagrangianGradients

/-! ### 3. Backward Adjoint Recursion and End-to-End Backpropagation Theorem -/

section BackpropAdjoint

variable {ℓ : ℕ} {E : Fin (ℓ + 1) → Type*} {P : Fin ℓ → Type*} {Y : Type*}
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, CompleteSpace (E j)]
variable [∀ i, NormedAddCommGroup (P i)] [∀ i, InnerProductSpace ℝ (P i)]
variable [∀ i, CompleteSpace (P i)]

/-- Backward adjoint recursion solving `(B.4a)` and `(B.4b)` = `0` for `ℓ = m + 1` layers:
`p_ℓ = gLoss`, `p_i = (D_{z^{(i)}} f_{i+1})† p_{i+1}`. -/
noncomputable def nnAdjointBackward {m : ℕ} {E : Fin (m + 2) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    (gLoss : E (Fin.last (m + 1)))
    (Dz : ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ)
    (i : Fin (m + 1)) : E i.succ :=
  Fin.reverseInduction (motive := fun k : Fin (m + 1) ↦ E k.succ)
    gLoss (fun j acc ↦ ContinuousLinearMap.adjoint (Dz j.succ) acc) i

/-- Final-layer boundary condition `p_ℓ = gLoss` of `nnAdjointBackward`. -/
@[simp, grind =]
theorem nnAdjointBackward_last {m : ℕ} {E : Fin (m + 2) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    (gLoss : E (Fin.last (m + 1)))
    (Dz : ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ) :
    nnAdjointBackward gLoss Dz (Fin.last m) = gLoss :=
  Fin.reverseInduction_last

/-- Hidden-layer backward step `p_i = (D_{z^{(i)}} f_{i+1})† p_{i+1}` of `nnAdjointBackward`. -/
@[simp, grind =]
theorem nnAdjointBackward_castSucc {m : ℕ} {E : Fin (m + 2) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    (gLoss : E (Fin.last (m + 1)))
    (Dz : ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ) (j : Fin m) :
    nnAdjointBackward gLoss Dz j.castSucc =
      ContinuousLinearMap.adjoint (Dz j.succ) (nnAdjointBackward gLoss Dz j.succ) :=
  Fin.reverseInduction_castSucc j

/-- Uniqueness characterization of `nnAdjointBackward`: an adjoint tuple `p` zeroes all
activation gradients `(B.4a)`–`(B.4b)` iff `p = nnAdjointBackward gLoss Dz`. -/
theorem nnAdjointBackward_stationarity_iff {m : ℕ} {E : Fin (m + 2) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    (gLoss : E (Fin.last (m + 1)))
    (Dz : ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ)
    (p : ∀ i : Fin (m + 1), E i.succ) :
    ((∀ j : Fin m,
        -p j.castSucc +
          @id (E j.castSucc.succ) (ContinuousLinearMap.adjoint (Dz j.succ) (p j.succ)) = 0) ∧
      (-@id (E (Fin.last (m + 1))) (p (Fin.last m)) + gLoss = 0)) ↔
      p = nnAdjointBackward gLoss Dz := by
  constructor
  · rintro ⟨hstep, hlast⟩
    ext i
    refine Fin.reverseInduction (motive := fun k : Fin (m + 1) ↦
        p k = nnAdjointBackward gLoss Dz k) ?_ ?_ i
    · rw [nnAdjointBackward_last]
      dsimp only [id] at hlast
      rw [neg_add_eq_zero] at hlast
      exact hlast
    · intro j hj
      rw [nnAdjointBackward_castSucc, ← hj]
      have h := hstep j
      dsimp only [id] at h
      rw [neg_add_eq_zero] at h
      exact h
  · rintro rfl
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [nnAdjointBackward_castSucc]
      exact neg_add_cancel _
    · rw [nnAdjointBackward_last]
      exact neg_add_cancel _

/-- Forward linearized sensitivity operator mapping parameter perturbations `δϑ : PiLp 2 P` to
the activation perturbation at layer `k : Fin (ℓ + 1)` via `δz^{(0)} = 0` and
`δz^{(i)} = Dz_i(δz^{(i-1)}) + Dϑ_i(δϑ_i)`. -/
noncomputable def nnForwardDerivAt
    (Dz : ∀ i : Fin ℓ, E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ∀ i : Fin ℓ, P i →L[ℝ] E i.succ) :
    ∀ k : Fin (ℓ + 1), PiLp 2 P →L[ℝ] E k :=
  Fin.induction (motive := fun k : Fin (ℓ + 1) ↦ PiLp 2 P →L[ℝ] E k) 0
    (fun i acc ↦ (Dz i).comp acc + (Dϑ i).comp (PiLp.proj 2 P i))

omit [∀ j, CompleteSpace (E j)] [∀ i, CompleteSpace (P i)] in
@[simp]
theorem nnForwardDerivAt_zero
    (Dz : ∀ i : Fin ℓ, E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ∀ i : Fin ℓ, P i →L[ℝ] E i.succ) :
    nnForwardDerivAt Dz Dϑ 0 = 0 := by
  simp [nnForwardDerivAt]

omit [∀ j, CompleteSpace (E j)] [∀ i, CompleteSpace (P i)] in
@[simp]
theorem nnForwardDerivAt_succ
    (Dz : ∀ i : Fin ℓ, E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ∀ i : Fin ℓ, P i →L[ℝ] E i.succ) (i : Fin ℓ) :
    nnForwardDerivAt Dz Dϑ i.succ =
      (Dz i).comp (nnForwardDerivAt Dz Dϑ i.castSucc) + (Dϑ i).comp (PiLp.proj 2 P i) := by
  simp [nnForwardDerivAt]

omit [∀ j, CompleteSpace (E j)] [∀ i, CompleteSpace (P i)] in
/-- Exact Fréchet derivative of every layer activation `ϑ ↦ nnForwardAt f ϑ.ofLp x k` on the
parameter Hilbert space `PiLp 2 P`, computed recursively by the chain rule. -/
theorem hasFDerivAt_nnForwardAt
    (f : ∀ i : Fin ℓ, E i.castSucc → P i → E i.succ)
    (x : E 0) (ϑ : PiLp 2 P)
    (Dz : ∀ i : Fin ℓ, E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ∀ i : Fin ℓ, P i →L[ℝ] E i.succ)
    (hf : ∀ i : Fin ℓ,
      HasFDerivAt (fun pair : E i.castSucc × P i ↦ f i pair.1 pair.2)
        ((Dz i).coprod (Dϑ i)) (nnForwardAt f ϑ.ofLp x i.castSucc, ϑ.ofLp i))
    (k : Fin (ℓ + 1)) :
    HasFDerivAt (fun θ : PiLp 2 P ↦ nnForwardAt f θ.ofLp x k)
      (nnForwardDerivAt Dz Dϑ k) ϑ := by
  refine Fin.induction (motive := fun j : Fin (ℓ + 1) ↦
      HasFDerivAt (fun θ : PiLp 2 P ↦ nnForwardAt f θ.ofLp x j) (nnForwardDerivAt Dz Dϑ j) ϑ)
    ?_ ?_ k
  · simpa only [nnForwardAt_zero, nnForwardDerivAt_zero] using hasFDerivAt_const x ϑ
  · intro i hi
    have hproj : HasFDerivAt (fun θ : PiLp 2 P ↦ θ.ofLp i)
        (PiLp.proj (𝕜 := ℝ) 2 P i) ϑ :=
      (PiLp.proj (𝕜 := ℝ) 2 P i).hasFDerivAt
    have hpair : HasFDerivAt
        (fun θ : PiLp 2 P ↦ (nnForwardAt f θ.ofLp x i.castSucc, θ.ofLp i))
        ((nnForwardDerivAt Dz Dϑ i.castSucc).prod (PiLp.proj 2 P i)) ϑ :=
      hi.prodMk hproj
    have hcomp := (hf i).comp ϑ hpair
    have hlin : ((Dz i).coprod (Dϑ i)).comp
        ((nnForwardDerivAt Dz Dϑ i.castSucc).prod (PiLp.proj 2 P i)) =
        nnForwardDerivAt Dz Dϑ i.succ := by
      ext δθ
      simp [nnForwardDerivAt_succ]
    rw [hlin] at hcomp
    have hfun :
        ((fun pair : E i.castSucc × P i ↦ f i pair.1 pair.2) ∘
          fun θ : PiLp 2 P ↦ (nnForwardAt f θ.ofLp x i.castSucc, θ.ofLp i)) =
        fun θ : PiLp 2 P ↦ nnForwardAt f θ.ofLp x i.succ := by
      ext θ
      exact (nnForwardAt_succ f θ.ofLp x i).symm
    exact hfun ▸ hcomp

private lemma adjoint_telescope_diff {m : ℕ} {E : Fin (m + 2) → Type*}
    {P : Fin (m + 1) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, InnerProductSpace ℝ (P i)]
    [∀ i, CompleteSpace (P i)]
    (gLoss : E (Fin.last (m + 1)))
    (Dz : ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ∀ i : Fin (m + 1), P i →L[ℝ] E i.succ)
    (δϑ : PiLp 2 P) :
    ⟪gLoss, nnForwardDerivAt Dz Dϑ (Fin.last (m + 1)) δϑ⟫_ℝ =
      ∑ i : Fin (m + 1),
        (⟪nnAdjointBackward gLoss Dz i, nnForwardDerivAt Dz Dϑ i.succ δϑ⟫_ℝ -
          ⟪ContinuousLinearMap.adjoint (Dz i) (nnAdjointBackward gLoss Dz i),
            nnForwardDerivAt Dz Dϑ i.castSucc δϑ⟫_ℝ) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    have hcs0 : nnForwardDerivAt Dz Dϑ (0 : Fin 1).castSucc δϑ = 0 := by
      change nnForwardDerivAt Dz Dϑ (0 : Fin 2) δϑ = 0
      rw [nnForwardDerivAt_zero, zero_apply]
    rw [hcs0, inner_zero_right, sub_zero]
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    change ⟪gLoss, nnForwardDerivAt Dz Dϑ (Fin.last 1) δϑ⟫_ℝ =
      ⟪nnAdjointBackward gLoss Dz (0 : Fin 1), nnForwardDerivAt Dz Dϑ (0 : Fin 1).succ δϑ⟫_ℝ
    rw [h0, nnAdjointBackward_last]
    rfl
  | succ k ih =>
    let E' : Fin (k + 2) → Type _ := fun j ↦ E j.castSucc
    let P' : Fin (k + 1) → Type _ := fun i ↦ P i.castSucc
    let Dz' : ∀ i : Fin (k + 1), E' i.castSucc →L[ℝ] E' i.succ := fun i ↦ Dz i.castSucc
    let Dϑ' : ∀ i : Fin (k + 1), P' i →L[ℝ] E' i.succ := fun i ↦ Dϑ i.castSucc
    let gLoss' : E' (Fin.last (k + 1)) :=
      ContinuousLinearMap.adjoint (Dz (Fin.last (k + 1))) gLoss
    let δϑ' : PiLp 2 P' := WithLp.toLp 2 (fun i : Fin (k + 1) ↦ δϑ.ofLp i.castSucc)
    have hforw_eq : ∀ j : Fin (k + 2),
        nnForwardDerivAt Dz' Dϑ' j δϑ' = nnForwardDerivAt Dz Dϑ j.castSucc δϑ := by
      intro j
      refine Fin.induction (motive := fun r : Fin (k + 2) ↦
          nnForwardDerivAt Dz' Dϑ' r δϑ' = nnForwardDerivAt Dz Dϑ r.castSucc δϑ) ?_ ?_ j
      · change nnForwardDerivAt Dz' Dϑ' 0 δϑ' = nnForwardDerivAt Dz Dϑ (0 : Fin (k + 3)) δϑ
        rw [nnForwardDerivAt_zero, nnForwardDerivAt_zero, zero_apply, zero_apply]
        rfl
      · intro i hi
        have hlhs : nnForwardDerivAt Dz' Dϑ' i.succ δϑ' =
            Dz' i (nnForwardDerivAt Dz' Dϑ' i.castSucc δϑ') + Dϑ' i (δϑ'.ofLp i) := by
          rw [nnForwardDerivAt_succ]
          rfl
        have hrhs : nnForwardDerivAt Dz Dϑ i.succ.castSucc δϑ =
            Dz i.castSucc (nnForwardDerivAt Dz Dϑ i.castSucc.castSucc δϑ) +
              Dϑ i.castSucc (δϑ.ofLp i.castSucc) := by
          change nnForwardDerivAt Dz Dϑ i.castSucc.succ δϑ = _
          rw [nnForwardDerivAt_succ]
          rfl
        rw [hlhs, hrhs, hi]
    have hadj_eq : ∀ i : Fin (k + 1),
        nnAdjointBackward gLoss' Dz' i = nnAdjointBackward gLoss Dz i.castSucc := by
      intro i
      refine Fin.reverseInduction (motive := fun r : Fin (k + 1) ↦
          nnAdjointBackward gLoss' Dz' r = nnAdjointBackward gLoss Dz r.castSucc) ?_ ?_ i
      · rw [nnAdjointBackward_last]
        have hback := nnAdjointBackward_castSucc gLoss Dz (Fin.last k)
        change nnAdjointBackward gLoss Dz (Fin.last k).castSucc =
          ContinuousLinearMap.adjoint (Dz (Fin.last (k + 1)))
            (nnAdjointBackward gLoss Dz (Fin.last (k + 1))) at hback
        rw [nnAdjointBackward_last] at hback
        exact hback.symm
      · intro j hj
        rw [nnAdjointBackward_castSucc, hj]
        exact (nnAdjointBackward_castSucc gLoss Dz j.castSucc).symm
    have ih' := ih gLoss' Dz' Dϑ' δϑ'
    rw [Fin.sum_univ_castSucc]
    have hsub_sum :
        (∑ i : Fin (k + 1),
          (⟪nnAdjointBackward gLoss Dz i.castSucc, nnForwardDerivAt Dz Dϑ i.castSucc.succ δϑ⟫_ℝ -
            ⟪ContinuousLinearMap.adjoint (Dz i.castSucc) (nnAdjointBackward gLoss Dz i.castSucc),
              nnForwardDerivAt Dz Dϑ i.castSucc.castSucc δϑ⟫_ℝ)) =
        ∑ i : Fin (k + 1),
          (⟪nnAdjointBackward gLoss' Dz' i, nnForwardDerivAt Dz' Dϑ' i.succ δϑ'⟫_ℝ -
            ⟪ContinuousLinearMap.adjoint (Dz' i) (nnAdjointBackward gLoss' Dz' i),
              nnForwardDerivAt Dz' Dϑ' i.castSucc δϑ'⟫_ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hadj_eq i, hforw_eq i.succ, hforw_eq i.castSucc]
      rfl
    rw [hsub_sum, ← ih', hforw_eq (Fin.last (k + 1)), nnAdjointBackward_last]
    have hlast_eq :
        ⟪gLoss, nnForwardDerivAt Dz Dϑ (Fin.last (k + 1)).succ δϑ⟫_ℝ =
          ⟪gLoss, nnForwardDerivAt Dz Dϑ (Fin.last (k + 1 + 1)) δϑ⟫_ℝ := rfl
    rw [hlast_eq]
    dsimp only [gLoss', E']
    ring

private lemma adjoint_telescope_identity {m : ℕ} {E : Fin (m + 2) → Type*}
    {P : Fin (m + 1) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, InnerProductSpace ℝ (P i)]
    [∀ i, CompleteSpace (P i)]
    (gLoss : E (Fin.last (m + 1)))
    (Dz : ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ∀ i : Fin (m + 1), P i →L[ℝ] E i.succ)
    (δϑ : PiLp 2 P) :
    ⟪gLoss, nnForwardDerivAt Dz Dϑ (Fin.last (m + 1)) δϑ⟫_ℝ =
      ∑ i : Fin (m + 1),
        ⟪ContinuousLinearMap.adjoint (Dϑ i) (nnAdjointBackward gLoss Dz i), δϑ.ofLp i⟫_ℝ := by
  have hterm : ∀ i : Fin (m + 1),
      ⟪ContinuousLinearMap.adjoint (Dϑ i) (nnAdjointBackward gLoss Dz i), δϑ.ofLp i⟫_ℝ =
        ⟪nnAdjointBackward gLoss Dz i, nnForwardDerivAt Dz Dϑ i.succ δϑ⟫_ℝ -
          ⟪ContinuousLinearMap.adjoint (Dz i) (nnAdjointBackward gLoss Dz i),
            nnForwardDerivAt Dz Dϑ i.castSucc δϑ⟫_ℝ := fun i ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      nnForwardDerivAt_succ]
    simp only [add_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, inner_add_right]
    ring
  simp_rw [hterm]
  exact adjoint_telescope_diff gLoss Dz Dϑ δϑ

/-- **End-to-End Neural Network Backpropagation Theorem** (single sample): when each layer `f_i`
is differentiable at `(z^{(i-1)}, ϑ_i)` along the forward trajectory `z = nnForwardAt f ϑ x` and
the loss has gradient `gLoss` at `z^{(ℓ)}`, the composite sample loss `ϑ ↦ loss(ψ(x; ϑ), y)`
has exact Hilbert-space gradient on `PiLp 2 P` whose `i`-th coordinate is
`(∇_{ϑ_i} f_i(z^{(i-1)}, ϑ_i))† p_i = ∇_{ϑ_i} L`, where `p = nnAdjointBackward gLoss Dz`. -/
theorem hasGradientAt_nnSampleLoss {m : ℕ} {E : Fin (m + 2) → Type*}
    {P : Fin (m + 1) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, InnerProductSpace ℝ (P i)]
    [∀ i, CompleteSpace (P i)]
    (loss : E (Fin.last (m + 1)) → Y → ℝ)
    (f : ∀ i : Fin (m + 1), E i.castSucc → P i → E i.succ)
    (x : E 0) (y : Y) (ϑ : PiLp 2 P)
    (Dz : ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ∀ i : Fin (m + 1), P i →L[ℝ] E i.succ)
    (hf : ∀ i : Fin (m + 1),
      HasFDerivAt (fun pair : E i.castSucc × P i ↦ f i pair.1 pair.2)
        ((Dz i).coprod (Dϑ i)) (nnForwardAt f ϑ.ofLp x i.castSucc, ϑ.ofLp i))
    {gLoss : E (Fin.last (m + 1))}
    (hLoss : HasGradientAt (fun u : E (Fin.last (m + 1)) ↦ loss u y) gLoss
      (nnForward f ϑ.ofLp x)) :
    HasGradientAt (fun θ : PiLp 2 P ↦ loss (nnForward f θ.ofLp x) y)
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        ContinuousLinearMap.adjoint (Dϑ i) (nnAdjointBackward gLoss Dz i)))
      ϑ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hLoss.hasFDerivAt).comp ϑ
    (hasFDerivAt_nnForwardAt f x ϑ Dz Dϑ hf (Fin.last (m + 1)))
  have hdual : InnerProductSpace.toDual ℝ (PiLp 2 P)
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        ContinuousLinearMap.adjoint (Dϑ i) (nnAdjointBackward gLoss Dz i))) =
      ((InnerProductSpace.toDual ℝ (E (Fin.last (m + 1))) gLoss).comp
        (nnForwardDerivAt Dz Dϑ (Fin.last (m + 1)))) := by
    ext δϑ
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    change ∑ i : Fin (m + 1),
        ⟪ContinuousLinearMap.adjoint (Dϑ i) (nnAdjointBackward gLoss Dz i), δϑ.ofLp i⟫_ℝ =
      ⟪gLoss, nnForwardDerivAt Dz Dϑ (Fin.last (m + 1)) δϑ⟫_ℝ
    exact (adjoint_telescope_identity gLoss Dz Dϑ δϑ).symm
  rw [hdual]
  exact hcomp

/-- **Batch Empirical Backpropagation Theorem** corresponding to `(B.1)`–`(B.4c)`: for any
finite training set `(x_k, y_k)_{k ∈ ι}`, the empirical risk `ϑ ↦ nnEmpiricalLoss loss f x y ϑ`
has Hilbert-space gradient on `PiLp 2 P` equal to the average of the per-sample adjoint
parameter gradients `(1 / |ι|) ∑ k, (D_{ϑ_i} f_i(z_k^{(i-1)}, ϑ_i))† p_k^{(i)}`. -/
theorem hasGradientAt_nnEmpiricalLoss {m : ℕ} {ι : Type*} [Fintype ι]
    {E : Fin (m + 2) → Type*} {P : Fin (m + 1) → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    [∀ i, NormedAddCommGroup (P i)] [∀ i, InnerProductSpace ℝ (P i)]
    [∀ i, CompleteSpace (P i)]
    (loss : E (Fin.last (m + 1)) → Y → ℝ)
    (f : ∀ i : Fin (m + 1), E i.castSucc → P i → E i.succ)
    (x : ι → E 0) (y : ι → Y) (ϑ : PiLp 2 P)
    (Dz : ι → ∀ i : Fin (m + 1), E i.castSucc →L[ℝ] E i.succ)
    (Dϑ : ι → ∀ i : Fin (m + 1), P i →L[ℝ] E i.succ)
    (hf : ∀ (k : ι) (i : Fin (m + 1)),
      HasFDerivAt (fun pair : E i.castSucc × P i ↦ f i pair.1 pair.2)
        ((Dz k i).coprod (Dϑ k i)) (nnForwardAt f ϑ.ofLp (x k) i.castSucc, ϑ.ofLp i))
    {gLoss : ι → E (Fin.last (m + 1))}
    (hLoss : ∀ k : ι, HasGradientAt (fun u : E (Fin.last (m + 1)) ↦ loss u (y k)) (gLoss k)
      (nnForward f ϑ.ofLp (x k))) :
    HasGradientAt (fun θ : PiLp 2 P ↦ nnEmpiricalLoss loss f x y θ.ofLp)
      (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        (1 / (Fintype.card ι : ℝ)) •
          ∑ k : ι, ContinuousLinearMap.adjoint (Dϑ k i)
            (nnAdjointBackward (gLoss k) (Dz k) i)))
      ϑ := by
  have hsamp : ∀ k : ι,
      HasFDerivAt (fun θ : PiLp 2 P ↦ loss (nnForward f θ.ofLp (x k)) (y k))
        (InnerProductSpace.toDual ℝ (PiLp 2 P) (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
          ContinuousLinearMap.adjoint (Dϑ k i)
            (nnAdjointBackward (gLoss k) (Dz k) i)))) ϑ := fun k ↦
    (hasGradientAt_nnSampleLoss loss f (x k) (y k) ϑ (Dz k) (Dϑ k) (hf k) (hLoss k)).hasFDerivAt
  have hsum : HasFDerivAt
      (fun θ : PiLp 2 P ↦ ∑ k : ι, loss (nnForward f θ.ofLp (x k)) (y k))
      (∑ k : ι, InnerProductSpace.toDual ℝ (PiLp 2 P) (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
        ContinuousLinearMap.adjoint (Dϑ k i)
          (nnAdjointBackward (gLoss k) (Dz k) i)))) ϑ :=
    HasFDerivAt.fun_sum fun k _ ↦ hsamp k
  have hsmul := hsum.const_smul (1 / (Fintype.card ι : ℝ))
  have hfun :
      ((1 / (Fintype.card ι : ℝ)) •
        fun θ : PiLp 2 P ↦ ∑ k : ι, loss (nnForward f θ.ofLp (x k)) (y k)) =
      fun θ : PiLp 2 P ↦ nnEmpiricalLoss loss f x y θ.ofLp := by
    ext θ
    simp [nnEmpiricalLoss_def, smul_eq_mul]
  have hgrad_eq :
      (1 / (Fintype.card ι : ℝ)) •
        ∑ k : ι, InnerProductSpace.toDual ℝ (PiLp 2 P) (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
          ContinuousLinearMap.adjoint (Dϑ k i)
            (nnAdjointBackward (gLoss k) (Dz k) i))) =
        InnerProductSpace.toDual ℝ (PiLp 2 P) (WithLp.toLp 2 (fun i : Fin (m + 1) ↦
          (1 / (Fintype.card ι : ℝ)) •
            ∑ k : ι, ContinuousLinearMap.adjoint (Dϑ k i)
              (nnAdjointBackward (gLoss k) (Dz k) i))) := by
    rw [← map_sum, ← map_smul]
    congr 1
    ext i
    simp
  rw [hasGradientAt_iff_hasFDerivAt, ← hgrad_eq, ← hfun]
  exact hsmul

end BackpropAdjoint

/-! ### 4. Concrete Two-Layer Euclidean Neural Network Backpropagation Witness -/

section Witness

/-- Nonlinear hidden-layer map `f₁(z⁽⁰⁾, w₁) = z⁽⁰⁾ + (w₁ * z⁽⁰⁾)^2 / 2 : ℝ → ℝ`. -/
noncomputable def twoLayerMap1 (z0 w1 : ℝ) : ℝ := z0 + (w1 * z0) ^ 2 / 2

/-- Definitional unfolding of `twoLayerMap1`. -/
theorem twoLayerMap1_def (z0 w1 : ℝ) : twoLayerMap1 z0 w1 = z0 + (w1 * z0) ^ 2 / 2 := rfl

/-- Linear output-layer map `f₂(z⁽¹⁾, w₂) = w₂ * z⁽¹⁾ : ℝ → ℝ`. -/
noncomputable def twoLayerMap2 (z1 w2 : ℝ) : ℝ := w2 * z1

/-- Definitional unfolding of `twoLayerMap2`. -/
theorem twoLayerMap2_def (z1 w2 : ℝ) : twoLayerMap2 z1 w2 = w2 * z1 := rfl

/-- Squared-error loss `(z - y)^2 / 2` on `ℝ`. -/
noncomputable def twoLayerLoss (z y : ℝ) : ℝ := (z - y) ^ 2 / 2

/-- Definitional unfolding of `twoLayerLoss`. -/
theorem twoLayerLoss_def (z y : ℝ) : twoLayerLoss z y = (z - y) ^ 2 / 2 := rfl

/-- Concrete non-vacuous 2-layer neural network witness on `E = (ℝ, ℝ, ℝ)`, `P = (ℝ, ℝ)` with
nonlinear first layer `twoLayerMap1`, linear second layer `twoLayerMap2`, quadratic MSE loss
`twoLayerLoss`, input `x = 1`, target `y = 2`, and parameters `ϑ = (1, 1)`:
- forward pass gives `z⁽⁰⁾ = 1`, `z⁽¹⁾ = 3 / 2`, `z⁽²⁾ = 3 / 2`,
- Lagrangian activation stationarity `(B.4a)`–`(B.4b)` gives `p₂ = -1 / 2`, `p₁ = -1 / 2`,
- parameter gradients `(B.4c)` give `(∇_{ϑ₁} L, ∇_{ϑ₂} L) = (-1 / 2, -3 / 4)`,
- matching the exact composite gradient of `θ ↦ twoLayerLoss (nnForward f θ 1) 2` on
  `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`. -/
theorem twoLayer_backprop_witness :
    let E : Fin 3 → Type := fun _ ↦ ℝ
    let P : Fin 2 → Type := fun _ ↦ ℝ
    let f : ∀ i : Fin 2, E i.castSucc → P i → E i.succ := fun i ↦
      match i with
      | 0 => twoLayerMap1
      | 1 => twoLayerMap2
    let ϑ : PiLp 2 P := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    let z : ∀ j : Fin 3, E j := nnForwardAt f ϑ.ofLp 1
    let p : ∀ i : Fin 2, E i.succ := fun i ↦
      match i with
      | 0 => (-1 / 2 : ℝ)
      | 1 => (-1 / 2 : ℝ)
    IsNNForwardTrace f 1 ϑ.ofLp z ∧
      z 0 = 1 ∧ z 1 = 3 / 2 ∧ z 2 = 3 / 2 ∧
      nnLagrangian twoLayerLoss f 2 z ϑ.ofLp p = 1 / 8 ∧
      HasGradientAt
        (fun u : E 1 ↦ nnLagrangian twoLayerLoss f 2 (Function.update z 1 u) ϑ.ofLp p)
        0 (z 1) ∧
      HasGradientAt
        (fun u : E 2 ↦ nnLagrangian twoLayerLoss f 2 (Function.update z 2 u) ϑ.ofLp p)
        0 (z 2) ∧
      HasGradientAt
        (fun u : P 0 ↦ nnLagrangian twoLayerLoss f 2 z (Function.update ϑ.ofLp 0 u) p)
        (-1 / 2 : ℝ) (ϑ.ofLp 0) ∧
      HasGradientAt
        (fun u : P 1 ↦ nnLagrangian twoLayerLoss f 2 z (Function.update ϑ.ofLp 1 u) p)
        (-3 / 4 : ℝ) (ϑ.ofLp 1) ∧
      HasGradientAt
        (fun θ : PiLp 2 P ↦ twoLayerLoss (nnForward f θ.ofLp 1) 2)
        (WithLp.toLp 2 ![(-1 / 2 : ℝ), (-3 / 4 : ℝ)]) ϑ := by
  dsimp only
  let E : Fin 3 → Type := fun _ ↦ ℝ
  let P : Fin 2 → Type := fun _ ↦ ℝ
  let f : ∀ i : Fin 2, E i.castSucc → P i → E i.succ := fun i ↦
    match i with
    | 0 => twoLayerMap1
    | 1 => twoLayerMap2
  let ϑ : PiLp 2 P := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let z : ∀ j : Fin 3, E j := nnForwardAt f ϑ.ofLp 1
  let p : ∀ i : Fin 2, E i.succ := fun i ↦
    match i with
    | 0 => (-1 / 2 : ℝ)
    | 1 => (-1 / 2 : ℝ)
  have htr : IsNNForwardTrace f 1 ϑ.ofLp z := isNNForwardTrace_nnForwardAt f 1 ϑ.ofLp
  have hz0 : (z 0 : ℝ) = 1 := rfl
  have hz1 : (z 1 : ℝ) = 3 / 2 := by
    change twoLayerMap1 1 1 = 3 / 2
    norm_num [twoLayerMap1_def]
  have hz2 : (z 2 : ℝ) = 3 / 2 := by
    change twoLayerMap2 (twoLayerMap1 1 1) 1 = 3 / 2
    norm_num [twoLayerMap1_def, twoLayerMap2_def]
  have hlag : nnLagrangian twoLayerLoss f 2 z ϑ.ofLp p = 1 / 8 := by
    rw [nnLagrangian_of_isNNForwardTrace twoLayerLoss f 1 2 htr p]
    change twoLayerLoss (z 2) 2 = 1 / 8
    rw [hz2]
    norm_num [twoLayerLoss_def]
  let Dz : ∀ i : Fin 2, ℝ →L[ℝ] ℝ := fun i ↦
    match i with
    | 0 => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    | 1 => (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let Dϑ : ∀ i : Fin 2, ℝ →L[ℝ] ℝ := fun i ↦
    match i with
    | 0 => (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    | 1 => (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hDz1 : HasFDerivAt (fun u : ℝ ↦ f 1 u (ϑ.ofLp 1)) (Dz 1) (z 1 : ℝ) := by
    have heq : (fun u : ℝ ↦ f 1 u (ϑ.ofLp 1)) = fun u ↦ 1 * u := by
      ext u
      rfl
    rw [heq]
    have hd : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) * u) 1 (z 1 : ℝ) := by
      simpa using (hasDerivAt_id (z 1 : ℝ)).const_mul (1 : ℝ)
    refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [Dz]
  have hLoss : HasGradientAt (fun u : ℝ ↦ twoLayerLoss u 2) (-1 / 2 : ℝ) (z 2 : ℝ) := by
    have hd : HasDerivAt (fun u : ℝ ↦ twoLayerLoss u 2) ((z 2 : ℝ) - 2) (z 2 : ℝ) := by
      have heq : (fun u : ℝ ↦ twoLayerLoss u 2) = fun u ↦ (u - 2) ^ 2 / 2 := by
        ext u
        exact twoLayerLoss_def u 2
      rw [heq]
      have h1 := ((hasDerivAt_id (z 2 : ℝ)).sub_const 2).pow 2
      simpa using h1.div_const 2
    rw [hz2] at hd
    have hd' : HasDerivAt (fun u : ℝ ↦ twoLayerLoss u 2) (-1 / 2 : ℝ) (z 2 : ℝ) := by
      convert hd using 1
      norm_num
    exact hd'.hasGradientAt'
  have hgrad_act := hasGradientAt_nnLagrangian_activation (E := E) (P := P)
    twoLayerLoss f 2 z ϑ.ofLp p (0 : Fin 1) hDz1
  have hgrad_act0 : HasGradientAt
      (fun u : E 1 ↦ nnLagrangian twoLayerLoss f 2 (Function.update z 1 u) ϑ.ofLp p)
      0 (z 1) := by
    have hcoeff : -p 0 + ContinuousLinearMap.adjoint (Dz 1) (p 1) = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left]
      dsimp only [p, Dz]
      rw [inner_neg_left, smul_apply]
      have hid : (ContinuousLinearMap.id ℝ ℝ) v = v := rfl
      rw [hid]
      simp only [Fin.isValue, Fin.succ_zero_eq_one, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    simpa [hcoeff] using hgrad_act
  have hgrad_out0 : HasGradientAt
      (fun u : E 2 ↦ nnLagrangian twoLayerLoss f 2 (Function.update z 2 u) ϑ.ofLp p)
      0 (z 2) := by
    have hgo := hasGradientAt_nnLagrangian_output (E := E) (P := P) twoLayerLoss f 2 z ϑ.ofLp p
      hLoss
    have hcoeff : -@id (E (Fin.last 2)) (p (Fin.last 1)) + (-1 / 2 : ℝ) = 0 := by
      change -(-1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0
      norm_num
    have hgo' : HasGradientAt
        (fun u : E 2 ↦ nnLagrangian twoLayerLoss f 2 (Function.update z 2 u) ϑ.ofLp p)
        (-@id (E (Fin.last 2)) (p (Fin.last 1)) + (-1 / 2 : ℝ)) (z 2) := hgo
    rwa [hcoeff] at hgo'
  have hDϑ0 : HasFDerivAt (fun u : ℝ ↦ f 0 (z 0) u) (Dϑ 0) (ϑ.ofLp 0 : ℝ) := by
    have heq : (fun u : ℝ ↦ f 0 (z 0) u) = fun u ↦ 1 + u ^ 2 / 2 := by
      ext u
      simp [f, twoLayerMap1_def, hz0]
    rw [heq]
    have hsq := ((hasDerivAt_id (ϑ.ofLp 0 : ℝ)).pow 2).div_const 2
    have hadd : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2 / 2)
        (0 + (2 * (ϑ.ofLp 0 : ℝ) ^ (2 - 1) * 1) / 2) (ϑ.ofLp 0 : ℝ) :=
      (hasDerivAt_const (ϑ.ofLp 0 : ℝ) 1).add hsq
    have hval : (ϑ.ofLp 0 : ℝ) = 1 := rfl
    have hderiv_one : (0 + (2 * (ϑ.ofLp 0 : ℝ) ^ (2 - 1) * 1) / 2 : ℝ) = 1 := by
      rw [hval]
      norm_num
    rw [hderiv_one] at hadd
    refine hadd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [Dϑ]
  have hDϑ1 : HasFDerivAt (fun u : ℝ ↦ f 1 (z 1) u) (Dϑ 1) (ϑ.ofLp 1 : ℝ) := by
    have heq : (fun u : ℝ ↦ f 1 (z 1) u) = fun u ↦ u * (3 / 2) := by
      ext u
      simp [f, twoLayerMap2_def, hz1]
    rw [heq]
    have hd : HasDerivAt (fun u : ℝ ↦ u * (3 / 2 : ℝ)) (3 / 2) (ϑ.ofLp 1 : ℝ) := by
      simpa using (hasDerivAt_id (ϑ.ofLp 1 : ℝ)).mul_const (3 / 2 : ℝ)
    refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [Dϑ]
    ring
  have hgrad_p0 : HasGradientAt
      (fun u : P 0 ↦ nnLagrangian twoLayerLoss f 2 z (Function.update ϑ.ofLp 0 u) p)
      (-1 / 2 : ℝ) (ϑ.ofLp 0) := by
    have hp0 := hasGradientAt_nnLagrangian_param (E := E) (P := P) twoLayerLoss f 2 z ϑ.ofLp p 0
      hDϑ0
    have hcoeff : ContinuousLinearMap.adjoint (Dϑ 0) (p 0) = (-1 / 2 : ℝ) := by
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [Dϑ, p]
    rwa [hcoeff] at hp0
  have hgrad_p1 : HasGradientAt
      (fun u : P 1 ↦ nnLagrangian twoLayerLoss f 2 z (Function.update ϑ.ofLp 1 u) p)
      (-3 / 4 : ℝ) (ϑ.ofLp 1) := by
    have hp1 := hasGradientAt_nnLagrangian_param (E := E) (P := P) twoLayerLoss f 2 z ϑ.ofLp p 1
      hDϑ1
    have hcoeff : ContinuousLinearMap.adjoint (Dϑ 1) (p 1) = (-3 / 4 : ℝ) := by
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [Dϑ, p]
      ring
    rwa [hcoeff] at hp1
  have hf_joint : ∀ i : Fin 2,
      HasFDerivAt (fun pair : E i.castSucc × P i ↦ f i pair.1 pair.2)
        ((Dz i).coprod (Dϑ i)) (nnForwardAt f ϑ.ofLp 1 i.castSucc, ϑ.ofLp i) := by
    intro i
    match i with
    | 0 =>
      have hfn : (fun pair : ℝ × ℝ ↦ f 0 pair.1 pair.2) =
          fun pair ↦ pair.1 + (pair.2 * pair.1) ^ 2 / 2 := rfl
      rw [hfn]
      have h1 : HasFDerivAt (fun pair : ℝ × ℝ ↦ pair.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((z 0 : ℝ), (ϑ.ofLp 0 : ℝ)) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h2 : HasFDerivAt (fun pair : ℝ × ℝ ↦ pair.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((z 0 : ℝ), (ϑ.ofLp 0 : ℝ)) := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hprod := h2.mul h1
      have hpow : HasFDerivAt (fun pair : ℝ × ℝ ↦ (pair.2 * pair.1) ^ 2 / 2)
          (((ϑ.ofLp 0 : ℝ) * (z 0 : ℝ)) • ((ϑ.ofLp 0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (z 0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) ((z 0 : ℝ), (ϑ.ofLp 0 : ℝ)) := by
        have hsq := (hprod.pow 2).const_smul (1 / 2 : ℝ)
        have hfn2 : (fun pair : ℝ × ℝ ↦ (pair.2 * pair.1) ^ 2 / 2) =
            (1 / 2 : ℝ) • (fun pair : ℝ × ℝ ↦ ((fun q : ℝ × ℝ ↦ q.2) *
              fun q : ℝ × ℝ ↦ q.1) pair ^ 2) := by
          ext pair
          simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
        rw [hfn2]
        refine hsq.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        rintro ⟨dx, dw⟩
        simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', Pi.mul_apply, smul_eq_mul]
        ring
      have htot := h1.add hpow
      have hpt : (z 0 : ℝ) = 1 ∧ (ϑ.ofLp 0 : ℝ) = 1 := ⟨hz0, rfl⟩
      refine htot.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dw⟩
      simp only [Dz, Dϑ, hpt.1, hpt.2, Fin.isValue, smul_add, add_apply,
        ContinuousLinearMap.coe_fst', smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coprod_apply]
      have hid : (ContinuousLinearMap.id ℝ ℝ) dw = dw := rfl
      have hid2 : (ContinuousLinearMap.id ℝ ℝ) dx = dx := rfl
      rw [hid, hid2]
      ring
    | 1 =>
      have hfn : (fun pair : ℝ × ℝ ↦ f 1 pair.1 pair.2) =
          fun pair ↦ pair.2 * pair.1 := rfl
      rw [hfn]
      have h1 : HasFDerivAt (fun pair : ℝ × ℝ ↦ pair.1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((z 1 : ℝ), (ϑ.ofLp 1 : ℝ)) := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h2 : HasFDerivAt (fun pair : ℝ × ℝ ↦ pair.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((z 1 : ℝ), (ϑ.ofLp 1 : ℝ)) := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have htot := h2.mul h1
      have hpt : (z 1 : ℝ) = 3 / 2 ∧ (ϑ.ofLp 1 : ℝ) = 1 := ⟨hz1, rfl⟩
      change HasFDerivAt (fun pair : ℝ × ℝ ↦ f 1 pair.1 pair.2)
        ((Dz 1).coprod (Dϑ 1)) ((z 1 : ℝ), (ϑ.ofLp 1 : ℝ))
      refine htot.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨dx, dw⟩
      simp [Dz, Dϑ, hpt.1, hpt.2]
  have hcomp := hasGradientAt_nnSampleLoss (E := E) (P := P)
    twoLayerLoss f 1 2 ϑ Dz Dϑ hf_joint hLoss
  have hadj_eq :
      (WithLp.toLp 2 (fun i : Fin 2 ↦
        ContinuousLinearMap.adjoint (Dϑ i) (nnAdjointBackward (E := E) (-1 / 2 : ℝ) Dz i))) =
      WithLp.toLp 2 ![(-1 / 2 : ℝ), (-3 / 4 : ℝ)] := by
    ext i
    have hp_eq : ∀ r : Fin 2, nnAdjointBackward (E := E) (-1 / 2 : ℝ) Dz r = p r := by
      intro r
      match r with
      | 0 =>
        change nnAdjointBackward (E := E) (-1 / 2 : ℝ) Dz (0 : Fin 1).castSucc = p 0
        rw [nnAdjointBackward_castSucc (j := (0 : Fin 1))]
        change ContinuousLinearMap.adjoint (Dz (Fin.last 1))
          (nnAdjointBackward (E := E) (-1 / 2 : ℝ) Dz (Fin.last 1)) = p 0
        rw [nnAdjointBackward_last]
        apply ext_inner_right ℝ
        intro v
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [Dz, p]
      | 1 => exact nnAdjointBackward_last _ _
    match i with
    | 0 =>
      change ContinuousLinearMap.adjoint (Dϑ 0) (nnAdjointBackward (E := E) (-1 / 2 : ℝ) Dz 0) =
        (-1 / 2 : ℝ)
      rw [hp_eq 0]
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [Dϑ, p]
    | 1 =>
      change ContinuousLinearMap.adjoint (Dϑ 1) (nnAdjointBackward (E := E) (-1 / 2 : ℝ) Dz 1) =
        (-3 / 4 : ℝ)
      rw [hp_eq 1]
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      simp [Dϑ, p]
      ring
  rw [hadj_eq] at hcomp
  exact ⟨htr, hz0, hz1, hz2, hlag, hgrad_act0, hgrad_out0, hgrad_p0, hgrad_p1, hcomp⟩

end Witness

end Papers.arxiv_2507_02961
