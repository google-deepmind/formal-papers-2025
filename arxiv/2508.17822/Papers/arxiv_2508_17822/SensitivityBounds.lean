module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2508_17822.Defs

import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# MPNN Jacobian Bounds, Local Bottlenecks, and Higher-Order Homophily

This module formalizes the MPNN Jacobian and sensitivity bounds of Rubin, Loomba, and Jones,
*Limits of message passing for node classification: How class-bottlenecks restrict signal-to-noise
ratio* (`arXiv:2508.17822v1`), proved entirely under standard Lean axioms:

1. **Partial Fréchet derivatives & MPNN Jacobian bound (`lemma:full_jacobian`)**:
   - `mpnnJacobianBoundMatrix`, `differentiableAt_mpnnEval`,
     `norm_nodeBlockJacobian_mpnnEval_le`, and `abs_nodeMapPartial_mpnnEval_le`.
2. **Anisotropic & isotropic sensitivity bounds (`theorem:general_signal_sensntivity_bound`)**:
   - `smul_one_add_smul_pow`, `anisotropicShift`, local bounds on `signalSensitivity`,
     `globalSensitivity`, `noiseSensitivity`, and isotropic `msgFun`-independence specialization.
3. **Vandermonde collapse & node-averaged sensitivity bounds (`corollary:avg_sensitivity_bounds`)**:
   - `sum_choose_mul_choose_vandermonde`, general asymmetric average sensitivity bounds, and
     symmetric-shift bounds via `higherOrderHomophily`, `higherOrderTotalConn`,
     `higherOrderSelfConn`.
4. **ReLU GCN and SGC specializations (`main.tex:611`)**:
   - `α₁ = 0` sum collapse, `reluVec` Lipschitz & differentiability away from kinks, ReLU GCN
     and linear SGC derivative and sensitivity bounds.

## Formalization notes

`lemma:full_jacobian` (`main.tex:1528`) omits `|·|` around the scalar derivative and leaves
entrywise nonnegativity `0 ≤ M.shift i l` implicit; see `README.md` (`## Formalization Notes`).
-/

public section

open Filter Matrix
open scoped BigOperators

namespace Papers.arxiv_2508_17822

/-! ### 1. Partial Fréchet Derivatives and MPNN Jacobian Bound (`lemma:full_jacobian`) -/

section PartialFDeriv

private theorem hasFDerivAt_uncurry_comp
    {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F → G} {g₁ : X → E} {g₂ : X → F}
    {D₁ : X →L[ℝ] E} {D₂ : X →L[ℝ] F} {x : X}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (g₁ x, g₂ x))
    (hg₁ : HasFDerivAt g₁ D₁ x) (hg₂ : HasFDerivAt g₂ D₂ x) :
    HasFDerivAt (fun z ↦ f (g₁ z) (g₂ z))
      (((fderiv ℝ (Function.uncurry f) (g₁ x, g₂ x)).comp
          (ContinuousLinearMap.inl ℝ E F)).comp D₁ +
        ((fderiv ℝ (Function.uncurry f) (g₁ x, g₂ x)).comp
          (ContinuousLinearMap.inr ℝ E F)).comp D₂) x := by
  have hcomp := hf.hasFDerivAt.comp x (hg₁.prodMk hg₂)
  change HasFDerivAt (Function.uncurry f ∘ fun z ↦ (g₁ z, g₂ z)) _ x
  convert hcomp using 1
  ext v
  change (fderiv ℝ (Function.uncurry f) (g₁ x, g₂ x)) (D₁ v, 0) +
      (fderiv ℝ (Function.uncurry f) (g₁ x, g₂ x)) (0, D₂ v) =
    (fderiv ℝ (Function.uncurry f) (g₁ x, g₂ x)) (D₁ v, D₂ v)
  rw [← map_add]; simp

theorem fderiv_uncurry_comp_inl {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {a : E} {b : F} (hf : DifferentiableAt ℝ (Function.uncurry f) (a, b)) :
    (fderiv ℝ (Function.uncurry f) (a, b)).comp (ContinuousLinearMap.inl ℝ E F) =
      fderiv ℝ (fun x ↦ f x b) a := by
  simpa using (hasFDerivAt_uncurry_comp hf (hasFDerivAt_id a)
    (hasFDerivAt_const b a)).fderiv.symm

theorem fderiv_uncurry_comp_inr {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {a : E} {b : F} (hf : DifferentiableAt ℝ (Function.uncurry f) (a, b)) :
    (fderiv ℝ (Function.uncurry f) (a, b)).comp (ContinuousLinearMap.inr ℝ E F) =
      fderiv ℝ (fun y ↦ f a y) b := by
  simpa using (hasFDerivAt_uncurry_comp hf (hasFDerivAt_const a b)
    (hasFDerivAt_id b)).fderiv.symm

theorem fderiv_uncurry_comp_inl_eq_zero_of_const_fst {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → F → G} {a : E} {b : F}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (a, b))
    (hconst : ∀ x₁ x₂ y, f x₁ y = f x₂ y) :
    (fderiv ℝ (Function.uncurry f) (a, b)).comp (ContinuousLinearMap.inl ℝ E F) = 0 := by
  rw [fderiv_uncurry_comp_inl hf,
    show (fun x ↦ f x b) = fun _ ↦ f a b from funext fun x ↦ hconst x a b]
  exact fderiv_const_apply (f a b)

theorem differentiableAt_uncurry_snd {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} {g : F → G} {a : E} {b : F}
    (hfg : ∀ x y, f x y = g y) (hg : DifferentiableAt ℝ g b) :
    DifferentiableAt ℝ (Function.uncurry f) (a, b) := by
  rw [show Function.uncurry f = g ∘ ContinuousLinearMap.snd ℝ E F from by
    ext ⟨x, y⟩; exact hfg x y]
  exact hg.comp (a, b) (ContinuousLinearMap.snd ℝ E F).differentiableAt

end PartialFDeriv

/-- Jacobian upper-bound matrix `K := α₂ β₂ Ahat + α₂ β₁ diag(Ahat 1) + α₁ I`. -/
noncomputable def mpnnJacobianBoundMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {dims msgDims : ℕ → ℕ} (M : MPNNModel V dims msgDims) (α₁ α₂ β₁ β₂ : ℝ) : Matrix V V ℝ :=
  (α₂ * β₂) • M.shift + (α₂ * β₁) • Matrix.diagonal (M.shift *ᵥ 1) + α₁ • 1

theorem mpnnJacobianBoundMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    {dims msgDims : ℕ → ℕ} (M : MPNNModel V dims msgDims) (α₁ α₂ β₁ β₂ : ℝ) :
    mpnnJacobianBoundMatrix M α₁ α₂ β₁ β₂ =
      (α₂ * β₂) • M.shift + (α₂ * β₁) • Matrix.diagonal (M.shift *ᵥ 1) + α₁ • 1 := by
  unfold mpnnJacobianBoundMatrix
  exact (rfl :
    (α₂ * β₂) • M.shift + (α₂ * β₁) • Matrix.diagonal (M.shift *ᵥ 1) + α₁ • 1 = _)

theorem mpnnJacobianBoundMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    {dims msgDims : ℕ → ℕ} (M : MPNNModel V dims msgDims) (α₁ α₂ β₁ β₂ : ℝ) (i j : V) :
    mpnnJacobianBoundMatrix M α₁ α₂ β₁ β₂ i j =
      α₂ * β₂ * M.shift i j +
        (if i = j then α₂ * β₁ * ∑ l : V, M.shift i l + α₁ else 0) := by
  rw [mpnnJacobianBoundMatrix_def M]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    Matrix.one_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  split_ifs <;> ring

theorem mpnnJacobianBoundMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {dims msgDims : ℕ → ℕ} {M : MPNNModel V dims msgDims} {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hshift : ∀ i l : V, 0 ≤ M.shift i l) (i j : V) :
    0 ≤ mpnnJacobianBoundMatrix M α₁ α₂ β₁ β₂ i j := by
  rw [mpnnJacobianBoundMatrix_apply]
  refine add_nonneg (mul_nonneg (mul_nonneg hα₂ hβ₂) (hshift i j)) ?_
  split_ifs
  · exact add_nonneg (mul_nonneg (mul_nonneg hα₂ hβ₁)
      (Finset.sum_nonneg fun l _ ↦ hshift i l)) hα₁
  · exact le_rfl

/-- Differentiability at `X = 0` of every node representation along `r ≤ ℓ` MPNN layers. -/
theorem differentiableAt_mpnnEval {V : Type*} [Fintype V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (ℓ : ℕ)
    (hU_diff : ∀ r < ℓ, ∀ i : V, DifferentiableAt ℝ (Function.uncurry (M.updateFun (r + 1)))
      (mpnnEval M r 0 i,
        ∑ m : V, M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m)))
    (hM_diff : ∀ r < ℓ, ∀ i l : V, DifferentiableAt ℝ (Function.uncurry (M.msgFun (r + 1)))
      (mpnnEval M r 0 i, mpnnEval M r 0 l))
    {r : ℕ} (hr : r ≤ ℓ) (i : V) : DifferentiableAt ℝ (fun X ↦ mpnnEval M r X i) 0 := by
  induction r generalizing i with
  | zero =>
    let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin (dims 0))) i
    rw [show (fun X : V → EuclideanSpace ℝ (Fin (dims 0)) ↦ mpnnEval M 0 X i) = P from by
      ext X p; simp [P, mpnnEval_zero]]
    exact P.differentiableAt
  | succ r ih =>
    have hr_lt : r < ℓ := Nat.lt_of_succ_le hr
    have hHr : ∀ l : V, DifferentiableAt ℝ (fun X ↦ mpnnEval M r X l) 0 := fun l ↦ ih hr_lt.le l
    have hmsg : ∀ m : V,
        DifferentiableAt ℝ (fun X ↦ M.msgFun (r + 1) (mpnnEval M r X i) (mpnnEval M r X m)) 0 :=
      fun m ↦ by
        change DifferentiableAt ℝ
          (Function.uncurry (M.msgFun (r + 1)) ∘ fun X ↦ (mpnnEval M r X i, mpnnEval M r X m)) 0
        exact (hM_diff r hr_lt i m).comp 0 ((hHr i).prodMk (hHr m))
    have hagg : DifferentiableAt ℝ (fun X ↦ ∑ m : V,
        M.shift i m • M.msgFun (r + 1) (mpnnEval M r X i) (mpnnEval M r X m)) 0 :=
      DifferentiableAt.fun_sum fun m _ ↦ (hmsg m).const_smul (M.shift i m)
    rw [show (fun X ↦ mpnnEval M (r + 1) X i) = Function.uncurry (M.updateFun (r + 1)) ∘
        fun X ↦ (mpnnEval M r X i, ∑ m : V,
          M.shift i m • M.msgFun (r + 1) (mpnnEval M r X i) (mpnnEval M r X m)) from by
      ext X p; simp [mpnnEval_succ, mpnnStep_apply]]
    exact (hU_diff r hr_lt i).comp 0 ((hHr i).prodMk hagg)

section JacobianBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {dims msgDims : ℕ → ℕ}
  (M : MPNNModel V dims msgDims) (ℓ : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
  (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
  (hshift : ∀ i l : V, 0 ≤ M.shift i l)
  (hU_diff : ∀ r < ℓ, ∀ i : V, DifferentiableAt ℝ (Function.uncurry (M.updateFun (r + 1)))
    (mpnnEval M r 0 i,
      ∑ m : V, M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m)))
  (hM_diff : ∀ r < ℓ, ∀ i l : V, DifferentiableAt ℝ (Function.uncurry (M.msgFun (r + 1)))
    (mpnnEval M r 0 i, mpnnEval M r 0 l))
  (hU₁ : ∀ r < ℓ, ∀ i : V,
    ‖(fderiv ℝ (Function.uncurry (M.updateFun (r + 1))) (mpnnEval M r 0 i, ∑ m : V,
        M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m))).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (msgDims (r + 1)))))‖ ≤ α₁)
  (hU₂ : ∀ r < ℓ, ∀ i : V,
    ‖(fderiv ℝ (Function.uncurry (M.updateFun (r + 1))) (mpnnEval M r 0 i, ∑ m : V,
        M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m))).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (msgDims (r + 1)))))‖ ≤ α₂)
  (hM₁ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β₁)
  (hM₂ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β₂)

include hα₁ hα₂ hβ₁ hβ₂ hshift hU_diff hM_diff hU₁ hU₂ hM₁ hM₂

/-- Induced Euclidean operator-norm bound `‖[∇ H_i^{(r)}]_j‖ ≤ (K ^ r)_{ij}`
(`lemma:full_jacobian` in operator-norm form). -/
theorem norm_nodeBlockJacobian_mpnnEval_le {r : ℕ} (hr : r ≤ ℓ) (i j : V) :
    ‖nodeBlockJacobian (mpnnEval M r) i j‖ ≤
      (mpnnJacobianBoundMatrix M α₁ α₂ β₁ β₂ ^ r) i j := by
  let K := mpnnJacobianBoundMatrix M α₁ α₂ β₁ β₂
  change ‖nodeBlockJacobian (mpnnEval M r) i j‖ ≤ (K ^ r) i j
  induction r generalizing i j with
  | zero =>
    let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin (dims 0))) i
    have hproj :
        HasFDerivAt (fun X : V → EuclideanSpace ℝ (Fin (dims 0)) ↦ mpnnEval M 0 X i) P 0 := by
      rw [show (fun X : V → EuclideanSpace ℝ (Fin (dims 0)) ↦ mpnnEval M 0 X i) = P from by
        ext X p; simp [P, mpnnEval_zero]]
      exact P.hasFDerivAt
    rw [pow_zero, nodeBlockJacobian_def, hproj.fderiv]
    by_cases hij : i = j
    · subst hij
      rw [show P.comp
            (ContinuousLinearMap.single ℝ (fun _ : V ↦ EuclideanSpace ℝ (Fin (dims 0))) i) =
          ContinuousLinearMap.id ℝ _ from by ext v p; simp [P], Matrix.one_apply_eq]
      exact ContinuousLinearMap.norm_id_le
    · rw [show P.comp
            (ContinuousLinearMap.single ℝ (fun _ : V ↦ EuclideanSpace ℝ (Fin (dims 0))) j) =
          0 from by ext v p; simp [P, hij], norm_zero, Matrix.one_apply_ne hij]
  | succ r ih =>
    have hr_lt : r < ℓ := Nat.lt_of_succ_le hr
    let E₀ := EuclideanSpace ℝ (Fin (dims 0))
    let Er := EuclideanSpace ℝ (Fin (dims r))
    let Er1 := EuclideanSpace ℝ (Fin (dims (r + 1)))
    let Mr1 := EuclideanSpace ℝ (Fin (msgDims (r + 1)))
    let D : V → (V → E₀) →L[ℝ] Er := fun l ↦ fderiv ℝ (fun X ↦ mpnnEval M r X l) 0
    have hD : ∀ l : V, HasFDerivAt (fun X ↦ mpnnEval M r X l) (D l) 0 := fun l ↦
      (differentiableAt_mpnnEval M ℓ hU_diff hM_diff hr_lt.le l).hasFDerivAt
    let B₁ : V → Er →L[ℝ] Mr1 := fun m ↦
      (fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 m)).comp
        (ContinuousLinearMap.inl ℝ Er Er)
    let B₂ : V → Er →L[ℝ] Mr1 := fun m ↦
      (fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 m)).comp
        (ContinuousLinearMap.inr ℝ Er Er)
    have hagg : HasFDerivAt
        (fun X ↦ ∑ m : V, M.shift i m • M.msgFun (r + 1) (mpnnEval M r X i) (mpnnEval M r X m))
        (∑ m : V, M.shift i m • ((B₁ m).comp (D i) + (B₂ m).comp (D m))) 0 := by
      simpa using HasFDerivAt.fun_sum fun m _ ↦
        (hasFDerivAt_uncurry_comp (hM_diff r hr_lt i m) (hD i) (hD m)).const_smul (M.shift i m)
    let DU : Er × Mr1 →L[ℝ] Er1 := fderiv ℝ (Function.uncurry (M.updateFun (r + 1)))
      (mpnnEval M r 0 i, ∑ m : V, M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i)
        (mpnnEval M r 0 m))
    let A₁ : Er →L[ℝ] Er1 := DU.comp (ContinuousLinearMap.inl ℝ Er Mr1)
    let A₂ : Mr1 →L[ℝ] Er1 := DU.comp (ContinuousLinearMap.inr ℝ Er Mr1)
    have hfull : HasFDerivAt (fun X ↦ mpnnEval M (r + 1) X i)
        (A₁.comp (D i) + A₂.comp (∑ m : V, M.shift i m •
          ((B₁ m).comp (D i) + (B₂ m).comp (D m)))) 0 := by
      rw [show (fun X ↦ mpnnEval M (r + 1) X i) = fun X ↦ M.updateFun (r + 1) (mpnnEval M r X i)
          (∑ m : V, M.shift i m • M.msgFun (r + 1) (mpnnEval M r X i) (mpnnEval M r X m)) from by
        ext X p; simp [mpnnEval_succ, mpnnStep_apply]]
      exact hasFDerivAt_uncurry_comp (hU_diff r hr_lt i) (hD i) hagg
    have hblock : nodeBlockJacobian (mpnnEval M (r + 1)) i j =
        A₁.comp (nodeBlockJacobian (mpnnEval M r) i j) +
          (∑ m : V, M.shift i m • (A₂.comp ((B₁ m).comp (nodeBlockJacobian (mpnnEval M r) i j)))) +
          (∑ m : V, M.shift i m •
            (A₂.comp ((B₂ m).comp (nodeBlockJacobian (mpnnEval M r) m j)))) := by
      rw [nodeBlockJacobian_def, hfull.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      simp [nodeBlockJacobian_def, D, map_sum, Finset.sum_add_distrib, add_assoc]
      rfl
    have hcomp_le : ∀ {F₁ : Mr1 →L[ℝ] Er1} {F₂ : Er →L[ℝ] Mr1} {c₁ c₂ : ℝ},
        ‖F₁‖ ≤ c₁ → ‖F₂‖ ≤ c₂ → 0 ≤ c₁ → ∀ T : E₀ →L[ℝ] Er,
          ‖F₁.comp (F₂.comp T)‖ ≤ c₁ * c₂ * ‖T‖ := fun hF₁ hF₂ hc₁ T ↦ by
      rw [mul_assoc]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hF₁
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hF₂ (norm_nonneg _))) (norm_nonneg _) hc₁)
    have hterm1 : ‖A₁.comp (nodeBlockJacobian (mpnnEval M r) i j)‖ ≤
        α₁ * ‖nodeBlockJacobian (mpnnEval M r) i j‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hU₁ r hr_lt i) (norm_nonneg _))
    have hterm2 :
        ‖∑ m : V, M.shift i m • (A₂.comp ((B₁ m).comp (nodeBlockJacobian (mpnnEval M r) i j)))‖ ≤
          (α₂ * β₁ * ∑ m : V, M.shift i m) * ‖nodeBlockJacobian (mpnnEval M r) i j‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ m : V, ‖M.shift i m • (A₂.comp ((B₁ m).comp (nodeBlockJacobian (mpnnEval M r) i j)))‖
            ≤ ∑ m : V, M.shift i m * (α₂ * β₁ * ‖nodeBlockJacobian (mpnnEval M r) i j‖) :=
              Finset.sum_le_sum fun m _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (hshift i m)]
                exact mul_le_mul_of_nonneg_left
                  (hcomp_le (hU₂ r hr_lt i) (hM₁ r hr_lt i m) hα₂ _) (hshift i m)
        _ = (α₂ * β₁ * ∑ m : V, M.shift i m) * ‖nodeBlockJacobian (mpnnEval M r) i j‖ := by
              rw [← Finset.sum_mul]; ring
    have hterm3 :
        ‖∑ m : V, M.shift i m • (A₂.comp ((B₂ m).comp (nodeBlockJacobian (mpnnEval M r) m j)))‖ ≤
          ∑ m : V, (α₂ * β₂ * M.shift i m) * ‖nodeBlockJacobian (mpnnEval M r) m j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hshift i m)]
      exact (mul_le_mul_of_nonneg_left
        (hcomp_le (hU₂ r hr_lt i) (hM₂ r hr_lt i m) hα₂ _) (hshift i m)).trans_eq (by ring)
    have hnorm : ‖nodeBlockJacobian (mpnnEval M (r + 1)) i j‖ ≤
        ∑ m : V, K i m * ‖nodeBlockJacobian (mpnnEval M r) m j‖ := by
      rw [hblock]
      refine ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)).trans_eq ?_
      have hdiag :
          ∑ m : V, (if i = m then α₂ * β₁ * ∑ l : V, M.shift i l + α₁ else 0) *
              ‖nodeBlockJacobian (mpnnEval M r) m j‖ =
            (α₂ * β₁ * ∑ l : V, M.shift i l + α₁) * ‖nodeBlockJacobian (mpnnEval M r) i j‖ := by
        simp [Finset.sum_ite_eq, Finset.mem_univ]
      calc
        α₁ * ‖nodeBlockJacobian (mpnnEval M r) i j‖ +
            (α₂ * β₁ * ∑ m : V, M.shift i m) * ‖nodeBlockJacobian (mpnnEval M r) i j‖ +
            ∑ m : V, (α₂ * β₂ * M.shift i m) * ‖nodeBlockJacobian (mpnnEval M r) m j‖
            = (∑ m : V, (α₂ * β₂ * M.shift i m) * ‖nodeBlockJacobian (mpnnEval M r) m j‖) +
                ∑ m : V, (if i = m then α₂ * β₁ * ∑ l : V, M.shift i l + α₁ else 0) *
                  ‖nodeBlockJacobian (mpnnEval M r) m j‖ := by rw [hdiag]; ring
        _ = ∑ m : V, K i m * ‖nodeBlockJacobian (mpnnEval M r) m j‖ := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun m _ ↦ by
                simp only [K, mpnnJacobianBoundMatrix_apply]; ring
    refine hnorm.trans ?_
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (ih hr_lt.le m j)
      (mpnnJacobianBoundMatrix_nonneg hα₁ hα₂ hβ₁ hβ₂ hshift i m)

/-- Corrected `lemma:full_jacobian` (`main.tex:1524–1561`, `L1569`): entrywise bound on
`|∂(H_{ip}^{(ℓ)}) / ∂(X_{jq})|` at `X = 0` by `(K ^ ℓ)_{ij}`. -/
theorem abs_nodeMapPartial_mpnnEval_le (i j : V) (p : Fin (dims ℓ)) (q : Fin (dims 0)) :
    |nodeMapPartial (mpnnEval M ℓ) i j p q| ≤
      (mpnnJacobianBoundMatrix M α₁ α₂ β₁ β₂ ^ ℓ) i j :=
  (abs_nodeMapPartial_le_norm_nodeBlockJacobian
    (differentiableAt_mpnnEval M ℓ hU_diff hM_diff le_rfl i) j p q).trans
    (norm_nodeBlockJacobian_mpnnEval_le M ℓ α₁ α₂ β₁ β₂ hα₁ hα₂ hβ₁ hβ₂ hshift
      hU_diff hM_diff hU₁ hU₂ hM₁ hM₂ le_rfl i j)

end JacobianBounds

/-! ### 2. Matrix Binomial, Anisotropic Shift, and Vandermonde Collapse -/

/-- `c₁ • I` commutes with `c₂ • S` for any square matrix `S`. -/
theorem commute_smul_one_smul {V : Type*} [Fintype V] [DecidableEq V]
    (c₁ c₂ : ℝ) (S : Matrix V V ℝ) : Commute (c₁ • (1 : Matrix V V ℝ)) (c₂ • S) := by
  rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]

/-- Matrix binomial expansion `(c₁ • I + c₂ • S)^ℓ = ∑_{s=0}^ℓ C(ℓ, s) c₁^{ℓ-s} c₂^s S^s`. -/
theorem smul_one_add_smul_pow {V : Type*} [Fintype V] [DecidableEq V]
    (c₁ c₂ : ℝ) (S : Matrix V V ℝ) (ℓ : ℕ) :
    (c₁ • (1 : Matrix V V ℝ) + c₂ • S) ^ ℓ = ∑ s ∈ Finset.range (ℓ + 1),
      ((ℓ.choose s : ℝ) * c₁ ^ (ℓ - s) * c₂ ^ s) • S ^ s := by
  rw [add_comm, (commute_smul_one_smul c₁ c₂ S).symm.add_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [smul_pow, one_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Anisotropic effective shift matrix `Ahat + diag(Ahat 1)`. -/
noncomputable def anisotropicShift {V : Type*} [Fintype V] [DecidableEq V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) : Matrix V V ℝ :=
  M.shift + Matrix.diagonal (M.shift *ᵥ 1)

theorem anisotropicShift_def {V : Type*} [Fintype V] [DecidableEq V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) :
    anisotropicShift M = M.shift + Matrix.diagonal (M.shift *ᵥ 1) := by
  unfold anisotropicShift
  exact (rfl : M.shift + Matrix.diagonal (M.shift *ᵥ 1) = _)

theorem anisotropicShift_apply {V : Type*} [Fintype V] [DecidableEq V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (i j : V) :
    anisotropicShift M i j = M.shift i j + if i = j then ∑ l : V, M.shift i l else 0 := by
  rw [anisotropicShift_def M]; simp [Matrix.diagonal_apply, Matrix.mulVec, dotProduct]

theorem anisotropicShift_nonneg {V : Type*} [Fintype V] [DecidableEq V] {dims msgDims : ℕ → ℕ}
    {M : MPNNModel V dims msgDims} (hshift : ∀ i l : V, 0 ≤ M.shift i l) (i j : V) :
    0 ≤ anisotropicShift M i j := by
  rw [anisotropicShift_apply]
  refine add_nonneg (hshift i j) ?_
  split_ifs
  · exact Finset.sum_nonneg fun l _ ↦ hshift i l
  · exact le_rfl

theorem anisotropicShift_isSymm {V : Type*} [Fintype V] [DecidableEq V] {dims msgDims : ℕ → ℕ}
    {M : MPNNModel V dims msgDims} (hS : M.shift.IsSymm) : (anisotropicShift M).IsSymm := by
  rw [anisotropicShift_def]; exact hS.add (Matrix.isSymm_diagonal _)

theorem mpnnJacobianBoundMatrix_eq_anisotropicShift {V : Type*} [Fintype V] [DecidableEq V]
    {dims msgDims : ℕ → ℕ} (M : MPNNModel V dims msgDims) (α₁ α₂ β : ℝ) :
    mpnnJacobianBoundMatrix M α₁ α₂ β β = α₁ • 1 + (α₂ * β) • anisotropicShift M := by
  rw [mpnnJacobianBoundMatrix_def M, anisotropicShift_def M]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem mpnnJacobianBoundMatrix_eq_isotropic {V : Type*} [Fintype V] [DecidableEq V]
    {dims msgDims : ℕ → ℕ} (M : MPNNModel V dims msgDims) (α₁ α₂ β : ℝ) :
    mpnnJacobianBoundMatrix M α₁ α₂ 0 β = α₁ • 1 + (α₂ * β) • M.shift := by
  rw [mpnnJacobianBoundMatrix_def M]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem pow_smul_one_add_smul_apply_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {α₁ c : ℝ} (hα₁ : 0 ≤ α₁) (hc : 0 ≤ c) {S : Matrix V V ℝ} (hS : ∀ a b : V, 0 ≤ S a b)
    (ℓ : ℕ) (i j : V) : 0 ≤ ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j := by
  refine Matrix.pow_apply_nonneg (fun a b ↦ ?_) ℓ i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg hα₁ (by simp [Matrix.one_apply]; split_ifs <;> norm_num))
    (mul_nonneg hc (hS a b))

private theorem pow_smul_one_add_smul_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    (α₁ c : ℝ) (S : Matrix V V ℝ) (ℓ : ℕ) (i j k : V) :
    ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j *
        ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i k =
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        ((ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * c ^ (s + t)) *
          ((S ^ s) i j * (S ^ t) i k) := by
  have hK : ∀ b : V, ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i b =
      ∑ s ∈ Finset.range (ℓ + 1),
        ((ℓ.choose s : ℝ) * α₁ ^ (ℓ - s) * c ^ s) * (S ^ s) i b := fun b ↦ by
    rw [smul_one_add_smul_pow]; simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hK j, hK k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have htle : t ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [← show α₁ ^ (ℓ - s) * α₁ ^ (ℓ - t) = α₁ ^ (2 * ℓ - s - t) by
    rw [← pow_add, show (ℓ - s) + (ℓ - t) = 2 * ℓ - s - t by omega], ← (pow_add c s t).symm]
  ring

private theorem abs_signalSensitivity_le_of_bound {V κ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] {dIn dOut : ℕ}
    {H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))}
    {y : V → κ} {S : Matrix V V ℝ} {ℓ : ℕ} {α₁ c : ℝ} {i : V} {p : Fin dOut} {q r : Fin dIn}
    (hα₁ : 0 ≤ α₁) (hc : 0 ≤ c) (hS : ∀ a b : V, 0 ≤ S a b)
    (hbound : ∀ j : V, ∀ pq : Fin dIn,
      |nodeMapPartial H i j p pq| ≤ ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j) :
    |signalSensitivity H y i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * c ^ (s + t) *
          classBottleneckScore S s t y i := by
  rw [signalSensitivity_def]
  have htri : |∑ j : V, ∑ k : V, nodeMapPartial H i j p q * nodeMapPartial H i k p r *
        kroneckerDelta (y j) (y k)| ≤
      ∑ j : V, ∑ k : V, ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j *
        ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i k * kroneckerDelta (y j) (y k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (kroneckerDelta_nonneg (y j) (y k))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hbound j q) (hbound k r) (abs_nonneg _)
      (pow_smul_one_add_smul_apply_nonneg hα₁ hc hS ℓ i j)) (kroneckerDelta_nonneg (y j) (y k))
  refine htri.trans_eq ?_
  simp_rw [pow_smul_one_add_smul_mul_eq, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (ℓ + 1))]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [classBottleneckScore_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private theorem abs_globalSensitivity_le_of_bound {V : Type*} [Fintype V] [DecidableEq V]
    {dIn dOut : ℕ}
    {H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))}
    {S : Matrix V V ℝ} {ℓ : ℕ} {α₁ c : ℝ} {i : V} {p : Fin dOut} {q r : Fin dIn}
    (hα₁ : 0 ≤ α₁) (hc : 0 ≤ c) (hS : ∀ a b : V, 0 ≤ S a b)
    (hbound : ∀ j : V, ∀ pq : Fin dIn,
      |nodeMapPartial H i j p pq| ≤ ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j) :
    |globalSensitivity H i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * c ^ (s + t) *
          totalBottleneckScore S s t i := by
  have h := abs_signalSensitivity_le_of_bound (y := fun _ : V ↦ ())
    (p := p) (q := q) (r := r) hα₁ hc hS hbound
  simpa [signalSensitivity_def, globalSensitivity_def, classBottleneckScore_def,
    totalBottleneckScore_def] using h

private theorem abs_noiseSensitivity_le_of_bound {V : Type*} [Fintype V] [DecidableEq V]
    {dIn dOut : ℕ}
    {H : (V → EuclideanSpace ℝ (Fin dIn)) → (V → EuclideanSpace ℝ (Fin dOut))}
    {S : Matrix V V ℝ} {ℓ : ℕ} {α₁ c : ℝ} {i : V} {p : Fin dOut} {q r : Fin dIn}
    (hα₁ : 0 ≤ α₁) (hc : 0 ≤ c) (hS : ∀ a b : V, 0 ≤ S a b)
    (hbound : ∀ j : V, ∀ pq : Fin dIn,
      |nodeMapPartial H i j p pq| ≤ ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j) :
    |noiseSensitivity H i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * c ^ (s + t) *
          selfBottleneckScore S s t i := by
  rw [noiseSensitivity_def]
  have htri : |∑ j : V, nodeMapPartial H i j p q * nodeMapPartial H i j p r| ≤
      ∑ j : V, ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j *
        ((α₁ • (1 : Matrix V V ℝ) + c • S) ^ ℓ) i j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (hbound j q) (hbound j r) (abs_nonneg _)
      (pow_smul_one_add_smul_apply_nonneg hα₁ hc hS ℓ i j)
  refine htri.trans_eq ?_
  simp_rw [pow_smul_one_add_smul_mul_eq]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (ℓ + 1))]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [selfBottleneckScore_def, Finset.mul_sum]

/-- Vandermonde binomial sum collapse used in `corollary:avg_sensitivity_bounds`. -/
theorem sum_choose_mul_choose_vandermonde (ℓ : ℕ) (α₁ c : ℝ) (f : ℕ → ℝ) :
    ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * c ^ (s + t) * f (s + t) =
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * c ^ u * f u := by
  let F : ℕ × ℕ → ℝ := fun st ↦ (ℓ.choose st.1 : ℝ) * (ℓ.choose st.2 : ℝ) *
    α₁ ^ (2 * ℓ - st.1 - st.2) * c ^ (st.1 + st.2) * f (st.1 + st.2)
  change (∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1), F (s, t)) = _
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * ℓ + 1))
    (g := fun st : ℕ × ℕ ↦ st.1 + st.2) (fun st hst ↦ by
      simp only [Finset.mem_product, Finset.mem_range] at hst ⊢; omega)]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hsub :
      ∑ st ∈ (Finset.range (ℓ + 1) ×ˢ Finset.range (ℓ + 1)).filter (fun st ↦ st.1 + st.2 = u),
          F st = ∑ st ∈ Finset.antidiagonal u, F st := by
    refine Finset.sum_subset (fun st hst ↦ by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hst ⊢; exact hst.2)
      fun st hanti hnot ↦ ?_
    rw [Finset.mem_antidiagonal] at hanti
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
    rcases (show ℓ < st.1 ∨ ℓ < st.2 by omega) with h1 | h2
    · simp [F, Nat.choose_eq_zero_of_lt h1]
    · simp [F, Nat.choose_eq_zero_of_lt h2]
  have hterm : ∑ st ∈ Finset.antidiagonal u, F st =
      (∑ st ∈ Finset.antidiagonal u, (ℓ.choose st.1 : ℝ) * (ℓ.choose st.2 : ℝ)) *
        (α₁ ^ (2 * ℓ - u) * c ^ u * f u) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun st hst ↦ ?_
    rw [Finset.mem_antidiagonal] at hst; simp only [F]
    rw [show 2 * ℓ - st.1 - st.2 = 2 * ℓ - (st.1 + st.2) by omega, hst]; ring
  have hvand : (∑ st ∈ Finset.antidiagonal u, (ℓ.choose st.1 : ℝ) * (ℓ.choose st.2 : ℝ)) =
      ((2 * ℓ).choose u : ℝ) := by
    have hnat : (2 * ℓ).choose u = ∑ st ∈ Finset.antidiagonal u, ℓ.choose st.1 * ℓ.choose st.2 :=
      two_mul ℓ ▸ Nat.add_choose_eq ℓ ℓ u
    exact_mod_cast hnat.symm
  rw [hsub, hterm, hvand]; ring

theorem inv_card_mul_sum_classBottleneckScore_eq {V κ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] (S : Matrix V V ℝ) (s t : ℕ) (y : V → κ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, classBottleneckScore S s t y i =
      weightedHomophily ((S ^ s)ᵀ * S ^ t) y := by
  rw [weightedHomophily_def]; congr 1
  simp_rw [classBottleneckScore_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]

theorem inv_card_mul_sum_totalBottleneckScore_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Matrix V V ℝ) (s t : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, totalBottleneckScore S s t i =
      totalConnectivity ((S ^ s)ᵀ * S ^ t) := by
  rw [totalConnectivity_def]; congr 1
  simp_rw [totalBottleneckScore_def, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]

theorem inv_card_mul_sum_selfBottleneckScore_eq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Matrix V V ℝ) (s t : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, selfBottleneckScore S s t i =
      selfConnectivity ((S ^ s)ᵀ * S ^ t) := by
  rw [selfConnectivity_def]; congr 1
  simp_rw [selfBottleneckScore_def, Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_comm

theorem inv_card_mul_sum_classBottleneckScore_eq_higherOrderHomophily {V κ : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq κ] {S : Matrix V V ℝ} (hS : S.IsSymm) (s t : ℕ) (y : V → κ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, classBottleneckScore S s t y i =
      higherOrderHomophily S (s + t) y := by
  rw [inv_card_mul_sum_classBottleneckScore_eq, higherOrderHomophily_def,
    Matrix.transpose_pow, hS.eq, ← pow_add]

theorem inv_card_mul_sum_totalBottleneckScore_eq_higherOrderTotalConn {V : Type*} [Fintype V]
    [DecidableEq V] {S : Matrix V V ℝ} (hS : S.IsSymm) (s t : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, totalBottleneckScore S s t i =
      higherOrderTotalConn S (s + t) := by
  rw [inv_card_mul_sum_totalBottleneckScore_eq, higherOrderTotalConn_def,
    Matrix.transpose_pow, hS.eq, ← pow_add]

theorem inv_card_mul_sum_selfBottleneckScore_eq_higherOrderSelfConn {V : Type*} [Fintype V]
    [DecidableEq V] {S : Matrix V V ℝ} (hS : S.IsSymm) (s t : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : V, selfBottleneckScore S s t i =
      higherOrderSelfConn S (s + t) := by
  rw [inv_card_mul_sum_selfBottleneckScore_eq, higherOrderSelfConn_def,
    Matrix.transpose_pow, hS.eq, ← pow_add]

private theorem abs_avg_double_sum_le {V : Type*} [Fintype V] (ℓ : ℕ) (w : ℕ → ℕ → ℝ)
    (f : V → ℝ) (score : ℕ → ℕ → V → ℝ) (agg : ℕ → ℕ → ℝ)
    (hloc : ∀ i : V, |f i| ≤ ∑ s ∈ Finset.range (ℓ + 1),
      ∑ t ∈ Finset.range (ℓ + 1), w s t * score s t i)
    (hagg : ∀ s t : ℕ, (Fintype.card V : ℝ)⁻¹ * ∑ i : V, score s t i = agg s t) :
    |(Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1), w s t * agg s t := by
  have havg : |(Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i| ≤
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V,
        ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1), w s t * score s t i := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hloc i))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine havg.trans_eq ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← hagg s t]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem avg_symm_vandermonde {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : S.IsSymm) (ℓ : ℕ) (α₁ c avg : ℝ)
    (g : Matrix V V ℝ → ℝ) (h : ℕ → ℝ) (hdef : ∀ u, h u = g (S ^ u))
    (havg : |avg| ≤ ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
      (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * c ^ (s + t) *
        g ((S ^ s)ᵀ * S ^ t)) :
    |avg| ≤ ∑ u ∈ Finset.range (2 * ℓ + 1),
      ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * c ^ u * h u := by
  refine havg.trans_eq ?_
  simp_rw [show ∀ s t : ℕ, g ((S ^ s)ᵀ * S ^ t) = h (s + t) from fun s t ↦ by
    rw [hdef, Matrix.transpose_pow, hS.eq, ← pow_add]]
  exact sum_choose_mul_choose_vandermonde ℓ α₁ c h

/-- Source-independent message functions have vanishing `∇₁ M_{r+1}`. -/
theorem fderiv_msgFun_inl_le_zero_of_indep {V : Type*} [Fintype V] {dims msgDims : ℕ → ℕ}
    (M : MPNNModel V dims msgDims) (ℓ : ℕ)
    (hiso : ∀ r < ℓ, ∀ h₁ h₂ h' : EuclideanSpace ℝ (Fin (dims r)),
      M.msgFun (r + 1) h₁ h' = M.msgFun (r + 1) h₂ h')
    (hM_diff : ∀ r < ℓ, ∀ i l : V, DifferentiableAt ℝ (Function.uncurry (M.msgFun (r + 1)))
      (mpnnEval M r 0 i, mpnnEval M r 0 l)) :
    ∀ r < ℓ, ∀ i l : V,
      ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1)))
          (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
            (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ 0 := fun r hr i l ↦ by
  have hzero :=
    fderiv_uncurry_comp_inl_eq_zero_of_const_fst (E := EuclideanSpace ℝ (Fin (dims r)))
      (F := EuclideanSpace ℝ (Fin (dims r))) (f := M.msgFun (r + 1)) (hM_diff r hr i l)
      (hiso r hr)
  rw [hzero, norm_zero]

/-- When `α₁ = 0`, the double binomial sum collapses to the single `(ℓ, ℓ)` term `c^{2ℓ} f ℓ ℓ`. -/
theorem sum_choose_zero_pow_eq (ℓ : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * (0 : ℝ) ^ (2 * ℓ - s - t) * c ^ (s + t) * f s t =
      c ^ (2 * ℓ) * f ℓ ℓ := by
  rw [Finset.sum_eq_single ℓ]
  · rw [Finset.sum_eq_single ℓ]
    · simp [Nat.choose_self, two_mul]
    · intro t ht hne
      have hlt : t < ℓ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hne
      simp [zero_pow (by omega : 2 * ℓ - ℓ - t ≠ 0)]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) h
  · intro s hs hne
    have hlt : s < ℓ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hne
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have htle : t ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    simp [zero_pow (by omega : 2 * ℓ - s - t ≠ 0)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self ℓ)) h

/-- When `α₁ = 0`, the Vandermonde single sum collapses to `c^{2ℓ} f (2ℓ)`. -/
theorem sum_choose_zero_pow_single_eq (ℓ : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * (0 : ℝ) ^ (2 * ℓ - u) * c ^ u * f u =
      c ^ (2 * ℓ) * f (2 * ℓ) := by
  rw [Finset.sum_eq_single (2 * ℓ)]
  · simp [Nat.choose_self]
  · intro u hu hne
    have hlt : u < 2 * ℓ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) hne
    simp [zero_pow (by omega : 2 * ℓ - u ≠ 0)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (2 * ℓ))) h

/-! ### 3. Local & Averaged Sensitivity Bounds (`theorem:general_signal_sensntivity_bound`,
`corollary:avg_sensitivity_bounds`) -/

section AllSensitivityBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {dims msgDims : ℕ → ℕ}
  (M : MPNNModel V dims msgDims) (ℓ : ℕ) (α₂ β : ℝ) (hα₂ : 0 ≤ α₂) (hβ : 0 ≤ β)
  (hshift : ∀ i l : V, 0 ≤ M.shift i l)
  (hU_diff : ∀ r < ℓ, ∀ i : V, DifferentiableAt ℝ (Function.uncurry (M.updateFun (r + 1)))
    (mpnnEval M r 0 i,
      ∑ m : V, M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m)))
  (hM_diff : ∀ r < ℓ, ∀ i l : V, DifferentiableAt ℝ (Function.uncurry (M.msgFun (r + 1)))
    (mpnnEval M r 0 i, mpnnEval M r 0 l))
  (hU₂ : ∀ r < ℓ, ∀ i : V,
    ‖(fderiv ℝ (Function.uncurry (M.updateFun (r + 1))) (mpnnEval M r 0 i, ∑ m : V,
        M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m))).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (msgDims (r + 1)))))‖ ≤ α₂)

section WithSelfBound

variable (α₁ : ℝ) (hα₁ : 0 ≤ α₁)
  (hU₁ : ∀ r < ℓ, ∀ i : V,
    ‖(fderiv ℝ (Function.uncurry (M.updateFun (r + 1))) (mpnnEval M r 0 i, ∑ m : V,
        M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m))).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (msgDims (r + 1)))))‖ ≤ α₁)

section AnisotropicBounds

variable
  (hM₁ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β)
  (hM₂ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β)

include hα₂ hβ hshift hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂

/-- Anisotropic local signal sensitivity bound (`theorem:general_signal_sensntivity_bound`). -/
theorem abs_signalSensitivity_mpnnEval_anisotropic_le {κ : Type*} [DecidableEq κ]
    (y : V → κ) (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |signalSensitivity (mpnnEval M ℓ) y i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          classBottleneckScore (anisotropicShift M) s t y i := by
  refine abs_signalSensitivity_le_of_bound hα₁ (mul_nonneg hα₂ hβ)
    (anisotropicShift_nonneg hshift) fun j pq ↦ ?_
  rw [← mpnnJacobianBoundMatrix_eq_anisotropicShift]
  exact abs_nodeMapPartial_mpnnEval_le M ℓ α₁ α₂ β β hα₁ hα₂ hβ hβ hshift
    hU_diff hM_diff hU₁ hU₂ hM₁ hM₂ i j p pq

/-- Anisotropic local global-sensitivity bound (`theorem:general_signal_sensntivity_bound`). -/
theorem abs_globalSensitivity_mpnnEval_anisotropic_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |globalSensitivity (mpnnEval M ℓ) i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          totalBottleneckScore (anisotropicShift M) s t i := by
  simpa [signalSensitivity_def, globalSensitivity_def, classBottleneckScore_def,
    totalBottleneckScore_def] using
    abs_signalSensitivity_mpnnEval_anisotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
      α₁ hα₁ hU₁ hM₁ hM₂ (fun _ : V ↦ ()) i p q r

/-- Anisotropic local noise sensitivity bound (`theorem:general_signal_sensntivity_bound`). -/
theorem abs_noiseSensitivity_mpnnEval_anisotropic_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |noiseSensitivity (mpnnEval M ℓ) i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          selfBottleneckScore (anisotropicShift M) s t i := by
  refine abs_noiseSensitivity_le_of_bound hα₁ (mul_nonneg hα₂ hβ)
    (anisotropicShift_nonneg hshift) fun j pq ↦ ?_
  rw [← mpnnJacobianBoundMatrix_eq_anisotropicShift]
  exact abs_nodeMapPartial_mpnnEval_le M ℓ α₁ α₂ β β hα₁ hα₂ hβ hβ hshift
    hU_diff hM_diff hU₁ hU₂ hM₁ hM₂ i j p pq

/-- General (possibly asymmetric shift) anisotropic average signal sensitivity bound. -/
theorem abs_avgSignalSensitivity_mpnnEval_anisotropic_le {κ : Type*} [DecidableEq κ]
    (y : V → κ) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgSignalSensitivity (mpnnEval M ℓ) y p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          weightedHomophily (((anisotropicShift M) ^ s)ᵀ * (anisotropicShift M) ^ t) y := by
  rw [avgSignalSensitivity_def]
  exact abs_avg_double_sum_le ℓ _ _ _ _
    (fun i ↦ abs_signalSensitivity_mpnnEval_anisotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ y i p q r)
    fun s t ↦ inv_card_mul_sum_classBottleneckScore_eq _ s t y

/-- General (possibly asymmetric shift) anisotropic average global sensitivity bound. -/
theorem abs_avgGlobalSensitivity_mpnnEval_anisotropic_le
    (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgGlobalSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          totalConnectivity (((anisotropicShift M) ^ s)ᵀ * (anisotropicShift M) ^ t) := by
  simpa [avgSignalSensitivity_def, avgGlobalSensitivity_def, signalSensitivity_def,
    globalSensitivity_def, weightedHomophily_def, totalConnectivity_def] using
    abs_avgSignalSensitivity_mpnnEval_anisotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
      α₁ hα₁ hU₁ hM₁ hM₂ (fun _ : V ↦ ()) p q r

/-- General (possibly asymmetric shift) anisotropic average noise sensitivity bound. -/
theorem abs_avgNoiseSensitivity_mpnnEval_anisotropic_le
    (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgNoiseSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          selfConnectivity (((anisotropicShift M) ^ s)ᵀ * (anisotropicShift M) ^ t) := by
  rw [avgNoiseSensitivity_def]
  exact abs_avg_double_sum_le ℓ _ _ _ _
    (fun i ↦ abs_noiseSensitivity_mpnnEval_anisotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ i p q r)
    fun s t ↦ inv_card_mul_sum_selfBottleneckScore_eq _ s t

/-- Symmetric-shift anisotropic average signal sensitivity bound. -/
theorem abs_avgSignalSensitivity_mpnnEval_anisotropic_le_of_isSymm {κ : Type*} [DecidableEq κ]
    (hSymm : M.shift.IsSymm) (y : V → κ) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgSignalSensitivity (mpnnEval M ℓ) y p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderHomophily (anisotropicShift M) u y :=
  avg_symm_vandermonde (anisotropicShift_isSymm hSymm) ℓ α₁ (α₂ * β) _
    (fun A ↦ weightedHomophily A y) _ (fun u ↦ higherOrderHomophily_def _ u y)
    (abs_avgSignalSensitivity_mpnnEval_anisotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ y p q r)

/-- Symmetric-shift anisotropic average global sensitivity bound. -/
theorem abs_avgGlobalSensitivity_mpnnEval_anisotropic_le_of_isSymm
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgGlobalSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderTotalConn (anisotropicShift M) u :=
  avg_symm_vandermonde (anisotropicShift_isSymm hSymm) ℓ α₁ (α₂ * β) _
    totalConnectivity _ (fun u ↦ higherOrderTotalConn_def _ u)
    (abs_avgGlobalSensitivity_mpnnEval_anisotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ p q r)

/-- Symmetric-shift anisotropic average noise sensitivity bound. -/
theorem abs_avgNoiseSensitivity_mpnnEval_anisotropic_le_of_isSymm
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgNoiseSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderSelfConn (anisotropicShift M) u :=
  avg_symm_vandermonde (anisotropicShift_isSymm hSymm) ℓ α₁ (α₂ * β) _
    selfConnectivity _ (fun u ↦ higherOrderSelfConn_def _ u)
    (abs_avgNoiseSensitivity_mpnnEval_anisotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ p q r)

end AnisotropicBounds

section IsotropicBounds

variable
  (hM₁ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ 0)
  (hM₂ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β)

include hα₂ hβ hshift hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂

/-- Isotropic local signal sensitivity bound (`β₁ = 0`). -/
theorem abs_signalSensitivity_mpnnEval_isotropic_le {κ : Type*} [DecidableEq κ]
    (y : V → κ) (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |signalSensitivity (mpnnEval M ℓ) y i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          classBottleneckScore M.shift s t y i := by
  refine abs_signalSensitivity_le_of_bound hα₁ (mul_nonneg hα₂ hβ) hshift fun j pq ↦ ?_
  rw [← mpnnJacobianBoundMatrix_eq_isotropic]
  exact abs_nodeMapPartial_mpnnEval_le M ℓ α₁ α₂ 0 β hα₁ hα₂ le_rfl hβ hshift
    hU_diff hM_diff hU₁ hU₂ hM₁ hM₂ i j p pq

/-- Isotropic local global-sensitivity bound (`β₁ = 0`). -/
theorem abs_globalSensitivity_mpnnEval_isotropic_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |globalSensitivity (mpnnEval M ℓ) i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          totalBottleneckScore M.shift s t i := by
  simpa [signalSensitivity_def, globalSensitivity_def, classBottleneckScore_def,
    totalBottleneckScore_def] using
    abs_signalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
      α₁ hα₁ hU₁ hM₁ hM₂ (fun _ : V ↦ ()) i p q r

/-- Isotropic local noise sensitivity bound (`β₁ = 0`). -/
theorem abs_noiseSensitivity_mpnnEval_isotropic_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |noiseSensitivity (mpnnEval M ℓ) i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          selfBottleneckScore M.shift s t i := by
  refine abs_noiseSensitivity_le_of_bound hα₁ (mul_nonneg hα₂ hβ) hshift fun j pq ↦ ?_
  rw [← mpnnJacobianBoundMatrix_eq_isotropic]
  exact abs_nodeMapPartial_mpnnEval_le M ℓ α₁ α₂ 0 β hα₁ hα₂ le_rfl hβ hshift
    hU_diff hM_diff hU₁ hU₂ hM₁ hM₂ i j p pq

/-- General (possibly asymmetric shift) isotropic average signal sensitivity bound. -/
theorem abs_avgSignalSensitivity_mpnnEval_isotropic_le {κ : Type*} [DecidableEq κ]
    (y : V → κ) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgSignalSensitivity (mpnnEval M ℓ) y p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          weightedHomophily ((M.shift ^ s)ᵀ * M.shift ^ t) y := by
  rw [avgSignalSensitivity_def]
  exact abs_avg_double_sum_le ℓ _ _ _ _
    (fun i ↦ abs_signalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ y i p q r)
    fun s t ↦ inv_card_mul_sum_classBottleneckScore_eq _ s t y

/-- General (possibly asymmetric shift) isotropic average global sensitivity bound. -/
theorem abs_avgGlobalSensitivity_mpnnEval_isotropic_le
    (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgGlobalSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          totalConnectivity ((M.shift ^ s)ᵀ * M.shift ^ t) := by
  simpa [avgSignalSensitivity_def, avgGlobalSensitivity_def, signalSensitivity_def,
    globalSensitivity_def, weightedHomophily_def, totalConnectivity_def] using
    abs_avgSignalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
      α₁ hα₁ hU₁ hM₁ hM₂ (fun _ : V ↦ ()) p q r

/-- General (possibly asymmetric shift) isotropic average noise sensitivity bound. -/
theorem abs_avgNoiseSensitivity_mpnnEval_isotropic_le
    (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgNoiseSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          selfConnectivity ((M.shift ^ s)ᵀ * M.shift ^ t) := by
  rw [avgNoiseSensitivity_def]
  exact abs_avg_double_sum_le ℓ _ _ _ _
    (fun i ↦ abs_noiseSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ i p q r)
    fun s t ↦ inv_card_mul_sum_selfBottleneckScore_eq _ s t

/-- Symmetric-shift average signal sensitivity bound (`corollary:avg_sensitivity_bounds`). -/
theorem abs_avgSignalSensitivity_mpnnEval_isotropic_le_of_isSymm {κ : Type*} [DecidableEq κ]
    (hSymm : M.shift.IsSymm) (y : V → κ) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgSignalSensitivity (mpnnEval M ℓ) y p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderHomophily M.shift u y :=
  avg_symm_vandermonde hSymm ℓ α₁ (α₂ * β) _ (fun A ↦ weightedHomophily A y) _
    (fun u ↦ higherOrderHomophily_def _ u y)
    (abs_avgSignalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ y p q r)

/-- Symmetric-shift average global sensitivity bound (`corollary:avg_sensitivity_bounds`). -/
theorem abs_avgGlobalSensitivity_mpnnEval_isotropic_le_of_isSymm
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgGlobalSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderTotalConn M.shift u :=
  avg_symm_vandermonde hSymm ℓ α₁ (α₂ * β) _ totalConnectivity _
    (fun u ↦ higherOrderTotalConn_def _ u)
    (abs_avgGlobalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ p q r)

/-- Symmetric-shift average noise sensitivity bound (`corollary:avg_sensitivity_bounds`). -/
theorem abs_avgNoiseSensitivity_mpnnEval_isotropic_le_of_isSymm
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgNoiseSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderSelfConn M.shift u :=
  avg_symm_vandermonde hSymm ℓ α₁ (α₂ * β) _ selfConnectivity _
    (fun u ↦ higherOrderSelfConn_def _ u)
    (abs_avgNoiseSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift
      hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₁ hM₂ p q r)

end IsotropicBounds

section IsotropicMsgIndep

variable
  (hiso : ∀ r < ℓ, ∀ h₁ h₂ h' : EuclideanSpace ℝ (Fin (dims r)),
    M.msgFun (r + 1) h₁ h' = M.msgFun (r + 1) h₂ h')
  (hM₂ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β)

include hα₂ hβ hshift hiso hU_diff hM_diff hU₂ α₁ hα₁ hU₁ hM₂

/-- Isotropic local signal sensitivity bound when `M.msgFun` is source-independent. -/
theorem abs_signalSensitivity_mpnnEval_isotropic_le_of_msgFun_indep {κ : Type*} [DecidableEq κ]
    (y : V → κ) (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |signalSensitivity (mpnnEval M ℓ) y i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          classBottleneckScore M.shift s t y i :=
  abs_signalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
    α₁ hα₁ hU₁ (fderiv_msgFun_inl_le_zero_of_indep M ℓ hiso hM_diff) hM₂ y i p q r

/-- Isotropic local global-sensitivity bound when `M.msgFun` is source-independent. -/
theorem abs_globalSensitivity_mpnnEval_isotropic_le_of_msgFun_indep
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |globalSensitivity (mpnnEval M ℓ) i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          totalBottleneckScore M.shift s t i :=
  abs_globalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
    α₁ hα₁ hU₁ (fderiv_msgFun_inl_le_zero_of_indep M ℓ hiso hM_diff) hM₂ i p q r

/-- Isotropic local noise sensitivity bound when `M.msgFun` is source-independent. -/
theorem abs_noiseSensitivity_mpnnEval_isotropic_le_of_msgFun_indep
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |noiseSensitivity (mpnnEval M ℓ) i p q r| ≤
      ∑ s ∈ Finset.range (ℓ + 1), ∑ t ∈ Finset.range (ℓ + 1),
        (ℓ.choose s : ℝ) * (ℓ.choose t : ℝ) * α₁ ^ (2 * ℓ - s - t) * (α₂ * β) ^ (s + t) *
          selfBottleneckScore M.shift s t i :=
  abs_noiseSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
    α₁ hα₁ hU₁ (fderiv_msgFun_inl_le_zero_of_indep M ℓ hiso hM_diff) hM₂ i p q r

/-- Symmetric-shift average signal sensitivity bound under source-independent `M.msgFun`. -/
theorem abs_avgSignalSensitivity_mpnnEval_isotropic_le_of_isSymm_of_msgFun_indep
    {κ : Type*} [DecidableEq κ] (hSymm : M.shift.IsSymm) (y : V → κ)
    (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgSignalSensitivity (mpnnEval M ℓ) y p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderHomophily M.shift u y :=
  abs_avgSignalSensitivity_mpnnEval_isotropic_le_of_isSymm M ℓ α₂ β hα₂ hβ hshift
    hU_diff hM_diff hU₂ α₁ hα₁ hU₁ (fderiv_msgFun_inl_le_zero_of_indep M ℓ hiso hM_diff)
    hM₂ hSymm y p q r

/-- Symmetric-shift average global sensitivity bound under source-independent `M.msgFun`. -/
theorem abs_avgGlobalSensitivity_mpnnEval_isotropic_le_of_isSymm_of_msgFun_indep
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgGlobalSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderTotalConn M.shift u :=
  abs_avgGlobalSensitivity_mpnnEval_isotropic_le_of_isSymm M ℓ α₂ β hα₂ hβ hshift
    hU_diff hM_diff hU₂ α₁ hα₁ hU₁ (fderiv_msgFun_inl_le_zero_of_indep M ℓ hiso hM_diff)
    hM₂ hSymm p q r

/-- Symmetric-shift average noise sensitivity bound under source-independent `M.msgFun`. -/
theorem abs_avgNoiseSensitivity_mpnnEval_isotropic_le_of_isSymm_of_msgFun_indep
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgNoiseSensitivity (mpnnEval M ℓ) p q r| ≤
      ∑ u ∈ Finset.range (2 * ℓ + 1),
        ((2 * ℓ).choose u : ℝ) * α₁ ^ (2 * ℓ - u) * (α₂ * β) ^ u *
          higherOrderSelfConn M.shift u :=
  abs_avgNoiseSensitivity_mpnnEval_isotropic_le_of_isSymm M ℓ α₂ β hα₂ hβ hshift
    hU_diff hM_diff hU₂ α₁ hα₁ hU₁ (fderiv_msgFun_inl_le_zero_of_indep M ℓ hiso hM_diff)
    hM₂ hSymm p q r

end IsotropicMsgIndep

end WithSelfBound

/-! ### 4. Zero-Self-Weight Collapse, ReLU GCN, and Linear SGC (`main.tex:611`) -/

section ZeroSelfIsotropic

variable
  (hU₁ : ∀ r < ℓ, ∀ i : V,
    ‖(fderiv ℝ (Function.uncurry (M.updateFun (r + 1))) (mpnnEval M r 0 i, ∑ m : V,
        M.shift i m • M.msgFun (r + 1) (mpnnEval M r 0 i) (mpnnEval M r 0 m))).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (msgDims (r + 1)))))‖ ≤ 0)
  (hM₁ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ 0)
  (hM₂ : ∀ r < ℓ, ∀ i l : V,
    ‖(fderiv ℝ (Function.uncurry (M.msgFun (r + 1))) (mpnnEval M r 0 i, mpnnEval M r 0 l)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (dims r)))
        (EuclideanSpace ℝ (Fin (dims r))))‖ ≤ β)

include hα₂ hβ hshift hU_diff hM_diff hU₂ hU₁ hM₁ hM₂

/-- Collapsed isotropic signal sensitivity bound when `α₁ = 0`. -/
theorem abs_signalSensitivity_mpnnEval_isotropic_zero_self_le {κ : Type*} [DecidableEq κ]
    (y : V → κ) (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |signalSensitivity (mpnnEval M ℓ) y i p q r| ≤
      (α₂ * β) ^ (2 * ℓ) * classBottleneckScore M.shift ℓ ℓ y i :=
  (abs_signalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
    0 le_rfl hU₁ hM₁ hM₂ y i p q r).trans_eq
    (sum_choose_zero_pow_eq ℓ (α₂ * β) (fun s t ↦ classBottleneckScore M.shift s t y i))

/-- Collapsed isotropic global sensitivity bound when `α₁ = 0`. -/
theorem abs_globalSensitivity_mpnnEval_isotropic_zero_self_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |globalSensitivity (mpnnEval M ℓ) i p q r| ≤
      (α₂ * β) ^ (2 * ℓ) * totalBottleneckScore M.shift ℓ ℓ i :=
  (abs_globalSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
    0 le_rfl hU₁ hM₁ hM₂ i p q r).trans_eq
    (sum_choose_zero_pow_eq ℓ (α₂ * β) (fun s t ↦ totalBottleneckScore M.shift s t i))

/-- Collapsed isotropic noise sensitivity bound when `α₁ = 0`. -/
theorem abs_noiseSensitivity_mpnnEval_isotropic_zero_self_le
    (i : V) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |noiseSensitivity (mpnnEval M ℓ) i p q r| ≤
      (α₂ * β) ^ (2 * ℓ) * selfBottleneckScore M.shift ℓ ℓ i :=
  (abs_noiseSensitivity_mpnnEval_isotropic_le M ℓ α₂ β hα₂ hβ hshift hU_diff hM_diff hU₂
    0 le_rfl hU₁ hM₁ hM₂ i p q r).trans_eq
    (sum_choose_zero_pow_eq ℓ (α₂ * β) (fun s t ↦ selfBottleneckScore M.shift s t i))

/-- Collapsed symmetric-shift isotropic average signal sensitivity bound when `α₁ = 0`. -/
theorem abs_avgSignalSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm
    {κ : Type*} [DecidableEq κ] (hSymm : M.shift.IsSymm) (y : V → κ)
    (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgSignalSensitivity (mpnnEval M ℓ) y p q r| ≤
      (α₂ * β) ^ (2 * ℓ) * higherOrderHomophily M.shift (2 * ℓ) y :=
  (abs_avgSignalSensitivity_mpnnEval_isotropic_le_of_isSymm M ℓ α₂ β hα₂ hβ hshift
    hU_diff hM_diff hU₂ 0 le_rfl hU₁ hM₁ hM₂ hSymm y p q r).trans_eq
    (sum_choose_zero_pow_single_eq ℓ (α₂ * β) (fun u ↦ higherOrderHomophily M.shift u y))

/-- Collapsed symmetric-shift isotropic average global sensitivity bound when `α₁ = 0`. -/
theorem abs_avgGlobalSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgGlobalSensitivity (mpnnEval M ℓ) p q r| ≤
      (α₂ * β) ^ (2 * ℓ) * higherOrderTotalConn M.shift (2 * ℓ) :=
  (abs_avgGlobalSensitivity_mpnnEval_isotropic_le_of_isSymm M ℓ α₂ β hα₂ hβ hshift
    hU_diff hM_diff hU₂ 0 le_rfl hU₁ hM₁ hM₂ hSymm p q r).trans_eq
    (sum_choose_zero_pow_single_eq ℓ (α₂ * β) (higherOrderTotalConn M.shift))

/-- Collapsed symmetric-shift isotropic average noise sensitivity bound when `α₁ = 0`. -/
theorem abs_avgNoiseSensitivity_mpnnEval_isotropic_zero_self_le_of_isSymm
    (hSymm : M.shift.IsSymm) (p : Fin (dims ℓ)) (q r : Fin (dims 0)) :
    |avgNoiseSensitivity (mpnnEval M ℓ) p q r| ≤
      (α₂ * β) ^ (2 * ℓ) * higherOrderSelfConn M.shift (2 * ℓ) :=
  (abs_avgNoiseSensitivity_mpnnEval_isotropic_le_of_isSymm M ℓ α₂ β hα₂ hβ hshift
    hU_diff hM_diff hU₂ 0 le_rfl hU₁ hM₁ hM₂ hSymm p q r).trans_eq
    (sum_choose_zero_pow_single_eq ℓ (α₂ * β) (higherOrderSelfConn M.shift))

end ZeroSelfIsotropic

end AllSensitivityBounds

end Papers.arxiv_2508_17822
