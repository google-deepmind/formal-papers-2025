module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Dorchain, S. Nirmala Jenifer, Timoteo
   Carletti, "Turing patterns on adaptive networks", arXiv:2509.10124 (v2),
   https://arxiv.org/abs/2509.10124v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10124.ResponseDynamics
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Block Linearization and Fréchet Derivatives for Adaptive Networks

This module formalizes the block-matrix operators and exact Fréchet derivative linearizations
in Subsection 2.2 and Appendix B of
*Turing patterns on adaptive networks* (`arXiv:2509.10124v2`), together with the
block-triangular linearized matrix structure of Appendix C:

1. **Block-matrix operators**: the `2 × 2` mode matrix `modeMatrix`, the
   `(2n) × (2n)` reaction-diffusion Jacobian block `reactionDiffBlock`,
   the unrolled adjacency diagonal `adjDiagMatrix`, the general block-lower-triangular matrix
   `linearizedBlockLowerMatrix`, the main coupled linearization `linearizedSystemMatrix`, and
   the active-edge restriction `activeEdgeMatrix`.
2. **Exact Fréchet derivative linearization**: exact weighted-Laplacian perturbation expansion,
vanishing first derivatives of `localAmplitude` and
   `globalAmplitude` at the homogeneous equilibrium, and `HasFDerivAt` for both the local-amplitude
   system and the global-amplitude system (Appendix B).

## Main declarations

- `modeMatrix`, `reactionDiffBlock`, `adjDiagMatrix`
- `linearizedBlockLowerMatrix`, `linearizedSystemMatrix`, `activeEdgeMatrix`
- `weightedLaplacian_const_add_mulVec`, `hasFDerivAt_localAmplitude_zero`,
  `hasFDerivAt_globalAmplitude_zero`
- `homogEquilibriumState`, `adaptiveSystemRHS`, `hasFDerivAt_adaptiveSystem`,
  `globalAdaptiveSystemRHS`, `hasFDerivAt_globalAdaptiveSystem`

## Source correspondence

- `MainDocument.tex` Subsection 2.2, Eq. (9), Eq. (10), Eq. (11), Eq. (12), Eq. (13).
- `MainDocument.tex` Appendix B.
- `MainDocument.tex` Appendix C, Eq. (S-9).

## Formalization Notes

None for the definitions and theorems in this module.
-/

namespace Papers.arxiv_2509_10124

open scoped BigOperators Kronecker
open Matrix

public section

section BlockMatrices

variable {V : Type*}

/-- `2 × 2` mode matrix `J₀ + (w₁* x) diag(D_u, D_v)` evaluated at Laplacian eigenvalue `x =
Λ^(α)`. -/
noncomputable def modeMatrix (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  J₀ + (w₁Star * x) • Matrix.diagonal ![D_u, D_v]

theorem modeMatrix_def (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) :
    modeMatrix J₀ w₁Star D_u D_v x = J₀ + (w₁Star * x) • Matrix.diagonal ![D_u, D_v] := by
  unfold modeMatrix
  rfl

@[simp]
theorem modeMatrix_apply (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v x : ℝ) (a b : Fin 2) :
    modeMatrix J₀ w₁Star D_u D_v x a b =
      J₀ a b + (w₁Star * x) * (if a = b then ![D_u, D_v] a else 0) := by
  simp [modeMatrix_def, Matrix.diagonal_apply]

/-- `(2n) × (2n)` reaction-diffusion Jacobian block
`S = I_n ⊗ J₀ + (w₁* L) ⊗ diag(D_u, D_v)`. -/
noncomputable def reactionDiffBlock [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) :
    Matrix (V × Fin 2) (V × Fin 2) ℝ :=
  (1 : Matrix V V ℝ) ⊗ₖ J₀ + (w₁Star • unweightedLaplacian G) ⊗ₖ Matrix.diagonal ![D_u, D_v]

theorem reactionDiffBlock_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) :
    reactionDiffBlock G J₀ w₁Star D_u D_v =
      (1 : Matrix V V ℝ) ⊗ₖ J₀ +
        (w₁Star • unweightedLaplacian G) ⊗ₖ Matrix.diagonal ![D_u, D_v] := by
  unfold reactionDiffBlock
  rfl

@[simp]
theorem reactionDiffBlock_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) (i j : V) (a b : Fin 2) :
    reactionDiffBlock G J₀ w₁Star D_u D_v (i, a) (j, b) =
      (if i = j then J₀ a b else 0) +
        w₁Star * unweightedLaplacian G i j * (if a = b then ![D_u, D_v] a else 0) := by
  simp only [reactionDiffBlock_def, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  congr 1
  · split_ifs <;> simp

theorem reactionDiffBlock_mulVec_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) (u v : V → ℝ) (i : V) :
    (reactionDiffBlock G J₀ w₁Star D_u D_v *ᵥ fun p : V × Fin 2 ↦ ![u p.1, v p.1] p.2) (i, 0) =
      J₀ 0 0 * u i + J₀ 0 1 * v i + D_u * w₁Star * (unweightedLaplacian G *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    reactionDiffBlock_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one,
    mul_zero, add_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]
  have hsum : (∑ x : V, w₁Star * unweightedLaplacian G i x * D_u * u x) =
      D_u * w₁Star * ∑ x : V, unweightedLaplacian G i x * u x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  linear_combination hsum

theorem reactionDiffBlock_mulVec_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ) (u v : V → ℝ) (i : V) :
    (reactionDiffBlock G J₀ w₁Star D_u D_v *ᵥ fun p : V × Fin 2 ↦ ![u p.1, v p.1] p.2) (i, 1) =
      J₀ 1 0 * u i + J₀ 1 1 * v i + D_v * w₁Star * (unweightedLaplacian G *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    reactionDiffBlock_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero,
    mul_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ]
  simp only [Finset.sum_const, nsmul_zero]
  have hsum : (∑ x : V, w₁Star * unweightedLaplacian G i x * D_v * v x) =
      D_v * w₁Star * ∑ x : V, unweightedLaplacian G i x * v x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  linear_combination hsum

/-- `n² × n²` unrolled adjacency diagonal matrix `A' = diag(a_{ij})`. -/
noncomputable def adjDiagMatrix [DecidableEq V] (G : SimpleGraph V) :
    Matrix (V × V) (V × V) ℝ := by
  classical
  exact Matrix.diagonal fun p : V × V ↦ if G.Adj p.1 p.2 then 1 else 0

theorem adjDiagMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    adjDiagMatrix G = Matrix.diagonal fun p : V × V ↦ if G.Adj p.1 p.2 then 1 else 0 := by
  unfold adjDiagMatrix
  congr 1
  ext p
  split_ifs <;> rfl

@[simp]
theorem adjDiagMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p q : V × V) :
    adjDiagMatrix G p q = if p = q then (if G.Adj p.1 p.2 then 1 else 0) else 0 := by
  rw [adjDiagMatrix_def, Matrix.diagonal_apply]

@[simp]
theorem adjDiagMatrix_mulVec [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V × V → ℝ) (p : V × V) :
    (adjDiagMatrix G *ᵥ w) p = if G.Adj p.1 p.2 then w p else 0 := by
  rw [adjDiagMatrix_def, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- General `(2n + n²) × (2n + n²)` block-lower-triangular linearized matrix
`fromBlocks S 0 C (c_w A')`, covering both the main model (`C = 0`, `c_w = A* k'(w₁*)`) and
Appendix C. -/
noncomputable def linearizedBlockLowerMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) :
    Matrix ((V × Fin 2) ⊕ (V × V)) ((V × Fin 2) ⊕ (V × V)) ℝ :=
  Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 C (c_w • adjDiagMatrix G)

theorem linearizedBlockLowerMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) :
    linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w =
      Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 C (c_w • adjDiagMatrix G) := by
  unfold linearizedBlockLowerMatrix
  rfl

@[simp]
theorem linearizedBlockLowerMatrix_apply_inl_inl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) (p q : V × Fin 2) :
    linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w (Sum.inl p) (Sum.inl q) =
      reactionDiffBlock G J₀ w₁Star D_u D_v p q := by
  simp [linearizedBlockLowerMatrix_def]

@[simp]
theorem linearizedBlockLowerMatrix_apply_inl_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) (p : V × Fin 2) (q : V × V) :
    linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w (Sum.inl p) (Sum.inr q) = 0 := by
  simp [linearizedBlockLowerMatrix_def]

@[simp]
theorem linearizedBlockLowerMatrix_apply_inr_inl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) (p : V × V) (q : V × Fin 2) :
    linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w (Sum.inr p) (Sum.inl q) = C p q := by
  simp [linearizedBlockLowerMatrix_def]

@[simp]
theorem linearizedBlockLowerMatrix_apply_inr_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) (p q : V × V) :
    linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w (Sum.inr p) (Sum.inr q) =
      c_w * adjDiagMatrix G p q := by
  simp [linearizedBlockLowerMatrix_def]

/-- Coupled Jacobian matrix `M = fromBlocks S 0 0 (A* k'(w₁*) A')` of the adaptive
reaction-diffusion system at the homogeneous equilibrium. -/
noncomputable def linearizedSystemMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v AStar dwk : ℝ) :
    Matrix ((V × Fin 2) ⊕ (V × V)) ((V × Fin 2) ⊕ (V × V)) ℝ :=
  linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v 0 (AStar * dwk)

theorem linearizedSystemMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v AStar dwk : ℝ) :
    linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk =
      linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v 0 (AStar * dwk) := by
  unfold linearizedSystemMatrix
  rfl

/-- Restriction of the linearized block-lower-triangular operator to the `(2n + 2E)`-dimensional
subspace supported on active network edges `{p : V × V // G.Adj p.1 p.2}` (eliminating the `n² - 2E`
invariant non-edge zero modes). -/
noncomputable def activeEdgeMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C_act : Matrix {p : V × V // G.Adj p.1 p.2} (V × Fin 2) ℝ) (c_w : ℝ) :
    Matrix ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2})
      ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) ℝ :=
  Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 C_act
    (c_w • (1 : Matrix {p : V × V // G.Adj p.1 p.2} {p : V × V // G.Adj p.1 p.2} ℝ))

theorem activeEdgeMatrix_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C_act : Matrix {p : V × V // G.Adj p.1 p.2} (V × Fin 2) ℝ) (c_w : ℝ) :
    activeEdgeMatrix G J₀ w₁Star D_u D_v C_act c_w =
      Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 C_act
        (c_w • (1 : Matrix {p : V × V // G.Adj p.1 p.2} {p : V × V // G.Adj p.1 p.2} ℝ)) := by
  unfold activeEdgeMatrix
  rfl

end BlockMatrices

section FrechetLinearization

variable {V : Type*}

/-- Exact weighted-Laplacian perturbation identity:
`ℒ(w₁* + δw) (u* + δu) = w₁* L δu + ℒ(δw) δu`. -/
theorem weightedLaplacian_const_add_mulVec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w₁Star uStar : ℝ) (dw : V → V → ℝ) (du : V → ℝ) :
    weightedLaplacian G (fun i j ↦ w₁Star + dw i j) *ᵥ (fun j ↦ uStar + du j) =
      w₁Star • (unweightedLaplacian G *ᵥ du) + weightedLaplacian G dw *ᵥ du := by
  have hunw : unweightedLaplacian G *ᵥ (fun _ : V ↦ uStar) = 0 := by
    ext i
    have h1 : unweightedLaplacian G = weightedLaplacian G (fun _ _ ↦ 1) := by
      rw [weightedLaplacian_const, one_smul]
    rw [h1, weightedLaplacian_mulVec_const, Pi.zero_apply]
  have hdw : weightedLaplacian G dw *ᵥ (fun _ : V ↦ uStar) = 0 := by
    ext i
    exact weightedLaplacian_mulVec_const G dw uStar i
  have hvec : (fun j : V ↦ uStar + du j) = (fun _ : V ↦ uStar) + du := rfl
  rw [weightedLaplacian_const_add, hvec, add_mulVec, mulVec_add, mulVec_add, smul_mulVec,
    hunw, hdw, smul_zero, zero_add, zero_add, smul_mulVec]

private lemma hasDerivAt_sub_sq_zero (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 2) 0 x₀ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 2) ((2 : ℕ) * (x₀ - x₀) ^ (2 - 1) * 1) x₀ :=
    HasDerivAt.pow ((hasDerivAt_id x₀).sub_const x₀) 2
  convert h1 using 1
  ring

/-- The local pattern amplitude `A_{loc}` has a second-order zero at the homogeneous equilibrium
`(u*, u*, v*, v*)`, so its Fréchet derivative vanishes identically. -/
theorem hasFDerivAt_localAmplitude_zero (uStar vStar : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ localAmplitude uStar vStar p.1 p.2.1 p.2.2.1 p.2.2.2)
      (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (uStar, uStar, vStar, vStar) := by
  have hfn : (fun p : ℝ × ℝ × ℝ × ℝ ↦ localAmplitude uStar vStar p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p : ℝ × ℝ × ℝ × ℝ ↦
        ((p.1 - uStar) ^ 2 + (p.2.1 - uStar) ^ 2 +
          (p.2.2.1 - vStar) ^ 2 + (p.2.2.2 - vStar) ^ 2) * (1 / 4 : ℝ) := by
    ext p
    rw [localAmplitude_def]
    ring
  rw [hfn]
  have d1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.1 - uStar) ^ 2)
      (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (uStar, uStar, vStar, vStar) := by
    refine ((hasDerivAt_sub_sq_zero uStar).comp_hasFDerivAt (uStar, uStar, vStar, vStar)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  have d2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.2.1 - uStar) ^ 2)
      (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (uStar, uStar, vStar, vStar) := by
    refine ((hasDerivAt_sub_sq_zero uStar).comp_hasFDerivAt (uStar, uStar, vStar, vStar)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  have d3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.2.2.1 - vStar) ^ 2)
      (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (uStar, uStar, vStar, vStar) := by
    refine ((hasDerivAt_sub_sq_zero vStar).comp_hasFDerivAt (uStar, uStar, vStar, vStar)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  have d4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.2.2.2 - vStar) ^ 2)
      (0 : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (uStar, uStar, vStar, vStar) := by
    refine ((hasDerivAt_sub_sq_zero vStar).comp_hasFDerivAt (uStar, uStar, vStar, vStar)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))).hasFDerivAt).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  refine (((d1.fun_add d2).fun_add d3).fun_add d4).mul_const (1 / 4 : ℝ) |>.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun _ ↦ by simp

/-- The global pattern amplitude `A(u, v)` also has a second-order zero at the homogeneous
equilibrium `(u*, v*)`, so its Fréchet derivative vanishes identically. -/
theorem hasFDerivAt_globalAmplitude_zero [Fintype V] (uStar vStar : ℝ) :
    HasFDerivAt (fun p : (V → ℝ) × (V → ℝ) ↦ globalAmplitude uStar vStar p.1 p.2)
      (0 : ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ) (fun _ ↦ uStar, fun _ ↦ vStar) := by
  have hfn : (fun p : (V → ℝ) × (V → ℝ) ↦ globalAmplitude uStar vStar p.1 p.2) =
      fun p : (V → ℝ) × (V → ℝ) ↦
        ∑ i : V, ((p.1 i - uStar) ^ 2 + (p.2 i - vStar) ^ 2) / (2 * (Fintype.card V : ℝ)) := by
    ext p
    exact globalAmplitude_def uStar vStar p.1 p.2
  rw [hfn]
  have hsum : HasFDerivAt
      (fun p : (V → ℝ) × (V → ℝ) ↦
        ∑ i : V, ((p.1 i - uStar) ^ 2 + (p.2 i - vStar) ^ 2) / (2 * (Fintype.card V : ℝ)))
      (∑ _i : V, (0 : ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ)) (fun _ ↦ uStar, fun _ ↦ vStar) := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have du : HasFDerivAt (fun p : (V → ℝ) × (V → ℝ) ↦ (p.1 i - uStar) ^ 2)
        (0 : ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ) (fun _ ↦ uStar, fun _ ↦ vStar) := by
      refine ((hasDerivAt_sub_sq_zero uStar).comp_hasFDerivAt (fun _ ↦ uStar, fun _ ↦ vStar)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (V → ℝ) (V → ℝ))).hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun _ ↦ by simp
    have dv : HasFDerivAt (fun p : (V → ℝ) × (V → ℝ) ↦ (p.2 i - vStar) ^ 2)
        (0 : ((V → ℝ) × (V → ℝ)) →L[ℝ] ℝ) (fun _ ↦ uStar, fun _ ↦ vStar) := by
      refine ((hasDerivAt_sub_sq_zero vStar).comp_hasFDerivAt (fun _ ↦ uStar, fun _ ↦ vStar)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).comp
          (ContinuousLinearMap.snd ℝ (V → ℝ) (V → ℝ))).hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun _ ↦ by simp
    refine ((du.fun_add dv).mul_const (2 * (Fintype.card V : ℝ))⁻¹).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  refine hsum.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun _ ↦ by simp

/-- Joint state vector field of the coupled adaptive reaction-diffusion system on `((V × Fin 2)
⊕ (V × V)) → ℝ`. -/
noncomputable def adaptiveSystemRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) : ((V × Fin 2) ⊕ (V × V)) → ℝ
  | Sum.inl (i, 0) =>
      speciesURHS G f D_u (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i
  | Sum.inl (i, 1) =>
      speciesVRHS G g D_v (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i
  | Sum.inr (i, j) =>
      adaptiveWeightRHS G uStar vStar AStar k
        (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i j

theorem adaptiveSystemRHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z = fun idx ↦ match idx with
      | Sum.inl (i, 0) =>
          speciesURHS G f D_u (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
            (fun a b ↦ z (Sum.inr (a, b))) i
      | Sum.inl (i, 1) =>
          speciesVRHS G g D_v (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
            (fun a b ↦ z (Sum.inr (a, b))) i
      | Sum.inr (i, j) =>
          adaptiveWeightRHS G uStar vStar AStar k
            (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1)))
            (fun a b ↦ z (Sum.inr (a, b))) i j := by
  ext idx
  rcases idx with ⟨i, a⟩ | ⟨i, j⟩
  · fin_cases a <;> rfl
  · rfl

@[simp]
theorem adaptiveSystemRHS_inl_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i : V) :
    adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inl (i, 0)) =
      speciesURHS G f D_u (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i := by
  unfold adaptiveSystemRHS; rfl

@[simp]
theorem adaptiveSystemRHS_inl_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i : V) :
    adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inl (i, 1)) =
      speciesVRHS G g D_v (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i := by
  unfold adaptiveSystemRHS; rfl

@[simp]
theorem adaptiveSystemRHS_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i j : V) :
    adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inr (i, j)) =
      adaptiveWeightRHS G uStar vStar AStar k
        (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i j := by
  unfold adaptiveSystemRHS; rfl

/-- Homogeneous equilibrium state `u_i = u*`, `v_i = v*`, `w_{ij} = w₁*` in the joint phase space
`((V × Fin 2) ⊕ (V × V)) → ℝ`. -/
def homogEquilibriumState (uStar vStar w₁Star : ℝ) : ((V × Fin 2) ⊕ (V × V)) → ℝ
  | Sum.inl (_, 0) => uStar
  | Sum.inl (_, 1) => vStar
  | Sum.inr _ => w₁Star

theorem homogEquilibriumState_def (uStar vStar w₁Star : ℝ) :
    homogEquilibriumState (V := V) uStar vStar w₁Star = fun idx ↦ match idx with
      | Sum.inl (_, 0) => uStar
      | Sum.inl (_, 1) => vStar
      | Sum.inr _ => w₁Star := by
  ext idx
  rcases idx with ⟨i, a⟩ | p
  · fin_cases a <;> rfl
  · rfl

@[simp]
theorem homogEquilibriumState_inl_zero (uStar vStar w₁Star : ℝ) (i : V) :
    homogEquilibriumState uStar vStar w₁Star (Sum.inl (i, 0)) = uStar := by
  unfold homogEquilibriumState
  rfl

@[simp]
theorem homogEquilibriumState_inl_one (uStar vStar w₁Star : ℝ) (i : V) :
    homogEquilibriumState uStar vStar w₁Star (Sum.inl (i, 1)) = vStar := by
  unfold homogEquilibriumState
  rfl

@[simp]
theorem homogEquilibriumState_inr (uStar vStar w₁Star : ℝ) (p : V × V) :
    homogEquilibriumState uStar vStar w₁Star (Sum.inr p) = w₁Star := by
  unfold homogEquilibriumState
  rfl

theorem adaptiveSystemRHS_homogEquilibriumState_eq_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar w₁Star : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0) :
    adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k
      (homogEquilibriumState uStar vStar w₁Star) = 0 := by
  classical
  ext idx
  rcases idx with ⟨i, a⟩ | ⟨i, j⟩
  · fin_cases a
    · simp [adaptiveSystemRHS, speciesURHS_def, hf]
    · simp [adaptiveSystemRHS, speciesVRHS_def, hg]
  · simp [adaptiveSystemRHS, adaptiveWeightRHS_def, hk]

private noncomputable def twoCoordMap (V : Type*) [Fintype V] (i : V) :
    (((V × Fin 2) ⊕ (V × V)) → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ![z (Sum.inl (i, 0)), z (Sum.inl (i, 1))]
      map_add' := fun z₁ z₂ ↦ by ext a; fin_cases a <;> simp
      map_smul' := fun c z ↦ by ext a; fin_cases a <;> simp }

private lemma twoCoordMap_apply [Fintype V] (i : V)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    twoCoordMap V i z = ![z (Sum.inl (i, 0)), z (Sum.inl (i, 1))] := by
  unfold twoCoordMap
  rfl

private abbrev coordProj (idx : (V × Fin 2) ⊕ (V × V)) :
    (((V × Fin 2) ⊕ (V × V)) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (V × Fin 2) ⊕ (V × V) ↦ ℝ) idx

private lemma hasFDerivAt_diffusion_term [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D uStar vStar w₁Star : ℝ) (a : Fin 2) (i : V) :
    HasFDerivAt
      (fun z : ((V × Fin 2) ⊕ (V × V)) → ℝ ↦
        D * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
          (fun j ↦ z (Sum.inl (j, a)))) i)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun dz ↦ D * w₁Star * (unweightedLaplacian G *ᵥ fun j ↦ dz (Sum.inl (j, a))) i
           map_add' := fun dz₁ dz₂ ↦ by
             have hadd : (fun j ↦ (dz₁ + dz₂) (Sum.inl (j, a))) =
                 (fun j ↦ dz₁ (Sum.inl (j, a))) + (fun j ↦ dz₂ (Sum.inl (j, a))) := rfl
             rw [hadd, mulVec_add, Pi.add_apply]; ring
           map_smul' := fun c dz ↦ by
             have hsmul : (fun j ↦ (c • dz) (Sum.inl (j, a))) =
                 c • (fun j ↦ dz (Sum.inl (j, a))) := by ext j; rfl
             rw [hsmul, mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
          (((V × Fin 2) ⊕ (V × V)) → ℝ) →ₗ[ℝ] ℝ))
      (homogEquilibriumState uStar vStar w₁Star) := by
  classical
  let E := ((V × Fin 2) ⊕ (V × V)) → ℝ
  let z₀ : E := homogEquilibriumState uStar vStar w₁Star
  have hrew : (fun z : E ↦
      D * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
        (fun j ↦ z (Sum.inl (j, a)))) i) =
      fun z : E ↦
        D * (z (Sum.inl (i, a)) * (-∑ k : V, if G.Adj i k then z (Sum.inr (i, k)) else 0) +
          ∑ j ∈ Finset.univ.erase i,
            (if G.Adj i j then z (Sum.inr (i, j)) else 0) * z (Sum.inl (j, a))) := by
    ext z
    congr 1
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      weightedLaplacian_apply_same, nodeStrength_def]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [weightedLaplacian_apply_of_ne G _ (Finset.ne_of_mem_erase hj).symm]
  rw [hrew]
  have hdiag : HasFDerivAt
      (fun z : E ↦ z (Sum.inl (i, a)) * (-∑ k : V, if G.Adj i k then z (Sum.inr (i, k)) else 0))
      (z₀ (Sum.inl (i, a)) •
        (-(∑ k : V, if G.Adj i k then coordProj (Sum.inr (i, k)) else 0)) +
        (-∑ k : V, if G.Adj i k then z₀ (Sum.inr (i, k)) else 0) •
          coordProj (Sum.inl (i, a))) z₀ := by
    have h1 : HasFDerivAt (fun z : E ↦ z (Sum.inl (i, a))) (coordProj (Sum.inl (i, a))) z₀ :=
      (coordProj (Sum.inl (i, a))).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E ↦ -∑ k : V, if G.Adj i k then z (Sum.inr (i, k)) else 0)
        (-(∑ k : V, if G.Adj i k then coordProj (Sum.inr (i, k)) else 0)) z₀ := by
      have hs : HasFDerivAt (fun z : E ↦ ∑ k : V, if G.Adj i k then z (Sum.inr (i, k)) else 0)
          (∑ k : V, if G.Adj i k then coordProj (Sum.inr (i, k)) else 0) z₀ := by
        refine HasFDerivAt.fun_sum fun k _ ↦ ?_
        split_ifs
        · exact (coordProj (Sum.inr (i, k))).hasFDerivAt
        · exact hasFDerivAt_const 0 z₀
      exact hs.fun_neg
    exact h1.fun_mul h2
  have hoff : HasFDerivAt
      (fun z : E ↦ ∑ j ∈ Finset.univ.erase i,
        (if G.Adj i j then z (Sum.inr (i, j)) else 0) * z (Sum.inl (j, a)))
      (∑ j ∈ Finset.univ.erase i,
        ((if G.Adj i j then z₀ (Sum.inr (i, j)) else 0) • coordProj (Sum.inl (j, a)) +
          z₀ (Sum.inl (j, a)) •
            (if G.Adj i j then coordProj (Sum.inr (i, j)) else 0))) z₀ := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have h1 : HasFDerivAt (fun z : E ↦ if G.Adj i j then z (Sum.inr (i, j)) else 0)
        (if G.Adj i j then coordProj (Sum.inr (i, j)) else 0) z₀ := by
      split_ifs
      · exact (coordProj (Sum.inr (i, j))).hasFDerivAt
      · exact hasFDerivAt_const 0 z₀
    have h2 : HasFDerivAt (fun z : E ↦ z (Sum.inl (j, a))) (coordProj (Sum.inl (j, a))) z₀ :=
      (coordProj (Sum.inl (j, a))).hasFDerivAt
    exact h1.fun_mul h2
  have htot : HasFDerivAt
      (fun z : E ↦
        D * (z (Sum.inl (i, a)) * (-∑ k : V, if G.Adj i k then z (Sum.inr (i, k)) else 0) +
          ∑ j ∈ Finset.univ.erase i,
            (if G.Adj i j then z (Sum.inr (i, j)) else 0) * z (Sum.inl (j, a))))
      (D • (z₀ (Sum.inl (i, a)) •
          (-(∑ k : V, if G.Adj i k then coordProj (Sum.inr (i, k)) else 0)) +
          (-∑ k : V, if G.Adj i k then z₀ (Sum.inr (i, k)) else 0) •
            coordProj (Sum.inl (i, a)) +
        ∑ j ∈ Finset.univ.erase i,
          ((if G.Adj i j then z₀ (Sum.inr (i, j)) else 0) • coordProj (Sum.inl (j, a)) +
            z₀ (Sum.inl (j, a)) •
              (if G.Adj i j then coordProj (Sum.inr (i, j)) else 0)))) z₀ :=
    (hdiag.fun_add hoff).const_mul D
  refine htot.congr_fderiv ?_
  ext dz
  simp only [smul_apply, add_apply, neg_apply, sum_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, smul_eq_mul, z₀, homogEquilibriumState_inr]
  have hconst_j : ∀ j : V, homogEquilibriumState uStar vStar w₁Star (Sum.inl (j, a)) =
      homogEquilibriumState uStar vStar w₁Star (Sum.inl (i, a)) := by
    intro j; fin_cases a <;> simp
  simp only [hconst_j, ite_mul, zero_mul]
  have hmul_rhs : (unweightedLaplacian G *ᵥ fun j ↦ dz (Sum.inl (j, a))) i =
      -(G.degree i : ℝ) * dz (Sum.inl (i, a)) +
        ∑ j ∈ Finset.univ.erase i, unweightedLaplacian G i j * dz (Sum.inl (j, a)) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), unweightedLaplacian_apply G]
    simp only [↓reduceIte]
  rw [hmul_rhs]
  have hdeg : (G.degree i : ℝ) = ∑ k : V, if G.Adj i k then (1 : ℝ) else 0 :=
    G.degree_eq_sum_if_adj i
  rw [hdeg]
  have herase : ∑ j ∈ Finset.univ.erase i,
      unweightedLaplacian G i j * dz (Sum.inl (j, a)) =
      ∑ j ∈ Finset.univ.erase i, if G.Adj i j then dz (Sum.inl (j, a)) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [unweightedLaplacian_apply G,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj).symm]
    split_ifs <;> ring
  rw [herase]
  have hcancel :
      (∑ k : V, (if G.Adj i k then coordProj (Sum.inr (i, k)) else 0) dz) =
        ∑ j ∈ Finset.univ.erase i,
          (if G.Adj i j then coordProj (Sum.inr (i, j)) else 0) dz := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp
  rw [hcancel]
  have hs1 : (∑ x : V, if G.Adj i x then w₁Star else 0) =
      w₁Star * ∑ x : V, if G.Adj i x then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have hs2 :
      (∑ x ∈ Finset.univ.erase i, if G.Adj i x then w₁Star * dz (Sum.inl (x, a)) else 0) =
        w₁Star * ∑ x ∈ Finset.univ.erase i, if G.Adj i x then dz (Sum.inl (x, a)) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [Finset.sum_add_distrib, hs1, hs2, ← Finset.mul_sum]
  ring

/-- **Exact Fréchet derivative linearization**: at the homogeneous equilibrium `(u*, v*, w₁*)`,
the coupled
nonlinear vector field `adaptiveSystemRHS` is Fréchet differentiable with Jacobian matrix
`linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk`. -/
theorem hasFDerivAt_adaptiveSystem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star) :
    HasFDerivAt (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k)
      (LinearMap.toContinuousLinearMap
        (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin)
      (homogEquilibriumState uStar vStar w₁Star) := by
  classical
  let E := ((V × Fin 2) ⊕ (V × V)) → ℝ
  let z₀ : E := homogEquilibriumState uStar vStar w₁Star
  have hpi : HasFDerivAt (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k)
      (ContinuousLinearMap.pi fun idx ↦
        (coordProj idx).comp
          (LinearMap.toContinuousLinearMap
            (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin)) z₀ := by
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    rcases idx with ⟨i, a⟩ | ⟨i, j⟩
    · have hcoord_fg : HasFDerivAt
          (fun z : E ↦ ![f (z (Sum.inl (i, 0))) (z (Sum.inl (i, 1))),
            g (z (Sum.inl (i, 0))) (z (Sum.inl (i, 1)))] a)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) a).comp
            ((LinearMap.toContinuousLinearMap J₀.mulVecLin).comp (twoCoordMap V i))) z₀ := by
        have hphi : twoCoordMap V i z₀ = ![uStar, vStar] := by
          ext b; fin_cases b <;> simp [twoCoordMap_apply, z₀]
        have hf' : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
            (LinearMap.toContinuousLinearMap J₀.mulVecLin) (twoCoordMap V i z₀) := by
          rw [hphi]
          exact hfderiv
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) a).hasFDerivAt.comp
          z₀ (hf'.comp z₀ (twoCoordMap V i).hasFDerivAt)
      fin_cases a
      · change HasFDerivAt
            (fun z : E ↦ adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inl (i, 0)))
            ((coordProj (Sum.inl (i, 0))).comp
              (LinearMap.toContinuousLinearMap
                (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin)) z₀
        have hfn0 : (fun z : E ↦ adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z
            (Sum.inl (i, 0))) =
            fun z : E ↦
              ![f (z (Sum.inl (i, 0))) (z (Sum.inl (i, 1))),
                g (z (Sum.inl (i, 0))) (z (Sum.inl (i, 1)))] 0 +
              D_u * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
                (fun j ↦ z (Sum.inl (j, 0)))) i := by
          ext z; simp [adaptiveSystemRHS, speciesURHS_def]
        rw [hfn0]
        have hd : HasFDerivAt
            (fun z : E ↦
              D_u * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
                (fun j ↦ z (Sum.inl (j, 0)))) i)
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun dz ↦ D_u * w₁Star *
                  (unweightedLaplacian G *ᵥ fun j ↦ dz (Sum.inl (j, 0))) i
                 map_add' := fun dz₁ dz₂ ↦ by
                   have hadd : (fun j ↦ (dz₁ + dz₂) (Sum.inl (j, 0))) =
                       (fun j ↦ dz₁ (Sum.inl (j, 0))) + (fun j ↦ dz₂ (Sum.inl (j, 0))) := rfl
                   rw [hadd, mulVec_add, Pi.add_apply]; ring
                 map_smul' := fun c dz ↦ by
                   have hsmul : (fun j ↦ (c • dz) (Sum.inl (j, 0))) =
                       c • (fun j ↦ dz (Sum.inl (j, 0))) := by ext j; rfl
                   rw [hsmul, mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
                E →ₗ[ℝ] ℝ)) z₀ :=
          hasFDerivAt_diffusion_term G D_u uStar vStar w₁Star 0 i
        refine (hcoord_fg.fun_add hd).congr_fderiv ?_
        ext dz
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk,
          linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def]
        have hrow : (Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 0
            ((AStar * dwk) • adjDiagMatrix G) *ᵥ dz) (Sum.inl (i, 0)) =
            (reactionDiffBlock G J₀ w₁Star D_u D_v *ᵥ
              fun p : V × Fin 2 ↦ ![dz (Sum.inl (p.1, 0)), dz (Sum.inl (p.1, 1))] p.2) (i, 0) := by
          simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.zero_mulVec, add_zero]
          congr 1
          ext ⟨q, b⟩
          fin_cases b <;> rfl
        rw [show (Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 0
              ((AStar * dwk) • adjDiagMatrix G)).mulVecLin dz =
            Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 0
              ((AStar * dwk) • adjDiagMatrix G) *ᵥ dz from rfl, hrow,
          reactionDiffBlock_mulVec_zero G J₀ w₁Star D_u D_v
            (fun p ↦ dz (Sum.inl (p, 0))) (fun p ↦ dz (Sum.inl (p, 1))) i, twoCoordMap_apply]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
      · change HasFDerivAt
            (fun z : E ↦ adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inl (i, 1)))
            ((coordProj (Sum.inl (i, 1))).comp
              (LinearMap.toContinuousLinearMap
                (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin)) z₀
        have hfn1 : (fun z : E ↦ adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z
            (Sum.inl (i, 1))) =
            fun z : E ↦
              ![f (z (Sum.inl (i, 0))) (z (Sum.inl (i, 1))),
                g (z (Sum.inl (i, 0))) (z (Sum.inl (i, 1)))] 1 +
              D_v * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
                (fun j ↦ z (Sum.inl (j, 1)))) i := by
          ext z; simp [adaptiveSystemRHS, speciesVRHS_def]
        rw [hfn1]
        have hd : HasFDerivAt
            (fun z : E ↦
              D_v * (weightedLaplacian G (fun x y ↦ z (Sum.inr (x, y))) *ᵥ
                (fun j ↦ z (Sum.inl (j, 1)))) i)
            (LinearMap.toContinuousLinearMap
              ({ toFun := fun dz ↦ D_v * w₁Star *
                  (unweightedLaplacian G *ᵥ fun j ↦ dz (Sum.inl (j, 1))) i
                 map_add' := fun dz₁ dz₂ ↦ by
                   have hadd : (fun j ↦ (dz₁ + dz₂) (Sum.inl (j, 1))) =
                       (fun j ↦ dz₁ (Sum.inl (j, 1))) + (fun j ↦ dz₂ (Sum.inl (j, 1))) := rfl
                   rw [hadd, mulVec_add, Pi.add_apply]; ring
                 map_smul' := fun c dz ↦ by
                   have hsmul : (fun j ↦ (c • dz) (Sum.inl (j, 1))) =
                       c • (fun j ↦ dz (Sum.inl (j, 1))) := by ext j; rfl
                   rw [hsmul, mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
                E →ₗ[ℝ] ℝ)) z₀ :=
          hasFDerivAt_diffusion_term G D_v uStar vStar w₁Star 1 i
        refine (hcoord_fg.fun_add hd).congr_fderiv ?_
        ext dz
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk,
          linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def]
        have hrow : (Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 0
            ((AStar * dwk) • adjDiagMatrix G) *ᵥ dz) (Sum.inl (i, 1)) =
            (reactionDiffBlock G J₀ w₁Star D_u D_v *ᵥ
              fun p : V × Fin 2 ↦ ![dz (Sum.inl (p.1, 0)), dz (Sum.inl (p.1, 1))] p.2) (i, 1) := by
          simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.zero_mulVec, add_zero]
          congr 1
          ext ⟨q, b⟩
          fin_cases b <;> rfl
        rw [show (Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 0
              ((AStar * dwk) • adjDiagMatrix G)).mulVecLin dz =
            Matrix.fromBlocks (reactionDiffBlock G J₀ w₁Star D_u D_v) 0 0
              ((AStar * dwk) • adjDiagMatrix G) *ᵥ dz from rfl, hrow,
          reactionDiffBlock_mulVec_one G J₀ w₁Star D_u D_v
            (fun p ↦ dz (Sum.inl (p, 0))) (fun p ↦ dz (Sum.inl (p, 1))) i, twoCoordMap_apply]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    · by_cases hadj : G.Adj i j
      · have hfn : (fun z : E ↦
            adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inr (i, j))) =
            fun z : E ↦ (AStar - localAmplitude uStar vStar (z (Sum.inl (i, 0)))
              (z (Sum.inl (j, 0))) (z (Sum.inl (i, 1))) (z (Sum.inl (j, 1)))) *
                k (z (Sum.inr (i, j))) := by
          ext z
          simp [adaptiveSystemRHS, adaptiveWeightRHS_def, hadj]
        rw [hfn]
        let proj4 : E →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
          (coordProj (Sum.inl (i, 0))).prod
            ((coordProj (Sum.inl (j, 0))).prod
              ((coordProj (Sum.inl (i, 1))).prod
                (coordProj (Sum.inl (j, 1)))))
        have hproj4 : proj4 z₀ = (uStar, uStar, vStar, vStar) :=
          Prod.ext (homogEquilibriumState_inl_zero uStar vStar w₁Star i)
            (Prod.ext (homogEquilibriumState_inl_zero uStar vStar w₁Star j)
              (Prod.ext (homogEquilibriumState_inl_one uStar vStar w₁Star i)
                (homogEquilibriumState_inl_one uStar vStar w₁Star j)))
        have hamp : HasFDerivAt
            (fun z : E ↦ AStar - localAmplitude uStar vStar (z (Sum.inl (i, 0)))
              (z (Sum.inl (j, 0))) (z (Sum.inl (i, 1))) (z (Sum.inl (j, 1))))
            (0 : E →L[ℝ] ℝ) z₀ := by
          have hl := hasFDerivAt_localAmplitude_zero uStar vStar
          rw [← hproj4] at hl
          refine ((hasFDerivAt_const AStar z₀).fun_sub (hl.comp z₀ proj4.hasFDerivAt)).congr_fderiv
            ?_
          ext
          simp
        have hk_comp : HasFDerivAt (fun z : E ↦ k (z (Sum.inr (i, j))))
            (dwk • coordProj (Sum.inr (i, j))) z₀ :=
          hkderiv.comp_hasFDerivAt z₀ (coordProj (Sum.inr (i, j))).hasFDerivAt
        refine (hamp.fun_mul hk_comp).congr_fderiv ?_
        ext dz
        rw [add_apply, smul_apply]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', z₀, smul_eq_mul,
          linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def]
        rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
        simp only [homogEquilibriumState_inl_zero, homogEquilibriumState_inl_one,
          localAmplitude_self, sub_zero, smul_apply, smul_eq_mul, homogEquilibriumState_inr,
          smul_zero, zero_apply, add_zero, Matrix.zero_mulVec, zero_add, Sum.elim_inr,
          Matrix.smul_mulVec, Pi.smul_apply, adjDiagMatrix_mulVec, hadj, ↓reduceIte, mul_assoc]
        rfl
      · have hfn : (fun z : E ↦
            adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inr (i, j))) =
            fun _ : E ↦ 0 := by
          ext z
          simp [adaptiveSystemRHS, adaptiveWeightRHS_def, hadj]
        rw [hfn]
        refine (hasFDerivAt_const (0 : ℝ) z₀).congr_fderiv ?_
        ext dz
        rw [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def,
          Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec, zero_add,
          Matrix.smul_mulVec, Pi.smul_apply, adjDiagMatrix_mulVec]
        simp [hadj]
  refine hpi.congr_fderiv ?_
  ext dz idx
  simp

/-- Joint vector field for the global-amplitude adaptive system (`Appendix B`). -/
noncomputable def globalAdaptiveSystemRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) : ((V × Fin 2) ⊕ (V × V)) → ℝ
  | Sum.inl (i, 0) =>
      speciesURHS G f D_u (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i
  | Sum.inl (i, 1) =>
      speciesVRHS G g D_v (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i
  | Sum.inr (i, j) =>
      globalAdaptiveWeightRHS G uStar vStar AStar k
        (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i j

theorem globalAdaptiveSystemRHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z = fun idx ↦ match idx with
      | Sum.inl (i, 0) =>
          speciesURHS G f D_u (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
            (fun a b ↦ z (Sum.inr (a, b))) i
      | Sum.inl (i, 1) =>
          speciesVRHS G g D_v (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
            (fun a b ↦ z (Sum.inr (a, b))) i
      | Sum.inr (i, j) =>
          globalAdaptiveWeightRHS G uStar vStar AStar k
            (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1)))
            (fun a b ↦ z (Sum.inr (a, b))) i j := by
  ext idx
  rcases idx with ⟨i, a⟩ | ⟨i, j⟩
  · fin_cases a <;> rfl
  · rfl

@[simp]
theorem globalAdaptiveSystemRHS_inl_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i : V) :
    globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inl (i, 0)) =
      speciesURHS G f D_u (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i := by
  unfold globalAdaptiveSystemRHS; rfl

@[simp]
theorem globalAdaptiveSystemRHS_inl_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i : V) :
    globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inl (i, 1)) =
      speciesVRHS G g D_v (fun j ↦ z (Sum.inl (j, 0))) (fun j ↦ z (Sum.inl (j, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i := by
  unfold globalAdaptiveSystemRHS; rfl

@[simp]
theorem globalAdaptiveSystemRHS_inr [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (i j : V) :
    globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inr (i, j)) =
      globalAdaptiveWeightRHS G uStar vStar AStar k
        (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1)))
        (fun a b ↦ z (Sum.inr (a, b))) i j := by
  unfold globalAdaptiveSystemRHS; rfl

/-- **Appendix B linearization equivalence**: replacing the local edge
amplitude `A_{loc}` by the global pattern amplitude `A(u, v)` yields the exact same Fréchet
derivative `linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk` at `(u*, v*, w₁*)`. -/
theorem hasFDerivAt_globalAdaptiveSystem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star) :
    HasFDerivAt (globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k)
      (LinearMap.toContinuousLinearMap
        (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin)
      (homogEquilibriumState uStar vStar w₁Star) := by
  classical
  let E := ((V × Fin 2) ⊕ (V × V)) → ℝ
  let z₀ : E := homogEquilibriumState uStar vStar w₁Star
  have hmain := hasFDerivAt_adaptiveSystem G f g J₀ D_u D_v uStar vStar AStar w₁Star dwk k
    hfderiv hkderiv
  have hpi : HasFDerivAt (globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k)
      (ContinuousLinearMap.pi fun idx ↦
        (coordProj idx).comp
          (LinearMap.toContinuousLinearMap
            (linearizedSystemMatrix G J₀ w₁Star D_u D_v AStar dwk).mulVecLin)) z₀ := by
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    rcases idx with ⟨i, a⟩ | ⟨i, j⟩
    · fin_cases a
      · exact (coordProj (Sum.inl (i, 0))).hasFDerivAt.comp z₀ hmain
      · exact (coordProj (Sum.inl (i, 1))).hasFDerivAt.comp z₀ hmain
    · by_cases hadj : G.Adj i j
      · have hfn : (fun z : E ↦
            globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inr (i, j))) =
            fun z : E ↦
              (AStar - globalAmplitude uStar vStar
                (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1)))) *
                k (z (Sum.inr (i, j))) := by
          ext z
          simp [globalAdaptiveSystemRHS, hadj]
        rw [hfn]
        let projUV : E →L[ℝ] (V → ℝ) × (V → ℝ) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun z ↦ (fun a ↦ z (Sum.inl (a, 0)), fun a ↦ z (Sum.inl (a, 1)))
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
        have hprojUV : projUV z₀ = (fun _ ↦ uStar, fun _ ↦ vStar) := by
          ext1 <;> ext a <;> simp [projUV, z₀]
        have hamp : HasFDerivAt
            (fun z : E ↦ AStar - globalAmplitude uStar vStar
              (fun a ↦ z (Sum.inl (a, 0))) (fun a ↦ z (Sum.inl (a, 1))))
            (0 : E →L[ℝ] ℝ) z₀ := by
          have hg := hasFDerivAt_globalAmplitude_zero (V := V) uStar vStar
          rw [← hprojUV] at hg
          refine ((hasFDerivAt_const AStar z₀).fun_sub (hg.comp z₀ projUV.hasFDerivAt)).congr_fderiv
            ?_
          ext
          simp
        have hk_comp : HasFDerivAt (fun z : E ↦ k (z (Sum.inr (i, j))))
            (dwk • coordProj (Sum.inr (i, j))) z₀ :=
          hkderiv.comp_hasFDerivAt z₀ (coordProj (Sum.inr (i, j))).hasFDerivAt
        refine (hamp.fun_mul hk_comp).congr_fderiv ?_
        ext dz
        rw [add_apply, smul_apply]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', z₀, smul_eq_mul,
          linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def]
        rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
        simp only [homogEquilibriumState_inl_zero, homogEquilibriumState_inl_one,
          globalAmplitude_self, sub_zero, smul_apply, smul_eq_mul, homogEquilibriumState_inr,
          smul_zero, zero_apply, add_zero, Matrix.zero_mulVec, zero_add, Sum.elim_inr,
          Matrix.smul_mulVec, Pi.smul_apply, adjDiagMatrix_mulVec, hadj, ↓reduceIte, mul_assoc]
        rfl
      · have hfn : (fun z : E ↦
            globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z (Sum.inr (i, j))) =
            fun _ : E ↦ 0 := by
          ext z
          simp [globalAdaptiveSystemRHS, hadj]
        rw [hfn]
        refine (hasFDerivAt_const (0 : ℝ) z₀).congr_fderiv ?_
        ext dz
        rw [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
          linearizedSystemMatrix_def, linearizedBlockLowerMatrix_def,
          Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.zero_mulVec, zero_add,
          Matrix.smul_mulVec, Pi.smul_apply, adjDiagMatrix_mulVec]
        simp [hadj]
  refine hpi.congr_fderiv ?_
  ext dz idx
  simp

end FrechetLinearization

section ActiveEdgeRestriction

variable {V : Type*}

private lemma weightedLaplacian_congr_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {w₁ w₂ : V → V → ℝ} (h : ∀ i j, G.Adj i j → w₁ i j = w₂ i j) :
    weightedLaplacian G w₁ = weightedLaplacian G w₂ := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [weightedLaplacian_apply_same, nodeStrength_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hadj
    · exact h i k hadj
    · rfl
  · simp only [weightedLaplacian_apply_of_ne G _ hij]
    split_ifs with hadj
    · exact h i j hadj
    · rfl

/-- Embed a state on the `(2n + 2E)`-dimensional active-edge subspace into the full phase space
`((V × Fin 2) ⊕ (V × V)) → ℝ` by setting non-edge weights to `0`. -/
noncomputable def activeEdgeEmbed (G : SimpleGraph V)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) : ((V × Fin 2) ⊕ (V × V)) → ℝ
  | Sum.inl p => y (Sum.inl p)
  | Sum.inr (i, j) => by classical exact if h : G.Adj i j then y (Sum.inr ⟨(i, j), h⟩) else 0

theorem activeEdgeEmbed_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    activeEdgeEmbed G y = fun idx ↦ match idx with
      | Sum.inl p => y (Sum.inl p)
      | Sum.inr (i, j) => if h : G.Adj i j then y (Sum.inr ⟨(i, j), h⟩) else 0 := by
  ext idx
  rcases idx with p | ⟨i, j⟩
  · rfl
  · unfold activeEdgeEmbed
    dsimp only
    split_ifs <;> rfl

@[simp]
theorem activeEdgeEmbed_inl (G : SimpleGraph V)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) (p : V × Fin 2) :
    activeEdgeEmbed G y (Sum.inl p) = y (Sum.inl p) := by
  unfold activeEdgeEmbed; rfl

@[simp]
theorem activeEdgeEmbed_inr_of_adj (G : SimpleGraph V)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) {i j : V} (hadj : G.Adj i j) :
    activeEdgeEmbed G y (Sum.inr (i, j)) = y (Sum.inr ⟨(i, j), hadj⟩) := by
  classical
  unfold activeEdgeEmbed
  simp [hadj]

@[simp]
theorem activeEdgeEmbed_inr_of_not_adj (G : SimpleGraph V)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) {i j : V} (hnadj : ¬ G.Adj i j) :
    activeEdgeEmbed G y (Sum.inr (i, j)) = 0 := by
  classical
  unfold activeEdgeEmbed
  simp [hnadj]

/-- Project a full phase-space state onto the `(2n + 2E)`-dimensional active-edge subspace. -/
def activeEdgeProj (G : SimpleGraph V) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ
  | Sum.inl p => z (Sum.inl p)
  | Sum.inr p => z (Sum.inr p.1)

theorem activeEdgeProj_def (G : SimpleGraph V) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    activeEdgeProj G z = fun idx ↦ match idx with
      | Sum.inl p => z (Sum.inl p)
      | Sum.inr p => z (Sum.inr p.1) := by
  ext idx
  rcases idx with p | p <;> unfold activeEdgeProj <;> rfl

@[simp]
theorem activeEdgeProj_inl (G : SimpleGraph V) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) (p : V × Fin 2) :
    activeEdgeProj G z (Sum.inl p) = z (Sum.inl p) := by
  unfold activeEdgeProj; rfl

@[simp]
theorem activeEdgeProj_inr (G : SimpleGraph V) (z : ((V × Fin 2) ⊕ (V × V)) → ℝ)
    (p : {p : V × V // G.Adj p.1 p.2}) :
    activeEdgeProj G z (Sum.inr p) = z (Sum.inr p.1) := by
  unfold activeEdgeProj; rfl

@[simp]
theorem activeEdgeProj_activeEdgeEmbed (G : SimpleGraph V)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    activeEdgeProj G (activeEdgeEmbed G y) = y := by
  ext idx
  rcases idx with p | ⟨⟨i, j⟩, hadj⟩
  · simp
  · simp [hadj]

/-- Continuous linear embedding of the active-edge phase space into the full phase space. -/
noncomputable def activeEdgeEmbedCLM [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) →L[ℝ]
      (((V × Fin 2) ⊕ (V × V)) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := activeEdgeEmbed G
      map_add' := fun y₁ y₂ ↦ by
        ext idx
        rcases idx with p | ⟨i, j⟩
        · simp
        · by_cases h : G.Adj i j <;> simp [h]
      map_smul' := fun c y ↦ by
        ext idx
        rcases idx with p | ⟨i, j⟩
        · simp
        · by_cases h : G.Adj i j <;> simp [h] }

@[simp]
theorem activeEdgeEmbedCLM_apply [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    activeEdgeEmbedCLM G y = activeEdgeEmbed G y := by
  unfold activeEdgeEmbedCLM; rfl

/-- Continuous linear projection from the full phase space onto the active-edge phase space. -/
noncomputable def activeEdgeProjCLM [Fintype V] (G : SimpleGraph V) :
    (((V × Fin 2) ⊕ (V × V)) → ℝ) →L[ℝ]
      (((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := activeEdgeProj G
      map_add' := fun _ _ ↦ by ext idx; rcases idx with p | p <;> simp
      map_smul' := fun _ _ ↦ by ext idx; rcases idx with p | p <;> simp }

@[simp]
theorem activeEdgeProjCLM_apply [Fintype V] (G : SimpleGraph V)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    activeEdgeProjCLM G z = activeEdgeProj G z := by
  unfold activeEdgeProjCLM; rfl

/-- Any full-space vector vanishing on all non-edges has the same sup-norm as its active-edge
projection. -/
theorem norm_eq_norm_activeEdgeProj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : ((V × Fin 2) ⊕ (V × V)) → ℝ} (hz : ∀ i j, ¬ G.Adj i j → z (Sum.inr (i, j)) = 0) :
    ‖z‖ = ‖activeEdgeProj G z‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun idx ↦ ?_
    rcases idx with p | ⟨i, j⟩
    · simpa using norm_le_pi_norm (activeEdgeProj G z) (Sum.inl p)
    · by_cases h : G.Adj i j
      · simpa using norm_le_pi_norm (activeEdgeProj G z) (Sum.inr ⟨(i, j), h⟩)
      · simp [hz i j h]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun idx ↦ ?_
    rcases idx with p | ⟨⟨i, j⟩, h⟩
    · simpa using norm_le_pi_norm z (Sum.inl p)
    · simpa using norm_le_pi_norm z (Sum.inr (i, j))

/-- Conjugating any block-lower-triangular matrix `linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C
c_w` by `activeEdgeEmbedCLM` and `activeEdgeProjCLM` yields `activeEdgeMatrix`. -/
theorem activeEdgeProjCLM_comp_linearizedBlockLowerMatrix_comp_activeEdgeEmbedCLM
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J₀ : Matrix (Fin 2) (Fin 2) ℝ) (w₁Star D_u D_v : ℝ)
    (C : Matrix (V × V) (V × Fin 2) ℝ) (c_w : ℝ) :
    (activeEdgeProjCLM G).comp
      ((LinearMap.toContinuousLinearMap
        (linearizedBlockLowerMatrix G J₀ w₁Star D_u D_v C c_w).mulVecLin).comp
        (activeEdgeEmbedCLM G)) =
      LinearMap.toContinuousLinearMap
        (activeEdgeMatrix G J₀ w₁Star D_u D_v
          (Matrix.of fun (p : {p : V × V // G.Adj p.1 p.2}) (q : V × Fin 2) ↦ C p.1 q)
          c_w).mulVecLin := by
  ext y idx
  have hfun : activeEdgeEmbed G y ∘ Sum.inl = y ∘ Sum.inl :=
    funext fun x ↦ activeEdgeEmbed_inl G y x
  simp only [ContinuousLinearMap.comp_apply, activeEdgeProjCLM_apply, activeEdgeEmbedCLM_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    linearizedBlockLowerMatrix_def, activeEdgeMatrix_def, Matrix.fromBlocks_mulVec]
  rcases idx with p | ⟨⟨i, j⟩, hadj⟩
  · simp only [activeEdgeProj_inl, Sum.elim_inl, Matrix.zero_mulVec, add_zero, hfun]
  · simp only [activeEdgeProj_inr, Sum.elim_inr, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [Pi.add_apply, Pi.add_apply]
    congr 1
    simp [adjDiagMatrix_mulVec, hadj]

/-- Homogeneous equilibrium state `u_i = u*`, `v_i = v*`, `w_{ij} = w₁*` on the `(2n +
2E)`-dimensional active-edge subspace. -/
def homogEquilibriumActiveState (G : SimpleGraph V) (uStar vStar w₁Star : ℝ) :
    ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ :=
  activeEdgeProj G (homogEquilibriumState uStar vStar w₁Star)

theorem homogEquilibriumActiveState_def (G : SimpleGraph V) (uStar vStar w₁Star : ℝ) :
    homogEquilibriumActiveState G uStar vStar w₁Star =
      activeEdgeProj G (homogEquilibriumState uStar vStar w₁Star) := by
  unfold homogEquilibriumActiveState; rfl

@[simp]
theorem homogEquilibriumActiveState_inl_zero (G : SimpleGraph V) (uStar vStar w₁Star : ℝ)
    (i : V) :
    homogEquilibriumActiveState G uStar vStar w₁Star (Sum.inl (i, 0)) = uStar := by
  unfold homogEquilibriumActiveState; simp

@[simp]
theorem homogEquilibriumActiveState_inl_one (G : SimpleGraph V) (uStar vStar w₁Star : ℝ)
    (i : V) :
    homogEquilibriumActiveState G uStar vStar w₁Star (Sum.inl (i, 1)) = vStar := by
  unfold homogEquilibriumActiveState; simp

@[simp]
theorem homogEquilibriumActiveState_inr (G : SimpleGraph V) (uStar vStar w₁Star : ℝ)
    (p : {p : V × V // G.Adj p.1 p.2}) :
    homogEquilibriumActiveState G uStar vStar w₁Star (Sum.inr p) = w₁Star := by
  unfold homogEquilibriumActiveState; simp

/-- Active-edge restriction of `adaptiveSystemRHS` on
`((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ`. -/
noncomputable def adaptiveSystemActiveRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ :=
  activeEdgeProj G (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (activeEdgeEmbed G y))

theorem adaptiveSystemActiveRHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k y =
      activeEdgeProj G
        (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (activeEdgeEmbed G y)) := by
  unfold adaptiveSystemActiveRHS; rfl

theorem activeEdgeProj_adaptiveSystemRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (z : ((V × Fin 2) ⊕ (V × V)) → ℝ) :
    activeEdgeProj G (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k z) =
      adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k (activeEdgeProj G z) := by
  classical
  have hlap :
      weightedLaplacian G (fun a b ↦ (activeEdgeEmbed G (activeEdgeProj G z)) (Sum.inr (a, b))) =
        weightedLaplacian G (fun a b ↦ z (Sum.inr (a, b))) := by
    refine weightedLaplacian_congr_adj G fun a b hab ↦ ?_
    simp [hab]
  ext idx
  rcases idx with ⟨i, a⟩ | ⟨⟨i, j⟩, hadj⟩
  · fin_cases a
    · simp [adaptiveSystemActiveRHS_def, speciesURHS_def, hlap]
    · simp [adaptiveSystemActiveRHS_def, speciesVRHS_def, hlap]
  · simp [adaptiveSystemActiveRHS_def, adaptiveWeightRHS_def, hadj]

theorem adaptiveSystemActiveRHS_homogEquilibriumActiveState_eq_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar w₁Star : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0) :
    adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k
      (homogEquilibriumActiveState G uStar vStar w₁Star) = 0 := by
  have heq := adaptiveSystemRHS_homogEquilibriumState_eq_zero G f g D_u D_v uStar vStar AStar
    w₁Star k hf hg hk
  have hproj : activeEdgeProj G (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k
      (homogEquilibriumState uStar vStar w₁Star)) = 0 := by
    rw [heq]
    ext idx
    rcases idx with p | p <;> simp
  rw [activeEdgeProj_adaptiveSystemRHS] at hproj
  exact hproj

/-- **Exact Fréchet derivative of the active-edge restriction `adaptiveSystemActiveRHS`** at
`homogEquilibriumActiveState G uStar vStar w₁Star`. -/
theorem hasFDerivAt_adaptiveSystemActive [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star) :
    HasFDerivAt (adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k)
      (LinearMap.toContinuousLinearMap
        (activeEdgeMatrix G J₀ w₁Star D_u D_v 0 (AStar * dwk)).mulVecLin)
      (homogEquilibriumActiveState G uStar vStar w₁Star) := by
  let E := ((V × Fin 2) ⊕ (V × V)) → ℝ
  let E_act := ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ
  let c₀ : E := fun idx ↦ match idx with
    | Sum.inl _ => 0
    | Sum.inr (i, j) => if G.Adj i j then 0 else w₁Star
  let lift : E_act → E := fun y ↦ c₀ + activeEdgeEmbed G y
  have hlift_inl : ∀ y : E_act, ∀ p : V × Fin 2, lift y (Sum.inl p) = y (Sum.inl p) := by
    intro y p
    change c₀ (Sum.inl p) + activeEdgeEmbed G y (Sum.inl p) = y (Sum.inl p)
    simp [c₀]
  have hlift_inr_adj : ∀ y : E_act, ∀ a b : V, ∀ h : G.Adj a b,
      lift y (Sum.inr (a, b)) = y (Sum.inr ⟨(a, b), h⟩) := by
    intro y a b h
    change c₀ (Sum.inr (a, b)) + activeEdgeEmbed G y (Sum.inr (a, b)) = y (Sum.inr ⟨(a, b), h⟩)
    simp [c₀, h]
  have hlift_eq : ∀ y : E_act,
      adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (activeEdgeEmbed G y) =
        adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (lift y) := by
    intro y
    have hlap : weightedLaplacian G (fun a b ↦ (activeEdgeEmbed G y) (Sum.inr (a, b))) =
        weightedLaplacian G (fun a b ↦ (lift y) (Sum.inr (a, b))) := by
      refine weightedLaplacian_congr_adj G fun a b hab ↦ ?_
      rw [hlift_inr_adj y a b hab, activeEdgeEmbed_inr_of_adj G y hab]
    ext idx
    rcases idx with ⟨i, a⟩ | ⟨i, j⟩
    · fin_cases a
      · simp [speciesURHS_def, hlap, hlift_inl]
      · simp [speciesVRHS_def, hlap, hlift_inl]
    · by_cases hadj : G.Adj i j
      · simp [adaptiveWeightRHS_def, hadj, hlift_inl, hlift_inr_adj y i j hadj]
      · simp [adaptiveWeightRHS_def, hadj]
  have hlift_at : lift (homogEquilibriumActiveState G uStar vStar w₁Star) =
      homogEquilibriumState uStar vStar w₁Star := by
    ext idx
    rcases idx with ⟨i, a⟩ | ⟨i, j⟩
    · fin_cases a <;> simp [hlift_inl]
    · by_cases hadj : G.Adj i j
      · simp [hlift_inr_adj _ i j hadj]
      · change c₀ (Sum.inr (i, j)) +
            activeEdgeEmbed G (homogEquilibriumActiveState G uStar vStar w₁Star) (Sum.inr (i, j)) =
          w₁Star
        simp [c₀, hadj]
  have hlift_deriv : HasFDerivAt lift (activeEdgeEmbedCLM G)
      (homogEquilibriumActiveState G uStar vStar w₁Star) := by
    simpa [lift] using
      (hasFDerivAt_const c₀ (homogEquilibriumActiveState G uStar vStar w₁Star)).fun_add
        (activeEdgeEmbedCLM G).hasFDerivAt
  have hsys := hasFDerivAt_adaptiveSystem G f g J₀ D_u D_v uStar vStar AStar w₁Star dwk k
    hfderiv hkderiv
  rw [← hlift_at] at hsys
  have hcomp := (activeEdgeProjCLM G).hasFDerivAt.comp
    (homogEquilibriumActiveState G uStar vStar w₁Star) (hsys.comp _ hlift_deriv)
  change HasFDerivAt
    (fun y ↦ activeEdgeProj G (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (lift y)))
    _ _ at hcomp
  have hfn : (fun y ↦ activeEdgeProj G
      (adaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (lift y))) =
      adaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k := by
    ext y idx
    simp [adaptiveSystemActiveRHS_def, ← hlift_eq y]
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  rw [linearizedSystemMatrix_def,
    activeEdgeProjCLM_comp_linearizedBlockLowerMatrix_comp_activeEdgeEmbedCLM]
  rfl

/-- Active-edge restriction of the global-amplitude adaptive system (`Appendix B`). -/
noncomputable def globalAdaptiveSystemActiveRHS [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ :=
  activeEdgeProj G
    (globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (activeEdgeEmbed G y))

theorem globalAdaptiveSystemActiveRHS_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (f g : ℝ → ℝ → ℝ) (D_u D_v uStar vStar AStar : ℝ) (k : ℝ → ℝ)
    (y : ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ) :
    globalAdaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k y =
      activeEdgeProj G
        (globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (activeEdgeEmbed G y)) := by
  unfold globalAdaptiveSystemActiveRHS; rfl

theorem globalAdaptiveSystemActiveRHS_homogEquilibriumActiveState_eq_zero
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (f g : ℝ → ℝ → ℝ)
    (D_u D_v uStar vStar AStar w₁Star : ℝ) (k : ℝ → ℝ)
    (hf : f uStar vStar = 0) (hg : g uStar vStar = 0) (hk : k w₁Star = 0) :
    globalAdaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k
      (homogEquilibriumActiveState G uStar vStar w₁Star) = 0 := by
  classical
  have hlap : weightedLaplacian G (fun x y ↦ activeEdgeEmbed G
      (homogEquilibriumActiveState G uStar vStar w₁Star) (Sum.inr (x, y))) =
      weightedLaplacian G (fun _ _ ↦ w₁Star) :=
    weightedLaplacian_congr_adj G fun x y hxy ↦ by simp [hxy]
  ext idx
  rcases idx with ⟨i, a⟩ | ⟨⟨i, j⟩, hadj⟩
  · fin_cases a
    · simp [globalAdaptiveSystemActiveRHS_def, speciesURHS_def, hlap, hf]
    · simp [globalAdaptiveSystemActiveRHS_def, speciesVRHS_def, hlap, hg]
  · simp [globalAdaptiveSystemActiveRHS_def, hadj, hk]

/-- **Exact Fréchet derivative of `globalAdaptiveSystemActiveRHS`** (`Appendix B`) at
`homogEquilibriumActiveState G uStar vStar w₁Star`. -/
theorem hasFDerivAt_globalAdaptiveSystemActive [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : ℝ → ℝ → ℝ) (J₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (D_u D_v uStar vStar AStar w₁Star dwk : ℝ) (k : ℝ → ℝ)
    (hfderiv : HasFDerivAt (fun p : Fin 2 → ℝ ↦ ![f (p 0) (p 1), g (p 0) (p 1)])
      (LinearMap.toContinuousLinearMap J₀.mulVecLin) ![uStar, vStar])
    (hkderiv : HasDerivAt k dwk w₁Star) :
    HasFDerivAt (globalAdaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k)
      (LinearMap.toContinuousLinearMap
        (activeEdgeMatrix G J₀ w₁Star D_u D_v 0 (AStar * dwk)).mulVecLin)
      (homogEquilibriumActiveState G uStar vStar w₁Star) := by
  let E := ((V × Fin 2) ⊕ (V × V)) → ℝ
  let E_act := ((V × Fin 2) ⊕ {p : V × V // G.Adj p.1 p.2}) → ℝ
  let c₀ : E := fun idx ↦ match idx with
    | Sum.inl _ => 0
    | Sum.inr (i, j) => if G.Adj i j then 0 else w₁Star
  let lift : E_act → E := fun y ↦ c₀ + activeEdgeEmbed G y
  have hlift_inl : ∀ y : E_act, ∀ p : V × Fin 2, lift y (Sum.inl p) = y (Sum.inl p) := by
    intro y p
    change c₀ (Sum.inl p) + activeEdgeEmbed G y (Sum.inl p) = y (Sum.inl p)
    simp [c₀]
  have hlift_inr_adj : ∀ y : E_act, ∀ a b : V, ∀ h : G.Adj a b,
      lift y (Sum.inr (a, b)) = y (Sum.inr ⟨(a, b), h⟩) := by
    intro y a b h
    change c₀ (Sum.inr (a, b)) + activeEdgeEmbed G y (Sum.inr (a, b)) = y (Sum.inr ⟨(a, b), h⟩)
    simp [c₀, h]
  have hlift_eq : ∀ y : E_act,
      globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (activeEdgeEmbed G y) =
        globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (lift y) := by
    intro y
    have hlap : weightedLaplacian G (fun a b ↦ (activeEdgeEmbed G y) (Sum.inr (a, b))) =
        weightedLaplacian G (fun a b ↦ (lift y) (Sum.inr (a, b))) := by
      refine weightedLaplacian_congr_adj G fun a b hab ↦ ?_
      rw [hlift_inr_adj y a b hab, activeEdgeEmbed_inr_of_adj G y hab]
    ext idx
    rcases idx with ⟨i, a⟩ | ⟨i, j⟩
    · fin_cases a
      · simp [speciesURHS_def, hlap, hlift_inl]
      · simp [speciesVRHS_def, hlap, hlift_inl]
    · by_cases hadj : G.Adj i j
      · simp [hadj, hlift_inl, hlift_inr_adj y i j hadj]
      · simp [hadj]
  have hlift_at : lift (homogEquilibriumActiveState G uStar vStar w₁Star) =
      homogEquilibriumState uStar vStar w₁Star := by
    ext idx
    rcases idx with ⟨i, a⟩ | ⟨i, j⟩
    · fin_cases a <;> simp [hlift_inl]
    · by_cases hadj : G.Adj i j
      · simp [hlift_inr_adj _ i j hadj]
      · change c₀ (Sum.inr (i, j)) +
            activeEdgeEmbed G (homogEquilibriumActiveState G uStar vStar w₁Star) (Sum.inr (i, j)) =
          w₁Star
        simp [c₀, hadj]
  have hlift_deriv : HasFDerivAt lift (activeEdgeEmbedCLM G)
      (homogEquilibriumActiveState G uStar vStar w₁Star) := by
    simpa [lift] using
      (hasFDerivAt_const c₀ (homogEquilibriumActiveState G uStar vStar w₁Star)).fun_add
        (activeEdgeEmbedCLM G).hasFDerivAt
  have hsys := hasFDerivAt_globalAdaptiveSystem G f g J₀ D_u D_v uStar vStar AStar w₁Star dwk k
    hfderiv hkderiv
  rw [← hlift_at] at hsys
  have hcomp := (activeEdgeProjCLM G).hasFDerivAt.comp
    (homogEquilibriumActiveState G uStar vStar w₁Star) (hsys.comp _ hlift_deriv)
  change HasFDerivAt
    (fun y ↦ activeEdgeProj G
      (globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (lift y)))
    _ _ at hcomp
  have hfn : (fun y ↦ activeEdgeProj G
      (globalAdaptiveSystemRHS G f g D_u D_v uStar vStar AStar k (lift y))) =
      globalAdaptiveSystemActiveRHS G f g D_u D_v uStar vStar AStar k := by
    ext y idx
    simp [globalAdaptiveSystemActiveRHS_def, ← hlift_eq y]
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  rw [linearizedSystemMatrix_def,
    activeEdgeProjCLM_comp_linearizedBlockLowerMatrix_comp_activeEdgeEmbedCLM]
  rfl

end ActiveEdgeRestriction

end

end Papers.arxiv_2509_10124
