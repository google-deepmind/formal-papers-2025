module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kan, Xingjian Li, Benjamin J. Zhang,
   Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis, "Stability of Transformers
   under Layer Normalization", arXiv:2510.09904 (v2), https://arxiv.org/abs/2510.09904. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2510_09904.Architecture

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Transpose-Jacobian Calculus and Transformer Component Jacobians

This module provides the transpose-Jacobian differential calculus, column-major matrix
vectorization, block-matrix algebra, and exact Jacobian formulas for softmax, LayerNorm,
and multi-head self-attention used in Kelvin Kan et al., *Stability of Transformers under
Layer Normalization* (`arXiv:2510.09904v2`):

1. **Transpose-Jacobian calculus and block matrices**: `vecMat`, `unvecMat`, `vecMatCLE`,
   `transposeJacCLM`, `transposeJacobian`, `gradVec`, `matrixTransposeJacobian`,
   `matrixGradVec`, chain rules (`transposeJacobian_comp`, `matrixTransposeJacobian_comp`),
   and block-matrix algebra (`blockMat`, `blockDiagMat`).
2. **Softmax Jacobian**: `hasFDerivAt_softmax` and `transposeJacobian_softmax` establishing
   $\nabla_{\mathbf{s}} \mathrm{softmax}(\mathbf{s}) =
   \mathrm{diag}(\mathbf{a}) - \mathbf{a}\mathbf{a}^\top$.
3. **LayerNorm Jacobian**: `hasFDerivAt_layerNorm` and `transposeJacobian_layerNorm` for both
   unregularized (`eps = 0` at `0 < coordVar x`) and regularized (`0 < eps`) LayerNorm, plus
   the positive homogeneity identity `transposeJacobian_layerNorm_zero_smul`.
4. **Self-attention Jacobian**: `hasFDerivAt_selfAttnMat_col`,
   `transposeJacobian_selfAttnMat_col`, `matrixTransposeJacobian_selfAttnMat`, and linearity
   in the value and output projection weights `V^h` and `W^h`.

## Main declarations

- `Papers.«arxiv-2510.09904».vecMat`, `Papers.«arxiv-2510.09904».unvecMat`,
  `Papers.«arxiv-2510.09904».vecMatCLE`, `Papers.«arxiv-2510.09904».transposeJacCLM`,
  `Papers.«arxiv-2510.09904».transposeJacobian`, `Papers.«arxiv-2510.09904».gradVec`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian`,
  `Papers.«arxiv-2510.09904».matrixGradVec`, `Papers.«arxiv-2510.09904».transposeJacobian_comp`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_comp`,
  `Papers.«arxiv-2510.09904».blockMat`, `Papers.«arxiv-2510.09904».blockDiagMat`.
- `Papers.«arxiv-2510.09904».softmaxJac`, `Papers.«arxiv-2510.09904».hasFDerivAt_softmax`,
  `Papers.«arxiv-2510.09904».transposeJacobian_softmax`.
- `Papers.«arxiv-2510.09904».layerNormJac`, `Papers.«arxiv-2510.09904».hasFDerivAt_layerNorm`,
  `Papers.«arxiv-2510.09904».transposeJacobian_layerNorm`,
  `Papers.«arxiv-2510.09904».transposeJacobian_layerNorm_zero`,
  `Papers.«arxiv-2510.09904».transposeJacobian_layerNorm_reg`,
  `Papers.«arxiv-2510.09904».transposeJacobian_layerNorm_zero_smul`.
- `Papers.«arxiv-2510.09904».attnHeadColJac`, `Papers.«arxiv-2510.09904».attnColJac`,
  `Papers.«arxiv-2510.09904».hasFDerivAt_selfAttnMat_col`,
  `Papers.«arxiv-2510.09904».transposeJacobian_selfAttnMat_col`,
  `Papers.«arxiv-2510.09904».matrixTransposeJacobian_selfAttnMat`.

## Source correspondence

- Appendix C (`\label{prop:grad_LN}`): `layerNormJac`, `hasFDerivAt_layerNorm`,
  `transposeJacobian_layerNorm_zero`, `transposeJacobian_layerNorm_reg`,
  `transposeJacobian_layerNorm_zero_smul`.
- Appendix D (`\label{prop:grad_attn}`, `\label{eq:grad_attn}`): `attnHeadColJac`, `attnColJac`,
  `hasFDerivAt_selfAttnMat_col`, `transposeJacobian_selfAttnMat_col`, and linearity in `V^h` and
  `W^h`.

## Formalization notes

- **Appendix C (`\label{prop:grad_LN}`, line 558 of `arXiv:2510.09904v2`)**: The stated formula
  $\nabla \mathrm{LN}(\mathbf{x}) = \frac{\mathrm{diag}(\boldsymbol{\gamma})}{\sigma} -
  \frac{1}{d}\frac{(\mathbf{x} - \mu)(\boldsymbol{\gamma} \odot (\mathbf{x} - \mu))^\top}{\sigma^3}$
  omits the centering term $-\frac{1}{d\sigma}\mathbf{1}\boldsymbol{\gamma}^\top$ arising from
  $\frac{\partial \mu}{\partial x_i} = \frac{1}{d}$. At $d = 2$, $\boldsymbol{\gamma} = (1, 1)$,
  $\boldsymbol{\beta} = (0, 0)$, and $\mathbf{x} = (0, 2)$, unregularized LayerNorm is locally
  constant equal to $(-1, 1)$ so its true Jacobian is $0$, whereas the omitted-term formula
  evaluates to $\frac{1}{2}\mathbf{1}\mathbf{1}^\top \neq 0$. Our `layerNormJac` and
  `transposeJacobian_layerNorm` include the exact
  $-\frac{1}{d\sigma}\mathbf{1}\boldsymbol{\gamma}^\top$ term.
-/

@[expose] public section

namespace Papers.arxiv_2510_09904

open scoped Matrix NNReal

/-! ### Private Calculus Helpers -/

section Helpers

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul : HasFDerivAt (fun y ↦ f y * (g y)⁻¹)
      (f x • (-(g x ^ 2)⁻¹ • g') + (g x)⁻¹ • f') x := hf.mul hinv
  have hfun : (fun y ↦ f y * (g y)⁻¹) = (fun y ↦ f y / g y) := by
    ext y; exact (div_eq_mul_inv (f y) (g y)).symm
  rw [hfun] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]
  ring

private lemma sum_sub_coordMean_eq_zero {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    ∑ i : Fin d, (x i - NeuralNetwork.coordMean x) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    NeuralNetwork.coordMean_def, mul_div_cancel₀ _ hd0, sub_self]

end Helpers

/-! ### Vectorization, Transpose-Jacobian, Chain Rule, and Block Matrices -/

section JacobianAlgebra

/-- Column-major vectorization `Fin n × Fin d → ℝ` of `X : Matrix (Fin d) (Fin n) ℝ`, pairing
token column `j : Fin n` with feature index `r : Fin d`. -/
def vecMat {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : Fin n × Fin d → ℝ :=
  fun p ↦ X p.2 p.1

lemma vecMat_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    vecMat X = fun p ↦ X p.2 p.1 := rfl

@[simp, grind =] lemma vecMat_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (p : Fin n × Fin d) : vecMat X p = X p.2 p.1 := rfl
@[simp] lemma vecMat_add {d n : ℕ} (X Y : Matrix (Fin d) (Fin n) ℝ) :
    vecMat (X + Y) = vecMat X + vecMat Y := rfl
@[simp] lemma vecMat_smul {d n : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    vecMat (c • X) = c • vecMat X := rfl

/-- Reshape a column-vectorized vector `v : Fin n × Fin d → ℝ` back into
`Matrix (Fin d) (Fin n) ℝ`. -/
def unvecMat {d n : ℕ} (v : Fin n × Fin d → ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r j ↦ v (j, r)

lemma unvecMat_def {d n : ℕ} (v : Fin n × Fin d → ℝ) :
    unvecMat v = Matrix.of fun r j ↦ v (j, r) := rfl
@[simp, grind =] lemma unvecMat_apply {d n : ℕ} (v : Fin n × Fin d → ℝ)
    (r : Fin d) (j : Fin n) : unvecMat v r j = v (j, r) := rfl
@[simp, grind =] lemma vecMat_unvecMat {d n : ℕ} (v : Fin n × Fin d → ℝ) :
    vecMat (unvecMat v) = v := rfl
@[simp, grind =] lemma unvecMat_vecMat {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    unvecMat (vecMat X) = X := rfl
@[simp] lemma unvecMat_add {d n : ℕ} (u v : Fin n × Fin d → ℝ) :
    unvecMat (u + v) = unvecMat u + unvecMat v := rfl
@[simp] lemma unvecMat_smul {d n : ℕ} (c : ℝ) (v : Fin n × Fin d → ℝ) :
    unvecMat (c • v) = c • unvecMat v := rfl

@[simp] lemma vecMat_single {d n : ℕ} (r : Fin d) (j : Fin n) :
    vecMat (Matrix.single r j (1 : ℝ)) = Pi.single (j, r) 1 := by
  ext ⟨j', r'⟩
  simp only [vecMat_apply, Matrix.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : r = r' <;> by_cases h2 : j = j' <;> simp [h1, h2, eq_comm]

section FrobeniusNormHelpers

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm of any real matrix as the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ‖A‖ ^ 2 = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuous linear equivalence identifying `Matrix (Fin d) (Fin n) ℝ` (with Frobenius norm)
with `Fin n × Fin d → ℝ`. -/
noncomputable def vecMatCLE (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ ≃L[ℝ] (Fin n × Fin d → ℝ) where
  toFun := vecMat
  invFun := unvecMat
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := vecMat_add
  map_smul' := vecMat_smul
  continuous_toFun := by
    let L : Matrix (Fin d) (Fin n) ℝ →ₗ[ℝ] (Fin n × Fin d → ℝ) :=
      ⟨⟨vecMat, vecMat_add⟩, vecMat_smul⟩
    exact (LinearMap.mkContinuous L 1 fun X ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg X)]
      intro ⟨j, r⟩; exact Matrix.norm_apply_le_frobenius_norm X r j).continuous
  continuous_invFun := by
    let L : (Fin n × Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin n) ℝ :=
      ⟨⟨unvecMat, unvecMat_add⟩, unvecMat_smul⟩
    exact (LinearMap.mkContinuous L (Real.sqrt (d * n)) fun v ↦ by
      have hsq : ‖unvecMat v‖ ^ 2 ≤ (Real.sqrt (d * n) * ‖v‖) ^ 2 := by
        rw [frobenius_norm_sq_eq_sum]
        calc
          ∑ r : Fin d, ∑ j : Fin n, (unvecMat v r j) ^ 2
            ≤ ∑ _r : Fin d, ∑ _j : Fin n, ‖v‖ ^ 2 := by
              refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hle : |v (j, r)| ≤ ‖v‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm v (j, r)
              exact sq_le_sq' (neg_le_of_abs_le hle) (le_of_abs_le hle)
          _ = (d : ℝ) * (n : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ = (Real.sqrt (d * n) * ‖v‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg n))]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).continuous

@[simp] lemma vecMatCLE_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    vecMatCLE d n X = vecMat X := rfl
@[simp] lemma vecMatCLE_symm_apply {d n : ℕ} (v : Fin n × Fin d → ℝ) :
    (vecMatCLE d n).symm v = unvecMat v := rfl

end FrobeniusNormHelpers

/-- Continuous linear map `(ι → ℝ) →L[ℝ] (κ → ℝ)` whose transpose-matrix representation is
`M : Matrix ι κ ℝ`, mapping `v ↦ fun j ↦ ∑ i, M i j * v i`. -/
noncomputable def transposeJacCLM {ι κ : Type*} [Fintype ι]
    (M : Matrix ι κ ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ∑ i : ι, M i j • ContinuousLinearMap.proj i

lemma transposeJacCLM_apply {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ)
    (v : ι → ℝ) (j : κ) : transposeJacCLM M v j = ∑ i : ι, M i j * v i := by
  simp [transposeJacCLM]
@[simp, grind =] lemma transposeJacCLM_single {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ ℝ) (i : ι) (j : κ) : transposeJacCLM M (Pi.single i 1) j = M i j := by
  simp [transposeJacCLM_apply, Pi.single_apply]
@[simp] lemma transposeJacCLM_zero {ι κ : Type*} [Fintype ι] :
    transposeJacCLM (0 : Matrix ι κ ℝ) = 0 := by ext v j; simp [transposeJacCLM_apply]
@[simp] lemma transposeJacCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    transposeJacCLM (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  ext v j; simp [transposeJacCLM_apply, Matrix.one_apply]
@[simp] lemma transposeJacCLM_add {ι κ : Type*} [Fintype ι] (A B : Matrix ι κ ℝ) :
    transposeJacCLM (A + B) = transposeJacCLM A + transposeJacCLM B := by
  ext v j; simp [transposeJacCLM_apply, add_mul, Finset.sum_add_distrib]
@[simp] lemma transposeJacCLM_sub {ι κ : Type*} [Fintype ι] (A B : Matrix ι κ ℝ) :
    transposeJacCLM (A - B) = transposeJacCLM A - transposeJacCLM B := by
  ext v j; simp [transposeJacCLM_apply, sub_mul, Finset.sum_sub_distrib]
@[simp] lemma transposeJacCLM_smul {ι κ : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι κ ℝ) :
    transposeJacCLM (c • A) = c • transposeJacCLM A := by
  ext v j; simp [transposeJacCLM_apply, mul_assoc, ← Finset.mul_sum]

theorem transposeJacCLM_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    transposeJacCLM (A * B) = (transposeJacCLM B).comp (transposeJacCLM A) := by
  ext v j
  simp only [ContinuousLinearMap.comp_apply, transposeJacCLM_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem clm_eq_transposeJacCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) :
    L = transposeJacCLM (Matrix.of fun i j ↦ L (Pi.single i 1) j) := by
  ext v j
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    transposeJacCLM_apply, Matrix.of_apply, mul_comm]

theorem transposeJacCLM_injective {ι κ : Type*} [Fintype ι] :
    Function.Injective (transposeJacCLM (ι := ι) (κ := κ)) := by
  classical
  intro A B hAB; ext i j
  simpa using congrFun (DFunLike.congr_fun hAB (Pi.single i 1)) j

/-- General-index transpose-Jacobian matrix `(i, j) ↦ ∂f_j / ∂x_i` of `f : (ι → ℝ) → (κ → ℝ)` at
`x : ι → ℝ`. -/
noncomputable def transposeJacobianOf {ι κ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single i 1) j

/-- Transpose-Jacobian matrix `∇_x f(x) ∈ ℝ^{m × n}` with `(i, j)`-entry `∂f_j / ∂x_i`. -/
noncomputable def transposeJacobian {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ := transposeJacobianOf f x

lemma transposeJacobian_def {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin m → ℝ) :
    transposeJacobian f x = Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single i 1) j := rfl
@[simp, grind =] lemma transposeJacobian_apply {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ))
    (x : Fin m → ℝ) (i : Fin m) (j : Fin n) :
    transposeJacobian f x i j = fderiv ℝ f x (Pi.single i 1) j := rfl
lemma transposeJacobianOf_apply {ι κ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (i : ι) (j : κ) :
    transposeJacobianOf f x i j = fderiv ℝ f x (Pi.single i 1) j := rfl

theorem hasFDerivAt_transposeJacobianOf_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (κ → ℝ)} {M : Matrix ι κ ℝ} {x : ι → ℝ}
    (hf : HasFDerivAt f (transposeJacCLM M) x) : transposeJacobianOf f x = M := by
  ext i j
  rw [transposeJacobianOf_apply, hf.fderiv, transposeJacCLM_single]

theorem hasFDerivAt_transposeJacobian_eq {m n : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)}
    {M : Matrix (Fin m) (Fin n) ℝ} {x : Fin m → ℝ}
    (hf : HasFDerivAt f (transposeJacCLM M) x) : transposeJacobian f x = M :=
  hasFDerivAt_transposeJacobianOf_eq hf

theorem fderiv_eq_transposeJacCLM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    fderiv ℝ f x = transposeJacCLM (transposeJacobianOf f x) :=
  clm_eq_transposeJacCLM (fderiv ℝ f x)

@[simp]
theorem transposeJacobianOf_id {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    transposeJacobianOf (id : (ι → ℝ) → (ι → ℝ)) x = 1 := by
  ext i j
  rw [transposeJacobianOf_apply, fderiv_id, ContinuousLinearMap.id_apply,
    Pi.single_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

@[simp]
theorem transposeJacobian_id {m : ℕ} (x : Fin m → ℝ) :
    transposeJacobian (id : (Fin m → ℝ) → (Fin m → ℝ)) x = 1 :=
  transposeJacobianOf_id x

@[simp]
theorem transposeJacobianOf_const {ι κ : Type*} [DecidableEq ι]
    (c : κ → ℝ) (x : ι → ℝ) :
    transposeJacobianOf (fun _ : ι → ℝ ↦ c) x = 0 := by
  ext i j; simp [transposeJacobianOf_apply]

@[simp]
theorem transposeJacobian_const {m n : ℕ} (c : Fin n → ℝ) (x : Fin m → ℝ) :
    transposeJacobian (fun _ : Fin m → ℝ ↦ c) x = 0 :=
  transposeJacobianOf_const c x

theorem transposeJacobian_add {m n : ℕ} {f g : (Fin m → ℝ) → (Fin n → ℝ)} {x : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    transposeJacobian (fun y ↦ f y + g y) x = transposeJacobian f x + transposeJacobian g x := by
  ext i j
  simp [transposeJacobian_apply, fderiv_fun_add hf hg]

theorem transposeJacobian_const_smul {m n : ℕ} (c : ℝ) {f : (Fin m → ℝ) → (Fin n → ℝ)}
    (x : Fin m → ℝ) : transposeJacobian (fun y ↦ c • f y) x = c • transposeJacobian f x := by
  ext i j
  change fderiv ℝ (c • f) x (Pi.single i 1) j = c * fderiv ℝ f x (Pi.single i 1) j
  rw [fderiv_const_smul_field]
  rfl

/-- Chain rule for transpose-Jacobians over general finite index sets:
`∇_x (g ∘ f) = ∇_x f * ∇_y g`. -/
theorem transposeJacobianOf_comp {ι κ μ : Type*} [Finite ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {f : (ι → ℝ) → (κ → ℝ)} {g : (κ → ℝ) → (μ → ℝ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    transposeJacobianOf (g ∘ f) x = transposeJacobianOf f x * transposeJacobianOf g (f x) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hfg : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    hg.hasFDerivAt.comp x hf.hasFDerivAt
  rw [fderiv_eq_transposeJacCLM g (f x), fderiv_eq_transposeJacCLM f x,
    ← transposeJacCLM_mul] at hfg
  exact hasFDerivAt_transposeJacobianOf_eq hfg

/-- Chain rule for transpose-Jacobians: `∇_x (g ∘ f) = ∇_x f * ∇_y g`. -/
theorem transposeJacobian_comp {m p n : ℕ}
    {f : (Fin m → ℝ) → (Fin p → ℝ)} {g : (Fin p → ℝ) → (Fin n → ℝ)} {x : Fin m → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    transposeJacobian (g ∘ f) x = transposeJacobian f x * transposeJacobian g (f x) :=
  transposeJacobianOf_comp hg hf

/-- Gradient vector `i ↦ ∂g / ∂x_i` of a scalar function `g : (ι → ℝ) → ℝ`. -/
noncomputable def gradVecOf {ι : Type*} [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ fderiv ℝ g x (Pi.single i 1)

/-- Gradient vector `i ↦ ∂g / ∂x_i` of a scalar function `g : (Fin m → ℝ) → ℝ`. -/
noncomputable def gradVec {m : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  gradVecOf g x

@[simp, grind =]
lemma gradVec_apply {m : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i : Fin m) :
    gradVec g x i = fderiv ℝ g x (Pi.single i 1) := rfl

/-- Scalar-valued chain rule: `∇_x (g ∘ f) = ∇_x f *ᵥ ∇_y g`. -/
theorem gradVecOf_comp {ι κ : Type*} [Finite ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {f : (ι → ℝ) → (κ → ℝ)} {g : (κ → ℝ) → ℝ} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    gradVecOf (g ∘ f) x = transposeJacobianOf f x *ᵥ gradVecOf g (f x) := by
  let : Fintype ι := Fintype.ofFinite ι
  ext i
  rw [gradVecOf, fderiv_comp x hg hf, ContinuousLinearMap.comp_apply]
  let u := fderiv ℝ f x (Pi.single i 1)
  have hu : u = ∑ k : κ, u k • Pi.single k (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℝ g (f x) u = (transposeJacobianOf f x *ᵥ gradVecOf g (f x)) i
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, transposeJacobianOf_apply,
    gradVecOf]
  rfl

/-- Scalar-valued chain rule: `∇_x (g ∘ f) = ∇_x f *ᵥ ∇_y g`. -/
theorem gradVec_comp {m n : ℕ} {f : (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    {x : Fin m → ℝ} (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    gradVec (g ∘ f) x = transposeJacobian f x *ᵥ gradVec g (f x) :=
  gradVecOf_comp hg hf

/-- Column-vectorized block transpose-Jacobian of a matrix-valued map
`F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n') ℝ`. -/
noncomputable def matrixTransposeJacobian {d n d' n' : ℕ}
    (F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n') ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n × Fin d) (Fin n' × Fin d') ℝ :=
  transposeJacobianOf (fun v ↦ vecMat (F (unvecMat v))) (vecMat X)

lemma matrixTransposeJacobian_def {d n d' n' : ℕ}
    (F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n') ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    matrixTransposeJacobian F X =
      transposeJacobianOf (fun v ↦ vecMat (F (unvecMat v))) (vecMat X) := rfl

/-- Column-vectorized gradient of a matrix-input scalar function
`G : Matrix (Fin d) (Fin n) ℝ → ℝ`. -/
noncomputable def matrixGradVec {d n : ℕ} (G : Matrix (Fin d) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) : Fin n × Fin d → ℝ :=
  gradVecOf (fun v ↦ G (unvecMat v)) (vecMat X)

lemma matrixGradVec_def {d n : ℕ} (G : Matrix (Fin d) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    matrixGradVec G X = gradVecOf (fun v ↦ G (unvecMat v)) (vecMat X) := rfl
@[simp, grind =] theorem matrixGradVec_apply {d n : ℕ} (G : Matrix (Fin d) (Fin n) ℝ → ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) (p : Fin n × Fin d) :
    matrixGradVec G X p = fderiv ℝ (fun v ↦ G (unvecMat v)) (vecMat X) (Pi.single p 1) := rfl

@[simp]
theorem matrixTransposeJacobian_id {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    matrixTransposeJacobian (id : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ) X = 1 :=
  transposeJacobianOf_id (vecMat X)

theorem matrixTransposeJacobian_add {d n d' n' : ℕ}
    {F G : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n') ℝ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hF : DifferentiableAt ℝ (fun v ↦ vecMat (F (unvecMat v))) (vecMat X))
    (hG : DifferentiableAt ℝ (fun v ↦ vecMat (G (unvecMat v))) (vecMat X)) :
    matrixTransposeJacobian (fun Y ↦ F Y + G Y) X =
      matrixTransposeJacobian F X + matrixTransposeJacobian G X := by
  ext p q
  have hfun : (fun v ↦ vecMat (F (unvecMat v) + G (unvecMat v))) =
      (fun v ↦ vecMat (F (unvecMat v)) + vecMat (G (unvecMat v))) := rfl
  simp only [matrixTransposeJacobian_def, transposeJacobianOf_apply, hfun,
    fderiv_fun_add hF hG, add_apply, Pi.add_apply, Matrix.add_apply]

theorem matrixTransposeJacobian_const_smul {d n d' n' : ℕ} (c : ℝ)
    (F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n') ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    matrixTransposeJacobian (fun Y ↦ c • F Y) X = c • matrixTransposeJacobian F X := by
  ext p q
  change fderiv ℝ (c • fun v ↦ vecMat (F (unvecMat v))) (vecMat X) (Pi.single p 1) q =
    c * fderiv ℝ (fun v ↦ vecMat (F (unvecMat v))) (vecMat X) (Pi.single p 1) q
  rw [fderiv_const_smul_field]
  rfl

theorem matrixTransposeJacobian_comp {d₁ n₁ d₂ n₂ d₃ n₃ : ℕ}
    {F : Matrix (Fin d₁) (Fin n₁) ℝ → Matrix (Fin d₂) (Fin n₂) ℝ}
    {G : Matrix (Fin d₂) (Fin n₂) ℝ → Matrix (Fin d₃) (Fin n₃) ℝ}
    {X : Matrix (Fin d₁) (Fin n₁) ℝ}
    (hG : DifferentiableAt ℝ (fun v ↦ vecMat (G (unvecMat v))) (vecMat (F X)))
    (hF : DifferentiableAt ℝ (fun v ↦ vecMat (F (unvecMat v))) (vecMat X)) :
    matrixTransposeJacobian (G ∘ F) X =
      matrixTransposeJacobian F X * matrixTransposeJacobian G (F X) := by
  have hcomp : (fun v ↦ vecMat ((G ∘ F) (unvecMat v))) =
      (fun w ↦ vecMat (G (unvecMat w))) ∘ (fun v ↦ vecMat (F (unvecMat v))) := by
    ext v p; simp
  rw [matrixTransposeJacobian_def, hcomp]
  exact transposeJacobianOf_comp hG hF

theorem matrixGradVec_comp {d₁ n₁ d₂ n₂ : ℕ}
    {F : Matrix (Fin d₁) (Fin n₁) ℝ → Matrix (Fin d₂) (Fin n₂) ℝ}
    {G : Matrix (Fin d₂) (Fin n₂) ℝ → ℝ} {X : Matrix (Fin d₁) (Fin n₁) ℝ}
    (hG : DifferentiableAt ℝ (fun w ↦ G (unvecMat w)) (vecMat (F X)))
    (hF : DifferentiableAt ℝ (fun v ↦ vecMat (F (unvecMat v))) (vecMat X)) :
    matrixGradVec (G ∘ F) X = matrixTransposeJacobian F X *ᵥ matrixGradVec G (F X) := by
  have hcomp : (fun v ↦ (G ∘ F) (unvecMat v)) =
      (fun w ↦ G (unvecMat w)) ∘ (fun v ↦ vecMat (F (unvecMat v))) := by
    ext v; simp
  rw [matrixGradVec, hcomp]
  exact gradVecOf_comp hG hF

theorem gradVec_comp_matrix {p d n : ℕ}
    {h : (Fin p → ℝ) → Matrix (Fin d) (Fin n) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ → ℝ} {θ : Fin p → ℝ}
    (hG : DifferentiableAt ℝ (fun w ↦ G (unvecMat w)) (vecMat (h θ)))
    (hh : DifferentiableAt ℝ (fun t ↦ vecMat (h t)) θ) :
    gradVec (fun t ↦ G (h t)) θ =
      transposeJacobianOf (fun t ↦ vecMat (h t)) θ *ᵥ matrixGradVec G (h θ) := by
  have hcomp : (fun t ↦ G (h t)) = (fun w ↦ G (unvecMat w)) ∘ (fun t ↦ vecMat (h t)) := by
    ext t; simp
  rw [gradVec, hcomp]
  exact gradVecOf_comp hG hh

section MatrixFDerivBridge

open scoped Matrix.Norms.Frobenius

theorem hasFDerivAt_vecMat_iff {d n d' n' : ℕ}
    {F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n') ℝ}
    {M : Matrix (Fin n × Fin d) (Fin n' × Fin d') ℝ}
    {X : Matrix (Fin d) (Fin n) ℝ} :
    HasFDerivAt (fun v ↦ vecMat (F (unvecMat v))) (transposeJacCLM M) (vecMat X) ↔
      HasFDerivAt F ((vecMatCLE d' n').symm.toContinuousLinearMap ∘L
        transposeJacCLM M ∘L (vecMatCLE d n).toContinuousLinearMap) X := by
  let e₁ := vecMatCLE d n
  let e₂ := vecMatCLE d' n'
  constructor
  · intro h
    have hcomp := (e₂.symm.toContinuousLinearMap.hasFDerivAt.comp (vecMat X) h).comp X
      e₁.toContinuousLinearMap.hasFDerivAt
    exact hcomp.congr_fderiv (by ext Y r j; rfl)
  · intro h
    have hcomp := (e₂.toContinuousLinearMap.hasFDerivAt.comp X h).comp (vecMat X)
      e₁.symm.toContinuousLinearMap.hasFDerivAt
    exact hcomp.congr_fderiv (by ext v ⟨j, r⟩; rfl)

end MatrixFDerivBridge

/-! ### Block Matrices and Column-Wise Jacobian Lifts -/

/-- General `n × n` block matrix with `(i, j)`-th block `M i j : Matrix (Fin d₁) (Fin d₂) ℝ`. -/
def blockMat {n d₁ d₂ : ℕ} (M : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin n × Fin d₁) (Fin n × Fin d₂) ℝ :=
  Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2

@[simp, grind =]
lemma blockMat_apply {n d₁ d₂ : ℕ} (M : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ)
    (p : Fin n × Fin d₁) (q : Fin n × Fin d₂) :
    blockMat M p q = M p.1 q.1 p.2 q.2 := rfl

/-- Block-diagonal matrix with `j`-th diagonal block `B j : Matrix (Fin d₁) (Fin d₂) ℝ`. -/
def blockDiagMat {n d₁ d₂ : ℕ} (B : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    Matrix (Fin n × Fin d₁) (Fin n × Fin d₂) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

@[simp, grind =]
lemma blockDiagMat_apply {n d₁ d₂ : ℕ} (B : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ)
    (p : Fin n × Fin d₁) (q : Fin n × Fin d₂) :
    blockDiagMat B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := rfl

theorem blockDiagMat_eq_blockMat {n d₁ d₂ : ℕ} (B : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    blockDiagMat B = blockMat (fun i j ↦ if i = j then B i else 0) := by
  ext p q
  simp only [blockDiagMat_apply, blockMat_apply]
  split_ifs <;> simp

@[simp] theorem blockDiagMat_zero {n d₁ d₂ : ℕ} :
    blockDiagMat (fun _ : Fin n ↦ (0 : Matrix (Fin d₁) (Fin d₂) ℝ)) = 0 := by ext p q; simp
@[simp] theorem blockDiagMat_one {n d : ℕ} :
    blockDiagMat (fun _ : Fin n ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp only [blockDiagMat_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> simp [hij]
@[simp] theorem blockMat_add {n d₁ d₂ : ℕ}
    (M N : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    blockMat M + blockMat N = blockMat (fun i j ↦ M i j + N i j) := rfl
@[simp] theorem blockMat_sub {n d₁ d₂ : ℕ}
    (M N : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    blockMat M - blockMat N = blockMat (fun i j ↦ M i j - N i j) := rfl
@[simp] theorem blockMat_smul {n d₁ d₂ : ℕ} (c : ℝ)
    (M : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    c • blockMat M = blockMat (fun i j ↦ c • M i j) := rfl
@[simp] theorem blockDiagMat_add {n d₁ d₂ : ℕ} (A B : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    blockDiagMat A + blockDiagMat B = blockDiagMat (fun i ↦ A i + B i) := by
  ext p q; simp only [Matrix.add_apply, blockDiagMat_apply]; split_ifs <;> simp
@[simp] theorem blockDiagMat_sub {n d₁ d₂ : ℕ} (A B : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    blockDiagMat A - blockDiagMat B = blockDiagMat (fun i ↦ A i - B i) := by
  ext p q; simp only [Matrix.sub_apply, blockDiagMat_apply]; split_ifs <;> simp
@[simp] theorem blockDiagMat_smul {n d₁ d₂ : ℕ} (c : ℝ) (A : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    c • blockDiagMat A = blockDiagMat (fun i ↦ c • A i) := by
  ext p q; simp only [Matrix.smul_apply, blockDiagMat_apply, smul_eq_mul]; split_ifs <;> simp

theorem blockMat_mul {n d₁ d₂ d₃ : ℕ}
    (M : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ)
    (N : Fin n → Fin n → Matrix (Fin d₂) (Fin d₃) ℝ) :
    blockMat M * blockMat N = blockMat (fun i j ↦ ∑ k : Fin n, M i k * N k j) := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp only [Matrix.mul_apply, blockMat_apply, Matrix.sum_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem blockDiagMat_mul {n d₁ d₂ d₃ : ℕ}
    (A : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) (B : Fin n → Matrix (Fin d₂) (Fin d₃) ℝ) :
    blockDiagMat A * blockDiagMat B = blockDiagMat (fun i ↦ A i * B i) := by
  ext ⟨i, r⟩ ⟨j, s⟩; simp only [Matrix.mul_apply, blockDiagMat_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  by_cases hij : i = j <;> simp [hij, Finset.sum_ite_eq']

theorem blockDiagMat_mul_blockMat {n d₁ d₂ d₃ : ℕ}
    (A : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ)
    (M : Fin n → Fin n → Matrix (Fin d₂) (Fin d₃) ℝ) :
    blockDiagMat A * blockMat M = blockMat (fun i j ↦ A i * M i j) := by
  rw [blockDiagMat_eq_blockMat, blockMat_mul]; congr 1; ext i j r s
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

theorem blockMat_mul_blockDiagMat {n d₁ d₂ d₃ : ℕ}
    (M : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ)
    (B : Fin n → Matrix (Fin d₂) (Fin d₃) ℝ) :
    blockMat M * blockDiagMat B = blockMat (fun i j ↦ M i j * B j) := by
  rw [blockDiagMat_eq_blockMat, blockMat_mul]; congr 1; ext i j r s
  simp only [Matrix.sum_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

section BlockNorms

open scoped Matrix.Norms.Frobenius

theorem frobenius_norm_sq_blockMat {n d₁ d₂ : ℕ}
    (M : Fin n → Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    ‖blockMat M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]; simp_rw [← Finset.univ_product_univ, Finset.sum_product]
  calc
    ∑ i : Fin n, ∑ r : Fin d₁, ∑ j : Fin n, ∑ s : Fin d₂, (M i j r s) ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin d₁, ∑ s : Fin d₂, (M i j r s) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          (frobenius_norm_sq_eq_sum (M i j)).symm

theorem frobenius_norm_sq_blockDiagMat {n d₁ d₂ : ℕ}
    (B : Fin n → Matrix (Fin d₁) (Fin d₂) ℝ) :
    ‖blockDiagMat B‖ ^ 2 = ∑ i : Fin n, ‖B i‖ ^ 2 := by
  rw [blockDiagMat_eq_blockMat, frobenius_norm_sq_blockMat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

theorem frobenius_norm_blockDiagMat_const {n d₁ d₂ : ℕ} (B₀ : Matrix (Fin d₁) (Fin d₂) ℝ) :
    ‖blockDiagMat (fun _ : Fin n ↦ B₀)‖ = Real.sqrt n * ‖B₀‖ := by
  have hsq : ‖blockDiagMat (fun _ : Fin n ↦ B₀)‖ ^ 2 = (Real.sqrt n * ‖B₀‖) ^ 2 := by
    rw [frobenius_norm_sq_blockDiagMat, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnn : 0 ≤ Real.sqrt n * ‖B₀‖ := mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg B₀)
  exact le_antisymm (le_of_sq_le_sq hsq.le hnn) (le_of_sq_le_sq hsq.ge (norm_nonneg _))

end BlockNorms

private noncomputable def sliceColCLM {n d : ℕ} (j : Fin n) :
    (Fin n × Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.proj (j, r)
@[simp] private lemma sliceColCLM_apply {n d : ℕ} (j : Fin n) (v : Fin n × Fin d → ℝ)
    (r : Fin d) : sliceColCLM j v r = v (j, r) := rfl
@[simp] private lemma sliceColCLM_single {n d : ℕ} (j l : Fin n) (s : Fin d) :
    sliceColCLM j (Pi.single (l, s) (1 : ℝ)) = if j = l then Pi.single s 1 else 0 := by
  ext r; simp only [sliceColCLM_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hjl : j = l <;> simp [hjl, Pi.single_apply, eq_comm]

private noncomputable def insColCLM {n d : ℕ} (i : Fin n) :
    (Fin d → ℝ) →L[ℝ] (Fin n × Fin d → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ if p.1 = i then ContinuousLinearMap.proj p.2 else 0
@[simp] private lemma insColCLM_apply {n d : ℕ} (i : Fin n) (w : Fin d → ℝ) (p : Fin n × Fin d) :
    insColCLM i w p = if p.1 = i then w p.2 else 0 := by
  simp only [insColCLM, ContinuousLinearMap.pi_apply]; split_ifs <;> simp
@[simp] private lemma insColCLM_single {n d : ℕ} (i : Fin n) (r : Fin d) :
    insColCLM i (Pi.single r (1 : ℝ)) = Pi.single (i, r) 1 := by
  ext ⟨j, s⟩; simp only [insColCLM_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hji : j = i <;> simp [hji]

/-- Column-wise `HasFDerivAt` lift: if `F X = ofColVecs (fun j ↦ g (colVec X j))` and each
column `g` has derivative `transposeJacCLM (M j)` at `colVec X j`, then `vecMat ∘ F ∘ unvecMat`
has derivative `transposeJacCLM (blockDiagMat M)` at `vecMat X`. -/
theorem hasFDerivAt_vecMat_colWise {d n : ℕ}
    {F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ}
    {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : ∀ Y, F Y = ofColVecs (fun j ↦ g (colVec Y j)))
    {M : Fin n → Matrix (Fin d) (Fin d) ℝ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hg : ∀ j : Fin n, HasFDerivAt g (transposeJacCLM (M j)) (colVec X j)) :
    HasFDerivAt (fun v ↦ vecMat (F (unvecMat v)))
      (transposeJacCLM (blockDiagMat M)) (vecMat X) := by
  have hfun : (fun v ↦ vecMat (F (unvecMat v))) = fun v p ↦ g (sliceColCLM p.1 v) p.2 := by
    ext v ⟨j, r⟩; simp only [vecMat_apply, hF, ofColVecs_apply]; rfl
  rw [hfun]
  have hcoord : ∀ p : Fin n × Fin d,
      HasFDerivAt (fun v ↦ g (sliceColCLM p.1 v) p.2)
        ((ContinuousLinearMap.proj p.2).comp
          ((transposeJacCLM (M p.1)).comp (sliceColCLM p.1))) (vecMat X) := by
    intro ⟨j, r⟩
    have hcomp := (hg j).comp (vecMat X) (sliceColCLM j).hasFDerivAt
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r).hasFDerivAt).comp
      (vecMat X) hcomp
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  refine (clm_eq_transposeJacCLM _).trans (congrArg transposeJacCLM ?_)
  ext ⟨l, s⟩ ⟨j, r⟩
  simp only [Matrix.of_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, sliceColCLM_single, blockDiagMat_apply]
  by_cases hjl : j = l
  · subst hjl; simp
  · have hlj : l ≠ j := fun h ↦ hjl h.symm; simp [hjl, hlj]

theorem matrixTransposeJacobian_colWise {d n : ℕ}
    {F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d) (Fin n) ℝ}
    {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hF : ∀ Y, F Y = ofColVecs (fun j ↦ g (colVec Y j)))
    {M : Fin n → Matrix (Fin d) (Fin d) ℝ} {X : Matrix (Fin d) (Fin n) ℝ}
    (hg : ∀ j : Fin n, HasFDerivAt g (transposeJacCLM (M j)) (colVec X j)) :
    matrixTransposeJacobian F X = blockDiagMat M :=
  hasFDerivAt_transposeJacobianOf_eq (hasFDerivAt_vecMat_colWise hF hg)

theorem matrixTransposeJacobian_eq_blockMat {d n d' : ℕ}
    {F : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin d') (Fin n) ℝ}
    {X : Matrix (Fin d) (Fin n) ℝ}
    (hF : DifferentiableAt ℝ (fun v ↦ vecMat (F (unvecMat v))) (vecMat X)) :
    matrixTransposeJacobian F X =
      blockMat (fun l j ↦ transposeJacobian
        (fun x_l ↦ colVec (F (ofColVecs (Function.update (colVec X) l x_l))) j)
        (colVec X l)) := by
  ext ⟨l, r⟩ ⟨j, s⟩
  let ins : (Fin d → ℝ) → Fin n × Fin d → ℝ :=
    fun x_l ↦ vecMat X + insColCLM l (x_l - colVec X l)
  have hins_eq : ∀ x_l, unvecMat (ins x_l) = ofColVecs (Function.update (colVec X) l x_l) := by
    intro x_l; ext r' l'
    simp only [ins, unvecMat_apply, Pi.add_apply, vecMat_apply, insColCLM_apply, Pi.sub_apply,
      ofColVecs_apply, Function.update_apply, colVec_apply]
    by_cases h : l' = l <;> simp [h]
  have hins_at : ins (colVec X l) = vecMat X := by simp [ins]
  have hins_diff : HasFDerivAt ins (insColCLM l) (colVec X l) := by
    have h1 : HasFDerivAt (fun x_l ↦ x_l - colVec X l)
        (ContinuousLinearMap.id ℝ (Fin d → ℝ)) (colVec X l) :=
      (hasFDerivAt_id _).sub_const _
    have h2 := (insColCLM l).hasFDerivAt.comp (colVec X l) h1
    simpa [ins, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_const (vecMat X) (colVec X l)).add h2
  have hcol : (fun x_l ↦ colVec (F (ofColVecs (Function.update (colVec X) l x_l))) j) =
      (fun v ↦ sliceColCLM j (vecMat (F (unvecMat v)))) ∘ ins := by
    ext x_l s'; simp [← hins_eq]
  have hleft : HasFDerivAt (fun v ↦ sliceColCLM j (vecMat (F (unvecMat v))))
      ((sliceColCLM j).comp (fderiv ℝ (fun v ↦ vecMat (F (unvecMat v))) (vecMat X)))
      (ins (colVec X l)) := by
    rw [hins_at]
    exact (sliceColCLM j).hasFDerivAt.comp (vecMat X) hF.hasFDerivAt
  have hcomp := hleft.comp (colVec X l) hins_diff
  rw [← hcol] at hcomp
  rw [matrixTransposeJacobian_def, transposeJacobianOf_apply, blockMat_apply,
    transposeJacobian_apply, hcomp.fderiv]
  simp [insColCLM_single]

end JacobianAlgebra

/-! ### Softmax Jacobian -/

section SoftmaxJacobian

/-- Transpose-Jacobian matrix `diag(a) - a aᵀ` of `Finset.univ.softmax` at `s : Fin n → ℝ`, where
`a = Finset.univ.softmax s`. -/
noncomputable def softmaxJac {n : ℕ} (s : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let a := Finset.univ.softmax s
  Matrix.diagonal a - Matrix.of (fun i j ↦ a i * a j)

lemma softmaxJac_def {n : ℕ} (s : Fin n → ℝ) :
    softmaxJac s =
      let a := Finset.univ.softmax s
      Matrix.diagonal a - Matrix.of (fun i j ↦ a i * a j) := rfl

@[simp, grind =] lemma softmaxJac_apply {n : ℕ} (s : Fin n → ℝ) (i j : Fin n) :
    softmaxJac s i j =
      (if i = j then Finset.univ.softmax s i else 0) -
        Finset.univ.softmax s i * Finset.univ.softmax s j := by
  simp [softmaxJac_def, Matrix.diagonal_apply]

/-- Exact Fréchet derivative of `Finset.univ.softmax : (Fin n → ℝ) → (Fin n → ℝ)` at `s`. -/
theorem hasFDerivAt_softmax {n : ℕ} (s : Fin n → ℝ) :
    HasFDerivAt (fun t : Fin n → ℝ ↦ Finset.univ.softmax t)
      (transposeJacCLM (softmaxJac s)) s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hasFDerivAt_pi.mpr fun j ↦ Fin.elim0 j
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let Z : (Fin n → ℝ) → ℝ := fun t ↦ ∑ r : Fin n, Real.exp (t r)
    have hZ_pos : 0 < Z s := Finset.sum_exp_pos hne s
    have hexp : ∀ r : Fin n, HasFDerivAt (fun t : Fin n → ℝ ↦ Real.exp (t r))
        (Real.exp (s r) • ContinuousLinearMap.proj r) s := fun r ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt.exp
    have hZ : HasFDerivAt Z (∑ r : Fin n, Real.exp (s r) • ContinuousLinearMap.proj r) s :=
      HasFDerivAt.fun_sum (u := Finset.univ)
        (A := fun r (t : Fin n → ℝ) ↦ Real.exp (t r))
        (A' := fun r ↦ Real.exp (s r) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r)
        fun r _ ↦ hexp r
    have hcoord : ∀ j : Fin n,
        HasFDerivAt (fun t : Fin n → ℝ ↦ Finset.univ.softmax t j)
          ((Z s)⁻¹ • (Real.exp (s j) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) -
            (Real.exp (s j) / Z s ^ 2) •
              (∑ r : Fin n, Real.exp (s r) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r)) s := by
      intro j
      have hfun : (fun t : Fin n → ℝ ↦ Finset.univ.softmax t j) =
          fun t ↦ Real.exp (t j) / Z t := by
        ext t; exact Finset.softmax_apply Finset.univ t j
      rw [hfun]
      exact hasFDerivAt_div_real (hexp j) hZ hZ_pos.ne'
    refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
    refine (clm_eq_transposeJacCLM _).trans (congrArg transposeJacCLM ?_)
    ext i j
    simp only [Matrix.of_apply, ContinuousLinearMap.pi_apply, sub_apply, smul_apply,
      sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, softmaxJac_apply,
      Finset.softmax_apply]
    have hsum : ∑ r : Fin n, Real.exp (s r) * (if r = i then (1 : ℝ) else 0) =
        Real.exp (s i) := by simp
    rw [hsum]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; field_simp [hZ_pos.ne']; dsimp only [Z]; ring
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp only [hij, hji, ite_false, mul_zero, zero_sub]; field_simp [hZ_pos.ne']; ring

theorem differentiableAt_softmax {n : ℕ} (s : Fin n → ℝ) :
    DifferentiableAt ℝ (fun t : Fin n → ℝ ↦ Finset.univ.softmax t) s :=
  (hasFDerivAt_softmax s).differentiableAt
theorem differentiable_softmax (n : ℕ) :
    Differentiable ℝ (fun t : Fin n → ℝ ↦ Finset.univ.softmax t) :=
  fun s ↦ differentiableAt_softmax s
/-- Exact softmax transpose-Jacobian `∇_s softmax(s) = diag(a) - a aᵀ`. -/
theorem transposeJacobian_softmax {n : ℕ} (s : Fin n → ℝ) :
    transposeJacobian (fun t : Fin n → ℝ ↦ Finset.univ.softmax t) s = softmaxJac s :=
  hasFDerivAt_transposeJacobian_eq (hasFDerivAt_softmax s)

end SoftmaxJacobian

/-! ### Repaired LayerNorm Jacobian (`prop:grad_LN`, Appendix C) -/

section LayerNormJacobian

/-- Exact transpose-Jacobian matrix of `NeuralNetwork.layerNorm eps γ β` at `x`:
`(1/σ) diag(γ) - (1/(d σ)) 1 γᵀ - (1/(d σ³)) (x - μ)(γ ⊙ (x - μ))ᵀ`, where `μ = coordMean x`
and `σ = √(coordVar x + eps)`. -/
noncomputable def layerNormJac {d : ℕ} (eps : ℝ) (γ x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let μ := NeuralNetwork.coordMean x
  let σ := Real.sqrt (NeuralNetwork.coordVar x + eps)
  (1 / σ) • Matrix.diagonal γ -
    (1 / ((d : ℝ) * σ)) • Matrix.of (fun _ j ↦ γ j) -
    (1 / ((d : ℝ) * σ ^ 3)) • Matrix.of (fun i j ↦ (x i - μ) * (γ j * (x j - μ)))

lemma layerNormJac_def {d : ℕ} (eps : ℝ) (γ x : Fin d → ℝ) :
    layerNormJac eps γ x =
      let μ := NeuralNetwork.coordMean x
      let σ := Real.sqrt (NeuralNetwork.coordVar x + eps)
      (1 / σ) • Matrix.diagonal γ -
        (1 / ((d : ℝ) * σ)) • Matrix.of (fun _ j ↦ γ j) -
        (1 / ((d : ℝ) * σ ^ 3)) • Matrix.of (fun i j ↦ (x i - μ) * (γ j * (x j - μ))) := rfl

@[simp, grind =] lemma layerNormJac_apply {d : ℕ} (eps : ℝ) (γ x : Fin d → ℝ) (i j : Fin d) :
    layerNormJac eps γ x i j =
      (1 / Real.sqrt (NeuralNetwork.coordVar x + eps)) * (if i = j then γ i else 0) -
        (1 / ((d : ℝ) * Real.sqrt (NeuralNetwork.coordVar x + eps))) * γ j -
        (1 / ((d : ℝ) * Real.sqrt (NeuralNetwork.coordVar x + eps) ^ 3)) *
          ((x i - NeuralNetwork.coordMean x) *
            (γ j * (x j - NeuralNetwork.coordMean x))) := by
  simp [layerNormJac_def, Matrix.diagonal_apply]

/-- Exact Fréchet derivative of `NeuralNetwork.layerNorm eps γ β` at any `x` with `0 < d` and
`0 < coordVar x + eps`. -/
theorem hasFDerivAt_layerNorm {d : ℕ} (hd : 0 < d) {eps : ℝ} (γ β x : Fin d → ℝ)
    (hpos : 0 < NeuralNetwork.coordVar x + eps) :
    HasFDerivAt (NeuralNetwork.layerNorm eps γ β) (transposeJacCLM (layerNormJac eps γ x)) x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let σ := Real.sqrt (NeuralNetwork.coordVar x + eps)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
  let dμ' : (Fin d → ℝ) →L[ℝ] ℝ := (d : ℝ)⁻¹ • ∑ r : Fin d, ContinuousLinearMap.proj r
  have hμ : HasFDerivAt (NeuralNetwork.coordMean (d := d)) dμ' x := by
    have hfun : NeuralNetwork.coordMean (d := d) = fun t ↦ (d : ℝ)⁻¹ * ∑ r : Fin d, t r := by
      ext t; rw [NeuralNetwork.coordMean_def, div_eq_inv_mul]
    rw [hfun]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun r (t : Fin d → ℝ) ↦ t r)
      (A' := fun r ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r)
      fun r _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) r).hasFDerivAt
    exact hsum.const_mul (d : ℝ)⁻¹
  have hdev : ∀ k : Fin d, HasFDerivAt (fun t : Fin d → ℝ ↦ t k - NeuralNetwork.coordMean t)
      (ContinuousLinearMap.proj k - dμ') x := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).hasFDerivAt.sub hμ
  have hsq : ∀ k : Fin d, HasFDerivAt (fun t : Fin d → ℝ ↦ (t k - NeuralNetwork.coordMean t) ^ 2)
      ((2 * (x k - NeuralNetwork.coordMean x)) • (ContinuousLinearMap.proj k - dμ')) x := by
    intro k; simpa [pow_one, mul_smul] using (hdev k).pow 2
  have hvar : HasFDerivAt (fun t : Fin d → ℝ ↦ NeuralNetwork.coordVar t + eps)
      ((d : ℝ)⁻¹ • ∑ k : Fin d,
        (2 * (x k - NeuralNetwork.coordMean x)) • (ContinuousLinearMap.proj k - dμ')) x := by
    have hsum_fun : (fun t : Fin d → ℝ ↦ NeuralNetwork.coordVar t + eps) =
        fun t ↦ (d : ℝ)⁻¹ * (∑ k : Fin d, (t k - NeuralNetwork.coordMean t) ^ 2) + eps := by
      ext t; rw [NeuralNetwork.coordVar_def, div_eq_inv_mul]
    rw [hsum_fun]
    exact ((HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun k (y : Fin d → ℝ) ↦ (y k - NeuralNetwork.coordMean y) ^ 2)
      (A' := fun k ↦ (2 * (x k - NeuralNetwork.coordMean x)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k - dμ'))
      fun k _ ↦ hsq k).const_mul (d : ℝ)⁻¹).add_const eps
  have hsqrt : HasFDerivAt (fun t : Fin d → ℝ ↦ Real.sqrt (NeuralNetwork.coordVar t + eps))
      ((1 / (2 * σ)) • ((d : ℝ)⁻¹ • ∑ k : Fin d,
        (2 * (x k - NeuralNetwork.coordMean x)) • (ContinuousLinearMap.proj k - dμ'))) x :=
    hvar.sqrt hpos.ne'
  have hcoord : ∀ j : Fin d,
      HasFDerivAt (NeuralNetwork.layerNorm eps γ β · j)
        (γ j • (σ⁻¹ • (ContinuousLinearMap.proj j - dμ') -
          ((x j - NeuralNetwork.coordMean x) / σ ^ 2) • ((1 / (2 * σ)) • ((d : ℝ)⁻¹ •
            ∑ k : Fin d, (2 * (x k - NeuralNetwork.coordMean x)) •
              (ContinuousLinearMap.proj k - dμ'))))) x := by
    intro j
    have hfun : (fun t ↦ NeuralNetwork.layerNorm eps γ β t j) = fun t ↦
        γ j * ((t j - NeuralNetwork.coordMean t) / Real.sqrt (NeuralNetwork.coordVar t + eps)) +
          β j := rfl
    rw [hfun]
    exact ((hasFDerivAt_div_real (hdev j) hsqrt hσ_pos.ne').const_mul (γ j)).add_const (β j)
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  refine (clm_eq_transposeJacCLM _).trans (congrArg transposeJacCLM ?_)
  ext i j
  simp only [Matrix.of_apply, ContinuousLinearMap.pi_apply, smul_apply, sub_apply, sum_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, dμ', layerNormJac_apply]
  have hsum_one : ∑ r : Fin d, (if r = i then (1 : ℝ) else 0) = 1 := by simp
  have hsum_zero := sum_sub_coordMean_eq_zero hd x
  have hsum_dev :
      ∑ k : Fin d, (2 * (x k - NeuralNetwork.coordMean x)) *
        ((if k = i then (1 : ℝ) else 0) - (d : ℝ)⁻¹ * 1) =
        2 * (x i - NeuralNetwork.coordMean x) := by
    have hrew : ∑ k : Fin d, (2 * (x k - NeuralNetwork.coordMean x)) *
          ((if k = i then (1 : ℝ) else 0) - (d : ℝ)⁻¹ * 1) =
        (∑ k : Fin d, if k = i then 2 * (x k - NeuralNetwork.coordMean x) else 0) -
          (2 * (d : ℝ)⁻¹) * ∑ k : Fin d, (x k - NeuralNetwork.coordMean x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = i <;> simp [hk] <;> ring
    have h1 : (∑ k : Fin d, if k = i then 2 * (x k - NeuralNetwork.coordMean x) else 0) =
        2 * (x i - NeuralNetwork.coordMean x) := by simp
    rw [hrew, h1, hsum_zero, mul_zero, sub_zero]
  rw [hsum_one, hsum_dev]
  change γ j * (σ⁻¹ * ((if j = i then 1 else 0) - (d : ℝ)⁻¹ * 1) -
      (x j - NeuralNetwork.coordMean x) / σ ^ 2 *
        (1 / (2 * σ) * ((d : ℝ)⁻¹ * (2 * (x i - NeuralNetwork.coordMean x))))) =
    1 / σ * (if i = j then γ i else 0) - 1 / (↑d * σ) * γ j -
      1 / (↑d * σ ^ 3) *
        ((x i - NeuralNetwork.coordMean x) * (γ j * (x j - NeuralNetwork.coordMean x)))
  by_cases hij : i = j
  · subst hij; simp only [ite_true]; field_simp [hd0, hσ_pos.ne']
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, hji, ite_false]; field_simp [hd0, hσ_pos.ne']; ring

theorem differentiableAt_layerNorm {d : ℕ} (hd : 0 < d) {eps : ℝ} (γ β x : Fin d → ℝ)
    (hpos : 0 < NeuralNetwork.coordVar x + eps) :
    DifferentiableAt ℝ (NeuralNetwork.layerNorm eps γ β) x :=
  (hasFDerivAt_layerNorm hd γ β x hpos).differentiableAt

theorem differentiable_layerNorm {d : ℕ} (hd : 0 < d) {eps : ℝ} (heps : 0 < eps)
    (γ β : Fin d → ℝ) : Differentiable ℝ (NeuralNetwork.layerNorm eps γ β) :=
  fun x ↦ differentiableAt_layerNorm hd γ β x (NeuralNetwork.coordVar_add_pos x heps)

/-- Exact LayerNorm transpose-Jacobian under `0 < d` and `0 < coordVar x + eps`. -/
theorem transposeJacobian_layerNorm {d : ℕ} (hd : 0 < d) {eps : ℝ} (γ β x : Fin d → ℝ)
    (hpos : 0 < NeuralNetwork.coordVar x + eps) :
    transposeJacobian (NeuralNetwork.layerNorm eps γ β) x = layerNormJac eps γ x :=
  hasFDerivAt_transposeJacobian_eq (hasFDerivAt_layerNorm hd γ β x hpos)

/-- Regularized LayerNorm transpose-Jacobian (`0 < d`, `0 < eps`). -/
theorem transposeJacobian_layerNorm_reg {d : ℕ} (hd : 0 < d) {eps : ℝ} (heps : 0 < eps)
    (γ β x : Fin d → ℝ) :
    transposeJacobian (NeuralNetwork.layerNorm eps γ β) x = layerNormJac eps γ x :=
  transposeJacobian_layerNorm hd γ β x (NeuralNetwork.coordVar_add_pos x heps)

/-- Unregularized LayerNorm transpose-Jacobian (`eps = 0`, `0 < d`, `0 < coordVar x`). -/
theorem transposeJacobian_layerNorm_zero {d : ℕ} (hd : 0 < d) (γ β x : Fin d → ℝ)
    (hvar : 0 < NeuralNetwork.coordVar x) :
    transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x = layerNormJac 0 γ x :=
  transposeJacobian_layerNorm hd γ β x (by simpa using hvar)

/-- Positive scaling law for unregularized LayerNorm Jacobian: for `0 < c`,
`∇ LN(c • x; γ, β) = c⁻¹ • ∇ LN(x; γ, β)`. -/
theorem transposeJacobian_layerNorm_zero_smul {d : ℕ} {c : ℝ} (hc : 0 < c)
    (γ β x : Fin d → ℝ) :
    transposeJacobian (NeuralNetwork.layerNorm 0 γ β) (c • x) =
      c⁻¹ • transposeJacobian (NeuralNetwork.layerNorm 0 γ β) x := by
  have hfun : (fun y : Fin d → ℝ ↦ NeuralNetwork.layerNorm 0 γ β (c • y)) =
      NeuralNetwork.layerNorm 0 γ β := by
    ext y; exact congrFun (layerNorm_zero_smul hc γ β y) _
  have hf : fderiv ℝ (NeuralNetwork.layerNorm 0 γ β) x =
      c • fderiv ℝ (NeuralNetwork.layerNorm 0 γ β) (c • x) := by
    have hcomp := fderiv_comp_smul (𝕜 := ℝ) (f := NeuralNetwork.layerNorm 0 γ β) (x := x) c
    rw [hfun] at hcomp
    exact hcomp
  ext i j
  rw [transposeJacobian_apply, Matrix.smul_apply, transposeJacobian_apply, smul_eq_mul, hf]
  simp only [smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [inv_mul_cancel_left₀ hc.ne']

theorem layerNormJac_zero_smul {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 < c)
    (γ x : Fin d → ℝ) (hvar : 0 < NeuralNetwork.coordVar x) :
    layerNormJac 0 γ (c • x) = c⁻¹ • layerNormJac 0 γ x := by
  have hvar_c : 0 < NeuralNetwork.coordVar (c • x) := by
    have hmean : NeuralNetwork.coordMean (c • x) = c * NeuralNetwork.coordMean x := by
      rw [NeuralNetwork.coordMean_def, NeuralNetwork.coordMean_def, div_eq_inv_mul, div_eq_inv_mul]
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    have hcov : NeuralNetwork.coordVar (c • x) = c ^ 2 * NeuralNetwork.coordVar x := by
      rw [NeuralNetwork.coordVar_def, NeuralNetwork.coordVar_def, hmean]
      have hsum : ∑ i : Fin d, ((c • x) i - c * NeuralNetwork.coordMean x) ^ 2 =
          c ^ 2 * ∑ i : Fin d, (x i - NeuralNetwork.coordMean x) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsum, mul_div_assoc]
    rw [hcov]
    exact mul_pos (sq_pos_of_pos hc) hvar
  rw [← transposeJacobian_layerNorm_zero hd γ 0 (c • x) hvar_c,
    ← transposeJacobian_layerNorm_zero hd γ 0 x hvar]
  exact transposeJacobian_layerNorm_zero_smul hc γ 0 x

theorem hasFDerivAt_vecMat_layerNormMat {d n : ℕ} (hd : 0 < d) {eps : ℝ}
    (ln : NeuralNetwork.LayerNormAffine d) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    HasFDerivAt (fun v ↦ vecMat (layerNormAffineMat eps ln (unvecMat v)))
      (transposeJacCLM (blockDiagMat fun j ↦ layerNormJac eps ln.gain (colVec X j)))
      (vecMat X) :=
  hasFDerivAt_vecMat_colWise (fun Y ↦ by ext r j; rfl)
    (fun j ↦ hasFDerivAt_layerNorm hd ln.gain ln.bias (colVec X j) (hpos j))

theorem differentiableAt_vecMat_layerNormMat {d n : ℕ} (hd : 0 < d) {eps : ℝ}
    (ln : NeuralNetwork.LayerNormAffine d) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    DifferentiableAt ℝ (fun v ↦ vecMat (layerNormAffineMat eps ln (unvecMat v))) (vecMat X) :=
  (hasFDerivAt_vecMat_layerNormMat hd ln X hpos).differentiableAt

theorem matrixTransposeJacobian_layerNormMat {d n : ℕ} (hd : 0 < d) {eps : ℝ}
    (ln : NeuralNetwork.LayerNormAffine d) (X : Matrix (Fin d) (Fin n) ℝ)
    (hpos : ∀ j : Fin n, 0 < NeuralNetwork.coordVar (colVec X j) + eps) :
    matrixTransposeJacobian (layerNormAffineMat eps ln) X =
      blockDiagMat (fun j ↦ layerNormJac eps ln.gain (colVec X j)) :=
  hasFDerivAt_transposeJacobianOf_eq (hasFDerivAt_vecMat_layerNormMat hd ln X hpos)

end LayerNormJacobian

/-! ### Self-Attention Jacobian (`prop:grad_attn`, Appendix D) -/

section AttentionJacobian

/-- Replace the `i`-th token column of `X : Matrix (Fin d) (Fin n) ℝ` by `x_i : Fin d → ℝ`. -/
def attnColUpdate {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) (x_i : Fin d → ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  ofColVecs (Function.update (colVec X) i x_i)

@[simp] lemma attnColUpdate_self {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    attnColUpdate X i (colVec X i) = X := by
  ext r j
  simp [attnColUpdate]

/-- Single-head transpose-Jacobian `∇_{x_i} [f_attn^h(X)]_j` matching `(eq:grad_attn)`. -/
noncomputable def attnHeadColJac {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  let a : Fin n → ℝ := fun l ↦ attnWeightsMat head X l j
  let ind : ℝ := if i = j then 1 else 0
  let scoreJac : Matrix (Fin d) (Fin n) ℝ :=
    (1 / Real.sqrt k) • (ind • (head.Qᵀ * head.K * X) +
      Matrix.of fun r l ↦ ((head.Kᵀ * head.Q) *ᵥ colVec X j) r * (if l = i then 1 else 0))
  (a i • (1 : Matrix (Fin d) (Fin d) ℝ) +
    scoreJac * (Matrix.diagonal a - Matrix.of fun l₁ l₂ ↦ a l₁ * a l₂) * Xᵀ) *
      (head.W * head.V)ᵀ

/-- Multi-head transpose-Jacobian `∇_{x_i} [f_attn(X)]_j = ∑_h attnHeadColJac (mha.heads h)`. -/
noncomputable def attnColJac {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ h : Fin H, attnHeadColJac (mha.heads h) X i j

lemma attnColJac_def {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnColJac mha X i j = ∑ h : Fin H, attnHeadColJac (mha.heads h) X i j := rfl

/-- Rescale output projection `W ↦ c • W` in `AttnHead`. -/
def AttnHead.scaleW {d k : ℕ} (c : ℝ) (head : AttnHead d k) : AttnHead d k :=
  { head with W := c • head.W }
@[simp] lemma AttnHead.scaleW_Q {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleW c).Q = h.Q := rfl
@[simp] lemma AttnHead.scaleW_K {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleW c).K = h.K := rfl
@[simp] lemma AttnHead.scaleW_V {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleW c).V = h.V := rfl
@[simp] lemma AttnHead.scaleW_W {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleW c).W = c • h.W := rfl
/-- Rescale value projection `V ↦ c • V` in `AttnHead`. -/
def AttnHead.scaleV {d k : ℕ} (c : ℝ) (head : AttnHead d k) : AttnHead d k :=
  { head with V := c • head.V }
@[simp] lemma AttnHead.scaleV_Q {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleV c).Q = h.Q := rfl
@[simp] lemma AttnHead.scaleV_K {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleV c).K = h.K := rfl
@[simp] lemma AttnHead.scaleV_V {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleV c).V = c • h.V := rfl
@[simp] lemma AttnHead.scaleV_W {d k : ℕ} (c : ℝ) (h : AttnHead d k) :
    (h.scaleV c).W = h.W := rfl
/-- Rescale output projections `W^h ↦ c • W^h` across all heads. -/
def MultiHeadAttn.scaleW {d k H : ℕ} (c : ℝ) (mha : MultiHeadAttn d k H) :
    MultiHeadAttn d k H := ⟨fun h ↦ (mha.heads h).scaleW c⟩
@[simp] lemma MultiHeadAttn.scaleW_heads {d k H : ℕ} (c : ℝ)
    (m : MultiHeadAttn d k H) (h : Fin H) :
    (m.scaleW c).heads h = (m.heads h).scaleW c := rfl
/-- Rescale value projections `V^h ↦ c • V^h` across all heads. -/
def MultiHeadAttn.scaleV {d k H : ℕ} (c : ℝ) (mha : MultiHeadAttn d k H) :
    MultiHeadAttn d k H := ⟨fun h ↦ (mha.heads h).scaleV c⟩
@[simp] lemma MultiHeadAttn.scaleV_heads {d k H : ℕ} (c : ℝ)
    (m : MultiHeadAttn d k H) (h : Fin H) :
    (m.scaleV c).heads h = (m.heads h).scaleV c := rfl
/-- Rescale `W^h ↦ c₁ • W^h` and `V^h ↦ c₂ • V^h` across all heads. -/
def MultiHeadAttn.scaleWV {d k H : ℕ} (c₁ c₂ : ℝ) (mha : MultiHeadAttn d k H) :
    MultiHeadAttn d k H := ⟨fun h ↦ ((mha.heads h).scaleW c₁).scaleV c₂⟩
@[simp] lemma MultiHeadAttn.scaleWV_heads {d k H : ℕ} (c₁ c₂ : ℝ)
    (m : MultiHeadAttn d k H) (h : Fin H) :
    (m.scaleWV c₁ c₂).heads h = ((m.heads h).scaleW c₁).scaleV c₂ := rfl

@[simp] lemma attnScoreMat_scaleW {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : attnScoreMat (head.scaleW c) X = attnScoreMat head X := rfl
@[simp] lemma attnScoreMat_scaleV {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : attnScoreMat (head.scaleV c) X = attnScoreMat head X := rfl
@[simp] lemma attnWeightsMat_scaleW {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : attnWeightsMat (head.scaleW c) X = attnWeightsMat head X := rfl
@[simp] lemma attnWeightsMat_scaleV {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : attnWeightsMat (head.scaleV c) X = attnWeightsMat head X := rfl
@[simp] theorem selfAttnHead_scaleW {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : selfAttnHead (head.scaleW c) X = c • selfAttnHead head X := by
  rw [selfAttnHead_def, selfAttnHead_def, attnWeightsMat_scaleW]; simp [Matrix.smul_mul]
@[simp] theorem selfAttnHead_scaleV {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) : selfAttnHead (head.scaleV c) X = c • selfAttnHead head X := by
  rw [selfAttnHead_def, selfAttnHead_def, attnWeightsMat_scaleV]
  simp [Matrix.mul_smul, Matrix.smul_mul]
@[simp] theorem selfAttnMat_scaleW {d k H n : ℕ} (c : ℝ) (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) : selfAttnMat (mha.scaleW c) X = c • selfAttnMat mha X := by
  simp [selfAttnMat_def, MultiHeadAttn.scaleW, Finset.smul_sum]
@[simp] theorem selfAttnMat_scaleV {d k H n : ℕ} (c : ℝ) (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) : selfAttnMat (mha.scaleV c) X = c • selfAttnMat mha X := by
  simp [selfAttnMat_def, MultiHeadAttn.scaleV, Finset.smul_sum]
@[simp] theorem selfAttnMat_scaleWV {d k H n : ℕ} (c₁ c₂ : ℝ) (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    selfAttnMat (mha.scaleWV c₁ c₂) X = (c₁ * c₂) • selfAttnMat mha X := by
  simp only [selfAttnMat_def, MultiHeadAttn.scaleWV, selfAttnHead_scaleV,
    selfAttnHead_scaleW, smul_smul, mul_comm c₁ c₂, Finset.smul_sum]

theorem attnHeadColJac_smul_W {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnHeadColJac (head.scaleW c) X i j = c • attnHeadColJac head X i j := by
  rw [attnHeadColJac, attnHeadColJac]
  simp [AttnHead.scaleW, Matrix.smul_mul, Matrix.transpose_smul]
theorem attnHeadColJac_smul_V {d k n : ℕ} (c : ℝ) (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnHeadColJac (head.scaleV c) X i j = c • attnHeadColJac head X i j := by
  rw [attnHeadColJac, attnHeadColJac]
  simp [AttnHead.scaleV, Matrix.mul_smul, Matrix.transpose_smul]
theorem attnHeadColJac_add_W {d k n : ℕ} (Q K : Matrix (Fin k) (Fin d) ℝ)
    (V : Matrix (Fin k) (Fin d) ℝ) (W₁ W₂ : Matrix (Fin d) (Fin k) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnHeadColJac ⟨Q, K, V, W₁ + W₂⟩ X i j =
      attnHeadColJac ⟨Q, K, V, W₁⟩ X i j + attnHeadColJac ⟨Q, K, V, W₂⟩ X i j := by
  simp [attnHeadColJac, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
theorem attnHeadColJac_add_V {d k n : ℕ} (Q K : Matrix (Fin k) (Fin d) ℝ)
    (V₁ V₂ : Matrix (Fin k) (Fin d) ℝ) (W : Matrix (Fin d) (Fin k) ℝ)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnHeadColJac ⟨Q, K, V₁ + V₂, W⟩ X i j =
      attnHeadColJac ⟨Q, K, V₁, W⟩ X i j + attnHeadColJac ⟨Q, K, V₂, W⟩ X i j := by
  simp [attnHeadColJac, Matrix.mul_add, Matrix.transpose_add]
theorem attnColJac_smul_W {d k H n : ℕ} (c : ℝ) (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnColJac (mha.scaleW c) X i j = c • attnColJac mha X i j := by
  simp [attnColJac_def, MultiHeadAttn.scaleW, attnHeadColJac_smul_W, Finset.smul_sum]
theorem attnColJac_smul_V {d k H n : ℕ} (c : ℝ) (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnColJac (mha.scaleV c) X i j = c • attnColJac mha X i j := by
  simp [attnColJac_def, MultiHeadAttn.scaleV, attnHeadColJac_smul_V, Finset.smul_sum]
theorem attnColJac_smul_WV {d k H n : ℕ} (c₁ c₂ : ℝ) (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    attnColJac (mha.scaleWV c₁ c₂) X i j = (c₁ * c₂) • attnColJac mha X i j := by
  simp only [attnColJac_def, MultiHeadAttn.scaleWV, attnHeadColJac_smul_V,
    attnHeadColJac_smul_W, smul_smul, mul_comm c₁ c₂, Finset.smul_sum]

private noncomputable def linMapVecCLM {d k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun c ↦ ∑ r : Fin d, A c r • ContinuousLinearMap.proj r
@[simp] private lemma linMapVecCLM_apply {d k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (v : Fin d → ℝ) (c : Fin k) : linMapVecCLM A v c = (A *ᵥ v) c := by
  simp [linMapVecCLM, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_vecMat_selfAttnHead {d k n : ℕ} (head : AttnHead d k)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    HasFDerivAt (fun v ↦ vecMat (selfAttnHead head (unvecMat v)))
      (transposeJacCLM (blockMat fun l j ↦ attnHeadColJac head X l j)) (vecMat X) := by
  let kCol (l : Fin n) : (Fin n × Fin d → ℝ) →L[ℝ] (Fin k → ℝ) :=
    (linMapVecCLM head.K).comp (sliceColCLM l)
  let qCol (j : Fin n) : (Fin n × Fin d → ℝ) →L[ℝ] (Fin k → ℝ) :=
    (linMapVecCLM head.Q).comp (sliceColCLM j)
  let wvCol (l : Fin n) : (Fin n × Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    (linMapVecCLM (head.W * head.V)).comp (sliceColCLM l)
  have hscore : ∀ l j : Fin n,
      ∃ Ds : (Fin n × Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun v ↦ attnScoreMat head (unvecMat v) l j) Ds (vecMat X) ∧
          ∀ δ, Ds δ = (1 / Real.sqrt k) * ∑ c : Fin k,
            (kCol l δ c * qCol j (vecMat X) c + kCol l (vecMat X) c * qCol j δ c) := by
    intro l j
    have hterm : ∀ c : Fin k,
        HasFDerivAt (fun v ↦ kCol l v c * qCol j v c)
          (kCol l (vecMat X) c •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) c).comp (qCol j)) +
            qCol j (vecMat X) c •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) c).comp (kCol l)))
          (vecMat X) := fun c ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) c).comp
        (kCol l)).hasFDerivAt.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) c).comp
          (qCol j)).hasFDerivAt
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun c v ↦ kCol l v c * qCol j v c)
      (A' := fun c ↦ kCol l (vecMat X) c •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) c).comp (qCol j)) +
        qCol j (vecMat X) c •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) c).comp (kCol l)))
      fun c _ ↦ hterm c).const_mul (1 / Real.sqrt k)
    have hfun : (fun v ↦ (1 / Real.sqrt k) * ∑ c : Fin k, kCol l v c * qCol j v c) =
        fun v ↦ attnScoreMat head (unvecMat v) l j := by
      ext v
      simp only [attnScoreMat_apply, Matrix.mul_apply, Matrix.transpose_apply,
        ContinuousLinearMap.comp_apply, linMapVecCLM_apply, sliceColCLM_apply, Matrix.mulVec,
        dotProduct, unvecMat_apply, kCol, qCol, one_div, inv_mul_eq_div]
    rw [hfun] at hsum
    refine ⟨_, hsum, fun δ ↦ ?_⟩
    simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring
  choose Dscore hDscore hDscore_eq using hscore
  have hweights : ∀ j : Fin n,
      HasFDerivAt (fun v l ↦ attnWeightsMat head (unvecMat v) l j)
        ((transposeJacCLM (softmaxJac (fun l ↦ attnScoreMat head X l j))).comp
          (ContinuousLinearMap.pi fun l ↦ Dscore l j)) (vecMat X) := by
    intro j
    have hsoft := (hasFDerivAt_softmax (fun l ↦ attnScoreMat head X l j)).comp
      (vecMat X) (hasFDerivAt_pi.mpr fun l ↦ hDscore l j)
    have hfun : ((fun t : Fin n → ℝ ↦ Finset.univ.softmax t) ∘
        fun v l ↦ attnScoreMat head (unvecMat v) l j) =
        fun v l ↦ attnWeightsMat head (unvecMat v) l j := by
      ext v l; exact (attnWeightsMat_apply head (unvecMat v) l j).symm
    rw [hfun] at hsoft; exact hsoft
  have hcol_out : ∀ j : Fin n, ∀ s : Fin d,
      ∃ Do : (Fin n × Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun v ↦ vecMat (selfAttnHead head (unvecMat v)) (j, s)) Do (vecMat X) ∧
          ∀ δ, Do δ = ∑ l : Fin n,
            (attnWeightsMat head X l j * wvCol l δ s +
              (transposeJacCLM (softmaxJac (fun l' ↦ attnScoreMat head X l' j))
                (fun l' ↦ Dscore l' j δ) l) * wvCol l (vecMat X) s) := by
    intro j s
    have hprod : ∀ l : Fin n,
        HasFDerivAt (fun v ↦ wvCol l v s * attnWeightsMat head (unvecMat v) l j)
          (wvCol l (vecMat X) s •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l).comp
                ((transposeJacCLM (softmaxJac (fun l' ↦ attnScoreMat head X l' j))).comp
                  (ContinuousLinearMap.pi fun l' ↦ Dscore l' j))) +
            attnWeightsMat head X l j •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) s).comp
                (wvCol l))) (vecMat X) := by
      intro l
      have hwv := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) s).comp
        (wvCol l)).hasFDerivAt (x := vecMat X)
      have hwt := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l).hasFDerivAt.comp
        (vecMat X) (hweights j)
      exact (hwv.fun_mul hwt).congr_fderiv (by ext δ; simp)
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun l v ↦ wvCol l v s * attnWeightsMat head (unvecMat v) l j)
      (A' := fun l ↦ wvCol l (vecMat X) s •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l).comp
            ((transposeJacCLM (softmaxJac (fun l' ↦ attnScoreMat head X l' j))).comp
              (ContinuousLinearMap.pi fun l' ↦ Dscore l' j))) +
        attnWeightsMat head X l j •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) s).comp (wvCol l)))
      fun l _ ↦ hprod l
    have hfun : (fun v ↦ ∑ l : Fin n, wvCol l v s * attnWeightsMat head (unvecMat v) l j) =
        fun v ↦ vecMat (selfAttnHead head (unvecMat v)) (j, s) := by
      ext v
      simp only [vecMat_apply, selfAttnHead_def, Matrix.mul_apply, ContinuousLinearMap.comp_apply,
        linMapVecCLM_apply, sliceColCLM_apply, Matrix.mulVec, dotProduct, unvecMat_apply, wvCol]
    rw [hfun] at hsum
    refine ⟨_, hsum, fun δ ↦ ?_⟩
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change wvCol l (vecMat X) s *
        (transposeJacCLM (softmaxJac fun l' ↦ attnScoreMat head X l' j)
          (fun l' ↦ Dscore l' j δ) l) +
        attnWeightsMat head X l j * wvCol l δ s = _
    ring
  choose Do hDo hDo_eq using hcol_out
  refine (hasFDerivAt_pi.mpr fun p : Fin n × Fin d ↦ hDo p.1 p.2).congr_fderiv ?_
  refine (clm_eq_transposeJacCLM _).trans (congrArg transposeJacCLM ?_)
  ext ⟨l₀, r⟩ ⟨j, s⟩
  rw [Matrix.of_apply, ContinuousLinearMap.pi_apply, hDo_eq j s, blockMat_apply]
  have hDscore_basis : ∀ l' : Fin n, Dscore l' j (Pi.single (l₀, r) 1) =
      (1 / Real.sqrt k) * ((if l₀ = j then (head.Qᵀ * head.K * X) r l' else 0) +
        ((head.Kᵀ * head.Q) *ᵥ colVec X j) r * (if l' = l₀ then 1 else 0)) := by
    intro l'; rw [hDscore_eq l' j]; congr 1
    have h1 : ∑ c : Fin k, kCol l' (Pi.single (l₀, r) 1) c * qCol j (vecMat X) c =
        ((head.Kᵀ * head.Q) *ᵥ colVec X j) r * (if l' = l₀ then 1 else 0) := by
      simp only [kCol, qCol, ContinuousLinearMap.comp_apply, sliceColCLM_single,
        linMapVecCLM_apply]
      by_cases hl' : l' = l₀
      · subst hl'
        simp only [ite_true, mul_one, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply, Pi.single_apply, colVec_apply]
        have hk : ∀ c : Fin k, (∑ t : Fin d, head.K c t * if t = r then (1 : ℝ) else 0) =
            head.K c r := fun c ↦ by simp
        simp_rw [hk]
        calc
          ∑ c : Fin k, head.K c r * ∑ x : Fin d, head.Q c x * (sliceColCLM j) (vecMat X) x
            = ∑ c : Fin k, ∑ x : Fin d, head.K c r * head.Q c x * X x j := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun x _ ↦ by rw [sliceColCLM_apply, vecMat_apply]; ring
          _ = ∑ x : Fin d, (∑ c : Fin k, head.K c r * head.Q c x) * X x j := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
      · simp [hl']
    have h2 : ∑ c : Fin k, kCol l' (vecMat X) c * qCol j (Pi.single (l₀, r) 1) c =
        if l₀ = j then (head.Qᵀ * head.K * X) r l' else 0 := by
      simp only [kCol, qCol, ContinuousLinearMap.comp_apply, sliceColCLM_single,
        linMapVecCLM_apply]
      by_cases hj : j = l₀
      · subst hj
        simp only [ite_true, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Pi.single_apply]
        have hq : ∀ c : Fin k, (∑ t : Fin d, head.Q c t * if t = r then (1 : ℝ) else 0) =
            head.Q c r := fun c ↦ by simp
        simp_rw [hq]
        calc
          ∑ c : Fin k, (∑ t : Fin d, head.K c t * sliceColCLM l' (vecMat X) t) * head.Q c r
            = ∑ c : Fin k, ∑ t : Fin d, head.Q c r * head.K c t * X t l' := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun t _ ↦ by rw [sliceColCLM_apply, vecMat_apply]; ring
          _ = ∑ t : Fin d, (∑ c : Fin k, head.Q c r * head.K c t) * X t l' := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul _ _ _).symm
      · have hlj : l₀ ≠ j := fun h ↦ hj h.symm; simp [hj, hlj]
    rw [Finset.sum_add_distrib, h1, h2, add_comm]
  have hwv_basis : ∀ l : Fin n, wvCol l (Pi.single (l₀, r) 1) s =
      if l = l₀ then (head.W * head.V) s r else 0 := by
    intro l; simp only [wvCol, ContinuousLinearMap.comp_apply, sliceColCLM_single,
      linMapVecCLM_apply]
    by_cases hl : l = l₀
    · subst hl; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · simp [hl]
  have hwv_X : ∀ l : Fin n, wvCol l (vecMat X) s = ((head.W * head.V) * X) s l := fun l ↦ by
    simp [wvCol, linMapVecCLM_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  simp_rw [hwv_basis, hwv_X, hDscore_basis]
  have hterm1 : ∑ l : Fin n, attnWeightsMat head X l j *
      (if l = l₀ then (head.W * head.V) s r else 0) =
      attnWeightsMat head X l₀ j * (head.W * head.V) s r := by simp [Finset.sum_ite_eq']
  let scoreJ : Matrix (Fin d) (Fin n) ℝ :=
    (1 / Real.sqrt k) • ((if l₀ = j then (1 : ℝ) else 0) • (head.Qᵀ * head.K * X) +
      Matrix.of fun r' l' ↦ ((head.Kᵀ * head.Q) *ᵥ colVec X j) r' *
        (if l' = l₀ then 1 else 0))
  let softJ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun l' ↦ attnWeightsMat head X l' j) -
      Matrix.of fun l₁ l₂ ↦ attnWeightsMat head X l₁ j * attnWeightsMat head X l₂ j
  have hterm2 : ∑ l : Fin n,
      (transposeJacCLM (softmaxJac (fun l' ↦ attnScoreMat head X l' j))
        (fun l' ↦ (1 / Real.sqrt k) *
          ((if l₀ = j then (head.Qᵀ * head.K * X) r l' else 0) +
            ((head.Kᵀ * head.Q) *ᵥ colVec X j) r * (if l' = l₀ then 1 else 0))) l) *
        ((head.W * head.V) * X) s l =
      ∑ t : Fin d, (scoreJ * softJ * Xᵀ) r t * (head.W * head.V)ᵀ t s := by
    have hsJ : ∀ l' : Fin n, scoreJ r l' = (1 / Real.sqrt k) *
        ((if l₀ = j then (head.Qᵀ * head.K * X) r l' else 0) +
          ((head.Kᵀ * head.Q) *ᵥ colVec X j) r * (if l' = l₀ then 1 else 0)) := by
      intro l'
      simp only [scoreJ, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
      by_cases hlj : l₀ = j <;> simp [hlj]
    have hsmJ : ∀ l' l : Fin n, softmaxJac (fun x ↦ attnScoreMat head X x j) l' l = softJ l' l :=
      fun _ _ ↦ rfl
    calc
      ∑ l : Fin n,
          (transposeJacCLM (softmaxJac (fun l' ↦ attnScoreMat head X l' j))
            (fun l' ↦ (1 / Real.sqrt k) *
              ((if l₀ = j then (head.Qᵀ * head.K * X) r l' else 0) +
                ((head.Kᵀ * head.Q) *ᵥ colVec X j) r * (if l' = l₀ then 1 else 0))) l) *
            ((head.W * head.V) * X) s l
        = ∑ l : Fin n, (∑ l' : Fin n, softJ l' l * scoreJ r l') *
            (∑ t : Fin d, (head.W * head.V) s t * X t l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [transposeJacCLM_apply, Matrix.mul_apply]
          congr 1; exact Finset.sum_congr rfl fun l' _ ↦ by rw [hsJ l', hsmJ l' l]
      _ = ∑ l : Fin n, ∑ l' : Fin n, ∑ t : Fin d,
            (scoreJ r l' * softJ l' l * X t l) * (head.W * head.V) s t := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l' _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = ∑ t : Fin d, ∑ l : Fin n, ∑ l' : Fin n,
            (scoreJ r l' * softJ l' l * X t l) * (head.W * head.V) s t := by
          rw [Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = ∑ t : Fin d, (scoreJ * softJ * Xᵀ) r t * (head.W * head.V)ᵀ t s := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_add_distrib, hterm1, hterm2]
  have hdiag : attnWeightsMat head X l₀ j * (head.W * head.V) s r =
      ∑ t : Fin d, (attnWeightsMat head X l₀ j * (if r = t then (1 : ℝ) else 0)) *
        (head.W * head.V)ᵀ t s := by simp [Matrix.transpose_apply, Finset.sum_ite_eq]
  rw [hdiag, ← Finset.sum_add_distrib]
  change ∑ t : Fin d, _ = attnHeadColJac head X l₀ j r s
  rw [attnHeadColJac, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← add_mul]; rfl

theorem hasFDerivAt_vecMat_selfAttnMat {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    HasFDerivAt (fun v : Fin n × Fin d → ℝ ↦ vecMat (selfAttnMat mha (unvecMat v)))
      (transposeJacCLM (blockMat fun l j ↦ attnColJac mha X l j)) (vecMat X) := by
  have hfun : (fun v : Fin n × Fin d → ℝ ↦ vecMat (selfAttnMat mha (unvecMat v))) =
      fun v : Fin n × Fin d → ℝ ↦
        ∑ h : Fin H, vecMat (selfAttnHead (mha.heads h) (unvecMat v)) := by
    ext v ⟨j, r⟩; simp [vecMat_apply, selfAttnMat_def, Matrix.sum_apply]
  rw [hfun]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun h (v : Fin n × Fin d → ℝ) ↦ vecMat (selfAttnHead (mha.heads h) (unvecMat v)))
    (A' := fun h ↦ transposeJacCLM (blockMat fun l j ↦ attnHeadColJac (mha.heads h) X l j))
    fun h _ ↦ hasFDerivAt_vecMat_selfAttnHead (mha.heads h) X
  refine hsum.congr_fderiv ?_
  ext v ⟨j, r⟩
  simp only [sum_apply, Finset.sum_apply, transposeJacCLM_apply, blockMat_apply, attnColJac_def,
    Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem differentiableAt_vecMat_selfAttnMat {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    DifferentiableAt ℝ (fun v ↦ vecMat (selfAttnMat mha (unvecMat v))) (vecMat X) :=
  (hasFDerivAt_vecMat_selfAttnMat mha X).differentiableAt

/-- Full `nd × nd` transpose-Jacobian of multi-head self-attention `selfAttnMat mha`. -/
theorem matrixTransposeJacobian_selfAttnMat {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    matrixTransposeJacobian (selfAttnMat mha) X = blockMat (fun l j ↦ attnColJac mha X l j) :=
  hasFDerivAt_transposeJacobianOf_eq (hasFDerivAt_vecMat_selfAttnMat mha X)

/-- Exact Fréchet derivative of `x_i ↦ colVec (selfAttnMat mha (attnColUpdate X i x_i)) j`. -/
theorem hasFDerivAt_selfAttnMat_col {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    HasFDerivAt (fun x_i ↦ colVec (selfAttnMat mha (attnColUpdate X i x_i)) j)
      (transposeJacCLM (attnColJac mha X i j)) (colVec X i) := by
  let ins : (Fin d → ℝ) → Fin n × Fin d → ℝ :=
    fun x_i ↦ vecMat X + insColCLM i (x_i - colVec X i)
  have hins_eq : ∀ x_i, unvecMat (ins x_i) = attnColUpdate X i x_i := by
    intro x_i; ext r l
    simp only [ins, unvecMat_apply, Pi.add_apply, vecMat_apply, insColCLM_apply, Pi.sub_apply,
      attnColUpdate, ofColVecs_apply, Function.update_apply, colVec_apply]
    by_cases h : l = i <;> simp [h]
  have hins_at : ins (colVec X i) = vecMat X := by simp [ins]
  have hins_diff : HasFDerivAt ins (insColCLM i) (colVec X i) := by
    have h1 : HasFDerivAt (fun x_i ↦ x_i - colVec X i)
        (ContinuousLinearMap.id ℝ (Fin d → ℝ)) (colVec X i) := (hasFDerivAt_id _).sub_const _
    have h2 := (insColCLM i).hasFDerivAt.comp (colVec X i) h1
    simpa [ins, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_const (vecMat X) (colVec X i)).add h2
  have hcomp_eq : (fun x_i ↦ colVec (selfAttnMat mha (attnColUpdate X i x_i)) j) =
      (fun v ↦ sliceColCLM j (vecMat (selfAttnMat mha (unvecMat v)))) ∘ ins := by
    ext x_i r; simp [← hins_eq]
  rw [hcomp_eq]
  have houter : HasFDerivAt (fun v ↦ sliceColCLM j (vecMat (selfAttnMat mha (unvecMat v))))
      ((sliceColCLM j).comp (transposeJacCLM (blockMat fun l j' ↦ attnColJac mha X l j')))
      (ins (colVec X i)) := by
    rw [hins_at]
    exact (sliceColCLM j).hasFDerivAt.comp (vecMat X) (hasFDerivAt_vecMat_selfAttnMat mha X)
  refine (houter.comp (colVec X i) hins_diff).congr_fderiv ?_
  refine (clm_eq_transposeJacCLM _).trans (congrArg transposeJacCLM ?_)
  ext r s; simp

/-- Exact `∇_{x_i} [f_attn(X)]_j` matching `(eq:grad_attn)` (`prop:grad_attn`). -/
theorem transposeJacobian_selfAttnMat_col {d k H n : ℕ} (mha : MultiHeadAttn d k H)
    (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    transposeJacobian (fun x_i ↦ colVec (selfAttnMat mha (attnColUpdate X i x_i)) j)
      (colVec X i) = attnColJac mha X i j :=
  hasFDerivAt_transposeJacobian_eq (hasFDerivAt_selfAttnMat_col mha X i j)

theorem transposeJacobian_selfAttnMat_col_smul_W {d k H n : ℕ} (c : ℝ)
    (mha : MultiHeadAttn d k H) (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    transposeJacobian (fun x_i ↦ colVec (selfAttnMat (mha.scaleW c) (attnColUpdate X i x_i)) j)
        (colVec X i) =
      c • transposeJacobian (fun x_i ↦ colVec (selfAttnMat mha (attnColUpdate X i x_i)) j)
        (colVec X i) := by
  rw [transposeJacobian_selfAttnMat_col, transposeJacobian_selfAttnMat_col, attnColJac_smul_W]

theorem transposeJacobian_selfAttnMat_col_smul_V {d k H n : ℕ} (c : ℝ)
    (mha : MultiHeadAttn d k H) (X : Matrix (Fin d) (Fin n) ℝ) (i j : Fin n) :
    transposeJacobian (fun x_i ↦ colVec (selfAttnMat (mha.scaleV c) (attnColUpdate X i x_i)) j)
        (colVec X i) =
      c • transposeJacobian (fun x_i ↦ colVec (selfAttnMat mha (attnColUpdate X i x_i)) j)
        (colVec X i) := by
  rw [transposeJacobian_selfAttnMat_col, transposeJacobian_selfAttnMat_col, attnColJac_smul_V]

end AttentionJacobian

end Papers.arxiv_2510_09904
