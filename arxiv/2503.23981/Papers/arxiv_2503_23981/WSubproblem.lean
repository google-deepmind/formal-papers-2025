module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Huang, Xianchao Xiu, "Federated
   Structured Sparse PCA for Anomaly Detection in IoT Networks", arXiv:2503.23981 (v3),
   https://arxiv.org/abs/2503.23981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.WeightedStiefelExp
public import Papers.arxiv_2503_23981.Model

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Federated Structured Sparse PCA (FedSSP): Stiefel Subproblem and Conjugate Gradient Step

Formalization under standard Lean axioms of Subsection 2.1 ($W_t$-subproblem on the Stiefel
manifold, Euclidean and Riemannian gradients, and Riemannian conjugate gradient descent step) from
Chenyi Huang and Xianchao Xiu, *"Federated Structured Sparse PCA for Anomaly Detection in IoT
Networks"* (`arXiv:2503.23981v3`).

## Main declarations

- **Stiefel-restricted trace reformulation**:
  - `Papers.«arxiv-2503.23981».wSubproblemRestrictedObj`,
    `Papers.«arxiv-2503.23981».wSubproblemRestrictedObj_def`,
    `Papers.«arxiv-2503.23981».wSubproblemObj_eq_restricted_of_stiefel`.
- **Euclidean and Riemannian gradients and differentiability**:
  - `Papers.«arxiv-2503.23981».wSubproblemEucGrad`,
    `Papers.«arxiv-2503.23981».wSubproblemEucGrad_def`,
    `Papers.«arxiv-2503.23981».wSubproblemUnconstrainedEucGrad`,
    `Papers.«arxiv-2503.23981».wSubproblemUnconstrainedEucGrad_def`,
    `Papers.«arxiv-2503.23981».wSubproblemRiemGrad`,
    `Papers.«arxiv-2503.23981».wSubproblemRiemGrad_def`,
    `Papers.«arxiv-2503.23981».wSubproblemRiemGrad_eq_sub_symPart`,
    `Papers.«arxiv-2503.23981».isInWeightedStiefelTangent_wSubproblemRiemGrad`,
    `Papers.«arxiv-2503.23981».wSubproblemUnconstrainedEucGrad_eq_of_stiefel`,
    `Papers.«arxiv-2503.23981».weightedStiefelProj_unconstrainedEucGrad_eq_wSubproblemRiemGrad`.
  - `Papers.«arxiv-2503.23981».hasFDerivAt_wSubproblemRestrictedObj`,
    `Papers.«arxiv-2503.23981».hasFDerivAt_wSubproblemObj`,
    `Papers.«arxiv-2503.23981».hasDerivAt_wSubproblemObj_stiefelExpCurve`,
    `Papers.«arxiv-2503.23981».stiefelExpCurve_mem_stiefelMatrixSet`.
- **Riemannian conjugate gradient method and Armijo line search**:
  - `Papers.«arxiv-2503.23981».grassmannCGWeight`,
    `Papers.«arxiv-2503.23981».grassmannCGWeight_def`,
    `Papers.«arxiv-2503.23981».grassmannCGWeight_eq_trace`,
    `Papers.«arxiv-2503.23981».grassmannVectorTransport`,
    `Papers.«arxiv-2503.23981».grassmannVectorTransport_def`,
    `Papers.«arxiv-2503.23981».grassmannCGSearchDir`,
    `Papers.«arxiv-2503.23981».grassmannCGSearchDir_def`,
    `Papers.«arxiv-2503.23981».isInWeightedStiefelTangent_grassmannCGSearchDir`,
    `Papers.«arxiv-2503.23981».exists_armijo_step_stiefelExpCurve`.

## Source correspondence

Anchored to `FedSSP.tex` (`arXiv:2503.23981v3`), Subsection 2.1:

- **Stiefel-manifold $W_t$-subproblem**: `wSubproblemRestrictedObj` and
  `wSubproblemObj_eq_restricted_of_stiefel` establish the trace equivalence on
  $W^\top W = I_m$.
- **Euclidean and Riemannian gradients**: `wSubproblemEucGrad` gives the Euclidean gradient of the
  Stiefel-restricted objective (including the proximal term $\tau_1 (W - W_k)$ present in the
  subproblem objective), `wSubproblemUnconstrainedEucGrad` gives the full unconstrained Fréchet
  gradient of `wSubproblemObj`, and
  `weightedStiefelProj_unconstrainedEucGrad_eq_wSubproblemRiemGrad` shows both project to the same
  Riemannian gradient `wSubproblemRiemGrad` on the Stiefel manifold.
- **Conjugate gradient direction and Armijo backtracking**: `grassmannCGWeight`,
  `grassmannVectorTransport`, `grassmannCGSearchDir`, and `exists_armijo_step_stiefelExpCurve`
  formalize the tangent-space updates and existence of a strictly decreasing Armijo step size
  along the Stiefel geodesic retraction for $c \in (0, 1)$ and descent directions
  $\langle \mathrm{grad}\,g(W), \xi \rangle < 0$.
-/

@[expose] public section

namespace Papers.arxiv_2503_23981

open scoped Matrix

/-! ### 1. Stiefel-restricted trace form of `wSubproblemObj` -/

section RestrictedObjective

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Trace-form objective for the $W_t$-subproblem restricted to the Stiefel manifold:
$\mathrm{tr}(X_t^\top X_t) - \mathrm{tr}(W^\top X_t X_t^\top W) +
\frac{\beta_1}{2}\|W - U_k\|_{\mathrm{F}}^2 + \frac{\beta_2}{2}\|W - V_k\|_{\mathrm{F}}^2 +
\frac{\beta_3}{2}\|W - Z_k\|_{\mathrm{F}}^2 + \frac{\tau_1}{2}\|W - W_k\|_{\mathrm{F}}^2$. -/
noncomputable def wSubproblemRestrictedObj {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  (Xtᵀ * Xt).trace - (Wᵀ * (Xt * Xtᵀ) * W).trace +
    (beta1 / 2) * ‖W - Uk‖ ^ 2 +
    (beta2 / 2) * ‖W - Vk‖ ^ 2 +
    (beta3 / 2) * ‖W - Zk‖ ^ 2 +
    (tau1 / 2) * ‖W - Wk‖ ^ 2

/-- Definitional unfolding of `wSubproblemRestrictedObj`. -/
theorem wSubproblemRestrictedObj_def {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    wSubproblemRestrictedObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      (Xtᵀ * Xt).trace - (Wᵀ * (Xt * Xtᵀ) * W).trace +
        (beta1 / 2) * ‖W - Uk‖ ^ 2 +
        (beta2 / 2) * ‖W - Vk‖ ^ 2 +
        (beta3 / 2) * ‖W - Zk‖ ^ 2 +
        (tau1 / 2) * ‖W - Wk‖ ^ 2 := rfl

/-- On the Stiefel manifold $W^\top W = I_m$, `wSubproblemObj` coincides with the trace-form
objective `wSubproblemRestrictedObj`. -/
theorem wSubproblemObj_eq_restricted_of_stiefel {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk : Matrix (Fin d) (Fin m) ℝ)
    {W : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      wSubproblemRestrictedObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W := by
  have hWW : Wᵀ * W = 1 :=
    Matrix.isOrthonormalCols_iff.mp ((Matrix.mem_stiefelMatrixSet_iff).mp hW)
  let P : Matrix (Fin d) (Fin d) ℝ := 1 - W * Wᵀ
  have hPT : Pᵀ = P := by
    simp [P, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul]
  have hPP : P * P = P := by
    calc (1 - W * Wᵀ) * (1 - W * Wᵀ)
        = 1 - W * Wᵀ - W * Wᵀ + W * (Wᵀ * W) * Wᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - W * Wᵀ := by rw [hWW, Matrix.mul_one]; abel
  have hrec : ‖(1 - W * Wᵀ) * Xt‖ ^ 2 =
      (Xtᵀ * Xt).trace - (Wᵀ * (Xt * Xtᵀ) * W).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    change ((P * Xt)ᵀ * (P * Xt)).trace = _
    have hmul : (P * Xt)ᵀ * (P * Xt) = Xtᵀ * P * Xt := by
      calc (P * Xt)ᵀ * (P * Xt) = Xtᵀ * (Pᵀ * P) * Xt := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Xtᵀ * P * Xt := by rw [hPT, hPP]
    have hsplit : (Xtᵀ * P * Xt).trace =
        (Xtᵀ * Xt).trace - (Xtᵀ * W * Wᵀ * Xt).trace := by
      have hmat : Xtᵀ * (1 - W * Wᵀ) * Xt = Xtᵀ * Xt - Xtᵀ * W * Wᵀ * Xt := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      change (Xtᵀ * (1 - W * Wᵀ) * Xt).trace = _
      rw [hmat, Matrix.trace_sub]
    have hcyc : (Xtᵀ * W * Wᵀ * Xt).trace = (Wᵀ * (Xt * Xtᵀ) * W).trace := by
      have hassoc1 : Xtᵀ * W * Wᵀ * Xt = (Xtᵀ * W) * (Wᵀ * Xt) := by
        simp only [Matrix.mul_assoc]
      have hassoc2 : (Wᵀ * Xt) * (Xtᵀ * W) = Wᵀ * (Xt * Xtᵀ) * W := by
        simp only [Matrix.mul_assoc]
      rw [hassoc1, Matrix.trace_mul_comm, hassoc2]
    rw [hmul, hsplit, hcyc]
  rw [wSubproblemObj_def, wSubproblemRestrictedObj_def, hrec]

end RestrictedObjective

/-! ### 2. Euclidean and Riemannian gradients and differentiability -/

section GradientsAndDifferentiability

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Euclidean gradient of the Stiefel-restricted $W_t$-subproblem objective:
$-2 X_t X_t^\top W + \beta_1 (W - U_k) + \beta_2 (W - V_k) +
\beta_3 (W - Z_k) + \tau_1 (W - W_k)$. -/
def wSubproblemEucGrad {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  -(2 : ℝ) • ((Xt * Xtᵀ) * W) +
    beta1 • (W - Uk) +
    beta2 • (W - Vk) +
    beta3 • (W - Zk) +
    tau1 • (W - Wk)

/-- Definitional unfolding of `wSubproblemEucGrad`. -/
theorem wSubproblemEucGrad_def {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      -(2 : ℝ) • ((Xt * Xtᵀ) * W) +
        beta1 • (W - Uk) +
        beta2 • (W - Vk) +
        beta3 • (W - Zk) +
        tau1 • (W - Wk) := rfl

/-- Unconstrained Euclidean gradient of `wSubproblemObj` on $\mathbb{R}^{d \times m}$:
$-4 X_t X_t^\top W + 2\bigl(X_t X_t^\top W (W^\top W) + W (W^\top X_t X_t^\top W)\bigr) +
\beta_1 (W - U_k) + \beta_2 (W - V_k) + \beta_3 (W - Z_k) + \tau_1 (W - W_k)$. -/
def wSubproblemUnconstrainedEucGrad {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  -(4 : ℝ) • ((Xt * Xtᵀ) * W) +
    (2 : ℝ) • ((Xt * Xtᵀ) * W * (Wᵀ * W) + W * (Wᵀ * (Xt * Xtᵀ) * W)) +
    beta1 • (W - Uk) +
    beta2 • (W - Vk) +
    beta3 • (W - Zk) +
    tau1 • (W - Wk)

/-- Definitional unfolding of `wSubproblemUnconstrainedEucGrad`. -/
theorem wSubproblemUnconstrainedEucGrad_def {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    wSubproblemUnconstrainedEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      -(4 : ℝ) • ((Xt * Xtᵀ) * W) +
        (2 : ℝ) • ((Xt * Xtᵀ) * W * (Wᵀ * W) + W * (Wᵀ * (Xt * Xtᵀ) * W)) +
        beta1 • (W - Uk) +
        beta2 • (W - Vk) +
        beta3 • (W - Zk) +
        tau1 • (W - Wk) := rfl

/-- Riemannian gradient of the $W_t$-subproblem on the Stiefel manifold, obtained by projecting
`wSubproblemEucGrad` onto the tangent space at $W$. -/
noncomputable def wSubproblemRiemGrad {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  WeightedStiefel.weightedStiefelProj 1 W
    (wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W)

/-- Definitional unfolding of `wSubproblemRiemGrad`. -/
theorem wSubproblemRiemGrad_def {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      WeightedStiefel.weightedStiefelProj 1 W
        (wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W) := rfl

/-- Explicit symmetric-part formula for the Riemannian gradient:
$\mathrm{grad}\,g(W) = \nabla g(W) - W\,\mathrm{sym}(W^\top \nabla g(W))$. -/
theorem wSubproblemRiemGrad_eq_sub_symPart {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W -
        W * Matrix.symPart
          (Wᵀ * wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W) := by
  rw [wSubproblemRiemGrad_def, WeightedStiefel.weightedStiefelProj_def, Matrix.mul_one]

/-- For $W \in \mathrm{St}(d, m)$, `wSubproblemRiemGrad` belongs to the Stiefel tangent space
$T_W \mathrm{St}(d, m)$. -/
theorem isInWeightedStiefelTangent_wSubproblemRiemGrad {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk : Matrix (Fin d) (Fin m) ℝ)
    {W : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    WeightedStiefel.IsInWeightedStiefelTangent 1 W
      (wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W) := by
  have hW' : WeightedStiefel.IsWeightedStiefel 1 W :=
    (WeightedStiefel.isWeightedStiefel_one_iff_isOrthonormalCols W).mpr
      ((Matrix.mem_stiefelMatrixSet_iff).mp hW)
  rw [wSubproblemRiemGrad_def]
  exact WeightedStiefel.isInWeightedStiefelTangent_weightedStiefelProj Matrix.isSymm_one hW' _

/-- On the Stiefel manifold $W^\top W = I_m$, the unconstrained Euclidean gradient differs from
`wSubproblemEucGrad` by the normal vector $2 W (W^\top X_t X_t^\top W)$. -/
theorem wSubproblemUnconstrainedEucGrad_eq_of_stiefel {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk : Matrix (Fin d) (Fin m) ℝ)
    {W : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    wSubproblemUnconstrainedEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W =
      wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W +
        (2 : ℝ) • (W * (Wᵀ * (Xt * Xtᵀ) * W)) := by
  have hWW : Wᵀ * W = 1 :=
    Matrix.isOrthonormalCols_iff.mp ((Matrix.mem_stiefelMatrixSet_iff).mp hW)
  rw [wSubproblemUnconstrainedEucGrad_def, wSubproblemEucGrad_def, hWW, Matrix.mul_one, smul_add]
  have hcomb : -(4 : ℝ) • ((Xt * Xtᵀ) * W) + (2 : ℝ) • ((Xt * Xtᵀ) * W) =
      -(2 : ℝ) • ((Xt * Xtᵀ) * W) := by
    rw [← add_smul]
    norm_num
  calc
    -(4 : ℝ) • ((Xt * Xtᵀ) * W) +
        ((2 : ℝ) • ((Xt * Xtᵀ) * W) + (2 : ℝ) • (W * (Wᵀ * (Xt * Xtᵀ) * W))) +
        beta1 • (W - Uk) + beta2 • (W - Vk) + beta3 • (W - Zk) + tau1 • (W - Wk)
      = (-(4 : ℝ) • ((Xt * Xtᵀ) * W) + (2 : ℝ) • ((Xt * Xtᵀ) * W)) +
          beta1 • (W - Uk) + beta2 • (W - Vk) + beta3 • (W - Zk) + tau1 • (W - Wk) +
          (2 : ℝ) • (W * (Wᵀ * (Xt * Xtᵀ) * W)) := by abel
    _ = _ := by rw [hcomb]

/-- Projecting the unconstrained Euclidean gradient onto $T_W \mathrm{St}(d, m)$ yields
`wSubproblemRiemGrad`, since the normal discrepancy $2 W (W^\top X_t X_t^\top W)$ lies in the
kernel of the tangent projection. -/
theorem weightedStiefelProj_unconstrainedEucGrad_eq_wSubproblemRiemGrad {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk : Matrix (Fin d) (Fin m) ℝ)
    {W : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m)) :
    WeightedStiefel.weightedStiefelProj 1 W
        (wSubproblemUnconstrainedEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W) =
      wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W := by
  have hW' : WeightedStiefel.IsWeightedStiefel 1 W :=
    (WeightedStiefel.isWeightedStiefel_one_iff_isOrthonormalCols W).mpr
      ((Matrix.mem_stiefelMatrixSet_iff).mp hW)
  have hSymm : (Wᵀ * (Xt * Xtᵀ) * W).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc]
  have hnorm : WeightedStiefel.IsInWeightedStiefelNormal W (W * (Wᵀ * (Xt * Xtᵀ) * W)) :=
    ⟨Wᵀ * (Xt * Xtᵀ) * W, hSymm, rfl⟩
  have hproj0 : WeightedStiefel.weightedStiefelProj 1 W (W * (Wᵀ * (Xt * Xtᵀ) * W)) = 0 :=
    (WeightedStiefel.weightedStiefelProj_eq_zero_iff_isInWeightedStiefelNormal hW' _).mpr hnorm
  rw [wSubproblemUnconstrainedEucGrad_eq_of_stiefel Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk hW,
    WeightedStiefel.weightedStiefelProj_add, WeightedStiefel.weightedStiefelProj_smul,
    hproj0, smul_zero, add_zero, wSubproblemRiemGrad_def]

private lemma stiefelExpCurve_deriv_spec {d m : ℕ} (W ξ : Matrix (Fin d) (Fin m) ℝ) :
    (∀ ε > 0, ∀ᶠ s in nhds (0 : ℝ),
        dist (WeightedStiefel.stiefelExpCurve 1 W ξ s) W < ε) ∧
      (fun s ↦ WeightedStiefel.stiefelExpCurve 1 W ξ s - W) =O[nhds 0] (fun s ↦ s - 0) ∧
      (fun s ↦ WeightedStiefel.stiefelExpCurve 1 W ξ s - W - s • ξ) =o[nhds 0]
        (fun s ↦ s - 0) := by
  have hγ0 := WeightedStiefel.hasDerivAt_stiefelExpCurve_zero 1 W ξ
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    simpa [WeightedStiefel.stiefelExpCurve_zero] using
      (Metric.tendsto_nhds.mp hγ0.continuousAt.tendsto) ε hε
  · simpa [WeightedStiefel.stiefelExpCurve_zero] using hγ0.isBigO_sub
  · simpa [WeightedStiefel.stiefelExpCurve_zero, sub_zero] using
      (hasDerivAt_iff_isLittleO.mp hγ0)

/-- Local Frobenius `NormedSpace` instance for matrix Fréchet differentiability proofs. -/
noncomputable local instance (priority := 1000) instFrobNormedSpace
    (m n : Type*) [Fintype m] [Fintype n] :
    NormedSpace ℝ (Matrix m n ℝ) :=
  Matrix.frobeniusInnerProductSpace.toNormedSpace

/-- Local Frobenius `Module` instance for matrix Fréchet differentiability proofs. -/
noncomputable local instance (priority := 1000) instFrobModule
    (m n : Type*) [Fintype m] [Fintype n] :
    Module ℝ (Matrix m n ℝ) :=
  (instFrobNormedSpace m n).toModule

private lemma frob_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ :=
  (Matrix.frobenius_inner_smul_left c A B).trans (by rw [conj_trivial])

private lemma isLittleO_sub_of_eventually_le_mul_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    (x₀ : E) (C : ℝ) (hC : 0 ≤ C) {r : E → ℝ}
    (hr : ∀ᶠ x in nhds x₀, ‖r x‖ ≤ C * ‖x - x₀‖ ^ 2) :
    r =o[nhds x₀] (fun x ↦ x - x₀) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases hC0 : C = 0
  · filter_upwards [hr] with x hx
    have h0 : ‖r x‖ ≤ 0 := by simpa [hC0] using hx
    exact h0.trans (mul_nonneg hc.le (norm_nonneg _))
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    filter_upwards [hr, Metric.ball_mem_nhds x₀ (div_pos hc hCpos)] with x hrx hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc ‖r x‖ ≤ C * ‖x - x₀‖ ^ 2 := hrx
      _ = (C * ‖x - x₀‖) * ‖x - x₀‖ := by ring
      _ ≤ c * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right ((lt_div_iff₀' hCpos).mp hx).le (norm_nonneg _)

private lemma hasFDerivAt_half_mul_norm_sq_sub {d m : ℕ}
    (c : ℝ) (U W : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin m) ℝ ↦ (c / 2) * ‖X - U‖ ^ 2)
      (innerSL ℝ (c • (W - U))) W := by
  rw [hasFDerivAt_iff_isLittleO]
  refine isLittleO_sub_of_eventually_le_mul_norm_sq W |c / 2| (abs_nonneg _)
    (Filter.Eventually.of_forall fun X ↦ ?_)
  have hsub : X - U = (W - U) + (X - W) := by abel
  rw [innerSL_apply_apply, hsub, norm_add_sq_real, frob_inner_smul_left]
  have hrem : (c / 2) * (‖W - U‖ ^ 2 + 2 * ⟪W - U, X - W⟫_ℝ + ‖X - W‖ ^ 2) -
      (c / 2) * ‖W - U‖ ^ 2 - c * ⟪W - U, X - W⟫_ℝ = (c / 2) * ‖X - W‖ ^ 2 := by ring
  rw [hrem, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖X - W‖)]

private lemma hasFDerivAt_trace_transpose_mul_self_mul {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ) (W : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin m) ℝ ↦ (Xᵀ * (Xt * Xtᵀ) * X).trace)
      (innerSL ℝ ((2 : ℝ) • ((Xt * Xtᵀ) * W))) W := by
  let S : Matrix (Fin d) (Fin d) ℝ := Xt * Xtᵀ
  rw [hasFDerivAt_iff_isLittleO]
  refine isLittleO_sub_of_eventually_le_mul_norm_sq W ‖S‖ (norm_nonneg _)
    (Filter.Eventually.of_forall fun X ↦ ?_)
  let H := X - W
  have hX : X = W + H := by simp [H]
  have hWSH : (Wᵀ * S * H).trace = ⟪S * W, H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmat : Wᵀ * S * H = (S * W)ᵀ * H := by
      simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmat]
  have hHSW : (Hᵀ * S * W).trace = ⟪S * W, H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.trace_transpose]
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hHSH : (Hᵀ * S * H).trace = ⟪H, S * H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  have hexp : (Xᵀ * S * X).trace - (Wᵀ * S * W).trace -
      innerSL ℝ ((2 : ℝ) • (S * W)) H = ⟪H, S * H⟫_ℝ := by
    rw [innerSL_apply_apply, frob_inner_smul_left]
    conv_lhs =>
      lhs; lhs
      rw [hX]
      simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
        hWSH, hHSW, hHSH]
    ring
  rw [hexp, Real.norm_eq_abs]
  calc |⟪H, S * H⟫_ℝ| ≤ ‖H‖ * ‖S * H‖ := abs_real_inner_le_norm H (S * H)
    _ ≤ ‖H‖ * (‖S‖ * ‖H‖) := mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul S H)
        (norm_nonneg _)
    _ = ‖S‖ * ‖X - W‖ ^ 2 := by simp only [H]; ring

private lemma hasFDerivAt_norm_sq_one_sub_mul_transpose_mul {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ) (W : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin m) ℝ ↦ ‖(1 - X * Xᵀ) * Xt‖ ^ 2)
      (innerSL ℝ (-(4 : ℝ) • ((Xt * Xtᵀ) * W) +
        (2 : ℝ) • ((Xt * Xtᵀ) * W * (Wᵀ * W) + W * (Wᵀ * (Xt * Xtᵀ) * W)))) W := by
  let S : Matrix (Fin d) (Fin d) ℝ := Xt * Xtᵀ
  let F₀ : Matrix (Fin d) (Fin n) ℝ := (1 - W * Wᵀ) * Xt
  let G := -(4 : ℝ) • (S * W) + (2 : ℝ) • (S * W * (Wᵀ * W) + W * (Wᵀ * S * W))
  let L : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun H ↦ (W * Hᵀ + H * Wᵀ) * Xt
  let Q : Matrix (Fin d) (Fin m) ℝ → Matrix (Fin d) (Fin n) ℝ :=
    fun H ↦ H * Hᵀ * Xt
  let cL : ℝ := 2 * ‖W‖ * ‖Xt‖ + ‖Xt‖
  let C : ℝ := 2 * ‖F₀‖ * ‖Xt‖ + cL ^ 2
  have hC : 0 ≤ C := by positivity
  rw [hasFDerivAt_iff_isLittleO]
  refine isLittleO_sub_of_eventually_le_mul_norm_sq W C hC ?_
  filter_upwards [Metric.closedBall_mem_nhds W zero_lt_one] with X hXball
  let H := X - W
  have hH1 : ‖H‖ ≤ 1 := by simpa [H, dist_eq_norm] using hXball
  have hX : X = W + H := by simp [H]
  have hF : (1 - X * Xᵀ) * Xt = F₀ - (L H + Q H) := by
    rw [hX]
    simp only [F₀, L, Q, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hterm1 : ⟪F₀, W * Hᵀ * Xt⟫_ℝ = ⟪S * W - S * W * (Wᵀ * W), H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
    have h1 : F₀ᵀ * (W * Hᵀ * Xt) = (Xtᵀ * (1 - W * Wᵀ) * W * Hᵀ) * Xt := by
      simp only [F₀, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : (Xt * (Xtᵀ * (1 - W * Wᵀ) * W * Hᵀ))ᵀ = H * (S * (1 - W * Wᵀ) * W)ᵀ := by
      simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h3 : (S * (1 - W * Wᵀ) * W)ᵀ * H = (S * W - S * W * (Wᵀ * W))ᵀ * H := by
      have hmat : S * (1 - W * Wᵀ) * W = S * W - S * W * (Wᵀ * W) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      rw [hmat]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.trace_transpose, h2, Matrix.trace_mul_comm, h3]
  have hterm2 : ⟪F₀, H * Wᵀ * Xt⟫_ℝ = ⟪S * W - W * (Wᵀ * S * W), H⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
    have h1 : F₀ᵀ * (H * Wᵀ * Xt) = (Xtᵀ * (1 - W * Wᵀ) * H) * (Wᵀ * Xt) := by
      simp only [F₀, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have h2 : (Wᵀ * Xt) * (Xtᵀ * (1 - W * Wᵀ) * H) = (S * W - W * (Wᵀ * S * W))ᵀ * H := by
      have hmat : (1 - W * Wᵀ) * S * W = S * W - W * (Wᵀ * S * W) := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [← hmat]
      simp only [S, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2]
  have hlin : -2 * ⟪F₀, L H⟫_ℝ = innerSL ℝ G H := by
    have hL : L H = W * Hᵀ * Xt + H * Wᵀ * Xt := by
      simp only [L, Matrix.add_mul, Matrix.mul_assoc]
    rw [innerSL_apply_apply, hL, inner_add_right, hterm1, hterm2]
    simp only [G, inner_add_left, inner_sub_left, frob_inner_smul_left]
    ring
  have hexp : ‖(1 - X * Xᵀ) * Xt‖ ^ 2 - ‖F₀‖ ^ 2 - innerSL ℝ G H =
      -2 * ⟪F₀, Q H⟫_ℝ + ‖L H + Q H‖ ^ 2 := by
    rw [hF, norm_sub_sq_real, inner_add_right, ← hlin]
    ring
  have hQ : ‖Q H‖ ≤ ‖Xt‖ * ‖H‖ ^ 2 := by
    calc ‖H * Hᵀ * Xt‖ ≤ ‖H * Hᵀ‖ * ‖Xt‖ := Matrix.frobenius_norm_mul (H * Hᵀ) Xt
      _ ≤ (‖H‖ * ‖Hᵀ‖) * ‖Xt‖ :=
        mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul H Hᵀ) (norm_nonneg _)
      _ = ‖Xt‖ * ‖H‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose]; ring
  have hL : ‖L H‖ ≤ 2 * ‖W‖ * ‖Xt‖ * ‖H‖ := by
    calc ‖(W * Hᵀ + H * Wᵀ) * Xt‖
        ≤ ‖W * Hᵀ + H * Wᵀ‖ * ‖Xt‖ := Matrix.frobenius_norm_mul _ Xt
      _ ≤ (‖W * Hᵀ‖ + ‖H * Wᵀ‖) * ‖Xt‖ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ ≤ (‖W‖ * ‖Hᵀ‖ + ‖H‖ * ‖Wᵀ‖) * ‖Xt‖ :=
        mul_le_mul_of_nonneg_right
          (add_le_add (Matrix.frobenius_norm_mul W Hᵀ) (Matrix.frobenius_norm_mul H Wᵀ))
          (norm_nonneg _)
      _ = 2 * ‖W‖ * ‖Xt‖ * ‖H‖ := by rw [Matrix.frobenius_norm_transpose,
        Matrix.frobenius_norm_transpose]; ring
  have hLQ : ‖L H + Q H‖ ≤ cL * ‖H‖ := by
    have hH2 : ‖H‖ ^ 2 ≤ ‖H‖ := by nlinarith [norm_nonneg H]
    calc ‖L H + Q H‖ ≤ ‖L H‖ + ‖Q H‖ := norm_add_le _ _
      _ ≤ 2 * ‖W‖ * ‖Xt‖ * ‖H‖ + ‖Xt‖ * ‖H‖ ^ 2 := add_le_add hL hQ
      _ ≤ 2 * ‖W‖ * ‖Xt‖ * ‖H‖ + ‖Xt‖ * ‖H‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_left hH2 (norm_nonneg _)) _
      _ = cL * ‖H‖ := by simp only [cL]; ring
  have hLQ2 : ‖L H + Q H‖ ^ 2 ≤ cL ^ 2 * ‖H‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hLQ 2
  have hFQ : ‖-2 * ⟪F₀, Q H⟫_ℝ‖ ≤ 2 * ‖F₀‖ * ‖Xt‖ * ‖H‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos]
    calc 2 * |⟪F₀, Q H⟫_ℝ|
        ≤ 2 * (‖F₀‖ * ‖Q H‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm F₀ (Q H)) two_pos.le
      _ ≤ 2 * (‖F₀‖ * (‖Xt‖ * ‖H‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hQ (norm_nonneg _)) two_pos.le
      _ = 2 * ‖F₀‖ * ‖Xt‖ * ‖H‖ ^ 2 := by ring
  rw [hexp]
  calc ‖-2 * ⟪F₀, Q H⟫_ℝ + ‖L H + Q H‖ ^ 2‖
      ≤ ‖-2 * ⟪F₀, Q H⟫_ℝ‖ + ‖‖L H + Q H‖ ^ 2‖ := norm_add_le _ _
    _ = ‖-2 * ⟪F₀, Q H⟫_ℝ‖ + ‖L H + Q H‖ ^ 2 := by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ 2 * ‖F₀‖ * ‖Xt‖ * ‖H‖ ^ 2 + cL ^ 2 * ‖H‖ ^ 2 := add_le_add hFQ hLQ2
    _ = C * ‖X - W‖ ^ 2 := by simp only [C, H]; ring

/-- Fréchet differentiability of the Stiefel-restricted objective `wSubproblemRestrictedObj` on
$\mathbb{R}^{d \times m}$ with Euclidean gradient `wSubproblemEucGrad`. -/
theorem hasFDerivAt_wSubproblemRestrictedObj {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt
      (wSubproblemRestrictedObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk)
      (innerSL ℝ (wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W)) W := by
  have hconst : HasFDerivAt
      (fun _ : Matrix (Fin d) (Fin m) ℝ ↦ (Xtᵀ * Xt).trace)
      (innerSL ℝ (0 : Matrix (Fin d) (Fin m) ℝ)) W :=
    (hasFDerivAt_const (Xtᵀ * Xt).trace W).congr_fderiv (innerSL ℝ).map_zero.symm
  have htr := hasFDerivAt_trace_transpose_mul_self_mul Xt W
  have h1 := hasFDerivAt_half_mul_norm_sq_sub beta1 Uk W
  have h2 := hasFDerivAt_half_mul_norm_sq_sub beta2 Vk W
  have h3 := hasFDerivAt_half_mul_norm_sq_sub beta3 Zk W
  have h4 := hasFDerivAt_half_mul_norm_sq_sub tau1 Wk W
  have hsum := ((((hconst.sub htr).add h1).add h2).add h3).add h4
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦
    (wSubproblemRestrictedObj_def Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk X).symm)).congr_fderiv ?_
  rw [wSubproblemEucGrad_def]
  simp only [← (innerSL ℝ).map_sub, ← (innerSL ℝ).map_add, zero_sub]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Fréchet differentiability of the unconstrained objective `wSubproblemObj` on
$\mathbb{R}^{d \times m}$ with Euclidean gradient `wSubproblemUnconstrainedEucGrad`. -/
theorem hasFDerivAt_wSubproblemObj {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk W : Matrix (Fin d) (Fin m) ℝ) :
    HasFDerivAt
      (wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk)
      (innerSL ℝ (wSubproblemUnconstrainedEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W)) W := by
  have hrec := hasFDerivAt_norm_sq_one_sub_mul_transpose_mul Xt W
  have h1 := hasFDerivAt_half_mul_norm_sq_sub beta1 Uk W
  have h2 := hasFDerivAt_half_mul_norm_sq_sub beta2 Vk W
  have h3 := hasFDerivAt_half_mul_norm_sq_sub beta3 Zk W
  have h4 := hasFDerivAt_half_mul_norm_sq_sub tau1 Wk W
  have hsum := (((hrec.add h1).add h2).add h3).add h4
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦
    (wSubproblemObj_def Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk X).symm)).congr_fderiv ?_
  rw [wSubproblemUnconstrainedEucGrad_def]
  simp only [map_add]

/-- Directional derivative of `wSubproblemObj` along the Stiefel geodesic curve
$\gamma_W^{\mathrm{St}}(\xi, s)$ at $s = 0$: for $W \in \mathrm{St}(d, m)$ and
$\xi \in T_W \mathrm{St}(d, m)$, the derivative equals
$\langle \mathrm{grad}\,g(W), \xi \rangle_{\mathrm{F}}$. -/
theorem hasDerivAt_wSubproblemObj_stiefelExpCurve {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk : Matrix (Fin d) (Fin m) ℝ)
    {W ξ : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (hξ : WeightedStiefel.IsInWeightedStiefelTangent 1 W ξ) :
    HasDerivAt
      (fun s ↦ wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
        (WeightedStiefel.stiefelExpCurve 1 W ξ s))
      ⟪wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W, ξ⟫_ℝ 0 := by
  let f := wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
  let γ := WeightedStiefel.stiefelExpCurve 1 W ξ
  let Gun := wSubproblemUnconstrainedEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W
  let g := ⟪wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W, ξ⟫_ℝ
  have hg : ⟪Gun, ξ⟫_ℝ = g := by
    rw [← WeightedStiefel.weightedFrobInner_one, WeightedStiefel.weightedFrobInner_comm
      Matrix.isSymm_one, ← WeightedStiefel.weightedFrobInner_weightedStiefelProj_right_of_tangent
      Matrix.isSymm_one hξ Gun, WeightedStiefel.weightedFrobInner_comm Matrix.isSymm_one,
      WeightedStiefel.weightedFrobInner_one,
      weightedStiefelProj_unconstrainedEucGrad_eq_wSubproblemRiemGrad
        Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk hW]
  have hf : (fun X ↦ f X - f W - ⟪Gun, X - W⟫_ℝ) =o[nhds W] (fun X ↦ X - W) := by
    have hlo := hasFDerivAt_iff_isLittleO.mp
      (hasFDerivAt_wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W)
    simp_rw [innerSL_apply_apply] at hlo
    exact hlo
  obtain ⟨hγ_cont, hγ_bigO, hγ_lo⟩ := stiefelExpCurve_deriv_spec W ξ
  have h1 : (fun s ↦ f (γ s) - f W - ⟪Gun, γ s - W⟫_ℝ) =o[nhds 0] (fun s ↦ s - 0) :=
    (hf.comp_tendsto (Metric.tendsto_nhds.mpr hγ_cont)).trans_isBigO hγ_bigO
  have h2 : (fun s ↦ ⟪Gun, γ s - W -
      @HSMul.hSMul ℝ (Matrix (Fin d) (Fin m) ℝ) (Matrix (Fin d) (Fin m) ℝ)
        (@instHSMul ℝ (Matrix (Fin d) (Fin m) ℝ) Matrix.module.toSMul) s ξ⟫_ℝ) =o[nhds 0]
      (fun s ↦ s - 0) :=
    (Asymptotics.IsBigO.of_bound ‖Gun‖
      (Filter.Eventually.of_forall fun s ↦ abs_real_inner_le_norm Gun _)).trans_isLittleO hγ_lo
  rw [hasDerivAt_iff_isLittleO]
  refine (h1.add h2).congr (fun s ↦ ?_) (fun _ ↦ rfl)
  have hsmul : ⟪Gun, @HSMul.hSMul ℝ (Matrix (Fin d) (Fin m) ℝ) (Matrix (Fin d) (Fin m) ℝ)
      (@instHSMul ℝ (Matrix (Fin d) (Fin m) ℝ) Matrix.module.toSMul) s ξ⟫_ℝ = s * g := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left s ξ Gun, conj_trivial,
      real_inner_comm Gun ξ, hg]
  have hsub2 : ⟪Gun, γ s - W -
      @HSMul.hSMul ℝ (Matrix (Fin d) (Fin m) ℝ) (Matrix (Fin d) (Fin m) ℝ)
        (@instHSMul ℝ (Matrix (Fin d) (Fin m) ℝ) Matrix.module.toSMul) s ξ⟫_ℝ =
      ⟪Gun, γ s - W⟫_ℝ - s * g := by
    rw [inner_sub_right, hsmul]
  change (f (γ s) - f W - ⟪Gun, γ s - W⟫_ℝ) +
      ⟪Gun, γ s - W - @HSMul.hSMul ℝ (Matrix (Fin d) (Fin m) ℝ) (Matrix (Fin d) (Fin m) ℝ)
        (@instHSMul ℝ (Matrix (Fin d) (Fin m) ℝ) Matrix.module.toSMul) s ξ⟫_ℝ =
    f (γ s) - f (γ 0) - (s - 0) * g
  dsimp only [γ]
  rw [hsub2, WeightedStiefel.stiefelExpCurve_zero]
  ring

/-- Feasibility of the Stiefel geodesic curve: for $W \in \mathrm{St}(d, m)$ and
$\xi \in T_W \mathrm{St}(d, m)$, $\gamma_W^{\mathrm{St}}(\xi, t) \in \mathrm{St}(d, m)$ for
all $t \in \mathbb{R}$. -/
theorem stiefelExpCurve_mem_stiefelMatrixSet {d m : ℕ}
    {W ξ : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (hξ : WeightedStiefel.IsInWeightedStiefelTangent 1 W ξ)
    (t : ℝ) :
    WeightedStiefel.stiefelExpCurve 1 W ξ t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m) := by
  have hW' : WeightedStiefel.IsWeightedStiefel 1 W :=
    (WeightedStiefel.isWeightedStiefel_one_iff_isOrthonormalCols W).mpr
      ((Matrix.mem_stiefelMatrixSet_iff).mp hW)
  exact (Matrix.mem_stiefelMatrixSet_iff).mpr
    ((WeightedStiefel.isWeightedStiefel_one_iff_isOrthonormalCols _).mp
      (WeightedStiefel.isWeightedStiefel_stiefelExpCurve Matrix.isSymm_one hW' hξ t))

end GradientsAndDifferentiability

/-! ### 3. Riemannian conjugate gradient method and Armijo line search -/

section ConjugateGradientMethod

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Conjugate gradient Fletcher–Reeves weight
$\beta^k = \|\eta^k\|_{\mathrm{F}}^2 / \|\eta^{k-1}\|_{\mathrm{F}}^2$. -/
noncomputable def grassmannCGWeight {d m : ℕ}
    (etaPrev etaCurr : Matrix (Fin d) (Fin m) ℝ) : ℝ :=
  ‖etaCurr‖ ^ 2 / ‖etaPrev‖ ^ 2

/-- Definitional unfolding of `grassmannCGWeight`. -/
theorem grassmannCGWeight_def {d m : ℕ}
    (etaPrev etaCurr : Matrix (Fin d) (Fin m) ℝ) :
    grassmannCGWeight etaPrev etaCurr = ‖etaCurr‖ ^ 2 / ‖etaPrev‖ ^ 2 := rfl

/-- Trace expression for the conjugate gradient weight:
$\beta^k = \mathrm{tr}((\eta^k)^\top \eta^k) / \mathrm{tr}((\eta^{k-1})^\top \eta^{k-1})$. -/
theorem grassmannCGWeight_eq_trace {d m : ℕ}
    (etaPrev etaCurr : Matrix (Fin d) (Fin m) ℝ) :
    grassmannCGWeight etaPrev etaCurr =
      (etaCurrᵀ * etaCurr).trace / (etaPrevᵀ * etaPrev).trace := by
  rw [grassmannCGWeight_def, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Projection-based vector transport of a tangent vector $\xi^{k-1}$ onto the tangent space at
$W^k$: $\mathcal{T}_{W^{k-1} \to W^k}(\xi^{k-1}) = \Pi_{W^k}(\xi^{k-1})$. -/
noncomputable def grassmannVectorTransport {d m : ℕ}
    (WNext xiPrev : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  WeightedStiefel.weightedStiefelProj 1 WNext xiPrev

/-- Definitional unfolding of `grassmannVectorTransport`. -/
theorem grassmannVectorTransport_def {d m : ℕ}
    (WNext xiPrev : Matrix (Fin d) (Fin m) ℝ) :
    grassmannVectorTransport WNext xiPrev =
      WeightedStiefel.weightedStiefelProj 1 WNext xiPrev := rfl

/-- Conjugate gradient search direction at $W^k$:
$\xi^k = -\eta^k + \beta^k \mathcal{T}_{W^{k-1} \to W^k}(\xi^{k-1})$. -/
noncomputable def grassmannCGSearchDir {d m : ℕ}
    (WNext etaCurr etaPrev xiPrev : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  -etaCurr + grassmannCGWeight etaPrev etaCurr • grassmannVectorTransport WNext xiPrev

/-- Definitional unfolding of `grassmannCGSearchDir`. -/
theorem grassmannCGSearchDir_def {d m : ℕ}
    (WNext etaCurr etaPrev xiPrev : Matrix (Fin d) (Fin m) ℝ) :
    grassmannCGSearchDir WNext etaCurr etaPrev xiPrev =
      -etaCurr +
        grassmannCGWeight etaPrev etaCurr • grassmannVectorTransport WNext xiPrev := rfl

/-- Tangent-space closure of the conjugate gradient search direction: when
$W^k \in \mathrm{St}(d, m)$ and $\eta^k \in T_{W^k} \mathrm{St}(d, m)$, the search direction
$\xi^k$ lies in $T_{W^k} \mathrm{St}(d, m)$. -/
theorem isInWeightedStiefelTangent_grassmannCGSearchDir {d m : ℕ}
    {WNext etaCurr : Matrix (Fin d) (Fin m) ℝ}
    (hW : WNext ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (heta : WeightedStiefel.IsInWeightedStiefelTangent 1 WNext etaCurr)
    (etaPrev xiPrev : Matrix (Fin d) (Fin m) ℝ) :
    WeightedStiefel.IsInWeightedStiefelTangent 1 WNext
      (grassmannCGSearchDir WNext etaCurr etaPrev xiPrev) := by
  have hW' : WeightedStiefel.IsWeightedStiefel 1 WNext :=
    (WeightedStiefel.isWeightedStiefel_one_iff_isOrthonormalCols WNext).mpr
      ((Matrix.mem_stiefelMatrixSet_iff).mp hW)
  have htrans : WeightedStiefel.IsInWeightedStiefelTangent 1 WNext
      (grassmannVectorTransport WNext xiPrev) := by
    rw [grassmannVectorTransport_def]
    exact WeightedStiefel.isInWeightedStiefelTangent_weightedStiefelProj
      Matrix.isSymm_one hW' xiPrev
  rw [grassmannCGSearchDir_def, ← WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff]
  exact (WeightedStiefel.weightedStiefelTangentSubmodule 1 WNext).add_mem
    ((WeightedStiefel.weightedStiefelTangentSubmodule 1 WNext).neg_mem
      ((WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff 1 WNext etaCurr).mpr heta))
    ((WeightedStiefel.weightedStiefelTangentSubmodule 1 WNext).smul_mem
      (grassmannCGWeight etaPrev etaCurr)
      ((WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff 1 WNext _).mpr htrans))

/-- Existence of an Armijo sufficient-decrease step size along the Stiefel geodesic curve:
for $W \in \mathrm{St}(d, m)$, $\xi \in T_W \mathrm{St}(d, m)$ with
$\langle \mathrm{grad}\,g(W), \xi \rangle_{\mathrm{F}} < 0$, and $0 < c < 1$, there exists
$\delta > 0$ such that every $t \in (0, \delta)$ keeps $\gamma_W^{\mathrm{St}}(\xi, t)$ on
$\mathrm{St}(d, m)$ and satisfies both the strict Armijo decrease inequality
$g(\gamma_W^{\mathrm{St}}(\xi, t)) < g(W) +
c t \langle \mathrm{grad}\,g(W), \xi \rangle_{\mathrm{F}}$ and strict objective descent
$g(\gamma_W^{\mathrm{St}}(\xi, t)) < g(W)$. -/
theorem exists_armijo_step_stiefelExpCurve {d m n : ℕ}
    (Xt : Matrix (Fin d) (Fin n) ℝ)
    (beta1 beta2 beta3 tau1 : ℝ)
    (Uk Vk Zk Wk : Matrix (Fin d) (Fin m) ℝ)
    {W ξ : Matrix (Fin d) (Fin m) ℝ}
    (hW : W ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m))
    (hξ : WeightedStiefel.IsInWeightedStiefelTangent 1 W ξ)
    (hdesc : ⟪wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W, ξ⟫_ℝ < 0)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      WeightedStiefel.stiefelExpCurve 1 W ξ t ∈ Matrix.stiefelMatrixSet (Fin d) (Fin m) ∧
        wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
            (WeightedStiefel.stiefelExpCurve 1 W ξ t) <
          wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W +
            c * t * ⟪wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W, ξ⟫_ℝ ∧
        wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
            (WeightedStiefel.stiefelExpCurve 1 W ξ t) <
          wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W := by
  let f : ℝ → ℝ := fun s ↦ wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
    (WeightedStiefel.stiefelExpCurve 1 W ξ s)
  let g : ℝ := ⟪wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W, ξ⟫_ℝ
  have hf0 : f 0 = wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W := by
    simp only [f, WeightedStiefel.stiefelExpCurve_zero]
  have hf : HasDerivAt f g 0 :=
    hasDerivAt_wSubproblemObj_stiefelExpCurve Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk hW hξ
  have hlt : g < c * g := by nlinarith
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto_slope (c * g - g) (by linarith)
  refine ⟨δ, hδpos, fun t ht ↦ ?_⟩
  refine ⟨stiefelExpCurve_mem_stiefelMatrixSet hW hξ t, ?_⟩
  have ht0 : 0 < t := ht.1
  have htdist : dist t 0 < δ := by
    simpa [Real.dist_eq, abs_of_pos ht0] using ht.2
  have hslope_dist : dist (slope f 0 t) g < c * g - g := hδ ht0.ne' htdist
  rw [Real.dist_eq, abs_lt] at hslope_dist
  have hslope : slope f 0 t < c * g := by linarith [hslope_dist.2]
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht0] at hslope
  have hft : f t < f 0 + c * t * g := by linarith
  have hct_neg : c * t * g < 0 := mul_neg_of_pos_of_neg (mul_pos hc0 ht0) hdesc
  have hft0 : f t < f 0 := by linarith
  simpa only [f, g, hf0] using And.intro hft hft0

end ConjugateGradientMethod

end Papers.arxiv_2503_23981
