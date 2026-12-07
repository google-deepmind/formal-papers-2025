module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Piu, Giuseppe Visconti, Gabriella
   Puppo, "Second-order multilane traffic flow models: from the microscopic to the macroscopic
   scale", arXiv:2509.06083 (v2), https://arxiv.org/abs/2509.06083, DOI:
   https://doi.org/10.1051/m2an/2026055. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import Papers.arxiv_2509_06083.LaneChanging

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Quasi-Linear Systems, Eigenstructure, Hyperbolicity, and Characteristic Fields

Quasi-linear $2 \times 2$ lane blocks and $2J \times 2J$ block-diagonal macroscopic systems,
eigenvalue and eigenvector matrices, hyperbolicity and anisotropy, similarity diagonalizability
with the boundary Jordan defect at $C_j = 1$, strict hyperbolicity, and Lax genuine nonlinearity
and linear degeneracy of the characteristic fields from Matteo Piu, Giuseppe Visconti, and
Gabriella Puppo, *Second-order multilane traffic flow models: from the microscopic to the
macroscopic scale* (`arXiv:2509.06083v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_06083.model1BlockMatrix`, `Papers.arxiv_2509_06083.model1BlockSource`,
  `Papers.arxiv_2509_06083.model2BlockMatrix`, `Papers.arxiv_2509_06083.model2BlockSource`,
  `Papers.arxiv_2509_06083.model1SystemMatrix`, `Papers.arxiv_2509_06083.model2SystemMatrix`,
  `Papers.arxiv_2509_06083.model1SystemMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2509_06083.model2SystemMatrix_mulVec_eq_iff`:
  upper-triangular $2 \times 2$ lane blocks $A(U_j)$, sources $B(U_j)$, $2J \times 2J$
  block-diagonal systems $\mathcal{A}(U)$ and $\mathcal{B}(U)$, and componentwise PDE equivalence.
* `Papers.arxiv_2509_06083.model1Eigenvalues`, `Papers.arxiv_2509_06083.model1Eigenmatrix`,
  `Papers.arxiv_2509_06083.model1EigenvectorMatrix`,
  `Papers.arxiv_2509_06083.model2Eigenvalues`, `Papers.arxiv_2509_06083.model2Eigenmatrix`,
  `Papers.arxiv_2509_06083.model2EigenvectorMatrix`: spectral matrices $\Lambda_j, \Psi_j,
  \Lambda, \Psi$, intertwining $A \Psi = \Psi \Lambda$, $\det \Psi_j$, and
  `Module.End.HasEigenvector` / `Module.End.HasEigenvalue` witnesses.
* `Papers.arxiv_2509_06083.charpoly_model1BlockMatrix`,
  `Papers.arxiv_2509_06083.splits_charpoly_model1BlockMatrix`,
  `Papers.arxiv_2509_06083.splits_charpoly_model1SystemMatrix`,
  `Papers.arxiv_2509_06083.splits_charpoly_model2SystemMatrix`,
  `Papers.arxiv_2509_06083.model1Eigenvalues_zero_le_one`,
  `Papers.arxiv_2509_06083.model1_anisotropy_of_laneEventProb`,
  `Papers.arxiv_2509_06083.model1_anisotropy_of_linearTransferFraction`: real characteristic
  polynomial factorizations, full $2J \times 2J$ splitting, and traffic anisotropy $\lambda_1 \le
  v_j$.
* `Papers.arxiv_2509_06083.isDiagonalizable_model1BlockMatrix_iff`,
  `Papers.arxiv_2509_06083.not_isDiagonalizable_model1BlockMatrix_one`,
  `Papers.arxiv_2509_06083.isDiagonalizable_model1SystemMatrix_of_pos_density`,
  `Papers.arxiv_2509_06083.isDiagonalizable_model2SystemMatrix`: `Matrix.IsDiagonalizable`
  characterization over $\mathbb{R}$, Jordan defect at $\rho_j \ne 0, C_j = 1$, and $2J \times 2J$
  strong hyperbolicity on the full positive-density regime $\rho_k > 0$ whenever $\mu \le
  \rho^{\max} / 2$.
* `Papers.arxiv_2509_06083.isStrictlyHyperbolicAt_model1BlockMatrix`,
  `Papers.arxiv_2509_06083.isStrictlyHyperbolicAt_model1_of_pos_density`,
  `Papers.arxiv_2509_06083.isStrictlyHyperbolicAt_model2BlockMatrix`,
  `Papers.arxiv_2509_06083.isStrictlyHyperbolicSystem_arz`,
  `Papers.arxiv_2509_06083.isStrictlyHyperbolicSystem_marz`,
  `Papers.arxiv_2509_06083.isGenuinelyNonlinearField_arzFirst`,
  `Papers.arxiv_2509_06083.isGenuinelyNonlinearField_marzFirst`,
  `Papers.arxiv_2509_06083.isLinearlyDegenerateField_arzSecond`,
  `Papers.arxiv_2509_06083.twoLane_congested_model1_strong_hyperbolicity_witness`: biorthogonal
  left/right eigenbases, strict hyperbolicity, Lax genuine nonlinearity of field 1 for both ARZ
  ($K = 0$) and MARZ ($K = l + d_s$), linear degeneracy of field 2, and a congested + free-flow
  two-lane witness.

## Source correspondence

* Strict hyperbolicity, genuine nonlinearity, and linear degeneracy (`arxiv.tex:181-182`).
* Quasi-linear $2J \times 2J$ block-diagonal systems (`arxiv.tex:628-685`).
* Eigenstructure $\Lambda, \Psi, \Lambda_j, \Psi_j$ (`arxiv.tex:699-727`).
* Proposition 1: hyperbolicity and anisotropy of Model 1 (`arxiv.tex:729-737`).

## Formalization Notes

* In `arxiv.tex:712`, the middle diagonal entry of $\Psi$ writes $\Psi_2$ instead of $\Psi_j$.
* In Proposition 1 (`arxiv.tex:731-736`), hyperbolicity of Model 1 is deduced from
  $\lambda_1, \lambda_2 \in \mathbb{R}$ (weak hyperbolicity), and the proof writes $P'(r) > 0$ on
  $[0, \rho^{\max}]$ with $C_j \in [0, 1]$. At $C_j = 1$ with $\rho_j \ne 0$, $A(U_j)$ is a
  non-diagonalizable $2 \times 2$ Jordan block (`not_isDiagonalizable_model1BlockMatrix_one`);
  strong hyperbolicity (`Matrix.IsDiagonalizable`) holds iff $\rho_j = 0$ or
  $(P'(\rho_j) \ne 0 \land C_j \ne 1)$, which holds across the full positive-density regime
  $\rho_k \in (0, \rho^{\max}]$ whenever $\mu \le \rho^{\max} / 2$ under
  $g(\rho) = 1 - 2\rho/\rho^{\max}$ since $C_j < 1$ (even when some lanes are congested with
  $\rho_k > \rho^{\max} / 2$, as the safety indicator $\rho_k < \mu$ suppresses transitions into
  congested lanes).
-/

public section

namespace Matrix
export PaperLib.Matrix (IsDiagonalizable)
end Matrix

namespace Papers.arxiv_2509_06083

open Matrix Polynomial Set PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### Quasi-linear $2 \times 2$ lane blocks and $2J \times 2J$ block-diagonal systems -/

/-- Quasi-linear $2 \times 2$ flux-like matrix block
$A(U_j) = \begin{pmatrix} v_j & \rho_j \\ 0 & v_j - \rho_j P'(\rho_j)(1 - C_j) \end{pmatrix}$
for lane $j$ in Model 1. -/
def model1BlockMatrix (ρj vj P'ρj Cj : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![vj, ρj], ![0, vj - ρj * P'ρj * (1 - Cj)]]

theorem model1BlockMatrix_def (ρj vj P'ρj Cj : ℝ) :
    model1BlockMatrix ρj vj P'ρj Cj =
      Matrix.of ![![vj, ρj], ![0, vj - ρj * P'ρj * (1 - Cj)]] := by rfl
@[simp, grind =] theorem model1BlockMatrix_apply_zero_zero (ρj vj P'ρj Cj : ℝ) :
    model1BlockMatrix ρj vj P'ρj Cj 0 0 = vj := by rfl
@[simp, grind =] theorem model1BlockMatrix_apply_zero_one (ρj vj P'ρj Cj : ℝ) :
    model1BlockMatrix ρj vj P'ρj Cj 0 1 = ρj := by rfl
@[simp, grind =] theorem model1BlockMatrix_apply_one_zero (ρj vj P'ρj Cj : ℝ) :
    model1BlockMatrix ρj vj P'ρj Cj 1 0 = 0 := by rfl
@[simp, grind =] theorem model1BlockMatrix_apply_one_one (ρj vj P'ρj Cj : ℝ) :
    model1BlockMatrix ρj vj P'ρj Cj 1 1 = vj - ρj * P'ρj * (1 - Cj) := by rfl

/-- Right-hand side balance-law source vector
$B(U_j) = (\nu S_j, \alpha (V_j(\rho_j) - v_j + R_j))^\top$ for lane $j$ in Model 1. -/
def model1BlockSource (ν α Sj Vρj vj Rj : ℝ) : Fin 2 → ℝ :=
  ![ν * Sj, α * (Vρj - vj + Rj)]

theorem model1BlockSource_def (ν α Sj Vρj vj Rj : ℝ) :
    model1BlockSource ν α Sj Vρj vj Rj = ![ν * Sj, α * (Vρj - vj + Rj)] := by rfl
@[simp, grind =] theorem model1BlockSource_apply_zero (ν α Sj Vρj vj Rj : ℝ) :
    model1BlockSource ν α Sj Vρj vj Rj 0 = ν * Sj := by rfl
@[simp, grind =] theorem model1BlockSource_apply_one (ν α Sj Vρj vj Rj : ℝ) :
    model1BlockSource ν α Sj Vρj vj Rj 1 = α * (Vρj - vj + Rj) := by rfl

/-- Quasi-linear $2 \times 2$ flux-Jacobian matrix block
$A(U_j) = \begin{pmatrix} v_j & \rho_j \\ 0 & v_j - \rho_j P'(\rho_j) \end{pmatrix}$
for lane $j$ in Model 2 (coinciding with the homogeneous Aw-Rascle-Zhang block). -/
def model2BlockMatrix (ρj vj P'ρj : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![vj, ρj], ![0, vj - ρj * P'ρj]]

theorem model2BlockMatrix_def (ρj vj P'ρj : ℝ) :
    model2BlockMatrix ρj vj P'ρj = Matrix.of ![![vj, ρj], ![0, vj - ρj * P'ρj]] := by rfl
@[simp, grind =] theorem model2BlockMatrix_apply_zero_zero (ρj vj P'ρj : ℝ) :
    model2BlockMatrix ρj vj P'ρj 0 0 = vj := by rfl
@[simp, grind =] theorem model2BlockMatrix_apply_zero_one (ρj vj P'ρj : ℝ) :
    model2BlockMatrix ρj vj P'ρj 0 1 = ρj := by rfl
@[simp, grind =] theorem model2BlockMatrix_apply_one_zero (ρj vj P'ρj : ℝ) :
    model2BlockMatrix ρj vj P'ρj 1 0 = 0 := by rfl
@[simp, grind =] theorem model2BlockMatrix_apply_one_one (ρj vj P'ρj : ℝ) :
    model2BlockMatrix ρj vj P'ρj 1 1 = vj - ρj * P'ρj := by rfl

/-- `model2BlockMatrix` is obtained from `model1BlockMatrix` by setting $C_j = 0$. -/
theorem model2BlockMatrix_eq_model1BlockMatrix_zero (ρj vj P'ρj : ℝ) :
    model2BlockMatrix ρj vj P'ρj = model1BlockMatrix ρj vj P'ρj 0 := by
  ext i k; fin_cases i <;> fin_cases k <;> simp

/-- Right-hand side non-conservative source vector
$B(U_j) = (\nu S_j, \alpha (V_j(\rho_j) - v_j) + Q_j / \rho_j -
\nu S_j (P'(\rho_j) + (v_j + P(\rho_j)) / \rho_j))^\top$ for lane $j$ in Model 2. -/
noncomputable def model2BlockSource (ν α Sj Vρj ρj vj Pρj P'ρj Qj : ℝ) : Fin 2 → ℝ :=
  ![ν * Sj, α * (Vρj - vj) + Qj / ρj - ν * Sj * (P'ρj + (vj + Pρj) / ρj)]

theorem model2BlockSource_def (ν α Sj Vρj ρj vj Pρj P'ρj Qj : ℝ) :
    model2BlockSource ν α Sj Vρj ρj vj Pρj P'ρj Qj =
      ![ν * Sj, α * (Vρj - vj) + Qj / ρj - ν * Sj * (P'ρj + (vj + Pρj) / ρj)] := by rfl
@[simp, grind =] theorem model2BlockSource_apply_zero (ν α Sj Vρj ρj vj Pρj P'ρj Qj : ℝ) :
    model2BlockSource ν α Sj Vρj ρj vj Pρj P'ρj Qj 0 = ν * Sj := by rfl
@[simp, grind =] theorem model2BlockSource_apply_one (ν α Sj Vρj ρj vj Pρj P'ρj Qj : ℝ) :
    model2BlockSource ν α Sj Vρj ρj vj Pρj P'ρj Qj 1 =
      α * (Vρj - vj) + Qj / ρj - ν * Sj * (P'ρj + (vj + Pρj) / ρj) := by rfl

/-- Every $2 \times 2$ lane matrix block in Model 1 is upper triangular. -/
theorem blockTriangular_model1BlockMatrix (ρj vj P'ρj Cj : ℝ) :
    (model1BlockMatrix ρj vj P'ρj Cj).BlockTriangular id := by
  intro i k hik; fin_cases i <;> fin_cases k <;> first | rfl | simp at hik

/-- Every $2 \times 2$ lane matrix block in Model 2 is upper triangular. -/
theorem blockTriangular_model2BlockMatrix (ρj vj P'ρj : ℝ) :
    (model2BlockMatrix ρj vj P'ρj).BlockTriangular id := by
  rw [model2BlockMatrix_eq_model1BlockMatrix_zero]
  exact blockTriangular_model1BlockMatrix ρj vj P'ρj 0

/-- Full $2J \times 2J$ block-diagonal quasi-linear system matrix $\mathcal{A}(U)$ for Model 1
across $J$ lanes, indexed by $\Sigma \_ : \mathrm{Fin}\, J, \mathrm{Fin}\, 2$. -/
noncomputable def model1SystemMatrix {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) : Matrix (Σ _ : Fin J, Fin 2) (Σ _ : Fin J, Fin 2) ℝ :=
  Matrix.blockDiagonal' fun j ↦
    model1BlockMatrix (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j)

theorem model1SystemMatrix_def {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) :
    model1SystemMatrix prob P' ρ v =
      Matrix.blockDiagonal' fun j ↦
        model1BlockMatrix (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j) := by rfl
@[simp] theorem model1SystemMatrix_apply_eq {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) (j : Fin J) (a b : Fin 2) :
    model1SystemMatrix prob P' ρ v ⟨j, a⟩ ⟨j, b⟩ =
      model1BlockMatrix (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j) a b := by
  simp [model1SystemMatrix]
@[simp] theorem model1SystemMatrix_apply_ne {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) {j k : Fin J} (a b : Fin 2) (hjk : j ≠ k) :
    model1SystemMatrix prob P' ρ v ⟨j, a⟩ ⟨k, b⟩ = 0 := by
  simp [model1SystemMatrix, Matrix.blockDiagonal'_apply', hjk]

/-- Full $2J$-component source vector $\mathcal{B}(U)$ for Model 1 across $J$ lanes. -/
noncomputable def model1SystemSource {J : ℕ} (ν α : ℝ) (prob : Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (V : Fin J → ℝ → ℝ) (ρ v : Fin J → ℝ) : (Σ _ : Fin J, Fin 2) → ℝ :=
  fun ⟨j, i⟩ ↦ model1BlockSource ν α (massSource prob A ρ j) (V j (ρ j)) (v j)
    (relaxationShift prob A V ρ j) i

@[simp, grind =] theorem model1SystemSource_apply {J : ℕ} (ν α : ℝ) (prob : Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (V : Fin J → ℝ → ℝ) (ρ v : Fin J → ℝ) (j : Fin J) (i : Fin 2) :
    model1SystemSource ν α prob A V ρ v ⟨j, i⟩ =
      model1BlockSource ν α (massSource prob A ρ j) (V j (ρ j)) (v j)
        (relaxationShift prob A V ρ j) i := by rfl

/-- Full $2J \times 2J$ block-diagonal quasi-linear system matrix $\mathcal{A}(U)$ for Model 2
across $J$ lanes, indexed by $\Sigma \_ : \mathrm{Fin}\, J, \mathrm{Fin}\, 2$. -/
def model2SystemMatrix {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ) :
    Matrix (Σ _ : Fin J, Fin 2) (Σ _ : Fin J, Fin 2) ℝ :=
  Matrix.blockDiagonal' fun j ↦ model2BlockMatrix (ρ j) (v j) (P' (ρ j))

theorem model2SystemMatrix_def {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ) :
    model2SystemMatrix P' ρ v =
      Matrix.blockDiagonal' fun j ↦ model2BlockMatrix (ρ j) (v j) (P' (ρ j)) := by rfl
@[simp] theorem model2SystemMatrix_apply_eq {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ)
    (j : Fin J) (a b : Fin 2) :
    model2SystemMatrix P' ρ v ⟨j, a⟩ ⟨j, b⟩ =
      model2BlockMatrix (ρ j) (v j) (P' (ρ j)) a b := by
  simp [model2SystemMatrix]
@[simp] theorem model2SystemMatrix_apply_ne {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ)
    {j k : Fin J} (a b : Fin 2) (hjk : j ≠ k) :
    model2SystemMatrix P' ρ v ⟨j, a⟩ ⟨k, b⟩ = 0 := by
  simp [model2SystemMatrix, Matrix.blockDiagonal'_apply', hjk]

/-- Full $2J$-component non-conservative source vector $\mathcal{B}(U)$ for Model 2 across $J$
lanes. -/
noncomputable def model2SystemSource {J : ℕ} (ν α : ℝ) (prob : Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (P P' : ℝ → ℝ) (V : Fin J → ℝ → ℝ) (ρ v : Fin J → ℝ) :
    (Σ _ : Fin J, Fin 2) → ℝ :=
  fun ⟨j, i⟩ ↦ model2BlockSource ν α (massSource prob A ρ j) (V j (ρ j)) (ρ j) (v j)
    (P (ρ j)) (P' (ρ j)) (momentumSource prob A P ρ v j) i

@[simp, grind =] theorem model2SystemSource_apply {J : ℕ} (ν α : ℝ) (prob : Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (P P' : ℝ → ℝ) (V : Fin J → ℝ → ℝ) (ρ v : Fin J → ℝ)
    (j : Fin J) (i : Fin 2) :
    model2SystemSource ν α prob A P P' V ρ v ⟨j, i⟩ =
      model2BlockSource ν α (massSource prob A ρ j) (V j (ρ j)) (ρ j) (v j)
        (P (ρ j)) (P' (ρ j)) (momentumSource prob A P ρ v j) i := by rfl

private lemma blockDiagonal'_finTwo_mulVec {J : ℕ} (M : Fin J → Matrix (Fin 2) (Fin 2) ℝ)
    (x : (Σ _ : Fin J, Fin 2) → ℝ) (j : Fin J) (i : Fin 2) :
    (Matrix.blockDiagonal' M).mulVec x ⟨j, i⟩ =
      M j i 0 * x ⟨j, 0⟩ + M j i 1 * x ⟨j, 1⟩ := by
  rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Fintype.sum_eq_single j]
  · simp [Fin.sum_univ_two]
  · intro k hkj
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne M i b hkj.symm, zero_mul]

/-- Equivalence between the $2J \times 2J$ quasi-linear system
$\partial_t U + \mathcal{A}(U)\, \partial_x U = \mathcal{B}(U)$ of Model 1 (`arxiv.tex:629-650`)
and the $2J$ lane-by-lane balance laws. -/
theorem model1SystemMatrix_mulVec_eq_iff {J : ℕ} (ν α : ℝ) (prob : Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (P' : ℝ → ℝ) (V : Fin J → ℝ → ℝ) (ρ v : Fin J → ℝ)
    (dtU dxU : (Σ _ : Fin J, Fin 2) → ℝ) :
    dtU + (model1SystemMatrix prob P' ρ v).mulVec dxU = model1SystemSource ν α prob A V ρ v ↔
      ∀ j : Fin J,
        dtU ⟨j, 0⟩ + v j * dxU ⟨j, 0⟩ + ρ j * dxU ⟨j, 1⟩ = ν * massSource prob A ρ j ∧
        dtU ⟨j, 1⟩ + (v j - ρ j * P' (ρ j) * (1 - convectiveCoupling prob j)) * dxU ⟨j, 1⟩ =
          α * (V j (ρ j) - v j + relaxationShift prob A V ρ j) := by
  simp only [funext_iff, Pi.add_apply, Sigma.forall, Fin.forall_fin_two, model1SystemMatrix_def,
    blockDiagonal'_finTwo_mulVec, model1BlockMatrix_apply_zero_zero,
    model1BlockMatrix_apply_zero_one, model1BlockMatrix_apply_one_zero,
    model1BlockMatrix_apply_one_one, model1SystemSource_apply, model1BlockSource_apply_zero,
    model1BlockSource_apply_one, zero_mul, zero_add, add_assoc]

/-- Equivalence between the $2J \times 2J$ quasi-linear system
$\partial_t U + \mathcal{A}(U)\, \partial_x U = \mathcal{B}(U)$ of Model 2 (`arxiv.tex:652-682`)
and the $2J$ lane-by-lane balance laws. -/
theorem model2SystemMatrix_mulVec_eq_iff {J : ℕ} (ν α : ℝ) (prob : Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (P P' : ℝ → ℝ) (V : Fin J → ℝ → ℝ) (ρ v : Fin J → ℝ)
    (dtU dxU : (Σ _ : Fin J, Fin 2) → ℝ) :
    dtU + (model2SystemMatrix P' ρ v).mulVec dxU = model2SystemSource ν α prob A P P' V ρ v ↔
      ∀ j : Fin J,
        dtU ⟨j, 0⟩ + v j * dxU ⟨j, 0⟩ + ρ j * dxU ⟨j, 1⟩ = ν * massSource prob A ρ j ∧
        dtU ⟨j, 1⟩ + (v j - ρ j * P' (ρ j)) * dxU ⟨j, 1⟩ =
          α * (V j (ρ j) - v j) + momentumSource prob A P ρ v j / ρ j -
            ν * massSource prob A ρ j * (P' (ρ j) + (v j + P (ρ j)) / ρ j) := by
  simp only [funext_iff, Pi.add_apply, Sigma.forall, Fin.forall_fin_two, model2SystemMatrix_def,
    blockDiagonal'_finTwo_mulVec, model2BlockMatrix_apply_zero_zero,
    model2BlockMatrix_apply_zero_one, model2BlockMatrix_apply_one_zero,
    model2BlockMatrix_apply_one_one, model2SystemSource_apply, model2BlockSource_apply_zero,
    model2BlockSource_apply_one, zero_mul, zero_add, add_assoc]

/-! ### Eigenvalues, eigenvector matrices, and spectral intertwining -/

/-- Characteristic speeds $(\lambda_1, \lambda_2) = (v_j - \rho_j P'(\rho_j)(1 - C_j), v_j)$ of
lane $j$ in Model 1. -/
def model1Eigenvalues (ρj vj P'ρj Cj : ℝ) : Fin 2 → ℝ :=
  ![vj - ρj * P'ρj * (1 - Cj), vj]

theorem model1Eigenvalues_def (ρj vj P'ρj Cj : ℝ) :
    model1Eigenvalues ρj vj P'ρj Cj = ![vj - ρj * P'ρj * (1 - Cj), vj] := by rfl
@[simp, grind =] theorem model1Eigenvalues_zero (ρj vj P'ρj Cj : ℝ) :
    model1Eigenvalues ρj vj P'ρj Cj 0 = vj - ρj * P'ρj * (1 - Cj) := by rfl
@[simp, grind =] theorem model1Eigenvalues_one (ρj vj P'ρj Cj : ℝ) :
    model1Eigenvalues ρj vj P'ρj Cj 1 = vj := by rfl

/-- Diagonal $2 \times 2$ eigenvalue matrix
$\Lambda_j = \mathrm{diag}(v_j - \rho_j P'(\rho_j)(1 - C_j), v_j)$ for lane $j$ in Model 1. -/
def model1Eigenmatrix (ρj vj P'ρj Cj : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (model1Eigenvalues ρj vj P'ρj Cj)

theorem model1Eigenmatrix_def (ρj vj P'ρj Cj : ℝ) :
    model1Eigenmatrix ρj vj P'ρj Cj = Matrix.diagonal (model1Eigenvalues ρj vj P'ρj Cj) := by rfl
@[simp, grind =] theorem model1Eigenmatrix_apply (ρj vj P'ρj Cj : ℝ) (i k : Fin 2) :
    model1Eigenmatrix ρj vj P'ρj Cj i k =
      Matrix.diagonal (model1Eigenvalues ρj vj P'ρj Cj) i k := by rfl

/-- Right-eigenvector $2 \times 2$ matrix
$\Psi_j = \begin{pmatrix} 1 & 1 \\ -P'(\rho_j)(1 - C_j) & 0 \end{pmatrix}$ for lane $j$ in
Model 1, whose columns are the right eigenvectors associated with $\lambda_1$ and $\lambda_2$. -/
def model1EigenvectorMatrix (P'ρj Cj : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![-P'ρj * (1 - Cj), 0]]

theorem model1EigenvectorMatrix_def (P'ρj Cj : ℝ) :
    model1EigenvectorMatrix P'ρj Cj = Matrix.of ![![1, 1], ![-P'ρj * (1 - Cj), 0]] := by rfl
@[simp, grind =] theorem model1EigenvectorMatrix_apply_zero_zero (P'ρj Cj : ℝ) :
    model1EigenvectorMatrix P'ρj Cj 0 0 = 1 := by rfl
@[simp, grind =] theorem model1EigenvectorMatrix_apply_zero_one (P'ρj Cj : ℝ) :
    model1EigenvectorMatrix P'ρj Cj 0 1 = 1 := by rfl
@[simp, grind =] theorem model1EigenvectorMatrix_apply_one_zero (P'ρj Cj : ℝ) :
    model1EigenvectorMatrix P'ρj Cj 1 0 = -P'ρj * (1 - Cj) := by rfl
@[simp, grind =] theorem model1EigenvectorMatrix_apply_one_one (P'ρj Cj : ℝ) :
    model1EigenvectorMatrix P'ρj Cj 1 1 = 0 := by rfl

/-- Characteristic speeds $(\lambda_1, \lambda_2) = (v_j - \rho_j P'(\rho_j), v_j)$ of lane $j$
in Model 2. -/
def model2Eigenvalues (ρj vj P'ρj : ℝ) : Fin 2 → ℝ := ![vj - ρj * P'ρj, vj]

theorem model2Eigenvalues_def (ρj vj P'ρj : ℝ) :
    model2Eigenvalues ρj vj P'ρj = ![vj - ρj * P'ρj, vj] := by rfl
@[simp, grind =] theorem model2Eigenvalues_zero (ρj vj P'ρj : ℝ) :
    model2Eigenvalues ρj vj P'ρj 0 = vj - ρj * P'ρj := by rfl
@[simp, grind =] theorem model2Eigenvalues_one (ρj vj P'ρj : ℝ) :
    model2Eigenvalues ρj vj P'ρj 1 = vj := by rfl
theorem model2Eigenvalues_eq_model1Eigenvalues_zero (ρj vj P'ρj : ℝ) :
    model2Eigenvalues ρj vj P'ρj = model1Eigenvalues ρj vj P'ρj 0 := by
  ext k; fin_cases k <;> simp

/-- Diagonal $2 \times 2$ eigenvalue matrix
$\Lambda_j = \mathrm{diag}(v_j - \rho_j P'(\rho_j), v_j)$ for lane $j$ in Model 2. -/
def model2Eigenmatrix (ρj vj P'ρj : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (model2Eigenvalues ρj vj P'ρj)

theorem model2Eigenmatrix_def (ρj vj P'ρj : ℝ) :
    model2Eigenmatrix ρj vj P'ρj = Matrix.diagonal (model2Eigenvalues ρj vj P'ρj) := by rfl
@[simp, grind =] theorem model2Eigenmatrix_apply (ρj vj P'ρj : ℝ) (i k : Fin 2) :
    model2Eigenmatrix ρj vj P'ρj i k = Matrix.diagonal (model2Eigenvalues ρj vj P'ρj) i k := by rfl
theorem model2Eigenmatrix_eq_model1Eigenmatrix_zero (ρj vj P'ρj : ℝ) :
    model2Eigenmatrix ρj vj P'ρj = model1Eigenmatrix ρj vj P'ρj 0 := by
  ext i k; fin_cases i <;> fin_cases k <;> simp

/-- Right-eigenvector $2 \times 2$ matrix
$\Psi_j = \begin{pmatrix} 1 & 1 \\ -P'(\rho_j) & 0 \end{pmatrix}$ for lane $j$ in Model 2. -/
def model2EigenvectorMatrix (P'ρj : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![-P'ρj, 0]]

theorem model2EigenvectorMatrix_def (P'ρj : ℝ) :
    model2EigenvectorMatrix P'ρj = Matrix.of ![![1, 1], ![-P'ρj, 0]] := by rfl
@[simp, grind =] theorem model2EigenvectorMatrix_apply_zero_zero (P'ρj : ℝ) :
    model2EigenvectorMatrix P'ρj 0 0 = 1 := by rfl
@[simp, grind =] theorem model2EigenvectorMatrix_apply_zero_one (P'ρj : ℝ) :
    model2EigenvectorMatrix P'ρj 0 1 = 1 := by rfl
@[simp, grind =] theorem model2EigenvectorMatrix_apply_one_zero (P'ρj : ℝ) :
    model2EigenvectorMatrix P'ρj 1 0 = -P'ρj := by rfl
@[simp, grind =] theorem model2EigenvectorMatrix_apply_one_one (P'ρj : ℝ) :
    model2EigenvectorMatrix P'ρj 1 1 = 0 := by rfl
theorem model2EigenvectorMatrix_eq_model1EigenvectorMatrix_zero (P'ρj : ℝ) :
    model2EigenvectorMatrix P'ρj = model1EigenvectorMatrix P'ρj 0 := by
  ext i k; fin_cases i <;> fin_cases k <;> simp

/-- Full $2J \times 2J$ block-diagonal eigenvalue matrix $\Lambda$ for Model 1. -/
noncomputable def model1SystemEigenmatrix {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) : Matrix (Σ _ : Fin J, Fin 2) (Σ _ : Fin J, Fin 2) ℝ :=
  Matrix.blockDiagonal' fun j ↦
    model1Eigenmatrix (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j)

theorem model1SystemEigenmatrix_def {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) :
    model1SystemEigenmatrix prob P' ρ v =
      Matrix.blockDiagonal' fun j ↦
        model1Eigenmatrix (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j) := by rfl

/-- Full $2J \times 2J$ block-diagonal eigenvector matrix $\Psi$ for Model 1. -/
noncomputable def model1SystemEigenvectors {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ : Fin J → ℝ) : Matrix (Σ _ : Fin J, Fin 2) (Σ _ : Fin J, Fin 2) ℝ :=
  Matrix.blockDiagonal' fun j ↦ model1EigenvectorMatrix (P' (ρ j)) (convectiveCoupling prob j)

theorem model1SystemEigenvectors_def {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ : Fin J → ℝ) :
    model1SystemEigenvectors prob P' ρ =
      Matrix.blockDiagonal' fun j ↦
        model1EigenvectorMatrix (P' (ρ j)) (convectiveCoupling prob j) := by rfl

/-- Full $2J \times 2J$ block-diagonal eigenvalue matrix $\Lambda$ for Model 2. -/
def model2SystemEigenmatrix {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ) :
    Matrix (Σ _ : Fin J, Fin 2) (Σ _ : Fin J, Fin 2) ℝ :=
  Matrix.blockDiagonal' fun j ↦ model2Eigenmatrix (ρ j) (v j) (P' (ρ j))

theorem model2SystemEigenmatrix_def {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ) :
    model2SystemEigenmatrix P' ρ v =
      Matrix.blockDiagonal' fun j ↦ model2Eigenmatrix (ρ j) (v j) (P' (ρ j)) := by rfl

/-- Full $2J \times 2J$ block-diagonal eigenvector matrix $\Psi$ for Model 2. -/
def model2SystemEigenvectors {J : ℕ} (P' : ℝ → ℝ) (ρ : Fin J → ℝ) :
    Matrix (Σ _ : Fin J, Fin 2) (Σ _ : Fin J, Fin 2) ℝ :=
  Matrix.blockDiagonal' fun j ↦ model2EigenvectorMatrix (P' (ρ j))

theorem model2SystemEigenvectors_def {J : ℕ} (P' : ℝ → ℝ) (ρ : Fin J → ℝ) :
    model2SystemEigenvectors P' ρ =
      Matrix.blockDiagonal' fun j ↦ model2EigenvectorMatrix (P' (ρ j)) := by rfl

/-- Spectral intertwining identity $A(U_j) \Psi_j = \Psi_j \Lambda_j$ for each $2 \times 2$ lane
block in Model 1. -/
theorem model1BlockMatrix_mul_eigenvectorMatrix (ρj vj P'ρj Cj : ℝ) :
    model1BlockMatrix ρj vj P'ρj Cj * model1EigenvectorMatrix P'ρj Cj =
      model1EigenvectorMatrix P'ρj Cj * model1Eigenmatrix ρj vj P'ρj Cj := by
  ext i k
  rw [model1Eigenmatrix_def, Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      model1BlockMatrix_apply_zero_zero, model1BlockMatrix_apply_zero_one,
      model1BlockMatrix_apply_one_zero, model1BlockMatrix_apply_one_one,
      model1EigenvectorMatrix_apply_zero_zero, model1EigenvectorMatrix_apply_zero_one,
      model1EigenvectorMatrix_apply_one_zero, model1EigenvectorMatrix_apply_one_one,
      model1Eigenvalues_zero, model1Eigenvalues_one] <;>
    ring

/-- Spectral intertwining identity $A(U_j) \Psi_j = \Psi_j \Lambda_j$ for each $2 \times 2$ lane
block in Model 2. -/
theorem model2BlockMatrix_mul_eigenvectorMatrix (ρj vj P'ρj : ℝ) :
    model2BlockMatrix ρj vj P'ρj * model2EigenvectorMatrix P'ρj =
      model2EigenvectorMatrix P'ρj * model2Eigenmatrix ρj vj P'ρj := by
  rw [model2BlockMatrix_eq_model1BlockMatrix_zero,
    model2EigenvectorMatrix_eq_model1EigenvectorMatrix_zero,
    model2Eigenmatrix_eq_model1Eigenmatrix_zero]
  exact model1BlockMatrix_mul_eigenvectorMatrix ρj vj P'ρj 0

/-- Full $2J \times 2J$ spectral intertwining identity $\mathcal{A}(U) \Psi = \Psi \Lambda$ for
Model 1. -/
theorem model1SystemMatrix_mul_eigenvectors {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) :
    model1SystemMatrix prob P' ρ v * model1SystemEigenvectors prob P' ρ =
      model1SystemEigenvectors prob P' ρ * model1SystemEigenmatrix prob P' ρ v := by
  rw [model1SystemMatrix_def, model1SystemEigenvectors_def, model1SystemEigenmatrix_def,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; funext j
  exact model1BlockMatrix_mul_eigenvectorMatrix (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j)

/-- Full $2J \times 2J$ spectral intertwining identity $\mathcal{A}(U) \Psi = \Psi \Lambda$ for
Model 2. -/
theorem model2SystemMatrix_mul_eigenvectors {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ) :
    model2SystemMatrix P' ρ v * model2SystemEigenvectors P' ρ =
      model2SystemEigenvectors P' ρ * model2SystemEigenmatrix P' ρ v := by
  rw [model2SystemMatrix_def, model2SystemEigenvectors_def, model2SystemEigenmatrix_def,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; funext j
  exact model2BlockMatrix_mul_eigenvectorMatrix (ρ j) (v j) (P' (ρ j))

/-- Determinant $\det \Psi_j = P'(\rho_j)(1 - C_j)$ of the Model 1 eigenvector matrix, vanishing
precisely when $P'(\rho_j) = 0$ or $C_j = 1$. -/
@[simp] theorem det_model1EigenvectorMatrix (P'ρj Cj : ℝ) :
    (model1EigenvectorMatrix P'ρj Cj).det = P'ρj * (1 - Cj) := by
  rw [Matrix.det_fin_two]
  simp only [model1EigenvectorMatrix_apply_zero_zero, model1EigenvectorMatrix_apply_one_one,
    model1EigenvectorMatrix_apply_zero_one, model1EigenvectorMatrix_apply_one_zero]
  ring

/-- Determinant $\det \Psi_j = P'(\rho_j)$ of the Model 2 eigenvector matrix. -/
@[simp] theorem det_model2EigenvectorMatrix (P'ρj : ℝ) :
    (model2EigenvectorMatrix P'ρj).det = P'ρj := by
  rw [model2EigenvectorMatrix_eq_model1EigenvectorMatrix_zero, det_model1EigenvectorMatrix]; ring

/-- Right eigenvectors $r_0 = (1, -P'(\rho_j)(1 - C_j))^\top$ and $r_1 = (1, 0)^\top$ (the columns
of $\Psi_j$) for lane $j$ in Model 1. -/
def model1RightEigenvectors (P'ρj Cj : ℝ) (k i : Fin 2) : ℝ :=
  model1EigenvectorMatrix P'ρj Cj i k

@[simp, grind =] theorem model1RightEigenvectors_apply (P'ρj Cj : ℝ) (k i : Fin 2) :
    model1RightEigenvectors P'ρj Cj k i = model1EigenvectorMatrix P'ρj Cj i k := by rfl

/-- Right eigenvectors $r_0 = (1, -P'(\rho_j))^\top$ and $r_1 = (1, 0)^\top$ (the columns of
$\Psi_j$) for lane $j$ in Model 2. -/
def model2RightEigenvectors (P'ρj : ℝ) (k i : Fin 2) : ℝ := model2EigenvectorMatrix P'ρj i k

@[simp, grind =] theorem model2RightEigenvectors_apply (P'ρj : ℝ) (k i : Fin 2) :
    model2RightEigenvectors P'ρj k i = model2EigenvectorMatrix P'ρj i k := by rfl
theorem model2RightEigenvectors_eq_model1RightEigenvectors_zero (P'ρj : ℝ) :
    model2RightEigenvectors P'ρj = model1RightEigenvectors P'ρj 0 := by
  ext k i; fin_cases k <;> fin_cases i <;> simp

/-- Both columns $r_0, r_1$ of $\Psi_j$ are nonzero since their first component equals $1$. -/
theorem model1RightEigenvectors_ne_zero (P'ρj Cj : ℝ) (k : Fin 2) :
    model1RightEigenvectors P'ρj Cj k ≠ 0 := by
  intro h; have h0 := congr_fun h 0; fin_cases k <;> simp at h0

/-- Exact right-eigenpair relation $A(U_j) r_k = \lambda_k r_k$ for both characteristic modes
$k \in \{0, 1\}$ in Model 1. -/
theorem isRightEigenpair_model1BlockMatrix (ρj vj P'ρj Cj : ℝ) (k : Fin 2) :
    IsRightEigenpair (model1BlockMatrix ρj vj P'ρj Cj)
      (model1Eigenvalues ρj vj P'ρj Cj k) (model1RightEigenvectors P'ρj Cj k) := by
  rw [isRightEigenpair_iff]
  refine ⟨model1RightEigenvectors_ne_zero P'ρj Cj k, ?_⟩
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      model1BlockMatrix_apply_zero_zero, model1BlockMatrix_apply_zero_one,
      model1BlockMatrix_apply_one_zero, model1BlockMatrix_apply_one_one,
      model1RightEigenvectors_apply, model1EigenvectorMatrix_apply_zero_zero,
      model1EigenvectorMatrix_apply_zero_one, model1EigenvectorMatrix_apply_one_zero,
      model1EigenvectorMatrix_apply_one_one, model1Eigenvalues_zero, model1Eigenvalues_one] <;>
    ring

/-- Exact right-eigenpair relation $A(U_j) r_k = \lambda_k r_k$ for both characteristic modes
$k \in \{0, 1\}$ in Model 2. -/
theorem isRightEigenpair_model2BlockMatrix (ρj vj P'ρj : ℝ) (k : Fin 2) :
    IsRightEigenpair (model2BlockMatrix ρj vj P'ρj)
      (model2Eigenvalues ρj vj P'ρj k) (model2RightEigenvectors P'ρj k) := by
  rw [model2BlockMatrix_eq_model1BlockMatrix_zero,
    model2Eigenvalues_eq_model1Eigenvalues_zero,
    model2RightEigenvectors_eq_model1RightEigenvectors_zero]
  exact isRightEigenpair_model1BlockMatrix ρj vj P'ρj 0 k

/-- Linear-endomorphism eigenvector property `Module.End.HasEigenvector` for
`Matrix.toLin' (model1BlockMatrix ρj vj P'ρj Cj)` at both characteristic modes $k \in \{0, 1\}$. -/
theorem hasEigenvector_model1BlockMatrix (ρj vj P'ρj Cj : ℝ) (k : Fin 2) :
    Module.End.HasEigenvector (Matrix.toLin' (model1BlockMatrix ρj vj P'ρj Cj))
      (model1Eigenvalues ρj vj P'ρj Cj k) (model1RightEigenvectors P'ρj Cj k) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact ⟨(isRightEigenpair_iff.mp (isRightEigenpair_model1BlockMatrix ρj vj P'ρj Cj k)).2,
    model1RightEigenvectors_ne_zero P'ρj Cj k⟩

/-- Both characteristic speeds $\lambda_1, \lambda_2$ are eigenvalues (`Module.End.HasEigenvalue`)
of `Matrix.toLin' (model1BlockMatrix ρj vj P'ρj Cj)`. -/
theorem hasEigenvalue_model1BlockMatrix (ρj vj P'ρj Cj : ℝ) (k : Fin 2) :
    Module.End.HasEigenvalue (Matrix.toLin' (model1BlockMatrix ρj vj P'ρj Cj))
      (model1Eigenvalues ρj vj P'ρj Cj k) :=
  Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_model1BlockMatrix ρj vj P'ρj Cj k)

/-- Linear-endomorphism eigenvector property `Module.End.HasEigenvector` for
`Matrix.toLin' (model2BlockMatrix ρj vj P'ρj)` at both characteristic modes $k \in \{0, 1\}$. -/
theorem hasEigenvector_model2BlockMatrix (ρj vj P'ρj : ℝ) (k : Fin 2) :
    Module.End.HasEigenvector (Matrix.toLin' (model2BlockMatrix ρj vj P'ρj))
      (model2Eigenvalues ρj vj P'ρj k) (model2RightEigenvectors P'ρj k) := by
  rw [model2BlockMatrix_eq_model1BlockMatrix_zero,
    model2Eigenvalues_eq_model1Eigenvalues_zero,
    model2RightEigenvectors_eq_model1RightEigenvectors_zero]
  exact hasEigenvector_model1BlockMatrix ρj vj P'ρj 0 k

/-- Both characteristic speeds $\lambda_1, \lambda_2$ are eigenvalues (`Module.End.HasEigenvalue`)
of `Matrix.toLin' (model2BlockMatrix ρj vj P'ρj)`. -/
theorem hasEigenvalue_model2BlockMatrix (ρj vj P'ρj : ℝ) (k : Fin 2) :
    Module.End.HasEigenvalue (Matrix.toLin' (model2BlockMatrix ρj vj P'ρj))
      (model2Eigenvalues ρj vj P'ρj k) :=
  Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_model2BlockMatrix ρj vj P'ρj k)

/-! ### Real characteristic polynomials, anisotropy, and strong hyperbolicity -/

/-- Exact factorization of the characteristic polynomial of `model1BlockMatrix` into linear factors
over $\mathbb{R}$: $\chi_{A(U_j)}(X) = (X - \lambda_1)(X - \lambda_2)$. -/
theorem charpoly_model1BlockMatrix (ρj vj P'ρj Cj : ℝ) :
    (model1BlockMatrix ρj vj P'ρj Cj).charpoly =
      (X - C (model1Eigenvalues ρj vj P'ρj Cj 0)) *
        (X - C (model1Eigenvalues ρj vj P'ρj Cj 1)) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [model1BlockMatrix_apply_zero_zero, model1BlockMatrix_apply_zero_one,
    model1BlockMatrix_apply_one_zero, model1BlockMatrix_apply_one_one,
    model1Eigenvalues_zero, model1Eigenvalues_one, mul_zero, sub_zero, map_add, map_mul]
  ring

/-- Weak hyperbolicity of Model 1: the characteristic polynomial of every lane block splits into
real linear factors for arbitrary parameters. -/
theorem splits_charpoly_model1BlockMatrix (ρj vj P'ρj Cj : ℝ) :
    (model1BlockMatrix ρj vj P'ρj Cj).charpoly.Splits := by
  rw [charpoly_model1BlockMatrix]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

/-- Exact factorization of the characteristic polynomial of `model2BlockMatrix`. -/
theorem charpoly_model2BlockMatrix (ρj vj P'ρj : ℝ) :
    (model2BlockMatrix ρj vj P'ρj).charpoly =
      (X - C (model2Eigenvalues ρj vj P'ρj 0)) *
        (X - C (model2Eigenvalues ρj vj P'ρj 1)) := by
  rw [model2BlockMatrix_eq_model1BlockMatrix_zero, model2Eigenvalues_eq_model1Eigenvalues_zero]
  exact charpoly_model1BlockMatrix ρj vj P'ρj 0

/-- Weak hyperbolicity of Model 2: the characteristic polynomial of every lane block splits into
real linear factors. -/
theorem splits_charpoly_model2BlockMatrix (ρj vj P'ρj : ℝ) :
    (model2BlockMatrix ρj vj P'ρj).charpoly.Splits := by
  rw [charpoly_model2BlockMatrix]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

private lemma charpoly_blockDiagonal' {J : ℕ} (M : Fin J → Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.blockDiagonal' M).charpoly = ∏ j : Fin J, (M j).charpoly := by
  have htri : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst := fun x y hxy ↦
    Matrix.blockDiagonal'_apply_ne M x.2 y.2 (ne_of_lt hxy).symm
  rw [htri.charpoly]
  have himg : Finset.univ.image (Sigma.fst : (Σ _ : Fin J, Fin 2) → Fin J) = Finset.univ := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨j, 0⟩, rfl⟩
  rw [himg]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let e : Fin 2 ≃ { x : Σ _ : Fin J, Fin 2 // x.1 = j } :=
    { toFun := fun k ↦ ⟨⟨j, k⟩, rfl⟩
      invFun := fun x ↦ x.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by rcases x with ⟨⟨i, k⟩, rfl⟩; rfl }
  have hblock : (Matrix.blockDiagonal' M).toSquareBlock Sigma.fst j = Matrix.reindex e e (M j) := by
    ext x y
    rcases x with ⟨⟨i, a⟩, rfl⟩
    rcases y with ⟨⟨i', b⟩, h⟩
    cases h
    change Matrix.blockDiagonal' M ⟨i, a⟩ ⟨i, b⟩ = M i a b
    exact Matrix.blockDiagonal'_apply_eq M i a b
  rw [hblock, Matrix.charpoly_reindex]

/-- Weak hyperbolicity of the full $2J \times 2J$ Model 1 system matrix: its characteristic
polynomial splits into real linear factors over $\mathbb{R}$. -/
theorem splits_charpoly_model1SystemMatrix {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) :
    (model1SystemMatrix prob P' ρ v).charpoly.Splits := by
  rw [model1SystemMatrix_def, charpoly_blockDiagonal']
  exact Polynomial.Splits.prod fun j _ ↦ splits_charpoly_model1BlockMatrix _ _ _ _

/-- Weak hyperbolicity of the full $2J \times 2J$ Model 2 system matrix: its characteristic
polynomial splits into real linear factors over $\mathbb{R}$. -/
theorem splits_charpoly_model2SystemMatrix {J : ℕ} (P' : ℝ → ℝ) (ρ v : Fin J → ℝ) :
    (model2SystemMatrix P' ρ v).charpoly.Splits := by
  rw [model2SystemMatrix_def, charpoly_blockDiagonal']
  exact Polynomial.Splits.prod fun j _ ↦ splits_charpoly_model2BlockMatrix _ _ _

/-- Traffic anisotropy inequality $\lambda_1 \le \lambda_2 = v_j$ for Model 1 whenever
$\rho_j \ge 0$, $P'(\rho_j) \ge 0$, and $C_j \le 1$: characteristic waves never propagate faster
than vehicles. -/
theorem model1Eigenvalues_zero_le_one {ρj : ℝ} (vj : ℝ) {P'ρj Cj : ℝ}
    (hρ : 0 ≤ ρj) (hP' : 0 ≤ P'ρj) (hC : Cj ≤ 1) :
    model1Eigenvalues ρj vj P'ρj Cj 0 ≤ model1Eigenvalues ρj vj P'ρj Cj 1 := by
  simp only [model1Eigenvalues_zero, model1Eigenvalues_one]
  linarith [mul_nonneg (mul_nonneg hρ hP') (sub_nonneg.mpr hC)]

/-- Traffic anisotropy inequality $\lambda_1 \le \lambda_2 = v_j$ for Model 2 whenever
$\rho_j \ge 0$ and $P'(\rho_j) \ge 0$. -/
theorem model2Eigenvalues_zero_le_one {ρj : ℝ} (vj : ℝ) {P'ρj : ℝ}
    (hρ : 0 ≤ ρj) (hP' : 0 ≤ P'ρj) :
    model2Eigenvalues ρj vj P'ρj 0 ≤ model2Eigenvalues ρj vj P'ρj 1 := by
  rw [model2Eigenvalues_eq_model1Eigenvalues_zero]
  exact model1Eigenvalues_zero_le_one vj hρ hP' zero_le_one

/-- Weak hyperbolicity and traffic anisotropy for Model 1 coupled to the prioritized per-lane
transition probability `laneEventProb`: whenever $\rho_j \ge 0$, $P'(\rho_j) \ge 0$, and
$g(\rho_k) \in [0, 1]$ on safe target lanes $\rho_k < \mu$, the characteristic polynomial splits
over $\mathbb{R}$ and $\lambda_1 \le v_j$. -/
theorem model1_anisotropy_of_laneEventProb {J : ℕ} {g P' : ℝ → ℝ} (η μ : ℝ)
    {ρ : Fin J → ℝ} (v : Fin J → ℝ) {j : Fin J}
    (hρ : 0 ≤ ρ j) (hP' : 0 ≤ P' (ρ j))
    (hg0 : ∀ k, ρ k < μ → 0 ≤ g (ρ k)) (hg1 : ∀ k, ρ k < μ → g (ρ k) ≤ 1) :
    let Cj := convectiveCoupling (laneEventProb g η μ ρ v j) j
    (model1BlockMatrix (ρ j) (v j) (P' (ρ j)) Cj).charpoly.Splits ∧
      model1Eigenvalues (ρ j) (v j) (P' (ρ j)) Cj 0 ≤
        model1Eigenvalues (ρ j) (v j) (P' (ρ j)) Cj 1 := by
  intro Cj
  have hCj : Cj ≤ 1 := (convectiveCoupling_laneEventProb_mem_Icc η μ v hg0 hg1 j).2
  exact ⟨splits_charpoly_model1BlockMatrix _ _ _ _, model1Eigenvalues_zero_le_one (v j) hρ hP' hCj⟩

/-- Full-domain weak hyperbolicity and traffic anisotropy for Model 1 coupled to
`linearTransferFraction` under $\mu \le \rho^{\max} / 2$ and arbitrary nonnegative densities
(including congested lanes with $\rho_k > \rho^{\max} / 2$). -/
theorem model1_anisotropy_of_linearTransferFraction {J : ℕ} {ρmax : ℝ} {P' : ℝ → ℝ}
    (η : ℝ) {μ : ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ) {j : Fin J}
    (hρmax : 0 < ρmax) (hμ : μ ≤ ρmax / 2) (hρ0 : ∀ k, 0 ≤ ρ k) (hP' : 0 ≤ P' (ρ j)) :
    let Cj := convectiveCoupling (laneEventProb (linearTransferFraction ρmax) η μ ρ v j) j
    (model1BlockMatrix (ρ j) (v j) (P' (ρ j)) Cj).charpoly.Splits ∧
      model1Eigenvalues (ρ j) (v j) (P' (ρ j)) Cj 0 ≤
        model1Eigenvalues (ρ j) (v j) (P' (ρ j)) Cj 1 := by
  exact model1_anisotropy_of_laneEventProb η μ v (hρ0 j) hP'
    (fun _ hk ↦ linearTransferFraction_nonneg_of_lt hρmax hμ hk)
    (fun k _ ↦ linearTransferFraction_le_one hρmax (hρ0 k))

/-- Sharp characterization of real diagonalizability (`Matrix.IsDiagonalizable`) for the Model 1
lane block: $A(U_j)$ is diagonalizable over $\mathbb{R}$ if and only if either $\rho_j = 0$
(scalar matrix $v_j I_2$) or both $P'(\rho_j) \ne 0$ and $C_j \ne 1$ (distinct eigenvalues). -/
theorem isDiagonalizable_model1BlockMatrix_iff (ρj vj P'ρj Cj : ℝ) :
    (model1BlockMatrix ρj vj P'ρj Cj).IsDiagonalizable ↔
      ρj = 0 ∨ (P'ρj ≠ 0 ∧ Cj ≠ 1) := by
  constructor
  · intro hdiag
    by_cases hρ : ρj = 0
    · exact Or.inl hρ
    · right; by_contra hnot
      have hzero : P'ρj * (1 - Cj) = 0 := by
        by_cases hP' : P'ρj = 0
        · simp [hP']
        · simp [not_ne_iff.mp fun hCne ↦ hnot ⟨hP', hCne⟩]
      let N : Matrix (Fin 2) (Fin 2) ℝ :=
        model1BlockMatrix ρj vj P'ρj Cj - vj • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hN_diag : N.IsDiagonalizable :=
        (PaperLib.Matrix.isDiagonalizable_sub_smul_one_iff _ vj).mpr hdiag
      have hN00 : N 0 0 = 0 := by simp [N]
      have hN10 : N 1 0 = 0 := by simp [N]
      have hN11 : N 1 1 = 0 := by
        change (vj - ρj * P'ρj * (1 - Cj)) - vj * 1 = 0
        rw [mul_assoc, hzero, mul_zero, sub_zero, mul_one, sub_self]
      have hN_sq : N ^ 2 = 0 := by
        rw [sq]; ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
        fin_cases i <;> fin_cases k <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, hN00, hN10, hN11, mul_zero, zero_mul,
            add_zero]
      have hN_zero : N = 0 := hN_diag.eq_zero_of_isNilpotent ⟨2, hN_sq⟩
      have hN01 : N 0 1 = ρj := by simp [N]
      rw [hN_zero, Matrix.zero_apply] at hN01
      exact hρ hN01.symm
  · rintro (rfl | ⟨hP', hC⟩)
    · have hsc : model1BlockMatrix 0 vj P'ρj Cj = Matrix.scalar (Fin 2) vj := by
        ext i k; fin_cases i <;> fin_cases k <;> simp
      rw [hsc]; exact PaperLib.Matrix.isDiagonalizable_scalar vj
    · rw [PaperLib.Matrix.isDiagonalizable_iff_exists_isUnit_det]
      have hdet : (model1EigenvectorMatrix P'ρj Cj).det ≠ 0 := by
        rw [det_model1EigenvectorMatrix]; exact mul_ne_zero hP' (sub_ne_zero.mpr (Ne.symm hC))
      exact ⟨model1EigenvectorMatrix P'ρj Cj, model1Eigenvalues ρj vj P'ρj Cj,
        hdet.isUnit, model1BlockMatrix_mul_eigenvectorMatrix ρj vj P'ρj Cj⟩

/-- Boundary Jordan defect of Model 1: at $C_j = 1$ and $\rho_j \ne 0$, the lane block
$A(U_j) = \begin{pmatrix} v_j & \rho_j \\ 0 & v_j \end{pmatrix}$ is not diagonalizable. -/
theorem not_isDiagonalizable_model1BlockMatrix_one {ρj : ℝ} (vj P'ρj : ℝ) (hρ : ρj ≠ 0) :
    ¬ (model1BlockMatrix ρj vj P'ρj 1).IsDiagonalizable := by
  rw [isDiagonalizable_model1BlockMatrix_iff]
  rintro (h0 | ⟨_, h1⟩) <;> [exact hρ h0; exact h1 rfl]

/-- Sharp characterization of real diagonalizability (`Matrix.IsDiagonalizable`) for the Model 2
lane block: $A(U_j)$ is diagonalizable if and only if $\rho_j = 0$ or $P'(\rho_j) \ne 0$. -/
theorem isDiagonalizable_model2BlockMatrix_iff (ρj vj P'ρj : ℝ) :
    (model2BlockMatrix ρj vj P'ρj).IsDiagonalizable ↔ ρj = 0 ∨ P'ρj ≠ 0 := by
  rw [model2BlockMatrix_eq_model1BlockMatrix_zero, isDiagonalizable_model1BlockMatrix_iff]; simp

/-- Necessary and sufficient condition for diagonalizability of the full $2J \times 2J$ Model 1
system matrix $\mathcal{A}(U)$. -/
theorem isDiagonalizable_model1SystemMatrix_iff {J : ℕ} (prob : Fin J → Fin J → ℝ) (P' : ℝ → ℝ)
    (ρ v : Fin J → ℝ) :
    (model1SystemMatrix prob P' ρ v).IsDiagonalizable ↔
      ∀ j : Fin J, ρ j = 0 ∨ (P' (ρ j) ≠ 0 ∧ convectiveCoupling prob j ≠ 1) := by
  rw [model1SystemMatrix_def, PaperLib.Matrix.isDiagonalizable_blockDiagonal'_iff]
  exact forall_congr' fun j ↦
    isDiagonalizable_model1BlockMatrix_iff (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j)

private lemma convectiveCoupling_syncLaneChangeProb_le {J : ℕ} (g : ℝ → ℝ) (η μ : ℝ)
    (ρ v : Fin J → ℝ) (j : Fin J) :
    convectiveCoupling (syncLaneChangeProb g η μ ρ v) j ≤
      convectiveCoupling (laneEventProb g η μ ρ v j) j := by
  rw [convectiveCoupling_apply, convectiveCoupling_apply]
  exact Finset.sum_le_sum fun j' _ ↦ add_le_add
    (by rw [syncLaneChangeProb_apply]; exact min_le_right _ _)
    (by rw [syncLaneChangeProb_apply]; exact min_le_left _ _)

/-- Strong hyperbolicity (`Matrix.IsDiagonalizable`) of the full $2J \times 2J$ Model 1 system
matrix under `syncLaneChangeProb` and `linearTransferFraction` on arbitrary positive densities
$\rho_k > 0$ (including congested lanes $\rho_k > \rho^{\max} / 2$) whenever $\mu \le \rho^{\max} /
2$
and $P'(\rho_k) > 0$. -/
theorem isDiagonalizable_model1SystemMatrix_of_pos_density {J : ℕ} {ρmax : ℝ} (η : ℝ) {μ : ℝ}
    {P' : ℝ → ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ)
    (hρmax : 0 < ρmax) (hρ_pos : ∀ k, 0 < ρ k) (hμ : μ ≤ ρmax / 2)
    (hP' : ∀ k, 0 < P' (ρ k)) :
    Matrix.IsDiagonalizable
      (model1SystemMatrix (syncLaneChangeProb (linearTransferFraction ρmax) η μ ρ v) P' ρ v) := by
  rw [isDiagonalizable_model1SystemMatrix_iff]
  intro j; right; refine ⟨(hP' j).ne', ?_⟩
  exact (lt_of_le_of_lt
    (convectiveCoupling_syncLaneChangeProb_le (linearTransferFraction ρmax) η μ ρ v j)
    (convectiveCoupling_laneEventProb_linearTransferFraction_lt_one η v hρmax hμ hρ_pos j)).ne

/-- Strong hyperbolicity (`Matrix.IsDiagonalizable`) of the $2J \times 2J$ block-diagonal Model 1
system formed directly with per-lane `laneEventProb` and `linearTransferFraction` on arbitrary
positive densities $\rho_k > 0$ (including congested lanes $\rho_k > \rho^{\max} / 2$) whenever
$\mu \le \rho^{\max} / 2$ and $P'(\rho_k) > 0$. -/
theorem isDiagonalizable_blockDiagonal_model1_laneEventProb_of_pos_density {J : ℕ} {ρmax : ℝ}
    (η : ℝ) {μ : ℝ} {P' : ℝ → ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ)
    (hρmax : 0 < ρmax) (hρ_pos : ∀ k, 0 < ρ k) (hμ : μ ≤ ρmax / 2)
    (hP' : ∀ k, 0 < P' (ρ k)) :
    Matrix.IsDiagonalizable (Matrix.blockDiagonal' fun j : Fin J ↦
      model1BlockMatrix (ρ j) (v j) (P' (ρ j))
        (convectiveCoupling (laneEventProb (linearTransferFraction ρmax) η μ ρ v j) j)) := by
  rw [PaperLib.Matrix.isDiagonalizable_blockDiagonal'_iff]
  intro j; rw [isDiagonalizable_model1BlockMatrix_iff]; right
  exact ⟨(hP' j).ne',
    (convectiveCoupling_laneEventProb_linearTransferFraction_lt_one η v hρmax hμ hρ_pos j).ne⟩

/-- Strong hyperbolicity (`Matrix.IsDiagonalizable`) of the full $2J \times 2J$ Model 2 system
matrix whenever in every lane $j$ either $\rho_j = 0$ or $P'(\rho_j) \ne 0$ (independent of
$C_j$). -/
theorem isDiagonalizable_model2SystemMatrix {J : ℕ} {P' : ℝ → ℝ} {ρ : Fin J → ℝ}
    (v : Fin J → ℝ) (h : ∀ j : Fin J, ρ j = 0 ∨ P' (ρ j) ≠ 0) :
    (model2SystemMatrix P' ρ v).IsDiagonalizable := by
  rw [model2SystemMatrix_def, PaperLib.Matrix.isDiagonalizable_blockDiagonal'_iff]
  exact fun j ↦ (isDiagonalizable_model2BlockMatrix_iff (ρ j) (v j) (P' (ρ j))).mpr (h j)

/-! ### Biorthogonal left eigenvectors and strict hyperbolicity -/

/-- Normalized left eigenvectors $l_0 = (0, -1 / (P'(\rho_j)(1 - C_j)))^\top$ and
$l_1 = (1, 1 / (P'(\rho_j)(1 - C_j)))^\top$ for lane $j$ in Model 1, dual to
`model1RightEigenvectors`. -/
noncomputable def model1LeftEigenvectors (P'ρj Cj : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![0, -1 / (P'ρj * (1 - Cj))], ![1, 1 / (P'ρj * (1 - Cj))]]

@[simp, grind =] theorem model1LeftEigenvectors_zero_zero (P'ρj Cj : ℝ) :
    model1LeftEigenvectors P'ρj Cj 0 0 = 0 := by rfl
@[simp, grind =] theorem model1LeftEigenvectors_zero_one (P'ρj Cj : ℝ) :
    model1LeftEigenvectors P'ρj Cj 0 1 = -1 / (P'ρj * (1 - Cj)) := by rfl
@[simp, grind =] theorem model1LeftEigenvectors_one_zero (P'ρj Cj : ℝ) :
    model1LeftEigenvectors P'ρj Cj 1 0 = 1 := by rfl
@[simp, grind =] theorem model1LeftEigenvectors_one_one (P'ρj Cj : ℝ) :
    model1LeftEigenvectors P'ρj Cj 1 1 = 1 / (P'ρj * (1 - Cj)) := by rfl

/-- Normalized left eigenvectors $l_0 = (0, -1 / P'(\rho_j))^\top$ and
$l_1 = (1, 1 / P'(\rho_j))^\top$ for lane $j$ in Model 2. -/
noncomputable def model2LeftEigenvectors (P'ρj : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![0, -1 / P'ρj], ![1, 1 / P'ρj]]

@[simp, grind =] theorem model2LeftEigenvectors_zero_zero (P'ρj : ℝ) :
    model2LeftEigenvectors P'ρj 0 0 = 0 := by rfl
@[simp, grind =] theorem model2LeftEigenvectors_zero_one (P'ρj : ℝ) :
    model2LeftEigenvectors P'ρj 0 1 = -1 / P'ρj := by rfl
@[simp, grind =] theorem model2LeftEigenvectors_one_zero (P'ρj : ℝ) :
    model2LeftEigenvectors P'ρj 1 0 = 1 := by rfl
@[simp, grind =] theorem model2LeftEigenvectors_one_one (P'ρj : ℝ) :
    model2LeftEigenvectors P'ρj 1 1 = 1 / P'ρj := by rfl
theorem model2LeftEigenvectors_eq_model1LeftEigenvectors_zero (P'ρj : ℝ) :
    model2LeftEigenvectors P'ρj = model1LeftEigenvectors P'ρj 0 := by
  ext k i; fin_cases k <;> fin_cases i <;> simp

/-- Exact left-eigenpair relation $l_k^\top A(U_j) = \lambda_k l_k^\top$ for Model 1 whenever
$P'(\rho_j) \ne 0$ and $C_j \ne 1$. -/
theorem isLeftEigenpair_model1BlockMatrix (ρj vj : ℝ) {P'ρj Cj : ℝ}
    (hP' : P'ρj ≠ 0) (hC : Cj ≠ 1) (k : Fin 2) :
    IsLeftEigenpair (model1BlockMatrix ρj vj P'ρj Cj)
      (model1Eigenvalues ρj vj P'ρj Cj k) (model1LeftEigenvectors P'ρj Cj k) := by
  have hδ : P'ρj * (1 - Cj) ≠ 0 := mul_ne_zero hP' (sub_ne_zero.mpr (Ne.symm hC))
  rw [isLeftEigenpair_iff]
  refine ⟨?_, ?_⟩
  · intro h0
    fin_cases k
    · have h1 := congr_fun h0 1
      simp only [Fin.zero_eta, Fin.isValue, model1LeftEigenvectors_zero_one, Pi.zero_apply] at h1
      exact div_ne_zero (by norm_num) hδ h1
    · have h0' := congr_fun h0 0
      simp only [Fin.mk_one, Fin.isValue, model1LeftEigenvectors_one_zero, Pi.zero_apply] at h0'
      norm_num at h0'
  · ext i
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
        model1BlockMatrix_apply_zero_zero, model1BlockMatrix_apply_zero_one,
        model1BlockMatrix_apply_one_zero, model1BlockMatrix_apply_one_one,
        model1LeftEigenvectors_zero_zero, model1LeftEigenvectors_zero_one,
        model1LeftEigenvectors_one_zero, model1LeftEigenvectors_one_one,
        model1Eigenvalues_zero, model1Eigenvalues_one]
    · ring
    · ring
    · ring
    · field_simp [hδ]; ring

/-- Pointwise strict hyperbolicity (`TauCeti.PDE.HyperbolicGTV.IsStrictlyHyperbolicAt`) of the
Model 1 lane block whenever $\rho_j > 0$, $P'(\rho_j) > 0$, and $C_j < 1$: $\lambda_1 < \lambda_2$
with biorthogonal normalized left and right eigenvectors ($l_i \cdot r_i = 1$). -/
theorem isStrictlyHyperbolicAt_model1BlockMatrix {ρj : ℝ} (vj : ℝ) {P'ρj Cj : ℝ}
    (hρ : 0 < ρj) (hP' : 0 < P'ρj) (hC : Cj < 1) :
    IsStrictlyHyperbolicAt (model1BlockMatrix ρj vj P'ρj Cj)
      (model1Eigenvalues ρj vj P'ρj Cj)
      (model1LeftEigenvectors P'ρj Cj) (model1RightEigenvectors P'ρj Cj) := by
  have hδ_pos : 0 < P'ρj * (1 - Cj) := mul_pos hP' (sub_pos.mpr hC)
  have hδ : P'ρj * (1 - Cj) ≠ 0 := hδ_pos.ne'
  rw [isStrictlyHyperbolicAt_iff]
  refine ⟨?_, fun i ↦ isLeftEigenpair_model1BlockMatrix ρj vj hP'.ne' hC.ne i,
    fun i ↦ isRightEigenpair_model1BlockMatrix ρj vj P'ρj Cj i, fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · simp at hab
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
        model1Eigenvalues_zero, model1Eigenvalues_one]
      linarith [mul_pos hρ hδ_pos]
    · simp at hab
    · simp at hab
  · rw [dotProduct, Fin.sum_univ_two]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
        model1LeftEigenvectors_zero_zero, model1LeftEigenvectors_zero_one,
        model1LeftEigenvectors_one_zero, model1LeftEigenvectors_one_one,
        model1RightEigenvectors_apply, model1EigenvectorMatrix_apply_zero_zero,
        model1EigenvectorMatrix_apply_zero_one, model1EigenvectorMatrix_apply_one_zero,
        model1EigenvectorMatrix_apply_one_one]
    · field_simp [hδ]; ring
    · ring

/-- Pointwise strict hyperbolicity (`TauCeti.PDE.HyperbolicGTV.IsStrictlyHyperbolicAt`) of the
Model 1 lane block with `syncLaneChangeProb` and `linearTransferFraction` on arbitrary positive
densities $\rho_k > 0$ (including congested lanes $\rho_k > \rho^{\max} / 2$) whenever
$\mu \le \rho^{\max} / 2$ and $P'(\rho_j) > 0$. -/
theorem isStrictlyHyperbolicAt_model1_of_pos_density {J : ℕ} {ρmax : ℝ} (η : ℝ) {μ : ℝ}
    {P' : ℝ → ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ) {j : Fin J}
    (hρmax : 0 < ρmax) (hμ : μ ≤ ρmax / 2) (hρ_pos : ∀ k, 0 < ρ k) (hP' : 0 < P' (ρ j)) :
    let Cj := convectiveCoupling (syncLaneChangeProb (linearTransferFraction ρmax) η μ ρ v) j
    IsStrictlyHyperbolicAt (model1BlockMatrix (ρ j) (v j) (P' (ρ j)) Cj)
      (model1Eigenvalues (ρ j) (v j) (P' (ρ j)) Cj)
      (model1LeftEigenvectors (P' (ρ j)) Cj)
      (model1RightEigenvectors (P' (ρ j)) Cj) := by
  intro Cj
  have hlt : Cj < 1 := lt_of_le_of_lt
    (convectiveCoupling_syncLaneChangeProb_le (linearTransferFraction ρmax) η μ ρ v j)
    (convectiveCoupling_laneEventProb_linearTransferFraction_lt_one η v hρmax hμ hρ_pos j)
  exact isStrictlyHyperbolicAt_model1BlockMatrix (v j) (hρ_pos j) hP' hlt

/-- Pointwise strict hyperbolicity (`TauCeti.PDE.HyperbolicGTV.IsStrictlyHyperbolicAt`) of the
Model 1 lane block with `laneEventProb` and `linearTransferFraction` on arbitrary positive
densities $\rho_k > 0$ (including congested lanes $\rho_k > \rho^{\max} / 2$) whenever
$\mu \le \rho^{\max} / 2$ and $P'(\rho_j) > 0$. -/
theorem isStrictlyHyperbolicAt_model1_laneEventProb_of_pos_density {J : ℕ} {ρmax : ℝ}
    (η : ℝ) {μ : ℝ} {P' : ℝ → ℝ} {ρ : Fin J → ℝ} (v : Fin J → ℝ) {j : Fin J}
    (hρmax : 0 < ρmax) (hμ : μ ≤ ρmax / 2) (hρ_pos : ∀ k, 0 < ρ k) (hP' : 0 < P' (ρ j)) :
    let Cj := convectiveCoupling (laneEventProb (linearTransferFraction ρmax) η μ ρ v j) j
    IsStrictlyHyperbolicAt (model1BlockMatrix (ρ j) (v j) (P' (ρ j)) Cj)
      (model1Eigenvalues (ρ j) (v j) (P' (ρ j)) Cj)
      (model1LeftEigenvectors (P' (ρ j)) Cj)
      (model1RightEigenvectors (P' (ρ j)) Cj) := by
  intro Cj
  exact isStrictlyHyperbolicAt_model1BlockMatrix (v j) (hρ_pos j) hP'
    (convectiveCoupling_laneEventProb_linearTransferFraction_lt_one η v hρmax hμ hρ_pos j)

/-- Pointwise strict hyperbolicity (`TauCeti.PDE.HyperbolicGTV.IsStrictlyHyperbolicAt`) of the
Model 2 lane block whenever $\rho_j > 0$ and $P'(\rho_j) > 0$. -/
theorem isStrictlyHyperbolicAt_model2BlockMatrix {ρj : ℝ} (vj : ℝ) {P'ρj : ℝ}
    (hρ : 0 < ρj) (hP' : 0 < P'ρj) :
    IsStrictlyHyperbolicAt (model2BlockMatrix ρj vj P'ρj)
      (model2Eigenvalues ρj vj P'ρj)
      (model2LeftEigenvectors P'ρj) (model2RightEigenvectors P'ρj) := by
  rw [model2BlockMatrix_eq_model1BlockMatrix_zero, model2Eigenvalues_eq_model1Eigenvalues_zero,
    model2LeftEigenvectors_eq_model1LeftEigenvectors_zero,
    model2RightEigenvectors_eq_model1RightEigenvectors_zero]
  exact isStrictlyHyperbolicAt_model1BlockMatrix vj hρ hP' zero_lt_one

/-- System-level strict hyperbolicity (`TauCeti.PDE.HyperbolicGTV.IsStrictlyHyperbolicSystem`) of
the classical Aw-Rascle-Zhang / Model 2 homogeneous block on $\{u \in \mathbb{R}^2 \mid u_0 > 0\}$
for $\beta > 0$ and $l + d_s > 0$. -/
theorem isStrictlyHyperbolicSystem_arz {β l ds γ : ℝ} (hβ : 0 < β) (hlds : 0 < l + ds) :
    IsStrictlyHyperbolicSystem
      (fun u : Fin 2 → ℝ ↦ model2BlockMatrix (u 0) (u 1) (arzPressureDeriv β l ds γ (u 0)))
      (fun u : Fin 2 → ℝ ↦ model2Eigenvalues (u 0) (u 1) (arzPressureDeriv β l ds γ (u 0)))
      (fun u : Fin 2 → ℝ ↦ model2LeftEigenvectors (arzPressureDeriv β l ds γ (u 0)))
      (fun u : Fin 2 → ℝ ↦ model2RightEigenvectors (arzPressureDeriv β l ds γ (u 0)))
      {u : Fin 2 → ℝ | 0 < u 0} := by
  rw [isStrictlyHyperbolicSystem_iff]
  exact fun u hu ↦
    isStrictlyHyperbolicAt_model2BlockMatrix (u 1) hu (arzPressureDeriv_pos hβ hlds hu)

/-- System-level strict hyperbolicity (`TauCeti.PDE.HyperbolicGTV.IsStrictlyHyperbolicSystem`) of
the modified Aw-Rascle-Zhang (MARZ, $K = l + d_s$) block on
$\{u \in \mathbb{R}^2 \mid 0 < u_0 < \rho^{\max}\}$ for $\beta > 0$ and $l + d_s > 0$. -/
theorem isStrictlyHyperbolicSystem_marz {β l ds γ ρmax : ℝ}
    (hβ : 0 < β) (hlds : 0 < l + ds) :
    IsStrictlyHyperbolicSystem
      (fun u : Fin 2 → ℝ ↦
        model2BlockMatrix (u 0) (u 1) (marzPressureDeriv β l ds γ ρmax (u 0)))
      (fun u : Fin 2 → ℝ ↦
        model2Eigenvalues (u 0) (u 1) (marzPressureDeriv β l ds γ ρmax (u 0)))
      (fun u : Fin 2 → ℝ ↦ model2LeftEigenvectors (marzPressureDeriv β l ds γ ρmax (u 0)))
      (fun u : Fin 2 → ℝ ↦ model2RightEigenvectors (marzPressureDeriv β l ds γ ρmax (u 0)))
      {u : Fin 2 → ℝ | 0 < u 0 ∧ u 0 < ρmax} := by
  rw [isStrictlyHyperbolicSystem_iff]
  exact fun u hu ↦
    isStrictlyHyperbolicAt_model2BlockMatrix (u 1) hu.1
      (marzPressureDeriv_pos hβ hlds hu.1 hu.2)

/-! ### Lax genuine nonlinearity and linear degeneracy of the characteristic fields -/

/-- First (slower) characteristic eigenvalue field $\lambda_1(\rho, v) = v - \rho P'(\rho)$ of the
classical ARZ / Model 2 block on state vectors $u = (\rho, v) \in \mathbb{R}^2$. -/
noncomputable def arzFirstEigenvalue (β l ds γ : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  model2Eigenvalues (u 0) (u 1) (arzPressureDeriv β l ds γ (u 0)) 0

@[simp, grind =] theorem arzFirstEigenvalue_apply (β l ds γ : ℝ) (u : Fin 2 → ℝ) :
    arzFirstEigenvalue β l ds γ u = u 1 - u 0 * arzPressureDeriv β l ds γ (u 0) := by
  simp [arzFirstEigenvalue]

/-- First characteristic right-eigenvector field $r_1(\rho, v) = (1, -P'(\rho))^\top$ of the
classical ARZ / Model 2 block on state vectors $u = (\rho, v) \in \mathbb{R}^2$. -/
noncomputable def arzFirstEigenvector (β l ds γ : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  model2RightEigenvectors (arzPressureDeriv β l ds γ (u 0)) 0

@[simp, grind =] theorem arzFirstEigenvector_zero (β l ds γ : ℝ) (u : Fin 2 → ℝ) :
    arzFirstEigenvector β l ds γ u 0 = 1 := by simp [arzFirstEigenvector]
@[simp, grind =] theorem arzFirstEigenvector_one (β l ds γ : ℝ) (u : Fin 2 → ℝ) :
    arzFirstEigenvector β l ds γ u 1 = -arzPressureDeriv β l ds γ (u 0) := by
  simp [arzFirstEigenvector]

/-- Second (faster) characteristic eigenvalue field $\lambda_2(\rho, v) = v$ of the ARZ / Model 1
and Model 2 blocks on state vectors $u = (\rho, v) \in \mathbb{R}^2$. -/
def arzSecondEigenvalue (u : Fin 2 → ℝ) : ℝ := u 1

@[simp, grind =] theorem arzSecondEigenvalue_apply (u : Fin 2 → ℝ) :
    arzSecondEigenvalue u = u 1 := by rfl

/-- Second characteristic right-eigenvector field $r_2(\rho, v) = (1, 0)^\top$ associated with
contact discontinuities propagating at speed $\lambda_2 = v$. -/
def arzSecondEigenvector (_ : Fin 2 → ℝ) : Fin 2 → ℝ := ![1, 0]

@[simp, grind =] theorem arzSecondEigenvector_zero (u : Fin 2 → ℝ) :
    arzSecondEigenvector u 0 = 1 := by rfl
@[simp, grind =] theorem arzSecondEigenvector_one (u : Fin 2 → ℝ) :
    arzSecondEigenvector u 1 = 0 := by rfl

/-- Exact Fréchet derivative of `arzFirstEigenvalue` at any positive-density state $u$ ($u_0 > 0$).
-/
theorem hasFDerivAt_arzFirstEigenvalue (β l ds γ : ℝ) {u : Fin 2 → ℝ} (hu : 0 < u 0) :
    HasFDerivAt (arzFirstEigenvalue β l ds γ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
        (γ * arzPressureDeriv β l ds γ (u 0)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u := by
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have h0 : HasDerivAt (fun r : ℝ ↦ r * arzPressureDeriv β l ds γ r)
      (γ * arzPressureDeriv β l ds γ (π₀ u)) (π₀ u) :=
    hasDerivAt_mul_arzPressureDeriv hu
  have hmul : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * arzPressureDeriv β l ds γ (w 0))
      ((γ * arzPressureDeriv β l ds γ (u 0)) • π₀) u :=
    h0.comp_hasFDerivAt u π₀.hasFDerivAt
  have hsub : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 - w 0 * arzPressureDeriv β l ds γ (w 0))
      (π₁ - (γ * arzPressureDeriv β l ds γ (u 0)) • π₀) u :=
    π₁.hasFDerivAt.sub hmul
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (arzFirstEigenvalue_apply β l ds γ w).symm)

/-- Directional derivative identity $D\lambda_1(u)\, r_1(u) = -(\gamma + 1) P'(\rho)$ along the
first characteristic field at any positive-density state $u_0 > 0$. -/
theorem fderiv_arzFirstEigenvalue_apply_eigenvector (β l ds γ : ℝ) {u : Fin 2 → ℝ}
    (hu : 0 < u 0) :
    fderiv ℝ (arzFirstEigenvalue β l ds γ) u (arzFirstEigenvector β l ds γ u) =
      -(γ + 1) * arzPressureDeriv β l ds γ (u 0) := by
  rw [(hasFDerivAt_arzFirstEigenvalue β l ds γ hu).fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, arzFirstEigenvector_one, arzFirstEigenvector_zero,
    smul_eq_mul]
  ring

/-- Lax genuine nonlinearity (`TauCeti.PDE.HyperbolicGTV.IsGenuinelyNonlinearField`) of the slower
characteristic field $(\lambda_1, r_1)$ on $\{u \in \mathbb{R}^2 \mid u_0 > 0\}$ for $\beta > 0$,
$l + d_s > 0$, and $\gamma > 0$. -/
theorem isGenuinelyNonlinearField_arzFirst {β l ds γ : ℝ}
    (hβ : 0 < β) (hlds : 0 < l + ds) (hγ : 0 < γ) :
    IsGenuinelyNonlinearField (arzFirstEigenvalue β l ds γ) (arzFirstEigenvector β l ds γ)
      {u : Fin 2 → ℝ | 0 < u 0} := by
  rw [isGenuinelyNonlinearField_iff]
  intro u hu
  refine ⟨(hasFDerivAt_arzFirstEigenvalue β l ds γ hu).differentiableAt, ?_⟩
  rw [fderiv_arzFirstEigenvalue_apply_eigenvector β l ds γ hu]
  have hP' : 0 < arzPressureDeriv β l ds γ (u 0) := arzPressureDeriv_pos hβ hlds hu
  have hneg : -(γ + 1) * arzPressureDeriv β l ds γ (u 0) < 0 := by nlinarith
  exact hneg.ne

/-- First (slower) characteristic eigenvalue field $\lambda_1(\rho, v) = v - \rho P'(\rho)$ of the
modified ARZ (MARZ, $K = l + d_s$) block on state vectors $u = (\rho, v)$. -/
noncomputable def marzFirstEigenvalue (β l ds γ ρmax : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  model2Eigenvalues (u 0) (u 1) (marzPressureDeriv β l ds γ ρmax (u 0)) 0

@[simp, grind =] theorem marzFirstEigenvalue_apply (β l ds γ ρmax : ℝ) (u : Fin 2 → ℝ) :
    marzFirstEigenvalue β l ds γ ρmax u =
      u 1 - u 0 * marzPressureDeriv β l ds γ ρmax (u 0) := by
  simp [marzFirstEigenvalue]

/-- First characteristic right-eigenvector field $r_1(\rho, v) = (1, -P'(\rho))^\top$ of the
modified ARZ (MARZ, $K = l + d_s$) block on state vectors $u = (\rho, v)$. -/
noncomputable def marzFirstEigenvector (β l ds γ ρmax : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  model2RightEigenvectors (marzPressureDeriv β l ds γ ρmax (u 0)) 0

@[simp, grind =] theorem marzFirstEigenvector_zero (β l ds γ ρmax : ℝ) (u : Fin 2 → ℝ) :
    marzFirstEigenvector β l ds γ ρmax u 0 = 1 := by
  simp [marzFirstEigenvector]

@[simp, grind =] theorem marzFirstEigenvector_one (β l ds γ ρmax : ℝ) (u : Fin 2 → ℝ) :
    marzFirstEigenvector β l ds γ ρmax u 1 = -marzPressureDeriv β l ds γ ρmax (u 0) := by
  simp [marzFirstEigenvector]

/-- Exact Fréchet derivative of `marzFirstEigenvalue` at any state $u$ with
$0 < u_0 < \rho^{\max}$. -/
theorem hasFDerivAt_marzFirstEigenvalue (β l ds γ ρmax : ℝ) {u : Fin 2 → ℝ}
    (hu0 : 0 < u 0) (huMax : u 0 < ρmax) :
    HasFDerivAt (marzFirstEigenvalue β l ds γ ρmax)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
        ((β / (l + ds) ^ γ) * (1 / u 0 ^ 2) * (1 / u 0 - 1 / ρmax) ^ (-(γ + 2)) *
          (γ / u 0 + 1 / ρmax)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u := by
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  let c : ℝ := (β / (l + ds) ^ γ) * (1 / u 0 ^ 2) * (1 / u 0 - 1 / ρmax) ^ (-(γ + 2)) *
    (γ / u 0 + 1 / ρmax)
  have h0 : HasDerivAt (fun r : ℝ ↦ r * marzPressureDeriv β l ds γ ρmax r) c (π₀ u) :=
    hasDerivAt_mul_marzPressureDeriv hu0 huMax
  have hmul : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0 * marzPressureDeriv β l ds γ ρmax (w 0))
      (c • π₀) u :=
    h0.comp_hasFDerivAt u π₀.hasFDerivAt
  have hsub : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1 - w 0 * marzPressureDeriv β l ds γ ρmax (w 0))
      (π₁ - c • π₀) u :=
    π₁.hasFDerivAt.sub hmul
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (marzFirstEigenvalue_apply β l ds γ ρmax w).symm)

/-- Directional derivative identity
$D\lambda_1(u)\, r_1(u) = -(\gamma + 1) \frac{\rho^{\max}}{\rho^{\max} - \rho} P'(\rho)$ along
the first characteristic field of the MARZ ($K = l + d_s$) block for $0 < u_0 < \rho^{\max}$. -/
theorem fderiv_marzFirstEigenvalue_apply_eigenvector (β l ds γ ρmax : ℝ) {u : Fin 2 → ℝ}
    (hu0 : 0 < u 0) (huMax : u 0 < ρmax) :
    fderiv ℝ (marzFirstEigenvalue β l ds γ ρmax) u (marzFirstEigenvector β l ds γ ρmax u) =
      -(γ + 1) * (ρmax / (ρmax - u 0)) * marzPressureDeriv β l ds γ ρmax (u 0) := by
  rw [(hasFDerivAt_marzFirstEigenvalue β l ds γ ρmax hu0 huMax).fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, marzFirstEigenvector_one, marzFirstEigenvector_zero,
    smul_eq_mul, mul_one, marzPressureDeriv_apply]
  have hgap : 0 < 1 / u 0 - 1 / ρmax :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hu0 huMax)
  have hρmax : 0 < ρmax := lt_trans hu0 huMax
  have hsub : 0 < ρmax - u 0 := sub_pos.mpr huMax
  have hsplit : (1 / u 0 - 1 / ρmax) ^ (-(γ + 1)) =
      (1 / u 0 - 1 / ρmax) * (1 / u 0 - 1 / ρmax) ^ (-(γ + 2)) := by
    calc (1 / u 0 - 1 / ρmax) ^ (-(γ + 1))
      _ = (1 / u 0 - 1 / ρmax) ^ (1 + -(γ + 2)) := by ring_nf
      _ = (1 / u 0 - 1 / ρmax) ^ (1 : ℝ) * (1 / u 0 - 1 / ρmax) ^ (-(γ + 2)) :=
        Real.rpow_add hgap 1 (-(γ + 2))
      _ = (1 / u 0 - 1 / ρmax) * (1 / u 0 - 1 / ρmax) ^ (-(γ + 2)) := by rw [Real.rpow_one]
  rw [hsplit]
  field_simp [hu0.ne', hρmax.ne', hsub.ne']
  ring

/-- Lax genuine nonlinearity (`TauCeti.PDE.HyperbolicGTV.IsGenuinelyNonlinearField`) of the slower
characteristic field $(\lambda_1, r_1)$ of the MARZ ($K = l + d_s$) block on
$\{u \in \mathbb{R}^2 \mid 0 < u_0 < \rho^{\max}\}$ for $\beta > 0$, $l + d_s > 0$, and
$\gamma > 0$. -/
theorem isGenuinelyNonlinearField_marzFirst {β l ds γ ρmax : ℝ}
    (hβ : 0 < β) (hlds : 0 < l + ds) (hγ : 0 < γ) :
    IsGenuinelyNonlinearField (marzFirstEigenvalue β l ds γ ρmax)
      (marzFirstEigenvector β l ds γ ρmax)
      {u : Fin 2 → ℝ | 0 < u 0 ∧ u 0 < ρmax} := by
  rw [isGenuinelyNonlinearField_iff]
  rintro u ⟨hu0, huMax⟩
  refine ⟨(hasFDerivAt_marzFirstEigenvalue β l ds γ ρmax hu0 huMax).differentiableAt, ?_⟩
  rw [fderiv_marzFirstEigenvalue_apply_eigenvector β l ds γ ρmax hu0 huMax]
  have hP' : 0 < marzPressureDeriv β l ds γ ρmax (u 0) :=
    marzPressureDeriv_pos hβ hlds hu0 huMax
  have hρmax : 0 < ρmax := lt_trans hu0 huMax
  have hfrac : 0 < ρmax / (ρmax - u 0) := div_pos hρmax (sub_pos.mpr huMax)
  have hpos : 0 < (γ + 1) * (ρmax / (ρmax - u 0)) * marzPressureDeriv β l ds γ ρmax (u 0) :=
    mul_pos (mul_pos (by linarith) hfrac) hP'
  have hneg : -(γ + 1) * (ρmax / (ρmax - u 0)) * marzPressureDeriv β l ds γ ρmax (u 0) < 0 := by
    linarith
  exact hneg.ne

/-- Lax linear degeneracy (`TauCeti.PDE.HyperbolicGTV.IsLinearlyDegenerateField`) of the faster
characteristic field $(\lambda_2, r_2)$ ($\lambda_2(\rho, v) = v$, $r_2 = (1, 0)^\top$) on
$\{u \in \mathbb{R}^2 \mid u_0 > 0\}$, governing contact discontinuities moving at vehicle speed
$v$. -/
theorem isLinearlyDegenerateField_arzSecond :
    IsLinearlyDegenerateField arzSecondEigenvalue arzSecondEigenvector
      {u : Fin 2 → ℝ | 0 < u 0} := by
  rw [isLinearlyDegenerateField_iff]
  intro u _
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have hf : HasFDerivAt arzSecondEigenvalue π₁ u :=
    π₁.hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ (arzSecondEigenvalue_apply w).symm)
  refine ⟨?_, hf.differentiableAt, ?_⟩
  · intro h0
    have h1 := congr_fun h0 0
    simp at h1
  · rw [hf.fderiv]
    simp [π₁]

/-- Non-degenerate congested + free-flow two-lane ($J = 2$) witness (`Test 2` state: congested
lane $0$ with $\rho_0 = 19 / 20 > 1 / 2$ and free-flow lane $1$ with $\rho_1 = 1 / 5 < 1 / 2$,
$v = (7 / 200, 4 / 5)$, $\rho^{\max} = 1$, $\mu = 1 / 2$, $\eta = 1 / 10$, and ARZ pressure
derivative with $\beta = 2, l = 1/2, d_s = 1/2, \gamma = 2$), showing active lane-changing
$C_0 \in (0, 1)$, full $4 \times 4$ diagonalizability (`Matrix.IsDiagonalizable`), and lane-by-lane
strict hyperbolicity (`IsStrictlyHyperbolicAt`). -/
theorem twoLane_congested_model1_strong_hyperbolicity_witness :
    let ρ : Fin 2 → ℝ := ![19 / 20, 1 / 5]
    let v : Fin 2 → ℝ := ![7 / 200, 4 / 5]
    let P' : ℝ → ℝ := arzPressureDeriv 2 (1 / 2) (1 / 2) 2
    let prob := syncLaneChangeProb (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v
    (0 < convectiveCoupling prob 0 ∧ convectiveCoupling prob 0 < 1) ∧
      (model1SystemMatrix prob P' ρ v).IsDiagonalizable ∧
      ∀ j : Fin 2,
        IsStrictlyHyperbolicAt
          (model1BlockMatrix (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j))
          (model1Eigenvalues (ρ j) (v j) (P' (ρ j)) (convectiveCoupling prob j))
          (model1LeftEigenvectors (P' (ρ j)) (convectiveCoupling prob j))
          (model1RightEigenvectors (P' (ρ j)) (convectiveCoupling prob j)) := by
  intro ρ v P' prob
  have hρmax : (0 : ℝ) < 1 := by norm_num
  have hμ : (1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hρ_pos : ∀ k : Fin 2, 0 < ρ k := fun k ↦ by fin_cases k <;> norm_num [ρ]
  have hP' : ∀ k : Fin 2, 0 < P' (ρ k) := fun k ↦
    arzPressureDeriv_pos (by norm_num) (by norm_num) (hρ_pos k)
  have hC0_lt : convectiveCoupling prob 0 < 1 := lt_of_le_of_lt
    (convectiveCoupling_syncLaneChangeProb_le (linearTransferFraction 1) (1 / 10) (1 / 2) ρ v 0)
    (convectiveCoupling_laneEventProb_linearTransferFraction_lt_one (1 / 10) v hρmax hμ hρ_pos 0)
  have hC0_pos : 0 < convectiveCoupling prob 0 := by
    have hg0 : ∀ k : Fin 2, ρ k < 1 / 2 → 0 ≤ linearTransferFraction 1 (ρ k) :=
      fun _ hk ↦ linearTransferFraction_nonneg_of_lt hρmax hμ hk
    have hv0 : ∀ k : Fin 2, 0 ≤ v k := fun k ↦ by fin_cases k <;> norm_num [v]
    have hmem : (1 : Fin 2) ∈ interactingLanes (0 : Fin 2) := by
      rw [mem_interactingLanes_iff]; right; rfl
    have hfin0 := laneEventProb_fin_two_eq_raw hg0 (by norm_num : (0 : ℝ) ≤ 1 / 10) hv0 0 1 hmem
    have hfin1 := laneEventProb_fin_two_eq_raw hg0 (by norm_num : (0 : ℝ) ≤ 1 / 10) hv0 1 0
      (mem_interactingLanes_comm.mp hmem)
    have hp01 : prob 0 1 = 3 / 5 := by
      simp only [prob, syncLaneChangeProb_apply, hfin0.1, hfin1.2, min_self,
        rawLaneChangeProb_apply, hmem, ↓reduceIte, laneChangeIndicator_eq_ite]
      norm_num [ρ, v, linearTransferFraction_apply]
    have hprob0 : ∀ a b : Fin 2, 0 ≤ prob a b := fun a b ↦ by
      dsimp only [prob]
      rw [syncLaneChangeProb_apply]
      exact le_min (laneEventProb_nonneg hg0 a a b) (laneEventProb_nonneg hg0 b a b)
    have hle : prob 1 0 + prob 0 1 ≤ convectiveCoupling prob 0 := by
      rw [convectiveCoupling_apply]
      exact Finset.single_le_sum (fun j' _ ↦ add_nonneg (hprob0 j' 0) (hprob0 0 j')) hmem
    have hp10 : 0 ≤ prob 1 0 := hprob0 1 0
    linarith
  exact ⟨⟨hC0_pos, hC0_lt⟩,
    isDiagonalizable_model1SystemMatrix_of_pos_density (1 / 10) v hρmax hρ_pos hμ hP',
    fun j ↦ isStrictlyHyperbolicAt_model1_of_pos_density (1 / 10) v hρmax hμ hρ_pos (hP' j)⟩

end Papers.arxiv_2509_06083
