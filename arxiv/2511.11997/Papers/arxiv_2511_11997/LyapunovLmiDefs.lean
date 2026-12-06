module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2511_11997.SectorLoopTransform

import Mathlib.Tactic.Ring

/-!
# Lyapunov-Sector LMI Matrices and Ellipsoidal State-Constraint Sets

This module defines the block matrix operators, quadratic forms, ellipsoidal sublevel sets, and
polyhedral state-constraint LMI blocks from Section 4.E (Theorem 1, Eqs. (31)--(34)) of Biazetto,
Fiacchini, Prieur, and de Andrade (`arXiv:2511.11997v1`), proved under standard Lean axioms.

## Main declarations

- `lyapunovQ1`, `lyapunovQ1Star`, `lyapunovQ3`: the Lyapunov derivative block $Q_1$, exponentially
  shifted block $Q_1^*$, and relaxation slack block $Q_3 = \mathrm{diag}(\tau P, \tau \Lambda)$.
- `tildeRnu`, `tildeRphi`, `tildeRu`: the closed-loop coordinate maps $\tilde{R}_\nu$,
  $\tilde{R}_\phi$, and control-row map $\tilde{R}_u = [\tilde{N}_{uz}\;\tilde{N}_{ux}]$.
- `coreLyapunovMatrix`, `coreLyapunovMatrix_eq_fromBlocks`: the composite Lyapunov-sector matrix
  $\tilde{R}_\nu^T Q_1^* \tilde{R}_\nu + \tilde{R}_\phi^T Q_2 \tilde{R}_\phi + Q_3$ and its
  explicit $2 \times 2$ block expansion.
- `ellipsoidSet`, `stateConstraintLMI`, `literalStateConstraintLMI`: the Lyapunov ellipsoid
  $\mathcal{E}(P) = \{Z \mid Z^T P Z \le 1\}$ and the repaired ($s_i^2$) and literal ($s_i$)
  polyhedral inclusion LMI matrices.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.11997v1`):
- Theorem 1, Eqs. (31), (34), (37) (lines 958--1098):
  `lyapunovQ1`, `lyapunovQ1Star`, `lyapunovQ3`, `tildeRnu`, `tildeRphi`, `tildeRu`,
  `coreLyapunovMatrix`, `ellipsoidSet`, `stateConstraintLMI`, `literalStateConstraintLMI`.

## Formalization notes

- Theorem 1 (Eq. (34), line 966) writes $s_i$ rather than $s_i^2$ in the $(1, 1)$ entry of the
  polyhedral ellipsoid-inclusion block matrix; both `stateConstraintLMI` ($s_i^2$) and
  `literalStateConstraintLMI` ($s_i$) are defined here for the sharp equivalence and counterexample
  in `LyapunovStability`.
-/

public section

namespace Papers.arxiv_2511_11997

open scoped Matrix

/-! ### Closed-loop coordinate matrices $\tilde{R}_\nu$, $\tilde{R}_\phi$, and $\tilde{R}_u$ -/

/-- Closed-loop plant-input lifting matrix
$\tilde{R}_\nu = \begin{bmatrix} I_{n_0} & 0 \\ \tilde{N}_{uz} & \tilde{N}_{ux} \end{bmatrix}$. -/
def tildeRnu {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Matrix (Fin n₀ ⊕ Fin nᵤ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks 1 0 tildeN.tildeNuz tildeN.tildeNux

theorem tildeRnu_def {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    tildeRnu tildeN = Matrix.fromBlocks 1 0 tildeN.tildeNuz tildeN.tildeNux := by rfl

@[simp, grind =]
theorem tildeRnu_mulVec_sumElim {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (x : Fin nφ → ℝ) :
    tildeRnu tildeN *ᵥ Sum.elim Z x =
      Sum.elim Z (tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x) := by
  rw [tildeRnu_def tildeN, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

/-- Closed-loop nonlinearity lifting matrix
$\tilde{R}_\phi = \begin{bmatrix} \tilde{N}_{\nu z} & \tilde{N}_{\nu x} \\ 0 & I_{n_\phi}
\end{bmatrix}$. -/
def tildeRphi {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Matrix (Fin nφ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks tildeN.tildeNvz tildeN.tildeNvx 0 1

theorem tildeRphi_def {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    tildeRphi tildeN = Matrix.fromBlocks tildeN.tildeNvz tildeN.tildeNvx 0 1 := by rfl

@[simp, grind =]
theorem tildeRphi_mulVec_sumElim {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (x : Fin nφ → ℝ) :
    tildeRphi tildeN *ᵥ Sum.elim Z x =
      Sum.elim (tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x) x := by
  rw [tildeRphi_def tildeN, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

/-- Control-output row block $\tilde{R}_u = [\tilde{N}_{uz}\;\tilde{N}_{ux}]$ mapping
$(Z_{n_0}, x_\phi)$ to $u_\phi = \tilde{N}_{uz} Z_{n_0} + \tilde{N}_{ux} x_\phi$. -/
def tildeRu {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Matrix (Fin nᵤ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  Matrix.of fun i j ↦ Sum.casesOn j (tildeN.tildeNuz i) (tildeN.tildeNux i)

theorem tildeRu_def {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    tildeRu tildeN =
      Matrix.of fun i j ↦ Sum.casesOn j (tildeN.tildeNuz i) (tildeN.tildeNux i) := by rfl

@[simp, grind =]
theorem tildeRu_mulVec_sumElim {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (x : Fin nφ → ℝ) :
    tildeRu tildeN *ᵥ Sum.elim Z x = tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x := by
  ext i
  rw [tildeRu_def tildeN, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  rfl

/-- Quadratic form of $\tilde{R}_u^T \tilde{R}_u$ on $(Z, x)$ equals $\|u_\phi\|_2^2$. -/
theorem tildeRu_gram_quadForm_eq {n₀ nᵤ nφ : ℕ} (tildeN : NormalizedControllerBlock n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (x : Fin nφ → ℝ) :
    dotProduct (Sum.elim Z x) (((tildeRu tildeN)ᵀ * tildeRu tildeN) *ᵥ Sum.elim Z x) =
      dotProduct (tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x)
        (tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    tildeRu_mulVec_sumElim tildeN]

/-! ### Lyapunov matrices $Q_1$, $Q_1^*$, $Q_3$, and composite matrix `coreLyapunovMatrix` -/

/-- Unshifted Lyapunov derivative block
$Q_1 = \begin{bmatrix} A^T P + P A & P B \\ B^T P & 0 \end{bmatrix}$. -/
def lyapunovQ1 {n₀ nᵤ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ) (B : Matrix (Fin n₀) (Fin nᵤ) ℝ)
    (P : Matrix (Fin n₀) (Fin n₀) ℝ) :
    Matrix (Fin n₀ ⊕ Fin nᵤ) (Fin n₀ ⊕ Fin nᵤ) ℝ :=
  Matrix.fromBlocks (Aᵀ * P + P * A) (P * B) (Bᵀ * P) 0

theorem lyapunovQ1_def {n₀ nᵤ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) :
    lyapunovQ1 A B P = Matrix.fromBlocks (Aᵀ * P + P * A) (P * B) (Bᵀ * P) 0 := by rfl

/-- Exponentially shifted Lyapunov derivative block
$Q_1^* = \begin{bmatrix} A^T P + P A + 2\delta P & P B \\ B^T P & 0 \end{bmatrix}$. -/
def lyapunovQ1Star {n₀ nᵤ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (δ : ℝ) :
    Matrix (Fin n₀ ⊕ Fin nᵤ) (Fin n₀ ⊕ Fin nᵤ) ℝ :=
  Matrix.fromBlocks (Aᵀ * P + P * A + (2 * δ) • P) (P * B) (Bᵀ * P) 0

theorem lyapunovQ1Star_def {n₀ nᵤ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (δ : ℝ) :
    lyapunovQ1Star A B P δ =
      Matrix.fromBlocks (Aᵀ * P + P * A + (2 * δ) • P) (P * B) (Bᵀ * P) 0 := by rfl

/-- Relaxation margin matrix $Q_3 = \mathrm{diag}(\tau P, \tau \Lambda)$. -/
def lyapunovQ3 {n₀ nφ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ) (τ : ℝ) :
    Matrix (Fin n₀ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  Matrix.fromBlocks (τ • P) 0 0 (τ • Matrix.diagonal lam)

theorem lyapunovQ3_def {n₀ nφ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ) (τ : ℝ) :
    lyapunovQ3 P lam τ = Matrix.fromBlocks (τ • P) 0 0 (τ • Matrix.diagonal lam) := by rfl

/-- Composite Lyapunov-sector matrix
$\tilde{R}_\nu^T Q_1^* \tilde{R}_\nu + \tilde{R}_\phi^T Q_2 \tilde{R}_\phi + Q_3$. -/
def coreLyapunovMatrix {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ)
    (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    Matrix (Fin n₀ ⊕ Fin nφ) (Fin n₀ ⊕ Fin nφ) ℝ :=
  (tildeRnu tildeN)ᵀ * lyapunovQ1Star A B P δ * tildeRnu tildeN +
    (tildeRphi tildeN)ᵀ * normalizedSectorMatrix lam * tildeRphi tildeN +
    lyapunovQ3 P lam τ

theorem coreLyapunovMatrix_def {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ)
    (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    coreLyapunovMatrix A B P lam δ τ tildeN =
      (tildeRnu tildeN)ᵀ * lyapunovQ1Star A B P δ * tildeRnu tildeN +
        (tildeRphi tildeN)ᵀ * normalizedSectorMatrix lam * tildeRphi tildeN +
        lyapunovQ3 P lam τ := by rfl

/-- Symmetry of `lyapunovQ1Star A B P δ` whenever $P$ is symmetric. -/
theorem isSymm_lyapunovQ1Star {n₀ nᵤ : ℕ} {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    {B : Matrix (Fin n₀) (Fin nᵤ) ℝ} {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.IsSymm) (δ : ℝ) :
    (lyapunovQ1Star A B P δ).IsSymm := by
  rw [lyapunovQ1Star_def]
  refine Matrix.IsSymm.fromBlocks ?_ ?_ Matrix.isSymm_zero
  · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, hP.eq]
    ac_rfl
  · rw [Matrix.transpose_mul, hP.eq]

/-- Symmetry of `coreLyapunovMatrix` whenever $P$ is symmetric. -/
theorem isSymm_coreLyapunovMatrix {n₀ nᵤ nφ : ℕ} {A : Matrix (Fin n₀) (Fin n₀) ℝ}
    {B : Matrix (Fin n₀) (Fin nᵤ) ℝ} {P : Matrix (Fin n₀) (Fin n₀) ℝ} (hP : P.IsSymm)
    (lam : Fin nφ → ℝ) (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    (coreLyapunovMatrix A B P lam δ τ tildeN).IsSymm := by
  have hQ2 : (normalizedSectorMatrix lam).IsSymm := by
    rw [normalizedSectorMatrix_def]
    exact Matrix.IsSymm.fromBlocks (Matrix.isSymm_diagonal lam) Matrix.transpose_zero
      (Matrix.isSymm_diagonal lam).neg
  have hQ3 : (lyapunovQ3 P lam τ).IsSymm := by
    rw [lyapunovQ3_def]
    exact Matrix.IsSymm.fromBlocks (hP.smul τ) Matrix.transpose_zero
      ((Matrix.isSymm_diagonal lam).smul τ)
  have hcong : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
      (R : Matrix ι κ ℝ), (Rᵀ * M * R).IsSymm := fun hM R ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM.eq, Matrix.mul_assoc]
  rw [coreLyapunovMatrix_def A B P lam δ τ tildeN]
  exact ((hcong (isSymm_lyapunovQ1Star hP δ) _).add (hcong hQ2 _)).add hQ3

/-- Quadratic form of `lyapunovQ1 A B P` on $(Z, u)$. -/
theorem lyapunovQ1_quadForm_eq {n₀ nᵤ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (Z : Fin n₀ → ℝ) (u : Fin nᵤ → ℝ) :
    dotProduct (Sum.elim Z u) (lyapunovQ1 A B P *ᵥ Sum.elim Z u) =
      dotProduct (A *ᵥ Z + B *ᵥ u) (P *ᵥ Z) + dotProduct Z (P *ᵥ (A *ᵥ Z + B *ᵥ u)) := by
  have hZA : dotProduct Z ((Aᵀ * P) *ᵥ Z) = dotProduct (A *ᵥ Z) (P *ᵥ Z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have huB : dotProduct u ((Bᵀ * P) *ᵥ Z) = dotProduct (B *ᵥ u) (P *ᵥ Z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [lyapunovQ1_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.zero_mulVec,
    add_zero, dotProduct_add, add_dotProduct, Matrix.mulVec_add]
  rw [hZA, huB, Matrix.mulVec_mulVec Z P A, Matrix.mulVec_mulVec u P B]
  ring

/-- Quadratic form of `lyapunovQ1Star A B P δ` on $(Z, u)$. -/
theorem lyapunovQ1Star_quadForm_eq {n₀ nᵤ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (δ : ℝ) (Z : Fin n₀ → ℝ) (u : Fin nᵤ → ℝ) :
    dotProduct (Sum.elim Z u) (lyapunovQ1Star A B P δ *ᵥ Sum.elim Z u) =
      dotProduct (Sum.elim Z u) (lyapunovQ1 A B P *ᵥ Sum.elim Z u) +
        2 * δ * dotProduct Z (P *ᵥ Z) := by
  rw [lyapunovQ1Star_def, lyapunovQ1_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
    sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.zero_mulVec, add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Quadratic form of `lyapunovQ3 P lam τ` on $(Z, x)$. -/
theorem lyapunovQ3_quadForm_eq {n₀ nφ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (lam : Fin nφ → ℝ) (τ : ℝ) (Z : Fin n₀ → ℝ) (x : Fin nφ → ℝ) :
    dotProduct (Sum.elim Z x) (lyapunovQ3 P lam τ *ᵥ Sum.elim Z x) =
      τ * dotProduct Z (P *ᵥ Z) + τ * ∑ i : Fin nφ, lam i * (x i) ^ 2 := by
  rw [lyapunovQ3_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_mulVec, Matrix.zero_mulVec,
    add_zero, zero_add, dotProduct_smul, smul_eq_mul]
  congr 2
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Full quadratic-form decomposition of `coreLyapunovMatrix` on $(Z, x)$. -/
theorem coreLyapunovMatrix_quadForm_eq {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (lam : Fin nφ → ℝ) (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ)
    (Z : Fin n₀ → ℝ) (x : Fin nφ → ℝ) :
    let u := tildeN.tildeNuz *ᵥ Z + tildeN.tildeNux *ᵥ x
    let ν := tildeN.tildeNvz *ᵥ Z + tildeN.tildeNvx *ᵥ x
    dotProduct (Sum.elim Z x) (coreLyapunovMatrix A B P lam δ τ tildeN *ᵥ Sum.elim Z x) =
      dotProduct (Sum.elim Z u) (lyapunovQ1Star A B P δ *ᵥ Sum.elim Z u) +
        dotProduct (Sum.elim ν x) (normalizedSectorMatrix lam *ᵥ Sum.elim ν x) +
        (τ * dotProduct Z (P *ᵥ Z) + τ * ∑ i : Fin nφ, lam i * (x i) ^ 2) := by
  have hcong : ∀ {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ)
      (R : Matrix ι (Fin n₀ ⊕ Fin nφ) ℝ) (v : Fin n₀ ⊕ Fin nφ → ℝ),
      dotProduct v ((Rᵀ * M * R) *ᵥ v) = dotProduct (R *ᵥ v) (M *ᵥ (R *ᵥ v)) := fun M R v ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  dsimp only
  rw [coreLyapunovMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    hcong, hcong, tildeRnu_mulVec_sumElim, tildeRphi_mulVec_sumElim, lyapunovQ3_quadForm_eq]

/-- Explicit $2 \times 2$ block expansion of `coreLyapunovMatrix` on `Fin n₀ ⊕ Fin nφ`. -/
theorem coreLyapunovMatrix_eq_fromBlocks {n₀ nᵤ nφ : ℕ} (A : Matrix (Fin n₀) (Fin n₀) ℝ)
    (B : Matrix (Fin n₀) (Fin nᵤ) ℝ) (P : Matrix (Fin n₀) (Fin n₀) ℝ) (lam : Fin nφ → ℝ)
    (δ τ : ℝ) (tildeN : NormalizedControllerBlock n₀ nᵤ nφ) :
    coreLyapunovMatrix A B P lam δ τ tildeN =
      Matrix.fromBlocks
        (Aᵀ * P + P * A + (2 * δ + τ) • P +
          (P * B * tildeN.tildeNuz + tildeN.tildeNuzᵀ * (Bᵀ * P)) +
          tildeN.tildeNvzᵀ * Matrix.diagonal lam * tildeN.tildeNvz)
        (P * B * tildeN.tildeNux + tildeN.tildeNvzᵀ * Matrix.diagonal lam * tildeN.tildeNvx)
        (tildeN.tildeNuxᵀ * (Bᵀ * P) + tildeN.tildeNvxᵀ * Matrix.diagonal lam * tildeN.tildeNvz)
        ((τ - 1) • Matrix.diagonal lam +
          tildeN.tildeNvxᵀ * Matrix.diagonal lam * tildeN.tildeNvx) := by
  rw [coreLyapunovMatrix_def A B P lam δ τ tildeN, tildeRnu_def tildeN, tildeRphi_def tildeN,
    lyapunovQ1Star_def, normalizedSectorMatrix_def, lyapunovQ3_def]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, neg_zero]
  ext r c
  rcases r with i | i <;> rcases c with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_assoc]
    ring
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_assoc]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_assoc]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_assoc]
    ring

/-! ### Lyapunov ellipsoid $\mathcal{E}(P)$ and polyhedral constraint LMI blocks -/

/-- Ellipsoidal sublevel set $\mathcal{E}(P) = \{Z \in \mathbb{R}^{n_0} \mid Z^T P Z \le 1\}$. -/
def ellipsoidSet {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ) : Set (Fin n₀ → ℝ) :=
  {Z | dotProduct Z (P *ᵥ Z) ≤ 1}

theorem ellipsoidSet_def {n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ) :
    ellipsoidSet P = {Z | dotProduct Z (P *ᵥ Z) ≤ 1} := by rfl

@[simp, grind =]
theorem mem_ellipsoidSet_iff {n₀ : ℕ} {P : Matrix (Fin n₀) (Fin n₀) ℝ} {Z : Fin n₀ → ℝ} :
    Z ∈ ellipsoidSet P ↔ dotProduct Z (P *ᵥ Z) ≤ 1 := by rfl

/-- Repaired polyhedral inclusion LMI block
$\begin{bmatrix} s_i^2 & S_i^T \\ S_i & P \end{bmatrix}$ for row $i$ of $-s \le S Z \le s$. -/
def stateConstraintLMI {n_z n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) (i : Fin n_z) :
    Matrix (Fin 1 ⊕ Fin n₀) (Fin 1 ⊕ Fin n₀) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (s i) ^ 2)
    (Matrix.of fun _ k ↦ S i k) (Matrix.of fun k _ ↦ S i k) P

theorem stateConstraintLMI_def {n_z n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) (i : Fin n_z) :
    stateConstraintLMI P S s i = Matrix.fromBlocks (Matrix.of fun _ _ ↦ (s i) ^ 2)
      (Matrix.of fun _ k ↦ S i k) (Matrix.of fun k _ ↦ S i k) P := by rfl

/-- Literal polyhedral LMI block $\begin{bmatrix} s_i & S_i^T \\ S_i & P \end{bmatrix}$ as printed
in Eq. (34) of the source paper. -/
def literalStateConstraintLMI {n_z n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) (i : Fin n_z) :
    Matrix (Fin 1 ⊕ Fin n₀) (Fin 1 ⊕ Fin n₀) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ s i)
    (Matrix.of fun _ k ↦ S i k) (Matrix.of fun k _ ↦ S i k) P

theorem literalStateConstraintLMI_def {n_z n₀ : ℕ} (P : Matrix (Fin n₀) (Fin n₀) ℝ)
    (S : Matrix (Fin n_z) (Fin n₀) ℝ) (s : Fin n_z → ℝ) (i : Fin n_z) :
    literalStateConstraintLMI P S s i = Matrix.fromBlocks (Matrix.of fun _ _ ↦ s i)
      (Matrix.of fun _ k ↦ S i k) (Matrix.of fun k _ ↦ S i k) P := by rfl

end Papers.arxiv_2511_11997
