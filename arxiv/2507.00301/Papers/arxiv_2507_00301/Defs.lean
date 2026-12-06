module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Sharma, Juan Diego Draxl Giannoni,
   Boris Kramer, "Structure-preserving Lift & Learn: Scientific machine learning for nonlinear
   conservative partial differential equations", arXiv:2507.00301 (v2),
   https://arxiv.org/abs/2507.00301. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style

/-!
# Core Definitions for Structure-Preserving Lift & Learn

This module defines the shared finite-dimensional algebraic, dynamical, and data-driven model
reduction structures formalized from `arXiv:2507.00301v2`:

- Vector Kronecker products (`vecKronecker`), column-wise snapshot Khatri–Rao products
  (`khatriRao`), and analytical reduced quadratic cross-projection operators (`quadCrossOp`).
- Column-orthonormal basis matrices (`IsColumnOrthonormal`), block-diagonal lifted bases
  (`liftedBlockBasis`), and Galerkin snapshot projections (`projectSnapshots`).
- Standard Lift & Learn quadratic dynamics and Frobenius-norm Operator Inference objectives
  (`stdLiftState`, `quadraticLiftRHS`, `stdLiftOpInfObjective`).
- Space-discretized nonlinear conservative full-order models (`conservativeFOMEnergy`,
  `IsConservativeFOMTrajectoryOn`), PDE-level energy-quadratization maps (`energyQuadW1`,
  `energyQuadW2`), and general quadratic lifted FOMs (`liftedFOMEnergy`,
  `IsLiftedFOMTrajectoryOn`).
- Structure-preserving Lift & Learn reduced-order models in both Hadamard projection form and
  Kronecker operator form (`IsSpLiftROMHadamardTrajectoryOn`, `IsSpLiftROMKroneckerTrajectoryOn`),
  perturbed lifted energy functionals (`intrusiveLiftedEnergy`, `deltaLiftedEnergy`,
  `perturbedLiftedEnergy`), Hamiltonian Operator Inference (`IsHOpInfROMTrajectoryOn`), and
  numerical evaluation metrics (`relativeStateError`, `romEfficacy`, `fomEnergyError`).

## Main declarations

- `Papers.arxiv_2507_00301.vecKronecker`
- `Papers.arxiv_2507_00301.khatriRao`
- `Papers.arxiv_2507_00301.quadCrossOp`
- `Papers.arxiv_2507_00301.IsColumnOrthonormal`
- `Papers.arxiv_2507_00301.liftedBlockBasis`
- `Papers.arxiv_2507_00301.conservativeFOMEnergy`
- `Papers.arxiv_2507_00301.liftedFOMEnergy`
- `Papers.arxiv_2507_00301.perturbedLiftedEnergy`
- `Papers.arxiv_2507_00301.spLiftOpInfObjective`

## Source correspondence

- `main.tex` (`arXiv:2507.00301v2`):
  - `eq:lifted_FOM`, `eq:std_lifting` (lines 362–376): standard Lift & Learn framework.
  - `eq:cons_fom` (lines 496–503): space-discretized nonlinear conservative FOM and energy.
  - `sec:splifting` (lines 504–521): energy-quadratization auxiliary maps and coefficients.
  - `eq:gen_lift_fom`, `eq: lift_energy`, `eq:basis` (lines 526–567): lifted quadratic FOM,
    quadratic lifted energy, block-diagonal basis, and projected snapshot matrices.
  - `eq:learned_lift_rom_odot`, `eq:learned_lift_rom`, `eq:pertrubed_energy` (lines 572–632):
    structure-preserving Lift & Learn ROM, symmetric Operator Inference objective, and perturbed
    lifted energy.
  - `eq:lopinf_rom` (lines 648–658): Hamiltonian Operator Inference ROM and decoupled objectives.
  - `eq:err_state`, `eq:eff`, `eq:err_fom` (lines 716–729): relative state error, ROM efficacy,
    and FOM energy error metrics.

-/

namespace Papers.arxiv_2507_00301

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

public section

/-! ### Kronecker, Khatri–Rao, and Hadamard Quadratic Projection Algebra -/

/-- The Kronecker product `u ⊗ v` of two real vectors indexed by `α` and `β`, represented on the
product index type `α × β`. -/
@[nolint defsWithUnderscore]
def vecKronecker {α β : Type*} (u : α → ℝ) (v : β → ℝ) : α × β → ℝ :=
  fun p ↦ u p.1 * v p.2

theorem vecKronecker_def {α β : Type*} (u : α → ℝ) (v : β → ℝ) :
    vecKronecker u v = fun p ↦ u p.1 * v p.2 := by rfl

@[simp]
theorem vecKronecker_apply {α β : Type*} (u : α → ℝ) (v : β → ℝ) (p : α × β) :
    vecKronecker u v p = u p.1 * v p.2 := by rfl

/-- Column-wise Kronecker (Khatri–Rao) product of two snapshot matrices `A` and `B` sharing the
snapshot index `κ`, whose `s`-th column is the vector Kronecker product of column `s` of `A` and
column `s` of `B`. -/
@[nolint defsWithUnderscore]
def khatriRao {α β κ : Type*} (A : Matrix α κ ℝ) (B : Matrix β κ ℝ) : Matrix (α × β) κ ℝ :=
  Matrix.of fun p s ↦ A p.1 s * B p.2 s

theorem khatriRao_def {α β κ : Type*} (A : Matrix α κ ℝ) (B : Matrix β κ ℝ) :
    khatriRao A B = Matrix.of fun p s ↦ A p.1 s * B p.2 s := by rfl

@[simp]
theorem khatriRao_apply {α β κ : Type*} (A : Matrix α κ ℝ) (B : Matrix β κ ℝ)
    (p : α × β) (s : κ) :
    khatriRao A B p s = A p.1 s * B p.2 s := by rfl

/-- Multiplying an operator `H` by the column-wise Kronecker snapshot matrix `khatriRao A B`
evaluates `H *ᵥ vecKronecker (A · s) (B · s)` on each snapshot column `s`. -/
theorem mul_khatriRao_apply {α β γ κ : Type*} [Fintype α] [Fintype β]
    (H : Matrix γ (α × β) ℝ) (A : Matrix α κ ℝ) (B : Matrix β κ ℝ) (c : γ) (s : κ) :
    (H * khatriRao A B) c s =
      (H *ᵥ vecKronecker (fun a ↦ A a s) (fun b ↦ B b s)) c := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Analytical reduced quadratic operator `H ∈ ℝ^{γ × (α × β)}` representing the Galerkin-projected
Hadamard product `(a, b) ↦ Uᵀ *ᵥ ((V *ᵥ a) * (W *ᵥ b))` in Kronecker coordinates `vecKronecker a b`
without requiring spatial-derivative discretization operators. -/
@[nolint defsWithUnderscore]
def quadCrossOp {ι α β γ : Type*} [Fintype ι]
    (U : Matrix ι γ ℝ) (V : Matrix ι α ℝ) (W : Matrix ι β ℝ) : Matrix γ (α × β) ℝ :=
  Matrix.of fun c p ↦ ∑ l : ι, U l c * (V l p.1 * W l p.2)

theorem quadCrossOp_def {ι α β γ : Type*} [Fintype ι]
    (U : Matrix ι γ ℝ) (V : Matrix ι α ℝ) (W : Matrix ι β ℝ) :
    quadCrossOp U V W = Matrix.of fun c p ↦ ∑ l : ι, U l c * (V l p.1 * W l p.2) := by rfl

@[simp]
theorem quadCrossOp_apply {ι α β γ : Type*} [Fintype ι]
    (U : Matrix ι γ ℝ) (V : Matrix ι α ℝ) (W : Matrix ι β ℝ) (c : γ) (p : α × β) :
    quadCrossOp U V W c p = ∑ l : ι, U l c * (V l p.1 * W l p.2) := by rfl

/-- Fundamental Hadamard–Kronecker projection identity: applying `quadCrossOp U V W` to the vector
Kronecker product `vecKronecker a b` equals the projected entrywise product
`Uᵀ *ᵥ ((V *ᵥ a) * (W *ᵥ b))`. -/
theorem quadCrossOp_mulVec_vecKronecker {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (U : Matrix ι γ ℝ) (V : Matrix ι α ℝ) (W : Matrix ι β ℝ) (a : α → ℝ) (b : β → ℝ) :
    quadCrossOp U V W *ᵥ vecKronecker a b = Uᵀ *ᵥ ((V *ᵥ a) * (W *ᵥ b)) := by
  ext c
  simp only [Matrix.mulVec, dotProduct, quadCrossOp_apply, vecKronecker_apply,
    Matrix.transpose_apply, Pi.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Trilinear symmetry of the Euclidean dot product with entrywise vector multiplication:
`u ⬝ᵥ (v * w) = v ⬝ᵥ (w * u)`. -/
theorem dotProduct_entrywiseMul_rotate {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    u ⬝ᵥ (v * w) = v ⬝ᵥ (w * u) := by
  simp only [dotProduct, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### Orthonormal Reduction Bases and Block-Diagonal Lifted Projection -/

/-- A tall basis matrix `V : Matrix ι ρ ℝ` has orthonormal columns when `Vᵀ * V = 1`, as satisfied
by proper orthogonal decomposition (POD) and cotangent-lift proper symplectic decomposition (PSD)
basis matrices. -/
@[nolint defsWithUnderscore]
def IsColumnOrthonormal {ι ρ : Type*} [Fintype ι] [DecidableEq ρ] (V : Matrix ι ρ ℝ) : Prop :=
  Vᵀ * V = 1

@[simp]
theorem isColumnOrthonormal_iff {ι ρ : Type*} [Fintype ι] [DecidableEq ρ] (V : Matrix ι ρ ℝ) :
    IsColumnOrthonormal V ↔ Vᵀ * V = 1 := by rfl

/-- Applying `Vᵀ` on the left recovers reduced coordinates from `V *ᵥ x` when `V` has orthonormal
columns. -/
theorem IsColumnOrthonormal.transpose_mulVec_mulVec {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] {V : Matrix ι ρ ℝ} (hV : IsColumnOrthonormal V) (x : ρ → ℝ) :
    Vᵀ *ᵥ (V *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]

/-- Column-orthonormal basis matrices preserve Euclidean dot products:
`(V *ᵥ x) ⬝ᵥ (V *ᵥ y) = x ⬝ᵥ y`. -/
theorem IsColumnOrthonormal.dotProduct_mulVec {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] {V : Matrix ι ρ ℝ} (hV : IsColumnOrthonormal V) (x y : ρ → ℝ) :
    (V *ᵥ x) ⬝ᵥ (V *ᵥ y) = x ⬝ᵥ y := by
  rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV,
    Matrix.vecMul_one]

/-- Block selection of the basis family `(Φ, Φ, V_0, ..., V_{m+1})` indexed by `Fin (m + 4)`,
assigning the shared symplectic block `Φ` to `(q, p)` (indices `0, 1`) and individual POD bases
`V j` to the `k = m + 2` lifted auxiliary variables. -/
@[nolint defsWithUnderscore]
def liftedBasisBlock {ι ρ : Type*} {m : ℕ}
    (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ) (b : Fin (m + 4)) : Matrix ι ρ ℝ :=
  if h0 : b.1 = 0 then Φ
  else if h1 : b.1 = 1 then Φ
  else V ⟨b.1 - 2, by omega⟩

theorem liftedBasisBlock_def {ι ρ : Type*} {m : ℕ}
    (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ) (b : Fin (m + 4)) :
    liftedBasisBlock Φ V b =
      if b.1 = 0 then Φ else if b.1 = 1 then Φ else V ⟨b.1 - 2, by omega⟩ := by
  rfl

@[simp]
theorem liftedBasisBlock_zero {ι ρ : Type*} {m : ℕ}
    (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ) :
    liftedBasisBlock Φ V 0 = Φ := by
  simp [liftedBasisBlock]

@[simp]
theorem liftedBasisBlock_one {ι ρ : Type*} {m : ℕ}
    (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ) :
    liftedBasisBlock Φ V 1 = Φ := by
  simp [liftedBasisBlock]

@[simp]
theorem liftedBasisBlock_aux {ι ρ : Type*} {m : ℕ}
    (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ) (j : Fin (m + 2)) :
    liftedBasisBlock Φ V ⟨j.1 + 2, by omega⟩ = V j := by
  simp [liftedBasisBlock]

/-- Block-diagonal basis matrix `blkdiag(Φ, Φ, V_1, ..., V_k)` preserving the coupling structure
between `(q, p)` and the `k = m + 2` lifted variables. -/
@[nolint defsWithUnderscore]
def liftedBlockBasis {ι ρ : Type*} {m : ℕ}
    (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ) :
    Matrix (ι × Fin (m + 4)) (ρ × Fin (m + 4)) ℝ :=
  Matrix.blockDiagonal (liftedBasisBlock Φ V)

theorem liftedBlockBasis_def {ι ρ : Type*} {m : ℕ}
    (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ) :
    liftedBlockBasis Φ V = Matrix.blockDiagonal (liftedBasisBlock Φ V) := by rfl

/-- If `Φ` and all auxiliary POD bases `V j` have orthonormal columns, then the block-diagonal
basis `liftedBlockBasis Φ V` also has orthonormal columns. -/
theorem IsColumnOrthonormal.liftedBlockBasis {ι ρ : Type*} {m : ℕ}
    [Fintype ι] [DecidableEq ρ]
    {Φ : Matrix ι ρ ℝ} {V : Fin (m + 2) → Matrix ι ρ ℝ}
    (hΦ : IsColumnOrthonormal Φ) (hV : ∀ j, IsColumnOrthonormal (V j)) :
    IsColumnOrthonormal (Papers.arxiv_2507_00301.liftedBlockBasis Φ V) := by
  rw [isColumnOrthonormal_iff, liftedBlockBasis_def, Matrix.blockDiagonal_transpose,
    ← Matrix.blockDiagonal_mul]
  have hblk : (fun b : Fin (m + 4) ↦ (liftedBasisBlock Φ V b)ᵀ * liftedBasisBlock Φ V b) =
      (1 : Fin (m + 4) → Matrix ρ ρ ℝ) := by
    ext b r₁ r₂
    unfold liftedBasisBlock
    split_ifs with h0 h1
    · exact congr_fun (congr_fun hΦ r₁) r₂
    · exact congr_fun (congr_fun hΦ r₁) r₂
    · exact congr_fun (congr_fun (hV ⟨b.1 - 2, by omega⟩) r₁) r₂
  rw [hblk, Matrix.blockDiagonal_one]

/-- Orthogonal Galerkin projection `Vᵀ * S` of a high-dimensional snapshot matrix `S` onto the
reduced subspace spanned by `V`. -/
@[nolint defsWithUnderscore]
def projectSnapshots {ι ρ κ : Type*} [Fintype ι]
    (V : Matrix ι ρ ℝ) (S : Matrix ι κ ℝ) : Matrix ρ κ ℝ :=
  Vᵀ * S

theorem projectSnapshots_def {ι ρ κ : Type*} [Fintype ι]
    (V : Matrix ι ρ ℝ) (S : Matrix ι κ ℝ) :
    projectSnapshots V S = Vᵀ * S := by rfl

@[simp]
theorem projectSnapshots_apply {ι ρ κ : Type*} [Fintype ι]
    (V : Matrix ι ρ ℝ) (S : Matrix ι κ ℝ) (a : ρ) (s : κ) :
    projectSnapshots V S a s = (Vᵀ * S) a s := by rfl

/-! ### Standard Lift & Learn Framework -/

/-- Nodewise lifting transformation mapping a `d_s`-component spatial field `y` and auxiliary map
`τ : (Fin d_s → ℝ) → (Fin d_w → ℝ)` to the augmented `(d_s + d_w)`-component lifted state
`[yᵀ, wᵀ]ᵀ`. -/
@[nolint defsWithUnderscore]
def stdLiftState {ι : Type*} {d_s d_w : ℕ}
    (τ : (Fin d_s → ℝ) → (Fin d_w → ℝ)) (y : Fin d_s → ι → ℝ) :
    Fin (d_s + d_w) → ι → ℝ :=
  Fin.append (fun c i ↦ y c i) (fun c i ↦ τ (fun j ↦ y j i) c)

theorem stdLiftState_def {ι : Type*} {d_s d_w : ℕ}
    (τ : (Fin d_s → ℝ) → (Fin d_w → ℝ)) (y : Fin d_s → ι → ℝ) :
    stdLiftState τ y = Fin.append (fun c i ↦ y c i) (fun c i ↦ τ (fun j ↦ y j i) c) := by rfl

@[simp]
theorem stdLiftState_left {ι : Type*} {d_s d_w : ℕ}
    (τ : (Fin d_s → ℝ) → (Fin d_w → ℝ)) (y : Fin d_s → ι → ℝ) (c : Fin d_s) (i : ι) :
    stdLiftState τ y (Fin.castAdd d_w c) i = y c i := by
  simp [stdLiftState]

@[simp]
theorem stdLiftState_right {ι : Type*} {d_s d_w : ℕ}
    (τ : (Fin d_s → ℝ) → (Fin d_w → ℝ)) (y : Fin d_s → ι → ℝ) (c : Fin d_w) (i : ι) :
    stdLiftState τ y (Fin.natAdd d_s c) i = τ (fun j ↦ y j i) c := by
  simp [stdLiftState]

/-- Quadratic vector field `A *ᵥ ybar + B *ᵥ (ybar ⊗ ybar)` governing both the space-discretized
lifted FOM and the postulated standard Lift & Learn ROM. -/
@[nolint defsWithUnderscore]
def quadraticLiftRHS {ν : Type*} [Fintype ν]
    (A : Matrix ν ν ℝ) (B : Matrix ν (ν × ν) ℝ) (ybar : ν → ℝ) : ν → ℝ :=
  A *ᵥ ybar + B *ᵥ vecKronecker ybar ybar

theorem quadraticLiftRHS_def {ν : Type*} [Fintype ν]
    (A : Matrix ν ν ℝ) (B : Matrix ν (ν × ν) ℝ) (ybar : ν → ℝ) :
    quadraticLiftRHS A B ybar = A *ᵥ ybar + B *ᵥ vecKronecker ybar ybar := by rfl

@[simp]
theorem quadraticLiftRHS_apply {ν : Type*} [Fintype ν]
    (A : Matrix ν ν ℝ) (B : Matrix ν (ν × ν) ℝ) (ybar : ν → ℝ) (i : ν) :
    quadraticLiftRHS A B ybar i = (A *ᵥ ybar) i + (B *ᵥ vecKronecker ybar ybar) i := by rfl

/-- Frobenius-norm Operator Inference least-squares residual
`‖Yhatdot - A_r * Yhat - B_r * (Yhat ⊗ Yhat)‖_F` minimized in standard Lift & Learn. -/
@[nolint defsWithUnderscore]
noncomputable def stdLiftOpInfObjective {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Yhatdot Yhat : Matrix ρ κ ℝ) (A_r : Matrix ρ ρ ℝ) (B_r : Matrix ρ (ρ × ρ) ℝ) : ℝ :=
  ‖Yhatdot - A_r * Yhat - B_r * khatriRao Yhat Yhat‖

theorem stdLiftOpInfObjective_def {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Yhatdot Yhat : Matrix ρ κ ℝ) (A_r : Matrix ρ ρ ℝ) (B_r : Matrix ρ (ρ × ρ) ℝ) :
    stdLiftOpInfObjective Yhatdot Yhat A_r B_r =
      ‖Yhatdot - A_r * Yhat - B_r * khatriRao Yhat Yhat‖ := by rfl

/-! ### Space-Discretized Conservative FOM & Energy Quadratization -/

/-- Space-discretized nonlinear FOM energy
`E(q, p) = (1/2) pᵀ p - (1/2) qᵀ D q + ∑ i, g(q_i)` associated with a symmetric discrete Laplacian
`D` and scalar potential density `g`. -/
@[nolint defsWithUnderscore]
noncomputable def conservativeFOMEnergy {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (g : ℝ → ℝ) (q p : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + ∑ i : ι, g (q i)

theorem conservativeFOMEnergy_def {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (g : ℝ → ℝ) (q p : ι → ℝ) :
    conservativeFOMEnergy D g q p =
      (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + ∑ i : ι, g (q i) := by rfl

/-- Trajectory predicate for the space-discretized nonlinear conservative FOM
`q̇ = p`, `ṗ = D q - f_non(q)` on a time domain `s`. -/
@[nolint defsWithUnderscore]
def IsConservativeFOMTrajectoryOn {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (f_non : ℝ → ℝ) (q p : ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t - fun i ↦ f_non (q t i)) t

@[simp]
theorem isConservativeFOMTrajectoryOn_iff {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (f_non : ℝ → ℝ) (q p : ℝ → ι → ℝ) (s : Set ℝ) :
    IsConservativeFOMTrajectoryOn D f_non q p s ↔
      ∀ t ∈ s, HasDerivAt q (p t) t ∧ HasDerivAt p (D *ᵥ q t - fun i ↦ f_non (q t i)) t := by
  rfl

/-- First energy-quadratization lifting map `τ₁(q) = κ * √(g(q))` satisfying `w₁² = κ² g(q)`. -/
@[nolint defsWithUnderscore]
noncomputable def energyQuadW1 (κ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  κ * Real.sqrt (g x)

theorem energyQuadW1_def (κ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    energyQuadW1 κ g x = κ * Real.sqrt (g x) := by rfl

@[simp]
theorem energyQuadW1_sq (κ : ℝ) {g : ℝ → ℝ} {x : ℝ} (hg : 0 ≤ g x) :
    energyQuadW1 κ g x ^ 2 = κ ^ 2 * g x := by
  rw [energyQuadW1_def, mul_pow, Real.sq_sqrt hg]

theorem inv_sq_mul_energyQuadW1_sq {κ : ℝ} (hκ : κ ≠ 0) {g : ℝ → ℝ} {x : ℝ} (hg : 0 ≤ g x) :
    (1 / κ ^ 2) * energyQuadW1 κ g x ^ 2 = g x := by
  rw [energyQuadW1_sq κ hg, one_div, inv_mul_cancel_left₀ (pow_ne_zero 2 hκ)]

/-- Second energy-quadratization lifting map `τ₂(q) = f_non(q) / (κ_bar * τ₁(q))`. -/
@[nolint defsWithUnderscore]
noncomputable def energyQuadW2 (κ κ_bar : ℝ) (g f_non : ℝ → ℝ) (x : ℝ) : ℝ :=
  f_non x / (κ_bar * energyQuadW1 κ g x)

theorem energyQuadW2_def (κ κ_bar : ℝ) (g f_non : ℝ → ℝ) (x : ℝ) :
    energyQuadW2 κ κ_bar g f_non x = f_non x / (κ_bar * energyQuadW1 κ g x) := by rfl

/-- On the strictly positive potential locus `0 < g(q)` with nonzero parameters `κ, κ_bar`, the
scaled product `κ_bar * w₁ * w₂` recovers the exact nonlinear force `f_non(q)`. -/
@[simp]
theorem energyQuadW1_mul_W2 {κ κ_bar : ℝ} (hκ : κ ≠ 0) (hκ_bar : κ_bar ≠ 0)
    {g f_non : ℝ → ℝ} {x : ℝ} (hg : 0 < g x) :
    κ_bar * (energyQuadW1 κ g x * energyQuadW2 κ κ_bar g f_non x) = f_non x := by
  have hsqrt : Real.sqrt (g x) ≠ 0 := Real.sqrt_ne_zero'.mpr hg
  have hw1 : energyQuadW1 κ g x ≠ 0 := mul_ne_zero hκ hsqrt
  rw [energyQuadW2_def]
  field_simp [hκ_bar, hw1]

/-- Chain-rule evolution of the first energy-quadratizing variable `w₁(t) = κ √(g(q(t)))`: when
`g'(q(t)) = f_non(q(t))`, `0 < g(q(t))`, `κ_bar ≠ 0`, and `q'(t) = p(t)`, `w₁` satisfies the
universal quadratic law `ẇ₁ = (κ² κ_bar / 2) w₂ p` independent of the specific nonlinearity `g`.
-/
theorem hasDerivAt_energyQuadW1 {κ κ_bar : ℝ} {g f_non q p : ℝ → ℝ} {t : ℝ}
    (hκ_bar : κ_bar ≠ 0) (hg_pos : 0 < g (q t))
    (hg_deriv : HasDerivAt g (f_non (q t)) (q t))
    (hq : HasDerivAt q (p t) t) :
    HasDerivAt (fun τ ↦ energyQuadW1 κ g (q τ))
      ((κ ^ 2 * κ_bar / 2) * energyQuadW2 κ κ_bar g f_non (q t) * p t) t := by
  have hcomp : HasDerivAt (fun τ ↦ g (q τ)) (f_non (q t) * p t) t := hg_deriv.comp t hq
  have hsqrt := (hcomp.sqrt hg_pos.ne').const_mul κ
  change HasDerivAt (fun τ ↦ energyQuadW1 κ g (q τ)) _ t at hsqrt
  have hsqrt_ne : Real.sqrt (g (q t)) ≠ 0 := Real.sqrt_ne_zero'.mpr hg_pos
  have hrhs : κ * (f_non (q t) * p t / (2 * Real.sqrt (g (q t)))) =
      (κ ^ 2 * κ_bar / 2) * energyQuadW2 κ κ_bar g f_non (q t) * p t := by
    rw [energyQuadW2_def, energyQuadW1_def]
    by_cases hκ : κ = 0
    · simp [hκ]
    · field_simp [hκ, hκ_bar, hsqrt_ne]
  rwa [hrhs] at hsqrt

/-- Non-degeneracy condition on the constant lifting coefficients `α_j, α_{j,1}, ..., α_{j,k}` for
`j = 2, ..., k` (`k = m + 2`), requiring that for each `j` the coefficient set is not identically
zero. -/
@[nolint defsWithUnderscore]
def NonDegenerateLiftCoeffs {m : ℕ}
    (α_q : Fin (m + 1) → ℝ) (α_w : Fin (m + 1) → Fin (m + 2) → ℝ) : Prop :=
  ∀ j : Fin (m + 1), α_q j ≠ 0 ∨ ∃ i : Fin (m + 2), α_w j i ≠ 0

@[simp]
theorem nonDegenerateLiftCoeffs_iff {m : ℕ}
    (α_q : Fin (m + 1) → ℝ) (α_w : Fin (m + 1) → Fin (m + 2) → ℝ) :
    NonDegenerateLiftCoeffs α_q α_w ↔
      ∀ j : Fin (m + 1), α_q j ≠ 0 ∨ ∃ i : Fin (m + 2), α_w j i ≠ 0 := by rfl

/-- Quadratic lifted FOM energy
`E_lift(q, p, w_1, ..., w_k) = (1/2) pᵀ p - (1/2) qᵀ D q + (1 / κ²) w_1ᵀ w_1`
for a lifted system with `k = m + 2` auxiliary variables and lifting scalar `κ`. -/
@[nolint defsWithUnderscore]
noncomputable def liftedFOMEnergy {ι : Type*} {m : ℕ} [Fintype ι]
    (κ : ℝ) (D : Matrix ι ι ℝ) (q p : ι → ℝ) (w : Fin (m + 2) → ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + (1 / κ ^ 2) * (w 0 ⬝ᵥ w 0)

theorem liftedFOMEnergy_def {ι : Type*} {m : ℕ} [Fintype ι]
    (κ : ℝ) (D : Matrix ι ι ℝ) (q p : ι → ℝ) (w : Fin (m + 2) → ι → ℝ) :
    liftedFOMEnergy κ D q p w =
      (1 / 2 : ℝ) * (p ⬝ᵥ p) - (1 / 2 : ℝ) * (q ⬝ᵥ (D *ᵥ q)) + (1 / κ ^ 2) * (w 0 ⬝ᵥ w 0) := by
  rfl

/-- Trajectory predicate for the general `k = m + 2`-auxiliary-variable quadratic lifted FOM:
`q̇ = p`, `ṗ = D q - κ_bar (w_1 ⊙ w_2)`, `ẇ_1 = (κ² κ_bar / 2) (w_2 ⊙ p)`, and
`ẇ_j = (α_j q + ∑ i, α_{j,i} w_i) ⊙ p` for `j = 2, ..., k` (indexed as `j.succ` for
`j : Fin (m + 1)`). -/
@[nolint defsWithUnderscore]
def IsLiftedFOMTrajectoryOn {ι : Type*} {m : ℕ} [Fintype ι]
    (κ κ_bar : ℝ) (D : Matrix ι ι ℝ) (α_q : Fin (m + 1) → ℝ)
    (α_w : Fin (m + 1) → Fin (m + 2) → ℝ)
    (q p : ℝ → ι → ℝ) (w : Fin (m + 2) → ℝ → ι → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt q (p t) t ∧
    HasDerivAt p (D *ᵥ q t - κ_bar • (w 0 t * w 1 t)) t ∧
    HasDerivAt (w 0) ((κ ^ 2 * κ_bar / 2) • (w 1 t * p t)) t ∧
    ∀ j : Fin (m + 1),
      HasDerivAt (w j.succ)
        ((α_q j • q t + ∑ i : Fin (m + 2), α_w j i • w i t) * p t) t

@[simp]
theorem isLiftedFOMTrajectoryOn_iff {ι : Type*} {m : ℕ} [Fintype ι]
    (κ κ_bar : ℝ) (D : Matrix ι ι ℝ) (α_q : Fin (m + 1) → ℝ)
    (α_w : Fin (m + 1) → Fin (m + 2) → ℝ)
    (q p : ℝ → ι → ℝ) (w : Fin (m + 2) → ℝ → ι → ℝ) (s : Set ℝ) :
    IsLiftedFOMTrajectoryOn κ κ_bar D α_q α_w q p w s ↔
      ∀ t ∈ s,
        HasDerivAt q (p t) t ∧
        HasDerivAt p (D *ᵥ q t - κ_bar • (w 0 t * w 1 t)) t ∧
        HasDerivAt (w 0) ((κ ^ 2 * κ_bar / 2) • (w 1 t * p t)) t ∧
        ∀ j : Fin (m + 1),
          HasDerivAt (w j.succ)
            ((α_q j • q t + ∑ i : Fin (m + 2), α_w j i • w i t) * p t) t := by rfl

/-! ### Structure-Preserving Lift & Learn ROM & Perturbed Lifted Energy -/

/-- Analytical quadratic reduced operator `Ĥ_p = (-κ_bar) • quadCrossOp Φ V_1 V_2` in the
momentum equation of the structure-preserving Lift & Learn ROM. -/
@[nolint defsWithUnderscore]
def spLiftHp {ι ρ : Type*} [Fintype ι]
    (κ_bar : ℝ) (Φ V₁ V₂ : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  (-κ_bar) • quadCrossOp Φ V₁ V₂

theorem spLiftHp_def {ι ρ : Type*} [Fintype ι]
    (κ_bar : ℝ) (Φ V₁ V₂ : Matrix ι ρ ℝ) :
    spLiftHp κ_bar Φ V₁ V₂ = (-κ_bar) • quadCrossOp Φ V₁ V₂ := by rfl

/-- Analytical quadratic reduced operator `Ĥ_{w_1} = (κ² κ_bar / 2) • quadCrossOp V_1 V_2 Φ` in
the first auxiliary equation of the structure-preserving Lift & Learn ROM. -/
@[nolint defsWithUnderscore]
noncomputable def spLiftHw1 {ι ρ : Type*} [Fintype ι]
    (κ κ_bar : ℝ) (Φ V₁ V₂ : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  (κ ^ 2 * κ_bar / 2) • quadCrossOp V₁ V₂ Φ

theorem spLiftHw1_def {ι ρ : Type*} [Fintype ι]
    (κ κ_bar : ℝ) (Φ V₁ V₂ : Matrix ι ρ ℝ) :
    spLiftHw1 κ κ_bar Φ V₁ V₂ = (κ ^ 2 * κ_bar / 2) • quadCrossOp V₁ V₂ Φ := by rfl

/-- Analytical quadratic reduced operator `Ĥ_{w_j} = α_j quadCrossOp V_j Φ Φ` coupling `qhat ⊗ phat`
in the `(j + 2)`-th auxiliary equation. -/
@[nolint defsWithUnderscore]
def spLiftHwq {ι ρ : Type*} [Fintype ι]
    (α_j : ℝ) (Φ V_j : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  α_j • quadCrossOp V_j Φ Φ

theorem spLiftHwq_def {ι ρ : Type*} [Fintype ι]
    (α_j : ℝ) (Φ V_j : Matrix ι ρ ℝ) :
    spLiftHwq α_j Φ V_j = α_j • quadCrossOp V_j Φ Φ := by rfl

/-- Analytical quadratic reduced operator `Ĥ_{w_{j,i}} = α_{j,i} quadCrossOp V_j V_i Φ` coupling
`what_i ⊗ phat` in the `(j + 2)`-th auxiliary equation. -/
@[nolint defsWithUnderscore]
def spLiftHww {ι ρ : Type*} [Fintype ι]
    (α_ji : ℝ) (Φ V_j V_i : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  α_ji • quadCrossOp V_j V_i Φ

theorem spLiftHww_def {ι ρ : Type*} [Fintype ι]
    (α_ji : ℝ) (Φ V_j V_i : Matrix ι ρ ℝ) :
    spLiftHww α_ji Φ V_j V_i = α_ji • quadCrossOp V_j V_i Φ := by rfl

/-- Trajectory predicate for the structure-preserving Lift & Learn ROM in projected Hadamard
product form. -/
@[nolint defsWithUnderscore]
def IsSpLiftROMHadamardTrajectoryOn {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ κ_bar : ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (α_q : Fin (m + 1) → ℝ) (α_w : Fin (m + 1) → Fin (m + 2) → ℝ)
    (Dhat : Matrix ρ ρ ℝ)
    (qhat phat : ℝ → ρ → ℝ) (what : Fin (m + 2) → ℝ → ρ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt qhat (phat t) t ∧
    HasDerivAt phat
      (Dhat *ᵥ qhat t - κ_bar • (Φᵀ *ᵥ ((V 0 *ᵥ what 0 t) * (V 1 *ᵥ what 1 t)))) t ∧
    HasDerivAt (what 0)
      ((κ ^ 2 * κ_bar / 2) • ((V 0)ᵀ *ᵥ ((V 1 *ᵥ what 1 t) * (Φ *ᵥ phat t)))) t ∧
    ∀ j : Fin (m + 1),
      HasDerivAt (what j.succ)
        ((V j.succ)ᵀ *ᵥ
          (((α_q j • (Φ *ᵥ qhat t) + ∑ i : Fin (m + 2), α_w j i • (V i *ᵥ what i t)) *
            (Φ *ᵥ phat t)))) t

@[simp]
theorem isSpLiftROMHadamardTrajectoryOn_iff {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ κ_bar : ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (α_q : Fin (m + 1) → ℝ) (α_w : Fin (m + 1) → Fin (m + 2) → ℝ)
    (Dhat : Matrix ρ ρ ℝ)
    (qhat phat : ℝ → ρ → ℝ) (what : Fin (m + 2) → ℝ → ρ → ℝ) (s : Set ℝ) :
    IsSpLiftROMHadamardTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s ↔
      ∀ t ∈ s,
        HasDerivAt qhat (phat t) t ∧
        HasDerivAt phat
          (Dhat *ᵥ qhat t - κ_bar • (Φᵀ *ᵥ ((V 0 *ᵥ what 0 t) * (V 1 *ᵥ what 1 t)))) t ∧
        HasDerivAt (what 0)
          ((κ ^ 2 * κ_bar / 2) • ((V 0)ᵀ *ᵥ ((V 1 *ᵥ what 1 t) * (Φ *ᵥ phat t)))) t ∧
        ∀ j : Fin (m + 1),
          HasDerivAt (what j.succ)
            ((V j.succ)ᵀ *ᵥ
              (((α_q j • (Φ *ᵥ qhat t) + ∑ i : Fin (m + 2), α_w j i • (V i *ᵥ what i t)) *
                (Φ *ᵥ phat t)))) t := by rfl

/-- Trajectory predicate for the structure-preserving Lift & Learn ROM in analytical Kronecker
operator form. -/
@[nolint defsWithUnderscore]
def IsSpLiftROMKroneckerTrajectoryOn {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ κ_bar : ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (α_q : Fin (m + 1) → ℝ) (α_w : Fin (m + 1) → Fin (m + 2) → ℝ)
    (Dhat : Matrix ρ ρ ℝ)
    (qhat phat : ℝ → ρ → ℝ) (what : Fin (m + 2) → ℝ → ρ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt qhat (phat t) t ∧
    HasDerivAt phat
      (Dhat *ᵥ qhat t +
        spLiftHp κ_bar Φ (V 0) (V 1) *ᵥ vecKronecker (what 0 t) (what 1 t)) t ∧
    HasDerivAt (what 0)
      (spLiftHw1 κ κ_bar Φ (V 0) (V 1) *ᵥ vecKronecker (what 1 t) (phat t)) t ∧
    ∀ j : Fin (m + 1),
      HasDerivAt (what j.succ)
        (spLiftHwq (α_q j) Φ (V j.succ) *ᵥ vecKronecker (qhat t) (phat t) +
          ∑ i : Fin (m + 2),
            spLiftHww (α_w j i) Φ (V j.succ) (V i) *ᵥ vecKronecker (what i t) (phat t)) t

@[simp]
theorem isSpLiftROMKroneckerTrajectoryOn_iff {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ κ_bar : ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (α_q : Fin (m + 1) → ℝ) (α_w : Fin (m + 1) → Fin (m + 2) → ℝ)
    (Dhat : Matrix ρ ρ ℝ)
    (qhat phat : ℝ → ρ → ℝ) (what : Fin (m + 2) → ℝ → ρ → ℝ) (s : Set ℝ) :
    IsSpLiftROMKroneckerTrajectoryOn κ κ_bar Φ V α_q α_w Dhat qhat phat what s ↔
      ∀ t ∈ s,
        HasDerivAt qhat (phat t) t ∧
        HasDerivAt phat
          (Dhat *ᵥ qhat t +
            spLiftHp κ_bar Φ (V 0) (V 1) *ᵥ vecKronecker (what 0 t) (what 1 t)) t ∧
        HasDerivAt (what 0)
          (spLiftHw1 κ κ_bar Φ (V 0) (V 1) *ᵥ vecKronecker (what 1 t) (phat t)) t ∧
        ∀ j : Fin (m + 1),
          HasDerivAt (what j.succ)
            (spLiftHwq (α_q j) Φ (V j.succ) *ᵥ vecKronecker (qhat t) (phat t) +
              ∑ i : Fin (m + 2),
                spLiftHww (α_w j i) Φ (V j.succ) (V i) *ᵥ
                  vecKronecker (what i t) (phat t)) t := by rfl

/-- Intrusively projected linear reduced operator `D̃ := Φᵀ D Φ`. -/
@[nolint defsWithUnderscore]
def intrusiveLinearOp {ι ρ : Type*} [Fintype ι]
    (Φ : Matrix ι ρ ℝ) (D : Matrix ι ι ℝ) : Matrix ρ ρ ℝ :=
  Φᵀ * D * Φ

theorem intrusiveLinearOp_def {ι ρ : Type*} [Fintype ι]
    (Φ : Matrix ι ρ ℝ) (D : Matrix ι ι ℝ) :
    intrusiveLinearOp Φ D = Φᵀ * D * Φ := by rfl

/-- Intrusive lifted ROM energy `Ẽ_lift(qhat, phat, what) := E_lift(Φ qhat, Φ phat, V_1 what_1, …)`
evaluated on the lifted state approximation. -/
@[nolint defsWithUnderscore]
noncomputable def intrusiveLiftedEnergy {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ : ℝ) (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) : ℝ :=
  liftedFOMEnergy κ D (Φ *ᵥ qhat) (Φ *ᵥ phat) (fun i ↦ V i *ᵥ what i)

theorem intrusiveLiftedEnergy_def {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ : ℝ) (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) :
    intrusiveLiftedEnergy κ D Φ V qhat phat what =
      liftedFOMEnergy κ D (Φ *ᵥ qhat) (Φ *ᵥ phat) (fun i ↦ V i *ᵥ what i) := by rfl

/-- Quadratic energy perturbation `ΔE_lift(qhat) := (1/2) qhatᵀ (Φᵀ D Φ - Dhat) qhat` separating the
intrusively projected lifted energy from the learned ROM energy. -/
@[nolint defsWithUnderscore]
noncomputable def deltaLiftedEnergy {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat : ρ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (qhat ⬝ᵥ ((intrusiveLinearOp Φ D - Dhat) *ᵥ qhat))

theorem deltaLiftedEnergy_def {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat : ρ → ℝ) :
    deltaLiftedEnergy D Φ Dhat qhat =
      (1 / 2 : ℝ) * (qhat ⬝ᵥ ((intrusiveLinearOp Φ D - Dhat) *ᵥ qhat)) := by rfl

/-- Perturbed lifted FOM energy `Ê_lift := E_lift(Φ qhat, Φ phat, V_1 what_1, …) + ΔE_lift(qhat)`
conserved by the structure-preserving Lift & Learn ROM. -/
@[nolint defsWithUnderscore]
noncomputable def perturbedLiftedEnergy {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ : ℝ) (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (Dhat : Matrix ρ ρ ℝ) (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) : ℝ :=
  intrusiveLiftedEnergy κ D Φ V qhat phat what + deltaLiftedEnergy D Φ Dhat qhat

theorem perturbedLiftedEnergy_def {ι ρ : Type*} {m : ℕ} [Fintype ι] [Fintype ρ]
    (κ : ℝ) (D : Matrix ι ι ℝ) (Φ : Matrix ι ρ ℝ) (V : Fin (m + 2) → Matrix ι ρ ℝ)
    (Dhat : Matrix ρ ρ ℝ) (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) :
    perturbedLiftedEnergy κ D Φ V Dhat qhat phat what =
      intrusiveLiftedEnergy κ D Φ V qhat phat what + deltaLiftedEnergy D Φ Dhat qhat := by rfl

/-- Intrinsic quadratic energy
`(1/2) phatᵀ phat - (1/2) qhatᵀ Dhat qhat + (1 / κ²) what_1ᵀ what_1` of the learned
structure-preserving Lift & Learn ROM. -/
@[nolint defsWithUnderscore]
noncomputable def romIntrinsicEnergy {ρ : Type*} {m : ℕ} [Fintype ρ]
    (κ : ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (phat ⬝ᵥ phat) - (1 / 2 : ℝ) * (qhat ⬝ᵥ (Dhat *ᵥ qhat)) +
    (1 / κ ^ 2) * (what 0 ⬝ᵥ what 0)

theorem romIntrinsicEnergy_def {ρ : Type*} {m : ℕ} [Fintype ρ]
    (κ : ℝ) (Dhat : Matrix ρ ρ ℝ) (qhat phat : ρ → ℝ) (what : Fin (m + 2) → ρ → ℝ) :
    romIntrinsicEnergy κ Dhat qhat phat what =
      (1 / 2 : ℝ) * (phat ⬝ᵥ phat) - (1 / 2 : ℝ) * (qhat ⬝ᵥ (Dhat *ᵥ qhat)) +
        (1 / κ ^ 2) * (what 0 ⬝ᵥ what 0) := by rfl

/-- Frobenius-norm objective `‖Phatdot - Ĥ_p (What_1 ⊗ What_2) - Dhat Qhat‖_F` of the symmetric
constrained Operator Inference optimization problem. -/
@[nolint defsWithUnderscore]
noncomputable def spLiftOpInfObjective {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Phatdot : Matrix ρ κ ℝ) (Hp : Matrix ρ (ρ × ρ) ℝ)
    (What₁ What₂ Qhat : Matrix ρ κ ℝ) (Dhat : Matrix ρ ρ ℝ) : ℝ :=
  ‖Phatdot - Hp * khatriRao What₁ What₂ - Dhat * Qhat‖

theorem spLiftOpInfObjective_def {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Phatdot : Matrix ρ κ ℝ) (Hp : Matrix ρ (ρ × ρ) ℝ)
    (What₁ What₂ Qhat : Matrix ρ κ ℝ) (Dhat : Matrix ρ ρ ℝ) :
    spLiftOpInfObjective Phatdot Hp What₁ What₂ Qhat Dhat =
      ‖Phatdot - Hp * khatriRao What₁ What₂ - Dhat * Qhat‖ := by rfl

/-! ### Hamiltonian Operator Inference and Evaluation Metrics -/

/-- Trajectory predicate for the Hamiltonian Operator Inference (HOpInf) ROM
`q̂̇ = Dhat_q p̂`, `p̂̇ = Dhat_p q̂ + Φᵀ f_non(Φ q̂)`. -/
@[nolint defsWithUnderscore]
def IsHOpInfROMTrajectoryOn {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ : Matrix ι ρ ℝ) (f_non : (ι → ℝ) → (ι → ℝ))
    (Dhat_q Dhat_p : Matrix ρ ρ ℝ) (qhat phat : ℝ → ρ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt qhat (Dhat_q *ᵥ phat t) t ∧
    HasDerivAt phat (Dhat_p *ᵥ qhat t + Φᵀ *ᵥ f_non (Φ *ᵥ qhat t)) t

@[simp]
theorem isHOpInfROMTrajectoryOn_iff {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (Φ : Matrix ι ρ ℝ) (f_non : (ι → ℝ) → (ι → ℝ))
    (Dhat_q Dhat_p : Matrix ρ ρ ℝ) (qhat phat : ℝ → ρ → ℝ) (s : Set ℝ) :
    IsHOpInfROMTrajectoryOn Φ f_non Dhat_q Dhat_p qhat phat s ↔
      ∀ t ∈ s,
        HasDerivAt qhat (Dhat_q *ᵥ phat t) t ∧
        HasDerivAt phat (Dhat_p *ᵥ qhat t + Φᵀ *ᵥ f_non (Φ *ᵥ qhat t)) t := by rfl

/-- Decoupled Frobenius-norm least-squares objective `‖Qhatdot - Dhat_q Phat‖_F` for inferring the
symmetric reduced operator `Dhat_q` in HOpInf. -/
@[nolint defsWithUnderscore]
noncomputable def hopInfQObjective {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Qhatdot Phat : Matrix ρ κ ℝ) (Dhat_q : Matrix ρ ρ ℝ) : ℝ :=
  ‖Qhatdot - Dhat_q * Phat‖

theorem hopInfQObjective_def {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Qhatdot Phat : Matrix ρ κ ℝ) (Dhat_q : Matrix ρ ρ ℝ) :
    hopInfQObjective Qhatdot Phat Dhat_q = ‖Qhatdot - Dhat_q * Phat‖ := by rfl

/-- Decoupled Frobenius-norm least-squares objective `‖Phatdot - Fhat_non(Qhat) - Dhat_p Qhat‖_F`
for inferring the symmetric reduced operator `Dhat_p` in HOpInf. -/
@[nolint defsWithUnderscore]
noncomputable def hopInfPObjective {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Phatdot Fhat_non Qhat : Matrix ρ κ ℝ) (Dhat_p : Matrix ρ ρ ℝ) : ℝ :=
  ‖Phatdot - Fhat_non - Dhat_p * Qhat‖

theorem hopInfPObjective_def {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (Phatdot Fhat_non Qhat : Matrix ρ κ ℝ) (Dhat_p : Matrix ρ ρ ℝ) :
    hopInfPObjective Phatdot Fhat_non Qhat Dhat_p = ‖Phatdot - Fhat_non - Dhat_p * Qhat‖ := by rfl

/-- Relative state approximation error `‖Q - Φ Qhat‖_F^2 / ‖Q‖_F^2` over a snapshot ensemble. -/
@[nolint defsWithUnderscore]
noncomputable def relativeStateError {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]
    (Q : Matrix ι κ ℝ) (Φ : Matrix ι ρ ℝ) (Qhat : Matrix ρ κ ℝ) : ℝ :=
  ‖Q - Φ * Qhat‖ ^ 2 / ‖Q‖ ^ 2

theorem relativeStateError_def {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] [Fintype κ]
    (Q : Matrix ι κ ℝ) (Φ : Matrix ι ρ ℝ) (Qhat : Matrix ρ κ ℝ) :
    relativeStateError Q Φ Qhat = ‖Q - Φ * Qhat‖ ^ 2 / ‖Q‖ ^ 2 := by rfl

/-- ROM cost-accuracy efficacy metric `1 / (relErr * wallClockTime)`. -/
@[nolint defsWithUnderscore]
noncomputable def romEfficacy (relErr wallClockTime : ℝ) : ℝ :=
  1 / (relErr * wallClockTime)

theorem romEfficacy_def (relErr wallClockTime : ℝ) :
    romEfficacy relErr wallClockTime = 1 / (relErr * wallClockTime) := by rfl

/-- Instantaneous FOM energy error `|E(Φ qhat(t), Φ phat(t)) - E(Φ qhat(0), Φ phat(0))|`
evaluating the nonlinear FOM energy on reconstructed ROM trajectories. -/
@[nolint defsWithUnderscore]
def fomEnergyError {ι ρ : Type*} [Fintype ρ]
    (E : (ι → ℝ) → (ι → ℝ) → ℝ) (Φ : Matrix ι ρ ℝ)
    (qhat phat : ℝ → ρ → ℝ) (t : ℝ) : ℝ :=
  |E (Φ *ᵥ qhat t) (Φ *ᵥ phat t) - E (Φ *ᵥ qhat 0) (Φ *ᵥ phat 0)|

theorem fomEnergyError_def {ι ρ : Type*} [Fintype ρ]
    (E : (ι → ℝ) → (ι → ℝ) → ℝ) (Φ : Matrix ι ρ ℝ)
    (qhat phat : ℝ → ρ → ℝ) (t : ℝ) :
    fomEnergyError E Φ qhat phat t =
      |E (Φ *ᵥ qhat t) (Φ *ᵥ phat t) - E (Φ *ᵥ qhat 0) (Φ *ᵥ phat 0)| := by rfl

end

end Papers.arxiv_2507_00301
