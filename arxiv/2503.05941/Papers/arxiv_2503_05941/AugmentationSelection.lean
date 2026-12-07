module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Avinash Kumar,
"Choosing Augmentation Parameters in OSQP- A New Approach based on Conjugate Directions",
arXiv:2503.05941 (v2), https://arxiv.org/abs/2503.05941v2.
Original paper copyright (c) 2025 Avinash Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ConjugateDirection.Simultaneous
public import Papers.arxiv_2503_05941.OsqpBackground

import Mathlib.Algebra.Order.Star.Real

/-!
# Choosing Augmentation Parameters in OSQP via Cached Conjugate Directions

Lean 4 formalization of the conjugate-direction augmentation-selection theory, decoupled offline
algebraic equations, scalability-invariance, residual-based adaptive diagonal augmentation updates,
online cached-conjugate-direction OSQP iteration, and concrete benchmark witnesses from Sections III
and IV of Avinash Kumar, *Choosing Augmentation Parameters in OSQP- A New Approach based on
Conjugate Directions* (`v1.tex`, `arXiv:2503.05941v2`):

1. **Standard-basis decomposition and expanded conjugacy identity**: standard basis vectors
   `stdBasisVec`, coordinate expansion `coordVec`, constraint-transpose columns `transposeCol`,
   expanded primal and augmentation coordinate bilinear forms `primalCoordQuad` and `augCoordQuad`,
   exact dot-product identities with `P + σ • 1`, `Aᵀ * Matrix.diagonal ρ * A`, and
   `osqpReducedMatrix P A σ ρ`, and necessity/sufficiency characterizations
   `conjugateDirections_osqpReducedMatrix_eq1` /
   `isConjugateDirections_osqpReducedMatrix_iff_eq1`.
2. **Decoupled offline system, scalability-invariance, and unconditional offline solvability**:
   decoupled conjugacy predicate `IsDecoupledConjugate`, bridge to `Matrix.IsSimultaneousConjugate`,
   scalability-invariance under `ρ ↦ a • ρ` (`IsDecoupledConjugate.smul_rho`,
   `isDecoupledConjugate_smul_rho_iff`), preservation of `IsConjugateDirections` for all `a : ℝ`,
   and unconditional offline solvability `exists_offline_decoupledConjugate`.
3. **Adaptive augmentation updates, online cached-CD OSQP algorithm, and KKT fixed points**:
   residuals `osqpPrimalResidual` and `osqpDualResidual`, Stellato–Boyd initialization
   `boydInitRho`, $\ell^\infty$ sup-norm lemmas `le_norm_pi_abs` and `norm_pi_eq_sup`, adaptive
   scaling `osqpAugUpdateScale` and `osqpUpdateRho` with automatic denominator positivity, online
   cached-CD OSQP iteration `OsqpOnlineState`, `osqpOnlineStep`, and `osqpOnlineIter`, all-step
   invariance and exact step agreement with `osqpIndirectStep` and `cgIter`
   (`osqpOnlineIter_invariance_and_exact_step`), $N_c$ freezing (`osqpOnlineIter_rho_eq_of_le`),
   positive-definite preservation (`posDef_diagonal_osqpOnlineIter_rho`), and global QP optimality
   plus fixed-point stationarity (`isMinOn_and_fixedPoint_of_zero_residuals`).
4. **Sharpness and concrete `Fin 2` / `Fin 4` instantiations**: non-invariance sharpness of coupled
   versus decoupled conjugacy (`exists_conjugateDirections_not_isDecoupledConjugate_fin2`), an
   explicit integer/rational `Fin 2` witness (`augmentationSelection_fin2_witness`), and the `Fin 4`
   Section IV benchmark (`kumarSection4_fin4_offline_and_online`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2503_05941`:

- **Standard-basis coordinate expansion and coupled conjugacy equation**:
  `stdBasisVec`, `stdBasisVec_def`, `stdBasisVec_self`, `stdBasisVec_ne`, `coordVec`,
  `coordVec_def`, `coordVec_eq_self`, `transposeCol`, `transposeCol_def`, `transposeCol_apply`,
  `transposeCol_eq_sum_stdBasisVec`, `primalCoordQuad`, `primalCoordQuad_def`, `augCoordQuad`,
  `augCoordQuad_def`, `primalCoordQuad_eq_dotProduct`, `augCoordQuad_eq_dotProduct`,
  `primalCoordQuad_add_augCoordQuad`, `conjugateDirections_osqpReducedMatrix_eq1`,
  `isConjugateDirections_osqpReducedMatrix_iff_eq1`.
- **Decoupled offline system, scalability-invariance, and offline existence**:
  `IsDecoupledConjugate`, `isDecoupledConjugate_def`, `isDecoupledConjugate_iff`,
  `isSimultaneousConjugate_iff_isDecoupledConjugate`, `augCoordQuad_smul_rho`,
  `IsDecoupledConjugate.smul_rho`, `isDecoupledConjugate_smul_rho_iff`,
  `IsDecoupledConjugate.eq1`, `IsDecoupledConjugate.isConjugateDirections`,
  `IsDecoupledConjugate.isConjugateDirections_smul`, `exists_offline_decoupledConjugate`.
- **Residuals, adaptive augmentation updates, online cached-CD OSQP, and KKT fixed points**:
  `osqpPrimalResidual`, `osqpPrimalResidual_def`, `osqpPrimalResidual_apply`, `osqpDualResidual`,
  `osqpDualResidual_def`, `osqpDualResidual_apply`, `boydInitRho`, `boydInitRho_def`,
  `boydInitRho_of_ne`, `boydInitRho_of_eq`, `boydInitRho_pos`, `posDef_diagonal_boydInitRho`,
  `le_norm_pi_abs`, `norm_pi_eq_sup`, `osqpAugUpdateScale`, `osqpAugUpdateScale_def`,
  `osqpUpdateRho`, `osqpUpdateRho_def`, `osqpUpdateRho_apply`, `osqpAugUpdateScale_nonneg`,
  `max_norm_mulVec_z_pos_of_primalResidual_ne_zero`,
  `max_norm_dualTerms_pos_of_dualResidual_ne_zero`, `osqpAugUpdateScale_pos`, `osqpUpdateRho_pos`,
  `posDef_diagonal_osqpUpdateRho`, `OsqpOnlineState`, `osqpOnlineStep`, `osqpOnlineStep_def`,
  `osqpOnlineStep_state`, `osqpOnlineStep_ρ`, `osqpOnlineIter`, `osqpOnlineIter_zero`,
  `osqpOnlineIter_succ`, `exists_nonneg_smul_osqpOnlineIter_rho`,
  `osqpOnlineIter_invariance_and_exact_step`, `osqpOnlineIter_rho_eq_of_le`,
  `posDef_diagonal_osqpOnlineIter_rho`, `isMinOn_and_fixedPoint_of_zero_residuals`,
  `osqpOnlineStep_state_eq_of_zero_residuals`.
- **Sharpness and concrete `Fin 2` / `Fin 4` benchmark instantiations**:
  `exists_conjugateDirections_not_isDecoupledConjugate_fin2`,
  `augmentationSelection_fin2_witness`, `kumarSection4_fin4_offline_and_online`.

## Source correspondence

Anchored to `v1.tex` (`arXiv:2503.05941v2`, Sections III–IV):

- `\label{prop1}`, `\label{eq_1}` (Proposition 1 and Equation (6)): `stdBasisVec`, `coordVec`,
  `transposeCol`, `transposeCol_eq_sum_stdBasisVec`, `primalCoordQuad`, `augCoordQuad`,
  `primalCoordQuad_eq_dotProduct`, `augCoordQuad_eq_dotProduct`,
  `primalCoordQuad_add_augCoordQuad`, `conjugateDirections_osqpReducedMatrix_eq1`,
  `isConjugateDirections_osqpReducedMatrix_iff_eq1`.
- `\label{eq_p_si}` and Offline Computation box (Equation (7), scalability-invariance, and offline
  solvability): `IsDecoupledConjugate`, `isSimultaneousConjugate_iff_isDecoupledConjugate`,
  `augCoordQuad_smul_rho`, `IsDecoupledConjugate.smul_rho`, `isDecoupledConjugate_smul_rho_iff`,
  `IsDecoupledConjugate.eq1`, `IsDecoupledConjugate.isConjugateDirections`,
  `IsDecoupledConjugate.isConjugateDirections_smul`, `exists_offline_decoupledConjugate`,
  `exists_conjugateDirections_not_isDecoupledConjugate_fin2`.
- `\label{rho_init_boyd}` (Equation (8), Stellato–Boyd initialization): `boydInitRho`,
  `boydInitRho_of_ne`, `boydInitRho_of_eq`, `boydInitRho_pos`, `posDef_diagonal_boydInitRho`.
- `\label{eq_upd_aug}` (Equation (9), residual-ratio update of $\varrho$): `osqpPrimalResidual`,
  `osqpDualResidual`, `le_norm_pi_abs`, `norm_pi_eq_sup`, `osqpAugUpdateScale`, `osqpUpdateRho`,
  `osqpAugUpdateScale_nonneg`, `max_norm_mulVec_z_pos_of_primalResidual_ne_zero`,
  `max_norm_dualTerms_pos_of_dualResidual_ne_zero`, `osqpAugUpdateScale_pos`, `osqpUpdateRho_pos`,
  `posDef_diagonal_osqpUpdateRho`.
- Online Computation box and `\label{tab:my_label}` (Online cached-CD OSQP iteration, $N_c$ freeze,
  exact step agreement with CG, and Section IV $4 \times 4$ benchmark): `OsqpOnlineState`,
  `osqpOnlineStep`, `osqpOnlineIter`, `exists_nonneg_smul_osqpOnlineIter_rho`,
  `osqpOnlineIter_invariance_and_exact_step`, `osqpOnlineIter_rho_eq_of_le`,
  `posDef_diagonal_osqpOnlineIter_rho`, `isMinOn_and_fixedPoint_of_zero_residuals`,
  `osqpOnlineStep_state_eq_of_zero_residuals`, `augmentationSelection_fin2_witness`,
  `kumarSection4_fin4_offline_and_online`.

## Formalization Notes

See `README.md#formalization-notes` for the dummy summation index collision and off-diagonal
index typo (`i \neq j` instead of `k \neq j`) in Equations (6) and (7) of `v1.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2503_05941

open Optimization PaperLib.Optimization Matrix PaperLib.Matrix Set

/-- Compatibility alias for `PaperLib.Matrix.IsSimultaneousConjugate`. -/
abbrev _root_.Matrix.IsSimultaneousConjugate {ι κ : Type*} [Fintype ι]
    (M N : Matrix ι ι ℝ) (d : κ → ι → ℝ) : Prop :=
  PaperLib.Matrix.IsSimultaneousConjugate M N d

/-! ### 1. Standard-Basis Decomposition and Expanded Conjugacy Identity -/

section StandardBasisAndProposition1

/-- The `k`-th standard basis vector $\mathbf{e}_k \in \mathbb{R}^n$ (`Pi.single k 1`). -/
def stdBasisVec {n : ℕ} (k : Fin n) : Fin n → ℝ := Pi.single k 1
/-- Definitional expansion of `stdBasisVec`. -/
theorem stdBasisVec_def {n : ℕ} (k : Fin n) : stdBasisVec k = Pi.single k 1 := rfl
/-- Diagonal evaluation `stdBasisVec k k = 1`. -/
@[simp, grind =] theorem stdBasisVec_self {n : ℕ} (k : Fin n) : stdBasisVec k k = 1 :=
  Pi.single_eq_same k 1
/-- Off-diagonal evaluation `stdBasisVec k j = 0` for `j ≠ k`. -/
theorem stdBasisVec_ne {n : ℕ} {k j : Fin n} (h : j ≠ k) : stdBasisVec k j = 0 :=
  Pi.single_eq_of_ne h 1

/-- Standard-basis coordinate expansion $\sum_{k=1}^n \alpha_k \mathbf{e}_k$ of `α : Fin n → ℝ`. -/
def coordVec {n : ℕ} (α : Fin n → ℝ) : Fin n → ℝ := ∑ k : Fin n, α k • stdBasisVec k
/-- Definitional expansion of `coordVec`. -/
theorem coordVec_def {n : ℕ} (α : Fin n → ℝ) : coordVec α = ∑ k : Fin n, α k • stdBasisVec k := rfl
/-- Expanding `α : Fin n → ℝ` in `stdBasisVec` recovers `α`. -/
@[simp, grind =] theorem coordVec_eq_self {n : ℕ} (α : Fin n → ℝ) : coordVec α = α := by
  ext j; simp [coordVec_def, stdBasisVec_def, Pi.single_apply]

/-- The `l`-th column $\mathbf{a}_l \in \mathbb{R}^n$ of $A^\top$ (`fun k ↦ A l k`). -/
def transposeCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (l : Fin m) : Fin n → ℝ := fun k ↦ A l k
/-- Definitional expansion of `transposeCol`. -/
theorem transposeCol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (l : Fin m) :
    transposeCol A l = fun k ↦ A l k := rfl
/-- Coordinate evaluation of `transposeCol`. -/
@[simp, grind =] theorem transposeCol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (l : Fin m) (k : Fin n) : transposeCol A l k = A l k := rfl

/-- Standard-basis decomposition $\mathbf{a}_l = \sum_{k=1}^n a_{lk} \mathbf{e}_k$ of column `l`
of $A^\top$. -/
theorem transposeCol_eq_sum_stdBasisVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (l : Fin m) :
    transposeCol A l = ∑ k : Fin n, A l k • stdBasisVec k := by
  rw [← coordVec_def, coordVec_eq_self]; rfl

/-- Primal regularized coordinate bilinear form
$\left(\sum_{k=1}^n u_k \mathbf{e}_k\right)^\top (P + \sigma I)
\left(\sum_{k=1}^n v_k \mathbf{e}_k\right)$ on `Fin n → ℝ`. -/
def primalCoordQuad {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (u v : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, u k • stdBasisVec k) ⬝ᵥ ((P + σ • 1) *ᵥ (∑ k : Fin n, v k • stdBasisVec k))
/-- Definitional expansion of `primalCoordQuad`. -/
theorem primalCoordQuad_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (u v : Fin n → ℝ) :
    primalCoordQuad P σ u v =
      (∑ k : Fin n, u k • stdBasisVec k) ⬝ᵥ
        ((P + σ • 1) *ᵥ (∑ k : Fin n, v k • stdBasisVec k)) := rfl

/-- Expanded augmentation coordinate bilinear form splitting diagonal ($j = k$) and off-diagonal
($j \neq k$) constraint interactions across rows `l : Fin m`. -/
def augCoordQuad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Fin m → ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ l : Fin m, ρ l * ((∑ k : Fin n, u k * (A l k) ^ 2 * v k) +
    ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, A l k * A l j * u k * v j)
/-- Definitional expansion of `augCoordQuad`. -/
theorem augCoordQuad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Fin m → ℝ)
    (u v : Fin n → ℝ) :
    augCoordQuad A ρ u v = ∑ l : Fin m, ρ l * ((∑ k : Fin n, u k * (A l k) ^ 2 * v k) +
      ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, A l k * A l j * u k * v j) := rfl

/-- Exact dot-product identity `primalCoordQuad P σ u v = u ⬝ᵥ ((P + σ • 1) *ᵥ v)`. -/
theorem primalCoordQuad_eq_dotProduct {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (u v : Fin n → ℝ) : primalCoordQuad P σ u v = u ⬝ᵥ ((P + σ • 1) *ᵥ v) := by
  rw [primalCoordQuad_def, ← coordVec_def u, ← coordVec_def v, coordVec_eq_self, coordVec_eq_self]

/-- Exact dot-product identity `augCoordQuad A ρ u v = u ⬝ᵥ ((Aᵀ * Matrix.diagonal ρ * A) *ᵥ v)`. -/
theorem augCoordQuad_eq_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : Fin m → ℝ)
    (u v : Fin n → ℝ) : augCoordQuad A ρ u v = u ⬝ᵥ ((Aᵀ * Matrix.diagonal ρ * A) *ᵥ v) := by
  have hinner : ∀ l : Fin m,
      (∑ k : Fin n, u k * (A l k) ^ 2 * v k) +
          (∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, A l k * A l j * u k * v j) =
        (A *ᵥ u) l * (A *ᵥ v) l := fun l ↦ by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ k : Fin n,
        u k * (A l k) ^ 2 * v k + (∑ j ∈ Finset.univ.erase k, A l k * A l j * u k * v j) =
          ∑ j : Fin n, A l k * A l j * u k * v j := fun k ↦ by
      rw [show u k * (A l k) ^ 2 * v k = A l k * A l k * u k * v k by ring]
      exact Finset.add_sum_erase Finset.univ (fun j ↦ A l k * A l j * u k * v j) (Finset.mem_univ k)
    calc ∑ k : Fin n,
          (u k * (A l k) ^ 2 * v k + ∑ j ∈ Finset.univ.erase k, A l k * A l j * u k * v j)
        = ∑ k : Fin n, ∑ j : Fin n, (A l k * u k) * (A l j * v j) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hsplit k]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (A *ᵥ u) l * (A *ᵥ v) l := by
          rw [mulVec, mulVec, dotProduct, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hgram : u ⬝ᵥ ((Aᵀ * Matrix.diagonal ρ * A) *ᵥ v) =
      (A *ᵥ u) ⬝ᵥ (Matrix.diagonal ρ *ᵥ (A *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  rw [augCoordQuad_def, hgram, dotProduct]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hinner l, Matrix.mulVec_diagonal]; ring

/-- Additive decomposition of `osqpReducedMatrix P A σ ρ` into `primalCoordQuad + augCoordQuad`. -/
theorem primalCoordQuad_add_augCoordQuad {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ρ : Fin m → ℝ) (u v : Fin n → ℝ) :
    primalCoordQuad P σ u v + augCoordQuad A ρ u v =
      coordVec u ⬝ᵥ (osqpReducedMatrix P A σ ρ *ᵥ coordVec v) := by
  rw [primalCoordQuad_eq_dotProduct, augCoordQuad_eq_dotProduct, coordVec_eq_self,
    coordVec_eq_self, osqpReducedMatrix_def, Matrix.add_mulVec (P + σ • 1), dotProduct_add]

/-- Coordinate expansion of off-diagonal conjugacy with respect to `osqpReducedMatrix P A σ ρ`:
distinct directions `p ≠ q` in an `(osqpReducedMatrix P A σ ρ)`-conjugate family
`fun p ↦ coordVec (α p)` satisfy the expanded primal-plus-augmentation bilinear identity. -/
theorem conjugateDirections_osqpReducedMatrix_eq1 {m n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (ρ : Fin m → ℝ) {α : Fin n → Fin n → ℝ}
    (hd : (osqpReducedMatrix P A σ ρ).IsConjugateDirections (fun p ↦ coordVec (α p)))
    {p q : Fin n} (hpq : p ≠ q) :
    (∑ k : Fin n, α p k • stdBasisVec k) ⬝ᵥ
        ((P + σ • 1) *ᵥ (∑ k : Fin n, α q k • stdBasisVec k)) +
      ∑ l : Fin m, ρ l *
        ((∑ k : Fin n, α p k * (A l k) ^ 2 * α q k) +
          ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, A l k * A l j * α p k * α q j) = 0 := by
  rw [← primalCoordQuad_def, ← augCoordQuad_def, primalCoordQuad_add_augCoordQuad]
  exact IsConjugateDirections.dotProduct_mulVec_eq_zero hd hpq

/-- Bidirectional characterization of `(osqpReducedMatrix P A σ ρ).IsConjugateDirections` on
nonzero coordinate vectors `∀ p, coordVec (α p) ≠ 0`. -/
theorem isConjugateDirections_osqpReducedMatrix_iff_eq1 {m n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (ρ : Fin m → ℝ) {α : Fin n → Fin n → ℝ} (hα : ∀ p, coordVec (α p) ≠ 0) :
    (osqpReducedMatrix P A σ ρ).IsConjugateDirections (fun p ↦ coordVec (α p)) ↔
      ∀ p q : Fin n, p ≠ q →
        (∑ k : Fin n, α p k • stdBasisVec k) ⬝ᵥ
            ((P + σ • 1) *ᵥ (∑ k : Fin n, α q k • stdBasisVec k)) +
          ∑ l : Fin m, ρ l *
            ((∑ k : Fin n, α p k * (A l k) ^ 2 * α q k) +
              ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, A l k * A l j * α p k * α q j) = 0 := by
  refine ⟨fun hd p q hpq ↦ conjugateDirections_osqpReducedMatrix_eq1 P A σ ρ hd hpq, fun heq ↦ ?_⟩
  rw [Matrix.IsConjugateDirections, PaperLib.Matrix.isConjugateDirections_iff]
  refine ⟨hα, fun p q hpq ↦ ?_⟩
  dsimp only
  rw [← primalCoordQuad_add_augCoordQuad, primalCoordQuad_def, augCoordQuad_def]
  exact heq p q hpq

end StandardBasisAndProposition1

/-! ### 2. Decoupled Offline System, Scalability-Invariance, and Offline Solvability -/

section DecoupledOfflineSystem

/-- Decoupled offline conjugacy condition requiring both `primalCoordQuad P σ (α p) (α q) = 0`
and `augCoordQuad A ρ (α p) (α q) = 0` for all distinct direction indices `p ≠ q`. -/
def IsDecoupledConjugate {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (ρ : Fin m → ℝ) (α : Fin n → Fin n → ℝ) : Prop :=
  ∀ p q : Fin n, p ≠ q → primalCoordQuad P σ (α p) (α q) = 0 ∧ augCoordQuad A ρ (α p) (α q) = 0
/-- Definitional expansion of `IsDecoupledConjugate`. -/
theorem isDecoupledConjugate_def {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (ρ : Fin m → ℝ) (α : Fin n → Fin n → ℝ) :
    IsDecoupledConjugate P A σ ρ α =
      (∀ p q : Fin n, p ≠ q →
        primalCoordQuad P σ (α p) (α q) = 0 ∧ augCoordQuad A ρ (α p) (α q) = 0) := rfl
/-- Unfolding equivalence for `IsDecoupledConjugate`. -/
@[simp, grind =] theorem isDecoupledConjugate_iff {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {ρ : Fin m → ℝ} {α : Fin n → Fin n → ℝ} :
    IsDecoupledConjugate P A σ ρ α ↔
      ∀ p q : Fin n, p ≠ q →
        primalCoordQuad P σ (α p) (α q) = 0 ∧ augCoordQuad A ρ (α p) (α q) = 0 := Iff.rfl

/-- Exact bridge between `Matrix.IsSimultaneousConjugate (P + σ • 1) (Aᵀ * Matrix.diagonal ρ * A)`
and `IsDecoupledConjugate` on nonzero coordinate vectors. -/
theorem isSimultaneousConjugate_iff_isDecoupledConjugate {m n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (ρ : Fin m → ℝ) (α : Fin n → Fin n → ℝ) :
    Matrix.IsSimultaneousConjugate (P + σ • 1) (Aᵀ * Matrix.diagonal ρ * A)
        (fun p ↦ coordVec (α p)) ↔
      (∀ p, coordVec (α p) ≠ 0) ∧ IsDecoupledConjugate P A σ ρ α := by
  rw [Matrix.IsSimultaneousConjugate, PaperLib.Matrix.isSimultaneousConjugate_iff,
    isDecoupledConjugate_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ p q hpq ↦ ⟨?_, ?_⟩, fun hdec ↦ ⟨?_, ?_⟩⟩
  · rw [primalCoordQuad_eq_dotProduct, ← coordVec_eq_self (α p), ← coordVec_eq_self (α q)]
    exact h1 hpq
  · rw [augCoordQuad_eq_dotProduct, ← coordVec_eq_self (α p), ← coordVec_eq_self (α q)]
    exact h2 hpq
  · intro p q hpq
    rw [coordVec_eq_self, coordVec_eq_self, ← primalCoordQuad_eq_dotProduct]; exact (hdec p q hpq).1
  · intro p q hpq
    rw [coordVec_eq_self, coordVec_eq_self, ← augCoordQuad_eq_dotProduct]; exact (hdec p q hpq).2

/-- Homogeneous scaling `augCoordQuad A (a • ρ) u v = a * augCoordQuad A ρ u v`. -/
theorem augCoordQuad_smul_rho {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : ℝ) (ρ : Fin m → ℝ)
    (u v : Fin n → ℝ) : augCoordQuad A (a • ρ) u v = a * augCoordQuad A ρ u v := by
  rw [augCoordQuad_def, augCoordQuad_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Scalability-invariance: if `(ρ, α)` satisfies `IsDecoupledConjugate P A σ ρ α`, then
`(a • ρ, α)` satisfies `IsDecoupledConjugate P A σ (a • ρ) α` for every scalar `a : ℝ`. -/
theorem IsDecoupledConjugate.smul_rho {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {ρ : Fin m → ℝ} {α : Fin n → Fin n → ℝ}
    (h : IsDecoupledConjugate P A σ ρ α) (a : ℝ) : IsDecoupledConjugate P A σ (a • ρ) α := by
  intro p q hpq; obtain ⟨h1, h2⟩ := h p q hpq
  exact ⟨h1, by rw [augCoordQuad_smul_rho, h2, mul_zero]⟩

/-- For any `a ≠ 0`, `IsDecoupledConjugate P A σ (a • ρ) α ↔ IsDecoupledConjugate P A σ ρ α`. -/
theorem isDecoupledConjugate_smul_rho_iff {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {ρ : Fin m → ℝ} {α : Fin n → Fin n → ℝ}
    {a : ℝ} (ha : a ≠ 0) :
    IsDecoupledConjugate P A σ (a • ρ) α ↔ IsDecoupledConjugate P A σ ρ α :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ ha] using h.smul_rho a⁻¹, fun h ↦ h.smul_rho a⟩

/-- Every solution of `IsDecoupledConjugate P A σ ρ α` satisfies the coupled conjugacy equation. -/
theorem IsDecoupledConjugate.eq1 {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {ρ : Fin m → ℝ} {α : Fin n → Fin n → ℝ}
    (h : IsDecoupledConjugate P A σ ρ α) {p q : Fin n} (hpq : p ≠ q) :
    (∑ k : Fin n, α p k • stdBasisVec k) ⬝ᵥ
        ((P + σ • 1) *ᵥ (∑ k : Fin n, α q k • stdBasisVec k)) +
      ∑ l : Fin m, ρ l *
        ((∑ k : Fin n, α p k * (A l k) ^ 2 * α q k) +
          ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k, A l k * A l j * α p k * α q j) = 0 := by
  obtain ⟨h1, h2⟩ := h p q hpq
  rw [← primalCoordQuad_def, ← augCoordQuad_def, h1, h2, add_zero]

/-- Conjugacy preservation under arbitrary scalar rescaling of `ρ`: if `∀ p, coordVec (α p) ≠ 0`
and `IsDecoupledConjugate P A σ ρ α`, then `fun p ↦ coordVec (α p)` is conjugate with respect to
`osqpReducedMatrix P A σ (a • ρ)` for every scalar `a : ℝ`. -/
theorem IsDecoupledConjugate.isConjugateDirections_smul {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {ρ : Fin m → ℝ} {α : Fin n → Fin n → ℝ}
    (h : IsDecoupledConjugate P A σ ρ α) (hα : ∀ p, coordVec (α p) ≠ 0) (a : ℝ) :
    (osqpReducedMatrix P A σ (a • ρ)).IsConjugateDirections (fun p ↦ coordVec (α p)) := by
  rw [isConjugateDirections_osqpReducedMatrix_iff_eq1 P A σ (a • ρ) hα]
  exact fun p q hpq ↦ (h.smul_rho a).eq1 hpq

/-- Every decoupled conjugate family with nonzero coordinate vectors is conjugate with respect to
`osqpReducedMatrix P A σ ρ`. -/
theorem IsDecoupledConjugate.isConjugateDirections {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} {ρ : Fin m → ℝ} {α : Fin n → Fin n → ℝ}
    (h : IsDecoupledConjugate P A σ ρ α) (hα : ∀ p, coordVec (α p) ≠ 0) :
    (osqpReducedMatrix P A σ ρ).IsConjugateDirections (fun p ↦ coordVec (α p)) := by
  simpa only [one_smul] using h.isConjugateDirections_smul hα 1

/-- Unconditional solvability of the Offline Computation phase: for every positive semidefinite
`P`, `σ > 0`, constraint matrix `A`, and strictly positive diagonal vector `ρOff`, there exists a
nonzero direction family `α` satisfying `IsDecoupledConjugate P A σ ρOff α` and
`(osqpReducedMatrix P A σ ρOff).IsConjugateDirections` with `(Matrix.diagonal ρOff).PosDef`. -/
theorem exists_offline_decoupledConjugate {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ρOff : Fin m → ℝ} (hρ : ∀ l, 0 < ρOff l) :
    ∃ α : Fin n → Fin n → ℝ,
      (Matrix.diagonal ρOff).PosDef ∧ (∀ p, coordVec (α p) ≠ 0) ∧
      IsDecoupledConjugate P A σ ρOff α ∧
      (osqpReducedMatrix P A σ ρOff).IsConjugateDirections (fun p ↦ coordVec (α p)) := by
  obtain ⟨α, -, hsim⟩ :=
    PaperLib.Matrix.PosSemidef.exists_isSimultaneousConjugate_add_smul_one_gram hP hσ A ρOff
  have hsim' : Matrix.IsSimultaneousConjugate (P + σ • 1) (Aᵀ * Matrix.diagonal ρOff * A)
      (fun p ↦ coordVec (α p)) := by simpa only [coordVec_eq_self] using hsim
  obtain ⟨hdir, hdec⟩ :=
    (isSimultaneousConjugate_iff_isDecoupledConjugate P A σ ρOff α).mp hsim'
  exact ⟨α, posDef_osqpAugMatrix_iff.mpr hρ, hdir, hdec, hdec.isConjugateDirections hdir⟩

end DecoupledOfflineSystem

/-! ### 3. Adaptive Augmentation Updates, Online Cached-CD OSQP, and KKT Fixed Points -/

section AdaptiveAugmentation

/-- Primal residual $\mathbf{r}_{\mathrm{prim}} = A \mathbf{x} - \mathbf{z}$ of `s`. -/
def osqpPrimalResidual {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (s : OsqpState ι κ) :
    κ → ℝ := A *ᵥ s.x - s.z
/-- Definitional expansion of `osqpPrimalResidual`. -/
theorem osqpPrimalResidual_def {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (s : OsqpState ι κ) :
    osqpPrimalResidual A s = A *ᵥ s.x - s.z := rfl
/-- Coordinatewise evaluation of `osqpPrimalResidual`. -/
@[simp, grind =] theorem osqpPrimalResidual_apply {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℝ) (s : OsqpState ι κ) (i : κ) :
    osqpPrimalResidual A s i = (A *ᵥ s.x) i - s.z i := rfl

/-- Dual residual $\mathbf{r}_{\mathrm{dual}} = P \mathbf{x} + \mathbf{q} + A^\top \mathbf{y}$. -/
def osqpDualResidual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) : ι → ℝ :=
  P *ᵥ s.x + q + Aᵀ *ᵥ s.y
/-- Definitional expansion of `osqpDualResidual`. -/
theorem osqpDualResidual_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) :
    osqpDualResidual P q A s = P *ᵥ s.x + q + Aᵀ *ᵥ s.y := rfl
/-- Coordinatewise evaluation of `osqpDualResidual`. -/
@[simp, grind =] theorem osqpDualResidual_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) (i : ι) :
    osqpDualResidual P q A s i = (P *ᵥ s.x) i + q i + (Aᵀ *ᵥ s.y) i := rfl

/-- Stellato–Boyd diagonal augmentation initialization assigning `ρBar` when `l i ≠ u i` and
`(10 : ℝ) ^ 3 * ρBar` when `l i = u i`. -/
noncomputable def boydInitRho {κ : Type*} (l u : κ → ℝ) (ρBar : ℝ) : κ → ℝ :=
  fun i ↦ by classical exact if l i ≠ u i then ρBar else (10 : ℝ) ^ 3 * ρBar
/-- Definitional expansion of `boydInitRho`. -/
theorem boydInitRho_def {κ : Type*} (l u : κ → ℝ) (ρBar : ℝ) :
    boydInitRho l u ρBar =
      fun i ↦ by classical exact if l i ≠ u i then ρBar else (10 : ℝ) ^ 3 * ρBar := rfl
/-- Inequality-constraint specialization (`l i ≠ u i`) of `boydInitRho`. -/
theorem boydInitRho_of_ne {κ : Type*} {l u : κ → ℝ} (ρBar : ℝ) {i : κ} (h : l i ≠ u i) :
    boydInitRho l u ρBar i = ρBar := by classical simp [boydInitRho_def, h]
/-- Equality-constraint specialization (`l i = u i`) of `boydInitRho`. -/
theorem boydInitRho_of_eq {κ : Type*} {l u : κ → ℝ} (ρBar : ℝ) {i : κ} (h : l i = u i) :
    boydInitRho l u ρBar i = (10 : ℝ) ^ 3 * ρBar := by classical simp [boydInitRho_def, h]

/-- Whenever `0 < ρBar`, every coordinate of `boydInitRho l u ρBar` is strictly positive. -/
theorem boydInitRho_pos {κ : Type*} (l u : κ → ℝ) {ρBar : ℝ} (hρ : 0 < ρBar) (i : κ) :
    0 < boydInitRho l u ρBar i := by
  by_cases h : l i ≠ u i
  · rw [boydInitRho_of_ne ρBar h]; exact hρ
  · push Not at h; rw [boydInitRho_of_eq ρBar h]; positivity

/-- Whenever `0 < ρBar`, `Matrix.diagonal (boydInitRho l u ρBar)` is positive definite. -/
theorem posDef_diagonal_boydInitRho {κ : Type*} [DecidableEq κ] (l u : κ → ℝ) {ρBar : ℝ}
    (hρ : 0 < ρBar) : (Matrix.diagonal (boydInitRho l u ρBar)).PosDef :=
  posDef_osqpAugMatrix_iff.mpr (boydInitRho_pos l u hρ)

/-- Coordinatewise $\ell^\infty$ bound `|v i| ≤ ‖v‖` for the sup-norm on `ι → ℝ`. -/
theorem le_norm_pi_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

/-- Exact $\ell^\infty$ sup-norm attainment on a nonempty finite index type `ι`. -/
theorem norm_pi_eq_sup {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    (∀ i, |v i| ≤ ‖v‖) ∧ ∃ i, ‖v‖ = |v i| := by
  refine ⟨le_norm_pi_abs v, ?_⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  refine ⟨i₀, le_antisymm ?_ (le_norm_pi_abs v i₀)⟩
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg (v i₀))]
  exact fun j ↦ by simpa only [Real.norm_eq_abs] using hi₀ j (Finset.mem_univ j)

/-- Residual-ratio adaptive scaling factor updating the OSQP augmentation matrix at state `s`. -/
noncomputable def osqpAugUpdateScale {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) : ℝ :=
  Real.sqrt ((‖osqpPrimalResidual A s‖ / max ‖A *ᵥ s.x‖ ‖s.z‖) /
    (‖osqpDualResidual P q A s‖ / max ‖P *ᵥ s.x‖ (max ‖Aᵀ *ᵥ s.y‖ ‖q‖)))
/-- Definitional expansion of `osqpAugUpdateScale`. -/
theorem osqpAugUpdateScale_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) :
    osqpAugUpdateScale P q A s =
      Real.sqrt ((‖osqpPrimalResidual A s‖ / max ‖A *ᵥ s.x‖ ‖s.z‖) /
        (‖osqpDualResidual P q A s‖ / max ‖P *ᵥ s.x‖ (max ‖Aᵀ *ᵥ s.y‖ ‖q‖))) := rfl

/-- Adaptive diagonal augmentation update `osqpAugUpdateScale P q A s • ρ`. -/
noncomputable def osqpUpdateRho {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) (ρ : κ → ℝ) : κ → ℝ :=
  osqpAugUpdateScale P q A s • ρ
/-- Definitional expansion of `osqpUpdateRho`. -/
theorem osqpUpdateRho_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) (ρ : κ → ℝ) :
    osqpUpdateRho P q A s ρ = osqpAugUpdateScale P q A s • ρ := rfl
/-- Coordinatewise evaluation of `osqpUpdateRho`. -/
@[simp, grind =] theorem osqpUpdateRho_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) (ρ : κ → ℝ) (i : κ) :
    osqpUpdateRho P q A s ρ i = osqpAugUpdateScale P q A s * ρ i := rfl

/-- Nonnegativity `0 ≤ osqpAugUpdateScale P q A s`. -/
theorem osqpAugUpdateScale_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (s : OsqpState ι κ) :
    0 ≤ osqpAugUpdateScale P q A s := Real.sqrt_nonneg _

/-- Whenever `osqpPrimalResidual A s ≠ 0`, `0 < max ‖A *ᵥ s.x‖ ‖s.z‖`. -/
theorem max_norm_mulVec_z_pos_of_primalResidual_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix κ ι ℝ} {s : OsqpState ι κ} (hprim : osqpPrimalResidual A s ≠ 0) :
    0 < max ‖A *ᵥ s.x‖ ‖s.z‖ := by
  by_contra! hle
  have hAx : A *ᵥ s.x = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
  have hz : s.z = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hle)
  exact hprim (by rw [osqpPrimalResidual_def, hAx, hz, sub_zero])

/-- Whenever `osqpDualResidual P q A s ≠ 0`, `0 < max ‖P *ᵥ s.x‖ (max ‖Aᵀ *ᵥ s.y‖ ‖q‖)`. -/
theorem max_norm_dualTerms_pos_of_dualResidual_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κ ι ℝ} {s : OsqpState ι κ}
    (hdual : osqpDualResidual P q A s ≠ 0) :
    0 < max ‖P *ᵥ s.x‖ (max ‖Aᵀ *ᵥ s.y‖ ‖q‖) := by
  by_contra! hle
  have hPx : P *ᵥ s.x = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hle)
  have hrmax : max ‖Aᵀ *ᵥ s.y‖ ‖q‖ ≤ 0 := (le_max_right _ _).trans hle
  have hAy : Aᵀ *ᵥ s.y = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans hrmax)
  have hq : q = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans hrmax)
  exact hdual (by rw [osqpDualResidual_def, hPx, hq, hAy, add_zero, add_zero])

/-- Strict positivity of `osqpAugUpdateScale P q A s` when both residuals are nonzero. -/
theorem osqpAugUpdateScale_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κ ι ℝ} {s : OsqpState ι κ}
    (hprim : osqpPrimalResidual A s ≠ 0) (hdual : osqpDualResidual P q A s ≠ 0) :
    0 < osqpAugUpdateScale P q A s := by
  rw [osqpAugUpdateScale_def]
  exact Real.sqrt_pos.mpr (div_pos
    (div_pos (norm_pos_iff.mpr hprim) (max_norm_mulVec_z_pos_of_primalResidual_ne_zero hprim))
    (div_pos (norm_pos_iff.mpr hdual) (max_norm_dualTerms_pos_of_dualResidual_ne_zero hdual)))

/-- Strict coordinatewise positivity of `osqpUpdateRho P q A s ρ` when `ρ > 0` and both residuals
are nonzero. -/
theorem osqpUpdateRho_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κ ι ℝ} {s : OsqpState ι κ} {ρ : κ → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hprim : osqpPrimalResidual A s ≠ 0)
    (hdual : osqpDualResidual P q A s ≠ 0) (i : κ) : 0 < osqpUpdateRho P q A s ρ i :=
  mul_pos (osqpAugUpdateScale_pos hprim hdual) (hρ i)

/-- Positive definiteness of `Matrix.diagonal (osqpUpdateRho P q A s ρ)` when `Matrix.diagonal ρ`
is positive definite and both residuals are nonzero. -/
theorem posDef_diagonal_osqpUpdateRho {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κ ι ℝ} {s : OsqpState ι κ} {ρ : κ → ℝ}
    (hρ : (Matrix.diagonal ρ).PosDef) (hprim : osqpPrimalResidual A s ≠ 0)
    (hdual : osqpDualResidual P q A s ≠ 0) :
    (Matrix.diagonal (osqpUpdateRho P q A s ρ)).PosDef :=
  posDef_osqpAugMatrix_iff.mpr (osqpUpdateRho_pos (posDef_osqpAugMatrix_iff.mp hρ) hprim hdual)

end AdaptiveAugmentation

section OnlineComputation

/-- Combined state `(state, ρ)` of the online cached-conjugate-direction OSQP algorithm. -/
@[ext]
structure OsqpOnlineState (ι κ : Type*) where
  /-- Current primal-slack-dual OSQP iterate `(x^k, z^k, y^k)`. -/
  state : OsqpState ι κ
  /-- Current diagonal augmentation parameter vector `ρ^k : κ → ℝ`. -/
  ρ : κ → ℝ

/-- Single iteration of the Online Computation algorithm: solves the reduced Schur system via `n`
steps of `cdIterate` along cached directions `d`, sets `z̃ = A *ᵥ x̃`, applies
`osqpRelaxProjectDual`, and updates `os.ρ` via `osqpUpdateRho` while `k < Nc`. -/
noncomputable def osqpOnlineStep {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) :
    OsqpOnlineState (Fin n) (Fin m) :=
  let xTilde := cdIterate (osqpReducedMatrix P A σ os.ρ)
    (osqpReducedRhs q A σ os.ρ os.state) d os.state.x n
  let zTilde := A *ᵥ xTilde
  { state := osqpRelaxProjectDual l u γ os.ρ os.state xTilde zTilde
    ρ := if k < Nc then osqpUpdateRho P q A os.state os.ρ else os.ρ }
/-- Definitional expansion of `osqpOnlineStep`. -/
theorem osqpOnlineStep_def {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) :
    osqpOnlineStep P q A l u σ γ Nc d k os =
      let xTilde := cdIterate (osqpReducedMatrix P A σ os.ρ)
        (osqpReducedRhs q A σ os.ρ os.state) d os.state.x n
      let zTilde := A *ᵥ xTilde
      { state := osqpRelaxProjectDual l u γ os.ρ os.state xTilde zTilde
        ρ := if k < Nc then osqpUpdateRho P q A os.state os.ρ else os.ρ } := rfl
/-- Primal-slack-dual `state` projection of `osqpOnlineStep`. -/
@[simp, grind =] theorem osqpOnlineStep_state {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) :
    (osqpOnlineStep P q A l u σ γ Nc d k os).state =
      let xTilde := cdIterate (osqpReducedMatrix P A σ os.ρ)
        (osqpReducedRhs q A σ os.ρ os.state) d os.state.x n
      osqpRelaxProjectDual l u γ os.ρ os.state xTilde (A *ᵥ xTilde) := rfl
/-- Augmentation vector `ρ` projection of `osqpOnlineStep`. -/
@[simp, grind =] theorem osqpOnlineStep_ρ {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (k : ℕ) (os : OsqpOnlineState (Fin n) (Fin m)) :
    (osqpOnlineStep P q A l u σ γ Nc d k os).ρ =
      if k < Nc then osqpUpdateRho P q A os.state os.ρ else os.ρ := rfl

/-- Trajectory `k ↦ osqpOnlineIter ... k` of the Online Computation algorithm initialized at
`⟨s₀, ρOff⟩`. -/
noncomputable def osqpOnlineIter {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (s₀ : OsqpState (Fin n) (Fin m)) (ρOff : Fin m → ℝ) :
    ℕ → OsqpOnlineState (Fin n) (Fin m)
  | 0 => ⟨s₀, ρOff⟩
  | k + 1 => osqpOnlineStep P q A l u σ γ Nc d k (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k)
/-- Initial state of `osqpOnlineIter`. -/
@[simp, grind =] theorem osqpOnlineIter_zero {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (s₀ : OsqpState (Fin n) (Fin m)) (ρOff : Fin m → ℝ) :
    osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff 0 = ⟨s₀, ρOff⟩ := rfl
/-- Single-step recurrence for `osqpOnlineIter`. -/
theorem osqpOnlineIter_succ {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (s₀ : OsqpState (Fin n) (Fin m)) (ρOff : Fin m → ℝ) (k : ℕ) :
    osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff (k + 1) =
      osqpOnlineStep P q A l u σ γ Nc d k (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k) := rfl

/-- At every online iteration `k`, `(osqpOnlineIter ... k).ρ` is a nonnegative scalar multiple
`c • ρOff` of the offline augmentation vector `ρOff`. -/
theorem exists_nonneg_smul_osqpOnlineIter_rho {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (s₀ : OsqpState (Fin n) (Fin m)) (ρOff : Fin m → ℝ) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k).ρ = c • ρOff := by
  induction k with
  | zero => exact ⟨1, zero_le_one, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc, hρk⟩ := ih
    rw [osqpOnlineIter_succ, osqpOnlineStep_ρ]
    split_ifs
    · refine ⟨osqpAugUpdateScale P q A (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k).state * c,
        mul_nonneg (osqpAugUpdateScale_nonneg _ _ _ _) hc, ?_⟩
      rw [osqpUpdateRho_def, hρk, smul_smul]
    · exact ⟨c, hc, hρk⟩

/-- All-iteration conjugacy invariance and exact step equivalence of the Online Computation
algorithm: under `P.PosSemidef`, `0 < σ`, `∀ i, 0 < ρOff i`, `∀ p, coordVec (α p) ≠ 0`, and
`IsDecoupledConjugate P A σ ρOff α`, at every step `k` the cached directions remain decoupled
and `(osqpReducedMatrix ...)`-conjugate, the reduced matrix is positive definite, the online state
update equals `osqpIndirectStep`, and the inner `n`-step `cdIterate` solve equals the `n`-step
Hestenes–Stiefel `cgIter` solve. -/
theorem osqpOnlineIter_invariance_and_exact_step {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ)
    {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (Nc : ℕ) {α : Fin n → Fin n → ℝ}
    (hdir : ∀ p, coordVec (α p) ≠ 0) {ρOff : Fin m → ℝ} (hρOff : ∀ i, 0 < ρOff i)
    (hoff : IsDecoupledConjugate P A σ ρOff α) (s₀ : OsqpState (Fin n) (Fin m)) (k : ℕ) :
    let d := fun p ↦ coordVec (α p)
    let osk := osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k
    let Rk := osqpReducedMatrix P A σ osk.ρ
    let rhsk := osqpReducedRhs q A σ osk.ρ osk.state
    IsDecoupledConjugate P A σ osk.ρ α ∧ Rk.PosDef ∧ Rk.IsConjugateDirections d ∧
      (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff (k + 1)).state =
        osqpIndirectStep P q A l u σ γ osk.ρ osk.state ∧
      cdIterate Rk rhsk d osk.state.x n = (cgIter Rk rhsk osk.state.x n).x := by
  intro d osk Rk rhsk
  obtain ⟨c, hc, hρk⟩ := exists_nonneg_smul_osqpOnlineIter_rho P q A l u σ γ Nc d s₀ ρOff k
  have hdec_k : IsDecoupledConjugate P A σ osk.ρ α := by
    rw [show osk.ρ = c • ρOff from hρk]; exact hoff.smul_rho c
  have hρk_nn : ∀ i, 0 ≤ osk.ρ i := fun i ↦ by
    rw [show osk.ρ = c • ρOff from hρk, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc (hρOff i).le
  have hRk_pd : Rk.PosDef := posDef_osqpReducedMatrix hP hσ hρk_nn
  have hcd_k : Rk.IsConjugateDirections d := by
    change (osqpReducedMatrix P A σ osk.ρ).IsConjugateDirections d
    rw [show osk.ρ = c • ρOff from hρk]; exact hoff.isConjugateDirections_smul hdir c
  have hx_cd : cdIterate Rk rhsk d osk.state.x n = Rk⁻¹ *ᵥ rhsk :=
    cdIterate_fin_eq_inv_mulVec hRk_pd rhsk hcd_k osk.state.x
  have hx_cg : (cgIter Rk rhsk osk.state.x n).x = Rk⁻¹ *ᵥ rhsk :=
    cgIter_fin_x_eq_inv_mulVec hRk_pd rhsk osk.state.x
  have hstep_eq : (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff (k + 1)).state =
      osqpIndirectStep P q A l u σ γ osk.ρ osk.state := by
    rw [osqpOnlineIter_succ, osqpOnlineStep_state, osqpIndirectStep_def]
    change osqpRelaxProjectDual l u γ osk.ρ osk.state
        (cdIterate Rk rhsk d osk.state.x n) (A *ᵥ cdIterate Rk rhsk d osk.state.x n) =
      osqpRelaxProjectDual l u γ osk.ρ osk.state (Rk⁻¹ *ᵥ rhsk) (A *ᵥ (Rk⁻¹ *ᵥ rhsk))
    rw [hx_cd]
  exact ⟨hdec_k, hRk_pd, hcd_k, hstep_eq, hx_cd.trans hx_cg.symm⟩

/-- Augmentation freezing after `Nc` iterations: for all `k ≥ Nc`,
`(osqpOnlineIter ... k).ρ = (osqpOnlineIter ... Nc).ρ`. -/
theorem osqpOnlineIter_rho_eq_of_le {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (s₀ : OsqpState (Fin n) (Fin m)) (ρOff : Fin m → ℝ)
    {k : ℕ} (hk : Nc ≤ k) :
    (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k).ρ =
      (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff Nc).ρ := by
  induction k with
  | zero => obtain rfl : Nc = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | succ k ih =>
    rcases hk.eq_or_lt with rfl | hlt
    · rfl
    · have hle : Nc ≤ k := Nat.le_of_lt_succ hlt
      rw [osqpOnlineIter_succ, osqpOnlineStep_ρ, ite_eq_right (not_lt_of_ge hle), ih hle]

/-- Positive definiteness of `Matrix.diagonal (osqpOnlineIter ... k).ρ` whenever `ρOff > 0` and
both residuals are nonzero at all adaptive update steps `j < min k Nc`. -/
theorem posDef_diagonal_osqpOnlineIter_rho {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (l u : Fin m → ℝ) (σ γ : ℝ) (Nc : ℕ)
    (d : Fin n → Fin n → ℝ) (s₀ : OsqpState (Fin n) (Fin m)) {ρOff : Fin m → ℝ}
    (hρOff : ∀ i, 0 < ρOff i) (k : ℕ)
    (hres : ∀ j < min k Nc,
      osqpPrimalResidual A (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff j).state ≠ 0 ∧
        osqpDualResidual P q A (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff j).state ≠ 0) :
    (Matrix.diagonal (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k).ρ).PosDef := by
  induction k with
  | zero => simpa only [osqpOnlineIter_zero] using posDef_osqpAugMatrix_iff.mpr hρOff
  | succ k ih =>
    have ihk := ih fun j hj ↦ hres j (lt_of_lt_of_le hj (min_le_min_right Nc (Nat.le_succ k)))
    rw [osqpOnlineIter_succ, osqpOnlineStep_ρ]
    by_cases hk : k < Nc
    · obtain ⟨hprim, hdual⟩ := hres k (lt_min (Nat.lt_succ_self k) hk)
      rw [ite_eq_left hk]; exact posDef_diagonal_osqpUpdateRho ihk hprim hdual
    · rw [ite_eq_right hk]; exact ihk

/-- KKT global optimality and OSQP fixed-point theorem: if `sStar` satisfies
`sStar.z ∈ osqpBoxSet l u`, `osqpPrimalResidual A sStar = 0`, `osqpDualResidual P q A sStar = 0`,
and `AugmentedLagrangian.clampBox l u (sStar.z + fun i ↦ (ρ i)⁻¹ * sStar.y i) = sStar.z` under
`P.PosSemidef`, `0 < σ`, `l ≤ u`, and `∀ i, 0 < ρ i`, then `sStar.x` is box-feasible, globally
minimizes `qpObj P q` over `{x | IsOsqpBoxFeasible A l u x}`, and is a fixed point of
`osqpIndirectStep P q A l u σ γ ρ` for every relaxation parameter `γ : ℝ`. -/
theorem isMinOn_and_fixedPoint_of_zero_residuals {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {l u : Fin m → ℝ}
    (hlb : l ≤ u) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {ρ : Fin m → ℝ} (hρ : ∀ i, 0 < ρ i)
    {sStar : OsqpState (Fin n) (Fin m)} (hz : sStar.z ∈ osqpBoxSet l u)
    (hprim : osqpPrimalResidual A sStar = 0) (hdual : osqpDualResidual P q A sStar = 0)
    (hproj : AugmentedLagrangian.clampBox l u (sStar.z + fun i ↦ (ρ i)⁻¹ * sStar.y i) = sStar.z) :
    IsOsqpBoxFeasible A l u sStar.x ∧
      IsMinOn (qpObj P q) {x | IsOsqpBoxFeasible A l u x} sStar.x ∧
      osqpIndirectStep P q A l u σ γ ρ sStar = sStar := by
  have hAx : A *ᵥ sStar.x = sStar.z := sub_eq_zero.mp hprim
  have hfeas : IsOsqpBoxFeasible A l u sStar.x := by rw [isOsqpBoxFeasible_def, hAx]; exact hz
  have hPsym : P.IsSymm := by
    ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hP.isHermitian.eq i) j
  obtain ⟨hzIcc, hvar⟩ :=
    (AugmentedLagrangian.eq_clampBox_iff hlb
      (sStar.z + fun i ↦ (ρ i)⁻¹ * sStar.y i) sStar.z).mp hproj.symm
  have hmin : IsMinOn (qpObj P q) {x | IsOsqpBoxFeasible A l u x} sStar.x := by
    intro x hx; change qpObj P q sStar.x ≤ qpObj P q x
    have hxIcc : A *ᵥ x ∈ Set.Icc l u := by
      rwa [Set.mem_ofPred, isOsqpBoxFeasible_def, osqpBoxSet_def] at hx
    have hstat : q + P *ᵥ sStar.x = -(Aᵀ *ᵥ sStar.y) := by
      ext i; have hi := congr_fun hdual i
      simp only [osqpDualResidual_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    have hdiff := qpObj_sub_eq hPsym q sStar.x x
    have hlin_eq : (q + P *ᵥ sStar.x) ⬝ᵥ (x - sStar.x) =
        ∑ i : Fin m, (-sStar.y i) * ((A *ᵥ x) i - sStar.z i) := by
      rw [hstat, neg_dotProduct, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, hAx, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
    have hlin_nn : 0 ≤ ∑ i : Fin m, (-sStar.y i) * ((A *ᵥ x) i - sStar.z i) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      let w : Fin m → ℝ := Function.update sStar.z i ((A *ᵥ x) i)
      have hw : w ∈ Set.Icc l u :=
        ⟨fun j ↦ by by_cases hj : j = i <;> [(subst hj; simpa [w] using hxIcc.1 j);
            simpa [w, hj] using hzIcc.1 j],
         fun j ↦ by by_cases hj : j = i <;> [(subst hj; simpa [w] using hxIcc.2 j);
            simpa [w, hj] using hzIcc.2 j]⟩
      have hvi := hvar w hw
      have hsingle : (sStar.z - (sStar.z + fun j ↦ (ρ j)⁻¹ * sStar.y j)) ⬝ᵥ (w - sStar.z) =
          (-(ρ i)⁻¹ * sStar.y i) * ((A *ᵥ x) i - sStar.z i) := by
        rw [dotProduct, Finset.sum_eq_single i]
        · simp only [w, Pi.sub_apply, Pi.add_apply, Function.update_self]; ring
        · intro j _ hji; simp [w, hji]
        · intro hi_abs; exact (hi_abs (Finset.mem_univ i)).elim
      rw [hsingle] at hvi
      have hmul := mul_nonneg (hρ i).le hvi
      have hsimp : ρ i * (-(ρ i)⁻¹ * sStar.y i * ((A *ᵥ x) i - sStar.z i)) =
          (-sStar.y i) * ((A *ᵥ x) i - sStar.z i) := by field_simp [(hρ i).ne']
      rwa [hsimp] at hmul
    have hquad_nn : 0 ≤ (x - sStar.x) ⬝ᵥ (P *ᵥ (x - sStar.x)) := by
      simpa using hP.dotProduct_mulVec_nonneg (x - sStar.x)
    rw [hlin_eq] at hdiff; linarith
  have hfixed : osqpIndirectStep P q A l u σ γ ρ sStar = sStar := by
    have hR_pd := posDef_osqpReducedMatrix hP (A := A) hσ (fun i ↦ (hρ i).le)
    have hR_sol : osqpReducedMatrix P A σ ρ *ᵥ sStar.x = osqpReducedRhs q A σ ρ sStar := by
      rw [osqpReducedMatrix_def, osqpReducedRhs_def, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_sub]
      ext i; have hi := congr_fun hdual i
      simp only [osqpDualResidual_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
      linarith
    have hxTilde : (osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ sStar = sStar.x :=
      ((posDef_mulVec_eq_iff_eq_inv_mulVec hR_pd sStar.x _).mp hR_sol).symm
    have hconv_x : γ • sStar.x + (1 - γ) • sStar.x = sStar.x := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hconv_z : γ • sStar.z + (1 - γ) • sStar.z = sStar.z := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [osqpIndirectStep_def]
    change osqpRelaxProjectDual l u γ ρ sStar
        ((osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ sStar)
        (A *ᵥ ((osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ sStar)) = sStar
    rw [hxTilde, hAx]
    ext i <;> [rw [osqpRelaxProjectDual_x, hconv_x]; rw [osqpRelaxProjectDual_z, hconv_z, hproj];
      (rw [osqpRelaxProjectDual_y, hconv_z, hproj]; simp only [Pi.add_apply]; ring)]
  exact ⟨hfeas, hmin, hfixed⟩

/-- At any zero-residual KKT state `sStar`, `osqpOnlineStep` along conjugate directions `d`
preserves `sStar` (and fixes the full `OsqpOnlineState` once `Nc ≤ k`). -/
theorem osqpOnlineStep_state_eq_of_zero_residuals {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {l u : Fin m → ℝ}
    (hlb : l ≤ u) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (Nc : ℕ) {ρ : Fin m → ℝ} (hρ : ∀ i, 0 < ρ i)
    {d : Fin n → Fin n → ℝ} (hd : (osqpReducedMatrix P A σ ρ).IsConjugateDirections d)
    {sStar : OsqpState (Fin n) (Fin m)} (hz : sStar.z ∈ osqpBoxSet l u)
    (hprim : osqpPrimalResidual A sStar = 0) (hdual : osqpDualResidual P q A sStar = 0)
    (hproj : AugmentedLagrangian.clampBox l u (sStar.z + fun i ↦ (ρ i)⁻¹ * sStar.y i) = sStar.z)
    (k : ℕ) :
    (osqpOnlineStep P q A l u σ γ Nc d k ⟨sStar, ρ⟩).state = sStar ∧
      (Nc ≤ k → osqpOnlineStep P q A l u σ γ Nc d k ⟨sStar, ρ⟩ = ⟨sStar, ρ⟩) := by
  have hx_cd := cdIterate_osqpReducedMatrix_fin hP q A hσ (fun i ↦ (hρ i).le) sStar hd sStar.x
  have hfix :=
    (isMinOn_and_fixedPoint_of_zero_residuals hP q A hlb hσ γ hρ hz hprim hdual hproj).2.2
  have hstate : (osqpOnlineStep P q A l u σ γ Nc d k ⟨sStar, ρ⟩).state = sStar := by
    rw [osqpOnlineStep_state]
    change osqpRelaxProjectDual l u γ ρ sStar
        (cdIterate (osqpReducedMatrix P A σ ρ) (osqpReducedRhs q A σ ρ sStar) d sStar.x n)
        (A *ᵥ cdIterate (osqpReducedMatrix P A σ ρ) (osqpReducedRhs q A σ ρ sStar) d sStar.x n) =
      sStar
    rw [hx_cd, ← osqpIndirectStep_def, hfix]
  exact ⟨hstate, fun hk ↦
    OsqpOnlineState.ext hstate (by simp only [osqpOnlineStep_ρ, ite_eq_right (not_lt_of_ge hk)])⟩

end OnlineComputation

/-! ### 4. Sharpness and Concrete `Fin 2` / `Fin 4` Benchmark Instantiations -/

section BenchmarkWitnesses

/-- Sharpness of `IsDecoupledConjugate` versus `IsConjugateDirections` on `Fin 2`: a coupled
conjugate family need not satisfy `IsDecoupledConjugate` and loses conjugacy under `ρ ↦ 2 • ρ`. -/
theorem exists_conjugateDirections_not_isDecoupledConjugate_fin2 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let σ : ℝ := 1
    let ρ : Fin 2 → ℝ := ![3, 1]
    let α : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![1, -2]]
    P.PosSemidef ∧ (0 < σ) ∧ (∀ i, 0 < ρ i) ∧
      (osqpReducedMatrix P A σ ρ).IsConjugateDirections (fun p ↦ coordVec (α p)) ∧
      ¬ IsDecoupledConjugate P A σ ρ α ∧
      ¬ (osqpReducedMatrix P A σ ((2 : ℝ) • ρ)).IsConjugateDirections (fun p ↦ coordVec (α p)) := by
  intro P A σ ρ α
  have hR1 : osqpReducedMatrix P A σ ρ = Matrix.of ![![(4 : ℝ), 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [osqpReducedMatrix_def, P, A, σ, ρ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hR2 : osqpReducedMatrix P A σ ((2 : ℝ) • ρ) = Matrix.of ![![(7 : ℝ), 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [osqpReducedMatrix_def, P, A, σ, ρ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hd1 : (osqpReducedMatrix P A σ ρ).IsConjugateDirections (fun p ↦ coordVec (α p)) := by
    rw [Matrix.IsConjugateDirections, PaperLib.Matrix.isConjugateDirections_iff]
    refine ⟨fun k ↦ by
      rw [coordVec_eq_self]
      fin_cases k <;> (intro h0; have h := congr_fun h0 0; norm_num [α] at h), fun i j hij ↦ ?_⟩
    dsimp only; rw [coordVec_eq_self, coordVec_eq_self, hR1]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [α, dotProduct, mulVec, Fin.sum_univ_two]
  have hnot_dec : ¬ IsDecoupledConjugate P A σ ρ α := fun hdec ↦ by
    have hp := (hdec 0 1 (by decide)).1; rw [primalCoordQuad_eq_dotProduct] at hp
    norm_num [P, σ, α, dotProduct, mulVec, Fin.sum_univ_two] at hp
  have hnot_d2 :
      ¬ (osqpReducedMatrix P A σ ((2 : ℝ) • ρ)).IsConjugateDirections (fun p ↦ coordVec (α p)) :=
    fun hd2 ↦ by
      have horth := IsConjugateDirections.dotProduct_mulVec_eq_zero hd2 (i := 0) (j := 1)
        (by decide)
      rw [coordVec_eq_self, coordVec_eq_self, hR2] at horth
      norm_num [α, dotProduct, mulVec, Fin.sum_univ_two] at horth
  exact ⟨Matrix.PosSemidef.zero, zero_lt_one, fun i ↦ by fin_cases i <;> norm_num [ρ],
    hd1, hnot_dec, hnot_d2⟩

/-- Concrete non-degenerate `Fin 2` witness with singular non-diagonal `P = [[1, 4], [4, 16]]`,
noncommuting `(P + σ • 1)` and `Aᵀ * Matrix.diagonal ρOff * A`, explicit integer decoupled
directions `α = ![![2, 1], ![2, -1]]`, exact adaptive scale `osqpAugUpdateScale P q A s₀ = 2`,
updated online weights `(osqpOnlineIter ... 1).ρ = ![2, 8]`, and active-box KKT solution
`sStar = ⟨![2, 0], ![2, 0], ![2, -3]⟩`. -/
theorem augmentationSelection_fin2_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 4], ![4, 16]]
    let q : Fin 2 → ℝ := ![-4, -5]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 2]
    let σ : ℝ := 4
    let γ : ℝ := 1
    let Nc : ℕ := 2
    let ρOff : Fin 2 → ℝ := ![1, 4]
    let α : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![2, -1]]
    let d : Fin 2 → Fin 2 → ℝ := fun p ↦ coordVec (α p)
    let s₀ : OsqpState (Fin 2) (Fin 2) := ⟨![2, 0], ![0, 0], ![0, -1]⟩
    let sStar : OsqpState (Fin 2) (Fin 2) := ⟨![2, 0], ![2, 0], ![2, -3]⟩
    P.PosSemidef ∧ ¬ P.PosDef ∧
      (P + σ • 1) * (Aᵀ * Matrix.diagonal ρOff * A) ≠
        (Aᵀ * Matrix.diagonal ρOff * A) * (P + σ • 1) ∧
      IsDecoupledConjugate P A σ ρOff α ∧ osqpAugUpdateScale P q A s₀ = 2 ∧
      (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff 1).ρ = ![2, 8] ∧
      IsDecoupledConjugate P A σ (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff 1).ρ α ∧
      (Matrix.diagonal (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff 1).ρ).PosDef ∧
      IsOsqpBoxFeasible A l u sStar.x ∧
      IsMinOn (qpObj P q) {x | IsOsqpBoxFeasible A l u x} sStar.x ∧
      osqpIndirectStep P q A l u σ γ ρOff sStar = sStar := by
  intro P q A l u σ γ Nc ρOff α d s₀ sStar
  have hP : P.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]) fun x ↦ ?_
    have hquad : star x ⬝ᵥ (P *ᵥ x) = (x 0 + 4 * x 1) ^ 2 := by
      simp only [P, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hquad]; exact sq_nonneg _
  have hnot_pd : ¬ P.PosDef := fun hpd ↦ by
    have hne : ![(4 : ℝ), -1] ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; norm_num at h
    have hpos := hpd.dotProduct_mulVec_pos hne
    have hzero : star ![(4 : ℝ), -1] ⬝ᵥ (P *ᵥ ![(4 : ℝ), -1]) = 0 := by
      norm_num [P, dotProduct, mulVec, Fin.sum_univ_two]
    linarith
  have hnoncomm : (P + σ • 1) * (Aᵀ * Matrix.diagonal ρOff * A) ≠
      (Aᵀ * Matrix.diagonal ρOff * A) * (P + σ • 1) := fun hcomm ↦ by
    have h01 := congr_fun (congr_fun hcomm 0) 1
    simp [P, A, σ, ρOff, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hdec : IsDecoupledConjugate P A σ ρOff α := fun p q hpq ↦ by
    rw [primalCoordQuad_eq_dotProduct, augCoordQuad_eq_dotProduct]
    fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq |
      (constructor <;>
        norm_num [P, A, σ, ρOff, α, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two])
  have hnorm2 : ∀ v : Fin 2 → ℝ, ‖v‖ = max |v 0| |v 1| := fun v ↦
    le_antisymm (by rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg (v 0)))]
                    intro i; fin_cases i <;> simp [Real.norm_eq_abs])
      (max_le (le_norm_pi_abs v 0) (le_norm_pi_abs v 1))
  have hscale : osqpAugUpdateScale P q A s₀ = 2 := by
    rw [osqpAugUpdateScale_def, hnorm2 (osqpPrimalResidual A s₀), hnorm2 (A *ᵥ s₀.x), hnorm2 s₀.z,
      hnorm2 (osqpDualResidual P q A s₀), hnorm2 (P *ᵥ s₀.x), hnorm2 (Aᵀ *ᵥ s₀.y), hnorm2 q]
    have hcalc : ((max |osqpPrimalResidual A s₀ 0| |osqpPrimalResidual A s₀ 1| /
        max (max |(A *ᵥ s₀.x) 0| |(A *ᵥ s₀.x) 1|) (max |s₀.z 0| |s₀.z 1|)) /
      (max |osqpDualResidual P q A s₀ 0| |osqpDualResidual P q A s₀ 1| /
        max (max |(P *ᵥ s₀.x) 0| |(P *ᵥ s₀.x) 1|)
          (max (max |(Aᵀ *ᵥ s₀.y) 0| |(Aᵀ *ᵥ s₀.y) 1|) (max |q 0| |q 1|)))) = 4 := by
      norm_num [osqpPrimalResidual_apply, osqpDualResidual_apply, P, q, A, s₀,
        mulVec, dotProduct, Fin.sum_univ_two]
    rw [hcalc, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hρ1 : (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff 1).ρ = ![2, 8] := by
    rw [osqpOnlineIter_succ, osqpOnlineIter_zero, osqpOnlineStep_ρ,
      ite_eq_left (by decide : 0 < Nc), osqpUpdateRho_def, hscale]
    ext i; fin_cases i <;> norm_num [ρOff]
  have hdir : ∀ p, coordVec (α p) ≠ 0 := fun p ↦ by
    rw [coordVec_eq_self]; fin_cases p <;> (intro h0; have h := congr_fun h0 0; norm_num [α] at h)
  have hρOff_pos : ∀ i, 0 < ρOff i := fun i ↦ by fin_cases i <;> norm_num [ρOff]
  have hinv1 := osqpOnlineIter_invariance_and_exact_step hP q A l u (by norm_num : 0 < σ)
    γ Nc hdir hρOff_pos hdec s₀ 1
  have hpd1 : (Matrix.diagonal (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff 1).ρ).PosDef := by
    rw [hρ1, posDef_osqpAugMatrix_iff]; intro i; fin_cases i <;> norm_num
  have hlb : l ≤ u := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hzStar : sStar.z ∈ osqpBoxSet l u := by
    rw [mem_osqpBoxSet_iff_forall]; intro i; fin_cases i <;> norm_num [sStar, l, u]
  have hprimStar : osqpPrimalResidual A sStar = 0 := by
    ext i; fin_cases i <;> norm_num [osqpPrimalResidual_apply, A, sStar]
  have hdualStar : osqpDualResidual P q A sStar = 0 := by
    ext i; fin_cases i <;>
      norm_num [osqpDualResidual_apply, P, q, A, sStar, mulVec, dotProduct, Fin.sum_univ_two]
  have hprojStar :
      AugmentedLagrangian.clampBox l u (sStar.z + fun i ↦ (ρOff i)⁻¹ * sStar.y i) = sStar.z := by
    ext i; fin_cases i <;>
      (simp only [AugmentedLagrangian.clampBox_def, Pi.add_apply, l, u, ρOff, sStar]; norm_num)
  obtain ⟨hfeas, hmin, hfix⟩ := isMinOn_and_fixedPoint_of_zero_residuals hP q A hlb
    (by norm_num : 0 < σ) γ hρOff_pos hzStar hprimStar hdualStar hprojStar
  exact ⟨hP, hnot_pd, hnoncomm, hdec, hscale, hρ1, hinv1.1, hpd1, hfeas, hmin, hfix⟩

/-- Instantiation on the four-dimensional (`Fin 4`) benchmark quadratic program with
positive-definite Hessian `P`, `A = 1`, `q = ![1, 1, 1, 1]`, `l = ![-2, -1, -3, -4]`,
`u = ![10, 1, 3, 0]`, `σ = 1 / 10000`, `γ = 13 / 10`, `Nc = 5`, and
`ρOff = ![1 / 10, 1087 / 10000, 1757 / 10000, 1631 / 10000]`. -/
theorem kumarSection4_fin4_offline_and_online :
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![3, 1, 3, 2], ![1, 1, 2, 1], ![3, 2, 8, 4], ![2, 1, 4, 3]]
    let q : Fin 4 → ℝ := ![1, 1, 1, 1]
    let A : Matrix (Fin 4) (Fin 4) ℝ := 1
    let l : Fin 4 → ℝ := ![-2, -1, -3, -4]
    let u : Fin 4 → ℝ := ![10, 1, 3, 0]
    let σ : ℝ := 1 / 10000
    let γ : ℝ := 13 / 10
    let Nc : ℕ := 5
    let ρOff : Fin 4 → ℝ := ![1 / 10, 1087 / 10000, 1757 / 10000, 1631 / 10000]
    P.PosDef ∧ (Matrix.diagonal (boydInitRho l u (1 / 5))).PosDef ∧
      ∃ α : Fin 4 → Fin 4 → ℝ, (∀ p, coordVec (α p) ≠ 0) ∧ IsDecoupledConjugate P A σ ρOff α ∧
        ∀ (s₀ : OsqpState (Fin 4) (Fin 4)) (k : ℕ),
          let d := fun p ↦ coordVec (α p)
          let osk := osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff k
          IsDecoupledConjugate P A σ osk.ρ α ∧
            (osqpReducedMatrix P A σ osk.ρ).IsConjugateDirections d ∧
            (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff (k + 1)).state =
              osqpIndirectStep P q A l u σ γ osk.ρ osk.state ∧
            (Nc ≤ k → osk.ρ = (osqpOnlineIter P q A l u σ γ Nc d s₀ ρOff Nc).ρ) := by
  intro P q A l u σ γ Nc ρOff
  have hP_herm : P.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have hP_pd : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_herm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (P *ᵥ x) =
        (x 0 + x 1 + 2 * x 2 + x 3) ^ 2 + (x 0 + x 2 + x 3) ^ 2 +
          (x 2 + x 3) ^ 2 + x 0 ^ 2 + 2 * x 2 ^ 2 := by
      simp only [P, star_trivial, dotProduct, mulVec, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    rw [hquad]; by_contra! hle
    have hnn1 := sq_nonneg (x 0 + x 1 + 2 * x 2 + x 3)
    have hnn2 := sq_nonneg (x 0 + x 2 + x 3)
    have hnn3 := sq_nonneg (x 2 + x 3)
    have hnn4 := sq_nonneg (x 0)
    have hnn5 := sq_nonneg (x 2)
    have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h23 : x 2 + x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h0123 : x 0 + x 1 + 2 * x 2 + x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
    apply hx; ext i; fin_cases i
    · change x 0 = 0; linarith
    · change x 1 = 0; linarith
    · change x 2 = 0; linarith
    · change x 3 = 0; linarith
  have hboyd := posDef_diagonal_boydInitRho l u (by norm_num : (0 : ℝ) < 1 / 5)
  have hσ : 0 < σ := by norm_num [σ]
  have hρOff : ∀ i, 0 < ρOff i := fun i ↦ by fin_cases i <;> norm_num [ρOff]
  obtain ⟨α, -, hdir, hdec, -⟩ := exists_offline_decoupledConjugate hP_pd.posSemidef A hσ hρOff
  refine ⟨hP_pd, hboyd, α, hdir, hdec, fun s₀ k ↦ ?_⟩
  have hinv := osqpOnlineIter_invariance_and_exact_step hP_pd.posSemidef q A l u hσ γ Nc
    hdir hρOff hdec s₀ k
  exact ⟨hinv.1, hinv.2.2.1, hinv.2.2.2.1,
    fun hk ↦ osqpOnlineIter_rho_eq_of_le P q A l u σ γ Nc (fun p ↦ coordVec (α p)) s₀ ρOff hk⟩

end BenchmarkWitnesses

end Papers.arxiv_2503_05941
