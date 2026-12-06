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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2507_00301.Defs
public import Papers.arxiv_2507_00301.KleinGordonZakharovFOM
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linter.Style

/-!
# Structure-Preserving Lift & Learn ROM for Klein–Gordon–Zakharov Equations

This module formalizes the seven-block nonintrusive structure-preserving Lift & Learn reduced-order
model for the two-dimensional Klein–Gordon–Zakharov (KGZ) equations from `arXiv:2507.00301v2`:
- Seven-block coupled projection basis `kgzBlockBasis Φ V = blkdiag(Φ, Φ, Φ, Φ, V, V, V)` and
  analytical reduced quadratic operators `kgzHp` and `kgzHw`.
- Exact equivalence between the Galerkin-projected Hadamard KGZ ROM and the Kronecker-operator KGZ
  ROM (`isKGZROMHadamardTrajectoryOn_iff_kronecker`).
- Perturbed lifted KGZ energy (`kgzPerturbedLiftedEnergy`), exact conservation under symmetric
  reduced linear operators (`kgzPerturbedLiftedEnergy_conserved`), and Euclidean operator-norm
  perturbation bound (`abs_kgzDeltaEnergy_le`).
- Decoupled Frobenius-norm Operator Inference objectives for `Dhat_q1`, `Dhat_q2`, and `Dhat_φ`,
  together with a concrete joint domain instantiation on `ZMod N × ZMod N` (`N ≥ 2`) with
  `-Matrix.periodicLaplacian2D N`.

## Main declarations
- `Papers.arxiv_2507_00301.kgzBlockBasis`
- `Papers.arxiv_2507_00301.IsKGZROMHadamardTrajectoryOn`
- `Papers.arxiv_2507_00301.IsKGZROMKroneckerTrajectoryOn`
- `Papers.arxiv_2507_00301.isKGZROMHadamardTrajectoryOn_iff_kronecker`
- `Papers.arxiv_2507_00301.kgzPerturbedLiftedEnergy_conserved`
- `Papers.arxiv_2507_00301.abs_kgzDeltaEnergy_le`
- `Papers.arxiv_2507_00301.kgzOpInfObjectives_eq_zero_of_exact`
- `Papers.arxiv_2507_00301.kgzROM_torus2D_instantiation`

## Source correspondence
- `main.tex` (`arXiv:2507.00301v2`), Section 4.3.2 (lines 941–970): seven-block block-diagonal
  basis, analytical quadratic operators, nonintrusive KGZ ROM, and decoupled symmetric Operator
  Inference learning problems.

## Formalization notes
Uses the weight-corrected lifted KGZ energy `kgzLiftedFOMEnergy` from `KleinGordonZakharovFOM` (see
`README.md#formalization-notes` for details on the factor `2` on `(q₁, q₂, p₁, p₂)` in
`(1/2) yᵀ M y`).
-/

namespace Papers.arxiv_2507_00301

open Matrix
open scoped BigOperators

public section

private lemma blockDiagonal_mulVec_pack {ι α o : Type*} [Fintype α] [Fintype o] [DecidableEq o]
    (B : o → Matrix ι α ℝ) (v : o → α → ℝ) : (Matrix.blockDiagonal B *ᵥ fun p : α × o ↦ v p.2 p.1) =
      fun p : ι × o ↦ (B p.2 *ᵥ v p.2) p.1 := by
  ext ⟨i, k⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, ite_mul, zero_mul]; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]

private lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ v τ) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  simpa only [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i (_ : i ∈ _) ↦
    (hasDerivAt_pi.mp hu i).fun_mul (hasDerivAt_pi.mp hv i)

private lemma hasDerivAt_mulVec {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) {u : ℝ → ι → ℝ}
    {u' : ι → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) : HasDerivAt (fun τ ↦ A *ᵥ u τ) (A *ᵥ u') t :=
  hasDerivAt_pi.mpr fun k ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hasDerivAt_pi.mp hu i).const_mul (A k i)

private lemma hasDerivAt_quadForm_symm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ u τ ⬝ᵥ (A *ᵥ u τ)) (2 * (u' ⬝ᵥ (A *ᵥ u t))) t := by
  refine (hasDerivAt_dotProduct hu (hasDerivAt_mulVec A hu)).congr_deriv ?_
  rw [Matrix.dotProduct_mulVec (u t), ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]; ring

private lemma hasDerivAt_dotProduct_self {ι : Type*} [Fintype ι] {u : ℝ → ι → ℝ} {u' : ι → ℝ}
    {t : ℝ} (hu : HasDerivAt u u' t) : HasDerivAt (fun τ ↦ u τ ⬝ᵥ u τ) (2 * (u' ⬝ᵥ u t)) t := by
  refine (hasDerivAt_dotProduct hu hu).congr_deriv ?_; rw [dotProduct_comm (u t) u']; ring

private lemma eq_of_hasDerivAt_zero_on {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → G} {s : Set ℝ} (hs : Convex ℝ s) (hf : ∀ t ∈ s, HasDerivAt f 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : f t₁ = f t₂ := by
  simpa [sub_eq_zero] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ ↦ (0 : G))
    (C := 0) (fun t ht ↦ (hf t ht).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₂ ht₁

/-! ### 7-Block Structure-Preserving Lift & Learn KGZ ROM -/

/-- Seven-block packed lifted state `[q₁ᵀ, q₂ᵀ, p₁ᵀ, p₂ᵀ, φ_potᵀ, φ_ionᵀ, wᵀ]ᵀ` on `α × Fin 7`. -/
@[nolint defsWithUnderscore]
def kgzPackLiftedState {α : Type*} (q₁ q₂ p₁ p₂ φ_pot φ_ion w : α → ℝ) : α × Fin 7 → ℝ :=
  fun p ↦ (![q₁, q₂, p₁, p₂, φ_pot, φ_ion, w] p.2) p.1
theorem kgzPackLiftedState_def {α : Type*} (q₁ q₂ p₁ p₂ φ_pot φ_ion w : α → ℝ) :
    kgzPackLiftedState q₁ q₂ p₁ p₂ φ_pot φ_ion w =
      fun p ↦ (![q₁, q₂, p₁, p₂, φ_pot, φ_ion, w] p.2) p.1 := by rfl

/-- Seven-block projection basis `blkdiag(Φ, Φ, Φ, Φ, V, V, V)` for the lifted KGZ system. -/
@[nolint defsWithUnderscore]
def kgzBlockBasis {ι ρ : Type*} (Φ V : Matrix ι ρ ℝ) : Matrix (ι × Fin 7) (ρ × Fin 7) ℝ :=
  Matrix.blockDiagonal ![Φ, Φ, Φ, Φ, V, V, V]
theorem kgzBlockBasis_def {ι ρ : Type*} (Φ V : Matrix ι ρ ℝ) :
    kgzBlockBasis Φ V = Matrix.blockDiagonal ![Φ, Φ, Φ, Φ, V, V, V] := by rfl

/-- Column-orthonormality of `kgzBlockBasis Φ V` when `Φ` and `V` have orthonormal columns. -/
theorem IsColumnOrthonormal.kgzBlockBasis {ι ρ : Type*} [Fintype ι] [DecidableEq ρ]
    {Φ V : Matrix ι ρ ℝ} (hΦ : IsColumnOrthonormal Φ) (hV : IsColumnOrthonormal V) :
    IsColumnOrthonormal (Papers.arxiv_2507_00301.kgzBlockBasis Φ V) := by
  rw [isColumnOrthonormal_iff] at hΦ hV ⊢
  rw [kgzBlockBasis_def, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
  have hblk : (fun k : Fin 7 ↦ (![Φ, Φ, Φ, Φ, V, V, V] k)ᵀ * ![Φ, Φ, Φ, Φ, V, V, V] k) =
      (1 : Fin 7 → Matrix ρ ρ ℝ) := by
    ext k r₁ r₂; fin_cases k <;> first
      | exact congr_fun (congr_fun hΦ r₁) r₂ | exact congr_fun (congr_fun hV r₁) r₂
  rw [hblk, Matrix.blockDiagonal_one]

/-- Blockwise reconstruction formula for `kgzBlockBasis Φ V` on packed lifted reduced states. -/
theorem kgzBlockBasis_mulVec_packLiftedState {ι ρ : Type*} [Fintype ρ] (Φ V : Matrix ι ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ρ → ℝ) :
    kgzBlockBasis Φ V *ᵥ kgzPackLiftedState qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what =
      kgzPackLiftedState (Φ *ᵥ qhat₁) (Φ *ᵥ qhat₂) (Φ *ᵥ phat₁) (Φ *ᵥ phat₂)
        (V *ᵥ φhat_pot) (V *ᵥ φhat_ion) (V *ᵥ what) := by
  rw [kgzBlockBasis_def, kgzPackLiftedState_def, kgzPackLiftedState_def, blockDiagonal_mulVec_pack]
  ext ⟨_, k⟩; fin_cases k <;> rfl

/-- Analytical reduced quadratic operator `Ĥ_p = -quadCrossOp Φ V Φ` for KGZ momentum coupling. -/
@[nolint defsWithUnderscore]
def kgzHp {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ := -quadCrossOp Φ V Φ
theorem kgzHp_def {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) :
    kgzHp Φ V = -quadCrossOp Φ V Φ := by rfl

/-- Analytical reduced quadratic operator `Ĥ_w = 2 • quadCrossOp V Φ Φ` for KGZ auxiliary lifting.
-/
@[nolint defsWithUnderscore]
def kgzHw {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) : Matrix ρ (ρ × ρ) ℝ :=
  (2 : ℝ) • quadCrossOp V Φ Φ
theorem kgzHw_def {ι ρ : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ) :
    kgzHw Φ V = (2 : ℝ) • quadCrossOp V Φ Φ := by rfl

section ROMDynamics
variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- Trajectory predicate for the seven-block structure-preserving KGZ ROM in Hadamard form. -/
@[nolint defsWithUnderscore]
def IsKGZROMHadamardTrajectoryOn (Φ V : Matrix ι ρ ℝ) (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt qhat₁ (phat₁ t) t ∧ HasDerivAt qhat₂ (phat₂ t) t ∧
    HasDerivAt phat₁ (Dhat_q1 *ᵥ qhat₁ t - qhat₁ t -
      Φᵀ *ᵥ ((V *ᵥ φhat_ion t) * (Φ *ᵥ qhat₁ t)) - Φᵀ *ᵥ ((V *ᵥ what t) * (Φ *ᵥ qhat₁ t))) t ∧
    HasDerivAt phat₂ (Dhat_q2 *ᵥ qhat₂ t - qhat₂ t -
      Φᵀ *ᵥ ((V *ᵥ φhat_ion t) * (Φ *ᵥ qhat₂ t)) - Φᵀ *ᵥ ((V *ᵥ what t) * (Φ *ᵥ qhat₂ t))) t ∧
    HasDerivAt φhat_pot (φhat_ion t + what t) t ∧ HasDerivAt φhat_ion (Dhat_φ *ᵥ φhat_pot t) t ∧
    HasDerivAt what (Vᵀ *ᵥ ((2 : ℝ) • ((Φ *ᵥ qhat₁ t) * (Φ *ᵥ phat₁ t)) +
      (2 : ℝ) • ((Φ *ᵥ qhat₂ t) * (Φ *ᵥ phat₂ t)))) t
@[simp] theorem isKGZROMHadamardTrajectoryOn_iff (Φ V : Matrix ι ρ ℝ)
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ) (s : Set ℝ) :
    IsKGZROMHadamardTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s ↔ ∀ t ∈ s,
      HasDerivAt qhat₁ (phat₁ t) t ∧ HasDerivAt qhat₂ (phat₂ t) t ∧
      HasDerivAt phat₁ (Dhat_q1 *ᵥ qhat₁ t - qhat₁ t -
        Φᵀ *ᵥ ((V *ᵥ φhat_ion t) * (Φ *ᵥ qhat₁ t)) - Φᵀ *ᵥ ((V *ᵥ what t) * (Φ *ᵥ qhat₁ t))) t ∧
      HasDerivAt phat₂ (Dhat_q2 *ᵥ qhat₂ t - qhat₂ t -
        Φᵀ *ᵥ ((V *ᵥ φhat_ion t) * (Φ *ᵥ qhat₂ t)) - Φᵀ *ᵥ ((V *ᵥ what t) * (Φ *ᵥ qhat₂ t))) t ∧
      HasDerivAt φhat_pot (φhat_ion t + what t) t ∧ HasDerivAt φhat_ion (Dhat_φ *ᵥ φhat_pot t) t ∧
      HasDerivAt what (Vᵀ *ᵥ ((2 : ℝ) • ((Φ *ᵥ qhat₁ t) * (Φ *ᵥ phat₁ t)) +
        (2 : ℝ) • ((Φ *ᵥ qhat₂ t) * (Φ *ᵥ phat₂ t)))) t := by rfl

/-- Trajectory predicate for the seven-block Lift & Learn KGZ ROM in Kronecker-operator form. -/
@[nolint defsWithUnderscore]
def IsKGZROMKroneckerTrajectoryOn (Φ V : Matrix ι ρ ℝ) (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt qhat₁ (phat₁ t) t ∧ HasDerivAt qhat₂ (phat₂ t) t ∧
    HasDerivAt phat₁ (Dhat_q1 *ᵥ qhat₁ t - qhat₁ t +
      kgzHp Φ V *ᵥ vecKronecker (φhat_ion t) (qhat₁ t) +
      kgzHp Φ V *ᵥ vecKronecker (what t) (qhat₁ t)) t ∧
    HasDerivAt phat₂ (Dhat_q2 *ᵥ qhat₂ t - qhat₂ t +
      kgzHp Φ V *ᵥ vecKronecker (φhat_ion t) (qhat₂ t) +
      kgzHp Φ V *ᵥ vecKronecker (what t) (qhat₂ t)) t ∧
    HasDerivAt φhat_pot (φhat_ion t + what t) t ∧ HasDerivAt φhat_ion (Dhat_φ *ᵥ φhat_pot t) t ∧
    HasDerivAt what
      (kgzHw Φ V *ᵥ (vecKronecker (qhat₁ t) (phat₁ t) + vecKronecker (qhat₂ t) (phat₂ t))) t
@[simp] theorem isKGZROMKroneckerTrajectoryOn_iff (Φ V : Matrix ι ρ ℝ)
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ) (s : Set ℝ) :
    IsKGZROMKroneckerTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s ↔ ∀ t ∈ s,
      HasDerivAt qhat₁ (phat₁ t) t ∧ HasDerivAt qhat₂ (phat₂ t) t ∧
      HasDerivAt phat₁ (Dhat_q1 *ᵥ qhat₁ t - qhat₁ t +
        kgzHp Φ V *ᵥ vecKronecker (φhat_ion t) (qhat₁ t) +
        kgzHp Φ V *ᵥ vecKronecker (what t) (qhat₁ t)) t ∧
      HasDerivAt phat₂ (Dhat_q2 *ᵥ qhat₂ t - qhat₂ t +
        kgzHp Φ V *ᵥ vecKronecker (φhat_ion t) (qhat₂ t) +
        kgzHp Φ V *ᵥ vecKronecker (what t) (qhat₂ t)) t ∧
      HasDerivAt φhat_pot (φhat_ion t + what t) t ∧ HasDerivAt φhat_ion (Dhat_φ *ᵥ φhat_pot t) t ∧
      HasDerivAt what
        (kgzHw Φ V *ᵥ (vecKronecker (qhat₁ t) (phat₁ t) + vecKronecker (qhat₂ t) (phat₂ t))) t := by
  rfl

/-- Exact equivalence between the Galerkin-projected Hadamard KGZ ROM and the Kronecker KGZ ROM. -/
theorem isKGZROMHadamardTrajectoryOn_iff_kronecker (Φ V : Matrix ι ρ ℝ)
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ) (s : Set ℝ) :
    IsKGZROMHadamardTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s ↔
    IsKGZROMKroneckerTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s := by
  refine forall₂_congr fun t _ ↦ ?_
  have hp : ∀ (Dhat : Matrix ρ ρ ℝ) (q : ρ → ℝ), Dhat *ᵥ q - q +
      kgzHp Φ V *ᵥ vecKronecker (φhat_ion t) q + kgzHp Φ V *ᵥ vecKronecker (what t) q =
      Dhat *ᵥ q - q - Φᵀ *ᵥ ((V *ᵥ φhat_ion t) * (Φ *ᵥ q)) -
        Φᵀ *ᵥ ((V *ᵥ what t) * (Φ *ᵥ q)) := fun Dhat q ↦ by
    rw [kgzHp_def, Matrix.neg_mulVec, Matrix.neg_mulVec, quadCrossOp_mulVec_vecKronecker,
      quadCrossOp_mulVec_vecKronecker, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hw : kgzHw Φ V *ᵥ (vecKronecker (qhat₁ t) (phat₁ t) + vecKronecker (qhat₂ t) (phat₂ t)) =
      Vᵀ *ᵥ ((2 : ℝ) • ((Φ *ᵥ qhat₁ t) * (Φ *ᵥ phat₁ t)) +
        (2 : ℝ) • ((Φ *ᵥ qhat₂ t) * (Φ *ᵥ phat₂ t))) := by
    rw [kgzHw_def, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
      quadCrossOp_mulVec_vecKronecker, quadCrossOp_mulVec_vecKronecker, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [hp Dhat_q1 (qhat₁ t), hp Dhat_q2 (qhat₂ t), hw]

/-- Quadratic energy perturbation across `Dhat_q1`, `Dhat_q2`, and `Dhat_φ`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzDeltaEnergy (D : Matrix ι ι ℝ) (Φ V : Matrix ι ρ ℝ)
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ) (qhat₁ qhat₂ φhat_pot : ρ → ℝ) : ℝ :=
  qhat₁ ⬝ᵥ ((intrusiveLinearOp Φ D - Dhat_q1) *ᵥ qhat₁) +
    qhat₂ ⬝ᵥ ((intrusiveLinearOp Φ D - Dhat_q2) *ᵥ qhat₂) +
    (1 / 2 : ℝ) * (φhat_pot ⬝ᵥ ((intrusiveLinearOp V D - Dhat_φ) *ᵥ φhat_pot))
theorem kgzDeltaEnergy_def (D : Matrix ι ι ℝ) (Φ V : Matrix ι ρ ℝ)
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ) (qhat₁ qhat₂ φhat_pot : ρ → ℝ) :
    kgzDeltaEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ qhat₁ qhat₂ φhat_pot =
      qhat₁ ⬝ᵥ ((intrusiveLinearOp Φ D - Dhat_q1) *ᵥ qhat₁) +
        qhat₂ ⬝ᵥ ((intrusiveLinearOp Φ D - Dhat_q2) *ᵥ qhat₂) +
        (1 / 2 : ℝ) * (φhat_pot ⬝ᵥ ((intrusiveLinearOp V D - Dhat_φ) *ᵥ φhat_pot)) := by rfl

private lemma dotProduct_mulVec_intrusive (U : Matrix ι ρ ℝ) (D : Matrix ι ι ℝ) (x : ρ → ℝ) :
    (U *ᵥ x) ⬝ᵥ (D *ᵥ (U *ᵥ x)) = x ⬝ᵥ (intrusiveLinearOp U D *ᵥ x) := by
  symm; rw [intrusiveLinearOp_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
end ROMDynamics

/-- Perturbed lifted KGZ energy evaluating `kgzLiftedFOMEnergy` on `kgzBlockBasis Φ V` plus
`kgzDeltaEnergy`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzPerturbedLiftedEnergy {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ V : Matrix ι ρ ℝ) (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ρ → ℝ) : ℝ :=
  let ybar := kgzBlockBasis Φ V *ᵥ kgzPackLiftedState qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what
  kgzLiftedFOMEnergy D (fun i ↦ ybar (i, 0)) (fun i ↦ ybar (i, 1)) (fun i ↦ ybar (i, 2))
    (fun i ↦ ybar (i, 3)) (fun i ↦ ybar (i, 4)) (fun i ↦ ybar (i, 5)) (fun i ↦ ybar (i, 6)) +
    kgzDeltaEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ qhat₁ qhat₂ φhat_pot
theorem kgzPerturbedLiftedEnergy_def {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (D : Matrix ι ι ℝ) (Φ V : Matrix ι ρ ℝ) (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ρ → ℝ) :
    kgzPerturbedLiftedEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ
        qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what =
      (let ybar := kgzBlockBasis Φ V *ᵥ
        kgzPackLiftedState qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what
      kgzLiftedFOMEnergy D (fun i ↦ ybar (i, 0)) (fun i ↦ ybar (i, 1)) (fun i ↦ ybar (i, 2))
        (fun i ↦ ybar (i, 3)) (fun i ↦ ybar (i, 4)) (fun i ↦ ybar (i, 5)) (fun i ↦ ybar (i, 6))) +
        kgzDeltaEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ qhat₁ qhat₂ φhat_pot := by rfl

/-- Intrinsic reduced quadratic energy of the learned seven-block KGZ ROM. -/
@[nolint defsWithUnderscore]
noncomputable def kgzROMIntrinsicEnergy {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ρ → ℝ) : ℝ :=
  qhat₁ ⬝ᵥ ((1 - Dhat_q1) *ᵥ qhat₁) + qhat₂ ⬝ᵥ ((1 - Dhat_q2) *ᵥ qhat₂) + phat₁ ⬝ᵥ phat₁ +
    phat₂ ⬝ᵥ phat₂ - (1 / 2 : ℝ) * (φhat_pot ⬝ᵥ (Dhat_φ *ᵥ φhat_pot)) +
    (1 / 2 : ℝ) * (φhat_ion ⬝ᵥ φhat_ion) + φhat_ion ⬝ᵥ what + (1 / 2 : ℝ) * (what ⬝ᵥ what)
theorem kgzROMIntrinsicEnergy_def {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ρ → ℝ) :
    kgzROMIntrinsicEnergy Dhat_q1 Dhat_q2 Dhat_φ qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what =
      qhat₁ ⬝ᵥ ((1 - Dhat_q1) *ᵥ qhat₁) + qhat₂ ⬝ᵥ ((1 - Dhat_q2) *ᵥ qhat₂) + phat₁ ⬝ᵥ phat₁ +
        phat₂ ⬝ᵥ phat₂ - (1 / 2 : ℝ) * (φhat_pot ⬝ᵥ (Dhat_φ *ᵥ φhat_pot)) +
        (1 / 2 : ℝ) * (φhat_ion ⬝ᵥ φhat_ion) + φhat_ion ⬝ᵥ what +
        (1 / 2 : ℝ) * (what ⬝ᵥ what) := by rfl

private lemma hasDerivAt_kgzROMIntrinsicEnergy_zero {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] {Φ V : Matrix ι ρ ℝ} {Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ}
    (hDq1 : Dhat_q1.IsSymm) (hDq2 : Dhat_q2.IsSymm) (hDφ : Dhat_φ.IsSymm)
    {qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ} {s : Set ℝ}
    (hrom : IsKGZROMKroneckerTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ kgzROMIntrinsicEnergy Dhat_q1 Dhat_q2 Dhat_φ
      (qhat₁ τ) (qhat₂ τ) (phat₁ τ) (phat₂ τ) (φhat_pot τ) (φhat_ion τ) (what τ)) 0 t := by
  obtain ⟨hq₁, hq₂, hp₁, hp₂, hφ_pot, hφ_ion, hw⟩ :=
    (isKGZROMHadamardTrajectoryOn_iff_kronecker Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s).mpr hrom t ht
  refine ((((((((hasDerivAt_quadForm_symm (Matrix.isSymm_one.sub hDq1) hq₁).fun_add
    (hasDerivAt_quadForm_symm (Matrix.isSymm_one.sub hDq2) hq₂)).fun_add
    (hasDerivAt_dotProduct_self hp₁)).fun_add (hasDerivAt_dotProduct_self hp₂)).fun_sub
    ((hasDerivAt_quadForm_symm hDφ hφ_pot).const_mul (1 / 2 : ℝ))).fun_add
    ((hasDerivAt_dotProduct_self hφ_ion).const_mul (1 / 2 : ℝ))).fun_add
    (hasDerivAt_dotProduct hφ_ion hw)).fun_add
    ((hasDerivAt_dotProduct_self hw).const_mul (1 / 2 : ℝ))).congr_deriv ?_
  have htr : ∀ (u : ι → ℝ) (q p : ρ → ℝ),
      (Φᵀ *ᵥ (u * (Φ *ᵥ q))) ⬝ᵥ p = u ⬝ᵥ ((Φ *ᵥ q) * (Φ *ᵥ p)) := fun u q p ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_entrywiseMul_rotate]
  have htrw : ∀ v : ρ → ℝ, v ⬝ᵥ (Vᵀ *ᵥ ((2 : ℝ) • ((Φ *ᵥ qhat₁ t) * (Φ *ᵥ phat₁ t)) +
      (2 : ℝ) • ((Φ *ᵥ qhat₂ t) * (Φ *ᵥ phat₂ t)))) =
      2 * ((V *ᵥ v) ⬝ᵥ ((Φ *ᵥ qhat₁ t) * (Φ *ᵥ phat₁ t))) +
        2 * ((V *ᵥ v) ⬝ᵥ ((Φ *ᵥ qhat₂ t) * (Φ *ᵥ phat₂ t))) := fun v ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct, dotProduct_sub, add_dotProduct,
    dotProduct_comm (Vᵀ *ᵥ _) (what t), htr, htrw, dotProduct_comm (Dhat_q1 *ᵥ qhat₁ t) (phat₁ t),
    dotProduct_comm (qhat₁ t) (phat₁ t), dotProduct_comm (Dhat_q2 *ᵥ qhat₂ t) (phat₂ t),
    dotProduct_comm (qhat₂ t) (phat₂ t), dotProduct_comm (Dhat_φ *ᵥ φhat_pot t) (φhat_ion t),
    dotProduct_comm (Dhat_φ *ᵥ φhat_pot t) (what t)]; ring

section ROMConservation
variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]

/-- Under column-orthonormality of `Φ` and `V`, `kgzPerturbedLiftedEnergy` equals
`kgzROMIntrinsicEnergy`. -/
theorem kgzPerturbedLiftedEnergy_eq_intrinsic {Φ V : Matrix ι ρ ℝ}
    (hΦ : IsColumnOrthonormal Φ) (hV : IsColumnOrthonormal V) (D : Matrix ι ι ℝ)
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ρ → ℝ) :
    kgzPerturbedLiftedEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ
        qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what =
      kgzROMIntrinsicEnergy Dhat_q1 Dhat_q2 Dhat_φ
        qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what := by
  rw [kgzPerturbedLiftedEnergy_def]; dsimp only
  rw [kgzBlockBasis_mulVec_packLiftedState, kgzPackLiftedState_def, kgzLiftedFOMEnergy_def,
    dotProduct_kgzBlockMatrix, kgzDeltaEnergy_def, kgzROMIntrinsicEnergy_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub, hΦ.dotProduct_mulVec, hV.dotProduct_mulVec,
    dotProduct_mulVec_intrusive]; ring

/-- Vanishing time derivative of `kgzPerturbedLiftedEnergy` along Kronecker KGZ ROM trajectories. -/
theorem hasDerivAt_kgzPerturbedLiftedEnergy_zero (D : Matrix ι ι ℝ) {Φ V : Matrix ι ρ ℝ}
    (hΦ : IsColumnOrthonormal Φ) (hV : IsColumnOrthonormal V)
    {Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ} (hDq1 : Dhat_q1.IsSymm) (hDq2 : Dhat_q2.IsSymm)
    (hDφ : Dhat_φ.IsSymm) {qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ}
    {s : Set ℝ} (hrom : IsKGZROMKroneckerTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ kgzPerturbedLiftedEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ
      (qhat₁ τ) (qhat₂ τ) (phat₁ τ) (phat₂ τ) (φhat_pot τ) (φhat_ion τ) (what τ)) 0 t := by
  simpa only [kgzPerturbedLiftedEnergy_eq_intrinsic hΦ hV] using
    hasDerivAt_kgzROMIntrinsicEnergy_zero hDq1 hDq2 hDφ hrom ht

/-- Exact conservation of `kgzPerturbedLiftedEnergy` on any convex time domain `s`. -/
theorem kgzPerturbedLiftedEnergy_conserved (D : Matrix ι ι ℝ) {Φ V : Matrix ι ρ ℝ}
    (hΦ : IsColumnOrthonormal Φ) (hV : IsColumnOrthonormal V)
    {Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ} (hDq1 : Dhat_q1.IsSymm) (hDq2 : Dhat_q2.IsSymm)
    (hDφ : Dhat_φ.IsSymm) {qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → ρ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hrom : IsKGZROMKroneckerTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what s) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    kgzPerturbedLiftedEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ
        (qhat₁ t₁) (qhat₂ t₁) (phat₁ t₁) (phat₂ t₁) (φhat_pot t₁) (φhat_ion t₁) (what t₁) =
      kgzPerturbedLiftedEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ
        (qhat₁ t₂) (qhat₂ t₂) (phat₁ t₂) (phat₂ t₂) (φhat_pot t₂) (φhat_ion t₂) (what t₂) :=
  eq_of_hasDerivAt_zero_on hs
    (fun _ ht ↦ hasDerivAt_kgzPerturbedLiftedEnergy_zero D hΦ hV hDq1 hDq2 hDφ hrom ht) ht₁ ht₂
end ROMConservation

section OperatorNormBound
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

private lemma abs_dotProduct_mulVec_le_opNorm {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ ρ ℝ) (x : ρ → ℝ) : |x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
  let u : EuclideanSpace ℝ ρ := WithLp.toLp 2 x; rw [← Matrix.inner_toEuclideanCLM A u u]
  calc |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A u⟫|
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A u‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm u) (norm_nonneg u)
    _ = ‖A‖ * ‖u‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- Euclidean operator-norm bound on `|kgzDeltaEnergy|` across `Dhat_q1`, `Dhat_q2`, `Dhat_φ`. -/
theorem abs_kgzDeltaEnergy_le {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (D : Matrix ι ι ℝ) (Φ V : Matrix ι ρ ℝ) (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (qhat₁ qhat₂ φhat_pot : ρ → ℝ) :
    |kgzDeltaEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ qhat₁ qhat₂ φhat_pot| ≤
      ‖intrusiveLinearOp Φ D - Dhat_q1‖ * ‖WithLp.toLp 2 qhat₁‖ ^ 2 +
        ‖intrusiveLinearOp Φ D - Dhat_q2‖ * ‖WithLp.toLp 2 qhat₂‖ ^ 2 +
        (1 / 2 : ℝ) * (‖intrusiveLinearOp V D - Dhat_φ‖ * ‖WithLp.toLp 2 φhat_pot‖ ^ 2) := by
  rw [kgzDeltaEnergy_def]
  have h1 := abs_dotProduct_mulVec_le_opNorm (intrusiveLinearOp Φ D - Dhat_q1) qhat₁
  have h2 := abs_dotProduct_mulVec_le_opNorm (intrusiveLinearOp Φ D - Dhat_q2) qhat₂
  have h3 := abs_dotProduct_mulVec_le_opNorm (intrusiveLinearOp V D - Dhat_φ) φhat_pot
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith
end OperatorNormBound

section OpInfObjectives
open scoped Matrix.Norms.Frobenius
variable {ρ κ : Type*} [Fintype ρ] [Fintype κ]

/-- Decoupled Frobenius-norm Operator Inference objective for inferring symmetric `Dhat_q1`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzOpInfQ1Objective (Phat1dot Qhat1 Phihat_ion What : Matrix ρ κ ℝ)
    (Hp : Matrix ρ (ρ × ρ) ℝ) (Dhat_q1 : Matrix ρ ρ ℝ) : ℝ :=
  ‖Phat1dot + Qhat1 - Hp * khatriRao Phihat_ion Qhat1 - Hp * khatriRao What Qhat1 - Dhat_q1 * Qhat1‖
theorem kgzOpInfQ1Objective_def (Phat1dot Qhat1 Phihat_ion What : Matrix ρ κ ℝ)
    (Hp : Matrix ρ (ρ × ρ) ℝ) (Dhat_q1 : Matrix ρ ρ ℝ) :
    kgzOpInfQ1Objective Phat1dot Qhat1 Phihat_ion What Hp Dhat_q1 =
      ‖Phat1dot + Qhat1 - Hp * khatriRao Phihat_ion Qhat1 - Hp * khatriRao What Qhat1 -
        Dhat_q1 * Qhat1‖ := by rfl

/-- Decoupled Frobenius-norm Operator Inference objective for inferring symmetric `Dhat_q2`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzOpInfQ2Objective (Phat2dot Qhat2 Phihat_ion What : Matrix ρ κ ℝ)
    (Hp : Matrix ρ (ρ × ρ) ℝ) (Dhat_q2 : Matrix ρ ρ ℝ) : ℝ :=
  ‖Phat2dot + Qhat2 - Hp * khatriRao Phihat_ion Qhat2 - Hp * khatriRao What Qhat2 - Dhat_q2 * Qhat2‖
theorem kgzOpInfQ2Objective_def (Phat2dot Qhat2 Phihat_ion What : Matrix ρ κ ℝ)
    (Hp : Matrix ρ (ρ × ρ) ℝ) (Dhat_q2 : Matrix ρ ρ ℝ) :
    kgzOpInfQ2Objective Phat2dot Qhat2 Phihat_ion What Hp Dhat_q2 =
      ‖Phat2dot + Qhat2 - Hp * khatriRao Phihat_ion Qhat2 - Hp * khatriRao What Qhat2 -
        Dhat_q2 * Qhat2‖ := by rfl

/-- Decoupled Frobenius-norm Operator Inference objective for inferring symmetric `Dhat_φ`. -/
@[nolint defsWithUnderscore]
noncomputable def kgzOpInfPhiObjective (Phihat_ion_dot Phihat_pot : Matrix ρ κ ℝ)
    (Dhat_φ : Matrix ρ ρ ℝ) : ℝ := ‖Phihat_ion_dot - Dhat_φ * Phihat_pot‖
theorem kgzOpInfPhiObjective_def (Phihat_ion_dot Phihat_pot : Matrix ρ κ ℝ)
    (Dhat_φ : Matrix ρ ρ ℝ) : kgzOpInfPhiObjective Phihat_ion_dot Phihat_pot Dhat_φ =
      ‖Phihat_ion_dot - Dhat_φ * Phihat_pot‖ := by rfl

/-- Exact consistency: all three KGZ Operator Inference objectives vanish on exact ROM snapshots. -/
theorem kgzOpInfObjectives_eq_zero_of_exact {ι : Type*} [Fintype ι] (Φ V : Matrix ι ρ ℝ)
    (Dhat_q1 Dhat_q2 Dhat_φ : Matrix ρ ρ ℝ)
    (Qhat1 Qhat2 Phihat_pot Phihat_ion What : Matrix ρ κ ℝ) :
    let Hp := kgzHp Φ V
    let Phat1dot := Matrix.of fun r s ↦ (Dhat_q1 *ᵥ fun a ↦ Qhat1 a s) r - Qhat1 r s +
      (Hp *ᵥ vecKronecker (fun a ↦ Phihat_ion a s) (fun a ↦ Qhat1 a s)) r +
      (Hp *ᵥ vecKronecker (fun a ↦ What a s) (fun a ↦ Qhat1 a s)) r
    let Phat2dot := Matrix.of fun r s ↦ (Dhat_q2 *ᵥ fun a ↦ Qhat2 a s) r - Qhat2 r s +
      (Hp *ᵥ vecKronecker (fun a ↦ Phihat_ion a s) (fun a ↦ Qhat2 a s)) r +
      (Hp *ᵥ vecKronecker (fun a ↦ What a s) (fun a ↦ Qhat2 a s)) r
    let Phihat_ion_dot := Matrix.of fun r s ↦ (Dhat_φ *ᵥ fun a ↦ Phihat_pot a s) r
    kgzOpInfQ1Objective Phat1dot Qhat1 Phihat_ion What Hp Dhat_q1 = 0 ∧
      kgzOpInfQ2Objective Phat2dot Qhat2 Phihat_ion What Hp Dhat_q2 = 0 ∧
      kgzOpInfPhiObjective Phihat_ion_dot Phihat_pot Dhat_φ = 0 := by
  intro Hp Phat1dot Phat2dot Phihat_ion_dot; refine ⟨?_, ?_, ?_⟩
  · rw [kgzOpInfQ1Objective_def, norm_eq_zero]; ext r s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, Phat1dot, Matrix.of_apply,
      mul_khatriRao_apply]; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]; ring
  · rw [kgzOpInfQ2Objective_def, norm_eq_zero]; ext r s
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, Phat2dot, Matrix.of_apply,
      mul_khatriRao_apply]; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]; ring
  · rw [kgzOpInfPhiObjective_def, norm_eq_zero]; ext r s
    simp [Phihat_ion_dot, Matrix.mul_apply, Matrix.mulVec, dotProduct]
end OpInfObjectives

/-! ### Joint 2D Discrete Torus Instantiation on `ZMod N × ZMod N` (`N ≥ 2`) -/

/-- Two-column orthonormal reduction basis on `ZMod N × ZMod N` supported at `(0, 0)` and `(0, 1)`.
-/
@[nolint defsWithUnderscore]
def kgzTorusBasis (N : ℕ) : Matrix (ZMod N × ZMod N) (Fin 2) ℝ :=
  Matrix.of fun p r ↦ if r = 0 then (if p = (0, 0) then 1 else 0) else (if p = (0, 1) then 1 else 0)
theorem kgzTorusBasis_def (N : ℕ) : kgzTorusBasis N = Matrix.of fun p r ↦
    if r = 0 then (if p = (0, 0) then 1 else 0) else (if p = (0, 1) then 1 else 0) := by rfl

private lemma zmod_zero_ne_one_of_two_le {N : ℕ} (hN : 2 ≤ N) : (0 : ZMod N) ≠ (1 : ZMod N) := by
  intro h; have hval := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval; omega

/-- For every `N ≥ 2`, `kgzTorusBasis N` has orthonormal columns on `ZMod N × ZMod N`. -/
theorem isColumnOrthonormal_kgzTorusBasis {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    IsColumnOrthonormal (kgzTorusBasis N) := by
  have h01 : ((0 : ZMod N), (0 : ZMod N)) ≠ ((0 : ZMod N), (1 : ZMod N)) := fun h ↦
    zmod_zero_ne_one_of_two_le hN (Prod.mk.inj h).2
  rw [isColumnOrthonormal_iff]; ext r₁ r₂; rw [Matrix.mul_apply]
  fin_cases r₁ <;> fin_cases r₂ <;> simp [kgzTorusBasis_def, Matrix.transpose_apply, h01, h01.symm]

private lemma kgzTorusBasis_quad_mulVec {N : ℕ} [NeZero N] (hN : 2 ≤ N) (u v : Fin 2 → ℝ) :
    (kgzTorusBasis N)ᵀ *ᵥ ((kgzTorusBasis N *ᵥ u) * (kgzTorusBasis N *ᵥ v)) = u * v := by
  have hz : (0 : ZMod N) ≠ 1 := zmod_zero_ne_one_of_two_le hN
  ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.mul_apply,
    kgzTorusBasis_def, hz, hz.symm]

/-- Joint domain instantiation of the seven-block structure-preserving KGZ ROM on the 2D periodic
discrete torus `ZMod N × ZMod N` (`N ≥ 2`) with `D = -Matrix.periodicLaplacian2D N`. -/
theorem kgzROM_torus2D_instantiation (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    let D := -Matrix.periodicLaplacian2D N; let Φ := kgzTorusBasis N; let V := kgzTorusBasis N
    let Dhat_q1 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Dhat_q2 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Dhat_φ : Matrix (Fin 2) (Fin 2) ℝ := 0
    ∃ qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what : ℝ → Fin 2 → ℝ,
      D.IsSymm ∧ IsColumnOrthonormal Φ ∧ IsColumnOrthonormal V ∧
      IsColumnOrthonormal (kgzBlockBasis Φ V) ∧ Dhat_q1.IsSymm ∧ Dhat_q2.IsSymm ∧ Dhat_φ.IsSymm ∧
      kgzHp Φ V ≠ 0 ∧ kgzHw Φ V ≠ 0 ∧
      IsKGZROMKroneckerTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
        qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what Set.univ ∧ qhat₁ 1 ≠ qhat₁ 0 ∧
      kgzDeltaEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ (qhat₁ 0) (qhat₂ 0) (φhat_pot 0) ≠ 0 ∧
      ∀ t : ℝ, kgzPerturbedLiftedEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ
          (qhat₁ t) (qhat₂ t) (phat₁ t) (phat₂ t) (φhat_pot t) (φhat_ion t) (what t) =
        kgzPerturbedLiftedEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ
          (qhat₁ 0) (qhat₂ 0) (phat₁ 0) (phat₂ 0) (φhat_pot 0) (φhat_ion 0) (what 0) := by
  intro D Φ V Dhat_q1 Dhat_q2 Dhat_φ
  let qhat₁ : ℝ → Fin 2 → ℝ := fun t r ↦ if r = 0 then Real.sqrt 2 / Real.cosh t else 0
  let qhat₂ : ℝ → Fin 2 → ℝ := 0; let phat₂ : ℝ → Fin 2 → ℝ := 0
  let phat₁ : ℝ → Fin 2 → ℝ := fun t r ↦
    if r = 0 then -Real.sqrt 2 * Real.sinh t / Real.cosh t ^ 2 else 0
  let φhat_pot : ℝ → Fin 2 → ℝ := fun t r ↦ if r = 0 then -2 * t + 2 * Real.tanh t else 0
  let φhat_ion : ℝ → Fin 2 → ℝ := fun _ r ↦ if r = 0 then -2 else 0
  let what : ℝ → Fin 2 → ℝ := fun t r ↦ if r = 0 then 2 / Real.cosh t ^ 2 else 0
  have hΦ : IsColumnOrthonormal Φ := isColumnOrthonormal_kgzTorusBasis hN
  have h01 : (0 : ZMod N) ≠ (1 : ZMod N) := zmod_zero_ne_one_of_two_le hN
  have hHp : kgzHp Φ V ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) (0, 0)
    simp [kgzHp_def, quadCrossOp_apply, Φ, V, kgzTorusBasis_def] at this
  have hHw : kgzHw Φ V ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) (0, 0)
    simp [kgzHw_def, quadCrossOp_apply, Φ, V, kgzTorusBasis_def] at this
  have hhad : IsKGZROMHadamardTrajectoryOn Φ V Dhat_q1 Dhat_q2 Dhat_φ
      qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what Set.univ := by
    intro t _; obtain ⟨hdq1, hdp1, hdphi, hdw⟩ := kgzSoliton_scalar_derivs t
    rw [kgzTorusBasis_quad_mulVec hN, kgzTorusBasis_quad_mulVec hN, kgzTorusBasis_quad_mulVec hN,
      kgzTorusBasis_quad_mulVec hN]
    refine ⟨hasDerivAt_pi.mpr fun r ↦ ?_, hasDerivAt_const t 0, hasDerivAt_pi.mpr fun r ↦ ?_,
      hasDerivAt_pi.mpr fun r ↦ ?_, hasDerivAt_pi.mpr fun r ↦ ?_,
      (hasDerivAt_const t fun r : Fin 2 ↦ if r = 0 then (-2 : ℝ) else 0).congr_deriv
        (by simp [Dhat_φ]), ?_⟩
    · fin_cases r; exacts [hdq1, hasDerivAt_const t 0]
    · fin_cases r
      · exact hdp1.congr_deriv (by simp [Dhat_q1, qhat₁, φhat_ion, what]; ring)
      · simpa [phat₁, Dhat_q1, qhat₁, φhat_ion, what] using hasDerivAt_const t (0 : ℝ)
    · simpa [phat₂, Dhat_q2, qhat₂, φhat_ion, what] using hasDerivAt_const t (0 : ℝ)
    · fin_cases r
      · exact hdphi
      · simpa [φhat_pot, φhat_ion, what] using hasDerivAt_const t (0 : ℝ)
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        kgzTorusBasis_quad_mulVec hN, kgzTorusBasis_quad_mulVec hN, hasDerivAt_pi]
      intro r; fin_cases r
      · exact hdw.congr_deriv (by simp [qhat₁, phat₁, qhat₂, phat₂])
      · simpa [what, qhat₁, phat₁, qhat₂, phat₂] using hasDerivAt_const t (0 : ℝ)
  have hrom := (isKGZROMHadamardTrajectoryOn_iff_kronecker Φ V Dhat_q1 Dhat_q2 Dhat_φ
    qhat₁ qhat₂ phat₁ phat₂ φhat_pot φhat_ion what Set.univ).mp hhad
  have hneq_q : qhat₁ 1 ≠ qhat₁ 0 := fun heq ↦ by
    have h0 := congrFun heq 0; simp only [qhat₁, ite_true, Real.cosh_zero, div_one] at h0
    linarith [div_lt_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      (Real.one_lt_cosh.mpr one_ne_zero)]
  have hdelta : kgzDeltaEnergy D Φ V Dhat_q1 Dhat_q2 Dhat_φ (qhat₁ 0) (qhat₂ 0) (φhat_pot 0) ≠
      0 := by
    rw [kgzDeltaEnergy_def]
    simp only [Dhat_q1, Dhat_q2, Dhat_φ, sub_zero, ← dotProduct_mulVec_intrusive]
    have hpot_0 : φhat_pot 0 = 0 := by ext r; fin_cases r <;> simp [φhat_pot]
    have hq1_0 : Φ *ᵥ qhat₁ 0 = fun p ↦ if p = (0, 0) then Real.sqrt 2 else 0 := by
      ext p; simp [Matrix.mulVec, dotProduct, Φ, kgzTorusBasis_def, qhat₁]
    simp only [show qhat₂ 0 = 0 from rfl, hpot_0, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
      add_zero, hq1_0]
    have hquad : (fun p : ZMod N × ZMod N ↦ if p = (0, 0) then Real.sqrt 2 else 0) ⬝ᵥ
        (D *ᵥ fun p ↦ if p = (0, 0) then Real.sqrt 2 else 0) =
        Real.sqrt 2 * ((D *ᵥ fun p ↦ if p = (0, 0) then Real.sqrt 2 else 0) (0, 0)) := by
      simp [dotProduct]
    have hDmv : (D *ᵥ fun p : ZMod N × ZMod N ↦ if p = (0, 0) then Real.sqrt 2 else 0) (0, 0) =
        -4 * Real.sqrt 2 := by
      rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.periodicLaplacian2D_mulVec]; simp [h01.symm]
    rw [hquad, hDmv]; nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨qhat₁, qhat₂, phat₁, phat₂, φhat_pot, φhat_ion, what,
    (Matrix.isSymm_periodicLaplacian2D N).neg, hΦ, hΦ, hΦ.kgzBlockBasis hΦ,
    Matrix.isSymm_zero, Matrix.isSymm_zero, Matrix.isSymm_zero, hHp, hHw, hrom, hneq_q, hdelta,
    fun t ↦ kgzPerturbedLiftedEnergy_conserved D hΦ hΦ Matrix.isSymm_zero Matrix.isSymm_zero
      Matrix.isSymm_zero convex_univ hrom (Set.mem_univ t) (Set.mem_univ 0)⟩

end

end Papers.arxiv_2507_00301
