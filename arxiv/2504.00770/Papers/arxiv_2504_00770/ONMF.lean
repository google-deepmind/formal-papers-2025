module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Daniela Lupu, Ion
   Necoara, "Coordinate projected gradient descent minimization and its application to
   orthogonal nonnegative matrix factorization", arXiv:2504.00770 (v1),
   https://arxiv.org/abs/2504.00770, DOI: https://doi.org/10.1109/CDC51059.2022.9992996.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00770.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Orthogonal Nonnegative Matrix Factorization (ONMF): Carrier, Gradients, and Hessians

Formalizes the carrier, objective, gradients, and block Hessian bounds of Section IV of
Chorobura, Lupu, and Necoara (`arXiv:2504.00770v1`):

1. **Canonical ONMF Carrier & Objective**: two-block Frobenius Hilbert space
   `ONMFBlockSpace m r n`, entrywise nonnegative matrix constraints `nonnegMatSet`, and the
   penalized ONMF objective `onmfObj m r n X lam`.
2. **Exact Fréchet Gradients, Hessians, and Block Regularity Bounds**: block gradients of `onmfF`
   and `onmfPsi`, block Lipschitz constants `L₁(V) = ‖V * Vᵀ‖_F` and `L₂(W) = ‖Wᵀ * W‖_F`,
   the quadratic Hessian bound `⟪Z, ∇²_{VV} ψ(W, V) Z⟫ ≤ 6 λ ‖Z‖_F^2 ‖V‖_F^2`, the true operator
   norm bound `(6 λ ‖V‖_F^2 + 2 λ) ‖Z‖_F`, and the source discrepancy witness at `(W, V) = (0, 0)`.
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00770

/-! ### Frobenius Matrix Block Carrier and ONMF Objective -/

section ONMFCarrier

/-- Real matrix space `ℝ^{a × b}` equipped exclusively with the Frobenius inner product and norm,
avoiding collisions with the entrywise sup-norm on `Matrix`. -/
@[ext]
structure FrobMat (a b : ℕ) where
  /-- Underlying real matrix entry array. -/
  val : Matrix (Fin a) (Fin b) ℝ

namespace FrobMat

instance instAddCommGroup (a b : ℕ) : AddCommGroup (FrobMat a b) where
  add A B := ⟨A.val + B.val⟩
  zero := ⟨0⟩
  neg A := ⟨-A.val⟩
  sub A B := ⟨A.val - B.val⟩
  nsmul n A := ⟨n • A.val⟩
  zsmul n A := ⟨n • A.val⟩
  add_assoc A B C := FrobMat.ext (add_assoc A.val B.val C.val)
  zero_add A := FrobMat.ext (zero_add A.val)
  add_zero A := FrobMat.ext (add_zero A.val)
  nsmul_zero A := FrobMat.ext (zero_nsmul A.val)
  nsmul_succ n A := FrobMat.ext (succ_nsmul A.val n)
  zsmul_zero' A := FrobMat.ext (zero_zsmul A.val)
  zsmul_succ' n A := FrobMat.ext (SubNegMonoid.zsmul_succ' n A.val)
  zsmul_neg' n A := FrobMat.ext (SubNegMonoid.zsmul_neg' n A.val)
  neg_add_cancel A := FrobMat.ext (neg_add_cancel A.val)
  add_comm A B := FrobMat.ext (add_comm A.val B.val)
  sub_eq_add_neg A B := FrobMat.ext (sub_eq_add_neg A.val B.val)

instance instModule (a b : ℕ) : Module ℝ (FrobMat a b) where
  smul c A := ⟨c • A.val⟩
  one_smul A := FrobMat.ext (one_smul ℝ A.val)
  mul_smul c₁ c₂ A := FrobMat.ext (mul_smul c₁ c₂ A.val)
  smul_zero c := FrobMat.ext (smul_zero c)
  smul_add c A B := FrobMat.ext (smul_add c A.val B.val)
  add_smul c₁ c₂ A := FrobMat.ext (add_smul c₁ c₂ A.val)
  zero_smul A := FrobMat.ext (zero_smul ℝ A.val)

@[simp, grind =] theorem val_zero (a b : ℕ) : (0 : FrobMat a b).val = 0 := by rfl
@[simp, grind =] theorem val_add {a b : ℕ} (A B : FrobMat a b) :
    (A + B).val = A.val + B.val := by rfl
@[simp, grind =] theorem val_sub {a b : ℕ} (A B : FrobMat a b) :
    (A - B).val = A.val - B.val := by rfl
@[simp, grind =] theorem val_neg {a b : ℕ} (A : FrobMat a b) : (-A).val = -A.val := by rfl
@[simp, grind =] theorem val_smul {a b : ℕ} (c : ℝ) (A : FrobMat a b) :
    (c • A).val = c • A.val := by rfl

/-- Linear isomorphism `FrobMat a b ≃ₗ[ℝ] Matrix (Fin a) (Fin b) ℝ`. -/
def linearEquiv (a b : ℕ) : FrobMat a b ≃ₗ[ℝ] Matrix (Fin a) (Fin b) ℝ where
  toFun := FrobMat.val
  invFun := FrobMat.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (a b : ℕ) : FiniteDimensional ℝ (FrobMat a b) :=
  Module.Finite.equiv (linearEquiv a b).symm

/-- Frobenius inner product core on `FrobMat a b`. -/
@[instance_reducible]
noncomputable def innerCore (a b : ℕ) : InnerProductSpace.Core ℝ (FrobMat a b) where
  inner A B := ⟪A.val, B.val⟫_ℝ
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial]
    exact real_inner_comm A.val B.val
  re_inner_nonneg A := real_inner_self_nonneg
  definite A h := by
    ext i j
    have h0 : A.val = 0 := inner_self_eq_zero.1 h
    exact congrFun (congrFun h0 i) j
  add_left A B C := inner_add_left A.val B.val C.val
  smul_left A B c := by
    change ⟪c • A.val, B.val⟫_ℝ = starRingEnd ℝ c * ⟪A.val, B.val⟫_ℝ
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
      starRingEnd_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

@[instance_reducible]
noncomputable instance instNormedAddCommGroup (a b : ℕ) : NormedAddCommGroup (FrobMat a b) :=
  (innerCore a b).toNormedAddCommGroup

@[instance_reducible]
noncomputable instance instInnerProductSpace (a b : ℕ) : InnerProductSpace ℝ (FrobMat a b) :=
  InnerProductSpace.ofCore (innerCore a b).toCore

@[instance_reducible]
noncomputable instance instNormedSpace (a b : ℕ) : NormedSpace ℝ (FrobMat a b) :=
  InnerProductSpace.toNormedSpace

instance instCompleteSpace (a b : ℕ) : CompleteSpace (FrobMat a b) :=
  FiniteDimensional.completeSpace ℝ (FrobMat a b)

theorem inner_eq_val {a b : ℕ} (A B : FrobMat a b) : ⟪A, B⟫_ℝ = ⟪A.val, B.val⟫_ℝ := by rfl

theorem norm_eq_val {a b : ℕ} (A : FrobMat a b) : ‖A‖ = ‖A.val‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_eq_val, real_inner_self_eq_norm_sq]

end FrobMat

/-- Two-block coordinate family `Fin 2 → Type` for ONMF (`0 ↦ FrobMat m r`, `1 ↦ FrobMat r n`). -/
@[expose, reducible]
def ONMFBlockFamily (m r n : ℕ) : Fin 2 → Type
  | ⟨0, _⟩ => FrobMat m r
  | ⟨1, _⟩ => FrobMat r n

/-- Two-block Frobenius Hilbert space `BlockVec (ONMFBlockFamily m r n)` for ONMF. -/
abbrev ONMFBlockSpace (m r n : ℕ) : Type :=
  BlockVec (ONMFBlockFamily m r n)

/-- Frobenius `NormedAddCommGroup` on each block of `ONMFBlockFamily m r n`. -/
@[instance_reducible]
noncomputable instance instNormedAddCommGroupONMFBlockFamily (m r n : ℕ) (i : Fin 2) :
    NormedAddCommGroup (ONMFBlockFamily m r n i) :=
  match i with
  | ⟨0, _⟩ => FrobMat.instNormedAddCommGroup m r
  | ⟨1, _⟩ => FrobMat.instNormedAddCommGroup r n

/-- Frobenius `InnerProductSpace ℝ` on each block of `ONMFBlockFamily m r n`. -/
@[instance_reducible]
noncomputable instance instInnerProductSpaceONMFBlockFamily (m r n : ℕ) (i : Fin 2) :
    InnerProductSpace ℝ (ONMFBlockFamily m r n i) :=
  match i with
  | ⟨0, _⟩ => FrobMat.instInnerProductSpace m r
  | ⟨1, _⟩ => FrobMat.instInnerProductSpace r n

/-- `CompleteSpace` on each block of `ONMFBlockFamily m r n`. -/
instance instCompleteSpaceONMFBlockFamily (m r n : ℕ) (i : Fin 2) :
    CompleteSpace (ONMFBlockFamily m r n i) :=
  match i with
  | ⟨0, _⟩ => FrobMat.instCompleteSpace m r
  | ⟨1, _⟩ => FrobMat.instCompleteSpace r n

/-- `FiniteDimensional ℝ` on each block of `ONMFBlockFamily m r n`. -/
instance instFiniteDimensionalONMFBlockFamily (m r n : ℕ) (i : Fin 2) :
    FiniteDimensional ℝ (ONMFBlockFamily m r n i) :=
  match i with
  | ⟨0, _⟩ => FrobMat.instFiniteDimensional m r
  | ⟨1, _⟩ => FrobMat.instFiniteDimensional r n

/-- First block `W ∈ ℝ^{m × r}` of `z : ONMFBlockSpace m r n`. -/
noncomputable def onmfW {m r n : ℕ} (z : ONMFBlockSpace m r n) : Matrix (Fin m) (Fin r) ℝ :=
  (z.ofLp 0).val

/-- Second block `V ∈ ℝ^{r × n}` of `z : ONMFBlockSpace m r n`. -/
noncomputable def onmfV {m r n : ℕ} (z : ONMFBlockSpace m r n) : Matrix (Fin r) (Fin n) ℝ :=
  (z.ofLp 1).val

/-- Pair constructor `(W, V) ↦ (W, V) ∈ ONMFBlockSpace m r n`. -/
noncomputable def onmfPair {m r n : ℕ} (W : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) : ONMFBlockSpace m r n :=
  WithLp.toLp 2 fun i : Fin 2 ↦ match i with
    | ⟨0, _⟩ => ⟨W⟩
    | ⟨1, _⟩ => ⟨V⟩

@[simp, grind =]
theorem onmfW_onmfPair {m r n : ℕ} (W : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    onmfW (onmfPair W V) = W := by rfl

@[simp, grind =]
theorem onmfV_onmfPair {m r n : ℕ} (W : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    onmfV (onmfPair W V) = V := by rfl

@[simp, grind =]
theorem onmfW_zero (m r n : ℕ) : onmfW (0 : ONMFBlockSpace m r n) = 0 := by rfl

@[simp, grind =]
theorem onmfV_zero (m r n : ℕ) : onmfV (0 : ONMFBlockSpace m r n) = 0 := by rfl

@[simp, grind =]
theorem onmfW_add {m r n : ℕ} (z₁ z₂ : ONMFBlockSpace m r n) :
    onmfW (z₁ + z₂) = onmfW z₁ + onmfW z₂ := by rfl

@[simp, grind =]
theorem onmfV_add {m r n : ℕ} (z₁ z₂ : ONMFBlockSpace m r n) :
    onmfV (z₁ + z₂) = onmfV z₁ + onmfV z₂ := by rfl

@[simp, grind =]
theorem onmfW_sub {m r n : ℕ} (z₁ z₂ : ONMFBlockSpace m r n) :
    onmfW (z₁ - z₂) = onmfW z₁ - onmfW z₂ := by rfl

@[simp, grind =]
theorem onmfV_sub {m r n : ℕ} (z₁ z₂ : ONMFBlockSpace m r n) :
    onmfV (z₁ - z₂) = onmfV z₁ - onmfV z₂ := by rfl

@[simp, grind =]
theorem onmfW_smul {m r n : ℕ} (c : ℝ) (z : ONMFBlockSpace m r n) :
    onmfW (c • z) = c • onmfW z := by rfl

@[simp, grind =]
theorem onmfV_smul {m r n : ℕ} (c : ℝ) (z : ONMFBlockSpace m r n) :
    onmfV (c • z) = c • onmfV z := by rfl

theorem onmfW_blockInject_zero {m r n : ℕ} (H : FrobMat m r) :
    onmfW (blockInject (ONMFBlockFamily m r n) 0 H) = H.val := by
  rw [onmfW, ← blockProj_apply (ONMFBlockFamily m r n) 0, blockProj_blockInject_same]

theorem onmfV_blockInject_zero {m r n : ℕ} (H : FrobMat m r) :
    onmfV (blockInject (ONMFBlockFamily m r n) 0 H) = 0 := by
  rw [onmfV, ← blockProj_apply (ONMFBlockFamily m r n) 1,
    blockProj_blockInject_of_ne (ONMFBlockFamily m r n) (j := 1) (i := 0) (by decide) H]
  rfl

theorem onmfW_blockInject_one {m r n : ℕ} (H : FrobMat r n) :
    onmfW (blockInject (ONMFBlockFamily m r n) 1 H) = 0 := by
  rw [onmfW, ← blockProj_apply (ONMFBlockFamily m r n) 0,
    blockProj_blockInject_of_ne (ONMFBlockFamily m r n) (j := 0) (i := 1) (by decide) H]
  rfl

theorem onmfV_blockInject_one {m r n : ℕ} (H : FrobMat r n) :
    onmfV (blockInject (ONMFBlockFamily m r n) 1 H) = H.val := by
  rw [onmfV, ← blockProj_apply (ONMFBlockFamily m r n) 1, blockProj_blockInject_same]

theorem onmfW_eq_val_blockProj {m r n : ℕ} (z : ONMFBlockSpace m r n) :
    onmfW z = (blockProj (ONMFBlockFamily m r n) 0 z).val := by
  rw [onmfW, blockProj_apply]

theorem onmfV_eq_val_blockProj {m r n : ℕ} (z : ONMFBlockSpace m r n) :
    onmfV z = (blockProj (ONMFBlockFamily m r n) 1 z).val := by
  rw [onmfV, blockProj_apply]

theorem norm_onmfW_le {m r n : ℕ} (z : ONMFBlockSpace m r n) : ‖onmfW z‖ ≤ ‖z‖ := by
  rw [← FrobMat.norm_eq_val]
  exact PiLp.norm_apply_le z 0

theorem norm_onmfV_le {m r n : ℕ} (z : ONMFBlockSpace m r n) : ‖onmfV z‖ ≤ ‖z‖ := by
  rw [← FrobMat.norm_eq_val]
  exact PiLp.norm_apply_le z 1

theorem onmfBlockSpace_ext {m r n : ℕ} {z₁ z₂ : ONMFBlockSpace m r n}
    (h0 : onmfW z₁ = onmfW z₂) (h1 : onmfV z₁ = onmfV z₂) : z₁ = z₂ := by
  ext i
  fin_cases i
  · exact FrobMat.ext h0
  · exact FrobMat.ext h1

theorem inner_onmfBlockSpace {m r n : ℕ} (z₁ z₂ : ONMFBlockSpace m r n) :
    ⟪z₁, z₂⟫_ℝ = ⟪onmfW z₁, onmfW z₂⟫_ℝ + ⟪onmfV z₁, onmfV z₂⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  rfl

theorem norm_sq_onmfBlockSpace {m r n : ℕ} (z : ONMFBlockSpace m r n) :
    ‖z‖ ^ 2 = ‖onmfW z‖ ^ 2 + ‖onmfV z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  dsimp only [ONMFBlockFamily] at *
  rw [FrobMat.norm_eq_val, FrobMat.norm_eq_val]
  rfl

theorem norm_onmfPair_zero_left {m r n : ℕ} (V : Matrix (Fin r) (Fin n) ℝ) :
    ‖onmfPair (0 : Matrix (Fin m) (Fin r) ℝ) V‖ = ‖V‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_onmfBlockSpace,
    onmfW_onmfPair, onmfV_onmfPair, norm_zero, sq, zero_mul, zero_add]

/-- Entrywise nonnegative matrix constraint set `ℝ^{a × b}_+`. -/
def nonnegMatSet (a b : ℕ) : Set (Matrix (Fin a) (Fin b) ℝ) :=
  {A | ∀ i j, 0 ≤ A i j}

theorem nonnegMatSet_def (a b : ℕ) :
    nonnegMatSet a b = {A : Matrix (Fin a) (Fin b) ℝ | ∀ i j, 0 ≤ A i j} := by rfl

@[simp, grind =]
theorem mem_nonnegMatSet_iff {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℝ} :
    A ∈ nonnegMatSet a b ↔ ∀ i j, 0 ≤ A i j := by rfl

theorem nonempty_nonnegMatSet (a b : ℕ) : (nonnegMatSet a b).Nonempty := by
  exact ⟨0, fun _ _ ↦ le_rfl⟩

theorem isClosed_nonnegMatSet (a b : ℕ) : IsClosed (nonnegMatSet a b) := by
  have heq : nonnegMatSet a b =
      ⋂ (i : Fin a) (j : Fin b), {A : Matrix (Fin a) (Fin b) ℝ | 0 ≤ A i j} := by
    ext A; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))

theorem convex_nonnegMatSet (a b : ℕ) : Convex ℝ (nonnegMatSet a b) := by
  intro A hA B hB u v hu hv _ i j
  exact add_nonneg (mul_nonneg hu (hA i j)) (mul_nonneg hv (hB i j))

/-- Blockwise nonnegative matrix constraint family `Q_0`, `Q_1` of entrywise nonnegative
matrices in `FrobMat m r` and `FrobMat r n`. -/
def onmfConstraintSet (m r n : ℕ) : ∀ i : Fin 2, Set (ONMFBlockFamily m r n i)
  | ⟨0, _⟩ => {A : FrobMat m r | A.val ∈ nonnegMatSet m r}
  | ⟨1, _⟩ => {A : FrobMat r n | A.val ∈ nonnegMatSet r n}

theorem mem_onmfConstraintSet_zero_iff {m r n : ℕ} (A : FrobMat m r) :
    A ∈ onmfConstraintSet m r n 0 ↔ A.val ∈ nonnegMatSet m r := by rfl

theorem mem_onmfConstraintSet_one_iff {m r n : ℕ} (A : FrobMat r n) :
    A ∈ onmfConstraintSet m r n 1 ↔ A.val ∈ nonnegMatSet r n := by rfl

theorem nonempty_onmfConstraintSet (m r n : ℕ) (i : Fin 2) :
    (onmfConstraintSet m r n i).Nonempty := by
  fin_cases i
  · exact ⟨⟨0⟩, fun _ _ ↦ le_rfl⟩
  · exact ⟨⟨0⟩, fun _ _ ↦ le_rfl⟩

theorem isClosed_onmfConstraintSet (m r n : ℕ) (i : Fin 2) :
    IsClosed (onmfConstraintSet m r n i) := by
  fin_cases i
  · have hcont : Continuous (fun A : FrobMat m r ↦ A.val) :=
      (FrobMat.linearEquiv m r).toContinuousLinearEquiv.continuous
    exact (isClosed_nonnegMatSet m r).preimage hcont
  · have hcont : Continuous (fun A : FrobMat r n ↦ A.val) :=
      (FrobMat.linearEquiv r n).toContinuousLinearEquiv.continuous
    exact (isClosed_nonnegMatSet r n).preimage hcont

theorem convex_onmfConstraintSet (m r n : ℕ) (i : Fin 2) :
    Convex ℝ (onmfConstraintSet m r n i) := by
  fin_cases i
  · intro (A : FrobMat m r) (hA : A.val ∈ nonnegMatSet m r)
      (B : FrobMat m r) (hB : B.val ∈ nonnegMatSet m r) u v hu hv huv
    change (u • A + v • B).val ∈ nonnegMatSet m r
    rw [FrobMat.val_add, FrobMat.val_smul, FrobMat.val_smul]
    exact convex_nonnegMatSet m r hA hB hu hv huv
  · intro (A : FrobMat r n) (hA : A.val ∈ nonnegMatSet r n)
      (B : FrobMat r n) (hB : B.val ∈ nonnegMatSet r n) u v hu hv huv
    change (u • A + v • B).val ∈ nonnegMatSet r n
    rw [FrobMat.val_add, FrobMat.val_smul, FrobMat.val_smul]
    exact convex_nonnegMatSet r n hA hB hu hv huv

theorem mem_productSet_onmfConstraintSet_iff {m r n : ℕ} (z : ONMFBlockSpace m r n) :
    z ∈ Optimization.productSet (onmfConstraintSet m r n) ↔
      onmfW z ∈ nonnegMatSet m r ∧ onmfV z ∈ nonnegMatSet r n := by
  rw [Optimization.mem_productSet_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩

/-- Smooth data-fidelity term `f(W, V) = (1 / 2) ‖X - W V‖_F^2` of Eq. (17)
(`RCD_matrix_fact_cdc22_vers2.tex:410-416`). -/
noncomputable def onmfF (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ)
    (z : ONMFBlockSpace m r n) : ℝ :=
  (1 / 2) * ‖X - onmfW z * onmfV z‖ ^ 2

theorem onmfF_def (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) (z : ONMFBlockSpace m r n) :
    onmfF m r n X z = (1 / 2) * ‖X - onmfW z * onmfV z‖ ^ 2 := by rfl

/-- Smooth orthogonality-penalty term `ψ(W, V) = (λ / 2) ‖I - V Vᵀ‖_F^2` of Eq. (17)
(`RCD_matrix_fact_cdc22_vers2.tex:410-416`). -/
noncomputable def onmfPsi (m r n : ℕ) (lam : ℝ) (z : ONMFBlockSpace m r n) : ℝ :=
  (lam / 2) * ‖(1 : Matrix (Fin r) (Fin r) ℝ) - onmfV z * (onmfV z)ᵀ‖ ^ 2

theorem onmfPsi_def (m r n : ℕ) (lam : ℝ) (z : ONMFBlockSpace m r n) :
    onmfPsi m r n lam z =
      (lam / 2) * ‖(1 : Matrix (Fin r) (Fin r) ℝ) - onmfV z * (onmfV z)ᵀ‖ ^ 2 := by rfl

/-- Composite extended-real objective `F(W, V) = f(W, V) + ψ(W, V) + φ(W, V)` of Eq. (17)
(`RCD_matrix_fact_cdc22_vers2.tex:410-433`). -/
noncomputable def onmfObj (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    ONMFBlockSpace m r n → EReal :=
  compositeObj (onmfF m r n X) (onmfPsi m r n lam) (onmfConstraintSet m r n)

theorem onmfObj_def (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    onmfObj m r n X lam =
      compositeObj (onmfF m r n X) (onmfPsi m r n lam) (onmfConstraintSet m r n) := by rfl

end ONMFCarrier

/-! ### Frobenius Inner Product Identities, Gradients, and Hessians -/

section GradientsAndHessians

private lemma inner_frobenius_mul_left {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ)
    (C : Matrix (Fin a) (Fin c) ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪A, C * Bᵀ⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_frobenius_mul_right {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ)
    (C : Matrix (Fin a) (Fin c) ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inner_frobenius_transpose {a b : ℕ}
    (A B : Matrix (Fin a) (Fin b) ℝ) :
    ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma inner_frobenius_smul_right {a b : ℕ} (c : ℝ)
    (A B : Matrix (Fin a) (Fin b) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma frobenius_norm_smul {a b : ℕ} (c : ℝ) (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖c • A‖ = |c| * ‖A‖ := by
  rw [← FrobMat.norm_eq_val (⟨c • A⟩ : FrobMat a b), ← FrobMat.norm_eq_val (⟨A⟩ : FrobMat a b)]
  exact norm_smul c (⟨A⟩ : FrobMat a b)

private lemma norm_sub_sq_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R Δ : H) :
    ‖R - Δ‖ ^ 2 - ‖R‖ ^ 2 = -2 * ⟪R, Δ⟫_ℝ + ‖Δ‖ ^ 2 := by
  rw [sub_eq_add_neg (a := R), norm_add_sq_real, inner_neg_right, norm_neg]
  ring

private lemma frobenius_norm_mul_le {a b c : ℕ}
    {A : Matrix (Fin a) (Fin b) ℝ} {B : Matrix (Fin b) (Fin c) ℝ}
    {c₁ c₂ : ℝ} (hA : ‖A‖ ≤ c₁) (hB : ‖B‖ ≤ c₂) :
    ‖A * B‖ ≤ c₁ * c₂ :=
  (Matrix.frobenius_norm_mul A B).trans
    (mul_le_mul hA hB (norm_nonneg B) ((norm_nonneg A).trans hA))

theorem norm_cubic_hess_terms_le {r n : ℕ}
    (V Z : Matrix (Fin r) (Fin n) ℝ) :
    ‖Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z‖ ≤ 3 * ‖V‖ ^ 2 * ‖Z‖ := by
  have hVt : ‖Vᵀ‖ ≤ ‖V‖ := (Matrix.frobenius_norm_transpose V).le
  have hZt : ‖Zᵀ‖ ≤ ‖Z‖ := (Matrix.frobenius_norm_transpose Z).le
  have ht1 : ‖Z * Vᵀ * V‖ ≤ ‖V‖ ^ 2 * ‖Z‖ := by
    calc ‖Z * Vᵀ * V‖ ≤ (‖Z‖ * ‖V‖) * ‖V‖ :=
          frobenius_norm_mul_le (frobenius_norm_mul_le le_rfl hVt) le_rfl
      _ = ‖V‖ ^ 2 * ‖Z‖ := by ring
  have ht2 : ‖V * Zᵀ * V‖ ≤ ‖V‖ ^ 2 * ‖Z‖ := by
    calc ‖V * Zᵀ * V‖ ≤ (‖V‖ * ‖Z‖) * ‖V‖ :=
          frobenius_norm_mul_le (frobenius_norm_mul_le le_rfl hZt) le_rfl
      _ = ‖V‖ ^ 2 * ‖Z‖ := by ring
  have ht3 : ‖V * Vᵀ * Z‖ ≤ ‖V‖ ^ 2 * ‖Z‖ := by
    calc ‖V * Vᵀ * Z‖ ≤ (‖V‖ * ‖V‖) * ‖Z‖ :=
          frobenius_norm_mul_le (frobenius_norm_mul_le le_rfl hVt) le_rfl
      _ = ‖V‖ ^ 2 * ‖Z‖ := by ring
  calc ‖Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z‖
      ≤ ‖Z * Vᵀ * V + V * Zᵀ * V‖ + ‖V * Vᵀ * Z‖ := norm_add_le _ _
    _ ≤ ‖Z * Vᵀ * V‖ + ‖V * Zᵀ * V‖ + ‖V * Vᵀ * Z‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 3 * ‖V‖ ^ 2 * ‖Z‖ := by linarith

private lemma onmfHessMatrix_add {r n : ℕ} (lam : ℝ) (V Z₁ Z₂ : Matrix (Fin r) (Fin n) ℝ) :
    (2 * lam) • ((Z₁ + Z₂) * Vᵀ * V + V * (Z₁ + Z₂)ᵀ * V + V * Vᵀ * (Z₁ + Z₂) - (Z₁ + Z₂)) =
      (2 * lam) • (Z₁ * Vᵀ * V + V * Z₁ᵀ * V + V * Vᵀ * Z₁ - Z₁) +
        (2 * lam) • (Z₂ * Vᵀ * V + V * Z₂ᵀ * V + V * Vᵀ * Z₂ - Z₂) := by
  rw [← smul_add]
  congr 1
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add]
  abel

private lemma onmfHessMatrix_smul {r n : ℕ} (lam c : ℝ) (V Z : Matrix (Fin r) (Fin n) ℝ) :
    (2 * lam) • ((c • Z) * Vᵀ * V + V * (c • Z)ᵀ * V + V * Vᵀ * (c • Z) - (c • Z)) =
      c • ((2 * lam) • (Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z - Z)) := by
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_add, ← smul_sub,
    smul_smul, smul_smul, mul_comm (2 * lam) c]

private lemma norm_onmfHessMatrix_le {r n : ℕ} (lam : ℝ) (V Z : Matrix (Fin r) (Fin n) ℝ) :
    ‖(2 * lam) • (Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z - Z)‖ ≤
      (|2 * lam| * (3 * ‖V‖ ^ 2 + 1)) * ‖Z‖ := by
  rw [frobenius_norm_smul]
  have hcubic := norm_cubic_hess_terms_le V Z
  have hsub := norm_sub_le (Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z) Z
  set a := ‖Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z - Z‖
  set b := ‖Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z‖
  set nv := ‖V‖
  set nz := ‖Z‖
  have hsum : a ≤ (3 * nv ^ 2 + 1) * nz := by linarith
  calc |2 * lam| * a ≤ |2 * lam| * ((3 * nv ^ 2 + 1) * nz) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = (|2 * lam| * (3 * nv ^ 2 + 1)) * nz := by ring

private lemma onmfCubicRemainder_eq {r n : ℕ} (V Z : Matrix (Fin r) (Fin n) ℝ) :
    (V + Z) * (V + Z)ᵀ * (V + Z) - (V + Z) - (V * Vᵀ * V - V) -
      (Z * Vᵀ * V + V * Zᵀ * V + V * Vᵀ * Z - Z) =
      Z * Zᵀ * V + Z * Vᵀ * Z + V * Zᵀ * Z + Z * Zᵀ * Z := by
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel_nf

private lemma isLittleO_of_norm_le_const_mul_sq {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {g : E → F} (C : ℝ) (hC : 0 < C)
    (hg : ∀ h : E, ‖h‖ ≤ 1 → ‖g h‖ ≤ C * ‖h‖ ^ 2) :
    g =o[𝓝 (0 : E)] (fun h : E ↦ h) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min zero_lt_one (div_pos hc hC))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hhc : ‖h‖ ≤ c / C := (hh.trans_le (min_le_right _ _)).le
  calc ‖g h‖ ≤ C * ‖h‖ ^ 2 := hg h hh1
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ (C * (c / C)) * ‖h‖ := by gcongr
    _ = c * ‖h‖ := by rw [mul_div_cancel₀ c hC.ne']

/-- Fréchet gradient of `onmfF m r n X` at `z = (W, V)`. -/
theorem hasGradientAt_onmfF {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (z : ONMFBlockSpace m r n) :
    HasGradientAt (onmfF m r n X)
      (onmfPair (onmfW z * onmfV z * (onmfV z)ᵀ - X * (onmfV z)ᵀ)
        ((onmfW z)ᵀ * onmfW z * onmfV z - (onmfW z)ᵀ * X)) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  set W := onmfW z
  set V := onmfV z
  set R : Matrix (Fin m) (Fin n) ℝ := X - W * V
  let C : ℝ := ‖R‖ + (‖V‖ + ‖W‖ + 1) ^ 2 + 1
  refine isLittleO_of_norm_le_const_mul_sq C (by positivity) fun h hh1 ↦ ?_
  set d₀ := onmfW h
  set d₁ := onmfV h
  have hd₀ : ‖d₀‖ ≤ ‖h‖ := norm_onmfW_le h
  have hd₁ : ‖d₁‖ ≤ ‖h‖ := norm_onmfV_le h
  set Δ : Matrix (Fin m) (Fin n) ℝ := d₀ * V + W * d₁ + d₀ * d₁
  have hmat : X - onmfW (z + h) * onmfV (z + h) = R - Δ := by
    rw [onmfW_add, onmfV_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    dsimp [R, Δ, W, V, d₀, d₁]; abel
  have ht1 : ⟪R, d₀ * V⟫_ℝ = ⟪d₀, R * Vᵀ⟫_ℝ := by
    rw [real_inner_comm, inner_frobenius_mul_left]
  have ht2 : ⟪R, W * d₁⟫_ℝ = ⟪d₁, Wᵀ * R⟫_ℝ := by
    rw [real_inner_comm, inner_frobenius_mul_right]
  have hlin : -⟪R, d₀ * V + W * d₁⟫_ℝ =
      ⟪onmfPair (W * V * Vᵀ - X * Vᵀ) (Wᵀ * W * V - Wᵀ * X), h⟫_ℝ := by
    rw [inner_add_right, ht1, ht2, inner_onmfBlockSpace, onmfW_onmfPair, onmfV_onmfPair]
    change -(⟪d₀, R * Vᵀ⟫_ℝ + ⟪d₁, Wᵀ * R⟫_ℝ) =
      ⟪W * V * Vᵀ - X * Vᵀ, d₀⟫_ℝ + ⟪Wᵀ * W * V - Wᵀ * X, d₁⟫_ℝ
    rw [real_inner_comm d₀ (W * V * Vᵀ - X * Vᵀ), real_inner_comm d₁ (Wᵀ * W * V - Wᵀ * X)]
    have h1 : -(R * Vᵀ) = W * V * Vᵀ - X * Vᵀ := by dsimp [R]; rw [Matrix.sub_mul, neg_sub]
    have h2 : -(Wᵀ * R) = Wᵀ * W * V - Wᵀ * X := by
      dsimp [R]; rw [Matrix.mul_sub, ← Matrix.mul_assoc, neg_sub]
    rw [neg_add, ← inner_neg_right, ← inner_neg_right, h1, h2]
  have hres : onmfF m r n X (z + h) - onmfF m r n X z -
      ⟪onmfPair (W * V * Vᵀ - X * Vᵀ) (Wᵀ * W * V - Wᵀ * X), h⟫_ℝ =
      -⟪R, d₀ * d₁⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2 := by
    have hsub_sq : ‖X - onmfW (z + h) * onmfV (z + h)‖ ^ 2 - ‖R‖ ^ 2 =
        -2 * ⟪R, Δ⟫_ℝ + ‖Δ‖ ^ 2 := by
      rw [hmat, norm_sub_sq_expand]
    have hsplit : ⟪R, Δ⟫_ℝ = ⟪R, d₀ * V + W * d₁⟫_ℝ + ⟪R, d₀ * d₁⟫_ℝ := inner_add_right _ _ _
    rw [onmfF_def, onmfF_def, ← mul_sub]
    change (1 / 2) * (‖X - onmfW (z + h) * onmfV (z + h)‖ ^ 2 - ‖R‖ ^ 2) -
      ⟪onmfPair (W * V * Vᵀ - X * Vᵀ) (Wᵀ * W * V - Wᵀ * X), h⟫_ℝ = _
    linarith
  have hd₀d₁ : ‖d₀ * d₁‖ ≤ ‖h‖ ^ 2 := by
    calc ‖d₀ * d₁‖ ≤ ‖h‖ * ‖h‖ := frobenius_norm_mul_le hd₀ hd₁
      _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
  have hΔ : ‖Δ‖ ≤ (‖V‖ + ‖W‖ + 1) * ‖h‖ := by
    have h1 : ‖d₀ * V‖ ≤ ‖V‖ * ‖h‖ := by
      calc ‖d₀ * V‖ ≤ ‖h‖ * ‖V‖ := frobenius_norm_mul_le hd₀ le_rfl
        _ = ‖V‖ * ‖h‖ := mul_comm _ _
    have h2 : ‖W * d₁‖ ≤ ‖W‖ * ‖h‖ := frobenius_norm_mul_le le_rfl hd₁
    have h3 : ‖d₀ * d₁‖ ≤ 1 * ‖h‖ :=
      hd₀d₁.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hh1 (norm_nonneg h))
    calc ‖Δ‖ ≤ ‖d₀ * V + W * d₁‖ + ‖d₀ * d₁‖ := norm_add_le _ _
      _ ≤ ‖d₀ * V‖ + ‖W * d₁‖ + ‖d₀ * d₁‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖V‖ + ‖W‖ + 1) * ‖h‖ := by linarith
  have hquad : ‖-⟪R, d₀ * d₁⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2‖ ≤ C * ‖h‖ ^ 2 := by
    have h1 : ‖-⟪R, d₀ * d₁⟫_ℝ‖ ≤ ‖R‖ * ‖h‖ ^ 2 := by
      rw [norm_neg, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm R (d₀ * d₁)).trans
        (mul_le_mul_of_nonneg_left hd₀d₁ (norm_nonneg R))
    have h2 : ‖(1 / 2) * ‖Δ‖ ^ 2‖ ≤ (‖V‖ + ‖W‖ + 1) ^ 2 * ‖h‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖Δ‖ ^ 2 ≤ ((‖V‖ + ‖W‖ + 1) * ‖h‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg ((‖V‖ + ‖W‖ + 1) * ‖h‖)]
    have h3 : ‖-⟪R, d₀ * d₁⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2‖ ≤
        (‖R‖ + (‖V‖ + ‖W‖ + 1) ^ 2) * ‖h‖ ^ 2 := by
      calc ‖-⟪R, d₀ * d₁⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2‖
          ≤ ‖-⟪R, d₀ * d₁⟫_ℝ‖ + ‖(1 / 2) * ‖Δ‖ ^ 2‖ := norm_add_le _ _
        _ ≤ (‖R‖ + (‖V‖ + ‖W‖ + 1) ^ 2) * ‖h‖ ^ 2 := by nlinarith
    calc ‖-⟪R, d₀ * d₁⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2‖
        ≤ (‖R‖ + (‖V‖ + ‖W‖ + 1) ^ 2) * ‖h‖ ^ 2 := h3
      _ ≤ C * ‖h‖ ^ 2 := by dsimp [C]; nlinarith [sq_nonneg ‖h‖]
  rw [hres]
  exact hquad

theorem differentiable_onmfF {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Differentiable ℝ (onmfF m r n X) :=
  fun z ↦ (hasGradientAt_onmfF X z).differentiableAt

theorem gradient_onmfF {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (z : ONMFBlockSpace m r n) :
    gradient (onmfF m r n X) z =
      onmfPair (onmfW z * onmfV z * (onmfV z)ᵀ - X * (onmfV z)ᵀ)
        ((onmfW z)ᵀ * onmfW z * onmfV z - (onmfW z)ᵀ * X) :=
  (hasGradientAt_onmfF X z).gradient

theorem onmfW_gradient_onmfF {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (z : ONMFBlockSpace m r n) :
    onmfW (gradient (onmfF m r n X) z) =
      onmfW z * onmfV z * (onmfV z)ᵀ - X * (onmfV z)ᵀ := by
  rw [gradient_onmfF, onmfW_onmfPair]

theorem onmfV_gradient_onmfF {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (z : ONMFBlockSpace m r n) :
    onmfV (gradient (onmfF m r n X) z) =
      (onmfW z)ᵀ * onmfW z * onmfV z - (onmfW z)ᵀ * X := by
  rw [gradient_onmfF, onmfV_onmfPair]

/-- Fréchet gradient of `onmfPsi m r n lam` at `z = (W, V)`. -/
theorem hasGradientAt_onmfPsi {m r n : ℕ} (lam : ℝ) (z : ONMFBlockSpace m r n) :
    HasGradientAt (onmfPsi m r n lam)
      (onmfPair 0 ((2 * lam) • (onmfV z * (onmfV z)ᵀ * onmfV z - onmfV z))) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  set V := onmfV z
  set S : Matrix (Fin r) (Fin r) ℝ := 1 - V * Vᵀ
  let C : ℝ := |lam| * (‖S‖ + (2 * ‖V‖ + 1) ^ 2) + 1
  refine isLittleO_of_norm_le_const_mul_sq C (by positivity) fun h hh1 ↦ ?_
  set d₁ := onmfV h
  have hd₁ : ‖d₁‖ ≤ ‖h‖ := norm_onmfV_le h
  have hd₁t : ‖d₁ᵀ‖ ≤ ‖h‖ := (Matrix.frobenius_norm_transpose d₁).le.trans hd₁
  set Δ : Matrix (Fin r) (Fin r) ℝ := d₁ * Vᵀ + V * d₁ᵀ + d₁ * d₁ᵀ
  have hmat : (1 : Matrix (Fin r) (Fin r) ℝ) - onmfV (z + h) * (onmfV (z + h))ᵀ = S - Δ := by
    rw [onmfV_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    dsimp [S, Δ, V, d₁]; abel
  have hS_symm : Sᵀ = S := by
    dsimp [S]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have ht1 : ⟪S, d₁ * Vᵀ⟫_ℝ = ⟪d₁, S * V⟫_ℝ := by
    rw [real_inner_comm, inner_frobenius_mul_left, Matrix.transpose_transpose]
  have ht2 : ⟪S, V * d₁ᵀ⟫_ℝ = ⟪d₁, S * V⟫_ℝ := by
    rw [real_inner_comm, inner_frobenius_mul_right, ← inner_frobenius_transpose (d₁ᵀ) (Vᵀ * S),
      Matrix.transpose_transpose d₁, Matrix.transpose_mul Vᵀ S,
      Matrix.transpose_transpose V, hS_symm]
  have hlin : -lam * ⟪S, d₁ * Vᵀ + V * d₁ᵀ⟫_ℝ =
      ⟪onmfPair (0 : Matrix (Fin m) (Fin r) ℝ) ((2 * lam) • (V * Vᵀ * V - V)), h⟫_ℝ := by
    rw [inner_add_right, ht1, ht2, inner_onmfBlockSpace, onmfW_onmfPair, onmfV_onmfPair,
      inner_zero_left, zero_add]
    change -lam * (⟪d₁, S * V⟫_ℝ + ⟪d₁, S * V⟫_ℝ) =
      ⟪(2 * lam) • (V * Vᵀ * V - V), d₁⟫_ℝ
    rw [real_inner_comm d₁ ((2 * lam) • (V * Vᵀ * V - V)), inner_frobenius_smul_right]
    have hSV : -(S * V) = V * Vᵀ * V - V := by
      dsimp [S]; rw [Matrix.sub_mul, Matrix.one_mul, neg_sub]
    rw [← hSV, inner_neg_right]; ring
  have hres : onmfPsi m r n lam (z + h) - onmfPsi m r n lam z -
      ⟪onmfPair (0 : Matrix (Fin m) (Fin r) ℝ) ((2 * lam) • (V * Vᵀ * V - V)), h⟫_ℝ =
      lam * (-⟪S, d₁ * d₁ᵀ⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2) := by
    have hsub_sq : ‖(1 : Matrix (Fin r) (Fin r) ℝ) - onmfV (z + h) * (onmfV (z + h))ᵀ‖ ^ 2 -
        ‖S‖ ^ 2 = -2 * ⟪S, Δ⟫_ℝ + ‖Δ‖ ^ 2 := by
      rw [hmat, norm_sub_sq_expand]
    have hsplit : ⟪S, Δ⟫_ℝ = ⟪S, d₁ * Vᵀ + V * d₁ᵀ⟫_ℝ + ⟪S, d₁ * d₁ᵀ⟫_ℝ := inner_add_right _ _ _
    rw [onmfPsi_def, onmfPsi_def, ← mul_sub]
    change (lam / 2) *
        (‖(1 : Matrix (Fin r) (Fin r) ℝ) - onmfV (z + h) * (onmfV (z + h))ᵀ‖ ^ 2 - ‖S‖ ^ 2) -
      ⟪onmfPair (0 : Matrix (Fin m) (Fin r) ℝ) ((2 * lam) • (V * Vᵀ * V - V)), h⟫_ℝ = _
    calc (lam / 2) *
          (‖(1 : Matrix (Fin r) (Fin r) ℝ) - onmfV (z + h) * (onmfV (z + h))ᵀ‖ ^ 2 - ‖S‖ ^ 2) -
        ⟪onmfPair (0 : Matrix (Fin m) (Fin r) ℝ) ((2 * lam) • (V * Vᵀ * V - V)), h⟫_ℝ
        = -lam * ⟪S, d₁ * Vᵀ + V * d₁ᵀ⟫_ℝ -
            ⟪onmfPair (0 : Matrix (Fin m) (Fin r) ℝ) ((2 * lam) • (V * Vᵀ * V - V)), h⟫_ℝ +
            lam * (-⟪S, d₁ * d₁ᵀ⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2) := by
          rw [hsub_sq, hsplit]; ring
      _ = lam * (-⟪S, d₁ * d₁ᵀ⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2) := by
          rw [hlin, sub_self, zero_add]
  have hd₁d₁ : ‖d₁ * d₁ᵀ‖ ≤ ‖h‖ ^ 2 := by
    calc ‖d₁ * d₁ᵀ‖ ≤ ‖h‖ * ‖h‖ := frobenius_norm_mul_le hd₁ hd₁t
      _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
  have hΔ : ‖Δ‖ ≤ (2 * ‖V‖ + 1) * ‖h‖ := by
    have hVt : ‖Vᵀ‖ ≤ ‖V‖ := (Matrix.frobenius_norm_transpose V).le
    have h1 : ‖d₁ * Vᵀ‖ ≤ ‖V‖ * ‖h‖ := by
      calc ‖d₁ * Vᵀ‖ ≤ ‖h‖ * ‖V‖ := frobenius_norm_mul_le hd₁ hVt
        _ = ‖V‖ * ‖h‖ := mul_comm _ _
    have h2 : ‖V * d₁ᵀ‖ ≤ ‖V‖ * ‖h‖ := frobenius_norm_mul_le le_rfl hd₁t
    have h3 : ‖d₁ * d₁ᵀ‖ ≤ 1 * ‖h‖ :=
      hd₁d₁.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hh1 (norm_nonneg h))
    calc ‖Δ‖ ≤ ‖d₁ * Vᵀ + V * d₁ᵀ‖ + ‖d₁ * d₁ᵀ‖ := norm_add_le _ _
      _ ≤ ‖d₁ * Vᵀ‖ + ‖V * d₁ᵀ‖ + ‖d₁ * d₁ᵀ‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (2 * ‖V‖ + 1) * ‖h‖ := by linarith
  have hquad : ‖lam * (-⟪S, d₁ * d₁ᵀ⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2)‖ ≤ C * ‖h‖ ^ 2 := by
    rw [norm_mul, Real.norm_eq_abs]
    have h1 : ‖-⟪S, d₁ * d₁ᵀ⟫_ℝ‖ ≤ ‖S‖ * ‖h‖ ^ 2 := by
      rw [norm_neg, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm S (d₁ * d₁ᵀ)).trans
        (mul_le_mul_of_nonneg_left hd₁d₁ (norm_nonneg S))
    have h2 : ‖(1 / 2) * ‖Δ‖ ^ 2‖ ≤ (2 * ‖V‖ + 1) ^ 2 * ‖h‖ ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖Δ‖ ^ 2 ≤ ((2 * ‖V‖ + 1) * ‖h‖) ^ 2 := by gcongr
      nlinarith [sq_nonneg ((2 * ‖V‖ + 1) * ‖h‖)]
    have h3 : ‖-⟪S, d₁ * d₁ᵀ⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2‖ ≤
        (‖S‖ + (2 * ‖V‖ + 1) ^ 2) * ‖h‖ ^ 2 := by
      calc ‖-⟪S, d₁ * d₁ᵀ⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2‖
          ≤ ‖-⟪S, d₁ * d₁ᵀ⟫_ℝ‖ + ‖(1 / 2) * ‖Δ‖ ^ 2‖ := norm_add_le _ _
        _ ≤ (‖S‖ + (2 * ‖V‖ + 1) ^ 2) * ‖h‖ ^ 2 := by nlinarith
    calc |lam| * ‖-⟪S, d₁ * d₁ᵀ⟫_ℝ + (1 / 2) * ‖Δ‖ ^ 2‖
        ≤ |lam| * ((‖S‖ + (2 * ‖V‖ + 1) ^ 2) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg lam)
      _ ≤ C * ‖h‖ ^ 2 := by dsimp [C]; nlinarith [sq_nonneg ‖h‖]
  rw [hres]
  exact hquad

theorem differentiable_onmfPsi {m r n : ℕ} (lam : ℝ) :
    Differentiable ℝ (onmfPsi m r n lam) :=
  fun z ↦ (hasGradientAt_onmfPsi lam z).differentiableAt

theorem gradient_onmfPsi {m r n : ℕ} (lam : ℝ) (z : ONMFBlockSpace m r n) :
    gradient (onmfPsi m r n lam) z =
      onmfPair 0 ((2 * lam) • (onmfV z * (onmfV z)ᵀ * onmfV z - onmfV z)) :=
  (hasGradientAt_onmfPsi lam z).gradient

theorem onmfW_gradient_onmfPsi {m r n : ℕ} (lam : ℝ) (z : ONMFBlockSpace m r n) :
    onmfW (gradient (onmfPsi m r n lam) z) = 0 := by
  rw [gradient_onmfPsi, onmfW_onmfPair]

theorem onmfV_gradient_onmfPsi {m r n : ℕ} (lam : ℝ) (z : ONMFBlockSpace m r n) :
    onmfV (gradient (onmfPsi m r n lam) z) =
      (2 * lam) • (onmfV z * (onmfV z)ᵀ * onmfV z - onmfV z) := by
  rw [gradient_onmfPsi, onmfV_onmfPair]

theorem contDiff_onmfEntrySnd (m r n : ℕ) (j : Fin r) (k : Fin n) :
    ContDiff ℝ 2 (fun z : ONMFBlockSpace m r n ↦ onmfV z j k) := by
  let L : ONMFBlockSpace m r n →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ onmfV z j k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by simp [onmfV_smul] }
      1
      (fun z ↦ by
        rw [one_mul]
        exact (Matrix.norm_apply_le_frobenius_norm (onmfV z) j k).trans (norm_onmfV_le z))
  exact L.contDiff

theorem frobenius_norm_sq_eq_sum {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin a, ∑ j : Fin b, (A i j) ^ 2 := by
  rw [← FrobMat.norm_eq_val (⟨A⟩ : FrobMat a b), ← real_inner_self_eq_norm_sq,
    FrobMat.inner_eq_val, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `onmfPsi m r n lam` is smooth (`C^2`) everywhere on `ONMFBlockSpace m r n`. -/
theorem contDiff_onmfPsi (m r n : ℕ) (lam : ℝ) : ContDiff ℝ 2 (onmfPsi m r n lam) := by
  have hnorm_sq : onmfPsi m r n lam = fun z ↦ (lam / 2) * ∑ i : Fin r, ∑ j : Fin r,
      ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin n, onmfV z i k * onmfV z j k) ^ 2 := by
    ext z
    rw [onmfPsi_def, frobenius_norm_sq_eq_sum]
    refine congrArg ((lam / 2) * ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  rw [hnorm_sq]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  exact (contDiff_const.sub (ContDiff.sum fun k _ ↦
    (contDiff_onmfEntrySnd m r n i k).mul (contDiff_onmfEntrySnd m r n j k))).pow 2

/-- Continuous linear Hessian operator `∇^2 ψ(W, V) : ONMFBlockSpace →L[ℝ] ONMFBlockSpace`. -/
noncomputable def onmfHessPsiCLM {m r n : ℕ} (lam : ℝ) (z : ONMFBlockSpace m r n) :
    ONMFBlockSpace m r n →L[ℝ] ONMFBlockSpace m r n :=
  LinearMap.mkContinuous
    { toFun := fun h ↦
        onmfPair (0 : Matrix (Fin m) (Fin r) ℝ)
          ((2 * lam) • (onmfV h * (onmfV z)ᵀ * onmfV z +
            onmfV z * (onmfV h)ᵀ * onmfV z + onmfV z * (onmfV z)ᵀ * onmfV h - onmfV h))
      map_add' := fun h₁ h₂ ↦ by
        apply onmfBlockSpace_ext
        · simp
        · simp only [onmfV_add, onmfV_onmfPair]
          exact onmfHessMatrix_add lam (onmfV z) (onmfV h₁) (onmfV h₂)
      map_smul' := fun c h ↦ by
        apply onmfBlockSpace_ext
        · simp
        · simp only [RingHom.id_apply, onmfV_smul, onmfV_onmfPair]
          exact onmfHessMatrix_smul lam c (onmfV z) (onmfV h) }
    (|2 * lam| * (3 * ‖onmfV z‖ ^ 2 + 1))
    (fun h ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, norm_onmfPair_zero_left]
      exact (norm_onmfHessMatrix_le lam (onmfV z) (onmfV h)).trans
        (mul_le_mul_of_nonneg_left (norm_onmfV_le h) (by positivity)))

@[simp, grind =]
theorem onmfHessPsiCLM_apply {m r n : ℕ} (lam : ℝ) (z h : ONMFBlockSpace m r n) :
    onmfHessPsiCLM lam z h =
      onmfPair 0 ((2 * lam) • (onmfV h * (onmfV z)ᵀ * onmfV z +
        onmfV z * (onmfV h)ᵀ * onmfV z + onmfV z * (onmfV z)ᵀ * onmfV h - onmfV h)) := by rfl

/-- Fréchet derivative of `gradient (onmfPsi m r n lam)` at `z`. -/
theorem hasFDerivAt_gradient_onmfPsi {m r n : ℕ} (lam : ℝ) (z : ONMFBlockSpace m r n) :
    HasFDerivAt (gradient (onmfPsi m r n lam)) (onmfHessPsiCLM lam z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set V := onmfV z
  let C : ℝ := |2 * lam| * (3 * ‖V‖ + 1) + 1
  refine isLittleO_of_norm_le_const_mul_sq C (by positivity) fun h hh1 ↦ ?_
  set Z := onmfV h
  have hZ : ‖Z‖ ≤ ‖h‖ := norm_onmfV_le h
  have hdiff : gradient (onmfPsi m r n lam) (z + h) - gradient (onmfPsi m r n lam) z -
      onmfHessPsiCLM lam z h =
      onmfPair 0 ((2 * lam) • (Z * Zᵀ * V + Z * Vᵀ * Z + V * Zᵀ * Z + Z * Zᵀ * Z)) := by
    apply onmfBlockSpace_ext
    · simp [gradient_onmfPsi]
    · rw [onmfV_sub, onmfV_sub, gradient_onmfPsi, gradient_onmfPsi, onmfHessPsiCLM_apply,
        onmfV_onmfPair, onmfV_onmfPair, onmfV_onmfPair, onmfV_onmfPair, onmfV_add,
        ← smul_sub, ← smul_sub]
      exact congrArg ((2 * lam) • ·) (onmfCubicRemainder_eq V Z)
  have hZt : ‖Zᵀ‖ ≤ ‖h‖ := (Matrix.frobenius_norm_transpose Z).le.trans hZ
  have hZZ : ‖Z * Zᵀ‖ ≤ ‖h‖ ^ 2 := by
    calc ‖Z * Zᵀ‖ ≤ ‖h‖ * ‖h‖ := frobenius_norm_mul_le hZ hZt
      _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
  have ht1 : ‖Z * Zᵀ * V‖ ≤ ‖V‖ * ‖h‖ ^ 2 := by
    calc ‖Z * Zᵀ * V‖ ≤ ‖h‖ ^ 2 * ‖V‖ := frobenius_norm_mul_le hZZ le_rfl
      _ = ‖V‖ * ‖h‖ ^ 2 := mul_comm _ _
  have ht2 : ‖Z * Vᵀ * Z‖ ≤ ‖V‖ * ‖h‖ ^ 2 := by
    have hVt : ‖Vᵀ‖ ≤ ‖V‖ := (Matrix.frobenius_norm_transpose V).le
    calc ‖Z * Vᵀ * Z‖ ≤ (‖h‖ * ‖V‖) * ‖h‖ :=
          frobenius_norm_mul_le (frobenius_norm_mul_le hZ hVt) hZ
      _ = ‖V‖ * ‖h‖ ^ 2 := by ring
  have ht3 : ‖V * Zᵀ * Z‖ ≤ ‖V‖ * ‖h‖ ^ 2 := by
    calc ‖V * Zᵀ * Z‖ ≤ (‖V‖ * ‖h‖) * ‖h‖ :=
          frobenius_norm_mul_le (frobenius_norm_mul_le le_rfl hZt) hZ
      _ = ‖V‖ * ‖h‖ ^ 2 := by ring
  have ht4 : ‖Z * Zᵀ * Z‖ ≤ 1 * ‖h‖ ^ 2 := by
    calc ‖Z * Zᵀ * Z‖ ≤ ‖h‖ ^ 2 * ‖h‖ := frobenius_norm_mul_le hZZ hZ
      _ = ‖h‖ * ‖h‖ ^ 2 := by ring
      _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hh1 (sq_nonneg _)
  rw [hdiff, norm_onmfPair_zero_left, frobenius_norm_smul]
  have hsum : ‖Z * Zᵀ * V + Z * Vᵀ * Z + V * Zᵀ * Z + Z * Zᵀ * Z‖ ≤ (3 * ‖V‖ + 1) * ‖h‖ ^ 2 := by
    calc ‖Z * Zᵀ * V + Z * Vᵀ * Z + V * Zᵀ * Z + Z * Zᵀ * Z‖
        ≤ ‖Z * Zᵀ * V + Z * Vᵀ * Z + V * Zᵀ * Z‖ + ‖Z * Zᵀ * Z‖ := norm_add_le _ _
      _ ≤ ‖Z * Zᵀ * V + Z * Vᵀ * Z‖ + ‖V * Zᵀ * Z‖ + ‖Z * Zᵀ * Z‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖Z * Zᵀ * V‖ + ‖Z * Vᵀ * Z‖ + ‖V * Zᵀ * Z‖ + ‖Z * Zᵀ * Z‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (3 * ‖V‖ + 1) * ‖h‖ ^ 2 := by linarith
  calc |2 * lam| * ‖Z * Zᵀ * V + Z * Vᵀ * Z + V * Zᵀ * Z + Z * Zᵀ * Z‖
      ≤ |2 * lam| * ((3 * ‖V‖ + 1) * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ C * ‖h‖ ^ 2 := by dsimp [C]; nlinarith [sq_nonneg ‖h‖]

/-- Exact Hessian action `∇^2_{VV} ψ(W, V) Z = 2 λ (Z Vᵀ V + V Zᵀ V + V Vᵀ Z - Z)` on block `1`. -/
theorem onmfV_fderiv_gradient_onmfPsi {m r n : ℕ} (lam : ℝ)
    (z : ONMFBlockSpace m r n) (Z : FrobMat r n) :
    onmfV (fderiv ℝ (gradient (onmfPsi m r n lam)) z
      (blockInject (ONMFBlockFamily m r n) 1 Z)) =
      (2 * lam) • (Z.val * (onmfV z)ᵀ * onmfV z + onmfV z * Z.valᵀ * onmfV z +
        onmfV z * (onmfV z)ᵀ * Z.val - Z.val) := by
  rw [(hasFDerivAt_gradient_onmfPsi lam z).fderiv, onmfHessPsiCLM_apply,
    onmfV_onmfPair, onmfV_blockInject_one]

end GradientsAndHessians

/-! ### Block Lipschitz / Hessian Bounds and Source Counterexample -/

section BlockBoundsAndCounterexample

private lemma onmf_block0_grad_diff_eq {m r n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W H : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    (W + H) * V * Vᵀ - X * Vᵀ - (W * V * Vᵀ - X * Vᵀ) = H * (V * Vᵀ) := by
  rw [Matrix.add_mul, Matrix.add_mul]
  have hassoc : H * V * Vᵀ = H * (V * Vᵀ) := Matrix.mul_assoc H V Vᵀ
  rw [hassoc]
  abel

private lemma onmf_block1_grad_diff_eq {m r n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (V H : Matrix (Fin r) (Fin n) ℝ) :
    Wᵀ * W * (V + H) - Wᵀ * X - (Wᵀ * W * V - Wᵀ * X) = Wᵀ * W * H := by
  rw [Matrix.mul_add]
  abel

/-- Block-`0` (`W`) Lipschitz gradient bound for `onmfF m r n X` with `L₁(V) = ‖V * Vᵀ‖_F`. -/
theorem norm_blockProj_zero_gradient_onmfF_sub_le {m r n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (z : ONMFBlockSpace m r n) (H : FrobMat m r) :
    ‖blockProj (ONMFBlockFamily m r n) 0
        (gradient (onmfF m r n X) (z + blockInject (ONMFBlockFamily m r n) 0 H)) -
      blockProj (ONMFBlockFamily m r n) 0 (gradient (onmfF m r n X) z)‖ ≤
      ‖onmfV z * (onmfV z)ᵀ‖ * ‖H‖ := by
  dsimp only [ONMFBlockFamily] at *
  rw [FrobMat.norm_eq_val, FrobMat.norm_eq_val, FrobMat.val_sub, ← onmfW_eq_val_blockProj,
    ← onmfW_eq_val_blockProj, onmfW_gradient_onmfF, onmfW_gradient_onmfF,
    onmfW_add, onmfV_add, onmfW_blockInject_zero, onmfV_blockInject_zero, add_zero,
    onmf_block0_grad_diff_eq]
  calc ‖H.val * (onmfV z * (onmfV z)ᵀ)‖ ≤ ‖H.val‖ * ‖onmfV z * (onmfV z)ᵀ‖ :=
        Matrix.frobenius_norm_mul _ _
    _ = ‖onmfV z * (onmfV z)ᵀ‖ * ‖H.val‖ := mul_comm _ _

/-- Block-`1` (`V`) Lipschitz gradient bound for `onmfF m r n X` with `L₂(W) = ‖Wᵀ * W‖_F`. -/
theorem norm_blockProj_one_gradient_onmfF_sub_le {m r n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (z : ONMFBlockSpace m r n) (H : FrobMat r n) :
    ‖blockProj (ONMFBlockFamily m r n) 1
        (gradient (onmfF m r n X) (z + blockInject (ONMFBlockFamily m r n) 1 H)) -
      blockProj (ONMFBlockFamily m r n) 1 (gradient (onmfF m r n X) z)‖ ≤
      ‖(onmfW z)ᵀ * onmfW z‖ * ‖H‖ := by
  dsimp only [ONMFBlockFamily] at *
  rw [FrobMat.norm_eq_val, FrobMat.norm_eq_val, FrobMat.val_sub, ← onmfV_eq_val_blockProj,
    ← onmfV_eq_val_blockProj, onmfV_gradient_onmfF, onmfV_gradient_onmfF,
    onmfW_add, onmfV_add, onmfW_blockInject_one, onmfV_blockInject_one, add_zero,
    onmf_block1_grad_diff_eq]
  exact Matrix.frobenius_norm_mul _ _

/-- Paper's quadratic form upper bound (lines 448–450): for `0 ≤ lam`,
`⟪Z, ∇^2_{VV} ψ(W, V) Z⟫_ℝ ≤ 6 λ ‖Z‖_F^2 ‖V‖_F^2`. -/
theorem inner_blockProj_one_hess_onmfPsi_le {m r n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : ONMFBlockSpace m r n) (Z : FrobMat r n) :
    ⟪Z, blockProj (ONMFBlockFamily m r n) 1
      (fderiv ℝ (gradient (onmfPsi m r n lam)) z
        (blockInject (ONMFBlockFamily m r n) 1 Z))⟫_ℝ ≤
      6 * lam * ‖Z‖ ^ 2 * ‖onmfV z‖ ^ 2 := by
  dsimp only [ONMFBlockFamily] at *
  rw [FrobMat.inner_eq_val, FrobMat.norm_eq_val, ← onmfV_eq_val_blockProj,
    onmfV_fderiv_gradient_onmfPsi, inner_frobenius_smul_right, inner_sub_right]
  have h1 : ⟪Z.val, Z.val * (onmfV z)ᵀ * onmfV z + onmfV z * Z.valᵀ * onmfV z +
      onmfV z * (onmfV z)ᵀ * Z.val⟫_ℝ ≤ 3 * ‖Z.val‖ ^ 2 * ‖onmfV z‖ ^ 2 := by
    calc ⟪Z.val, Z.val * (onmfV z)ᵀ * onmfV z + onmfV z * Z.valᵀ * onmfV z +
          onmfV z * (onmfV z)ᵀ * Z.val⟫_ℝ
        ≤ ‖Z.val‖ * ‖Z.val * (onmfV z)ᵀ * onmfV z + onmfV z * Z.valᵀ * onmfV z +
            onmfV z * (onmfV z)ᵀ * Z.val‖ := real_inner_le_norm _ _
      _ ≤ ‖Z.val‖ * (3 * ‖onmfV z‖ ^ 2 * ‖Z.val‖) :=
          mul_le_mul_of_nonneg_left (norm_cubic_hess_terms_le (onmfV z) Z.val) (norm_nonneg _)
      _ = 3 * ‖Z.val‖ ^ 2 * ‖onmfV z‖ ^ 2 := by ring
  have h2 : 0 ≤ ⟪Z.val, Z.val⟫_ℝ := real_inner_self_nonneg
  have hsum : ⟪Z.val, Z.val * (onmfV z)ᵀ * onmfV z + onmfV z * Z.valᵀ * onmfV z +
      onmfV z * (onmfV z)ᵀ * Z.val⟫_ℝ - ⟪Z.val, Z.val⟫_ℝ ≤ 3 * ‖Z.val‖ ^ 2 * ‖onmfV z‖ ^ 2 := by
    linarith
  calc (2 * lam) * (⟪Z.val, Z.val * (onmfV z)ᵀ * onmfV z + onmfV z * Z.valᵀ * onmfV z +
        onmfV z * (onmfV z)ᵀ * Z.val⟫_ℝ - ⟪Z.val, Z.val⟫_ℝ)
      ≤ (2 * lam) * (3 * ‖Z.val‖ ^ 2 * ‖onmfV z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = 6 * lam * ‖Z.val‖ ^ 2 * ‖onmfV z‖ ^ 2 := by ring

/-- True Frobenius operator norm bound for `∇^2_{VV} ψ(W, V)`:
`‖∇^2_{VV} ψ(W, V) Z‖_F ≤ (6 λ ‖V‖_F^2 + 2 λ) ‖Z‖_F`. -/
theorem norm_blockProj_one_hess_onmfPsi_le {m r n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z : ONMFBlockSpace m r n) (Z : FrobMat r n) :
    ‖blockProj (ONMFBlockFamily m r n) 1
      (fderiv ℝ (gradient (onmfPsi m r n lam)) z
        (blockInject (ONMFBlockFamily m r n) 1 Z))‖ ≤
      (6 * lam * ‖onmfV z‖ ^ 2 + 2 * lam) * ‖Z‖ := by
  dsimp only [ONMFBlockFamily] at *
  rw [FrobMat.norm_eq_val, FrobMat.norm_eq_val, ← onmfV_eq_val_blockProj,
    onmfV_fderiv_gradient_onmfPsi]
  calc ‖(2 * lam) • (Z.val * (onmfV z)ᵀ * onmfV z + onmfV z * Z.valᵀ * onmfV z +
          onmfV z * (onmfV z)ᵀ * Z.val - Z.val)‖
      ≤ (|2 * lam| * (3 * ‖onmfV z‖ ^ 2 + 1)) * ‖Z.val‖ :=
        norm_onmfHessMatrix_le lam (onmfV z) Z.val
    _ = (6 * lam * ‖onmfV z‖ ^ 2 + 2 * lam) * ‖Z.val‖ := by
        rw [abs_of_nonneg (by linarith)]; ring

/-- Source discrepancy counterexample: for `r = 1, n = 1, lam > 0, z = 0, Z = 1`, the block Hessian
operator norm is `2 * lam > 0 = 6 * lam * ‖z‖ ^ 2 * ‖Z‖`. -/
theorem onmf_hess_opNorm_zero_counterexample (m : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let z : ONMFBlockSpace m 1 1 := 0
    let Z : FrobMat 1 1 := ⟨1⟩
    ‖blockProj (ONMFBlockFamily m 1 1) 1
      (fderiv ℝ (gradient (onmfPsi m 1 1 lam)) z
        (blockInject (ONMFBlockFamily m 1 1) 1 Z))‖ = 2 * lam ∧
      6 * lam * ‖z‖ ^ 2 * ‖Z‖ <
        ‖blockProj (ONMFBlockFamily m 1 1) 1
          (fderiv ℝ (gradient (onmfPsi m 1 1 lam)) z
            (blockInject (ONMFBlockFamily m 1 1) 1 Z))‖ := by
  intro z Z
  dsimp only [ONMFBlockFamily] at *
  have hval : onmfV (fderiv ℝ (gradient (onmfPsi m 1 1 lam)) z
      (blockInject (ONMFBlockFamily m 1 1) 1 Z)) =
      (2 * lam) • (-Z.val) := by
    rw [onmfV_fderiv_gradient_onmfPsi, onmfV_zero]
    simp
  rw [FrobMat.norm_eq_val, FrobMat.norm_eq_val, ← onmfV_eq_val_blockProj, hval,
    frobenius_norm_smul, norm_neg, abs_of_nonneg (by linarith)]
  have hZ_norm : ‖Z.val‖ = 1 := by
    rw [Matrix.frobenius_norm_def]
    simp [Z]
  rw [hZ_norm, mul_one]
  refine ⟨rfl, ?_⟩
  have hz_norm : ‖z‖ = 0 := norm_zero
  rw [hz_norm]
  linarith

end BlockBoundsAndCounterexample

end Papers.arxiv_2504_00770
