module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2502_04698.ConditionNumbersBase
public import Papers.arxiv_2502_04698.ModifiedMatrixVector

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Fréchet Differentiability and Theorem 3.1 Condition Numbers for the QX Decomposition

This module proves Fréchet differentiability of the strict thin `QX` factors `(Q, X)` of a
full-column-rank centrosymmetric matrix along the centrosymmetric subspace (`(3.1)`) and derives
the closed-form mixed and componentwise condition number formulas of Theorem 3.1 (`(3.2)`–`(3.3)`).
Computable matrix upper bounds (`Corollary 3.2`), Section 3 source discrepancy counterexamples, and
Section 4 Example 4.3 appear in `Papers.arxiv_2502_04698.QXConditionNumbersBounds`.

All proofs are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `centroInvolution`, `unvecMat`, `matrixCLM`, `qxMapX`, `qxMapQ`: coordinate involution
  `(j, i) ↦ (j.rev, i.rev)` identifying vectorized centrosymmetric matrices with
  `involutionFixedSet (centroInvolution m n)`, matrix-induced continuous linear maps, and the
  vectorized `QX` factor maps `a = vec(A) ↦ xvec(X)` and `a = vec(A) ↦ vec(Q)`.
- `hasFDerivWithinAt_qxMapX`, `hasFDerivWithinAt_qxMapQ`: Fréchet differentiability of `qxMapX`
  and `qxMapQ` within `involutionFixedSet (centroInvolution m n)` with derivatives `qxGX Q X`
  and `qxGQ Q X` (`(3.1)`).
- `qxMixedCondX`, `qxCompCondX`, `qxMixedCondQ`, `qxCompCondQ`, `qxMixedCondX_eq`,
  `qxCompCondX_eq`, `qxMixedCondQ_eq`, `qxCompCondQ_eq`, `qxMixedCondX_le_unstructured`,
  `qxCompCondX_le_unstructured`, `qxMixedCondQ_le_unstructured`, `qxCompCondQ_le_unstructured`:
  Theorem 3.1 exact structured condition number formulas and unstructured Jacobian bounds
  (`(3.2)`–`(3.3)`).

## Source correspondence

Corresponds to `arXiv:2502.04698v1` (`paper_2.tex`):
- Section 3 (`(3.1)`, lines 776–797): `centroInvolution`, `qxMapX`, `qxMapQ`,
  `hasFDerivWithinAt_qxMapX`, `hasFDerivWithinAt_qxMapQ`.
- Section 3, Theorem 3.1 (`(3.2)`–`(3.3)`, lines 798–804): `qxMixedCondX`,
  `qxCompCondX`, `qxMixedCondQ`, `qxCompCondQ`, `qxMixedCondX_eq`, `qxCompCondX_eq`,
  `qxMixedCondQ_eq`, `qxCompCondQ_eq`, and `*_le_unstructured`.

## Formalization Notes

See `README.md#formalization-notes` for full details:
1. Along the centrosymmetric subspace `involutionFixedSet (centroInvolution m n)`, the exact
   Jacobian of `qxMapX` and `qxMapQ` restricts via `involutionProjMatrix (centroInvolution m n)`,
   yielding `(3.2)`–`(3.3)` with `qxGX Q X * involutionProjMatrix (centroInvolution m n)` and
   `qxGQ Q X * involutionProjMatrix (centroInvolution m n)`. Omitting this projector can strictly
   inflate all condition numbers (see `erratum_thm31_unprojected_counterexample` in
   `QXConditionNumbersBounds`).
2. Theorem 3.1 explicitly guards `hn : 0 < n` so
   that `A`, `Q`, `X` are nonzero (`x ≠ 0` and `F(x) ≠ 0` in Definition 1.2).
3. In Theorem 3.1, Equation `(3.3)`, `m_Q` is printed with `vec(|Q|)` instead
   of `vec(|A|)`; `qxMixedCondQ_eq` formalizes the mathematically valid formula with
   `A.entryAbs.vec`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2502_04698

open Matrix
open scoped Kronecker

/-! ### 1. Centrosymmetric vectorization involution and factor mappings -/

section CentroInvolutionAndMaps

/-- Coordinate involution `(j, i) ↦ (j.rev, i.rev)` on `Fin n × Fin m` corresponding to
centrosymmetry `A i.rev j.rev = A i j` under `Matrix.vec`. -/
def centroInvolution (m n : ℕ) : Equiv.Perm (Fin n × Fin m) where
  toFun p := (p.1.rev, p.2.rev)
  invFun p := (p.1.rev, p.2.rev)
  left_inv p := by simp
  right_inv p := by simp

/-- Definitional expansion of `centroInvolution`. -/
theorem centroInvolution_def (m n : ℕ) :
    centroInvolution m n =
      { toFun := fun p ↦ (p.1.rev, p.2.rev)
        invFun := fun p ↦ (p.1.rev, p.2.rev)
        left_inv := fun p ↦ by simp
        right_inv := fun p ↦ by simp } := by
  rfl

@[simp, grind =] theorem centroInvolution_apply (m n : ℕ) (p : Fin n × Fin m) :
    centroInvolution m n p = (p.1.rev, p.2.rev) := by
  rfl

/-- `centroInvolution m n` is an involutive permutation. -/
theorem centroInvolution_involutive (m n : ℕ) :
    Function.Involutive (centroInvolution m n) :=
  fun p ↦ by simp

/-- Reshape a column-stacked vector `a : Fin n × Fin m → ℝ` into an `m × n` matrix. -/
def unvecMat (m n : ℕ) (a : Fin n × Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ a (j, i)

/-- Definitional expansion of `unvecMat`. -/
theorem unvecMat_def (m n : ℕ) (a : Fin n × Fin m → ℝ) :
    unvecMat m n a = Matrix.of fun i j ↦ a (j, i) := by
  rfl

@[simp, grind =] theorem unvecMat_apply (m n : ℕ) (a : Fin n × Fin m → ℝ)
    (i : Fin m) (j : Fin n) : unvecMat m n a i j = a (j, i) := by
  rfl

@[simp, grind =] theorem unvecMat_vec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    unvecMat m n A.vec = A := by
  rfl

@[simp, grind =] theorem vec_unvecMat (m n : ℕ) (a : Fin n × Fin m → ℝ) :
    (unvecMat m n a).vec = a := by
  rfl

/-- `A.vec` lies in `involutionFixedSet (centroInvolution m n)` iff `A` is centrosymmetric. -/
theorem vec_mem_centroInvolutionFixedSet_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.vec ∈ involutionFixedSet (centroInvolution m n) ↔ IsCentrosymmetric A := by
  rw [mem_involutionFixedSet_iff, isCentrosymmetric_iff_apply]
  refine ⟨fun h i j ↦ h (j, i), fun h p ↦ h p.2 p.1⟩

/-- `unvecMat m n a` is centrosymmetric iff `a` lies in
`involutionFixedSet (centroInvolution m n)`. -/
theorem isCentrosymmetric_unvecMat_iff (m n : ℕ) (a : Fin n × Fin m → ℝ) :
    IsCentrosymmetric (unvecMat m n a) ↔ a ∈ involutionFixedSet (centroInvolution m n) := by
  simpa only [vec_unvecMat] using (vec_mem_centroInvolutionFixedSet_iff (unvecMat m n a)).symm

/-- Continuous linear map `(ι → ℝ) →L[ℝ] (κ → ℝ)` induced by left multiplication by `M`. -/
noncomputable def matrixCLM {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ M *ᵥ v
      map_add' := fun u v ↦ mulVec_add M u v
      map_smul' := fun c u ↦ mulVec_smul M c u }

/-- Definitional expansion of `matrixCLM`. -/
theorem matrixCLM_def {ι κ : Type*} [Fintype ι] (M : Matrix κ ι ℝ) :
    matrixCLM M =
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ M *ᵥ v
          map_add' := fun u v ↦ mulVec_add M u v
          map_smul' := fun c u ↦ mulVec_smul M c u } := by
  rfl

@[simp, grind =] theorem matrixCLM_apply {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℝ) (v : ι → ℝ) : matrixCLM M v = M *ᵥ v := by
  rfl

/-- `clmMatrix` recovers `M` from `matrixCLM M`. -/
@[simp, grind =] theorem clmMatrix_matrixCLM {ι κ : Type*} [Fintype ι]
    (M : Matrix κ ι ℝ) : clmMatrix (matrixCLM M) = M := by
  classical
  ext r c
  rw [clmMatrix_apply, matrixCLM_apply, mulVec, dotProduct]
  simp [Pi.single_apply]

/-- Mapping `φ₁ : vec(A) ↦ xvec(X)` from `(3.1)` sending a vectorized matrix `a` to the compressed
double-cone vector of its strict thin `QX` factor `qxFactorX`. -/
noncomputable def qxMapX (m n : ℕ) (a : Fin n × Fin m → ℝ) : DoubleConeIdx n → ℝ :=
  xvec (qxFactorX (unvecMat m n a))

/-- Definitional expansion of `qxMapX`. -/
theorem qxMapX_def (m n : ℕ) (a : Fin n × Fin m → ℝ) :
    qxMapX m n a = xvec (qxFactorX (unvecMat m n a)) := by
  rfl

@[simp, grind =] theorem qxMapX_apply (m n : ℕ) (a : Fin n × Fin m → ℝ) (ij : DoubleConeIdx n) :
    qxMapX m n a ij = xvec (qxFactorX (unvecMat m n a)) ij := by
  rfl

/-- Mapping `φ₂ : vec(A) ↦ vec(Q)` from `(3.1)` sending a vectorized matrix `a` to the vectorized
perplectic-column factor `qxFactorQ`. -/
noncomputable def qxMapQ (m n : ℕ) (a : Fin n × Fin m → ℝ) : Fin n × Fin m → ℝ :=
  (qxFactorQ (unvecMat m n a)).vec

/-- Definitional expansion of `qxMapQ`. -/
theorem qxMapQ_def (m n : ℕ) (a : Fin n × Fin m → ℝ) :
    qxMapQ m n a = (qxFactorQ (unvecMat m n a)).vec := by
  rfl

@[simp, grind =] theorem qxMapQ_apply (m n : ℕ) (a : Fin n × Fin m → ℝ) (p : Fin n × Fin m) :
    qxMapQ m n a p = (qxFactorQ (unvecMat m n a)).vec p := by
  rfl

/-- At `A.vec`, `qxMapX m n A.vec = xvec X` whenever `(IsQXFactorization A) Q X`. -/
theorem qxMapX_vec_of_isQXFactorization {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMapX m n A.vec = xvec X := by
  rw [qxMapX_def, unvecMat_vec, ← (eq_qxFactor_of_isQXFactorization hQX).2]

/-- At `A.vec`, `qxMapQ m n A.vec = Q.vec` whenever `(IsQXFactorization A) Q X`. -/
theorem qxMapQ_vec_of_isQXFactorization {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMapQ m n A.vec = Q.vec := by
  rw [qxMapQ_def, unvecMat_vec, ← (eq_qxFactor_of_isQXFactorization hQX).1]

end CentroInvolutionAndMaps

/-! ### 2. Perturbation fixed-point identities and Fréchet differentiability (`(3.1)`) -/

section FrechetDifferentiability

private lemma frobNorm_unvecMat_le (m n : ℕ) (v : Fin n × Fin m → ℝ) :
    frobNorm (unvecMat m n v) ≤ (Real.sqrt (m * n : ℝ) + 1) * ‖v‖ := by
  have hsq : frobNorm (unvecMat m n v) ^ 2 ≤ ((Real.sqrt (m * n : ℝ) + 1) * ‖v‖) ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    have hterm : ∀ (i : Fin m) (j : Fin n), unvecMat m n v i j ^ 2 ≤ ‖v‖ ^ 2 := fun i j ↦ by
      have habs : |v (j, i)| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (j, i)
      calc (unvecMat m n v i j) ^ 2 = |v (j, i)| ^ 2 := by simp [sq_abs]
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ i : Fin m, ∑ j : Fin n, unvecMat m n v i j ^ 2 ≤ (m * n : ℝ) * ‖v‖ ^ 2 := by
      calc (∑ i : Fin m, ∑ j : Fin n, unvecMat m n v i j ^ 2)
          ≤ ∑ _i : Fin m, ∑ _j : Fin n, ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
        _ = (m * n : ℝ) * ‖v‖ ^ 2 := by simp [mul_assoc]
    have hmn_le : (m * n : ℝ) ≤ (Real.sqrt (m * n : ℝ) + 1) ^ 2 := by
      have hsq_eq : Real.sqrt (m * n : ℝ) ^ 2 = (m * n : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (m * n : ℝ)]
    calc (∑ i : Fin m, ∑ j : Fin n, unvecMat m n v i j ^ 2)
        ≤ (m * n : ℝ) * ‖v‖ ^ 2 := hsum
      _ ≤ (Real.sqrt (m * n : ℝ) + 1) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmn_le (sq_nonneg _)
      _ = ((Real.sqrt (m * n : ℝ) + 1) * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp hsq

private lemma pi_norm_le_lp_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ ‖WithLp.toLp 2 v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  calc |v i| ^ 2 = ‖(WithLp.toLp 2 v).ofLp i‖ ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ ∑ j : ι, ‖(WithLp.toLp 2 v).ofLp j‖ ^ 2 :=
        Finset.single_le_sum (fun (j : ι) _ ↦ sq_nonneg ‖(WithLp.toLp 2 v).ofLp j‖)
          (Finset.mem_univ i)

private lemma frobNorm_transpose_mul_self_sub_le_sq {m n : ℕ}
    (ΔA : Matrix (Fin m) (Fin n) ℝ) (ΔX : Matrix (Fin n) (Fin n) ℝ) {g : ℝ}
    (hΔX_le : frobNorm ΔX ≤ (1 + 2 * g) * frobNorm ΔA) :
    frobNorm (ΔAᵀ * ΔA - ΔXᵀ * ΔX) ≤ (1 + (1 + 2 * g) ^ 2) * frobNorm ΔA ^ 2 := by
  calc (frobNorm (ΔAᵀ * ΔA - ΔXᵀ * ΔX))
      ≤ frobNorm (ΔAᵀ * ΔA) + frobNorm (ΔXᵀ * ΔX) := frobNorm_sub_le _ _
    _ ≤ frobNorm ΔAᵀ * frobNorm ΔA + frobNorm ΔXᵀ * frobNorm ΔX :=
        add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
    _ = frobNorm ΔA ^ 2 + frobNorm ΔX ^ 2 := by
        rw [frobNorm_transpose, frobNorm_transpose, sq, sq]
    _ ≤ frobNorm ΔA ^ 2 + ((1 + 2 * g) * frobNorm ΔA) ^ 2 :=
        add_le_add le_rfl (pow_le_pow_left₀ (frobNorm_nonneg ΔX) hΔX_le 2)
    _ = (1 + (1 + 2 * g) ^ 2) * frobNorm ΔA ^ 2 := by ring

private lemma qx_perturbation_fixedPoint {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X)
    (hQX' : (IsQXFactorization (A + ΔA)) (Q + ΔQ) (X + ΔX)) :
    ΔX = qxPsi Q X ΔA ΔX := by
  obtain ⟨hQP, hXX, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨hQP', hXX', _, hAX'⟩ := (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX'
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hΔX_X : IsXMatrix ΔX := by
    have heq : ΔX = (X + ΔX) - X := (add_sub_cancel_left X ΔX).symm
    rw [heq]; exact hXX'.sub hXX
  have hAgram : Aᵀ * A = Xᵀ * X := by
    rw [hAX, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q X,
      hQP.transpose_mul_self, Matrix.one_mul]
  have hAgram' : (A + ΔA)ᵀ * (A + ΔA) = (X + ΔX)ᵀ * (X + ΔX) := by
    rw [hAX', transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Q + ΔQ)ᵀ (Q + ΔQ) (X + ΔX),
      hQP'.transpose_mul_self, Matrix.one_mul]
  have hgram_diff : Xᵀ * ΔX + ΔXᵀ * X =
      Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - ΔXᵀ * ΔX := by
    have hL : (A + ΔA)ᵀ * (A + ΔA) =
        Xᵀ * X + Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA := by
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAgram, hAX,
        transpose_mul]
      simp only [Matrix.mul_assoc]; abel
    have hR : (X + ΔX)ᵀ * (X + ΔX) = Xᵀ * X + (Xᵀ * ΔX + ΔXᵀ * X) + ΔXᵀ * ΔX := by
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hL, hR] at hAgram'
    have hsub := congrArg (fun M ↦ M - Xᵀ * X - ΔXᵀ * ΔX) hAgram'
    abel_nf at hsub ⊢
    exact hsub.symm
  have hsymm_eq : ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ =
      Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ := by
    have hmul := congrArg (fun M ↦ X⁻¹ᵀ * M * X⁻¹) hgram_diff
    have hL : X⁻¹ᵀ * (Xᵀ * ΔX + ΔXᵀ * X) * X⁻¹ = ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ := by
      rw [Matrix.mul_add, Matrix.add_mul, transpose_mul]
      calc X⁻¹ᵀ * (Xᵀ * ΔX) * X⁻¹ + X⁻¹ᵀ * (ΔXᵀ * X) * X⁻¹
          = (X * X⁻¹)ᵀ * ΔX * X⁻¹ + X⁻¹ᵀ * ΔXᵀ * (X * X⁻¹) := by
              rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = ΔX * X⁻¹ + X⁻¹ᵀ * ΔXᵀ := by
              rw [X.mul_nonsing_inv hdetX, transpose_one, Matrix.one_mul, Matrix.mul_one]
    have hR : X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA + ΔAᵀ * Q * X + ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ =
        Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      have ht1 : X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA) * X⁻¹ = Qᵀ * ΔA * X⁻¹ := by
        calc X⁻¹ᵀ * (Xᵀ * Qᵀ * ΔA) * X⁻¹
            = (X * X⁻¹)ᵀ * Qᵀ * ΔA * X⁻¹ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Qᵀ * ΔA * X⁻¹ := by rw [X.mul_nonsing_inv hdetX, transpose_one, Matrix.one_mul]
      have ht2 : X⁻¹ᵀ * (ΔAᵀ * Q * X) * X⁻¹ = X⁻¹ᵀ * ΔAᵀ * Q := by
        calc X⁻¹ᵀ * (ΔAᵀ * Q * X) * X⁻¹
            = X⁻¹ᵀ * ΔAᵀ * Q * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
          _ = X⁻¹ᵀ * ΔAᵀ * Q := by rw [X.mul_nonsing_inv hdetX, Matrix.mul_one]
      rw [ht1, ht2]; abel
    rw [hL, hR] at hmul
    exact hmul
  have hupx : upx (ΔX * X⁻¹ + (ΔX * X⁻¹)ᵀ) = ΔX * X⁻¹ :=
    (hΔX_X.mul hXX.inv).upx_add_transpose
  rw [qxPsi_eq_upx_mul hXX.isDoubleCone, ← hsymm_eq, hupx, Matrix.mul_assoc,
    X.nonsing_inv_mul hdetX, Matrix.mul_one]

private lemma qx_perturbation_xvec_residual {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X)
    (hQX' : (IsQXFactorization (A + ΔA)) (Q + ΔQ) (X + ΔX)) :
    xvec ΔX - qxGX Q X *ᵥ ΔA.vec = qxHX X *ᵥ (ΔAᵀ * ΔA - ΔXᵀ * ΔX).vec := by
  have hxvec : xvec ΔX = qxGX Q X *ᵥ ΔA.vec + qxHX X *ᵥ (ΔAᵀ * ΔA - ΔXᵀ * ΔX).vec := by
    conv_lhs => rw [qx_perturbation_fixedPoint hQX hQX', qxPsi_def, xvec_xvecRightInv]
  rw [hxvec, add_sub_cancel_left]

private lemma qx_perturbation_q_eq {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X)
    (hQX' : (IsQXFactorization (A + ΔA)) (Q + ΔQ) (X + ΔX)) :
    ΔQ = ΔA * X⁻¹ - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹ := by
  obtain ⟨_, _, _, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  obtain ⟨_, _, _, hAX'⟩ := (isQXFactorization_def (A + ΔA) (Q + ΔQ) (X + ΔX)).mp hQX'
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hfac : A + ΔA = Q * X + Q * ΔX + ΔQ * X + ΔQ * ΔX := by
    rw [hAX', Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  rw [hAX] at hfac
  have hsub : ΔA = ΔQ * X + Q * ΔX + ΔQ * ΔX := by
    have h1 := congrArg (fun M ↦ M - Q * X) hfac
    abel_nf at h1 ⊢
    exact h1
  have hmul := congrArg (fun M ↦ M * X⁻¹) hsub
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc ΔQ X X⁻¹,
    X.mul_nonsing_inv hdetX, Matrix.mul_one] at hmul
  have h1 := congrArg (fun M ↦ M - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹) hmul
  abel_nf at h1 ⊢
  exact h1.symm

private lemma qx_perturbation_q_frobNorm_le {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X)
    (hQX' : (IsQXFactorization (A + ΔA)) (Q + ΔQ) (X + ΔX))
    (hΔX_le : frobNorm ΔX ≤ (1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA)
    (hsmall : frobNorm ΔX * spectralNorm X⁻¹ ≤ 1 / 2) :
    frobNorm ΔQ ≤ 4 * (1 + spectralNorm (qxGX Q X)) * spectralNorm X⁻¹ * frobNorm ΔA := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have h1 : frobNorm (ΔA * X⁻¹ - Q * ΔX * X⁻¹) ≤
      2 * (1 + spectralNorm (qxGX Q X)) * spectralNorm X⁻¹ * frobNorm ΔA := by
    calc (frobNorm (ΔA * X⁻¹ - Q * ΔX * X⁻¹))
        ≤ frobNorm (ΔA * X⁻¹) + frobNorm (Q * (ΔX * X⁻¹)) := by
            simpa only [Matrix.mul_assoc] using frobNorm_sub_le (ΔA * X⁻¹) (Q * ΔX * X⁻¹)
      _ ≤ frobNorm ΔA * spectralNorm X⁻¹ + spectralNorm Q * frobNorm (ΔX * X⁻¹) :=
            add_le_add (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _)
              (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _)
      _ ≤ frobNorm ΔA * spectralNorm X⁻¹ + 1 * (frobNorm ΔX * spectralNorm X⁻¹) := by
            refine add_le_add le_rfl (mul_le_mul hQP.spectralNorm_le_one
              (frobNorm_mul_le_frobNorm_mul_spectralNorm ΔX X⁻¹) (frobNorm_nonneg _) zero_le_one)
      _ ≤ frobNorm ΔA * spectralNorm X⁻¹ +
            ((1 + 2 * spectralNorm (qxGX Q X)) * frobNorm ΔA) * spectralNorm X⁻¹ := by
          rw [one_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hΔX_le (spectralNorm_nonneg X⁻¹))
      _ = 2 * (1 + spectralNorm (qxGX Q X)) * spectralNorm X⁻¹ * frobNorm ΔA := by ring
  have h2 : frobNorm (ΔQ * ΔX * X⁻¹) ≤ (1 / 2) * frobNorm ΔQ := by
    calc (frobNorm (ΔQ * ΔX * X⁻¹))
        ≤ frobNorm (ΔQ * ΔX) * spectralNorm X⁻¹ := frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ (frobNorm ΔQ * frobNorm ΔX) * spectralNorm X⁻¹ :=
            mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (spectralNorm_nonneg X⁻¹)
      _ = frobNorm ΔQ * (frobNorm ΔX * spectralNorm X⁻¹) := by ring
      _ ≤ frobNorm ΔQ * (1 / 2) := mul_le_mul_of_nonneg_left hsmall (frobNorm_nonneg ΔQ)
      _ = (1 / 2) * frobNorm ΔQ := by ring
  have htot : frobNorm ΔQ ≤
      2 * (1 + spectralNorm (qxGX Q X)) * spectralNorm X⁻¹ * frobNorm ΔA +
        (1 / 2) * frobNorm ΔQ := by
    calc (frobNorm ΔQ)
        = frobNorm (ΔA * X⁻¹ - Q * ΔX * X⁻¹ - ΔQ * ΔX * X⁻¹) :=
            congrArg frobNorm (qx_perturbation_q_eq hQX hQX')
      _ ≤ frobNorm (ΔA * X⁻¹ - Q * ΔX * X⁻¹) + frobNorm (ΔQ * ΔX * X⁻¹) := frobNorm_sub_le _ _
      _ ≤ 2 * (1 + spectralNorm (qxGX Q X)) * spectralNorm X⁻¹ * frobNorm ΔA +
            (1 / 2) * frobNorm ΔQ := add_le_add h1 h2
  linarith

private lemma qx_perturbation_q_vec_residual {m n : ℕ}
    {A Q ΔA : Matrix (Fin m) (Fin n) ℝ} {X ΔX : Matrix (Fin n) (Fin n) ℝ}
    {ΔQ : Matrix (Fin m) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X)
    (hQX' : (IsQXFactorization (A + ΔA)) (Q + ΔQ) (X + ΔX)) :
    ΔQ.vec - qxGQ Q X *ᵥ ΔA.vec =
      (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) - ΔQ * ΔX * X⁻¹).vec := by
  obtain ⟨_, hXX, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hΔX_inv : ΔX * X⁻¹ =
      upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q) +
        upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) := by
    have h1 : ΔX * X⁻¹ =
        upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q + X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) := by
      conv_lhs =>
        rw [qx_perturbation_fixedPoint hQX hQX', qxPsi_eq_upx_mul hXX.isDoubleCone,
          Matrix.mul_assoc, X.mul_nonsing_inv hdetX, Matrix.mul_one]
    rw [h1, upx_add]
  have hmat : ΔQ - (ΔA * X⁻¹ - Q * upx (Qᵀ * ΔA * X⁻¹ + X⁻¹ᵀ * ΔAᵀ * Q)) =
      - Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - ΔXᵀ * ΔX) * X⁻¹) - ΔQ * ΔX * X⁻¹ := by
    conv_lhs => rw [qx_perturbation_q_eq hQX hQX']
    rw [Matrix.mul_assoc Q ΔX X⁻¹, hΔX_inv, Matrix.mul_add]
    simp only [Matrix.mul_assoc, Matrix.neg_mul]
    abel
  rw [qxGQ_mulVec_vec, ← vec_sub, hmat]

/-- **Equation `(3.1)` (`φ₁`)**: when `(IsQXFactorization A) Q X`, the map
`a = vec(A) ↦ xvec(qxFactorX A)` is Fréchet differentiable within the centrosymmetric subspace
`involutionFixedSet (centroInvolution m n)` at `A.vec`, with derivative `qxGX Q X`. -/
theorem hasFDerivWithinAt_qxMapX {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    HasFDerivWithinAt (qxMapX m n) (matrixCLM (qxGX Q X))
      (involutionFixedSet (centroInvolution m n)) A.vec := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set g : ℝ := spectralNorm (qxGX Q X)
  set h : ℝ := spectralNorm (qxHX X)
  set Cdim : ℝ := Real.sqrt (m * n : ℝ) + 1
  set Kx : ℝ := h * (1 + (1 + 2 * g) ^ 2) + 1
  have hg_nn : 0 ≤ g := spectralNorm_nonneg (qxGX Q X)
  have hh_nn : 0 ≤ h := spectralNorm_nonneg (qxHX X)
  have hCdim_pos : 0 < Cdim := by positivity
  have hKx_pos : 0 < Kx := by positivity
  set D1 : ℝ := Cdim * (h * (1 + 2 * g) + 1)
  set D2 : ℝ := Kx * Cdim ^ 2
  have hD1_pos : 0 < D1 := by positivity
  have hD2_pos : 0 < D2 := by positivity
  set r : ℝ := min (1 / (2 * D1)) (c / D2)
  have hr_pos : 0 < r := lt_min (div_pos zero_lt_one (mul_pos zero_lt_two hD1_pos))
    (div_pos hc hD2_pos)
  filter_upwards [Metric.nhdsWithin_basis_ball.mem_iff.mpr ⟨r, hr_pos, fun _ hx ↦ hx⟩] with a ha
  rcases ha with ⟨ha_ball, ha_inv⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha_ball
  let ΔA : Matrix (Fin m) (Fin n) ℝ := unvecMat m n (a - A.vec)
  have hΔA_vec : ΔA.vec = a - A.vec := rfl
  have ha_eq : a = (A + ΔA).vec := by rw [vec_add, hΔA_vec]; abel
  have hΔA_C : IsCentrosymmetric ΔA := by
    rw [← vec_mem_centroInvolutionFixedSet_iff, hΔA_vec]
    exact sub_mem_involutionFixedSet ha_inv
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
  have hΔA_frob_le : frobNorm ΔA ≤ Cdim * ‖a - A.vec‖ := frobNorm_unvecMat_le m n (a - A.vec)
  have hsimp : h * (1 + 2 * g) * frobNorm ΔA < 1 / 2 := by
    have h1 : h * (1 + 2 * g) * frobNorm ΔA ≤ D1 * ‖a - A.vec‖ := by
      calc (h * (1 + 2 * g) * frobNorm ΔA)
          ≤ (h * (1 + 2 * g) + 1) * (Cdim * ‖a - A.vec‖) :=
            mul_le_mul (by linarith) hΔA_frob_le (frobNorm_nonneg ΔA) (by positivity)
        _ = D1 * ‖a - A.vec‖ := by dsimp [D1]; ring
    have h2 : D1 * ‖a - A.vec‖ < D1 * r := mul_lt_mul_of_pos_left ha_ball hD1_pos
    have h3 : D1 * r ≤ 1 / 2 := by
      calc (D1 * r) ≤ D1 * (1 / (2 * D1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hD1_pos.le
        _ = 1 / 2 := by field_simp
    linarith
  obtain ⟨dQX, ⟨hQX', hΔX_1, hΔX_2, hΔX_3⟩, _⟩ :=
    existsUnique_qx_perturbation_modified hQX hΔA_C (modified_cond_of_simplified_cond Q X ΔA hsimp)
  have hΔX_le : frobNorm dQX.2 ≤ (1 + 2 * g) * frobNorm ΔA := hΔX_1.trans (hΔX_2.trans hΔX_3)
  obtain ⟨_, hXeq⟩ := eq_qxFactor_of_isQXFactorization hQX'
  have hdiff : qxMapX m n a - qxMapX m n A.vec - matrixCLM (qxGX Q X) (a - A.vec) =
      qxHX X *ᵥ (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2).vec := by
    rw [matrixCLM_apply, ← hΔA_vec, qxMapX_vec_of_isQXFactorization hQX,
      qxMapX_def, ha_eq, unvecMat_vec, ← hXeq, ← xvec_sub, add_sub_cancel_left,
      qx_perturbation_xvec_residual hQX hQX']
  rw [hdiff]
  have hnorm_le : ‖qxHX X *ᵥ (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2).vec‖ ≤ Kx * frobNorm ΔA ^ 2 := by
    calc ‖qxHX X *ᵥ (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2).vec‖
        ≤ ‖WithLp.toLp 2 (qxHX X *ᵥ (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2).vec)‖ := pi_norm_le_lp_norm _
      _ ≤ h * ‖WithLp.toLp 2 (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2).vec‖ :=
          spectralNorm_mulVec_le (qxHX X) _
      _ = h * frobNorm (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) := by rw [frobNorm_vec_eq]
      _ ≤ h * ((1 + (1 + 2 * g) ^ 2) * frobNorm ΔA ^ 2) :=
          mul_le_mul_of_nonneg_left (frobNorm_transpose_mul_self_sub_le_sq ΔA dQX.2 hΔX_le) hh_nn
      _ ≤ Kx * frobNorm ΔA ^ 2 := by
          have : h * (1 + (1 + 2 * g) ^ 2) ≤ Kx := by dsimp [Kx]; linarith
          nlinarith [sq_nonneg (frobNorm ΔA)]
  calc ‖qxHX X *ᵥ (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2).vec‖
      ≤ Kx * frobNorm ΔA ^ 2 := hnorm_le
    _ ≤ Kx * (Cdim * ‖a - A.vec‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg ΔA) hΔA_frob_le 2) hKx_pos.le
    _ = (D2 * ‖a - A.vec‖) * ‖a - A.vec‖ := by dsimp [D2]; ring
    _ ≤ (D2 * r) * ‖a - A.vec‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ball.le hD2_pos.le) (norm_nonneg _)
    _ ≤ c * ‖a - A.vec‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc (D2 * r) ≤ D2 * (c / D2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hD2_pos.le
          _ = c := by field_simp

/-- **Equation `(3.1)` (`φ₂`)**: when `(IsQXFactorization A) Q X`, the map
`a = vec(A) ↦ vec(qxFactorQ A)` is Fréchet differentiable within the centrosymmetric subspace
`involutionFixedSet (centroInvolution m n)` at `A.vec`, with derivative `qxGQ Q X`. -/
theorem hasFDerivWithinAt_qxMapQ {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    HasFDerivWithinAt (qxMapQ m n) (matrixCLM (qxGQ Q X))
      (involutionFixedSet (centroInvolution m n)) A.vec := by
  obtain ⟨hQP, _, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set g : ℝ := spectralNorm (qxGX Q X)
  set h : ℝ := spectralNorm (qxHX X)
  set xi : ℝ := spectralNorm X⁻¹
  set Cdim : ℝ := Real.sqrt (m * n : ℝ) + 1
  set Kq : ℝ := xi ^ 2 * ((1 + (1 + 2 * g) ^ 2) + 4 * (1 + g) * (1 + 2 * g)) + 1
  have hg_nn : 0 ≤ g := spectralNorm_nonneg (qxGX Q X)
  have hh_nn : 0 ≤ h := spectralNorm_nonneg (qxHX X)
  have hxi_nn : 0 ≤ xi := spectralNorm_nonneg X⁻¹
  have hCdim_pos : 0 < Cdim := by positivity
  have hKq_pos : 0 < Kq := by positivity
  set D1 : ℝ := Cdim * (h * (1 + 2 * g) + (1 + 2 * g) * xi + 1)
  set D2 : ℝ := Kq * Cdim ^ 2
  have hD1_pos : 0 < D1 := by positivity
  have hD2_pos : 0 < D2 := by positivity
  set r : ℝ := min (1 / (2 * D1)) (c / D2)
  have hr_pos : 0 < r := lt_min (div_pos zero_lt_one (mul_pos zero_lt_two hD1_pos))
    (div_pos hc hD2_pos)
  filter_upwards [Metric.nhdsWithin_basis_ball.mem_iff.mpr ⟨r, hr_pos, fun _ hx ↦ hx⟩] with a ha
  rcases ha with ⟨ha_ball, ha_inv⟩
  rw [Metric.mem_ball, dist_eq_norm] at ha_ball
  let ΔA : Matrix (Fin m) (Fin n) ℝ := unvecMat m n (a - A.vec)
  have hΔA_vec : ΔA.vec = a - A.vec := rfl
  have ha_eq : a = (A + ΔA).vec := by rw [vec_add, hΔA_vec]; abel
  have hΔA_C : IsCentrosymmetric ΔA := by
    rw [← vec_mem_centroInvolutionFixedSet_iff, hΔA_vec]
    exact sub_mem_involutionFixedSet ha_inv
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
  have hΔA_frob_le : frobNorm ΔA ≤ Cdim * ‖a - A.vec‖ := frobNorm_unvecMat_le m n (a - A.vec)
  have hD1_bound : D1 * ‖a - A.vec‖ ≤ 1 / 2 := by
    have h1 : D1 * ‖a - A.vec‖ ≤ D1 * r := mul_le_mul_of_nonneg_left ha_ball.le hD1_pos.le
    have h2 : D1 * r ≤ 1 / 2 := by
      calc (D1 * r) ≤ D1 * (1 / (2 * D1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hD1_pos.le
        _ = 1 / 2 := by field_simp
    linarith
  have hsimp : h * (1 + 2 * g) * frobNorm ΔA < 1 / 2 := by
    have h1 : h * (1 + 2 * g) * frobNorm ΔA ≤ h * (1 + 2 * g) * (Cdim * ‖a - A.vec‖) :=
      mul_le_mul_of_nonneg_left hΔA_frob_le (by positivity)
    have h2 : (h * (1 + 2 * g) + 1) * (Cdim * ‖a - A.vec‖) ≤ D1 * ‖a - A.vec‖ := by
      have hcoeff : (h * (1 + 2 * g) + 1) * Cdim ≤ D1 := by
        dsimp [D1]; nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + 2 * g) hxi_nn]
      calc (h * (1 + 2 * g) + 1) * (Cdim * ‖a - A.vec‖)
          = ((h * (1 + 2 * g) + 1) * Cdim) * ‖a - A.vec‖ := by ring
        _ ≤ D1 * ‖a - A.vec‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    by_cases hnorm0 : ‖a - A.vec‖ = 0
    · have hΔA0 : frobNorm ΔA = 0 := le_antisymm (by nlinarith) (frobNorm_nonneg ΔA)
      rw [hΔA0, mul_zero]; norm_num
    · have hnorm_pos : 0 < ‖a - A.vec‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm0)
      have hstrict : h * (1 + 2 * g) * (Cdim * ‖a - A.vec‖) <
          (h * (1 + 2 * g) + 1) * (Cdim * ‖a - A.vec‖) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (mul_pos hCdim_pos hnorm_pos)
      linarith
  obtain ⟨dQX, ⟨hQX', hΔX_1, hΔX_2, hΔX_3⟩, _⟩ :=
    existsUnique_qx_perturbation_modified hQX hΔA_C (modified_cond_of_simplified_cond Q X ΔA hsimp)
  have hΔX_le : frobNorm dQX.2 ≤ (1 + 2 * g) * frobNorm ΔA := hΔX_1.trans (hΔX_2.trans hΔX_3)
  obtain ⟨hQeq, _⟩ := eq_qxFactor_of_isQXFactorization hQX'
  have hsmall_X : frobNorm dQX.2 * xi ≤ 1 / 2 := by
    have hc1 : (1 + 2 * g) * xi * Cdim ≤ D1 := by
      dsimp [D1]; nlinarith [mul_nonneg hh_nn (by positivity : 0 ≤ 1 + 2 * g)]
    calc (frobNorm dQX.2 * xi)
        ≤ ((1 + 2 * g) * frobNorm ΔA) * xi := mul_le_mul_of_nonneg_right hΔX_le hxi_nn
      _ ≤ ((1 + 2 * g) * (Cdim * ‖a - A.vec‖)) * xi :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hΔA_frob_le (by positivity)) hxi_nn
      _ = ((1 + 2 * g) * xi * Cdim) * ‖a - A.vec‖ := by ring
      _ ≤ D1 * ‖a - A.vec‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
      _ ≤ 1 / 2 := hD1_bound
  have hΔQ_le : frobNorm dQX.1 ≤ 4 * (1 + g) * xi * frobNorm ΔA :=
    qx_perturbation_q_frobNorm_le hQX hQX' hΔX_le hsmall_X
  have hdiff : qxMapQ m n a - qxMapQ m n A.vec - matrixCLM (qxGQ Q X) (a - A.vec) =
      (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹) - dQX.1 * dQX.2 * X⁻¹).vec := by
    rw [matrixCLM_apply, ← hΔA_vec, qxMapQ_vec_of_isQXFactorization hQX,
      qxMapQ_def, ha_eq, unvecMat_vec, ← hQeq, ← vec_sub, add_sub_cancel_left,
      qx_perturbation_q_vec_residual hQX hQX']
  rw [hdiff, norm_vec_eq_maxNorm]
  have hsq_diff := frobNorm_transpose_mul_self_sub_le_sq ΔA dQX.2 hΔX_le
  have ht1 : frobNorm (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹)) ≤
      xi ^ 2 * (1 + (1 + 2 * g) ^ 2) * frobNorm ΔA ^ 2 := by
    calc (frobNorm (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹)))
        ≤ spectralNorm (-Q) * frobNorm (upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹)) :=
          frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
      _ ≤ 1 * frobNorm (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹) := by
          rw [spectralNorm_neg]
          exact mul_le_mul hQP.spectralNorm_le_one (frobNorm_upx_le _)
            (frobNorm_nonneg _) zero_le_one
      _ ≤ spectralNorm X⁻¹ᵀ * frobNorm (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * spectralNorm X⁻¹ := by
          rw [one_mul]; exact frobNorm_mul_three_le _ _ _
      _ ≤ xi * ((1 + (1 + 2 * g) ^ 2) * frobNorm ΔA ^ 2) * xi := by
          rw [spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_diff hxi_nn) hxi_nn
      _ = xi ^ 2 * (1 + (1 + 2 * g) ^ 2) * frobNorm ΔA ^ 2 := by ring
  have ht2 : frobNorm (dQX.1 * dQX.2 * X⁻¹) ≤
      xi ^ 2 * (4 * (1 + g) * (1 + 2 * g)) * frobNorm ΔA ^ 2 := by
    calc (frobNorm (dQX.1 * dQX.2 * X⁻¹))
        ≤ frobNorm (dQX.1 * dQX.2) * xi := frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ (frobNorm dQX.1 * frobNorm dQX.2) * xi :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) hxi_nn
      _ ≤ ((4 * (1 + g) * xi * frobNorm ΔA) * ((1 + 2 * g) * frobNorm ΔA)) * xi :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hΔQ_le hΔX_le (frobNorm_nonneg dQX.2)
              (mul_nonneg (by positivity) (frobNorm_nonneg ΔA))) hxi_nn
      _ = xi ^ 2 * (4 * (1 + g) * (1 + 2 * g)) * frobNorm ΔA ^ 2 := by ring
  have hnorm_le : (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹) -
      dQX.1 * dQX.2 * X⁻¹).maxNorm ≤ Kq * frobNorm ΔA ^ 2 := by
    calc (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹) - dQX.1 * dQX.2 * X⁻¹).maxNorm
        ≤ frobNorm (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹) - dQX.1 * dQX.2 * X⁻¹) :=
          maxNorm_le_frobNorm _
      _ ≤ frobNorm (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹)) +
            frobNorm (dQX.1 * dQX.2 * X⁻¹) := frobNorm_sub_le _ _
      _ ≤ xi ^ 2 * (1 + (1 + 2 * g) ^ 2) * frobNorm ΔA ^ 2 +
            xi ^ 2 * (4 * (1 + g) * (1 + 2 * g)) * frobNorm ΔA ^ 2 := add_le_add ht1 ht2
      _ ≤ Kq * frobNorm ΔA ^ 2 := by
          have : xi ^ 2 * ((1 + (1 + 2 * g) ^ 2) + 4 * (1 + g) * (1 + 2 * g)) ≤ Kq := by
            dsimp [Kq]; linarith
          nlinarith [sq_nonneg (frobNorm ΔA)]
  calc (- Q * upx (X⁻¹ᵀ * (ΔAᵀ * ΔA - dQX.2ᵀ * dQX.2) * X⁻¹) - dQX.1 * dQX.2 * X⁻¹).maxNorm
      ≤ Kq * frobNorm ΔA ^ 2 := hnorm_le
    _ ≤ Kq * (Cdim * ‖a - A.vec‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frobNorm_nonneg ΔA) hΔA_frob_le 2) hKq_pos.le
    _ = (D2 * ‖a - A.vec‖) * ‖a - A.vec‖ := by dsimp [D2]; ring
    _ ≤ (D2 * r) * ‖a - A.vec‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ball.le hD2_pos.le) (norm_nonneg _)
    _ ≤ c * ‖a - A.vec‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc (D2 * r) ≤ D2 * (c / D2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hD2_pos.le
          _ = c := by field_simp

end FrechetDifferentiability

/-! ### 3. Theorem 3.1: Mixed and componentwise condition numbers (`(3.2)`–`(3.3)`) -/

section Theorem32

/-- Structured mixed condition number `m_X` of the `X` factor along centrosymmetric
perturbations. -/
noncomputable def qxMixedCondX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  involutionMixedCondNumber (centroInvolution m n) (qxMapX m n) A.vec

/-- Definitional expansion of `qxMixedCondX`. -/
theorem qxMixedCondX_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    qxMixedCondX A = involutionMixedCondNumber (centroInvolution m n) (qxMapX m n) A.vec := by
  rfl

/-- Structured componentwise condition number `c_X` of the `X` factor along centrosymmetric
perturbations. -/
noncomputable def qxCompCondX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  involutionComponentwiseCondNumber (centroInvolution m n) (qxMapX m n) A.vec

/-- Definitional expansion of `qxCompCondX`. -/
theorem qxCompCondX_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    qxCompCondX A =
      involutionComponentwiseCondNumber (centroInvolution m n) (qxMapX m n) A.vec := by
  rfl

/-- Structured mixed condition number `m_Q` of the `Q` factor along centrosymmetric
perturbations. -/
noncomputable def qxMixedCondQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  involutionMixedCondNumber (centroInvolution m n) (qxMapQ m n) A.vec

/-- Definitional expansion of `qxMixedCondQ`. -/
theorem qxMixedCondQ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    qxMixedCondQ A = involutionMixedCondNumber (centroInvolution m n) (qxMapQ m n) A.vec := by
  rfl

/-- Structured componentwise condition number `c_Q` of the `Q` factor along centrosymmetric
perturbations. -/
noncomputable def qxCompCondQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  involutionComponentwiseCondNumber (centroInvolution m n) (qxMapQ m n) A.vec

/-- Definitional expansion of `qxCompCondQ`. -/
theorem qxCompCondQ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    qxCompCondQ A =
      involutionComponentwiseCondNumber (centroInvolution m n) (qxMapQ m n) A.vec := by
  rfl

/-- When `(IsQXFactorization A) Q X` and `0 < n`, the matrices `A`, `Q`, and `X` are all nonzero. -/
theorem ne_zero_of_isQXFactorization {m n : ℕ} (hn : 0 < n)
    {A Q : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) :
    A ≠ 0 ∧ Q ≠ 0 ∧ X ≠ 0 := by
  obtain ⟨hQP, hXX, hXpos, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  let i₀ : Fin n := ⟨0, hn⟩
  have hX_ne : X ≠ 0 := by
    intro h0
    have hpos := hXX.diag_pos_of_hasPosConeDiag hXpos i₀
    simp [h0] at hpos
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h1 : (Qᵀ * Q) i₀ i₀ = (1 : Matrix (Fin n) (Fin n) ℝ) i₀ i₀ :=
      congrFun (congrFun hQP.transpose_mul_self i₀) i₀
    simp [h0] at h1
  have hA_ne : A ≠ 0 := by
    intro h0
    have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
    have hQ0 : Q = 0 := by
      calc Q = Q * (X * X⁻¹) := by rw [X.mul_nonsing_inv hdetX, Matrix.mul_one]
        _ = (Q * X) * X⁻¹ := (Matrix.mul_assoc Q X X⁻¹).symm
        _ = A * X⁻¹ := by rw [← hAX]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact hQ_ne hQ0
  exact ⟨hA_ne, hQ_ne, hX_ne⟩

private lemma vec_ne_zero_of_ne_zero {I J : Type*} {M : Matrix I J ℝ} (hM : M ≠ 0) :
    M.vec ≠ 0 := by
  intro hv
  apply hM
  ext i j
  exact congrFun hv (j, i)

private lemma xvec_ne_zero_of_isQXFactorization {m n : ℕ} (hn : 0 < n)
    {A Q : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) :
    xvec X ≠ 0 := by
  obtain ⟨_, hXX, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  intro hx
  have hnorm : ‖xvec X‖ = 0 := by rw [hx, norm_zero]
  rw [norm_xvec_eq_maxNorm_of_isDoubleCone hXX.isDoubleCone, ← norm_vec_eq_maxNorm] at hnorm
  exact vec_ne_zero_of_ne_zero (ne_zero_of_isQXFactorization hn hQX).2.2 (norm_eq_zero.mp hnorm)

private lemma vecAbs_xvec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    vecAbs (xvec X) = xvec X.entryAbs := by
  ext ij
  rw [vecAbs_apply, xvec_apply, xvec_apply, entryAbs_apply]

/-- **Theorem 3.1 (Equation `(3.2)`, `m_X`)**: closed-form structured mixed
condition number of `X` for `0 < n`, projecting `qxGX Q X` onto the centrosymmetric subspace via
`involutionProjMatrix (centroInvolution m n)`. -/
theorem qxMixedCondX_eq {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMixedCondX A =
      ‖(qxGX Q X * involutionProjMatrix (centroInvolution m n)).entryAbs *ᵥ
        A.entryAbs.vec‖ / X.maxNorm := by
  obtain ⟨_, hXX, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have ⟨hA_ne, _, _⟩ := ne_zero_of_isQXFactorization hn hQX
  have hxvec_ne := xvec_ne_zero_of_isQXFactorization hn hQX
  rw [qxMixedCondX_def,
    involutionMixedCondNumber_eq_of_hasFDerivWithinAt (centroInvolution_involutive m n)
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
      (vec_ne_zero_of_ne_zero hA_ne)
      (by rw [qxMapX_vec_of_isQXFactorization hQX]; exact hxvec_ne)
      (hasFDerivWithinAt_qxMapX hQX),
    clmMatrix_matrixCLM, vecAbs_vec, qxMapX_vec_of_isQXFactorization hQX,
    norm_xvec_eq_maxNorm_of_isDoubleCone hXX.isDoubleCone]

/-- **Theorem 3.1 (Equation `(3.2)`, `c_X`)**: closed-form structured
componentwise condition number of `X` for `0 < n`, projecting `qxGX Q X` onto the
centrosymmetric subspace via `involutionProjMatrix (centroInvolution m n)`. -/
theorem qxCompCondX_eq {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxCompCondX A =
      ‖entrywiseDiv
        ((qxGX Q X * involutionProjMatrix (centroInvolution m n)).entryAbs *ᵥ A.entryAbs.vec)
        (xvec X.entryAbs)‖ := by
  have ⟨hA_ne, _, _⟩ := ne_zero_of_isQXFactorization hn hQX
  have hxvec_ne := xvec_ne_zero_of_isQXFactorization hn hQX
  rw [qxCompCondX_def,
    involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt (centroInvolution_involutive m n)
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
      (vec_ne_zero_of_ne_zero hA_ne)
      (by rw [qxMapX_vec_of_isQXFactorization hQX]; exact hxvec_ne)
      (hasFDerivWithinAt_qxMapX hQX),
    clmMatrix_matrixCLM, vecAbs_vec, qxMapX_vec_of_isQXFactorization hQX, vecAbs_xvec]

/-- **Theorem 3.1 (repaired Equation `(3.3)`, `m_Q`)**: closed-form structured
mixed condition number of `Q` for `0 < n`, with `A.entryAbs.vec` and centrosymmetric subspace
projection via `involutionProjMatrix (centroInvolution m n)`. -/
theorem qxMixedCondQ_eq {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMixedCondQ A =
      ‖(qxGQ Q X * involutionProjMatrix (centroInvolution m n)).entryAbs *ᵥ
        A.entryAbs.vec‖ / Q.maxNorm := by
  have ⟨hA_ne, hQ_ne, _⟩ := ne_zero_of_isQXFactorization hn hQX
  rw [qxMixedCondQ_def,
    involutionMixedCondNumber_eq_of_hasFDerivWithinAt (centroInvolution_involutive m n)
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
      (vec_ne_zero_of_ne_zero hA_ne)
      (by rw [qxMapQ_vec_of_isQXFactorization hQX]; exact vec_ne_zero_of_ne_zero hQ_ne)
      (hasFDerivWithinAt_qxMapQ hQX),
    clmMatrix_matrixCLM, vecAbs_vec, qxMapQ_vec_of_isQXFactorization hQX, norm_vec_eq_maxNorm]

/-- **Theorem 3.1 (Equation `(3.3)`, `c_Q`)**: closed-form structured
componentwise condition number of `Q` for `0 < n`, projecting `qxGQ Q X` onto the
centrosymmetric subspace via `involutionProjMatrix (centroInvolution m n)`. -/
theorem qxCompCondQ_eq {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxCompCondQ A =
      ‖entrywiseDiv
        ((qxGQ Q X * involutionProjMatrix (centroInvolution m n)).entryAbs *ᵥ A.entryAbs.vec)
        Q.entryAbs.vec‖ := by
  have ⟨hA_ne, hQ_ne, _⟩ := ne_zero_of_isQXFactorization hn hQX
  rw [qxCompCondQ_def,
    involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt (centroInvolution_involutive m n)
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
      (vec_ne_zero_of_ne_zero hA_ne)
      (by rw [qxMapQ_vec_of_isQXFactorization hQX]; exact vec_ne_zero_of_ne_zero hQ_ne)
      (hasFDerivWithinAt_qxMapQ hQX),
    clmMatrix_matrixCLM, vecAbs_vec, qxMapQ_vec_of_isQXFactorization hQX, vecAbs_vec]

/-- **Theorem 3.1 (`(3.2)`, `m_X` unstructured upper bound)**: structured `qxMixedCondX A` is
bounded above by the unstructured Jacobian formula `‖|G_X| vec(|A|)‖_∞ / ‖X‖_max`. -/
theorem qxMixedCondX_le_unstructured {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMixedCondX A ≤ ‖(qxGX Q X).entryAbs *ᵥ A.entryAbs.vec‖ / X.maxNorm := by
  obtain ⟨_, hXX, _, _⟩ := (isQXFactorization_def A Q X).mp hQX
  have ⟨hA_ne, _, _⟩ := ne_zero_of_isQXFactorization hn hQX
  have hxvec_ne := xvec_ne_zero_of_isQXFactorization hn hQX
  simpa only [qxMixedCondX_def, clmMatrix_matrixCLM, vecAbs_vec,
    qxMapX_vec_of_isQXFactorization hQX,
    norm_xvec_eq_maxNorm_of_isDoubleCone hXX.isDoubleCone] using
    involutionMixedCondNumber_le_unstructured (centroInvolution_involutive m n)
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
      (vec_ne_zero_of_ne_zero hA_ne)
      (by rw [qxMapX_vec_of_isQXFactorization hQX]; exact hxvec_ne)
      (hasFDerivWithinAt_qxMapX hQX)

/-- **Theorem 3.1 (`(3.2)`, `c_X` unstructured upper bound)**: structured `qxCompCondX A` is
bounded above by the unstructured Jacobian formula `‖|G_X| vec(|A|) / xvec(|X|)‖_∞`. -/
theorem qxCompCondX_le_unstructured {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxCompCondX A ≤ ‖entrywiseDiv ((qxGX Q X).entryAbs *ᵥ A.entryAbs.vec) (xvec X.entryAbs)‖ := by
  have ⟨hA_ne, _, _⟩ := ne_zero_of_isQXFactorization hn hQX
  have hxvec_ne := xvec_ne_zero_of_isQXFactorization hn hQX
  have hbase := involutionComponentwiseCondNumber_le_unstructured (centroInvolution_involutive m n)
    ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
    (vec_ne_zero_of_ne_zero hA_ne)
    (by rw [qxMapX_vec_of_isQXFactorization hQX]; exact hxvec_ne)
    (hasFDerivWithinAt_qxMapX hQX)
  simpa only [qxCompCondX_def, clmMatrix_matrixCLM, vecAbs_vec,
    qxMapX_vec_of_isQXFactorization hQX, vecAbs_xvec] using hbase

/-- **Theorem 3.1 (repaired `(3.3)`, `m_Q` unstructured upper bound)**: structured `qxMixedCondQ A`
is bounded above by the unstructured Jacobian formula `‖|G_Q| vec(|A|)‖_∞ / ‖Q‖_max`. -/
theorem qxMixedCondQ_le_unstructured {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxMixedCondQ A ≤ ‖(qxGQ Q X).entryAbs *ᵥ A.entryAbs.vec‖ / Q.maxNorm := by
  have ⟨hA_ne, hQ_ne, _⟩ := ne_zero_of_isQXFactorization hn hQX
  simpa only [qxMixedCondQ_def, clmMatrix_matrixCLM, vecAbs_vec,
    qxMapQ_vec_of_isQXFactorization hQX, norm_vec_eq_maxNorm] using
    involutionMixedCondNumber_le_unstructured (centroInvolution_involutive m n)
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
      (vec_ne_zero_of_ne_zero hA_ne)
      (by rw [qxMapQ_vec_of_isQXFactorization hQX]; exact vec_ne_zero_of_ne_zero hQ_ne)
      (hasFDerivWithinAt_qxMapQ hQX)

/-- **Theorem 3.1 (`(3.3)`, `c_Q` unstructured upper bound)**: structured `qxCompCondQ A` is
bounded above by the unstructured Jacobian formula `‖|G_Q| vec(|A|) / vec(|Q|)‖_∞`. -/
theorem qxCompCondQ_le_unstructured {m n : ℕ} (hn : 0 < n) {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    qxCompCondQ A ≤ ‖entrywiseDiv ((qxGQ Q X).entryAbs *ᵥ A.entryAbs.vec) Q.entryAbs.vec‖ := by
  have ⟨hA_ne, hQ_ne, _⟩ := ne_zero_of_isQXFactorization hn hQX
  simpa only [qxCompCondQ_def, clmMatrix_matrixCLM, vecAbs_vec,
    qxMapQ_vec_of_isQXFactorization hQX] using
    involutionComponentwiseCondNumber_le_unstructured (centroInvolution_involutive m n)
      ((vec_mem_centroInvolutionFixedSet_iff A).mpr hQX.isCentrosymmetric)
      (vec_ne_zero_of_ne_zero hA_ne)
      (by rw [qxMapQ_vec_of_isQXFactorization hQX]; exact vec_ne_zero_of_ne_zero hQ_ne)
      (hasFDerivWithinAt_qxMapQ hQX)

end Theorem32

end Papers.arxiv_2502_04698
