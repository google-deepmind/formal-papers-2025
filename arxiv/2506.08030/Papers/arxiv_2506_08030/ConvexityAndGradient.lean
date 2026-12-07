module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Liu, Rahul Mazumder, "MOSS:
   Multi-Objective Optimization for Stable Rule Sets", arXiv:2506.08030 (v2),
   https://arxiv.org/abs/2506.08030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2506_08030.BinaryReformulation
public import Papers.arxiv_2506_08030.Defs
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Normed

/-!
# Convexity, Exact Gradient, and Cutting-Plane Validity for MOSS

Formalization of the convexity of the regularized in-sample accuracy objective `H₂(z)` on the
nonnegative orthant and unit hypercube `[0, 1]^m`, nonnegativity, upper bound, coordinatewise
antitonicity, exact Fréchet gradient `∇ H₂(z)`, exact second-order remainder identity, validity of
first-order cutting-plane lower approximations, and Woodbury gradient evaluation, proved under
standard Lean axioms.

## Main declarations

- **Matrix-fractional convexity and convexity of `H₂`**:
  `matrixFractional_convexOn_posDef`, `gramMatrix_affine`, `inSampleLoss_convexOn_nonnegOrthant`,
  `proposition2_inSampleLoss_convexOn_unitCube`.
- **Bounds and monotonicity of `H₂`**:
  `inSampleLoss_nonneg`, `inSampleLoss_antitoneOn_nonnegOrthant`, `inSampleLoss_le_half_norm_sq`.
- **Exact Fréchet gradient, remainder identity, cutting-plane validity, and Woodbury evaluation**:
  `hasGradientAt_inSampleLoss_of_isUnit`, `hasGradientAt_inSampleLoss`, `inSampleLossGrad_nonpos`,
  `inSampleLoss_sub_cuttingPlaneVal_eq_of_isUnit`, `inSampleLoss_sub_cuttingPlaneVal_eq`,
  `cuttingPlaneVal_le_inSampleLoss`, `cuttingPlaneApprox_le_inSampleLoss`,
  `inSampleLossGrad_woodbury_eval`.

## Source correspondence

- `KDD2025/MOSS_arxiv.tex` (`arXiv:2506.08030v2`), Section 3.2 and Appendix A.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_08030

open scoped InnerProductSpace Matrix

noncomputable section

/-! ### Private Matrix and Inner-Product Helpers -/

section MatrixQuadHelpers

private lemma toEuclideanLin_apply_coord {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (r : Fin n) :
    A.toEuclideanLin x r = ∑ j : Fin m, A r j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin x, u⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_hermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x u : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin x, u⟫_ℝ = ⟪x, A.toEuclideanLin u⟫_ℝ := by
  rw [inner_toEuclideanLin_left]
  have hAt : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [hAt]

private lemma posSemidef_inner_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪y, A.toEuclideanLin y⟫_ℝ := by
  have heq : ⟪y, A.toEuclideanLin y⟫_ℝ = star y.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact heq ▸ hA.re_dotProduct_nonneg y.ofLp

open scoped MatrixOrder in
private lemma inner_toEuclideanLin_le_of_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hle : A ≤ B) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, A.toEuclideanLin y⟫_ℝ ≤ ⟪y, B.toEuclideanLin y⟫_ℝ := by
  have h0 : 0 ≤ ⟪y, (B - A).toEuclideanLin y⟫_ℝ :=
    posSemidef_inner_nonneg (Matrix.le_iff.mp hle) y
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at h0
  linarith

private def gramLinPart {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun h := γ • ∑ i : Fin m, h i • Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)
  map_add' h₁ h₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c h := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum,
      smul_comm γ c]

private lemma gramMatrix_eq_one_add_gramLinPart {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    gramMatrix M γ z = (1 : Matrix (Fin n) (Fin n) ℝ) + gramLinPart M γ z := by
  rw [gramMatrix_def]
  rfl

private lemma gramMatrix_sub_eq_gramLinPart {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (γ : ℝ) (z z₀ : EuclideanSpace ℝ (Fin m)) :
    gramMatrix M γ z - gramMatrix M γ z₀ = gramLinPart M γ (z - z₀) := by
  rw [gramMatrix_eq_one_add_gramLinPart, gramMatrix_eq_one_add_gramLinPart, add_sub_add_left_eq_sub,
    ← map_sub]

private lemma inner_vecMulVec_col {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (i : Fin m)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)).toEuclideanLin u⟫_ℝ =
      (⟪colVec M i, u⟫_ℝ) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_coord,
    Matrix.vecMulVec_apply, colVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma inner_gramLinPart_self {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (h : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (gramLinPart M γ h).toEuclideanLin u⟫_ℝ =
      γ * ∑ i : Fin m, h i * (⟪colVec M i, u⟫_ℝ) ^ 2 := by
  change ⟪u, (γ • ∑ i : Fin m,
      h i • Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)).toEuclideanLin u⟫_ℝ = _
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, map_sum, LinearMap.sum_apply,
    inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_vecMulVec_col]

private lemma inner_inSampleLossGrad_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (z h : EuclideanSpace ℝ (Fin m)) :
    ⟪inSampleLossGrad M y γ z, h⟫_ℝ =
      -(1 / 2 : ℝ) *
        ⟪y, ((gramMatrix M γ z)⁻¹ * gramLinPart M γ h *
          (gramMatrix M γ z)⁻¹).toEuclideanLin y⟫_ℝ := by
  set A := gramMatrix M γ z
  have hAinvH : A⁻¹.IsHermitian := (gramMatrix_isHermitian M γ z).inv
  have hquad :
      ⟪y, (A⁻¹ * gramLinPart M γ h * A⁻¹).toEuclideanLin y⟫_ℝ =
        ⟪A⁻¹.toEuclideanLin y, (gramLinPart M γ h).toEuclideanLin (A⁻¹.toEuclideanLin y)⟫_ℝ := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, inner_toEuclideanLin_hermitian hAinvH]
  rw [hquad, inner_gramLinPart_self]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, inSampleLossGrad_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inv_sub_inv_add_linear_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) :
    B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹ = A⁻¹ * (B - A) * B⁻¹ * (B - A) * A⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hmul_A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hB_mul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hmul_B : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBdet
  have hleft : A⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    calc A⁻¹ * (B - A) * B⁻¹
        = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = A⁻¹ - B⁻¹ := by rw [hB_mul, hmul_A, Matrix.mul_one, Matrix.one_mul]
  have hright : B⁻¹ * (B - A) * A⁻¹ = A⁻¹ - B⁻¹ := by
    calc B⁻¹ * (B - A) * A⁻¹
        = (B⁻¹ * B) * A⁻¹ - B⁻¹ * (A * A⁻¹) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = A⁻¹ - B⁻¹ := by rw [hmul_B, hA_mul, Matrix.one_mul, Matrix.mul_one]
  calc B⁻¹ - A⁻¹ + A⁻¹ * (B - A) * A⁻¹
      = A⁻¹ * (B - A) * A⁻¹ - (A⁻¹ - B⁻¹) := by abel
    _ = A⁻¹ * (B - A) * A⁻¹ - B⁻¹ * (B - A) * A⁻¹ := by rw [hright]
    _ = (A⁻¹ - B⁻¹) * (B - A) * A⁻¹ := by rw [Matrix.sub_mul, Matrix.sub_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ * (B - A) * A⁻¹ := by rw [← hleft]

end MatrixQuadHelpers

/-! ### Part 1: Matrix-Fractional Convexity, Convexity of `H₂`, Bounds, and Antitonicity -/

section ConvexityAndBounds

open scoped MatrixOrder in
private lemma convex_posDef_cone (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.PosDef} :=
  (Matrix.convexOn_posDef_inv (𝕜 := ℝ) (n := Fin n)).1

open scoped MatrixOrder in
private lemma matrixFractional_step {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (1 / 2 : ℝ) * ⟪y, (a • A + b • B)⁻¹.toEuclideanLin y⟫_ℝ ≤
      a * ((1 / 2 : ℝ) * ⟪y, A⁻¹.toEuclideanLin y⟫_ℝ) +
        b * ((1 / 2 : ℝ) * ⟪y, B⁻¹.toEuclideanLin y⟫_ℝ) := by
  obtain rfl : a = 1 - b := by linarith
  have hle : ((1 - b) • A + b • B)⁻¹ ≤ (1 - b) • A⁻¹ + b • B⁻¹ :=
    hA.inv_one_sub_smul_add_smul_le hB ⟨hb, by linarith⟩
  have hinner := inner_toEuclideanLin_le_of_le hle y
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right] at hinner
  linarith

/-- For any vector `y : EuclideanSpace ℝ (Fin n)`, the matrix-fractional quadratic form
`A ↦ (1 / 2) * ⟨y, A⁻¹ y⟩` is convex on the cone of symmetric positive definite matrices. -/
theorem matrixFractional_convexOn_posDef {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.PosDef}
      (fun A ↦ (1 / 2 : ℝ) * ⟪y, A⁻¹.toEuclideanLin y⟫_ℝ) := by
  refine ⟨convex_posDef_cone n, fun A hA B hB a b ha hb hab ↦ ?_⟩
  simpa only [smul_eq_mul] using matrixFractional_step y hA hB ha hb hab

/-- The Gram matrix map `z ↦ gramMatrix M γ z` preserves affine combinations: for `a + b = 1`,
`gramMatrix M γ (a • z₁ + b • z₂) = a • gramMatrix M γ z₁ + b • gramMatrix M γ z₂`. -/
theorem gramMatrix_affine {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    gramMatrix M γ (a • z₁ + b • z₂) =
      a • gramMatrix M γ z₁ + b • gramMatrix M γ z₂ := by
  rw [gramMatrix_eq_one_add_gramLinPart, gramMatrix_eq_one_add_gramLinPart,
    gramMatrix_eq_one_add_gramLinPart, map_add, map_smul, map_smul, smul_add, smul_add]
  have hone :
      a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← add_smul, hab, one_smul]
  calc (1 : Matrix (Fin n) (Fin n) ℝ) + (a • gramLinPart M γ z₁ + b • gramLinPart M γ z₂)
      = (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • (1 : Matrix (Fin n) (Fin n) ℝ)) +
          (a • gramLinPart M γ z₁ + b • gramLinPart M γ z₂) := by rw [hone]
    _ = (a • (1 : Matrix (Fin n) (Fin n) ℝ) + a • gramLinPart M γ z₁) +
          (b • (1 : Matrix (Fin n) (Fin n) ℝ) + b • gramLinPart M γ z₂) := by abel

/-- For `γ > 0`, the closed-form in-sample loss `inSampleLoss M y γ` is convex on the
nonnegative orthant `nonnegOrthant m`. -/
theorem inSampleLoss_convexOn_nonnegOrthant {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (nonnegOrthant m) (inSampleLoss M y γ) := by
  refine ⟨convex_nonnegOrthant m, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  rw [inSampleLoss_def, inSampleLoss_def, inSampleLoss_def, gramMatrix_affine M γ z₁ z₂ hab]
  exact (matrixFractional_convexOn_posDef y).2
    (gramMatrix_posDef M hγ hz₁) (gramMatrix_posDef M hγ hz₂) ha hb hab

/-- For `γ > 0`, the closed-form in-sample loss `inSampleLoss M y γ` is convex on the unit
hypercube `unitCube m = [0, 1]^m`. -/
theorem proposition2_inSampleLoss_convexOn_unitCube {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (unitCube m) (inSampleLoss M y γ) :=
  (inSampleLoss_convexOn_nonnegOrthant M y hγ).subset
    (unitCube_subset_nonnegOrthant m) (convex_unitCube m)

/-- For `γ > 0` and `z ∈ nonnegOrthant m`, the closed-form in-sample loss `inSampleLoss M y γ z`
is nonnegative. -/
theorem inSampleLoss_nonneg {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ nonnegOrthant m) :
    0 ≤ inSampleLoss M y γ z := by
  rw [inSampleLoss_def]
  have hinner : 0 ≤ ⟪y, (gramMatrix M γ z)⁻¹.toEuclideanLin y⟫_ℝ :=
    posSemidef_inner_nonneg (gramMatrix_posDef M hγ hz).inv.posSemidef y
  positivity

open scoped MatrixOrder in
private lemma gramMatrix_le_of_coord_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {z₁ z₂ : EuclideanSpace ℝ (Fin m)}
    (hle : ∀ i : Fin m, z₁ i ≤ z₂ i) :
    gramMatrix M γ z₁ ≤ gramMatrix M γ z₂ := by
  rw [Matrix.le_iff, gramMatrix_sub_eq_gramLinPart]
  change (γ • ∑ i : Fin m,
      (z₂ - z₁) i • Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)).PosSemidef
  have hsum :
      (∑ i : Fin m,
        (z₂ - z₁) i • Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)).PosSemidef := by
    refine Finset.sum_induction _ (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
    have hrank1 : (Matrix.vecMulVec (fun r ↦ M r i) (fun r ↦ M r i)).PosSemidef := by
      simpa [Pi.star_def, star_trivial] using
        Matrix.posSemidef_vecMulVec_self_star (fun r ↦ M r i)
    have hdiff : 0 ≤ (z₂ - z₁) i := by
      simpa [PiLp.sub_apply] using sub_nonneg.mpr (hle i)
    exact hrank1.smul hdiff
  exact hsum.smul hγ.le

open scoped MatrixOrder in
private lemma inSampleLoss_antitone_step {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin m)} (hz₁ : z₁ ∈ nonnegOrthant m)
    (hle : ∀ i : Fin m, z₁ i ≤ z₂ i) :
    inSampleLoss M y γ z₂ ≤ inSampleLoss M y γ z₁ := by
  rw [inSampleLoss_def, inSampleLoss_def]
  have hinv : (gramMatrix M γ z₂)⁻¹ ≤ (gramMatrix M γ z₁)⁻¹ :=
    (gramMatrix_posDef M hγ hz₁).inv_le_inv (gramMatrix_le_of_coord_le M hγ hle)
  have hinner := inner_toEuclideanLin_le_of_le hinv y
  linarith

/-- For `γ > 0` and `z₁ ∈ nonnegOrthant m`, if `z₁ i ≤ z₂ i` for every coordinate `i`, then
`inSampleLoss M y γ z₂ ≤ inSampleLoss M y γ z₁` (coordinatewise antitonicity on the nonnegative
orthant). -/
theorem inSampleLoss_antitoneOn_nonnegOrthant {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin m)} (hz₁ : z₁ ∈ nonnegOrthant m)
    (hle : ∀ i : Fin m, z₁ i ≤ z₂ i) :
    inSampleLoss M y γ z₂ ≤ inSampleLoss M y γ z₁ :=
  inSampleLoss_antitone_step M y hγ hz₁ hle

/-- For `γ > 0` and `z ∈ nonnegOrthant m`, `inSampleLoss M y γ z` is bounded above by the null
model loss `(1 / 2) * ‖y‖ ^ 2`. -/
theorem inSampleLoss_le_half_norm_sq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ nonnegOrthant m) :
    inSampleLoss M y γ z ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ nonnegOrthant m := by
    rw [mem_nonnegOrthant_iff]
    intro i
    simp
  have hle : ∀ i : Fin m, (0 : EuclideanSpace ℝ (Fin m)) i ≤ z i := fun i ↦ by
    simpa using mem_nonnegOrthant_iff.mp hz i
  simpa only [inSampleLoss_zero] using inSampleLoss_antitoneOn_nonnegOrthant M y hγ h0 hle

end ConvexityAndBounds

/-! ### Part 2: Exact Fréchet Gradient, Second-Order Remainder, and Cutting-Plane Validity -/

section GradientAndCuttingPlanes

open PaperLib.Optimization.FirstOrder

private def quadFormLinear {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun B := (1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ
  map_add' B₁ B₂ := by
    rw [map_add, LinearMap.add_apply, inner_add_right, mul_add]
  map_smul' c B := by
    rw [map_smul, LinearMap.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]
    ring

open scoped Matrix.Norms.Operator in
private lemma hasFDerivAt_inSampleLoss_of_isUnit {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {z : EuclideanSpace ℝ (Fin m)}
    (hunit : IsUnit (gramMatrix M γ z)) :
    HasFDerivAt (inSampleLoss M y γ) (innerSL ℝ (inSampleLossGrad M y γ z)) z := by
  set A := gramMatrix M γ z
  set Lgram : EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (gramLinPart M γ).toContinuousLinearMap
  set Q : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (quadFormLinear y).toContinuousLinearMap
  have hgram : HasFDerivAt (gramMatrix M γ) Lgram z := by
    have hfun : gramMatrix M γ = fun x ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + Lgram x := by
      ext x r s
      rw [gramMatrix_eq_one_add_gramLinPart]
      rfl
    rw [hfun]
    exact Lgram.hasFDerivAt.const_add (1 : Matrix (Fin n) (Fin n) ℝ)
  have hinv : HasFDerivAt (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹) A := by
    obtain ⟨u, hu⟩ := hunit
    have hinv_eq : (Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
        Ring.inverse := funext Matrix.nonsing_inv_eq_ringInverse
    rw [hinv_eq, ← hu, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcomp :
      HasFDerivAt (fun x ↦ Q (gramMatrix M γ x)⁻¹)
        (Q.comp ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹).comp
          Lgram)) z :=
    (Q.hasFDerivAt.comp A hinv).comp z hgram
  have hfun_eq : (fun x ↦ Q (gramMatrix M γ x)⁻¹) = inSampleLoss M y γ := by
    funext x
    rw [inSampleLoss_def]
    rfl
  have hderiv_eq :
      Q.comp ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) A⁻¹ A⁻¹).comp
        Lgram) = innerSL ℝ (inSampleLossGrad M y γ z) := by
    ext h
    simp only [innerSL_apply_apply]
    change (1 / 2 : ℝ) * ⟪y, (-(A⁻¹ * gramLinPart M γ h * A⁻¹)).toEuclideanLin y⟫_ℝ =
      ⟪inSampleLossGrad M y γ z, h⟫_ℝ
    rw [map_neg, LinearMap.neg_apply, inner_neg_right, inner_inSampleLossGrad_eq]
    ring
  rwa [hfun_eq, hderiv_eq] at hcomp

/-- At any point `z` where `gramMatrix M γ z` is invertible, `inSampleLoss M y γ` has Fréchet
gradient `inSampleLossGrad M y γ z`. -/
theorem hasGradientAt_inSampleLoss_of_isUnit {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {z : EuclideanSpace ℝ (Fin m)}
    (hunit : IsUnit (gramMatrix M γ z)) :
    HasGradientAt (inSampleLoss M y γ) (inSampleLossGrad M y γ z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_inSampleLoss_of_isUnit M y γ hunit)

/-- For `γ > 0` and any `z ∈ nonnegOrthant m`, `inSampleLoss M y γ` has Fréchet gradient
`inSampleLossGrad M y γ z`. -/
theorem hasGradientAt_inSampleLoss {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ nonnegOrthant m) :
    HasGradientAt (inSampleLoss M y γ) (inSampleLossGrad M y γ z) z :=
  hasGradientAt_inSampleLoss_of_isUnit M y γ (gramMatrix_isUnit M hγ hz)

/-- For `γ ≥ 0`, every coordinate of the gradient `inSampleLossGrad M y γ z` is nonpositive. -/
theorem inSampleLossGrad_nonpos {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    inSampleLossGrad M y γ z i ≤ 0 := by
  rw [inSampleLossGrad_apply]
  have hsq : 0 ≤ (⟪colVec M i, (gramMatrix M γ z)⁻¹.toEuclideanLin y⟫_ℝ) ^ 2 := sq_nonneg _
  nlinarith

/-- Exact algebraic second-order remainder identity between `inSampleLoss M y γ z` and its linear
cutting-plane approximation at `z₀`, assuming invertibility of both Gram matrices. -/
theorem inSampleLoss_sub_cuttingPlaneVal_eq_of_isUnit {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) {z₀ z : EuclideanSpace ℝ (Fin m)}
    (hA : IsUnit (gramMatrix M γ z₀)) (hB : IsUnit (gramMatrix M γ z)) :
    inSampleLoss M y γ z - cuttingPlaneVal M y γ z₀ z =
      (1 / 2 : ℝ) *
        ⟪(gramMatrix M γ z - gramMatrix M γ z₀).toEuclideanLin
            ((gramMatrix M γ z₀)⁻¹.toEuclideanLin y),
          (gramMatrix M γ z)⁻¹.toEuclideanLin
            ((gramMatrix M γ z - gramMatrix M γ z₀).toEuclideanLin
              ((gramMatrix M γ z₀)⁻¹.toEuclideanLin y))⟫_ℝ := by
  set A := gramMatrix M γ z₀
  set B := gramMatrix M γ z
  set ΔA := B - A
  have hAinvH : A⁻¹.IsHermitian := (gramMatrix_isHermitian M γ z₀).inv
  have hΔH : ΔA.IsHermitian :=
    (gramMatrix_isHermitian M γ z).sub (gramMatrix_isHermitian M γ z₀)
  have hgrad :
      ⟪inSampleLossGrad M y γ z₀, z - z₀⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪y, (A⁻¹ * ΔA * A⁻¹).toEuclideanLin y⟫_ℝ := by
    rw [inner_inSampleLossGrad_eq, ← gramMatrix_sub_eq_gramLinPart]
  have hid : B⁻¹ - A⁻¹ + A⁻¹ * ΔA * A⁻¹ = A⁻¹ * ΔA * B⁻¹ * ΔA * A⁻¹ :=
    inv_sub_inv_add_linear_eq hA hB
  have hlhs :
      inSampleLoss M y γ z - cuttingPlaneVal M y γ z₀ z =
        (1 / 2 : ℝ) * ⟪y, (B⁻¹ - A⁻¹ + A⁻¹ * ΔA * A⁻¹).toEuclideanLin y⟫_ℝ := by
    rw [cuttingPlaneVal_def, inSampleLoss_def, inSampleLoss_def, hgrad, map_add,
      LinearMap.add_apply, map_sub, LinearMap.sub_apply, inner_add_right, inner_sub_right]
    ring
  rw [hlhs, hid]
  congr 1
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply, ← inner_toEuclideanLin_hermitian hAinvH,
    ← inner_toEuclideanLin_hermitian hΔH]

/-- Exact second-order remainder identity on the nonnegative orthant: for `γ > 0` and
`z₀, z ∈ nonnegOrthant m`, `inSampleLoss M y γ z - cuttingPlaneVal M y γ z₀ z` equals the
nonnegative quadratic form `(1 / 2) * ⟨v, A(z)⁻¹ v⟩` where `v = (A(z) - A(z₀)) A(z₀)⁻¹ y`. -/
theorem inSampleLoss_sub_cuttingPlaneVal_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z₀ z : EuclideanSpace ℝ (Fin m)} (hz₀ : z₀ ∈ nonnegOrthant m)
    (hz : z ∈ nonnegOrthant m) :
    inSampleLoss M y γ z - cuttingPlaneVal M y γ z₀ z =
      (1 / 2 : ℝ) *
        ⟪(gramMatrix M γ z - gramMatrix M γ z₀).toEuclideanLin
            ((gramMatrix M γ z₀)⁻¹.toEuclideanLin y),
          (gramMatrix M γ z)⁻¹.toEuclideanLin
            ((gramMatrix M γ z - gramMatrix M γ z₀).toEuclideanLin
              ((gramMatrix M γ z₀)⁻¹.toEuclideanLin y))⟫_ℝ :=
  inSampleLoss_sub_cuttingPlaneVal_eq_of_isUnit M y γ
    (gramMatrix_isUnit M hγ hz₀) (gramMatrix_isUnit M hγ hz)

/-- First-order cutting-plane validity (supporting hyperplane inequality): for `γ > 0` and
`z₀, z ∈ nonnegOrthant m`, `cuttingPlaneVal M y γ z₀ z ≤ inSampleLoss M y γ z`. -/
theorem cuttingPlaneVal_le_inSampleLoss {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z₀ z : EuclideanSpace ℝ (Fin m)} (hz₀ : z₀ ∈ nonnegOrthant m)
    (hz : z ∈ nonnegOrthant m) :
    cuttingPlaneVal M y γ z₀ z ≤ inSampleLoss M y γ z := by
  rw [cuttingPlaneVal_def]
  exact (convexOn_iff_tangent_le_of_hasGradientAt (convex_nonnegOrthant m)
    (fun x hx ↦ hasGradientAt_inSampleLoss M y hγ hx)).mp
    (inSampleLoss_convexOn_nonnegOrthant M y hγ) z₀ hz₀ z hz

/-- Validity of the piecewise-linear outer approximation: for `γ > 0`, any nonempty finite set
`S ⊆ nonnegOrthant m`, and any `z ∈ nonnegOrthant m`,
`cuttingPlaneApprox M y γ S hS z ≤ inSampleLoss M y γ z`. -/
theorem cuttingPlaneApprox_le_inSampleLoss {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {S : Finset (EuclideanSpace ℝ (Fin m))} (hS : S.Nonempty)
    (hS_nonneg : ∀ c ∈ S, c ∈ nonnegOrthant m)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ nonnegOrthant m) :
    cuttingPlaneApprox M y γ S hS z ≤ inSampleLoss M y γ z :=
  (cuttingPlaneApprox_le_iff M y γ hS).mpr fun c hc ↦
    cuttingPlaneVal_le_inSampleLoss M y hγ (hS_nonneg c hc) hz

/-- Efficient Woodbury gradient evaluation: for `γ > 0` and a binary selection vector `z`, the
`i`-th coordinate of `inSampleLossGrad M y γ z` equals `-(γ / 2) * ⟨M_i, y - M w*(z)⟩²`. -/
theorem inSampleLossGrad_woodbury_eval {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {z : EuclideanSpace ℝ (Fin m)} (hz : isBinaryVec z) (i : Fin m) :
    inSampleLossGrad M y γ z i =
      -(γ / 2) * (⟪colVec M i, y - M.toEuclideanLin (ridgeOptWeights M y γ z)⟫_ℝ) ^ 2 := by
  rw [inSampleLossGrad_apply, gramMatrix_inv_mulVec_eq_residual M y hγ hz]

end GradientAndCuttingPlanes

end

end Papers.arxiv_2506_08030
