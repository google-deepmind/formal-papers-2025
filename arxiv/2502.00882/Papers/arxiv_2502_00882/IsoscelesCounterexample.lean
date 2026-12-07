module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "Worth
   Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing",
   arXiv:2502.00882 (v3), https://arxiv.org/abs/2502.00882v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00882.ReBlocK
public import Papers.arxiv_2502_00882.UniformRBK

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Isosceles Triangle Counterexample for RBK-U and Regularized Recovery (`prop:rbk_fail`,
  `thm:no-go`)

This module formalizes Example 3.3 / Theorem 3.4 (`prop:rbk_fail` / `thm:no-go`,
`reblock_article.tex` lines 262–284) and the Section 5 ReBlocK Isosceles Corollary
(`reblock_article.tex` lines 471–477) from Goldshlager, Hu, and Lin (`arXiv:2502.00882v3`):

1. **Isosceles family and ordinary least squares (`eq:isosceles`)**: for `ε > 0`, the `3 × 2`
   system `(isoscelesMat ε, isoscelesRhs ε)` satisfies `Aᵀ A = diag(2, 1 + 2 ε^4)`,
   `x^*(ε) = (1, 2 ε^3 / (1 + 2 ε^4))`, `r(ε) = (-2 ε^3 / (1 + 2 ε^4), ε / (1 + 2 ε^4),
   -ε / (1 + 2 ε^4))`, `κ(A(ε)) → √2`, and `‖r(ε)‖ → 0` as `ε → 0⁺`.
2. **RBK-U triangle centroid and fourfold divergence (`prop:rbk_fail` / `thm:no-go`)**: for block
   size `k = 2` and uniform subset sampling `ρ = U(3, 2)`, the three `2 × 2` blocks solve to the
   isosceles triangle vertices `(1, 1 / ε)`, `(1 - ε, 0)`, and `(1 + ε, 0)`, placing the weighted
   least-squares target at the centroid `x^{(ρ)}(ε) = (1, 1 / (3 ε))`. As `ε → 0⁺`,
   `κ(W̄(ε)) → ∞`, `‖r^{(ρ)}(ε)‖ → ∞`, `‖x^{(ρ)}(ε) - x^*(ε)‖ → ∞`, and `V(ε) → ∞`.
3. **Section 5 ReBlocK Isosceles Corollary (`cor:reblock_isosceles`)**: for any fixed
   regularization parameter `λ > 0`, `maxRowNormSq (isoscelesMat ε) ≤ max 1 (1 + ε ^ 4)` stays
   bounded as `ε → 0⁺`, so `reblock_unconditional_bounds` forces `‖r^{(ρ)}(ε)‖ → 0`,
   `‖x^{(ρ)}(ε) - x^*(ε)‖ → 0`, and `reblockLimitVar lam (by decide) (isoscelesMat ε)
   (isoscelesRhs ε) → 0` as `ε → 0⁺`.

## Main declarations

* `Papers.arxiv_2502_00882.isoscelesMat`,
  `Papers.arxiv_2502_00882.isoscelesRhs`: single-parameter `3 × 2` isosceles counterexample
  system (`eq:isosceles`).
* `Papers.arxiv_2502_00882.tendsto_isoscelesMat_pinvL2CondNumber`,
  `Papers.arxiv_2502_00882.tendsto_isosceles_weightedResidual_one`: well-conditioning and
  asymptotic consistency as `ε → 0⁺`.
* `Papers.arxiv_2502_00882.isosceles_rbk_weightedLSSol_eq`,
  `Papers.arxiv_2502_00882.tendsto_isosceles_rbk_weightCondNumber`,
  `Papers.arxiv_2502_00882.tendsto_isosceles_rbk_weightedResidual_norm`,
  `Papers.arxiv_2502_00882.tendsto_isosceles_rbk_bias_norm`,
  `Papers.arxiv_2502_00882.tendsto_isosceles_rbk_stepVariance`,
  `Papers.arxiv_2502_00882.isosceles_rbk_no_go`: exact centroid solution and fourfold RBK-U
  divergence (`prop:rbk_fail` / `thm:no-go`).
* `Papers.arxiv_2502_00882.tendsto_isosceles_reblock_weightedResidual_norm`,
  `Papers.arxiv_2502_00882.tendsto_isosceles_reblock_bias_norm`,
  `Papers.arxiv_2502_00882.tendsto_isosceles_reblock_limitVar`,
  `Papers.arxiv_2502_00882.isosceles_reblock_corollary`: Section 5 ReBlocK-U recovery corollary.

## Source correspondence

* `reblock_article.tex`: Section 3 (`\label{eq:isosceles}`, lines 262–284) and Section 5
  (ReBlocK isosceles
  corollary, lines 471–477), `arXiv:2502.00882v3`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix
open scoped BigOperators MatrixOrder InnerProductSpace RealInnerProductSpace Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00882

/-! ### 1. Isosceles family definitions and ordinary least-squares analysis (`eq:isosceles`) -/

section IsoscelesOLS

/-- Isosceles counterexample matrix `A(ε) ∈ ℝ^{3 × 2}`. -/
def isoscelesMat (ε : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => ε ^ 2
    | 2, 0 => 1
    | 2, 1 => -(ε ^ 2)

/-- Definitional expansion of `isoscelesMat`. -/
theorem isoscelesMat_def (ε : ℝ) :
    isoscelesMat ε = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => ε ^ 2
      | 2, 0 => 1
      | 2, 1 => -(ε ^ 2) := by rfl

/-- Entrywise evaluation of `isoscelesMat`. -/
@[simp] theorem isoscelesMat_apply (ε : ℝ) (i : Fin 3) (j : Fin 2) :
    isoscelesMat ε i j = match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => ε ^ 2
      | 2, 0 => 1
      | 2, 1 => -(ε ^ 2) := by rfl

/-- Isosceles counterexample right-hand side `b(ε) ∈ ℝ^3`. -/
def isoscelesRhs (ε : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => 0
    | 1 => 1 + ε
    | 2 => 1 - ε

/-- Definitional expansion of `isoscelesRhs`. -/
theorem isoscelesRhs_def (ε : ℝ) :
    isoscelesRhs ε = WithLp.toLp 2 fun i ↦ match i with
      | 0 => 0
      | 1 => 1 + ε
      | 2 => 1 - ε := by rfl

/-- Entrywise evaluation of `isoscelesRhs`. -/
@[simp] theorem isoscelesRhs_apply (ε : ℝ) (i : Fin 3) :
    (isoscelesRhs ε) i = match i with
      | 0 => 0
      | 1 => 1 + ε
      | 2 => 1 - ε := by rfl

/-- Uniform `2`-block sampling law `ρ = U(3, 2)`. -/
def isoscelesSketchPMF : PMF (Matrix (Fin 3) (Fin 2) ℝ) :=
  Matrix.uniformSubsetSketchPMF 3 2 (by decide)

/-- Definitional expansion of `isoscelesSketchPMF`. -/
theorem isoscelesSketchPMF_def :
    isoscelesSketchPMF = Matrix.uniformSubsetSketchPMF 3 2 (by decide) := by rfl

/-- Column-selection matrix `S_s ∈ ℝ^{3 × 2}` for a `2`-element row subset `s ⊆ Fin 3`. -/
def isoscelesSel (s : Finset (Fin 3)) (hs : s.card = 2) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.colSelectMatrix (Fin 3) (s.orderEmbOfFin hs).toEmbedding

/-- Normal matrix `A(ε)ᵀ A(ε) = diag(2, 1 + 2 ε^4)` for `eq:isosceles`. -/
theorem isoscelesMat_transpose_mul_self (ε : ℝ) :
    (isoscelesMat ε)ᵀ * isoscelesMat ε = Matrix.diagonal ![2, 1 + 2 * ε ^ 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma one_add_two_pow_four_pos (ε : ℝ) : 0 < 1 + 2 * ε ^ 4 := by
  have h : 0 ≤ ε ^ 4 := by positivity
  linarith

/-- Explicit Moore–Penrose pseudoinverse `A(ε)⁺ = diag(1/2, (1 + 2 ε^4)⁻¹) A(ε)ᵀ`. -/
theorem isoscelesMat_pinv (ε : ℝ) :
    (isoscelesMat ε).pinv =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (1 + 2 * ε ^ 4)⁻¹] * (isoscelesMat ε)ᵀ := by
  have hd : 1 + 2 * ε ^ 4 ≠ 0 := (one_add_two_pow_four_pos ε).ne'
  have hpos : ∀ i : Fin 2, 0 < (![2, 1 + 2 * ε ^ 4] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · norm_num
    · exact one_add_two_pow_four_pos ε
  have hpd : ((isoscelesMat ε)ᵀ * isoscelesMat ε).PosDef := by
    rw [isoscelesMat_transpose_mul_self]
    exact Matrix.PosDef.diagonal hpos
  have hunit : IsUnit ((isoscelesMat ε)ᵀ * isoscelesMat ε) := hpd.isUnit
  have hinj : Function.Injective (isoscelesMat ε).mulVec := by
    intro u v huv
    have h0 : ((isoscelesMat ε)ᵀ * isoscelesMat ε) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv, sub_self]
    have h1 := congrArg (((isoscelesMat ε)ᵀ * isoscelesMat ε)⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact sub_eq_zero.mp h1
  have hinv : ((isoscelesMat ε)ᵀ * isoscelesMat ε)⁻¹ =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (1 + 2 * ε ^ 4)⁻¹] := by
    rw [isoscelesMat_transpose_mul_self]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; field_simp [hd]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hinv] using
    Matrix.pinv_eq_of_mulVec_injective hinj

/-- Exact ordinary least-squares solution `x^*(ε) = A(ε)⁺ b(ε) = (1, 2 ε^3 / (1 + 2 ε^4))`. -/
theorem isosceles_lsSol_eq (ε : ℝ) :
    ((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε) =
      WithLp.toLp 2 ![1, 2 * ε ^ 3 / (1 + 2 * ε ^ 4)] := by
  have hd : 1 + 2 * ε ^ 4 ≠ 0 := (one_add_two_pow_four_pos ε).ne'
  rw [isoscelesMat_pinv]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    field_simp [hd] <;>
    ring

/-- Exact ordinary least-squares residual `r(ε) = b(ε) - A(ε) x^*(ε)`. -/
theorem isosceles_lsResidual_eq (ε : ℝ) :
    isoscelesRhs ε -
        (isoscelesMat ε).toEuclideanLin (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε)) =
      WithLp.toLp 2 ![-(2 * ε ^ 3 / (1 + 2 * ε ^ 4)), ε / (1 + 2 * ε ^ 4),
        -(ε / (1 + 2 * ε ^ 4))] := by
  have hd : 1 + 2 * ε ^ 4 ≠ 0 := (one_add_two_pow_four_pos ε).ne'
  rw [isosceles_lsSol_eq]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    field_simp [hd] <;>
    ring

/-- With unit weight matrix `Wbar = 1`, `weightedResidual` coincides with `r(ε)`. -/
theorem isosceles_weightedResidual_one_eq (ε : ℝ) :
    weightedResidual (isoscelesMat ε) (isoscelesRhs ε) 1 =
      WithLp.toLp 2 ![-(2 * ε ^ 3 / (1 + 2 * ε ^ 4)), ε / (1 + 2 * ε ^ 4),
        -(ε / (1 + 2 * ε ^ 4))] := by
  rw [weightedResidual_def, weightedLSSol_def, CFC.sqrt_one, Matrix.one_mul,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, ← isosceles_lsResidual_eq]

/-- Upper bound `‖r(ε)‖ ^ 2 ≤ 6 * ε ^ 2` for `|ε| ≤ 1`. -/
theorem isosceles_lsResidual_norm_sq_le {ε : ℝ} (hε : |ε| ≤ 1) :
    ‖isoscelesRhs ε -
      (isoscelesMat ε).toEuclideanLin
        (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2 ≤ 6 * ε ^ 2 := by
  have hd_ge : 1 ≤ 1 + 2 * ε ^ 4 := by
    have : 0 ≤ ε ^ 4 := by positivity
    linarith
  have hd_pos : 0 < 1 + 2 * ε ^ 4 := by linarith
  have hε4 : ε ^ 4 ≤ 1 := by
    have h1 : |ε| ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg ε) hε 4
    rw [(by decide : Even 4).pow_abs, one_pow] at h1
    exact h1
  rw [isosceles_lsResidual_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  change (-(2 * ε ^ 3 / (1 + 2 * ε ^ 4))) ^ 2 + (ε / (1 + 2 * ε ^ 4)) ^ 2 +
    (-(ε / (1 + 2 * ε ^ 4))) ^ 2 ≤ 6 * ε ^ 2
  have hsq_eq :
      (-(2 * ε ^ 3 / (1 + 2 * ε ^ 4))) ^ 2 + (ε / (1 + 2 * ε ^ 4)) ^ 2 +
        (-(ε / (1 + 2 * ε ^ 4))) ^ 2 =
      (4 * ε ^ 4 + 2) * ε ^ 2 / (1 + 2 * ε ^ 4) ^ 2 := by
    field_simp [hd_pos.ne']; ring
  rw [hsq_eq]
  have hden : 1 ≤ (1 + 2 * ε ^ 4) ^ 2 := one_le_pow₀ hd_ge
  have hnum : (4 * ε ^ 4 + 2) * ε ^ 2 ≤ (6 * ε ^ 2) * (1 + 2 * ε ^ 4) ^ 2 := by
    nlinarith [sq_nonneg ε]
  exact (div_le_iff₀ (sq_pos_of_pos hd_pos)).mpr hnum

/-- Asymptotic consistency: `‖r(ε)‖ → 0` as `ε → 0⁺`. -/
theorem tendsto_isosceles_weightedResidual_one :
    Tendsto (fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε) 1‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hsq : Tendsto (fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε) 1‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun ε : ℝ ↦ 6 * ε ^ 2)
      tendsto_const_nhds ?_ ?_ ?_
    · have hcont : Continuous (fun ε : ℝ ↦ 6 * ε ^ 2) := by continuity
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · exact Eventually.of_forall fun _ ↦ sq_nonneg _
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      have habs : |ε| ≤ 1 := abs_le.mpr ⟨by linarith [hε.1], hε.2⟩
      rw [weightedResidual_def, weightedLSSol_def, CFC.sqrt_one, Matrix.one_mul,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      exact isosceles_lsResidual_norm_sq_le habs
  simpa using hsq.sqrt

/-- Exact spectral norm `‖isoscelesMat ε‖ = √2` whenever `1 + 2 * ε ^ 4 ≤ 2`. -/
theorem isoscelesMat_l2_opNorm_eq {ε : ℝ} (hε : 1 + 2 * ε ^ 4 ≤ 2) :
    ‖isoscelesMat ε‖ = Real.sqrt 2 := by
  have hd_pos : 0 < 1 + 2 * ε ^ 4 := one_add_two_pow_four_pos ε
  have hdiag_norm : ‖(![2, 1 + 2 * ε ^ 4] : Fin 2 → ℝ)‖ = 2 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      fin_cases i
      · simp
      · simp [Real.norm_of_nonneg hd_pos.le, hε]
    · have h0 := norm_le_pi_norm (![2, 1 + 2 * ε ^ 4] : Fin 2 → ℝ) 0
      simpa using h0
  have hsq : ‖isoscelesMat ε‖ * ‖isoscelesMat ε‖ = 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_eq_transpose_of_trivial,
      isoscelesMat_transpose_mul_self, Matrix.l2_opNorm_diagonal, hdiag_norm]
  rw [← sq] at hsq
  calc ‖isoscelesMat ε‖ = Real.sqrt (‖isoscelesMat ε‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt 2 := by rw [hsq]

/-- Exact pseudoinverse spectral norm `‖(isoscelesMat ε).pinv‖ = √((1 + 2 * ε ^ 4)⁻¹)`
whenever `1 + 2 * ε ^ 4 ≤ 2`. -/
theorem isoscelesMat_pinv_l2_opNorm_eq {ε : ℝ} (hε : 1 + 2 * ε ^ 4 ≤ 2) :
    ‖(isoscelesMat ε).pinv‖ = Real.sqrt ((1 + 2 * ε ^ 4)⁻¹) := by
  have hd_pos : 0 < 1 + 2 * ε ^ 4 := one_add_two_pow_four_pos ε
  have hinv_le : (2 : ℝ)⁻¹ ≤ (1 + 2 * ε ^ 4)⁻¹ := inv_anti₀ hd_pos hε
  have hgram : (isoscelesMat ε).pinv * (isoscelesMat ε).pinvᵀ =
      Matrix.diagonal ![(2 : ℝ)⁻¹, (1 + 2 * ε ^ 4)⁻¹] := by
    rw [isoscelesMat_pinv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (isoscelesMat ε)ᵀ (isoscelesMat ε), isoscelesMat_transpose_mul_self]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; field_simp [hd_pos.ne']
  have hdiag_norm : ‖(![(2 : ℝ)⁻¹, (1 + 2 * ε ^ 4)⁻¹] : Fin 2 → ℝ)‖ = (1 + 2 * ε ^ 4)⁻¹ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hd_pos.le)).mpr fun i ↦ ?_
      fin_cases i
      · simp [hinv_le]
      · simp [Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
    · have h1 := norm_le_pi_norm (![(2 : ℝ)⁻¹, (1 + 2 * ε ^ 4)⁻¹] : Fin 2 → ℝ) 1
      simpa [Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)] using h1
  have hsq : ‖(isoscelesMat ε).pinv‖ * ‖(isoscelesMat ε).pinv‖ = (1 + 2 * ε ^ 4)⁻¹ := by
    rw [← Matrix.l2_opNorm_conjTranspose, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      hgram, Matrix.l2_opNorm_diagonal, hdiag_norm]
  rw [← sq] at hsq
  calc ‖(isoscelesMat ε).pinv‖
      = Real.sqrt (‖(isoscelesMat ε).pinv‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((1 + 2 * ε ^ 4)⁻¹) := by rw [hsq]

/-- Exact Euclidean condition number `κ(A(ε)) = √(2 / (1 + 2 ε^4))` for `1 + 2 ε^4 ≤ 2`. -/
theorem isoscelesMat_pinvL2CondNumber_eq {ε : ℝ} (hε : 1 + 2 * ε ^ 4 ≤ 2) :
    Matrix.pinvL2CondNumber (isoscelesMat ε) = Real.sqrt (2 / (1 + 2 * ε ^ 4)) := by
  rw [Matrix.pinvL2CondNumber_def, isoscelesMat_l2_opNorm_eq hε, isoscelesMat_pinv_l2_opNorm_eq hε,
    ← Real.sqrt_mul (by norm_num), div_eq_mul_inv]

/-- Well-conditioning in the small-`ε` limit: `κ(A(ε)) → √2` as `ε → 0⁺`. -/
theorem tendsto_isoscelesMat_pinvL2CondNumber :
    Tendsto (fun ε ↦ Matrix.pinvL2CondNumber (isoscelesMat ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 2)) := by
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Matrix.pinvL2CondNumber (isoscelesMat ε) = Real.sqrt (2 / (1 + 2 * ε ^ 4)) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    apply isoscelesMat_pinvL2CondNumber_eq
    have h1 : ε ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hε.1.le hε.2 4
    linarith
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hcont : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (2 / (1 + 2 * ε ^ 4))) 0 :=
    (continuousAt_const.div (by fun_prop) (by norm_num)).sqrt
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end IsoscelesOLS

/-! ### 2. Block enumeration and exact RBK-U centroid solution (`prop:rbk_fail`) -/

section IsoscelesRBKCentroid

private lemma finset_three_card_two_cases (s : Finset (Fin 3)) (hs : s.card = 2) :
    s = {1, 2} ∨ s = {0, 2} ∨ s = {0, 1} := by
  by_cases h0 : (0 : Fin 3) ∈ s <;> by_cases h1 : (1 : Fin 3) ∈ s <;> by_cases h2 : (2 : Fin 3) ∈ s
  · have huniv : s = Finset.univ := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    subst huniv; simp at hs
  · right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · exfalso
    have hs1 : s = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hs1; simp at hs
  · left; ext x; fin_cases x <;> simp [h0, h1, h2]
  · exfalso
    have hs1 : s = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hs1; simp at hs
  · exfalso
    have hs1 : s = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hs1; simp at hs
  · exfalso
    have hs0 : s = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    subst hs0; simp at hs

private lemma orderEmb_s0_vals (hs : ({1, 2} : Finset (Fin 3)).card = 2) :
    (({1, 2} : Finset (Fin 3)).orderEmbOfFin hs) 0 = 1 ∧
      (({1, 2} : Finset (Fin 3)).orderEmbOfFin hs) 1 = 2 := by
  let ι := ({1, 2} : Finset (Fin 3)).orderEmbOfFin hs
  have hm0 : ι 0 ∈ ({1, 2} : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ hs 0
  have hm1 : ι 1 ∈ ({1, 2} : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ hs 1
  have hlt : ι 0 < ι 1 := ι.strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;>
    simp [ι, h0, h1] at hlt ⊢

private lemma orderEmb_s1_vals (hs : ({0, 2} : Finset (Fin 3)).card = 2) :
    (({0, 2} : Finset (Fin 3)).orderEmbOfFin hs) 0 = 0 ∧
      (({0, 2} : Finset (Fin 3)).orderEmbOfFin hs) 1 = 2 := by
  let ι := ({0, 2} : Finset (Fin 3)).orderEmbOfFin hs
  have hm0 : ι 0 ∈ ({0, 2} : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ hs 0
  have hm1 : ι 1 ∈ ({0, 2} : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ hs 1
  have hlt : ι 0 < ι 1 := ι.strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;>
    simp [ι, h0, h1] at hlt ⊢

private lemma orderEmb_s2_vals (hs : ({0, 1} : Finset (Fin 3)).card = 2) :
    (({0, 1} : Finset (Fin 3)).orderEmbOfFin hs) 0 = 0 ∧
      (({0, 1} : Finset (Fin 3)).orderEmbOfFin hs) 1 = 1 := by
  let ι := ({0, 1} : Finset (Fin 3)).orderEmbOfFin hs
  have hm0 : ι 0 ∈ ({0, 1} : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ hs 0
  have hm1 : ι 1 ∈ ({0, 1} : Finset (Fin 3)) := Finset.orderEmbOfFin_mem _ hs 1
  have hlt : ι 0 < ι 1 := ι.strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;>
    simp [ι, h0, h1] at hlt ⊢

private noncomputable def isoscelesBlockInv0 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 1 / (2 * ε ^ 2)
    | 1, 1 => -(1 / (2 * ε ^ 2))

private noncomputable def isoscelesBlockInv1 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ε ^ 2
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

private noncomputable def isoscelesBlockInv2 (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(ε ^ 2)
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

private lemma isosceles_block0_inv {ε : ℝ} (hε : ε ≠ 0) :
    let S₀ := isoscelesSel {1, 2} (by decide)
    let X₀ := S₀ᵀ * isoscelesMat ε
    X₀ * isoscelesBlockInv0 ε = 1 ∧ isoscelesBlockInv0 ε * X₀ = 1 ∧
      X₀.pinv = isoscelesBlockInv0 ε ∧
      rbkMassMatrix 2 2 X₀ = (isoscelesBlockInv0 ε)ᵀ * isoscelesBlockInv0 ε := by
  intro S₀ X₀
  have hvals := orderEmb_s0_vals (by decide : ({1, 2} : Finset (Fin 3)).card = 2)
  have hX₀ : X₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => ε ^ 2
      | 1, 0 => 1
      | 1, 1 => -(ε ^ 2) := by
    ext i j
    simp only [X₀, S₀, isoscelesSel, Matrix.transpose_colSelectMatrix_mul,
      Matrix.rowSubmatrix_apply, RelEmbedding.coe_toEmbedding]
    fin_cases i <;> fin_cases j <;> simp [hvals.1, hvals.2]
  have hR : X₀ * isoscelesBlockInv0 ε = 1 := by
    rw [hX₀]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isoscelesBlockInv0, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hε] <;> ring
  have hL : isoscelesBlockInv0 ε * X₀ = 1 := by
    rw [hX₀]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isoscelesBlockInv0, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hε] <;> ring
  have hu : IsUnit X₀ :=
    ⟨⟨X₀, isoscelesBlockInv0 ε, hR, hL⟩, rfl⟩
  have hpinv : X₀.pinv = isoscelesBlockInv0 ε := by
    rw [hu.pinv_eq_inv]
    exact Matrix.inv_eq_right_inv hR
  have hM : rbkMassMatrix 2 2 X₀ = (isoscelesBlockInv0 ε)ᵀ * isoscelesBlockInv0 ε := by
    have htr : X₀ᵀ * (isoscelesBlockInv0 ε)ᵀ = (isoscelesBlockInv0 ε * X₀)ᵀ :=
      (Matrix.transpose_mul _ _).symm
    have hprodR : (X₀ * X₀ᵀ) * ((isoscelesBlockInv0 ε)ᵀ * isoscelesBlockInv0 ε) = 1 := by
      calc (X₀ * X₀ᵀ) * ((isoscelesBlockInv0 ε)ᵀ * isoscelesBlockInv0 ε)
          = X₀ * (X₀ᵀ * (isoscelesBlockInv0 ε)ᵀ) * isoscelesBlockInv0 ε := by
              simp only [Matrix.mul_assoc]
        _ = X₀ * (isoscelesBlockInv0 ε * X₀)ᵀ * isoscelesBlockInv0 ε := by rw [htr]
        _ = 1 := by rw [hL, Matrix.transpose_one, Matrix.mul_one, hR]
    have htrL : (isoscelesBlockInv0 ε)ᵀ * X₀ᵀ = (X₀ * isoscelesBlockInv0 ε)ᵀ :=
      (Matrix.transpose_mul _ _).symm
    have hprodL : ((isoscelesBlockInv0 ε)ᵀ * isoscelesBlockInv0 ε) * (X₀ * X₀ᵀ) = 1 := by
      calc ((isoscelesBlockInv0 ε)ᵀ * isoscelesBlockInv0 ε) * (X₀ * X₀ᵀ)
          = (isoscelesBlockInv0 ε)ᵀ * (isoscelesBlockInv0 ε * X₀) * X₀ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (isoscelesBlockInv0 ε)ᵀ * X₀ᵀ := by rw [hL, Matrix.mul_one]
        _ = 1 := by rw [htrL, hR, Matrix.transpose_one]
    have huG : IsUnit (X₀ * X₀ᵀ) :=
      ⟨⟨X₀ * X₀ᵀ, (isoscelesBlockInv0 ε)ᵀ * isoscelesBlockInv0 ε, hprodR, hprodL⟩, rfl⟩
    rw [rbkMassMatrix_def, huG.pinv_eq_inv]
    exact Matrix.inv_eq_right_inv hprodR
  exact ⟨hR, hL, hpinv, hM⟩

private lemma isosceles_block1_inv (ε : ℝ) :
    let S₁ := isoscelesSel {0, 2} (by decide)
    let X₁ := S₁ᵀ * isoscelesMat ε
    X₁ * isoscelesBlockInv1 ε = 1 ∧ isoscelesBlockInv1 ε * X₁ = 1 ∧
      X₁.pinv = isoscelesBlockInv1 ε ∧
      rbkMassMatrix 2 2 X₁ = (isoscelesBlockInv1 ε)ᵀ * isoscelesBlockInv1 ε := by
  intro S₁ X₁
  have hvals := orderEmb_s1_vals (by decide : ({0, 2} : Finset (Fin 3)).card = 2)
  have hX₁ : X₁ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => -(ε ^ 2) := by
    ext i j
    simp only [X₁, S₁, isoscelesSel, Matrix.transpose_colSelectMatrix_mul,
      Matrix.rowSubmatrix_apply, RelEmbedding.coe_toEmbedding]
    fin_cases i <;> fin_cases j <;> simp [hvals.1, hvals.2]
  have hR : X₁ * isoscelesBlockInv1 ε = 1 := by
    rw [hX₁]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isoscelesBlockInv1, Matrix.mul_apply, Fin.sum_univ_two]
  have hL : isoscelesBlockInv1 ε * X₁ = 1 := by
    rw [hX₁]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isoscelesBlockInv1, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : IsUnit X₁ := ⟨⟨X₁, isoscelesBlockInv1 ε, hR, hL⟩, rfl⟩
  have hpinv : X₁.pinv = isoscelesBlockInv1 ε := by
    rw [hu.pinv_eq_inv]; exact Matrix.inv_eq_right_inv hR
  have hM : rbkMassMatrix 2 2 X₁ = (isoscelesBlockInv1 ε)ᵀ * isoscelesBlockInv1 ε := by
    have htr : X₁ᵀ * (isoscelesBlockInv1 ε)ᵀ = (isoscelesBlockInv1 ε * X₁)ᵀ :=
      (Matrix.transpose_mul _ _).symm
    have hprodR : (X₁ * X₁ᵀ) * ((isoscelesBlockInv1 ε)ᵀ * isoscelesBlockInv1 ε) = 1 := by
      calc (X₁ * X₁ᵀ) * ((isoscelesBlockInv1 ε)ᵀ * isoscelesBlockInv1 ε)
          = X₁ * (X₁ᵀ * (isoscelesBlockInv1 ε)ᵀ) * isoscelesBlockInv1 ε := by
              simp only [Matrix.mul_assoc]
        _ = X₁ * (isoscelesBlockInv1 ε * X₁)ᵀ * isoscelesBlockInv1 ε := by rw [htr]
        _ = 1 := by rw [hL, Matrix.transpose_one, Matrix.mul_one, hR]
    have htrL : (isoscelesBlockInv1 ε)ᵀ * X₁ᵀ = (X₁ * isoscelesBlockInv1 ε)ᵀ :=
      (Matrix.transpose_mul _ _).symm
    have hprodL : ((isoscelesBlockInv1 ε)ᵀ * isoscelesBlockInv1 ε) * (X₁ * X₁ᵀ) = 1 := by
      calc ((isoscelesBlockInv1 ε)ᵀ * isoscelesBlockInv1 ε) * (X₁ * X₁ᵀ)
          = (isoscelesBlockInv1 ε)ᵀ * (isoscelesBlockInv1 ε * X₁) * X₁ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (isoscelesBlockInv1 ε)ᵀ * X₁ᵀ := by rw [hL, Matrix.mul_one]
        _ = 1 := by rw [htrL, hR, Matrix.transpose_one]
    have huG : IsUnit (X₁ * X₁ᵀ) :=
      ⟨⟨X₁ * X₁ᵀ, (isoscelesBlockInv1 ε)ᵀ * isoscelesBlockInv1 ε, hprodR, hprodL⟩, rfl⟩
    rw [rbkMassMatrix_def, huG.pinv_eq_inv]
    exact Matrix.inv_eq_right_inv hprodR
  exact ⟨hR, hL, hpinv, hM⟩

private lemma isosceles_block2_inv (ε : ℝ) :
    let S₂ := isoscelesSel {0, 1} (by decide)
    let X₂ := S₂ᵀ * isoscelesMat ε
    X₂ * isoscelesBlockInv2 ε = 1 ∧ isoscelesBlockInv2 ε * X₂ = 1 ∧
      X₂.pinv = isoscelesBlockInv2 ε ∧
      rbkMassMatrix 2 2 X₂ = (isoscelesBlockInv2 ε)ᵀ * isoscelesBlockInv2 ε := by
  intro S₂ X₂
  have hvals := orderEmb_s2_vals (by decide : ({0, 1} : Finset (Fin 3)).card = 2)
  have hX₂ : X₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => ε ^ 2 := by
    ext i j
    simp only [X₂, S₂, isoscelesSel, Matrix.transpose_colSelectMatrix_mul,
      Matrix.rowSubmatrix_apply, RelEmbedding.coe_toEmbedding]
    fin_cases i <;> fin_cases j <;> simp [hvals.1, hvals.2]
  have hR : X₂ * isoscelesBlockInv2 ε = 1 := by
    rw [hX₂]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isoscelesBlockInv2, Matrix.mul_apply, Fin.sum_univ_two]
  have hL : isoscelesBlockInv2 ε * X₂ = 1 := by
    rw [hX₂]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isoscelesBlockInv2, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : IsUnit X₂ := ⟨⟨X₂, isoscelesBlockInv2 ε, hR, hL⟩, rfl⟩
  have hpinv : X₂.pinv = isoscelesBlockInv2 ε := by
    rw [hu.pinv_eq_inv]; exact Matrix.inv_eq_right_inv hR
  have hM : rbkMassMatrix 2 2 X₂ = (isoscelesBlockInv2 ε)ᵀ * isoscelesBlockInv2 ε := by
    have htr : X₂ᵀ * (isoscelesBlockInv2 ε)ᵀ = (isoscelesBlockInv2 ε * X₂)ᵀ :=
      (Matrix.transpose_mul _ _).symm
    have hprodR : (X₂ * X₂ᵀ) * ((isoscelesBlockInv2 ε)ᵀ * isoscelesBlockInv2 ε) = 1 := by
      calc (X₂ * X₂ᵀ) * ((isoscelesBlockInv2 ε)ᵀ * isoscelesBlockInv2 ε)
          = X₂ * (X₂ᵀ * (isoscelesBlockInv2 ε)ᵀ) * isoscelesBlockInv2 ε := by
              simp only [Matrix.mul_assoc]
        _ = X₂ * (isoscelesBlockInv2 ε * X₂)ᵀ * isoscelesBlockInv2 ε := by rw [htr]
        _ = 1 := by rw [hL, Matrix.transpose_one, Matrix.mul_one, hR]
    have htrL : (isoscelesBlockInv2 ε)ᵀ * X₂ᵀ = (X₂ * isoscelesBlockInv2 ε)ᵀ :=
      (Matrix.transpose_mul _ _).symm
    have hprodL : ((isoscelesBlockInv2 ε)ᵀ * isoscelesBlockInv2 ε) * (X₂ * X₂ᵀ) = 1 := by
      calc ((isoscelesBlockInv2 ε)ᵀ * isoscelesBlockInv2 ε) * (X₂ * X₂ᵀ)
          = (isoscelesBlockInv2 ε)ᵀ * (isoscelesBlockInv2 ε * X₂) * X₂ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = (isoscelesBlockInv2 ε)ᵀ * X₂ᵀ := by rw [hL, Matrix.mul_one]
        _ = 1 := by rw [htrL, hR, Matrix.transpose_one]
    have huG : IsUnit (X₂ * X₂ᵀ) :=
      ⟨⟨X₂ * X₂ᵀ, (isoscelesBlockInv2 ε)ᵀ * isoscelesBlockInv2 ε, hprodR, hprodL⟩, rfl⟩
    rw [rbkMassMatrix_def, huG.pinv_eq_inv]
    exact Matrix.inv_eq_right_inv hprodR
  exact ⟨hR, hL, hpinv, hM⟩

private lemma isosceles_sum_over_support {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (f : Matrix (Fin 3) (Fin 2) ℝ → α) :
    let hfin := Matrix.support_finite_uniformSubsetSketchPMF 3 2 (by decide)
    ∑ S ∈ hfin.toFinset, (isoscelesSketchPMF S).toReal • f S =
      (3 : ℝ)⁻¹ •
        (f (isoscelesSel {1, 2} (by decide)) +
         f (isoscelesSel {0, 2} (by decide)) +
         f (isoscelesSel {0, 1} (by decide))) := by
  intro hfin
  let S₀ := isoscelesSel {1, 2} (by decide)
  let S₁ := isoscelesSel {0, 2} (by decide)
  let S₂ := isoscelesSel {0, 1} (by decide)
  have hne01 : S₀ ≠ S₁ := fun h ↦ by
    have hr := Matrix.range_eq_of_colSelectMatrix_eq h
    change Set.range (({1, 2} : Finset (Fin 3)).orderEmbOfFin _) =
      Set.range (({0, 2} : Finset (Fin 3)).orderEmbOfFin _) at hr
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.coe_inj] at hr
    exact absurd (congrArg (fun t : Finset (Fin 3) ↦ (1 : Fin 3) ∈ t) hr) (by decide)
  have hne02 : S₀ ≠ S₂ := fun h ↦ by
    have hr := Matrix.range_eq_of_colSelectMatrix_eq h
    change Set.range (({1, 2} : Finset (Fin 3)).orderEmbOfFin _) =
      Set.range (({0, 1} : Finset (Fin 3)).orderEmbOfFin _) at hr
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.coe_inj] at hr
    exact absurd (congrArg (fun t : Finset (Fin 3) ↦ (2 : Fin 3) ∈ t) hr) (by decide)
  have hne12 : S₁ ≠ S₂ := fun h ↦ by
    have hr := Matrix.range_eq_of_colSelectMatrix_eq h
    change Set.range (({0, 2} : Finset (Fin 3)).orderEmbOfFin _) =
      Set.range (({0, 1} : Finset (Fin 3)).orderEmbOfFin _) at hr
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.coe_inj] at hr
    exact absurd (congrArg (fun t : Finset (Fin 3) ↦ (2 : Fin 3) ∈ t) hr) (by decide)
  have hset : hfin.toFinset = {S₀, S₁, S₂} := by
    ext S
    simp only [Set.Finite.mem_toFinset,
      Matrix.mem_support_uniformSubsetSketchPMF_iff (by decide : 2 ≤ 3),
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      rcases finset_three_card_two_cases s hs with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨{1, 2}, by decide, rfl⟩
      · exact ⟨{0, 2}, by decide, rfl⟩
      · exact ⟨{0, 1}, by decide, rfl⟩
  have hm0 : (isoscelesSketchPMF S₀).toReal = (3 : ℝ)⁻¹ := by
    simp [isoscelesSketchPMF_def, S₀, isoscelesSel]
  have hm1 : (isoscelesSketchPMF S₁).toReal = (3 : ℝ)⁻¹ := by
    simp [isoscelesSketchPMF_def, S₁, isoscelesSel]
  have hm2 : (isoscelesSketchPMF S₂).toReal = (3 : ℝ)⁻¹ := by
    simp [isoscelesSketchPMF_def, S₂, isoscelesSel]
  rw [hset, Finset.sum_insert (by simp [hne01, hne02]),
    Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, hm0, hm1, hm2,
    ← smul_add, ← smul_add, add_assoc]

/-- The three `2 × 2` blocks of `(isoscelesMat ε, isoscelesRhs ε)` solve to the triangle vertices
`(1, 1 / ε)`, `(1 - ε, 0)`, and `(1 + ε, 0)`. -/
theorem isosceles_block_solutions {ε : ℝ} (hε : ε ≠ 0) :
    let S₀ := isoscelesSel {1, 2} (by decide)
    let S₁ := isoscelesSel {0, 2} (by decide)
    let S₂ := isoscelesSel {0, 1} (by decide)
    (S₀ᵀ * isoscelesMat ε).pinv *ᵥ (S₀ᵀ *ᵥ (isoscelesRhs ε).ofLp) = ![1, 1 / ε] ∧
    (S₁ᵀ * isoscelesMat ε).pinv *ᵥ (S₁ᵀ *ᵥ (isoscelesRhs ε).ofLp) = ![1 - ε, 0] ∧
    (S₂ᵀ * isoscelesMat ε).pinv *ᵥ (S₂ᵀ *ᵥ (isoscelesRhs ε).ofLp) = ![1 + ε, 0] := by
  intro S₀ S₁ S₂
  obtain ⟨_, _, hp0, _⟩ := isosceles_block0_inv hε
  obtain ⟨_, _, hp1, _⟩ := isosceles_block1_inv ε
  obtain ⟨_, _, hp2, _⟩ := isosceles_block2_inv ε
  have hv0 := orderEmb_s0_vals (by decide : ({1, 2} : Finset (Fin 3)).card = 2)
  have hv1 := orderEmb_s1_vals (by decide : ({0, 2} : Finset (Fin 3)).card = 2)
  have hv2 := orderEmb_s2_vals (by decide : ({0, 1} : Finset (Fin 3)).card = 2)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [S₀]; rw [hp0]; ext i; fin_cases i <;>
      simp [isoscelesSel, isoscelesBlockInv0, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hv0.1, hv0.2] <;>
      field_simp [hε] <;> ring
  · dsimp only [S₁]; rw [hp1]; ext i; fin_cases i <;>
      simp [isoscelesSel, isoscelesBlockInv1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hv1.1, hv1.2]
  · dsimp only [S₂]; rw [hp2]; ext i; fin_cases i <;>
      simp [isoscelesSel, isoscelesBlockInv2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hv2.1, hv2.2]

/-- For `ε ≠ 0`, the RBK-U expected projection matrix is the identity `P̄(ε) = 1`. -/
theorem isosceles_rbk_expectedProjMatrix_eq_one {ε : ℝ} (hε : ε ≠ 0) :
    expectedProjMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF = 1 := by
  have hfin := Matrix.support_finite_uniformSubsetSketchPMF 3 2 (by decide)
  rw [isoscelesSketchPMF_def, expectedProjMatrix_eq_sum _ _ hfin]
  change ∑ S ∈ hfin.toFinset,
    (isoscelesSketchPMF S).toReal •
      genProjMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S = 1
  rw [isosceles_sum_over_support]
  obtain ⟨_, hL0, _, hM0⟩ := isosceles_block0_inv hε
  obtain ⟨_, hL1, _, hM1⟩ := isosceles_block1_inv ε
  obtain ⟨_, hL2, _, hM2⟩ := isosceles_block2_inv ε
  have hproj {S : Matrix (Fin 3) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
      (hL : B * (Sᵀ * isoscelesMat ε) = 1)
      (hM : rbkMassMatrix 2 2 (Sᵀ * isoscelesMat ε) = Bᵀ * B) :
      genProjMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S = 1 := by
    have hR : (isoscelesMat ε)ᵀ * S * Bᵀ = 1 := by
      calc (isoscelesMat ε)ᵀ * S * Bᵀ = (B * (Sᵀ * isoscelesMat ε))ᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hL, Matrix.transpose_one]
    calc genProjMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S
        = ((isoscelesMat ε)ᵀ * S * Bᵀ) * (B * (Sᵀ * isoscelesMat ε)) := by
          rw [genProjMatrix_def, hM]
          simp [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hR, hL]
      _ = 1 := Matrix.one_mul 1
  rw [hproj hL0 hM0, hproj hL1 hM1, hproj hL2 hM2]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Exact RBK-U centroid solution `x^{(ρ)}(ε) = (1, 1 / (3 ε))` for `ε ≠ 0`. -/
theorem isosceles_rbk_weightedLSSol_eq {ε : ℝ} (hε : ε ≠ 0) :
    weightedLSSol (isoscelesMat ε) (isoscelesRhs ε)
        (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF) =
      WithLp.toLp 2 ![1, 1 / (3 * ε)] := by
  let Wbar := expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF
  have hfin := Matrix.support_finite_uniformSubsetSketchPMF 3 2 (by decide)
  obtain ⟨_, hL0, hp0, hM0⟩ := isosceles_block0_inv hε
  obtain ⟨_, hL1, hp1, hM1⟩ := isosceles_block1_inv ε
  obtain ⟨_, hL2, hp2, hM2⟩ := isosceles_block2_inv ε
  have hW_psd : Wbar.PosSemidef := by
    refine posSemidef_expectedWeightMatrix hfin fun S hS ↦ ?_
    obtain ⟨s, hs, rfl⟩ :=
      (Matrix.mem_support_uniformSubsetSketchPMF_iff (by decide : 2 ≤ 3) S).mp hS
    rcases finset_three_card_two_cases s hs with rfl | rfl | rfl
    · change (rbkMassMatrix 2 2
        ((isoscelesSel {1, 2} (by decide))ᵀ * isoscelesMat ε)).PosSemidef
      rw [hM0]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (isoscelesBlockInv0 ε)
    · change (rbkMassMatrix 2 2
        ((isoscelesSel {0, 2} (by decide))ᵀ * isoscelesMat ε)).PosSemidef
      rw [hM1]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (isoscelesBlockInv1 ε)
    · change (rbkMassMatrix 2 2
        ((isoscelesSel {0, 1} (by decide))ᵀ * isoscelesMat ε)).PosSemidef
      rw [hM2]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (isoscelesBlockInv2 ε)
  have hnorm := transpose_mul_expectedWeightMatrix_mulVec_weightedResidual
    (isoscelesMat ε) (isoscelesRhs ε) hW_psd
  rw [weightedResidual_def, map_sub, sub_eq_zero,
    show ((isoscelesMat ε)ᵀ * Wbar).toEuclideanLin
        ((isoscelesMat ε).toEuclideanLin (weightedLSSol (isoscelesMat ε) (isoscelesRhs ε) Wbar)) =
      ((isoscelesMat ε)ᵀ * Wbar * isoscelesMat ε).toEuclideanLin
        (weightedLSSol (isoscelesMat ε) (isoscelesRhs ε) Wbar) by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]] at hnorm
  have hP1 : (isoscelesMat ε)ᵀ * Wbar * isoscelesMat ε = 1 := by
    dsimp only [Wbar]
    rw [isoscelesSketchPMF_def,
      ← expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul _ _ hfin]
    exact isosceles_rbk_expectedProjMatrix_eq_one hε
  rw [hP1, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] at hnorm
  dsimp only [Wbar] at hnorm ⊢
  rw [← hnorm]
  have hrhs : ((isoscelesMat ε)ᵀ * Wbar) *ᵥ (isoscelesRhs ε).ofLp = ![1, 1 / (3 * ε)] := by
    dsimp only [Wbar]
    rw [isoscelesSketchPMF_def, expectedWeightMatrix_eq_sum _ _ hfin, Matrix.mul_sum,
      Matrix.sum_mulVec]
    change ∑ S ∈ hfin.toFinset,
      ((isoscelesMat ε)ᵀ *
        ((isoscelesSketchPMF S).toReal •
          genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S)) *ᵥ
        (isoscelesRhs ε).ofLp = ![1, 1 / (3 * ε)]
    simp_rw [Matrix.mul_smul, Matrix.smul_mulVec]
    rw [isosceles_sum_over_support]
    obtain ⟨hs0, hs1, hs2⟩ := isosceles_block_solutions hε
    have hterm {S : Matrix (Fin 3) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin 2) ℝ}
        (hL : B * (Sᵀ * isoscelesMat ε) = 1)
        (hM : rbkMassMatrix 2 2 (Sᵀ * isoscelesMat ε) = Bᵀ * B) :
        ((isoscelesMat ε)ᵀ * genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S) *ᵥ
          (isoscelesRhs ε).ofLp = B *ᵥ (Sᵀ *ᵥ (isoscelesRhs ε).ofLp) := by
      have hR : (isoscelesMat ε)ᵀ * S * Bᵀ = 1 := by
        calc (isoscelesMat ε)ᵀ * S * Bᵀ = (B * (Sᵀ * isoscelesMat ε))ᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hL, Matrix.transpose_one]
      calc ((isoscelesMat ε)ᵀ *
            genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S) *ᵥ
              (isoscelesRhs ε).ofLp
          = (((isoscelesMat ε)ᵀ * S * Bᵀ) * B * Sᵀ) *ᵥ (isoscelesRhs ε).ofLp := by
            rw [genWeightMatrix_def, hM]; simp [Matrix.mul_assoc]
        _ = (B * Sᵀ) *ᵥ (isoscelesRhs ε).ofLp := by rw [hR, Matrix.one_mul]
        _ = B *ᵥ (Sᵀ *ᵥ (isoscelesRhs ε).ofLp) := by rw [Matrix.mulVec_mulVec]
    have ht0 : ((isoscelesMat ε)ᵀ *
        genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
          (isoscelesSel {1, 2} (by decide))) *ᵥ (isoscelesRhs ε).ofLp = ![1, 1 / ε] := by
      rw [hterm hL0 hM0, ← hp0]; exact hs0
    have ht1 : ((isoscelesMat ε)ᵀ *
        genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
          (isoscelesSel {0, 2} (by decide))) *ᵥ (isoscelesRhs ε).ofLp = ![1 - ε, 0] := by
      rw [hterm hL1 hM1, ← hp1]; exact hs1
    have ht2 : ((isoscelesMat ε)ᵀ *
        genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
          (isoscelesSel {0, 1} (by decide))) *ᵥ (isoscelesRhs ε).ofLp = ![1 + ε, 0] := by
      rw [hterm hL2 hM2, ← hp2]; exact hs2
    rw [ht0, ht1, ht2]
    ext i; fin_cases i <;> simp <;> field_simp [hε]; ring
  apply WithLp.ofLp_injective 2
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hrhs

/-- Exact RBK-U weighted residual `r^{(ρ)}(ε) = (-1 / (3 ε), 2 ε / 3, -2 ε / 3)` for `ε ≠ 0`. -/
theorem isosceles_rbk_weightedResidual_eq {ε : ℝ} (hε : ε ≠ 0) :
    weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
        (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF) =
      WithLp.toLp 2 ![-(1 / (3 * ε)), 2 * ε / 3, -(2 * ε / 3)] := by
  rw [weightedResidual_def, isosceles_rbk_weightedLSSol_eq hε]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;>
    field_simp [hε] <;>
    ring

/-- For `ε ≠ 0`, the RBK-U expected weight matrix `Wbar(ε)` is symmetric positive definite. -/
theorem isosceles_rbk_expectedWeightMatrix_posDef {ε : ℝ} (hε : ε ≠ 0) :
    (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
      isoscelesSketchPMF).PosDef := by
  let Wbar := expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF
  have hfin := Matrix.support_finite_uniformSubsetSketchPMF 3 2 (by decide)
  obtain ⟨_, _, _, hM0⟩ := isosceles_block0_inv hε
  obtain ⟨_, _, _, hM1⟩ := isosceles_block1_inv ε
  obtain ⟨_, _, _, hM2⟩ := isosceles_block2_inv ε
  have hW_psd : Wbar.PosSemidef := by
    refine posSemidef_expectedWeightMatrix hfin fun S hS ↦ ?_
    obtain ⟨s, hs, rfl⟩ :=
      (Matrix.mem_support_uniformSubsetSketchPMF_iff (by decide : 2 ≤ 3) S).mp hS
    rcases finset_three_card_two_cases s hs with rfl | rfl | rfl
    · change (rbkMassMatrix 2 2
        ((isoscelesSel {1, 2} (by decide))ᵀ * isoscelesMat ε)).PosSemidef
      rw [hM0]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (isoscelesBlockInv0 ε)
    · change (rbkMassMatrix 2 2
        ((isoscelesSel {0, 2} (by decide))ᵀ * isoscelesMat ε)).PosSemidef
      rw [hM1]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (isoscelesBlockInv1 ε)
    · change (rbkMassMatrix 2 2
        ((isoscelesSel {0, 1} (by decide))ᵀ * isoscelesMat ε)).PosSemidef
      rw [hM2]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (isoscelesBlockInv2 ε)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hW_psd.isHermitian, fun v hv ↦ ?_⟩
  have hnn := hW_psd.dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hnn
  refine lt_of_le_of_ne hnn fun h0 ↦ hv ?_
  have hsum : v ⬝ᵥ (Wbar *ᵥ v) =
      (3 : ℝ)⁻¹ *
        ((isoscelesBlockInv0 ε *ᵥ ((isoscelesSel {1, 2} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
           (isoscelesBlockInv0 ε *ᵥ ((isoscelesSel {1, 2} (by decide))ᵀ *ᵥ v)) +
         (isoscelesBlockInv1 ε *ᵥ ((isoscelesSel {0, 2} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
           (isoscelesBlockInv1 ε *ᵥ ((isoscelesSel {0, 2} (by decide))ᵀ *ᵥ v)) +
         (isoscelesBlockInv2 ε *ᵥ ((isoscelesSel {0, 1} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
           (isoscelesBlockInv2 ε *ᵥ ((isoscelesSel {0, 1} (by decide))ᵀ *ᵥ v))) := by
    dsimp only [Wbar]
    rw [isoscelesSketchPMF_def, expectedWeightMatrix_eq_sum _ _ hfin, Matrix.sum_mulVec,
      dotProduct_sum]
    change ∑ S ∈ hfin.toFinset,
      v ⬝ᵥ (((isoscelesSketchPMF S).toReal •
        genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S) *ᵥ v) = _
    simp_rw [Matrix.smul_mulVec, dotProduct_smul]
    rw [isosceles_sum_over_support]
    have hterm (S : Matrix (Fin 3) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
        (hM : rbkMassMatrix 2 2 (Sᵀ * isoscelesMat ε) = Bᵀ * B) :
        v ⬝ᵥ (genWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) S *ᵥ v) =
          (B *ᵥ (Sᵀ *ᵥ v)) ⬝ᵥ (B *ᵥ (Sᵀ *ᵥ v)) := by
      rw [genWeightMatrix_def, hM]
      calc v ⬝ᵥ ((S * (Bᵀ * B) * Sᵀ) *ᵥ v)
          = v ⬝ᵥ (S *ᵥ (Bᵀ *ᵥ (B *ᵥ (Sᵀ *ᵥ v)))) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (Sᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ (Sᵀ *ᵥ v))) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (B *ᵥ (Sᵀ *ᵥ v)) ⬝ᵥ (B *ᵥ (Sᵀ *ᵥ v)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [smul_eq_mul, hterm _ _ hM0, hterm _ _ hM1, hterm _ _ hM2]
  dsimp only [Wbar] at h0 hsum
  simp only [star_trivial] at h0
  rw [hsum, eq_comm, mul_eq_zero] at h0
  rcases h0 with h3 | hsq
  · norm_num at h3
  · have hq0 : 0 ≤ (isoscelesBlockInv0 ε *ᵥ ((isoscelesSel {1, 2} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
        (isoscelesBlockInv0 ε *ᵥ ((isoscelesSel {1, 2} (by decide))ᵀ *ᵥ v)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hq1 : 0 ≤ (isoscelesBlockInv1 ε *ᵥ ((isoscelesSel {0, 2} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
        (isoscelesBlockInv1 ε *ᵥ ((isoscelesSel {0, 2} (by decide))ᵀ *ᵥ v)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hq2 : 0 ≤ (isoscelesBlockInv2 ε *ᵥ ((isoscelesSel {0, 1} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
        (isoscelesBlockInv2 ε *ᵥ ((isoscelesSel {0, 1} (by decide))ᵀ *ᵥ v)) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hz0 : (isoscelesBlockInv0 ε *ᵥ ((isoscelesSel {1, 2} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
        (isoscelesBlockInv0 ε *ᵥ ((isoscelesSel {1, 2} (by decide))ᵀ *ᵥ v)) = 0 := by linarith
    have hz1 : (isoscelesBlockInv1 ε *ᵥ ((isoscelesSel {0, 2} (by decide))ᵀ *ᵥ v)) ⬝ᵥ
        (isoscelesBlockInv1 ε *ᵥ ((isoscelesSel {0, 2} (by decide))ᵀ *ᵥ v)) = 0 := by linarith
    have hv0 := orderEmb_s0_vals (by decide : ({1, 2} : Finset (Fin 3)).card = 2)
    have hv1 := orderEmb_s1_vals (by decide : ({0, 2} : Finset (Fin 3)).card = 2)
    simp only [dotProduct, Fin.sum_univ_two, isoscelesSel, isoscelesBlockInv0,
      isoscelesBlockInv1, Matrix.mulVec, Matrix.transpose_apply,
      Matrix.colSelectMatrix_apply, Matrix.of_apply, RelEmbedding.coe_toEmbedding,
      hv0.1, hv0.2, hv1.1, hv1.2, Fin.sum_univ_three] at hz0 hz1
    norm_num at hz0 hz1
    have h_v0 : v 0 = 0 := by nlinarith
    rw [h_v0] at hz1
    have h_v2 : v 2 = 0 := by nlinarith
    rw [h_v2] at hz0
    have h_v1 : v 1 = 0 := by nlinarith
    ext i; fin_cases i
    · exact h_v0
    · exact h_v1
    · exact h_v2

end IsoscelesRBKCentroid

/-! ### 3. Catastrophic divergence of RBK-U (`prop:rbk_fail` / `thm:no-go`) -/

section IsoscelesRBKDivergence

private lemma tendsto_inv_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  (tendsto_id : Tendsto id (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (nhdsWithin 0 (Set.Ioi 0))).inv_tendsto_nhdsGT_zero

/-- Divergence of the RBK-U weighted residual norm `‖r^{(ρ)}(ε)‖ → ∞` as `ε → 0⁺`. -/
theorem tendsto_isosceles_rbk_weightedResidual_norm :
    Tendsto (fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
      (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF)‖)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlo : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 3 : ℝ) * ε⁻¹ ≤ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
        (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
          isoscelesSketchPMF)‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [isosceles_rbk_weightedResidual_eq hε.ne']
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-(1 / (3 * ε)), 2 * ε / 3, -(2 * ε / 3)]
    have hcoord : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
    have hv0 : ‖v 0‖ = 1 / (3 * ε) := by
      change |-(1 / (3 * ε))| = 1 / (3 * ε)
      rw [abs_neg, abs_of_pos (by positivity)]
    rw [hv0] at hcoord
    exact (by ring : (1 / 3 : ℝ) * ε⁻¹ = 1 / (3 * ε)).le.trans hcoord
  exact tendsto_atTop_mono' _ hlo
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3))

/-- Divergence of the RBK-U bias `‖x^{(ρ)}(ε) - x^*(ε)‖ → ∞` as `ε → 0⁺`. -/
theorem tendsto_isosceles_rbk_bias_norm :
    Tendsto (fun ε ↦ ‖weightedLSSol (isoscelesMat ε) (isoscelesRhs ε)
        (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF) -
      ((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε)‖)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlo : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 3 : ℝ) * ε⁻¹ - 2 ≤ ‖weightedLSSol (isoscelesMat ε) (isoscelesRhs ε)
          (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF) -
        ((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε)‖ := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_le : ε ≤ 1 := hε.2
    rw [isosceles_rbk_weightedLSSol_eq hε_pos.ne', isosceles_lsSol_eq]
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / (3 * ε)]
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2 * ε ^ 3 / (1 + 2 * ε ^ 4)]
    have hcoord : ‖(v₁ - v₂) 1‖ ≤ ‖v₁ - v₂‖ := PiLp.norm_apply_le (v₁ - v₂) 1
    simp only [v₁, v₂, PiLp.sub_apply, Real.norm_eq_abs] at hcoord
    have hterm : 2 * ε ^ 3 / (1 + 2 * ε ^ 4) ≤ 2 := by
      have hd_ge : 1 ≤ 1 + 2 * ε ^ 4 := by
        have : 0 ≤ ε ^ 4 := by positivity
        linarith
      have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le hε_le
      calc 2 * ε ^ 3 / (1 + 2 * ε ^ 4) ≤ 2 * 1 / 1 :=
            div_le_div₀ (by positivity) (by linarith) zero_lt_one hd_ge
        _ = 2 := by norm_num
    have hdiff : (1 / 3 : ℝ) * ε⁻¹ - 2 ≤ |1 / (3 * ε) - 2 * ε ^ 3 / (1 + 2 * ε ^ 4)| := by
      have h1 : (1 / 3 : ℝ) * ε⁻¹ - 2 ≤ 1 / (3 * ε) - 2 * ε ^ 3 / (1 + 2 * ε ^ 4) := by
        have : (1 / 3 : ℝ) * ε⁻¹ = 1 / (3 * ε) := by ring
        linarith
      exact h1.trans (le_abs_self _)
    exact hdiff.trans hcoord
  have htend : Tendsto (fun ε : ℝ ↦ (1 / 3 : ℝ) * ε⁻¹ - 2) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3)).atTop_add
        (tendsto_const_nhds (x := (-2 : ℝ)))
  exact tendsto_atTop_mono' _ hlo htend

/-- Divergence of the RBK-U step variance `V(ε) → ∞` as `ε → 0⁺`. -/
theorem tendsto_isosceles_rbk_stepVariance :
    Tendsto (fun ε ↦ rbkStepVariance (isoscelesMat ε) (isoscelesRhs ε) isoscelesSketchPMF)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlo : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (4 / 27 : ℝ) * (ε⁻¹ ^ 2) ≤
        rbkStepVariance (isoscelesMat ε) (isoscelesRhs ε) isoscelesSketchPMF := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hfin := Matrix.support_finite_uniformSubsetSketchPMF 3 2 (by decide)
    rw [isoscelesSketchPMF_def, rbkStepVariance_eq_sum _ _ hfin]
    simp_rw [← smul_eq_mul]
    change (4 / 27 : ℝ) • (ε⁻¹ ^ 2) ≤
      ∑ S ∈ hfin.toFinset, (isoscelesSketchPMF S).toReal •
        ‖(Sᵀ * isoscelesMat ε).pinv.toEuclideanLin (WithLp.toLp 2 (Sᵀ *ᵥ
          (weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
            (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
              isoscelesSketchPMF)).ofLp))‖ ^ 2
    rw [isosceles_sum_over_support]
    obtain ⟨_, _, hp0, _⟩ := isosceles_block0_inv hε.ne'
    let S₀ := isoscelesSel {1, 2} (by decide)
    let rRho := weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
      (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF)
    have hterm0 :
        ‖(S₀ᵀ * isoscelesMat ε).pinv.toEuclideanLin (WithLp.toLp 2 (S₀ᵀ *ᵥ rRho.ofLp))‖ ^ 2 =
          4 / (9 * ε ^ 2) := by
      have hv0 := orderEmb_s0_vals (by decide : ({1, 2} : Finset (Fin 3)).card = 2)
      have hr : rRho = WithLp.toLp 2 ![-(1 / (3 * ε)), 2 * ε / 3, -(2 * ε / 3)] :=
        isosceles_rbk_weightedResidual_eq hε.ne'
      rw [hp0, hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hc0 : ((isoscelesBlockInv0 ε).toEuclideanLin
          (WithLp.toLp 2 (S₀ᵀ *ᵥ
            (WithLp.toLp 2 ![-(1 / (3 * ε)), 2 * ε / 3, -(2 * ε / 3)] :
              EuclideanSpace ℝ (Fin 3)).ofLp))) 0 = 0 := by
        simp [S₀, isoscelesSel, isoscelesBlockInv0, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
          hv0.1, hv0.2]
      have hc1 : ((isoscelesBlockInv0 ε).toEuclideanLin
          (WithLp.toLp 2 (S₀ᵀ *ᵥ
            (WithLp.toLp 2 ![-(1 / (3 * ε)), 2 * ε / 3, -(2 * ε / 3)] :
              EuclideanSpace ℝ (Fin 3)).ofLp))) 1 = 2 / (3 * ε) := by
        simp [S₀, isoscelesSel, isoscelesBlockInv0, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
          hv0.1, hv0.2]
        field_simp [hε.ne']; ring
      rw [hc0, hc1, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
      field_simp [hε.ne']; ring
    have hnn1 : 0 ≤ ‖((isoscelesSel {0, 2} (by decide))ᵀ * isoscelesMat ε).pinv.toEuclideanLin
        (WithLp.toLp 2 ((isoscelesSel {0, 2} (by decide))ᵀ *ᵥ rRho.ofLp))‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖((isoscelesSel {0, 1} (by decide))ᵀ * isoscelesMat ε).pinv.toEuclideanLin
        (WithLp.toLp 2 ((isoscelesSel {0, 1} (by decide))ᵀ *ᵥ rRho.ofLp))‖ ^ 2 := sq_nonneg _
    rw [smul_eq_mul, smul_eq_mul]
    have hbound : (4 / 27 : ℝ) * (ε⁻¹ ^ 2) ≤ (3 : ℝ)⁻¹ * (4 / (9 * ε ^ 2)) := by
      have : (4 / 27 : ℝ) * (ε⁻¹ ^ 2) = (3 : ℝ)⁻¹ * (4 / (9 * ε ^ 2)) := by
        field_simp [hε.ne']; ring
      exact this.le
    linarith [hterm0]
  have hsq : Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  exact tendsto_atTop_mono' _ hlo (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 27))

/-- Divergence of the RBK-U weight condition number `κ(W̄(ε)) → ∞` as `ε → 0⁺`. -/
theorem tendsto_isosceles_rbk_weightCondNumber :
    Tendsto (fun ε ↦ Matrix.l2CondNumber
      (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlo : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 / 54 : ℝ) * (ε⁻¹ ^ 4) ≤ Matrix.l2CondNumber
        (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
          isoscelesSketchPMF) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_le : ε ≤ 1 := hε.2
    let Wbar := expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε)
      isoscelesSketchPMF
    have hW_pd : Wbar.PosDef := isosceles_rbk_expectedWeightMatrix_posDef hε_pos.ne'
    have hres_sq : ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε) Wbar‖ ^ 2 ≤
        Wbar.l2CondNumber *
          ‖isoscelesRhs ε -
            (isoscelesMat ε).toEuclideanLin
              (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2 :=
      weightedResidual_norm_sq_le (isoscelesMat ε) (isoscelesRhs ε) hW_pd
    have hrRho_ge : 1 / (9 * ε ^ 2) ≤
        ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε) Wbar‖ ^ 2 := by
      dsimp only [Wbar]
      rw [isosceles_rbk_weightedResidual_eq hε_pos.ne', EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change 1 / (9 * ε ^ 2) ≤
        (-(1 / (3 * ε))) ^ 2 + (2 * ε / 3) ^ 2 + (-(2 * ε / 3)) ^ 2
      have h0 : (-(1 / (3 * ε))) ^ 2 = 1 / (9 * ε ^ 2) := by field_simp [hε_pos.ne']; ring
      linarith [sq_nonneg (2 * ε / 3), sq_nonneg (-(2 * ε / 3))]
    have hr_le : ‖isoscelesRhs ε -
        (isoscelesMat ε).toEuclideanLin
          (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2 ≤ 6 * ε ^ 2 :=
      isosceles_lsResidual_norm_sq_le (abs_le.mpr ⟨by linarith, hε_le⟩)
    have hκ_nn : 0 ≤ Wbar.l2CondNumber := Matrix.l2CondNumber_nonneg Wbar
    have hmul : Wbar.l2CondNumber *
        ‖isoscelesRhs ε -
          (isoscelesMat ε).toEuclideanLin
            (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2 ≤
        Wbar.l2CondNumber * (6 * ε ^ 2) :=
      mul_le_mul_of_nonneg_left hr_le hκ_nn
    have hmain : 1 / (9 * ε ^ 2) ≤ Wbar.l2CondNumber * (6 * ε ^ 2) :=
      hrRho_ge.trans (hres_sq.trans hmul)
    have h6e_pos : 0 < 6 * ε ^ 2 := by positivity
    have hdiv : (1 / (9 * ε ^ 2)) / (6 * ε ^ 2) ≤ Wbar.l2CondNumber :=
      (div_le_iff₀ h6e_pos).mpr hmain
    have hsimp : (1 / 54 : ℝ) * (ε⁻¹ ^ 4) = (1 / (9 * ε ^ 2)) / (6 * ε ^ 2) := by
      field_simp [hε_pos.ne']; ring
    rwa [hsimp]
  have hpow4 : Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ 4) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Filter.tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  exact tendsto_atTop_mono' _ hlo (hpow4.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 54))

/-- **Example 3.3 / Theorem 3.4 (`prop:rbk_fail`, `thm:no-go`)**: the `3 × 2` isosceles system
`(isoscelesMat ε, isoscelesRhs ε)` is well-conditioned (`κ(A(ε)) → √2`) and asymptotically
consistent (`‖r(ε)‖ → 0`), yet for RBK-U with block size `k = 2`, `κ(W̄(ε))`, `‖r^{(ρ)}(ε)‖`,
`‖x^{(ρ)}(ε) - x^*(ε)‖`, and `V(ε)` all diverge to `+∞` as `ε → 0⁺`. -/
theorem isosceles_rbk_no_go :
    Tendsto (fun ε ↦ Matrix.pinvL2CondNumber (isoscelesMat ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 2)) ∧
    Tendsto (fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε) 1‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ Matrix.l2CondNumber
      (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF))
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
      (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF)‖)
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun ε ↦ ‖weightedLSSol (isoscelesMat ε) (isoscelesRhs ε)
        (expectedWeightMatrix (rbkMassMatrix 2 2) (isoscelesMat ε) isoscelesSketchPMF) -
      ((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε)‖)
      (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
    Tendsto (fun ε ↦ rbkStepVariance (isoscelesMat ε) (isoscelesRhs ε) isoscelesSketchPMF)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  ⟨tendsto_isoscelesMat_pinvL2CondNumber,
   tendsto_isosceles_weightedResidual_one,
   tendsto_isosceles_rbk_weightCondNumber,
   tendsto_isosceles_rbk_weightedResidual_norm,
   tendsto_isosceles_rbk_bias_norm,
   tendsto_isosceles_rbk_stepVariance⟩

end IsoscelesRBKDivergence

/-! ### 4. Section 5 ReBlocK Isosceles Corollary (`reblock_article.tex` lines 471–477) -/

section IsoscelesReBlocKCorollary

/-- Maximum squared row norm bound `maxRowNormSq (isoscelesMat ε) ≤ max 1 (1 + ε ^ 4)`. -/
theorem maxRowNormSq_isoscelesMat_le (ε : ℝ) :
    maxRowNormSq (isoscelesMat ε) ≤ max 1 (1 + ε ^ 4) := by
  rw [maxRowNormSq_def]
  simp only [Nat.ofNat_pos, ↓reduceDIte]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  fin_cases i
  · simp only [Fin.sum_univ_two, isoscelesMat_apply]
    norm_num
  · simp only [Fin.sum_univ_two, isoscelesMat_apply]
    have h : (1 : ℝ) ^ 2 + (ε ^ 2) ^ 2 = 1 + ε ^ 4 := by ring
    rw [h]
    exact le_max_right _ _
  · simp only [Fin.sum_univ_two, isoscelesMat_apply]
    have h : (1 : ℝ) ^ 2 + (-(ε ^ 2)) ^ 2 = 1 + ε ^ 4 := by ring
    rw [h]
    exact le_max_right _ _

/-- For `|ε| ≤ 1`, `maxRowNormSq (isoscelesMat ε) ≤ 2`. -/
theorem maxRowNormSq_isoscelesMat_le_two {ε : ℝ} (hε : |ε| ≤ 1) :
    maxRowNormSq (isoscelesMat ε) ≤ 2 := by
  have hε4 : ε ^ 4 ≤ 1 := by
    have h1 : |ε| ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg ε) hε 4
    rw [(by decide : Even 4).pow_abs, one_pow] at h1
    exact h1
  exact (maxRowNormSq_isoscelesMat_le ε).trans (max_le (by norm_num) (by linarith))

private lemma tendsto_isosceles_ols_residual_norm :
    Tendsto (fun ε ↦ ‖isoscelesRhs ε -
      (isoscelesMat ε).toEuclideanLin (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have heq : (fun ε ↦ ‖isoscelesRhs ε -
      (isoscelesMat ε).toEuclideanLin (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖) =
      fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε) 1‖ := by
    funext ε
    rw [weightedResidual_def, weightedLSSol_def, CFC.sqrt_one, Matrix.one_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [heq]
  exact tendsto_isosceles_weightedResidual_one

/-- **Section 5 ReBlocK Isosceles Corollary (`reblock_article.tex` lines 471–477), part 1**:
for any fixed `lam > 0`, `‖r^{(ρ)}(ε)‖ → 0` as `ε → 0⁺`. -/
theorem tendsto_isosceles_reblock_weightedResidual_norm {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
      (expectedWeightMatrix (reblockMassMatrix 2 2 lam) (isoscelesMat ε) isoscelesSketchPMF)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := Real.sqrt (1 + (1 / lam) * 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h := fun ε ↦ C * ‖isoscelesRhs ε -
      (isoscelesMat ε).toEuclideanLin (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖)
    tendsto_const_nhds ?_ ?_ ?_
  · simpa using tendsto_isosceles_ols_residual_norm.const_mul C
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    obtain ⟨hcond, hres, _, _, _⟩ :=
      reblock_unconditional_bounds hlam (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
        (isoscelesMat ε) (isoscelesRhs ε)
    have hmax : maxRowNormSq (isoscelesMat ε) ≤ 2 :=
      maxRowNormSq_isoscelesMat_le_two (abs_le.mpr ⟨by linarith [hε.1], hε.2⟩)
    have hκ : (expectedWeightMatrix (reblockMassMatrix 2 2 lam) (isoscelesMat ε)
        isoscelesSketchPMF).l2CondNumber ≤ 1 + (1 / lam) * 2 :=
      hcond.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hmax (div_nonneg zero_le_one hlam.le)) 1)
    exact hres.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hκ) (norm_nonneg _))

/-- **Section 5 ReBlocK Isosceles Corollary (`reblock_article.tex` lines 471–477), part 2**:
for any fixed `lam > 0`, `‖x^{(ρ)}(ε) - x^*(ε)‖ → 0` as `ε → 0⁺`. -/
theorem tendsto_isosceles_reblock_bias_norm {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε ↦ ‖weightedLSSol (isoscelesMat ε) (isoscelesRhs ε)
        (expectedWeightMatrix (reblockMassMatrix 2 2 lam) (isoscelesMat ε) isoscelesSketchPMF) -
      ((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := (1 / Real.sqrt lam) * Real.sqrt 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h := fun ε ↦ C * ‖isoscelesRhs ε -
      (isoscelesMat ε).toEuclideanLin (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖)
    tendsto_const_nhds ?_ ?_ ?_
  · simpa using tendsto_isosceles_ols_residual_norm.const_mul C
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    obtain ⟨_, _, hbias1, hbias2, _⟩ :=
      reblock_unconditional_bounds hlam (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
        (isoscelesMat ε) (isoscelesRhs ε)
    have hε4 : 1 + 2 * ε ^ 4 ≤ 2 := by
      have h1 : ε ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hε.1.le hε.2 4
      have h2 : (1 / 2 : ℝ) ^ 4 ≤ 1 / 2 := by norm_num
      linarith
    have hκA : Matrix.pinvL2CondNumber (isoscelesMat ε) ≤ Real.sqrt 2 := by
      rw [isoscelesMat_pinvL2CondNumber_eq hε4]
      refine Real.sqrt_le_sqrt ?_
      have hd_ge : 1 ≤ 1 + 2 * ε ^ 4 := by
        have : 0 ≤ ε ^ 4 := by positivity
        linarith
      exact div_le_self (by norm_num) hd_ge
    exact (hbias1.trans hbias2).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hκA (div_nonneg zero_le_one (Real.sqrt_nonneg _)))
        (norm_nonneg _))

private lemma reblockLimitVar_isosceles_nonneg {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    0 ≤ reblockLimitVar lam (by decide : 2 ≤ 3) (isoscelesMat ε) (isoscelesRhs ε) := by
  have hA_ne : isoscelesMat ε ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
  let M := reblockMassMatrix 2 2 lam
  let ρ := Matrix.uniformSubsetSketchPMF 3 2 (by decide)
  let xRho := weightedLSSol (isoscelesMat ε) (isoscelesRhs ε)
    (expectedWeightMatrix M (isoscelesMat ε) ρ)
  have hxRho_range : xRho ∈ LinearMap.range (isoscelesMat ε)ᵀ.toEuclideanLin := by
    refine ⟨WithLp.toLp 2 (isoscelesMat ε *ᵥ
        (Matrix.diagonal ![(2 : ℝ)⁻¹, (1 + 2 * ε ^ 4)⁻¹] *ᵥ xRho.ofLp)), ?_⟩
    apply WithLp.ofLp_injective 2
    have hd : 1 + 2 * ε ^ 4 ≠ 0 := (one_add_two_pow_four_pos ε).ne'
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [Matrix.mulVec_mulVec, isoscelesMat_transpose_mul_self]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hd]
  let μ : MeasureTheory.Measure (ℕ → Matrix (Fin 3) (Fin 2) ℝ) :=
    MeasureTheory.Measure.infinitePi fun _ ↦ ρ.toMeasure
  let S_seq : ℕ → (ℕ → Matrix (Fin 3) (Fin 2) ℝ) → Matrix (Fin 3) (Fin 2) ℝ := fun t ω ↦ ω t
  have hind : ProbabilityTheory.iIndepFun S_seq μ :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hS_meas : ∀ t, Measurable (S_seq t) := fun t ↦ measurable_pi_apply t
  have hS_law : ∀ t, ProbabilityTheory.HasLaw (S_seq t) ρ.toMeasure μ := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable,
     MeasureTheory.Measure.infinitePi_map_eval (fun _ ↦ ρ.toMeasure) t⟩
  have hconv := reblock_tailAverage_converge hlam (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
    hA_ne (isoscelesRhs ε) hxRho_range hind hS_meas hS_law (by decide : 0 < 1)
  dsimp only at hconv
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hconv
  have hint_nn : 0 ≤ ∫ ω, ‖tailAverage (genIterate M (isoscelesMat ε) (isoscelesRhs ε) xRho S_seq)
      0 1 ω - xRho‖ ^ 2 ∂μ := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hprod_nn : 0 ≤ 4 /
      ((expectedProjMatrix M (isoscelesMat ε) ρ).minPosSingularValue ^ 2 *
        ((1 - 0 : ℕ) : ℝ)) *
      reblockLimitVar lam (by decide : 2 ≤ 3) (isoscelesMat ε) (isoscelesRhs ε) :=
    hint_nn.trans hconv
  obtain ⟨_, hα_pos⟩ :=
    reblock_minPosSingularValue_pos hlam (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) hA_ne
  have hcoeff_pos : 0 < 4 /
      ((expectedProjMatrix M (isoscelesMat ε) ρ).minPosSingularValue ^ 2 *
        ((1 - 0 : ℕ) : ℝ)) := by
    have h1 : (0 : ℝ) < ((1 - 0 : ℕ) : ℝ) := by norm_num
    exact div_pos (by norm_num) (mul_pos (sq_pos_of_pos hα_pos) h1)
  exact nonneg_of_mul_nonneg_right hprod_nn hcoeff_pos

/-- **Section 5 ReBlocK Isosceles Corollary (`reblock_article.tex` lines 471–477), part 3**:
for any fixed `lam > 0`, `reblockLimitVar lam (by decide : 2 ≤ 3) (isoscelesMat ε)
(isoscelesRhs ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_isosceles_reblock_limitVar {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε ↦ reblockLimitVar lam (by decide : 2 ≤ 3) (isoscelesMat ε) (isoscelesRhs ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := (1 / (4 * lam)) * (1 + (1 / lam) * 2) / 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h := fun ε ↦ C * ‖isoscelesRhs ε -
      (isoscelesMat ε).toEuclideanLin
        (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2)
    tendsto_const_nhds ?_ ?_ ?_
  · simpa using (tendsto_isosceles_ols_residual_norm.pow 2).const_mul C
  · exact Eventually.of_forall fun ε ↦ reblockLimitVar_isosceles_nonneg hlam ε
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    obtain ⟨hcond, _, _, _, hvar⟩ :=
      reblock_unconditional_bounds hlam (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
        (isoscelesMat ε) (isoscelesRhs ε)
    have hmax : maxRowNormSq (isoscelesMat ε) ≤ 2 :=
      maxRowNormSq_isoscelesMat_le_two (abs_le.mpr ⟨by linarith [hε.1], hε.2⟩)
    have hκ : (expectedWeightMatrix (reblockMassMatrix 2 2 lam) (isoscelesMat ε)
        isoscelesSketchPMF).l2CondNumber ≤ 1 + (1 / lam) * 2 :=
      hcond.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hmax (div_nonneg zero_le_one hlam.le)) 1)
    have hpref_nn : 0 ≤ 1 / (4 * lam) := div_nonneg zero_le_one (by positivity)
    calc reblockLimitVar lam (by decide : 2 ≤ 3) (isoscelesMat ε) (isoscelesRhs ε)
        ≤ (1 / (4 * lam)) *
            (expectedWeightMatrix (reblockMassMatrix 2 2 lam) (isoscelesMat ε)
              isoscelesSketchPMF).l2CondNumber *
            (‖isoscelesRhs ε -
              (isoscelesMat ε).toEuclideanLin
                (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2 / 3) := hvar
      _ ≤ (1 / (4 * lam)) * (1 + (1 / lam) * 2) *
            (‖isoscelesRhs ε -
              (isoscelesMat ε).toEuclideanLin
                (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2 / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ hpref_nn)
            (div_nonneg (sq_nonneg _) (by norm_num))
      _ = C * ‖isoscelesRhs ε -
            (isoscelesMat ε).toEuclideanLin
              (((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε))‖ ^ 2 := by
          dsimp [C]; ring

/-- **Section 5 ReBlocK Isosceles Corollary (`reblock_article.tex` lines 471–477)**:
for any fixed `lam > 0`, ReBlocK-U with `k = 2` eliminates the RBK-U failure mode on the
isosceles problem (`eq:isosceles`), yielding `‖r^{(ρ)}(ε)‖ → 0`, `‖x^{(ρ)}(ε) - x^*(ε)‖ → 0`,
and `V(ε) → 0` as `ε → 0⁺`. -/
theorem isosceles_reblock_corollary {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε ↦ ‖weightedResidual (isoscelesMat ε) (isoscelesRhs ε)
      (expectedWeightMatrix (reblockMassMatrix 2 2 lam) (isoscelesMat ε) isoscelesSketchPMF)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ ‖weightedLSSol (isoscelesMat ε) (isoscelesRhs ε)
        (expectedWeightMatrix (reblockMassMatrix 2 2 lam) (isoscelesMat ε) isoscelesSketchPMF) -
      ((isoscelesMat ε).pinv).toEuclideanLin (isoscelesRhs ε)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε ↦ reblockLimitVar lam (by decide : 2 ≤ 3) (isoscelesMat ε) (isoscelesRhs ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ⟨tendsto_isosceles_reblock_weightedResidual_norm hlam,
   tendsto_isosceles_reblock_bias_norm hlam,
   tendsto_isosceles_reblock_limitVar hlam⟩

end IsoscelesReBlocKCorollary

end Papers.arxiv_2502_00882
